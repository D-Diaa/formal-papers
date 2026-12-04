module

public import PaperLib.AlgebraicGeometry.Motives.TateCategory
public import PaperLib.AlgebraicGeometry.Motives.ProjectiveChowMotive.ManinDecomposition
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.CategoryTheory.Action.Limits
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.RepresentationTheory.FDRep

import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Finite-Group Invariants, Galois Descent, Artin Motives, and Weight-Projector Uniqueness

1. Reynolds idempotents, `fixedObj`, universal Hom/Chow equivalences, biproducts, towers, and
   monoidal / sign-involution vanishing.
2. `IsGaloisDescentFunctor`, isomorphism reflection, and idempotent / direct-sum descent.
3. Artin motives (`IsTrivializedBy`) and `FDRep ℚ G` full faithfulness and equivalence.
4. Vandermonde projector uniqueness, functoriality, and completeness/orthogonality.
5. Concrete `[Nontrivial]` witnesses on `ModuleCat ℚ`, `FDRep ℚ G`, and `ℚ × ℚ × ℚ`.

## Main declarations

* `CategoryTheory.reynoldsProjector`, `CategoryTheory.fixedObj`, `CategoryTheory.fixedObjIncl`,
  `CategoryTheory.fixedObjProj`, `CategoryTheory.homInvariants`, `CategoryTheory.coHomInvariants`,
  `CategoryTheory.homFixedObjLinearEquiv`, `CategoryTheory.fixedObjHomLinearEquiv`,
  `CategoryTheory.chowHomFixedObjLinearEquiv`, `CategoryTheory.chowCohomFixedObjLinearEquiv`,
  `CategoryTheory.fixedObjIsoOfEquivariantIso`, `CategoryTheory.fixedObjBiprodIso`,
  `CategoryTheory.fixedObjProdIso`, `CategoryTheory.isZero_fixedObj_of_exists_neg_id`,
  `CategoryTheory.fixedObjTensorIsoOfTrivialLeft`
* `CategoryTheory.IsGaloisDescentFunctor`, `CategoryTheory.galoisInvariantHom`,
  `CategoryTheory.galoisMapLinearEquiv`, `CategoryTheory.isIso_of_map_isIso`,
  `CategoryTheory.isoOfEquivariantIso`, `CategoryTheory.existsUnique_idempotent_descent`,
  `CategoryTheory.existsUnique_directSum_descent`
* `CategoryTheory.unitBiprodFunctor`, `CategoryTheory.actionOnUnitBiprodFunctor`,
  `CategoryTheory.IsTrivializedBy`, `CategoryTheory.regularFDRep`,
  `CategoryTheory.artinFiberFunctor`, `CategoryTheory.fullyFaithfulArtinFiberFunctor`,
  `CategoryTheory.artinEquivalence`
* `CategoryTheory.eq_of_sum_pow_smul_eq`, `CategoryTheory.intertwine_of_sum_pow_smul_intertwine`,
  `CategoryTheory.complete_orthogonal_of_mul_sum_pow_smul`,
  `CategoryTheory.isCompleteOrthogonalProjectors_of_comp_sum_pow_smul`
-/

@[expose] public section
open scoped BigOperators
namespace CategoryTheory
open Limits Idempotents
open scoped MonoidalCategory
universe v v' u u'

/-! ### Part 1: Finite-Group Actions, Reynolds Idempotents, and Fixed-Point Objects -/

section ReynoldsAndFixedObj
section NoFintype
variable {G : Type*} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]

/-- Diagonal group action on a binary biproduct `X₁ ⊞ X₂`. -/
noncomputable def biprodAction [HasBinaryBiproducts C] {X₁ X₂ : C}
    (ρ₁ : G →* End X₁) (ρ₂ : G →* End X₂) : G →* End (X₁ ⊞ X₂) where
  toFun g := End.of (biprod.map (ρ₁ g).asHom (ρ₂ g).asHom)
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp [End.mul_asHom]

/-- Evaluation of `CategoryTheory.biprodAction`. -/
@[simp, grind =] theorem biprodAction_apply_asHom [HasBinaryBiproducts C] {X₁ X₂ : C}
    (ρ₁ : G →* End X₁) (ρ₂ : G →* End X₂) (g : G) :
    (biprodAction ρ₁ ρ₂ g).asHom = biprod.map (ρ₁ g).asHom (ρ₂ g).asHom := rfl

/-- Diagonal `G`-action on a tensor product `X ⊗ Y`. -/
def tensorAction [MonoidalCategory C] {X Y : C} (ρX : G →* End X) (ρY : G →* End Y) :
    G →* End (X ⊗ Y) where
  toFun g := End.of ((ρX g).asHom ⊗ₘ (ρY g).asHom)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [End.mul_asHom, MonoidalCategory.tensorHom_comp_tensorHom]

/-- Evaluation of `CategoryTheory.tensorAction`. -/
@[simp, grind =] theorem tensorAction_apply_asHom [MonoidalCategory C] {X Y : C}
    (ρX : G →* End X) (ρY : G →* End Y) (g : G) :
    (tensorAction ρX ρY g).asHom = (ρX g).asHom ⊗ₘ (ρY g).asHom := rfl

variable [Linear ℚ C]

/-- The `ℚ`-submodule of `G`-invariant morphisms `T ⟶ X` for `ρ : G →* End X`. -/
def homInvariants {X : C} (ρ : G →* End X) (T : C) : Submodule ℚ (T ⟶ X) where
  carrier := {f : T ⟶ X | ∀ g : G, f ≫ (ρ g).asHom = f}
  zero_mem' _ := zero_comp; add_mem' hf hg g := by rw [Preadditive.add_comp, hf g, hg g]
  smul_mem' _ _ hf g := by rw [Linear.smul_comp, hf g]

/-- Definitional formula for `CategoryTheory.homInvariants`. -/
theorem homInvariants_def {X : C} (ρ : G →* End X) (T : C) :
    (homInvariants ρ T : Set (T ⟶ X)) = {f : T ⟶ X | ∀ g : G, f ≫ (ρ g).asHom = f} := rfl

/-- Membership characterization for `CategoryTheory.homInvariants`. -/
@[simp, grind =] theorem mem_homInvariants_iff {X : C} (ρ : G →* End X) (T : C) (f : T ⟶ X) :
    f ∈ homInvariants ρ T ↔ ∀ g : G, f ≫ (ρ g).asHom = f := Iff.rfl

/-- The `ℚ`-submodule of `G`-invariant morphisms `X ⟶ T` for `ρ : G →* End X`. -/
def coHomInvariants {X : C} (ρ : G →* End X) (T : C) : Submodule ℚ (X ⟶ T) where
  carrier := {f : X ⟶ T | ∀ g : G, (ρ g).asHom ≫ f = f}
  zero_mem' _ := comp_zero; add_mem' hf hg g := by rw [Preadditive.comp_add, hf g, hg g]
  smul_mem' _ _ hf g := by rw [Linear.comp_smul, hf g]

/-- Definitional formula for `CategoryTheory.coHomInvariants`. -/
theorem coHomInvariants_def {X : C} (ρ : G →* End X) (T : C) :
    (coHomInvariants ρ T : Set (X ⟶ T)) =
      {f : X ⟶ T | ∀ g : G, (ρ g).asHom ≫ f = f} := rfl

/-- Membership characterization for `CategoryTheory.coHomInvariants`. -/
@[simp, grind =] theorem mem_coHomInvariants_iff {X : C} (ρ : G →* End X) (T : C) (f : X ⟶ T) :
    f ∈ coHomInvariants ρ T ↔ ∀ g : G, (ρ g).asHom ≫ f = f := Iff.rfl
end NoFintype

variable {G : Type*} [Group G] [Fintype G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℚ C]

private lemma card_rat_ne_zero (H : Type*) [Group H] [Fintype H] : (Fintype.card H : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fintype.card_pos (α := H)).ne'

/-- The Reynolds averaging idempotent `(|G|⁻¹) • ∑ g : G, (ρ g).asHom`. -/
def reynoldsProjector {X : C} (ρ : G →* End X) : X ⟶ X :=
  ((Fintype.card G : ℚ)⁻¹) • ∑ g : G, (ρ g).asHom

/-- Definitional formula for `CategoryTheory.reynoldsProjector`. -/
theorem reynoldsProjector_def {X : C} (ρ : G →* End X) :
    reynoldsProjector ρ = ((Fintype.card G : ℚ)⁻¹) • ∑ g : G, (ρ g).asHom := rfl

/-- Right absorption of the group action by the Reynolds projector. -/
@[reassoc (attr := simp)] theorem reynoldsProjector_comp_action {X : C} (ρ : G →* End X)
    (g : G) : reynoldsProjector ρ ≫ (ρ g).asHom = reynoldsProjector ρ := by
  rw [reynoldsProjector_def, Linear.smul_comp, Preadditive.sum_comp]
  exact congrArg _ ((Finset.sum_congr rfl fun _ _ ↦ by rw [← End.mul_asHom, ← map_mul]).trans
    (Fintype.sum_bijective (g * ·) (Group.mulLeft_bijective g) _ _ fun _ ↦ rfl))

/-- Left absorption of the group action by the Reynolds projector. -/
@[reassoc (attr := simp)] theorem action_comp_reynoldsProjector {X : C} (ρ : G →* End X)
    (g : G) : (ρ g).asHom ≫ reynoldsProjector ρ = reynoldsProjector ρ := by
  rw [reynoldsProjector_def, Linear.comp_smul, Preadditive.comp_sum]
  exact congrArg _ ((Finset.sum_congr rfl fun _ _ ↦ by rw [← End.mul_asHom, ← map_mul]).trans
    (Fintype.sum_bijective (· * g) (Group.mulRight_bijective g) _ _ fun _ ↦ rfl))

/-- The Reynolds projector is idempotent. -/
@[reassoc (attr := simp)] theorem reynoldsProjector_idem {X : C} (ρ : G →* End X) :
    reynoldsProjector ρ ≫ reynoldsProjector ρ = reynoldsProjector ρ := by
  nth_rw 2 [reynoldsProjector_def]; rw [Linear.comp_smul, Preadditive.comp_sum]
  simp [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]

/-- Equivariant morphisms intertwine Reynolds projectors. -/
theorem reynoldsProjector_naturality {X Y : C} {ρX : G →* End X} {ρY : G →* End Y}
    (f : X ⟶ Y) (hf : ∀ g : G, f ≫ (ρY g).asHom = (ρX g).asHom ≫ f) :
    f ≫ reynoldsProjector ρY = reynoldsProjector ρX ≫ f := by
  simp only [reynoldsProjector_def, Linear.comp_smul, Linear.smul_comp, Preadditive.comp_sum,
    Preadditive.sum_comp]; exact congrArg _ (Finset.sum_congr rfl fun g _ ↦ hf g)

/-- The Reynolds projector of a trivial group action is the identity. -/
theorem reynoldsProjector_trivial {X : C} {ρ : G →* End X} (h : ∀ g : G, ρ g = 1) :
    reynoldsProjector ρ = 𝟙 X := by
  simp [reynoldsProjector_def, h, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]

/-- If some group element acts by `-𝟙 X`, the Reynolds projector vanishes. -/
theorem reynoldsProjector_eq_zero_of_exists_neg_id {X : C} {ρ : G →* End X}
    (hneg : ∃ g : G, (ρ g).asHom = -𝟙 X) : reynoldsProjector ρ = 0 := by
  obtain ⟨g, hg⟩ := hneg
  have h2 : (2 : ℚ) • reynoldsProjector ρ = 0 := by
    rw [two_smul ℚ, add_eq_zero_iff_eq_neg]; nth_rw 1 [← reynoldsProjector_comp_action ρ g]
    rw [hg, Preadditive.comp_neg, Category.comp_id]
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma reynoldsProjector_tensorAction_of_trivialLeft [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℚ C] {X Y : C}
    {ρX : G →* End X} (hX : ∀ g : G, ρX g = 1) (ρY : G →* End Y) :
    reynoldsProjector (tensorAction ρX ρY) = X ◁ reynoldsProjector ρY := by
  rw [reynoldsProjector_def, reynoldsProjector_def,
    MonoidalLinear.whiskerLeft_smul, whiskerLeft_sum]
  exact congrArg _ (Finset.sum_congr rfl fun g _ ↦ by
    rw [tensorAction_apply_asHom, hX g, End.one_asHom, MonoidalCategory.id_tensorHom])

/-- If `G` acts trivially on `X` and `reynoldsProjector ρY = 0`, `reynoldsProjector` vanishes on
`X ⊗ Y`. -/
theorem reynoldsProjector_tensorAction_eq_zero_of_trivialLeft [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℚ C] {X Y : C} {ρX : G →* End X}
    (hX : ∀ g : G, ρX g = 1) {ρY : G →* End Y} (hY : reynoldsProjector ρY = 0) :
    reynoldsProjector (tensorAction ρX ρY) = 0 := by
  rw [reynoldsProjector_tensorAction_of_trivialLeft hX ρY, hY,
    MonoidalPreadditive.whiskerLeft_zero]

section Splitting
variable [IsIdempotentComplete C]

private theorem reynoldsSplit {X : C} (ρ : G →* End X) :
    ∃ (Y : C) (i : Y ⟶ X) (p : X ⟶ Y), i ≫ p = 𝟙 Y ∧ p ≫ i = reynoldsProjector ρ :=
  IsIdempotentComplete.idempotents_split X (reynoldsProjector ρ) (reynoldsProjector_idem ρ)

/-- The `G`-fixed-point object `X^G` obtained by splitting `reynoldsProjector ρ`. -/
noncomputable def fixedObj {X : C} (ρ : G →* End X) : C :=
  (IsIdempotentComplete.idempotents_split X (reynoldsProjector ρ) (reynoldsProjector_idem ρ)).choose

/-- Canonical split monomorphism `X^G ⟶ X` splitting `reynoldsProjector ρ`. -/
noncomputable def fixedObjIncl {X : C} (ρ : G →* End X) : fixedObj ρ ⟶ X :=
  (IsIdempotentComplete.idempotents_split X (reynoldsProjector ρ)
    (reynoldsProjector_idem ρ)).choose_spec.choose

/-- Canonical split epimorphism `X ⟶ X^G` splitting `reynoldsProjector ρ`. -/
noncomputable def fixedObjProj {X : C} (ρ : G →* End X) : X ⟶ fixedObj ρ :=
  (IsIdempotentComplete.idempotents_split X (reynoldsProjector ρ)
    (reynoldsProjector_idem ρ)).choose_spec.choose_spec.choose

/-- Composition of the canonical inclusion and projection on `fixedObj ρ` is the identity. -/
@[reassoc (attr := simp)] theorem fixedObjIncl_comp_proj {X : C} (ρ : G →* End X) :
    fixedObjIncl ρ ≫ fixedObjProj ρ = 𝟙 (fixedObj ρ) :=
  (reynoldsSplit ρ).choose_spec.choose_spec.choose_spec.1

/-- Composition of the canonical projection and inclusion recovers `reynoldsProjector ρ`. -/
@[reassoc (attr := simp)] theorem fixedObjProj_comp_incl {X : C} (ρ : G →* End X) :
    fixedObjProj ρ ≫ fixedObjIncl ρ = reynoldsProjector ρ :=
  (reynoldsSplit ρ).choose_spec.choose_spec.choose_spec.2

/-- Retract witness exhibiting `fixedObj ρ` as a direct factor of `X`. -/
noncomputable def fixedObjRetract {X : C} (ρ : G →* End X) : Retract (fixedObj ρ) X :=
  ⟨fixedObjIncl ρ, fixedObjProj ρ, fixedObjIncl_comp_proj ρ⟩

/-- The inclusion `fixedObj ρ ⟶ X` is fixed by `reynoldsProjector ρ` on the right. -/
@[reassoc (attr := simp)] theorem fixedObjIncl_comp_reynoldsProjector {X : C} (ρ : G →* End X) :
    fixedObjIncl ρ ≫ reynoldsProjector ρ = fixedObjIncl ρ := by
  rw [← fixedObjProj_comp_incl, ← Category.assoc, fixedObjIncl_comp_proj, Category.id_comp]

/-- The projection `X ⟶ fixedObj ρ` is fixed by `reynoldsProjector ρ` on the left. -/
@[reassoc (attr := simp)] theorem reynoldsProjector_comp_fixedObjProj {X : C} (ρ : G →* End X) :
    reynoldsProjector ρ ≫ fixedObjProj ρ = fixedObjProj ρ := by
  rw [← fixedObjProj_comp_incl, Category.assoc, fixedObjIncl_comp_proj, Category.comp_id]

/-- The canonical inclusion `fixedObj ρ ⟶ X` is `G`-invariant. -/
@[reassoc (attr := simp)] theorem fixedObjIncl_comp_action {X : C} (ρ : G →* End X) (g : G) :
    fixedObjIncl ρ ≫ (ρ g).asHom = fixedObjIncl ρ := by
  rw [← fixedObjIncl_comp_reynoldsProjector, Category.assoc, reynoldsProjector_comp_action,
    fixedObjIncl_comp_reynoldsProjector]

/-- The canonical projection `X ⟶ fixedObj ρ` is `G`-invariant. -/
@[reassoc (attr := simp)] theorem action_comp_fixedObjProj {X : C} (ρ : G →* End X) (g : G) :
    (ρ g).asHom ≫ fixedObjProj ρ = fixedObjProj ρ := by
  rw [← reynoldsProjector_comp_fixedObjProj, ← Category.assoc, action_comp_reynoldsProjector,
    reynoldsProjector_comp_fixedObjProj]

/-- Two objects splitting the same idempotent `e : X ⟶ X` are canonically isomorphic. -/
def isoOfSplitIdempotent {X Y Z : C} {e : X ⟶ X} (i₁ : Y ⟶ X) (p₁ : X ⟶ Y)
    (hip₁ : i₁ ≫ p₁ = 𝟙 Y) (hpi₁ : p₁ ≫ i₁ = e) (i₂ : Z ⟶ X) (p₂ : X ⟶ Z)
    (hip₂ : i₂ ≫ p₂ = 𝟙 Z) (hpi₂ : p₂ ≫ i₂ = e) : Y ≅ Z where
  hom := i₁ ≫ p₂; inv := i₂ ≫ p₁
  hom_inv_id := by
    rw [Category.assoc, ← Category.assoc p₂, hpi₂, ← hpi₁, Category.assoc,
      ← Category.assoc i₁, hip₁, Category.id_comp]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc p₁, hpi₁, ← hpi₂, Category.assoc,
      ← Category.assoc i₂, hip₂, Category.id_comp]

/-- Universal property of `fixedObj ρ`: `(T ⟶ fixedObj ρ) ≃ₗ[ℚ] (T ⟶ X)^G`. -/
noncomputable def homFixedObjLinearEquiv {X : C} (ρ : G →* End X) (T : C) :
    (T ⟶ fixedObj ρ) ≃ₗ[ℚ] homInvariants ρ T where
  toFun f := ⟨f ≫ fixedObjIncl ρ, fun g ↦ by rw [Category.assoc, fixedObjIncl_comp_action]⟩
  invFun f := f.1 ≫ fixedObjProj ρ; left_inv _ := by simp
  right_inv f := Subtype.ext <| by
    simp [Category.assoc, reynoldsProjector_def, Linear.comp_smul, Preadditive.comp_sum,
      Finset.sum_congr rfl fun g _ ↦ f.2 g, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      card_rat_ne_zero G]
  map_add' _ _ := Subtype.ext (Preadditive.add_comp _ _ _ _ _ _)
  map_smul' _ _ := Subtype.ext (Linear.smul_comp _ _ _ _ _ _)

/-- Definitional formula for `CategoryTheory.homFixedObjLinearEquiv`. -/
theorem homFixedObjLinearEquiv_def {X : C} (ρ : G →* End X) (T : C) (f : T ⟶ fixedObj ρ) :
    (homFixedObjLinearEquiv ρ T f).1 = f ≫ fixedObjIncl ρ := rfl

/-- Evaluation of `CategoryTheory.homFixedObjLinearEquiv`. -/
@[simp, grind =] theorem homFixedObjLinearEquiv_apply {X : C} (ρ : G →* End X) (T : C)
    (f : T ⟶ fixedObj ρ) :
    (homFixedObjLinearEquiv ρ T f : T ⟶ X) = f ≫ fixedObjIncl ρ := rfl

/-- Inverse evaluation of `CategoryTheory.homFixedObjLinearEquiv`. -/
@[simp, grind =] theorem homFixedObjLinearEquiv_symm_apply {X : C} (ρ : G →* End X) (T : C)
    (f : homInvariants ρ T) : (homFixedObjLinearEquiv ρ T).symm f = f.1 ≫ fixedObjProj ρ := rfl

/-- Universal property of `fixedObj ρ`: `(fixedObj ρ ⟶ T) ≃ₗ[ℚ] (X ⟶ T)^G`. -/
noncomputable def fixedObjHomLinearEquiv {X : C} (ρ : G →* End X) (T : C) :
    (fixedObj ρ ⟶ T) ≃ₗ[ℚ] coHomInvariants ρ T where
  toFun f :=
    ⟨fixedObjProj ρ ≫ f, fun g ↦ by rw [← Category.assoc, action_comp_fixedObjProj]⟩
  invFun f := fixedObjIncl ρ ≫ f.1; left_inv _ := by simp
  right_inv f := Subtype.ext <| by
    simp [← Category.assoc, reynoldsProjector_def, Linear.smul_comp, Preadditive.sum_comp,
      Finset.sum_congr rfl fun g _ ↦ f.2 g, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      card_rat_ne_zero G]
  map_add' _ _ := Subtype.ext (Preadditive.comp_add _ _ _ _ _ _)
  map_smul' _ _ := Subtype.ext (Linear.comp_smul _ _ _ _ _ _)

/-- Definitional formula for `CategoryTheory.fixedObjHomLinearEquiv`. -/
theorem fixedObjHomLinearEquiv_def {X : C} (ρ : G →* End X) (T : C) (f : fixedObj ρ ⟶ T) :
    (fixedObjHomLinearEquiv ρ T f).1 = fixedObjProj ρ ≫ f := rfl

/-- Evaluation of `CategoryTheory.fixedObjHomLinearEquiv`. -/
@[simp, grind =] theorem fixedObjHomLinearEquiv_apply {X : C} (ρ : G →* End X) (T : C)
    (f : fixedObj ρ ⟶ T) :
    (fixedObjHomLinearEquiv ρ T f : X ⟶ T) = fixedObjProj ρ ≫ f := rfl

/-- Inverse evaluation of `CategoryTheory.fixedObjHomLinearEquiv`. -/
@[simp, grind =] theorem fixedObjHomLinearEquiv_symm_apply {X : C} (ρ : G →* End X) (T : C)
    (f : coHomInvariants ρ T) :
    (fixedObjHomLinearEquiv ρ T).symm f = fixedObjIncl ρ ≫ f.1 := rfl

/-- In a `ℚ`-linear Tate motive category, `Ch_p(X^G)` is `ℚ`-linearly isomorphic to
`Ch_p(X)^G`. -/
noncomputable def chowHomFixedObjLinearEquiv [HasFiniteBiproducts C] [TateMotiveCategory ℚ C]
    {X : C} (ρ : G →* End X) (p : ℤ) :
    chowHom ℚ (fixedObj ρ) p ≃ₗ[ℚ] homInvariants ρ (tateObj ℚ p) :=
  homFixedObjLinearEquiv ρ (tateObj ℚ p)

/-- Evaluation of `CategoryTheory.chowHomFixedObjLinearEquiv`. -/
@[simp, grind =] theorem chowHomFixedObjLinearEquiv_apply [HasFiniteBiproducts C]
    [TateMotiveCategory ℚ C] {X : C} (ρ : G →* End X) (p : ℤ)
    (f : chowHom ℚ (fixedObj ρ) p) :
    (chowHomFixedObjLinearEquiv ρ p f : tateObj ℚ p ⟶ X) = f ≫ fixedObjIncl ρ := rfl

/-- In a `ℚ`-linear Tate motive category, `Ch^p(X^G)` is `ℚ`-linearly isomorphic to
`Ch^p(X)^G`. -/
noncomputable def chowCohomFixedObjLinearEquiv [HasFiniteBiproducts C] [TateMotiveCategory ℚ C]
    {X : C} (ρ : G →* End X) (p : ℤ) :
    chowCohom ℚ (fixedObj ρ) p ≃ₗ[ℚ] coHomInvariants ρ (tateObj ℚ p) :=
  fixedObjHomLinearEquiv ρ (tateObj ℚ p)

/-- Evaluation of `CategoryTheory.chowCohomFixedObjLinearEquiv`. -/
@[simp, grind =] theorem chowCohomFixedObjLinearEquiv_apply [HasFiniteBiproducts C]
    [TateMotiveCategory ℚ C] {X : C} (ρ : G →* End X) (p : ℤ)
    (f : chowCohom ℚ (fixedObj ρ) p) :
    (chowCohomFixedObjLinearEquiv ρ p f : X ⟶ tateObj ℚ p) = fixedObjProj ρ ≫ f := rfl

/-- Induced morphism `fixedObj ρX ⟶ fixedObj ρY` from `f : X ⟶ Y`. -/
noncomputable def fixedObjMap {X Y : C} {ρX : G →* End X} {ρY : G →* End Y} (f : X ⟶ Y) :
    fixedObj ρX ⟶ fixedObj ρY := fixedObjIncl ρX ≫ f ≫ fixedObjProj ρY

/-- Definitional formula for `CategoryTheory.fixedObjMap`. -/
theorem fixedObjMap_def {X Y : C} {ρX : G →* End X} {ρY : G →* End Y} (f : X ⟶ Y) :
    fixedObjMap (ρX := ρX) (ρY := ρY) f = fixedObjIncl ρX ≫ f ≫ fixedObjProj ρY := rfl

/-- An equivariant isomorphism `X ≅ Y` induces `fixedObj ρX ≅ fixedObj ρY`. -/
noncomputable def fixedObjIsoOfEquivariantIso {X Y : C} {ρX : G →* End X} {ρY : G →* End Y}
    (e : X ≅ Y) (he : ∀ g : G, e.hom ≫ (ρY g).asHom = (ρX g).asHom ≫ e.hom) :
    fixedObj ρX ≅ fixedObj ρY where
  hom := fixedObjMap e.hom; inv := fixedObjMap e.inv
  hom_inv_id := by
    simp only [fixedObjMap_def, Category.assoc]
    rw [← Category.assoc (fixedObjProj ρY), fixedObjProj_comp_incl, ← Category.assoc e.hom,
      reynoldsProjector_naturality e.hom he, Category.assoc, Iso.hom_inv_id_assoc,
      ← Category.assoc, fixedObjIncl_comp_reynoldsProjector, fixedObjIncl_comp_proj]
  inv_hom_id := by
    have hnat := reynoldsProjector_naturality e.inv fun g ↦ by
      simpa [Category.assoc] using congrArg (fun u ↦ e.inv ≫ u ≫ e.inv) (he g).symm
    simp only [fixedObjMap_def, Category.assoc]
    rw [← Category.assoc (fixedObjProj ρX), fixedObjProj_comp_incl, ← Category.assoc e.inv,
      hnat, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
      fixedObjIncl_comp_reynoldsProjector, fixedObjIncl_comp_proj]

/-- Binary biproduct compatibility: `(X₁ ⊞ X₂)^G ≅ X₁^G ⊞ X₂^G`. -/
noncomputable def fixedObjBiprodIso [HasBinaryBiproducts C] {X₁ X₂ : C}
    (ρ₁ : G →* End X₁) (ρ₂ : G →* End X₂) :
    fixedObj (biprodAction ρ₁ ρ₂) ≅ fixedObj ρ₁ ⊞ fixedObj ρ₂ :=
  isoOfSplitIdempotent (fixedObjIncl _) (fixedObjProj _) (fixedObjIncl_comp_proj _)
    (fixedObjProj_comp_incl _) (biprod.map (fixedObjIncl ρ₁) (fixedObjIncl ρ₂))
    (biprod.map (fixedObjProj ρ₁) (fixedObjProj ρ₂)) (by ext <;> simp) (by
      have hbip : reynoldsProjector (biprodAction ρ₁ ρ₂) =
          biprod.map (reynoldsProjector ρ₁) (reynoldsProjector ρ₂) := by
        apply biprod.hom_ext <;> apply biprod.hom_ext' <;>
          simp [reynoldsProjector_def, Preadditive.comp_sum, Preadditive.sum_comp]
      rw [hbip]; ext <;> simp)

/-- Restricted `K`-action on `fixedObj (ρ.comp (inl H K))` induced by an action of `H × K`. -/
noncomputable def fixedObjRestrAction {H K : Type*} [Group H] [Fintype H] [Group K]
    {X : C} (ρ : H × K →* End X) : K →* End (fixedObj (ρ.comp (MonoidHom.inl H K))) where
  toFun k := End.of (fixedObjIncl (ρ.comp (MonoidHom.inl H K)) ≫
    (ρ (1, k)).asHom ≫ fixedObjProj (ρ.comp (MonoidHom.inl H K)))
  map_one' := by ext; simp [show ((1, (1 : K)) : H × K) = 1 from rfl]
  map_mul' k₁ k₂ := by
    have hcomm := (reynoldsProjector_naturality (ρX := ρ.comp (MonoidHom.inl H K))
      (ρY := ρ.comp (MonoidHom.inl H K)) (ρ (1, k₁)).asHom fun _ ↦ by
        simp [← End.mul_asHom, ← map_mul]).symm
    ext; simp only [End.mul_asHom, Category.assoc]
    rw [← Category.assoc (fixedObjProj _), fixedObjProj_comp_incl,
      ← Category.assoc (reynoldsProjector _), hcomm, Category.assoc,
      reynoldsProjector_comp_fixedObjProj, ← Category.assoc (ρ (1, k₂)).asHom,
      ← End.mul_asHom, ← map_mul, Prod.mk_mul_mk, one_mul]

/-- Evaluation of `CategoryTheory.fixedObjRestrAction`. -/
@[simp, grind =] theorem fixedObjRestrAction_apply_asHom {H K : Type*} [Group H] [Fintype H]
    [Group K] {X : C} (ρ : H × K →* End X) (k : K) :
    (fixedObjRestrAction ρ k).asHom = fixedObjIncl (ρ.comp (MonoidHom.inl H K)) ≫
      (ρ (1, k)).asHom ≫ fixedObjProj (ρ.comp (MonoidHom.inl H K)) := rfl

/-- Direct-product tower isomorphism `(X^H)^K ≅ X^{H × K}` for an action of `H × K`. -/
noncomputable def fixedObjProdIso {H K : Type*} [Group H] [Fintype H] [Group K] [Fintype K]
    {X : C} (ρ : H × K →* End X) : fixedObj (fixedObjRestrAction ρ) ≅ fixedObj ρ := by
  have hcomm (k : K) : reynoldsProjector (ρ.comp (MonoidHom.inl H K)) ≫ (ρ (1, k)).asHom ≫
      reynoldsProjector (ρ.comp (MonoidHom.inl H K)) =
      ((Fintype.card H : ℚ)⁻¹) • ∑ h : H, (ρ (h, k)).asHom := by
    have hnat := reynoldsProjector_naturality (ρX := ρ.comp (MonoidHom.inl H K))
      (ρY := ρ.comp (MonoidHom.inl H K)) (ρ (1, k)).asHom fun _ ↦ by
        simp [← End.mul_asHom, ← map_mul]
    rw [hnat, ← Category.assoc, reynoldsProjector_idem, reynoldsProjector_def, Linear.smul_comp,
      Preadditive.sum_comp]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by simp [← End.mul_asHom, ← map_mul])
  refine isoOfSplitIdempotent
    (fixedObjIncl (fixedObjRestrAction ρ) ≫ fixedObjIncl (ρ.comp (MonoidHom.inl H K)))
    (fixedObjProj (ρ.comp (MonoidHom.inl H K)) ≫ fixedObjProj (fixedObjRestrAction ρ)) (by simp)
    (by
      rw [Category.assoc, ← Category.assoc (fixedObjProj (fixedObjRestrAction ρ)),
        fixedObjProj_comp_incl]
      simp only [reynoldsProjector_def, fixedObjRestrAction_apply_asHom, Linear.comp_smul,
        Linear.smul_comp, Preadditive.comp_sum, Preadditive.sum_comp]
      rw [Finset.sum_congr rfl fun k _ ↦ by simpa [Category.assoc] using hcomm k]
      simp_rw [← Finset.smul_sum, smul_smul]
      rw [Fintype.card_prod, Nat.cast_mul, mul_inv, mul_comm, ← Fintype.sum_prod_type']
      exact congrArg _ (Fintype.sum_equiv (Equiv.prodComm K H) _ _ fun _ ↦ rfl))
    (fixedObjIncl ρ) (fixedObjProj ρ) (fixedObjIncl_comp_proj ρ) (fixedObjProj_comp_incl ρ)

/-- Transporting a group action along a group isomorphism preserves `fixedObj`. -/
noncomputable def fixedObjMulEquivIso {G' : Type*} [Group G'] [Fintype G']
    (e : G' ≃* G) {X : C} (ρ : G →* End X) :
    fixedObj (ρ.comp e.toMonoidHom) ≅ fixedObj ρ :=
  isoOfSplitIdempotent (fixedObjIncl _) (fixedObjProj _) (fixedObjIncl_comp_proj _)
    (fixedObjProj_comp_incl _) (fixedObjIncl ρ) (fixedObjProj ρ) (fixedObjIncl_comp_proj _) (by
      rw [fixedObjProj_comp_incl, reynoldsProjector_def, reynoldsProjector_def,
        Fintype.card_congr e.toEquiv]
      exact congrArg _ (Fintype.sum_equiv e.toEquiv (fun g ↦ (ρ (e g)).asHom)
        (fun g ↦ (ρ g).asHom) fun _ ↦ rfl).symm)

/-- If some group element acts by `-𝟙 X`, then `fixedObj ρ` is a zero object. -/
theorem isZero_fixedObj_of_exists_neg_id {X : C} {ρ : G →* End X}
    (hneg : ∃ g : G, (ρ g).asHom = -𝟙 X) : IsZero (fixedObj ρ) := by
  rw [IsZero.iff_id_eq_zero, ← fixedObjIncl_comp_proj ρ,
    ← reynoldsProjector_comp_fixedObjProj ρ, reynoldsProjector_eq_zero_of_exists_neg_id hneg,
    zero_comp, comp_zero]

section Monoidal
variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℚ C]

/-- When `G` acts trivially on `X`, `(X ⊗ Y)^G ≅ X ⊗ Y^G`. -/
noncomputable def fixedObjTensorIsoOfTrivialLeft {X Y : C}
    {ρX : G →* End X} (hX : ∀ g : G, ρX g = 1) (ρY : G →* End Y) :
    fixedObj (tensorAction ρX ρY) ≅ X ⊗ fixedObj ρY :=
  isoOfSplitIdempotent (fixedObjIncl _) (fixedObjProj _) (fixedObjIncl_comp_proj _)
    (fixedObjProj_comp_incl _) (X ◁ fixedObjIncl ρY) (X ◁ fixedObjProj ρY)
    (by rw [← MonoidalCategory.whiskerLeft_comp, fixedObjIncl_comp_proj,
      MonoidalCategory.whiskerLeft_id])
    (by rw [← MonoidalCategory.whiskerLeft_comp, fixedObjProj_comp_incl,
      reynoldsProjector_tensorAction_of_trivialLeft hX ρY])

/-- If `G` acts trivially on `X` and `reynoldsProjector ρY = 0`, `fixedObj (tensorAction ρX ρY)`
is zero. -/
theorem isZero_fixedObj_tensorAction_of_trivialLeft {X Y : C} {ρX : G →* End X}
    (hX : ∀ g : G, ρX g = 1) {ρY : G →* End Y} (hY : reynoldsProjector ρY = 0) :
    IsZero (fixedObj (tensorAction ρX ρY)) := by
  refine IsZero.of_iso ?_ (fixedObjTensorIsoOfTrivialLeft hX ρY)
  rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.whiskerLeft_id, ← fixedObjIncl_comp_proj ρY,
    ← reynoldsProjector_comp_fixedObjProj ρY, hY, zero_comp, comp_zero,
    MonoidalPreadditive.whiskerLeft_zero]

end Monoidal
end Splitting
end ReynoldsAndFixedObj

/-! ### Part 2: Galois Descent for `ℚ`-Linear Idempotent-Complete Categories -/

section GaloisDescent

/-- A `ℚ`-linear functor `F : C ⥤ D` satisfies *`G`-Galois descent* if it carries
`action : G →* Aut F`, is faithful, and its image is the `G`-invariant morphisms in `D`. -/
class IsGaloisDescentFunctor {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
    [Preadditive C] [Preadditive D] [Linear ℚ C] [Linear ℚ D]
    (F : C ⥤ D) [F.Additive] [F.Linear ℚ] (G : Type*) [Group G] where
  /-- Natural automorphisms of `F` realizing the `G`-action. -/
  action : G →* Aut F
  /-- Faithfulness of `F` on morphisms. -/
  map_injective : ∀ {X Y : C}, Function.Injective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y))
  /-- Every `G`-invariant morphism `F.obj X ⟶ F.obj Y` descends to `X ⟶ Y`. -/
  exists_preimage_of_invariant : ∀ {X Y : C} (α : F.obj X ⟶ F.obj Y),
    (∀ g : G, (action g).asIso.hom.app X ≫ α = α ≫ (action g).asIso.hom.app Y) →
    ∃ f : X ⟶ Y, F.map f = α

section DescentAPI
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Preadditive C] [Preadditive D] [Linear ℚ C] [Linear ℚ D]
  (F : C ⥤ D) [F.Additive] [F.Linear ℚ]

/-- Every Galois descent functor is faithful. -/
theorem IsGaloisDescentFunctor.faithful (G : Type*) [Group G] [IsGaloisDescentFunctor F G] :
    F.Faithful where
  map_injective h := IsGaloisDescentFunctor.map_injective (F := F) (G := G) h

section WithG
variable (G : Type*) [Group G] [IsGaloisDescentFunctor F G]

/-- The `ℚ`-submodule of `G`-invariant morphisms `F.obj X ⟶ F.obj Y`. -/
def galoisInvariantHom (X Y : C) : Submodule ℚ (F.obj X ⟶ F.obj Y) where
  carrier := {α : F.obj X ⟶ F.obj Y | ∀ g : G,
    (IsGaloisDescentFunctor.action (F := F) g).asIso.hom.app X ≫ α =
      α ≫ (IsGaloisDescentFunctor.action (F := F) g).asIso.hom.app Y}
  zero_mem' _ := by simp
  add_mem' hα hβ g := by simp only [Preadditive.comp_add, Preadditive.add_comp, hα g, hβ g]
  smul_mem' _ _ hα g := by simp only [Linear.comp_smul, Linear.smul_comp, hα g]

/-- Definitional formula for `CategoryTheory.galoisInvariantHom`. -/
theorem galoisInvariantHom_def (X Y : C) :
    (galoisInvariantHom F G X Y : Set (F.obj X ⟶ F.obj Y)) =
      {α | ∀ g : G, (IsGaloisDescentFunctor.action (F := F) g).asIso.hom.app X ≫ α =
        α ≫ (IsGaloisDescentFunctor.action (F := F) g).asIso.hom.app Y} := rfl

/-- Membership characterization for `CategoryTheory.galoisInvariantHom`. -/
@[simp, grind =] theorem mem_galoisInvariantHom_iff (X Y : C) (α : F.obj X ⟶ F.obj Y) :
    α ∈ galoisInvariantHom F G X Y ↔
      ∀ g : G, (IsGaloisDescentFunctor.action (F := F) g).asIso.hom.app X ≫ α =
        α ≫ (IsGaloisDescentFunctor.action (F := F) g).asIso.hom.app Y := Iff.rfl

/-- `ℚ`-linear isomorphism `(X ⟶ Y) ≃ₗ[ℚ] galoisInvariantHom F G X Y` induced by `F`. -/
noncomputable def galoisMapLinearEquiv (X Y : C) :
    (X ⟶ Y) ≃ₗ[ℚ] galoisInvariantHom F G X Y :=
  LinearEquiv.ofBijective
    ({ toFun := fun f ↦ ⟨F.map f,
         fun g ↦ ((IsGaloisDescentFunctor.action (F := F) g).asIso.hom.naturality f).symm⟩
       map_add' := fun _ _ ↦ Subtype.ext F.map_add
       map_smul' := fun _ _ ↦ Subtype.ext (by simp [F.map_smul]) } :
      (X ⟶ Y) →ₗ[ℚ] galoisInvariantHom F G X Y)
    ⟨fun _ _ h ↦
        IsGaloisDescentFunctor.map_injective (F := F) (G := G) (congrArg Subtype.val h),
     fun ⟨α, hα⟩ ↦ (IsGaloisDescentFunctor.exists_preimage_of_invariant
        (F := F) (G := G) α hα).imp fun _ hf ↦ Subtype.ext hf⟩

/-- Evaluation of `CategoryTheory.galoisMapLinearEquiv`. -/
@[simp, grind =] theorem galoisMapLinearEquiv_apply (X Y : C) (f : X ⟶ Y) :
    (galoisMapLinearEquiv F G X Y f : F.obj X ⟶ F.obj Y) = F.map f := rfl

/-- Mapping the inverse of `galoisMapLinearEquiv` back through `F` recovers `α`. -/
@[simp, grind =] theorem map_galoisMapLinearEquiv_symm (X Y : C)
    (α : galoisInvariantHom F G X Y) :
    F.map ((galoisMapLinearEquiv F G X Y).symm α) = α.1 :=
  congrArg Subtype.val ((galoisMapLinearEquiv F G X Y).apply_symm_apply α)
end WithG

variable {F}

/-- A Galois descent functor reflects isomorphisms (`IsIso (F.map f) → IsIso f`). -/
theorem isIso_of_map_isIso (G : Type*) [Group G] [IsGaloisDescentFunctor F G]
    {X Y : C} (f : X ⟶ Y) [IsIso (F.map f)] : IsIso f := by
  have hinv : inv (F.map f) ∈ galoisInvariantHom F G Y X := fun g ↦ by
    simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id, IsIso.inv_hom_id_assoc] using
      congrArg (fun u ↦ inv (F.map f) ≫ u ≫ inv (F.map f))
        ((IsGaloisDescentFunctor.action (F := F) g).asIso.hom.naturality f)
  let k : Y ⟶ X := (galoisMapLinearEquiv F G Y X).symm ⟨inv (F.map f), hinv⟩
  have hk : F.map k = inv (F.map f) :=
    map_galoisMapLinearEquiv_symm F G Y X ⟨inv (F.map f), hinv⟩
  exact ⟨k, IsGaloisDescentFunctor.map_injective (F := F) (G := G) (by simp [hk]),
    IsGaloisDescentFunctor.map_injective (F := F) (G := G) (by simp [hk])⟩

variable {G : Type*} [Group G] [IsGaloisDescentFunctor F G]

/-- Any `G`-equivariant iso `φ : F.obj X ≅ F.obj Y` descends to `X ≅ Y`. -/
noncomputable def isoOfEquivariantIso {X Y : C} (φ : F.obj X ≅ F.obj Y)
    (hφ : φ.hom ∈ galoisInvariantHom F G X Y) : X ≅ Y :=
  have hinv : φ.inv ∈ galoisInvariantHom F G Y X := fun g ↦ by
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] using
      congrArg (fun u ↦ φ.inv ≫ u ≫ φ.inv) (hφ g).symm
  ⟨(galoisMapLinearEquiv F G X Y).symm ⟨φ.hom, hφ⟩,
   (galoisMapLinearEquiv F G Y X).symm ⟨φ.inv, hinv⟩,
   IsGaloisDescentFunctor.map_injective (F := F) (G := G) (by simp),
   IsGaloisDescentFunctor.map_injective (F := F) (G := G) (by simp)⟩

/-- Underlying image of `isoOfEquivariantIso`. -/
@[simp, grind =] theorem mapIso_isoOfEquivariantIso {X Y : C} (φ : F.obj X ≅ F.obj Y)
    (hφ : φ.hom ∈ galoisInvariantHom F G X Y) :
    F.mapIso (isoOfEquivariantIso φ hφ) = φ := by
  ext; exact map_galoisMapLinearEquiv_symm F G X Y ⟨φ.hom, hφ⟩

/-- Uniqueness and existence of Galois descent for `G`-equivariant isomorphisms. -/
theorem existsUnique_isoOfEquivariantIso {X Y : C} (φ : F.obj X ≅ F.obj Y)
    (hφ : φ.hom ∈ galoisInvariantHom F G X Y) : ∃! ψ : X ≅ Y, F.mapIso ψ = φ :=
  ⟨isoOfEquivariantIso φ hφ, mapIso_isoOfEquivariantIso φ hφ, fun _ hψ ↦
    Iso.ext <| IsGaloisDescentFunctor.map_injective (F := F) (G := G) <| by
      rw [← mapIso_isoOfEquivariantIso φ hφ] at hψ; exact congrArg Iso.hom hψ⟩

/-- Every `G`-invariant idempotent `e : F.obj X ⟶ F.obj X` descends uniquely to `e₀`. -/
theorem existsUnique_idempotent_descent {X : C} (e : F.obj X ⟶ F.obj X)
    (hidem : e ≫ e = e) (he : e ∈ galoisInvariantHom F G X X) :
    ∃! e₀ : X ⟶ X, e₀ ≫ e₀ = e₀ ∧ F.map e₀ = e := by
  let e₀ := (galoisMapLinearEquiv F G X X).symm ⟨e, he⟩
  have he₀ := map_galoisMapLinearEquiv_symm F G X X ⟨e, he⟩
  refine ⟨e₀, ⟨IsGaloisDescentFunctor.map_injective (F := F) (G := G)
      (by rw [F.map_comp, he₀, hidem]), he₀⟩, fun _ ⟨_, he₁⟩ ↦
    IsGaloisDescentFunctor.map_injective (F := F) (G := G) (he₁.trans he₀.symm)⟩

/-- Any splitting of a descended idempotent `e₀` maps under `F` to an equivariant splitting. -/
theorem idempotent_descent_splitting {X Y : C} (e : F.obj X ⟶ F.obj X) (e₀ : X ⟶ X)
    (he₀ : F.map e₀ = e) (i : Y ⟶ X) (p : X ⟶ Y)
    (hip : i ≫ p = 𝟙 Y) (hpi : p ≫ i = e₀) :
    F.map i ≫ F.map p = 𝟙 (F.obj Y) ∧ F.map p ≫ F.map i = e ∧
      F.map i ∈ galoisInvariantHom F G Y X ∧ F.map p ∈ galoisInvariantHom F G X Y :=
  ⟨by rw [← F.map_comp, hip, F.map_id], by rw [← F.map_comp, hpi, he₀],
   fun g ↦ ((IsGaloisDescentFunctor.action (F := F) g).asIso.hom.naturality i).symm,
   fun g ↦ ((IsGaloisDescentFunctor.action (F := F) g).asIso.hom.naturality p).symm⟩

/-- A `G`-invariant complete mutually orthogonal projector family on `F.obj X` descends
uniquely. -/
theorem existsUnique_directSum_descent {I : Type*} [Fintype I] {X : C}
    (p : I → (F.obj X ⟶ F.obj X))
    (hp : PaperLib.CategoryTheory.IsCompleteOrthogonalProjectors p)
    (hinv : ∀ i : I, p i ∈ galoisInvariantHom F G X X) :
    ∃! p₀ : I → (X ⟶ X),
      PaperLib.CategoryTheory.IsCompleteOrthogonalProjectors p₀ ∧
        ∀ i : I, F.map (p₀ i) = p i := by
  let p₀ i := (galoisMapLinearEquiv F G X X).symm ⟨p i, hinv i⟩
  have hp₀ (i : I) : F.map (p₀ i) = p i :=
    map_galoisMapLinearEquiv_symm F G X X ⟨p i, hinv i⟩
  refine ⟨p₀, ⟨⟨fun i ↦ IsGaloisDescentFunctor.map_injective (F := F) (G := G)
      (by simp [hp₀, hp.idem]),
    fun i j hij ↦ IsGaloisDescentFunctor.map_injective (F := F) (G := G)
      (by simp [hp₀, hp.comp_of_ne hij]),
    IsGaloisDescentFunctor.map_injective (F := F) (G := G)
      (by rw [F.map_sum]; simp [hp₀, hp.sum_eq_id])⟩, hp₀⟩,
    fun q ⟨_, hq⟩ ↦ funext fun i ↦
      IsGaloisDescentFunctor.map_injective (F := F) (G := G) (by rw [hq i, hp₀ i])⟩

end DescentAPI
end GaloisDescent

/-! ### Part 3: Artin Motives and `FDRep ℚ G` -/

section ArtinMotives
section UnitBiprod
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℚ C]

private lemma scalarUnit_ne_zero {U : C} (eU : (U ⟶ U) ≃ₗ[ℚ] ℚ) :
    eU (𝟙 U) ≠ 0 := fun h0 ↦ by
  have hid : (𝟙 U : U ⟶ U) = 0 := eU.injective (by simpa using h0)
  have hsub : ∀ f : U ⟶ U, f = 0 := fun f ↦ by rw [← Category.comp_id f, hid, comp_zero]
  exact one_ne_zero (α := ℚ) (by simpa [hsub (eU.symm 1)] using (eU.apply_symm_apply 1).symm)

/-- Canonical `ℚ`-linear isomorphism `ℚ ≃ₗ[ℚ] (U ⟶ U)` sending `q ↦ q • 𝟙 U`. -/
noncomputable def scalarUnitEquiv (U : C) (eU : (U ⟶ U) ≃ₗ[ℚ] ℚ) :
    ℚ ≃ₗ[ℚ] (U ⟶ U) where
  toFun q := q • 𝟙 U; invFun x := (eU (𝟙 U))⁻¹ * eU x
  left_inv q := by
    simp only [map_smul, smul_eq_mul]
    rw [mul_comm _ (q * _), mul_assoc, mul_inv_cancel₀ (scalarUnit_ne_zero eU), mul_one]
  right_inv x := eU.injective <| by
    simp only [map_smul, smul_eq_mul]
    rw [mul_comm _ (eU (𝟙 U)), ← mul_assoc, mul_inv_cancel₀ (scalarUnit_ne_zero eU), one_mul]
  map_add' _ _ := add_smul _ _ _; map_smul' _ _ := smul_assoc _ _ _

/-- Evaluation of `CategoryTheory.scalarUnitEquiv`. -/
@[simp, grind =] theorem scalarUnitEquiv_apply (U : C) (eU : (U ⟶ U) ≃ₗ[ℚ] ℚ) (q : ℚ) :
    scalarUnitEquiv U eU q = q • 𝟙 U := rfl

variable [HasFiniteBiproducts C]

variable (C) in
/-- Fully faithful `ℚ`-linear functor `FGModuleCat.{0} ℚ ⥤ C` sending `V` to `U^⊕(finrank V)`. -/
noncomputable def unitBiprodFunctor (U : C) : FGModuleCat.{0} ℚ ⥤ C where
  obj V := ⨁ fun _ : Fin (Module.finrank ℚ V) ↦ U
  map {V W} f := biproduct.matrix fun i j ↦
    (LinearMap.toMatrix (Module.finBasis ℚ V) (Module.finBasis ℚ W) f.hom.hom j i) • 𝟙 U
  map_id V := by
    apply biproduct.hom_ext; intro j; apply biproduct.hom_ext'; intro i
    rw [← Category.assoc, biproduct.ι_matrix, biproduct.lift_π, Category.id_comp, biproduct.ι_π]
    simp only [FGModuleCat.hom_hom_id, LinearMap.toMatrix_id, Matrix.one_apply,
      eq_comm (a := j) (b := i)]; split_ifs <;> simp
  map_comp {X Y Z} f g := by
    apply biproduct.hom_ext; intro k; apply biproduct.hom_ext'; intro i
    rw [← Category.assoc, biproduct.ι_matrix, biproduct.lift_π, Category.assoc,
      biproduct.matrix_π, ← Category.assoc, biproduct.ι_matrix, biproduct.lift_desc]
    simp [LinearMap.toMatrix_comp _ (Module.finBasis ℚ Y), Matrix.mul_apply,
      Finset.sum_smul, smul_smul]

/-- Object action of `CategoryTheory.unitBiprodFunctor`. -/
@[simp, grind =] theorem unitBiprodFunctor_obj (U : C) (V : FGModuleCat.{0} ℚ) :
    (unitBiprodFunctor C U).obj V = ⨁ fun _ : Fin (Module.finrank ℚ V) ↦ U := rfl

/-- `CategoryTheory.unitBiprodFunctor` is additive. -/
instance instAdditiveUnitBiprodFunctor (U : C) : (unitBiprodFunctor C U).Additive where
  map_add {V W f g} := by
    let M₁ : (⨁ fun _ : Fin (Module.finrank ℚ V) ↦ U) ⟶
        (⨁ fun _ : Fin (Module.finrank ℚ W) ↦ U) := (unitBiprodFunctor C U).map f
    let M₂ : (⨁ fun _ : Fin (Module.finrank ℚ V) ↦ U) ⟶
        (⨁ fun _ : Fin (Module.finrank ℚ W) ↦ U) := (unitBiprodFunctor C U).map g
    change (unitBiprodFunctor C U).map (f + g) = M₁ + M₂; dsimp only [M₁, M₂, unitBiprodFunctor]
    apply biproduct.hom_ext; intro j; apply biproduct.hom_ext'; intro i
    conv_lhs => rw [← Category.assoc, biproduct.ι_matrix, biproduct.lift_π]
    conv_rhs => rw [Preadditive.add_comp, Preadditive.comp_add, ← Category.assoc,
      biproduct.ι_matrix, biproduct.lift_π, ← Category.assoc, biproduct.ι_matrix, biproduct.lift_π]
    change (LinearMap.toMatrix (Module.finBasis ℚ V) (Module.finBasis ℚ W)
      (f.hom.hom + g.hom.hom) j i) • 𝟙 U = _; simp [map_add, add_smul]

/-- `CategoryTheory.unitBiprodFunctor` is `ℚ`-linear. -/
instance instLinearUnitBiprodFunctor (U : C) : (unitBiprodFunctor C U).Linear ℚ where
  map_smul {V W f q} := by
    let M₁ : (⨁ fun _ : Fin (Module.finrank ℚ V) ↦ U) ⟶
        (⨁ fun _ : Fin (Module.finrank ℚ W) ↦ U) := (unitBiprodFunctor C U).map f
    change (unitBiprodFunctor C U).map (q • f) = q • M₁; dsimp only [M₁, unitBiprodFunctor]
    apply biproduct.hom_ext; intro j; apply biproduct.hom_ext'; intro i
    conv_lhs => rw [← Category.assoc, biproduct.ι_matrix, biproduct.lift_π]
    conv_rhs => rw [Linear.smul_comp, Linear.comp_smul, ← Category.assoc,
      biproduct.ι_matrix, biproduct.lift_π]
    change (LinearMap.toMatrix (Module.finBasis ℚ V) (Module.finBasis ℚ W)
      (q • f.hom.hom) j i) • 𝟙 U = _; simp [map_smul, smul_smul]

/-- `CategoryTheory.unitBiprodFunctor C U` is fully faithful when `(U ⟶ U) ≃ₗ[ℚ] ℚ`. -/
noncomputable def fullyFaithfulUnitBiprodFunctor (U : C) (eU : (U ⟶ U) ≃ₗ[ℚ] ℚ) :
    (unitBiprodFunctor C U).FullyFaithful where
  preimage {V W} φ := FGModuleCat.ofHom <|
    (LinearMap.toMatrix (Module.finBasis ℚ V) (Module.finBasis ℚ W)).symm
      (Matrix.of fun j i ↦ (scalarUnitEquiv U eU).symm (biproduct.components φ i j))
  map_preimage {V W} φ := by
    dsimp only [unitBiprodFunctor]; apply biproduct.hom_ext; intro j; apply biproduct.hom_ext'
    intro i; rw [← Category.assoc, biproduct.ι_matrix, biproduct.lift_π]
    change (LinearMap.toMatrix (Module.finBasis ℚ V) (Module.finBasis ℚ W)
      ((LinearMap.toMatrix _ _).symm _) j i) • 𝟙 U = biproduct.components φ i j
    rw [LinearEquiv.apply_symm_apply]
    exact (scalarUnitEquiv U eU).apply_symm_apply (biproduct.components φ i j)
  preimage_map {V W} f := by
    apply FGModuleCat.hom_ext
    apply (LinearMap.toMatrix (Module.finBasis ℚ V) (Module.finBasis ℚ W)).injective
    ext j i; dsimp only [unitBiprodFunctor]
    change (LinearMap.toMatrix (Module.finBasis ℚ V) (Module.finBasis ℚ W)
      ((LinearMap.toMatrix _ _).symm _) j i) = _
    rw [LinearEquiv.apply_symm_apply, Matrix.of_apply, biproduct.matrix_components]
    exact (scalarUnitEquiv U eU).left_inv _

variable (C) in
/-- Functor `FDRep ℚ G ⥤ Action C G` induced by `unitBiprodFunctor C U`. -/
noncomputable def actionOnUnitBiprodFunctor (G : Type*) [Group G] (U : C) :
    FDRep.{0} ℚ G ⥤ Action C G := (unitBiprodFunctor C U).mapAction G

/-- When `(U ⟶ U) ≃ₗ[ℚ] ℚ`, `actionOnUnitBiprodFunctor` is fully faithful. -/
noncomputable def fullyFaithfulActionOnUnitBiprodFunctor (G : Type*) [Group G] (U : C)
    (eU : (U ⟶ U) ≃ₗ[ℚ] ℚ) : (actionOnUnitBiprodFunctor C G U).FullyFaithful :=
  (fullyFaithfulUnitBiprodFunctor U eU).mapAction G

/-- Hom-invariants for a `G`-representation realized via `actionOnUnitBiprodFunctor` match
`G`-equivariant maps from `ℚ` in `FDRep ℚ G`. -/
noncomputable def homInvariantsActionOnUnitBiprodEquiv (G : Type*) [Group G]
    (U : C) (eU : (U ⟶ U) ≃ₗ[ℚ] ℚ) (V : FDRep.{0} ℚ G) :
    (Action.trivial (G := G) (FGModuleCat.of ℚ ℚ) ⟶ V) ≃ₗ[ℚ]
      homInvariants ((actionOnUnitBiprodFunctor C G U).obj V).ρ U :=
  let eU0 : U ≅ (unitBiprodFunctor C U).obj (FGModuleCat.of ℚ ℚ) :=
    (biproductUniqueIso fun _ : Fin 1 ↦ U).symm ≪≫
      eqToIso (congrArg (fun n ↦ ⨁ fun _ : Fin n ↦ U) (Module.finrank_self ℚ).symm)
  let e : ((FGModuleCat.of ℚ ℚ) ⟶ V.V) ≃ₗ[ℚ] (U ⟶ (unitBiprodFunctor C U).obj V.V) :=
    { toFun := fun f ↦ eU0.hom ≫ (unitBiprodFunctor C U).map f
      invFun := fun f ↦ (fullyFaithfulUnitBiprodFunctor U eU).preimage (eU0.inv ≫ f)
      left_inv := fun _ ↦ by
        dsimp only; rw [Iso.inv_hom_id_assoc, (fullyFaithfulUnitBiprodFunctor U eU).preimage_map]
      right_inv := fun _ ↦ by
        dsimp only; rw [(fullyFaithfulUnitBiprodFunctor U eU).map_preimage, Iso.hom_inv_id_assoc]
      map_add' := fun _ _ ↦ by rw [(unitBiprodFunctor C U).map_add, Preadditive.comp_add]
      map_smul' := fun _ _ ↦ by rw [(unitBiprodFunctor C U).map_smul, Linear.comp_smul]; rfl }
  have he (f : (FGModuleCat.of ℚ ℚ) ⟶ V.V) :
      (∀ g : G, (Action.ρ (Action.trivial (G := G) (FGModuleCat.of ℚ ℚ)) g).asHom ≫ f =
          f ≫ (Action.ρ V g).asHom) ↔
        ∀ g : G, (e f : U ⟶ ((actionOnUnitBiprodFunctor C G U).obj V).V) ≫
          (((actionOnUnitBiprodFunctor C G U).obj V).ρ g).asHom = e f := by
    simp only [Action.trivial_ρ]; refine forall_congr' fun g ↦ ?_
    change (f = f ≫ (Action.ρ V g).asHom) ↔ (eU0.hom ≫ (unitBiprodFunctor C U).map f) ≫
      (unitBiprodFunctor C U).map (Action.ρ V g).asHom = eU0.hom ≫ (unitBiprodFunctor C U).map f
    rw [Category.assoc, ← (unitBiprodFunctor C U).map_comp]
    refine ⟨fun hg ↦ by rw [← hg], fun hg ↦ (fullyFaithfulUnitBiprodFunctor U eU).map_injective ?_⟩
    have hg' := congrArg (eU0.inv ≫ ·) hg.symm
    rw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc] at hg'
    exact hg'
  { toFun := fun f ↦ ⟨e f.hom, (he f.hom).mp f.comm⟩
    invFun := fun φ ↦ let v : U ⟶ (unitBiprodFunctor C U).obj V.V := φ.1
      ⟨e.symm v, (he (e.symm v)).mpr fun g ↦ by
        have hv : (e (e.symm v) : U ⟶ ((actionOnUnitBiprodFunctor C G U).obj V).V) = φ.1 :=
          e.apply_symm_apply v
        rw [hv]; exact φ.2 g⟩
    left_inv := fun f ↦ by ext1; exact e.left_inv f.hom
    right_inv := fun φ ↦ Subtype.ext (e.right_inv (φ.1 : U ⟶ (unitBiprodFunctor C U).obj V.V))
    map_add' := fun _ _ ↦ Subtype.ext (e.map_add _ _)
    map_smul' := fun _ _ ↦ Subtype.ext (e.map_smul _ _) }

end UnitBiprod

section TrivializedArtin
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{0} D]
  [Preadditive D] [HasFiniteBiproducts D]

/-- An object `M : C` is *`F`-trivialized* relative to `U : C` if `F.obj M ≅ (F.obj U)^⊕n`. -/
def IsTrivializedBy (F : C ⥤ D) (U : C) : ObjectProperty C :=
  fun M ↦ ∃ n : ℕ, Nonempty (F.obj M ≅ ⨁ fun _ : Fin n ↦ F.obj U)

/-- Definitional formula for `CategoryTheory.IsTrivializedBy`. -/
theorem isTrivializedBy_def (F : C ⥤ D) (U M : C) :
    IsTrivializedBy F U M = ∃ n : ℕ, Nonempty (F.obj M ≅ ⨁ fun _ : Fin n ↦ F.obj U) := rfl

/-- Characterization of `CategoryTheory.IsTrivializedBy`. -/
@[simp, grind =] theorem isTrivializedBy_iff (F : C ⥤ D) (U M : C) :
    IsTrivializedBy F U M ↔ ∃ n : ℕ, Nonempty (F.obj M ≅ ⨁ fun _ : Fin n ↦ F.obj U) := Iff.rfl

variable [Linear ℚ D]

/-- Hom spaces `(F.obj U ⟶ F.obj M)` are finite-dimensional whenever `IsTrivializedBy F U M`. -/
theorem finite_hom_of_isTrivializedBy (F : C ⥤ D) (U : C)
    (eFU : (F.obj U ⟶ F.obj U) ≃ₗ[ℚ] ℚ) {M : C} (hM : IsTrivializedBy F U M) :
    Module.Finite ℚ (F.obj U ⟶ F.obj M) := by
  obtain ⟨n, ⟨iso⟩⟩ := hM
  exact Module.Finite.equiv (Linear.homCongr ℚ (Iso.refl (F.obj U)) iso ≪≫ₗ
    TauCeti.homToBiproductLinearEquiv ℚ (fun _ : Fin n ↦ F.obj U) (F.obj U) ≪≫ₗ
    LinearEquiv.piCongrRight fun _ ↦ eFU).symm

/-- Precomposition identifies `F.obj M ⟶ F.obj N` with linear maps on `F.obj U ⟶ F.obj -`. -/
theorem fiberFunctor_eval_bijective (F : C ⥤ D) (U : C)
    (eFU : (F.obj U ⟶ F.obj U) ≃ₗ[ℚ] ℚ) {M N : C} (hM : IsTrivializedBy F U M) :
    Function.Bijective (fun (α : F.obj M ⟶ F.obj N) ↦
      ({ toFun := fun v ↦ v ≫ α, map_add' := fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _,
         map_smul' := fun _ _ ↦ Linear.smul_comp _ _ _ _ _ _ } :
        (F.obj U ⟶ F.obj M) →ₗ[ℚ] (F.obj U ⟶ F.obj N))) := by
  obtain ⟨n, ⟨iso⟩⟩ := hM
  let eDom : (F.obj U ⟶ F.obj M) ≃ₗ[ℚ] (Fin n → ℚ) :=
    Linear.homCongr ℚ (Iso.refl (F.obj U)) iso ≪≫ₗ
      TauCeti.homToBiproductLinearEquiv ℚ (fun _ : Fin n ↦ F.obj U) (F.obj U) ≪≫ₗ
      LinearEquiv.piCongrRight fun _ ↦ (scalarUnitEquiv (F.obj U) eFU).symm
  let eHom := Linear.homCongr ℚ iso (Iso.refl (F.obj N)) ≪≫ₗ
    TauCeti.homBiproductLinearEquiv ℚ (fun _ : Fin n ↦ F.obj U) (F.obj N)
  let eLin : ((F.obj U ⟶ F.obj M) →ₗ[ℚ] (F.obj U ⟶ F.obj N)) ≃ₗ[ℚ]
      (Fin n → (F.obj U ⟶ F.obj N)) :=
    { toFun := fun φ i ↦ φ (eDom.symm (Pi.single i 1))
      invFun := fun ψ ↦
        { toFun := fun v ↦ ∑ i : Fin n, eDom v i • ψ i
          map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by simp [mul_smul, Finset.smul_sum] }
      left_inv := fun φ ↦ by
        ext v; have hv : v = ∑ i : Fin n, eDom v i • eDom.symm (Pi.single i 1) := by
          apply eDom.injective; ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hv]
        simp [map_sum, map_smul]
      right_inv := fun _ ↦ by ext _; simp
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have heq : (eLin ∘ fun α : F.obj M ⟶ F.obj N ↦
      ({ toFun := fun v ↦ v ≫ α, map_add' := fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _,
         map_smul' := fun _ _ ↦ Linear.smul_comp _ _ _ _ _ _ } :
        (F.obj U ⟶ F.obj M) →ₗ[ℚ] (F.obj U ⟶ F.obj N))) = eHom := by
    ext α i
    simp only [Function.comp_apply, eLin, eHom, eDom, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, LinearEquiv.trans_apply, LinearEquiv.trans_symm,
      LinearEquiv.piCongrRight_symm, LinearEquiv.piCongrRight_apply, LinearEquiv.symm_symm,
      TauCeti.homToBiproductLinearEquiv_symm_apply, Linear.homCongr_symm_apply, Iso.refl_hom,
      Iso.refl_inv, Category.comp_id, Category.id_comp, Linear.homCongr_apply,
      TauCeti.homBiproductLinearEquiv_apply, Category.assoc]
    have hsingle : (biproduct.lift ((LinearEquiv.piCongrRight fun _ : Fin n ↦
        scalarUnitEquiv (F.obj U) eFU) (Pi.single i 1))) =
        biproduct.ι (fun _ : Fin n ↦ F.obj U) i := by
      apply biproduct.hom_ext; intro j
      simp [Pi.single_apply, biproduct.ι_π, eq_comm (a := j) (b := i)]
    rw [hsingle]
  exact (eLin.bijective.of_comp_iff' _).mp (heq ▸ eHom.bijective)

private noncomputable def finMatHom (F : C ⥤ D) (U : C) {k l : ℕ}
    (L : (Fin k → ℚ) →ₗ[ℚ] (Fin l → ℚ)) :
    (⨁ fun _ : Fin k ↦ F.obj U) ⟶ (⨁ fun _ : Fin l ↦ F.obj U) :=
  biproduct.matrix fun a b ↦ L (Pi.single a 1) b • 𝟙 (F.obj U)

private lemma finMatHom_id (F : C ⥤ D) (U : C) (k : ℕ) :
    finMatHom F U (LinearMap.id : (Fin k → ℚ) →ₗ[ℚ] (Fin k → ℚ)) = 𝟙 _ := by
  dsimp only [finMatHom]; apply biproduct.hom_ext; intro b; apply biproduct.hom_ext'; intro a
  rw [← Category.assoc, biproduct.ι_matrix, biproduct.lift_π, Category.id_comp, biproduct.ι_π]
  simp only [LinearMap.id_apply, Pi.single_apply, eq_comm (a := b) (b := a)]; split_ifs <;> simp

private lemma finMatHom_comp (F : C ⥤ D) (U : C) {k l m : ℕ}
    (L : (Fin k → ℚ) →ₗ[ℚ] (Fin l → ℚ)) (M : (Fin l → ℚ) →ₗ[ℚ] (Fin m → ℚ)) :
    finMatHom F U (M.comp L) = finMatHom F U L ≫ finMatHom F U M := by
  dsimp only [finMatHom]; apply biproduct.hom_ext; intro c; apply biproduct.hom_ext'; intro a
  rw [← Category.assoc, biproduct.ι_matrix, biproduct.lift_π, Category.assoc,
    biproduct.matrix_π, ← Category.assoc, biproduct.ι_matrix, biproduct.lift_desc]
  simp only [LinearMap.comp_apply, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    smul_smul, ← Finset.sum_smul]
  have hL : L (Pi.single a 1) = ∑ b : Fin l, L (Pi.single a 1) b • Pi.single b 1 := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hL, map_sum]
  simp only [map_smul, Finset.sum_apply]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

section ArtinFiber
variable [Preadditive C] [Linear ℚ C]
  (F : C ⥤ D) [F.Additive] [F.Linear ℚ] (G : Type*) [Group G] [IsGaloisDescentFunctor F G]

/-- The `ℚ`-linear fiber functor from `F`-trivialized objects in `C` to `FDRep ℚ G`. -/
noncomputable def artinFiberFunctor (U : C) (eFU : (F.obj U ⟶ F.obj U) ≃ₗ[ℚ] ℚ) :
    (IsTrivializedBy F U).FullSubcategory ⥤ FDRep.{0} ℚ G where
  obj M := @FDRep.of ℚ G _ _ (F.obj U ⟶ F.obj M.obj) _ _
    (finite_hom_of_isTrivializedBy F U eFU M.property)
    { toFun := fun g ↦
        { toFun := fun v ↦ (IsGaloisDescentFunctor.action (F := F) g).asIso.inv.app U ≫ v ≫
            (IsGaloisDescentFunctor.action (F := F) g).asIso.hom.app M.obj
          map_add' := fun _ _ ↦ by simp only [Preadditive.add_comp, Preadditive.comp_add]
          map_smul' := fun _ _ ↦ by
            simp only [Linear.smul_comp, Linear.comp_smul, RingHom.id_apply] }
      map_one' := by ext v; simp
      map_mul' := fun _ _ ↦ by
        ext v; rw [mul_apply_eq_comp]
        simp only [map_mul, Aut.mul_asIso, Iso.trans_inv, Iso.trans_hom, NatTrans.comp_app,
          LinearMap.coe_mk, AddHom.coe_mk, Category.assoc] }
  map {M N} f :=
    { hom := @FGModuleCat.ofHom ℚ _ (F.obj U ⟶ F.obj M.obj) (F.obj U ⟶ F.obj N.obj) _ _
        (finite_hom_of_isTrivializedBy F U eFU M.property) _ _
        (finite_hom_of_isTrivializedBy F U eFU N.property)
        { toFun := fun v ↦ v ≫ F.map f.hom
          map_add' := fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _
          map_smul' := fun _ _ ↦ Linear.smul_comp _ _ _ _ _ _ }
      comm := fun g ↦ by
        ext v
        change ((IsGaloisDescentFunctor.action (F := F) g).asIso.inv.app U ≫ v ≫
            (IsGaloisDescentFunctor.action (F := F) g).asIso.hom.app M.obj) ≫ F.map f.hom =
          (IsGaloisDescentFunctor.action (F := F) g).asIso.inv.app U ≫ (v ≫ F.map f.hom) ≫
            (IsGaloisDescentFunctor.action (F := F) g).asIso.hom.app N.obj
        simp only [Category.assoc,
          (IsGaloisDescentFunctor.action (F := F) g).asIso.hom.naturality f.hom] }
  map_id M := by
    apply Action.hom_ext; apply FGModuleCat.hom_ext; ext v
    change v ≫ F.map (𝟙 M.obj) = v; simp
  map_comp {M N K} f g := by
    apply Action.hom_ext; apply FGModuleCat.hom_ext; ext v
    change v ≫ F.map (f.hom ≫ g.hom) = (v ≫ F.map f.hom) ≫ F.map g.hom; simp

/-- `CategoryTheory.artinFiberFunctor` is additive. -/
instance instAdditiveArtinFiberFunctor (U : C) (eFU : (F.obj U ⟶ F.obj U) ≃ₗ[ℚ] ℚ) :
    (artinFiberFunctor F G U eFU).Additive where
  map_add {M N f g} := by
    apply Action.hom_ext; apply FGModuleCat.hom_ext; ext v; let v' : F.obj U ⟶ F.obj M.obj := v
    change v' ≫ F.map (f.hom + g.hom) = v' ≫ F.map f.hom + v' ≫ F.map g.hom
    rw [F.map_add]; exact Preadditive.comp_add _ _ _ v' (F.map f.hom) (F.map g.hom)

/-- `CategoryTheory.artinFiberFunctor` is `ℚ`-linear. -/
instance instLinearArtinFiberFunctor (U : C) (eFU : (F.obj U ⟶ F.obj U) ≃ₗ[ℚ] ℚ) :
    (artinFiberFunctor F G U eFU).Linear ℚ where
  map_smul {M N f q} := by
    apply Action.hom_ext; apply FGModuleCat.hom_ext; ext v; let v' : F.obj U ⟶ F.obj M.obj := v
    change v' ≫ F.map (q • f.hom) = q • (v' ≫ F.map f.hom)
    rw [F.map_smul]; exact Linear.comp_smul _ _ _ v' q (F.map f.hom)

/-- The `ℚ`-linear fiber functor `artinFiberFunctor F G U eFU` is fully faithful. -/
noncomputable def fullyFaithfulArtinFiberFunctor (U : C) (eFU : (F.obj U ⟶ F.obj U) ≃ₗ[ℚ] ℚ) :
    (artinFiberFunctor F G U eFU).FullyFaithful where
  preimage {M N} φ :=
    let e := Equiv.ofBijective _ (fiberFunctor_eval_bijective F U eFU (N := N.obj) M.property)
    ⟨(galoisMapLinearEquiv F G M.obj N.obj).symm
      ⟨e.symm φ.hom.hom.hom, fun g ↦ by
         have hα : ∀ v, v ≫ e.symm φ.hom.hom.hom = φ.hom.hom.hom v := fun v ↦
           LinearMap.congr_fun (e.apply_symm_apply φ.hom.hom.hom) v
         apply (fiberFunctor_eval_bijective F U eFU (N := N.obj) M.property).1; ext v
         let v' : ((artinFiberFunctor F G U eFU).obj M).V := v
         have hcomm := LinearMap.congr_fun (congrArg
           (fun h : ((artinFiberFunctor F G U eFU).obj M).V ⟶
             ((artinFiberFunctor F G U eFU).obj N).V ↦ h.hom.hom) (φ.comm g)) v'
         simp only [FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
           FDRep.hom_hom_action_ρ] at hcomm
         change φ.hom.hom.hom ((IsGaloisDescentFunctor.action (F := F) g).asIso.inv.app U ≫ v ≫
             (IsGaloisDescentFunctor.action (F := F) g).asIso.hom.app M.obj) =
           (IsGaloisDescentFunctor.action (F := F) g).asIso.inv.app U ≫ φ.hom.hom.hom v ≫
             (IsGaloisDescentFunctor.action (F := F) g).asIso.hom.app N.obj at hcomm
         rw [← hα, ← hα] at hcomm
         simpa [Category.assoc] using congrArg
           ((IsGaloisDescentFunctor.action (F := F) g).asIso.hom.app U ≫ ·) hcomm⟩⟩
  map_preimage {M N} φ := by
    apply Action.hom_ext; apply FGModuleCat.hom_ext; ext v
    change v ≫ F.map ((galoisMapLinearEquiv F G M.obj N.obj).symm _) = φ.hom.hom.hom v
    rw [map_galoisMapLinearEquiv_symm]
    exact LinearMap.congr_fun
      ((Equiv.ofBijective _
        (fiberFunctor_eval_bijective F U eFU (N := N.obj) M.property)).apply_symm_apply
        φ.hom.hom.hom) v
  preimage_map {M N} f := by
    apply ObjectProperty.hom_ext _; apply IsGaloisDescentFunctor.map_injective (F := F) (G := G)
    change F.map ((galoisMapLinearEquiv F G M.obj N.obj).symm _) = F.map f.hom
    rw [map_galoisMapLinearEquiv_symm]
    apply (fiberFunctor_eval_bijective F U eFU (N := N.obj) M.property).1; ext v
    exact LinearMap.congr_fun
      ((Equiv.ofBijective _
        (fiberFunctor_eval_bijective F U eFU (N := N.obj) M.property)).apply_symm_apply
        ((artinFiberFunctor F G U eFU).map f).hom.hom.hom) v

end ArtinFiber

/-- The regular representation of a finite group `G : Type` over `ℚ` in `FDRep.{0} ℚ G`. -/
noncomputable def regularFDRep (G : Type) [Group G] [Fintype G] : FDRep.{0} ℚ G :=
  FDRep.of ({
    toFun := fun g ↦
      { toFun := fun f h ↦ f (g⁻¹ * h), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    map_one' := by ext f h; simp
    map_mul' := fun _ _ ↦ by ext f h; simp [mul_assoc] } : Representation ℚ G (G → ℚ))

/-- Evaluation of `CategoryTheory.regularFDRep`. -/
@[simp, grind =] theorem regularFDRep_ρ_apply {G : Type} [Group G] [Fintype G]
    (g : G) (f : G → ℚ) (h : G) : (regularFDRep G).ρ g f h = f (g⁻¹ * h) := rfl

section ArtinEquivalence

private lemma exists_equivariant_section_of_section {G : Type} [Group G] [Finite G]
    {V W : FDRep.{0} ℚ G} (π : V ⟶ W) (s₀ : W.V ⟶ V.V) (hs₀ : s₀ ≫ π.hom = 𝟙 W.V) :
    ∃ s : W ⟶ V, s ≫ π = 𝟙 W := by
  let _ := Fintype.ofFinite G
  let sHom : W.V ⟶ V.V :=
    ((Fintype.card G : ℚ)⁻¹) • ∑ g : G, (Action.ρ W g⁻¹).asHom ≫ s₀ ≫ (Action.ρ V g).asHom
  refine ⟨⟨sHom, fun h ↦ ?_⟩, ?_⟩
  · simp only [sHom, Linear.comp_smul, Linear.smul_comp, Preadditive.comp_sum,
      Preadditive.sum_comp, Category.assoc]; congr 1
    have h1 : (∑ g : G, (Action.ρ W h).asHom ≫ (Action.ρ W g⁻¹).asHom ≫ s₀ ≫
          (Action.ρ V g).asHom) = ∑ g : G, (Action.ρ W (h⁻¹ * g)⁻¹).asHom ≫ s₀ ≫
          (Action.ρ V (h * (h⁻¹ * g))).asHom := Finset.sum_congr rfl fun g _ ↦ by
      rw [mul_inv_rev, inv_inv, map_mul, End.mul_asHom, mul_inv_cancel_left]; simp [Category.assoc]
    exact h1.trans ((Fintype.sum_bijective (h⁻¹ * ·) (Group.mulLeft_bijective h⁻¹)
      (fun x ↦ (Action.ρ W (h⁻¹ * x)⁻¹).asHom ≫ s₀ ≫ (Action.ρ V (h * (h⁻¹ * x))).asHom)
      (fun u ↦ (Action.ρ W u⁻¹).asHom ≫ s₀ ≫ (Action.ρ V (h * u)).asHom) fun _ ↦ rfl).trans
      (Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul, End.mul_asHom]))
  · ext1; simp [Action.comp_hom, Action.id_hom, sHom, Linear.smul_comp, Preadditive.sum_comp,
      Category.assoc, π.comm, reassoc_of% hs₀, ← End.mul_asHom, ← map_mul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, card_rat_ne_zero G]

private lemma exists_regular_retract {G : Type} [Group G] [Fintype G]
    [HasFiniteBiproducts (FDRep.{0} ℚ G)] (V : FDRep.{0} ℚ G) :
    ∃ (n : ℕ) (i : V ⟶ ⨁ fun _ : Fin n ↦ regularFDRep G)
      (p : (⨁ fun _ : Fin n ↦ regularFDRep G) ⟶ V), i ≫ p = 𝟙 V := by
  classical
  let _ : HasFiniteBiproducts (FGModuleCat.{0} ℚ) := HasFiniteBiproducts.of_hasFiniteProducts
  let b := Module.finBasis ℚ V; let n := Module.finrank ℚ V
  let comp (k : Fin n) : regularFDRep G ⟶ V :=
    { hom := FGModuleCat.ofHom
        { toFun := fun (f : G → ℚ) ↦ ∑ g : G, f g • V.ρ g (b k)
          map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by simp [smul_smul, Finset.smul_sum] }
      comm := fun h ↦ by
        apply FGModuleCat.hom_ext; ext f
        change ∑ g : G, (regularFDRep G).ρ h f g • V.ρ g (b k) =
          V.ρ h (∑ g : G, f g • V.ρ g (b k)); rw [map_sum]
        exact (Fintype.sum_bijective (h⁻¹ * ·) (Group.mulLeft_bijective h⁻¹) _
          (fun u : G ↦ f u • V.ρ (h * u) (b k)) fun g ↦ by
            change f (h⁻¹ * g) • V.ρ g (b k) = f (h⁻¹ * g) • V.ρ (h * (h⁻¹ * g)) (b k)
            rw [mul_inv_cancel_left]).trans
          (Finset.sum_congr rfl fun u _ ↦ by rw [map_smul, map_mul]; rfl) }
  let inc (k : Fin n) : V.V ⟶ (regularFDRep G).V := FGModuleCat.ofHom
    { toFun := fun v ↦ (fun h : G ↦ if h = 1 then b.repr v k else 0 : G → ℚ)
      map_add' := fun _ _ ↦ by ext h; simp; split_ifs <;> simp
      map_smul' := fun _ _ ↦ by ext h; simp }
  let Ff := Action.forget (FGModuleCat.{0} ℚ) G
  let s₀ := biproduct.lift inc ≫ (Ff.mapBiproduct (fun _ : Fin n ↦ regularFDRep G)).inv
  have hs₀ : s₀ ≫ (biproduct.desc comp).hom = 𝟙 V.V := by
    change s₀ ≫ Ff.map (biproduct.desc comp) = 𝟙 V.V
    rw [show s₀ = biproduct.lift inc ≫ _ from rfl, Category.assoc,
      (biproduct.mapBiproduct_hom_desc (F := Ff) (f := fun _ : Fin n ↦ regularFDRep G) comp).symm,
      Iso.inv_hom_id_assoc]
    ext w; rw [biproduct.lift_desc]
    have hsum : ∀ s : Finset (Fin n), (∑ k ∈ s, inc k ≫ Ff.map (comp k)).hom.hom w =
        ∑ k ∈ s, (inc k ≫ (comp k).hom).hom.hom w := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp | cons _ _ _ ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl
    rw [FGModuleCat.hom_hom_id, LinearMap.id_apply, hsum Finset.univ]
    exact (Finset.sum_congr rfl fun k _ ↦ by
      change (∑ g : G, (if g = 1 then b.repr w k else 0) • V.ρ g (b k)) = _
      rw [Finset.sum_eq_single (1 : G)] <;> simp_all).trans (b.sum_repr w)
  obtain ⟨s, hs⟩ := exists_equivariant_section_of_section (biproduct.desc comp) s₀ hs₀
  exact ⟨n, s, biproduct.desc comp, hs⟩

variable [Preadditive C] [Linear ℚ C] (F : C ⥤ D) [F.Additive] [F.Linear ℚ]

private lemma trivialized_biproduct_of_retract {G' : Type} [Group G']
    [IsGaloisDescentFunctor F G'] {U : C} (eFU : (F.obj U ⟶ F.obj U) ≃ₗ[ℚ] ℚ)
    {V : FDRep.{0} ℚ G'} {Rn : (IsTrivializedBy F U).FullSubcategory}
    {e₀ : Rn ⟶ Rn} {M : C} {iM : M ⟶ Rn.obj} {pM : Rn.obj ⟶ M}
    (hipM : iM ≫ pM = 𝟙 M) (hpiM : pM ≫ iM = e₀.hom)
    (iV : V ⟶ (artinFiberFunctor F G' U eFU).obj Rn)
    (pV : (artinFiberFunctor F G' U eFU).obj Rn ⟶ V) (hipV : iV ≫ pV = 𝟙 V)
    (hpV : ∀ v : F.obj U ⟶ F.obj Rn.obj,
      ((pV ≫ iV).hom.hom.hom : (F.obj U ⟶ F.obj Rn.obj) →ₗ[ℚ] _) v = v ≫ F.map e₀.hom) :
    IsTrivializedBy F U M := by
  obtain ⟨N, ⟨isoRnD⟩⟩ := Rn.property; let d := Module.finrank ℚ V
  let e1 : V.V ≃ₗ[ℚ] (Fin d → ℚ) := (Module.finBasis ℚ V).equivFun
  let eHom : (F.obj U ⟶ F.obj Rn.obj) ≃ₗ[ℚ] (Fin N → ℚ) :=
    Linear.homCongr ℚ (Iso.refl (F.obj U)) isoRnD ≪≫ₗ
      TauCeti.homToBiproductLinearEquiv ℚ (fun _ : Fin N ↦ F.obj U) (F.obj U) ≪≫ₗ
      LinearEquiv.piCongrRight fun _ ↦ (scalarUnitEquiv (F.obj U) eFU).symm
  let L_i := eHom.toLinearMap.comp (iV.hom.hom.hom.comp e1.symm.toLinearMap)
  let L_p := e1.toLinearMap.comp (pV.hom.hom.hom.comp eHom.symm.toLinearMap)
  have hpi_L : L_p.comp L_i = LinearMap.id := by
    apply LinearMap.ext; intro v; apply funext; intro i
    have hv : pV.hom.hom.hom (iV.hom.hom.hom (e1.symm v)) = e1.symm v :=
      congrArg (fun f : V ⟶ V ↦ f.hom.hom.hom (e1.symm v)) hipV
    change e1 (pV.hom.hom.hom (eHom.symm (eHom (iV.hom.hom.hom (e1.symm v))))) i = v i
    erw [eHom.symm_apply_apply]; rw [hv, e1.apply_symm_apply]
  have hip_L : finMatHom F U (L_i.comp L_p) = isoRnD.inv ≫ F.map e₀.hom ≫ isoRnD.hom := by
    dsimp only [finMatHom]; apply biproduct.hom_ext; intro b; apply biproduct.hom_ext'; intro a
    rw [← Category.assoc, biproduct.ι_matrix, biproduct.lift_π]
    have ha : biproduct.ι (fun _ : Fin N ↦ F.obj U) a ≫ isoRnD.inv =
        eHom.symm (Pi.single a 1) := by
      apply eHom.injective; rw [eHom.apply_symm_apply]; ext j
      simp only [eHom, LinearEquiv.trans_apply, Linear.homCongr_apply, Category.assoc,
        Iso.inv_hom_id_assoc, TauCeti.homToBiproductLinearEquiv_apply,
        LinearEquiv.piCongrRight_apply, biproduct.ι_π, eqToHom_refl, Iso.refl_inv]
      split_ifs with h
      · subst h; simp only [Pi.single_eq_same, Category.comp_id]
        rw [← one_smul ℚ (𝟙 (F.obj U)), ← scalarUnitEquiv_apply (F.obj U) eFU 1]
        exact (scalarUnitEquiv (F.obj U) eFU).left_inv 1
      · rw [Pi.single_eq_of_ne (Ne.symm h)]; simp
    have hpVa' : iV.hom.hom.hom (pV.hom.hom.hom (eHom.symm (Pi.single a 1))) =
        eHom.symm (Pi.single a 1) ≫ F.map e₀.hom :=
      hpV (eHom.symm (Pi.single a 1))
    change (eHom (iV.hom.hom.hom (e1.symm (e1 (pV.hom.hom.hom
      (eHom.symm (Pi.single a 1))))))) b • 𝟙 (F.obj U) = _
    rw [e1.symm_apply_apply, hpVa', Category.assoc, ← Category.assoc (biproduct.ι _ a), ha]
    have hgoal := (scalarUnitEquiv (F.obj U) eFU).apply_symm_apply ((eHom.symm (Pi.single a 1) ≫
      F.map e₀.hom) ≫ isoRnD.hom ≫ biproduct.π (fun _ : Fin N ↦ F.obj U) b)
    have heHom_b : eHom (eHom.symm (Pi.single a 1) ≫ F.map e₀.hom) b =
        (scalarUnitEquiv (F.obj U) eFU).symm ((eHom.symm (Pi.single a 1) ≫ F.map e₀.hom) ≫
          isoRnD.hom ≫ biproduct.π (fun _ : Fin N ↦ F.obj U) b) := by
      simp [eHom, Linear.homCongr_apply, Category.assoc]
    rw [heHom_b, ← scalarUnitEquiv_apply (F.obj U) eFU]; simpa only [Category.assoc] using hgoal
  refine ⟨d, ⟨isoOfSplitIdempotent (F.map iM) (F.map pM)
    (by rw [← F.map_comp, hipM, F.map_id]) (by rw [← F.map_comp, hpiM])
    (finMatHom F U L_i ≫ isoRnD.inv) (isoRnD.hom ≫ finMatHom F U L_p)
    (by rw [Category.assoc, ← Category.assoc isoRnD.inv, Iso.inv_hom_id, Category.id_comp,
      ← finMatHom_comp, hpi_L, finMatHom_id])
    (by rw [Category.assoc, ← Category.assoc (finMatHom F U L_p), ← finMatHom_comp, hip_L]
        simp [Category.assoc])⟩⟩

/-- If an `F`-trivialized object `R : C` realizes the regular representation `regularFDRep G`,
then `artinFiberFunctor F G U eFU` is an equivalence of categories. -/
theorem artinFiberFunctor_isEquivalence_of_exists_regular (G : Type) [Group G] [Fintype G]
    [IsGaloisDescentFunctor F G] [HasFiniteBiproducts C] [IsIdempotentComplete C] (U : C)
    (eFU : (F.obj U ⟶ F.obj U) ≃ₗ[ℚ] ℚ) (R : (IsTrivializedBy F U).FullSubcategory)
    (hR : Nonempty ((artinFiberFunctor F G U eFU).obj R ≅ regularFDRep G)) :
    (artinFiberFunctor F G U eFU).IsEquivalence := by
  let Φ := artinFiberFunctor F G U eFU
  have : HasFiniteBiproducts (FDRep.{0} ℚ G) := HasFiniteBiproducts.of_hasFiniteProducts
  have : Φ.Full := (fullyFaithfulArtinFiberFunctor F G U eFU).full
  have : Φ.Faithful := (fullyFaithfulArtinFiberFunctor F G U eFU).faithful
  have : Φ.EssSurj := ⟨fun V ↦ by
    obtain ⟨n, i, p, hip⟩ := exists_regular_retract (G := G) V; obtain ⟨isoR⟩ := hR
    let Rn : (IsTrivializedBy F U).FullSubcategory := ⟨⨁ fun _ : Fin n ↦ R.obj, by
      obtain ⟨m, ⟨eRm⟩⟩ := R.property
      let eProd : (⨁ fun _ : Fin n ↦ ⨁ fun _ : Fin m ↦ F.obj U) ≅
          ⨁ fun _ : Fin (n * m) ↦ F.obj U :=
        { hom := biproduct.desc fun a ↦ biproduct.desc fun b ↦
            biproduct.ι (fun _ : Fin (n * m) ↦ F.obj U) (finProdFinEquiv (a, b))
          inv := biproduct.desc fun k ↦
            biproduct.ι (fun _ : Fin m ↦ F.obj U) (finProdFinEquiv.symm k).2 ≫
              biproduct.ι (fun _ : Fin n ↦ ⨁ fun _ : Fin m ↦ F.obj U) (finProdFinEquiv.symm k).1
          hom_inv_id := by
            apply biproduct.hom_ext'; intro a; apply biproduct.hom_ext'; intro b
            simp only [biproduct.ι_desc_assoc, biproduct.ι_desc,
              finProdFinEquiv.symm_apply_apply, Category.comp_id]
          inv_hom_id := by
            apply biproduct.hom_ext'; intro k
            rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.ι_desc, biproduct.ι_desc,
              Prod.mk.eta, finProdFinEquiv.apply_symm_apply, Category.comp_id] }
      exact ⟨n * m, ⟨F.mapBiproduct _ ≪≫ biproduct.mapIso (fun _ ↦ eRm) ≪≫ eProd⟩⟩⟩
    let isoRn₀ : Φ.obj Rn ≅ ⨁ fun _ : Fin n ↦ Φ.obj R :=
      { hom := biproduct.lift fun k ↦
          Φ.map (ObjectProperty.homMk (biproduct.π (fun _ : Fin n ↦ R.obj) k) : Rn ⟶ R)
        inv := biproduct.desc fun k ↦
          Φ.map (ObjectProperty.homMk (biproduct.ι (fun _ : Fin n ↦ R.obj) k) : R ⟶ Rn)
        hom_inv_id := by
          have hsum : ∀ s : Finset (Fin n),
              (∑ k ∈ s, (ObjectProperty.homMk (biproduct.π (fun _ : Fin n ↦ R.obj) k) :
                Rn ⟶ R) ≫ (ObjectProperty.homMk (biproduct.ι (fun _ : Fin n ↦ R.obj) k) :
                R ⟶ Rn)).hom = ∑ k ∈ s, biproduct.π (fun _ : Fin n ↦ R.obj) k ≫
                  biproduct.ι (fun _ : Fin n ↦ R.obj) k := fun s ↦ by
            induction s using Finset.cons_induction with
            | empty => rfl | cons _ _ _ ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl
          have htot : (∑ k : Fin n,
              (ObjectProperty.homMk (biproduct.π (fun _ : Fin n ↦ R.obj) k) : Rn ⟶ R) ≫
                (ObjectProperty.homMk (biproduct.ι (fun _ : Fin n ↦ R.obj) k) : R ⟶ Rn)) =
              𝟙 Rn := ObjectProperty.hom_ext _ ((hsum Finset.univ).trans biproduct.total)
          rw [biproduct.lift_desc]; simp only [← Φ.map_comp, ← Φ.map_sum, htot, Φ.map_id]
        inv_hom_id := by
          apply biproduct.hom_ext; intro j; apply biproduct.hom_ext'; intro i'
          have hij : ((ObjectProperty.homMk (biproduct.ι (fun _ : Fin n ↦ R.obj) i') :
                R ⟶ Rn) ≫ (ObjectProperty.homMk (biproduct.π (fun _ : Fin n ↦ R.obj) j) :
                Rn ⟶ R)) = if i' = j then 𝟙 R else 0 := ObjectProperty.hom_ext _ <| by
            change biproduct.ι _ i' ≫ biproduct.π _ j = _; rw [biproduct.ι_π]; split_ifs <;> simp
          simp only [← Category.assoc, Category.id_comp]
          rw [biproduct.ι_desc, Category.assoc, biproduct.lift_π, ← Φ.map_comp, hij]
          simp only [biproduct.ι_π]; split_ifs <;> simp }
    let isoRn := isoRn₀ ≪≫ biproduct.mapIso (fun _ ↦ isoR)
    let eV : Φ.obj Rn ⟶ Φ.obj Rn := isoRn.hom ≫ p ≫ i ≫ isoRn.inv
    have heV : eV ≫ eV = eV := by
      simp only [eV, Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc i, hip, Category.id_comp]
    obtain ⟨e₀, he₀⟩ := (fullyFaithfulArtinFiberFunctor F G U eFU).map_surjective eV
    have he₀_idem : e₀.hom ≫ e₀.hom = e₀.hom := congrArg InducedCategory.Hom.hom <|
      Φ.map_injective <| by change Φ.map (e₀ ≫ e₀) = Φ.map e₀; rw [Φ.map_comp, he₀, heV]
    obtain ⟨M, iM, pM, hipM, hpiM⟩ :=
      IsIdempotentComplete.idempotents_split (⨁ fun _ : Fin n ↦ R.obj) e₀.hom he₀_idem
    have hM_triv := trivialized_biproduct_of_retract F eFU hipM hpiM (i ≫ isoRn.inv)
      (isoRn.hom ≫ p) (by simp [Category.assoc, hip]) fun _ ↦ by
        rw [show (isoRn.hom ≫ p) ≫ (i ≫ isoRn.inv) = Φ.map e₀ by
          simpa [Category.assoc, eV] using he₀.symm]; rfl
    let Mobj : (IsTrivializedBy F U).FullSubcategory := ⟨M, hM_triv⟩
    let iM' : Mobj ⟶ Rn := ObjectProperty.homMk iM
    let pM' : Rn ⟶ Mobj := ObjectProperty.homMk pM
    exact ⟨Mobj, ⟨isoOfSplitIdempotent (Φ.map iM') (Φ.map pM')
      (by rw [← Φ.map_comp, ObjectProperty.hom_ext _ (f := iM' ≫ pM') (g := 𝟙 Mobj) hipM,
        Φ.map_id])
      (by rw [← Φ.map_comp, ObjectProperty.hom_ext _ (f := pM' ≫ iM') (g := e₀) hpiM, he₀])
      (i ≫ isoRn.inv) (isoRn.hom ≫ p) (by simp [Category.assoc, hip])
      (by simp [Category.assoc, eV])⟩⟩⟩
  exact {}

/-- Explicit categorical equivalence `(IsTrivializedBy F U).FullSubcategory ≌ FDRep.{0} ℚ G`
induced by `artinFiberFunctor F G U eFU` when an `F`-trivialized object realizes
`regularFDRep G`. -/
noncomputable def artinEquivalence (G : Type) [Group G] [Fintype G] [IsGaloisDescentFunctor F G]
    [HasFiniteBiproducts C] [IsIdempotentComplete C] (U : C)
    (eFU : (F.obj U ⟶ F.obj U) ≃ₗ[ℚ] ℚ) (R : (IsTrivializedBy F U).FullSubcategory)
    (hR : Nonempty ((artinFiberFunctor F G U eFU).obj R ≅ regularFDRep G)) :
    (IsTrivializedBy F U).FullSubcategory ≌ FDRep.{0} ℚ G :=
  have : (artinFiberFunctor F G U eFU).IsEquivalence :=
    artinFiberFunctor_isEquivalence_of_exists_regular F G U eFU R hR
  (artinFiberFunctor F G U eFU).asEquivalence

end ArtinEquivalence
end TrivializedArtin
end ArtinMotives

/-! ### Part 4: Vandermonde Uniqueness & Functoriality of Weight Projectors -/

section VandermondeProjectors

/-- **Vandermonde linear independence**: if `c : Fin N → ℚ` is injective and
`∑ i, (c k)^i • u i = 0` for all `k : Fin N`, then `u = 0`. -/
theorem eq_zero_of_sum_pow_smul_eq_zero {M : Type*} [AddCommGroup M] [Module ℚ M]
    {N : ℕ} {c : Fin N → ℚ} (hc : Function.Injective c) (u : Fin N → M)
    (hu : ∀ k : Fin N, ∑ i : Fin N, (c k) ^ (i : ℕ) • u i = 0) : u = 0 := by
  let V : Matrix (Fin N) (Fin N) ℚ := Matrix.vandermonde c
  have hinv : V⁻¹ * V = 1 :=
    Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hc))
  funext j
  calc u j = ∑ i : Fin N, (1 : Matrix (Fin N) (Fin N) ℚ) j i • u i := by
        rw [Finset.sum_eq_single j] <;> simp_all [ne_comm]
    _ = ∑ i : Fin N, (∑ k : Fin N, V⁻¹ j k * V k i) • u i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← Matrix.mul_apply, hinv]
    _ = ∑ k : Fin N, V⁻¹ j k • ∑ i : Fin N, V k i • u i := by
        simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]; exact Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero fun k _ ↦ by simp [V, hu k]

/-- **Vandermonde uniqueness**: if `c : Fin N → ℚ` is injective and `∑ i, (c k)^i • π i =
∑ i, (c k)^i • π' i` for all `k : Fin N`, then `π = π'`. -/
theorem eq_of_sum_pow_smul_eq {M : Type*} [AddCommGroup M] [Module ℚ M]
    {N : ℕ} {c : Fin N → ℚ} (hc : Function.Injective c) (π π' : Fin N → M)
    (h : ∀ k : Fin N, ∑ i : Fin N, (c k) ^ (i : ℕ) • π i =
      ∑ i : Fin N, (c k) ^ (i : ℕ) • π' i) : π = π' :=
  funext fun i ↦ sub_eq_zero.mp <| congrFun (eq_zero_of_sum_pow_smul_eq_zero hc
    (fun j ↦ π j - π' j) fun k ↦ by simp [smul_sub, Finset.sum_sub_distrib, h k]) i

/-- **Automatic functoriality**: if `f : X ⟶ Y` intertwines `∑ i, (c k)^i • πX i` and
`∑ i, (c k)^i • πY i` for all `k : Fin N`, then `f ≫ πY i = πX i ≫ f` for all `i`. -/
theorem intertwine_of_sum_pow_smul_intertwine {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear ℚ C] {N : ℕ} {c : Fin N → ℚ} (hc : Function.Injective c)
    {X Y : C} (f : X ⟶ Y) (πX : Fin N → (X ⟶ X)) (πY : Fin N → (Y ⟶ Y))
    (hf : ∀ k : Fin N, f ≫ (∑ i : Fin N, (c k) ^ (i : ℕ) • πY i) =
      (∑ i : Fin N, (c k) ^ (i : ℕ) • πX i) ≫ f) :
    ∀ i : Fin N, f ≫ πY i = πX i ≫ f :=
  congrFun (eq_of_sum_pow_smul_eq hc (fun i ↦ f ≫ πY i) (fun i ↦ πX i ≫ f) fun k ↦ by
    simpa only [Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul,
      Linear.smul_comp] using hf k)

/-- **Automatic completeness and orthogonality**: if `φ : ℕ → R` in a `ℚ`-algebra satisfies
`φ 1 = 1`, `φ (m * n) = φ m * φ n`, and `φ n = ∑ i, (n : ℚ)^i • π i` (`n ≥ 1`),
then `π` is a complete orthogonal family of idempotents. -/
theorem complete_orthogonal_of_mul_sum_pow_smul {R : Type*} [Ring R] [Algebra ℚ R]
    {N : ℕ} (π : Fin N → R) (φ : ℕ → R)
    (h1 : φ 1 = 1) (hmul : ∀ m n : ℕ, φ (m * n) = φ m * φ n)
    (hsum : ∀ n : ℕ, 1 ≤ n → φ n = ∑ i : Fin N, (n : ℚ) ^ (i : ℕ) • π i) :
    (∑ i : Fin N, π i = 1) ∧ (∀ i : Fin N, π i * π i = π i) ∧
      (∀ i j : Fin N, i ≠ j → π i * π j = 0) := by
  have hcomp : ∑ i : Fin N, π i = 1 := by simpa [h1] using (hsum 1 le_rfl).symm
  let c : Fin N → ℚ := fun k ↦ (k.1 + 1 : ℚ)
  have hc : Function.Injective c := fun _ _ hk ↦
    Fin.ext <| Nat.succ.inj <| Nat.cast_injective (R := ℚ) (by simpa [c] using hk)
  have hrow (i : Fin N) (n : ℕ) (hn : 1 ≤ n) :
      ∑ j : Fin N, (n : ℚ) ^ (j : ℕ) • (π i * π j) = (n : ℚ) ^ (i : ℕ) • π i :=
    congrFun (eq_of_sum_pow_smul_eq hc
      (fun m : Fin N ↦ ∑ j : Fin N, (n : ℚ) ^ (j : ℕ) • (π m * π j))
      (fun m : Fin N ↦ (n : ℚ) ^ (m : ℕ) • π m) fun k ↦ by
        have hk1 : 1 ≤ k.1 + 1 := Nat.succ_pos k.1
        have hL : φ ((k.1 + 1) * n) =
            ∑ m : Fin N, c k ^ (m : ℕ) • ((n : ℚ) ^ (m : ℕ) • π m) := by
          rw [hsum _ (Nat.mul_pos hk1 hn)]
          exact Finset.sum_congr rfl fun m _ ↦ by simp [c, Nat.cast_mul, mul_pow, smul_smul]
        have hR : φ (k.1 + 1) * φ n = ∑ m : Fin N,
            c k ^ (m : ℕ) • ∑ j : Fin N, (n : ℚ) ^ (j : ℕ) • (π m * π j) := by
          rw [hsum (k.1 + 1) hk1, hsum n hn, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.mul_sum, Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            simp only [c, Nat.cast_add, Nat.cast_one, Algebra.smul_mul_assoc,
              Algebra.mul_smul_comm, smul_smul, mul_comm ((n : ℚ) ^ (j : ℕ))]
        rw [← hL, hmul, hR]) i
  have hentry (i j : Fin N) : π i * π j = if j = i then π i else 0 :=
    congrFun (eq_of_sum_pow_smul_eq hc (fun j ↦ π i * π j) (fun j ↦ if j = i then π i else 0)
      fun k ↦ by simpa [c] using hrow i (k.1 + 1) (Nat.succ_pos k.1)) j
  exact ⟨hcomp, fun i ↦ by simp [hentry i i], fun i j hij ↦ by simp [hentry i j, hij.symm]⟩

/-- Categorical specialization of `complete_orthogonal_of_mul_sum_pow_smul`. -/
theorem isCompleteOrthogonalProjectors_of_comp_sum_pow_smul {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear ℚ C] {X : C} {N : ℕ} (π : Fin N → (X ⟶ X))
    (φ : ℕ → (X ⟶ X)) (h1 : φ 1 = 𝟙 X) (hmul : ∀ m n : ℕ, φ (m * n) = φ n ≫ φ m)
    (hsum : ∀ n : ℕ, 1 ≤ n → φ n = ∑ i : Fin N, (n : ℚ) ^ (i : ℕ) • π i) :
    PaperLib.CategoryTheory.IsCompleteOrthogonalProjectors π := by
  obtain ⟨hcomp, hidem, horth⟩ := complete_orthogonal_of_mul_sum_pow_smul
    (fun i ↦ End.of (π i)) (fun n ↦ End.of (φ n)) (End.ext h1)
    (fun m n ↦ End.ext (hmul m n)) fun n hn ↦ by ext; simpa [End.smul_asHom] using hsum n hn
  exact ⟨fun i ↦ congrArg End.asHom (hidem i),
    fun i j hij ↦ congrArg End.asHom (horth j i hij.symm), by simpa using congrArg End.asHom hcomp⟩

end VandermondeProjectors

/-! ### Part 5: Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private lemma zmodTwo_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Positive and negative `[Nontrivial]` fixed-point witness on `ModuleCat ℚ`. -/
theorem reynolds_trivial_and_sign_witness :
    let Q := ModuleCat.of ℚ ℚ; let ρtriv : Multiplicative (ZMod 2) →* End Q := 1
    let ρsign : Multiplicative (ZMod 2) →* End Q :=
      { toFun := fun g ↦ if g.toAdd = 0 then 1 else -1, map_one' := rfl
        map_mul' := fun g h ↦ by
          rcases zmodTwo_cases g.toAdd with hg | hg <;> rcases zmodTwo_cases h.toAdd with hh | hh
          all_goals simp [toAdd_mul, hg, hh, show (1 : ZMod 2) + 1 = 0 by decide] }
    reynoldsProjector ρtriv = 𝟙 Q ∧ ¬ IsZero (fixedObj ρtriv) ∧
      reynoldsProjector ρsign = 0 ∧ IsZero (fixedObj ρsign) := by
  intro Q ρtriv ρsign
  have htriv : reynoldsProjector ρtriv = 𝟙 Q := reynoldsProjector_trivial fun _ ↦ rfl
  have hQ : (𝟙 Q : Q ⟶ Q) ≠ 0 :=
    fun h0 ↦ one_ne_zero (congrArg (fun f : Q ⟶ Q ↦ f.hom 1) h0)
  have hnz : ¬ IsZero (fixedObj ρtriv) := fun hZ ↦ hQ <| by
    rw [← htriv, ← fixedObjProj_comp_incl ρtriv, hZ.eq_of_src (fixedObjIncl ρtriv) 0, comp_zero]
  have hneg : ∃ g : Multiplicative (ZMod 2), (ρsign g).asHom = -𝟙 Q :=
    ⟨Multiplicative.ofAdd (1 : ZMod 2), by simp [ρsign]⟩
  exact ⟨htriv, hnz, reynoldsProjector_eq_zero_of_exists_neg_id hneg,
    isZero_fixedObj_of_exists_neg_id hneg⟩

/-- Tower witness `(V^{C_2})^{C_3} ≅ V^{C_2 × C_3}` on `ModuleCat.of ℚ (ℚ × ℚ)`. -/
theorem fixedObj_zmodTwo_zmodThree_tower_witness :
    let V := ModuleCat.of ℚ (ℚ × ℚ)
    let flip := End.of (ModuleCat.ofHom
      (LinearMap.prod (LinearMap.fst ℚ ℚ ℚ) (-LinearMap.snd ℚ ℚ ℚ)))
    let act2 : Multiplicative (ZMod 2) →* End V :=
      { toFun := fun g ↦ if g.toAdd = 0 then 1 else flip, map_one' := rfl
        map_mul' := fun g h ↦ by
          have hsq : flip * flip = 1 := End.ext <| ModuleCat.hom_ext <|
            LinearMap.ext fun ⟨x, y⟩ ↦ by change (x, - -y) = (x, y); rw [neg_neg]
          rcases zmodTwo_cases g.toAdd with hg | hg <;> rcases zmodTwo_cases h.toAdd with hh | hh
          all_goals simp [toAdd_mul, hg, hh, show (1 : ZMod 2) + 1 = 0 by decide, hsq] }
    let ρ : Multiplicative (ZMod 2) × Multiplicative (ZMod 3) →* End V :=
      act2.comp (MonoidHom.fst _ _)
    Nonempty (fixedObj (fixedObjRestrAction ρ) ≅ fixedObj ρ) ∧ ¬ IsZero (fixedObj ρ) := by
  intro V flip act2 ρ; refine ⟨⟨fixedObjProdIso ρ⟩, fun hZ ↦ ?_⟩
  have hpt : ∀ p : Multiplicative (ZMod 2) × Multiplicative (ZMod 3),
      ((ρ p).asHom).hom (1, 0) = (1, 0) := fun ⟨g, _⟩ ↦ by
    rcases zmodTwo_cases g.toAdd with hg | hg
    · have hg1 : g = 1 := hg; simp [ρ, act2, hg1]
    · have hg1 : g ≠ 1 := fun h1 ↦ by subst h1; exact absurd hg (by decide)
      simp [ρ, act2, hg1, flip]; rfl
  have h10 : (reynoldsProjector ρ).hom (1, 0) = (1, 0) := by
    simp [reynoldsProjector_def, hpt, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  have h01 := congrArg (fun f : V ⟶ V ↦ (f.hom (1, 0)).1) (by
    rw [← fixedObjProj_comp_incl ρ, hZ.eq_of_src (fixedObjIncl ρ) 0, comp_zero] :
    reynoldsProjector ρ = 0)
  simp only [h10, ModuleCat.hom_zero, LinearMap.zero_apply] at h01; exact one_ne_zero h01

/-- Concrete `IsGaloisDescentFunctor` instance for `Action.forget (FGModuleCat.{0} ℚ) G`. -/
instance instIsGaloisDescentFunctorForgetFDRep (G : Type*) [Group G] :
    IsGaloisDescentFunctor (Action.forget (FGModuleCat.{0} ℚ) G) G where
  action :=
    { toFun := fun g ↦ Aut.of
        { hom := { app := fun V ↦ (Action.ρ V g).asHom
                   naturality := fun {_ _} f ↦ (f.comm g).symm }
          inv := { app := fun V ↦ (Action.ρ V g⁻¹).asHom
                   naturality := fun {_ _} f ↦ (f.comm g⁻¹).symm }
          hom_inv_id := by ext V; simp [← End.mul_asHom, ← map_mul]
          inv_hom_id := by ext V; simp [← End.mul_asHom, ← map_mul] }
      map_one' := by ext V; simp
      map_mul' := fun _ _ ↦ by ext V; simp [End.mul_asHom, map_mul] }
  map_injective h := Action.hom_ext _ _ h
  exists_preimage_of_invariant α hα := ⟨⟨α, fun g ↦ hα g⟩, rfl⟩

/-- Vandermonde projector recovery witness on `ℚ × ℚ × ℚ` with `φ n = (1, n, n^2)`. -/
theorem vandermonde_ratProdThree_witness :
    let π : Fin 3 → ℚ × ℚ × ℚ
      | 0 => (1, 0, 0) | 1 => (0, 1, 0) | 2 => (0, 0, 1)
    (∑ i : Fin 3, π i = 1) ∧ (∀ i : Fin 3, π i * π i = π i) ∧
      (∀ i j : Fin 3, i ≠ j → π i * π j = 0) := by
  intro π
  exact complete_orthogonal_of_mul_sum_pow_smul π (fun n ↦ (1, (n : ℚ), (n : ℚ) ^ 2)) rfl
    (fun m n ↦ by ext <;> simp [mul_pow]) fun n _ ↦ by rw [Fin.sum_univ_three]; ext <;> simp [π]

end Witnesses

end CategoryTheory
