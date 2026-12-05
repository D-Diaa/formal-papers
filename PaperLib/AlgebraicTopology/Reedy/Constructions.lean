module

public import Mathlib.AlgebraicTopology.Reedy.SimplexCategory
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Data.ZMod.Defs

import Mathlib.AlgebraicTopology.SimplexCategory.Truncated
import Mathlib.Data.ZMod.Basic

/-!
# Direct and Inverse Categories, Permanence Constructions, and Reedy Examples

This module develops direct and inverse structures on categories, their equivalence with one-sided
Reedy structures, categorical permanence operations for `HomotopicalAlgebra.ReedyStructure`, and
canonical ordinal, simplicial, truncated simplicial, bisimplicial, and non-Reedy examples.

## Main declarations

* `HomotopicalAlgebra.DirectStructure`, `HomotopicalAlgebra.InverseStructure`,
  `HomotopicalAlgebra.DirectStructure.opEquiv`, `HomotopicalAlgebra.InverseStructure.opEquiv`:
  degree structures strictly increasing or decreasing along non-identity morphisms and `Cᵒᵖ`
  duality.
* `HomotopicalAlgebra.DirectStructure.equivReedyStructure`,
  `HomotopicalAlgebra.InverseStructure.equivReedyStructure`: equivalences with one-sided Reedy
  structures `(identities C, ⊤)` and `(⊤, identities C)`.
* `HomotopicalAlgebra.ReedyStructure.degLT`, `HomotopicalAlgebra.ReedyStructure.degLE`,
  `HomotopicalAlgebra.ReedyStructure.over`, `HomotopicalAlgebra.ReedyStructure.under`,
  `HomotopicalAlgebra.ReedyStructure.fullSubcategory`,
  `HomotopicalAlgebra.ReedyStructure.fullSubcategoryOfDownwardClosed`,
  `HomotopicalAlgebra.ReedyStructure.degLTReedyStructure`,
  `HomotopicalAlgebra.ReedyStructure.degLEReedyStructure`,
  `HomotopicalAlgebra.ReedyStructure.prod`: degree filtrations and permanence under slices,
  coslices, factorization-closed/downward-closed full subcategories, and `ℕ`-graded products.
* `HomotopicalAlgebra.DirectStructure.fin`, `HomotopicalAlgebra.ReedyStructure.fin`,
  `HomotopicalAlgebra.DirectStructure.nat`, `HomotopicalAlgebra.ReedyStructure.nat`,
  `HomotopicalAlgebra.InverseStructure.finOp`, `HomotopicalAlgebra.ReedyStructure.finOp`,
  `HomotopicalAlgebra.InverseStructure.natOp`, `HomotopicalAlgebra.ReedyStructure.natOp`,
  `SimplexCategory.Truncated.reedyStructure`, `SimplexCategory.bisimplicialReedyStructure`:
  canonical ordinal, truncated simplicial, and bisimplicial Reedy structures.
* `HomotopicalAlgebra.ReedyStructure.isEmpty_of_exists_iso_not_identities`,
  `HomotopicalAlgebra.ReedyStructure.isEmpty_singleObj`,
  `HomotopicalAlgebra.ReedyStructure.isEmpty_singleObj_multiplicative_zmod_two`,
  `HomotopicalAlgebra.ReedyStructure.fin_two_dichotomy`: non-Reedy obstructions and `[Nontrivial]`
  dichotomy witnesses.
-/

@[expose] public section

open CategoryTheory

namespace CategoryTheory.MorphismProperty

section OverUnder

variable {T : Type*} [Category* T] (W : MorphismProperty T) {S : T}

/-- If `W` contains identities, so does `W.over` on the slice category `Over S`. -/
instance instContainsIdentitiesOver [W.ContainsIdentities] :
    (W.over (X := S)).ContainsIdentities where id_mem _ := W.id_mem _

/-- If `W` is stable under composition, so is `W.over` on the slice category `Over S`. -/
instance instIsStableUnderCompositionOver [W.IsStableUnderComposition] :
    (W.over (X := S)).IsStableUnderComposition where comp_mem _ _ hf hg := W.comp_mem _ _ hf hg

/-- If `W` is multiplicative, so is `W.over` on the slice category `Over S`. -/
instance instIsMultiplicativeOver [W.IsMultiplicative] : (W.over (X := S)).IsMultiplicative where

/-- If `W` contains identities, so does `W.under` on the coslice category `Under S`. -/
instance instContainsIdentitiesUnder [W.ContainsIdentities] :
    (W.under (X := S)).ContainsIdentities where id_mem _ := W.id_mem _

/-- If `W` is stable under composition, so is `W.under` on the coslice category `Under S`. -/
instance instIsStableUnderCompositionUnder [W.IsStableUnderComposition] :
    (W.under (X := S)).IsStableUnderComposition where comp_mem _ _ hf hg := W.comp_mem _ _ hf hg

/-- If `W` is multiplicative, so is `W.under` on the coslice category `Under S`. -/
instance instIsMultiplicativeUnder [W.IsMultiplicative] : (W.under (X := S)).IsMultiplicative where

/-- A morphism in `Over S` is an identity morphism if and only if its underlying morphism in `T`
is an identity morphism. -/
lemma identities_over_iff {A B : Over S} (φ : A ⟶ B) :
    identities (Over S) φ ↔ identities T φ.left := by
  refine ⟨fun ⟨_⟩ ↦ id_mem (identities T) _, fun h ↦ ?_⟩
  obtain ⟨Al, ⟨⟨⟩⟩, Ah⟩ := A
  obtain ⟨Bl, ⟨⟨⟩⟩, Bh⟩ := B
  obtain ⟨φl, φr, hφw⟩ := φ
  change Al ⟶ Bl at φl
  have hw : φl ≫ Bh = Ah :=
    CategoryTheory.Over.w (f := ⟨Al, ⟨⟨⟩⟩, Ah⟩) (g := ⟨Bl, ⟨⟨⟩⟩, Bh⟩) ⟨φl, φr, hφw⟩
  change identities T φl at h
  obtain ⟨_⟩ := h
  obtain rfl : Bh = Ah := (Category.id_comp Bh).symm.trans hw
  obtain rfl : φr = 𝟙 _ := Subsingleton.elim _ _
  exact id_mem (identities (Over S)) _

/-- A morphism in `Under S` is an identity morphism if and only if its underlying morphism in `T`
is an identity morphism. -/
lemma identities_under_iff {A B : Under S} (φ : A ⟶ B) :
    identities (Under S) φ ↔ identities T φ.right := by
  refine ⟨fun ⟨_⟩ ↦ id_mem (identities T) _, fun h ↦ ?_⟩
  obtain ⟨⟨⟨⟩⟩, Ar, Ah⟩ := A
  obtain ⟨⟨⟨⟩⟩, Br, Bh⟩ := B
  obtain ⟨φl, φr, hφw⟩ := φ
  change Ar ⟶ Br at φr
  have hw : Ah ≫ φr = Bh :=
    CategoryTheory.Under.w (f := ⟨⟨⟨⟩⟩, Ar, Ah⟩) (g := ⟨⟨⟨⟩⟩, Br, Bh⟩) ⟨φl, φr, hφw⟩
  change identities T φr at h
  obtain ⟨_⟩ := h
  obtain rfl : Bh = Ah := hw.symm.trans (Category.comp_id Ah)
  obtain rfl : φl = 𝟙 _ := Subsingleton.elim _ _
  exact id_mem (identities (Under S)) _

/-- A morphism in a full subcategory `P.FullSubcategory` is an identity morphism if and only if its
underlying morphism in `T` is an identity morphism. -/
lemma identities_fullSubcategory_iff {P : ObjectProperty T} {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    identities P.FullSubcategory f ↔ identities T f.hom := by
  refine ⟨fun ⟨_⟩ ↦ id_mem (identities T) _, fun h ↦ ?_⟩
  obtain ⟨Xo, hX⟩ := X
  obtain ⟨Yo, hY⟩ := Y
  obtain ⟨fh⟩ := f
  dsimp at h fh
  obtain ⟨_⟩ := h
  obtain rfl : hY = hX := Subsingleton.elim _ _
  exact id_mem (identities P.FullSubcategory) _

end OverUnder

section Prod

/-- Componentwise characterization of the product morphism property `W₁.prod W₂` on `C₁ × C₂`. -/
@[simp, grind =]
lemma prod_iff {C₁ C₂ : Type*} [CategoryStruct C₁] [CategoryStruct C₂]
    (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂) {X Y : C₁ × C₂} (f : X ⟶ Y) :
    W₁.prod W₂ f ↔ W₁ f.1 ∧ W₂ f.2 := .rfl

/-- Unfolding equation for `CategoryTheory.MorphismProperty.prod`. -/
lemma prod_def {C₁ C₂ : Type*} [CategoryStruct C₁] [CategoryStruct C₂]
    (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂) :
    W₁.prod W₂ = fun _ _ f ↦ W₁ f.1 ∧ W₂ f.2 := rfl

/-- A morphism in `C₁ × C₂` is an identity morphism if and only if both of its components are
identity morphisms. -/
lemma identities_prod_iff {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    {X Y : C₁ × C₂} (f : X ⟶ Y) :
    identities (C₁ × C₂) f ↔ identities C₁ f.1 ∧ identities C₂ f.2 := by
  refine ⟨fun ⟨_⟩ ↦ ⟨id_mem (identities C₁) _, id_mem (identities C₂) _⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  obtain ⟨X₁, X₂⟩ := X
  obtain ⟨Y₁, Y₂⟩ := Y
  obtain ⟨f₁, f₂⟩ := f
  dsimp at h₁ h₂ f₁ f₂
  obtain ⟨_⟩ := h₁
  obtain ⟨_⟩ := h₂
  exact id_mem (identities (C₁ × C₂)) (X₁, X₂)

namespace Prod

/-- The product of two composition-stable morphism properties is stable under composition. -/
instance isStableUnderComposition {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂)
    [W₁.IsStableUnderComposition] [W₂.IsStableUnderComposition] :
    (W₁.prod W₂).IsStableUnderComposition where
  comp_mem f g hf hg := ⟨W₁.comp_mem f.1 g.1 hf.1 hg.1, W₂.comp_mem f.2 g.2 hf.2 hg.2⟩

/-- The product of two multiplicative morphism properties is multiplicative. -/
instance isMultiplicative {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂)
    [W₁.IsMultiplicative] [W₂.IsMultiplicative] :
    (W₁.prod W₂).IsMultiplicative where

end Prod

end Prod

end CategoryTheory.MorphismProperty

namespace HomotopicalAlgebra

private lemma eq_of_identities {C : Type*} [Category* C] {X Y : C} {f : X ⟶ Y}
    (hf : MorphismProperty.identities C f) : ∃ h : X = Y, f = eqToHom h := by
  obtain ⟨_⟩ := hf
  exact ⟨rfl, rfl⟩

/-! ### Direct and inverse structures
(`\label{def:reedy_direct_inverse}`, `\label{prop:reedy_direct_inverse_equiv}`) -/

/-- A direct structure on a category `C` valued in a well-ordered type `α` assigns to each object
`X : C` a degree `deg X : α` that strictly increases along every non-identity morphism
`f : X ⟶ Y`. -/
@[ext]
structure DirectStructure (C : Type*) [Category* C]
    (α : Type*) [LinearOrder α] [WellFoundedLT α] where
  /-- The object degree map `C → α` of a direct structure. -/
  deg : C → α
  /-- Every non-identity morphism in `C` strictly increases object degree. -/
  lt {X Y : C} (f : X ⟶ Y) (hf : ¬ MorphismProperty.identities C f) : deg X < deg Y

/-- An inverse structure on a category `C` valued in a well-ordered type `α` assigns to each object
`X : C` a degree `deg X : α` that strictly decreases along every non-identity morphism
`f : X ⟶ Y`. -/
@[ext]
structure InverseStructure (C : Type*) [Category* C]
    (α : Type*) [LinearOrder α] [WellFoundedLT α] where
  /-- The object degree map `C → α` of an inverse structure. -/
  deg : C → α
  /-- Every non-identity morphism in `C` strictly decreases object degree. -/
  lt {X Y : C} (f : X ⟶ Y) (hf : ¬ MorphismProperty.identities C f) : deg Y < deg X

section DirectInverseBasic

variable {C : Type*} [Category* C] {α : Type*} [LinearOrder α] [WellFoundedLT α]

namespace DirectStructure

/-- Every morphism in a category equipped with a direct structure is degree-nondecreasing. -/
lemma le (d : DirectStructure C α) {X Y : C} (f : X ⟶ Y) : d.deg X ≤ d.deg Y := by
  by_cases hf : MorphismProperty.identities C f
  · obtain ⟨hXY, _⟩ := eq_of_identities hf; rw [hXY]
  · exact (d.lt f hf).le

/-- In a direct category, any morphism between objects of equal degree is an identity morphism. -/
lemma identities_of_deg_eq (d : DirectStructure C α) {X Y : C} {f : X ⟶ Y}
    (h : d.deg X = d.deg Y) : MorphismProperty.identities C f := by
  by_contra hf; exact h.not_lt (d.lt f hf)

/-- Every endomorphism in a category equipped with a direct structure is the identity. -/
lemma eq_id_of_hom_self (d : DirectStructure C α) {X : C} (f : X ⟶ X) : f = 𝟙 X := by
  obtain ⟨_, hf⟩ := eq_of_identities (d.identities_of_deg_eq rfl (f := f)); simpa using hf

/-- The opposite of a direct structure on `C` is an inverse structure on `Cᵒᵖ` with the same
object degrees. -/
@[simps]
protected def op (d : DirectStructure C α) : InverseStructure Cᵒᵖ α where
  deg X := d.deg X.unop
  lt f hf := d.lt f.unop (by simpa [MorphismProperty.identities_op_iff] using hf)

/-- Recover an inverse structure on `C` from a direct structure on `Cᵒᵖ`. -/
@[simps]
protected def unop (d : DirectStructure Cᵒᵖ α) : InverseStructure C α where
  deg X := d.deg (Opposite.op X)
  lt f hf := d.lt f.op (by simpa [MorphismProperty.identities_op_iff] using hf)

end DirectStructure

namespace InverseStructure

/-- Every morphism in a category equipped with an inverse structure is degree-nonincreasing. -/
lemma le (d : InverseStructure C α) {X Y : C} (f : X ⟶ Y) : d.deg Y ≤ d.deg X := by
  by_cases hf : MorphismProperty.identities C f
  · obtain ⟨hXY, _⟩ := eq_of_identities hf; rw [hXY]
  · exact (d.lt f hf).le

/-- In an inverse category, any morphism between objects of equal degree is an identity morphism. -/
lemma identities_of_deg_eq (d : InverseStructure C α) {X Y : C} {f : X ⟶ Y}
    (h : d.deg X = d.deg Y) : MorphismProperty.identities C f := by
  by_contra hf; exact h.not_gt (d.lt f hf)

/-- Every endomorphism in a category equipped with an inverse structure is the identity. -/
lemma eq_id_of_hom_self (d : InverseStructure C α) {X : C} (f : X ⟶ X) : f = 𝟙 X := by
  obtain ⟨_, hf⟩ := eq_of_identities (d.identities_of_deg_eq rfl (f := f)); simpa using hf

/-- The opposite of an inverse structure on `C` is a direct structure on `Cᵒᵖ` with the same
object degrees. -/
@[simps]
protected def op (d : InverseStructure C α) : DirectStructure Cᵒᵖ α where
  deg X := d.deg X.unop
  lt f hf := d.lt f.unop (by simpa [MorphismProperty.identities_op_iff] using hf)

/-- Recover a direct structure on `C` from an inverse structure on `Cᵒᵖ`. -/
@[simps]
protected def unop (d : InverseStructure Cᵒᵖ α) : DirectStructure C α where
  deg X := d.deg (Opposite.op X)
  lt f hf := d.lt f.op (by simpa [MorphismProperty.identities_op_iff] using hf)

end InverseStructure

namespace DirectStructure

/-- Taking `unop` after `op` recovers a direct structure definitionally. -/
@[simp] lemma unop_op (d : DirectStructure C α) : d.op.unop = d := rfl

/-- Taking `op` after `unop` recovers a direct structure on `Cᵒᵖ` definitionally. -/
@[simp] lemma op_unop (d : DirectStructure Cᵒᵖ α) : d.unop.op = d := rfl

/-- Passing to the opposite category `Cᵒᵖ` identifies direct structures on `C` with inverse
structures on `Cᵒᵖ`. -/
def opEquiv : DirectStructure C α ≃ InverseStructure Cᵒᵖ α where
  toFun d := d.op; invFun d := d.unop; left_inv _ := rfl; right_inv _ := rfl

/-- Applying `DirectStructure.opEquiv` evaluates to `DirectStructure.op`. -/
@[simp, grind =] lemma opEquiv_apply (d : DirectStructure C α) : opEquiv d = d.op := rfl

/-- Applying `DirectStructure.opEquiv.symm` evaluates to `InverseStructure.unop`. -/
@[simp, grind =] lemma opEquiv_symm_apply (d : InverseStructure Cᵒᵖ α) :
    opEquiv.symm d = d.unop := rfl

end DirectStructure

namespace InverseStructure

/-- Taking `unop` after `op` recovers an inverse structure definitionally. -/
@[simp] lemma unop_op (d : InverseStructure C α) : d.op.unop = d := rfl

/-- Taking `op` after `unop` recovers an inverse structure on `Cᵒᵖ` definitionally. -/
@[simp] lemma op_unop (d : InverseStructure Cᵒᵖ α) : d.unop.op = d := rfl

/-- Passing to the opposite category `Cᵒᵖ` identifies inverse structures on `C` with direct
structures on `Cᵒᵖ`. -/
def opEquiv : InverseStructure C α ≃ DirectStructure Cᵒᵖ α where
  toFun d := d.op; invFun d := d.unop; left_inv _ := rfl; right_inv _ := rfl

/-- Applying `InverseStructure.opEquiv` evaluates to `InverseStructure.op`. -/
@[simp, grind =] lemma opEquiv_apply (d : InverseStructure C α) : opEquiv d = d.op := rfl

/-- Applying `InverseStructure.opEquiv.symm` evaluates to `DirectStructure.unop`. -/
@[simp, grind =] lemma opEquiv_symm_apply (d : DirectStructure Cᵒᵖ α) :
    opEquiv.symm d = d.unop := rfl

end InverseStructure

end DirectInverseBasic

section DirectInverseAPI

variable {C : Type*} [Category* C]
  {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]

namespace DirectStructure

/-- View a direct structure on `C` as a one-sided Reedy structure with inverse class
`MorphismProperty.identities C` and direct class `⊤`. -/
@[simps]
def toReedyStructure (d : DirectStructure C α) :
    ReedyStructure (MorphismProperty.identities C) ⊤ α where
  deg := d.deg
  lt₁ _ hf hf' := (hf' hf).elim
  lt₂ f _ hf' := d.lt f hf'
  nonempty_unique {X Y} f :=
    ⟨{ default := ⟨X, 𝟙 X, f, Category.id_comp f, MorphismProperty.id_mem _ X, trivial⟩
       uniq := fun ⟨_, _, p, hfac, hi, _⟩ ↦ by
        obtain ⟨rfl, rfl⟩ := eq_of_identities hi
        obtain rfl : p = f := by simpa using hfac
        rfl }⟩

/-- In the one-sided Reedy structure associated to a direct structure, every morphism has
factorization degree equal to the degree of its domain. -/
@[simp]
lemma toReedyStructure_degHom (d : DirectStructure C α) {X Y : C} (f : X ⟶ Y) :
    d.toReedyStructure.degHom f = d.deg X :=
  d.toReedyStructure.degHom_eq
    ⟨X, 𝟙 X, f, Category.id_comp f, MorphismProperty.id_mem _ X, trivial⟩

/-- Extract a direct structure on `C` from a one-sided Reedy structure with inverse class
`MorphismProperty.identities C` and direct class `⊤`. -/
@[simps]
def ofReedyStructure (r : ReedyStructure (MorphismProperty.identities C) ⊤ α) :
    DirectStructure C α where
  deg := r.deg
  lt f hf := r.lt₂ f trivial hf

/-- Extracting a direct structure from `d.toReedyStructure` recovers `d`. -/
@[simp] lemma ofReedyStructure_toReedyStructure (d : DirectStructure C α) :
    ofReedyStructure d.toReedyStructure = d := rfl

/-- Converting `ofReedyStructure r` back to a Reedy structure recovers `r`. -/
@[simp] lemma toReedyStructure_ofReedyStructure
    (r : ReedyStructure (MorphismProperty.identities C) ⊤ α) :
    (ofReedyStructure r).toReedyStructure = r := by cases r; rfl

/-- Direct structures on `C` valued in `α` correspond bijectively to Reedy structures on `C` with
inverse class `MorphismProperty.identities C` and direct class `⊤`. -/
def equivReedyStructure :
    DirectStructure C α ≃ ReedyStructure (MorphismProperty.identities C) ⊤ α :=
  ⟨toReedyStructure, ofReedyStructure,
    ofReedyStructure_toReedyStructure, toReedyStructure_ofReedyStructure⟩

/-- Applying `DirectStructure.equivReedyStructure` evaluates to `toReedyStructure`. -/
@[simp, grind =] lemma equivReedyStructure_apply (d : DirectStructure C α) :
    equivReedyStructure d = d.toReedyStructure := rfl

/-- Applying `DirectStructure.equivReedyStructure.symm` evaluates to `ofReedyStructure`. -/
@[simp, grind =] lemma equivReedyStructure_symm_apply
    (r : ReedyStructure (MorphismProperty.identities C) ⊤ α) :
    equivReedyStructure.symm r = ofReedyStructure r := rfl

/-- A function `deg : C → α` is the object-degree map of a direct structure on `C` if and only if
it is the object-degree map of a Reedy structure for `(MorphismProperty.identities C, ⊤)`. -/
theorem exists_deg_eq_iff (deg : C → α) :
    (∃ d : DirectStructure C α, d.deg = deg) ↔
      ∃ r : ReedyStructure (MorphismProperty.identities C) ⊤ α, r.deg = deg :=
  ⟨fun ⟨d, hd⟩ ↦ ⟨d.toReedyStructure, hd⟩, fun ⟨r, hr⟩ ↦ ⟨ofReedyStructure r, hr⟩⟩

end DirectStructure

namespace InverseStructure

/-- View an inverse structure on `C` as a one-sided Reedy structure with inverse class `⊤` and
direct class `MorphismProperty.identities C`. -/
@[simps]
def toReedyStructure (d : InverseStructure C α) :
    ReedyStructure ⊤ (MorphismProperty.identities C) α where
  deg := d.deg
  lt₁ f _ hf' := d.lt f hf'
  lt₂ _ hf hf' := (hf' hf).elim
  nonempty_unique {X Y} f :=
    ⟨{ default := ⟨Y, f, 𝟙 Y, Category.comp_id f, trivial, MorphismProperty.id_mem _ Y⟩
       uniq := fun ⟨_, i, _, hfac, _, hp⟩ ↦ by
        obtain ⟨rfl, rfl⟩ := eq_of_identities hp
        obtain rfl : i = f := by simpa using hfac
        rfl }⟩

/-- In the one-sided Reedy structure associated to an inverse structure, every morphism has
factorization degree equal to the degree of its codomain. -/
@[simp]
lemma toReedyStructure_degHom (d : InverseStructure C α) {X Y : C} (f : X ⟶ Y) :
    d.toReedyStructure.degHom f = d.deg Y :=
  d.toReedyStructure.degHom_eq
    ⟨Y, f, 𝟙 Y, Category.comp_id f, trivial, MorphismProperty.id_mem _ Y⟩

/-- Extract an inverse structure on `C` from a one-sided Reedy structure with inverse class `⊤` and
direct class `MorphismProperty.identities C`. -/
@[simps]
def ofReedyStructure (r : ReedyStructure ⊤ (MorphismProperty.identities C) α) :
    InverseStructure C α where
  deg := r.deg
  lt f hf := r.lt₁ f trivial hf

/-- Extracting an inverse structure from `d.toReedyStructure` recovers `d`. -/
@[simp] lemma ofReedyStructure_toReedyStructure (d : InverseStructure C α) :
    ofReedyStructure d.toReedyStructure = d := rfl

/-- Converting `ofReedyStructure r` back to a Reedy structure recovers `r`. -/
@[simp] lemma toReedyStructure_ofReedyStructure
    (r : ReedyStructure ⊤ (MorphismProperty.identities C) α) :
    (ofReedyStructure r).toReedyStructure = r := by cases r; rfl

/-- Inverse structures on `C` valued in `α` correspond bijectively to Reedy structures on `C` with
inverse class `⊤` and direct class `MorphismProperty.identities C`. -/
def equivReedyStructure :
    InverseStructure C α ≃ ReedyStructure ⊤ (MorphismProperty.identities C) α :=
  ⟨toReedyStructure, ofReedyStructure,
    ofReedyStructure_toReedyStructure, toReedyStructure_ofReedyStructure⟩

/-- Applying `InverseStructure.equivReedyStructure` evaluates to `toReedyStructure`. -/
@[simp, grind =] lemma equivReedyStructure_apply (d : InverseStructure C α) :
    equivReedyStructure d = d.toReedyStructure := rfl

/-- Applying `InverseStructure.equivReedyStructure.symm` evaluates to `ofReedyStructure`. -/
@[simp, grind =] lemma equivReedyStructure_symm_apply
    (r : ReedyStructure ⊤ (MorphismProperty.identities C) α) :
    equivReedyStructure.symm r = ofReedyStructure r := rfl

/-- A function `deg : C → α` is the object-degree map of an inverse structure on `C` if and only if
it is the object-degree map of a Reedy structure for `(⊤, MorphismProperty.identities C)`. -/
theorem exists_deg_eq_iff (deg : C → α) :
    (∃ d : InverseStructure C α, d.deg = deg) ↔
      ∃ r : ReedyStructure ⊤ (MorphismProperty.identities C) α, r.deg = deg :=
  ⟨fun ⟨d, hd⟩ ↦ ⟨d.toReedyStructure, hd⟩, fun ⟨r, hr⟩ ↦ ⟨ofReedyStructure r, hr⟩⟩

end InverseStructure

end DirectInverseAPI

/-! ### Degree filtrations and categorical permanence
(`\label{def:reedy_direct_inverse}`, `\label{thm:reedy_permanence}`) -/

namespace ReedyStructure

section Permanence

variable {C : Type*} [Category* C] {W₁ W₂ : MorphismProperty C}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative]
  {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
  (r : ReedyStructure W₁ W₂ α)

/-- Transport a Reedy structure across equalities of its inverse and direct morphism classes while
preserving object degrees definitionally. -/
@[simps]
def copy {W₁' W₂' : MorphismProperty C} [W₁'.IsMultiplicative] [W₂'.IsMultiplicative]
    (h₁ : W₁ = W₁') (h₂ : W₂ = W₂') : ReedyStructure W₁' W₂' α where
  deg := r.deg
  lt₁ f hf hf' := r.lt₁ f (h₁ ▸ hf) hf'
  lt₂ f hf hf' := r.lt₂ f (h₂ ▸ hf) hf'
  nonempty_unique f := by subst h₁; subst h₂; exact r.nonempty_unique f

/-- Transporting a Reedy structure via `copy` preserves morphism factorization degrees. -/
@[simp]
lemma copy_degHom {W₁' W₂' : MorphismProperty C} [W₁'.IsMultiplicative] [W₂'.IsMultiplicative]
    (h₁ : W₁ = W₁') (h₂ : W₂ = W₂') {X Y : C} (f : X ⟶ Y) :
    (r.copy h₁ h₂).degHom f = r.degHom f := by
  subst h₁; subst h₂
  obtain ⟨Z, a, b, ha, hb, hfac, hdeg⟩ := r.exists_fac f
  exact ((r.copy rfl rfl).degHom_eq ⟨Z, a, b, hfac, ha, hb⟩).trans hdeg.symm

/-- The strict degree filtration `{X : C | r.deg X < d}` as an `ObjectProperty C`. -/
def degLT (d : α) : ObjectProperty C := fun X ↦ r.deg X < d

/-- Unfolding equation for `ReedyStructure.degLT`. -/
lemma degLT_def (d : α) : r.degLT d = fun X ↦ r.deg X < d := rfl

/-- An object `X` lies in `r.degLT d` if and only if `r.deg X < d`. -/
@[simp, grind =] lemma mem_degLT_iff (d : α) (X : C) : r.degLT d X ↔ r.deg X < d := .rfl

/-- The closed degree filtration `{X : C | r.deg X ≤ d}` as an `ObjectProperty C`. -/
def degLE (d : α) : ObjectProperty C := fun X ↦ r.deg X ≤ d

/-- Unfolding equation for `ReedyStructure.degLE`. -/
lemma degLE_def (d : α) : r.degLE d = fun X ↦ r.deg X ≤ d := rfl

/-- An object `X` lies in `r.degLE d` if and only if `r.deg X ≤ d`. -/
@[simp, grind =] lemma mem_degLE_iff (d : α) (X : C) : r.degLE d X ↔ r.deg X ≤ d := .rfl

/-- Every object in the strict degree filtration `r.degLT d` lies in `r.degLE d`. -/
lemma degLT_le_degLE (d : α) : r.degLT d ≤ r.degLE d := fun _ hX ↦ hX.le

/-- The strict degree filtration `r.degLT` is monotone in the bound `d`. -/
lemma degLT_mono : Monotone r.degLT := fun _ _ hd _ hX ↦ lt_of_lt_of_le hX hd

/-- The closed degree filtration `r.degLE` is monotone in the bound `d`. -/
lemma degLE_mono : Monotone r.degLE := fun _ _ hd _ hX ↦ hX.trans hd

/-- The strict degree filtration below the bottom degree `⊥` is empty. -/
@[simp] lemma degLT_bot : r.degLT ⊥ = ⊥ := by ext X; simp

/-- The slice category `Over S` over an object `S : C` inherits a Reedy structure by pulling back
inverse morphisms, direct morphisms, and object degrees along `Over.forget S`. -/
@[simps]
def over (S : C) : ReedyStructure (W₁.over (X := S)) (W₂.over (X := S)) α where
  deg A := r.deg A.left
  lt₁ φ hφ hφ' := r.lt₁ φ.left hφ (by simpa [MorphismProperty.identities_over_iff] using hφ')
  lt₂ φ hφ hφ' := r.lt₂ φ.left hφ (by simpa [MorphismProperty.identities_over_iff] using hφ')
  nonempty_unique {A B} φ := by
    obtain ⟨u⟩ := r.nonempty_unique φ.left
    let d := u.default
    refine ⟨{
      default := ⟨Over.mk (d.p ≫ B.hom), Over.homMk d.i (by simp [← Category.assoc, d.fac]),
        Over.homMk d.p, by ext; exact d.fac, d.hi, d.hp⟩
      uniq := fun ⟨⟨Z₁, ⟨⟨⟩⟩, z₁⟩, i₁, p₁, hfac₁, hi₁, hp₁⟩ ↦ ?_ }⟩
    have h₁ :
        (⟨Z₁, i₁.left, p₁.left, congr(($hfac₁).left), hi₁, hp₁⟩ :
          W₁.MapFactorizationData W₂ φ.left) = d := u.uniq _
    obtain rfl : Z₁ = d.Z := congr(($h₁).Z)
    have hi_eq : i₁.left = d.i := by simpa using congr(($h₁).i)
    have hp_eq : p₁.left = d.p := by simpa using congr(($h₁).p)
    obtain rfl : z₁ = d.p ≫ B.hom := (Over.w p₁).symm.trans (by rw [hp_eq])
    congr 1 <;> ext <;> assumption

/-- In the slice Reedy structure `r.over S`, the factorization degree of `φ` is `r.degHom φ.left`.
-/
@[simp]
lemma over_degHom (S : C) {A B : Over S} (φ : A ⟶ B) :
    (r.over S).degHom φ = r.degHom φ.left := by
  obtain ⟨Z, a, b, ha, hb, hfac, hdeg⟩ := r.exists_fac φ.left
  exact ((r.over S).degHom_eq ⟨Over.mk (b ≫ B.hom),
    Over.homMk a (by simp [← Category.assoc, hfac]), Over.homMk b,
    by ext; exact hfac, ha, hb⟩).trans hdeg.symm

/-- The coslice category `Under S` under an object `S : C` inherits a Reedy structure by pulling
back inverse morphisms, direct morphisms, and object degrees along `Under.forget S`. -/
@[simps]
def under (S : C) : ReedyStructure (W₁.under (X := S)) (W₂.under (X := S)) α where
  deg A := r.deg A.right
  lt₁ φ hφ hφ' := r.lt₁ φ.right hφ (by simpa [MorphismProperty.identities_under_iff] using hφ')
  lt₂ φ hφ hφ' := r.lt₂ φ.right hφ (by simpa [MorphismProperty.identities_under_iff] using hφ')
  nonempty_unique {A B} φ := by
    obtain ⟨u⟩ := r.nonempty_unique φ.right
    let d := u.default
    refine ⟨{
      default := ⟨Under.mk (A.hom ≫ d.i), Under.homMk d.i,
        Under.homMk d.p (by simp [Category.assoc, d.fac]), by ext; exact d.fac, d.hi, d.hp⟩
      uniq := fun ⟨⟨⟨⟨⟩⟩, Z₁, z₁⟩, i₁, p₁, hfac₁, hi₁, hp₁⟩ ↦ ?_ }⟩
    have h₁ :
        (⟨Z₁, i₁.right, p₁.right, congr(($hfac₁).right), hi₁, hp₁⟩ :
          W₁.MapFactorizationData W₂ φ.right) = d := u.uniq _
    obtain rfl : Z₁ = d.Z := congr(($h₁).Z)
    have hi_eq : i₁.right = d.i := by simpa using congr(($h₁).i)
    have hp_eq : p₁.right = d.p := by simpa using congr(($h₁).p)
    obtain rfl : z₁ = A.hom ≫ d.i := (Under.w i₁).symm.trans (by rw [hi_eq])
    congr 1 <;> ext <;> assumption

/-- In the coslice Reedy structure `r.under S`, the factorization degree of `φ` is
`r.degHom φ.right`. -/
@[simp]
lemma under_degHom (S : C) {A B : Under S} (φ : A ⟶ B) :
    (r.under S).degHom φ = r.degHom φ.right := by
  obtain ⟨Z, a, b, ha, hb, hfac, hdeg⟩ := r.exists_fac φ.right
  exact ((r.under S).degHom_eq ⟨Under.mk (A.hom ≫ a), Under.homMk a,
    Under.homMk b (by simp [Category.assoc, hfac]), by ext; exact hfac, ha, hb⟩).trans hdeg.symm

/-- Any full subcategory `P.FullSubcategory` closed under intermediate objects of Reedy
factorizations inherits a Reedy structure by restricting `W₁`, `W₂`, and `r.deg` along `P.ι`. -/
@[simps]
def fullSubcategory (P : ObjectProperty C)
    (hP : ∀ {X Y : C} (f : X ⟶ Y), P X → P Y → P (r.mapFactorizationData f).Z) :
    ReedyStructure (W₁.inverseImage P.ι) (W₂.inverseImage P.ι) α where
  deg X := r.deg X.obj
  lt₁ f hf hf' := r.lt₁ f.hom hf
    (by simpa [MorphismProperty.identities_fullSubcategory_iff] using hf')
  lt₂ f hf hf' := r.lt₂ f.hom hf
    (by simpa [MorphismProperty.identities_fullSubcategory_iff] using hf')
  nonempty_unique {X Y} f := by
    obtain ⟨u⟩ := r.nonempty_unique f.hom
    let d := u.default
    have hd_eq : d = r.mapFactorizationData f.hom := Subsingleton.elim _ _
    have hZ : P d.Z := hd_eq.symm ▸ hP f.hom X.property Y.property
    refine ⟨{
      default := ⟨⟨d.Z, hZ⟩, ObjectProperty.homMk d.i, ObjectProperty.homMk d.p,
        ObjectProperty.hom_ext _ d.fac, d.hi, d.hp⟩
      uniq := fun ⟨⟨Z₁, hZ₁⟩, i₁, p₁, hfac₁, hi₁, hp₁⟩ ↦ ?_ }⟩
    have h₁ :
        (⟨Z₁, i₁.hom, p₁.hom, congr(($hfac₁).hom), hi₁, hp₁⟩ :
          W₁.MapFactorizationData W₂ f.hom) = d := u.uniq _
    obtain rfl : Z₁ = d.Z := congr(($h₁).Z)
    have hi_eq : i₁.hom = d.i := by simpa using congr(($h₁).i)
    have hp_eq : p₁.hom = d.p := by simpa using congr(($h₁).p)
    obtain rfl : hZ₁ = hZ := Subsingleton.elim _ _
    congr 1 <;> exact ObjectProperty.hom_ext _ ‹_›

/-- In the restricted Reedy structure `r.fullSubcategory P hP`, the factorization degree of `f` is
`r.degHom f.hom`. -/
@[simp]
lemma fullSubcategory_degHom (P : ObjectProperty C)
    (hP : ∀ {X Y : C} (f : X ⟶ Y), P X → P Y → P (r.mapFactorizationData f).Z)
    {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    (r.fullSubcategory P hP).degHom f = r.degHom f.hom := by
  let d := r.mapFactorizationData f.hom
  exact ((r.fullSubcategory P hP).degHom_eq ⟨⟨d.Z, hP f.hom X.property Y.property⟩,
    ObjectProperty.homMk d.i, ObjectProperty.homMk d.p,
    ObjectProperty.hom_ext _ d.fac, d.hi, d.hp⟩).trans (r.degHom_eq d).symm

/-- Any full subcategory `P.FullSubcategory` whose object predicate `P` is downward-closed with
respect to `r.deg` inherits a Reedy structure. -/
@[simps!]
def fullSubcategoryOfDownwardClosed (P : ObjectProperty C)
    (hP : ∀ {X Z : C}, P X → r.deg Z ≤ r.deg X → P Z) :
    ReedyStructure (W₁.inverseImage P.ι) (W₂.inverseImage P.ι) α :=
  r.fullSubcategory P fun f hX _ ↦
    hP hX (r.le₁ (r.mapFactorizationData f).i (r.mapFactorizationData f).hi)

/-- Unfolding equation for `ReedyStructure.fullSubcategoryOfDownwardClosed`. -/
lemma fullSubcategoryOfDownwardClosed_def (P : ObjectProperty C)
    (hP : ∀ {X Z : C}, P X → r.deg Z ≤ r.deg X → P Z) :
    r.fullSubcategoryOfDownwardClosed P hP =
      r.fullSubcategory P fun f hX _ ↦
        hP hX (r.le₁ (r.mapFactorizationData f).i (r.mapFactorizationData f).hi) := rfl

/-- In `r.fullSubcategoryOfDownwardClosed P hP`, the factorization degree of `f` is
`r.degHom f.hom`. -/
@[simp]
lemma fullSubcategoryOfDownwardClosed_degHom (P : ObjectProperty C)
    (hP : ∀ {X Z : C}, P X → r.deg Z ≤ r.deg X → P Z)
    {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    (r.fullSubcategoryOfDownwardClosed P hP).degHom f = r.degHom f.hom := by
  rw [fullSubcategoryOfDownwardClosed_def, r.fullSubcategory_degHom]

/-- The canonical Reedy structure on the strict degree filtration `(r.degLT d).FullSubcategory`. -/
@[simps!]
def degLTReedyStructure (d : α) :
    ReedyStructure (W₁.inverseImage (r.degLT d).ι) (W₂.inverseImage (r.degLT d).ι) α :=
  r.fullSubcategoryOfDownwardClosed (r.degLT d) fun hX hZX ↦
    (r.mem_degLT_iff d _).mpr (lt_of_le_of_lt hZX ((r.mem_degLT_iff d _).mp hX))

/-- Unfolding equation for `ReedyStructure.degLTReedyStructure`. -/
lemma degLTReedyStructure_def (d : α) :
    r.degLTReedyStructure d =
      r.fullSubcategoryOfDownwardClosed (r.degLT d) fun hX hZX ↦
        (r.mem_degLT_iff d _).mpr (lt_of_le_of_lt hZX ((r.mem_degLT_iff d _).mp hX)) := rfl

/-- In `r.degLTReedyStructure d`, the factorization degree of `f` is `r.degHom f.hom`. -/
@[simp]
lemma degLTReedyStructure_degHom (d : α)
    {X Y : (r.degLT d).FullSubcategory} (f : X ⟶ Y) :
    (r.degLTReedyStructure d).degHom f = r.degHom f.hom := by
  rw [degLTReedyStructure_def, r.fullSubcategoryOfDownwardClosed_degHom]

/-- The canonical Reedy structure on the closed degree filtration `(r.degLE d).FullSubcategory`. -/
@[simps!]
def degLEReedyStructure (d : α) :
    ReedyStructure (W₁.inverseImage (r.degLE d).ι) (W₂.inverseImage (r.degLE d).ι) α :=
  r.fullSubcategoryOfDownwardClosed (r.degLE d) fun hX hZX ↦
    (r.mem_degLE_iff d _).mpr (hZX.trans ((r.mem_degLE_iff d _).mp hX))

/-- Unfolding equation for `ReedyStructure.degLEReedyStructure`. -/
lemma degLEReedyStructure_def (d : α) :
    r.degLEReedyStructure d =
      r.fullSubcategoryOfDownwardClosed (r.degLE d) fun hX hZX ↦
        (r.mem_degLE_iff d _).mpr (hZX.trans ((r.mem_degLE_iff d _).mp hX)) := rfl

/-- In `r.degLEReedyStructure d`, the factorization degree of `f` is `r.degHom f.hom`. -/
@[simp]
lemma degLEReedyStructure_degHom (d : α)
    {X Y : (r.degLE d).FullSubcategory} (f : X ⟶ Y) :
    (r.degLEReedyStructure d).degHom f = r.degHom f.hom := by
  rw [degLEReedyStructure_def, r.fullSubcategoryOfDownwardClosed_degHom]

end Permanence

section Prod

/-- The product `C₁ × C₂` of two `ℕ`-graded Reedy categories carries an `ℕ`-graded Reedy structure
with componentwise inverse and direct morphism classes and total degree
`r₁.deg X.1 + r₂.deg X.2`. -/
@[simps]
def prod {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    {W₁ W₂ : MorphismProperty C₁} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {V₁ V₂ : MorphismProperty C₂} [V₁.IsMultiplicative] [V₂.IsMultiplicative]
    (r₁ : ReedyStructure W₁ W₂ ℕ) (r₂ : ReedyStructure V₁ V₂ ℕ) :
    ReedyStructure (W₁.prod V₁) (W₂.prod V₂) ℕ where
  deg X := r₁.deg X.1 + r₂.deg X.2
  lt₁ f hf hf' := by
    by_cases h₁ : MorphismProperty.identities C₁ f.1
    · have h₂ : ¬ MorphismProperty.identities C₂ f.2 := fun h₂ ↦
        hf' ((MorphismProperty.identities_prod_iff f).mpr ⟨h₁, h₂⟩)
      exact Nat.add_lt_add_of_le_of_lt (r₁.le₁ f.1 hf.1) (r₂.lt₁ f.2 hf.2 h₂)
    · exact Nat.add_lt_add_of_lt_of_le (r₁.lt₁ f.1 hf.1 h₁) (r₂.le₁ f.2 hf.2)
  lt₂ f hf hf' := by
    by_cases h₁ : MorphismProperty.identities C₁ f.1
    · have h₂ : ¬ MorphismProperty.identities C₂ f.2 := fun h₂ ↦
        hf' ((MorphismProperty.identities_prod_iff f).mpr ⟨h₁, h₂⟩)
      exact Nat.add_lt_add_of_le_of_lt (r₁.le₂ f.1 hf.1) (r₂.lt₂ f.2 hf.2 h₂)
    · exact Nat.add_lt_add_of_lt_of_le (r₁.lt₂ f.1 hf.1 h₁) (r₂.le₂ f.2 hf.2)
  nonempty_unique {X Y} f := by
    obtain ⟨u₁⟩ := r₁.nonempty_unique f.1
    obtain ⟨u₂⟩ := r₂.nonempty_unique f.2
    let d₁ := u₁.default
    let d₂ := u₂.default
    refine ⟨{
      default := ⟨(d₁.Z, d₂.Z), (d₁.i, d₂.i), (d₁.p, d₂.p),
        Prod.ext d₁.fac d₂.fac, ⟨d₁.hi, d₂.hi⟩, ⟨d₁.hp, d₂.hp⟩⟩
      uniq := fun ⟨⟨Z₁, Z₂⟩, ⟨i₁, i₂⟩, ⟨p₁, p₂⟩, hfac, ⟨hi₁, hi₂⟩, ⟨hp₁, hp₂⟩⟩ ↦ ?_ }⟩
    have h₁ :
        (⟨Z₁, i₁, p₁, congr(($hfac).1), hi₁, hp₁⟩ : W₁.MapFactorizationData W₂ f.1) = d₁ :=
      u₁.uniq _
    have h₂ :
        (⟨Z₂, i₂, p₂, congr(($hfac).2), hi₂, hp₂⟩ : V₁.MapFactorizationData V₂ f.2) = d₂ :=
      u₂.uniq _
    obtain rfl : Z₁ = d₁.Z := congr(($h₁).Z)
    obtain rfl : Z₂ = d₂.Z := congr(($h₂).Z)
    obtain rfl : i₁ = d₁.i := by simpa using congr(($h₁).i)
    obtain rfl : p₁ = d₁.p := by simpa using congr(($h₁).p)
    obtain rfl : i₂ = d₂.i := by simpa using congr(($h₂).i)
    obtain rfl : p₂ = d₂.p := by simpa using congr(($h₂).p)
    rfl

/-- In the product Reedy structure `r₁.prod r₂`, the factorization degree of `f` is the sum
`r₁.degHom f.1 + r₂.degHom f.2`. -/
@[simp]
lemma prod_degHom {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    {W₁ W₂ : MorphismProperty C₁} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {V₁ V₂ : MorphismProperty C₂} [V₁.IsMultiplicative] [V₂.IsMultiplicative]
    (r₁ : ReedyStructure W₁ W₂ ℕ) (r₂ : ReedyStructure V₁ V₂ ℕ)
    {X Y : C₁ × C₂} (f : X ⟶ Y) :
    (r₁.prod r₂).degHom f = r₁.degHom f.1 + r₂.degHom f.2 := by
  obtain ⟨Z₁, a₁, b₁, ha₁, hb₁, hfac₁, hdeg₁⟩ := r₁.exists_fac f.1
  obtain ⟨Z₂, a₂, b₂, ha₂, hb₂, hfac₂, hdeg₂⟩ := r₂.exists_fac f.2
  rw [hdeg₁, hdeg₂]
  exact (r₁.prod r₂).degHom_eq
    ⟨(Z₁, Z₂), (a₁, a₂), (b₁, b₂), Prod.ext hfac₁ hfac₂, ⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩

end Prod

end ReedyStructure

/-! ### Ordinal poset examples and non-Reedy obstructions (`\label{cor:reedy_examples}`) -/

section OrdinalExamples

/-- Any strictly monotone function `deg : P → α` from a partial order `P` to a well-ordered type
`α` defines a direct structure on `P` viewed as a thin category. -/
@[simps]
def DirectStructure.ofStrictMono {P : Type*} [PartialOrder P]
    {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (deg : P → α) (hdeg : StrictMono deg) : DirectStructure P α where
  deg := deg
  lt {x y} f hf := hdeg <| lt_of_le_of_ne (leOfHom f) fun hxy ↦ hf <| by
    subst hxy; obtain rfl : f = 𝟙 x := Subsingleton.elim _ _; exact ⟨_⟩

/-- Any strictly antitone function `deg : P → α` from a partial order `P` to a well-ordered type
`α` defines an inverse structure on `P` viewed as a thin category. -/
@[simps]
def InverseStructure.ofStrictAnti {P : Type*} [PartialOrder P]
    {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (deg : P → α) (hdeg : StrictAnti deg) : InverseStructure P α where
  deg := deg
  lt {x y} f hf := hdeg <| lt_of_le_of_ne (leOfHom f) fun hxy ↦ hf <| by
    subst hxy; obtain rfl : f = 𝟙 x := Subsingleton.elim _ _; exact ⟨_⟩

/-- The canonical `ℕ`-graded direct structure on the finite ordinal poset category `Fin n` with
`deg := Fin.val` (in particular covering `[n] = Fin (n + 1)` for every `n : ℕ`). -/
@[simps!]
def DirectStructure.fin (n : ℕ) : DirectStructure (Fin n) ℕ :=
  DirectStructure.ofStrictMono Fin.val fun _ _ h ↦ h

/-- Unfolding equation for `DirectStructure.fin`. -/
lemma DirectStructure.fin_def (n : ℕ) :
    DirectStructure.fin n = DirectStructure.ofStrictMono Fin.val fun _ _ h ↦ h := rfl

/-- The canonical `ℕ`-graded direct Reedy structure on `Fin n` with `deg := Fin.val`. -/
@[simps!] def ReedyStructure.fin (n : ℕ) :
    ReedyStructure (MorphismProperty.identities (Fin n)) ⊤ ℕ :=
  (DirectStructure.fin n).toReedyStructure

/-- Unfolding equation for `ReedyStructure.fin`. -/
lemma ReedyStructure.fin_def (n : ℕ) :
    ReedyStructure.fin n = (DirectStructure.fin n).toReedyStructure := rfl

/-- The canonical `ℕ`-graded direct structure on the poset category `ℕ` with `deg := id`. -/
@[simps!] def DirectStructure.nat : DirectStructure ℕ ℕ :=
  DirectStructure.ofStrictMono id strictMono_id

/-- Unfolding equation for `DirectStructure.nat`. -/
lemma DirectStructure.nat_def :
    DirectStructure.nat = DirectStructure.ofStrictMono id strictMono_id := rfl

/-- The canonical `ℕ`-graded direct Reedy structure on the poset category `ℕ` with `deg := id`. -/
@[simps!] def ReedyStructure.nat : ReedyStructure (MorphismProperty.identities ℕ) ⊤ ℕ :=
  DirectStructure.nat.toReedyStructure

/-- Unfolding equation for `ReedyStructure.nat`. -/
lemma ReedyStructure.nat_def : ReedyStructure.nat = DirectStructure.nat.toReedyStructure := rfl

/-- The canonical `ℕ`-graded inverse structure on `(Fin n)ᵒᵖ` with `deg X := X.unop.val`. -/
@[simps!] def InverseStructure.finOp (n : ℕ) : InverseStructure (Fin n)ᵒᵖ ℕ :=
  (DirectStructure.fin n).op

/-- Unfolding equation for `InverseStructure.finOp`. -/
lemma InverseStructure.finOp_def (n : ℕ) :
    InverseStructure.finOp n = (DirectStructure.fin n).op := rfl

/-- The canonical `ℕ`-graded inverse Reedy structure on `(Fin n)ᵒᵖ` with `deg X := X.unop.val`. -/
@[simps!] def ReedyStructure.finOp (n : ℕ) :
    ReedyStructure ⊤ (MorphismProperty.identities (Fin n)ᵒᵖ) ℕ :=
  (InverseStructure.finOp n).toReedyStructure

/-- Unfolding equation for `ReedyStructure.finOp`. -/
lemma ReedyStructure.finOp_def (n : ℕ) :
    ReedyStructure.finOp n = (InverseStructure.finOp n).toReedyStructure := rfl

/-- The canonical `ℕ`-graded inverse structure on `ℕᵒᵖ` with `deg X := X.unop`. -/
@[simps!] def InverseStructure.natOp : InverseStructure ℕᵒᵖ ℕ := DirectStructure.nat.op

/-- Unfolding equation for `InverseStructure.natOp`. -/
lemma InverseStructure.natOp_def : InverseStructure.natOp = DirectStructure.nat.op := rfl

/-- The canonical `ℕ`-graded inverse Reedy structure on `ℕᵒᵖ` with `deg X := X.unop`. -/
@[simps!] def ReedyStructure.natOp : ReedyStructure ⊤ (MorphismProperty.identities ℕᵒᵖ) ℕ :=
  InverseStructure.natOp.toReedyStructure

/-- Unfolding equation for `ReedyStructure.natOp`. -/
lemma ReedyStructure.natOp_def :
    ReedyStructure.natOp = InverseStructure.natOp.toReedyStructure := rfl

end OrdinalExamples

section NonReedyObstructions

namespace ReedyStructure

/-- If a category `C` possesses at least one non-identity isomorphism, then `C` admits no Reedy
structure for any multiplicative morphism classes `W₁`, `W₂` and any well-ordered degree type
`α`. -/
theorem isEmpty_of_exists_iso_not_identities {C : Type*} [Category* C]
    (W₁ W₂ : MorphismProperty C) [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    (α : Type*) [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (h : ∃ (X Y : C) (e : X ≅ Y), ¬ MorphismProperty.identities C e.hom) :
    IsEmpty (ReedyStructure W₁ W₂ α) :=
  ⟨fun r ↦ let ⟨_, _, e, he⟩ := h
    he (r.identities_of_prop₁_of_eq (r.prop₁_of_iso e) (r.deg_eq_of_iso e))⟩

/-- The one-object groupoid `SingleObj G` of any nontrivial group `G` admits no Reedy structure for
any multiplicative morphism classes `W₁`, `W₂` and any well-ordered degree type `α`. -/
instance instIsEmptySingleObj {G : Type*} [Group G] [Nontrivial G]
    (W₁ W₂ : MorphismProperty (SingleObj G)) [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    (α : Type*) [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α] :
    IsEmpty (ReedyStructure W₁ W₂ α) := by
  refine isEmpty_of_exists_iso_not_identities W₁ W₂ α ?_
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let x : SingleObj G := SingleObj.star G
  let e : x ≅ x := ⟨g, g⁻¹, inv_mul_cancel g, mul_inv_cancel g⟩
  refine ⟨x, x, e, fun h ↦ hg ?_⟩
  obtain ⟨_, heq⟩ := eq_of_identities h
  simpa [e, SingleObj.id_as_one] using heq

/-- For any nontrivial group `G`, the one-object groupoid `SingleObj G` admits no Reedy structure
for any multiplicative morphism classes `W₁`, `W₂` and any well-ordered degree type `α`. -/
theorem isEmpty_singleObj {G : Type*} [Group G] [Nontrivial G]
    (W₁ W₂ : MorphismProperty (SingleObj G)) [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    (α : Type*) [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α] :
    IsEmpty (ReedyStructure W₁ W₂ α) := inferInstance

/-- Concrete nontrivial groupoid obstruction: `SingleObj (Multiplicative (ZMod 2))` admits no Reedy
structure for any multiplicative morphism classes `W₁`, `W₂` and any well-ordered degree type
`α`. -/
theorem isEmpty_singleObj_multiplicative_zmod_two
    (W₁ W₂ : MorphismProperty (SingleObj (Multiplicative (ZMod 2))))
    [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    (α : Type*) [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α] :
    IsEmpty (ReedyStructure W₁ W₂ α) := inferInstance

/-- Positive `[Nontrivial (Fin 2)]` witness: the walking arrow category `Fin 2` admits an
`ℕ`-graded Reedy structure for `(MorphismProperty.identities (Fin 2), ⊤)`. -/
theorem nonempty_identities_top_fin_two :
    Nonempty (ReedyStructure (MorphismProperty.identities (Fin 2)) ⊤ ℕ) :=
  ⟨ReedyStructure.fin 2⟩

/-- Negative `[Nontrivial (Fin 2)]` witness: on the walking arrow category `Fin 2`, the pair
`(⊤, ⊤)` admits no Reedy structure valued in any well-ordered degree type `α`. -/
instance instIsEmptyTopTopFinTwo
    (α : Type*) [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α] :
    IsEmpty (ReedyStructure (⊤ : MorphismProperty (Fin 2)) ⊤ α) := by
  refine ⟨fun r ↦ ?_⟩
  let f : (0 : Fin 2) ⟶ (1 : Fin 2) := homOfLE (Nat.zero_le 1)
  have hf : ¬ MorphismProperty.identities (Fin 2) f := fun h ↦
    Fin.zero_ne_one (eq_of_identities h).1
  exact lt_asymm (r.lt₁ f trivial hf) (r.lt₂ f trivial hf)

/-- On the walking arrow category `Fin 2`, the pair `(⊤, ⊤)` admits no `ℕ`-graded Reedy
structure. -/
theorem isEmpty_top_top_fin_two :
    IsEmpty (ReedyStructure (⊤ : MorphismProperty (Fin 2)) ⊤ ℕ) := inferInstance

/-- Concrete `[Nontrivial (Fin 2)]` dichotomy on the walking arrow category `Fin 2`:
`(MorphismProperty.identities (Fin 2), ⊤)` admits an `ℕ`-graded Reedy structure whereas `(⊤, ⊤)`
does not. -/
theorem fin_two_dichotomy :
    Nonempty (ReedyStructure (MorphismProperty.identities (Fin 2)) ⊤ ℕ) ∧
      IsEmpty (ReedyStructure (⊤ : MorphismProperty (Fin 2)) ⊤ ℕ) :=
  ⟨nonempty_identities_top_fin_two, isEmpty_top_top_fin_two⟩

end ReedyStructure

/-- Non-tautology witness on `Fin 2`: `Fin.val` is the degree map of a `DirectStructure (Fin 2) ℕ`,
whereas the constant map `0` is not. -/
theorem DirectStructure.not_exists_const_deg_fin_two :
    (∃ d : DirectStructure (Fin 2) ℕ, d.deg = Fin.val) ∧
      ¬ ∃ d : DirectStructure (Fin 2) ℕ, d.deg = fun _ ↦ 0 := by
  refine ⟨⟨DirectStructure.fin 2, rfl⟩, fun ⟨d, hd⟩ ↦ ?_⟩
  let f : (0 : Fin 2) ⟶ (1 : Fin 2) := homOfLE (Nat.zero_le 1)
  have hf : ¬ MorphismProperty.identities (Fin 2) f := fun h ↦
    Fin.zero_ne_one (eq_of_identities h).1
  have hlt := d.lt f hf
  simp [hd] at hlt

/-- Non-tautology witness on `Fin 2`: `k ↦ 1 - k.val` is the degree map of an
`InverseStructure (Fin 2) ℕ`, whereas the constant map `0` is not. -/
theorem InverseStructure.not_exists_const_deg_fin_two :
    (∃ d : InverseStructure (Fin 2) ℕ, d.deg = fun k : Fin 2 ↦ 1 - k.val) ∧
      ¬ ∃ d : InverseStructure (Fin 2) ℕ, d.deg = fun _ ↦ 0 := by
  refine ⟨⟨InverseStructure.ofStrictAnti (fun k : Fin 2 ↦ 1 - k.val) fun a b hab ↦ ?_, rfl⟩,
    fun ⟨d, hd⟩ ↦ ?_⟩
  · fin_cases a <;> fin_cases b <;> simp at hab ⊢
  · let f : (0 : Fin 2) ⟶ (1 : Fin 2) := homOfLE (Nat.zero_le 1)
    have hf : ¬ MorphismProperty.identities (Fin 2) f := fun h ↦
      Fin.zero_ne_one (eq_of_identities h).1
    have hlt := d.lt f hf
    simp [hd] at hlt

end NonReedyObstructions

end HomotopicalAlgebra

/-! ### Truncated simplicial and bisimplicial Reedy structures (`\label{cor:reedy_examples}`) -/

namespace SimplexCategory

namespace Truncated

/-- In `SimplexCategory.Truncated n`, epimorphisms are precisely the morphisms whose underlying
morphism in `SimplexCategory` is an epimorphism. -/
lemma epimorphisms_inverseImage_inclusion (n : ℕ) :
    (MorphismProperty.epimorphisms SimplexCategory).inverseImage (inclusion n) =
      MorphismProperty.epimorphisms (Truncated n) := by
  ext X Y f; simp [MorphismProperty.epimorphisms.iff, Truncated.epi_iff]

/-- In `SimplexCategory.Truncated n`, monomorphisms are precisely the morphisms whose underlying
morphism in `SimplexCategory` is a monomorphism. -/
lemma monomorphisms_inverseImage_inclusion (n : ℕ) :
    (MorphismProperty.monomorphisms SimplexCategory).inverseImage (inclusion n) =
      MorphismProperty.monomorphisms (Truncated n) := by
  ext X Y f; simp [MorphismProperty.monomorphisms.iff, Truncated.mono_iff]

/-- The canonical `ℕ`-graded Reedy structure on the `n`-truncated simplex category
`SimplexCategory.Truncated n`, inherited from `SimplexCategory.reedyStructure` as the closed degree
filtration `len ≤ n`. -/
def reedyStructure (n : ℕ) :
    HomotopicalAlgebra.ReedyStructure
      (MorphismProperty.epimorphisms (Truncated n))
      (MorphismProperty.monomorphisms (Truncated n)) ℕ :=
  (SimplexCategory.reedyStructure.fullSubcategoryOfDownwardClosed
      (fun a : SimplexCategory ↦ a.len ≤ n) fun hX hZX ↦ hZX.trans hX).copy
    (epimorphisms_inverseImage_inclusion n)
    (monomorphisms_inverseImage_inclusion n)

/-- Unfolding equation for `SimplexCategory.Truncated.reedyStructure`. -/
lemma reedyStructure_def (n : ℕ) :
    reedyStructure n =
      (SimplexCategory.reedyStructure.fullSubcategoryOfDownwardClosed
          (fun a : SimplexCategory ↦ a.len ≤ n) fun hX hZX ↦ hZX.trans hX).copy
        (epimorphisms_inverseImage_inclusion n)
        (monomorphisms_inverseImage_inclusion n) := rfl

/-- The object degree of `X : SimplexCategory.Truncated n` in `reedyStructure n` is `X.obj.len`. -/
@[simp, grind =] lemma reedyStructure_deg (n : ℕ) (X : Truncated n) :
    (reedyStructure n).deg X = X.obj.len := rfl

/-- The factorization degree of a morphism `f` in `SimplexCategory.Truncated n` agrees with its
factorization degree in `SimplexCategory`. -/
@[simp]
lemma reedyStructure_degHom (n : ℕ) {X Y : Truncated n} (f : X ⟶ Y) :
    (reedyStructure n).degHom f = SimplexCategory.reedyStructure.degHom f.hom := by
  rw [reedyStructure_def, HomotopicalAlgebra.ReedyStructure.copy_degHom,
    HomotopicalAlgebra.ReedyStructure.fullSubcategoryOfDownwardClosed_degHom]

end Truncated

/-- The canonical `ℕ`-graded Reedy structure on the bisimplicial category
`SimplexCategory × SimplexCategory`, with componentwise epimorphisms as inverse morphisms,
componentwise monomorphisms as direct morphisms, and total degree `X.1.len + X.2.len`. -/
def bisimplicialReedyStructure :
    HomotopicalAlgebra.ReedyStructure
      ((MorphismProperty.epimorphisms SimplexCategory).prod
        (MorphismProperty.epimorphisms SimplexCategory))
      ((MorphismProperty.monomorphisms SimplexCategory).prod
        (MorphismProperty.monomorphisms SimplexCategory)) ℕ :=
  SimplexCategory.reedyStructure.prod SimplexCategory.reedyStructure

/-- Unfolding equation for `SimplexCategory.bisimplicialReedyStructure`. -/
lemma bisimplicialReedyStructure_def :
    bisimplicialReedyStructure =
      SimplexCategory.reedyStructure.prod SimplexCategory.reedyStructure := rfl

/-- The object degree of `X` in `bisimplicialReedyStructure` is `X.1.len + X.2.len`. -/
@[simp, grind =] lemma bisimplicialReedyStructure_deg (X : SimplexCategory × SimplexCategory) :
    bisimplicialReedyStructure.deg X = X.1.len + X.2.len := rfl

/-- The factorization degree of a morphism `f` in `bisimplicialReedyStructure` is the sum of the
simplicial factorization degrees of `f.1` and `f.2`. -/
@[simp]
lemma bisimplicialReedyStructure_degHom
    {X Y : SimplexCategory × SimplexCategory} (f : X ⟶ Y) :
    bisimplicialReedyStructure.degHom f =
      SimplexCategory.reedyStructure.degHom f.1 + SimplexCategory.reedyStructure.degHom f.2 :=
  SimplexCategory.reedyStructure.prod_degHom SimplexCategory.reedyStructure f

end SimplexCategory
