module

public import PaperLib.CategoryTheory.FiberedCategory.Bivariant.Basic
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts

/-!
# Cohomology Operations, Sectional Maps, and Quillen Duality

This module develops unstable and generalized cohomology operations on a contravariant functor
`F : Cᵒᵖ ⥤ Type w` over an arbitrary category `C`, together with sectional morphisms, pullback
stability of sections across Cartesian squares, sectional generalized operations, and Quillen's
section–projection duality for binary product projections.

## Main definitions
- `PaperLib.CategoryTheory.CohomologyOp`, `PaperLib.CategoryTheory.CohomologyOp.instMonoid`,
  `PaperLib.CategoryTheory.CohomologyOp.ofGrothendieckSetTrans`: unstable cohomology operations
  (natural endomorphisms `F ⟶ F`), their composition monoid structure, and operations induced by
  endomorphism Grothendieck transformations.
- `PaperLib.CategoryTheory.PointedCohomologyOp`,
  `PaperLib.CategoryTheory.PointedCohomologyOp.instMonoid`,
  `PaperLib.CategoryTheory.PointedCohomologyOp.toSubmonoid`,
  `PaperLib.CategoryTheory.PointedCohomologyOp.equivSubmonoid`,
  `PaperLib.CategoryTheory.PointedCohomologyOp.zero`: basepoint-preserving cohomology operations,
  their submonoid inside `CohomologyOp F`, and the constant zero operation.
- `PaperLib.CategoryTheory.GeneralizedCohomologyOp`,
  `PaperLib.CategoryTheory.GeneralizedCohomologyOp.toCohomologyOp`: generalized cohomology
  operations commuting with pullbacks across all Cartesian squares and their restriction along
  identities.
- `PaperLib.CategoryTheory.IsSectional`, `PaperLib.CategoryTheory.pullbackSection`,
  `PaperLib.CategoryTheory.CohomologyOp.sectionalMap`: sectional morphisms, canonical base change
  of sections across Cartesian squares, and sectional maps associated to a cohomology operation.
- `PaperLib.CategoryTheory.prodProj`, `PaperLib.CategoryTheory.prodSection`,
  `PaperLib.CategoryTheory.CohomologyOp.prodProjOp`,
  `PaperLib.CategoryTheory.CohomologyOp.prodSectionOp`: binary product projections, compatible
  sections, and Quillen's projection-pullback and sectional operations.

## Main results
- `PaperLib.CategoryTheory.isSectional_id`, `PaperLib.CategoryTheory.IsSectional.comp`,
  `PaperLib.CategoryTheory.IsSectional.of_comp`,
  `PaperLib.CategoryTheory.existsUnique_pullbackSection`,
  `PaperLib.CategoryTheory.isPullback_pullbackSection`,
  `PaperLib.CategoryTheory.pullbackSection_paste_horiz`: closure of sectional morphisms under
  composition, right-factor inheritance, and Cartesian base change, together with Cartesian section
  squares and horizontal pasting.
- `PaperLib.CategoryTheory.CohomologyOp.sectionalMap_eq`,
  `PaperLib.CategoryTheory.CohomologyOp.sectionalMap_natural`: naturality and pullback
  compatibility of sectional maps across Cartesian squares.
- `PaperLib.CategoryTheory.isPullback_prodProj`,
  `PaperLib.CategoryTheory.pullbackSection_prodProj`,
  `PaperLib.CategoryTheory.isPullback_prodSection`,
  `PaperLib.CategoryTheory.CohomologyOp.prodProjOp_natural`,
  `PaperLib.CategoryTheory.CohomologyOp.prodSectionOp_natural`,
  `PaperLib.CategoryTheory.CohomologyOp.prodSectionOp_prodProjOp`: Quillen section–projection
  duality for binary product projections `B ⨯ X ⟶ X` and compatible sections `X ⟶ B ⨯ X`.

## References
- W. Fulton and R. MacPherson, *Categorical framework for the study of singular spaces*, Memoirs
  of the American Mathematical Society **31** (1981), no. 243, DOI: `10.1090/memo/0243`.
- D. Quillen, *Elementary proofs of some results of cobordism theory using Steenrod operations*,
  Advances in Mathematics **7** (1971), 29–56, DOI: `10.1016/0001-8708(71)90041-7`.
- W. Fulton, *Intersection Theory*, 2nd ed., Springer-Verlag, New York, 1998,
  DOI: `10.1007/978-1-4612-1700-8`.
-/

public section

universe w' w v u

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory Opposite

/-! ### Cohomology operations, pointed operations, and generalized cohomology operations -/

section CohomologyOperations

/-- An unstable cohomology operation on `F : Cᵒᵖ ⥤ Type w`, defined as a natural
endomorphism `F ⟶ F`. -/
structure CohomologyOp {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Type w) where
  /-- Underlying natural transformation `F ⟶ F`. -/
  toNatTrans : F ⟶ F

namespace CohomologyOp

variable {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type w}

/-- Component map `F.obj X → F.obj X` of a cohomology operation at `X : Cᵒᵖ`. -/
@[expose] def app (θ : CohomologyOp F) (X : Cᵒᵖ) : F.obj X → F.obj X :=
  θ.toNatTrans.app X

/-- Two cohomology operations coincide iff their component maps agree pointwise. -/
@[ext] theorem ext {θ₁ θ₂ : CohomologyOp F}
    (h : ∀ (X : Cᵒᵖ) (x : F.obj X), θ₁.app X x = θ₂.app X x) : θ₁ = θ₂ := by
  cases θ₁; cases θ₂; congr; ext X x; exact h X x

/-- Naturality of a cohomology operation along `g : X ⟶ Y` in `Cᵒᵖ`. -/
theorem naturality (θ : CohomologyOp F) {X Y : Cᵒᵖ} (g : X ⟶ Y) (x : F.obj X) :
    θ.app Y (F.map g x) = F.map g (θ.app X x) :=
  types_congr_hom (θ.toNatTrans.naturality g) x

/-- Naturality of a cohomology operation along `g : X' ⟶ X` in `C`. -/
theorem naturality_op (θ : CohomologyOp F) {X' X : C} (g : X' ⟶ X) (x : F.obj (op X)) :
    θ.app (op X') (F.map g.op x) = F.map g.op (θ.app (op X) x) :=
  θ.naturality g.op x

/-- Composition monoid structure on `CohomologyOp F`, with `(θ₁ * θ₂).app X x` given by
`θ₁.app X (θ₂.app X x)`. -/
instance instMonoid : Monoid (CohomologyOp F) where
  one := ⟨𝟙 F⟩
  mul θ₁ θ₂ := ⟨θ₂.toNatTrans ≫ θ₁.toNatTrans⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

@[simp, grind =] theorem one_app (X : Cᵒᵖ) (x : F.obj X) :
    (1 : CohomologyOp F).app X x = x := by rfl

@[simp, grind =] theorem mul_app (θ₁ θ₂ : CohomologyOp F) (X : Cᵒᵖ) (x : F.obj X) :
    (θ₁ * θ₂).app X x = θ₁.app X (θ₂.app X x) := by rfl

/-- Endomorphism Grothendieck transformation of `B` viewed as a cohomology operation on
`B.cohomologyFunctor`. -/
def ofGrothendieckSetTrans {W : MorphismProperty C} {indep : IndependentSquares C}
    {B : BivariantSetTheory.{w} C W indep} (γ : GrothendieckSetTrans B B) :
    CohomologyOp B.cohomologyFunctor where
  toNatTrans := γ.toNatTrans

@[simp, grind =] theorem ofGrothendieckSetTrans_app {W : MorphismProperty C}
    {indep : IndependentSquares C} {B : BivariantSetTheory.{w} C W indep}
    (γ : GrothendieckSetTrans B B) (X : Cᵒᵖ) (α : B.val (𝟙 X.unop)) :
    (ofGrothendieckSetTrans γ).app X α = γ.app (𝟙 X.unop) α :=
  γ.toNatTrans_app_apply X α

end CohomologyOp

/-- A pointed (zero-preserving) cohomology operation on `F : Cᵒᵖ ⥤ Type w` relative to a family
of distinguished basepoints `pt : ∀ X : C, F.obj (op X)`. -/
structure PointedCohomologyOp {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Type w)
    (pt : ∀ X : C, F.obj (op X)) where
  /-- Underlying unpointed cohomology operation. -/
  toCohomologyOp : CohomologyOp F
  /-- Preservation of the basepoint on every object `X`. -/
  map_pt : ∀ (X : C), toCohomologyOp.app (op X) (pt X) = pt X

namespace PointedCohomologyOp

variable {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type w} {pt : ∀ X : C, F.obj (op X)}

/-- Component map `F.obj X → F.obj X` of a pointed cohomology operation at `X : Cᵒᵖ`. -/
@[expose] def app (θ : PointedCohomologyOp F pt) (X : Cᵒᵖ) : F.obj X → F.obj X :=
  θ.toCohomologyOp.app X

/-- Two pointed cohomology operations coincide iff their component maps agree pointwise. -/
@[ext] theorem ext {θ₁ θ₂ : PointedCohomologyOp F pt}
    (h : ∀ (X : Cᵒᵖ) (x : F.obj X), θ₁.app X x = θ₂.app X x) : θ₁ = θ₂ := by
  cases θ₁; cases θ₂; congr; exact CohomologyOp.ext h

/-- Pointed cohomology operations preserve the basepoint `pt X`. -/
@[simp, grind =] theorem app_pt (θ : PointedCohomologyOp F pt) (X : C) :
    θ.app (op X) (pt X) = pt X := θ.map_pt X

/-- Naturality of a pointed cohomology operation along `g : X ⟶ Y` in `Cᵒᵖ`. -/
theorem naturality (θ : PointedCohomologyOp F pt) {X Y : Cᵒᵖ} (g : X ⟶ Y) (x : F.obj X) :
    θ.app Y (F.map g x) = F.map g (θ.app X x) :=
  θ.toCohomologyOp.naturality g x

/-- Composition monoid structure on `PointedCohomologyOp F pt`. -/
instance instMonoid : Monoid (PointedCohomologyOp F pt) where
  one := ⟨1, fun _ ↦ by rfl⟩
  mul θ₁ θ₂ := ⟨θ₁.toCohomologyOp * θ₂.toCohomologyOp, fun X ↦ by
    simp [CohomologyOp.mul_app, θ₂.map_pt, θ₁.map_pt]⟩
  mul_assoc _ _ _ := by ext; rfl
  one_mul _ := by ext; rfl
  mul_one _ := by ext; rfl

@[simp, grind =] theorem one_app (X : Cᵒᵖ) (x : F.obj X) :
    (1 : PointedCohomologyOp F pt).app X x = x := by rfl

@[simp, grind =] theorem mul_app (θ₁ θ₂ : PointedCohomologyOp F pt) (X : Cᵒᵖ) (x : F.obj X) :
    (θ₁ * θ₂).app X x = θ₁.app X (θ₂.app X x) := by rfl

variable (F pt) in
/-- Submonoid of `CohomologyOp F` consisting of basepoint-preserving cohomology operations. -/
@[expose] def toSubmonoid : Submonoid (CohomologyOp F) where
  carrier := { θ : CohomologyOp F | ∀ (X : C), θ.app (op X) (pt X) = pt X }
  one_mem' _ := by rfl
  mul_mem' {θ₁ θ₂} h₁ h₂ X := by simp [CohomologyOp.mul_app, h₂ X, h₁ X]

@[grind =] theorem mem_toSubmonoid_iff (θ : CohomologyOp F) :
    θ ∈ toSubmonoid F pt ↔ ∀ (X : C), θ.app (op X) (pt X) = pt X := Iff.rfl

variable (F pt) in
/-- Multiplicative equivalence between `PointedCohomologyOp F pt` and `toSubmonoid F pt`. -/
def equivSubmonoid : PointedCohomologyOp F pt ≃* toSubmonoid F pt where
  toFun θ := ⟨θ.toCohomologyOp, θ.map_pt⟩
  invFun θ := ⟨θ.1, θ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable (pt) in
/-- Constant zero cohomology operation `x ↦ pt X` for a natural family of basepoints `pt`. -/
def zero (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X') :
    PointedCohomologyOp F pt where
  toCohomologyOp :=
    { toNatTrans :=
        { app := fun X ↦ TypeCat.ofHom fun _ ↦ pt X.unop
          naturality := fun _ _ g ↦ by ext _; exact (hpt g.unop).symm } }
  map_pt _ := rfl

@[simp, grind =] theorem zero_app (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (X : Cᵒᵖ) (x : F.obj X) : (zero pt hpt).app X x = pt X.unop := by rfl

@[simp, grind =] theorem mul_zero (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (θ : PointedCohomologyOp F pt) : θ * zero pt hpt = zero pt hpt := by
  ext X x
  rw [mul_app, zero_app, ← op_unop X]
  exact θ.app_pt X.unop

@[simp, grind =] theorem zero_mul (hpt : ∀ {X' X : C} (g : X' ⟶ X), F.map g.op (pt X) = pt X')
    (θ : PointedCohomologyOp F pt) : zero pt hpt * θ = zero pt hpt := by
  ext X x; simp

end PointedCohomologyOp

/-- A generalized cohomology operation on `F : Cᵒᵖ ⥤ Type w`, assigning to every morphism
`f : X ⟶ Y` a map `F.obj (op X) → F.obj (op Y)` commuting with pullbacks across all Cartesian
squares `IsPullback g' f' f g`. -/
structure GeneralizedCohomologyOp {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Type w) where
  /-- Action `F(X) → F(Y)` assigned to each morphism `f : X ⟶ Y`. -/
  app : ∀ {X Y : C}, (X ⟶ Y) → (F.obj (op X) → F.obj (op Y))
  /-- Pullback compatibility across every Cartesian square `(g', f', f, g)`. -/
  naturality : ∀ {X' X Y' Y : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y},
    IsPullback g' f' f g → ∀ (x : F.obj (op X)),
      app f' (F.map g'.op x) = F.map g.op (app f x)

namespace GeneralizedCohomologyOp

variable {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type w}

/-- Two generalized cohomology operations coincide iff they agree on all morphisms and elements. -/
@[ext] theorem ext {Φ₁ Φ₂ : GeneralizedCohomologyOp F}
    (h : ∀ {X Y : C} (f : X ⟶ Y) (x : F.obj (op X)), Φ₁.app f x = Φ₂.app f x) : Φ₁ = Φ₂ := by
  cases Φ₁; cases Φ₂; congr; funext X Y f x; exact h f x

/-- Restriction of a generalized cohomology operation `Φ` along identity morphisms `𝟙 X`. -/
@[expose] def toCohomologyOp (Φ : GeneralizedCohomologyOp F) : CohomologyOp F where
  toNatTrans :=
    { app := fun X ↦ TypeCat.ofHom (Φ.app (𝟙 X.unop))
      naturality := fun _ _ g ↦ by
        ext x
        exact Φ.naturality (IsPullback.id_vert g.unop) x }

@[simp, grind =] theorem toCohomologyOp_app (Φ : GeneralizedCohomologyOp F) (X : Cᵒᵖ)
    (x : F.obj X) : Φ.toCohomologyOp.app X x = Φ.app (𝟙 X.unop) x := by rfl

/-- Precomposition of a generalized cohomology operation `Φ` with a cohomology operation `θ`. -/
def compCohomologyOp (Φ : GeneralizedCohomologyOp F) (θ : CohomologyOp F) :
    GeneralizedCohomologyOp F where
  app {X _} f x := Φ.app f (θ.app (op X) x)
  naturality sq x := by rw [θ.naturality_op, Φ.naturality sq]

@[simp, grind =] theorem compCohomologyOp_app (Φ : GeneralizedCohomologyOp F) (θ : CohomologyOp F)
    {X Y : C} (f : X ⟶ Y) (x : F.obj (op X)) :
    (Φ.compCohomologyOp θ).app f x = Φ.app f (θ.app (op X) x) := by rfl

@[simp, grind =] theorem compCohomologyOp_toCohomologyOp (Φ : GeneralizedCohomologyOp F)
    (θ : CohomologyOp F) :
    (Φ.compCohomologyOp θ).toCohomologyOp = Φ.toCohomologyOp * θ := by
  ext X x; rfl

end GeneralizedCohomologyOp

namespace CohomologyOp

variable {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type w}

/-- Postcomposition of a generalized cohomology operation `Φ` with a cohomology operation `θ`. -/
def compGeneralizedCohomologyOp (θ : CohomologyOp F) (Φ : GeneralizedCohomologyOp F) :
    GeneralizedCohomologyOp F where
  app {_ Y} f x := θ.app (op Y) (Φ.app f x)
  naturality sq x := by rw [Φ.naturality sq, θ.naturality_op]

@[simp, grind =] theorem compGeneralizedCohomologyOp_app (θ : CohomologyOp F)
    (Φ : GeneralizedCohomologyOp F) {X Y : C} (f : X ⟶ Y) (x : F.obj (op X)) :
    (θ.compGeneralizedCohomologyOp Φ).app f x = θ.app (op Y) (Φ.app f x) := by rfl

@[simp, grind =] theorem compGeneralizedCohomologyOp_toCohomologyOp (θ : CohomologyOp F)
    (Φ : GeneralizedCohomologyOp F) :
    (θ.compGeneralizedCohomologyOp Φ).toCohomologyOp = θ * Φ.toCohomologyOp := by
  ext X x; rfl

end CohomologyOp

end CohomologyOperations

/-! ### Sectional morphisms and pullback stability -/

section SectionalMorphisms

variable {C : Type u} [Category.{v} C]

/-- Predicate asserting that `f : X ⟶ Y` is sectional (admits a right inverse / section
`s : Y ⟶ X` with `s ≫ f = 𝟙 Y`). -/
@[expose] def IsSectional {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ s : Y ⟶ X, s ≫ f = 𝟙 Y

@[grind =] theorem isSectional_iff {X Y : C} (f : X ⟶ Y) :
    IsSectional f ↔ ∃ s : Y ⟶ X, s ≫ f = 𝟙 Y := Iff.rfl

/-- Every identity morphism is sectional. -/
theorem isSectional_id (X : C) : IsSectional (𝟙 X) :=
  ⟨𝟙 X, Category.id_comp (𝟙 X)⟩

/-- The composite of two sectional morphisms is sectional. -/
theorem IsSectional.comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsSectional f) (hg : IsSectional g) : IsSectional (f ≫ g) := by
  rcases hf with ⟨s₁, hs₁⟩
  rcases hg with ⟨s₂, hs₂⟩
  exact ⟨s₂ ≫ s₁, by rw [Category.assoc, ← Category.assoc s₁, hs₁, Category.id_comp, hs₂]⟩

/-- Right-factor inheritance: if `f ≫ g` is sectional (with section `s`), then `g` is sectional
(with section `s ≫ f`). -/
theorem IsSectional.of_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hfg : IsSectional (f ≫ g)) : IsSectional g := by
  rcases hfg with ⟨s, hs⟩
  exact ⟨s ≫ f, by rw [Category.assoc, hs]⟩

/-- Existence and uniqueness of the pulled-back section `s' : Y' ⟶ X'` of `f'` across a
Cartesian square `IsPullback g' f' f g`. -/
theorem existsUnique_pullbackSection {X' X Y' Y : C}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) :
    ∃! s' : Y' ⟶ X', s' ≫ f' = 𝟙 Y' ∧ s' ≫ g' = g ≫ s := by
  refine ⟨sq.lift (g ≫ s) (𝟙 Y') (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]),
    ⟨sq.lift_snd _ _ _, sq.lift_fst _ _ _⟩, ?_⟩
  rintro t ⟨ht₁, ht₂⟩
  exact sq.hom_ext (ht₂.trans (sq.lift_fst _ _ _).symm) (ht₁.trans (sq.lift_snd _ _ _).symm)

/-- Canonical pulled-back section `s' : Y' ⟶ X'` of `f'` obtained by base-changing a section
`s : Y ⟶ X` of `f` across a Cartesian square `IsPullback g' f' f g`. -/
@[expose] noncomputable def pullbackSection {X' X Y' Y : C}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) : Y' ⟶ X' :=
  sq.lift (g ≫ s) (𝟙 Y') (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])

/-- `pullbackSection sq s hs` is a section of `f'`. -/
@[reassoc (attr := simp, grind =)] theorem pullbackSection_comp {X' X Y' Y : C}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) :
    pullbackSection sq s hs ≫ f' = 𝟙 Y' :=
  sq.lift_snd _ _ _

/-- Commutativity of `pullbackSection sq s hs` with the top projection `g'`. -/
@[reassoc (attr := simp, grind =)] theorem pullbackSection_fst {X' X Y' Y : C}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) :
    pullbackSection sq s hs ≫ g' = g ≫ s :=
  sq.lift_fst _ _ _

/-- Uniqueness characterization of `pullbackSection`. -/
theorem pullbackSection_unique {X' X Y' Y : C}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y)
    {s' : Y' ⟶ X'} (hcomp : s' ≫ f' = 𝟙 Y') (hfst : s' ≫ g' = g ≫ s) :
    s' = pullbackSection sq s hs :=
  sq.hom_ext (hfst.trans (pullbackSection_fst sq s hs).symm)
    (hcomp.trans (pullbackSection_comp sq s hs).symm)

/-- Sectional morphisms are stable under pullback across Cartesian squares. -/
theorem IsSectional.of_isPullback {X' X Y' Y : C}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) (hf : IsSectional f) : IsSectional f' := by
  rcases hf with ⟨s, hs⟩
  exact ⟨pullbackSection sq s hs, pullbackSection_comp sq s hs⟩

/-- The square `(g, pullbackSection sq s hs, s, g')` formed by a section `s` and its Cartesian
pullback `pullbackSection sq s hs` is itself Cartesian. -/
theorem isPullback_pullbackSection {X' X Y' Y : C}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) :
    IsPullback g (pullbackSection sq s hs) s g' := by
  have houter : IsPullback g (pullbackSection sq s hs ≫ f') (s ≫ f) g := by
    rw [pullbackSection_comp, hs]
    exact IsPullback.id_vert g
  exact IsPullback.of_bot houter (pullbackSection_fst sq s hs).symm sq

/-- Transposed orientation `IsPullback (pullbackSection sq s hs) g g' s` of the Cartesian section
square. -/
theorem isPullback_pullbackSection_flip {X' X Y' Y : C}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) :
    IsPullback (pullbackSection sq s hs) g g' s :=
  (isPullback_pullbackSection sq s hs).flip

/-- Functoriality of `pullbackSection` under horizontal pasting of Cartesian squares. -/
theorem pullbackSection_paste_horiz {X'' X' X Y'' Y' Y : C}
    {h' : X'' ⟶ X'} {g' : X' ⟶ X} {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    {h : Y'' ⟶ Y'} {g : Y' ⟶ Y}
    (sq₁ : IsPullback h' f'' f' h) (sq₂ : IsPullback g' f' f g)
    (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) :
    pullbackSection (sq₁.paste_horiz sq₂) s hs =
      pullbackSection sq₁ (pullbackSection sq₂ s hs) (pullbackSection_comp sq₂ s hs) := by
  refine (pullbackSection_unique (sq₁.paste_horiz sq₂) s hs (pullbackSection_comp _ _ _) ?_).symm
  rw [pullbackSection_fst_assoc, pullbackSection_fst, Category.assoc]

end SectionalMorphisms

/-! ### Sectional maps and Quillen section–projection duality -/

section SectionalOperationsAndDuality

namespace CohomologyOp

variable {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type w}

/-- Sectional map `F.obj (op X) → F.obj (op Y)` associated to a cohomology operation `θ`, a
morphism `f : X ⟶ Y`, and a section `s : Y ⟶ X`. -/
@[expose] def sectionalMap (θ : CohomologyOp F) {X Y : C} (_f : X ⟶ Y) (s : Y ⟶ X) :
    F.obj (op X) → F.obj (op Y) :=
  fun x ↦ F.map s.op (θ.app (op X) x)

/-- Naturality identity equating `θ.sectionalMap f s x` with `θ.app (op Y) (F.map s.op x)`. -/
theorem sectionalMap_eq (θ : CohomologyOp F) {X Y : C} (f : X ⟶ Y) (s : Y ⟶ X)
    (x : F.obj (op X)) : θ.sectionalMap f s x = θ.app (op Y) (F.map s.op x) :=
  (θ.naturality_op s x).symm

/-- When `s` is a section of `f` (`s ≫ f = 𝟙 Y`), `θ.sectionalMap f s` restricts along `f^*` to
`θ.app (op Y)`. -/
theorem sectionalMap_comp_pullback (θ : CohomologyOp F) {X Y : C} (f : X ⟶ Y) (s : Y ⟶ X)
    (hs : s ≫ f = 𝟙 Y) (y : F.obj (op Y)) :
    θ.sectionalMap f s (F.map f.op y) = θ.app (op Y) y := by
  rw [sectionalMap_eq, ← types_comp_apply (F.map f.op) (F.map s.op) y, ← F.map_comp, ← op_comp,
    hs, op_id, F.map_id, types_id_apply]

@[simp, grind =] theorem sectionalMap_one {X Y : C} (f : X ⟶ Y) (s : Y ⟶ X) (x : F.obj (op X)) :
    (1 : CohomologyOp F).sectionalMap f s x = F.map s.op x := by rfl

/-- Multiplicativity of `sectionalMap` with respect to composition of cohomology operations. -/
theorem sectionalMap_mul (θ₁ θ₂ : CohomologyOp F) {X Y : C} (f : X ⟶ Y) (s : Y ⟶ X)
    (x : F.obj (op X)) :
    (θ₁ * θ₂).sectionalMap f s x = θ₁.sectionalMap f s (θ₂.app (op X) x) := by rfl

/-- Cartesian-square pullback compatibility of `θ.sectionalMap` along `sq : IsPullback g' f' f g`
with pulled-back section `pullbackSection sq s hs`. -/
theorem sectionalMap_natural (θ : CohomologyOp F) {X' X Y' Y : C}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) (x : F.obj (op X)) :
    θ.sectionalMap f' (pullbackSection sq s hs) (F.map g'.op x) =
      F.map g.op (θ.sectionalMap f s x) := by
  calc
    θ.sectionalMap f' (pullbackSection sq s hs) (F.map g'.op x)
      = F.map (pullbackSection sq s hs).op (θ.app (op X') (F.map g'.op x)) := rfl
    _ = F.map (pullbackSection sq s hs).op (F.map g'.op (θ.app (op X) x)) := by
      rw [θ.naturality_op g' x]
    _ = F.map (pullbackSection sq s hs ≫ g').op (θ.app (op X) x) := by
      rw [op_comp, F.map_comp, types_comp_apply]
    _ = F.map (g ≫ s).op (θ.app (op X) x) := by
      rw [pullbackSection_fst]
    _ = F.map g.op (θ.sectionalMap f s x) := by
      rw [op_comp, F.map_comp, types_comp_apply]; rfl

/-- On `𝟙 X` with section `𝟙 X`, `θ.sectionalMap (𝟙 X) (𝟙 X)` equals `θ.app (op X)`. -/
@[simp, grind =] theorem sectionalMap_natural_id (θ : CohomologyOp F) (X : C)
    (x : F.obj (op X)) : θ.sectionalMap (𝟙 X) (𝟙 X) x = θ.app (op X) x := by
  simp [sectionalMap]

end CohomologyOp

section QuillenDuality

open Limits

variable {C : Type u} [Category.{v} C]

/-- Canonical second projection `π_X : B ⨯ X ⟶ X` from a binary product. -/
@[expose] noncomputable def prodProj (B X : C) [HasBinaryProduct B X] : B ⨯ X ⟶ X :=
  prod.snd

/-- Section `s_X = ⟨b_X, 𝟙 X⟩ : X ⟶ B ⨯ X` of `prodProj B X` induced by `b X : X ⟶ B`. -/
@[expose] noncomputable def prodSection {B : C} (b : ∀ X : C, X ⟶ B) (X : C)
    [HasBinaryProduct B X] : X ⟶ B ⨯ X :=
  prod.lift (b X) (𝟙 X)

/-- `prodSection b X` is a section of `prodProj B X`. -/
@[reassoc (attr := simp, grind =)] theorem prodSection_comp_prodProj {B : C}
    (b : ∀ X : C, X ⟶ B) (X : C) [HasBinaryProduct B X] :
    prodSection b X ≫ prodProj B X = 𝟙 X :=
  prod.lift_snd _ _

/-- Every binary product projection `prodProj B X : B ⨯ X ⟶ X` is sectional when `C` admits a
family `b : ∀ X : C, X ⟶ B`. -/
theorem isSectional_prodProj {B : C} (b : ∀ X : C, X ⟶ B) (X : C) [HasBinaryProduct B X] :
    IsSectional (prodProj B X) :=
  ⟨prodSection b X, prodSection_comp_prodProj b X⟩

/-- The projection square `(𝟙 B ⨯ g, π_{X'}, π_X, g)` is Cartesian for every `g : X' ⟶ X`. -/
theorem isPullback_prodProj (B : C) {X' X : C} (g : X' ⟶ X)
    [HasBinaryProduct B X'] [HasBinaryProduct B X] :
    IsPullback (prod.map (𝟙 B) g) (prodProj B X') (prodProj B X) g := by
  refine IsPullback.mk' (prod.map_snd (𝟙 B) g) ?_ ?_
  · intro T φ φ' h₁ h₂
    refine prod.hom_ext ?_ h₂
    have hfst := congrArg (· ≫ prod.fst) h₁
    simpa only [Category.assoc, prod.map_fst, Category.comp_id] using hfst
  · intro T a c hac
    dsimp [prodProj] at hac
    refine ⟨prod.lift (a ≫ prod.fst) c, ?_, prod.lift_snd _ _⟩
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst]
    · rw [Category.assoc, prod.map_snd, prod.lift_snd_assoc, hac]

/-- For a compatible family `b : ∀ X : C, X ⟶ B` (`g ≫ b X = b X'`), pulling back `prodSection b X`
across `isPullback_prodProj B g` yields `prodSection b X'`. -/
theorem pullbackSection_prodProj {B : C} (b : ∀ X : C, X ⟶ B)
    (hb : ∀ {X' X : C} (g : X' ⟶ X), g ≫ b X = b X')
    {X' X : C} (g : X' ⟶ X) [HasBinaryProduct B X'] [HasBinaryProduct B X] :
    pullbackSection (isPullback_prodProj B g) (prodSection b X) (prodSection_comp_prodProj b X) =
      prodSection b X' := by
  refine (pullbackSection_unique (isPullback_prodProj B g) (prodSection b X)
    (prodSection_comp_prodProj b X) (prodSection_comp_prodProj b X') ?_).symm
  refine prod.hom_ext ?_ ?_
  · simp only [prodSection, Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst, hb g]
  · simp only [prodSection, Category.assoc, prod.map_snd, prod.lift_snd, prod.lift_snd_assoc,
      Category.id_comp, Category.comp_id]

/-- The section square `(g, s_{X'}, s_X, 𝟙 B ⨯ g)` is Cartesian for every compatible family
`b : ∀ X : C, X ⟶ B`. -/
theorem isPullback_prodSection {B : C} (b : ∀ X : C, X ⟶ B)
    (hb : ∀ {X' X : C} (g : X' ⟶ X), g ≫ b X = b X')
    {X' X : C} (g : X' ⟶ X) [HasBinaryProduct B X'] [HasBinaryProduct B X] :
    IsPullback g (prodSection b X') (prodSection b X) (prod.map (𝟙 B) g) := by
  rw [← pullbackSection_prodProj b hb g]
  exact isPullback_pullbackSection (isPullback_prodProj B g)
    (prodSection b X) (prodSection_comp_prodProj b X)

/-- Transposed orientation `IsPullback (prodSection b X') g (prod.map (𝟙 B) g) (prodSection b X)`
of the Cartesian section square. -/
theorem isPullback_prodSection_flip {B : C} (b : ∀ X : C, X ⟶ B)
    (hb : ∀ {X' X : C} (g : X' ⟶ X), g ≫ b X = b X')
    {X' X : C} (g : X' ⟶ X) [HasBinaryProduct B X'] [HasBinaryProduct B X] :
    IsPullback (prodSection b X') g (prod.map (𝟙 B) g) (prodSection b X) :=
  (isPullback_prodSection b hb g).flip

namespace CohomologyOp

variable {F : Cᵒᵖ ⥤ Type w}

/-- Quillen projection-pullback operation `P_{s_X} = π_X^* ∘ θ_X` from `F.obj (op X)` to
`F.obj (op (B ⨯ X))`. -/
noncomputable def prodProjOp (θ : CohomologyOp F) (B X : C) [HasBinaryProduct B X] :
    F.obj (op X) → F.obj (op (B ⨯ X)) :=
  fun u ↦ F.map (prodProj B X).op (θ.app (op X) u)

/-- Naturality identity `P_{s_X}(u) = θ_{B ⨯ X}(π_X^*(u))`. -/
theorem prodProjOp_eq (θ : CohomologyOp F) (B X : C) [HasBinaryProduct B X] (u : F.obj (op X)) :
    θ.prodProjOp B X u = θ.app (op (B ⨯ X)) (F.map (prodProj B X).op u) :=
  (θ.naturality_op (prodProj B X) u).symm

/-- Quillen section-square pullback compatibility: `P_{s_X}` commutes with pullback along the
Cartesian section square `(s_{X'}, g; s_X, 𝟙 B ⨯ g)`. -/
theorem prodProjOp_natural (θ : CohomologyOp F) (B : C) {X' X : C} (g : X' ⟶ X)
    [HasBinaryProduct B X'] [HasBinaryProduct B X] (u : F.obj (op X)) :
    θ.prodProjOp B X' (F.map g.op u) = F.map (prod.map (𝟙 B) g).op (θ.prodProjOp B X u) := by
  have hcomm : prodProj B X' ≫ g = prod.map (𝟙 B) g ≫ prodProj B X := by
    rw [prodProj, prodProj]
    exact (prod.map_snd (𝟙 B) g).symm
  calc
    θ.prodProjOp B X' (F.map g.op u)
      = F.map (prodProj B X').op (θ.app (op X') (F.map g.op u)) := rfl
    _ = F.map (prodProj B X').op (F.map g.op (θ.app (op X) u)) := by
      rw [θ.naturality_op g u]
    _ = F.map (prodProj B X' ≫ g).op (θ.app (op X) u) := by
      rw [op_comp, F.map_comp, types_comp_apply]
    _ = F.map (prod.map (𝟙 B) g ≫ prodProj B X).op (θ.app (op X) u) := by
      rw [hcomm]
    _ = F.map (prod.map (𝟙 B) g).op (θ.prodProjOp B X u) := by
      rw [op_comp, F.map_comp, types_comp_apply]; rfl

/-- Quillen sectional operation `S_{π_X} = s_X^* ∘ θ_{B ⨯ X}` from `F.obj (op (B ⨯ X))` to
`F.obj (op X)`. -/
noncomputable def prodSectionOp (θ : CohomologyOp F) {B : C} (b : ∀ X : C, X ⟶ B) (X : C)
    [HasBinaryProduct B X] : F.obj (op (B ⨯ X)) → F.obj (op X) :=
  θ.sectionalMap (prodProj B X) (prodSection b X)

/-- Naturality identity `S_{π_X}(x) = θ_X(s_X^*(x))`. -/
theorem prodSectionOp_eq (θ : CohomologyOp F) {B : C} (b : ∀ X : C, X ⟶ B) (X : C)
    [HasBinaryProduct B X] (x : F.obj (op (B ⨯ X))) :
    θ.prodSectionOp b X x = θ.app (op X) (F.map (prodSection b X).op x) :=
  θ.sectionalMap_eq (prodProj B X) (prodSection b X) x

/-- Quillen projection-square pullback compatibility: for a compatible family `b`, `S_{π_X}`
commutes with pullback along the Cartesian projection square `(π_{X'}, 𝟙 B ⨯ g; π_X, g)`. -/
theorem prodSectionOp_natural (θ : CohomologyOp F) {B : C} (b : ∀ X : C, X ⟶ B)
    (hb : ∀ {X' X : C} (g : X' ⟶ X), g ≫ b X = b X')
    {X' X : C} (g : X' ⟶ X) [HasBinaryProduct B X'] [HasBinaryProduct B X]
    (x : F.obj (op (B ⨯ X))) :
    θ.prodSectionOp b X' (F.map (prod.map (𝟙 B) g).op x) =
      F.map g.op (θ.prodSectionOp b X x) := by
  rw [prodSectionOp, ← pullbackSection_prodProj b hb g]
  exact θ.sectionalMap_natural (isPullback_prodProj B g)
    (prodSection b X) (prodSection_comp_prodProj b X) x

/-- Duality composition law `S_{π_X}(P_{s_X}(u)) = (θ * θ)_X(u)` relating the Quillen sectional
operation `S_{π_X}` and projection-pullback operation `P_{s_X}`. -/
theorem prodSectionOp_prodProjOp (θ : CohomologyOp F) {B : C} (b : ∀ X : C, X ⟶ B) (X : C)
    [HasBinaryProduct B X] (u : F.obj (op X)) :
    θ.prodSectionOp b X (θ.prodProjOp B X u) = (θ * θ).app (op X) u := by
  rw [prodSectionOp_eq, prodProjOp,
    ← types_comp_apply (F.map (prodProj B X).op) (F.map (prodSection b X).op) (θ.app (op X) u),
    ← F.map_comp, ← op_comp, prodSection_comp_prodProj, op_id, F.map_id, types_id_apply, mul_app]

end CohomologyOp

end QuillenDuality

end SectionalOperationsAndDuality

end PaperLib.CategoryTheory
