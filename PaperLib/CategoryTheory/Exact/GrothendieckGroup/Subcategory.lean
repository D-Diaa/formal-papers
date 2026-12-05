module

public import PaperLib.CategoryTheory.Exact.GrothendieckGroup.Cofinality
public import TauCeti.CategoryTheory.GrothendieckGroup.BoundedHomotopy.Basic

/-!
# Grothendieck Groups of Subcategories of Pretriangulated Categories

This module develops the Grothendieck group of an arbitrary full subcategory of an essentially
small pretriangulated category `C` determined by ambient distinguished triangles, together with its
relative refinement, the negative-shift-closed Grothendieck group isomorphism, and a concrete
nontrivial witness on bounded nonnegative cochain complexes over `FGModuleCat.{0} ℚ`.

## Main definitions

* `PaperLib.CategoryTheory.subcategoryTriangleRelations`, `PaperLib.CategoryTheory.SubcategoryK0`:
  ambient-triangle Grothendieck group of an arbitrary object property `P : ObjectProperty C`, with
  `PaperLib.CategoryTheory.SubcategoryK0.of`,
  `PaperLib.CategoryTheory.SubcategoryK0.AdditiveInvariant`,
  `PaperLib.CategoryTheory.SubcategoryK0.AdditiveInvariant.mkOfContainsZero`,
  `PaperLib.CategoryTheory.SubcategoryK0.lift`, `PaperLib.CategoryTheory.SubcategoryK0.liftEquiv`,
  `PaperLib.CategoryTheory.SubcategoryK0.fromSplit`,
  `PaperLib.CategoryTheory.SubcategoryK0.fromSplitOfLE`,
  `PaperLib.CategoryTheory.SubcategoryK0.mapOfLE`,
  `PaperLib.CategoryTheory.SubcategoryK0.toTriangulatedK0`,
  `PaperLib.CategoryTheory.SubcategoryK0.topEquiv`,
  `PaperLib.CategoryTheory.SubcategoryK0.triangulatedEquiv`, and
  `PaperLib.CategoryTheory.SubcategoryK0.opEquiv`.
* `PaperLib.CategoryTheory.relativeTriangleRelations`,
  `PaperLib.CategoryTheory.RelativeSubcategoryK0`: relative Grothendieck group of `P` with respect
  to ambient distinguished triangles whose third vertex lies in `Q`, with
  `PaperLib.CategoryTheory.RelativeSubcategoryK0.of`,
  `PaperLib.CategoryTheory.RelativeSubcategoryK0.AdditiveInvariant`,
  `PaperLib.CategoryTheory.RelativeSubcategoryK0.lift`,
  `PaperLib.CategoryTheory.RelativeSubcategoryK0.liftEquiv`,
  `PaperLib.CategoryTheory.RelativeSubcategoryK0.fromSplitOfLE`, and
  `PaperLib.CategoryTheory.RelativeSubcategoryK0.toSubcategoryK0`.
* `PaperLib.CategoryTheory.Triangulated.nonnegComplexProp`: object property cutting out bounded
  cochain complexes homotopy equivalent to a complex concentrated in nonnegative degrees.

## Main results

* `PaperLib.CategoryTheory.SubcategoryK0.of_distTriang`,
  `PaperLib.CategoryTheory.SubcategoryK0.of_biprod`,
  `PaperLib.CategoryTheory.SubcategoryK0.of_eq_zero_of_isZero`,
  `PaperLib.CategoryTheory.SubcategoryK0.of_zero`,
  `PaperLib.CategoryTheory.RelativeSubcategoryK0.of_distTriang`: defining triangle, biproduct, and
  zero relations for ambient and relative subcategory Grothendieck groups.
* `PaperLib.CategoryTheory.SubcategoryK0.of_shift_neg_one`,
  `PaperLib.CategoryTheory.SubcategoryK0.of_shift_neg_nat`, and
  `PaperLib.CategoryTheory.SubcategoryK0.equivTriangulatedK0OfShiftNeg`: if `P` contains zero, is
  closed under isomorphisms and `(-1)`-shifts, and every object of `C` enters `P` after finitely
  many negative shifts, then `SubcategoryK0 P ≃+ TriangulatedK0 C`.
* `PaperLib.CategoryTheory.SubcategoryK0.nonnegComplexRatEquivInt`,
  `PaperLib.CategoryTheory.SubcategoryK0.instNontrivialSubcategoryK0NonnegComplexRat`,
  `PaperLib.CategoryTheory.SubcategoryK0.nonnegComplexRat_single_zero_ne_zero`, and
  `PaperLib.CategoryTheory.RelativeSubcategoryK0.instNontrivialNonnegComplexRat`: concrete
  `[Nontrivial]` example on complexes concentrated in nonnegative degrees inside `Kᵇ(Vect_fd(ℚ))`.

## References

* A. Grothendieck, *Groupes de classes des catégories abéliennes et triangulées. Complexes
  parfaits*, SGA 5, Exposé VIII, Lecture Notes in Math. 589, Springer, 1977.
* A. Neeman, *Triangulated Categories*, Annals of Mathematics Studies 148, Princeton University
  Press, 2001.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject TauCeti
open scoped PaperLib.CategoryTheory PaperLib.CategoryTheory.ObjectProperty

namespace PaperLib.CategoryTheory

universe w w' v v' u u'

section AmbientHelpers
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

private lemma isZero_triangle_distinguished {Z : C} (hZ : IsZero Z) :
    Triangle.mk (𝟙 Z) (0 : Z ⟶ Z) (0 : Z ⟶ Z⟦(1 : ℤ)⟧) ∈ distTriang C :=
  (Triangle.distinguished_iff_of_isZero₃ _ hZ).2 (by dsimp; infer_instance)

private lemma iso_isZero_triangle_distinguished {X Y Z : C} (e : X ≅ Y) (hZ : IsZero Z) :
    Triangle.mk e.hom (0 : Y ⟶ Z) (0 : Z ⟶ X⟦(1 : ℤ)⟧) ∈ distTriang C :=
  (Triangle.distinguished_iff_of_isZero₃ _ hZ).2 (by dsimp; infer_instance)

private lemma biprod_fullSubcategory_triangle_distinguished (M : ObjectProperty C)
    [M.IsClosedUnderIsomorphisms] [M.IsClosedUnderBinaryProducts] (X Y : M.FullSubcategory) :
    Triangle.mk (M.ι.map (biprod.inl : X ⟶ X ⊞ Y)) (M.ι.map (biprod.snd : X ⊞ Y ⟶ Y))
      (0 : Y.obj ⟶ X.obj⟦(1 : ℤ)⟧) ∈ distTriang C := by
  refine isomorphic_distinguished _ (binaryBiproductTriangle_distinguished X.obj Y.obj) _ ?_
  refine Triangle.isoMk _ _ (Iso.refl _) (M.ι.mapBiprod X Y) (Iso.refl _) ?_ ?_
    (by dsimp [binaryBiproductTriangle]; rw [zero_comp, comp_zero])
  · dsimp [binaryBiproductTriangle]
    apply biprod.hom_ext
    · simp only [Category.assoc, Functor.mapBiprod_hom, ObjectProperty.ι_obj, biprod.lift_fst,
        Category.id_comp, biprod.inl_fst]
      exact (M.ι.map_comp biprod.inl biprod.fst).symm.trans
        (by rw [biprod.inl_fst, M.ι.map_id]; rfl)
    · simp only [Category.assoc, Functor.mapBiprod_hom, ObjectProperty.ι_obj, biprod.lift_snd,
        Category.id_comp, biprod.inl_snd]
      exact (M.ι.map_comp biprod.inl biprod.snd).symm.trans (by rw [biprod.inl_snd, M.ι.map_zero])
  · dsimp [binaryBiproductTriangle]
    simp only [Category.comp_id, Functor.mapBiprod_hom, ObjectProperty.ι_obj, biprod.lift_snd]
    rfl
end AmbientHelpers

section SubcategoryK0
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]

/-- The family of ambient distinguished-triangle relations on `P.FullSubcategory`:
`freeOf X₂ - freeOf X₁ - freeOf X₃` for every distinguished triangle
`X₁.obj ⟶ X₂.obj ⟶ X₃.obj ⟶ X₁.obj⟦1⟧` in `C` with vertices in `P`. -/
def subcategoryTriangleRelations (P : ObjectProperty C) :
    Set (FreeAbelianGroup (ObjectCode.{w} P.FullSubcategory)) :=
  {r | ∃ (X₁ X₂ X₃ : P.FullSubcategory) (f : X₁.obj ⟶ X₂.obj) (g : X₂.obj ⟶ X₃.obj)
    (h : X₃.obj ⟶ X₁.obj⟦(1 : ℤ)⟧),
    Triangle.mk f g h ∈ distTriang C ∧ r = freeOf X₂ - freeOf X₁ - freeOf X₃}

lemma subcategoryTriangleRelations_def (P : ObjectProperty C) :
    subcategoryTriangleRelations.{w} P =
      {r | ∃ (X₁ X₂ X₃ : P.FullSubcategory) (f : X₁.obj ⟶ X₂.obj) (g : X₂.obj ⟶ X₃.obj)
        (h : X₃.obj ⟶ X₁.obj⟦(1 : ℤ)⟧),
        Triangle.mk f g h ∈ distTriang C ∧ r = freeOf X₂ - freeOf X₁ - freeOf X₃} := by rfl

lemma mem_subcategoryTriangleRelations_iff {P : ObjectProperty C}
    {r : FreeAbelianGroup (ObjectCode.{w} P.FullSubcategory)} :
    r ∈ subcategoryTriangleRelations.{w} P ↔
      ∃ (X₁ X₂ X₃ : P.FullSubcategory) (f : X₁.obj ⟶ X₂.obj) (g : X₂.obj ⟶ X₃.obj)
        (h : X₃.obj ⟶ X₁.obj⟦(1 : ℤ)⟧),
        Triangle.mk f g h ∈ distTriang C ∧ r = freeOf X₂ - freeOf X₁ - freeOf X₃ := by rfl

/-- The ambient-triangle Grothendieck group of an object property `P` in an essentially small
pretriangulated category `C`: the free abelian group on isomorphism classes of objects in `P`
modulo `[X₂] = [X₁] + [X₃]` for every distinguished triangle `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧` in `C`
with all three vertices in `P`. -/
def SubcategoryK0 (P : ObjectProperty C) : Type w :=
  PresentedK0 (subcategoryTriangleRelations.{w} P)

/-- The additive commutative group structure on `SubcategoryK0 P`. -/
instance (P : ObjectProperty C) : AddCommGroup (SubcategoryK0.{w} P) :=
  inferInstanceAs (AddCommGroup (PresentedK0 (subcategoryTriangleRelations.{w} P)))

namespace SubcategoryK0
variable {P : ObjectProperty C}

/-- The class of an object of `P.FullSubcategory` in `SubcategoryK0 P`. -/
noncomputable def of (X : P.FullSubcategory) : SubcategoryK0.{w} P := PresentedK0.of X

/-- Isomorphic objects in `P.FullSubcategory` have equal classes in `SubcategoryK0 P`. -/
lemma of_congr {X Y : P.FullSubcategory} (e : X ≅ Y) : (of X : SubcategoryK0.{w} P) = of Y :=
  PresentedK0.of_congr e

/-- **The defining relation of `SubcategoryK0`**: an ambient distinguished triangle whose three
vertices belong to `P` imposes `[X₂] = [X₁] + [X₃]`. -/
theorem of_distTriang {X₁ X₂ X₃ : P.FullSubcategory} {f : X₁.obj ⟶ X₂.obj}
    {g : X₂.obj ⟶ X₃.obj} {h : X₃.obj ⟶ X₁.obj⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) :
    (of X₂ : SubcategoryK0.{w} P) = of X₁ + of X₃ := by
  have hmem : freeOf X₂ - freeOf X₁ - freeOf X₃ ∈ subcategoryTriangleRelations.{w} P :=
    ⟨X₁, X₂, X₃, f, g, h, hT, rfl⟩
  have hzero := (PresentedK0.mk_eq_zero_of_mem hmem :
    (PresentedK0.mk (freeOf X₂ - freeOf X₁ - freeOf X₃) : SubcategoryK0.{w} P) = 0)
  rw [sub_sub, map_sub, map_add, PresentedK0.mk_freeOf, PresentedK0.mk_freeOf,
    PresentedK0.mk_freeOf, sub_eq_zero] at hzero
  exact hzero

/-- Ambient distinguished-triangle relation stated for a `Triangle C` whose vertices satisfy `P`. -/
theorem of_distTriang_triangle {T : Triangle C} (hT : T ∈ distTriang C) (h₁ : P T.obj₁)
    (h₂ : P T.obj₂) (h₃ : P T.obj₃) :
    (of (⟨T.obj₂, h₂⟩ : P.FullSubcategory) : SubcategoryK0.{w} P) =
      of ⟨T.obj₁, h₁⟩ + of ⟨T.obj₃, h₃⟩ :=
  of_distTriang (X₁ := ⟨T.obj₁, h₁⟩) (X₂ := ⟨T.obj₂, h₂⟩) (X₃ := ⟨T.obj₃, h₃⟩) hT

/-- The class of the third vertex of an ambient distinguished triangle is the difference of the
middle and first classes. -/
theorem of_eq_sub_of_distTriang {X₁ X₂ X₃ : P.FullSubcategory} {f : X₁.obj ⟶ X₂.obj}
    {g : X₂.obj ⟶ X₃.obj} {h : X₃.obj ⟶ X₁.obj⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) : (of X₃ : SubcategoryK0.{w} P) = of X₂ - of X₁ := by
  rw [of_distTriang hT, add_sub_cancel_left]

/-- The class of a zero object in `P.FullSubcategory` vanishes in `SubcategoryK0 P`. -/
@[simp] theorem of_eq_zero_of_isZero {X : P.FullSubcategory} (hX : IsZero X) :
    (of X : SubcategoryK0.{w} P) = 0 := by
  have h : (of X : SubcategoryK0.{w} P) = of X + of X :=
    of_distTriang (isZero_triangle_distinguished (P.ι.map_isZero hX))
  exact add_eq_right.1 h.symm

/-- The class of the zero object vanishes when `P` contains zero. -/
@[simp] theorem of_zero [P.ContainsZero] : (of (0 : P.FullSubcategory) : SubcategoryK0.{w} P) = 0 :=
  of_eq_zero_of_isZero (isZero_zero P.FullSubcategory)

/-- When `P` is closed under isomorphisms and binary products, the class of a binary biproduct
in `P.FullSubcategory` is the sum of the classes of its summands. -/
@[simp] theorem of_biprod [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderBinaryProducts]
    (X Y : P.FullSubcategory) : (of (X ⊞ Y) : SubcategoryK0.{w} P) = of X + of Y :=
  of_distTriang (biprod_fullSubcategory_triangle_distinguished P X Y)

/-- The image of `SubcategoryK0.of` generates `SubcategoryK0 P`. -/
theorem closure_range_of :
    AddSubgroup.closure (Set.range (of : P.FullSubcategory → SubcategoryK0.{w} P)) = ⊤ :=
  PresentedK0.closure_range_of

/-- Induction on elements of `SubcategoryK0 P` via object generators. -/
@[elab_as_elim]
theorem induction_on {motive : SubcategoryK0.{w} P → Prop} (x : SubcategoryK0.{w} P)
    (zero : motive 0) (of : ∀ X : P.FullSubcategory, motive (SubcategoryK0.of X))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (neg : ∀ a, motive a → motive (-a)) : motive x :=
  PresentedK0.induction_on x zero of add neg

section HomExt
variable {G : Type*} [AddMonoid G]
/-- Two homomorphisms out of `SubcategoryK0 P` agreeing on object classes are equal. -/
@[ext] theorem hom_ext {f g : SubcategoryK0.{w} P →+ G}
    (h : ∀ X : P.FullSubcategory, f (of X) = g (of X)) : f = g := PresentedK0.hom_ext h
end HomExt

/-- A homomorphism into `SubcategoryK0 P` whose range contains every object class is surjective. -/
theorem surjective_of_forall_of_mem_range {G : Type*} [AddGroup G]
    {f : G →+ SubcategoryK0.{w} P} (h : ∀ X : P.FullSubcategory, of X ∈ f.range) :
    Function.Surjective f := PresentedK0.surjective_of_forall_of_mem_range h

section UniversalProperty
variable (P) in
/-- An additive invariant for `SubcategoryK0 P`: an isomorphism-invariant function on
`P.FullSubcategory` additive on all ambient distinguished triangles whose vertices lie in `P`. -/
@[ext]
structure AdditiveInvariant (G : Type*) [AddCommGroup G] where
  /-- The value of the invariant on an object of `P.FullSubcategory`. -/
  obj : P.FullSubcategory → G
  /-- Isomorphic objects receive equal values. -/
  map_iso : ∀ ⦃X Y : P.FullSubcategory⦄, (X ≅ Y) → obj X = obj Y
  /-- The value on the middle term of an ambient distinguished triangle is the sum of the
  outer values. -/
  map_distTriang : ∀ ⦃X₁ X₂ X₃ : P.FullSubcategory⦄ {f : X₁.obj ⟶ X₂.obj}
    {g : X₂.obj ⟶ X₃.obj} {h : X₃.obj ⟶ X₁.obj⟦(1 : ℤ)⟧},
    Triangle.mk f g h ∈ distTriang C → obj X₂ = obj X₁ + obj X₃

variable {G : Type*} [AddCommGroup G]

omit [EssentiallySmall.{w} C] in
/-- When `P` contains a zero object, isomorphism invariance follows from additivity on ambient
distinguished triangles. -/
def AdditiveInvariant.mkOfContainsZero [P.ContainsZero] (obj : P.FullSubcategory → G)
    (map_distTriang : ∀ ⦃X₁ X₂ X₃ : P.FullSubcategory⦄ {f : X₁.obj ⟶ X₂.obj}
      {g : X₂.obj ⟶ X₃.obj} {h : X₃.obj ⟶ X₁.obj⟦(1 : ℤ)⟧},
      Triangle.mk f g h ∈ distTriang C → obj X₂ = obj X₁ + obj X₃) :
    AdditiveInvariant P G where
  obj := obj
  map_iso {X Y} e := by
    let Z : P.FullSubcategory := 0
    have hZ : IsZero Z.obj := P.ι.map_isZero (isZero_zero P.FullSubcategory)
    have hZ0 : obj Z = 0 :=
      add_eq_right.1 (map_distTriang (isZero_triangle_distinguished hZ)).symm
    have hXY := map_distTriang (iso_isZero_triangle_distinguished (P.ι.mapIso e) hZ)
    rw [hZ0, add_zero] at hXY; exact hXY.symm
  map_distTriang := map_distTriang

private def AdditiveInvariant.toPresented (a : AdditiveInvariant P G) :
    PresentedK0.AdditiveInvariant (subcategoryTriangleRelations.{w} P) G where
  obj := a.obj
  map_iso := a.map_iso
  map_rel := by
    rintro _ ⟨X₁, X₂, X₃, f, g, h, hT, rfl⟩
    rw [map_sub, map_sub, freeLift_freeOf a.map_iso, freeLift_freeOf a.map_iso,
      freeLift_freeOf a.map_iso, a.map_distTriang hT]
    abel

/-- The homomorphism out of `SubcategoryK0 P` induced by an `AdditiveInvariant`. -/
noncomputable def lift (a : AdditiveInvariant P G) : SubcategoryK0.{w} P →+ G :=
  PresentedK0.lift a.toPresented

@[simp] lemma lift_of (a : AdditiveInvariant P G) (X : P.FullSubcategory) :
    lift a (of X) = a.obj X := PresentedK0.lift_of a.toPresented X

/-- Any homomorphism agreeing with an additive invariant on object classes is its induced lift. -/
theorem lift_unique (a : AdditiveInvariant P G) (f : SubcategoryK0.{w} P →+ G)
    (hf : ∀ X : P.FullSubcategory, f (of X) = a.obj X) : f = lift a :=
  hom_ext fun X => by rw [hf, lift_of]

/-- **Universal property of `SubcategoryK0 P`**: additive invariants with values in `G` correspond
bijectively to homomorphisms `SubcategoryK0 P →+ G`. -/
noncomputable def liftEquiv : AdditiveInvariant P G ≃ (SubcategoryK0.{w} P →+ G) where
  toFun := lift
  invFun f :=
    { obj := fun X => f (of X)
      map_iso := fun _ _ e => by rw [of_congr e]
      map_distTriang := fun {_ _ _ _ _ _} hT => by rw [of_distTriang hT, map_add] }
  left_inv a := by ext X; exact lift_of a X
  right_inv f := (lift_unique _ f fun _ => rfl).symm

@[simp] lemma liftEquiv_apply (a : AdditiveInvariant P G) : liftEquiv a = lift a := by rfl

@[simp] lemma liftEquiv_symm_apply_obj (f : SubcategoryK0.{w} P →+ G) (X : P.FullSubcategory) :
    ((liftEquiv (P := P) (G := G)).symm f).obj X = f (of X) := by rfl
end UniversalProperty

section CanonicalMaps
/-- Comparison homomorphism from split `K₀` of a subcategory `M` (closed under isomorphisms and
binary products) into `SubcategoryK0 P` whenever `M ≤ P`. -/
noncomputable def fromSplitOfLE {M P : ObjectProperty C} [M.IsClosedUnderIsomorphisms]
    [M.IsClosedUnderBinaryProducts] (h : M ≤ P) :
    SplitK0.{w} M.FullSubcategory →+ SubcategoryK0.{w} P :=
  SplitK0.lift
    { obj := fun X => of ⟨X.obj, h X.obj X.property⟩
      map_iso := fun _ _ e => of_congr (P.isoMk (M.ι.mapIso e))
      map_biprod := fun X Y => of_distTriang (X₁ := ⟨X.obj, h X.obj X.property⟩)
        (X₂ := ⟨(X ⊞ Y).obj, h (X ⊞ Y).obj (X ⊞ Y).property⟩) (X₃ := ⟨Y.obj, h Y.obj Y.property⟩)
        (biprod_fullSubcategory_triangle_distinguished M X Y) }

@[simp] lemma fromSplitOfLE_of {M P : ObjectProperty C} [M.IsClosedUnderIsomorphisms]
    [M.IsClosedUnderBinaryProducts] (h : M ≤ P) (X : M.FullSubcategory) :
    fromSplitOfLE h (SplitK0.of X) = of ⟨X.obj, h X.obj X.property⟩ := SplitK0.lift_of _ X

variable (P) in
/-- Canonical comparison from `SplitK0 P.FullSubcategory` to `SubcategoryK0 P` when `P` is closed
under isomorphisms and binary products. -/
noncomputable def fromSplit [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderBinaryProducts] :
    SplitK0.{w} P.FullSubcategory →+ SubcategoryK0.{w} P := fromSplitOfLE (le_refl P)

@[simp] lemma fromSplit_of [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderBinaryProducts]
    (X : P.FullSubcategory) : fromSplit P (SplitK0.of X) = (of X : SubcategoryK0.{w} P) :=
  fromSplitOfLE_of (le_refl P) X

/-- The comparison map `SubcategoryK0.fromSplit P` is surjective. -/
theorem fromSplit_surjective [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderBinaryProducts] :
    Function.Surjective (fromSplit.{w} P) :=
  surjective_of_forall_of_mem_range fun X => ⟨SplitK0.of X, fromSplit_of X⟩

/-- Functorial inclusion map `SubcategoryK0 P →+ SubcategoryK0 Q` for `P ≤ Q`. -/
noncomputable def mapOfLE {P Q : ObjectProperty C} (h : P ≤ Q) :
    SubcategoryK0.{w} P →+ SubcategoryK0.{w} Q :=
  lift
    { obj := fun X => of ⟨X.obj, h X.obj X.property⟩
      map_iso := fun _ _ e => of_congr (Q.isoMk (P.ι.mapIso e))
      map_distTriang := fun {X₁ X₂ X₃ _ _ _} hT =>
        of_distTriang (X₁ := ⟨X₁.obj, h X₁.obj X₁.property⟩)
          (X₂ := ⟨X₂.obj, h X₂.obj X₂.property⟩) (X₃ := ⟨X₃.obj, h X₃.obj X₃.property⟩) hT }

@[simp] lemma mapOfLE_of {P Q : ObjectProperty C} (h : P ≤ Q) (X : P.FullSubcategory) :
    mapOfLE h (of X) = of ⟨X.obj, h X.obj X.property⟩ := lift_of _ X

@[simp] lemma mapOfLE_id : mapOfLE (le_refl P) = AddMonoidHom.id (SubcategoryK0.{w} P) :=
  hom_ext fun X => by simp

@[simp] lemma mapOfLE_comp {P Q R : ObjectProperty C} (hPQ : P ≤ Q) (hQR : Q ≤ R) :
    (mapOfLE hQR).comp (mapOfLE hPQ) = mapOfLE (hPQ.trans hQR) := hom_ext fun X => by simp

/-- Inclusion comparison commutes with `fromSplitOfLE`. -/
@[simp] lemma mapOfLE_comp_fromSplitOfLE {M P Q : ObjectProperty C} [M.IsClosedUnderIsomorphisms]
    [M.IsClosedUnderBinaryProducts] (hMP : M ≤ P) (hPQ : P ≤ Q) :
    (mapOfLE hPQ).comp (fromSplitOfLE hMP) = fromSplitOfLE (hMP.trans hPQ) :=
  SplitK0.hom_ext fun X => by simp

variable (P) in
/-- Canonical homomorphism from `SubcategoryK0 P` to ambient `TriangulatedK0 C`. -/
noncomputable def toTriangulatedK0 : SubcategoryK0.{w} P →+ TriangulatedK0.{w} C :=
  lift
    { obj := fun X => TriangulatedK0.of X.obj
      map_iso := fun _ _ e => TriangulatedK0.of_congr (P.ι.mapIso e)
      map_distTriang := fun {_ _ _ _ _ _} hT => TriangulatedK0.of_eq_add_of_distTriang hT }

@[simp] lemma toTriangulatedK0_of (X : P.FullSubcategory) :
    toTriangulatedK0 P (of X) = TriangulatedK0.of X.obj := lift_of _ X

@[simp] lemma toTriangulatedK0_comp_mapOfLE {P Q : ObjectProperty C} (h : P ≤ Q) :
    (toTriangulatedK0 Q).comp (mapOfLE h) = toTriangulatedK0 P := hom_ext fun X => by simp

/-- Compatibility of `toTriangulatedK0` with `fromSplitOfLE` and `TriangulatedK0.fromSplit`. -/
@[simp] lemma toTriangulatedK0_comp_fromSplitOfLE {M P : ObjectProperty C}
    [M.IsClosedUnderIsomorphisms] [M.IsClosedUnderBinaryProducts] (h : M ≤ P) :
    (toTriangulatedK0 P).comp (fromSplitOfLE h) =
      (TriangulatedK0.fromSplit C).comp (SplitK0.map M.ι) :=
  SplitK0.hom_ext fun X => by simp

variable (C) in
/-- For the top property `⊤`, `SubcategoryK0 ⊤` is canonically isomorphic to `TriangulatedK0 C`. -/
noncomputable def topEquiv : SubcategoryK0.{w} (⊤ : ObjectProperty C) ≃+ TriangulatedK0.{w} C :=
  AddMonoidHom.toAddEquiv (toTriangulatedK0 ⊤)
    (TriangulatedK0.lift
      { obj := fun X => of ⟨X, trivial⟩
        map_distTriang := fun T hT => of_distTriang (X₁ := ⟨T.obj₁, trivial⟩)
          (X₂ := ⟨T.obj₂, trivial⟩) (X₃ := ⟨T.obj₃, trivial⟩) hT })
    (hom_ext fun X => by
      have hX : (⟨X.obj, trivial⟩ : (⊤ : ObjectProperty C).FullSubcategory) = X := rfl; simp [hX])
    (TriangulatedK0.hom_ext fun X => by simp)

@[simp] lemma topEquiv_toAddMonoidHom :
    ((topEquiv C : SubcategoryK0.{w} ⊤ ≃+ TriangulatedK0.{w} C) :
      SubcategoryK0.{w} ⊤ →+ TriangulatedK0.{w} C) = toTriangulatedK0 ⊤ :=
  hom_ext fun X => by simp [topEquiv]

@[simp] lemma topEquiv_of (X : (⊤ : ObjectProperty C).FullSubcategory) :
    topEquiv C (of X) = TriangulatedK0.of X.obj := toTriangulatedK0_of X

@[simp] lemma topEquiv_symm_of (X : C) :
    (topEquiv C).symm (TriangulatedK0.of X) = of ⟨X, trivial⟩ := TriangulatedK0.lift_of _ X

variable (P) in
/-- When `P` is a triangulated subcategory, `SubcategoryK0 P` identifies canonically with
`TriangulatedK0 P.FullSubcategory`. -/
noncomputable def triangulatedEquiv [P.IsTriangulated] :
    SubcategoryK0.{w} P ≃+ TriangulatedK0.{w} P.FullSubcategory :=
  AddMonoidHom.toAddEquiv
    (lift
      { obj := fun X => TriangulatedK0.of X
        map_iso := fun _ _ e => TriangulatedK0.of_congr e
        map_distTriang := fun {X₁ X₂ X₃ _ _ _} hT =>
          TriangulatedK0.of_fullSubcategory_distTriang P hT X₁.property X₂.property X₃.property })
    (TriangulatedK0.lift
      { obj := fun X => of X
        map_distTriang := fun T hT => of_distTriang (P.ι.map_distinguished T hT) })
    (hom_ext fun X => by simp) (TriangulatedK0.hom_ext fun X => by simp)

@[simp] lemma triangulatedEquiv_of [P.IsTriangulated] (X : P.FullSubcategory) :
    triangulatedEquiv P (of X) = TriangulatedK0.of X := lift_of _ X

@[simp] lemma triangulatedEquiv_symm_of [P.IsTriangulated] (X : P.FullSubcategory) :
    (triangulatedEquiv P).symm (TriangulatedK0.of X) = of X := TriangulatedK0.lift_of _ X

/-- Compatibility of `triangulatedEquiv` with the inclusion into ambient `TriangulatedK0 C`. -/
lemma triangulatedK0_map_comp_triangulatedEquiv [P.IsTriangulated] :
    (TriangulatedK0.map P.ι).comp (triangulatedEquiv P).toAddMonoidHom = toTriangulatedK0 P :=
  hom_ext fun X => by simp
end CanonicalMaps

section Opposite
open scoped CategoryTheory.Pretriangulated.Opposite

private noncomputable def opToUnopInv (P : ObjectProperty C) :
    AdditiveInvariant P.op (SubcategoryK0.{w} P) where
  obj Y := of ⟨Y.obj.unop, Y.property⟩
  map_iso _ _ e := of_congr (P.isoMk (P.op.ι.mapIso e).unop.symm)
  map_distTriang {Y₁ Y₂ Y₃ f g h} hT :=
    (of_distTriang (X₁ := (⟨Y₃.obj.unop, Y₃.property⟩ : P.FullSubcategory))
      (X₂ := (⟨Y₂.obj.unop, Y₂.property⟩ : P.FullSubcategory))
      (X₃ := (⟨Y₁.obj.unop, Y₁.property⟩ : P.FullSubcategory))
      (unop_distinguished (Triangle.mk f g h) hT)).trans (add_comm _ _)

private noncomputable def unopToOpInv (P : ObjectProperty C) :
    AdditiveInvariant P (SubcategoryK0.{w} P.op) where
  obj X := of (⟨Opposite.op X.obj, X.property⟩ : P.op.FullSubcategory)
  map_iso _ _ e := of_congr (P.op.isoMk (P.ι.mapIso e).op.symm)
  map_distTriang {X₁ X₂ X₃ f g h} hT :=
    (of_distTriang (X₁ := (⟨Opposite.op X₃.obj, X₃.property⟩ : P.op.FullSubcategory))
      (X₂ := (⟨Opposite.op X₂.obj, X₂.property⟩ : P.op.FullSubcategory))
      (X₃ := (⟨Opposite.op X₁.obj, X₁.property⟩ : P.op.FullSubcategory))
      (op_distinguished (Triangle.mk f g h) hT)).trans (add_comm _ _)

variable (P) in
/-- Opposite duality for `SubcategoryK0`: sending `[Y]` to `[Y.unop]` identifies
`SubcategoryK0 P.op` with `SubcategoryK0 P`. -/
noncomputable def opEquiv : SubcategoryK0.{w} P.op ≃+ SubcategoryK0.{w} P :=
  AddMonoidHom.toAddEquiv (lift (opToUnopInv P)) (lift (unopToOpInv P))
    (hom_ext fun _ => by simp [opToUnopInv, unopToOpInv])
    (hom_ext fun _ => by simp [opToUnopInv, unopToOpInv])

/-- Evaluation of `SubcategoryK0.opEquiv P` on `[op X]`. -/
lemma opEquiv_of_op (X : P.FullSubcategory) :
    opEquiv P (of (⟨Opposite.op X.obj, X.property⟩ : P.op.FullSubcategory)) = of X :=
  lift_of (opToUnopInv P) ⟨Opposite.op X.obj, X.property⟩

@[simp] lemma opEquiv_of (Y : P.op.FullSubcategory) :
    opEquiv P (of Y) = of ⟨Y.obj.unop, Y.property⟩ := lift_of (opToUnopInv P) Y

@[simp] lemma opEquiv_symm_of (X : P.FullSubcategory) :
    (opEquiv P).symm (of X) = of (⟨Opposite.op X.obj, X.property⟩ : P.op.FullSubcategory) :=
  lift_of (unopToOpInv P) X

/-- Naturality of `SubcategoryK0.opEquiv` with respect to `toTriangulatedK0`. -/
theorem toTriangulatedK0_opEquiv (x : SubcategoryK0.{w} P.op) :
    TriangulatedK0.opEquiv C (toTriangulatedK0 P.op x) = toTriangulatedK0 P (opEquiv P x) :=
  DFunLike.congr_fun
    (hom_ext (f := (TriangulatedK0.opEquiv C).toAddMonoidHom.comp (toTriangulatedK0 P.op))
      (g := (toTriangulatedK0 P).comp (opEquiv P).toAddMonoidHom) fun _ => by simp) x

/-- Naturality of `SubcategoryK0.opEquiv` with respect to inclusions `P ≤ Q`. -/
theorem opEquiv_mapOfLE {P Q : ObjectProperty C} (h : P ≤ Q) (x : SubcategoryK0.{w} P.op) :
    opEquiv Q (mapOfLE (ObjectProperty.op_monotone h) x) = mapOfLE h (opEquiv P x) :=
  DFunLike.congr_fun
    (hom_ext (f := (opEquiv Q).toAddMonoidHom.comp (mapOfLE (ObjectProperty.op_monotone h)))
      (g := (mapOfLE h).comp (opEquiv P).toAddMonoidHom) fun _ => by simp) x
end Opposite

end SubcategoryK0
end SubcategoryK0

section RelativeSubcategoryK0
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]

/-- The family of relative distinguished-triangle relations on `P.FullSubcategory` with third
vertex in `Q`: `freeOf X₂ - freeOf X₁ - freeOf X₃` for every distinguished triangle
`X₁.obj ⟶ X₂.obj ⟶ X₃.obj ⟶ X₁.obj⟦1⟧` in `C` with `X₁, X₂, X₃ : P.FullSubcategory` and
`Q X₃.obj`. -/
def relativeTriangleRelations (P Q : ObjectProperty C) :
    Set (FreeAbelianGroup (ObjectCode.{w} P.FullSubcategory)) :=
  {r | ∃ (X₁ X₂ X₃ : P.FullSubcategory) (f : X₁.obj ⟶ X₂.obj) (g : X₂.obj ⟶ X₃.obj)
    (h : X₃.obj ⟶ X₁.obj⟦(1 : ℤ)⟧),
    Triangle.mk f g h ∈ distTriang C ∧ Q X₃.obj ∧ r = freeOf X₂ - freeOf X₁ - freeOf X₃}

lemma relativeTriangleRelations_def (P Q : ObjectProperty C) :
    relativeTriangleRelations.{w} P Q =
      {r | ∃ (X₁ X₂ X₃ : P.FullSubcategory) (f : X₁.obj ⟶ X₂.obj) (g : X₂.obj ⟶ X₃.obj)
        (h : X₃.obj ⟶ X₁.obj⟦(1 : ℤ)⟧),
        Triangle.mk f g h ∈ distTriang C ∧ Q X₃.obj ∧
          r = freeOf X₂ - freeOf X₁ - freeOf X₃} := by rfl

lemma mem_relativeTriangleRelations_iff {P Q : ObjectProperty C}
    {r : FreeAbelianGroup (ObjectCode.{w} P.FullSubcategory)} :
    r ∈ relativeTriangleRelations.{w} P Q ↔
      ∃ (X₁ X₂ X₃ : P.FullSubcategory) (f : X₁.obj ⟶ X₂.obj) (g : X₂.obj ⟶ X₃.obj)
        (h : X₃.obj ⟶ X₁.obj⟦(1 : ℤ)⟧),
        Triangle.mk f g h ∈ distTriang C ∧ Q X₃.obj ∧
          r = freeOf X₂ - freeOf X₁ - freeOf X₃ := by rfl

/-- The relative Grothendieck group of `P` with respect to `Q`: the free abelian group on
isomorphism classes of objects in `P` modulo `[X₂] = [X₁] + [X₃]` for ambient distinguished
triangles `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧` with `X₁, X₂, X₃` in `P` and `Q X₃`. -/
def RelativeSubcategoryK0 (P Q : ObjectProperty C) : Type w :=
  PresentedK0 (relativeTriangleRelations.{w} P Q)

/-- The additive commutative group structure on `RelativeSubcategoryK0 P Q`. -/
instance (P Q : ObjectProperty C) : AddCommGroup (RelativeSubcategoryK0.{w} P Q) :=
  inferInstanceAs (AddCommGroup (PresentedK0 (relativeTriangleRelations.{w} P Q)))

namespace RelativeSubcategoryK0
variable {P Q : ObjectProperty C}

/-- The class of an object of `P.FullSubcategory` in `RelativeSubcategoryK0 P Q`. -/
noncomputable def of (X : P.FullSubcategory) : RelativeSubcategoryK0.{w} P Q := PresentedK0.of X

/-- Isomorphic objects in `P.FullSubcategory` have equal classes in `RelativeSubcategoryK0 P Q`. -/
lemma of_congr {X Y : P.FullSubcategory} (e : X ≅ Y) :
    (of X : RelativeSubcategoryK0.{w} P Q) = of Y := PresentedK0.of_congr e

/-- **The defining relation of `RelativeSubcategoryK0`**: an ambient distinguished triangle with
vertices in `P` and third vertex in `Q` imposes `[X₂] = [X₁] + [X₃]`. -/
theorem of_distTriang {X₁ X₂ X₃ : P.FullSubcategory} {f : X₁.obj ⟶ X₂.obj}
    {g : X₂.obj ⟶ X₃.obj} {h : X₃.obj ⟶ X₁.obj⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) (hQ : Q X₃.obj) :
    (of X₂ : RelativeSubcategoryK0.{w} P Q) = of X₁ + of X₃ := by
  have hmem : freeOf X₂ - freeOf X₁ - freeOf X₃ ∈ relativeTriangleRelations.{w} P Q :=
    ⟨X₁, X₂, X₃, f, g, h, hT, hQ, rfl⟩
  have hzero := (PresentedK0.mk_eq_zero_of_mem hmem :
    (PresentedK0.mk (freeOf X₂ - freeOf X₁ - freeOf X₃) : RelativeSubcategoryK0.{w} P Q) = 0)
  rw [sub_sub, map_sub, map_add, PresentedK0.mk_freeOf, PresentedK0.mk_freeOf,
    PresentedK0.mk_freeOf, sub_eq_zero] at hzero
  exact hzero

/-- The image of `RelativeSubcategoryK0.of` generates `RelativeSubcategoryK0 P Q`. -/
theorem closure_range_of :
    AddSubgroup.closure
      (Set.range (of : P.FullSubcategory → RelativeSubcategoryK0.{w} P Q)) = ⊤ :=
  PresentedK0.closure_range_of

/-- Induction on elements of `RelativeSubcategoryK0 P Q` via object generators. -/
@[elab_as_elim]
theorem induction_on {motive : RelativeSubcategoryK0.{w} P Q → Prop}
    (x : RelativeSubcategoryK0.{w} P Q) (zero : motive 0)
    (of : ∀ X : P.FullSubcategory, motive (RelativeSubcategoryK0.of X))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (neg : ∀ a, motive a → motive (-a)) : motive x :=
  PresentedK0.induction_on x zero of add neg

section HomExt
variable {G : Type*} [AddMonoid G]
/-- Two homomorphisms out of `RelativeSubcategoryK0 P Q` agreeing on object classes are equal. -/
@[ext] theorem hom_ext {f g : RelativeSubcategoryK0.{w} P Q →+ G}
    (h : ∀ X : P.FullSubcategory, f (of X) = g (of X)) : f = g := PresentedK0.hom_ext h
end HomExt

/-- A homomorphism into `RelativeSubcategoryK0 P Q` whose range contains every object class is
surjective. -/
theorem surjective_of_forall_of_mem_range {G : Type*} [AddGroup G]
    {f : G →+ RelativeSubcategoryK0.{w} P Q} (h : ∀ X : P.FullSubcategory, of X ∈ f.range) :
    Function.Surjective f := PresentedK0.surjective_of_forall_of_mem_range h

section UniversalProperty
variable (P Q) in
/-- An additive invariant for `RelativeSubcategoryK0 P Q`: an isomorphism-invariant function on
`P.FullSubcategory` additive on ambient distinguished triangles whose third vertex lies in `Q`. -/
@[ext]
structure AdditiveInvariant (G : Type*) [AddCommGroup G] where
  /-- The value of the invariant on an object of `P.FullSubcategory`. -/
  obj : P.FullSubcategory → G
  /-- Isomorphic objects receive equal values. -/
  map_iso : ∀ ⦃X Y : P.FullSubcategory⦄, (X ≅ Y) → obj X = obj Y
  /-- The value on the middle term of a distinguished triangle with third vertex in `Q` is the
  sum of the outer values. -/
  map_distTriang : ∀ ⦃X₁ X₂ X₃ : P.FullSubcategory⦄ {f : X₁.obj ⟶ X₂.obj}
    {g : X₂.obj ⟶ X₃.obj} {h : X₃.obj ⟶ X₁.obj⟦(1 : ℤ)⟧},
    Triangle.mk f g h ∈ distTriang C → Q X₃.obj → obj X₂ = obj X₁ + obj X₃

variable {G : Type*} [AddCommGroup G]

omit [EssentiallySmall.{w} C] in
/-- When `P` contains zero and `Q` contains zero and is closed under isomorphisms, isomorphism
invariance follows from additivity on relative distinguished triangles. -/
def AdditiveInvariant.mkOfContainsZero [P.ContainsZero] [Q.ContainsZero]
    [Q.IsClosedUnderIsomorphisms] (obj : P.FullSubcategory → G)
    (map_distTriang : ∀ ⦃X₁ X₂ X₃ : P.FullSubcategory⦄ {f : X₁.obj ⟶ X₂.obj}
      {g : X₂.obj ⟶ X₃.obj} {h : X₃.obj ⟶ X₁.obj⟦(1 : ℤ)⟧},
      Triangle.mk f g h ∈ distTriang C → Q X₃.obj → obj X₂ = obj X₁ + obj X₃) :
    AdditiveInvariant P Q G where
  obj := obj
  map_iso {X Y} e := by
    let Z : P.FullSubcategory := 0
    have hZ : IsZero Z.obj := P.ι.map_isZero (isZero_zero P.FullSubcategory)
    have hQZ : Q Z.obj := Q.prop_of_isZero hZ
    have hZ0 : obj Z = 0 :=
      add_eq_right.1 (map_distTriang (isZero_triangle_distinguished hZ) hQZ).symm
    have hXY := map_distTriang (iso_isZero_triangle_distinguished (P.ι.mapIso e) hZ) hQZ
    rw [hZ0, add_zero] at hXY; exact hXY.symm
  map_distTriang := map_distTriang

private def AdditiveInvariant.toPresented (a : AdditiveInvariant P Q G) :
    PresentedK0.AdditiveInvariant (relativeTriangleRelations.{w} P Q) G where
  obj := a.obj
  map_iso := a.map_iso
  map_rel := by
    rintro _ ⟨X₁, X₂, X₃, f, g, h, hT, hQ, rfl⟩
    rw [map_sub, map_sub, freeLift_freeOf a.map_iso, freeLift_freeOf a.map_iso,
      freeLift_freeOf a.map_iso, a.map_distTriang hT hQ]
    abel

/-- The homomorphism out of `RelativeSubcategoryK0 P Q` induced by an `AdditiveInvariant`. -/
noncomputable def lift (a : AdditiveInvariant P Q G) : RelativeSubcategoryK0.{w} P Q →+ G :=
  PresentedK0.lift a.toPresented

@[simp] lemma lift_of (a : AdditiveInvariant P Q G) (X : P.FullSubcategory) :
    lift a (of X) = a.obj X := PresentedK0.lift_of a.toPresented X

/-- Any homomorphism agreeing with a relative additive invariant on object classes is its lift. -/
theorem lift_unique (a : AdditiveInvariant P Q G) (f : RelativeSubcategoryK0.{w} P Q →+ G)
    (hf : ∀ X : P.FullSubcategory, f (of X) = a.obj X) : f = lift a :=
  hom_ext fun X => by rw [hf, lift_of]

/-- **Universal property of `RelativeSubcategoryK0 P Q`**: relative additive invariants with values
in `G` correspond bijectively to homomorphisms `RelativeSubcategoryK0 P Q →+ G`. -/
noncomputable def liftEquiv : AdditiveInvariant P Q G ≃ (RelativeSubcategoryK0.{w} P Q →+ G) where
  toFun := lift
  invFun f :=
    { obj := fun X => f (of X)
      map_iso := fun _ _ e => by rw [of_congr e]
      map_distTriang := fun {_ _ _ _ _ _} hT hQ => by rw [of_distTriang hT hQ, map_add] }
  left_inv a := by ext X; exact lift_of a X
  right_inv f := (lift_unique _ f fun _ => rfl).symm

@[simp] lemma liftEquiv_apply (a : AdditiveInvariant P Q G) : liftEquiv a = lift a := by rfl

@[simp] lemma liftEquiv_symm_apply_obj (f : RelativeSubcategoryK0.{w} P Q →+ G)
    (X : P.FullSubcategory) :
    ((liftEquiv (P := P) (Q := Q) (G := G)).symm f).obj X = f (of X) := by rfl
end UniversalProperty

section CanonicalMaps
/-- Comparison homomorphism from split `K₀` of a subcategory `M` (closed under isomorphisms and
binary products) into `RelativeSubcategoryK0 P Q` when `M ≤ P` and `M ≤ Q`. -/
noncomputable def fromSplitOfLE {M P Q : ObjectProperty C} [M.IsClosedUnderIsomorphisms]
    [M.IsClosedUnderBinaryProducts] (hMP : M ≤ P) (hMQ : M ≤ Q) :
    SplitK0.{w} M.FullSubcategory →+ RelativeSubcategoryK0.{w} P Q :=
  SplitK0.lift
    { obj := fun X => of ⟨X.obj, hMP X.obj X.property⟩
      map_iso := fun _ _ e => of_congr (P.isoMk (M.ι.mapIso e))
      map_biprod := fun X Y => of_distTriang (X₁ := ⟨X.obj, hMP X.obj X.property⟩)
        (X₂ := ⟨(X ⊞ Y).obj, hMP (X ⊞ Y).obj (X ⊞ Y).property⟩)
        (X₃ := ⟨Y.obj, hMP Y.obj Y.property⟩)
        (biprod_fullSubcategory_triangle_distinguished M X Y) (hMQ Y.obj Y.property) }

@[simp] lemma fromSplitOfLE_of {M P Q : ObjectProperty C} [M.IsClosedUnderIsomorphisms]
    [M.IsClosedUnderBinaryProducts] (hMP : M ≤ P) (hMQ : M ≤ Q) (X : M.FullSubcategory) :
    fromSplitOfLE hMP hMQ (SplitK0.of X) = of ⟨X.obj, hMP X.obj X.property⟩ :=
  SplitK0.lift_of _ X

variable (P Q) in
/-- Canonical quotient homomorphism `RelativeSubcategoryK0 P Q →+ SubcategoryK0 P` obtained by
imposing all ambient triangle relations in `P`. -/
noncomputable def toSubcategoryK0 : RelativeSubcategoryK0.{w} P Q →+ SubcategoryK0.{w} P :=
  PresentedK0.ofLE (by
    rintro _ ⟨X₁, X₂, X₃, f, g, h, hT, -, rfl⟩
    exact AddSubgroup.subset_closure ⟨X₁, X₂, X₃, f, g, h, hT, rfl⟩)

@[simp] lemma toSubcategoryK0_of (X : P.FullSubcategory) :
    toSubcategoryK0 P Q (of X) = SubcategoryK0.of X := PresentedK0.ofLE_of _ X

/-- The comparison `RelativeSubcategoryK0.toSubcategoryK0 P Q` is surjective. -/
theorem toSubcategoryK0_surjective (P Q : ObjectProperty C) :
    Function.Surjective (toSubcategoryK0.{w} P Q) :=
  SubcategoryK0.surjective_of_forall_of_mem_range fun X => ⟨of X, toSubcategoryK0_of X⟩

/-- Compatibility of `toSubcategoryK0` with `fromSplitOfLE`. -/
@[simp] lemma toSubcategoryK0_comp_fromSplitOfLE {M P Q : ObjectProperty C}
    [M.IsClosedUnderIsomorphisms] [M.IsClosedUnderBinaryProducts] (hMP : M ≤ P) (hMQ : M ≤ Q) :
    (toSubcategoryK0 P Q).comp (fromSplitOfLE hMP hMQ) = SubcategoryK0.fromSplitOfLE hMP :=
  SplitK0.hom_ext fun X => by simp
end CanonicalMaps

end RelativeSubcategoryK0
end RelativeSubcategoryK0

section ShiftNegAux
variable {C : Type u} [Category.{v} C] [HasShift C ℤ]

private lemma prop_shift_neg_nat (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [P.IsStableUnderShiftBy (-1 : ℤ)] (n : ℕ) {X : C} (hX : P X) : P (X⟦-(n : ℤ)⟧) := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero, neg_zero] using P.prop_of_iso ((shiftFunctorZero C ℤ).symm.app X) hX
  | succ n ih =>
    have e : (X⟦-(n : ℤ)⟧)⟦(-1 : ℤ)⟧ ≅ X⟦-((n + 1 : ℕ) : ℤ)⟧ :=
      (shiftFunctorAdd' C (-(n : ℤ)) (-1) (-((n + 1 : ℕ) : ℤ)) (by push_cast; ring)).symm.app X
    exact P.prop_of_iso e (P.le_shift (-1) _ ih)
end ShiftNegAux

section ShiftNegClosed
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]

namespace SubcategoryK0
variable {P : ObjectProperty C} [P.ContainsZero] [P.IsClosedUnderIsomorphisms]
  [P.IsStableUnderShiftBy (-1 : ℤ)]

/-- In `SubcategoryK0 P` for a negative-shift-closed property `P`, shifting by `-1` negates
the class: `[X⟦-1⟧] = -[X]`. -/
theorem of_shift_neg_one (X : P.FullSubcategory) :
    (of ⟨X.obj⟦(-1 : ℤ)⟧, P.le_shift (-1) X.obj X.property⟩ : SubcategoryK0.{w} P) = -of X := by
  let e : (X.obj⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ ≅ X.obj :=
    (shiftFunctorCompIsoId C (-1 : ℤ) 1 (neg_add_cancel 1)).app X.obj
  have hT : Triangle.mk (0 : X.obj⟦(-1 : ℤ)⟧ ⟶ 0) (0 : (0 : C) ⟶ X.obj) e.inv ∈ distTriang C :=
    isomorphic_distinguished _ (contractible_distinguished₂ (X.obj⟦(-1 : ℤ)⟧)) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e.symm (by simp) (by simp) (by simp))
  have hrel := of_distTriang (X₁ := ⟨X.obj⟦(-1 : ℤ)⟧, P.le_shift (-1) X.obj X.property⟩)
    (X₂ := ⟨0, P.prop_zero⟩) (X₃ := X) hT
  have h0 : (of (⟨0, P.prop_zero⟩ : P.FullSubcategory) : SubcategoryK0.{w} P) = 0 :=
    of_eq_zero_of_isZero (IsZero.of_full_of_faithful_of_isZero P.ι _ (isZero_zero C))
  rw [h0] at hrel
  exact eq_neg_of_add_eq_zero_left hrel.symm

/-- Iterated negative shifts in `SubcategoryK0 P`: `[X⟦-n⟧] = (-1)^n • [X]`. -/
theorem of_shift_neg_nat (n : ℕ) (X : P.FullSubcategory) (h : P (X.obj⟦-(n : ℤ)⟧)) :
    (of ⟨X.obj⟦-(n : ℤ)⟧, h⟩ : SubcategoryK0.{w} P) = (-1 : ℤ) ^ n • of X := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero, neg_zero, pow_zero, one_zsmul] using
      of_congr (P.isoMk ((shiftFunctorZero C ℤ).app X.obj))
  | succ n ih =>
    have hn : P (X.obj⟦-(n : ℤ)⟧) := prop_shift_neg_nat P n X.property
    have e : X.obj⟦-((n + 1 : ℕ) : ℤ)⟧ ≅ (X.obj⟦-(n : ℤ)⟧)⟦(-1 : ℤ)⟧ :=
      (shiftFunctorAdd' C (-(n : ℤ)) (-1) (-((n + 1 : ℕ) : ℤ)) (by push_cast; ring)).app X.obj
    calc
      (of ⟨X.obj⟦-((n + 1 : ℕ) : ℤ)⟧, h⟩ : SubcategoryK0.{w} P)
        = of ⟨(X.obj⟦-(n : ℤ)⟧)⟦(-1 : ℤ)⟧, P.le_shift (-1) (X.obj⟦-(n : ℤ)⟧) hn⟩ :=
          of_congr (P.isoMk e : (⟨X.obj⟦-((n + 1 : ℕ) : ℤ)⟧, h⟩ : P.FullSubcategory) ≅
            ⟨(X.obj⟦-(n : ℤ)⟧)⟦(-1 : ℤ)⟧, P.le_shift (-1) (X.obj⟦-(n : ℤ)⟧) hn⟩)
      _ = -of ⟨X.obj⟦-(n : ℤ)⟧, hn⟩ := of_shift_neg_one ⟨X.obj⟦-(n : ℤ)⟧, hn⟩
      _ = -((-1 : ℤ) ^ n • of X) := by rw [ih hn]
      _ = (-1 : ℤ) ^ (n + 1) • of X := by rw [pow_succ, mul_neg_one, neg_zsmul]

private lemma shiftNeg_class_independent (X : C) {m n : ℕ}
    (hm : P (X⟦-(m : ℤ)⟧)) (hn : P (X⟦-(n : ℤ)⟧)) :
    (-1 : ℤ) ^ m • (of ⟨X⟦-(m : ℤ)⟧, hm⟩ : SubcategoryK0.{w} P) =
      (-1 : ℤ) ^ n • of ⟨X⟦-(n : ℤ)⟧, hn⟩ := by
  have hle : ∀ (a k : ℕ) (ha : P (X⟦-(a : ℤ)⟧)) (hak : P (X⟦-((a + k : ℕ) : ℤ)⟧)),
      (-1 : ℤ) ^ (a + k) • (of ⟨X⟦-((a + k : ℕ) : ℤ)⟧, hak⟩ : SubcategoryK0.{w} P) =
        (-1 : ℤ) ^ a • of ⟨X⟦-(a : ℤ)⟧, ha⟩ := by
    intro a k ha hak
    have ha' : P ((⟨X⟦-(a : ℤ)⟧, ha⟩ : P.FullSubcategory).obj⟦-(k : ℤ)⟧) :=
      prop_shift_neg_nat P k ha
    have e : X⟦-((a + k : ℕ) : ℤ)⟧ ≅ (X⟦-(a : ℤ)⟧)⟦-(k : ℤ)⟧ :=
      (shiftFunctorAdd' C (-(a : ℤ)) (-(k : ℤ)) (-((a + k : ℕ) : ℤ)) (by push_cast; ring)).app X
    rw [of_congr (P.isoMk e : (⟨_, hak⟩ : P.FullSubcategory) ≅ ⟨_, ha'⟩),
      of_shift_neg_nat k ⟨X⟦-(a : ℤ)⟧, ha⟩ ha', smul_smul, pow_add, mul_assoc,
      ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
  rcases le_total m n with hmn | hnm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn; exact (hle m k hm hn).symm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm; exact hle n k hn hm

private noncomputable def shiftNegInv (hcov : ∀ X : C, ∃ n : ℕ, P (X⟦-(n : ℤ)⟧)) :
    TriangulatedK0.AdditiveInvariant C (SubcategoryK0.{w} P) where
  obj X := (-1 : ℤ) ^ (hcov X).choose • of ⟨X⟦-((hcov X).choose : ℤ)⟧, (hcov X).choose_spec⟩
  map_distTriang {T} hT := by
    let N := max (hcov T.obj₁).choose (max (hcov T.obj₂).choose (hcov T.obj₃).choose)
    have hshift : ∀ (Y : C) {m : ℕ}, m ≤ N → P (Y⟦-(m : ℤ)⟧) → P (Y⟦-(N : ℤ)⟧) := by
      intro Y m hm hYm
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
      have e : (Y⟦-(m : ℤ)⟧)⟦-(k : ℤ)⟧ ≅ Y⟦-(N : ℤ)⟧ :=
        (shiftFunctorAdd' C (-(m : ℤ)) (-(k : ℤ)) (-(N : ℤ))
          (by rw [hk]; push_cast; ring)).symm.app Y
      exact P.prop_of_iso e (prop_shift_neg_nat P k hYm)
    have h₁ := hshift T.obj₁ (le_max_left _ _) (hcov T.obj₁).choose_spec
    have h₂ := hshift T.obj₂ (le_trans (le_max_left _ _) (le_max_right _ _))
      (hcov T.obj₂).choose_spec
    have h₃ := hshift T.obj₃ (le_trans (le_max_right _ _) (le_max_right _ _))
      (hcov T.obj₃).choose_spec
    have hrel := of_distTriang (X₁ := ⟨T.obj₁⟦-(N : ℤ)⟧, h₁⟩) (X₂ := ⟨T.obj₂⟦-(N : ℤ)⟧, h₂⟩)
      (X₃ := ⟨T.obj₃⟦-(N : ℤ)⟧, h₃⟩) (Triangle.shift_distinguished T hT (-(N : ℤ)))
    have hsmul := congrArg (fun x : SubcategoryK0.{w} P => (-1 : ℤ) ^ N • x) hrel
    rw [smul_add] at hsmul
    rw [shiftNeg_class_independent T.obj₂ (hcov T.obj₂).choose_spec h₂,
      shiftNeg_class_independent T.obj₁ (hcov T.obj₁).choose_spec h₁,
      shiftNeg_class_independent T.obj₃ (hcov T.obj₃).choose_spec h₃]
    exact hsmul

private lemma shiftNegInv_obj (hcov : ∀ X : C, ∃ n : ℕ, P (X⟦-(n : ℤ)⟧)) (X : C) :
    (shiftNegInv hcov).obj X =
      (-1 : ℤ) ^ (hcov X).choose • of ⟨X⟦-((hcov X).choose : ℤ)⟧, (hcov X).choose_spec⟩ := rfl

/-- **Negative-shift-closed subcategory `K₀` isomorphism**: if `P` contains zero, is closed under
isomorphisms and `(-1)`-shifts, and every object of `C` enters `P` after sufficiently many negative
shifts, then `toTriangulatedK0 P` is an isomorphism `SubcategoryK0 P ≃+ TriangulatedK0 C`. -/
noncomputable def equivTriangulatedK0OfShiftNeg (hcov : ∀ X : C, ∃ n : ℕ, P (X⟦-(n : ℤ)⟧)) :
    SubcategoryK0.{w} P ≃+ TriangulatedK0.{w} C :=
  AddMonoidHom.toAddEquiv (toTriangulatedK0 P) (TriangulatedK0.lift (shiftNegInv hcov))
    (hom_ext fun X => by
      rw [AddMonoidHom.comp_apply, toTriangulatedK0_of, TriangulatedK0.lift_of, shiftNegInv_obj,
        AddMonoidHom.id_apply]
      have h0 : P (X.obj⟦-(0 : ℤ)⟧) := by
        simpa only [neg_zero] using P.prop_of_iso ((shiftFunctorZero C ℤ).symm.app X.obj) X.property
      rw [shiftNeg_class_independent X.obj (hcov X.obj).choose_spec h0,
        of_shift_neg_nat 0 X h0]; simp)
    (TriangulatedK0.hom_ext fun X => by
      rw [AddMonoidHom.comp_apply, TriangulatedK0.lift_of, shiftNegInv_obj, map_zsmul,
        toTriangulatedK0_of, TriangulatedK0.of_shift, Int.negOnePow_neg,
        Int.coe_negOnePow_natCast, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
        one_zsmul, AddMonoidHom.id_apply])

@[simp] lemma equivTriangulatedK0OfShiftNeg_toAddMonoidHom
    (hcov : ∀ X : C, ∃ n : ℕ, P (X⟦-(n : ℤ)⟧)) :
    ((equivTriangulatedK0OfShiftNeg hcov : SubcategoryK0.{w} P ≃+ TriangulatedK0.{w} C) :
      SubcategoryK0.{w} P →+ TriangulatedK0.{w} C) = toTriangulatedK0 P :=
  hom_ext fun X => by simp [equivTriangulatedK0OfShiftNeg]

@[simp] lemma equivTriangulatedK0OfShiftNeg_of (hcov : ∀ X : C, ∃ n : ℕ, P (X⟦-(n : ℤ)⟧))
    (X : P.FullSubcategory) : equivTriangulatedK0OfShiftNeg hcov (of X) = TriangulatedK0.of X.obj :=
  toTriangulatedK0_of X

@[simp] lemma equivTriangulatedK0OfShiftNeg_symm_of_obj (hcov : ∀ X : C, ∃ n : ℕ, P (X⟦-(n : ℤ)⟧))
    (X : P.FullSubcategory) :
    (equivTriangulatedK0OfShiftNeg hcov).symm (TriangulatedK0.of X.obj) = of X :=
  (equivTriangulatedK0OfShiftNeg hcov).injective (by simp)

/-- Evaluation of `(equivTriangulatedK0OfShiftNeg hcov).symm` on `TriangulatedK0.of X` using any
`n : ℕ` with `P (X⟦-(n : ℤ)⟧)`. -/
theorem equivTriangulatedK0OfShiftNeg_symm_of (hcov : ∀ X : C, ∃ n : ℕ, P (X⟦-(n : ℤ)⟧))
    (X : C) {n : ℕ} (h : P (X⟦-(n : ℤ)⟧)) :
    (equivTriangulatedK0OfShiftNeg hcov).symm (TriangulatedK0.of X) =
      (-1 : ℤ) ^ n • of ⟨X⟦-(n : ℤ)⟧, h⟩ := by
  change (TriangulatedK0.lift (shiftNegInv hcov)) (TriangulatedK0.of X) = _
  rw [TriangulatedK0.lift_of, shiftNegInv_obj]
  exact shiftNeg_class_independent X (hcov X).choose_spec h
end SubcategoryK0
end ShiftNegClosed

section Witness
namespace Triangulated

section
variable (A : Type u) [Category.{v} A] [Preadditive A]
/-- The object property on the bounded homotopy category `Kᵇ(A)` cutting out complexes
homotopy equivalent to a cochain complex concentrated in nonnegative degrees (`≥ 0`). -/
def nonnegComplexProp : ObjectProperty (HomotopyCategory.Bounded A) :=
  fun K ↦ ∃ L : CochainComplex A ℤ,
    L.IsStrictlyGE 0 ∧ Nonempty (K.obj ≅ (_root_.HomotopyCategory.quotient A (.up ℤ)).obj L)

lemma nonnegComplexProp_def :
    nonnegComplexProp A = fun K ↦ ∃ L : CochainComplex A ℤ,
      L.IsStrictlyGE 0 ∧ Nonempty (K.obj ≅ (_root_.HomotopyCategory.quotient A (.up ℤ)).obj L) := by
  rfl

@[grind =] lemma mem_nonnegComplexProp_iff (K : HomotopyCategory.Bounded A) :
    nonnegComplexProp A K ↔ ∃ L : CochainComplex A ℤ,
      L.IsStrictlyGE 0 ∧ Nonempty (K.obj ≅ (_root_.HomotopyCategory.quotient A (.up ℤ)).obj L) := by
  rfl

/-- `nonnegComplexProp A` is closed under homotopy isomorphisms in `Kᵇ(A)`. -/
instance instIsClosedUnderIsomorphismsNonnegComplexProp :
    (nonnegComplexProp A).IsClosedUnderIsomorphisms where
  of_iso {K K'} e hK := by
    obtain ⟨L, hL, ⟨i⟩⟩ := hK; exact ⟨L, hL, ⟨(HomotopyCategory.Bounded.ι A).mapIso e.symm ≪≫ i⟩⟩

/-- `nonnegComplexProp A` is closed under negative shifts `⟦-1⟧`. -/
instance instIsStableUnderShiftNegOneNonnegComplexProp :
    (nonnegComplexProp A).IsStableUnderShiftBy (-1 : ℤ) where
  le_shift K hK := by
    obtain ⟨L, hL, ⟨e⟩⟩ := hK; have : L.IsStrictlyGE 0 := hL
    have hL1 : (L⟦(-1 : ℤ)⟧).IsStrictlyGE 1 := L.isStrictlyGE_shift 0 (-1) 1 (by omega)
    have hL0 : (L⟦(-1 : ℤ)⟧).IsStrictlyGE 0 := (L⟦(-1 : ℤ)⟧).isStrictlyGE_of_ge 0 1 (by omega)
    refine ⟨L⟦(-1 : ℤ)⟧, hL0, ⟨((HomotopyCategory.Bounded.ι A).commShiftIso (-1 : ℤ)).app K ≪≫
      (shiftFunctor (_root_.HomotopyCategory A (.up ℤ)) (-1 : ℤ)).mapIso e ≪≫
      eqToIso (_root_.HomotopyCategory.shift_quotient_obj L (-1 : ℤ))⟩⟩

variable {A} in
/-- Every bounded complex enters `nonnegComplexProp A` after sufficiently many negative shifts. -/
theorem forall_exists_nonnegComplexProp_shift_neg (K : HomotopyCategory.Bounded A) :
    ∃ n : ℕ, nonnegComplexProp A (K⟦-(n : ℤ)⟧) := by
  obtain ⟨a, -, ha, -⟩ := HomotopyCategory.Bounded.exists_isStrictlyGE_isStrictlyLE K
  have : CochainComplex.IsStrictlyGE K.obj.as a := ha
  let n : ℕ := (-a).toNat
  have hn : (0 : ℤ) ≤ a + n := by have := Int.self_le_toNat (-a); omega
  have h1 : CochainComplex.IsStrictlyGE (K.obj.as⟦-(n : ℤ)⟧) (a + n) :=
    CochainComplex.isStrictlyGE_shift K.obj.as a (-(n : ℤ)) (a + n) (by ring)
  have h0 : CochainComplex.IsStrictlyGE (K.obj.as⟦-(n : ℤ)⟧) 0 :=
    CochainComplex.isStrictlyGE_of_ge (K.obj.as⟦-(n : ℤ)⟧) 0 (a + n) hn
  have hq : (_root_.HomotopyCategory.quotient A (.up ℤ)).obj K.obj.as = K.obj := by
    cases K.obj; rfl
  refine ⟨n, K.obj.as⟦-(n : ℤ)⟧, h0, ⟨((HomotopyCategory.Bounded.ι A).commShiftIso (-(n : ℤ))).app K
    ≪≫ eqToIso (congrArg (·⟦-(n : ℤ)⟧) hq.symm) ≪≫
    eqToIso (_root_.HomotopyCategory.shift_quotient_obj K.obj.as _)⟩⟩
end

section
variable (A : Type u) [Category.{v} A] [Preadditive A] [HasZeroObject A]
/-- `nonnegComplexProp A` contains zero objects. -/
instance instContainsZeroNonnegComplexProp : (nonnegComplexProp A).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, ⟨0, inferInstance,
    ⟨IsZero.iso ((HomotopyCategory.Bounded.ι A).map_isZero (isZero_zero _))
      ((_root_.HomotopyCategory.quotient A (.up ℤ)).map_isZero (isZero_zero _))⟩⟩⟩

/-- The stalk complex `V[0]` in degree `0` satisfies `nonnegComplexProp A`. -/
lemma nonnegComplexProp_singleFunctor_zero (V : A) :
    nonnegComplexProp A ((HomotopyCategory.Bounded.singleFunctor A 0).obj V) :=
  ⟨(HomologicalComplex.single A (.up ℤ) 0).obj V, inferInstance,
    ⟨(HomotopyCategory.Bounded.singleFunctorCompιIso A 0).app V ≪≫
      eqToIso (_root_.HomotopyCategory.quotient_obj_singleFunctors_obj A 0 V).symm⟩⟩
end

section
variable (A : Type u) [Category.{v} A] [Preadditive A] [HasZeroObject A] [HasBinaryBiproducts A]
/-- `nonnegComplexProp A` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsNonnegComplexProp :
    (nonnegComplexProp A).IsClosedUnderBinaryProducts :=
  (nonnegComplexProp A).isClosedUnderBinaryProducts_of_prop_biprod fun K₁ K₂ h₁ h₂ => by
    obtain ⟨L₁, hL₁, ⟨e₁⟩⟩ := h₁; obtain ⟨L₂, hL₂, ⟨e₂⟩⟩ := h₂
    have : L₁.IsStrictlyGE 0 := hL₁; have : L₂.IsStrictlyGE 0 := hL₂
    have hL : (L₁ ⊞ L₂).IsStrictlyGE 0 := by
      rw [CochainComplex.isStrictlyGE_iff]; intro i hi
      refine IsZero.of_iso ?_ ((HomologicalComplex.eval A (.up ℤ) i).mapBiprod L₁ L₂)
      rw [IsZero.iff_id_eq_zero]; apply biprod.hom_ext
      · exact (CochainComplex.isZero_of_isStrictlyGE L₁ 0 i hi).eq_of_tgt _ _
      · exact (CochainComplex.isZero_of_isStrictlyGE L₂ 0 i hi).eq_of_tgt _ _
    refine ⟨L₁ ⊞ L₂, hL, ⟨(HomotopyCategory.Bounded.ι A).mapBiprod K₁ K₂ ≪≫ biprod.mapIso e₁ e₂
      ≪≫ ((_root_.HomotopyCategory.quotient A (.up ℤ)).mapBiprod L₁ L₂).symm⟩⟩
end

/-- The stalk complex `ℚ[-1]` in degree `-1` does not satisfy `nonnegComplexProp`: its `-1`-th
cohomology is nonzero, whereas every complex in `nonnegComplexProp` has vanishing `H⁻¹`. -/
theorem not_nonnegComplexProp_single_neg_one :
    ¬ nonnegComplexProp (FGModuleCat.{0} ℚ)
      ((HomotopyCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) (-1)).obj
        (FGModuleCat.of ℚ ℚ)) := by
  rintro ⟨L, hL, ⟨e⟩⟩
  let V := FGModuleCat.of ℚ ℚ
  let H := _root_.HomotopyCategory.homologyFunctor (FGModuleCat.{0} ℚ) (.up ℤ) (-1)
  have : L.IsStrictlyGE 0 := hL
  have hZL :
      IsZero (H.obj ((_root_.HomotopyCategory.quotient (FGModuleCat.{0} ℚ) (.up ℤ)).obj L)) :=
    IsZero.of_iso (CochainComplex.isZero_of_isGE L 0 (-1) (by omega))
      ((_root_.HomotopyCategory.homologyFunctorFactors (FGModuleCat.{0} ℚ) (.up ℤ) (-1)).app L)
  have heV : H.obj ((HomotopyCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) (-1)).obj V).obj ≅
      V :=
    H.mapIso ((HomotopyCategory.Bounded.singleFunctorCompιIso (FGModuleCat.{0} ℚ) (-1)).app V ≪≫
        eqToIso (_root_.HomotopyCategory.quotient_obj_singleFunctors_obj
          (FGModuleCat.{0} ℚ) (-1) V).symm) ≪≫
      (_root_.HomotopyCategory.homologyFunctorFactors (FGModuleCat.{0} ℚ) (.up ℤ) (-1)).app _ ≪≫
      HomologicalComplex.singleObjHomologySelfIso (.up ℤ) (-1) V
  have hZV : IsZero V := hZL.of_iso (heV.symm ≪≫ H.mapIso e)
  let _ : Subsingleton (V : Type) := ModuleCat.subsingleton_of_isZero
    ((forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).map_isZero hZV)
  have h0 : Module.finrank ℚ V = 0 := Module.finrank_zero_of_subsingleton
  have h1 : Module.finrank ℚ V = 1 := Module.finrank_self ℚ
  omega
end Triangulated

namespace SubcategoryK0
/-- Equivalence identifying `SubcategoryK0` of nonnegative bounded complexes over
`FGModuleCat.{0} ℚ` with `ℤ`. -/
noncomputable def nonnegComplexRatEquivInt :
    SubcategoryK0.{0} (Triangulated.nonnegComplexProp (FGModuleCat.{0} ℚ)) ≃+ ℤ :=
  ((equivTriangulatedK0OfShiftNeg.{0}
      (Triangulated.forall_exists_nonnegComplexProp_shift_neg
        (A := FGModuleCat.{0} ℚ))).trans
    (SplitK0.boundedHomotopyEquiv.{0} (FGModuleCat.{0} ℚ)).symm).trans
    (SplitK0.finrankEquiv.{0, 0} ℚ)

@[simp] lemma nonnegComplexRatEquivInt_apply
    (x : SubcategoryK0.{0} (Triangulated.nonnegComplexProp (FGModuleCat.{0} ℚ))) :
    nonnegComplexRatEquivInt x = SplitK0.finrank ℚ
      ((SplitK0.boundedHomotopyEquiv.{0} (FGModuleCat.{0} ℚ)).symm (toTriangulatedK0.{0} _ x)) := by
  simp only [nonnegComplexRatEquivInt, AddEquiv.trans_apply, SplitK0.finrankEquiv_apply]; rfl

/-- `SubcategoryK0` of nonnegative bounded complexes over `FGModuleCat.{0} ℚ` is nontrivial. -/
instance instNontrivialSubcategoryK0NonnegComplexRat :
    Nontrivial
      (SubcategoryK0.{0} (Triangulated.nonnegComplexProp (FGModuleCat.{0} ℚ))) :=
  nonnegComplexRatEquivInt.toEquiv.nontrivial

/-- The class of `ℚ[0]` in `SubcategoryK0` of nonnegative bounded complexes maps to `1` and is
nonzero. -/
theorem nonnegComplexRat_single_zero_ne_zero :
    let Q0 : (Triangulated.nonnegComplexProp (FGModuleCat.{0} ℚ)).FullSubcategory :=
      ⟨(HomotopyCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) 0).obj (FGModuleCat.of ℚ ℚ),
        Triangulated.nonnegComplexProp_singleFunctor_zero _ _⟩
    nonnegComplexRatEquivInt (of.{0} Q0) = 1 ∧ (of.{0} Q0 :
      SubcategoryK0.{0} (Triangulated.nonnegComplexProp (FGModuleCat.{0} ℚ))) ≠ 0 := by
  intro Q0
  have h1 : nonnegComplexRatEquivInt (of.{0} Q0) = 1 := by simp [Q0, Module.finrank_self]
  refine ⟨h1, fun h0 => ?_⟩; rw [h0, map_zero] at h1; exact zero_ne_one h1

/-- Explicit sign check for `equivTriangulatedK0OfShiftNeg_symm_of` on `ℚ[-1]` (outside
`nonnegComplexProp`), landing at `-1 ∈ ℤ` after one negative shift. -/
theorem nonnegComplexRatEquivInt_symm_single_neg_one :
    let Qneg1 := (HomotopyCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) (-1)).obj
      (FGModuleCat.of ℚ ℚ)
    have h1 : Triangulated.nonnegComplexProp (FGModuleCat.{0} ℚ)
        (Qneg1⟦(-1 : ℤ)⟧) := by
      refine ⟨((HomologicalComplex.single (FGModuleCat.{0} ℚ) (.up ℤ) (-1)).obj
        (FGModuleCat.of ℚ ℚ))⟦(-1 : ℤ)⟧, ?_, ⟨?_⟩⟩
      · exact CochainComplex.isStrictlyGE_shift _ (-1) (-1) 0 (by omega)
      · exact ((HomotopyCategory.Bounded.ι (FGModuleCat.{0} ℚ)).commShiftIso (-1 : ℤ)).app _ ≪≫
          (shiftFunctor _ (-1 : ℤ)).mapIso
            ((HomotopyCategory.Bounded.singleFunctorCompιIso (FGModuleCat.{0} ℚ) (-1)).app _ ≪≫
              eqToIso (_root_.HomotopyCategory.quotient_obj_singleFunctors_obj
                (FGModuleCat.{0} ℚ) (-1) _).symm) ≪≫
          eqToIso (_root_.HomotopyCategory.shift_quotient_obj _ (-1 : ℤ))
    (equivTriangulatedK0OfShiftNeg.{0}
        (Triangulated.forall_exists_nonnegComplexProp_shift_neg
          (A := FGModuleCat.{0} ℚ))).symm (TriangulatedK0.of.{0} Qneg1) =
        -of.{0} ⟨Qneg1⟦(-1 : ℤ)⟧, h1⟩ ∧
      nonnegComplexRatEquivInt (-of.{0} ⟨Qneg1⟦(-1 : ℤ)⟧, h1⟩) = -1 := by
  intro Qneg1 h1
  have hsymm := equivTriangulatedK0OfShiftNeg_symm_of.{0}
    (Triangulated.forall_exists_nonnegComplexProp_shift_neg
      (A := FGModuleCat.{0} ℚ)) Qneg1 (n := 1) h1
  rw [pow_one, neg_one_zsmul] at hsymm; push_cast at hsymm
  refine ⟨hsymm, ?_⟩
  have hval : nonnegComplexRatEquivInt (-of.{0} ⟨Qneg1⟦(-1 : ℤ)⟧, h1⟩) =
      (SplitK0.finrankEquiv.{0, 0} ℚ)
        ((SplitK0.boundedHomotopyEquiv.{0} (FGModuleCat.{0} ℚ)).symm
          (TriangulatedK0.of.{0} Qneg1)) := by
    rw [← hsymm]
    simp only [nonnegComplexRatEquivInt, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  rw [hval, SplitK0.boundedHomotopyEquiv_symm_of_singleFunctor_obj, map_zsmul,
    SplitK0.finrankEquiv_apply, SplitK0.finrank_of, Module.finrank_self]
  simp
end SubcategoryK0

namespace RelativeSubcategoryK0
/-- `RelativeSubcategoryK0` of nonnegative bounded complexes over `FGModuleCat.{0} ℚ` is
nontrivial for any third-vertex condition `Q`. -/
theorem instNontrivialNonnegComplexRat
    (Q : ObjectProperty (HomotopyCategory.Bounded (FGModuleCat.{0} ℚ))) :
    Nontrivial
      (RelativeSubcategoryK0.{0}
        (Triangulated.nonnegComplexProp (FGModuleCat.{0} ℚ)) Q) :=
  (toSubcategoryK0_surjective.{0}
    (Triangulated.nonnegComplexProp (FGModuleCat.{0} ℚ)) Q).nontrivial
end RelativeSubcategoryK0

end Witness
end PaperLib.CategoryTheory
