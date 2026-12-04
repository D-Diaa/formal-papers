module

public import PaperLib.GroupTheory.Semigroup.Monogenic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Internal Semigroup Objects, Hom-Semigroups, and Abstract Semigroup Foundations

This module develops the categorical and algebraic foundations for semigroup objects in monoidal
and Cartesian monoidal categories, slice base change of semigroup objects along pullbacks, and
positive-exponent powers, minimal idempotents, subgroup subsets, two-sided ideals, and Green's
$\mathcal{H}$-classes in abstract semigroups.

## Main definitions

- `PaperLib.Semigroup.IsMinimalIdempotent`: idempotent elements absorbing all idempotents on both
  sides.
- `PaperLib.Semigroup.IsTwoSidedIdealSet`: two-sided multiplicative ideal subsets of a magma.
- `PaperLib.Semigroup.greenHClass`: Green's $\mathcal{H}$-class $H_x$ of an element $x$ in a
  semigroup.
- `PaperLib.CategoryTheory.SemigroupObj`, `PaperLib.CategoryTheory.IsCommSemigroupObj`,
  `PaperLib.CategoryTheory.IsSemigroupHom`: internal semigroup objects, braided commutative
  semigroup objects, and morphisms of internal semigroup objects in monoidal categories.
- `PaperLib.CategoryTheory.SemigroupObj.ofIso`, `PaperLib.CategoryTheory.SemigroupObj.ofMono`,
  `PaperLib.CategoryTheory.SemigroupObj.toMonObj`, `PaperLib.CategoryTheory.MonObj.toGrpObj`,
  `PaperLib.CategoryTheory.SemigroupObj.rightZero`,
  `PaperLib.CategoryTheory.SemigroupObj.constOfOne`,
  `PaperLib.CategoryTheory.SemigroupObj.mapLaxMonoidal`: isomorphism transport, subobject
  restriction, monoid and group promotion, right-zero and constant structures, and lax monoidal
  pushforward of internal semigroup objects.
- `PaperLib.CategoryTheory.Hom.semigroup`, `PaperLib.CategoryTheory.Hom.commSemigroup`:
  convolution semigroup structures on $\mathrm{Hom}_{\mathcal{C}}(T, X)$ in a Cartesian monoidal
  category, scoped under `PaperLib.CategoryTheory.SemigroupObj`.
- `PaperLib.CategoryTheory.Over.semigroupObjMkPullbackSnd`: pullback base change of internal
  semigroup objects in slice categories `Over X`, scoped under
  `PaperLib.CategoryTheory.SemigroupObj`.

## Main results

- `PaperLib.Semigroup.ppow_one_add`, `PaperLib.Semigroup.commute_ppow`,
  `PaperLib.Semigroup.map_ppow_of_mulHomClass`: supplemental positive-exponent laws for
  `Semigroup.ppow`.
- `PaperLib.Semigroup.IsMinimalIdempotent.unique`: uniqueness of minimal idempotents.
- `PaperLib.Semigroup.IsSubgroupSet.subset_greenHClass`: every subgroup subset containing $x$ is
  contained in Green's $\mathcal{H}$-class $H_x$.
- `PaperLib.CategoryTheory.SemigroupObj.isCommSemigroupObj_iff_forall_mul_comm`: Yoneda
  characterization of commutativity of internal semigroup objects in braided Cartesian monoidal
  categories.
- `PaperLib.CategoryTheory.SemigroupObj.one_unique`: Eckmann--Hilton uniqueness of neutral
  morphisms on a semigroup object in a Cartesian monoidal category.
- `PaperLib.CategoryTheory.Over.isCommSemigroupObjMkPullbackSnd`,
  `PaperLib.CategoryTheory.Over.semigroupObjMkPullbackSnd_mul_left_fst`: commutativity
  preservation and first-projection compatibility for slice pullback base change.

## References

- Saunders Mac Lane, *Categories for the Working Mathematician*, Springer, 1971,
  DOI `10.1007/978-1-4612-9839-7`, ISBN `0-387-90035-7`.
- John M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press, 1995,
  DOI `10.1093/oso/9780198511946.001.0001`, ISBN `0-19-851194-9`.
-/

public section

/-! ### Abstract Semigroup Foundations: Positive Powers, Minimal Idempotents, and Green's H-Class -/

namespace PaperLib.Semigroup

open _root_.Semigroup (ppow ppow_add ppow_one ppow_comm map_ppow IsSubgroupSet isSubgroupSet_iff)

section PNatPow

variable {G : Type*} [_root_.Semigroup G]

/-- Left-multiplication successor identity `x^(1 + n) = x * x^n` for `Semigroup.ppow`. -/
theorem ppow_one_add (x : G) (n : ℕ+) : ppow x (1 + n) = x * ppow x n := by
  rw [ppow_add, ppow_one]

/-- Any two positive natural powers of the same element `x` in a semigroup commute. -/
theorem commute_ppow (x : G) (m n : ℕ+) : Commute (ppow x m) (ppow x n) :=
  ppow_comm x m n

/-- Every multiplicative homomorphism in a `MulHomClass` preserves `Semigroup.ppow`. -/
theorem map_ppow_of_mulHomClass {H F : Type*} [_root_.Semigroup H] [FunLike F G H]
    [MulHomClass F G H] (f : F) (x : G) (n : ℕ+) : f (ppow x n) = ppow (f x) n :=
  map_ppow ⟨f, map_mul f⟩ x n

end PNatPow

section MinimalIdempotentAndGreenH

/-- An element `e` of a magma `G` is a *minimal idempotent* if `e` is idempotent (`e * e = e`) and
absorbs every idempotent `d : G` on both sides (`e * d = e` and `d * e = e`). -/
@[expose]
def IsMinimalIdempotent {G : Type*} [Mul G] (e : G) : Prop :=
  IsIdempotentElem e ∧ ∀ d : G, IsIdempotentElem d → e * d = e ∧ d * e = e

/-- Characterization of `IsMinimalIdempotent` by idempotence and two-sided absorption of
idempotents. -/
@[grind =]
lemma isMinimalIdempotent_iff {G : Type*} [Mul G] {e : G} :
    IsMinimalIdempotent e ↔
      IsIdempotentElem e ∧ ∀ d : G, IsIdempotentElem d → e * d = e ∧ d * e = e := Iff.rfl

/-- Every minimal idempotent is an idempotent element. -/
theorem IsMinimalIdempotent.isIdempotentElem {G : Type*} [Mul G] {e : G}
    (h : IsMinimalIdempotent e) : IsIdempotentElem e := h.1

/-- Minimal idempotents in a magma are unique whenever they exist. -/
theorem IsMinimalIdempotent.unique {G : Type*} [Mul G] {e₁ e₂ : G}
    (h₁ : IsMinimalIdempotent e₁) (h₂ : IsMinimalIdempotent e₂) : e₁ = e₂ :=
  (h₁.2 e₂ h₂.1).1.symm.trans (h₂.2 e₁ h₁.1).2

/-- A subset `I : Set G` of a magma `G` is a *two-sided ideal set* if `s * a ∈ I` and `a * s ∈ I`
for every `a ∈ I` and `s : G`. -/
@[expose]
def IsTwoSidedIdealSet {G : Type*} [Mul G] (I : Set G) : Prop :=
  (∀ s a : G, a ∈ I → s * a ∈ I) ∧ (∀ a : G, a ∈ I → ∀ s : G, a * s ∈ I)

/-- Characterization of `PaperLib.Semigroup.IsTwoSidedIdealSet` by left and right multiplicative
absorption. -/
@[grind =]
lemma isTwoSidedIdealSet_iff {G : Type*} [Mul G] {I : Set G} :
    IsTwoSidedIdealSet I ↔
      (∀ s a : G, a ∈ I → s * a ∈ I) ∧ (∀ a : G, a ∈ I → ∀ s : G, a * s ∈ I) := Iff.rfl

/-- Green's $\mathcal{H}$-class $H_x$ of an element `x` in a semigroup `G`, consisting of all
`y : G` that generate the same principal right ideal and the same principal left ideal in the
unitization `WithOne G`. -/
@[expose]
def greenHClass {G : Type*} [_root_.Semigroup G] (x : G) : Set G :=
  {y : G |
    ((∃ u : WithOne G, (y : WithOne G) = x * u) ∧ (∃ v : WithOne G, (x : WithOne G) = y * v)) ∧
    ((∃ u : WithOne G, (y : WithOne G) = u * x) ∧ (∃ v : WithOne G, (x : WithOne G) = v * y))}

/-- Membership characterization for Green's $\mathcal{H}$-class
`PaperLib.Semigroup.greenHClass`. -/
@[grind =]
lemma mem_greenHClass_iff {G : Type*} [_root_.Semigroup G] {x y : G} :
    y ∈ greenHClass x ↔
      ((∃ u : WithOne G, (y : WithOne G) = x * u) ∧ (∃ v : WithOne G, (x : WithOne G) = y * v)) ∧
      ((∃ u : WithOne G, (y : WithOne G) = u * x) ∧ (∃ v : WithOne G, (x : WithOne G) = v * y)) :=
  Iff.rfl

/-- Every element `x` of a semigroup belongs to its own Green $\mathcal{H}$-class. -/
theorem self_mem_greenHClass {G : Type*} [_root_.Semigroup G] (x : G) : x ∈ greenHClass x :=
  ⟨⟨⟨1, (mul_one _).symm⟩, ⟨1, (mul_one _).symm⟩⟩,
    ⟨⟨1, (one_mul _).symm⟩, ⟨1, (one_mul _).symm⟩⟩⟩

/-- Every subgroup subset `H` of a semigroup `G` containing `x` is contained in `greenHClass x`. -/
theorem IsSubgroupSet.subset_greenHClass {G : Type*} [_root_.Semigroup G] {H : Set G}
    (hH : IsSubgroupSet H) {x : G} (hx : x ∈ H) : H ⊆ greenHClass x := by
  obtain ⟨e, -, -, hid, -, hinv⟩ := isSubgroupSet_iff.mp hH
  intro y hy
  obtain ⟨xi, -, hxxi, hxix⟩ := hinv x hx
  obtain ⟨yi, -, hyyi, hyiy⟩ := hinv y hy
  refine ⟨⟨⟨↑(xi * y), ?_⟩, ⟨↑(yi * x), ?_⟩⟩, ⟨⟨↑(y * xi), ?_⟩, ⟨↑(x * yi), ?_⟩⟩⟩
  · rw [← WithOne.coe_mul, ← mul_assoc, hxxi, (hid y hy).1]
  · rw [← WithOne.coe_mul, ← mul_assoc, hyyi, (hid x hx).1]
  · rw [← WithOne.coe_mul, mul_assoc, hxix, (hid y hy).2]
  · rw [← WithOne.coe_mul, mul_assoc, hyiy, (hid x hx).2]

/-- Positive `[Nontrivial]` witness for `IsMinimalIdempotent`: in `(ℤ, *)`, `0` is minimal
idempotent. -/
theorem isMinimalIdempotent_zero_int : IsMinimalIdempotent (0 : ℤ) :=
  ⟨zero_mul 0, fun d _ ↦ ⟨zero_mul d, mul_zero d⟩⟩

/-- Negative `[Nontrivial]` witness for `IsMinimalIdempotent`: in `(ℤ, *)`, `1` is not minimal
idempotent. -/
theorem not_isMinimalIdempotent_one_int : ¬ IsMinimalIdempotent (1 : ℤ) := by
  intro h
  have h0 := (h.2 0 (zero_mul 0)).1
  rw [mul_zero] at h0
  exact zero_ne_one h0

/-- Negative `[Nontrivial]` witness for `greenHClass`: in `(ℤ, *)`, `0` does not lie in Green's
$\mathcal{H}$-class of `1`. -/
theorem not_zero_mem_greenHClass_one_int : (0 : ℤ) ∉ greenHClass (1 : ℤ) := by
  rintro ⟨⟨-, v, hv⟩, -⟩
  cases v with
  | one =>
    rw [mul_one, WithOne.coe_inj] at hv
    exact one_ne_zero hv
  | coe z =>
    rw [← WithOne.coe_mul, zero_mul, WithOne.coe_inj] at hv
    exact one_ne_zero hv

/-- Positive `[Nontrivial]` witness for `Semigroup.IsSubgroupSet`: `{(1 : ℤ), -1}` is a
multiplicative subgroup subset of `ℤ`. -/
theorem isSubgroupSet_units_int : IsSubgroupSet ({(1 : ℤ), -1} : Set ℤ) := by
  rw [isSubgroupSet_iff]
  refine ⟨1, Or.inl rfl, one_mul 1, fun g _ ↦ ⟨one_mul g, mul_one g⟩, ?_, ?_⟩
  · rintro a (rfl | rfl) b (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rintro a (rfl | rfl)
    · exact ⟨1, Or.inl rfl, rfl, rfl⟩
    · exact ⟨-1, Or.inr rfl, rfl, rfl⟩

/-- Negative `[Nontrivial]` witness for `Semigroup.IsSubgroupSet`: `Set.univ : Set ℤ` is not a
multiplicative subgroup subset of `ℤ`. -/
theorem not_isSubgroupSet_univ_int : ¬ IsSubgroupSet (Set.univ : Set ℤ) := by
  rw [isSubgroupSet_iff]
  rintro ⟨e, -, -, hid, -, hinv⟩
  have he1 : e = 1 := by
    have h := (hid 1 trivial).2
    rwa [one_mul] at h
  obtain ⟨b, -, hb, -⟩ := hinv 0 trivial
  rw [zero_mul, he1] at hb
  exact zero_ne_one hb

/-- Positive `[Nontrivial]` witness for `IsTwoSidedIdealSet`: `{(0 : ℤ)}` is a two-sided
multiplicative ideal subset of `ℤ`. -/
theorem isTwoSidedIdealSet_singleton_zero_int : IsTwoSidedIdealSet ({(0 : ℤ)} : Set ℤ) := by
  refine ⟨fun s a ha ↦ ?_, fun a ha s ↦ ?_⟩
  · rw [Set.mem_singleton_iff] at ha ⊢
    rw [ha, mul_zero]
  · rw [Set.mem_singleton_iff] at ha ⊢
    rw [ha, zero_mul]

/-- Negative `[Nontrivial]` witness for `IsTwoSidedIdealSet`: `{(1 : ℤ)}` is not a two-sided
multiplicative ideal subset of `ℤ`. -/
theorem not_isTwoSidedIdealSet_singleton_one_int : ¬ IsTwoSidedIdealSet ({(1 : ℤ)} : Set ℤ) := by
  intro h
  have h0 := h.1 0 1 (Set.mem_singleton 1)
  rw [zero_mul, Set.mem_singleton_iff] at h0
  exact zero_ne_one h0

end MinimalIdempotentAndGreenH

end PaperLib.Semigroup

/-! ### Internal Semigroup Objects in Monoidal Categories -/

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory
open _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.Limits

section Monoidal

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- A semigroup object internal to a monoidal category `C`: an object `X` equipped with an
associative multiplication morphism `mul : X ⊗ X ⟶ X`. -/
class SemigroupObj (X : C) where
  /-- The multiplication morphism of an internal semigroup object. -/
  mul : X ⊗ X ⟶ X
  /-- Associativity of the internal multiplication morphism. -/
  mul_assoc (X) : (mul ▷ X) ≫ mul = (α_ X X X).hom ≫ (X ◁ mul) ≫ mul := by cat_disch

attribute [reassoc] SemigroupObj.mul_assoc

/-- Predicate stating that an internal semigroup object `X` in a braided monoidal category is
commutative (`(β_ X X).hom ≫ mul = mul`). -/
class IsCommSemigroupObj (X : C) [BraidedCategory C] [SemigroupObj X] : Prop where
  /-- Braided commutativity of the internal multiplication morphism. -/
  mul_comm (X) : (β_ X X).hom ≫ SemigroupObj.mul = SemigroupObj.mul := by cat_disch

attribute [reassoc (attr := simp)] IsCommSemigroupObj.mul_comm

/-- Braided commutativity of an internal commutative semigroup object using the inverse braiding
`(β_ X X).inv`. -/
@[reassoc (attr := simp)]
theorem IsCommSemigroupObj.mul_comm' (X : C) [BraidedCategory C] [SemigroupObj X]
    [IsCommSemigroupObj X] : (β_ X X).inv ≫ SemigroupObj.mul = SemigroupObj.mul := by
  simp [← cancel_epi (β_ X X).hom]

/-- Characterization of `IsCommSemigroupObj X` as `(β_ X X).hom ≫ SemigroupObj.mul = mul`. -/
@[grind =]
lemma isCommSemigroupObj_iff {X : C} [BraidedCategory C] [SemigroupObj X] :
    IsCommSemigroupObj X ↔ (β_ X X).hom ≫ SemigroupObj.mul = SemigroupObj.mul :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Predicate stating that a morphism `f : X ⟶ Y` between internal semigroup objects intertwines
their multiplication morphisms (`mul ≫ f = (f ⊗ₘ f) ≫ mul`). -/
class IsSemigroupHom {X Y : C} [SemigroupObj X] [SemigroupObj Y] (f : X ⟶ Y) : Prop where
  /-- Compatibility of `f` with the internal multiplication morphisms. -/
  mul_hom (f) : SemigroupObj.mul ≫ f = (f ⊗ₘ f) ≫ SemigroupObj.mul := by cat_disch

attribute [reassoc (attr := simp)] IsSemigroupHom.mul_hom

/-- Characterization of `IsSemigroupHom f` as `mul ≫ f = (f ⊗ₘ f) ≫ mul`. -/
@[grind =]
lemma isSemigroupHom_iff {X Y : C} [SemigroupObj X] [SemigroupObj Y] {f : X ⟶ Y} :
    IsSemigroupHom f ↔ SemigroupObj.mul ≫ f = (f ⊗ₘ f) ≫ SemigroupObj.mul :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- The identity morphism on a semigroup object is a morphism of semigroup objects. -/
instance instIsSemigroupHomId (X : C) [SemigroupObj X] : IsSemigroupHom (𝟙 X) where

/-- The composition of two morphisms of semigroup objects is a morphism of semigroup objects. -/
instance instIsSemigroupHomComp {X Y Z : C} [SemigroupObj X] [SemigroupObj Y] [SemigroupObj Z]
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsSemigroupHom f] [IsSemigroupHom g] : IsSemigroupHom (f ≫ g) where
  mul_hom := by
    rw [IsSemigroupHom.mul_hom_assoc, IsSemigroupHom.mul_hom, tensorHom_comp_tensorHom_assoc]

/-- The inverse of an isomorphism whose forward map is a semigroup morphism is also a semigroup
morphism. -/
instance instIsSemigroupHomInv {X Y : C} [SemigroupObj X] [SemigroupObj Y]
    (e : X ≅ Y) [IsSemigroupHom e.hom] : IsSemigroupHom e.inv where
  mul_hom := by
    rw [← cancel_mono e.hom, Category.assoc, e.inv_hom_id, Category.comp_id, Category.assoc,
      IsSemigroupHom.mul_hom e.hom, tensorHom_comp_tensorHom_assoc, e.inv_hom_id,
      id_tensorHom_id, Category.id_comp]

/-- If `j : B ⟶ D` is a monomorphism of semigroup objects and `h ≫ j = hj` is a semigroup morphism,
then `h : A ⟶ B` is a semigroup morphism. -/
theorem SemigroupObj.isSemigroupHom_of_comp_mono {A B D : C} [SemigroupObj A] [SemigroupObj B]
    [SemigroupObj D] (h : A ⟶ B) (j : B ⟶ D) [Mono j] [IsSemigroupHom j]
    {hj : A ⟶ D} [IsSemigroupHom hj] (hfac : h ≫ j = hj) : IsSemigroupHom h :=
  ⟨by rw [← cancel_mono j, Category.assoc, hfac, IsSemigroupHom.mul_hom hj, Category.assoc,
    IsSemigroupHom.mul_hom j, tensorHom_comp_tensorHom_assoc, hfac]⟩

/-- Every internal monoid object `MonObj X` is canonically an internal semigroup object by
forgetting the neutral morphism. -/
instance (priority := 100) SemigroupObj.instOfMonObj (X : C) [MonObj X] : SemigroupObj X where
  mul := _root_.CategoryTheory.MonObj.mul
  mul_assoc := _root_.CategoryTheory.MonObj.mul_assoc X

/-- On a `MonObj X`, `SemigroupObj.mul` is definitionally equal to `MonObj.mul`. -/
lemma SemigroupObj.mul_eq_monObj_mul (X : C) [MonObj X] :
    SemigroupObj.mul (X := X) = _root_.CategoryTheory.MonObj.mul (X := X) := rfl

/-- Every commutative monoid object in a braided monoidal category is a commutative semigroup
object. -/
instance (priority := 100) IsCommSemigroupObj.instOfIsCommMonObj (X : C) [BraidedCategory C]
    [MonObj X] [IsCommMonObj X] : IsCommSemigroupObj X where
  mul_comm := IsCommMonObj.mul_comm X

/-- Every morphism of monoid objects is a morphism of underlying semigroup objects. -/
instance (priority := 100) IsSemigroupHom.instOfIsMonHom {X Y : C} [MonObj X] [MonObj Y]
    (f : X ⟶ Y) [IsMonHom f] : IsSemigroupHom f where
  mul_hom := IsMonHom.mul_hom f

/-- Transport an internal semigroup object structure along an isomorphism `e : X ≅ Y`. -/
@[expose, instance_reducible]
def SemigroupObj.ofIso {X Y : C} [SemigroupObj X] (e : X ≅ Y) : SemigroupObj Y where
  mul := (e.inv ⊗ₘ e.inv) ≫ SemigroupObj.mul ≫ e.hom
  mul_assoc := by
    simpa [← id_tensorHom, ← tensorHom_id, -associator_conjugation, associator_naturality_assoc]
      using congr(((e.inv ⊗ₘ e.inv) ⊗ₘ e.inv) ≫ $(SemigroupObj.mul_assoc X) ≫ e.hom)

lemma SemigroupObj.ofIso_mul {X Y : C} [SemigroupObj X] (e : X ≅ Y) :
    (SemigroupObj.ofIso e).mul = (e.inv ⊗ₘ e.inv) ≫ SemigroupObj.mul ≫ e.hom := rfl

lemma SemigroupObj.ofIso_def {X Y : C} [SemigroupObj X] (e : X ≅ Y) :
    SemigroupObj.ofIso e =
      ⟨(e.inv ⊗ₘ e.inv) ≫ SemigroupObj.mul ≫ e.hom, (SemigroupObj.ofIso e).mul_assoc⟩ := rfl

/-- Given `e : X ≅ Y`, equipping `Y` with `SemigroupObj.ofIso e` makes `e.hom` a morphism of
semigroup objects. -/
theorem SemigroupObj.isSemigroupHom_ofIso {X Y : C} [SemigroupObj X] (e : X ≅ Y) :
    @IsSemigroupHom C _ _ X Y _ (SemigroupObj.ofIso e) e.hom := by
  let : SemigroupObj Y := SemigroupObj.ofIso e
  refine ⟨?_⟩
  change SemigroupObj.mul ≫ e.hom =
    (e.hom ⊗ₘ e.hom) ≫ ((e.inv ⊗ₘ e.inv) ≫ SemigroupObj.mul ≫ e.hom)
  rw [tensorHom_comp_tensorHom_assoc, e.hom_inv_id, id_tensorHom_id, Category.id_comp]

/-- Transporting a commutative semigroup object along `e : X ≅ Y` preserves commutativity. -/
theorem SemigroupObj.isCommSemigroupObj_ofIso {X Y : C} [BraidedCategory C] [SemigroupObj X]
    [IsCommSemigroupObj X] (e : X ≅ Y) :
    @IsCommSemigroupObj C _ _ Y _ (SemigroupObj.ofIso e) := by
  let : SemigroupObj Y := SemigroupObj.ofIso e
  refine ⟨?_⟩
  change (β_ Y Y).hom ≫ (e.inv ⊗ₘ e.inv) ≫ SemigroupObj.mul ≫ e.hom =
    (e.inv ⊗ₘ e.inv) ≫ SemigroupObj.mul ≫ e.hom
  rw [← BraidedCategory.braiding_naturality_assoc, IsCommSemigroupObj.mul_comm_assoc]

/-- Induced semigroup object structure on a subobject `j : X ⟶ Y` (`[Mono j]`) from a morphism
`mX : X ⊗ X ⟶ X` satisfying `mX ≫ j = (j ⊗ₘ j) ≫ SemigroupObj.mul`. -/
@[expose, instance_reducible]
def SemigroupObj.ofMono {X Y : C} [SemigroupObj Y] (j : X ⟶ Y) [Mono j] (mX : X ⊗ X ⟶ X)
    (hfac : mX ≫ j = (j ⊗ₘ j) ≫ SemigroupObj.mul) : SemigroupObj X where
  mul := mX
  mul_assoc := by
    rw [← cancel_mono j, Category.assoc, hfac]
    have h1 : mX ▷ X ≫ (j ⊗ₘ j) = ((j ⊗ₘ j) ⊗ₘ j) ≫ SemigroupObj.mul ▷ Y := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, hfac, Category.id_comp,
        ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    have h2 : X ◁ mX ≫ (j ⊗ₘ j) = (j ⊗ₘ (j ⊗ₘ j)) ≫ Y ◁ SemigroupObj.mul := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, hfac,
        ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
    rw [reassoc_of% h1, SemigroupObj.mul_assoc Y, Category.assoc, Category.assoc, hfac,
      reassoc_of% h2, associator_naturality_assoc]

lemma SemigroupObj.ofMono_mul {X Y : C} [SemigroupObj Y] (j : X ⟶ Y) [Mono j] (mX : X ⊗ X ⟶ X)
    (hfac : mX ≫ j = (j ⊗ₘ j) ≫ SemigroupObj.mul) :
    (SemigroupObj.ofMono j mX hfac).mul = mX := rfl

lemma SemigroupObj.ofMono_def {X Y : C} [SemigroupObj Y] (j : X ⟶ Y) [Mono j] (mX : X ⊗ X ⟶ X)
    (hfac : mX ≫ j = (j ⊗ₘ j) ≫ SemigroupObj.mul) :
    SemigroupObj.ofMono j mX hfac = ⟨mX, (SemigroupObj.ofMono j mX hfac).mul_assoc⟩ := rfl

/-- Under `SemigroupObj.ofMono j mX hfac`, the monomorphism `j : X ⟶ Y` is a morphism of semigroup
objects. -/
theorem SemigroupObj.isSemigroupHom_ofMono {X Y : C} [SemigroupObj Y] (j : X ⟶ Y) [Mono j]
    (mX : X ⊗ X ⟶ X) (hfac : mX ≫ j = (j ⊗ₘ j) ≫ SemigroupObj.mul) :
    @IsSemigroupHom C _ _ X Y (SemigroupObj.ofMono j mX hfac) _ j :=
  let : SemigroupObj X := SemigroupObj.ofMono j mX hfac
  ⟨hfac⟩

/-- Commutativity of an ambient semigroup object `Y` descends along `SemigroupObj.ofMono`. -/
theorem SemigroupObj.isCommSemigroupObj_ofMono {X Y : C} [BraidedCategory C] [SemigroupObj Y]
    [IsCommSemigroupObj Y] (j : X ⟶ Y) [Mono j] (mX : X ⊗ X ⟶ X)
    (hfac : mX ≫ j = (j ⊗ₘ j) ≫ SemigroupObj.mul) :
    @IsCommSemigroupObj C _ _ X _ (SemigroupObj.ofMono j mX hfac) := by
  let : SemigroupObj X := SemigroupObj.ofMono j mX hfac
  refine ⟨?_⟩
  change (β_ X X).hom ≫ mX = mX
  rw [← cancel_mono j, Category.assoc, hfac, ← BraidedCategory.braiding_naturality_assoc,
    IsCommSemigroupObj.mul_comm]

/-- Promote a semigroup object `X` equipped with a two-sided unit morphism `one : 𝟙_ C ⟶ X` to an
internal monoid object `MonObj X`. -/
@[expose, instance_reducible]
def SemigroupObj.toMonObj (X : C) [SemigroupObj X] (one : 𝟙_ C ⟶ X)
    (one_mul : one ▷ X ≫ SemigroupObj.mul = (λ_ X).hom)
    (mul_one : X ◁ one ≫ SemigroupObj.mul = (ρ_ X).hom) : MonObj X where
  one := one
  mul := SemigroupObj.mul
  one_mul := one_mul
  mul_one := mul_one
  mul_assoc := SemigroupObj.mul_assoc X

lemma SemigroupObj.toMonObj_one (X : C) [SemigroupObj X] (one : 𝟙_ C ⟶ X)
    (one_mul : one ▷ X ≫ SemigroupObj.mul = (λ_ X).hom)
    (mul_one : X ◁ one ≫ SemigroupObj.mul = (ρ_ X).hom) :
    (SemigroupObj.toMonObj X one one_mul mul_one).one = one := rfl

lemma SemigroupObj.toMonObj_mul (X : C) [SemigroupObj X] (one : 𝟙_ C ⟶ X)
    (one_mul : one ▷ X ≫ SemigroupObj.mul = (λ_ X).hom)
    (mul_one : X ◁ one ≫ SemigroupObj.mul = (ρ_ X).hom) :
    (SemigroupObj.toMonObj X one one_mul mul_one).mul = SemigroupObj.mul := rfl

lemma SemigroupObj.toMonObj_def (X : C) [SemigroupObj X] (one : 𝟙_ C ⟶ X)
    (one_mul : one ▷ X ≫ SemigroupObj.mul = (λ_ X).hom)
    (mul_one : X ◁ one ≫ SemigroupObj.mul = (ρ_ X).hom) :
    SemigroupObj.toMonObj X one one_mul mul_one =
      ⟨one, SemigroupObj.mul, one_mul, mul_one, SemigroupObj.mul_assoc X⟩ := rfl

/-- Promoting a commutative semigroup object via `SemigroupObj.toMonObj` yields a commutative
monoid object. -/
theorem SemigroupObj.isCommMonObj_toMonObj {X : C} [BraidedCategory C] [SemigroupObj X]
    [IsCommSemigroupObj X] (one : 𝟙_ C ⟶ X)
    (one_mul : one ▷ X ≫ SemigroupObj.mul = (λ_ X).hom)
    (mul_one : X ◁ one ≫ SemigroupObj.mul = (ρ_ X).hom) :
    @IsCommMonObj C _ _ _ X (SemigroupObj.toMonObj X one one_mul mul_one) :=
  let : MonObj X := SemigroupObj.toMonObj X one one_mul mul_one
  ⟨IsCommSemigroupObj.mul_comm X⟩

end Monoidal

section LaxMonoidal

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]

/-- Push an internal semigroup object `X` forward along a lax monoidal functor `F : C ⥤ D`. -/
@[expose, instance_reducible]
def SemigroupObj.mapLaxMonoidal (F : C ⥤ D) [F.LaxMonoidal] (X : C) [SemigroupObj X] :
    SemigroupObj (F.obj X) where
  mul := Functor.LaxMonoidal.μ F X X ≫ F.map SemigroupObj.mul
  mul_assoc := by
    simp_rw [comp_whiskerRight, Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
      MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Functor.LaxMonoidal.μ_natural_right_assoc]
    slice_lhs 3 4 => rw [← F.map_comp, SemigroupObj.mul_assoc]
    simp

lemma SemigroupObj.mapLaxMonoidal_mul (F : C ⥤ D) [F.LaxMonoidal] (X : C) [SemigroupObj X] :
    (SemigroupObj.mapLaxMonoidal F X).mul =
      Functor.LaxMonoidal.μ F X X ≫ F.map SemigroupObj.mul := rfl

lemma SemigroupObj.mapLaxMonoidal_def (F : C ⥤ D) [F.LaxMonoidal] (X : C) [SemigroupObj X] :
    SemigroupObj.mapLaxMonoidal F X =
      ⟨Functor.LaxMonoidal.μ F X X ≫ F.map SemigroupObj.mul,
        (SemigroupObj.mapLaxMonoidal F X).mul_assoc⟩ := rfl

/-- A lax monoidal functor maps morphisms of semigroup objects to morphisms of semigroup
objects. -/
theorem SemigroupObj.isSemigroupHom_map (F : C ⥤ D) [F.LaxMonoidal] {X Y : C}
    [SemigroupObj X] [SemigroupObj Y] (f : X ⟶ Y) [IsSemigroupHom f] :
    @IsSemigroupHom D _ _ (F.obj X) (F.obj Y)
      (SemigroupObj.mapLaxMonoidal F X) (SemigroupObj.mapLaxMonoidal F Y) (F.map f) := by
  let : SemigroupObj (F.obj X) := SemigroupObj.mapLaxMonoidal F X
  let : SemigroupObj (F.obj Y) := SemigroupObj.mapLaxMonoidal F Y
  refine ⟨?_⟩
  change (Functor.LaxMonoidal.μ F X X ≫ F.map SemigroupObj.mul) ≫ F.map f =
    (F.map f ⊗ₘ F.map f) ≫ (Functor.LaxMonoidal.μ F Y Y ≫ F.map SemigroupObj.mul)
  rw [Category.assoc, ← F.map_comp, IsSemigroupHom.mul_hom, F.map_comp,
    Functor.LaxMonoidal.μ_natural_assoc]

/-- A lax braided monoidal functor maps commutative semigroup objects to commutative semigroup
objects. -/
theorem SemigroupObj.isCommSemigroupObj_map (F : C ⥤ D) [BraidedCategory C] [BraidedCategory D]
    [F.LaxBraided] (X : C) [SemigroupObj X] [IsCommSemigroupObj X] :
    @IsCommSemigroupObj D _ _ (F.obj X) _ (SemigroupObj.mapLaxMonoidal F X) := by
  let : SemigroupObj (F.obj X) := SemigroupObj.mapLaxMonoidal F X
  refine ⟨?_⟩
  change (β_ (F.obj X) (F.obj X)).hom ≫ Functor.LaxMonoidal.μ F X X ≫ F.map SemigroupObj.mul =
    Functor.LaxMonoidal.μ F X X ≫ F.map SemigroupObj.mul
  rw [← Functor.LaxBraided.braided_assoc, ← F.map_comp, IsCommSemigroupObj.mul_comm]

end LaxMonoidal

/-! ### Cartesian Monoidal Constructions, Hom-Semigroups, and Neutral Uniqueness -/

section Cartesian

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]

/-- Promote a monoid object `X` in a Cartesian monoidal category equipped with a two-sided
inversion morphism `inv : X ⟶ X` to an internal group object `GrpObj X`. -/
@[expose, instance_reducible]
def MonObj.toGrpObj (X : C) [MonObj X] (inv : X ⟶ X)
    (left_inv : lift inv (𝟙 X) ≫ _root_.CategoryTheory.MonObj.mul =
      toUnit X ≫ _root_.CategoryTheory.MonObj.one)
    (right_inv : lift (𝟙 X) inv ≫ _root_.CategoryTheory.MonObj.mul =
      toUnit X ≫ _root_.CategoryTheory.MonObj.one) : GrpObj X where
  inv := inv
  left_inv := left_inv
  right_inv := right_inv

lemma MonObj.toGrpObj_inv (X : C) [MonObj X] (inv : X ⟶ X)
    (left_inv : lift inv (𝟙 X) ≫ _root_.CategoryTheory.MonObj.mul =
      toUnit X ≫ _root_.CategoryTheory.MonObj.one)
    (right_inv : lift (𝟙 X) inv ≫ _root_.CategoryTheory.MonObj.mul =
      toUnit X ≫ _root_.CategoryTheory.MonObj.one) :
    (MonObj.toGrpObj X inv left_inv right_inv).inv = inv := rfl

lemma MonObj.toGrpObj_toMonObj (X : C) [MonObj X] (inv : X ⟶ X)
    (left_inv : lift inv (𝟙 X) ≫ _root_.CategoryTheory.MonObj.mul =
      toUnit X ≫ _root_.CategoryTheory.MonObj.one)
    (right_inv : lift (𝟙 X) inv ≫ _root_.CategoryTheory.MonObj.mul =
      toUnit X ≫ _root_.CategoryTheory.MonObj.one) :
    (MonObj.toGrpObj X inv left_inv right_inv).toMonObj = ‹MonObj X› := rfl

lemma MonObj.toGrpObj_def (X : C) [MonObj X] (inv : X ⟶ X)
    (left_inv : lift inv (𝟙 X) ≫ _root_.CategoryTheory.MonObj.mul =
      toUnit X ≫ _root_.CategoryTheory.MonObj.one)
    (right_inv : lift (𝟙 X) inv ≫ _root_.CategoryTheory.MonObj.mul =
      toUnit X ≫ _root_.CategoryTheory.MonObj.one) :
    MonObj.toGrpObj X inv left_inv right_inv = ⟨inv, left_inv, right_inv⟩ := rfl

/-- The right-zero internal semigroup structure on any object `X` of a Cartesian monoidal category,
with multiplication given by the second projection `snd X X : X ⊗ X ⟶ X`. -/
@[expose, instance_reducible]
def SemigroupObj.rightZero (X : C) : SemigroupObj X where
  mul := snd X X
  mul_assoc := by simp

lemma SemigroupObj.rightZero_mul (X : C) : (SemigroupObj.rightZero X).mul = snd X X := rfl

lemma SemigroupObj.rightZero_def (X : C) :
    SemigroupObj.rightZero X = ⟨snd X X, (SemigroupObj.rightZero X).mul_assoc⟩ := rfl

/-- Constant internal semigroup structure on `X` in a Cartesian monoidal category determined by a
global point `e : 𝟙_ C ⟶ X`, with multiplication `toUnit (X ⊗ X) ≫ e`. -/
@[expose, instance_reducible]
def SemigroupObj.constOfOne {X : C} (e : 𝟙_ C ⟶ X) : SemigroupObj X where
  mul := toUnit (X ⊗ X) ≫ e
  mul_assoc := by
    have hu : ((toUnit (X ⊗ X) ≫ e) ▷ X) ≫ toUnit (X ⊗ X) =
        (α_ X X X).hom ≫ (X ◁ (toUnit (X ⊗ X) ≫ e)) ≫ toUnit (X ⊗ X) :=
      toUnit_unique _ _
    rw [← Category.assoc, hu, Category.assoc, Category.assoc]

lemma SemigroupObj.constOfOne_mul {X : C} (e : 𝟙_ C ⟶ X) :
    (SemigroupObj.constOfOne e).mul = toUnit (X ⊗ X) ≫ e := rfl

lemma SemigroupObj.constOfOne_def {X : C} (e : 𝟙_ C ⟶ X) :
    SemigroupObj.constOfOne e = ⟨toUnit (X ⊗ X) ≫ e, (SemigroupObj.constOfOne e).mul_assoc⟩ := rfl

/-- Every constant semigroup object `SemigroupObj.constOfOne e` in a braided Cartesian monoidal
category is commutative. -/
theorem SemigroupObj.isCommSemigroupObj_constOfOne [BraidedCategory C] {X : C} (e : 𝟙_ C ⟶ X) :
    @IsCommSemigroupObj C _ _ X _ (SemigroupObj.constOfOne e) := by
  let : SemigroupObj X := SemigroupObj.constOfOne e
  refine ⟨?_⟩
  change (β_ X X).hom ≫ (toUnit (X ⊗ X) ≫ e) = toUnit (X ⊗ X) ≫ e
  rw [← Category.assoc, toUnit_unique ((β_ X X).hom ≫ toUnit (X ⊗ X)) (toUnit (X ⊗ X))]

/-- Convolution semigroup structure on `T ⟶ X` when `X` is a semigroup object in a Cartesian
monoidal category, defined by `f₁ * f₂ = lift f₁ f₂ ≫ SemigroupObj.mul`. -/
abbrev Hom.semigroup {T X : C} [SemigroupObj X] : _root_.Semigroup (T ⟶ X) where
  mul f₁ f₂ := lift f₁ f₂ ≫ SemigroupObj.mul
  mul_assoc f₁ f₂ f₃ := by
    change lift (lift f₁ f₂ ≫ SemigroupObj.mul) f₃ ≫ SemigroupObj.mul =
      lift f₁ (lift f₂ f₃ ≫ SemigroupObj.mul) ≫ SemigroupObj.mul
    have h := lift (lift f₁ f₂) f₃ ≫= SemigroupObj.mul_assoc X
    rwa [lift_whiskerRight_assoc, lift_lift_associator_hom_assoc, lift_whiskerLeft_assoc] at h

scoped[PaperLib.CategoryTheory.SemigroupObj] attribute [instance] Hom.semigroup

open scoped PaperLib.CategoryTheory.SemigroupObj

/-- Definitional unfolding of the convolution product in `Hom.semigroup`. -/
lemma Hom.semigroup_mul_def {T X : C} [SemigroupObj X] (f₁ f₂ : T ⟶ X) :
    f₁ * f₂ = lift f₁ f₂ ≫ SemigroupObj.mul := rfl

/-- In a Cartesian monoidal category, `SemigroupObj.mul` equals the convolution product
`fst X X * snd X X` in `(X ⊗ X ⟶ X)`. -/
lemma SemigroupObj.mul_eq_fst_mul_snd (X : C) [SemigroupObj X] :
    SemigroupObj.mul (X := X) = fst X X * snd X X := by
  rw [Hom.semigroup_mul_def, lift_fst_snd, Category.id_comp]

/-- Precomposition along `g : T' ⟶ T` distributes over the convolution product in `T ⟶ X`. -/
@[reassoc]
lemma SemigroupObj.comp_mul {T' T X : C} [SemigroupObj X] (g : T' ⟶ T) (f₁ f₂ : T ⟶ X) :
    g ≫ (f₁ * f₂) = (g ≫ f₁) * (g ≫ f₂) := by
  rw [Hom.semigroup_mul_def, Hom.semigroup_mul_def, comp_lift_assoc]

/-- Postcomposition along a morphism of semigroup objects `h : X ⟶ Y` distributes over the
convolution product. -/
@[reassoc]
lemma SemigroupObj.mul_comp {T X Y : C} [SemigroupObj X] [SemigroupObj Y]
    (f₁ f₂ : T ⟶ X) (h : X ⟶ Y) [IsSemigroupHom h] :
    (f₁ * f₂) ≫ h = (f₁ ≫ h) * (f₂ ≫ h) := by
  rw [Hom.semigroup_mul_def, Hom.semigroup_mul_def, Category.assoc, IsSemigroupHom.mul_hom h,
    lift_map_assoc]

/-- Commutative convolution semigroup structure on `T ⟶ X` when `X` is a commutative semigroup
object in a braided Cartesian monoidal category. -/
abbrev Hom.commSemigroup {T X : C} [BraidedCategory C] [SemigroupObj X] [IsCommSemigroupObj X] :
    CommSemigroup (T ⟶ X) where
  mul_comm f₁ f₂ := by
    have hβ : lift f₁ f₂ ≫ (β_ X X).hom = lift f₂ f₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [Hom.semigroup_mul_def, Hom.semigroup_mul_def, ← hβ, Category.assoc,
      IsCommSemigroupObj.mul_comm X]

scoped[PaperLib.CategoryTheory.SemigroupObj] attribute [instance] Hom.commSemigroup

/-- A semigroup object `X` in a braided Cartesian monoidal category is commutative if and only if
the convolution semigroup `T ⟶ X` is commutative for every test object `T : C`. -/
theorem SemigroupObj.isCommSemigroupObj_iff_forall_mul_comm {X : C} [BraidedCategory C]
    [SemigroupObj X] :
    IsCommSemigroupObj X ↔ ∀ (T : C) (f₁ f₂ : T ⟶ X), f₁ * f₂ = f₂ * f₁ := by
  refine ⟨fun h T f₁ f₂ ↦ @mul_comm _ (@Hom.commSemigroup C _ _ T X _ _ h).toCommMagma f₁ f₂,
    fun h ↦ ⟨?_⟩⟩
  have hpr := h (X ⊗ X) (snd X X) (fst X X)
  rw [Hom.semigroup_mul_def, ← SemigroupObj.mul_eq_fst_mul_snd] at hpr
  have hβ : lift (snd X X) (fst X X) = (β_ X X).hom := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rwa [hβ] at hpr

/-- Left-unit law on a semigroup object in a Cartesian monoidal category expressed in the
convolution semigroup `X ⟶ X`. -/
lemma SemigroupObj.one_mul_iff_toUnit_comp_mul_id {X : C} [SemigroupObj X] (one : 𝟙_ C ⟶ X) :
    one ▷ X ≫ SemigroupObj.mul = (λ_ X).hom ↔ (toUnit X ≫ one) * 𝟙 X = 𝟙 X := by
  have hlift : lift (toUnit X ≫ one) (𝟙 X) = (λ_ X).inv ≫ (one ▷ X) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, whiskerRight_fst, leftUnitor_inv_fst_assoc]
    · rw [lift_snd, Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
  rw [Hom.semigroup_mul_def, hlift, Category.assoc, Iso.inv_comp_eq, Category.comp_id]

/-- Right-unit law on a semigroup object in a Cartesian monoidal category expressed in the
convolution semigroup `X ⟶ X`. -/
lemma SemigroupObj.mul_one_iff_id_mul_toUnit_comp {X : C} [SemigroupObj X] (one : 𝟙_ C ⟶ X) :
    X ◁ one ≫ SemigroupObj.mul = (ρ_ X).hom ↔ 𝟙 X * (toUnit X ≫ one) = 𝟙 X := by
  have hlift : lift (𝟙 X) (toUnit X ≫ one) = (ρ_ X).inv ≫ (X ◁ one) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, whiskerLeft_fst, rightUnitor_inv_fst]
    · rw [lift_snd, Category.assoc, whiskerLeft_snd, rightUnitor_inv_snd_assoc]
  rw [Hom.semigroup_mul_def, hlift, Category.assoc, Iso.inv_comp_eq, Category.comp_id]

/-- Eckmann–Hilton uniqueness of neutral morphisms on a semigroup object: any left-neutral morphism
`e₁ : 𝟙_ C ⟶ X` equals any right-neutral morphism `e₂ : 𝟙_ C ⟶ X`. -/
theorem SemigroupObj.one_unique {X : C} [SemigroupObj X] {e₁ e₂ : 𝟙_ C ⟶ X}
    (he₁ : e₁ ▷ X ≫ SemigroupObj.mul = (λ_ X).hom)
    (he₂ : X ◁ e₂ ≫ SemigroupObj.mul = (ρ_ X).hom) : e₁ = e₂ := by
  have hl := (SemigroupObj.one_mul_iff_toUnit_comp_mul_id e₁).mp he₁
  have hr := (SemigroupObj.mul_one_iff_id_mul_toUnit_comp e₂).mp he₂
  have heq₁ : e₂ ≫ ((toUnit X ≫ e₁) * 𝟙 X) = e₁ * e₂ := by
    rw [SemigroupObj.comp_mul, Category.comp_id, ← Category.assoc,
      toUnit_unique (e₂ ≫ toUnit X) (𝟙 (𝟙_ C)), Category.id_comp]
  have heq₂ : e₁ ≫ (𝟙 X * (toUnit X ≫ e₂)) = e₁ * e₂ := by
    rw [SemigroupObj.comp_mul, Category.comp_id, ← Category.assoc,
      toUnit_unique (e₁ ≫ toUnit X) (𝟙 (𝟙_ C)), Category.id_comp]
  rw [← Category.comp_id e₁, ← hr, heq₂, ← heq₁, hl, Category.comp_id]

end Cartesian

/-! ### Non-Tautology Witnesses for Internal Semigroup Objects on `ℤ` -/

section TypeWitnesses

/-- Positive `[Nontrivial]` witness for `IsCommSemigroupObj`: on `ℤ` in `Type 0`, the constant-`0`
semigroup object structure is commutative. -/
theorem isCommSemigroupObj_constOfOne_zero_int :
    let e₀ : 𝟙_ (Type 0) ⟶ ℤ := TypeCat.ofHom fun _ ↦ 0
    @IsCommSemigroupObj (Type 0) _ _ ℤ _ (SemigroupObj.constOfOne e₀) :=
  SemigroupObj.isCommSemigroupObj_constOfOne _

/-- Negative `[Nontrivial]` witness for `IsCommSemigroupObj`: on `ℤ` in `Type 0`, the right-zero
semigroup object structure `(x, y) ↦ y` is not commutative. -/
theorem not_isCommSemigroupObj_rightZero_int :
    ¬ @IsCommSemigroupObj (Type 0) _ _ ℤ _ (SemigroupObj.rightZero ℤ) := by
  intro h
  have hc := @IsCommSemigroupObj.mul_comm (Type 0) _ _ ℤ _ (SemigroupObj.rightZero ℤ) h
  let z₀ : 𝟙_ (Type 0) ⟶ ℤ := TypeCat.ofHom fun _ ↦ 0
  let z₁ : 𝟙_ (Type 0) ⟶ ℤ := TypeCat.ofHom fun _ ↦ 1
  have hm := lift z₀ z₁ ≫= hc
  rw [SemigroupObj.rightZero_mul, braiding_hom_snd, lift_fst, lift_snd] at hm
  exact zero_ne_one (congrArg (fun f : 𝟙_ (Type 0) ⟶ ℤ ↦ f PUnit.unit) hm)

/-- Negative `[Nontrivial]` witness for `IsSemigroupHom`: on `ℤ` in `Type 0` equipped with the
constant-`0` semigroup structure, `n ↦ n + 1` is not a morphism of semigroup objects. -/
theorem not_isSemigroupHom_add_one_constOfOne_int :
    let e₀ : 𝟙_ (Type 0) ⟶ ℤ := TypeCat.ofHom fun _ ↦ 0
    let τ : ℤ ⟶ ℤ := TypeCat.ofHom fun n ↦ n + 1
    ¬ @IsSemigroupHom (Type 0) _ _ ℤ ℤ
        (SemigroupObj.constOfOne e₀) (SemigroupObj.constOfOne e₀) τ := by
  intro e₀ τ h
  have hm := @IsSemigroupHom.mul_hom (Type 0) _ _ ℤ ℤ
    (SemigroupObj.constOfOne e₀) (SemigroupObj.constOfOne e₀) τ h
  let z₀ : 𝟙_ (Type 0) ⟶ ℤ := TypeCat.ofHom fun _ ↦ 0
  have hz := lift z₀ z₀ ≫= hm
  rw [SemigroupObj.constOfOne_mul, lift_map_assoc] at hz
  have hu1 : lift (z₀ ≫ τ) (z₀ ≫ τ) ≫ (toUnit (ℤ ⊗ ℤ) ≫ e₀) = toUnit (𝟙_ (Type 0)) ≫ e₀ := by
    rw [← Category.assoc, toUnit_unique (lift (z₀ ≫ τ) (z₀ ≫ τ) ≫ toUnit _) (toUnit _)]
  have hu2 : lift z₀ z₀ ≫ ((toUnit (ℤ ⊗ ℤ) ≫ e₀) ≫ τ) = (toUnit (𝟙_ (Type 0)) ≫ e₀) ≫ τ := by
    rw [← Category.assoc, ← Category.assoc,
      toUnit_unique (lift z₀ z₀ ≫ toUnit _) (toUnit _)]
  rw [hu1, hu2] at hz
  exact one_ne_zero (congrArg (fun f : 𝟙_ (Type 0) ⟶ ℤ ↦ f PUnit.unit) hz)

end TypeWitnesses

/-! ### Base Change of Semigroup Objects in Slice Categories -/

namespace Over

attribute [local instance] _root_.CategoryTheory.Over.cartesianMonoidalCategory
  _root_.CategoryTheory.Over.braidedCategory

section Pullback

variable {C : Type*} [Category* C] [HasPullbacks C]

/-- Base change of an internal semigroup object `Over.mk f` in `Over X` along `g : S ⟶ X` via the
lax monoidal pullback functor `Over.pullback g`. -/
noncomputable abbrev semigroupObjMkPullbackSnd {X R S : C} {f : R ⟶ X} {g : S ⟶ X}
    [SemigroupObj (_root_.CategoryTheory.Over.mk f)] :
    SemigroupObj (_root_.CategoryTheory.Over.mk (pullback.snd f g)) :=
  SemigroupObj.mapLaxMonoidal (_root_.CategoryTheory.Over.pullback g)
    (_root_.CategoryTheory.Over.mk f)

scoped[PaperLib.CategoryTheory.SemigroupObj] attribute [instance] Over.semigroupObjMkPullbackSnd

open scoped PaperLib.CategoryTheory.SemigroupObj

/-- When `Over.mk f` is a monoid object, the multiplication of `Over.semigroupObjMkPullbackSnd` is
definitionally equal (`rfl`) to the multiplication of `Over.monObjMkPullbackSnd`. -/
lemma semigroupObjMkPullbackSnd_mul_eq_monObjMkPullbackSnd_mul {X R S : C} {f : R ⟶ X} {g : S ⟶ X}
    [MonObj (_root_.CategoryTheory.Over.mk f)] :
    (Over.semigroupObjMkPullbackSnd (f := f) (g := g)).mul =
      (_root_.CategoryTheory.Over.monObjMkPullbackSnd (f := f) (g := g)).mul := rfl

/-- Base change along `g : S ⟶ X` preserves commutativity of internal semigroup objects in slice
categories. -/
theorem isCommSemigroupObjMkPullbackSnd {X R S : C} {f : R ⟶ X} {g : S ⟶ X}
    [SemigroupObj (_root_.CategoryTheory.Over.mk f)]
    [IsCommSemigroupObj (_root_.CategoryTheory.Over.mk f)] :
    IsCommSemigroupObj (_root_.CategoryTheory.Over.mk (pullback.snd f g)) :=
  SemigroupObj.isCommSemigroupObj_map (_root_.CategoryTheory.Over.pullback g)
    (_root_.CategoryTheory.Over.mk f)

scoped[PaperLib.CategoryTheory.SemigroupObj] attribute [instance]
  Over.isCommSemigroupObjMkPullbackSnd

/-- First-projection compatibility of the base-changed multiplication on
`Over.mk (pullback.snd f g)` with the multiplication on `Over.mk f`. -/
@[reassoc (attr := simp), grind =]
theorem semigroupObjMkPullbackSnd_mul_left_fst {X R S : C} {f : R ⟶ X} {g : S ⟶ X}
    [SemigroupObj (_root_.CategoryTheory.Over.mk f)] :
    (SemigroupObj.mul (X := _root_.CategoryTheory.Over.mk (pullback.snd f g))).left ≫
        pullback.fst f g =
      pullback.map (pullback.snd f g) (pullback.snd f g) f f
        (pullback.fst f g) (pullback.fst f g) g pullback.condition.symm pullback.condition.symm ≫
        (SemigroupObj.mul (X := _root_.CategoryTheory.Over.mk f)).left := by
  change (Functor.LaxMonoidal.μ (_root_.CategoryTheory.Over.pullback g)
      (_root_.CategoryTheory.Over.mk f) (_root_.CategoryTheory.Over.mk f) ≫
    (_root_.CategoryTheory.Over.pullback g).map
      (SemigroupObj.mul (X := _root_.CategoryTheory.Over.mk f))).left ≫ pullback.fst f g = _
  rw [_root_.CategoryTheory.Over.comp_left, Category.assoc]
  have hm : ((_root_.CategoryTheory.Over.pullback g).map
      (SemigroupObj.mul (X := _root_.CategoryTheory.Over.mk f))).left ≫ pullback.fst f g =
      pullback.fst _ g ≫ (SemigroupObj.mul (X := _root_.CategoryTheory.Over.mk f)).left := by
    simp [_root_.CategoryTheory.Over.pullback_map_left]
  rw [hm, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp
  · simp

end Pullback

end Over

end PaperLib.CategoryTheory
