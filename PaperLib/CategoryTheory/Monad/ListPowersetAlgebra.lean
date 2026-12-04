module

public import PaperLib.CategoryTheory.Monad.Endofunctor.FinalSequence
public import Mathlib.Algebra.Category.MonCat.Basic
public import Mathlib.Order.Hom.CompleteLattice

/-!
# Eilenberg–Moore Algebras of the List and Powerset Monads

Establishes the classical categorical equivalences characterizing the Eilenberg–Moore categories
of the list monad (`PaperLib.CategoryTheory.listMonad`) and the covariant powerset monad
(`PaperLib.CategoryTheory.powersetMonad`) on `Type u`:

1. `CategoryTheory.listMonadAlgebraEquivMonCat : listMonad.{u}.Algebra ≌ MonCat.{u}`:
   the Eilenberg–Moore category for `listMonad` is equivalent to the category of monoids and
   monoid homomorphisms.
2. `Order.CompleteSupCat.{u}` and
   `CategoryTheory.powersetAlgebraEquivCompleteSupCat : powersetMonad.{u}.Algebra ≌
   Order.CompleteSupCat.{u}`: the Eilenberg–Moore category for `powersetMonad` is equivalent to
   the category of complete upper semilattices (`CompleteSemilatticeSup`) and `sSup`-preserving
   homomorphisms (`sSupHom`).
3. Separation witness `CategoryTheory.sSupHom_not_completeLatticeHom_witness` showing that
   morphisms of complete upper semilattices (and hence `powersetMonad`-algebra morphisms) need not
   preserve `⊤` or `sInf`, strictly separating `Order.CompleteSupCat` from `CompleteLat`.

## Main declarations

* `Order.CompleteSupCat`, `Order.CompleteSupCat.of`, `Order.CompleteSupCat.coe_of`,
  `Order.CompleteSupCat.ext`, `Order.CompleteSupCat.Iso.mk`:
  the category of complete upper semilattices and `sSup`-preserving maps (`sSupHom`).
* `CategoryTheory.listMonadAlgebraOfMonoid`, `CategoryTheory.monoidOfListMonadAlgebra`,
  `CategoryTheory.listMonadAlgebra_a_eq_listProd`,
  `CategoryTheory.monoidHomToListMonadAlgebraHom`,
  `CategoryTheory.listMonadAlgebraHomToMonoidHom`,
  `CategoryTheory.monCatToListMonadAlgebra`, `CategoryTheory.listMonadAlgebraToMonCat`,
  `CategoryTheory.listMonadAlgebraEquivMonCat`:
  equivalence between `listMonad.{u}.Algebra` and `MonCat.{u}`.
* `CategoryTheory.powersetAlgebraOfCompleteSemilatticeSup`,
  `CategoryTheory.completeSemilatticeSupOfPowersetAlgebra`,
  `CategoryTheory.completeLatticeOfPowersetAlgebra`,
  `CategoryTheory.sSupHomToPowersetAlgebraHom`, `CategoryTheory.powersetAlgebraHomToSSupHom`,
  `CategoryTheory.completeSupCatToPowersetAlgebra`,
  `CategoryTheory.powersetAlgebraToCompleteSupCat`,
  `CategoryTheory.powersetAlgebraEquivCompleteSupCat`:
  equivalence between `powersetMonad.{u}.Algebra` and `Order.CompleteSupCat.{u}`.
* `CategoryTheory.sSupHom_not_completeLatticeHom_witness`:
  separation witness on `Set (ULift.{u, 0} PUnit) → Set (ULift.{u, 0} Bool)`.
-/

@[expose] public section

namespace Order

open CategoryTheory

universe u

/-- The category of complete upper semilattices (`CompleteSemilatticeSup`) with `sSup`-preserving
homomorphisms (`sSupHom`). -/
structure CompleteSupCat : Type (u + 1) where
  /-- Construct a bundled `CompleteSupCat` from the underlying type and `CompleteSemilatticeSup`
  typeclass. -/
  of ::
  /-- The underlying complete upper semilattice carrier. -/
  carrier : Type u
  [str : CompleteSemilatticeSup carrier]

attribute [instance] CompleteSupCat.str

initialize_simps_projections CompleteSupCat (carrier → coe, -str)

namespace CompleteSupCat

instance : CoeSort CompleteSupCat (Type u) :=
  ⟨CompleteSupCat.carrier⟩

attribute [coe] CompleteSupCat.carrier

/-- Coercing `CompleteSupCat.of α` to `Type u` recovers `α`. -/
theorem coe_of (α : Type u) [CompleteSemilatticeSup α] : ↥(of α) = α :=
  rfl

instance : Inhabited CompleteSupCat :=
  ⟨of PUnit⟩

instance : LargeCategory.{u} CompleteSupCat where
  Hom X Y := sSupHom X Y
  id X := sSupHom.id X
  comp f g := g.comp f
  id_comp := sSupHom.comp_id
  comp_id := sSupHom.id_comp
  assoc _ _ _ := sSupHom.comp_assoc _ _ _

instance : ConcreteCategory CompleteSupCat (sSupHom · ·) where
  hom f := f
  ofHom f := f

/-- Extensionality for morphisms in `Order.CompleteSupCat`. -/
@[ext]
theorem ext {X Y : CompleteSupCat.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  sSupHom.ext h

/-- Construct an isomorphism in `Order.CompleteSupCat` from an order isomorphism between its
underlying types. -/
def Iso.mk {α β : CompleteSupCat.{u}} (e : α ≃o β) : α ≅ β where
  hom := ConcreteCategory.ofHom
    { toFun := e
      map_sSup' := fun s ↦ by
        apply le_antisymm
        · rw [← e.symm.map_rel_iff, e.symm_apply_apply]
          refine sSup_le fun a ha ↦ ?_
          rw [← e.map_rel_iff, e.apply_symm_apply]
          exact le_sSup (Set.mem_image_of_mem e ha)
        · refine sSup_le fun b hb ↦ ?_
          rcases hb with ⟨a, ha, rfl⟩
          exact e.monotone (le_sSup ha) }
  inv := ConcreteCategory.ofHom
    { toFun := e.symm
      map_sSup' := fun s ↦ by
        apply le_antisymm
        · rw [← e.map_rel_iff, e.apply_symm_apply]
          refine sSup_le fun b hb ↦ ?_
          rw [← e.symm.map_rel_iff, e.symm_apply_apply]
          exact le_sSup (Set.mem_image_of_mem e.symm hb)
        · refine sSup_le fun a ha ↦ ?_
          rcases ha with ⟨b, hb, rfl⟩
          exact e.symm.monotone (le_sSup hb) }
  hom_inv_id := ext fun x ↦ e.symm_apply_apply x
  inv_hom_id := ext fun x ↦ e.apply_symm_apply x

/-- Evaluation of the forward component of `Order.CompleteSupCat.Iso.mk e`. -/
@[simp, grind =]
lemma Iso.mk_hom_apply {α β : CompleteSupCat.{u}} (e : α ≃o β) (x : α) :
    ((Iso.mk e).hom : α → β) x = e x :=
  rfl

/-- Evaluation of the inverse component of `Order.CompleteSupCat.Iso.mk e`. -/
@[simp, grind =]
lemma Iso.mk_inv_apply {α β : CompleteSupCat.{u}} (e : α ≃o β) (y : β) :
    ((Iso.mk e).inv : β → α) y = e.symm y :=
  rfl

end CompleteSupCat

end Order

namespace CategoryTheory

open PaperLib.CategoryTheory (listMonad powersetMonad)

universe u

section ListMonadAlgebra

/-- Every monoid `M` defines an Eilenberg–Moore algebra for `listMonad` with structure map
`List.prod`. -/
def listMonadAlgebraOfMonoid (M : Type u) [Monoid M] : listMonad.{u}.Algebra where
  A := M
  a := ↾(List.prod : List M → M)
  unit := by ext _; exact List.prod_singleton
  assoc := by ext _; exact List.prod_flatten

/-- Carrier of `listMonadAlgebraOfMonoid M`. -/
@[simp, grind =]
lemma listMonadAlgebraOfMonoid_A (M : Type u) [Monoid M] :
    (listMonadAlgebraOfMonoid M).A = M :=
  rfl

/-- Evaluation of the structure map of `listMonadAlgebraOfMonoid M`. -/
lemma listMonadAlgebraOfMonoid_a_apply (M : Type u) [Monoid M] (xs : List M) :
    (listMonadAlgebraOfMonoid M).a xs = xs.prod :=
  rfl

/-- Every monoid homomorphism `f : M →* N` defines a morphism of `listMonad` algebras. -/
def monoidHomToListMonadAlgebraHom {M N : Type u} [Monoid M] [Monoid N] (f : M →* N) :
    listMonadAlgebraOfMonoid M ⟶ listMonadAlgebraOfMonoid N where
  f := ↾(⇑f)
  h := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun (xs : List M) ↦ by
    change List.prod (List.map (⇑f) xs) = f (List.prod xs)
    exact (map_list_prod f xs).symm

/-- Evaluation of the underlying map of `monoidHomToListMonadAlgebraHom f`. -/
lemma monoidHomToListMonadAlgebraHom_f_apply {M N : Type u} [Monoid M] [Monoid N] (f : M →* N)
    (x : M) : (monoidHomToListMonadAlgebraHom f).f x = f x :=
  rfl

/-- Recover the `Monoid` structure on the carrier of an Eilenberg–Moore algebra `A` for
`listMonad`, with unit `A.a []` and binary multiplication `x y ↦ A.a [x, y]`. -/
@[instance_reducible]
def monoidOfListMonadAlgebra (A : listMonad.{u}.Algebra) : Monoid A.A where
  one := A.a ([] : List A.A)
  mul x y := A.a [x, y]
  one_mul x := by
    have hs : ∀ u : A.A, A.a [u] = u := fun u ↦ CategoryTheory.types_congr_hom A.unit u
    have hflat : ∀ L : List (List A.A), A.a L.flatten = A.a (L.map A.a) :=
      fun L ↦ CategoryTheory.types_congr_hom A.assoc L
    have h := (hflat [[], [x]]).symm
    have h0 : ([[], [x]] : List (List A.A)).flatten = [x] := rfl
    have h1 : ([[], [x]] : List (List A.A)).map A.a = [A.a [], A.a [x]] := rfl
    change A.a [A.a [], x] = x
    rw [h0, h1, hs x] at h
    exact h
  mul_one x := by
    have hs : ∀ u : A.A, A.a [u] = u := fun u ↦ CategoryTheory.types_congr_hom A.unit u
    have hflat : ∀ L : List (List A.A), A.a L.flatten = A.a (L.map A.a) :=
      fun L ↦ CategoryTheory.types_congr_hom A.assoc L
    have h := (hflat [[x], []]).symm
    have h0 : ([[x], []] : List (List A.A)).flatten = [x] := rfl
    have h1 : ([[x], []] : List (List A.A)).map A.a = [A.a [x], A.a []] := rfl
    change A.a [x, A.a []] = x
    rw [h0, h1, hs x] at h
    exact h
  mul_assoc x y z := by
    have hs : ∀ u : A.A, A.a [u] = u := fun u ↦ CategoryTheory.types_congr_hom A.unit u
    have hflat : ∀ L : List (List A.A), A.a L.flatten = A.a (L.map A.a) :=
      fun L ↦ CategoryTheory.types_congr_hom A.assoc L
    have h1 := hflat [[x, y], [z]]
    have h2 := hflat [[x], [y, z]]
    have hf1 : ([[x, y], [z]] : List (List A.A)).flatten = [x, y, z] := rfl
    have hf2 : ([[x], [y, z]] : List (List A.A)).flatten = [x, y, z] := rfl
    have hm1 : ([[x, y], [z]] : List (List A.A)).map A.a = [A.a [x, y], A.a [z]] := rfl
    have hm2 : ([[x], [y, z]] : List (List A.A)).map A.a = [A.a [x], A.a [y, z]] := rfl
    change A.a [A.a [x, y], z] = A.a [x, A.a [y, z]]
    rw [hf1, hm1, hs z] at h1
    rw [hf2, hm2, hs x] at h2
    exact h1.symm.trans h2

/-- The structure map of a `listMonad` algebra `A` coincides with `List.prod` under the recovered
monoid structure `monoidOfListMonadAlgebra A`. -/
theorem listMonadAlgebra_a_eq_listProd (A : listMonad.{u}.Algebra) (xs : List A.A) :
    @List.prod A.A (monoidOfListMonadAlgebra A).toMul (monoidOfListMonadAlgebra A).toOne xs =
      A.a xs := by
  let _inst : Monoid A.A := monoidOfListMonadAlgebra A
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change @List.prod A.A _inst.toMul _inst.toOne (x :: xs) = A.a (x :: xs)
    rw [List.prod_cons]
    change A.a [x, @List.prod A.A (monoidOfListMonadAlgebra A).toMul
      (monoidOfListMonadAlgebra A).toOne xs] = A.a (x :: xs)
    rw [ih]
    have hs : A.a [x] = x := CategoryTheory.types_congr_hom A.unit x
    have hflat : ∀ L : List (List A.A), A.a L.flatten = A.a (L.map A.a) :=
      fun L ↦ CategoryTheory.types_congr_hom A.assoc L
    have h := (hflat [[x], xs]).symm
    have hf : ([[x], xs] : List (List A.A)).flatten = x :: xs := by simp
    have hm : ([[x], xs] : List (List A.A)).map A.a = [A.a [x], A.a xs] := rfl
    rw [hf, hm, hs] at h
    exact h

/-- Every morphism of `listMonad` algebras induces a monoid homomorphism between the recovered
monoid structures. -/
def listMonadAlgebraHomToMonoidHom {A B : listMonad.{u}.Algebra} (φ : A ⟶ B) :
    @MonoidHom A.A B.A (monoidOfListMonadAlgebra A).toMulOneClass.toMulOne
      (monoidOfListMonadAlgebra B).toMulOneClass.toMulOne :=
  @MonoidHom.mk A.A B.A (monoidOfListMonadAlgebra A).toMulOneClass.toMulOne
    (monoidOfListMonadAlgebra B).toMulOneClass.toMulOne
    (@OneHom.mk A.A B.A (monoidOfListMonadAlgebra A).toMulOneClass.toOne
      (monoidOfListMonadAlgebra B).toMulOneClass.toOne
      φ.f (by
        have h := CategoryTheory.types_congr_hom φ.h ([] : List A.A)
        exact h.symm))
    (fun x y ↦ by
      have h := CategoryTheory.types_congr_hom φ.h [x, y]
      exact h.symm)

/-- Evaluation of `listMonadAlgebraHomToMonoidHom φ`. -/
@[simp, grind =]
lemma listMonadAlgebraHomToMonoidHom_apply {A B : listMonad.{u}.Algebra} (φ : A ⟶ B) (x : A.A) :
    listMonadAlgebraHomToMonoidHom φ x = φ.f x :=
  rfl

/-- Functor from `MonCat.{u}` to `listMonad.{u}.Algebra`. -/
def monCatToListMonadAlgebra : MonCat.{u} ⥤ listMonad.{u}.Algebra where
  obj M := listMonadAlgebraOfMonoid M
  map f := monoidHomToListMonadAlgebraHom f.hom
  map_id _ := Monad.Algebra.Hom.ext (by ext _; rfl)
  map_comp _ _ := Monad.Algebra.Hom.ext (by ext _; rfl)

/-- Carrier of `monCatToListMonadAlgebra.obj M`. -/
@[simp, grind =]
lemma monCatToListMonadAlgebra_obj_A (M : MonCat.{u}) :
    (monCatToListMonadAlgebra.obj M).A = M :=
  rfl

/-- Evaluation of the structure map of `monCatToListMonadAlgebra.obj M`. -/
lemma monCatToListMonadAlgebra_obj_a_apply (M : MonCat.{u}) (xs : List M) :
    (monCatToListMonadAlgebra.obj M).a xs = xs.prod :=
  rfl

/-- Evaluation of `monCatToListMonadAlgebra.map f`. -/
lemma monCatToListMonadAlgebra_map_f_apply {M N : MonCat.{u}} (f : M ⟶ N) (x : M) :
    (monCatToListMonadAlgebra.map f).f x = f x :=
  rfl

/-- Functor from `listMonad.{u}.Algebra` to `MonCat.{u}`. -/
def listMonadAlgebraToMonCat : listMonad.{u}.Algebra ⥤ MonCat.{u} where
  obj A := @MonCat.of A.A (monoidOfListMonadAlgebra A)
  map φ :=
    @MonCat.ofHom _ _ (monoidOfListMonadAlgebra _) (monoidOfListMonadAlgebra _)
      (listMonadAlgebraHomToMonoidHom φ)
  map_id _ := MonCat.ext fun _ ↦ rfl
  map_comp _ _ := MonCat.ext fun _ ↦ rfl

/-- Underlying carrier of `listMonadAlgebraToMonCat.obj A`. -/
@[simp, grind =]
lemma listMonadAlgebraToMonCat_obj_carrier (A : listMonad.{u}.Algebra) :
    ((listMonadAlgebraToMonCat.obj A : MonCat.{u}) : Type u) = A.A :=
  rfl

/-- Evaluation of `listMonadAlgebraToMonCat.map φ`. -/
lemma listMonadAlgebraToMonCat_map_apply {A B : listMonad.{u}.Algebra} (φ : A ⟶ B) (x : A.A) :
    listMonadAlgebraToMonCat.map φ x = φ.f x :=
  rfl

/-- Categorical equivalence between the Eilenberg–Moore category of `listMonad.{u}` and the
category `MonCat.{u}` of monoids and monoid homomorphisms. -/
def listMonadAlgebraEquivMonCat : listMonad.{u}.Algebra ≌ MonCat.{u} where
  functor := listMonadAlgebraToMonCat
  inverse := monCatToListMonadAlgebra
  unitIso := NatIso.ofComponents
    (fun A ↦ Monad.Algebra.isoMk (Iso.refl A.A) (by
      change listMonad.map (𝟙 A.A) ≫
          (monCatToListMonadAlgebra.obj (listMonadAlgebraToMonCat.obj A)).a =
        A.a ≫ 𝟙 A.A
      rw [Functor.map_id]
      ext (xs : List A.A)
      exact listMonadAlgebra_a_eq_listProd A xs))
    (fun {_ _} _ ↦ Monad.Algebra.Hom.ext (by ext _; rfl))
  counitIso := NatIso.ofComponents
    (fun M ↦
      let N := listMonadAlgebraToMonCat.obj (monCatToListMonadAlgebra.obj M)
      { hom := ConcreteCategory.ofHom (C := MonCat)
          (@MonoidHom.mk N M N.str.toMulOneClass.toMulOne M.str.toMulOneClass.toMulOne
            (@OneHom.mk N M N.str.toMulOneClass.toOne M.str.toMulOneClass.toOne
              (fun (x : M) ↦ x) List.prod_nil)
            (fun (x y : M) ↦ by
              change List.prod [x, y] = x * y
              simp))
        inv := ConcreteCategory.ofHom (C := MonCat)
          (@MonoidHom.mk M N M.str.toMulOneClass.toMulOne N.str.toMulOneClass.toMulOne
            (@OneHom.mk M N M.str.toMulOneClass.toOne N.str.toMulOneClass.toOne
              (fun (x : M) ↦ x) List.prod_nil.symm)
            (fun (x y : M) ↦ by
              change x * y = List.prod [x, y]
              simp))
        hom_inv_id := MonCat.ext fun _ ↦ rfl
        inv_hom_id := MonCat.ext fun _ ↦ rfl })
    (fun {_ _} _ ↦ MonCat.ext fun _ ↦ rfl)
  functor_unitIso_comp _ := MonCat.ext fun _ ↦ rfl

end ListMonadAlgebra

section PowersetMonadAlgebra

/-- Every complete upper semilattice `L` (`CompleteSemilatticeSup L`) defines an Eilenberg–Moore
algebra for `powersetMonad` with structure map `sSup`. -/
def powersetAlgebraOfCompleteSemilatticeSup (L : Type u) [CompleteSemilatticeSup L] :
    powersetMonad.{u}.Algebra where
  A := L
  a := ↾(fun s : Set L ↦ sSup s)
  unit := by ext _; exact sSup_singleton
  assoc := by
    ext 𝒜
    change sSup (⋃₀ 𝒜) = sSup (sSup '' 𝒜)
    apply le_antisymm
    · refine sSup_le fun x hx ↦ ?_
      rcases Set.mem_sUnion.mp hx with ⟨s, hs, hxs⟩
      exact le_sSup_of_le (Set.mem_image_of_mem sSup hs) (le_sSup hxs)
    · refine sSup_le ?_
      rintro _ ⟨s, hs, rfl⟩
      exact sSup_le fun x hxs ↦ le_sSup (Set.mem_sUnion.mpr ⟨s, hs, hxs⟩)

/-- Carrier of `powersetAlgebraOfCompleteSemilatticeSup L`. -/
@[simp, grind =]
lemma powersetAlgebraOfCompleteSemilatticeSup_A (L : Type u) [CompleteSemilatticeSup L] :
    (powersetAlgebraOfCompleteSemilatticeSup L).A = L :=
  rfl

/-- Evaluation of the structure map of `powersetAlgebraOfCompleteSemilatticeSup L`. -/
lemma powersetAlgebraOfCompleteSemilatticeSup_a_apply (L : Type u) [CompleteSemilatticeSup L]
    (s : Set L) : (powersetAlgebraOfCompleteSemilatticeSup L).a s = sSup s :=
  rfl

/-- Every `sSup`-preserving homomorphism `f : sSupHom L₁ L₂` defines a morphism of
`powersetMonad` algebras. -/
def sSupHomToPowersetAlgebraHom {L₁ L₂ : Type u} [CompleteSemilatticeSup L₁]
    [CompleteSemilatticeSup L₂] (f : sSupHom L₁ L₂) :
    powersetAlgebraOfCompleteSemilatticeSup L₁ ⟶ powersetAlgebraOfCompleteSemilatticeSup L₂ where
  f := ↾(⇑f)
  h := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun (s : Set L₁) ↦ by
    change sSup (⇑f '' s) = f (sSup s)
    exact (map_sSup f s).symm

/-- Evaluation of the underlying map of `sSupHomToPowersetAlgebraHom f`. -/
lemma sSupHomToPowersetAlgebraHom_f_apply {L₁ L₂ : Type u} [CompleteSemilatticeSup L₁]
    [CompleteSemilatticeSup L₂] (f : sSupHom L₁ L₂) (x : L₁) :
    (sSupHomToPowersetAlgebraHom f).f x = f x :=
  rfl

/-- Recover the `CompleteSemilatticeSup` structure on the carrier of an Eilenberg–Moore algebra
`A` for `powersetMonad`, with `sSup s = A.a s` and `x ≤ y ↔ A.a {x, y} = y`. -/
@[instance_reducible]
def completeSemilatticeSupOfPowersetAlgebra (A : powersetMonad.{u}.Algebra) :
    CompleteSemilatticeSup A.A where
  le x y := A.a ({x, y} : Set A.A) = y
  sSup s := A.a (s : Set A.A)
  le_refl x := by
    rw [Set.pair_eq_singleton]
    exact CategoryTheory.types_congr_hom A.unit x
  le_trans x y z hxy hyz := by
    let fA : Set A.A → A.A := fun t ↦ A.a t
    have hs : ∀ u : A.A, fA {u} = u := fun u ↦ CategoryTheory.types_congr_hom A.unit u
    have hsu : ∀ 𝒜 : Set (Set A.A), fA (⋃₀ 𝒜) = fA (fA '' 𝒜) :=
      fun 𝒜 ↦ CategoryTheory.types_congr_hom A.assoc 𝒜
    have h1 := hsu {{x, y}, {z}}
    have h2 := hsu {{x}, {y, z}}
    have hU : (⋃₀ ({{x, y}, {z}} : Set (Set A.A))) = ⋃₀ ({{x}, {y, z}} : Set (Set A.A)) := by
      ext u
      simp only [Set.mem_sUnion, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left]
      tauto
    have hxy' : fA {x, y} = y := hxy
    have hyz' : fA {y, z} = z := hyz
    rw [Set.image_pair, hs z, hxy'] at h1
    rw [Set.image_pair, hs x, hyz'] at h2
    rw [hU, h2] at h1
    exact h1.trans hyz'
  le_antisymm x y hxy hyx := by
    let fA : Set A.A → A.A := fun t ↦ A.a t
    have h := (hyx : fA {y, x} = x).symm.trans (congrArg fA (Set.pair_comm y x))
    exact h.trans hxy
  isLUB_sSup s := by
    let fA : Set A.A → A.A := fun t ↦ A.a t
    have hs : ∀ u : A.A, fA {u} = u := fun u ↦ CategoryTheory.types_congr_hom A.unit u
    have hsu : ∀ 𝒜 : Set (Set A.A), fA (⋃₀ 𝒜) = fA (fA '' 𝒜) :=
      fun 𝒜 ↦ CategoryTheory.types_congr_hom A.assoc 𝒜
    constructor
    · intro x hx
      have h := hsu {{x}, s}
      have hU : ⋃₀ ({{x}, s} : Set (Set A.A)) = s := by
        ext u
        simp only [Set.mem_sUnion, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
          exists_eq_left]
        exact ⟨by rintro (rfl | hu); exacts [hx, hu], Or.inr⟩
      rw [hU, Set.image_pair, hs x] at h
      exact h.symm
    · intro u hu
      let 𝒜 : Set (Set A.A) := insert ({u} : Set A.A) ((fun x : A.A ↦ ({x, u} : Set A.A)) '' s)
      have h1 := hsu {s, {u}}
      have h2 := hsu 𝒜
      have hU : ⋃₀ ({s, {u}} : Set (Set A.A)) = ⋃₀ 𝒜 := by
        ext v
        simp only [𝒜, Set.mem_sUnion, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_image]
        constructor
        · rintro ⟨t, rfl | rfl, hv⟩
          · exact ⟨{v, u}, Or.inr ⟨v, hv, rfl⟩, Set.mem_insert v {u}⟩
          · exact ⟨{u}, Or.inl rfl, hv⟩
        · rintro ⟨t, rfl | ⟨x, hx, rfl⟩, hv⟩
          · exact ⟨{u}, Or.inr rfl, hv⟩
          · rcases Set.mem_insert_iff.mp hv with rfl | hv_u
            · exact ⟨s, Or.inl rfl, hx⟩
            · exact ⟨{u}, Or.inr rfl, hv_u⟩
      have himg : fA '' 𝒜 = {u} := by
        ext v
        simp only [𝒜, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨t, rfl | ⟨x, hx, rfl⟩, rfl⟩
          · exact hs u
          · exact hu hx
        · intro hv
          rw [hv]
          exact ⟨{u}, Or.inl rfl, hs u⟩
      rw [hU, h2, himg, Set.image_pair, hs u] at h1
      exact h1.symm

/-- Definitional equality for `sSup` in `completeSemilatticeSupOfPowersetAlgebra A`. -/
@[simp, grind =]
lemma completeSemilatticeSupOfPowersetAlgebra_sSup_eq (A : powersetMonad.{u}.Algebra)
    (s : Set A.A) : @sSup A.A (completeSemilatticeSupOfPowersetAlgebra A).toSupSet s = A.a s :=
  rfl

/-- Characterization of `≤` in `completeSemilatticeSupOfPowersetAlgebra A`. -/
@[simp, grind =]
lemma completeSemilatticeSupOfPowersetAlgebra_le_iff (A : powersetMonad.{u}.Algebra)
    (x y : A.A) :
    @LE.le A.A (completeSemilatticeSupOfPowersetAlgebra A).toLE x y ↔
      A.a ({x, y} : Set A.A) = y :=
  Iff.rfl

/-- Convenience `CompleteLattice` structure on the carrier of an Eilenberg–Moore algebra for
`powersetMonad`, induced from `completeSemilatticeSupOfPowersetAlgebra`. -/
@[instance_reducible]
def completeLatticeOfPowersetAlgebra (A : powersetMonad.{u}.Algebra) : CompleteLattice A.A :=
  @completeLatticeOfCompleteSemilatticeSup A.A (completeSemilatticeSupOfPowersetAlgebra A)

/-- Every morphism of `powersetMonad` algebras induces a `sSupHom` between the recovered
complete upper semilattices. -/
def powersetAlgebraHomToSSupHom {A B : powersetMonad.{u}.Algebra} (φ : A ⟶ B) :
    @sSupHom A.A B.A (completeSemilatticeSupOfPowersetAlgebra A).toSupSet
      (completeSemilatticeSupOfPowersetAlgebra B).toSupSet :=
  @sSupHom.mk A.A B.A (completeSemilatticeSupOfPowersetAlgebra A).toSupSet
    (completeSemilatticeSupOfPowersetAlgebra B).toSupSet
    φ.f (fun s ↦ (CategoryTheory.types_congr_hom φ.h s).symm)

/-- Evaluation of `powersetAlgebraHomToSSupHom φ`. -/
@[simp, grind =]
lemma powersetAlgebraHomToSSupHom_apply {A B : powersetMonad.{u}.Algebra} (φ : A ⟶ B)
    (x : A.A) : powersetAlgebraHomToSSupHom φ x = φ.f x :=
  rfl

/-- Functor from `Order.CompleteSupCat.{u}` to `powersetMonad.{u}.Algebra`. -/
def completeSupCatToPowersetAlgebra : Order.CompleteSupCat.{u} ⥤ powersetMonad.{u}.Algebra where
  obj L := powersetAlgebraOfCompleteSemilatticeSup L
  map f := sSupHomToPowersetAlgebraHom (ConcreteCategory.hom f)
  map_id _ := Monad.Algebra.Hom.ext (by ext _; rfl)
  map_comp _ _ := Monad.Algebra.Hom.ext (by ext _; rfl)

/-- Carrier of `completeSupCatToPowersetAlgebra.obj L`. -/
@[simp, grind =]
lemma completeSupCatToPowersetAlgebra_obj_A (L : Order.CompleteSupCat.{u}) :
    (completeSupCatToPowersetAlgebra.obj L).A = L :=
  rfl

/-- Evaluation of `completeSupCatToPowersetAlgebra.map f`. -/
lemma completeSupCatToPowersetAlgebra_map_f_apply {L₁ L₂ : Order.CompleteSupCat.{u}}
    (f : L₁ ⟶ L₂) (x : L₁) : (completeSupCatToPowersetAlgebra.map f).f x = f x :=
  rfl

/-- Functor from `powersetMonad.{u}.Algebra` to `Order.CompleteSupCat.{u}`. -/
def powersetAlgebraToCompleteSupCat : powersetMonad.{u}.Algebra ⥤ Order.CompleteSupCat.{u} where
  obj A := @Order.CompleteSupCat.of A.A (completeSemilatticeSupOfPowersetAlgebra A)
  map φ := ConcreteCategory.ofHom (powersetAlgebraHomToSSupHom φ)
  map_id _ := Order.CompleteSupCat.ext fun _ ↦ by
    simp only [ConcreteCategory.id_apply, ConcreteCategory.hom_ofHom,
      powersetAlgebraHomToSSupHom_apply]
    rfl
  map_comp _ _ := Order.CompleteSupCat.ext fun _ ↦ by
    simp only [ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom,
      powersetAlgebraHomToSSupHom_apply]
    rfl

/-- Underlying carrier of `powersetAlgebraToCompleteSupCat.obj A`. -/
@[simp, grind =]
lemma powersetAlgebraToCompleteSupCat_obj_carrier (A : powersetMonad.{u}.Algebra) :
    ((powersetAlgebraToCompleteSupCat.obj A : Order.CompleteSupCat.{u}) : Type u) = A.A :=
  rfl

/-- Evaluation of `powersetAlgebraToCompleteSupCat.map φ`. -/
lemma powersetAlgebraToCompleteSupCat_map_apply {A B : powersetMonad.{u}.Algebra} (φ : A ⟶ B)
    (x : A.A) : powersetAlgebraToCompleteSupCat.map φ x = φ.f x :=
  rfl

/-- Categorical equivalence between the Eilenberg–Moore category of `powersetMonad.{u}` and the
category `Order.CompleteSupCat.{u}` of complete upper semilattices and `sSup`-preserving maps. -/
def powersetAlgebraEquivCompleteSupCat :
    powersetMonad.{u}.Algebra ≌ Order.CompleteSupCat.{u} where
  functor := powersetAlgebraToCompleteSupCat
  inverse := completeSupCatToPowersetAlgebra
  unitIso := NatIso.ofComponents
    (fun A ↦ Monad.Algebra.isoMk (Iso.refl A.A) (by
      change powersetMonad.map (𝟙 A.A) ≫
          (completeSupCatToPowersetAlgebra.obj (powersetAlgebraToCompleteSupCat.obj A)).a =
        A.a ≫ 𝟙 A.A
      rw [Functor.map_id]
      ext (s : Set A.A)
      rfl))
    (fun {_ _} _ ↦ Monad.Algebra.Hom.ext (by ext _; rfl))
  counitIso := NatIso.ofComponents
    (fun L ↦
      Order.CompleteSupCat.Iso.mk (α := (powersetAlgebraToCompleteSupCat.obj
        (completeSupCatToPowersetAlgebra.obj L))) (β := L)
        { toFun := fun (x : L) ↦ x
          invFun := fun (x : L) ↦ x
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := fun {x y} ↦ by
            let x' : L := x
            let y' : L := y
            change x' ≤ y' ↔ sSup ({x', y'} : Set L) = y'
            exact ⟨fun h ↦ le_antisymm
                (sSup_le fun z hz ↦ by
                  rcases Set.mem_insert_iff.mp hz with rfl | hz
                  · exact h
                  · exact le_of_eq (Set.mem_singleton_iff.mp hz))
                (le_sSup (Set.mem_insert_of_mem x' (Set.mem_singleton y'))),
              fun h ↦ h ▸ le_sSup (Set.mem_insert x' {y'})⟩ })
    (fun {_ _} _ ↦ Order.CompleteSupCat.ext fun _ ↦ rfl)
  functor_unitIso_comp _ := Order.CompleteSupCat.ext fun _ ↦ rfl

end PowersetMonadAlgebra

section Witnesses

/-- Separation witness showing that a morphism in `Order.CompleteSupCat` (i.e., a `sSupHom`
between complete upper semilattices, corresponding to a `powersetMonad`-algebra morphism) need
not preserve `⊤` (or empty `sInf`): the map `Set (ULift.{u, 0} PUnit) → Set (ULift.{u, 0} Bool)`
sending empty to `∅` and nonempty subsets to `{ULift.up false}` preserves all `sSup`, yet fails to
map `⊤` to `⊤`. -/
theorem sSupHom_not_completeLatticeHom_witness :
    ∃ f : sSupHom (Set (ULift.{u, 0} PUnit)) (Set (ULift.{u, 0} Bool)), f ⊤ ≠ ⊤ := by
  classical
  let g : Set (ULift.{u, 0} PUnit) → Set (ULift.{u, 0} Bool) :=
    fun s ↦ if s.Nonempty then {ULift.up false} else ∅
  let f : sSupHom (Set (ULift.{u, 0} PUnit)) (Set (ULift.{u, 0} Bool)) :=
    { toFun := g
      map_sSup' := fun 𝒜 ↦ by
        ext b
        simp only [g, Set.sSup_eq_sUnion, Set.mem_sUnion, Set.mem_image]
        split_ifs with h𝒜
        · rcases h𝒜 with ⟨x, s, hs, hxs⟩
          simp only [Set.mem_singleton_iff]
          constructor
          · rintro rfl
            exact ⟨{ULift.up false}, ⟨s, hs, by simp [Set.Nonempty, hxs]⟩, rfl⟩
          · rintro ⟨t, ⟨s', _, ht⟩, hb⟩
            split_ifs at ht
            · subst ht; exact hb
            · subst ht; cases hb
        · simp only [Set.mem_empty_iff_false, false_iff, not_exists, not_and]
          intro t ⟨s, hs, ht⟩ hbt
          split_ifs at ht with hsne
          · rcases hsne with ⟨x, hxs⟩
            exact h𝒜 ⟨x, s, hs, hxs⟩
          · subst ht; cases hbt }
  refine ⟨f, fun htop ↦ ?_⟩
  have hmem : ULift.up true ∈ (⊤ : Set (ULift.{u, 0} Bool)) := Set.mem_univ _
  rw [← htop] at hmem
  have hne : (⊤ : Set (ULift.{u, 0} PUnit)).Nonempty := ⟨ULift.up PUnit.unit, Set.mem_univ _⟩
  change ULift.up true ∈ g ⊤ at hmem
  simp only [g, hne, ↓reduceIte, Set.mem_singleton_iff, ULift.up.injEq] at hmem
  cases hmem

end Witnesses

end CategoryTheory
