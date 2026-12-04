module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.CategoryTheory.Monad.Algebra
public import Mathlib.CategoryTheory.Monad.Types
public import Mathlib.Data.List.Monad

import Mathlib.Algebra.Group.Ext

/-!
# Eilenberg–Moore Algebras of Monads on Types and the `List` Monad

Characterizes Eilenberg–Moore algebras and morphisms of `ofTypeMonad M` for any lawful monad
`M : Type u → Type u` directly in terms of structure maps `a : M A → A` (`typeAlgebraUnit_iff`,
`typeAlgebraAssoc_iff`, `algebraOfTypeMap`, `typeAlgebraEquiv`, `Algebra.typeHomOfForall`,
`Algebra.typeHom_iff`, `Algebra.map_comp_joinM`), establishes the canonical equivalence between
Eilenberg–Moore algebras of the `List` monad and monoids (`listAlgebraOfMonoid`,
`monoidOfListAlgebra`, `listAlgebraEquivMonoid`, `listFoldr_map_distrib_of_nonempty`), and provides
positive and negative separation witnesses on `ℕ` (`natMaxListAlgebra`,
`not_exists_natMinListAlgebra_zero`).

## Main declarations

- **Structure-map characterization for `Algebra (ofTypeMonad M)`**:
  `CategoryTheory.Monad.typeAlgebraUnit_iff`,
  `CategoryTheory.Monad.typeAlgebraAssoc_iff`,
  `CategoryTheory.Monad.algebraOfTypeMap`,
  `CategoryTheory.Monad.algebraOfTypeMap_A`,
  `CategoryTheory.Monad.algebraOfTypeMap_a`,
  `CategoryTheory.Monad.typeAlgebraEquiv`,
  `CategoryTheory.Monad.typeAlgebraEquiv_apply`,
  `CategoryTheory.Monad.typeAlgebraEquiv_symm_apply`,
  `CategoryTheory.Monad.Algebra.typeHomOfForall`,
  `CategoryTheory.Monad.Algebra.typeHom_iff`,
  `CategoryTheory.Monad.Algebra.typeHomOfForall_f`,
  `CategoryTheory.Monad.map_comp_joinM_of_assoc`,
  `CategoryTheory.Monad.Algebra.map_comp_joinM`.
- **Eilenberg–Moore algebras of `List` as monoids**:
  `CategoryTheory.Monad.listAlgebraOfMonoid`,
  `CategoryTheory.Monad.listAlgebraOfMonoid_A`,
  `CategoryTheory.Monad.listAlgebraOfMonoid_a`,
  `CategoryTheory.Monad.monoidOfListAlgebra`,
  `CategoryTheory.Monad.listAlgebraEquivMonoid`,
  `CategoryTheory.Monad.listAlgebraEquivMonoid_apply_fst`,
  `CategoryTheory.Monad.listAlgebraEquivMonoid_apply_snd`,
  `CategoryTheory.Monad.listAlgebraEquivMonoid_symm_apply`,
  `CategoryTheory.Monad.listFoldr_map_distrib_of_nonempty`.
- **Non-vacuity and separation witnesses**:
  `CategoryTheory.Monad.natMaxListAlgebra`,
  `CategoryTheory.Monad.natMaxListAlgebra_A`,
  `CategoryTheory.Monad.natMaxListAlgebra_a`,
  `CategoryTheory.Monad.not_exists_natMinListAlgebra_zero`.
-/

namespace CategoryTheory.Monad

universe u

section TypeMonadAlgebra

/-- Pointwise characterization of the categorical unit axiom `(ofTypeMonad M).η.app A ≫ ↾a = 𝟙 A`
for a structure map `a : M A → A`. -/
public theorem typeAlgebraUnit_iff {M : Type u → Type u} [_root_.Monad M] [LawfulMonad M]
    {A : Type u} (a : M A → A) :
    (ofTypeMonad M).η.app A ≫ ↾a = 𝟙 A ↔ ∀ x : A, a (pure x) = x :=
  ⟨fun h x ↦ congrArg (fun φ : A ⟶ A ↦ φ x) h,
   fun h ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext h⟩

/-- Pointwise characterization of the categorical associativity axiom
`(ofTypeMonad M).μ.app A ≫ ↾a = (ofTypeMonad M).map (↾a) ≫ ↾a` for `a : M A → A`. -/
public theorem typeAlgebraAssoc_iff {M : Type u → Type u} [_root_.Monad M] [LawfulMonad M]
    {A : Type u} (a : M A → A) :
    (ofTypeMonad M).μ.app A ≫ ↾a =
      ((ofTypeMonad M) : Type u ⥤ Type u).map (↾a) ≫ ↾a ↔
      ∀ mmx : M (M A), a (joinM mmx) = a (a <$> mmx) :=
  ⟨fun h mmx ↦ congrArg (fun φ : M (M A) ⟶ A ↦ φ mmx) h,
   fun h ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext h⟩

/-- Construct an Eilenberg–Moore `ofTypeMonad M`-algebra from a carrier type `A` and a structure
map `a : M A → A` satisfying the monadic unit and associativity laws. -/
@[expose] public def algebraOfTypeMap {M : Type u → Type u} [_root_.Monad M] [LawfulMonad M]
    (A : Type u) (a : M A → A)
    (hunit : ∀ x : A, a (pure x) = x)
    (hassoc : ∀ mmx : M (M A), a (joinM mmx) = a (a <$> mmx)) :
    Algebra (ofTypeMonad M) where
  A := A
  a := ↾a
  unit := (typeAlgebraUnit_iff a).mpr hunit
  assoc := (typeAlgebraAssoc_iff a).mpr hassoc

/-- Carrier of `algebraOfTypeMap A a hunit hassoc`. -/
@[simp, grind =]
public lemma algebraOfTypeMap_A {M : Type u → Type u} [_root_.Monad M] [LawfulMonad M]
    (A : Type u) (a : M A → A)
    (hunit : ∀ x : A, a (pure x) = x)
    (hassoc : ∀ mmx : M (M A), a (joinM mmx) = a (a <$> mmx)) :
    (algebraOfTypeMap A a hunit hassoc).A = A := rfl

/-- Structure morphism of `algebraOfTypeMap A a hunit hassoc`. -/
@[simp, grind =]
public lemma algebraOfTypeMap_a {M : Type u → Type u} [_root_.Monad M] [LawfulMonad M]
    (A : Type u) (a : M A → A)
    (hunit : ∀ x : A, a (pure x) = x)
    (hassoc : ∀ mmx : M (M A), a (joinM mmx) = a (a <$> mmx)) :
    (algebraOfTypeMap A a hunit hassoc).a = ↾a := rfl

/-- Explicit equivalence between `Algebra (ofTypeMonad M)` and the bundled dependent tuple of a
carrier type `A`, a structure map `a : M A → A`, and proofs of the unit and associativity laws. -/
@[expose] public def typeAlgebraEquiv (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M] :
    Algebra (ofTypeMonad M) ≃
      (A : Type u) ×' (a : M A → A) ×'
        (∀ x : A, a (pure x) = x) ×'
        (∀ mmx : M (M A), a (joinM mmx) = a (a <$> mmx)) where
  toFun C :=
    ⟨C.A, C.a,
      (typeAlgebraUnit_iff (M := M) C.a).mp C.unit,
      (typeAlgebraAssoc_iff (M := M) C.a).mp C.assoc⟩
  invFun x := algebraOfTypeMap x.1 x.2.1 x.2.2.1 x.2.2.2
  left_inv C := by
    rcases C with ⟨A, a, hunit, hassoc⟩
    rfl
  right_inv x := by
    rcases x with ⟨A, a, hunit, hassoc⟩
    rfl

/-- Forward evaluation of `typeAlgebraEquiv M`. -/
@[simp, grind =]
public lemma typeAlgebraEquiv_apply (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M]
    (C : Algebra (ofTypeMonad M)) :
    typeAlgebraEquiv M C =
      ⟨C.A, C.a,
        (typeAlgebraUnit_iff (M := M) C.a).mp C.unit,
        (typeAlgebraAssoc_iff (M := M) C.a).mp C.assoc⟩ := rfl

/-- Inverse evaluation of `typeAlgebraEquiv M`. -/
@[simp, grind =]
public lemma typeAlgebraEquiv_symm_apply (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M]
    (x : (A : Type u) ×' (a : M A → A) ×'
      (∀ x : A, a (pure x) = x) ×'
      (∀ mmx : M (M A), a (joinM mmx) = a (a <$> mmx))) :
    (typeAlgebraEquiv M).symm x = algebraOfTypeMap x.1 x.2.1 x.2.2.1 x.2.2.2 := rfl

/-- Pointwise characterization of the Eilenberg–Moore algebra morphism commutativity condition
for a map `f : C.A → D.A`. -/
public theorem Algebra.typeHom_iff {M : Type u → Type u} [_root_.Monad M] [LawfulMonad M]
    {C D : Algebra (ofTypeMonad M)} (f : C.A → D.A) :
    ((ofTypeMonad M : Type u ⥤ Type u).map (↾f) ≫ D.a = C.a ≫ ↾f) ↔
      ∀ mx : M C.A, D.a (f <$> mx : M D.A) = f (C.a mx) :=
  ⟨fun h mx ↦ congrArg (fun φ : M C.A ⟶ D.A ↦ φ mx) h,
   fun h ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext h⟩

/-- Construct a morphism `C ⟶ D` in `Algebra (ofTypeMonad M)` from a map `f : C.A → D.A`
commuting with the structure maps. -/
@[expose]
public def Algebra.typeHomOfForall {M : Type u → Type u} [_root_.Monad M] [LawfulMonad M]
    {C D : Algebra (ofTypeMonad M)}
    (f : C.A → D.A) (hf : ∀ mx : M C.A, D.a (f <$> mx : M D.A) = f (C.a mx)) : C ⟶ D where
  f := ↾f
  h := (Algebra.typeHom_iff f).mpr hf

/-- Underlying morphism of `Algebra.typeHomOfForall f hf`. -/
@[simp, grind =]
public lemma Algebra.typeHomOfForall_f {M : Type u → Type u} [_root_.Monad M] [LawfulMonad M]
    {C D : Algebra (ofTypeMonad M)}
    (f : C.A → D.A) (hf : ∀ mx : M C.A, D.a (f <$> mx : M D.A) = f (C.a mx)) :
    (Algebra.typeHomOfForall f hf).f = ↾f := rfl

/-- Kleisli-style composition compatibility for any associative map `a : M C → C` satisfying
`∀ mmx : M (M C), a (joinM mmx) = a (a <$> mmx)`, without assuming the unit law. -/
public theorem map_comp_joinM_of_assoc {M : Type u → Type u} [_root_.Monad M] [LawfulMonad M]
    {A B C : Type u} (a : M C → C)
    (hassoc : ∀ mmx : M (M C), a (joinM mmx) = a (a <$> mmx))
    (f : B → C) (g : A → M B) (ma : M A) :
    a ((fun u ↦ a (f <$> g u : M C)) <$> ma : M C) = a (f <$> joinM (g <$> ma) : M C) := by
  let fg : A → M C := fun u ↦ f <$> g u
  have h1 : ((fun u ↦ a (f <$> g u)) <$> ma) = a <$> (fg <$> ma) :=
    (_root_.Functor.map_map fg a ma).symm
  have h2 : fg <$> ma = (_root_.Functor.map (f := M) f) <$> (g <$> ma) :=
    (_root_.Functor.map_map g (_root_.Functor.map (f := M) f) ma).symm
  rw [h1, ← hassoc (fg <$> ma), h2, joinM_map_map]

/-- Kleisli-style composition compatibility for an Eilenberg–Moore `ofTypeMonad M`-algebra `C`:
evaluating `C.a` after mapping `a ↦ C.a (f <$> g a)` over `ma` equals
`C.a (f <$> joinM (g <$> ma))`. -/
public theorem Algebra.map_comp_joinM {M : Type u → Type u} [_root_.Monad M] [LawfulMonad M]
    (C : Algebra (ofTypeMonad M)) {A B : Type u}
    (f : B → C.A) (g : A → M B) (ma : M A) :
    C.a ((fun a ↦ C.a (f <$> g a : M C.A)) <$> ma : M C.A) =
      C.a (f <$> joinM (g <$> ma) : M C.A) :=
  map_comp_joinM_of_assoc (M := M) C.a ((typeAlgebraAssoc_iff (M := M) C.a).mp C.assoc) f g ma

end TypeMonadAlgebra

section ListMonadAlgebra

private lemma list_joinM_eq_flatten {α : Type u} (xss : List (List α)) :
    joinM xss = xss.flatten :=
  List.flatMap_id

private lemma algebra_eq_of_eq {T : CategoryTheory.Monad (Type u)} {C₁ C₂ : Algebra T}
    (hA : C₁.A = C₂.A) (ha : HEq C₁.a C₂.a) : C₁ = C₂ := by
  rcases C₁ with ⟨A₁, a₁, u₁, as₁⟩
  rcases C₂ with ⟨A₂, a₂, u₂, as₂⟩
  dsimp at hA ha
  subst hA
  cases ha
  rfl

/-- Construct an Eilenberg–Moore algebra of `ofTypeMonad List` from a monoid structure
`inst : Monoid A` via right-folding multiplication starting from `1`. -/
@[expose]
public def listAlgebraOfMonoid {A : Type u} (inst : Monoid A) : Algebra (ofTypeMonad List) :=
  algebraOfTypeMap A (List.foldr (· * ·) 1)
    (fun x ↦ mul_one x)
    (fun xss ↦ by
      rw [list_joinM_eq_flatten]
      have hmul : ∀ (xs : List A) (b : A),
          xs.foldr (· * ·) b = xs.foldr (· * ·) 1 * b := by
        intro xs b
        induction xs with
        | nil => exact (one_mul b).symm
        | cons x xs ih =>
          change x * xs.foldr (· * ·) b = (x * xs.foldr (· * ·) 1) * b
          rw [ih, mul_assoc]
      induction xss with
      | nil => rfl
      | cons xs xss ih =>
        change (xs ++ xss.flatten).foldr (· * ·) 1 =
          xs.foldr (· * ·) 1 * (xss.map (List.foldr (· * ·) 1)).foldr (· * ·) 1
        rw [List.foldr_append, hmul xs (xss.flatten.foldr (· * ·) 1)]
        exact congrArg (xs.foldr (· * ·) 1 * ·) ih)

/-- Carrier of `listAlgebraOfMonoid inst`. -/
@[simp, grind =]
public lemma listAlgebraOfMonoid_A {A : Type u} (inst : Monoid A) :
    (listAlgebraOfMonoid inst).A = A := rfl

/-- Structure morphism of `listAlgebraOfMonoid inst`. -/
@[simp, grind =]
public lemma listAlgebraOfMonoid_a {A : Type u} (inst : Monoid A) :
    (listAlgebraOfMonoid inst).a = ↾(List.foldr inst.mul inst.one) := rfl

private lemma listAlgebra_unit (C : Algebra (ofTypeMonad List)) (z : C.A) :
    C.a [z] = z :=
  (typeAlgebraUnit_iff (M := List) C.a).mp C.unit z

private lemma listAlgebra_assoc (C : Algebra (ofTypeMonad List)) (xss : List (List C.A)) :
    C.a xss.flatten = C.a (xss.map (C.a : List C.A → C.A)) := by
  have h := (typeAlgebraAssoc_iff (M := List) C.a).mp C.assoc xss
  rwa [list_joinM_eq_flatten] at h

/-- Extract a `Monoid` structure on `C.A` from an Eilenberg–Moore algebra
`C : Algebra (ofTypeMonad List)`, with `1 = C.a []` and `x * y = C.a [x, y]`. -/
@[expose, implicit_reducible]
public def monoidOfListAlgebra (C : Algebra (ofTypeMonad List)) : Monoid C.A where
  one := C.a []
  mul x y := C.a [x, y]
  one_mul x := by
    let aFun : List C.A → C.A := C.a
    have hmap : [[], [x]].map aFun = [aFun [], x] :=
      congrArg (fun u ↦ [aFun [], u]) (listAlgebra_unit C x)
    exact (congrArg aFun hmap.symm).trans
      ((listAlgebra_assoc C [[], [x]]).symm.trans (listAlgebra_unit C x))
  mul_one x := by
    let aFun : List C.A → C.A := C.a
    have hmap : [[x], []].map aFun = [x, aFun []] :=
      congrArg (fun u ↦ [u, aFun []]) (listAlgebra_unit C x)
    exact (congrArg aFun hmap.symm).trans
      ((listAlgebra_assoc C [[x], []]).symm.trans (listAlgebra_unit C x))
  mul_assoc x y z := by
    let aFun : List C.A → C.A := C.a
    have hL : [[x, y], [z]].map aFun = [aFun [x, y], z] :=
      congrArg (fun u ↦ [aFun [x, y], u]) (listAlgebra_unit C z)
    have hR : [[x], [y, z]].map aFun = [x, aFun [y, z]] :=
      congrArg (fun u ↦ [u, aFun [y, z]]) (listAlgebra_unit C x)
    have h1 : aFun [aFun [x, y], z] = aFun [x, y, z] :=
      (congrArg aFun hL.symm).trans (listAlgebra_assoc C [[x, y], [z]]).symm
    have h2 : aFun [x, aFun [y, z]] = aFun [x, y, z] :=
      (congrArg aFun hR.symm).trans (listAlgebra_assoc C [[x], [y, z]]).symm
    exact h1.trans h2.symm

private lemma list_foldr_monoidOfListAlgebra (C : Algebra (ofTypeMonad List)) (xs : List C.A) :
    xs.foldr (fun x y ↦ C.a [x, y]) (C.a []) = C.a xs := by
  let aFun : List C.A → C.A := C.a
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change aFun [x, xs.foldr (fun u v ↦ aFun [u, v]) (aFun [])] = aFun (x :: xs)
    rw [ih]
    have hmap : [[x], xs].map aFun = [x, aFun xs] :=
      congrArg (fun u ↦ [u, aFun xs]) (listAlgebra_unit C x)
    have hflat : ([[x], xs] : List (List C.A)).flatten = x :: xs := by simp
    exact (congrArg aFun hmap.symm).trans
      ((listAlgebra_assoc C [[x], xs]).symm.trans (congrArg aFun hflat))

/-- Explicit equivalence between Eilenberg–Moore algebras of `ofTypeMonad List` and types equipped
with a `Monoid` structure. -/
@[expose]
public def listAlgebraEquivMonoid : Algebra (ofTypeMonad List) ≃ Σ A : Type u, Monoid A where
  toFun C := ⟨C.A, monoidOfListAlgebra C⟩
  invFun p := listAlgebraOfMonoid p.2
  left_inv C := by
    refine @algebra_eq_of_eq _ (listAlgebraOfMonoid (monoidOfListAlgebra C)) C rfl ?_
    apply heq_of_eq
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext xs
    exact list_foldr_monoidOfListAlgebra C xs
  right_inv p := by
    rcases p with ⟨A, inst⟩
    refine Sigma.ext rfl (heq_of_eq (Monoid.ext (funext₂ fun x y ↦ ?_)))
    exact congrArg (inst.mul x) (@mul_one A inst.toMulOneClass y)

/-- First projection of `listAlgebraEquivMonoid C`. -/
@[simp, grind =]
public lemma listAlgebraEquivMonoid_apply_fst (C : Algebra (ofTypeMonad List)) :
    (listAlgebraEquivMonoid C).1 = C.A := rfl

/-- Second projection of `listAlgebraEquivMonoid C`. -/
@[simp, grind =]
public lemma listAlgebraEquivMonoid_apply_snd (C : Algebra (ofTypeMonad List)) :
    ((listAlgebraEquivMonoid C).2 : Monoid C.A) = monoidOfListAlgebra C := rfl

/-- Inverse evaluation of `listAlgebraEquivMonoid`. -/
@[simp, grind =]
public lemma listAlgebraEquivMonoid_symm_apply (p : Σ A : Type u, Monoid A) :
    listAlgebraEquivMonoid.symm p = listAlgebraOfMonoid p.2 := rfl

/-- Any multiplicative map `h : A → B` between monoids distributes over
`List.foldr (· * ·) 1` on all nonempty lists. -/
public theorem listFoldr_map_distrib_of_nonempty {A B : Type u} [Monoid A] [Monoid B] (h : A → B)
    (hh : ∀ x y : A, h (x * y) = h x * h y) {xs : List A} (hxs : xs ≠ []) :
    List.foldr (· * ·) 1 (xs.map h) = h (List.foldr (· * ·) 1 xs) := by
  induction xs with
  | nil => exact False.elim (hxs rfl)
  | cons x xs ih =>
    cases xs with
    | nil => simp [mul_one]
    | cons y ys =>
      change h x * List.foldr (· * ·) 1 ((y :: ys).map h) =
        h (x * List.foldr (· * ·) 1 (y :: ys))
      rw [ih (List.cons_ne_nil y ys), ← hh]

end ListMonadAlgebra

section Witnesses

/-- Non-vacuity witness: `(ℕ, max, 0)` defines a canonical Eilenberg–Moore algebra for the `List`
monad. -/
@[expose]
public def natMaxListAlgebra : Algebra (ofTypeMonad List) :=
  let natMaxMonoid : Monoid ℕ :=
    { one := 0
      mul := max
      one_mul := Nat.zero_max
      mul_one := Nat.max_zero
      mul_assoc := Nat.max_assoc
      npow := fun n x ↦ Nat.rec 0 (fun _ acc ↦ max acc x) n
      npow_zero := fun _ ↦ rfl
      npow_succ := fun _ _ ↦ rfl }
  listAlgebraOfMonoid natMaxMonoid

/-- Carrier of `natMaxListAlgebra`. -/
@[simp, grind =]
lemma natMaxListAlgebra_A : natMaxListAlgebra.A = ℕ := rfl

/-- Structure morphism of `natMaxListAlgebra`. -/
@[simp, grind =]
lemma natMaxListAlgebra_a : natMaxListAlgebra.a = (↾(List.foldr max 0) : List ℕ ⟶ ℕ) := rfl

/-- Separation witness: folding `min` with base `0` on `ℕ` does not define an Eilenberg–Moore
algebra for `ofTypeMonad List`, since unit fails on `[1]` (`min 1 0 = 0 ≠ 1`). -/
theorem not_exists_natMinListAlgebra_zero :
    ¬ ∃ C : Algebra (ofTypeMonad List), ∃ hA : C.A = ℕ,
      ∀ xs : List ℕ, hA ▸ C.a (hA.symm ▸ xs) = xs.foldr min 0 := by
  rintro ⟨⟨A, a, hunit, hassoc⟩, hA, hfold⟩
  dsimp at hA
  subst hA
  have h1 : a [1] = 1 := (typeAlgebraUnit_iff (M := List) a).mp hunit 1
  have h2 : a [1] = 0 := hfold [1]
  exact Nat.one_ne_zero (h1.symm.trans h2)

end Witnesses

end CategoryTheory.Monad
