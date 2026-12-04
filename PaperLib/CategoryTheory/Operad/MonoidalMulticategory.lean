module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Planar Multicategories, Algebras, and Iterated Monoidal Tensor Products

This module develops planar (non-symmetric, ordered) colored operads (planar multicategories),
planar multifunctors, multinatural transformations, underlying 1-categories of unary morphisms,
planar operadic algebras, the equivalence `PlanarAlg C D ≌ PlanarMultifunctor C D`, and the
iterated tensor product `tensorList` with its associativity isomorphisms in a monoidal category.

## Main declarations

- `CategoryTheory.PlanarMorFamily`: ordered lists of inner multimorphisms along a target profile,
  together with total input flattening `inputs`, splitting `split`, and levelwise composition
  `compose`.
- `CategoryTheory.PlanarMulticategory`: planar (ordered) multicategories on `C : Type u` with
  list-indexed multimorphisms `Hom : List C → C → Type v`, unary identities `id : Hom [X] X`,
  and simultaneous list-substitution `comp`, satisfying left/right unitality and associativity.
- `CategoryTheory.PlanarMulticategory.congrProfile`,
  `CategoryTheory.PlanarMulticategory.compUnary`: transport along equalities of input lists and
  typed composition of unary multimorphisms.
- `CategoryTheory.PlanarMultifunctor`, `CategoryTheory.PlanarMultinatTrans`,
  `CategoryTheory.PlanarMultifunctor.instCategory`: planar multifunctors and multinatural
  transformations forming the category `PlanarMultifunctor C D`.
- `CategoryTheory.PlanarUnderlyingCat`, `CategoryTheory.PlanarMultifunctor.toFunctor`,
  `CategoryTheory.planarUnderlying2Functor`: underlying 1-category of unary maps `Hom [X] Y` and
  restriction functor.
- `CategoryTheory.PlanarAlg`, `CategoryTheory.PlanarAlg.Hom`,
  `CategoryTheory.PlanarAlg.instCategory`, `CategoryTheory.planarAlgEquivMultifunctor`:
  planar operadic algebras of `C` in `D` and equivalence with `PlanarMultifunctor C D`.
- `CategoryTheory.tensorList`, `CategoryTheory.tensorListConsIso`,
  `CategoryTheory.tensorListAppendIso`: canonical iterated tensor product of an ordered list of
  objects in a monoidal category `C` together with cons and append isomorphisms.

## Axioms

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace CategoryTheory

universe v v₁ v₂ v₃ v₄ u u₁ u₂ u₃ u₄

/-! ### Ordered morphism families for planar substitution -/

section PlanarFamilies

/-- Given a family of multimorphism types `Hom : List C → C → Type v`, an element of
`PlanarMorFamily Hom ys` assigns to each target object `y` in the ordered list `ys` an input list
`xs : List C` together with a multimorphism `Hom xs y`. -/
inductive PlanarMorFamily {C : Type u} (Hom : List C → C → Type v) :
    List C → Type (max u v) where
  | nil : PlanarMorFamily Hom []
  | cons {xs : List C} {y : C} {ys : List C} :
      Hom xs y → PlanarMorFamily Hom ys → PlanarMorFamily Hom (y :: ys)

namespace PlanarMorFamily

/-- Total concatenated input list of a `PlanarMorFamily`. -/
def inputs {C : Type u} {Hom : List C → C → Type v} :
    {ys : List C} → PlanarMorFamily Hom ys → List C
  | [], .nil => []
  | _ :: _, .cons (xs := xs) _ rest => xs ++ rest.inputs

@[simp, grind =] lemma inputs_nil {C : Type u} {Hom : List C → C → Type v} :
    (PlanarMorFamily.nil : PlanarMorFamily Hom []).inputs = [] :=
  rfl

@[simp, grind =] lemma inputs_cons {C : Type u} {Hom : List C → C → Type v}
    {xs : List C} {y : C} {ys : List C} (f : Hom xs y) (rest : PlanarMorFamily Hom ys) :
    (PlanarMorFamily.cons f rest).inputs = xs ++ rest.inputs :=
  rfl

/-- Canonical singleton `PlanarMorFamily` carrying a single multimorphism `f : Hom xs y`. -/
def singleton {C : Type u} {Hom : List C → C → Type v}
    {xs : List C} {y : C} (f : Hom xs y) : PlanarMorFamily Hom [y] :=
  .cons f .nil

/-- Unfolding definition of `PlanarMorFamily.singleton`. -/
lemma singleton_def {C : Type u} {Hom : List C → C → Type v}
    {xs : List C} {y : C} (f : Hom xs y) :
    PlanarMorFamily.singleton f = PlanarMorFamily.cons f PlanarMorFamily.nil :=
  rfl

@[simp, grind =] lemma inputs_singleton {C : Type u} {Hom : List C → C → Type v}
    {xs : List C} {y : C} (f : Hom xs y) :
    (PlanarMorFamily.singleton f).inputs = xs := by
  simp [singleton]

/-- Append two `PlanarMorFamily`s along concatenated target lists `ys₁ ++ ys₂`. -/
def append {C : Type u} {Hom : List C → C → Type v} :
    {ys₁ ys₂ : List C} → PlanarMorFamily Hom ys₁ → PlanarMorFamily Hom ys₂ →
      PlanarMorFamily Hom (ys₁ ++ ys₂)
  | [], _, .nil, q => q
  | _ :: _, _, .cons f p, q => .cons f (p.append q)

@[simp, grind =] lemma append_nil {C : Type u} {Hom : List C → C → Type v}
    {ys₂ : List C} (q : PlanarMorFamily Hom ys₂) :
    (PlanarMorFamily.nil : PlanarMorFamily Hom []).append q = q :=
  rfl

@[simp, grind =] lemma append_cons {C : Type u} {Hom : List C → C → Type v}
    {xs : List C} {y : C} {ys₁ ys₂ : List C} (f : Hom xs y)
    (p : PlanarMorFamily Hom ys₁) (q : PlanarMorFamily Hom ys₂) :
    (PlanarMorFamily.cons f p).append q = PlanarMorFamily.cons f (p.append q) :=
  rfl

@[simp, grind =] lemma inputs_append {C : Type u} {Hom : List C → C → Type v}
    {ys₁ ys₂ : List C} (p : PlanarMorFamily Hom ys₁) (q : PlanarMorFamily Hom ys₂) :
    (p.append q).inputs = p.inputs ++ q.inputs := by
  induction p with
  | nil => rfl
  | cons f p ih => simp [ih, List.append_assoc]

/-- Split a `PlanarMorFamily` over a concatenated target list `ys₁ ++ ys₂` into its prefix and
suffix families. -/
def split {C : Type u} {Hom : List C → C → Type v} :
    {ys₁ ys₂ : List C} → PlanarMorFamily Hom (ys₁ ++ ys₂) →
      PlanarMorFamily Hom ys₁ × PlanarMorFamily Hom ys₂
  | [], _, q => (.nil, q)
  | _ :: ys₁', ys₂, .cons f rest =>
    let ⟨p₁, p₂⟩ := split (ys₁ := ys₁') (ys₂ := ys₂) rest
    (.cons f p₁, p₂)

@[simp] lemma split_nil {C : Type u} {Hom : List C → C → Type v}
    {ys₂ : List C} (q : PlanarMorFamily Hom ([] ++ ys₂)) :
    split (ys₁ := []) (ys₂ := ys₂) q = (.nil, q) :=
  rfl

@[simp] lemma split_cons {C : Type u} {Hom : List C → C → Type v}
    {xs : List C} {y : C} {ys₁ ys₂ : List C}
    (f : Hom xs y) (rest : PlanarMorFamily Hom (ys₁ ++ ys₂)) :
    split (ys₁ := y :: ys₁) (ys₂ := ys₂) (.cons f rest) =
      (.cons f (split (ys₁ := ys₁) (ys₂ := ys₂) rest).1,
        (split (ys₁ := ys₁) (ys₂ := ys₂) rest).2) :=
  rfl

@[simp] lemma split_append {C : Type u} {Hom : List C → C → Type v}
    {ys₁ ys₂ : List C} (p : PlanarMorFamily Hom ys₁) (q : PlanarMorFamily Hom ys₂) :
    split (p.append q) = (p, q) := by
  induction p with
  | nil => rfl
  | cons f p ih => simp [ih]

lemma append_split {C : Type u} {Hom : List C → C → Type v}
    {ys₁ ys₂ : List C} (r : PlanarMorFamily Hom (ys₁ ++ ys₂)) :
    (split r).1.append (split r).2 = r := by
  induction ys₁ with
  | nil => rfl
  | cons y ys₁ ih =>
    cases r with
    | cons f rest => simp [ih]

@[simp, grind =] lemma inputs_split {C : Type u} {Hom : List C → C → Type v}
    {ys₁ ys₂ : List C} (r : PlanarMorFamily Hom (ys₁ ++ ys₂)) :
    (split r).1.inputs ++ (split r).2.inputs = r.inputs := by
  conv_rhs => rw [← append_split r]
  exact (inputs_append _ _).symm

/-- Identity `PlanarMorFamily` assigning `id x` to every entry `x` of `xs`. -/
def ofId {C : Type u} {Hom : List C → C → Type v}
    (id : (X : C) → Hom [X] X) : (xs : List C) → PlanarMorFamily Hom xs
  | [] => .nil
  | x :: xs => .cons (id x) (ofId id xs)

@[simp, grind =] lemma ofId_nil {C : Type u} {Hom : List C → C → Type v}
    (id : (X : C) → Hom [X] X) :
    ofId id [] = .nil :=
  rfl

@[simp, grind =] lemma ofId_cons {C : Type u} {Hom : List C → C → Type v}
    (id : (X : C) → Hom [X] X) (x : C) (xs : List C) :
    ofId id (x :: xs) = .cons (id x) (ofId id xs) :=
  rfl

@[simp, grind =] lemma inputs_ofId {C : Type u} {Hom : List C → C → Type v}
    (id : (X : C) → Hom [X] X) (xs : List C) :
    (ofId id xs).inputs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ofId, ih]

/-- Compose a `PlanarMorFamily Hom zs` with a second-stage `PlanarMorFamily Hom φ.inputs`
entrywise along a substitution function `compFn`. -/
def compose {C : Type u} {Hom : List C → C → Type v}
    (compFn : {ys : List C} → {Z : C} → Hom ys Z → (p : PlanarMorFamily Hom ys) →
      Hom p.inputs Z) :
    {zs : List C} → (φ : PlanarMorFamily Hom zs) → PlanarMorFamily Hom φ.inputs →
      PlanarMorFamily Hom zs
  | [], .nil, .nil => .nil
  | _ :: _, .cons f rest, ψ =>
    let ⟨ψ₁, ψ₂⟩ := split ψ
    .cons (compFn f ψ₁) (compose compFn rest ψ₂)

@[simp] lemma compose_nil {C : Type u} {Hom : List C → C → Type v}
    (compFn : {ys : List C} → {Z : C} → Hom ys Z → (p : PlanarMorFamily Hom ys) →
      Hom p.inputs Z) :
    compose compFn .nil .nil = .nil :=
  rfl

@[simp] lemma compose_cons {C : Type u} {Hom : List C → C → Type v}
    (compFn : {ys : List C} → {Z : C} → Hom ys Z → (p : PlanarMorFamily Hom ys) →
      Hom p.inputs Z)
    {xs : List C} {y : C} {zs : List C}
    (f : Hom xs y) (rest : PlanarMorFamily Hom zs)
    (ψ : PlanarMorFamily Hom (PlanarMorFamily.cons f rest).inputs) :
    compose compFn (.cons f rest) ψ =
      .cons (compFn f (split ψ).1) (compose compFn rest (split ψ).2) :=
  rfl

@[simp] lemma inputs_compose {C : Type u} {Hom : List C → C → Type v}
    (compFn : {ys : List C} → {Z : C} → Hom ys Z → (p : PlanarMorFamily Hom ys) →
      Hom p.inputs Z)
    {zs : List C} (φ : PlanarMorFamily Hom zs) (ψ : PlanarMorFamily Hom φ.inputs) :
    (compose compFn φ ψ).inputs = ψ.inputs := by
  induction φ with
  | nil =>
    cases ψ
    rfl
  | cons f rest ih =>
    simp only [compose, inputs_cons, ih]
    exact inputs_split ψ

/-- Map an object function and multimorphism transformation across a `PlanarMorFamily`. -/
def map {C : Type u₁} {D : Type u₂}
    {HomC : List C → C → Type v₁} {HomD : List D → D → Type v₂}
    (Fobj : C → D)
    (Fmap : {xs : List C} → {y : C} → HomC xs y → HomD (xs.map Fobj) (Fobj y)) :
    {ys : List C} → PlanarMorFamily HomC ys → PlanarMorFamily HomD (ys.map Fobj)
  | [], .nil => .nil
  | _ :: _, .cons f rest => .cons (Fmap f) (rest.map Fobj Fmap)

@[simp, grind =] lemma map_nil {C : Type u₁} {D : Type u₂}
    {HomC : List C → C → Type v₁} {HomD : List D → D → Type v₂}
    (Fobj : C → D)
    (Fmap : {xs : List C} → {y : C} → HomC xs y → HomD (xs.map Fobj) (Fobj y)) :
    (PlanarMorFamily.nil : PlanarMorFamily HomC []).map Fobj Fmap = .nil :=
  rfl

@[simp, grind =] lemma map_cons {C : Type u₁} {D : Type u₂}
    {HomC : List C → C → Type v₁} {HomD : List D → D → Type v₂}
    (Fobj : C → D)
    (Fmap : {xs : List C} → {y : C} → HomC xs y → HomD (xs.map Fobj) (Fobj y))
    {xs : List C} {y : C} {ys : List C}
    (f : HomC xs y) (rest : PlanarMorFamily HomC ys) :
    (PlanarMorFamily.cons f rest).map Fobj Fmap =
      PlanarMorFamily.cons (Fmap f) (rest.map Fobj Fmap) :=
  rfl

@[simp, grind =] lemma inputs_map {C : Type u₁} {D : Type u₂}
    {HomC : List C → C → Type v₁} {HomD : List D → D → Type v₂}
    (Fobj : C → D)
    (Fmap : {xs : List C} → {y : C} → HomC xs y → HomD (xs.map Fobj) (Fobj y))
    {ys : List C} (p : PlanarMorFamily HomC ys) :
    (p.map Fobj Fmap).inputs = p.inputs.map Fobj := by
  induction p with
  | nil => rfl
  | cons f rest ih => simp [ih, List.map_append]

@[simp] lemma map_singleton {C : Type u₁} {D : Type u₂}
    {HomC : List C → C → Type v₁} {HomD : List D → D → Type v₂}
    (Fobj : C → D)
    (Fmap : {xs : List C} → {y : C} → HomC xs y → HomD (xs.map Fobj) (Fobj y))
    {xs : List C} {y : C} (f : HomC xs y) :
    (singleton f).map Fobj Fmap = singleton (Fmap f) := rfl

@[simp] lemma map_ofId {C : Type u₁} {D : Type u₂}
    {HomC : List C → C → Type v₁} {HomD : List D → D → Type v₂}
    (Fobj : C → D)
    (Fmap : {xs : List C} → {y : C} → HomC xs y → HomD (xs.map Fobj) (Fobj y))
    (idC : (X : C) → HomC [X] X) (idD : (Y : D) → HomD [Y] Y)
    (hid : ∀ X, Fmap (idC X) = idD (Fobj X)) (xs : List C) :
    (ofId idC xs).map Fobj Fmap = ofId idD (xs.map Fobj) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [ofId, map, hid]
    exact congrArg (cons (idD (Fobj x))) ih

lemma map_append_heq {C : Type u₁} {D : Type u₂}
    {HomC : List C → C → Type v₁} {HomD : List D → D → Type v₂}
    (Fobj : C → D)
    (Fmap : {xs : List C} → {y : C} → HomC xs y → HomD (xs.map Fobj) (Fobj y))
    {ys₁ ys₂ : List C} (p : PlanarMorFamily HomC ys₁) (q : PlanarMorFamily HomC ys₂) :
    (p.append q).map Fobj Fmap ≍ (p.map Fobj Fmap).append (q.map Fobj Fmap) := by
  induction p with
  | nil => rfl
  | cons f p ih =>
    simp only [append, map]
    have hcons :
        ∀ {l₁ l₂ : List D} (_ : l₁ = l₂) (a : PlanarMorFamily HomD l₁)
          (b : PlanarMorFamily HomD l₂), a ≍ b → cons (Fmap f) a ≍ cons (Fmap f) b := by
      rintro l₁ _ rfl a b hab
      obtain rfl : a = b := eq_of_heq hab
      rfl
    exact hcons List.map_append _ _ ih

end PlanarMorFamily

end PlanarFamilies

/-! ### Planar multicategories, multifunctors, and multinatural transformations -/

/-- A planar (non-symmetric, ordered) multicategory (colored planar operad) on a type of
objects `C : Type u`, with list-indexed multimorphisms `Hom xs Y : Type v`, unary identities
`id X : Hom [X] X`, and planar simultaneous composition `comp`. -/
class PlanarMulticategory (C : Type u) : Type (max u (v + 1)) where
  /-- Multimorphisms from an ordered input list `xs : List C` to target object `Y : C`. -/
  Hom : List C → C → Type v
  /-- Unary identity multimorphism on `[X]`. -/
  id : (X : C) → Hom [X] X
  /-- Simultaneous planar substitution of a family `p : PlanarMorFamily Hom ys` into an outer
  multimorphism `θ : Hom ys Z`, yielding a multimorphism `Hom p.inputs Z`. -/
  comp : {ys : List C} → {Z : C} → Hom ys Z → (p : PlanarMorFamily Hom ys) → Hom p.inputs Z
  /-- Left unitality of planar substitution with `id`. -/
  id_comp : ∀ {xs : List C} {Y : C} (φ : Hom xs Y),
    comp (id Y) (PlanarMorFamily.singleton φ) ≍ φ
  /-- Right unitality of planar substitution with `id`. -/
  comp_id : ∀ {xs : List C} {Y : C} (θ : Hom xs Y),
    comp θ (PlanarMorFamily.ofId id xs) ≍ θ
  /-- Associativity of planar substitution over nested families. -/
  comp_assoc : ∀ {zs : List C} {W : C} (θ : Hom zs W)
    (φ : PlanarMorFamily Hom zs) (ψ : PlanarMorFamily Hom φ.inputs),
    comp (comp θ φ) ψ ≍ comp θ (PlanarMorFamily.compose comp φ ψ)

namespace PlanarMulticategory

variable {C : Type u} [PlanarMulticategory.{v, u} C]

/-- Transport multimorphisms along an equality of input lists `xs₁ = xs₂`. -/
def congrProfile {xs₁ xs₂ : List C} {Y : C} (h : xs₁ = xs₂) :
    Hom xs₁ Y ≃ Hom xs₂ Y :=
  h ▸ .refl _

/-- Unfolding definition of `congrProfile`. -/
lemma congrProfile_def {xs₁ xs₂ : List C} {Y : C} (h : xs₁ = xs₂) :
    congrProfile (Y := Y) h = (h ▸ Equiv.refl (Hom xs₁ Y)) := rfl

@[simp, grind =] lemma congrProfile_rfl {xs : List C} {Y : C} (θ : Hom xs Y) :
    congrProfile (rfl : xs = xs) θ = θ := rfl

lemma congrProfile_apply_self {xs : List C} {Y : C} (h : xs = xs) (θ : Hom xs Y) :
    congrProfile h θ = θ := by
  obtain rfl : h = rfl := Subsingleton.elim _ _; rfl

lemma congrProfile_trans {xs₁ xs₂ xs₃ : List C} {Y : C}
    (h₁ : xs₁ = xs₂) (h₂ : xs₂ = xs₃) (θ : Hom xs₁ Y) :
    congrProfile h₂ (congrProfile h₁ θ) = congrProfile (h₁.trans h₂) θ := by
  subst h₁ h₂; rfl

@[simp] lemma congrProfile_symm_apply {xs₁ xs₂ : List C} {Y : C}
    (h : xs₁ = xs₂) (θ : Hom xs₂ Y) :
    (congrProfile h).symm θ = congrProfile h.symm θ := by
  subst h; rfl

lemma congrProfile_eq_of_heq {xs₁ xs₂ : List C} {Y : C} (h : xs₁ = xs₂)
    (a : Hom xs₁ Y) (b : Hom xs₂ Y) (hab : a ≍ b) :
    congrProfile h a = b := by
  subst h; exact eq_of_heq hab

lemma congrProfile_heq_self {xs₁ xs₂ : List C} {Y : C} (h : xs₁ = xs₂) (a : Hom xs₁ Y) :
    congrProfile h a ≍ a := by
  subst h; rfl

/-- Left unitality of planar substitution stated as a typed equality via `congrProfile`. -/
@[simp] theorem id_comp_eq {xs : List C} {Y : C} (φ : Hom xs Y) :
    congrProfile (PlanarMorFamily.inputs_singleton φ)
      (comp (id Y) (PlanarMorFamily.singleton φ)) = φ :=
  congrProfile_eq_of_heq _ _ _ (id_comp φ)

/-- Right unitality of planar substitution stated as a typed equality via `congrProfile`. -/
@[simp] theorem comp_id_eq {xs : List C} {Y : C} (θ : Hom xs Y) :
    congrProfile (PlanarMorFamily.inputs_ofId id xs)
      (comp θ (PlanarMorFamily.ofId id xs)) = θ :=
  congrProfile_eq_of_heq _ _ _ (comp_id θ)

/-- Compatibility of `comp` with heterogeneous equality of the outer arrow and inner family. -/
lemma comp_heq {ys₁ ys₂ : List C} {Z : C} (hy : ys₁ = ys₂)
    (θ₁ : Hom ys₁ Z) (θ₂ : Hom ys₂ Z) (hθ : θ₁ ≍ θ₂)
    (φ₁ : PlanarMorFamily (Hom (C := C)) ys₁) (φ₂ : PlanarMorFamily (Hom (C := C)) ys₂)
    (hφ : φ₁ ≍ φ₂) :
    comp θ₁ φ₁ ≍ comp θ₂ φ₂ := by
  subst hy
  obtain rfl : θ₁ = θ₂ := eq_of_heq hθ
  obtain rfl : φ₁ = φ₂ := eq_of_heq hφ
  rfl

/-- Evaluating `PlanarMorFamily.compose` on two singleton families. -/
lemma PlanarMorFamily.compose_singleton {C : Type u} {Hom : List C → C → Type v}
    (compFn : {ys : List C} → {Z : C} → Hom ys Z → (p : PlanarMorFamily Hom ys) →
      Hom p.inputs Z)
    {xs : List C} {Y Z : C} (g : Hom [Y] Z) (θ : Hom xs Y) :
    PlanarMorFamily.compose compFn (.singleton g) (.singleton θ) =
      .singleton (compFn g (PlanarMorFamily.singleton θ)) := by
  dsimp [PlanarMorFamily.compose, PlanarMorFamily.singleton, PlanarMorFamily.split]
  rfl

/-- Typed composition of two unary multimorphisms `f : Hom [X] Y` and `g : Hom [Y] Z`. -/
def compUnary {X Y Z : C} (g : Hom [Y] Z) (f : Hom [X] Y) : Hom [X] Z :=
  congrProfile (PlanarMorFamily.inputs_singleton f) (comp g (.singleton f))

/-- Unfolding definition of `compUnary`. -/
lemma compUnary_def {X Y Z : C} (g : Hom [Y] Z) (f : Hom [X] Y) :
    compUnary g f =
      congrProfile (PlanarMorFamily.inputs_singleton f) (comp g (.singleton f)) :=
  rfl

lemma compUnary_heq {X Y Z : C} (g : Hom [Y] Z) (f : Hom [X] Y) :
    compUnary g f ≍ comp g (.singleton f) :=
  congrProfile_heq_self (C := C) _ _

@[simp] lemma id_compUnary {X Y : C} (f : Hom [X] Y) :
    compUnary (id Y) f = f :=
  congrProfile_eq_of_heq (C := C) _ _ _ (id_comp f)

@[simp] lemma compUnary_id {X Y : C} (f : Hom [X] Y) :
    compUnary f (id X) = f :=
  congrProfile_eq_of_heq (C := C) _ _ _ (comp_id f)

/-- Associativity of postcomposing a multimorphism `θ : Hom xs Y` with two unary multimorphisms
`g : Hom [Y] Z` and `h : Hom [Z] W`. -/
theorem unary_postcomp_assoc {xs : List C} {Y Z W : C}
    (θ : Hom xs Y) (g : Hom [Y] Z) (h : Hom [Z] W) :
    congrProfile (PlanarMorFamily.inputs_singleton θ)
      (comp (compUnary h g) (.singleton θ)) =
    congrProfile (PlanarMorFamily.inputs_singleton θ)
      (comp h (.singleton (congrProfile (PlanarMorFamily.inputs_singleton θ)
        (comp g (.singleton θ))))) := by
  refine congrProfile_eq_of_heq (C := C) _ _ _ ?_
  have hL : comp (compUnary h g) (.singleton θ) ≍ comp (comp h (.singleton g)) (.singleton θ) :=
    comp_heq (C := C) (PlanarMorFamily.inputs_singleton g) _ _
      (compUnary_heq h g) _ _ .rfl
  have hA := comp_assoc h (.singleton g) (.singleton θ)
  have hsing :
      ∀ {u₁ u₂ : List C} (_ : u₁ = u₂) (a : Hom u₁ Z) (b : Hom u₂ Z), a ≍ b →
        PlanarMorFamily.singleton a ≍ PlanarMorFamily.singleton b := by
    rintro u₁ _ rfl a b hab; obtain rfl : a = b := eq_of_heq hab; rfl
  have hcomp :
      PlanarMorFamily.compose (C := C) comp (PlanarMorFamily.singleton g)
        (PlanarMorFamily.singleton θ) ≍
      PlanarMorFamily.singleton
        (congrProfile (PlanarMorFamily.inputs_singleton θ) (comp g (.singleton θ))) := by
    rw [PlanarMorFamily.compose_singleton]
    exact hsing (PlanarMorFamily.inputs_singleton θ) _ _
      (congrProfile_heq_self (C := C) (PlanarMorFamily.inputs_singleton θ)
        (comp g (.singleton θ))).symm
  have hR :=
    congrProfile_heq_self (C := C) (PlanarMorFamily.inputs_singleton θ)
      (comp h (.singleton (congrProfile (PlanarMorFamily.inputs_singleton θ)
        (comp g (.singleton θ)))))
  exact hL.trans (hA.trans ((comp_heq (C := C) rfl h h .rfl _ _ hcomp).trans hR.symm))

/-- Associativity of typed unary composition `compUnary` in a planar multicategory. -/
theorem compUnary_assoc {X Y Z W : C} (h : Hom [Z] W) (g : Hom [Y] Z) (f : Hom [X] Y) :
    compUnary (compUnary h g) f = compUnary h (compUnary g f) :=
  unary_postcomp_assoc f g h

end PlanarMulticategory

open PlanarMulticategory (Hom congrProfile congrProfile_rfl congrProfile_apply_self
  congrProfile_trans congrProfile_eq_of_heq congrProfile_heq_self compUnary compUnary_heq
  id_compUnary compUnary_id unary_postcomp_assoc compUnary_assoc)

/-- A planar multifunctor between planar multicategories `C` and `D`, preserving unary identities
and simultaneous planar substitution. -/
structure PlanarMultifunctor (C : Type u₁) [PlanarMulticategory.{v₁, u₁} C]
    (D : Type u₂) [PlanarMulticategory.{v₂, u₂} D] where
  /-- Action of the planar multifunctor on objects. -/
  obj : C → D
  /-- Action of the planar multifunctor on multimorphisms. -/
  map : {xs : List C} → {Y : C} → Hom xs Y → Hom (xs.map obj) (obj Y)
  /-- Preservation of unary identity multimorphisms. -/
  map_id : ∀ (X : C), map (PlanarMulticategory.id X) = PlanarMulticategory.id (obj X)
  /-- Preservation of simultaneous planar substitution. -/
  map_comp : ∀ {ys : List C} {Z : C} (θ : Hom ys Z) (p : PlanarMorFamily (Hom (C := C)) ys),
    map (PlanarMulticategory.comp θ p) ≍
      PlanarMulticategory.comp (map θ) (p.map obj map)

attribute [simp, grind =] PlanarMultifunctor.map_id

namespace PlanarMultifunctor

private lemma cast_heq_self {C : Type u} [PlanarMulticategory.{v, u} C]
    {xs₁ xs₂ : List C} {Y : C} (h : xs₁ = xs₂) (a : Hom xs₁ Y) :
    (h ▸ a : Hom xs₂ Y) ≍ a := by
  subst h; rfl

private lemma family_cons_heq {C : Type u} {Hom : List C → C → Type v}
    {l₁ l₂ : List C} (hl : l₁ = l₂) (a : PlanarMorFamily Hom l₁) (b : PlanarMorFamily Hom l₂)
    (hab : a ≍ b) {u₁ u₂ : List C} (hu : u₁ = u₂) {y : C} (f₁ : Hom u₁ y) (f₂ : Hom u₂ y)
    (hf : f₁ ≍ f₂) :
    PlanarMorFamily.cons f₁ a ≍ PlanarMorFamily.cons f₂ b := by
  subst hl hu
  obtain rfl : a = b := eq_of_heq hab
  obtain rfl : f₁ = f₂ := eq_of_heq hf
  rfl

/-- Typed equality form of `PlanarMultifunctor.map_comp` using `congrProfile`. -/
lemma map_comp_eq {C : Type u₁} [PlanarMulticategory.{v₁, u₁} C]
    {D : Type u₂} [PlanarMulticategory.{v₂, u₂} D]
    (F : PlanarMultifunctor C D) {ys : List C} {Z : C}
    (θ : Hom ys Z) (p : PlanarMorFamily (Hom (C := C)) ys) :
    F.map (PlanarMulticategory.comp θ p) =
      congrProfile (PlanarMorFamily.inputs_map F.obj F.map p)
        (PlanarMulticategory.comp (F.map θ) (p.map F.obj F.map)) :=
  (congrProfile_eq_of_heq (C := D) (PlanarMorFamily.inputs_map F.obj F.map p) _ _
    (F.map_comp θ p).symm).symm

/-- A planar multifunctor preserves `compUnary`. -/
lemma map_compUnary {C : Type u₁} [PlanarMulticategory.{v₁, u₁} C]
    {D : Type u₂} [PlanarMulticategory.{v₂, u₂} D]
    (F : PlanarMultifunctor C D) {X Y Z : C} (g : Hom [Y] Z) (f : Hom [X] Y) :
    F.map (compUnary g f) = compUnary (F.map g) (F.map f) := by
  refine congrProfile_eq_of_heq (C := D) (PlanarMorFamily.inputs_singleton (F.map f)) _ _ ?_
  have h1 : F.map (compUnary g f) ≍ F.map (PlanarMulticategory.comp g (.singleton f)) := by
    have hF : ∀ {u₁ u₂ : List C} (_ : u₁ = u₂) (a₁ : Hom u₁ Z) (a₂ : Hom u₂ Z),
        a₁ ≍ a₂ → F.map a₁ ≍ F.map a₂ := by
      rintro u₁ _ rfl a₁ a₂ ha; obtain rfl : a₁ = a₂ := eq_of_heq ha; rfl
    exact hF (PlanarMorFamily.inputs_singleton f) _ _ (compUnary_heq g f)
  exact h1.trans (F.map_comp g (.singleton f))

/-- The identity planar multifunctor on `C`. -/
def id (C : Type u₁) [PlanarMulticategory.{v₁, u₁} C] :
    PlanarMultifunctor C C where
  obj X := X
  map θ := (List.map_id _).symm ▸ θ
  map_id _ := rfl
  map_comp {ys Z} θ p := by
    have hmap : ∀ {xs : List C} {Y : C} (f : Hom xs Y),
        ((List.map_id xs).symm ▸ f : Hom (xs.map (fun x ↦ x)) Y) ≍ f :=
      fun f ↦ cast_heq_self (C := C) _ f
    have hp : ∀ {zs : List C} (q : PlanarMorFamily (Hom (C := C)) zs),
        (q.map (fun x ↦ x) (fun {xs _} f ↦ (List.map_id xs).symm ▸ f) :
          PlanarMorFamily (Hom (C := C)) (zs.map (fun x ↦ x))) ≍ q := by
      intro zs q
      induction q with
      | nil => rfl
      | @cons xs y zs' f rest ih =>
        exact family_cons_heq (Hom := Hom (C := C)) (List.map_id zs') _ _ ih
          (List.map_id xs) ((List.map_id xs).symm ▸ f) f (hmap f)
    exact (hmap (PlanarMulticategory.comp θ p)).trans
      (PlanarMulticategory.comp_heq (C := C) (List.map_id ys) _ _ (hmap θ) _ _ (hp p)).symm

/-- Object-map characterization of `PlanarMultifunctor.id C`. -/
lemma id_def (C : Type u₁) [PlanarMulticategory.{v₁, u₁} C] :
    (PlanarMultifunctor.id C).obj = _root_.id := rfl

@[simp, grind =] lemma id_obj (C : Type u₁) [PlanarMulticategory.{v₁, u₁} C] (X : C) :
    (PlanarMultifunctor.id C).obj X = X := rfl

@[simp, grind =] lemma id_map (C : Type u₁) [PlanarMulticategory.{v₁, u₁} C]
    {xs : List C} {Y : C} (θ : Hom xs Y) :
    (PlanarMultifunctor.id C).map θ = (List.map_id xs).symm ▸ θ := rfl

section Basic

variable {C : Type u₁} [PlanarMulticategory.{v₁, u₁} C]
  {D : Type u₂} [PlanarMulticategory.{v₂, u₂} D]
  {E : Type u₃} [PlanarMulticategory.{v₃, u₃} E]
  {K : Type u₄} [PlanarMulticategory.{v₄, u₄} K]

/-- Extensionality for planar multifunctors with equal object maps and heterogeneously equal
multimorphism maps. -/
theorem ext {F G : PlanarMultifunctor C D} (h_obj : ∀ X, F.obj X = G.obj X)
    (h_map : ∀ {xs : List C} {Y : C} (θ : Hom xs Y), F.map θ ≍ G.map θ) : F = G := by
  rcases F with ⟨objF, mapF, _, _⟩
  rcases G with ⟨objG, mapG, _, _⟩
  obtain rfl : objF = objG := funext h_obj
  simp only [mk.injEq, true_and]
  apply heq_of_eq
  funext xs Y θ
  exact eq_of_heq (h_map θ)

private lemma map_map_family_heq (F : PlanarMultifunctor C D) (G : PlanarMultifunctor D E)
    {ys : List C} (p : PlanarMorFamily (Hom (C := C)) ys) :
    ((p.map F.obj F.map).map G.obj G.map :
        PlanarMorFamily (Hom (C := E)) ((ys.map F.obj).map G.obj)) ≍
      (p.map (G.obj ∘ F.obj)
        (fun {xs _} θ ↦ (List.map_map (l := xs) (g := G.obj) (f := F.obj)).symm ▸ G.map (F.map θ)) :
          PlanarMorFamily (Hom (C := E)) (ys.map (G.obj ∘ F.obj))) := by
  induction p with
  | nil => rfl
  | @cons xs y ys' f rest ih =>
    simp only [PlanarMorFamily.map]
    exact family_cons_heq (Hom := Hom (C := E)) List.map_map _ _ ih List.map_map _ _
      (cast_heq_self (C := E) _ _).symm

/-- Composition of planar multifunctors `F : PlanarMultifunctor C D` and
`G : PlanarMultifunctor D E`. -/
def comp (F : PlanarMultifunctor C D) (G : PlanarMultifunctor D E) :
    PlanarMultifunctor C E where
  obj X := G.obj (F.obj X)
  map {xs Y} θ := (List.map_map (l := xs) (g := G.obj) (f := F.obj)).symm ▸ G.map (F.map θ)
  map_id X := by simp
  map_comp {ys Z} θ p := by
    have hcast := cast_heq_self (C := E)
      (List.map_map (l := p.inputs) (g := G.obj) (f := F.obj))
      (G.map (F.map (PlanarMulticategory.comp θ p)))
    have hG :
        ∀ {u₁ u₂ : List D} (_ : u₁ = u₂) (a₁ : Hom u₁ (F.obj Z)) (a₂ : Hom u₂ (F.obj Z)),
          a₁ ≍ a₂ → G.map a₁ ≍ G.map a₂ := by
      rintro u₁ _ rfl a₁ a₂ ha; obtain rfl : a₁ = a₂ := eq_of_heq ha; rfl
    have h1 := hG (PlanarMorFamily.inputs_map F.obj F.map p).symm _ _ (F.map_comp θ p)
    have h2 := G.map_comp (F.map θ) (p.map F.obj F.map)
    have hθ := (cast_heq_self (C := E)
      (List.map_map (l := ys) (g := G.obj) (f := F.obj)) (G.map (F.map θ))).symm
    have h3 := PlanarMulticategory.comp_heq (C := E)
      (List.map_map (l := ys) (g := G.obj) (f := F.obj)) _ _ hθ _ _
      (map_map_family_heq F G p)
    exact hcast.trans (h1.trans (h2.trans h3))

/-- Object-map characterization of `F.comp G`. -/
lemma comp_def (F : PlanarMultifunctor C D) (G : PlanarMultifunctor D E) :
    (F.comp G).obj = G.obj ∘ F.obj := rfl

@[simp, grind =] lemma comp_obj (F : PlanarMultifunctor C D) (G : PlanarMultifunctor D E) (X : C) :
    (F.comp G).obj X = G.obj (F.obj X) := rfl

@[simp, grind =] lemma comp_map (F : PlanarMultifunctor C D) (G : PlanarMultifunctor D E)
    {xs : List C} {Y : C} (θ : Hom xs Y) :
    (F.comp G).map θ =
      (List.map_map (l := xs) (g := G.obj) (f := F.obj)).symm ▸ G.map (F.map θ) := rfl

/-- Left identity law for composition of planar multifunctors. -/
@[simp, grind =] theorem id_comp (F : PlanarMultifunctor C D) :
    (PlanarMultifunctor.id C).comp F = F := by
  refine ext (fun _ ↦ rfl) fun {xs Y} θ ↦ ?_
  dsimp only [comp, PlanarMultifunctor.id]
  refine (cast_heq_self (C := D) _ _).trans ?_
  have hF :
      ∀ {u₁ u₂ : List C} (_ : u₁ = u₂) (a₁ : Hom u₁ Y) (a₂ : Hom u₂ Y),
        a₁ ≍ a₂ → F.map a₁ ≍ F.map a₂ := by
    rintro u₁ _ rfl a₁ a₂ ha; obtain rfl : a₁ = a₂ := eq_of_heq ha; rfl
  exact hF (List.map_id xs) _ _ (cast_heq_self (C := C) (List.map_id xs).symm θ)

/-- Right identity law for composition of planar multifunctors. -/
@[simp, grind =] theorem comp_id (F : PlanarMultifunctor C D) :
    F.comp (PlanarMultifunctor.id D) = F := by
  refine ext (fun _ ↦ rfl) fun {xs Y} θ ↦ ?_
  dsimp only [comp, PlanarMultifunctor.id]
  exact (cast_heq_self (C := D) _ _).trans (cast_heq_self (C := D) _ _)

/-- Associativity of composition of planar multifunctors. -/
theorem comp_assoc (F : PlanarMultifunctor C D) (G : PlanarMultifunctor D E)
    (H : PlanarMultifunctor E K) :
    (F.comp G).comp H = F.comp (G.comp H) := by
  refine ext (fun _ ↦ rfl) fun {xs Y} θ ↦ ?_
  dsimp only [comp]
  have hH :
      ∀ {u₁ u₂ : List E} (_ : u₁ = u₂) (a₁ : Hom u₁ (G.obj (F.obj Y)))
        (a₂ : Hom u₂ (G.obj (F.obj Y))),
        a₁ ≍ a₂ → H.map a₁ ≍ H.map a₂ := by
    rintro u₁ _ rfl a₁ a₂ ha; obtain rfl : a₁ = a₂ := eq_of_heq ha; rfl
  have hL := cast_heq_self (C := K)
    (List.map_map (l := xs) (g := H.obj) (f := G.obj ∘ F.obj))
    (H.map ((List.map_map (l := xs) (g := G.obj) (f := F.obj)).symm ▸ G.map (F.map θ)))
  have hM := hH (List.map_map (l := xs) (g := G.obj) (f := F.obj)).symm _ _
    (cast_heq_self (C := E) (List.map_map (l := xs) (g := G.obj) (f := F.obj))
      (G.map (F.map θ)))
  have hR1 := (cast_heq_self (C := K)
    (List.map_map (l := List.map F.obj xs) (g := H.obj) (f := G.obj))
    (H.map (G.map (F.map θ)))).symm
  have hR2 := (cast_heq_self (C := K)
    (List.map_map (l := xs) (g := H.obj ∘ G.obj) (f := F.obj))
    ((List.map_map (l := List.map F.obj xs) (g := H.obj) (f := G.obj)) ▸
      H.map (G.map (F.map θ)))).symm
  exact hL.trans (hM.trans (hR1.trans hR2))

end Basic

end PlanarMultifunctor

namespace PlanarMorFamily

/-- Construct a unary `PlanarMorFamily Hom (xs.map G)` from a family of unary arrows
`α : (x : C) → Hom [F x] (G x)`. -/
def ofUnary {C : Type u₁} {D : Type u₂} {Hom : List D → D → Type v}
    (F G : C → D) (α : (x : C) → Hom [F x] (G x)) :
    (xs : List C) → PlanarMorFamily Hom (xs.map G)
  | [] => .nil
  | x :: xs => .cons (α x) (ofUnary F G α xs)

@[simp, grind =] lemma ofUnary_nil {C : Type u₁} {D : Type u₂} {Hom : List D → D → Type v}
    (F G : C → D) (α : (x : C) → Hom [F x] (G x)) :
    ofUnary F G α [] = .nil := rfl

@[simp, grind =] lemma ofUnary_cons {C : Type u₁} {D : Type u₂} {Hom : List D → D → Type v}
    (F G : C → D) (α : (x : C) → Hom [F x] (G x)) (x : C) (xs : List C) :
    ofUnary F G α (x :: xs) = .cons (α x) (ofUnary F G α xs) := rfl

@[simp, grind =] lemma inputs_ofUnary {C : Type u₁} {D : Type u₂} {Hom : List D → D → Type v}
    (F G : C → D) (α : (x : C) → Hom [F x] (G x)) (xs : List C) :
    (ofUnary F G α xs).inputs = xs.map F := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ofUnary, ih]

@[simp] lemma ofUnary_id {C : Type u₁} {D : Type u₂} {Hom : List D → D → Type v}
    (F : C → D) (id : (X : D) → Hom [X] X) (xs : List C) :
    ofUnary F F (fun X ↦ id (F X)) xs = ofId id (xs.map F) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [ofUnary_cons]
    exact congrArg (cons (id (F x))) ih

end PlanarMorFamily

namespace PlanarMulticategory

private def castFamily {C : Type u} {Hom : List C → C → Type v}
    {ys₁ ys₂ : List C} (h : ys₁ = ys₂) (p : PlanarMorFamily Hom ys₁) :
    PlanarMorFamily Hom ys₂ :=
  h ▸ p

private lemma castFamily_heq {C : Type u} {Hom : List C → C → Type v}
    {ys₁ ys₂ : List C} (h : ys₁ = ys₂) (p : PlanarMorFamily Hom ys₁) :
    castFamily h p ≍ p := by
  subst h; rfl

variable {C : Type u} [PlanarMulticategory.{v, u} C]

private lemma compose_ofUnary_heq {A : Type u₁} {F G K : A → C}
    (f : (a : A) → Hom [F a] (G a)) (g : (a : A) → Hom [G a] (K a)) (xs : List A)
    (ψ : PlanarMorFamily (Hom (C := C)) (PlanarMorFamily.ofUnary G K g xs).inputs)
    (hψ : ψ ≍ PlanarMorFamily.ofUnary F G f xs) :
    PlanarMorFamily.compose (C := C) comp (PlanarMorFamily.ofUnary G K g xs) ψ ≍
      PlanarMorFamily.ofUnary F K (fun a ↦ compUnary (g a) (f a)) xs := by
  induction xs with
  | nil =>
    cases ψ
    rfl
  | cons a xs ih =>
    simp only [PlanarMorFamily.ofUnary_cons]
    have hin : (PlanarMorFamily.ofUnary G K g xs).inputs = xs.map G :=
      PlanarMorFamily.inputs_ofUnary G K g xs
    have hsplit :
        ∀ {l₁ l₂ : List C} (_ : l₁ = l₂)
          (r₁ : PlanarMorFamily (Hom (C := C)) ([G a] ++ l₁))
          (r₂ : PlanarMorFamily (Hom (C := C)) ([G a] ++ l₂)), r₁ ≍ r₂ →
          (PlanarMorFamily.split (ys₁ := [G a]) (ys₂ := l₁) r₁).1 ≍
            (PlanarMorFamily.split (ys₁ := [G a]) (ys₂ := l₂) r₂).1 ∧
          (PlanarMorFamily.split (ys₁ := [G a]) (ys₂ := l₁) r₁).2 ≍
            (PlanarMorFamily.split (ys₁ := [G a]) (ys₂ := l₂) r₂).2 := by
      rintro l₁ _ rfl r₁ r₂ hr
      obtain rfl : r₁ = r₂ := eq_of_heq hr
      exact ⟨.rfl, .rfl⟩
    have hs := hsplit hin.symm
      (PlanarMorFamily.cons (f a) (PlanarMorFamily.ofUnary F G f xs)) ψ hψ.symm
    have h1 :
        (PlanarMorFamily.split (ys₁ := [G a]) (ys₂ := xs.map G)
          (PlanarMorFamily.cons (f a) (PlanarMorFamily.ofUnary F G f xs))).1 =
        PlanarMorFamily.singleton (f a) := rfl
    have h2 :
        (PlanarMorFamily.split (ys₁ := [G a]) (ys₂ := xs.map G)
          (PlanarMorFamily.cons (f a) (PlanarMorFamily.ofUnary F G f xs))).2 =
        PlanarMorFamily.ofUnary F G f xs := rfl
    have hin1 : (PlanarMorFamily.split (ys₁ := [G a])
        (ys₂ := (PlanarMorFamily.ofUnary G K g xs).inputs) ψ).1.inputs = [F a] := by
      have : ∀ {u₁ u₂ : List C} (_ : u₁ = u₂)
          (p₁ : PlanarMorFamily (Hom (C := C)) u₁)
          (p₂ : PlanarMorFamily (Hom (C := C)) u₂),
          p₁ ≍ p₂ → p₁.inputs = p₂.inputs := by
        rintro u₁ _ rfl p₁ p₂ hp; obtain rfl : p₁ = p₂ := eq_of_heq hp; rfl
      exact this rfl _ _ (hs.1.symm.trans h1.heq)
    have hhead :
        comp (g a) (PlanarMorFamily.split (ys₁ := [G a])
          (ys₂ := (PlanarMorFamily.ofUnary G K g xs).inputs) ψ).1 ≍
        compUnary (g a) (f a) :=
      (comp_heq (C := C) rfl (g a) (g a) .rfl _ _ (hs.1.symm.trans h1.heq)).trans
        (compUnary_heq (g a) (f a)).symm
    change PlanarMorFamily.cons
      (comp (g a) (PlanarMorFamily.split (ys₁ := [G a])
        (ys₂ := (PlanarMorFamily.ofUnary G K g xs).inputs) ψ).1)
      (PlanarMorFamily.compose (C := C) comp (PlanarMorFamily.ofUnary G K g xs)
        (PlanarMorFamily.split (ys₁ := [G a])
          (ys₂ := (PlanarMorFamily.ofUnary G K g xs).inputs) ψ).2) ≍ _
    exact PlanarMultifunctor.family_cons_heq (Hom := Hom (C := C)) rfl _ _
      (ih _ (hs.2.symm.trans h2.heq)) hin1 _ _ hhead

/-- Associativity of precomposing a multimorphism `θ : Hom (xs.map K) W` with two unary families
along `xs`. -/
theorem unary_precomp_assoc {A : Type u₁} {F G K : A → C} {W : C}
    (f : (a : A) → Hom [F a] (G a)) (g : (a : A) → Hom [G a] (K a))
    (xs : List A) (θ : Hom (xs.map K) W) :
    comp θ (PlanarMorFamily.ofUnary F K (fun a ↦ compUnary (g a) (f a)) xs) ≍
    comp (congrProfile (PlanarMorFamily.inputs_ofUnary G K g xs)
      (comp θ (PlanarMorFamily.ofUnary G K g xs)))
      (PlanarMorFamily.ofUnary F G f xs) := by
  let ψ' : PlanarMorFamily (Hom (C := C)) (PlanarMorFamily.ofUnary G K g xs).inputs :=
    castFamily (PlanarMorFamily.inputs_ofUnary G K g xs).symm (PlanarMorFamily.ofUnary F G f xs)
  have hψ' : ψ' ≍ PlanarMorFamily.ofUnary F G f xs := castFamily_heq _ _
  have h1 :
      comp (congrProfile (PlanarMorFamily.inputs_ofUnary G K g xs)
        (comp θ (PlanarMorFamily.ofUnary G K g xs)))
        (PlanarMorFamily.ofUnary F G f xs) ≍
      comp (comp θ (PlanarMorFamily.ofUnary G K g xs)) ψ' :=
    comp_heq (C := C) (PlanarMorFamily.inputs_ofUnary G K g xs).symm _ _
      (congrProfile_heq_self (C := C) _ _) _ _ hψ'.symm
  have h2 := comp_assoc θ (PlanarMorFamily.ofUnary G K g xs) ψ'
  have h3 := comp_heq (C := C) rfl θ θ .rfl _ _ (compose_ofUnary_heq f g xs ψ' hψ')
  exact (h1.trans (h2.trans h3)).symm

private lemma append_nil_heq {xs : List C} (q : PlanarMorFamily (Hom (C := C)) xs) :
    (q.append (.nil : PlanarMorFamily (Hom (C := C)) []) :
      PlanarMorFamily (Hom (C := C)) (xs ++ [])) ≍ q := by
  induction q with
  | nil => rfl
  | cons f r ih =>
    simp only [PlanarMorFamily.append]
    have hcons :
        ∀ {l₁ l₂ : List C} (_ : l₁ = l₂) (a : PlanarMorFamily (Hom (C := C)) l₁)
          (b : PlanarMorFamily (Hom (C := C)) l₂), a ≍ b →
          PlanarMorFamily.cons f a ≍ PlanarMorFamily.cons f b := by
      rintro l₁ _ rfl a b hab; obtain rfl : a = b := eq_of_heq hab; rfl
    exact hcons (List.append_nil _) _ _ ih

private lemma singleton_heq {u₁ u₂ : List C} (h : u₁ = u₂) {Z : C}
    (a : Hom u₁ Z) (b : Hom u₂ Z) (hab : a ≍ b) :
    PlanarMorFamily.singleton a ≍ PlanarMorFamily.singleton b := by
  subst h; obtain rfl : a = b := eq_of_heq hab; rfl

private lemma compose_singleton_heq {xs : List C} {Z : C} (θ : Hom xs Z)
    (q : PlanarMorFamily (Hom (C := C)) xs)
    (q' : PlanarMorFamily (Hom (C := C)) (PlanarMorFamily.singleton θ).inputs)
    (hq : q' ≍ q) :
    PlanarMorFamily.compose (C := C) comp (.singleton θ) q' ≍
      PlanarMorFamily.singleton (comp θ q) := by
  have hsplit : (PlanarMorFamily.split (ys₁ := xs) (ys₂ := []) q').1 ≍ q := by
    have hq' : q' ≍ (q.append (.nil : PlanarMorFamily (Hom (C := C)) []) :
        PlanarMorFamily (Hom (C := C)) (xs ++ [])) :=
      hq.trans (append_nil_heq q).symm
    have hcongr :
        ∀ {l₁ l₂ : List C} (_ : l₁ = l₂)
          (r₁ : PlanarMorFamily (Hom (C := C)) (xs ++ l₁))
          (r₂ : PlanarMorFamily (Hom (C := C)) (xs ++ l₂)), r₁ ≍ r₂ →
          (PlanarMorFamily.split (ys₁ := xs) (ys₂ := l₁) r₁).1 ≍
            (PlanarMorFamily.split (ys₁ := xs) (ys₂ := l₂) r₂).1 := by
      rintro l₁ _ rfl r₁ r₂ hr; obtain rfl : r₁ = r₂ := eq_of_heq hr; rfl
    have h1 := hcongr rfl q' (q.append (.nil : PlanarMorFamily (Hom (C := C)) [])) hq'
    have h2 : (PlanarMorFamily.split
        (q.append (.nil : PlanarMorFamily (Hom (C := C)) []))).1 = q := by
      rw [PlanarMorFamily.split_append]
    exact h1.trans h2.heq
  have h2 : (PlanarMorFamily.split (ys₁ := xs) (ys₂ := []) q').2 = .nil := by
    cases (PlanarMorFamily.split (ys₁ := xs) (ys₂ := []) q').2; rfl
  have hin : (PlanarMorFamily.split (ys₁ := xs) (ys₂ := []) q').1.inputs = q.inputs := by
    have h := PlanarMorFamily.inputs_split (ys₁ := xs) (ys₂ := []) q'
    rw [h2, PlanarMorFamily.inputs_nil, List.append_nil] at h
    have hq_in : q'.inputs = q.inputs := by
      have : ∀ {l₁ l₂ : List C} (_ : l₁ = l₂) (a : PlanarMorFamily (Hom (C := C)) l₁)
          (b : PlanarMorFamily (Hom (C := C)) l₂), a ≍ b → a.inputs = b.inputs := by
        rintro l₁ _ rfl a b hab; obtain rfl : a = b := eq_of_heq hab; rfl
      exact this (PlanarMorFamily.inputs_singleton θ) q' q hq
    exact h.trans hq_in
  have hcomp_eq :
      PlanarMorFamily.compose (C := C) comp (.singleton θ) q' =
        PlanarMorFamily.singleton
          (comp θ (PlanarMorFamily.split (ys₁ := xs) (ys₂ := []) q').1) := by
    change PlanarMorFamily.cons _
      (PlanarMorFamily.compose (C := C) comp .nil
        (PlanarMorFamily.split (ys₁ := xs) (ys₂ := []) q').2) = _
    generalize (PlanarMorFamily.split (ys₁ := xs) (ys₂ := []) q').2 = s2 at h2 ⊢
    subst h2
    rfl
  rw [hcomp_eq]
  exact singleton_heq hin _ _ (comp_heq (C := C) rfl θ θ .rfl _ _ hsplit)

/-- Interchange of unary postcomposition and unary precomposition around a multimorphism. -/
theorem unary_postcomp_precomp {A : Type u₁} {F G : A → C} {Z W : C}
    (f : (a : A) → Hom [F a] (G a)) (xs : List A)
    (θ : Hom (xs.map G) Z) (h : Hom [Z] W) :
    comp h (.singleton (congrProfile (PlanarMorFamily.inputs_ofUnary F G f xs)
      (comp θ (PlanarMorFamily.ofUnary F G f xs)))) ≍
    comp (congrProfile (PlanarMorFamily.inputs_singleton θ) (comp h (.singleton θ)))
      (PlanarMorFamily.ofUnary F G f xs) := by
  let q' : PlanarMorFamily (Hom (C := C)) (PlanarMorFamily.singleton θ).inputs :=
    castFamily (PlanarMorFamily.inputs_singleton θ).symm (PlanarMorFamily.ofUnary F G f xs)
  have hq' : q' ≍ PlanarMorFamily.ofUnary F G f xs := castFamily_heq _ _
  have hL :
      comp (congrProfile (PlanarMorFamily.inputs_singleton θ) (comp h (.singleton θ)))
        (PlanarMorFamily.ofUnary F G f xs) ≍
      comp (comp h (.singleton θ)) q' :=
    comp_heq (C := C) (PlanarMorFamily.inputs_singleton θ).symm _ _
      (congrProfile_heq_self (C := C) _ _) _ _ hq'.symm
  have hA := comp_assoc h (.singleton θ) q'
  have hcomp := compose_singleton_heq θ (PlanarMorFamily.ofUnary F G f xs) q' hq'
  have hR := comp_heq (C := C) rfl h h .rfl _ _
    (singleton_heq (PlanarMorFamily.inputs_ofUnary F G f xs)
      (comp θ (PlanarMorFamily.ofUnary F G f xs))
      (congrProfile (PlanarMorFamily.inputs_ofUnary F G f xs)
        (comp θ (PlanarMorFamily.ofUnary F G f xs)))
      (congrProfile_heq_self (C := C) (PlanarMorFamily.inputs_ofUnary F G f xs)
        (comp θ (PlanarMorFamily.ofUnary F G f xs))).symm)
  exact hR.symm.trans (hL.trans (hA.trans (comp_heq (C := C) rfl h h .rfl _ _ hcomp))).symm

end PlanarMulticategory

open PlanarMulticategory (Hom congrProfile congrProfile_rfl congrProfile_apply_self
  congrProfile_trans congrProfile_eq_of_heq congrProfile_heq_self compUnary compUnary_heq
  id_compUnary compUnary_id unary_postcomp_assoc compUnary_assoc
  unary_precomp_assoc unary_postcomp_precomp)

/-- A planar multinatural transformation between planar multifunctors
`F, G : PlanarMultifunctor C D` assigns a unary multimorphism `app X : Hom [F.obj X] (G.obj X)`
for each object `X : C` such that postcomposition with `app Y` agrees with precomposition with
the family of components `app x` along every multimorphism `θ : Hom xs Y`. -/
@[ext] structure PlanarMultinatTrans {C : Type u₁} [PlanarMulticategory.{v₁, u₁} C]
    {D : Type u₂} [PlanarMulticategory.{v₂, u₂} D] (F G : PlanarMultifunctor C D) :
    Type (max u₁ v₂) where
  /-- Component unary multimorphisms indexed by objects `X : C`. -/
  app : (X : C) → Hom [F.obj X] (G.obj X)
  /-- Multinaturality square for every multimorphism `θ : Hom xs Y`. -/
  naturality : ∀ {xs : List C} {Y : C} (θ : Hom xs Y),
    PlanarMulticategory.comp (app Y) (.singleton (F.map θ)) ≍
      PlanarMulticategory.comp (G.map θ) (PlanarMorFamily.ofUnary F.obj G.obj app xs)

namespace PlanarMultifunctor

section Category

variable {C : Type u₁} [PlanarMulticategory.{v₁, u₁} C]
  {D : Type u₂} [PlanarMulticategory.{v₂, u₂} D]

private lemma singleton_heq_D {u₁ u₂ : List D} {Z : D}
    (a : Hom u₁ Z) (b : Hom u₂ Z) (h : u₁ = u₂) (hab : a ≍ b) :
    PlanarMorFamily.singleton a ≍ PlanarMorFamily.singleton b := by
  subst h; obtain rfl : a = b := eq_of_heq hab; rfl

/-- Category structure on `PlanarMultifunctor C D` with morphisms `PlanarMultinatTrans F G`. -/
instance instCategory : Category.{max u₁ v₂} (PlanarMultifunctor C D) where
  Hom := PlanarMultinatTrans
  id F :=
    { app := fun X ↦ PlanarMulticategory.id (F.obj X)
      naturality := fun {xs Y} θ ↦
        (PlanarMulticategory.id_comp (F.map θ)).trans <|
          (PlanarMulticategory.comp_id (F.map θ)).symm.trans <|
            PlanarMulticategory.comp_heq (C := D) rfl (F.map θ) (F.map θ) .rfl _ _
              (PlanarMorFamily.ofUnary_id F.obj (PlanarMulticategory.id (C := D)) xs).symm.heq }
  comp {F G H} η ζ :=
    { app := fun X ↦ compUnary (ζ.app X) (η.app X)
      naturality := fun {xs Y} θ ↦ by
        have h1 :
            PlanarMulticategory.comp (compUnary (ζ.app Y) (η.app Y))
              (PlanarMorFamily.singleton (F.map θ)) ≍
            PlanarMulticategory.comp
              (PlanarMulticategory.comp (ζ.app Y) (PlanarMorFamily.singleton (η.app Y)))
              (PlanarMorFamily.singleton (F.map θ)) :=
          PlanarMulticategory.comp_heq (C := D)
            (PlanarMorFamily.inputs_singleton (η.app Y)) _ _
            (compUnary_heq (ζ.app Y) (η.app Y)) _ _ .rfl
        have h2 := PlanarMulticategory.comp_assoc (ζ.app Y) (.singleton (η.app Y))
          (.singleton (F.map θ))
        have h3 :
            PlanarMulticategory.comp (ζ.app Y)
              (PlanarMorFamily.compose (C := D) PlanarMulticategory.comp
                (PlanarMorFamily.singleton (η.app Y))
                (PlanarMorFamily.singleton (F.map θ))) ≍
            PlanarMulticategory.comp (ζ.app Y)
              (PlanarMorFamily.singleton
                (congrProfile (PlanarMorFamily.inputs_ofUnary F.obj G.obj η.app xs)
                  (PlanarMulticategory.comp (G.map θ)
                    (PlanarMorFamily.ofUnary F.obj G.obj η.app xs)))) :=
          PlanarMulticategory.comp_heq (C := D)
            rfl (ζ.app Y) (ζ.app Y) .rfl _ _
            (singleton_heq_D
              (PlanarMulticategory.comp (η.app Y) (.singleton (F.map θ)))
              (congrProfile (PlanarMorFamily.inputs_ofUnary F.obj G.obj η.app xs)
                (PlanarMulticategory.comp (G.map θ)
                  (PlanarMorFamily.ofUnary F.obj G.obj η.app xs)))
              (PlanarMorFamily.inputs_singleton (F.map θ))
              ((η.naturality θ).trans
                (congrProfile_heq_self (C := D)
                  (PlanarMorFamily.inputs_ofUnary F.obj G.obj η.app xs) _).symm))
        have h4 := unary_postcomp_precomp η.app xs (G.map θ) (ζ.app Y)
        have h5 :
            PlanarMulticategory.comp
              (congrProfile (PlanarMorFamily.inputs_singleton (G.map θ))
                (PlanarMulticategory.comp (ζ.app Y) (.singleton (G.map θ))))
              (PlanarMorFamily.ofUnary F.obj G.obj η.app xs) ≍
            PlanarMulticategory.comp
              (congrProfile (PlanarMorFamily.inputs_ofUnary G.obj H.obj ζ.app xs)
                (PlanarMulticategory.comp (H.map θ)
                  (PlanarMorFamily.ofUnary G.obj H.obj ζ.app xs)))
              (PlanarMorFamily.ofUnary F.obj G.obj η.app xs) :=
          PlanarMulticategory.comp_heq (C := D)
            rfl _ _
            (((congrProfile_heq_self (C := D) _ _).trans (ζ.naturality θ)).trans
              (congrProfile_heq_self (C := D)
                (PlanarMorFamily.inputs_ofUnary G.obj H.obj ζ.app xs) _).symm)
            (PlanarMorFamily.ofUnary F.obj G.obj η.app xs)
            (PlanarMorFamily.ofUnary F.obj G.obj η.app xs) .rfl
        have h6 := (unary_precomp_assoc η.app ζ.app xs (H.map θ)).symm
        exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6)))) }
  id_comp {F G} η := by
    refine PlanarMultinatTrans.ext (funext fun X ↦ ?_)
    exact compUnary_id (η.app X)
  comp_id {F G} η := by
    refine PlanarMultinatTrans.ext (funext fun X ↦ ?_)
    exact id_compUnary (η.app X)
  assoc {F G H K} η₁ η₂ η₃ := by
    refine PlanarMultinatTrans.ext (funext fun X ↦ ?_)
    exact (compUnary_assoc (η₃.app X) (η₂.app X) (η₁.app X)).symm

/-- Extensionality for morphisms in `PlanarMultifunctor C D` by componentwise equality. -/
@[ext] lemma hom_ext {F G : PlanarMultifunctor C D} {η ζ : F ⟶ G}
    (h : ∀ X, (η : PlanarMultinatTrans F G).app X = (ζ : PlanarMultinatTrans F G).app X) :
    η = ζ :=
  PlanarMultinatTrans.ext (funext h)

@[simp, grind =] lemma id_app (F : PlanarMultifunctor C D) (X : C) :
    ((𝟙 F : F ⟶ F) : PlanarMultinatTrans F F).app X = PlanarMulticategory.id (F.obj X) :=
  rfl

@[simp, grind =] lemma comp_app {F G H : PlanarMultifunctor C D}
    (η : F ⟶ G) (ζ : G ⟶ H) (X : C) :
    ((η ≫ ζ : F ⟶ H) : PlanarMultinatTrans F H).app X =
      compUnary ((ζ : PlanarMultinatTrans G H).app X)
        ((η : PlanarMultinatTrans F G).app X) :=
  rfl

end Category

end PlanarMultifunctor

/-! ### Underlying ordinary category and planar algebras -/

/-- Object wrapper for the underlying ordinary category of unary multimorphisms `Hom [X] Y` in
a planar multicategory `C`. -/
@[ext] structure PlanarUnderlyingCat (C : Type u) : Type u where
  /-- The underlying object in `C`. -/
  as : C

namespace PlanarUnderlyingCat

variable {C : Type u} [PlanarMulticategory.{v, u} C]

/-- Category structure on `PlanarUnderlyingCat C` formed by unary multimorphisms `Hom [X] Y`. -/
instance instCategory : Category.{v, u} (PlanarUnderlyingCat C) where
  Hom X Y := Hom [X.as] Y.as
  id X := PlanarMulticategory.id X.as
  comp f g := compUnary g f
  id_comp f := compUnary_id f
  comp_id f := id_compUnary f
  assoc f g h := (compUnary_assoc h g f).symm

/-- Definition of morphisms in `PlanarUnderlyingCat C` as unary multimorphisms. -/
lemma hom_def (X Y : PlanarUnderlyingCat C) : (X ⟶ Y) = Hom [X.as] Y.as := rfl

/-- Definition of the identity morphism in `PlanarUnderlyingCat C`. -/
lemma id_def (X : PlanarUnderlyingCat C) : 𝟙 X = PlanarMulticategory.id X.as := rfl

/-- Definition of morphism composition in `PlanarUnderlyingCat C`. -/
lemma comp_def {X Y Z : PlanarUnderlyingCat C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = compUnary g f := rfl

end PlanarUnderlyingCat

section PlanarRestriction

variable {C : Type u₁} [PlanarMulticategory.{v₁, u₁} C]
  {D : Type u₂} [PlanarMulticategory.{v₂, u₂} D]
  {E : Type u₃} [PlanarMulticategory.{v₃, u₃} E]

/-- Restriction of a planar multifunctor `F : PlanarMultifunctor C D` to an ordinary functor
`PlanarUnderlyingCat C ⥤ PlanarUnderlyingCat D` on unary multimorphisms. -/
def PlanarMultifunctor.toFunctor (F : PlanarMultifunctor C D) :
    PlanarUnderlyingCat C ⥤ PlanarUnderlyingCat D where
  obj X := ⟨F.obj X.as⟩
  map f := F.map f
  map_id X := F.map_id X.as
  map_comp f g := F.map_compUnary g f

/-- Object-map characterization of `F.toFunctor`. -/
lemma PlanarMultifunctor.toFunctor_def (F : PlanarMultifunctor C D) :
    F.toFunctor.obj = fun X ↦ ⟨F.obj X.as⟩ := rfl

@[simp, grind =] lemma PlanarMultifunctor.toFunctor_obj (F : PlanarMultifunctor C D)
    (X : PlanarUnderlyingCat C) :
    F.toFunctor.obj X = ⟨F.obj X.as⟩ := rfl

@[simp, grind =] lemma PlanarMultifunctor.toFunctor_map (F : PlanarMultifunctor C D)
    {X Y : PlanarUnderlyingCat C} (f : X ⟶ Y) :
    F.toFunctor.map f = F.map f := rfl

/-- Restriction functor
`PlanarMultifunctor C D ⥤ (PlanarUnderlyingCat C ⥤ PlanarUnderlyingCat D)`. -/
def planarUnderlying2Functor (C : Type u₁) [PlanarMulticategory.{v₁, u₁} C]
    (D : Type u₂) [PlanarMulticategory.{v₂, u₂} D] :
    PlanarMultifunctor C D ⥤ (PlanarUnderlyingCat C ⥤ PlanarUnderlyingCat D) where
  obj F := F.toFunctor
  map {_ _} η :=
    { app := fun X ↦ (η : PlanarMultinatTrans _ _).app X.as
      naturality := fun {X _} f ↦
        congrProfile_eq_of_heq (C := D) _ _ _
          ((η : PlanarMultinatTrans _ _).naturality f) }

/-- Object-map characterization of `planarUnderlying2Functor C D`. -/
lemma planarUnderlying2Functor_def (C : Type u₁) [PlanarMulticategory.{v₁, u₁} C]
    (D : Type u₂) [PlanarMulticategory.{v₂, u₂} D] :
    (planarUnderlying2Functor C D).obj = PlanarMultifunctor.toFunctor := rfl

@[simp, grind =] lemma planarUnderlying2Functor_obj (C : Type u₁) [PlanarMulticategory.{v₁, u₁} C]
    (D : Type u₂) [PlanarMulticategory.{v₂, u₂} D] (F : PlanarMultifunctor C D) :
    (planarUnderlying2Functor C D).obj F = F.toFunctor := rfl

@[simp, grind =] lemma planarUnderlying2Functor_map_app
    (C : Type u₁) [PlanarMulticategory.{v₁, u₁} C]
    (D : Type u₂) [PlanarMulticategory.{v₂, u₂} D] {F G : PlanarMultifunctor C D}
    (η : F ⟶ G) (X : PlanarUnderlyingCat C) :
    ((planarUnderlying2Functor C D).map η).app X =
      (η : PlanarMultinatTrans F G).app X.as :=
  rfl

end PlanarRestriction

/-- A planar `C`-algebra valued in a planar multicategory `D` (concretely, an interpretation of
every color `X : C` as an object `carrier X : D` and every multimorphism `θ : Hom xs Y` as an
operation `act θ : Hom (xs.map carrier) (carrier Y)` respecting identities and substitution). -/
structure PlanarAlg (C : Type u₁) [PlanarMulticategory.{v₁, u₁} C]
    (D : Type u₂) [PlanarMulticategory.{v₂, u₂} D] where
  /-- Carrier object in `D` assigned to each color `X : C`. -/
  carrier : C → D
  /-- Operation in `D` interpreting each multimorphism `θ : Hom xs Y`. -/
  act : {xs : List C} → {Y : C} → Hom xs Y → Hom (xs.map carrier) (carrier Y)
  /-- Preservation of unary identities. -/
  act_id : ∀ (X : C), act (PlanarMulticategory.id X) = PlanarMulticategory.id (carrier X)
  /-- Preservation of simultaneous planar substitution. -/
  act_comp : ∀ {ys : List C} {Z : C} (θ : Hom ys Z) (p : PlanarMorFamily (Hom (C := C)) ys),
    act (PlanarMulticategory.comp θ p) ≍
      PlanarMulticategory.comp (act θ) (p.map carrier act)

attribute [simp, grind =] PlanarAlg.act_id

namespace PlanarAlg

section Category

variable {C : Type u₁} [PlanarMulticategory.{v₁, u₁} C]
  {D : Type u₂} [PlanarMulticategory.{v₂, u₂} D]

/-- A morphism of planar `C`-algebras in `D`. -/
@[ext] structure Hom (A B : PlanarAlg C D) : Type (max u₁ v₂) where
  /-- Underlying family of unary morphisms in `D`. -/
  hom : (X : C) → PlanarMulticategory.Hom [A.carrier X] (B.carrier X)
  /-- Compatibility with all multimorphism operations. -/
  comm : ∀ {xs : List C} {Y : C} (θ : PlanarMulticategory.Hom xs Y),
    PlanarMulticategory.comp (hom Y) (.singleton (A.act θ)) ≍
      PlanarMulticategory.comp (B.act θ) (PlanarMorFamily.ofUnary A.carrier B.carrier hom xs)

/-- Convert a `PlanarAlg C D` to a `PlanarMultifunctor C D`. -/
def toMultifunctor (A : PlanarAlg C D) : PlanarMultifunctor C D where
  obj := A.carrier
  map := A.act
  map_id := A.act_id
  map_comp := A.act_comp

/-- Convert a `PlanarMultifunctor C D` to a `PlanarAlg C D`. -/
def ofMultifunctor (F : PlanarMultifunctor C D) : PlanarAlg C D where
  carrier := F.obj
  act := F.map
  act_id := F.map_id
  act_comp := F.map_comp

@[simp] lemma toMultifunctor_obj (A : PlanarAlg C D) (X : C) :
    A.toMultifunctor.obj X = A.carrier X := rfl

@[simp] lemma toMultifunctor_map (A : PlanarAlg C D) {xs : List C} {Y : C}
    (θ : PlanarMulticategory.Hom xs Y) :
    A.toMultifunctor.map θ = A.act θ := rfl

@[simp] lemma ofMultifunctor_carrier (F : PlanarMultifunctor C D) (X : C) :
    (ofMultifunctor F).carrier X = F.obj X := rfl

@[simp] lemma ofMultifunctor_act (F : PlanarMultifunctor C D) {xs : List C} {Y : C}
    (θ : PlanarMulticategory.Hom xs Y) :
    (ofMultifunctor F).act θ = F.map θ := rfl

/-- Category structure on `PlanarAlg C D` transported along the canonical bijection with
`PlanarMultifunctor C D`. -/
instance instCategory : Category.{max u₁ v₂} (PlanarAlg C D) where
  Hom := Hom
  id A :=
    { hom := fun X ↦ PlanarMulticategory.id (A.carrier X)
      comm :=
        ((𝟙 A.toMultifunctor : A.toMultifunctor ⟶ A.toMultifunctor) :
          PlanarMultinatTrans A.toMultifunctor A.toMultifunctor).naturality }
  comp {A B E} f g :=
    let fM : A.toMultifunctor ⟶ B.toMultifunctor :=
      (⟨f.hom, f.comm⟩ : PlanarMultinatTrans A.toMultifunctor B.toMultifunctor)
    let gM : B.toMultifunctor ⟶ E.toMultifunctor :=
      (⟨g.hom, g.comm⟩ : PlanarMultinatTrans B.toMultifunctor E.toMultifunctor)
    { hom := fun X ↦ compUnary (g.hom X) (f.hom X)
      comm := ((fM ≫ gM : A.toMultifunctor ⟶ E.toMultifunctor) :
        PlanarMultinatTrans A.toMultifunctor E.toMultifunctor).naturality }
  id_comp {A B} f := by
    refine Hom.ext (funext fun X ↦ ?_)
    exact compUnary_id (f.hom X)
  comp_id {A B} f := by
    refine Hom.ext (funext fun X ↦ ?_)
    exact id_compUnary (f.hom X)
  assoc {A B E K} f g h := by
    refine Hom.ext (funext fun X ↦ ?_)
    exact (compUnary_assoc (h.hom X) (g.hom X) (f.hom X)).symm

@[simp, grind =] lemma id_hom (A : PlanarAlg C D) (X : C) :
    ((𝟙 A : A ⟶ A) : Hom A A).hom X = PlanarMulticategory.id (A.carrier X) :=
  rfl

@[simp, grind =] lemma comp_hom {A B E : PlanarAlg C D} (f : A ⟶ B) (g : B ⟶ E) (X : C) :
    ((f ≫ g : A ⟶ E) : Hom A E).hom X =
      compUnary ((g : Hom B E).hom X) ((f : Hom A B).hom X) :=
  rfl

end Category

end PlanarAlg

/-- Canonical isomorphism (equivalence) of categories `PlanarAlg C D ≌ PlanarMultifunctor C D`. -/
def planarAlgEquivMultifunctor (C : Type u₁) [PlanarMulticategory.{v₁, u₁} C]
    (D : Type u₂) [PlanarMulticategory.{v₂, u₂} D] :
    PlanarAlg C D ≌ PlanarMultifunctor C D where
  functor :=
    { obj := PlanarAlg.toMultifunctor
      map := fun {A B} f ↦
        (⟨(f : PlanarAlg.Hom A B).hom, (f : PlanarAlg.Hom A B).comm⟩ :
          PlanarMultinatTrans A.toMultifunctor B.toMultifunctor)
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  inverse :=
    { obj := PlanarAlg.ofMultifunctor
      map := fun {F G} η ↦
        (⟨(η : PlanarMultinatTrans F G).app, (η : PlanarMultinatTrans F G).naturality⟩ :
          PlanarAlg.Hom (PlanarAlg.ofMultifunctor F) (PlanarAlg.ofMultifunctor G))
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := by
    refine PlanarMultifunctor.hom_ext fun Y ↦ ?_
    exact id_compUnary (PlanarMulticategory.id (X.carrier Y))

/-- Object-map characterization of the forward functor of `planarAlgEquivMultifunctor C D`. -/
lemma planarAlgEquivMultifunctor_def (C : Type u₁) [PlanarMulticategory.{v₁, u₁} C]
    (D : Type u₂) [PlanarMulticategory.{v₂, u₂} D] :
    (planarAlgEquivMultifunctor C D).functor.obj = PlanarAlg.toMultifunctor := rfl

@[simp, grind =] lemma planarAlgEquivMultifunctor_functor_obj
    (C : Type u₁) [PlanarMulticategory.{v₁, u₁} C]
    (D : Type u₂) [PlanarMulticategory.{v₂, u₂} D] (A : PlanarAlg C D) :
    (planarAlgEquivMultifunctor C D).functor.obj A = A.toMultifunctor := rfl

@[simp, grind =] lemma planarAlgEquivMultifunctor_functor_map_app
    (C : Type u₁) [PlanarMulticategory.{v₁, u₁} C]
    (D : Type u₂) [PlanarMulticategory.{v₂, u₂} D] {A B : PlanarAlg C D} (f : A ⟶ B) (X : C) :
    (((planarAlgEquivMultifunctor C D).functor.map f :
      A.toMultifunctor ⟶ B.toMultifunctor) :
      PlanarMultinatTrans A.toMultifunctor B.toMultifunctor).app X =
      (f : PlanarAlg.Hom A B).hom X :=
  rfl

@[simp, grind =] lemma planarAlgEquivMultifunctor_inverse_obj
    (C : Type u₁) [PlanarMulticategory.{v₁, u₁} C]
    (D : Type u₂) [PlanarMulticategory.{v₂, u₂} D] (F : PlanarMultifunctor C D) :
    (planarAlgEquivMultifunctor C D).inverse.obj F = PlanarAlg.ofMultifunctor F := rfl

@[simp, grind =] lemma planarAlgEquivMultifunctor_inverse_map_hom
    (C : Type u₁) [PlanarMulticategory.{v₁, u₁} C]
    (D : Type u₂) [PlanarMulticategory.{v₂, u₂} D] {F G : PlanarMultifunctor C D}
    (η : F ⟶ G) (X : C) :
    (((planarAlgEquivMultifunctor C D).inverse.map η :
      PlanarAlg.ofMultifunctor F ⟶ PlanarAlg.ofMultifunctor G) :
      PlanarAlg.Hom (PlanarAlg.ofMultifunctor F) (PlanarAlg.ofMultifunctor G)).hom X =
      (η : PlanarMultinatTrans F G).app X :=
  rfl

@[simp] lemma planarAlgEquivMultifunctor_unitIso_hom_app
    (C : Type u₁) [PlanarMulticategory.{v₁, u₁} C]
    (D : Type u₂) [PlanarMulticategory.{v₂, u₂} D] (A : PlanarAlg C D) :
    (planarAlgEquivMultifunctor C D).unitIso.hom.app A = 𝟙 A :=
  rfl

@[simp] lemma planarAlgEquivMultifunctor_unitIso_inv_app
    (C : Type u₁) [PlanarMulticategory.{v₁, u₁} C]
    (D : Type u₂) [PlanarMulticategory.{v₂, u₂} D] (A : PlanarAlg C D) :
    (planarAlgEquivMultifunctor C D).unitIso.inv.app A = 𝟙 A :=
  rfl

@[simp] lemma planarAlgEquivMultifunctor_counitIso_hom_app
    (C : Type u₁) [PlanarMulticategory.{v₁, u₁} C]
    (D : Type u₂) [PlanarMulticategory.{v₂, u₂} D] (F : PlanarMultifunctor C D) :
    (planarAlgEquivMultifunctor C D).counitIso.hom.app F = 𝟙 F :=
  rfl

@[simp] lemma planarAlgEquivMultifunctor_counitIso_inv_app
    (C : Type u₁) [PlanarMulticategory.{v₁, u₁} C]
    (D : Type u₂) [PlanarMulticategory.{v₂, u₂} D] (F : PlanarMultifunctor C D) :
    (planarAlgEquivMultifunctor C D).counitIso.inv.app F = 𝟙 F :=
  rfl

/-! ### Underlying planar multicategory of a monoidal category -/

section MonoidalMulticategory

open MonoidalCategory

/-- Iterated tensor product of an ordered list of objects in a monoidal category `C`:
`[] ↦ 𝟙_ C`, `[X] ↦ X` (definitionally equal to `X`), and
`X :: Y :: rest ↦ X ⊗ tensorList (Y :: rest)`. -/
def tensorList {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] :
    List C → C
  | [] => 𝟙_ C
  | [X] => X
  | X :: Y :: rest => X ⊗ tensorList (Y :: rest)

/-- Unfolding definition of `tensorList`. -/
lemma tensorList_def {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] (xs : List C) :
    tensorList xs = match xs with
      | [] => 𝟙_ C
      | [X] => X
      | X :: Y :: rest => X ⊗ tensorList (Y :: rest) := by
  cases xs with
  | nil => rfl
  | cons X xs' => cases xs' <;> rfl

@[simp, grind =] lemma tensorList_nil {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] :
    tensorList ([] : List C) = 𝟙_ C := rfl

@[simp, grind =] lemma tensorList_singleton {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    (X : C) :
    tensorList [X] = X := rfl

@[simp, grind =] lemma tensorList_cons_cons {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    (X Y : C) (rest : List C) :
    tensorList (X :: Y :: rest) = X ⊗ tensorList (Y :: rest) := rfl

/-- Canonical isomorphism `X ⊗ tensorList xs ≅ tensorList (X :: xs)` in a monoidal category `C`. -/
noncomputable def tensorListConsIso
    {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    (X : C) : (xs : List C) → X ⊗ tensorList xs ≅ tensorList (X :: xs)
  | [] => ρ_ X
  | Y :: rest => Iso.refl (X ⊗ tensorList (Y :: rest))

@[simp] lemma tensorListConsIso_nil {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    (X : C) :
    tensorListConsIso X [] = ρ_ X := rfl

@[simp] lemma tensorListConsIso_cons {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    (X Y : C) (rest : List C) :
    tensorListConsIso X (Y :: rest) = Iso.refl (X ⊗ tensorList (Y :: rest)) := rfl

/-- Canonical associativity isomorphism `tensorList xs ⊗ tensorList ys ≅ tensorList (xs ++ ys)`. -/
noncomputable def tensorListAppendIso
    {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] :
    (xs ys : List C) → tensorList xs ⊗ tensorList ys ≅ tensorList (xs ++ ys)
  | [], ys => λ_ (tensorList ys)
  | [X], ys => tensorListConsIso X ys
  | X :: Y :: rest, ys =>
    α_ X (tensorList (Y :: rest)) (tensorList ys) ≪≫
      whiskerLeftIso X (tensorListAppendIso (Y :: rest) ys) ≪≫
        tensorListConsIso X ((Y :: rest) ++ ys)

@[simp] lemma tensorListAppendIso_nil {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    (ys : List C) :
    tensorListAppendIso [] ys = λ_ (tensorList ys) := rfl

@[simp] lemma tensorListAppendIso_singleton {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    (X : C) (ys : List C) :
    tensorListAppendIso [X] ys = tensorListConsIso X ys := rfl

lemma tensorListAppendIso_cons_cons {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    (X Y : C) (rest ys : List C) :
    tensorListAppendIso (X :: Y :: rest) ys =
      α_ X (tensorList (Y :: rest)) (tensorList ys) ≪≫
        whiskerLeftIso X (tensorListAppendIso (Y :: rest) ys) ≪≫
          tensorListConsIso X ((Y :: rest) ++ ys) := rfl

end MonoidalMulticategory

end CategoryTheory
