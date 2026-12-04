module

public import PaperLib.CategoryTheory.Operad.OfMonoidalMulticategory

/-!
# The Category Wiring Operad and Small Categories

This module constructs the colored planar operad `CategoryTheory.CatWiringOperad` on object pairs
`(src, tgt) : O × O`, defines small category structures `CategoryTheory.SmallCatOn O` with fixed
object type `O` and the algebra category `CategoryTheory.CatWiringAlg O`, and proves
`CategoryTheory.SmallCatOn.evalChain_family`, showing that iterated chain composition intertwines
planar substitution with `OfMonoidal.familyTensorHom`.

The equivalence `CatWiringAlg.{u, v} O ≌ SmallCatOn.{u, v} O` and nontrivial witnesses live in
`PaperLib.CategoryTheory.Operad.CatWiringAlgebra`.

## Main declarations

- `CategoryTheory.CatWiringOperad`, `CategoryTheory.CatWiringOperad.ChainMatch`,
  `CategoryTheory.CatWiringOperad.instPlanarMulticategory`: objects `(src, tgt) : O × O`,
  path-matching predicate `ChainMatch`, and planar multicategory structure on
  `CatWiringOperad O`.
- `CategoryTheory.CatWiringOperad.idOp`, `CategoryTheory.CatWiringOperad.compOp`: nullary
  identity and binary composition wiring diagrams.
- `CategoryTheory.CatWiringAlg`: planar algebras of `CatWiringOperad.{u} O` valued in
  `OfMonoidal (Type v)`.
- `CategoryTheory.SmallCatOn`, `CategoryTheory.SmallCatOn.Functor`,
  `CategoryTheory.SmallCatOn.instCategory`: small category structures with fixed object type `O`
  and identity-on-objects functors.
- `CategoryTheory.SmallCatOn.evalChain`, `CategoryTheory.SmallCatOn.evalChain_family`: iterated
  chain evaluation in a `SmallCatOn O` and compatibility with simultaneous planar substitution.

## Axioms

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero new axioms.
-/

@[expose] public section

namespace CategoryTheory

universe u v

open MonoidalCategory PlanarMulticategory

/-! ### Category wiring operad and its algebras -/

/-- Objects of the category wiring operad on a base type `O : Type u`, given by pairs `(src, tgt)`
of elements of `O` representing directed 1-cell interfaces. -/
@[ext] structure CatWiringOperad (O : Type u) : Type u where
  /-- Source object in `O`. -/
  src : O
  /-- Target object in `O`. -/
  tgt : O

namespace CatWiringOperad

/-- Path-matching predicate `ChainMatch xs a b`: an ordered list `xs` of interfaces
`(src₀, tgt₀), …, (src_{K-1}, tgt_{K-1})` chains from `a` to `b` iff `a = b` when `xs = []`, and
`a = p.src ∧ ChainMatch rest p.tgt b` when `xs = p :: rest`. -/
def ChainMatch {O : Type u} : List (CatWiringOperad O) → O → O → Prop
  | [], a, b => a = b
  | p :: rest, a, b => a = p.src ∧ ChainMatch rest p.tgt b

lemma chainMatch_def {O : Type u} (xs : List (CatWiringOperad O)) (a b : O) :
    ChainMatch xs a b = match xs with
      | [] => a = b
      | p :: rest => a = p.src ∧ ChainMatch rest p.tgt b := by
  cases xs <;> rfl

@[simp, grind =] lemma chainMatch_nil {O : Type u} (a b : O) :
    ChainMatch ([] : List (CatWiringOperad O)) a b ↔ a = b := Iff.rfl

@[simp, grind =] lemma chainMatch_cons {O : Type u} (p : CatWiringOperad O)
    (rest : List (CatWiringOperad O)) (a b : O) :
    ChainMatch (p :: rest) a b ↔ a = p.src ∧ ChainMatch rest p.tgt b := Iff.rfl

lemma chainMatch_append {O : Type u} (xs ys : List (CatWiringOperad O)) (a b : O) :
    ChainMatch (xs ++ ys) a b ↔ ∃ m : O, ChainMatch xs a m ∧ ChainMatch ys m b := by
  induction xs generalizing a with
  | nil =>
    simp only [List.nil_append, chainMatch_nil]
    constructor
    · intro h; exact ⟨a, rfl, h⟩
    · rintro ⟨m, rfl, hmb⟩; exact hmb
  | cons p rest ih =>
    simp only [List.cons_append, chainMatch_cons, ih]
    constructor
    · rintro ⟨rfl, m, h1, h2⟩; exact ⟨m, ⟨rfl, h1⟩, h2⟩
    · rintro ⟨m, ⟨rfl, h1⟩, h2⟩; exact ⟨rfl, m, h1, h2⟩

/-- Path-matching compatibility along planar substitution in `CatWiringOperad O`. -/
lemma chainMatch_family {O : Type u} :
    {ys : List (CatWiringOperad O)} →
      (p : PlanarMorFamily (fun xs Y ↦ ULift.{u} (PLift (ChainMatch xs Y.src Y.tgt))) ys) →
      ∀ a b : O, ChainMatch ys a b → ChainMatch p.inputs a b
  | [], .nil, _a, _b, h => h
  | y :: _ys', .cons f rest, a, b, ⟨hap, hrest⟩ => by
    rw [PlanarMorFamily.inputs_cons, chainMatch_append]
    exact ⟨y.tgt, hap ▸ f.down.down, chainMatch_family rest y.tgt b hrest⟩

/-- Planar multicategory (colored planar operad) structure on `CatWiringOperad O`, where
multimorphisms from `xs` to `p` are universe-lifted proofs
`ULift.{u} (PLift (ChainMatch xs p.src p.tgt))`. -/
@[reducible] instance instPlanarMulticategory (O : Type u) :
    PlanarMulticategory.{u, u} (CatWiringOperad O) where
  Hom xs p := ULift.{u} (PLift (ChainMatch xs p.src p.tgt))
  id p := ⟨⟨⟨rfl, rfl⟩⟩⟩
  comp {ys Z} θ p := ⟨⟨chainMatch_family p Z.src Z.tgt θ.down.down⟩⟩
  id_comp {xs Y} φ := by
    have haux :
        ∀ (inp : List (CatWiringOperad O)) (hin : inp = xs)
          (a : ULift.{u} (PLift (ChainMatch inp Y.src Y.tgt)))
          (b : ULift.{u} (PLift (ChainMatch xs Y.src Y.tgt))), a ≍ b := by
      rintro inp rfl a b
      exact (Subsingleton.elim a b).heq
    exact haux _ (PlanarMorFamily.inputs_singleton
      (Hom := fun xs p ↦ ULift.{u} (PLift (ChainMatch xs p.src p.tgt))) φ) _ φ
  comp_id {xs Y} θ := by
    have haux :
        ∀ (inp : List (CatWiringOperad O)) (hin : inp = xs)
          (a : ULift.{u} (PLift (ChainMatch inp Y.src Y.tgt)))
          (b : ULift.{u} (PLift (ChainMatch xs Y.src Y.tgt))), a ≍ b := by
      rintro inp rfl a b
      exact (Subsingleton.elim a b).heq
    exact haux _ (PlanarMorFamily.inputs_ofId
      (Hom := fun xs p ↦ ULift.{u} (PLift (ChainMatch xs p.src p.tgt)))
      (fun p ↦ ⟨⟨⟨rfl, rfl⟩⟩⟩) xs) _ θ
  comp_assoc {zs W} θ φ ψ := by
    have haux :
        ∀ (inp₁ inp₂ : List (CatWiringOperad O)) (hin : inp₁ = inp₂)
          (a : ULift.{u} (PLift (ChainMatch inp₁ W.src W.tgt)))
          (b : ULift.{u} (PLift (ChainMatch inp₂ W.src W.tgt))), a ≍ b := by
      rintro inp₁ _ rfl a b
      exact (Subsingleton.elim a b).heq
    exact haux _ _ (PlanarMorFamily.inputs_compose
      (Hom := fun xs p ↦ ULift.{u} (PLift (ChainMatch xs p.src p.tgt))) _ φ ψ).symm _ _

lemma hom_def {O : Type u} (xs : List (CatWiringOperad O)) (p : CatWiringOperad O) :
    PlanarMulticategory.Hom xs p = ULift.{u} (PLift (ChainMatch xs p.src p.tgt)) := rfl

/-- Nullary identity wiring diagram `[] ⟶ (o, o)` for an object `o : O`. -/
@[reducible] def idOp {O : Type u} (o : O) :
    PlanarMulticategory.Hom ([] : List (CatWiringOperad O)) ⟨o, o⟩ :=
  ⟨⟨rfl⟩⟩

/-- Binary composition wiring diagram `[(a, b), (b, c)] ⟶ (a, c)` for objects `a b c : O`. -/
@[reducible] def compOp {O : Type u} (a b c : O) :
    PlanarMulticategory.Hom ([⟨a, b⟩, ⟨b, c⟩] : List (CatWiringOperad O)) ⟨a, c⟩ :=
  ⟨⟨⟨rfl, ⟨rfl, rfl⟩⟩⟩⟩

end CatWiringOperad

section CatWiringAlgebras

lemma toList_map_mk {α : Type*} (f : α → Type v) (xs : List α) :
    OfMonoidal.toList (xs.map fun r ↦ (⟨f r⟩ : OfMonoidal (Type v))) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private lemma cwEqToHomCompHeq {C : Type*} [Category C] {X Y Z : C} (h : X = Y) (f : Y ⟶ Z) :
    eqToHom h ≫ f ≍ f := by
  subst h; simp


/-- Algebras of the category wiring operad `CatWiringOperad.{u} O` valued in `OfMonoidal (Type v)`
(equipped with Mathlib's cartesian monoidal structure `(Type v, PUnit, ×)`). -/
abbrev CatWiringAlg (O : Type u) : Type (max u (v + 1)) :=
  PlanarAlg (CatWiringOperad.{u} O) (OfMonoidal (Type v))

/-- A small category structure with fixed object type `O : Type u` and morphism spaces
`Hom : O → O → Type v`. -/
structure SmallCatOn (O : Type u) : Type (max u (v + 1)) where
  /-- Hom-types indexed by pairs of objects in `O`. -/
  Hom : O → O → Type v
  /-- Identity morphism on each object `a : O`. -/
  id : (a : O) → Hom a a
  /-- Composition of morphisms `Hom a b → Hom b c → Hom a c`. -/
  comp : {a b c : O} → Hom a b → Hom b c → Hom a c
  /-- Left identity law. -/
  id_comp : ∀ {a b : O} (f : Hom a b), comp (id a) f = f
  /-- Right identity law. -/
  comp_id : ∀ {a b : O} (f : Hom a b), comp f (id b) = f
  /-- Associativity of composition. -/
  assoc : ∀ {a b c d : O} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    comp (comp f g) h = comp f (comp g h)

namespace SmallCatOn

/-- Identity-on-objects functor between two small category structures `C` and `D` on `O`. -/
@[ext] structure Functor {O : Type u} (C D : SmallCatOn.{u, v} O) : Type (max u v) where
  /-- Action on morphisms `C.Hom a b → D.Hom a b`. -/
  map : {a b : O} → C.Hom a b → D.Hom a b
  /-- Preservation of identity morphisms. -/
  map_id : ∀ (a : O), map (C.id a) = D.id a
  /-- Preservation of morphism composition. -/
  map_comp : ∀ {a b c : O} (f : C.Hom a b) (g : C.Hom b c),
    map (C.comp f g) = D.comp (map f) (map g)

attribute [simp] Functor.map_id Functor.map_comp

/-- Category structure on `SmallCatOn.{u, v} O` with identity-on-objects functors as morphisms. -/
instance instCategory (O : Type u) : Category.{max u v, max u (v + 1)} (SmallCatOn.{u, v} O) where
  Hom := Functor
  id C :=
    { map := fun f ↦ f
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  comp F G :=
    { map := fun f ↦ G.map (F.map f)
      map_id := fun a ↦ by simp
      map_comp := fun f g ↦ by simp }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[simp] lemma id_map {O : Type u} (C : SmallCatOn.{u, v} O) {a b : O} (f : C.Hom a b) :
    ((𝟙 C : C ⟶ C) : Functor C C).map f = f := rfl

@[simp] lemma comp_map {O : Type u} {C D E : SmallCatOn.{u, v} O} (F : C ⟶ D) (G : D ⟶ E)
    {a b : O} (f : C.Hom a b) :
    ((F ≫ G : C ⟶ E) : Functor C E).map f = G.map (F.map f) := rfl

/-- Iterated composition of a chain of morphisms in a `SmallCatOn O` along a `ChainMatch` proof. -/
def evalChain {O : Type u} (C : SmallCatOn.{u, v} O) :
    (xs : List (CatWiringOperad O)) →
      (a b : O) → CatWiringOperad.ChainMatch xs a b →
      tensorList (xs.map fun p ↦ C.Hom p.src p.tgt) → C.Hom a b
  | [], _, _, h, _ => h ▸ C.id _
  | [p], _, _, ⟨rfl, rfl⟩, f => f
  | p :: q :: rest, _, _, ⟨rfl, hrest⟩, (f, fs) =>
    C.comp f (evalChain C (q :: rest) p.tgt _ hrest fs)

/-- Unfolding characterization of `evalChain` by cases on the chain `xs`. -/
lemma evalChain_def {O : Type u} (C : SmallCatOn.{u, v} O)
    (xs : List (CatWiringOperad O)) (a b : O) (h : CatWiringOperad.ChainMatch xs a b)
    (z : tensorList (xs.map fun p ↦ C.Hom p.src p.tgt)) :
    evalChain C xs a b h z =
      match xs, a, b, h, z with
      | [], _, _, h, _ => h ▸ C.id _
      | [_], _, _, ⟨rfl, rfl⟩, f => f
      | p :: q :: rest, _, _, ⟨rfl, hrest⟩, (f, fs) =>
        C.comp f (evalChain C (q :: rest) p.tgt _ hrest fs) := by
  cases xs with
  | nil => rfl
  | cons p rest =>
    cases rest with
    | nil => rcases h with ⟨rfl, rfl⟩; rfl
    | cons q rest' => rcases h with ⟨rfl, hrest⟩; rfl

@[simp] lemma evalChain_nil {O : Type u} (C : SmallCatOn.{u, v} O) (a : O)
    (u : PUnit.{v + 1}) :
    evalChain C [] a a rfl u = C.id a := rfl

/-- Evaluation of an empty chain from `a` to `a` under an arbitrary `ChainMatch` proof equals
`C.id a`. -/
lemma evalChain_nil_self {O : Type u} (C : SmallCatOn.{u, v} O) (a : O)
    (h : CatWiringOperad.ChainMatch [] a a) (u : PUnit.{v + 1}) :
    evalChain C [] a a h u = C.id a := by
  have h1 : ∀ (b : O) (e : a = b), (e ▸ C.id a : C.Hom a b) ≍ C.id a := by
    rintro b rfl; rfl
  exact eq_of_heq (h1 a h)

@[simp] lemma evalChain_singleton {O : Type u} (C : SmallCatOn.{u, v} O)
    (p : CatWiringOperad O) (f : C.Hom p.src p.tgt) :
    evalChain C [p] p.src p.tgt ⟨rfl, rfl⟩ f = f := rfl

/-- Evaluation of a singleton chain `[p]` under an arbitrary `ChainMatch` proof equals `f`. -/
lemma evalChain_singleton_any {O : Type u} (C : SmallCatOn.{u, v} O)
    (p : CatWiringOperad O) (h : CatWiringOperad.ChainMatch [p] p.src p.tgt)
    (f : C.Hom p.src p.tgt) :
    evalChain C [p] p.src p.tgt h f = f := by
  have hh : h = (⟨rfl, rfl⟩ : CatWiringOperad.ChainMatch [p] p.src p.tgt) :=
    Subsingleton.elim _ _
  have haux : ∀ (h1 h2 : CatWiringOperad.ChainMatch [p] p.src p.tgt),
      h1 = h2 → evalChain C [p] p.src p.tgt h1 f = evalChain C [p] p.src p.tgt h2 f := by
    rintro h1 _ rfl; rfl
  exact (haux h _ hh).trans (evalChain_singleton C p f)

lemma evalChain_cons_cons {O : Type u} (C : SmallCatOn.{u, v} O)
    (p q : CatWiringOperad O) (rest : List (CatWiringOperad O))
    (b : O) (hrest : CatWiringOperad.ChainMatch (q :: rest) p.tgt b)
    (f : C.Hom p.src p.tgt)
    (fs : tensorList ((q :: rest).map fun r ↦ C.Hom r.src r.tgt)) :
    evalChain C (p :: q :: rest) p.src b ⟨rfl, hrest⟩
      ((f, fs) : C.Hom p.src p.tgt ×
        tensorList ((q :: rest).map fun r ↦ C.Hom r.src r.tgt)) =
      C.comp f (evalChain C (q :: rest) p.tgt b hrest fs) := rfl

/-- Recursive decomposition of `evalChain` on chains of length at least two under an arbitrary
`ChainMatch` proof. -/
lemma evalChain_cons_cons_any {O : Type u} (C : SmallCatOn.{u, v} O)
    (p q : CatWiringOperad O) (rest : List (CatWiringOperad O))
    (b : O) (h : CatWiringOperad.ChainMatch (p :: q :: rest) p.src b)
    (f : C.Hom p.src p.tgt)
    (fs : tensorList ((q :: rest).map fun r ↦ C.Hom r.src r.tgt)) :
    evalChain C (p :: q :: rest) p.src b h
      ((f, fs) : C.Hom p.src p.tgt ×
        tensorList ((q :: rest).map fun r ↦ C.Hom r.src r.tgt)) =
      C.comp f (evalChain C (q :: rest) p.tgt b h.2 fs) := by
  have hh : h = (⟨rfl, h.2⟩ : CatWiringOperad.ChainMatch (p :: q :: rest) p.src b) :=
    Subsingleton.elim _ _
  have haux :
      ∀ (h1 h2 : CatWiringOperad.ChainMatch (p :: q :: rest) p.src b),
        h1 = h2 →
        evalChain C (p :: q :: rest) p.src b h1
          ((f, fs) : C.Hom p.src p.tgt ×
            tensorList ((q :: rest).map fun r ↦ C.Hom r.src r.tgt)) =
          evalChain C (p :: q :: rest) p.src b h2
            ((f, fs) : C.Hom p.src p.tgt ×
              tensorList ((q :: rest).map fun r ↦ C.Hom r.src r.tgt)) := by
    rintro h1 _ rfl; rfl
  exact haux h _ hh

private lemma evalChain_cons {O : Type u} (C : SmallCatOn.{u, v} O)
    (p : CatWiringOperad O) (rest : List (CatWiringOperad O))
    (b : O) (hrest : CatWiringOperad.ChainMatch rest p.tgt b)
    (f : C.Hom p.src p.tgt)
    (fs : tensorList (rest.map fun r ↦ C.Hom r.src r.tgt)) :
    evalChain C (p :: rest) p.src b ⟨rfl, hrest⟩
      ((tensorListConsIso (C.Hom p.src p.tgt)
        (rest.map fun r ↦ C.Hom r.src r.tgt)).hom (f, fs)) =
      C.comp f (evalChain C rest p.tgt b hrest fs) := by
  cases rest with
  | nil =>
    obtain rfl : p.tgt = b := hrest
    dsimp only [List.map_nil, tensorList_nil, tensorListConsIso_nil]
    change evalChain C [p] p.src p.tgt ⟨rfl, rfl⟩ f = C.comp f (C.id p.tgt)
    rw [evalChain_singleton, C.comp_id]
  | cons q rest' =>
    rfl

private lemma evalChain_append {O : Type u} (C : SmallCatOn.{u, v} O)
    (xs ys : List (CatWiringOperad O)) (a m b : O)
    (hxs : CatWiringOperad.ChainMatch xs a m)
    (hys : CatWiringOperad.ChainMatch ys m b)
    (hxy : CatWiringOperad.ChainMatch (xs ++ ys) a b)
    (u : tensorList (xs.map fun r ↦ C.Hom r.src r.tgt))
    (w : tensorList (ys.map fun r ↦ C.Hom r.src r.tgt)) :
    evalChain C (xs ++ ys) a b hxy
      (eqToHom (congrArg tensorList
        (List.map_append (l₁ := xs) (l₂ := ys) (f := fun r ↦ C.Hom r.src r.tgt)).symm)
        ((tensorListAppendIso (xs.map fun r ↦ C.Hom r.src r.tgt)
          (ys.map fun r ↦ C.Hom r.src r.tgt)).hom (u, w))) =
      C.comp (evalChain C xs a m hxs u) (evalChain C ys m b hys w) := by
  induction xs generalizing a with
  | nil =>
    obtain rfl : a = m := hxs
    have hxy' : hxy = hys := Subsingleton.elim _ _
    rw [hxy']
    dsimp only [List.nil_append, List.map_nil, eqToHom_refl, tensorList_nil,
      tensorListAppendIso_nil]
    change evalChain C ys a b hys w = C.comp (C.id a) (evalChain C ys a b hys w)
    rw [C.id_comp]
  | cons p rest ih =>
    have hap : a = p.src := hxs.1
    subst hap
    have hrest : CatWiringOperad.ChainMatch rest p.tgt m := hxs.2
    have hrest_ys : CatWiringOperad.ChainMatch (rest ++ ys) p.tgt b :=
      (CatWiringOperad.chainMatch_append rest ys p.tgt b).mpr ⟨m, hrest, hys⟩
    cases rest with
    | nil =>
      obtain rfl : p.tgt = m := hrest
      dsimp only [List.nil_append, List.map_nil, eqToHom_refl, tensorList_nil,
        tensorListAppendIso_singleton]
      have hxs' : hxs = ⟨rfl, rfl⟩ := Subsingleton.elim _ _
      have hxy' : hxy = ⟨rfl, hys⟩ := Subsingleton.elim _ _
      rw [hxs', hxy']
      exact evalChain_cons C p ys b hys u w
    | cons q rest' =>
      have hcons := evalChain_cons C p ((q :: rest') ++ ys) b hrest_ys u.1
        (eqToHom (congrArg tensorList
          (List.map_append (l₁ := q :: rest') (l₂ := ys)
            (f := fun r ↦ C.Hom r.src r.tgt)).symm)
          ((tensorListAppendIso ((q :: rest').map fun r ↦ C.Hom r.src r.tgt)
            (ys.map fun r ↦ C.Hom r.src r.tgt)).hom (u.2, w)))
      have hxs' : hxs = ⟨rfl, hrest⟩ := Subsingleton.elim _ _
      have hxy' : hxy = ⟨rfl, hrest_ys⟩ := Subsingleton.elim _ _
      have hxs_eq : evalChain C (p :: q :: rest') p.src m hxs u =
          C.comp u.1 (evalChain C (q :: rest') p.tgt m hrest u.2) := by
        rw [hxs']; rfl
      rw [hxs_eq, C.assoc, ← ih p.tgt hrest hrest_ys u.2, ← hcons, hxy']
      congr 1
      have harg :
          ∀ {l₁ l₂ : List (Type v)} (hl : l₁ = l₂) (a : C.Hom p.src p.tgt)
            (b₁ : tensorList l₁),
            eqToHom (congrArg tensorList (congrArg (C.Hom p.src p.tgt :: ·) hl))
              ((tensorListConsIso (C.Hom p.src p.tgt) l₁).hom (a, b₁)) =
              (tensorListConsIso (C.Hom p.src p.tgt) l₂).hom
                (a, eqToHom (congrArg tensorList hl) b₁) := by
        rintro l₁ _ rfl a b₁
        rfl
      dsimp only [List.cons_append, List.map_cons, tensorList_cons_cons,
        tensorListAppendIso_cons_cons, Iso.trans_hom, whiskerLeftIso_hom]
      exact harg (List.map_append (l₁ := q :: rest') (l₂ := ys)
        (f := fun r ↦ C.Hom r.src r.tgt)).symm u.1 _

private lemma evalChain_family_nil {O : Type u} (C : SmallCatOn.{u, v} O)
    (a b : O) (h : CatWiringOperad.ChainMatch [] a b) :
    TypeCat.ofHom (evalChain C
        (PlanarMorFamily.nil :
          PlanarMorFamily (PlanarMulticategory.Hom (C := CatWiringOperad.{u} O)) []).inputs
        a b (CatWiringOperad.chainMatch_family
          (PlanarMorFamily.nil :
            PlanarMorFamily (PlanarMulticategory.Hom (C := CatWiringOperad.{u} O)) []) a b h)) ≍
      OfMonoidal.familyTensorHom (C := Type v)
        (PlanarMorFamily.nil : PlanarMorFamily (OfMonoidal.MonoidalHom (Type v)) []) ≫
        eqToHom (congrArg tensorList
          (toList_map_mk (fun r : CatWiringOperad O ↦ C.Hom r.src r.tgt) [])) ≫
        TypeCat.ofHom (evalChain C [] a b h) := by
  have hab : a = b := h
  subst hab
  have h1 :
      OfMonoidal.familyTensorHom (C := Type v)
          (PlanarMorFamily.nil : PlanarMorFamily (OfMonoidal.MonoidalHom (Type v)) []) ≫
        eqToHom (congrArg tensorList
          (toList_map_mk (fun r : CatWiringOperad O ↦ C.Hom r.src r.tgt) [])) ≫
        TypeCat.ofHom (evalChain C [] a a h) ≍
      TypeCat.ofHom (evalChain C [] a a h) := by
    have haux :
        ∀ {l : List (Type v)} (hl : l = [])
          (u : tensorList l ⟶ tensorList ([] : List (Type v))) (_ : u ≍ 𝟙 (𝟙_ (Type v)))
          (v : tensorList ([] : List (Type v)) ⟶ C.Hom a a)
          (_ : v ≍ TypeCat.ofHom (evalChain C [] a a h)),
          u ≫ v ≍ TypeCat.ofHom (evalChain C [] a a h) := by
      rintro l rfl u hu v hv
      obtain rfl := eq_of_heq hu
      obtain rfl := eq_of_heq hv
      change 𝟙 (tensorList ([] : List (Type v))) ≫ TypeCat.ofHom (evalChain C [] a a h) ≍
        TypeCat.ofHom (evalChain C [] a a h)
      rw [Category.id_comp]
    exact haux (by rw [PlanarMorFamily.inputs_nil, OfMonoidal.toList_nil]) _ .rfl _
      (cwEqToHomCompHeq _ _)
  have hL :
      TypeCat.ofHom (evalChain C
          (PlanarMorFamily.nil :
            PlanarMorFamily (PlanarMulticategory.Hom (C := CatWiringOperad.{u} O)) []).inputs
          a a (CatWiringOperad.chainMatch_family PlanarMorFamily.nil a a h)) =
        TypeCat.ofHom (evalChain C [] a a h) := by
    ext u
    exact (evalChain_nil_self C a
      (CatWiringOperad.chainMatch_family PlanarMorFamily.nil a a h) u).trans
      (evalChain_nil_self C a h u).symm
  exact hL.heq.trans h1.symm

private lemma evalChain_family_singleton {O : Type u} (C : SmallCatOn.{u, v} O)
    {xs : List (CatWiringOperad O)} {y : CatWiringOperad O}
    (f : PlanarMulticategory.Hom (C := CatWiringOperad.{u} O) xs y)
    (a b : O) (h : CatWiringOperad.ChainMatch [y] a b) :
    TypeCat.ofHom (evalChain C (PlanarMorFamily.cons f .nil).inputs a b
        (CatWiringOperad.chainMatch_family (.cons f .nil) a b h)) ≍
      OfMonoidal.familyTensorHom (C := Type v)
        ((PlanarMorFamily.cons f .nil).map
          (fun q ↦ (⟨C.Hom q.src q.tgt⟩ : OfMonoidal (Type v)))
          (fun {xs q} θ ↦
            eqToHom (congrArg tensorList
              (toList_map_mk (fun r : CatWiringOperad O ↦ C.Hom r.src r.tgt) xs)) ≫
              TypeCat.ofHom (evalChain C xs q.src q.tgt θ.down.down))) ≫
        eqToHom (congrArg tensorList
          (toList_map_mk (fun r : CatWiringOperad O ↦ C.Hom r.src r.tgt) [y])) ≫
        TypeCat.ofHom (evalChain C [y] a b h) := by
  have hap : a = y.src := h.1
  have htb : y.tgt = b := h.2
  subst hap htb
  have hh : h = ⟨rfl, rfl⟩ := Subsingleton.elim _ _
  rw [hh]
  have hsing := OfMonoidal.familyTensorHom_singleton (C := Type v)
    (eqToHom (congrArg tensorList
      (toList_map_mk (fun r : CatWiringOperad O ↦ C.Hom r.src r.tgt) xs)) ≫
      TypeCat.ofHom (evalChain C xs y.src y.tgt f.down.down))
  have haux :
      ∀ (inp : List (CatWiringOperad O)) (hin : inp = xs)
        (h1 : CatWiringOperad.ChainMatch inp y.src y.tgt)
        (inpD : List (OfMonoidal (Type v)))
        (hinD : inpD = xs.map fun q ↦ (⟨C.Hom q.src q.tgt⟩ : OfMonoidal (Type v)))
        (g : tensorList (OfMonoidal.toList inpD) ⟶ C.Hom y.src y.tgt)
        (hg : g = eqToHom (congrArg tensorList (congrArg OfMonoidal.toList hinD)) ≫
          eqToHom (congrArg tensorList
            (toList_map_mk (fun r : CatWiringOperad O ↦ C.Hom r.src r.tgt) xs)) ≫
          TypeCat.ofHom (evalChain C xs y.src y.tgt f.down.down)),
        TypeCat.ofHom (evalChain C inp y.src y.tgt h1) ≍
          g ≫ 𝟙 (C.Hom y.src y.tgt) ≫
            TypeCat.ofHom (evalChain C [y] y.src y.tgt ⟨rfl, rfl⟩) := by
    rintro inp rfl h1 inpD rfl g rfl
    obtain rfl : h1 = f.down.down := Subsingleton.elim _ _
    simp only [eqToHom_refl, Category.id_comp]
    exact (cwEqToHomCompHeq _ _).symm
  exact haux _ (PlanarMorFamily.inputs_singleton f) _ _ (PlanarMorFamily.inputs_singleton _)
    _ hsing

private lemma evalChain_cons_step {O : Type u} (C : SmallCatOn.{u, v} O)
    {xs ys rest : List (CatWiringOperad O)} {y₁ y₂ : CatWiringOperad O} {b : O}
    (hf : CatWiringOperad.ChainMatch xs y₁.src y₁.tgt)
    (hrest : CatWiringOperad.ChainMatch (y₂ :: rest) y₁.tgt b)
    (hys : CatWiringOperad.ChainMatch ys y₁.tgt b)
    (hxy : CatWiringOperad.ChainMatch (xs ++ ys) y₁.src b)
    {l_xs l_r l_y l_in l_out : List (Type v)}
    (h_xs : l_xs = xs.map fun r ↦ C.Hom r.src r.tgt)
    (h_r : l_r = ys.map fun r ↦ C.Hom r.src r.tgt)
    (h_y : l_y = (y₂ :: rest).map fun r ↦ C.Hom r.src r.tgt)
    (h_in : l_in = l_xs ++ l_r)
    (h_out : l_out = C.Hom y₁.src y₁.tgt :: l_y)
    (g₁ : tensorList l_xs ⟶ C.Hom y₁.src y₁.tgt)
    (hg₁ : g₁ ≍ TypeCat.ofHom (evalChain C xs y₁.src y₁.tgt hf))
    (g₂ : tensorList l_r ⟶ tensorList l_y)
    (e₂ : tensorList l_y ⟶ C.Hom y₁.tgt b)
    (hg₂ : TypeCat.ofHom (evalChain C ys y₁.tgt b hys) ≍ g₂ ≫ e₂)
    (he₂ : e₂ ≍ TypeCat.ofHom (evalChain C (y₂ :: rest) y₁.tgt b hrest))
    (g_all : tensorList l_in ⟶ tensorList l_out)
    (hg_all : g_all ≍ (tensorListAppendIso l_xs l_r).inv ≫ (g₁ ⊗ₘ g₂) ≫
      (tensorListConsIso (C.Hom y₁.src y₁.tgt) l_y).hom)
    (e_all : tensorList l_out ⟶ C.Hom y₁.src b)
    (he_all : e_all ≍ TypeCat.ofHom (evalChain C (y₁ :: y₂ :: rest) y₁.src b ⟨rfl, hrest⟩)) :
    TypeCat.ofHom (evalChain C (xs ++ ys) y₁.src b hxy) ≍ g_all ≫ e_all := by
  subst h_xs h_r h_y h_in h_out
  obtain rfl := eq_of_heq hg₁
  obtain rfl := eq_of_heq he₂
  obtain rfl := eq_of_heq hg_all
  obtain rfl := eq_of_heq he_all
  have h_dom :
      ∀ {l₁ l₂ : List (Type v)} (hl : l₁ = l₂)
        (F : tensorList l₁ ⟶ C.Hom y₁.src b) (G : tensorList l₂ ⟶ C.Hom y₁.src b),
        (∀ w, F (eqToHom (congrArg tensorList hl).symm w) = G w) → F ≍ G := by
    rintro l₁ _ rfl F G hFG
    refine heq_of_eq ?_
    ext w
    exact hFG w
  refine h_dom (List.map_append (l₁ := xs) (l₂ := ys) (f := fun r ↦ C.Hom r.src r.tgt))
    _ _ fun z ↦ ?_
  have hih_eq : TypeCat.ofHom (evalChain C ys y₁.tgt b hys) =
      g₂ ≫ TypeCat.ofHom (evalChain C (y₂ :: rest) y₁.tgt b hrest) := eq_of_heq hg₂
  have happ := evalChain_append C xs ys y₁.src y₁.tgt b hf hys hxy
    ((tensorListAppendIso (xs.map fun r ↦ C.Hom r.src r.tgt)
      (ys.map fun r ↦ C.Hom r.src r.tgt)).inv z).1
    ((tensorListAppendIso (xs.map fun r ↦ C.Hom r.src r.tgt)
      (ys.map fun r ↦ C.Hom r.src r.tgt)).inv z).2
  have hid_app :
      (tensorListAppendIso (xs.map fun r ↦ C.Hom r.src r.tgt)
        (ys.map fun r ↦ C.Hom r.src r.tgt)).hom
        (((tensorListAppendIso (xs.map fun r ↦ C.Hom r.src r.tgt)
          (ys.map fun r ↦ C.Hom r.src r.tgt)).inv z).1,
         ((tensorListAppendIso (xs.map fun r ↦ C.Hom r.src r.tgt)
          (ys.map fun r ↦ C.Hom r.src r.tgt)).inv z).2) = z :=
    types_congr_hom
      (tensorListAppendIso (xs.map fun r ↦ C.Hom r.src r.tgt)
        (ys.map fun r ↦ C.Hom r.src r.tgt)).inv_hom_id z
  rw [hid_app] at happ
  simp only [types_comp_apply, TypeCat.ofHom_apply]
  have hih_app :
      C.evalChain ys y₁.tgt b hys
          ((tensorListAppendIso (xs.map fun r ↦ C.Hom r.src r.tgt)
            (ys.map fun r ↦ C.Hom r.src r.tgt)).inv z).2 =
        C.evalChain (y₂ :: rest) y₁.tgt b hrest
          (g₂ ((tensorListAppendIso (xs.map fun r ↦ C.Hom r.src r.tgt)
            (ys.map fun r ↦ C.Hom r.src r.tgt)).inv z).2) := by
    simpa [types_comp_apply, TypeCat.ofHom_apply] using
      types_congr_hom hih_eq ((tensorListAppendIso (xs.map fun r ↦ C.Hom r.src r.tgt)
        (ys.map fun r ↦ C.Hom r.src r.tgt)).inv z).2
  rw [happ, hih_app]
  rfl

private lemma evalChain_family_cons_cons {O : Type u} (C : SmallCatOn.{u, v} O)
    {xs : List (CatWiringOperad O)} {y₁ y₂ : CatWiringOperad O} {rest : List (CatWiringOperad O)}
    (f : PlanarMulticategory.Hom (C := CatWiringOperad.{u} O) xs y₁)
    (restFam : PlanarMorFamily (PlanarMulticategory.Hom (C := CatWiringOperad.{u} O))
      (y₂ :: rest))
    (a b : O) (h : CatWiringOperad.ChainMatch (y₁ :: y₂ :: rest) a b)
    (ih :
      TypeCat.ofHom (evalChain C restFam.inputs y₁.tgt b
          (CatWiringOperad.chainMatch_family restFam y₁.tgt b h.2)) ≍
        OfMonoidal.familyTensorHom (C := Type v)
          (restFam.map (fun q ↦ (⟨C.Hom q.src q.tgt⟩ : OfMonoidal (Type v)))
            (fun {xs q} θ ↦
              eqToHom (congrArg tensorList
                (toList_map_mk (fun r : CatWiringOperad O ↦ C.Hom r.src r.tgt) xs)) ≫
                TypeCat.ofHom (evalChain C xs q.src q.tgt θ.down.down))) ≫
          eqToHom (congrArg tensorList
            (toList_map_mk (fun r : CatWiringOperad O ↦ C.Hom r.src r.tgt) (y₂ :: rest))) ≫
          TypeCat.ofHom (evalChain C (y₂ :: rest) y₁.tgt b h.2)) :
    TypeCat.ofHom (evalChain C (PlanarMorFamily.cons f restFam).inputs a b
        (CatWiringOperad.chainMatch_family (.cons f restFam) a b h)) ≍
      OfMonoidal.familyTensorHom (C := Type v)
        ((PlanarMorFamily.cons f restFam).map
          (fun q ↦ (⟨C.Hom q.src q.tgt⟩ : OfMonoidal (Type v)))
          (fun {xs q} θ ↦
            eqToHom (congrArg tensorList
              (toList_map_mk (fun r : CatWiringOperad O ↦ C.Hom r.src r.tgt) xs)) ≫
              TypeCat.ofHom (evalChain C xs q.src q.tgt θ.down.down))) ≫
        eqToHom (congrArg tensorList
          (toList_map_mk (fun r : CatWiringOperad O ↦ C.Hom r.src r.tgt)
            (y₁ :: y₂ :: rest))) ≫
        TypeCat.ofHom (evalChain C (y₁ :: y₂ :: rest) a b h) := by
  have hap : a = y₁.src := h.1
  subst hap
  have hrest : CatWiringOperad.ChainMatch (y₂ :: rest) y₁.tgt b := h.2
  have hh : h = ⟨rfl, hrest⟩ := Subsingleton.elim _ _
  rw [hh]
  let objMap : CatWiringOperad O → OfMonoidal (Type v) := fun q ↦ ⟨C.Hom q.src q.tgt⟩
  let Fmap : {xs : List (CatWiringOperad O)} → {q : CatWiringOperad O} →
      PlanarMulticategory.Hom xs q →
      OfMonoidal.MonoidalHom (Type v) (xs.map objMap) (objMap q) :=
    fun {xs q} θ ↦
      eqToHom (congrArg tensorList
        (toList_map_mk (fun r : CatWiringOperad O ↦ C.Hom r.src r.tgt) xs)) ≫
        TypeCat.ofHom (evalChain C xs q.src q.tgt θ.down.down)
  have hxs_eq := toList_map_mk (fun r : CatWiringOperad O ↦ C.Hom r.src r.tgt) xs
  have hr_in : OfMonoidal.toList (restFam.map objMap Fmap).inputs =
      restFam.inputs.map fun r ↦ C.Hom r.src r.tgt := by
    rw [PlanarMorFamily.inputs_map, toList_map_mk]
  have hr_out := toList_map_mk (fun r : CatWiringOperad O ↦ C.Hom r.src r.tgt) (y₂ :: rest)
  have hall_in :
      OfMonoidal.toList (PlanarMorFamily.cons (Fmap f) (restFam.map objMap Fmap)).inputs =
        OfMonoidal.toList (xs.map objMap) ++ OfMonoidal.toList (restFam.map objMap Fmap).inputs :=
    by rw [PlanarMorFamily.inputs_cons, OfMonoidal.toList_append]
  have hall_out :
      OfMonoidal.toList ((y₁ :: y₂ :: rest).map objMap) =
        C.Hom y₁.src y₁.tgt :: OfMonoidal.toList ((y₂ :: rest).map objMap) := by
    rw [List.map_cons, OfMonoidal.toList_cons]
  have hfam_cons := OfMonoidal.familyTensorHom_cons_eq (C := Type v) (Fmap f)
    (restFam.map objMap Fmap)
  have hstep := evalChain_cons_step C f.down.down hrest
    (CatWiringOperad.chainMatch_family restFam y₁.tgt b hrest)
    (CatWiringOperad.chainMatch_family (.cons f restFam) y₁.src b ⟨rfl, hrest⟩)
    hxs_eq hr_in hr_out hall_in hall_out
    (Fmap f) (cwEqToHomCompHeq _ _)
    (OfMonoidal.familyTensorHom (C := Type v) (restFam.map objMap Fmap))
    (eqToHom (congrArg tensorList hr_out) ≫
      TypeCat.ofHom (evalChain C (y₂ :: rest) y₁.tgt b hrest))
    ih (cwEqToHomCompHeq _ _)
    (OfMonoidal.familyTensorHom (C := Type v) (.cons (Fmap f) (restFam.map objMap Fmap)))
    hfam_cons
    (eqToHom (congrArg tensorList
      (toList_map_mk (fun r : CatWiringOperad O ↦ C.Hom r.src r.tgt) (y₁ :: y₂ :: rest))) ≫
      TypeCat.ofHom (evalChain C (y₁ :: y₂ :: rest) y₁.src b ⟨rfl, hrest⟩))
    (cwEqToHomCompHeq _ _)
  have haux_in :
      ∀ (inp : List (CatWiringOperad O)) (hin : inp = xs ++ restFam.inputs)
        (h1 : CatWiringOperad.ChainMatch inp y₁.src b),
        TypeCat.ofHom (evalChain C inp y₁.src b h1) ≍
          TypeCat.ofHom (evalChain C (xs ++ restFam.inputs) y₁.src b
            (CatWiringOperad.chainMatch_family (.cons f restFam) y₁.src b ⟨rfl, hrest⟩)) := by
    rintro inp rfl h1
    obtain rfl : h1 = CatWiringOperad.chainMatch_family (.cons f restFam) y₁.src b ⟨rfl, hrest⟩ :=
      Subsingleton.elim _ _
    rfl
  exact (haux_in _ (PlanarMorFamily.inputs_cons f restFam) _).trans hstep

/-- Compatibility of `evalChain` with simultaneous planar substitution in `CatWiringOperad O`. -/
lemma evalChain_family {O : Type u} (C : SmallCatOn.{u, v} O) :
    {ys : List (CatWiringOperad O)} →
      (p : PlanarMorFamily (PlanarMulticategory.Hom (C := CatWiringOperad.{u} O)) ys) →
      (a b : O) → (h : CatWiringOperad.ChainMatch ys a b) →
      TypeCat.ofHom (evalChain C p.inputs a b (CatWiringOperad.chainMatch_family p a b h)) ≍
        OfMonoidal.familyTensorHom (C := Type v)
          (p.map (fun q ↦ (⟨C.Hom q.src q.tgt⟩ : OfMonoidal (Type v)))
            (fun {xs q} θ ↦
              eqToHom (congrArg tensorList
                (toList_map_mk (fun r : CatWiringOperad O ↦ C.Hom r.src r.tgt) xs)) ≫
                TypeCat.ofHom (evalChain C xs q.src q.tgt θ.down.down))) ≫
          eqToHom (congrArg tensorList
            (toList_map_mk (fun r : CatWiringOperad O ↦ C.Hom r.src r.tgt) ys)) ≫
          TypeCat.ofHom (evalChain C ys a b h)
  | [], .nil, a, b, h => evalChain_family_nil C a b h
  | [_], .cons f .nil, a, b, h => evalChain_family_singleton C f a b h
  | _ :: _ :: _, .cons f restFam, a, b, h =>
    evalChain_family_cons_cons C f restFam a b h (evalChain_family C restFam _ b h.2)

end SmallCatOn

end CatWiringAlgebras

end CategoryTheory
