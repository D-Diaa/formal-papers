module

public import PaperLib.Order.BooleanAlgebra.Quotient
public import Mathlib.Order.Category.BoolAlg
public import Mathlib.Order.Category.CompleteLat

import PaperLib.Order.BooleanAlgebra.Atomic

/-!
# Complete Atomic Boolean Algebras, Complete Congruences, and Categorical Tarski Duality

This module constructs the concrete category `CompAtBoolAlg` of complete atomic Boolean algebras and
complete lattice homomorphisms, classifies complete Boolean congruences via kernel elements and
principal ideals together with complete quotients, and establishes categorical Tarski duality
`CompAtBoolAlg.{u}ᵒᵖ ≌ Type u` between complete atomic Boolean algebras and sets:

1. **Boolean preservation of `CompleteLatticeHom`**: Every `CompleteLatticeHom A B` between complete
   Boolean algebras preserves `ᶜ`, `\`, and `symmDiff` (`CompleteLatticeHom.map_compl`,
   `CompleteLatticeHom.map_sdiff`, `CompleteLatticeHom.map_symmDiff`).
2. **Bundled category `CompAtBoolAlg`**: Concrete category of `CompleteAtomicBooleanAlgebra`s with
   `CompleteLatticeHom` morphisms, `CompAtBoolAlg.Iso.mk`, and forgetful functors to `BoolAlg` and
   `CompleteLat`.
3. **Complete Boolean congruences and principal-ideal classification**: `CompleteBooleanCongruence`
   on any `CompleteBooleanAlgebra A` is completely determined by its kernel element
   `CompleteBooleanCongruence.kerElem`, yielding order isomorphisms with `A`
   (`CompleteBooleanCongruence.kerElemOrderIso`) and principal ideals
   (`CompleteBooleanCongruence.principalIdealOrderIso`), kernel congruences
   (`CompleteBooleanCongruence.ker`), complete (and complete atomic) Boolean quotients
   (`CompleteBooleanCongruence.Quotient`, `CompleteBooleanCongruence.mkHom`,
   `CompleteBooleanCongruence.lift`), and relativization order isomorphisms
   (`CompleteBooleanCongruence.quotientOrderIsoIic`).
4. **Categorical Tarski duality**: Left adjoints of complete lattice homomorphisms
   (`CompleteLatticeHom.leftAdjoint`, `CompleteLatticeHom.gc_leftAdjoint`) map atoms to atoms
   (`CompleteLatticeHom.isAtom_leftAdjoint`, `CompleteLatticeHom.atomPreimage`), assembling into the
   contravariant atom functor `CompAtBoolAlg.atomFunctor` and contravariant power-set functors
   `CompAtBoolAlg.powersetFunctorOp` and `CompAtBoolAlg.powersetFunctor`, whose unit
   `CompAtBoolAlg.tarskiUnitIso` and counit `CompAtBoolAlg.tarskiCounitIso` form the adjoint
   equivalence `CompAtBoolAlg.tarskiDualityEquivalence : CompAtBoolAlg.{u}ᵒᵖ ≌ Type u`.

## Main declarations

- `CompleteLatticeHom.map_compl`, `CompleteLatticeHom.map_sdiff`,
  `CompleteLatticeHom.map_symmDiff`: Boolean preservation lemmas for `CompleteLatticeHom`.
- `Order.CompAtBoolAlg`, `Order.CompAtBoolAlg.Hom`, `Order.CompAtBoolAlg.ofHom`,
  `Order.CompAtBoolAlg.Iso.mk`, `Order.CompAtBoolAlg.instHasForgetToBoolAlg`,
  `Order.CompAtBoolAlg.instHasForgetToCompleteLat`: the category of complete atomic Boolean
  algebras.
- `Order.CompleteBooleanCongruence`, `Order.CompleteBooleanCongruence.kerElem`,
  `Order.CompleteBooleanCongruence.ofKerElem`, `Order.CompleteBooleanCongruence.kerElemOrderIso`,
  `Order.CompleteBooleanCongruence.principalIdealOrderIso`, `Order.CompleteBooleanCongruence.ker`,
  `Order.CompleteBooleanCongruence.Quotient`, `Order.CompleteBooleanCongruence.mkHom`,
  `Order.CompleteBooleanCongruence.lift`, `Order.CompleteBooleanCongruence.quotientOrderIsoIic`:
  complete Boolean congruences, principal-ideal classification, and complete quotients.
- `CompleteLatticeHom.leftAdjoint`, `CompleteLatticeHom.gc_leftAdjoint`,
  `CompleteLatticeHom.isAtom_leftAdjoint`, `CompleteLatticeHom.atomPreimage`: left adjoint and atom
  preimage of a complete lattice homomorphism.
- `Order.CompAtBoolAlg.atomFunctor`, `Order.CompAtBoolAlg.powersetFunctorOp`,
  `Order.CompAtBoolAlg.powersetFunctor`, `Set.singletonAtomEquiv`,
  `Order.CompAtBoolAlg.tarskiUnitIso`, `Order.CompAtBoolAlg.tarskiCounitIso`,
  `Order.CompAtBoolAlg.tarskiDualityEquivalence`,
  `Order.CompAtBoolAlg.tarskiDuality_setULiftBool_nontrivial`: categorical Tarski duality and
  nontrivial witness under standard Lean axioms.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped symmDiff

universe u

/-! ### Boolean preservation helpers for `CompleteLatticeHom` -/

namespace CompleteLatticeHom

section BooleanPreservation

variable {A B : Type*} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]

/-- Every complete lattice homomorphism between complete Boolean algebras preserves complements. -/
theorem map_compl (f : CompleteLatticeHom A B) (a : A) : f aᶜ = (f a)ᶜ :=
  map_compl' f.toBoundedLatticeHom a

/-- Every complete lattice homomorphism between complete Boolean algebras preserves relative
differences. -/
theorem map_sdiff (f : CompleteLatticeHom A B) (a b : A) : f (a \ b) = f a \ f b :=
  map_sdiff' f.toBoundedLatticeHom a b

/-- Every complete lattice homomorphism between complete Boolean algebras preserves symmetric
differences. -/
theorem map_symmDiff (f : CompleteLatticeHom A B) (a b : A) :
    f (symmDiff a b) = symmDiff (f a) (f b) :=
  map_symmDiff' f.toBoundedLatticeHom a b

end BooleanPreservation

end CompleteLatticeHom

/-! ### Bundled category `Order.CompAtBoolAlg` of complete atomic Boolean algebras -/

namespace Order

/-- The bundled category of complete atomic Boolean algebras and complete lattice homomorphisms. -/
structure CompAtBoolAlg where
  /-- Construct a bundled `CompAtBoolAlg` from an underlying carrier and typeclass instance. -/
  of ::
  /-- The underlying complete atomic Boolean algebra carrier. -/
  carrier : Type u
  /-- The complete atomic Boolean algebra structure on `carrier`. -/
  [str : CompleteAtomicBooleanAlgebra carrier]

attribute [instance] CompAtBoolAlg.str

namespace CompAtBoolAlg

/-- Coercion from an object of `CompAtBoolAlg` to its underlying carrier type. -/
instance instCoeSort : CoeSort CompAtBoolAlg.{u} (Type u) :=
  ⟨CompAtBoolAlg.carrier⟩

attribute [coe] CompAtBoolAlg.carrier

/-- Bundled morphisms in `CompAtBoolAlg`, wrapping `CompleteLatticeHom X Y`. -/
@[ext]
structure Hom (X Y : CompAtBoolAlg.{u}) where
  /-- Internal constructor for `CompAtBoolAlg.Hom`. -/
  _mkInternal ::
  /-- The underlying `CompleteLatticeHom`. -/
  hom' : CompleteLatticeHom X Y

/-- Category structure on `CompAtBoolAlg.{u}`. -/
instance instCategory : Category CompAtBoolAlg.{u} where
  Hom X Y := Hom X Y
  id X := ⟨CompleteLatticeHom.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category structure on `CompAtBoolAlg` with `CompleteLatticeHom` morphisms. -/
instance instConcreteCategory : ConcreteCategory CompAtBoolAlg.{u} (CompleteLatticeHom · ·) where
  hom := Hom.hom'
  ofHom := Hom._mkInternal

/-- Extract the underlying `CompleteLatticeHom` from a morphism in `CompAtBoolAlg`. -/
abbrev Hom.hom {X Y : CompAtBoolAlg.{u}} (f : Hom X Y) : CompleteLatticeHom X Y :=
  ConcreteCategory.hom (C := CompAtBoolAlg) f

/-- Bundle a `CompleteLatticeHom` as a morphism in `CompAtBoolAlg`. -/
abbrev ofHom {X Y : Type u} [CompleteAtomicBooleanAlgebra X] [CompleteAtomicBooleanAlgebra Y]
    (f : CompleteLatticeHom X Y) : of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := CompAtBoolAlg) f

@[simp]
lemma coe_id {X : CompAtBoolAlg.{u}} : (𝟙 X : X → X) = id := rfl

@[simp]
lemma coe_comp {X Y Z : CompAtBoolAlg.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} :
    (f ≫ g : X → Z) = g ∘ f := rfl

@[simp]
lemma forget_map {X Y : CompAtBoolAlg.{u}} (f : X ⟶ Y) :
    (forget CompAtBoolAlg).map f = ↾(f : X → Y) := rfl

/-- Pointwise extensionality for morphisms in `CompAtBoolAlg`. -/
@[ext]
lemma ext {X Y : CompAtBoolAlg.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w

/-- Underlying carrier of `CompAtBoolAlg.of X`. -/
theorem coe_of (X : Type u) [CompleteAtomicBooleanAlgebra X] : (CompAtBoolAlg.of X : Type u) = X :=
  rfl

@[simp]
lemma hom_id {X : CompAtBoolAlg.{u}} : (𝟙 X : X ⟶ X).hom = CompleteLatticeHom.id _ := rfl

lemma id_apply (X : CompAtBoolAlg.{u}) (x : X) : (𝟙 X : X ⟶ X) x = x := by simp

@[simp]
lemma hom_comp {X Y Z : CompAtBoolAlg.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

lemma comp_apply {X Y Z : CompAtBoolAlg.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := by simp

/-- Homomorphism-level extensionality for morphisms in `CompAtBoolAlg`. -/
@[ext]
lemma hom_ext {X Y : CompAtBoolAlg.{u}} {f g : X ⟶ Y} (hf : f.hom = g.hom) : f = g :=
  Hom.ext hf

@[simp]
lemma hom_ofHom {X Y : Type u} [CompleteAtomicBooleanAlgebra X] [CompleteAtomicBooleanAlgebra Y]
    (f : CompleteLatticeHom X Y) : (ofHom f).hom = f := rfl

@[simp]
lemma ofHom_hom {X Y : CompAtBoolAlg.{u}} (f : X ⟶ Y) : ofHom (Hom.hom f) = f := rfl

@[simp]
lemma ofHom_id {X : Type u} [CompleteAtomicBooleanAlgebra X] :
    ofHom (CompleteLatticeHom.id X) = 𝟙 (of X) := rfl

@[simp]
lemma ofHom_comp {X Y Z : Type u} [CompleteAtomicBooleanAlgebra X]
    [CompleteAtomicBooleanAlgebra Y] [CompleteAtomicBooleanAlgebra Z]
    (f : CompleteLatticeHom X Y) (g : CompleteLatticeHom Y Z) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl

lemma ofHom_apply {X Y : Type u} [CompleteAtomicBooleanAlgebra X] [CompleteAtomicBooleanAlgebra Y]
    (f : CompleteLatticeHom X Y) (x : X) : ofHom f x = f x := rfl

lemma inv_hom_apply {X Y : CompAtBoolAlg.{u}} (e : X ≅ Y) (x : X) : e.inv (e.hom x) = x := by
  simp

lemma hom_inv_apply {X Y : CompAtBoolAlg.{u}} (e : X ≅ Y) (y : Y) : e.hom (e.inv y) = y := by
  simp

/-- Construct an isomorphism in `CompAtBoolAlg` from an order isomorphism. -/
def Iso.mk {α β : CompAtBoolAlg.{u}} (e : α ≃o β) : α ≅ β where
  hom := ofHom e
  inv := ofHom e.symm
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y

@[simp, grind =]
lemma Iso.mk_hom {α β : CompAtBoolAlg.{u}} (e : α ≃o β) :
    (Iso.mk e).hom = ofHom e := rfl

@[simp, grind =]
lemma Iso.mk_inv {α β : CompAtBoolAlg.{u}} (e : α ≃o β) :
    (Iso.mk e).inv = ofHom e.symm := rfl

/-- Forgetful functor from `CompAtBoolAlg` to `BoolAlg`. -/
instance instHasForgetToBoolAlg : HasForget₂ CompAtBoolAlg.{u} BoolAlg.{u} where
  forget₂.obj X := BoolAlg.of X
  forget₂.map f := BoolAlg.ofHom f.hom.toBoundedLatticeHom

/-- Forgetful functor from `CompAtBoolAlg` to `CompleteLat`. -/
instance instHasForgetToCompleteLat : HasForget₂ CompAtBoolAlg.{u} CompleteLat.{u} where
  forget₂.obj X := CompleteLat.of X
  forget₂.map f := ConcreteCategory.ofHom f.hom

/-- Trivial one-element complete atomic Boolean algebra `PUnit` witnesses `Inhabited`. -/
instance instInhabited : Inhabited CompAtBoolAlg.{u} :=
  ⟨of PUnit⟩

end CompAtBoolAlg

/-! ### Complete Boolean congruences, principal-ideal classification, and quotients -/

/-- A complete Boolean congruence on a complete Boolean algebra `A`: an equivalence relation
compatible with complementation and arbitrary relationally coupled suprema and infima. -/
@[ext]
structure CompleteBooleanCongruence (A : Type u) [CompleteBooleanAlgebra A] where
  /-- The underlying equivalence relation on `A`. -/
  toSetoid : Setoid A
  /-- Complementation respects the congruence. -/
  compl' : ∀ {a b : A}, toSetoid.r a b → toSetoid.r aᶜ bᶜ
  /-- Arbitrary suprema respect relationally coupled subsets. -/
  sSup_rel' : ∀ {r : A → A → Prop}, (∀ a b, r a b → toSetoid.r a b) →
    toSetoid.r (sSup {a | ∃ b, r a b}) (sSup {b | ∃ a, r a b})
  /-- Arbitrary infima respect relationally coupled subsets. -/
  sInf_rel' : ∀ {r : A → A → Prop}, (∀ a b, r a b → toSetoid.r a b) →
    toSetoid.r (sInf {a | ∃ b, r a b}) (sInf {b | ∃ a, r a b})

namespace CompleteBooleanCongruence

section Classification

variable {A : Type u} [CompleteBooleanAlgebra A]

/-- Binary-predicate `FunLike` coercion of a `CompleteBooleanCongruence`. -/
instance instFunLike : FunLike (CompleteBooleanCongruence A) A (A → Prop) where
  coe c := c.toSetoid.r
  coe_injective _ _ h :=
    CompleteBooleanCongruence.ext <| Setoid.ext fun a b ↦ (congrFun (congrFun h a) b).to_iff

lemma toSetoid_rel_eq (c : CompleteBooleanCongruence A) (a b : A) :
    c.toSetoid.r a b ↔ c a b := Iff.rfl

/-- Relational extensionality for `CompleteBooleanCongruence`. -/
theorem rel_ext {c₁ c₂ : CompleteBooleanCongruence A} (h : ∀ a b : A, c₁ a b ↔ c₂ a b) :
    c₁ = c₂ :=
  DFunLike.ext c₁ c₂ fun a ↦ funext fun b ↦ propext (h a b)

/-- Reflexivity of a complete Boolean congruence. -/
@[refl]
theorem refl (c : CompleteBooleanCongruence A) (a : A) : c a a :=
  c.toSetoid.refl a

/-- Symmetry of a complete Boolean congruence. -/
@[symm]
theorem symm {c : CompleteBooleanCongruence A} {a b : A} (h : c a b) : c b a :=
  c.toSetoid.symm h

/-- Transitivity of a complete Boolean congruence. -/
@[trans]
theorem trans {c : CompleteBooleanCongruence A} {a b d : A} (hab : c a b) (hbd : c b d) :
    c a d :=
  c.toSetoid.trans hab hbd

/-- Complementation respects a complete Boolean congruence. -/
theorem compl {c : CompleteBooleanCongruence A} {a b : A} (h : c a b) : c aᶜ bᶜ :=
  c.compl' h

/-- Indexed suprema over any `ι : Sort*` respect a complete Boolean congruence. -/
theorem iSup_rel {c : CompleteBooleanCongruence A} {ι : Sort*} {f g : ι → A}
    (h : ∀ i : ι, c (f i) (g i)) : c (⨆ i, f i) (⨆ i, g i) := by
  let r : A → A → Prop := fun a b ↦ ∃ i : ι, f i = a ∧ g i = b
  have hdom : Set.range f = {a : A | ∃ b, r a b} := by
    ext a
    exact ⟨fun ⟨i, hfi⟩ ↦ ⟨g i, i, hfi, rfl⟩, fun ⟨_, i, hfi, _⟩ ↦ ⟨i, hfi⟩⟩
  have hcod : Set.range g = {b : A | ∃ a, r a b} := by
    ext b
    exact ⟨fun ⟨i, hgi⟩ ↦ ⟨f i, i, rfl, hgi⟩, fun ⟨_, i, _, hgi⟩ ↦ ⟨i, hgi⟩⟩
  have hr : ∀ a b, r a b → c a b := by
    rintro _ _ ⟨i, rfl, rfl⟩
    exact h i
  change c.toSetoid.r (sSup (Set.range f)) (sSup (Set.range g))
  rw [hdom, hcod]
  exact c.sSup_rel' hr

/-- Indexed infima over any `ι : Sort*` respect a complete Boolean congruence. -/
theorem iInf_rel {c : CompleteBooleanCongruence A} {ι : Sort*} {f g : ι → A}
    (h : ∀ i : ι, c (f i) (g i)) : c (⨅ i, f i) (⨅ i, g i) := by
  let r : A → A → Prop := fun a b ↦ ∃ i : ι, f i = a ∧ g i = b
  have hdom : Set.range f = {a : A | ∃ b, r a b} := by
    ext a
    exact ⟨fun ⟨i, hfi⟩ ↦ ⟨g i, i, hfi, rfl⟩, fun ⟨_, i, hfi, _⟩ ↦ ⟨i, hfi⟩⟩
  have hcod : Set.range g = {b : A | ∃ a, r a b} := by
    ext b
    exact ⟨fun ⟨i, hgi⟩ ↦ ⟨f i, i, rfl, hgi⟩, fun ⟨_, i, _, hgi⟩ ↦ ⟨i, hgi⟩⟩
  have hr : ∀ a b, r a b → c a b := by
    rintro _ _ ⟨i, rfl, rfl⟩
    exact h i
  change c.toSetoid.r (sInf (Set.range f)) (sInf (Set.range g))
  rw [hdom, hcod]
  exact c.sInf_rel' hr

/-- Binary joins respect a complete Boolean congruence. -/
theorem sup_rel {c : CompleteBooleanCongruence A} {a₁ a₂ b₁ b₂ : A}
    (ha : c a₁ b₁) (hb : c a₂ b₂) : c (a₁ ⊔ a₂) (b₁ ⊔ b₂) := by
  have h := c.iSup_rel (f := fun x : Bool ↦ bif x then a₁ else a₂)
    (g := fun x : Bool ↦ bif x then b₁ else b₂) (fun x ↦ by cases x <;> assumption)
  rwa [iSup_bool_eq, iSup_bool_eq, Bool.cond_true, Bool.cond_false,
    Bool.cond_true, Bool.cond_false] at h

/-- Binary meets respect a complete Boolean congruence. -/
theorem inf_rel {c : CompleteBooleanCongruence A} {a₁ a₂ b₁ b₂ : A}
    (ha : c a₁ b₁) (hb : c a₂ b₂) : c (a₁ ⊓ a₂) (b₁ ⊓ b₂) := by
  have h := c.iInf_rel (f := fun x : Bool ↦ bif x then a₁ else a₂)
    (g := fun x : Bool ↦ bif x then b₁ else b₂) (fun x ↦ by cases x <;> assumption)
  rwa [iInf_bool_eq, iInf_bool_eq, Bool.cond_true, Bool.cond_false,
    Bool.cond_true, Bool.cond_false] at h

/-- Relative differences respect a complete Boolean congruence. -/
theorem sdiff_rel {c : CompleteBooleanCongruence A} {a₁ a₂ b₁ b₂ : A}
    (ha : c a₁ b₁) (hb : c a₂ b₂) : c (a₁ \ a₂) (b₁ \ b₂) := by
  rw [sdiff_eq, sdiff_eq]
  exact c.inf_rel ha (c.compl hb)

/-- Symmetric differences respect a complete Boolean congruence. -/
theorem symmDiff_rel {c : CompleteBooleanCongruence A} {a₁ a₂ b₁ b₂ : A}
    (ha : c a₁ b₁) (hb : c a₂ b₂) : c (symmDiff a₁ a₂) (symmDiff b₁ b₂) :=
  c.sup_rel (c.sdiff_rel ha hb) (c.sdiff_rel hb ha)

/-- Two elements are congruent iff their symmetric difference is congruent to `⊥`. -/
theorem rel_iff_symmDiff_rel_bot (c : CompleteBooleanCongruence A) (a b : A) :
    c a b ↔ c (symmDiff a b) ⊥ := by
  refine ⟨fun hab ↦ ?_, fun hbot ↦ ?_⟩
  · simpa only [symmDiff_self] using c.symmDiff_rel hab (c.refl b)
  · have h := c.symmDiff_rel (c.refl a) hbot
    rw [symmDiff_symmDiff_cancel_left, symmDiff_bot] at h
    exact c.symm h

/-- The kernel element $\bigsqcup \{a \mathbin{\Delta} b \mid c\,a\,b\}$ of a complete Boolean
congruence `c`. -/
def kerElem (c : CompleteBooleanCongruence A) : A :=
  sSup {x : A | ∃ a b : A, c a b ∧ x = symmDiff a b}

lemma kerElem_def (c : CompleteBooleanCongruence A) :
    c.kerElem = sSup {x : A | ∃ a b : A, c a b ∧ x = symmDiff a b} := rfl

/-- The kernel element `c.kerElem` coincides with `sSup {x : A | c x ⊥}`. -/
theorem kerElem_eq_sSup_bot (c : CompleteBooleanCongruence A) :
    c.kerElem = sSup {x : A | c x ⊥} := by
  rw [kerElem_def]
  congr 1
  ext x
  refine ⟨?_, fun hx ↦ ⟨x, ⊥, hx, (symmDiff_bot x).symm⟩⟩
  rintro ⟨a, b, hab, rfl⟩
  exact (c.rel_iff_symmDiff_rel_bot a b).mp hab

/-- The kernel element `c.kerElem` is itself congruent to `⊥`. -/
theorem rel_kerElem_bot (c : CompleteBooleanCongruence A) : c c.kerElem ⊥ := by
  rw [kerElem_eq_sSup_bot, sSup_eq_iSup']
  simpa only [iSup_bot] using
    c.iSup_rel (f := fun x : {x : A | c x ⊥} ↦ x.1) (g := fun _ ↦ (⊥ : A)) (fun x ↦ x.2)

/-- An element `x` is congruent to `⊥` under `c` if and only if `x ≤ c.kerElem`. -/
@[simp, grind =]
theorem rel_bot_iff (c : CompleteBooleanCongruence A) {x : A} :
    c x ⊥ ↔ x ≤ c.kerElem := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [kerElem_eq_sSup_bot]
    exact le_sSup hx
  · have h := c.inf_rel (c.refl x) c.rel_kerElem_bot
    rwa [inf_eq_left.mpr hx, inf_bot_eq] at h

/-- Principal-ideal classification of complete Boolean congruences: `c a b` holds if and only if
`symmDiff a b ≤ c.kerElem`. -/
theorem rel_iff_symmDiff_le_kerElem (c : CompleteBooleanCongruence A) {a b : A} :
    c a b ↔ symmDiff a b ≤ c.kerElem :=
  (c.rel_iff_symmDiff_rel_bot a b).trans c.rel_bot_iff

/-- The complete Boolean congruence `θ_x` associated with a kernel element `x : A`, relating `a`
and `b` iff `symmDiff a b ≤ x`. -/
def ofKerElem (x : A) : CompleteBooleanCongruence A where
  toSetoid := (Order.Ideal.principal x).symmDiffSetoid
  compl' h := Order.Ideal.symmDiffSetoid_compl h
  sSup_rel' {r} hr := by
    have hsdiff : ∀ r' : A → A → Prop, (∀ a b, r' a b → symmDiff a b ≤ x) →
        sSup {a | ∃ b, r' a b} \ sSup {b | ∃ a, r' a b} ≤ x := fun r' hr' ↦ by
      rw [sdiff_eq, sSup_inf_eq]
      refine iSup₂_le ?_
      rintro a ⟨b, hab⟩
      calc
        a ⊓ (sSup {b' | ∃ a', r' a' b'})ᶜ ≤ a ⊓ bᶜ :=
          inf_le_inf_left a (compl_anti (le_sSup ⟨a, hab⟩))
        _ = a \ b := sdiff_eq.symm
        _ ≤ symmDiff a b := le_sup_left
        _ ≤ x := hr' a b hab
    exact Order.Ideal.mem_principal.mpr <| sup_le (hsdiff r hr)
      (hsdiff (fun b a ↦ r a b) fun b a hab ↦ symmDiff_comm a b ▸ hr a b hab)
  sInf_rel' {r} hr := by
    have hsdiff : ∀ r' : A → A → Prop, (∀ a b, r' a b → symmDiff a b ≤ x) →
        sInf {a | ∃ b, r' a b} \ sInf {b | ∃ a, r' a b} ≤ x := fun r' hr' ↦ by
      rw [sdiff_eq, compl_sInf, inf_iSup₂_eq]
      refine iSup₂_le ?_
      rintro b ⟨a, hab⟩
      calc
        sInf {a' | ∃ b', r' a' b'} ⊓ bᶜ ≤ a ⊓ bᶜ :=
          inf_le_inf_right bᶜ (sInf_le ⟨b, hab⟩)
        _ = a \ b := sdiff_eq.symm
        _ ≤ symmDiff a b := le_sup_left
        _ ≤ x := hr' a b hab
    exact Order.Ideal.mem_principal.mpr <| sup_le (hsdiff r hr)
      (hsdiff (fun b a ↦ r a b) fun b a hab ↦ symmDiff_comm a b ▸ hr a b hab)

@[simp, grind =]
theorem ofKerElem_apply (x a b : A) : ofKerElem x a b ↔ symmDiff a b ≤ x :=
  Iff.rfl

@[simp, grind =]
theorem kerElem_ofKerElem (x : A) : (ofKerElem x).kerElem = x := by
  rw [kerElem_eq_sSup_bot]
  simp only [ofKerElem_apply, symmDiff_bot]
  exact le_antisymm (sSup_le fun _ hy ↦ hy) (le_sSup le_rfl)

@[simp, grind =]
theorem ofKerElem_kerElem (c : CompleteBooleanCongruence A) : ofKerElem c.kerElem = c :=
  rel_ext fun _ _ ↦ c.rel_iff_symmDiff_le_kerElem.symm

/-- Inclusion partial order on `CompleteBooleanCongruence A`. -/
instance instPartialOrder : PartialOrder (CompleteBooleanCongruence A) where
  le c₁ c₂ := ∀ ⦃a b : A⦄, c₁ a b → c₂ a b
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ _ _ h := h₂₃ (h₁₂ h)
  le_antisymm _ _ h₁₂ h₂₁ := rel_ext fun a b ↦ ⟨@h₁₂ a b, @h₂₁ a b⟩

lemma le_def {c₁ c₂ : CompleteBooleanCongruence A} :
    c₁ ≤ c₂ ↔ ∀ ⦃a b : A⦄, c₁ a b → c₂ a b := Iff.rfl

/-- Order isomorphism between complete Boolean congruences on `A` and elements of `A`, sending
`c ↦ c.kerElem` with inverse `ofKerElem`. -/
def kerElemOrderIso : CompleteBooleanCongruence A ≃o A where
  toFun := kerElem
  invFun := ofKerElem
  left_inv := ofKerElem_kerElem
  right_inv := kerElem_ofKerElem
  map_rel_iff' {c₁ c₂} := by
    refine ⟨fun h a b hab ↦ ?_, fun h ↦ ?_⟩
    · exact c₂.rel_iff_symmDiff_le_kerElem.mpr ((c₁.rel_iff_symmDiff_le_kerElem.mp hab).trans h)
    · exact c₂.rel_bot_iff.mp (h c₁.rel_kerElem_bot)

@[simp, grind =]
lemma kerElemOrderIso_apply (c : CompleteBooleanCongruence A) :
    kerElemOrderIso c = c.kerElem := rfl

@[simp, grind =]
lemma kerElemOrderIso_symm_apply (x : A) :
    kerElemOrderIso.symm x = ofKerElem x := rfl

/-- Order isomorphism between complete Boolean congruences on `A` and principal order ideals of
`A`. -/
def principalIdealOrderIso :
    CompleteBooleanCongruence A ≃o {I : Order.Ideal A // ∃ x : A, I = Order.Ideal.principal x} :=
  kerElemOrderIso.trans
    { toFun := fun x ↦ ⟨Order.Ideal.principal x, ⟨x, rfl⟩⟩
      invFun := fun I ↦ sSup (I.1 : Set A)
      left_inv := fun x ↦ le_antisymm
        (sSup_le fun _ hy ↦ Order.Ideal.mem_principal.mp hy)
        (le_sSup Order.Ideal.mem_principal_self)
      right_inv := by
        rintro ⟨I, x, rfl⟩
        refine Subtype.ext (congrArg Order.Ideal.principal ?_)
        exact le_antisymm
          (sSup_le fun _ hy ↦ Order.Ideal.mem_principal.mp hy)
          (le_sSup Order.Ideal.mem_principal_self)
      map_rel_iff' := by
        intro x y
        change Order.Ideal.principal x ≤ Order.Ideal.principal y ↔ x ≤ y
        exact ⟨fun h ↦ Order.Ideal.mem_principal.mp (h Order.Ideal.mem_principal_self),
          fun h _ hz ↦ Order.Ideal.mem_principal.mpr ((Order.Ideal.mem_principal.mp hz).trans h)⟩ }

@[simp, grind =]
lemma coe_principalIdealOrderIso_apply (c : CompleteBooleanCongruence A) :
    (principalIdealOrderIso c).1 = Order.Ideal.principal c.kerElem := rfl

end Classification

section KernelAndQuotient

variable {A B : Type*} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]

/-- The kernel complete Boolean congruence of a `CompleteLatticeHom`, relating `a` and `b` iff
`f a = f b`. -/
def ker (f : CompleteLatticeHom A B) : CompleteBooleanCongruence A where
  toSetoid :=
    { r := fun a b ↦ f a = f b
      iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩ }
  compl' {a b} (h : f a = f b) := by
    change f aᶜ = f bᶜ
    rw [CompleteLatticeHom.map_compl, CompleteLatticeHom.map_compl, h]
  sSup_rel' {r} hr := by
    change f (sSup {a | ∃ b, r a b}) = f (sSup {b | ∃ a, r a b})
    rw [map_sSup, map_sSup]
    congr 1
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ⟨b, hab⟩, rfl⟩
      exact ⟨b, ⟨a, hab⟩, (hr a b hab).symm⟩
    · rintro ⟨b, ⟨a, hab⟩, rfl⟩
      exact ⟨a, ⟨b, hab⟩, hr a b hab⟩
  sInf_rel' {r} hr := by
    change f (sInf {a | ∃ b, r a b}) = f (sInf {b | ∃ a, r a b})
    rw [map_sInf, map_sInf]
    congr 1
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ⟨b, hab⟩, rfl⟩
      exact ⟨b, ⟨a, hab⟩, (hr a b hab).symm⟩
    · rintro ⟨b, ⟨a, hab⟩, rfl⟩
      exact ⟨a, ⟨b, hab⟩, hr a b hab⟩

@[simp, grind =]
theorem ker_apply (f : CompleteLatticeHom A B) (a b : A) :
    ker f a b ↔ f a = f b := Iff.rfl

/-- The kernel element of `CompleteBooleanCongruence.ker f` equals `sSup {x : A | f x = ⊥}`. -/
theorem kerElem_ker (f : CompleteLatticeHom A B) :
    (ker f).kerElem = sSup {x : A | f x = ⊥} := by
  rw [kerElem_eq_sSup_bot]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, ker_apply, map_bot]

end KernelAndQuotient

section QuotientAlgebra

variable {A : Type u} [CompleteBooleanAlgebra A]

/-- The quotient type `A / c` of a complete Boolean algebra `A` by a complete Boolean congruence
`c`. -/
abbrev Quotient (c : CompleteBooleanCongruence A) : Type u :=
  _root_.Quotient c.toSetoid

/-- Complete lattice relativization homomorphism `A → Set.Iic u` sending `a ↦ ⟨a ⊓ u, _⟩`. -/
private noncomputable def restrictIicCompleteHom (u : A) :
    CompleteLatticeHom A (Set.Iic u) where
  toFun a := ⟨a ⊓ u, inf_le_right⟩
  map_sSup' S := Subtype.ext <| by
    dsimp only
    rw [sSup_inf_eq, Set.Iic.coe_sSup, Set.image_image, sSup_image]
  map_sInf' S := Subtype.ext <| by
    dsimp only
    rw [Set.Iic.coe_sInf, Set.image_image, sInf_image]
    exact le_antisymm
      (le_inf inf_le_right (le_iInf₂ fun a ha ↦ inf_le_inf_right u (sInf_le ha)))
      (le_inf (le_sInf fun a ha ↦ inf_le_right.trans ((biInf_le _ ha).trans inf_le_left))
        inf_le_left)

/-- Explicit equivalence between `c.Quotient` and the principal lower interval
`Set.Iic c.kerElemᶜ`. -/
def quotientEquivIic (c : CompleteBooleanCongruence A) :
    c.Quotient ≃ Set.Iic c.kerElemᶜ where
  toFun := _root_.Quotient.lift (s := c.toSetoid)
    (fun a : A ↦ (⟨a ⊓ c.kerElemᶜ, inf_le_right⟩ : Set.Iic c.kerElemᶜ))
    (fun a b hab ↦ Subtype.ext <| by
      change c a b at hab
      have hd : Disjoint (a ∆ b) c.kerElemᶜ :=
        disjoint_compl_right.mono_left (c.rel_iff_symmDiff_le_kerElem.mp hab)
      rwa [disjoint_iff, inf_symmDiff_distrib_right, symmDiff_eq_bot] at hd)
  invFun y := _root_.Quotient.mk c.toSetoid y.1
  left_inv q := _root_.Quotient.inductionOn q fun a ↦ _root_.Quotient.sound <| by
    change c (a ⊓ c.kerElemᶜ) a
    rw [c.rel_iff_symmDiff_le_kerElem, symmDiff_of_le inf_le_left, sdiff_inf_self_left, sdiff_eq,
      compl_compl]
    exact inf_le_right
  right_inv y := Subtype.ext (inf_eq_left.mpr y.2)

/-- Canonical `CompleteBooleanAlgebra` structure on `c.Quotient`, transferred along
`c.quotientEquivIic` from `Set.Iic c.kerElemᶜ`. -/
noncomputable instance instCompleteBooleanAlgebraQuotient (c : CompleteBooleanCongruence A) :
    CompleteBooleanAlgebra c.Quotient :=
  c.quotientEquivIic.completeBooleanAlgebra

/-- Relativization order isomorphism between `c.Quotient` and the principal lower interval
`Set.Iic c.kerElemᶜ`. -/
def quotientOrderIsoIic (c : CompleteBooleanCongruence A) :
    c.Quotient ≃o Set.Iic c.kerElemᶜ where
  toEquiv := c.quotientEquivIic
  map_rel_iff' := Iff.rfl

@[simp, grind =]
lemma quotientOrderIsoIic_symm_apply (c : CompleteBooleanCongruence A) (y : Set.Iic c.kerElemᶜ) :
    c.quotientOrderIsoIic.symm y = _root_.Quotient.mk c.toSetoid y.1 := rfl

/-- The canonical surjective complete lattice quotient homomorphism `A → c.Quotient`. -/
noncomputable def mkHom (c : CompleteBooleanCongruence A) : CompleteLatticeHom A c.Quotient where
  toFun := _root_.Quotient.mk c.toSetoid
  map_sSup' S := by
    have heq : (_root_.Quotient.mk c.toSetoid : A → c.Quotient) =
        ⇑((c.quotientOrderIsoIic.symm : CompleteLatticeHom (Set.Iic c.kerElemᶜ) c.Quotient).comp
          (restrictIicCompleteHom c.kerElemᶜ)) :=
      funext fun a ↦ (c.quotientEquivIic.symm_apply_apply (_root_.Quotient.mk c.toSetoid a)).symm
    rw [heq]
    exact map_sSup _ S
  map_sInf' S := by
    have heq : (_root_.Quotient.mk c.toSetoid : A → c.Quotient) =
        ⇑((c.quotientOrderIsoIic.symm : CompleteLatticeHom (Set.Iic c.kerElemᶜ) c.Quotient).comp
          (restrictIicCompleteHom c.kerElemᶜ)) :=
      funext fun a ↦ (c.quotientEquivIic.symm_apply_apply (_root_.Quotient.mk c.toSetoid a)).symm
    rw [heq]
    exact map_sInf _ S

@[simp, grind =]
lemma mkHom_apply (c : CompleteBooleanCongruence A) (a : A) :
    c.mkHom a = _root_.Quotient.mk c.toSetoid a := rfl

/-- `CompleteBooleanCongruence.mkHom` is surjective. -/
theorem mkHom_surjective (c : CompleteBooleanCongruence A) : Function.Surjective c.mkHom :=
  _root_.Quotient.mk_surjective

/-- Two elements have equal images under `c.mkHom` if and only if they are related by `c`. -/
@[grind =]
theorem mkHom_eq_iff (c : CompleteBooleanCongruence A) {a b : A} :
    c.mkHom a = c.mkHom b ↔ c a b :=
  _root_.Quotient.eq (r := c.toSetoid)

@[grind =]
theorem coe_quotientOrderIsoIic_mkHom (c : CompleteBooleanCongruence A) (a : A) :
    (c.quotientOrderIsoIic (c.mkHom a) : A) = a ⊓ c.kerElemᶜ := rfl

/-- Any `CompleteLatticeHom A B` respecting `c` factors on `c.Quotient` through
`c.quotientOrderIsoIic`. -/
lemma exists_completeLatticeHom_quotient_eq {B : Type*} [CompleteBooleanAlgebra B]
    (c : CompleteBooleanCongruence A) {f : CompleteLatticeHom A B}
    (hf : ∀ a b : A, c a b → f a = f b) :
    ∃ h : CompleteLatticeHom c.Quotient B, _root_.Quotient.lift f hf = ⇑h := by
  refine ⟨({ toFun := fun y : Set.Iic c.kerElemᶜ ↦ f y.1
             map_sSup' := fun T ↦ by rw [Set.Iic.coe_sSup, map_sSup, Set.image_image]
             map_sInf' := fun T ↦ by
               have htop : f c.kerElemᶜ = ⊤ := by
                 rw [CompleteLatticeHom.map_compl, hf _ _ c.rel_kerElem_bot, map_bot, compl_bot]
               rw [Set.Iic.coe_sInf, map_inf, htop, top_inf_eq, map_sInf, Set.image_image] } :
      CompleteLatticeHom (Set.Iic c.kerElemᶜ) B).comp
      (c.quotientOrderIsoIic : CompleteLatticeHom c.Quotient _), ?_⟩
  funext q
  refine _root_.Quotient.inductionOn q fun a ↦ hf a (a ⊓ c.kerElemᶜ) (c.symm ?_)
  rw [c.rel_iff_symmDiff_le_kerElem, symmDiff_of_le inf_le_left, sdiff_inf_self_left, sdiff_eq,
    compl_compl]
  exact inf_le_right

/-- Universal descent equivalence for `c.Quotient`: complete lattice homomorphisms `A → B`
annihilating `c` correspond bijectively to complete lattice homomorphisms `c.Quotient → B`. -/
noncomputable def lift {B : Type*} [CompleteBooleanAlgebra B] (c : CompleteBooleanCongruence A) :
    {f : CompleteLatticeHom A B // ∀ a b : A, c a b → f a = f b} ≃
      CompleteLatticeHom c.Quotient B where
  toFun f :=
    { toFun := _root_.Quotient.lift f.1 f.2
      map_sSup' := fun S ↦ by
        obtain ⟨h, hh⟩ := c.exists_completeLatticeHom_quotient_eq f.2
        rw [hh]; exact map_sSup h S
      map_sInf' := fun S ↦ by
        obtain ⟨h, hh⟩ := c.exists_completeLatticeHom_quotient_eq f.2
        rw [hh]; exact map_sInf h S }
  invFun g := ⟨g.comp c.mkHom, fun a b hab ↦ congrArg g ((c.mkHom_eq_iff).mpr hab)⟩
  left_inv _ := Subtype.ext (CompleteLatticeHom.ext fun _ ↦ rfl)
  right_inv g := CompleteLatticeHom.ext fun q ↦ _root_.Quotient.inductionOn q fun _ ↦ rfl

@[grind =]
theorem lift_mkHom {B : Type*} [CompleteBooleanAlgebra B] (c : CompleteBooleanCongruence A)
    (f : {f : CompleteLatticeHom A B // ∀ a b : A, c a b → f a = f b}) (a : A) :
    c.lift f (c.mkHom a) = f.1 a := rfl

@[simp, grind =]
theorem lift_symm_apply {B : Type*} [CompleteBooleanAlgebra B] (c : CompleteBooleanCongruence A)
    (g : CompleteLatticeHom c.Quotient B) :
    (c.lift.symm g).1 = g.comp c.mkHom := rfl

end QuotientAlgebra

section AtomicQuotient

variable {A : Type u} [CompleteAtomicBooleanAlgebra A]

/-- When `A` is a complete atomic Boolean algebra, every complete quotient `c.Quotient` is also a
complete atomic Boolean algebra, extending `instCompleteBooleanAlgebraQuotient` without
diamonds. -/
noncomputable instance instCompleteAtomicBooleanAlgebraQuotient
    (c : CompleteBooleanCongruence A) :
    CompleteAtomicBooleanAlgebra c.Quotient :=
  let _ : IsAtomic (Set.Iic c.kerElemᶜ) :=
    ⟨fun y ↦ by
      rcases eq_bot_or_exists_atom_le y.1 with hy | ⟨a, ha, hay⟩
      · exact Or.inl (Subtype.ext hy)
      · refine Or.inr ⟨⟨a, hay.trans y.2⟩, ⟨fun h ↦ ha.ne_bot (congrArg Subtype.val h),
          fun z hza ↦ Subtype.ext (ha.2 z.1 hza)⟩, hay⟩⟩
  let _ : CompleteAtomicBooleanAlgebra (Set.Iic c.kerElemᶜ) :=
    CompleteBooleanAlgebra.toCompleteAtomicBooleanAlgebra
  { instCompleteBooleanAlgebraQuotient c with
    iInf_iSup_eq := (c.quotientOrderIsoIic.injective.completelyDistribLatticeMinimalAxioms
      CompletelyDistribLattice.MinimalAxioms.of _
      (fun s ↦ (map_sSup c.quotientOrderIsoIic s).trans sSup_image)
      (fun s ↦ (map_sInf c.quotientOrderIsoIic s).trans sInf_image)).iInf_iSup_eq }

end AtomicQuotient

end CompleteBooleanCongruence

end Order

/-! ### Left adjoints, atom preimages, and categorical Tarski duality -/

namespace CompleteLatticeHom

section LeftAdjoint

variable {A B C : Type*} [CompleteLattice A] [CompleteLattice B] [CompleteLattice C]

/-- The left adjoint `α_♭ : B → A` of a complete lattice homomorphism `α : A → B`, defined by
`α.leftAdjoint b = sInf {a : A | b ≤ α a}`. -/
def leftAdjoint (α : CompleteLatticeHom A B) : B → A :=
  fun b ↦ sInf {a : A | b ≤ α a}

lemma leftAdjoint_def (α : CompleteLatticeHom A B) (b : B) :
    α.leftAdjoint b = sInf {a : A | b ≤ α a} := rfl

/-- `CompleteLatticeHom.leftAdjoint α` and `α` form a Galois connection `α.leftAdjoint ⊣ α`. -/
theorem gc_leftAdjoint (α : CompleteLatticeHom A B) :
    GaloisConnection α.leftAdjoint α := fun b a ↦ by
  refine ⟨fun h ↦ ?_, fun h ↦ sInf_le h⟩
  calc
    b ≤ sInf (α '' {x : A | b ≤ α x}) := le_sInf (by rintro _ ⟨x, hx, rfl⟩; exact hx)
    _ = α (α.leftAdjoint b) := (map_sInf α _).symm
    _ ≤ α a := OrderHomClass.mono α h

@[simp, grind =]
theorem leftAdjoint_le_iff (α : CompleteLatticeHom A B) {b : B} {a : A} :
    α.leftAdjoint b ≤ a ↔ b ≤ α a :=
  α.gc_leftAdjoint b a

@[simp, grind =]
theorem leftAdjoint_id : (CompleteLatticeHom.id A).leftAdjoint = id :=
  funext fun _ ↦ (gc_leftAdjoint (CompleteLatticeHom.id A)).l_unique GaloisConnection.id
    (fun _ ↦ rfl)

theorem leftAdjoint_comp (β : CompleteLatticeHom B C) (α : CompleteLatticeHom A B) :
    (β.comp α).leftAdjoint = α.leftAdjoint ∘ β.leftAdjoint :=
  funext fun _ ↦ (gc_leftAdjoint (β.comp α)).l_unique
    ((gc_leftAdjoint β).compose (gc_leftAdjoint α)) (fun _ ↦ rfl)

end LeftAdjoint

section AtomPreimage

variable {A B C : Type*} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
  [CompleteBooleanAlgebra C]

/-- Left adjoints of complete lattice homomorphisms between complete Boolean algebras preserve
atoms. -/
theorem isAtom_leftAdjoint (α : CompleteLatticeHom A B) {x : B} (hx : IsAtom x) :
    IsAtom (α.leftAdjoint x) := by
  refine BooleanAlgebra.isAtom_iff_le_or_le_compl.mpr ⟨fun hbot ↦ ?_, fun a ↦ ?_⟩
  · have hxbot : x ≤ ⊥ := by
      simpa only [map_bot] using (α.leftAdjoint_le_iff).mp hbot.le
    exact hx.ne_bot (le_bot_iff.mp hxbot)
  · have htop : x ≤ α a ⊔ α aᶜ := by
      rw [← map_sup, sup_compl_eq_top, map_top]
      exact le_top
    exact ((BooleanAlgebra.isAtom_le_sup_iff hx).mp htop).imp
      α.leftAdjoint_le_iff.mpr α.leftAdjoint_le_iff.mpr

/-- Contravariant atom preimage map `{b : B // IsAtom b} → {a : A // IsAtom a}` induced by the
left adjoint of `α : CompleteLatticeHom A B`. -/
def atomPreimage (α : CompleteLatticeHom A B) (x : {b : B // IsAtom b}) : {a : A // IsAtom a} :=
  ⟨α.leftAdjoint x.1, α.isAtom_leftAdjoint x.2⟩

@[simp, grind =]
lemma coe_atomPreimage (α : CompleteLatticeHom A B) (x : {b : B // IsAtom b}) :
    (α.atomPreimage x).1 = α.leftAdjoint x.1 := rfl

@[grind =]
lemma atomPreimage_le_iff (α : CompleteLatticeHom A B) (x : {b : B // IsAtom b}) (a : A) :
    (α.atomPreimage x).1 ≤ a ↔ x.1 ≤ α a :=
  α.leftAdjoint_le_iff

@[simp, grind =]
theorem atomPreimage_id :
    atomPreimage (CompleteLatticeHom.id A) = id := by
  ext x
  simp

theorem atomPreimage_comp (β : CompleteLatticeHom B C) (α : CompleteLatticeHom A B) :
    atomPreimage (β.comp α) = atomPreimage α ∘ atomPreimage β := by
  ext x
  simp [leftAdjoint_comp]

end AtomPreimage

end CompleteLatticeHom

namespace Set

/-- Explicit bijection between elements of a type `X` and atoms of the power-set Boolean algebra
`Set X`, sending `x ↦ {x}`. -/
noncomputable def singletonAtomEquiv (X : Type u) : X ≃ {S : Set X // IsAtom S} where
  toFun x := ⟨{x}, isAtom_singleton x⟩
  invFun S := (isAtom_iff.mp S.2).choose
  left_inv x := by
    have h := (isAtom_iff.mp (isAtom_singleton x)).choose_spec
    exact Set.singleton_injective h.symm
  right_inv S := Subtype.ext (isAtom_iff.mp S.2).choose_spec.symm

@[simp, grind =]
lemma coe_singletonAtomEquiv_apply (X : Type u) (x : X) :
    (singletonAtomEquiv X x).1 = {x} := rfl

@[simp, grind =]
lemma singletonAtomEquiv_symm_singleton (X : Type u) (x : X) :
    (singletonAtomEquiv X).symm ⟨{x}, isAtom_singleton x⟩ = x :=
  (singletonAtomEquiv X).symm_apply_apply x

end Set

namespace Order.CompAtBoolAlg

/-- Contravariant atom functor `CompAtBoolAlg.{u}ᵒᵖ ⥤ Type u` sending `A` to
`{a : A.unop // IsAtom a}` and `f` to `CompleteLatticeHom.atomPreimage f.unop.hom`. -/
def atomFunctor : CompAtBoolAlg.{u}ᵒᵖ ⥤ Type u where
  obj A := {a : A.unop // IsAtom a}
  map f := ↾(CompleteLatticeHom.atomPreimage f.unop.hom)
  map_id A := by
    change ↾(CompleteLatticeHom.atomPreimage (CompleteLatticeHom.id A.unop)) =
      𝟙 {a : A.unop // IsAtom a}
    rw [CompleteLatticeHom.atomPreimage_id]
    rfl
  map_comp f g := by
    change ↾(CompleteLatticeHom.atomPreimage (f.unop.hom.comp g.unop.hom)) =
      ↾(CompleteLatticeHom.atomPreimage f.unop.hom) ≫
        ↾(CompleteLatticeHom.atomPreimage g.unop.hom)
    rw [CompleteLatticeHom.atomPreimage_comp]
    rfl

@[simp, grind =]
lemma atomFunctor_obj (A : CompAtBoolAlg.{u}ᵒᵖ) :
    atomFunctor.obj A = {a : A.unop // IsAtom a} := rfl

@[grind =]
lemma atomFunctor_map_apply {A B : CompAtBoolAlg.{u}ᵒᵖ} (f : A ⟶ B)
    (x : {a : A.unop // IsAtom a}) :
    atomFunctor.map f x = CompleteLatticeHom.atomPreimage f.unop.hom x := rfl

/-- Contravariant power-set functor `Type u ⥤ CompAtBoolAlg.{u}ᵒᵖ` sending `X` to
`Opposite.op (CompAtBoolAlg.of (Set X))` and `g` to `(CompAtBoolAlg.ofHom (setPreimage g)).op`. -/
def powersetFunctorOp : Type u ⥤ CompAtBoolAlg.{u}ᵒᵖ where
  obj X := Opposite.op (CompAtBoolAlg.of (Set X))
  map g := (CompAtBoolAlg.ofHom (CompleteLatticeHom.setPreimage g)).op
  map_id X := by
    apply Quiver.Hom.unop_inj
    ext S x
    rfl
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    ext S x
    rfl

@[simp, grind =]
lemma powersetFunctorOp_obj (X : Type u) :
    powersetFunctorOp.obj X = Opposite.op (CompAtBoolAlg.of (Set X)) := rfl

@[simp, grind =]
lemma powersetFunctorOp_map {X Y : Type u} (g : X ⟶ Y) :
    powersetFunctorOp.map g = (CompAtBoolAlg.ofHom (CompleteLatticeHom.setPreimage g)).op := rfl

/-- Contravariant power-set functor `(Type u)ᵒᵖ ⥤ CompAtBoolAlg.{u}` sending `X` to
`CompAtBoolAlg.of (Set X.unop)` and `g` to `CompAtBoolAlg.ofHom (setPreimage g.unop)`. -/
def powersetFunctor : (Type u)ᵒᵖ ⥤ CompAtBoolAlg.{u} where
  obj X := CompAtBoolAlg.of (Set X.unop)
  map g := CompAtBoolAlg.ofHom (CompleteLatticeHom.setPreimage g.unop)
  map_id X := by
    ext S x
    rfl
  map_comp f g := by
    ext S x
    rfl

@[simp, grind =]
lemma powersetFunctor_obj (X : (Type u)ᵒᵖ) :
    powersetFunctor.obj X = CompAtBoolAlg.of (Set X.unop) := rfl

@[simp, grind =]
lemma powersetFunctor_map {X Y : (Type u)ᵒᵖ} (g : X ⟶ Y) :
    powersetFunctor.map g = CompAtBoolAlg.ofHom (CompleteLatticeHom.setPreimage g.unop) := rfl

/-- Unit natural isomorphism
`𝟭 CompAtBoolAlg.{u}ᵒᵖ ≅ CompAtBoolAlg.atomFunctor.{u} ⋙ CompAtBoolAlg.powersetFunctorOp.{u}`
induced pointwise by `CompleteAtomicBooleanAlgebra.toSetOfIsAtom`. -/
def tarskiUnitIso :
    𝟭 CompAtBoolAlg.{u}ᵒᵖ ≅
      CompAtBoolAlg.atomFunctor.{u} ⋙ CompAtBoolAlg.powersetFunctorOp.{u} :=
  NatIso.ofComponents
    (fun A ↦ (CompAtBoolAlg.Iso.mk
      (CompleteAtomicBooleanAlgebra.toSetOfIsAtom (α := A.unop))).symm.op)
    (fun {A B} f ↦ by
      apply Quiver.Hom.unop_inj
      ext S
      let S' : Set {b : B.unop // IsAtom b} := S
      apply (CompleteAtomicBooleanAlgebra.toSetOfIsAtom (α := A.unop)).injective
      change CompleteAtomicBooleanAlgebra.toSetOfIsAtom
          (f.unop ((CompleteAtomicBooleanAlgebra.toSetOfIsAtom (α := B.unop)).symm S')) =
        CompleteAtomicBooleanAlgebra.toSetOfIsAtom
          ((CompleteAtomicBooleanAlgebra.toSetOfIsAtom (α := A.unop)).symm
            (CompleteLatticeHom.setPreimage (CompleteLatticeHom.atomPreimage f.unop.hom) S'))
      rw [OrderIso.apply_symm_apply]
      ext x
      change x.1 ≤ f.unop ((CompleteAtomicBooleanAlgebra.toSetOfIsAtom (α := B.unop)).symm S') ↔
        CompleteLatticeHom.atomPreimage f.unop.hom x ∈ S'
      rw [← CompleteLatticeHom.atomPreimage_le_iff]
      change CompleteLatticeHom.atomPreimage f.unop.hom x ∈
        CompleteAtomicBooleanAlgebra.toSetOfIsAtom
          ((CompleteAtomicBooleanAlgebra.toSetOfIsAtom (α := B.unop)).symm S') ↔ _
      rw [OrderIso.apply_symm_apply])

lemma tarskiUnitIso_hom_app_unop_apply (A : CompAtBoolAlg.{u}ᵒᵖ)
    (S : Set {a : A.unop // IsAtom a}) :
    (tarskiUnitIso.hom.app A).unop S =
      (CompleteAtomicBooleanAlgebra.toSetOfIsAtom (α := A.unop)).symm S := rfl

lemma tarskiUnitIso_inv_app_unop_apply (A : CompAtBoolAlg.{u}ᵒᵖ) (a : A.unop) :
    (tarskiUnitIso.inv.app A).unop a = CompleteAtomicBooleanAlgebra.toSetOfIsAtom a := rfl

private lemma atomPreimage_setPreimage_singleton {X Y : Type u} (g : X → Y) (x : X) :
    CompleteLatticeHom.atomPreimage (CompleteLatticeHom.setPreimage g)
      ⟨{x}, Set.isAtom_singleton x⟩ = ⟨{g x}, Set.isAtom_singleton (g x)⟩ := by
  apply Subtype.ext
  change sInf {S : Set Y | {x} ⊆ g ⁻¹' S} = {g x}
  ext y
  simp only [Set.singleton_subset_iff, Set.mem_preimage, Set.sInf_eq_sInter, Set.mem_sInter,
    Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h {g x} rfl, fun hy S hS ↦ hy ▸ hS⟩

/-- Counit natural isomorphism
`CompAtBoolAlg.powersetFunctorOp.{u} ⋙ CompAtBoolAlg.atomFunctor.{u} ≅ 𝟭 (Type u)` induced by
the singleton atom equivalence `Set.singletonAtomEquiv`. -/
noncomputable def tarskiCounitIso :
    CompAtBoolAlg.powersetFunctorOp.{u} ⋙ CompAtBoolAlg.atomFunctor.{u} ≅ 𝟭 (Type u) :=
  NatIso.ofComponents
    (fun X ↦ (Set.singletonAtomEquiv X).symm.toIso)
    (fun {X Y} g ↦ by
      apply ConcreteCategory.hom_ext
      intro S
      let S' : {T : Set X // IsAtom T} := S
      have hS' : S' = Set.singletonAtomEquiv X ((Set.singletonAtomEquiv X).symm S') :=
        ((Set.singletonAtomEquiv X).apply_symm_apply S').symm
      change (Set.singletonAtomEquiv Y).symm
          (CompleteLatticeHom.atomPreimage (CompleteLatticeHom.setPreimage g) S') =
        g ((Set.singletonAtomEquiv X).symm S')
      conv_lhs => rw [hS']
      change (Set.singletonAtomEquiv Y).symm
          (CompleteLatticeHom.atomPreimage (CompleteLatticeHom.setPreimage g)
            ⟨{(Set.singletonAtomEquiv X).symm S'}, Set.isAtom_singleton _⟩) = _
      rw [atomPreimage_setPreimage_singleton, Set.singletonAtomEquiv_symm_singleton])

@[grind =]
lemma tarskiCounitIso_hom_app_apply (X : Type u) (S : {T : Set X // IsAtom T}) :
    tarskiCounitIso.hom.app X S = (Set.singletonAtomEquiv X).symm S := rfl

@[grind =]
lemma tarskiCounitIso_inv_app_apply (X : Type u) (x : X) :
    tarskiCounitIso.inv.app X x = Set.singletonAtomEquiv X x := rfl

/-- **Categorical Tarski Duality**: the opposite of the category `CompAtBoolAlg.{u}` of complete
atomic Boolean algebras is equivalent to `Type u` via `CompAtBoolAlg.atomFunctor` and
`CompAtBoolAlg.powersetFunctorOp`. -/
noncomputable def tarskiDualityEquivalence : CompAtBoolAlg.{u}ᵒᵖ ≌ Type u where
  functor := CompAtBoolAlg.atomFunctor.{u}
  inverse := CompAtBoolAlg.powersetFunctorOp.{u}
  unitIso := CompAtBoolAlg.tarskiUnitIso.{u}
  counitIso := CompAtBoolAlg.tarskiCounitIso.{u}
  functor_unitIso_comp A := by
    apply ConcreteCategory.hom_ext
    intro x
    let x' : {a : A.unop // IsAtom a} := x
    change (Set.singletonAtomEquiv {a : A.unop // IsAtom a}).symm
        (CompleteLatticeHom.atomPreimage
          ((CompleteAtomicBooleanAlgebra.toSetOfIsAtom (α := A.unop)).symm :
            CompleteLatticeHom (Set {a : A.unop // IsAtom a}) A.unop) x') = x'
    suffices h :
        CompleteLatticeHom.atomPreimage
          ((CompleteAtomicBooleanAlgebra.toSetOfIsAtom (α := A.unop)).symm :
            CompleteLatticeHom (Set {a : A.unop // IsAtom a}) A.unop) x' =
        ⟨{x'}, Set.isAtom_singleton x'⟩ by
      rw [h, Set.singletonAtomEquiv_symm_singleton]
    apply Subtype.ext
    change sInf {S : Set {a : A.unop // IsAtom a} |
        x'.1 ≤ (CompleteAtomicBooleanAlgebra.toSetOfIsAtom (α := A.unop)).symm S} = {x'}
    have hmem : ∀ S : Set {a : A.unop // IsAtom a},
        x'.1 ≤ (CompleteAtomicBooleanAlgebra.toSetOfIsAtom (α := A.unop)).symm S ↔ x' ∈ S := by
      intro S
      change x' ∈ CompleteAtomicBooleanAlgebra.toSetOfIsAtom
          ((CompleteAtomicBooleanAlgebra.toSetOfIsAtom (α := A.unop)).symm S) ↔ x' ∈ S
      rw [OrderIso.apply_symm_apply]
    ext y
    simp only [hmem, Set.sInf_eq_sInter, Set.mem_sInter, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun hy ↦ hy {x'} rfl, fun hy S hS ↦ hy ▸ hS⟩

@[simp, grind =]
lemma tarskiDualityEquivalence_functor :
    tarskiDualityEquivalence.{u}.functor = CompAtBoolAlg.atomFunctor.{u} := rfl

@[simp, grind =]
lemma tarskiDualityEquivalence_inverse :
    tarskiDualityEquivalence.{u}.inverse = CompAtBoolAlg.powersetFunctorOp.{u} := rfl

@[simp, grind =]
lemma tarskiDualityEquivalence_unitIso :
    tarskiDualityEquivalence.{u}.unitIso = CompAtBoolAlg.tarskiUnitIso.{u} := rfl

@[simp, grind =]
lemma tarskiDualityEquivalence_counitIso :
    tarskiDualityEquivalence.{u}.counitIso = CompAtBoolAlg.tarskiCounitIso.{u} := rfl

/-- `CompAtBoolAlg.atomFunctor` is an equivalence of categories. -/
noncomputable instance instIsEquivalenceAtomFunctor :
    CompAtBoolAlg.atomFunctor.{u}.IsEquivalence :=
  tarskiDualityEquivalence.{u}.isEquivalence_functor

/-- `CompAtBoolAlg.powersetFunctorOp` is an equivalence of categories. -/
noncomputable instance instIsEquivalencePowersetFunctorOp :
    CompAtBoolAlg.powersetFunctorOp.{u}.IsEquivalence :=
  tarskiDualityEquivalence.{u}.isEquivalence_inverse

/-- Concrete nontrivial witness on `CompAtBoolAlg.of (Set (ULift.{u} Bool))` proved under
standard Lean axioms: the four-element complete atomic Boolean algebra is nontrivial, and both
`tarskiUnitIso` and `tarskiCounitIso` separate distinct points/atoms and satisfy inverse
round-trips. -/
theorem tarskiDuality_setULiftBool_nontrivial :
    let X : Type u := ULift.{u} Bool
    let A : CompAtBoolAlg.{u} := CompAtBoolAlg.of (Set X)
    Nontrivial A ∧
      (tarskiUnitIso.inv.app (Opposite.op A)).unop ({ULift.up false} : Set X) ≠
        (tarskiUnitIso.inv.app (Opposite.op A)).unop ({ULift.up true} : Set X) ∧
      tarskiCounitIso.inv.app X (ULift.up false) ≠
        tarskiCounitIso.inv.app X (ULift.up true) ∧
      ∀ S : A,
        (tarskiUnitIso.hom.app (Opposite.op A)).unop
          ((tarskiUnitIso.inv.app (Opposite.op A)).unop S) = S := by
  intro X A
  refine ⟨⟨⟨(∅ : Set X), Set.univ, fun h ↦ Set.notMem_empty (ULift.up true)
      (h ▸ Set.mem_univ _)⟩⟩, ?_, ?_, fun S ↦ ?_⟩
  · intro h
    rw [tarskiUnitIso_inv_app_unop_apply, tarskiUnitIso_inv_app_unop_apply] at h
    have heq := (CompleteAtomicBooleanAlgebra.toSetOfIsAtom (α := Set X)).injective h
    have hmem : (ULift.up false : X) ∈ ({ULift.up true} : Set X) := heq ▸ rfl
    exact Bool.false_ne_true (congrArg ULift.down (Set.mem_singleton_iff.mp hmem))
  · intro h
    rw [tarskiCounitIso_inv_app_apply, tarskiCounitIso_inv_app_apply] at h
    exact Bool.false_ne_true (congrArg ULift.down ((Set.singletonAtomEquiv X).injective h))
  · rw [tarskiUnitIso_inv_app_unop_apply, tarskiUnitIso_hom_app_unop_apply]
    exact (CompleteAtomicBooleanAlgebra.toSetOfIsAtom (α := Set X)).symm_apply_apply S

end Order.CompAtBoolAlg
