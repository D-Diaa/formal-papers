module

public import PaperLib.Algebra.Quandle.UniversalQuotient
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce

import Mathlib.Tactic.Group

/-!
# Fenn--Rourke--Joyce Free Racks and Free Quandles

Building on `PaperLib.Algebra.Quandle.UniversalQuotient` and
`Mathlib.GroupTheory.FreeGroup.Basic`, this module constructs the free rack `FreeRack α` and the
free quandle `FreeQuandle α` on an arbitrary generator type `α`, proves their universal mapping
properties and functoriality, and contrasts one-generator and two-generator behavior.

## Main declarations
- `FreeRack`, `FreeRack.instRack`, `FreeRack.of`, `FreeRack.of_injective`, `FreeRack.lift`,
  `FreeRack.lift_of`, `FreeRack.hom_ext`, `FreeRack.liftEquiv`, `FreeRack.map`,
  `FreeRack.mapEquiv`: Fenn--Rourke free rack model `FreeGroup α × α`, generator embedding,
  universal adjunction `(FreeRack α →◃ R) ≃ (α → R)`, and functoriality.
- `FreeRack.act_self_of_ne`, `FreeRack.instNontrivial`, `FreeRack.exists_act_self_ne_unit`:
  non-idempotence of free rack generators (`of a ◃ of a ≠ of a`) and nontriviality of
  `FreeRack Unit`.
- `FreeRack.quandleSetoid`, `FreeQuandle`, `FreeQuandle.instQuandle`, `FreeRack.toFreeQuandle`,
  `FreeRack.descFreeQuandle`, `FreeQuandle.of`, `FreeQuandle.of_injective`, `FreeQuandle.lift`,
  `FreeQuandle.lift_of`, `FreeQuandle.hom_ext`, `FreeQuandle.liftEquiv`, `FreeQuandle.map`,
  `FreeQuandle.mapEquiv`: Joyce's free quandle as the universal idempotent quotient of
  `FreeRack α`, injectivity of `FreeQuandle.of`, universal adjunction
  `(FreeQuandle α →◃ Q) ≃ (α → Q)`, and functoriality.
- `FreeQuandle.equivTrivialOfSubsingleton`, `FreeQuandle.unitEquivTrivial`,
  `FreeQuandle.instUnique`, `FreeQuandle.instNontrivial`, `FreeQuandle.not_isTrivial_bool`,
  `FreeQuandle.instInfiniteBool`: collapse of `FreeQuandle Unit` to a unique element versus
  nontriviality and infinitude of `FreeQuandle Bool`.
-/

@[expose] public section

open scoped Quandles

universe u v w

/-! ### Fenn--Rourke Free Rack on a Type -/

/-- The Fenn--Rourke free rack on a generator type `α`, realized on pairs `(g, a)` with framing
word `g : FreeGroup α` and underlying generator `a : α`, representing the formal conjugate `g · a`.
-/
@[ext]
structure FreeRack (α : Type u) : Type u where
  /-- Framing word in `FreeGroup α`. -/
  grp : FreeGroup α
  /-- Underlying generator in `α`. -/
  gen : α

namespace FreeRack

section CarrierAPI

variable {α : Type u}

/-- Canonical bijection between `FreeRack α` and `FreeGroup α × α`. -/
def equivProd (α : Type u) : FreeRack α ≃ FreeGroup α × α where
  toFun x := (x.grp, x.gen)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `FreeRack.equivProd`. -/
@[simp, grind =]
theorem equivProd_apply (x : FreeRack α) : equivProd α x = (x.grp, x.gen) := rfl

/-- Inverse evaluation of `FreeRack.equivProd`. -/
@[simp, grind =]
theorem equivProd_symm_apply (p : FreeGroup α × α) :
    (equivProd α).symm p = ⟨p.1, p.2⟩ := rfl

/-- `FreeRack α` is empty whenever `α` is empty. -/
instance instIsEmpty [IsEmpty α] : IsEmpty (FreeRack α) :=
  ⟨fun x ↦ isEmptyElim x.gen⟩

/-- `FreeRack α` is nonempty whenever `α` is nonempty. -/
instance instNonempty [h : Nonempty α] : Nonempty (FreeRack α) :=
  h.map fun a ↦ ⟨1, a⟩

/-- `FreeRack α` is inhabited whenever `α` is inhabited. -/
instance instInhabited [Inhabited α] : Inhabited (FreeRack α) :=
  ⟨⟨1, default⟩⟩

/-- `FreeRack α` has decidable equality whenever `α` has decidable equality. -/
instance instDecidableEq [DecidableEq α] : DecidableEq (FreeRack α) := fun x y ↦
  if hg : x.grp = y.grp then
    if ha : x.gen = y.gen then isTrue (FreeRack.ext hg ha)
    else isFalse fun h ↦ ha (congrArg gen h)
  else isFalse fun h ↦ hg (congrArg grp h)

/-- Rack structure on `FreeRack α` with forward action
`⟨g, a⟩ ◃ ⟨h, b⟩ = ⟨g * FreeGroup.of a * g⁻¹ * h, b⟩` and inverse action
`⟨g, a⟩ ◃⁻¹ ⟨h, b⟩ = ⟨g * (FreeGroup.of a)⁻¹ * g⁻¹ * h, b⟩`. -/
instance instRack : Rack (FreeRack α) where
  act x y := ⟨x.grp * FreeGroup.of x.gen * x.grp⁻¹ * y.grp, y.gen⟩
  self_distrib {_ _ _} := by
    ext
    · dsimp only
      group
    · rfl
  invAct x y := ⟨x.grp * (FreeGroup.of x.gen)⁻¹ * x.grp⁻¹ * y.grp, y.gen⟩
  left_inv x y := by
    ext
    · dsimp only
      group
    · rfl
  right_inv x y := by
    ext
    · dsimp only
      group
    · rfl

/-- Framing-word coordinate of `x ◃ y` in `FreeRack α`. -/
@[simp, grind =]
theorem grp_act (x y : FreeRack α) :
    (x ◃ y).grp = x.grp * FreeGroup.of x.gen * x.grp⁻¹ * y.grp := rfl

/-- Underlying generator coordinate of `x ◃ y` in `FreeRack α`. -/
@[simp, grind =]
theorem gen_act (x y : FreeRack α) : (x ◃ y).gen = y.gen := rfl

/-- Framing-word coordinate of `x ◃⁻¹ y` in `FreeRack α`. -/
@[simp, grind =]
theorem grp_invAct (x y : FreeRack α) :
    (x ◃⁻¹ y).grp = x.grp * (FreeGroup.of x.gen)⁻¹ * x.grp⁻¹ * y.grp := rfl

/-- Underlying generator coordinate of `x ◃⁻¹ y` in `FreeRack α`. -/
@[simp, grind =]
theorem gen_invAct (x y : FreeRack α) : (x ◃⁻¹ y).gen = y.gen := rfl

/-- Canonical generator inclusion `α → FreeRack α` sending `a ↦ ⟨1, a⟩`. -/
def of (a : α) : FreeRack α := ⟨1, a⟩

/-- Definitional unfolding of `FreeRack.of`. -/
theorem of_def (a : α) : of a = ⟨1, a⟩ := rfl

/-- Framing-word coordinate of `FreeRack.of a`. -/
@[simp, grind =]
theorem grp_of (a : α) : (of a).grp = 1 := rfl

/-- Underlying generator coordinate of `FreeRack.of a`. -/
@[simp, grind =]
theorem gen_of (a : α) : (of a).gen = a := rfl

/-- The generator map `FreeRack.of : α → FreeRack α` is injective. -/
theorem of_injective : Function.Injective (@of α) :=
  fun _ _ h ↦ congrArg FreeRack.gen h

/-- Left action of a generator `of a` prepends `FreeGroup.of a` to the framing word. -/
@[simp, grind =]
theorem of_act_eq (a : α) (y : FreeRack α) :
    of a ◃ y = ⟨FreeGroup.of a * y.grp, y.gen⟩ := by
  ext <;> simp

/-- Inverse left action of a generator `of a` prepends `(FreeGroup.of a)⁻¹` to the framing word. -/
@[simp, grind =]
theorem of_invAct_eq (a : α) (y : FreeRack α) :
    of a ◃⁻¹ y = ⟨(FreeGroup.of a)⁻¹ * y.grp, y.gen⟩ := by
  ext <;> simp

end CarrierAPI

section UniversalProperty

variable {α : Type u} {R : Type v} [Rack R]

/-- Universal rack homomorphism `FreeRack α →◃ R` extending a map of generators `f : α → R`,
defined by `⟨g, a⟩ ↦ FreeGroup.lift (fun c ↦ Rack.innerAut (f c)) g (f a)`. -/
def lift (f : α → R) : FreeRack α →◃ R where
  toFun x := FreeGroup.lift (fun c ↦ Rack.innerAut (f c)) x.grp (f x.gen)
  map_act' {x y} := by
    let Φ : FreeGroup α →* R ≃◃ R := FreeGroup.lift fun c ↦ Rack.innerAut (f c)
    change Φ (x.grp * FreeGroup.of x.gen * x.grp⁻¹ * y.grp) (f y.gen) =
      Φ x.grp (f x.gen) ◃ Φ y.grp (f y.gen)
    have hconj : Φ (x.grp * FreeGroup.of x.gen * x.grp⁻¹) = Rack.innerAut (Φ x.grp (f x.gen)) := by
      rw [map_mul, map_mul, map_inv, show Φ (FreeGroup.of x.gen) = Rack.innerAut (f x.gen) from
        FreeGroup.lift_apply_of]
      exact Rack.conj_innerAut (Φ x.grp) (f x.gen)
    rw [map_mul, hconj, ShelfEquiv.mul_apply, Rack.innerAut_apply]

/-- Definitional unfolding of `FreeRack.lift`. -/
theorem lift_def (f : α → R) (x : FreeRack α) :
    lift f x = FreeGroup.lift (fun c ↦ Rack.innerAut (f c)) x.grp (f x.gen) := rfl

/-- Evaluating `FreeRack.lift f` on a generator `FreeRack.of a` recovers `f a`. -/
@[simp, grind =]
theorem lift_of (f : α → R) (a : α) : lift f (of a) = f a := by
  rw [lift_def, grp_of, gen_of, map_one, ShelfEquiv.one_apply]

/-- Shelf homomorphisms out of `FreeRack α` into any rack `R` are uniquely determined by their
values on generators `FreeRack.of a`. -/
@[ext]
theorem hom_ext {φ₁ φ₂ : FreeRack α →◃ R} (h : ∀ a : α, φ₁ (of a) = φ₂ (of a)) : φ₁ = φ₂ := by
  have hword : ∀ (g w : FreeGroup α) (b : α),
      φ₁ ⟨w, b⟩ = φ₂ ⟨w, b⟩ → φ₁ ⟨g * w, b⟩ = φ₂ ⟨g * w, b⟩ := by
    intro g
    induction g using FreeGroup.induction_on with
    | one =>
      intro w b hw
      simpa only [one_mul] using hw
    | of a =>
      intro w b hw
      have hact₁ : (⟨FreeGroup.of a * w, b⟩ : FreeRack α) = of a ◃ ⟨w, b⟩ :=
        (of_act_eq a ⟨w, b⟩).symm
      rw [hact₁, φ₁.map_act, φ₂.map_act, h a, hw]
    | inv_of a _ =>
      intro w b hw
      have hinv₁ : (⟨(FreeGroup.of a)⁻¹ * w, b⟩ : FreeRack α) = of a ◃⁻¹ ⟨w, b⟩ :=
        (of_invAct_eq a ⟨w, b⟩).symm
      rw [hinv₁, φ₁.map_invAct, φ₂.map_invAct, h a, hw]
    | mul u v ihu ihv =>
      intro w b hw
      rw [mul_assoc]
      exact ihu (v * w) b (ihv w b hw)
  ext x
  have hx : (⟨x.grp * 1, x.gen⟩ : FreeRack α) = x := by
    ext
    · exact mul_one x.grp
    · rfl
  rw [← hx]
  exact hword x.grp 1 x.gen (h x.gen)

/-- Uniqueness of the rack homomorphism extending `f : α → R`. -/
theorem lift_unique (f : α → R) (φ : FreeRack α →◃ R) (hφ : ∀ a : α, φ (of a) = f a) :
    φ = lift f :=
  hom_ext fun a ↦ (hφ a).trans (lift_of f a).symm

/-- Universal property of `FreeRack α`: every function `f : α → R` into a rack `R` extends to a
unique shelf homomorphism `FreeRack α →◃ R`. -/
theorem existsUnique_lift (f : α → R) : ∃! φ : FreeRack α →◃ R, ∀ a : α, φ (of a) = f a :=
  ⟨lift f, lift_of f, lift_unique f⟩

variable (α R) in
/-- Universal adjunction equivalence `(FreeRack α →◃ R) ≃ (α → R)` restricting along
`FreeRack.of` with inverse `FreeRack.lift`. -/
def liftEquiv : (FreeRack α →◃ R) ≃ (α → R) where
  toFun φ a := φ (of a)
  invFun := lift
  left_inv φ := hom_ext fun a ↦ lift_of (fun b ↦ φ (of b)) a
  right_inv f := funext fun a ↦ lift_of f a

/-- Forward evaluation of `FreeRack.liftEquiv` at `a : α`. -/
@[simp, grind =]
theorem liftEquiv_apply (φ : FreeRack α →◃ R) (a : α) : liftEquiv α R φ a = φ (of a) := rfl

/-- Inverse evaluation of `FreeRack.liftEquiv` as `FreeRack.lift`. -/
@[simp, grind =]
theorem liftEquiv_symm_apply (f : α → R) : (liftEquiv α R).symm f = lift f := rfl

end UniversalProperty

section Functoriality

variable {α : Type u} {β : Type v} {γ : Type w}

/-- Functorial rack homomorphism `FreeRack α →◃ FreeRack β` induced by `g : α → β`. -/
def map (g : α → β) : FreeRack α →◃ FreeRack β where
  toFun x := ⟨FreeGroup.map g x.grp, g x.gen⟩
  map_act' {x y} := by
    ext
    · dsimp only [grp_act]
      rw [map_mul, map_mul, map_mul, map_inv, FreeGroup.map.of]
    · rfl

/-- Definitional unfolding of `FreeRack.map`. -/
theorem map_def (g : α → β) (x : FreeRack α) :
    map g x = ⟨FreeGroup.map g x.grp, g x.gen⟩ := rfl

/-- Framing-word coordinate of `FreeRack.map g x`. -/
@[simp, grind =]
theorem grp_map (g : α → β) (x : FreeRack α) : (map g x).grp = FreeGroup.map g x.grp := rfl

/-- Underlying generator coordinate of `FreeRack.map g x`. -/
@[simp, grind =]
theorem gen_map (g : α → β) (x : FreeRack α) : (map g x).gen = g x.gen := rfl

/-- `FreeRack.map g` sends `FreeRack.of a` to `FreeRack.of (g a)`. -/
@[simp, grind =]
theorem map_of (g : α → β) (a : α) : map g (of a) = of (g a) := by
  ext <;> simp

/-- `FreeRack.map g` coincides with `FreeRack.lift (of ∘ g)`. -/
theorem map_eq_lift (g : α → β) : map g = lift (of ∘ g) :=
  hom_ext fun a ↦ by simp

variable (α) in
/-- `FreeRack.map` preserves identity maps. -/
@[simp]
theorem map_id : map (id : α → α) = ShelfHom.id (FreeRack α) :=
  hom_ext fun _ ↦ map_of id _

/-- `FreeRack.map` preserves function composition. -/
@[simp]
theorem map_comp (h : β → γ) (g : α → β) : map (h ∘ g) = (map h).comp (map g) :=
  hom_ext fun _ ↦ by simp

/-- Functorial rack isomorphism `FreeRack α ≃◃ FreeRack β` induced by `e : α ≃ β`. -/
def mapEquiv (e : α ≃ β) : FreeRack α ≃◃ FreeRack β where
  toFun := map e
  invFun := map e.symm
  left_inv x := by
    ext
    · exact (FreeGroup.freeGroupCongr e).left_inv x.grp
    · exact e.symm_apply_apply x.gen
  right_inv y := by
    ext
    · exact (FreeGroup.freeGroupCongr e).right_inv y.grp
    · exact e.apply_symm_apply y.gen
  map_act' := (map e).map_act

/-- Underlying action of `FreeRack.mapEquiv e` as `FreeRack.map e`. -/
@[simp, grind =]
theorem mapEquiv_apply (e : α ≃ β) (x : FreeRack α) : mapEquiv e x = map e x := rfl

/-- Evaluation of `FreeRack.mapEquiv e` on `FreeRack.of a`. -/
@[grind =]
theorem mapEquiv_of (e : α ≃ β) (a : α) : mapEquiv e (of a) = of (e a) :=
  map_of e a

/-- Underlying `ShelfHom` of `FreeRack.mapEquiv e`. -/
@[simp]
theorem toShelfHom_mapEquiv (e : α ≃ β) : (mapEquiv e).toShelfHom = map e := rfl

/-- Symmetry of `FreeRack.mapEquiv` commutes with `Equiv.symm`. -/
@[simp, grind =]
theorem mapEquiv_symm (e : α ≃ β) : (mapEquiv e).symm = mapEquiv e.symm := rfl

variable (α) in
/-- `FreeRack.mapEquiv` sends `Equiv.refl α` to `ShelfEquiv.refl (FreeRack α)`. -/
@[simp]
theorem mapEquiv_refl : mapEquiv (Equiv.refl α) = ShelfEquiv.refl (FreeRack α) :=
  ShelfEquiv.ext fun x ↦ DFunLike.congr_fun (map_id α) x

/-- `FreeRack.mapEquiv` preserves equivalence composition (`Equiv.trans`). -/
@[simp]
theorem mapEquiv_trans (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) :=
  ShelfEquiv.ext fun x ↦ DFunLike.congr_fun (map_comp e₂ e₁) x

end Functoriality

section NonIdempotence

/-- No generator `FreeRack.of a` of a free rack is idempotent: `of a ◃ of a ≠ of a`. -/
theorem act_self_of_ne {α : Type u} (a : α) : of a ◃ of a ≠ of a := by
  intro h
  have hgrp : FreeGroup.of a = 1 := by
    simpa only [of_act_eq, grp_of, mul_one] using congrArg FreeRack.grp h
  let aug : FreeGroup α →* Multiplicative ℤ :=
    FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ℤ)
  have haug : aug (FreeGroup.of a) = aug 1 := congrArg aug hgrp
  rw [FreeGroup.lift_apply_of, aug.map_one] at haug
  exact Int.one_ne_zero (Multiplicative.ofAdd.injective haug)

/-- Whenever `α` is nonempty, `FreeRack α` is nontrivial (in particular `FreeRack Unit` is
nontrivial). -/
instance instNontrivial {α : Type u} [Nonempty α] : Nontrivial (FreeRack α) :=
  let ⟨a⟩ := ‹Nonempty α›
  ⟨⟨of a ◃ of a, of a, act_self_of_ne a⟩⟩

/-- `FreeRack Unit` is not a quandle: there exists `x : FreeRack Unit` with `x ◃ x ≠ x`. -/
theorem exists_act_self_ne_unit : ∃ x : FreeRack Unit, x ◃ x ≠ x :=
  ⟨of (), act_self_of_ne ()⟩

end NonIdempotence

/-! ### Joyce's Free Quandle Quotient -/

/-- The idempotence rack congruence on `FreeRack α` generated by all pairs `(x ◃ x, x)`. -/
def quandleSetoid (α : Type u) : Setoid (FreeRack α) :=
  Rack.congrGen fun u v ↦ ∃ x : FreeRack α, u = x ◃ x ∧ v = x

/-- Definitional unfolding of `FreeRack.quandleSetoid`. -/
theorem quandleSetoid_def (α : Type u) :
    quandleSetoid α = Rack.congrGen fun u v ↦ ∃ x : FreeRack α, u = x ◃ x ∧ v = x := rfl

/-- `FreeRack.quandleSetoid α` is a rack congruence on `FreeRack α`. -/
instance instIsCongruenceQuandleSetoid (α : Type u) :
    Rack.IsCongruence (quandleSetoid α) :=
  Rack.instIsCongruenceCongrGen _

/-- Every pair `(x ◃ x, x)` is related under `FreeRack.quandleSetoid α`. -/
theorem quandleSetoid_rel_act_self {α : Type u} (x : FreeRack α) :
    quandleSetoid α (x ◃ x) x :=
  Rack.congrGen_of ⟨x, rfl, rfl⟩

end FreeRack

/-- Joyce's free quandle on a generator type `α`, constructed as the quotient of `FreeRack α` by
the rack congruence `FreeRack.quandleSetoid α` enforcing idempotence `x ◃ x = x`. -/
def FreeQuandle (α : Type u) : Type u :=
  Quotient (FreeRack.quandleSetoid α)

/-- Definitional unfolding of `FreeQuandle`. -/
theorem FreeQuandle.eq_quotient (α : Type u) :
    FreeQuandle α = Quotient (FreeRack.quandleSetoid α) := rfl

/-- Canonical quandle structure on `FreeQuandle α` inherited from `FreeRack α` with idempotence
witnessed by `FreeRack.quandleSetoid_rel_act_self`. -/
instance FreeQuandle.instQuandle {α : Type u} : Quandle (FreeQuandle α) :=
  { Rack.instRackQuotient (FreeRack.quandleSetoid α) with
    fix := fun {q} ↦ Quotient.inductionOn q fun x ↦
      Quotient.sound (FreeRack.quandleSetoid_rel_act_self x) }

namespace FreeRack

/-- Canonical surjective rack homomorphism `FreeRack α →◃ FreeQuandle α`. -/
def toFreeQuandle {α : Type u} : FreeRack α →◃ FreeQuandle α :=
  Shelf.quotientMk (quandleSetoid α)

/-- Definitional unfolding of `FreeRack.toFreeQuandle`. -/
theorem toFreeQuandle_def (α : Type u) :
    (@toFreeQuandle α) = Shelf.quotientMk (quandleSetoid α) := rfl

/-- The canonical projection `FreeRack.toFreeQuandle` is surjective. -/
theorem surjective_toFreeQuandle {α : Type u} :
    Function.Surjective (@toFreeQuandle α) :=
  Quotient.mk_surjective

/-- Any shelf homomorphism `g : FreeRack α →◃ Q` into a quandle `Q` descends uniquely along
`FreeRack.toFreeQuandle` to `FreeQuandle α →◃ Q`. -/
def descFreeQuandle {α : Type u} {Q : Type v} [Quandle Q] (g : FreeRack α →◃ Q) :
    FreeQuandle α →◃ Q :=
  Shelf.quotientLift (quandleSetoid α) g fun _ _ hrel ↦
    Rack.map_eq_of_congrGen g
      (fun _ _ ⟨_, hu, hv⟩ ↦ hu ▸ hv ▸ (g.map_act.trans Quandle.fix)) hrel

/-- Evaluating `FreeRack.descFreeQuandle g` on `FreeRack.toFreeQuandle x` recovers `g x`. -/
@[simp, grind =]
theorem descFreeQuandle_toFreeQuandle {α : Type u} {Q : Type v} [Quandle Q]
    (g : FreeRack α →◃ Q) (x : FreeRack α) :
    descFreeQuandle g (toFreeQuandle x) = g x := rfl

/-- Composing `FreeRack.descFreeQuandle g` with `FreeRack.toFreeQuandle` recovers `g`. -/
@[simp, grind =]
theorem descFreeQuandle_comp_toFreeQuandle {α : Type u} {Q : Type v} [Quandle Q]
    (g : FreeRack α →◃ Q) :
    (descFreeQuandle g).comp toFreeQuandle = g :=
  DFunLike.ext _ _ fun _ ↦ rfl

end FreeRack

namespace FreeQuandle

section CarrierAndUniversal

variable {α : Type u}

/-- `FreeQuandle α` is empty whenever `α` is empty. -/
instance instIsEmpty [IsEmpty α] : IsEmpty (FreeQuandle α) :=
  ⟨fun q ↦ Quotient.inductionOn q isEmptyElim⟩

/-- `FreeQuandle α` is nonempty whenever `α` is nonempty. -/
instance instNonempty [h : Nonempty α] : Nonempty (FreeQuandle α) :=
  h.map fun a ↦ FreeRack.toFreeQuandle (FreeRack.of a)

/-- Canonical generator map `α → FreeQuandle α` sending `a` to the class of `FreeRack.of a`. -/
def of (a : α) : FreeQuandle α :=
  FreeRack.toFreeQuandle (FreeRack.of a)

/-- Definitional unfolding of `FreeQuandle.of`. -/
theorem of_def (a : α) : of a = FreeRack.toFreeQuandle (FreeRack.of a) := rfl

/-- `FreeQuandle α` is inhabited whenever `α` is inhabited. -/
instance instInhabited [Inhabited α] : Inhabited (FreeQuandle α) :=
  ⟨of default⟩

end CarrierAndUniversal

end FreeQuandle

namespace FreeRack

/-- `FreeRack.toFreeQuandle` maps `FreeRack.of a` to `FreeQuandle.of a`. -/
@[simp, grind =]
theorem toFreeQuandle_of {α : Type u} (a : α) :
    FreeRack.toFreeQuandle (FreeRack.of a) = FreeQuandle.of a := rfl

end FreeRack

namespace FreeQuandle

section UniversalLift

variable {α : Type u}

/-- Universal quandle homomorphism `FreeQuandle α →◃ Q` extending a function `f : α → Q` into any
quandle `Q`. -/
def lift {Q : Type v} [Quandle Q] (f : α → Q) : FreeQuandle α →◃ Q :=
  FreeRack.descFreeQuandle (FreeRack.lift f)

/-- Definitional unfolding of `FreeQuandle.lift`. -/
theorem lift_def {Q : Type v} [Quandle Q] (f : α → Q) :
    lift f = FreeRack.descFreeQuandle (FreeRack.lift f) := rfl

/-- Compatibility of `FreeQuandle.lift f` with `FreeRack.toFreeQuandle` and `FreeRack.lift f`. -/
@[simp, grind =]
theorem lift_toFreeQuandle {Q : Type v} [Quandle Q] (f : α → Q) (x : FreeRack α) :
    lift f (FreeRack.toFreeQuandle x) = FreeRack.lift f x := rfl

/-- Evaluating `FreeQuandle.lift f` on a generator `FreeQuandle.of a` recovers `f a`. -/
@[simp, grind =]
theorem lift_of {Q : Type v} [Quandle Q] (f : α → Q) (a : α) :
    lift f (of a) = f a :=
  FreeRack.lift_of f a

/-- The canonical generator map `FreeQuandle.of : α → FreeQuandle α` is injective, proved by
lifting `Shelf.Trivial.ofVal : α → Shelf.Trivial α` into the trivial quandle on `α`. -/
theorem of_injective : Function.Injective (@of α) := by
  intro a₁ a₂ h
  have hval := congrArg (lift (Shelf.Trivial.ofVal : α → Shelf.Trivial α)) h
  rw [lift_of, lift_of] at hval
  exact congrArg Shelf.Trivial.val hval

/-- Shelf homomorphisms out of `FreeQuandle α` into any rack `R` (and in particular into any
quandle) are uniquely determined by their values on generators `FreeQuandle.of a`. -/
@[ext]
theorem hom_ext {R : Type v} [Rack R] {φ₁ φ₂ : FreeQuandle α →◃ R}
    (h : ∀ a : α, φ₁ (of a) = φ₂ (of a)) : φ₁ = φ₂ := by
  have hcomp : φ₁.comp FreeRack.toFreeQuandle = φ₂.comp FreeRack.toFreeQuandle :=
    FreeRack.hom_ext fun a ↦ h a
  ext q
  exact Quotient.inductionOn q fun x ↦ DFunLike.congr_fun hcomp x

/-- Uniqueness of the quandle homomorphism extending `f : α → Q`. -/
theorem lift_unique {Q : Type v} [Quandle Q] (f : α → Q) (φ : FreeQuandle α →◃ Q)
    (hφ : ∀ a : α, φ (of a) = f a) : φ = lift f :=
  hom_ext fun a ↦ (hφ a).trans (lift_of f a).symm

/-- Universal property of `FreeQuandle α`: every function `f : α → Q` into a quandle `Q` extends
to a unique quandle homomorphism `FreeQuandle α →◃ Q`. -/
theorem existsUnique_lift {Q : Type v} [Quandle Q] (f : α → Q) :
    ∃! φ : FreeQuandle α →◃ Q, ∀ a : α, φ (of a) = f a :=
  ⟨lift f, lift_of f, lift_unique f⟩

/-- Universal adjunction equivalence `(FreeQuandle α →◃ Q) ≃ (α → Q)` restricting along
`FreeQuandle.of` with inverse `FreeQuandle.lift`. -/
def liftEquiv (α : Type u) (Q : Type v) [Quandle Q] : (FreeQuandle α →◃ Q) ≃ (α → Q) where
  toFun φ a := φ (of a)
  invFun := lift
  left_inv φ := hom_ext fun a ↦ lift_of (fun b ↦ φ (of b)) a
  right_inv f := funext fun a ↦ lift_of f a

/-- Forward evaluation of `FreeQuandle.liftEquiv` at `a : α`. -/
@[simp, grind =]
theorem liftEquiv_apply {Q : Type v} [Quandle Q] (φ : FreeQuandle α →◃ Q) (a : α) :
    liftEquiv α Q φ a = φ (of a) := rfl

/-- Inverse evaluation of `FreeQuandle.liftEquiv` as `FreeQuandle.lift`. -/
@[simp, grind =]
theorem liftEquiv_symm_apply {Q : Type v} [Quandle Q] (f : α → Q) :
    (liftEquiv α Q).symm f = lift f := rfl

end UniversalLift

section Functoriality

variable {α : Type u} {β : Type v} {γ : Type w}

/-- Functorial quandle homomorphism `FreeQuandle α →◃ FreeQuandle β` induced by `g : α → β`. -/
def map (g : α → β) : FreeQuandle α →◃ FreeQuandle β :=
  lift (of ∘ g)

/-- Definitional unfolding of `FreeQuandle.map`. -/
theorem map_def (g : α → β) : map g = lift (of ∘ g) := rfl

/-- `FreeQuandle.map g` sends `FreeQuandle.of a` to `FreeQuandle.of (g a)`. -/
@[simp, grind =]
theorem map_of (g : α → β) (a : α) : map g (of a) = of (g a) :=
  lift_of (of ∘ g) a

/-- Naturality of `FreeRack.toFreeQuandle` with respect to `map`. -/
@[simp, grind =]
theorem map_toFreeQuandle (g : α → β) (x : FreeRack α) :
    map g (FreeRack.toFreeQuandle x) = FreeRack.toFreeQuandle (FreeRack.map g x) := by
  have hcomp : (map g).comp FreeRack.toFreeQuandle = FreeRack.toFreeQuandle.comp (FreeRack.map g) :=
    FreeRack.hom_ext fun a ↦ by simp
  exact DFunLike.congr_fun hcomp x

variable (α) in
/-- `FreeQuandle.map` preserves identity maps. -/
@[simp]
theorem map_id : map (id : α → α) = ShelfHom.id (FreeQuandle α) :=
  hom_ext fun _ ↦ map_of id _

/-- `FreeQuandle.map` preserves function composition. -/
@[simp]
theorem map_comp (h : β → γ) (g : α → β) : map (h ∘ g) = (map h).comp (map g) :=
  hom_ext fun _ ↦ by simp

/-- Functorial quandle isomorphism `FreeQuandle α ≃◃ FreeQuandle β` induced by `e : α ≃ β`. -/
def mapEquiv (e : α ≃ β) : FreeQuandle α ≃◃ FreeQuandle β where
  toFun := map e
  invFun := map e.symm
  left_inv q := by
    have hleft : (map e.symm).comp (map e) = ShelfHom.id (FreeQuandle α) := by
      rw [← map_comp, Equiv.symm_comp_self, map_id]
    exact DFunLike.congr_fun hleft q
  right_inv q := by
    have hright : (map e).comp (map e.symm) = ShelfHom.id (FreeQuandle β) := by
      rw [← map_comp, Equiv.self_comp_symm, map_id]
    exact DFunLike.congr_fun hright q
  map_act' := (map e).map_act

/-- Underlying action of `FreeQuandle.mapEquiv e` as `FreeQuandle.map e`. -/
@[simp, grind =]
theorem mapEquiv_apply (e : α ≃ β) (q : FreeQuandle α) : mapEquiv e q = map e q := rfl

/-- Evaluation of `FreeQuandle.mapEquiv e` on `FreeQuandle.of a`. -/
@[grind =]
theorem mapEquiv_of (e : α ≃ β) (a : α) : mapEquiv e (of a) = of (e a) :=
  map_of e a

/-- Underlying `ShelfHom` of `FreeQuandle.mapEquiv e`. -/
@[simp]
theorem toShelfHom_mapEquiv (e : α ≃ β) : (mapEquiv e).toShelfHom = map e := rfl

/-- Symmetry of `FreeQuandle.mapEquiv` commutes with `Equiv.symm`. -/
@[simp, grind =]
theorem mapEquiv_symm (e : α ≃ β) : (mapEquiv e).symm = mapEquiv e.symm := rfl

variable (α) in
/-- `FreeQuandle.mapEquiv` sends `Equiv.refl α` to `ShelfEquiv.refl (FreeQuandle α)`. -/
@[simp]
theorem mapEquiv_refl : mapEquiv (Equiv.refl α) = ShelfEquiv.refl (FreeQuandle α) :=
  ShelfEquiv.ext fun q ↦ DFunLike.congr_fun (map_id α) q

/-- `FreeQuandle.mapEquiv` preserves equivalence composition (`Equiv.trans`). -/
@[simp]
theorem mapEquiv_trans (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) :=
  ShelfEquiv.ext fun q ↦ DFunLike.congr_fun (map_comp e₂ e₁) q

end Functoriality

section ContrastWitnesses

/-- When `α` has at most one element, `FreeQuandle α` is canonically isomorphic to the trivial
quandle `Shelf.Trivial α` (in contrast with `FreeRack α`, which is nontrivial whenever `α` is
nonempty). -/
def equivTrivialOfSubsingleton (α : Type u) [Subsingleton α] :
    FreeQuandle α ≃◃ Shelf.Trivial α where
  toFun := lift Shelf.Trivial.ofVal
  invFun u := of u.val
  left_inv q := by
    let invHom : Shelf.Trivial α →◃ FreeQuandle α :=
      { toFun := fun u ↦ of u.val
        map_act' := fun {u v} ↦ by
          rw [Shelf.Trivial.act_eq, Subsingleton.elim u.val v.val, Quandle.fix] }
    have hleft : invHom.comp (lift Shelf.Trivial.ofVal) = ShelfHom.id (FreeQuandle α) :=
      hom_ext fun a ↦ congrArg invHom (lift_of Shelf.Trivial.ofVal a)
    exact DFunLike.congr_fun hleft q
  right_inv := fun ⟨a⟩ ↦ lift_of Shelf.Trivial.ofVal a
  map_act' := (lift Shelf.Trivial.ofVal).map_act

/-- Forward evaluation of `FreeQuandle.equivTrivialOfSubsingleton` on `FreeQuandle.of a`. -/
@[simp, grind =]
theorem equivTrivialOfSubsingleton_of {α : Type u} [Subsingleton α] (a : α) :
    equivTrivialOfSubsingleton α (of a) = Shelf.Trivial.ofVal a :=
  lift_of Shelf.Trivial.ofVal a

/-- Inverse evaluation of `FreeQuandle.equivTrivialOfSubsingleton`. -/
@[simp, grind =]
theorem equivTrivialOfSubsingleton_symm_apply {α : Type u} [Subsingleton α]
    (u : Shelf.Trivial α) :
    (equivTrivialOfSubsingleton α).symm u = of u.val := rfl

/-- Canonical quandle isomorphism `FreeQuandle Unit ≃◃ Shelf.Trivial Unit`. -/
def unitEquivTrivial : FreeQuandle Unit ≃◃ Shelf.Trivial Unit :=
  equivTrivialOfSubsingleton Unit

/-- `FreeQuandle α` is a subsingleton whenever `α` is a subsingleton. -/
instance instSubsingleton {α : Type u} [Subsingleton α] : Subsingleton (FreeQuandle α) :=
  (equivTrivialOfSubsingleton α).injective.subsingleton

/-- `FreeQuandle α` has a unique element `FreeQuandle.of default` whenever `α` has a unique
element (in particular `Unique (FreeQuandle Unit)`). -/
instance instUnique {α : Type u} [Unique α] : Unique (FreeQuandle α) :=
  uniqueOfSubsingleton (of default)

/-- `FreeQuandle α` is nontrivial whenever `α` is nontrivial (in particular
`Nontrivial (FreeQuandle Bool)`). -/
instance instNontrivial {α : Type u} [Nontrivial α] : Nontrivial (FreeQuandle α) :=
  of_injective.nontrivial

/-- `FreeQuandle Bool` is not a trivial shelf (`of true ◃ of false ≠ of false`), witnessed by its
evaluation into the infinite dihedral quandle `Quandle.Dihedral 0`. -/
theorem not_isTrivial_bool : ¬ Shelf.IsTrivial (FreeQuandle Bool) := by
  intro htriv
  let φ : FreeQuandle Bool →◃ Quandle.Dihedral 0 :=
    lift fun b ↦ Quandle.Dihedral.ofZMod (if b then (1 : ZMod 0) else 0)
  have h := congrArg (fun q ↦ Quandle.Dihedral.toZMod (φ q))
    (Shelf.isTrivial_iff.mp htriv (of true) (of false))
  simp only [φ, ShelfHom.map_act, lift_of, ↓reduceIte, Bool.false_eq_true,
    Quandle.Dihedral.toZMod_act, Quandle.Dihedral.toZMod_ofZMod, mul_one, sub_zero] at h
  exact absurd h (by decide)

private def boolDihedralSeq : ℕ → FreeQuandle Bool
  | 0 => of false
  | 1 => of true
  | n + 2 => boolDihedralSeq (n + 1) ◃ boolDihedralSeq n

/-- Unlike `FreeQuandle Unit` (which has cardinality `1`), the two-generator free quandle
`FreeQuandle Bool` is infinite, witnessed by iterating reflections onto `Quandle.Dihedral 0`. -/
instance instInfiniteBool : Infinite (FreeQuandle Bool) := by
  let φ : FreeQuandle Bool →◃ Quandle.Dihedral 0 :=
    lift fun b ↦ Quandle.Dihedral.ofZMod (if b then (1 : ZMod 0) else 0)
  have hval : ∀ n : ℕ,
      Quandle.Dihedral.toZMod (φ (boolDihedralSeq n)) = (n : ZMod 0) ∧
        Quandle.Dihedral.toZMod (φ (boolDihedralSeq (n + 1))) = ((n + 1 : ℕ) : ZMod 0) := by
    intro n
    induction n with
    | zero =>
      simp [φ, boolDihedralSeq]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      change Quandle.Dihedral.toZMod (φ (boolDihedralSeq (k + 1) ◃ boolDihedralSeq k)) =
        ((k + 2 : ℕ) : ZMod 0)
      rw [φ.map_act, Quandle.Dihedral.toZMod_act, ih.2, ih.1]
      push_cast
      ring
  refine Infinite.of_injective boolDihedralSeq fun m n hmn ↦ ?_
  have hcast : (m : ZMod 0) = (n : ZMod 0) := by
    rw [← (hval m).1, ← (hval n).1, hmn]
  exact Nat.cast_injective hcast

end ContrastWitnesses

end FreeQuandle

end
