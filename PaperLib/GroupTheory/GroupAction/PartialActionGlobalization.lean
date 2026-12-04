module

public import Mathlib.Algebra.Group.Action.TypeTags
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Order.Group.Action
public import Mathlib.Data.PFun
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Hom.Lattice
public import Mathlib.Order.UpperLower.Closure

import Mathlib.Algebra.Order.Group.Int

/-!
# Partial Monoid Actions and Order-Preserving Globalizations

This module develops the theory of left partial actions of monoids on sets, posets, and
meet-semilattices, together with the Megrelishvili--Schröder / Hollings set globalization
theorem and its order-preserving poset and meet-semilattice extensions.

## Main declarations

- `PaperLib.Semigroup.PartialMonoidAction` (and declarations in
  `PaperLib.Semigroup.PartialMonoidAction.*`):
  - `dom`, `fn`, `mk'`, `IsFull`, `IsGlobal`, `IsStrong`, `IsOrderPreserving` (with
    `IsOrderPreserving.isLowerSet_dom`), `IsEquivariant`: partial monoid actions via `PFun` and
    their structural predicates.
  - `ofMulAction`, `IsGlobal.toMulAction`, `isGlobalEquivMulAction`, `restrictGlobal`: global
    actions and subset restrictions.
  - `IsGlobalization`, `Globalization`, `IsOrderGlobalization`, `PosetGlobalization`,
    `IsSemilatticeGlobalization`, `SemilatticeGlobalization`: unbundled/bundled interfaces.
  - `SetGlobal`, `setGlobalMk`, `setGlobalInl`, `isGlobalization_setGlobalInl`,
    `setGlobalization`, `exists_globalization_iff_isStrong`: set globalization iff strong.
  - `PosetGlobal`, `posetGlobalMk`, `posetGlobalEmb`, `isLowerSet_range_posetGlobalEmb`,
    `isOrderGlobalization_posetGlobalEmb`, `posetGlobalization`, `exists_posetGlobalization`:
    order-preserving poset globalization.
  - `SemilatticeGlobal`, `semilatticeGlobalPrincipal`, `semilatticeGlobalEmb`,
    `isSemilatticeGlobalization_semilatticeGlobalEmb`, `semilatticeGlobalization`,
    `exists_semilatticeGlobalization`: order-preserving meet-semilattice globalization.
  - `finThreeNonStrongAction`, `not_exists_isGlobalization_finThreeNonStrongAction`,
    `nonposIntAction`, `nonposIntSemilatticeGlobalization`: concrete examples and counterexample.

## References

- M. Dokuchaev and R. Exel, *Associativity of crossed products by partial actions, enveloping
  actions and partial representations*, Trans. Amer. Math. Soc. (2004).
- R. Exel, *Partial actions of groups and actions of inverse semigroups*, Proc. Amer. Math.
  Soc. (1998).
- V. Gould and C. Hollings, *Partial actions of inverse and weakly left E-ample semigroups*,
  J. Aust. Math. Soc. (2009).
- C. Hollings, *Partial actions of monoids*, Semigroup Forum (2007).
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press (1995).
- M. V. Lawson, *Inverse Semigroups: The Theory of Partial Symmetries*, World Scientific (1998).
- M. Megrelishvili and L. Schröder, *Globalization of confluent partial actions on topological
  and metric spaces*, Topology Appl. (2004).
-/

public section

open Function Set

universe u₁ u₂

namespace PaperLib.Semigroup

/-! ### Partial Monoid Actions and Core Predicates -/

/-- A *left partial action* of a monoid `T` on a type `X` is a family of partial maps
`act t : X →. X` such that `1` acts as `PFun.id X` and `(act s).comp (act t) x ≤ act (s * t) x`
pointwise in `Part X`. -/
@[ext]
structure PartialMonoidAction (T X : Type*) [Monoid T] where
  /-- The partial transformation $x \mapsto t \cdot x$ associated with $t \in T$. -/
  act : T → X →. X
  /-- The identity element $1 \in T$ acts as the total identity on $X$. -/
  act_one : act 1 = PFun.id X
  /-- Partial associativity: `(act s).comp (act t) x ≤ act (s * t) x` in `Part X`. -/
  act_comp_le : ∀ s t : T, ∀ x : X, (act s).comp (act t) x ≤ act (s * t) x

namespace PartialMonoidAction

section Basic

variable {T X P : Type*} [Monoid T] (θ : PartialMonoidAction T X)

/-- The slice domain $\mathrm{dom}(t) = \{x \in X \mid \exists t \cdot x\}$ of `t : T`. -/
@[expose] def dom (t : T) : Set X := (θ.act t).Dom

/-- Definitional unfolding of `θ.dom t` as `(θ.act t).Dom`. -/
theorem dom_def (t : T) : θ.dom t = (θ.act t).Dom := rfl

/-- Membership in `θ.dom t` is equivalent to `(θ.act t x).Dom`. -/
@[simp, grind =]
theorem mem_dom_iff {t : T} {x : X} : x ∈ θ.dom t ↔ (θ.act t x).Dom := Iff.rfl

/-- An element `x` lies in `θ.dom t` iff there exists `y` with `y ∈ θ.act t x`. -/
theorem mem_dom_iff_exists {t : T} {x : X} : x ∈ θ.dom t ↔ ∃ y : X, y ∈ θ.act t x :=
  Part.dom_iff_mem

/-- Totalized evaluation `θ.fn t x hx` of `t · x` given `hx : x ∈ θ.dom t`. -/
@[expose] def fn (t : T) (x : X) (hx : x ∈ θ.dom t) : X := (θ.act t x).get hx

/-- Definitional unfolding of `θ.fn t x hx` as `(θ.act t x).get hx`. -/
theorem fn_def (t : T) (x : X) (hx : x ∈ θ.dom t) : θ.fn t x hx = (θ.act t x).get hx := rfl

/-- The value `θ.fn t x hx` belongs to the partial value `θ.act t x`. -/
@[simp]
theorem fn_mem (t : T) (x : X) (hx : x ∈ θ.dom t) : θ.fn t x hx ∈ θ.act t x := Part.get_mem hx

/-- Membership `y ∈ θ.act t x` holds iff `x ∈ θ.dom t` with value `θ.fn t x hx = y`. -/
theorem mem_act_iff {t : T} {x y : X} :
    y ∈ θ.act t x ↔ ∃ hx : x ∈ θ.dom t, θ.fn t x hx = y := Iff.rfl

/-- If `y ∈ θ.act t x` and `hx : x ∈ θ.dom t`, then `θ.fn t x hx = y`. -/
theorem fn_eq_of_mem {t : T} {x y : X} (hy : y ∈ θ.act t x) (hx : x ∈ θ.dom t) :
    θ.fn t x hx = y := Part.get_eq_of_mem hy hx

/-- Extensionality for `PartialMonoidAction` in terms of domains and evaluations. -/
theorem ext' {θ₁ θ₂ : PartialMonoidAction T X} (hdom : ∀ t x, x ∈ θ₁.dom t ↔ x ∈ θ₂.dom t)
    (hfn : ∀ t x h₁ h₂, θ₁.fn t x h₁ = θ₂.fn t x h₂) : θ₁ = θ₂ := by
  ext t x y
  exact ⟨fun hy ↦ let ⟨h₁, heq⟩ := hy; ⟨(hdom t x).mp h₁, (hfn t x h₁ _).symm.trans heq⟩,
    fun hy ↦ let ⟨h₂, heq⟩ := hy; ⟨(hdom t x).mpr h₂, (hfn t x _ h₂).trans heq⟩⟩

/-- Pointwise evaluation of `θ.act 1 x` as `Part.some x`. -/
@[simp, grind =]
theorem act_one_apply (x : X) : θ.act 1 x = Part.some x := congr_fun θ.act_one x

/-- Membership in `θ.act 1 x` is equality with `x`. -/
@[grind =]
theorem mem_act_one_iff {x y : X} : y ∈ θ.act 1 x ↔ y = x := by
  rw [act_one_apply, Part.mem_some_iff]

/-- Every element of `X` lies in `θ.dom 1`. -/
@[simp, grind =]
theorem dom_one : θ.dom 1 = Set.univ := by ext x; simp [θ.act_one_apply]

/-- Every element `x : X` belongs to `θ.dom 1`. -/
theorem one_mem_dom (x : X) : x ∈ θ.dom 1 := by simp

/-- The identity element acts as the identity on every `x : X`. -/
@[simp, grind =]
theorem fn_one (x : X) (hx : x ∈ θ.dom 1) : θ.fn 1 x hx = x :=
  Part.get_eq_of_mem (θ.mem_act_one_iff.mpr rfl) hx

/-- Relational partial associativity: `y ∈ θ.act t x` and `z ∈ θ.act s y` imply
`z ∈ θ.act (s * t) x`. -/
theorem mem_act_mul_of_mem {s t : T} {x y z : X} (hy : y ∈ θ.act t x) (hz : z ∈ θ.act s y) :
    z ∈ θ.act (s * t) x := θ.act_comp_le s t x z (Part.mem_bind hy hz)

/-- Domain closure under partial associativity. -/
theorem dom_mul_of_dom {s t : T} {x : X} (ht : x ∈ θ.dom t) (hs : θ.fn t x ht ∈ θ.dom s) :
    x ∈ θ.dom (s * t) :=
  θ.mem_dom_iff_exists.mpr ⟨_, θ.mem_act_mul_of_mem (θ.fn_mem t x ht) (θ.fn_mem s _ hs)⟩

/-- Value compatibility under partial associativity: `(s * t) · x = s · (t · x)`. -/
theorem fn_mul {s t : T} {x : X} (ht : x ∈ θ.dom t) (hs : θ.fn t x ht ∈ θ.dom s) :
    θ.fn (s * t) x (θ.dom_mul_of_dom ht hs) = θ.fn s (θ.fn t x ht) hs :=
  θ.fn_eq_of_mem (θ.mem_act_mul_of_mem (θ.fn_mem t x ht) (θ.fn_mem s _ hs)) _

/-- Construct a `PartialMonoidAction T X` from an explicit domain predicate and dependent
evaluation function. -/
@[expose] def mk' (dom : T → X → Prop) (funAct : (t : T) → (x : X) → dom t x → X)
    (dom_one : ∀ x : X, dom 1 x)
    (funAct_one : ∀ (x : X) (hx : dom 1 x), funAct 1 x hx = x)
    (dom_mul : ∀ (s t : T) (x : X) (ht : dom t x), dom s (funAct t x ht) → dom (s * t) x)
    (funAct_mul : ∀ (s t : T) (x : X) (ht : dom t x) (hs : dom s (funAct t x ht)),
      funAct (s * t) x (dom_mul s t x ht hs) = funAct s (funAct t x ht) hs) :
    PartialMonoidAction T X where
  act t x := ⟨dom t x, funAct t x⟩
  act_one := funext fun x ↦ Part.ext' (iff_true_intro (dom_one x)) fun h _ ↦ funAct_one x h
  act_comp_le s t x z hxz := by
    rcases Part.mem_bind_iff.mp hxz with ⟨y, ⟨ht, rfl⟩, ⟨hs, rfl⟩⟩
    exact ⟨dom_mul s t x ht hs, funAct_mul s t x ht hs⟩

/-- Membership in `(mk' ...).dom t` reduces to `dom t x`. -/
@[grind =]
theorem mem_dom_mk' (dom : T → X → Prop) (funAct : (t : T) → (x : X) → dom t x → X)
    (dom_one funAct_one dom_mul funAct_mul) {t : T} {x : X} :
    x ∈ (mk' dom funAct dom_one funAct_one dom_mul funAct_mul).dom t ↔ dom t x := Iff.rfl

/-- Evaluation of `(mk' ...).fn t x hx` reduces to `funAct t x hx`. -/
@[simp, grind =]
theorem fn_mk' (dom : T → X → Prop) (funAct : (t : T) → (x : X) → dom t x → X)
    (dom_one funAct_one dom_mul funAct_mul) {t : T} {x : X} (hx : dom t x) :
    (mk' dom funAct dom_one funAct_one dom_mul funAct_mul).fn t x hx = funAct t x hx := rfl

/-- Membership in `(mk' ...).act t x` holds iff `x` satisfies `dom t` with image `y`. -/
@[simp, grind =]
theorem mem_act_mk' (dom : T → X → Prop) (funAct : (t : T) → (x : X) → dom t x → X)
    (dom_one funAct_one dom_mul funAct_mul) {t : T} {x y : X} :
    y ∈ (mk' dom funAct dom_one funAct_one dom_mul funAct_mul).act t x ↔
      ∃ hx : dom t x, funAct t x hx = y := Iff.rfl

/-- A partial monoid action is *full* if every `t : T` has a nonempty domain. -/
@[expose] def IsFull : Prop := ∀ t : T, (θ.dom t).Nonempty

/-- Definitional unfolding of `θ.IsFull`. -/
theorem isFull_def : θ.IsFull ↔ ∀ t : T, (θ.dom t).Nonempty := Iff.rfl

/-- Characterization of fullness in terms of pointwise existence. -/
theorem isFull_iff : θ.IsFull ↔ ∀ t : T, ∃ x : X, x ∈ θ.dom t := Iff.rfl

/-- A partial monoid action is *global* if `θ.dom t = Set.univ` for every `t : T`. -/
@[expose] def IsGlobal : Prop := ∀ t : T, θ.dom t = Set.univ

/-- Definitional unfolding of `θ.IsGlobal`. -/
theorem isGlobal_def : θ.IsGlobal ↔ ∀ t : T, θ.dom t = Set.univ := Iff.rfl

/-- A partial monoid action is global iff `x ∈ θ.dom t` for every `t` and `x`. -/
theorem isGlobal_iff : θ.IsGlobal ↔ ∀ (t : T) (x : X), x ∈ θ.dom t := by
  simp only [IsGlobal, Set.eq_univ_iff_forall]

/-- On a global partial action, every `x` belongs to `θ.dom t`. -/
theorem IsGlobal.mem_dom {θ : PartialMonoidAction T X} (hθ : θ.IsGlobal) (t : T) (x : X) :
    x ∈ θ.dom t := θ.isGlobal_iff.mp hθ t x

/-- A global partial action on a nonempty type is full. -/
theorem IsGlobal.isFull [Nonempty X] {θ : PartialMonoidAction T X} (hθ : θ.IsGlobal) :
    θ.IsFull := fun t ↦ let ⟨x⟩ := ‹Nonempty X›; ⟨x, hθ.mem_dom t x⟩

/-- A partial monoid action is *strong* if `x ∈ θ.dom t` and `x ∈ θ.dom (s * t)` imply
`θ.fn t x ht ∈ θ.dom s`. -/
@[expose] def IsStrong : Prop :=
  ∀ ⦃s t : T⦄ ⦃x : X⦄ (ht : x ∈ θ.dom t), x ∈ θ.dom (s * t) → θ.fn t x ht ∈ θ.dom s

/-- Definitional unfolding of `θ.IsStrong`. -/
theorem isStrong_def :
    θ.IsStrong ↔
      ∀ ⦃s t : T⦄ ⦃x : X⦄ (ht : x ∈ θ.dom t), x ∈ θ.dom (s * t) → θ.fn t x ht ∈ θ.dom s :=
  Iff.rfl

/-- Relational characterization of `θ.IsStrong`. -/
theorem isStrong_iff :
    θ.IsStrong ↔ ∀ ⦃s t : T⦄ ⦃x y : X⦄, y ∈ θ.act t x → x ∈ θ.dom (s * t) → y ∈ θ.dom s :=
  ⟨fun h _ _ _ _ ⟨ht, heq⟩ hst ↦ heq ▸ h ht hst, fun h _ _ _ ht hst ↦ h (θ.fn_mem _ _ ht) hst⟩

/-- On a strong partial action, `y ∈ θ.act t x` and `z ∈ θ.act (s * t) x` imply
`z ∈ θ.act s y`. -/
theorem IsStrong.mem_act_of_mem_mul {θ : PartialMonoidAction T X} (hθ : θ.IsStrong)
    {s t : T} {x y z : X} (hy : y ∈ θ.act t x) (hz : z ∈ θ.act (s * t) x) : z ∈ θ.act s y := by
  rcases hy with ⟨ht, rfl⟩; rcases hz with ⟨hst, rfl⟩
  have hs : θ.fn t x ht ∈ θ.dom s := hθ ht hst
  exact ⟨hs, (θ.fn_mul ht hs).symm⟩

/-- On a strong partial action, `θ.fn s (θ.fn t x ht) _ = θ.fn (s * t) x hst`. -/
theorem IsStrong.fn_mul_eq {θ : PartialMonoidAction T X} (hθ : θ.IsStrong)
    {s t : T} {x : X} (ht : x ∈ θ.dom t) (hst : x ∈ θ.dom (s * t)) :
    θ.fn s (θ.fn t x ht) (hθ ht hst) = θ.fn (s * t) x hst :=
  (θ.fn_mul ht (hθ ht hst)).symm

/-- On a strong partial action, if `x ∈ θ.dom t`, then `θ.act (s * t) x = θ.act s (θ.fn t x ht)`. -/
theorem IsStrong.act_mul_eq {θ : PartialMonoidAction T X} (hθ : θ.IsStrong)
    (s t : T) (x : X) (ht : x ∈ θ.dom t) :
    θ.act (s * t) x = θ.act s (θ.fn t x ht) :=
  Part.ext' ⟨fun hst ↦ hθ ht hst, fun hs ↦ θ.dom_mul_of_dom ht hs⟩
    fun hst _ ↦ (hθ.fn_mul_eq ht hst).symm

/-- Every global partial monoid action is strong. -/
theorem IsGlobal.isStrong {θ : PartialMonoidAction T X} (hθ : θ.IsGlobal) : θ.IsStrong :=
  fun s _ _ _ _ ↦ hθ.mem_dom s _

/-- A partial monoid action on a preorder `P` is *order-preserving* if `x ≤ y` and
`y ∈ θ.dom t` imply `x ∈ θ.dom t` and `t · x ≤ t · y`. -/
@[expose] def IsOrderPreserving [Preorder P] (θ : PartialMonoidAction T P) : Prop :=
  ∀ ⦃t : T⦄ ⦃x y : P⦄, x ≤ y → ∀ hy : y ∈ θ.dom t, ∃ hx : x ∈ θ.dom t, θ.fn t x hx ≤ θ.fn t y hy

/-- Definitional unfolding of `θ.IsOrderPreserving`. -/
theorem isOrderPreserving_def [Preorder P] (θ : PartialMonoidAction T P) :
    θ.IsOrderPreserving ↔
      ∀ ⦃t : T⦄ ⦃x y : P⦄, x ≤ y → ∀ hy : y ∈ θ.dom t,
        ∃ hx : x ∈ θ.dom t, θ.fn t x hx ≤ θ.fn t y hy := Iff.rfl

/-- Characterization of `θ.IsOrderPreserving`. -/
theorem isOrderPreserving_iff [Preorder P] (θ : PartialMonoidAction T P) :
    θ.IsOrderPreserving ↔
      ∀ ⦃t : T⦄ ⦃x y : P⦄, x ≤ y → y ∈ θ.dom t →
        ∃ hx : x ∈ θ.dom t, ∀ hy : y ∈ θ.dom t, θ.fn t x hx ≤ θ.fn t y hy :=
  ⟨fun h _ _ _ hxy hy ↦ let ⟨hx, hle⟩ := h hxy hy; ⟨hx, fun _ ↦ hle⟩,
    fun h _ _ _ hxy hy ↦ let ⟨hx, hle⟩ := h hxy hy; ⟨hx, hle hy⟩⟩

/-- In an order-preserving partial action, `x ≤ y` and `y ∈ θ.dom t` imply `x ∈ θ.dom t`. -/
theorem IsOrderPreserving.dom_of_le [Preorder P] {θ : PartialMonoidAction T P}
    (hθ : θ.IsOrderPreserving) {t : T} {x y : P} (hxy : x ≤ y) (hy : y ∈ θ.dom t) :
    x ∈ θ.dom t := (hθ hxy hy).1

/-- In an order-preserving partial action, every slice domain `θ.dom t` is a lower set. -/
theorem IsOrderPreserving.isLowerSet_dom [Preorder P] {θ : PartialMonoidAction T P}
    (hθ : θ.IsOrderPreserving) (t : T) : IsLowerSet (θ.dom t) :=
  fun _ _ hxy hy ↦ hθ.dom_of_le hxy hy

/-- Monotonicity of evaluation for an order-preserving partial action. -/
theorem IsOrderPreserving.fn_le_fn [Preorder P] {θ : PartialMonoidAction T P}
    (hθ : θ.IsOrderPreserving) {t : T} {x y : P} (hxy : x ≤ y)
    (hx : x ∈ θ.dom t) (hy : y ∈ θ.dom t) : θ.fn t x hx ≤ θ.fn t y hy := (hθ hxy hy).2

/-- A map `f : X → Y` into a global left `T`-action `Y` is `θ`-equivariant if `y ∈ θ.act t x`
implies `t • f x = f y`. -/
@[expose] def IsEquivariant {Y : Type*} [MulAction T Y] (f : X → Y) : Prop :=
  ∀ ⦃t : T⦄ ⦃x y : X⦄, y ∈ θ.act t x → t • f x = f y

/-- Definitional unfolding of `θ.IsEquivariant f`. -/
theorem isEquivariant_def {Y : Type*} [MulAction T Y] (f : X → Y) :
    θ.IsEquivariant f ↔ ∀ ⦃t : T⦄ ⦃x y : X⦄, y ∈ θ.act t x → t • f x = f y := Iff.rfl

/-- Equivalence characterization of `θ.IsEquivariant f`. -/
theorem isEquivariant_iff {Y : Type*} [MulAction T Y] (f : X → Y) :
    θ.IsEquivariant f ↔ ∀ (t : T) (x : X) (hx : x ∈ θ.dom t), t • f x = f (θ.fn t x hx) :=
  ⟨fun h t x hx ↦ h (θ.fn_mem t x hx), fun h t x _ ⟨hx, heq⟩ ↦ heq ▸ h t x hx⟩

end Basic

/-! ### Global Actions, Equivalence with `MulAction`, and Subset Restrictions -/

section GlobalAndRestrict

section OfMulAction

/-- View a global monoid action `MulAction T X` as a partial monoid action. -/
@[expose] def ofMulAction (T X : Type*) [Monoid T] [MulAction T X] :
    PartialMonoidAction T X where
  act t := PFun.lift (t • ·)
  act_one := funext fun x ↦ by simp [one_smul]
  act_comp_le s t x z hxz := by
    rcases Part.mem_bind_iff.mp hxz with ⟨y, hy, hz⟩
    simp only [PFun.coe_val, Part.mem_some_iff] at hy hz ⊢
    rw [hz, hy, mul_smul]

/-- Evaluation of `(ofMulAction T X).act t x` is `Part.some (t • x)`. -/
@[simp, grind =]
theorem act_ofMulAction (T X : Type*) [Monoid T] [MulAction T X] (t : T) (x : X) :
    (ofMulAction T X).act t x = Part.some (t • x) := rfl

/-- Every element belongs to the domain of `ofMulAction T X`. -/
@[simp, grind =]
theorem dom_ofMulAction (T X : Type*) [Monoid T] [MulAction T X] (t : T) :
    (ofMulAction T X).dom t = Set.univ := rfl

/-- Evaluation of `(ofMulAction T X).fn t x hx` equals `t • x`. -/
@[simp, grind =]
theorem fn_ofMulAction (T X : Type*) [Monoid T] [MulAction T X] (t : T) (x : X)
    (hx : x ∈ (ofMulAction T X).dom t) : (ofMulAction T X).fn t x hx = t • x := rfl

/-- The partial action induced by a global `MulAction` is global. -/
theorem isGlobal_ofMulAction (T X : Type*) [Monoid T] [MulAction T X] :
    (ofMulAction T X).IsGlobal := fun _ ↦ rfl

/-- The partial action induced by a global `MulAction` is strong. -/
theorem isStrong_ofMulAction (T X : Type*) [Monoid T] [MulAction T X] :
    (ofMulAction T X).IsStrong := (isGlobal_ofMulAction T X).isStrong

/-- An order-preserving global `MulAction` induces an order-preserving partial action. -/
theorem isOrderPreserving_ofMulAction (T P : Type*) [Monoid T] [Preorder P] [MulAction T P]
    [CovariantClass T P HSMul.hSMul LE.le] : (ofMulAction T P).IsOrderPreserving :=
  fun t _ _ hxy _ ↦ ⟨Set.mem_univ _, smul_le_smul_left t hxy⟩

end OfMulAction

section ToMulAction

variable {T X : Type*} [Monoid T]

/-- Reconstruct a global `MulAction T X` from a global partial monoid action `hθ : θ.IsGlobal`. -/
@[expose, instance_reducible]
def IsGlobal.toMulAction {θ : PartialMonoidAction T X} (hθ : θ.IsGlobal) : MulAction T X where
  smul t x := θ.fn t x (hθ.mem_dom t x)
  one_smul x := θ.fn_one x _
  mul_smul s t x := θ.fn_mul (hθ.mem_dom t x) (hθ.mem_dom s _)

/-- Evaluation of scalar multiplication on `hθ.toMulAction`. -/
theorem IsGlobal.toMulAction_smul {θ : PartialMonoidAction T X} (hθ : θ.IsGlobal)
    (t : T) (x : X) :
    @SMul.smul T X hθ.toMulAction.toSMul t x = θ.fn t x (hθ.mem_dom t x) := rfl

/-- An order-preserving global partial action induces an order-preserving global `MulAction`. -/
theorem IsGlobal.covariantClass_toMulAction [Preorder X] {θ : PartialMonoidAction T X}
    (hθ : θ.IsGlobal) (hord : θ.IsOrderPreserving) :
    let _ := hθ.toMulAction
    CovariantClass T X HSMul.hSMul LE.le :=
  let _ := hθ.toMulAction
  ⟨fun _ _ _ hxy ↦ hord.fn_le_fn hxy _ _⟩

end ToMulAction

/-- Canonical equivalence between global partial monoid actions and `MulAction T X`. -/
@[expose] def isGlobalEquivMulAction (T X : Type*) [Monoid T] :
    {θ : PartialMonoidAction T X // θ.IsGlobal} ≃ MulAction T X where
  toFun θ := θ.prop.toMulAction
  invFun m := ⟨@ofMulAction T X _ m, @isGlobal_ofMulAction T X _ m⟩
  left_inv := fun ⟨_, hθ⟩ ↦ Subtype.ext <| ext'
    (fun t x ↦ ⟨fun _ ↦ hθ.mem_dom t x, fun _ ↦ Set.mem_univ x⟩) (fun _ _ _ _ ↦ rfl)
  right_inv m := by cases m; rfl

/-- Forward evaluation of `isGlobalEquivMulAction T X`. -/
@[simp, grind =]
theorem isGlobalEquivMulAction_apply {T X : Type*} [Monoid T]
    (θ : {θ : PartialMonoidAction T X // θ.IsGlobal}) :
    isGlobalEquivMulAction T X θ = θ.prop.toMulAction := rfl

/-- Coercion of `(isGlobalEquivMulAction T X).symm m` recovers `ofMulAction`. -/
@[simp, grind =]
theorem coe_isGlobalEquivMulAction_symm_apply {T X : Type*} [Monoid T] (m : MulAction T X) :
    ((isGlobalEquivMulAction T X).symm m : PartialMonoidAction T X) = @ofMulAction T X _ m := rfl

/-- Restriction of a global `MulAction T X` to a subset `U : Set X`, defined on
`{u : U | t • (u : X) ∈ U}` by `u ↦ ⟨t • (u : X), _⟩`. -/
@[expose] def restrictGlobal (T : Type*) [Monoid T] {X : Type*} [MulAction T X] (U : Set X) :
    PartialMonoidAction T U :=
  mk' (fun t u ↦ t • (u : X) ∈ U) (fun t u h ↦ ⟨t • (u : X), h⟩)
    (fun u ↦ by rw [one_smul]; exact u.2)
    (fun u _ ↦ Subtype.ext (one_smul T (u : X)))
    (fun s t u _ hs ↦ by rw [mul_smul]; exact hs)
    (fun s t u _ _ ↦ Subtype.ext (mul_smul s t (u : X)))

section RestrictLemmas

variable {T X : Type*} [Monoid T]

/-- Membership in `(restrictGlobal T U).dom t` holds iff `t • (u : X) ∈ U`. -/
@[grind =]
theorem mem_dom_restrictGlobal_iff [MulAction T X] {U : Set X} {t : T} {u : U} :
    u ∈ (restrictGlobal T U).dom t ↔ t • (u : X) ∈ U := Iff.rfl

/-- Evaluation of `(restrictGlobal T U).fn t u hu` is `⟨t • (u : X), hu⟩`. -/
@[simp, grind =]
theorem fn_restrictGlobal [MulAction T X] {U : Set X} {t : T} {u : U}
    (hu : u ∈ (restrictGlobal T U).dom t) :
    (restrictGlobal T U).fn t u hu = ⟨t • (u : X), hu⟩ := rfl

/-- Membership `v ∈ (restrictGlobal T U).act t u` holds iff `t • (u : X) = (v : X)`. -/
@[simp, grind =]
theorem mem_act_restrictGlobal_iff [MulAction T X] {U : Set X} {t : T} {u v : U} :
    v ∈ (restrictGlobal T U).act t u ↔ t • (u : X) = (v : X) := by
  simp only [restrictGlobal, mem_act_mk']
  exact ⟨fun ⟨_, h⟩ ↦ congrArg Subtype.val h, fun h ↦ ⟨h.symm ▸ v.2, Subtype.ext h⟩⟩

/-- Every subset restriction of a global action is strong. -/
theorem isStrong_restrictGlobal [MulAction T X] (U : Set X) :
    (restrictGlobal T U).IsStrong := fun _ _ _ _ hst ↦ by
  simp only [mem_dom_restrictGlobal_iff, fn_restrictGlobal] at hst ⊢; rwa [← mul_smul]

/-- Subset restriction is global iff `U` is `T`-invariant. -/
theorem isGlobal_restrictGlobal_iff [MulAction T X] (U : Set X) :
    (restrictGlobal T U).IsGlobal ↔ ∀ t : T, ∀ u ∈ U, t • u ∈ U :=
  ⟨fun h t u hu ↦ h.mem_dom t ⟨u, hu⟩, fun h ↦ (isGlobal_iff _).mpr fun t u ↦ h t u.1 u.2⟩

/-- Subset restriction is full iff for every `t : T`, some `u ∈ U` satisfies `t • u ∈ U`. -/
theorem isFull_restrictGlobal_iff [MulAction T X] (U : Set X) :
    (restrictGlobal T U).IsFull ↔ ∀ t : T, ∃ u ∈ U, t • u ∈ U :=
  ⟨fun h t ↦ let ⟨u, hu⟩ := h t; ⟨u.1, u.2, hu⟩,
    fun h t ↦ let ⟨u, hu, htu⟩ := h t; ⟨⟨u, hu⟩, htu⟩⟩

/-- When `T` acts monotonically on a preorder `X`, the restricted partial action on `U` is
order-preserving iff whenever `e ≤ f` in `U` and `t • f ∈ U`, we also have `t • e ∈ U`. -/
theorem isOrderPreserving_restrictGlobal_iff [Preorder X] [MulAction T X]
    [CovariantClass T X HSMul.hSMul LE.le] (U : Set X) :
    (restrictGlobal T U).IsOrderPreserving ↔
      ∀ (t : T) ⦃e f : X⦄, e ∈ U → f ∈ U → e ≤ f → t • f ∈ U → t • e ∈ U :=
  ⟨fun h _ _ _ he hf hef htf ↦ h.dom_of_le (x := ⟨_, he⟩) (y := ⟨_, hf⟩) hef htf,
    fun h t ⟨_, he⟩ ⟨_, hf⟩ hef htf ↦ ⟨h t he hf hef htf, smul_le_smul_left t hef⟩⟩

/-- Restricting a monotone global action on `X` to a lower set `U` yields an order-preserving
partial action. -/
theorem isOrderPreserving_restrictGlobal_of_isLowerSet [Preorder X] [MulAction T X]
    [CovariantClass T X HSMul.hSMul LE.le] {U : Set X} (hU : IsLowerSet U) :
    (restrictGlobal T U).IsOrderPreserving :=
  (isOrderPreserving_restrictGlobal_iff U).mpr fun t _ _ _ _ hef htf ↦
    hU (smul_le_smul_left t hef) htf

end RestrictLemmas
end GlobalAndRestrict

/-! ### Globalization Interfaces -/

section GlobalizationInterfaces

variable {T X P Y : Type*} [Monoid T]

/-- Predicate asserting that `(X', ι)` together with `[MulAction T X']` is a globalization of
`θ : PartialMonoidAction T X`. -/
structure IsGlobalization (θ : PartialMonoidAction T X) {X' : Type*} [MulAction T X']
    (ι : X → X') : Prop where
  /-- The embedding `ι : X → X'` is injective. -/
  injective : Function.Injective ι
  /-- `x` lies in `θ.dom t` iff `t • ι x` lands in `Set.range ι`. -/
  dom_iff : ∀ t : T, ∀ x : X, x ∈ θ.dom t ↔ t • ι x ∈ Set.range ι
  /-- When `x ∈ θ.dom t`, `ι (t · x) = t • ι x`. -/
  smul_eq : ∀ t : T, ∀ (x : X) (hx : x ∈ θ.dom t), ι (θ.fn t x hx) = t • ι x

/-- Equivalence characterization of `θ.IsGlobalization ι`. -/
theorem isGlobalization_iff (θ : PartialMonoidAction T X) {X' : Type*} [MulAction T X']
    (ι : X → X') :
    θ.IsGlobalization ι ↔ Function.Injective ι ∧
      (∀ t : T, ∀ x : X, x ∈ θ.dom t ↔ t • ι x ∈ Set.range ι) ∧
      (∀ t : T, ∀ (x : X) (hx : x ∈ θ.dom t), ι (θ.fn t x hx) = t • ι x) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Any partial monoid action admitting a globalization must be strong. -/
theorem IsGlobalization.isStrong {θ : PartialMonoidAction T X} {X' : Type*} [MulAction T X']
    {ι : X → X'} (hι : θ.IsGlobalization ι) : θ.IsStrong := by
  intro s t x ht hst
  refine (hι.dom_iff s (θ.fn t x ht)).mpr ⟨θ.fn (s * t) x hst, ?_⟩
  rw [hι.smul_eq (s * t) x hst, mul_smul, ← hι.smul_eq t x ht]

/-- Under a globalization `ι`, `t • ι x = ι y` holds iff `y ∈ θ.act t x`. -/
theorem IsGlobalization.smul_eq_iff {θ : PartialMonoidAction T X} {X' : Type*} [MulAction T X']
    {ι : X → X'} (hι : θ.IsGlobalization ι) {t : T} {x y : X} :
    t • ι x = ι y ↔ y ∈ θ.act t x := by
  constructor
  · intro h
    have hx : x ∈ θ.dom t := (hι.dom_iff t x).mpr ⟨y, h.symm⟩
    exact ⟨hx, hι.injective ((hι.smul_eq t x hx).trans h)⟩
  · rintro ⟨hx, rfl⟩
    exact (hι.smul_eq t x hx).symm

/-- A globalization map `ι` is `θ`-equivariant. -/
theorem IsGlobalization.isEquivariant {θ : PartialMonoidAction T X} {X' : Type*} [MulAction T X']
    {ι : X → X'} (hι : θ.IsGlobalization ι) : θ.IsEquivariant ι :=
  fun _ _ _ h ↦ hι.smul_eq_iff.mpr h

/-- If `θ` is order-preserving and `ι : P ↪o X'` is an order-embedding globalization, then
whenever `e ≤ f` in `Set.range ι` and `t • f ∈ Set.range ι`, we have `t • e ∈ Set.range ι`. -/
theorem IsOrderPreserving.condA_of_isGlobalization [Preorder P] {θ : PartialMonoidAction T P}
    (hord : θ.IsOrderPreserving) {X' : Type*} [Preorder X'] [MulAction T X']
    {ι : P ↪o X'} (hι : θ.IsGlobalization ι) :
    ∀ (t : T) ⦃e f : X'⦄, e ∈ Set.range ι → f ∈ Set.range ι → e ≤ f →
      t • f ∈ Set.range ι → t • e ∈ Set.range ι := by
  rintro t _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ hxy htf
  exact (hι.dom_iff t x).mp (hord.dom_of_le (ι.le_iff_le.mp hxy) ((hι.dom_iff t y).mpr htf))

/-- If `θ` is full and `ι` is a globalization, then for every `t : T` there exists
`x ∈ Set.range ι` with `t • x ∈ Set.range ι`. -/
theorem IsFull.condB_of_isGlobalization {θ : PartialMonoidAction T X} (hfull : θ.IsFull)
    {X' : Type*} [MulAction T X'] {ι : X → X'} (hι : θ.IsGlobalization ι) :
    ∀ t : T, ∃ x ∈ Set.range ι, t • x ∈ Set.range ι := fun t ↦
  let ⟨x, hx⟩ := hfull t
  ⟨ι x, ⟨x, rfl⟩, (hι.dom_iff t x).mp hx⟩

/-- Unbundled predicate for an order-preserving poset globalization `(P', ι)` where `ι : P ↪o P'`
has lower-set image and `T` acts monotonically on `P'`. -/
structure IsOrderGlobalization [PartialOrder P] (θ : PartialMonoidAction T P)
    {P' : Type*} [PartialOrder P'] [MulAction T P'] (ι : P ↪o P') : Prop where
  /-- The global action of `T` on `P'` is order-preserving. -/
  covariantClass : CovariantClass T P' HSMul.hSMul LE.le
  /-- The image `Set.range ι` is a lower set in `P'`. -/
  isLowerSet_range : IsLowerSet (Set.range ι)
  /-- The underlying set globalization property holds for `ι`. -/
  toIsGlobalization : θ.IsGlobalization ι

/-- Every partial action admitting an order globalization is order-preserving. -/
theorem IsOrderGlobalization.isOrderPreserving [PartialOrder P] {θ : PartialMonoidAction T P}
    {P' : Type*} [PartialOrder P'] [MulAction T P'] {ι : P ↪o P'}
    (hι : θ.IsOrderGlobalization ι) : θ.IsOrderPreserving := by
  have _ := hι.covariantClass
  intro t x y hxy hy
  have htx : t • ι x ∈ Set.range ι :=
    hι.isLowerSet_range (smul_le_smul_left t (ι.monotone hxy))
      ((hι.toIsGlobalization.dom_iff t y).mp hy)
  have hx : x ∈ θ.dom t := (hι.toIsGlobalization.dom_iff t x).mpr htx
  refine ⟨hx, ι.le_iff_le.mp ?_⟩
  rw [hι.toIsGlobalization.smul_eq t x hx, hι.toIsGlobalization.smul_eq t y hy]
  exact smul_le_smul_left t (ι.monotone hxy)

/-- Unbundled predicate for an order-preserving semilattice globalization `(X', κ)` where `X'` is a
meet-semilattice with top, `κ : InfHom Y X'` is injective, and `T` acts monotonically on `X'`. -/
structure IsSemilatticeGlobalization [SemilatticeInf Y] (θ : PartialMonoidAction T Y)
    {X' : Type*} [SemilatticeInf X'] [OrderTop X'] [MulAction T X'] (κ : InfHom Y X') : Prop where
  /-- The global action of `T` on `X'` is order-preserving. -/
  covariantClass : CovariantClass T X' HSMul.hSMul LE.le
  /-- `κ` is injective, hence a semilattice embedding. -/
  injective : Function.Injective κ
  /-- The underlying set globalization property holds for `κ`. -/
  toIsGlobalization : θ.IsGlobalization κ

/-- View the injective `InfHom` of a semilattice globalization as an `OrderEmbedding`. -/
@[expose]
def IsSemilatticeGlobalization.orderEmbedding [SemilatticeInf Y] {θ : PartialMonoidAction T Y}
    {X' : Type*} [SemilatticeInf X'] [OrderTop X'] [MulAction T X'] {κ : InfHom Y X'}
    (hκ : θ.IsSemilatticeGlobalization κ) : Y ↪o X' :=
  orderEmbeddingOfInjective κ hκ.injective

/-- Evaluation of `hκ.orderEmbedding` agrees with `κ`. -/
@[simp, grind =]
theorem IsSemilatticeGlobalization.orderEmbedding_apply [SemilatticeInf Y]
    {θ : PartialMonoidAction T Y} {X' : Type*} [SemilatticeInf X'] [OrderTop X']
    [MulAction T X'] {κ : InfHom Y X'} (hκ : θ.IsSemilatticeGlobalization κ) (y : Y) :
    hκ.orderEmbedding y = κ y := rfl

end GlobalizationInterfaces

section BundledGlobalizations

/-- Bundled witness of a set globalization of `θ : PartialMonoidAction T X`. -/
structure Globalization {T : Type u₁} {X : Type u₂} [Monoid T]
    (θ : PartialMonoidAction T X) : Type (max u₁ u₂ + 1) where
  /-- The enveloping global `T`-set. -/
  carrier : Type (max u₁ u₂)
  /-- The global left `T`-action on `carrier`. -/
  [mulAction : MulAction T carrier]
  /-- The canonical injection `X → carrier`. -/
  inj : X → carrier
  /-- Injectivity of `inj`. -/
  inj_injective : Function.Injective inj
  /-- `x ∈ θ.dom t` iff `t • inj x` lies in `Set.range inj`. -/
  dom_iff : ∀ t : T, ∀ x : X, x ∈ θ.dom t ↔ t • inj x ∈ Set.range inj
  /-- Intertwining equation `inj (t · x) = t • inj x` on `θ.dom t`. -/
  smul_inj : ∀ t : T, ∀ (x : X) (hx : x ∈ θ.dom t), inj (θ.fn t x hx) = t • inj x

attribute [instance] Globalization.mulAction

/-- A bundled `Globalization` satisfies `IsGlobalization`. -/
theorem Globalization.isGlobalization {T : Type u₁} {X : Type u₂} [Monoid T]
    {θ : PartialMonoidAction T X} (G : θ.Globalization) :
    θ.IsGlobalization G.inj := ⟨G.inj_injective, G.dom_iff, G.smul_inj⟩

/-- Bundled witness of an order-preserving poset globalization of `θ`. -/
structure PosetGlobalization {T : Type u₁} {P : Type u₂} [Monoid T] [PartialOrder P]
    (θ : PartialMonoidAction T P) : Type (max u₁ u₂ + 1) where
  /-- The enveloping poset carrier. -/
  carrier : Type (max u₁ u₂)
  [partialOrder : PartialOrder carrier]
  [mulAction : MulAction T carrier]
  [covariantClass : CovariantClass T carrier HSMul.hSMul LE.le]
  /-- Order-embedding from `P` into `carrier`. -/
  emb : P ↪o carrier
  /-- The image `Set.range emb` is a lower set in `carrier`. -/
  isLowerSet_range : IsLowerSet (Set.range emb)
  /-- `x ∈ θ.dom t` iff `t • emb x` lies in `Set.range emb`. -/
  dom_iff : ∀ t : T, ∀ x : P, x ∈ θ.dom t ↔ t • emb x ∈ Set.range emb
  /-- Intertwining equation `emb (t · x) = t • emb x` on `θ.dom t`. -/
  smul_emb : ∀ t : T, ∀ (x : P) (hx : x ∈ θ.dom t), emb (θ.fn t x hx) = t • emb x

attribute [instance] PosetGlobalization.partialOrder PosetGlobalization.mulAction
  PosetGlobalization.covariantClass

/-- Forget the order structure of a `PosetGlobalization` to obtain a `Globalization`. -/
@[expose]
def PosetGlobalization.toGlobalization {T : Type u₁} {P : Type u₂} [Monoid T] [PartialOrder P]
    {θ : PartialMonoidAction T P} (G : θ.PosetGlobalization) : θ.Globalization where
  carrier := G.carrier; mulAction := G.mulAction; inj := G.emb
  inj_injective := G.emb.injective; dom_iff := G.dom_iff; smul_inj := G.smul_emb

/-- A bundled `PosetGlobalization` satisfies `IsOrderGlobalization`. -/
theorem PosetGlobalization.isOrderGlobalization {T : Type u₁} {P : Type u₂} [Monoid T]
    [PartialOrder P] {θ : PartialMonoidAction T P} (G : θ.PosetGlobalization) :
    θ.IsOrderGlobalization G.emb :=
  ⟨G.covariantClass, G.isLowerSet_range, ⟨G.emb.injective, G.dom_iff, G.smul_emb⟩⟩

/-- Bundled witness of an order-preserving semilattice globalization of `θ`. -/
structure SemilatticeGlobalization {T : Type u₁} {Y : Type u₂} [Monoid T]
    [SemilatticeInf Y] (θ : PartialMonoidAction T Y) : Type (max u₁ u₂ + 1) where
  /-- The enveloping meet-semilattice carrier. -/
  carrier : Type (max u₁ u₂)
  [semilatticeInf : SemilatticeInf carrier]
  [orderTop : OrderTop carrier]
  [mulAction : MulAction T carrier]
  [covariantClass : CovariantClass T carrier HSMul.hSMul LE.le]
  /-- Meet-preserving map from `Y` into `carrier`. -/
  emb : InfHom Y carrier
  /-- Injectivity of `emb` (making it a semilattice embedding). -/
  emb_injective : Function.Injective emb
  /-- `x ∈ θ.dom t` iff `t • emb x` lies in `Set.range emb`. -/
  dom_iff : ∀ t : T, ∀ x : Y, x ∈ θ.dom t ↔ t • emb x ∈ Set.range emb
  /-- Intertwining equation `emb (t · x) = t • emb x` on `θ.dom t`. -/
  smul_emb : ∀ t : T, ∀ (x : Y) (hx : x ∈ θ.dom t), emb (θ.fn t x hx) = t • emb x

attribute [instance] SemilatticeGlobalization.semilatticeInf SemilatticeGlobalization.orderTop
  SemilatticeGlobalization.mulAction SemilatticeGlobalization.covariantClass

section SemilatticeBundledLemmas

variable {T : Type u₁} {Y : Type u₂} [Monoid T] [SemilatticeInf Y] {θ : PartialMonoidAction T Y}

/-- A bundled `SemilatticeGlobalization` satisfies `IsSemilatticeGlobalization`. -/
theorem SemilatticeGlobalization.isSemilatticeGlobalization (G : θ.SemilatticeGlobalization) :
    θ.IsSemilatticeGlobalization G.emb :=
  ⟨G.covariantClass, G.emb_injective, ⟨G.emb_injective, G.dom_iff, G.smul_emb⟩⟩

/-- Forget the semilattice structure of a `SemilatticeGlobalization`. -/
@[expose] def SemilatticeGlobalization.toGlobalization (G : θ.SemilatticeGlobalization) :
    θ.Globalization where
  carrier := G.carrier; mulAction := G.mulAction; inj := G.emb
  inj_injective := G.emb_injective; dom_iff := G.dom_iff; smul_inj := G.smul_emb

/-- Order embedding associated to `G.emb` in a `SemilatticeGlobalization`. -/
@[expose] def SemilatticeGlobalization.orderEmbedding (G : θ.SemilatticeGlobalization) :
    Y ↪o G.carrier :=
  orderEmbeddingOfInjective G.emb G.emb_injective

/-- Evaluation of `G.orderEmbedding` agrees with `G.emb`. -/
@[simp, grind =]
theorem SemilatticeGlobalization.orderEmbedding_apply (G : θ.SemilatticeGlobalization) (y : Y) :
    G.orderEmbedding y = G.emb y := rfl

/-- `G.emb` reflects and preserves `≤`. -/
@[simp, grind =]
theorem SemilatticeGlobalization.emb_le_emb_iff (G : θ.SemilatticeGlobalization) {x y : Y} :
    G.emb x ≤ G.emb y ↔ x ≤ y := G.orderEmbedding.le_iff_le

/-- `G.emb` reflects and preserves `<`. -/
@[simp, grind =]
theorem SemilatticeGlobalization.emb_lt_emb_iff (G : θ.SemilatticeGlobalization) {x y : Y} :
    G.emb x < G.emb y ↔ x < y := G.orderEmbedding.lt_iff_lt

/-- `G.emb` is injective (`G.emb x = G.emb y ↔ x = y`). -/
@[simp, grind =]
theorem SemilatticeGlobalization.emb_inj (G : θ.SemilatticeGlobalization) {x y : Y} :
    G.emb x = G.emb y ↔ x = y := G.emb_injective.eq_iff

/-- In a `SemilatticeGlobalization`, `t • G.emb x = G.emb y` iff `y ∈ θ.act t x`. -/
@[simp, grind =]
theorem SemilatticeGlobalization.smul_emb_eq_emb_iff (G : θ.SemilatticeGlobalization)
    {t : T} {x y : Y} : t • G.emb x = G.emb y ↔ y ∈ θ.act t x :=
  G.isSemilatticeGlobalization.toIsGlobalization.smul_eq_iff

end SemilatticeBundledLemmas
end BundledGlobalizations

/-! ### Megrelishvili--Schröder / Hollings Set Globalization -/

section SetGlobalization

variable {T : Type u₁} {X : Type u₂} [Monoid T] (θ : PartialMonoidAction T X)

/-- Generating relation for the set globalization congruence on `T × X`, relating `(m * n, x)` to
`(m, n · x)` whenever `x ∈ θ.dom n`. -/
inductive SetStep : T × X → T × X → Prop
  | mk (m n : T) (x : X) (hn : x ∈ θ.dom n) : SetStep (m * n, x) (m, θ.fn n x hn)

/-- Equivalence relation on `T × X` generated by `SetStep θ`. -/
@[expose] def setGlobalSetoid : Setoid (T × X) := Relation.EqvGen.setoid (SetStep θ)

/-- Explicit equivalence relation underlying `θ.setGlobalSetoid`. -/
theorem setGlobalSetoid_r_iff {p q : T × X} :
    θ.setGlobalSetoid.r p q ↔ Relation.EqvGen (SetStep θ) p q := Iff.rfl

/-- The enveloping set `(T × X) / ≡` associated with `θ : PartialMonoidAction T X`. -/
@[expose] def SetGlobal : Type (max u₁ u₂) := Quotient θ.setGlobalSetoid

/-- Equivalence class `[t, x]` of `(t, x) : T × X` in `θ.SetGlobal`. -/
@[expose] def setGlobalMk (t : T) (x : X) : θ.SetGlobal := Quotient.mk θ.setGlobalSetoid (t, x)

/-- Definitional unfolding of `θ.setGlobalMk t x`. -/
theorem setGlobalMk_def (t : T) (x : X) :
    θ.setGlobalMk t x = Quotient.mk θ.setGlobalSetoid (t, x) := rfl

/-- Canonical map `x ↦ [1, x]` from `X` into `θ.SetGlobal`. -/
@[expose] def setGlobalInl (x : X) : θ.SetGlobal := θ.setGlobalMk 1 x

/-- Definitional unfolding of `θ.setGlobalInl x` as `θ.setGlobalMk 1 x`. -/
theorem setGlobalInl_def (x : X) : θ.setGlobalInl x = θ.setGlobalMk 1 x := rfl

/-- Induction principle on `θ.SetGlobal` using `setGlobalMk`. -/
@[elab_as_elim]
protected theorem SetGlobal.ind {motive : θ.SetGlobal → Prop}
    (h : ∀ (t : T) (x : X), motive (θ.setGlobalMk t x)) (α : θ.SetGlobal) : motive α :=
  Quotient.inductionOn' α fun p ↦ h p.1 p.2

/-- Left multiplication by `m : T` preserves the generating relation `SetStep θ`. -/
protected theorem setStep_mul_left (m : T) {p q : T × X} (hpq : SetStep θ p q) :
    SetStep θ (m * p.1, p.2) (m * q.1, q.2) := by
  cases hpq with | mk a b x hb => dsimp only; rw [← mul_assoc]; exact SetStep.mk (m * a) b x hb

/-- Left multiplication by `m : T` preserves equivalence under `SetStep θ`. -/
protected theorem eqvGen_setStep_mul_left (m : T) {p q : T × X}
    (hpq : Relation.EqvGen (SetStep θ) p q) :
    Relation.EqvGen (SetStep θ) (m * p.1, p.2) (m * q.1, q.2) := by
  induction hpq with
  | rel _ _ h => exact Relation.EqvGen.rel _ _ (θ.setStep_mul_left m h)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Global left action of `T` on `θ.SetGlobal` via `m • [t, x] = [m * t, x]`. -/
instance instMulActionSetGlobal : MulAction T θ.SetGlobal where
  smul m := Quotient.map' (fun p ↦ (m * p.1, p.2)) fun _ _ h ↦ θ.eqvGen_setStep_mul_left m h
  one_smul α := Quotient.inductionOn' α fun ⟨t, _⟩ ↦
    congrArg (Quotient.mk θ.setGlobalSetoid) (Prod.ext (one_mul t) rfl)
  mul_smul m n α := Quotient.inductionOn' α fun ⟨t, _⟩ ↦
    congrArg (Quotient.mk θ.setGlobalSetoid) (Prod.ext (mul_assoc m n t) rfl)

/-- Action of `m : T` on `θ.setGlobalMk t x` equals `θ.setGlobalMk (m * t) x`. -/
@[simp, grind =]
theorem smul_setGlobalMk (m t : T) (x : X) : m • θ.setGlobalMk t x = θ.setGlobalMk (m * t) x := rfl

/-- Action of `m : T` on `θ.setGlobalInl x` equals `θ.setGlobalMk m x`. -/
@[simp, grind =]
theorem smul_setGlobalInl (m : T) (x : X) : m • θ.setGlobalInl x = θ.setGlobalMk m x := by
  rw [setGlobalInl_def, smul_setGlobalMk, mul_one]

/-- When `x ∈ θ.dom t`, `[t, x] = [1, t · x]` in `θ.SetGlobal`. -/
theorem setGlobalMk_eq_setGlobalInl_of_dom {t : T} {x : X} (ht : x ∈ θ.dom t) :
    θ.setGlobalMk t x = θ.setGlobalInl (θ.fn t x ht) := by
  have hstep : SetStep θ (1 * t, x) (1, θ.fn t x ht) := SetStep.mk 1 t x ht
  rw [one_mul] at hstep; exact Quotient.sound' (Relation.EqvGen.rel _ _ hstep)

/-- If `θ` is strong, equivalent pairs `(m, e) ≡ (n, f)` satisfy `θ.act m e = θ.act n f`. -/
theorem act_eq_of_setGlobalSetoid {θ : PartialMonoidAction T X} (hstrong : θ.IsStrong)
    {p q : T × X} (hpq : θ.setGlobalSetoid.r p q) : θ.act p.1 p.2 = θ.act q.1 q.2 := by
  change Relation.EqvGen (SetStep θ) p q at hpq
  induction hpq with
  | rel _ _ h => cases h with | mk a b x hb => exact hstrong.act_mul_eq a b x hb
  | refl _ => rfl | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Equality of `[m, e]` and `[n, f]` in `θ.SetGlobal` implies `θ.act m e = θ.act n f` when
`θ` is strong. -/
theorem act_eq_of_setGlobalMk_eq {θ : PartialMonoidAction T X} (hstrong : θ.IsStrong)
    {m n : T} {e f : X} (heq : θ.setGlobalMk m e = θ.setGlobalMk n f) :
    θ.act m e = θ.act n f := act_eq_of_setGlobalSetoid hstrong (Quotient.exact heq)

/-- If `θ` is strong, `[t, x] = [1, y]` in `θ.SetGlobal` iff `y ∈ θ.act t x`. -/
theorem setGlobalMk_eq_setGlobalInl_iff {θ : PartialMonoidAction T X} (hstrong : θ.IsStrong)
    {t : T} {x y : X} : θ.setGlobalMk t x = θ.setGlobalInl y ↔ y ∈ θ.act t x := by
  constructor
  · intro heq; have hact := act_eq_of_setGlobalMk_eq hstrong heq
    rw [θ.act_one_apply] at hact; exact Part.eq_some_iff.mp hact
  · rintro ⟨ht, rfl⟩; exact θ.setGlobalMk_eq_setGlobalInl_of_dom ht

/-- If `θ` is strong, `θ.setGlobalInl : X → θ.SetGlobal` is injective. -/
theorem setGlobalInl_injective {θ : PartialMonoidAction T X} (hstrong : θ.IsStrong) :
    Function.Injective θ.setGlobalInl := fun _ _ heq ↦
  (θ.mem_act_one_iff.mp ((setGlobalMk_eq_setGlobalInl_iff hstrong).mp heq)).symm

/-- If `θ` is strong, `(θ.SetGlobal, θ.setGlobalInl)` is a globalization of `θ`. -/
theorem isGlobalization_setGlobalInl {θ : PartialMonoidAction T X} (hstrong : θ.IsStrong) :
    θ.IsGlobalization θ.setGlobalInl where
  injective := setGlobalInl_injective hstrong
  dom_iff t x := by
    refine ⟨fun ht ↦ ⟨θ.fn t x ht, ((θ.smul_setGlobalInl t x).trans
      (θ.setGlobalMk_eq_setGlobalInl_of_dom ht)).symm⟩, ?_⟩
    rintro ⟨y, hy⟩
    rw [smul_setGlobalInl, eq_comm, setGlobalMk_eq_setGlobalInl_iff hstrong] at hy; exact hy.1
  smul_eq t x ht := ((θ.setGlobalMk_eq_setGlobalInl_of_dom ht).symm.trans
    (θ.smul_setGlobalInl t x).symm)

/-- Construct the bundled set globalization from `hstrong : θ.IsStrong`. -/
@[expose] def setGlobalization {θ : PartialMonoidAction T X} (hstrong : θ.IsStrong) :
    θ.Globalization where
  carrier := θ.SetGlobal; mulAction := θ.instMulActionSetGlobal; inj := θ.setGlobalInl
  inj_injective := setGlobalInl_injective hstrong
  dom_iff := (isGlobalization_setGlobalInl hstrong).dom_iff
  smul_inj := (isGlobalization_setGlobalInl hstrong).smul_eq

/-- Megrelishvili--Schröder / Hollings globalization theorem: `θ` admits a globalization iff
`θ` is strong. -/
theorem exists_globalization_iff_isStrong : Nonempty θ.Globalization ↔ θ.IsStrong :=
  ⟨fun ⟨G⟩ ↦ G.isGlobalization.isStrong, fun h ↦ ⟨setGlobalization h⟩⟩

/-- Unbundled form of the Megrelishvili--Schröder / Hollings globalization theorem. -/
theorem exists_isGlobalization_iff_isStrong :
    (∃ (X' : Type (max u₁ u₂)) (_ : MulAction T X') (ι : X → X'), θ.IsGlobalization ι) ↔
      θ.IsStrong :=
  ⟨fun ⟨_, _, _, hι⟩ ↦ hι.isStrong,
    fun h ↦ ⟨θ.SetGlobal, θ.instMulActionSetGlobal, θ.setGlobalInl, isGlobalization_setGlobalInl h⟩⟩

end SetGlobalization

/-! ### Order-Preserving Poset Globalization -/

section PosetGlobalization

variable {T : Type u₁} {P : Type u₂} [Monoid T]

section PreorderBase

variable [Preorder P] (θ : PartialMonoidAction T P)

/-- One-step preorder generator on `θ.SetGlobal`, relating `[t, e]` to `[t, f]` whenever
`e ≤ f` in `P`. -/
inductive SetStepLe : θ.SetGlobal → θ.SetGlobal → Prop
  | mk (t : T) {e f : P} (hef : e ≤ f) : SetStepLe (θ.setGlobalMk t e) (θ.setGlobalMk t f)

/-- Preorder on `θ.SetGlobal` generated as the reflexive-transitive closure of `SetStepLe θ`. -/
@[expose] def setLe : θ.SetGlobal → θ.SetGlobal → Prop := Relation.ReflTransGen (SetStepLe θ)

/-- `Preorder` instance on `θ.SetGlobal` induced by `setLe θ`. -/
instance instPreorderSetGlobal : Preorder θ.SetGlobal where
  le := setLe θ; le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

/-- Definitional characterization of `≤` on `θ.SetGlobal` via `Relation.ReflTransGen`. -/
theorem setGlobal_le_def {α β : θ.SetGlobal} :
    α ≤ β ↔ Relation.ReflTransGen (SetStepLe θ) α β := Iff.rfl

/-- Left multiplication by `m : T` preserves `SetStepLe θ`. -/
theorem setStepLe_smul (m : T) {α β : θ.SetGlobal} (h : SetStepLe θ α β) :
    SetStepLe θ (m • α) (m • β) := by
  cases h with
  | mk t hef => simpa only [smul_setGlobalMk] using SetStepLe.mk (m * t) hef

/-- Left multiplication by `m : T` preserves `≤` on `θ.SetGlobal`. -/
theorem smul_mono_setGlobal (m : T) : Monotone (fun α : θ.SetGlobal ↦ m • α) :=
  fun _ _ h ↦ Relation.ReflTransGen.lift (fun α ↦ m • α)
    (fun _ _ hstep ↦ θ.setStepLe_smul m hstep) _ _ h

/-- `CovariantClass` instance showing `T` acts monotonically on `θ.SetGlobal`. -/
instance instCovariantClassSetGlobal :
    CovariantClass T θ.SetGlobal HSMul.hSMul LE.le where
  elim m _ _ h := θ.smul_mono_setGlobal m h

/-- The enveloping poset obtained by antisymmetrizing `θ.SetGlobal`. -/
@[expose] def PosetGlobal : Type (max u₁ u₂) := Antisymmetrization θ.SetGlobal (· ≤ ·)

/-- Quotient projection `θ.SetGlobal → θ.PosetGlobal`. -/
@[expose] def toPosetGlobal : θ.SetGlobal → θ.PosetGlobal := toAntisymmetrization (· ≤ ·)

/-- Equivalence class `(t, e)` in `θ.PosetGlobal`. -/
@[expose] def posetGlobalMk (t : T) (e : P) : θ.PosetGlobal :=
  θ.toPosetGlobal (θ.setGlobalMk t e)

/-- Definitional unfolding of `θ.posetGlobalMk t e`. -/
theorem posetGlobalMk_def (t : T) (e : P) :
    θ.posetGlobalMk t e = θ.toPosetGlobal (θ.setGlobalMk t e) := rfl

/-- Canonical map `e ↦ (1, e)` from `P` into `θ.PosetGlobal`. -/
@[expose] def posetGlobalInl (e : P) : θ.PosetGlobal := θ.posetGlobalMk 1 e

/-- Definitional unfolding of `θ.posetGlobalInl e` as `θ.posetGlobalMk 1 e`. -/
theorem posetGlobalInl_def (e : P) : θ.posetGlobalInl e = θ.posetGlobalMk 1 e := rfl

/-- Partial order on `θ.PosetGlobal` inherited from `Antisymmetrization`. -/
instance instPartialOrderPosetGlobal : PartialOrder θ.PosetGlobal :=
  inferInstanceAs (PartialOrder (Antisymmetrization θ.SetGlobal (· ≤ ·)))

/-- Induction principle on `θ.PosetGlobal` via `posetGlobalMk`. -/
@[elab_as_elim]
protected theorem PosetGlobal.ind {motive : θ.PosetGlobal → Prop}
    (h : ∀ (t : T) (e : P), motive (θ.posetGlobalMk t e)) (q : θ.PosetGlobal) : motive q :=
  Antisymmetrization.induction_on (r := (· ≤ ·)) q fun α ↦ SetGlobal.ind θ h α

/-- `θ.toPosetGlobal` preserves and reflects `≤`. -/
@[simp, grind =]
theorem toPosetGlobal_le_iff {α β : θ.SetGlobal} :
    θ.toPosetGlobal α ≤ θ.toPosetGlobal β ↔ α ≤ β :=
  toAntisymmetrization_le_toAntisymmetrization_iff

/-- Equality in `θ.PosetGlobal` is mutual `≤` in `θ.SetGlobal`. -/
theorem toPosetGlobal_eq_iff {α β : θ.SetGlobal} :
    θ.toPosetGlobal α = θ.toPosetGlobal β ↔ α ≤ β ∧ β ≤ α :=
  toAntisymmetrization_eq (· ≤ ·) α β

/-- Left multiplication by `m : T` induces an order-preserving global action on `θ.PosetGlobal`. -/
instance instMulActionPosetGlobal : MulAction T θ.PosetGlobal where
  smul m := OrderHom.antisymmetrization ⟨(m • ·), θ.smul_mono_setGlobal m⟩
  one_smul q := Antisymmetrization.induction_on (r := (· ≤ ·)) q fun α ↦ by
    change θ.toPosetGlobal ((1 : T) • α) = θ.toPosetGlobal α; rw [one_smul]
  mul_smul m n q := Antisymmetrization.induction_on (r := (· ≤ ·)) q fun α ↦ by
    change θ.toPosetGlobal ((m * n) • α) = θ.toPosetGlobal (m • (n • α)); rw [mul_smul]

/-- Evaluation of `m • θ.toPosetGlobal α` as `θ.toPosetGlobal (m • α)`. -/
@[simp, grind =]
theorem smul_toPosetGlobal (m : T) (α : θ.SetGlobal) :
    m • θ.toPosetGlobal α = θ.toPosetGlobal (m • α) := rfl

/-- Evaluation of `m • θ.posetGlobalMk t e` as `θ.posetGlobalMk (m * t) e`. -/
@[simp, grind =]
theorem smul_posetGlobalMk (m t : T) (e : P) :
    m • θ.posetGlobalMk t e = θ.posetGlobalMk (m * t) e := rfl

/-- Evaluation of `m • θ.posetGlobalInl e` as `θ.posetGlobalMk m e`. -/
@[simp, grind =]
theorem smul_posetGlobalInl (m : T) (e : P) :
    m • θ.posetGlobalInl e = θ.posetGlobalMk m e := by
  rw [posetGlobalInl_def, smul_posetGlobalMk, mul_one]

/-- The global `T`-action on `θ.PosetGlobal` is order-preserving. -/
instance instCovariantClassPosetGlobal :
    CovariantClass T θ.PosetGlobal HSMul.hSMul LE.le where
  elim m a b hab := by
    revert hab
    refine PosetGlobal.ind θ (fun t e ↦ PosetGlobal.ind θ (fun s f hab' ↦ ?_) b) a
    rw [smul_posetGlobalMk, smul_posetGlobalMk, posetGlobalMk_def, posetGlobalMk_def,
      toPosetGlobal_le_iff]
    exact θ.smul_mono_setGlobal m (θ.toPosetGlobal_le_iff.mp hab')

/-- When `e ∈ θ.dom t`, `(t, e) = (1, t · e)` in `θ.PosetGlobal`. -/
theorem posetGlobalMk_eq_posetGlobalInl_of_dom {t : T} {e : P} (ht : e ∈ θ.dom t) :
    θ.posetGlobalMk t e = θ.posetGlobalInl (θ.fn t e ht) := by
  rw [posetGlobalMk_def, posetGlobalInl_def, θ.setGlobalMk_eq_setGlobalInl_of_dom ht]; rfl

end PreorderBase

section StrongOrderPreserving

variable [Preorder P] {θ : PartialMonoidAction T P}

private theorem eq_setGlobalInl_of_le_setGlobalInl (hstrong : θ.IsStrong)
    (hord : θ.IsOrderPreserving) {α β : θ.SetGlobal} (hle : α ≤ β) {e : P}
    (hβ : β = θ.setGlobalInl e) : ∃ f : P, f ≤ e ∧ α = θ.setGlobalInl f := by
  change Relation.ReflTransGen (SetStepLe θ) α β at hle
  induction hle generalizing e with
  | refl => exact ⟨e, le_rfl, hβ⟩
  | @tail b c _ hbc ih =>
    cases hbc with
    | mk t hef =>
      rename_i e' f'
      obtain ⟨hf', rfl⟩ := (setGlobalMk_eq_setGlobalInl_iff hstrong).mp hβ
      obtain ⟨he', hle'⟩ := hord hef hf'
      obtain ⟨f, hfle, hα⟩ := ih (θ.setGlobalMk_eq_setGlobalInl_of_dom he')
      exact ⟨f, hfle.trans hle', hα⟩

/-- In `θ.SetGlobal`, `α ≤ [1, e]` iff `α = [1, f]` for some `f ≤ e`. -/
theorem setGlobal_le_setGlobalInl_iff_exists (hstrong : θ.IsStrong)
    (hord : θ.IsOrderPreserving) {α : θ.SetGlobal} {e : P} :
    α ≤ θ.setGlobalInl e ↔ ∃ f : P, f ≤ e ∧ α = θ.setGlobalInl f :=
  ⟨fun h ↦ eq_setGlobalInl_of_le_setGlobalInl hstrong hord h rfl,
    fun ⟨_, hfe, hα⟩ ↦ hα ▸ Relation.ReflTransGen.single (SetStepLe.mk 1 hfe)⟩

/-- In `θ.SetGlobal`, `[s, g] ≤ [1, e]` iff `g ∈ θ.dom s` and `s · g ≤ e`. -/
theorem setGlobalMk_le_setGlobalInl_iff (hstrong : θ.IsStrong)
    (hord : θ.IsOrderPreserving) {s : T} {g e : P} :
    θ.setGlobalMk s g ≤ θ.setGlobalInl e ↔ ∃ hs : g ∈ θ.dom s, θ.fn s g hs ≤ e := by
  rw [setGlobal_le_setGlobalInl_iff_exists hstrong hord]
  constructor
  · rintro ⟨f, hfe, heq⟩
    obtain ⟨hs, rfl⟩ := (setGlobalMk_eq_setGlobalInl_iff hstrong).mp heq
    exact ⟨hs, hfe⟩
  · rintro ⟨hs, hle⟩
    exact ⟨θ.fn s g hs, hle, θ.setGlobalMk_eq_setGlobalInl_of_dom hs⟩

/-- In `θ.SetGlobal`, `[1, f] ≤ [1, e]` iff `f ≤ e`. -/
theorem setGlobalInl_le_setGlobalInl_iff (hstrong : θ.IsStrong)
    (hord : θ.IsOrderPreserving) {f e : P} :
    θ.setGlobalInl f ≤ θ.setGlobalInl e ↔ f ≤ e := by
  rw [setGlobalInl_def, setGlobalMk_le_setGlobalInl_iff hstrong hord]
  exact ⟨fun ⟨_, hle⟩ ↦ by simpa using hle, fun h ↦ ⟨θ.one_mem_dom f, by simpa using h⟩⟩

/-- In `θ.PosetGlobal`, `(s, g) ≤ (1, e)` iff `g ∈ θ.dom s` and `s · g ≤ e`. -/
theorem posetGlobalMk_le_posetGlobalInl_iff (hstrong : θ.IsStrong)
    (hord : θ.IsOrderPreserving) {s : T} {g e : P} :
    θ.posetGlobalMk s g ≤ θ.posetGlobalInl e ↔ ∃ hs : g ∈ θ.dom s, θ.fn s g hs ≤ e :=
  (θ.toPosetGlobal_le_iff).trans (setGlobalMk_le_setGlobalInl_iff hstrong hord)

/-- In `θ.PosetGlobal`, `q ≤ (1, e)` iff `q = (1, f)` for some `f ≤ e`. -/
theorem posetGlobal_le_posetGlobalInl_iff_exists (hstrong : θ.IsStrong)
    (hord : θ.IsOrderPreserving) {q : θ.PosetGlobal} {e : P} :
    q ≤ θ.posetGlobalInl e ↔ ∃ f : P, f ≤ e ∧ q = θ.posetGlobalInl f := by
  refine PosetGlobal.ind θ (fun s g ↦ ?_) q
  rw [posetGlobalMk_le_posetGlobalInl_iff hstrong hord]
  constructor
  · rintro ⟨hs, hle⟩
    exact ⟨θ.fn s g hs, hle, θ.posetGlobalMk_eq_posetGlobalInl_of_dom hs⟩
  · rintro ⟨f, hfe, heq⟩
    have hle : θ.posetGlobalMk s g ≤ θ.posetGlobalInl e := by
      rw [heq, posetGlobalInl_def, posetGlobalInl_def, posetGlobalMk_def, posetGlobalMk_def,
        toPosetGlobal_le_iff]
      exact Relation.ReflTransGen.single (SetStepLe.mk 1 hfe)
    exact (posetGlobalMk_le_posetGlobalInl_iff hstrong hord).mp hle

/-- In `θ.PosetGlobal`, `(1, f) ≤ (1, e)` iff `f ≤ e`. -/
@[simp, grind =]
theorem posetGlobalInl_le_posetGlobalInl_iff (hstrong : θ.IsStrong)
    (hord : θ.IsOrderPreserving) {f e : P} :
    θ.posetGlobalInl f ≤ θ.posetGlobalInl e ↔ f ≤ e :=
  (θ.toPosetGlobal_le_iff).trans (setGlobalInl_le_setGlobalInl_iff hstrong hord)

end StrongOrderPreserving

section PartialOrderTarget

variable [PartialOrder P] {θ : PartialMonoidAction T P}

/-- In `θ.PosetGlobal` (over a poset `P`), `(t, e) = (1, f)` iff `f ∈ θ.act t e`. -/
theorem posetGlobalMk_eq_posetGlobalInl_iff (hstrong : θ.IsStrong)
    (hord : θ.IsOrderPreserving) {t : T} {e f : P} :
    θ.posetGlobalMk t e = θ.posetGlobalInl f ↔ f ∈ θ.act t e := by
  constructor
  · intro heq
    obtain ⟨ht, hle⟩ := (posetGlobalMk_le_posetGlobalInl_iff hstrong hord).mp heq.le
    have hle₂ : θ.posetGlobalInl f ≤ θ.posetGlobalInl (θ.fn t e ht) := by
      rw [← heq, θ.posetGlobalMk_eq_posetGlobalInl_of_dom ht]
    exact ⟨ht, le_antisymm hle ((posetGlobalInl_le_posetGlobalInl_iff hstrong hord).mp hle₂)⟩
  · rintro ⟨ht, rfl⟩
    exact θ.posetGlobalMk_eq_posetGlobalInl_of_dom ht

/-- Over a poset `P`, `θ.posetGlobalInl : P → θ.PosetGlobal` is injective. -/
theorem posetGlobalInl_injective (hstrong : θ.IsStrong) (hord : θ.IsOrderPreserving) :
    Function.Injective θ.posetGlobalInl := fun _ _ heq ↦
  (θ.mem_act_one_iff.mp ((posetGlobalMk_eq_posetGlobalInl_iff hstrong hord).mp heq)).symm

/-- Canonical order-embedding `P ↪o θ.PosetGlobal` sending `e ↦ (1, e)`. -/
@[expose] def posetGlobalEmb (hstrong : θ.IsStrong) (hord : θ.IsOrderPreserving) :
    P ↪o θ.PosetGlobal where
  toFun := θ.posetGlobalInl
  inj' := posetGlobalInl_injective hstrong hord
  map_rel_iff' := posetGlobalInl_le_posetGlobalInl_iff hstrong hord

/-- Evaluation of `posetGlobalEmb` is `posetGlobalInl`. -/
@[simp, grind =]
theorem posetGlobalEmb_apply (hstrong : θ.IsStrong) (hord : θ.IsOrderPreserving) (e : P) :
    posetGlobalEmb hstrong hord e = θ.posetGlobalInl e := rfl

/-- The image of `posetGlobalEmb` is a lower set in `θ.PosetGlobal`. -/
theorem isLowerSet_range_posetGlobalEmb (hstrong : θ.IsStrong) (hord : θ.IsOrderPreserving) :
    IsLowerSet (Set.range (posetGlobalEmb hstrong hord)) := by
  rintro p _ hle ⟨e, rfl⟩
  obtain ⟨f, _, rfl⟩ := (posetGlobal_le_posetGlobalInl_iff_exists hstrong hord).mp hle
  exact ⟨f, rfl⟩

/-- `(θ.PosetGlobal, posetGlobalEmb)` is an order-preserving poset globalization of `θ`. -/
theorem isOrderGlobalization_posetGlobalEmb (hstrong : θ.IsStrong) (hord : θ.IsOrderPreserving) :
    θ.IsOrderGlobalization (posetGlobalEmb hstrong hord) where
  covariantClass := θ.instCovariantClassPosetGlobal
  isLowerSet_range := isLowerSet_range_posetGlobalEmb hstrong hord
  toIsGlobalization :=
    { injective := (posetGlobalEmb hstrong hord).injective
      dom_iff := fun t e ↦ by
        refine ⟨fun ht ↦ ⟨θ.fn t e ht,
          by simpa using (θ.posetGlobalMk_eq_posetGlobalInl_of_dom ht).symm⟩, ?_⟩
        rintro ⟨f, hf⟩
        simp only [posetGlobalEmb_apply, smul_posetGlobalInl] at hf
        exact ((posetGlobalMk_eq_posetGlobalInl_iff hstrong hord).mp hf.symm).1
      smul_eq := fun t e ht ↦ by
        simpa using (θ.posetGlobalMk_eq_posetGlobalInl_of_dom ht).symm }

/-- Construct the bundled order-preserving poset globalization of `θ`. -/
@[expose] def posetGlobalization (hstrong : θ.IsStrong) (hord : θ.IsOrderPreserving) :
    θ.PosetGlobalization where
  carrier := θ.PosetGlobal; partialOrder := θ.instPartialOrderPosetGlobal
  mulAction := θ.instMulActionPosetGlobal; covariantClass := θ.instCovariantClassPosetGlobal
  emb := posetGlobalEmb hstrong hord
  isLowerSet_range := isLowerSet_range_posetGlobalEmb hstrong hord
  dom_iff := (isOrderGlobalization_posetGlobalEmb hstrong hord).toIsGlobalization.dom_iff
  smul_emb := (isOrderGlobalization_posetGlobalEmb hstrong hord).toIsGlobalization.smul_eq

/-- Existence of an order-preserving poset globalization for any strong order-preserving partial
monoid action on a poset. -/
theorem exists_posetGlobalization (hstrong : θ.IsStrong) (hord : θ.IsOrderPreserving) :
    Nonempty θ.PosetGlobalization := ⟨posetGlobalization hstrong hord⟩

end PartialOrderTarget
end PosetGlobalization

/-! ### Order-Preserving Semilattice Globalization -/

section SemilatticeGlobalization

variable {T : Type u₁} {P Y : Type u₂} [Monoid T]

section LowerSetsOfPosetGlobal

variable [Preorder P] (θ : PartialMonoidAction T P)

/-- The meet-semilattice of lower sets (order ideals) of `θ.PosetGlobal` under intersection,
with top element `Set.univ`. -/
@[ext]
structure SemilatticeGlobal : Type (max u₁ u₂) where
  /-- The underlying `LowerSet` of `θ.PosetGlobal`. -/
  toLowerSet : LowerSet θ.PosetGlobal

instance instSetLikeSemilatticeGlobal : SetLike θ.SemilatticeGlobal θ.PosetGlobal where
  coe I := I.toLowerSet
  coe_injective I J h := by cases I; cases J; congr 1; exact SetLike.coe_injective h

/-- Membership in `I : θ.SemilatticeGlobal` is membership in `I.toLowerSet`. -/
@[simp, grind =]
theorem mem_semilatticeGlobal_iff {q : θ.PosetGlobal} {I : θ.SemilatticeGlobal} :
    q ∈ I ↔ q ∈ I.toLowerSet := Iff.rfl

/-- `LowerSet` membership is downward-closed on `θ.SemilatticeGlobal`. -/
theorem isLowerSet_semilatticeGlobal (I : θ.SemilatticeGlobal) :
    IsLowerSet (I : Set θ.PosetGlobal) := I.toLowerSet.lower

instance instPartialOrderSemilatticeGlobal : PartialOrder θ.SemilatticeGlobal :=
  PartialOrder.lift SemilatticeGlobal.toLowerSet fun I J h ↦ by cases I; cases J; congr 1

instance instMinSemilatticeGlobal : Min θ.SemilatticeGlobal :=
  ⟨fun I J ↦ ⟨I.toLowerSet ⊓ J.toLowerSet⟩⟩

instance instSemilatticeInfSemilatticeGlobal : SemilatticeInf θ.SemilatticeGlobal :=
  Function.Injective.semilatticeInf SemilatticeGlobal.toLowerSet
    (fun I J h ↦ by cases I; cases J; congr 1) Iff.rfl Iff.rfl (fun _ _ ↦ rfl)

instance instOrderTopSemilatticeGlobal : OrderTop θ.SemilatticeGlobal where
  top := ⟨⊤⟩
  le_top I := le_top (α := LowerSet θ.PosetGlobal) (a := I.toLowerSet)

/-- Order-level characterization `I ≤ J ↔ I.toLowerSet ≤ J.toLowerSet`. -/
@[simp, grind =]
theorem semilatticeGlobal_le_iff {I J : θ.SemilatticeGlobal} :
    I ≤ J ↔ I.toLowerSet ≤ J.toLowerSet := Iff.rfl

/-- Underlying `LowerSet` of `I ⊓ J` is `I.toLowerSet ⊓ J.toLowerSet`. -/
@[simp, grind =]
theorem toLowerSet_inf (I J : θ.SemilatticeGlobal) :
    (I ⊓ J).toLowerSet = I.toLowerSet ⊓ J.toLowerSet := rfl

/-- Membership in `I ⊓ J` is conjunction of membership in `I` and `J`. -/
@[grind =]
theorem mem_semilatticeGlobal_inf_iff {q : θ.PosetGlobal} {I J : θ.SemilatticeGlobal} :
    q ∈ I ⊓ J ↔ q ∈ I ∧ q ∈ J := Iff.rfl

/-- Underlying `LowerSet` of `⊤` is `⊤`. -/
@[simp, grind =]
theorem toLowerSet_top : (⊤ : θ.SemilatticeGlobal).toLowerSet = ⊤ := rfl

/-- Every element of `θ.PosetGlobal` belongs to `⊤ : θ.SemilatticeGlobal`. -/
theorem mem_semilatticeGlobal_top (q : θ.PosetGlobal) : q ∈ (⊤ : θ.SemilatticeGlobal) := trivial

/-- Principal lower set `q^ω = {p | p ≤ q}` in `θ.SemilatticeGlobal`. -/
@[expose] def semilatticeGlobalPrincipal (q : θ.PosetGlobal) : θ.SemilatticeGlobal :=
  ⟨LowerSet.Iic q⟩

/-- Membership in `θ.semilatticeGlobalPrincipal q` holds iff `p ≤ q`. -/
@[grind =]
theorem mem_semilatticeGlobalPrincipal_iff {p q : θ.PosetGlobal} :
    p ∈ θ.semilatticeGlobalPrincipal q ↔ p ≤ q := Iff.rfl

/-- `semilatticeGlobalPrincipal q ≤ I` holds iff `q ∈ I`. -/
@[grind =]
theorem semilatticeGlobalPrincipal_le_iff {q : θ.PosetGlobal} {I : θ.SemilatticeGlobal} :
    θ.semilatticeGlobalPrincipal q ≤ I ↔ q ∈ I := LowerSet.Iic_le

/-- `semilatticeGlobalPrincipal p ≤ semilatticeGlobalPrincipal q` iff `p ≤ q`. -/
@[grind =]
theorem semilatticeGlobalPrincipal_le_principal_iff {p q : θ.PosetGlobal} :
    θ.semilatticeGlobalPrincipal p ≤ θ.semilatticeGlobalPrincipal q ↔ p ≤ q :=
  θ.semilatticeGlobalPrincipal_le_iff

/-- `semilatticeGlobalPrincipal p = semilatticeGlobalPrincipal q` iff `p = q`. -/
@[simp, grind =]
theorem semilatticeGlobalPrincipal_inj {p q : θ.PosetGlobal} :
    θ.semilatticeGlobalPrincipal p = θ.semilatticeGlobalPrincipal q ↔ p = q :=
  ⟨fun h ↦ le_antisymm (θ.semilatticeGlobalPrincipal_le_iff.mp h.le)
    (θ.semilatticeGlobalPrincipal_le_iff.mp h.ge), fun h ↦ h ▸ rfl⟩

/-- Left action of `T` on `θ.SemilatticeGlobal`: `m • I = {p | ∃ q ∈ I, p ≤ m • q}`. -/
instance instMulActionSemilatticeGlobal : MulAction T θ.SemilatticeGlobal where
  smul m I := ⟨lowerClosure ((m • ·) '' (I : Set θ.PosetGlobal))⟩
  one_smul I := by
    apply SetLike.ext; intro p
    change p ∈ lowerClosure (((1 : T) • ·) '' (I : Set θ.PosetGlobal)) ↔ p ∈ I
    rw [mem_lowerClosure]
    refine ⟨?_, fun hp ↦ ⟨p, ⟨p, hp, one_smul T p⟩, le_rfl⟩⟩
    rintro ⟨_, ⟨q, hq, rfl⟩, hp⟩
    dsimp only at hp; rw [one_smul] at hp
    exact I.toLowerSet.lower hp hq
  mul_smul m n I := by
    apply SetLike.ext; intro p
    change p ∈ lowerClosure (((m * n) • ·) '' (I : Set θ.PosetGlobal)) ↔
      p ∈ lowerClosure ((m • ·) ''
        ((lowerClosure ((n • ·) '' (I : Set θ.PosetGlobal)) : LowerSet _) : Set _))
    rw [mem_lowerClosure, mem_lowerClosure]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, hp⟩
      refine ⟨m • (n • q), ⟨n • q, ?_, rfl⟩, by rwa [← mul_smul]⟩
      exact mem_lowerClosure.mpr ⟨n • q, ⟨q, hq, rfl⟩, le_rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, hp⟩
      obtain ⟨_, ⟨q, hq, rfl⟩, huq⟩ := mem_lowerClosure.mp hu
      exact ⟨(m * n) • q, ⟨q, hq, rfl⟩,
        (hp.trans (smul_le_smul_left m huq)).trans_eq (mul_smul m n q).symm⟩

/-- Membership in `m • I` holds iff `p ≤ m • q` for some `q ∈ I`. -/
@[grind =]
theorem mem_smul_semilatticeGlobal_iff {m : T} {I : θ.SemilatticeGlobal} {p : θ.PosetGlobal} :
    p ∈ m • I ↔ ∃ q ∈ I, p ≤ m • q := by
  change p ∈ lowerClosure ((m • ·) '' (I : Set θ.PosetGlobal)) ↔ _
  simp only [mem_lowerClosure, Set.mem_image, SetLike.mem_coe]
  exact ⟨fun ⟨_, ⟨q, hq, rfl⟩, hp⟩ ↦ ⟨q, hq, hp⟩, fun ⟨q, hq, hp⟩ ↦ ⟨m • q, ⟨q, hq, rfl⟩, hp⟩⟩

/-- Order-preservation of the global `T`-action on `θ.SemilatticeGlobal`. -/
instance instCovariantClassSemilatticeGlobal :
    CovariantClass T θ.SemilatticeGlobal HSMul.hSMul LE.le where
  elim _ _ _ hIJ _ hp := by
    rcases (mem_smul_semilatticeGlobal_iff θ).mp hp with ⟨q, hq, hpq⟩
    exact (mem_smul_semilatticeGlobal_iff θ).mpr ⟨q, hIJ hq, hpq⟩

/-- Acting on a principal lower set satisfies `m • q^ω = (m • q)^ω`. -/
@[simp, grind =]
theorem smul_semilatticeGlobalPrincipal (m : T) (q : θ.PosetGlobal) :
    m • θ.semilatticeGlobalPrincipal q = θ.semilatticeGlobalPrincipal (m • q) := by
  apply SetLike.ext; intro p
  simp only [θ.mem_smul_semilatticeGlobal_iff, θ.mem_semilatticeGlobalPrincipal_iff]
  exact ⟨fun ⟨_, hu, hpu⟩ ↦ hpu.trans (smul_le_smul_left m hu), fun hp ↦ ⟨q, le_rfl, hp⟩⟩

end LowerSetsOfPosetGlobal

section SemilatticeTarget

variable [SemilatticeInf Y] {θ : PartialMonoidAction T Y}

/-- Canonical meet-preserving map `e ↦ (1, e)^ω` from `Y` into `θ.SemilatticeGlobal`. -/
@[expose] def semilatticeGlobalEmb (hstrong : θ.IsStrong) (hord : θ.IsOrderPreserving) :
    InfHom Y θ.SemilatticeGlobal where
  toFun e := θ.semilatticeGlobalPrincipal (θ.posetGlobalInl e)
  map_inf' e f := by
    apply le_antisymm
    · exact le_inf ((semilatticeGlobalPrincipal_le_principal_iff θ).mpr
        ((posetGlobalInl_le_posetGlobalInl_iff hstrong hord).mpr inf_le_left))
        ((semilatticeGlobalPrincipal_le_principal_iff θ).mpr
        ((posetGlobalInl_le_posetGlobalInl_iff hstrong hord).mpr inf_le_right))
    · intro p ⟨hpe, hpf⟩
      refine PosetGlobal.ind θ (fun s g hpe hpf ↦ ?_) p hpe hpf
      change θ.posetGlobalMk s g ≤ θ.posetGlobalInl e at hpe
      change θ.posetGlobalMk s g ≤ θ.posetGlobalInl f at hpf
      change θ.posetGlobalMk s g ≤ θ.posetGlobalInl (e ⊓ f)
      obtain ⟨hs, hge⟩ := (posetGlobalMk_le_posetGlobalInl_iff hstrong hord).mp hpe
      obtain ⟨_, hgf⟩ := (posetGlobalMk_le_posetGlobalInl_iff hstrong hord).mp hpf
      exact (posetGlobalMk_le_posetGlobalInl_iff hstrong hord).mpr ⟨hs, le_inf hge hgf⟩

/-- Evaluation of `semilatticeGlobalEmb` at `e : Y` is `(1, e)^ω`. -/
@[simp, grind =]
theorem semilatticeGlobalEmb_apply (hstrong : θ.IsStrong) (hord : θ.IsOrderPreserving) (e : Y) :
    semilatticeGlobalEmb hstrong hord e = θ.semilatticeGlobalPrincipal (θ.posetGlobalInl e) := rfl

/-- `semilatticeGlobalEmb` is injective. -/
theorem semilatticeGlobalEmb_injective (hstrong : θ.IsStrong) (hord : θ.IsOrderPreserving) :
    Function.Injective (semilatticeGlobalEmb hstrong hord) := fun _ _ heq ↦ by
  simp only [semilatticeGlobalEmb_apply, semilatticeGlobalPrincipal_inj] at heq
  exact posetGlobalInl_injective hstrong hord heq

/-- `(θ.SemilatticeGlobal, semilatticeGlobalEmb)` is an order-preserving semilattice globalization
of `θ`. -/
theorem isSemilatticeGlobalization_semilatticeGlobalEmb (hstrong : θ.IsStrong)
    (hord : θ.IsOrderPreserving) :
    θ.IsSemilatticeGlobalization (semilatticeGlobalEmb hstrong hord) where
  covariantClass := θ.instCovariantClassSemilatticeGlobal
  injective := semilatticeGlobalEmb_injective hstrong hord
  toIsGlobalization :=
    { injective := semilatticeGlobalEmb_injective hstrong hord
      dom_iff := fun t x ↦ by
        refine ⟨fun ht ↦ ⟨θ.fn t x ht, ?_⟩, ?_⟩
        · simp only [semilatticeGlobalEmb_apply, smul_semilatticeGlobalPrincipal,
            smul_posetGlobalInl, θ.posetGlobalMk_eq_posetGlobalInl_of_dom ht]
        · rintro ⟨y, hy⟩
          simp only [semilatticeGlobalEmb_apply, smul_semilatticeGlobalPrincipal,
            smul_posetGlobalInl, semilatticeGlobalPrincipal_inj] at hy
          exact ((posetGlobalMk_eq_posetGlobalInl_iff hstrong hord).mp hy.symm).1
      smul_eq := fun t x ht ↦ by
        simp only [semilatticeGlobalEmb_apply, smul_semilatticeGlobalPrincipal,
          smul_posetGlobalInl, θ.posetGlobalMk_eq_posetGlobalInl_of_dom ht] }

/-- Construct the bundled order-preserving semilattice globalization of `θ`. -/
@[expose] def semilatticeGlobalization (hstrong : θ.IsStrong) (hord : θ.IsOrderPreserving) :
    θ.SemilatticeGlobalization where
  carrier := θ.SemilatticeGlobal; semilatticeInf := θ.instSemilatticeInfSemilatticeGlobal
  orderTop := θ.instOrderTopSemilatticeGlobal; mulAction := θ.instMulActionSemilatticeGlobal
  covariantClass := θ.instCovariantClassSemilatticeGlobal; emb := semilatticeGlobalEmb hstrong hord
  emb_injective := semilatticeGlobalEmb_injective hstrong hord
  dom_iff :=
    (isSemilatticeGlobalization_semilatticeGlobalEmb hstrong hord).toIsGlobalization.dom_iff
  smul_emb :=
    (isSemilatticeGlobalization_semilatticeGlobalEmb hstrong hord).toIsGlobalization.smul_eq

/-- Existence of an order-preserving semilattice globalization for any strong order-preserving
partial monoid action on a meet-semilattice. -/
theorem exists_semilatticeGlobalization (hstrong : θ.IsStrong) (hord : θ.IsOrderPreserving) :
    Nonempty θ.SemilatticeGlobalization := ⟨semilatticeGlobalization hstrong hord⟩

end SemilatticeTarget
end SemilatticeGlobalization

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- A non-strong, order-preserving partial action of `Multiplicative ℕ` on `Fin 3`:
for `n ≥ 1`, the domain is `{0}`, sending `1 · 0 = 1` and `n · 0 = 2` for `n ≥ 2`. -/
@[expose] def finThreeNonStrongAction : PartialMonoidAction (Multiplicative ℕ) (Fin 3) :=
  mk' (fun t x ↦ t.toAdd = 0 ∨ x = 0)
    (fun t x _ ↦ if t.toAdd = 0 then x else if t.toAdd = 1 then 1 else 2)
    (fun _ ↦ Or.inl rfl) (fun _ _ ↦ by simp)
    (fun s t x ht hs ↦ by
      rcases ht with ht0 | rfl
      · simp only [ht0, ↓reduceIte] at hs
        rcases hs with hs0 | rfl
        · exact Or.inl (by simp [toAdd_mul, hs0, ht0])
        · exact Or.inr rfl
      · exact Or.inr rfl)
    (fun s t x _ hs ↦ by
      by_cases ht0 : t.toAdd = 0
      · simp [ht0, toAdd_mul]
      · simp only [ht0, ↓reduceIte] at hs
        have hs0 : s.toAdd = 0 := by
          rcases hs with hs0 | h0
          · exact hs0
          · split_ifs at h0 <;> cases h0
        simp [ht0, hs0, toAdd_mul])

/-- `finThreeNonStrongAction` is order-preserving on the linear order `Fin 3`. -/
theorem isOrderPreserving_finThreeNonStrongAction :
    finThreeNonStrongAction.IsOrderPreserving := by
  intro t x y hxy hy
  by_cases ht0 : t.toAdd = 0
  · have ht1 : t = 1 := ht0; subst ht1
    exact ⟨Or.inl rfl, by simpa [finThreeNonStrongAction] using hxy⟩
  · have hy0 : y = 0 := hy.resolve_left ht0
    subst hy0; have hx0 : x = 0 := Fin.le_zero_iff.mp hxy; subst hx0
    exact ⟨Or.inr rfl, le_rfl⟩

/-- `finThreeNonStrongAction` is not strong. -/
theorem not_isStrong_finThreeNonStrongAction : ¬ finThreeNonStrongAction.IsStrong := by
  intro h
  have h1 : (0 : Fin 3) ∈ finThreeNonStrongAction.dom (Multiplicative.ofAdd 1) := Or.inr rfl
  have h2 : (0 : Fin 3) ∈
      finThreeNonStrongAction.dom (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1) := Or.inr rfl
  have hs := h h1 h2
  change (Multiplicative.ofAdd 1).toAdd = 0 ∨
    (if (Multiplicative.ofAdd 1).toAdd = 0 then (0 : Fin 3)
      else if (Multiplicative.ofAdd 1).toAdd = 1 then 1 else 2) = 0 at hs
  simp at hs

/-- By necessity of strongness, `finThreeNonStrongAction` admits no globalization. -/
theorem not_exists_isGlobalization_finThreeNonStrongAction :
    ¬ ∃ (X' : Type u₁) (_ : MulAction (Multiplicative ℕ) X') (ι : Fin 3 → X'),
      finThreeNonStrongAction.IsGlobalization ι := by
  rintro ⟨_, _, _, hι⟩; exact not_isStrong_finThreeNonStrongAction hι.isStrong

/-- The bundled `Globalization` type of `finThreeNonStrongAction` is empty. -/
theorem isEmpty_globalization_finThreeNonStrongAction :
    IsEmpty finThreeNonStrongAction.Globalization :=
  ⟨fun G ↦ not_isStrong_finThreeNonStrongAction G.isGlobalization.isStrong⟩

/-- The set of nonpositive integers `{x : ℤ | x ≤ 0}`. -/
@[expose] def nonposIntSet : Set ℤ := Set.Iic 0

/-- Meet-semilattice instance on `nonposIntSet`. -/
instance instSemilatticeInfNonposIntSet : SemilatticeInf nonposIntSet :=
  Subtype.semilatticeInf fun (a b : ℤ) (hx : a ≤ 0) (_ : b ≤ 0) ↦
    (inf_le_of_left_le hx : min a b ≤ 0)

/-- `nonposIntSet` is nontrivial (contains `0` and `-1`). -/
instance instNontrivialNonposIntSet : Nontrivial nonposIntSet :=
  ⟨⟨⟨0, (le_rfl : (0 : ℤ) ≤ 0)⟩, ⟨-1, (by decide : (-1 : ℤ) ≤ 0)⟩, by decide⟩⟩

private theorem covariantClass_multiplicative_int :
    CovariantClass (Multiplicative ℤ) ℤ HSMul.hSMul LE.le where
  elim t _ _ h := Int.add_le_add_left h t.toAdd

/-- Restriction of the translation action of `Multiplicative ℤ` on `ℤ` to `nonposIntSet`. -/
@[expose] def nonposIntAction : PartialMonoidAction (Multiplicative ℤ) nonposIntSet :=
  restrictGlobal (Multiplicative ℤ) nonposIntSet

/-- `nonposIntAction` is strong. -/
theorem isStrong_nonposIntAction : nonposIntAction.IsStrong :=
  isStrong_restrictGlobal nonposIntSet

/-- `nonposIntAction` is order-preserving. -/
theorem isOrderPreserving_nonposIntAction : nonposIntAction.IsOrderPreserving :=
  let _ := covariantClass_multiplicative_int
  (isOrderPreserving_restrictGlobal_iff nonposIntSet).mpr
    fun t _ _ _ _ hef htf ↦ (Int.add_le_add_left hef t.toAdd).trans htf

/-- `nonposIntAction` is full. -/
theorem isFull_nonposIntAction : nonposIntAction.IsFull :=
  (isFull_restrictGlobal_iff nonposIntSet).mpr fun t ↦
    ⟨min 0 (-t.toAdd), (min_le_left _ _ : min 0 (-t.toAdd) ≤ 0),
      by change t.toAdd + min 0 (-t.toAdd) ≤ 0; omega⟩

/-- `nonposIntAction` is genuinely partial (not global), since `1 + 0 = 1 ∉ nonposIntSet`. -/
theorem not_isGlobal_nonposIntAction : ¬ nonposIntAction.IsGlobal := by
  rw [nonposIntAction, isGlobal_restrictGlobal_iff]; push Not
  exact ⟨Multiplicative.ofAdd 1, 0, (le_rfl : (0 : ℤ) ≤ 0),
    by change ¬ ((1 : ℤ) + 0 ≤ 0); omega⟩

/-- Concrete semilattice globalization of `nonposIntAction`. -/
@[expose] noncomputable def nonposIntSemilatticeGlobalization :
    nonposIntAction.SemilatticeGlobalization :=
  semilatticeGlobalization isStrong_nonposIntAction isOrderPreserving_nonposIntAction

/-- The carrier of `nonposIntSemilatticeGlobalization` is nontrivial. -/
theorem nontrivial_nonposIntSemilatticeGlobalization_carrier :
    Nontrivial nonposIntSemilatticeGlobalization.carrier := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne nonposIntSet
  exact ⟨nonposIntSemilatticeGlobalization.emb a, nonposIntSemilatticeGlobalization.emb b,
    fun h ↦ hab (nonposIntSemilatticeGlobalization.emb_injective h)⟩

end Witnesses
end PartialMonoidAction
end PaperLib.Semigroup
