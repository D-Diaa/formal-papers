module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.Order.Monoid.TypeTags
public import Mathlib.RingTheory.Ideal.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Standard Supertropical Semiring and Ghost Surpassing

This module constructs the standard supertropical semiring `Supertropical G` over a totally
ordered cancellative commutative monoid `G`, together with its tangible and ghost loci, valuation
projection to `WithBot G`, ghost projection endomorphism, ghost ideal, fixed-point-free involution
cancellation into the ghost locus, and the ghost surpassing partial order.

## Main declarations

* `Supertropical`: the standard supertropical carrier `(G × Bool) ⊔ {0}` with absorbing zero `0`,
  tangible elements `Supertropical.tangible g`, and ghost elements `Supertropical.ghostElem g`.
* `Supertropical.valWithBot`: the valuation projection `Supertropical G → WithBot G`.
* `Supertropical.IsTangible`, `Supertropical.IsGhost`: predicates cutting out the tangible and
  ghost loci of `Supertropical G`.
* `Supertropical.instCommSemiring`: commutative semiring structure on `Supertropical G` for a
  totally ordered cancellative commutative monoid `G`.
* `Supertropical.ghostProj`: the non-unital semiring endomorphism `Supertropical G →ₙ+*
  Supertropical G` projecting onto the ghost locus and satisfying `x + x = ghostProj x`.
* `Supertropical.isGhost_sum_of_involution`: a finite sum invariant under a fixed-point-free
  involution lies in the ghost locus.
* `Supertropical.ghostIdeal`: the ghost locus as an ideal of `Supertropical G`, together with
  `Supertropical.ghostIdeal_not_subtractive`.
* `Supertropical.GhostSurpasses`: the ghost surpassing partial order `x = y + z` (`z` ghost), with
  its `IsPartialOrder` instance and compatibility with addition and multiplication.
-/

@[expose] public section

/-- The standard supertropical carrier over `G`, consisting of an absorbing bottom element `zero`
and elements `of g ghost` with valuation `g : G` and Boolean ghost tag `ghost` (`false` for
tangible elements, `true` for nonzero ghost elements). -/
inductive Supertropical (G : Type*) : Type _
  | /-- The absorbing additive identity element of `Supertropical G`. -/
    zero : Supertropical G
  | /-- An element of valuation `val : G` with ghost tag `ghost : Bool`. -/
    of (val : G) (ghost : Bool) : Supertropical G
  deriving DecidableEq

attribute [nolint simpNF] Supertropical.zero.sizeOf_spec

namespace Supertropical

section Basic

variable {G : Type*}

/-- The absorbing bottom element `.zero` is `0` in `Supertropical G`. -/
instance instZero : Zero (Supertropical G) := ⟨.zero⟩

/-- The constructor `Supertropical.zero` equals `0`. -/
@[simp]
theorem zero_eq : (Supertropical.zero : Supertropical G) = 0 := rfl

/-- `Supertropical G` is inhabited by `0`. -/
instance instInhabited : Inhabited (Supertropical G) := ⟨0⟩

/-- Over any nonempty carrier `G`, `Supertropical G` is nontrivial. -/
instance instNontrivialOfNonempty [Nonempty G] : Nontrivial (Supertropical G) :=
  let ⟨g⟩ := ‹Nonempty G›
  ⟨⟨.of g false, 0, by simp [← zero_eq]⟩⟩

/-- Embeds `g : G` as the tangible element `.of g false` in `Supertropical G`. -/
def tangible (g : G) : Supertropical G := .of g false

/-- Definitional unfolding of `Supertropical.tangible`. -/
theorem tangible_def (g : G) : tangible g = .of g false := rfl

/-- The tangible embedding `G → Supertropical G` is injective. -/
theorem tangible_injective : Function.Injective (tangible : G → Supertropical G) := by
  intro g h hgh
  simpa [tangible] using hgh

/-- Two tangible elements are equal if and only if their valuations in `G` are equal. -/
@[simp]
theorem tangible_inj {g h : G} : tangible g = tangible h ↔ g = h :=
  tangible_injective.eq_iff

/-- Every tangible element is nonzero. -/
@[simp]
theorem tangible_ne_zero (g : G) : tangible g ≠ 0 := by
  simp [tangible, ← zero_eq]

/-- `0` is never equal to a tangible element. -/
@[simp]
theorem zero_ne_tangible (g : G) : 0 ≠ tangible g :=
  (tangible_ne_zero g).symm

/-- Embeds `g : G` as the nonzero ghost element `.of g true` in `Supertropical G`. -/
def ghostElem (g : G) : Supertropical G := .of g true

/-- Definitional unfolding of `Supertropical.ghostElem`. -/
theorem ghostElem_def (g : G) : ghostElem g = .of g true := rfl

/-- The ghost embedding `G → Supertropical G` is injective. -/
theorem ghostElem_injective : Function.Injective (ghostElem : G → Supertropical G) := by
  intro g h hgh
  simpa [ghostElem] using hgh

/-- Two nonzero ghost elements are equal if and only if their valuations in `G` are equal. -/
@[simp]
theorem ghostElem_inj {g h : G} : ghostElem g = ghostElem h ↔ g = h :=
  ghostElem_injective.eq_iff

/-- Every `ghostElem g` is nonzero. -/
@[simp]
theorem ghostElem_ne_zero (g : G) : ghostElem g ≠ 0 := by
  simp [ghostElem, ← zero_eq]

/-- `0` is never equal to `ghostElem g`. -/
@[simp]
theorem zero_ne_ghostElem (g : G) : 0 ≠ ghostElem g :=
  (ghostElem_ne_zero g).symm

/-- A tangible element is never equal to a nonzero ghost element. -/
@[simp]
theorem tangible_ne_ghostElem (g h : G) : tangible g ≠ ghostElem h := by
  simp [tangible, ghostElem]

/-- A nonzero ghost element is never equal to a tangible element. -/
@[simp]
theorem ghostElem_ne_tangible (g h : G) : ghostElem g ≠ tangible h :=
  (tangible_ne_ghostElem h g).symm

/-- Valuation projection sending `0` to `⊥` and `.of g _` to `(g : WithBot G)`. -/
def valWithBot : Supertropical G → WithBot G
  | .zero => ⊥
  | .of g _ => (g : WithBot G)

/-- Definitional unfolding of `Supertropical.valWithBot`. -/
theorem valWithBot_def (x : Supertropical G) :
    x.valWithBot = match x with | .zero => ⊥ | .of g _ => (g : WithBot G) := rfl

/-- The valuation of `0` in `WithBot G` is `⊥`. -/
@[simp]
theorem valWithBot_zero : (0 : Supertropical G).valWithBot = ⊥ := rfl

/-- The valuation of `of g b` in `WithBot G` is `(g : WithBot G)`. -/
@[simp]
theorem valWithBot_of (g : G) (b : Bool) : (of g b).valWithBot = (g : WithBot G) := rfl

/-- The valuation of `tangible g` in `WithBot G` is `(g : WithBot G)`. -/
@[simp]
theorem valWithBot_tangible (g : G) : (tangible g).valWithBot = (g : WithBot G) := rfl

/-- The valuation of `ghostElem g` in `WithBot G` is `(g : WithBot G)`. -/
@[simp]
theorem valWithBot_ghostElem (g : G) : (ghostElem g).valWithBot = (g : WithBot G) := rfl

/-- An element of `Supertropical G` has valuation `⊥` if and only if it equals `0`. -/
@[simp]
theorem valWithBot_eq_bot_iff {x : Supertropical G} : x.valWithBot = ⊥ ↔ x = 0 := by
  cases x <;> simp

/-- Predicate cutting out the tangible locus `{.of g false | g : G}` of `Supertropical G`. -/
def IsTangible : Supertropical G → Prop
  | .zero => False
  | .of _ b => b = false

/-- Definitional unfolding of `Supertropical.IsTangible`. -/
theorem isTangible_def (x : Supertropical G) :
    x.IsTangible ↔ match x with | .zero => False | .of _ b => b = false := Iff.rfl

/-- An element of `Supertropical G` is tangible iff it equals `tangible g` for some `g : G`. -/
@[grind =]
theorem isTangible_iff {x : Supertropical G} : x.IsTangible ↔ ∃ g, x = tangible g := by
  cases x with
  | zero => simp [IsTangible, tangible]
  | of g b => cases b <;> simp [IsTangible, tangible]

/-- `0` is not tangible. -/
@[simp]
theorem not_isTangible_zero : ¬ (0 : Supertropical G).IsTangible :=
  not_false

/-- `of g b` is tangible if and only if `b = false`. -/
@[simp]
theorem isTangible_of (g : G) (b : Bool) : (of g b).IsTangible ↔ b = false :=
  Iff.rfl

/-- Every `tangible g` satisfies `IsTangible`. -/
@[simp]
theorem isTangible_tangible (g : G) : (tangible g).IsTangible := by
  simp [tangible]

/-- No `ghostElem g` is tangible. -/
@[simp]
theorem not_isTangible_ghostElem (g : G) : ¬ (ghostElem g).IsTangible := by
  simp [ghostElem]

/-- Predicate cutting out the ghost locus `{0} ∪ {.of g true | g : G}` of `Supertropical G`. -/
def IsGhost : Supertropical G → Prop
  | .zero => True
  | .of _ b => b = true

/-- Definitional unfolding of `Supertropical.IsGhost`. -/
theorem isGhost_def (x : Supertropical G) :
    x.IsGhost ↔ match x with | .zero => True | .of _ b => b = true := Iff.rfl

/-- An element of `Supertropical G` is ghost iff it is `0` or `ghostElem g` for some `g : G`. -/
@[grind =]
theorem isGhost_iff {x : Supertropical G} : x.IsGhost ↔ x = 0 ∨ ∃ g, x = ghostElem g := by
  cases x with
  | zero => simp [IsGhost]
  | of g b => cases b <;> simp [IsGhost, ghostElem, ← zero_eq]

/-- `0` belongs to the ghost locus. -/
@[simp]
theorem isGhost_zero : (0 : Supertropical G).IsGhost :=
  trivial

/-- `of g b` is ghost if and only if `b = true`. -/
@[simp]
theorem isGhost_of (g : G) (b : Bool) : (of g b).IsGhost ↔ b = true :=
  Iff.rfl

/-- No `tangible g` belongs to the ghost locus. -/
@[simp]
theorem not_isGhost_tangible (g : G) : ¬ (tangible g).IsGhost := by
  simp [tangible]

/-- Every `ghostElem g` belongs to the ghost locus. -/
@[simp]
theorem isGhost_ghostElem (g : G) : (ghostElem g).IsGhost := by
  simp [ghostElem]

/-- Two ghost elements with equal valuation in `WithBot G` are equal. -/
theorem eq_of_isGhost_of_valWithBot_eq {x y : Supertropical G} (hx : x.IsGhost) (hy : y.IsGhost)
    (hval : x.valWithBot = y.valWithBot) : x = y := by
  cases x with
  | zero =>
    cases y with
    | zero => rfl
    | of h t => simp at hval
  | of g s =>
    cases y with
    | zero => simp at hval
    | of h t =>
      simp only [isGhost_of] at hx hy
      simp only [valWithBot_of, WithBot.coe_inj] at hval
      rw [hx, hy, hval]

/-- Every element of `Supertropical G` is either tangible or ghost. -/
theorem isTangible_or_isGhost (x : Supertropical G) : x.IsTangible ∨ x.IsGhost := by
  cases x with
  | zero => exact Or.inr trivial
  | of g b => cases b <;> simp

/-- An element of `Supertropical G` is not tangible if and only if it is ghost. -/
theorem not_isTangible_iff_isGhost {x : Supertropical G} : ¬ x.IsTangible ↔ x.IsGhost := by
  cases x with
  | zero => simp
  | of g b => cases b <;> simp

/-- An element of `Supertropical G` is not ghost if and only if it is tangible. -/
theorem not_isGhost_iff_isTangible {x : Supertropical G} : ¬ x.IsGhost ↔ x.IsTangible := by
  cases x with
  | zero => simp
  | of g b => cases b <;> simp

end Basic

section One

variable {G : Type*} [One G]

/-- The multiplicative identity of `Supertropical G` is the tangible unit `.of 1 false`. -/
instance instOne : One (Supertropical G) := ⟨.of 1 false⟩

/-- Definitional unfolding of `1` in `Supertropical G` as `.of 1 false`. -/
theorem one_def : (1 : Supertropical G) = .of 1 false := rfl

/-- Over any carrier `G` equipped with `1`, `Supertropical G` is nontrivial. -/
instance instNontrivialOfOne : Nontrivial (Supertropical G) :=
  ⟨⟨1, 0, by simp [one_def, ← zero_eq]⟩⟩

/-- The tangible embedding of `1 : G` equals `1 : Supertropical G`. -/
@[simp]
theorem tangible_one : tangible (1 : G) = 1 := rfl

/-- The valuation of `1 : Supertropical G` in `WithBot G` is `1`. -/
@[simp]
theorem valWithBot_one : (1 : Supertropical G).valWithBot = ((1 : G) : WithBot G) := rfl

/-- `1 : Supertropical G` is tangible. -/
@[simp]
theorem isTangible_one : (1 : Supertropical G).IsTangible := by
  simp [one_def]

/-- `1 : Supertropical G` does not belong to the ghost locus. -/
@[simp]
theorem not_isGhost_one : ¬ (1 : Supertropical G).IsGhost := by
  simp [one_def]

end One

section Mul

variable {G : Type*} [Mul G]

/-- Supertropical multiplication: `0` is absorbing and `.of g s * .of h t = .of (g * h) (s || t)`.
-/
instance instMul : Mul (Supertropical G) where
  mul
    | .zero, _ => 0
    | .of _ _, .zero => 0
    | .of g s, .of h t => .of (g * h) (s || t)

/-- `0` is multiplicatively absorbing on `Supertropical G`. -/
instance instMulZeroClass : MulZeroClass (Supertropical G) where
  zero_mul x := by cases x <;> rfl
  mul_zero x := by cases x <;> rfl

/-- Multiplication of two nonzero elements adds their ghost tags by Boolean disjunction. -/
@[simp]
theorem of_mul_of (g h : G) (s t : Bool) : of g s * of h t = of (g * h) (s || t) := rfl

/-- The product of two tangible elements is tangible with multiplied valuation. -/
@[simp]
theorem tangible_mul_tangible (g h : G) : tangible g * tangible h = tangible (g * h) := rfl

/-- The product of a tangible element and a ghost element is ghost with multiplied valuation. -/
@[simp]
theorem tangible_mul_ghostElem (g h : G) : tangible g * ghostElem h = ghostElem (g * h) := rfl

/-- The product of a ghost element and a tangible element is ghost with multiplied valuation. -/
@[simp]
theorem ghostElem_mul_tangible (g h : G) : ghostElem g * tangible h = ghostElem (g * h) := rfl

/-- The product of two nonzero ghost elements is ghost with multiplied valuation. -/
@[simp]
theorem ghostElem_mul_ghostElem (g h : G) : ghostElem g * ghostElem h = ghostElem (g * h) := rfl

/-- Multiplying a ghost element on the left by any element yields a ghost element. -/
@[simp]
theorem isGhost_mul_left {x y : Supertropical G} (hx : x.IsGhost) : (x * y).IsGhost := by
  cases x <;> cases y <;> simp_all

/-- Multiplying a ghost element on the right by any element yields a ghost element. -/
@[simp]
theorem isGhost_mul_right {x y : Supertropical G} (hy : y.IsGhost) : (x * y).IsGhost := by
  cases x <;> cases y <;> simp_all

/-- A product in `Supertropical G` is ghost if and only if at least one factor is ghost. -/
theorem isGhost_mul_iff {x y : Supertropical G} :
    (x * y).IsGhost ↔ x.IsGhost ∨ y.IsGhost := by
  cases x with
  | zero => simp
  | of g s =>
    cases y with
    | zero => simp
    | of h t => simp

/-- A product in `Supertropical G` is tangible if and only if both factors are tangible. -/
@[simp]
theorem isTangible_mul_iff {x y : Supertropical G} :
    (x * y).IsTangible ↔ x.IsTangible ∧ y.IsTangible := by
  rw [← not_isGhost_iff_isTangible, ← not_isGhost_iff_isTangible,
    ← not_isGhost_iff_isTangible, isGhost_mul_iff, not_or]

end Mul

section MonoidWithZero

/-- Associative multiplication on `G` induces `SemigroupWithZero` on `Supertropical G`. -/
instance instSemigroupWithZero {G : Type*} [Semigroup G] :
    SemigroupWithZero (Supertropical G) where
  mul_assoc x y z := by
    cases x <;> cases y <;> cases z <;> simp [mul_assoc, Bool.or_assoc]

/-- Unital multiplication on `G` induces `MulZeroOneClass` on `Supertropical G`. -/
instance instMulZeroOneClass {G : Type*} [MulOneClass G] :
    MulZeroOneClass (Supertropical G) where
  one_mul x := by
    cases x with
    | zero => rfl
    | of g b => simp [one_def]
  mul_one x := by
    cases x with
    | zero => rfl
    | of g b => simp [one_def]

/-- A monoid structure on `G` induces `MonoidWithZero` on `Supertropical G`. -/
instance instMonoidWithZero {G : Type*} [Monoid G] : MonoidWithZero (Supertropical G) where

/-- A commutative monoid structure on `G` induces `CommMonoidWithZero` on `Supertropical G`. -/
instance instCommMonoidWithZero {G : Type*} [CommMonoid G] :
    CommMonoidWithZero (Supertropical G) where
  mul_comm x y := by
    cases x <;> cases y <;> simp [mul_comm, Bool.or_comm]

end MonoidWithZero

section LinearOrder

variable {G : Type*} [LinearOrder G]

/-- Supertropical addition on `Supertropical G`: `0` is neutral, strict valuation dominance keeps
the strictly larger summand, and equal valuations produce a ghost tie `.of g true`. -/
instance instAdd : Add (Supertropical G) where
  add
    | .zero, y => y
    | .of g s, .zero => .of g s
    | .of g s, .of h t =>
      if h < g then .of g s else if g < h then .of h t else .of g true

/-- When `h < g`, supertropical addition keeps the left summand `of g s`. -/
@[simp, grind =]
theorem of_add_of_gt {g h : G} {s t : Bool} (hgh : h < g) :
    of g s + of h t = of g s := by
  change (if h < g then of g s else if g < h then of h t else of g true) = of g s
  simp [hgh]

/-- When `g < h`, supertropical addition keeps the right summand `of h t`. -/
@[simp, grind =]
theorem of_add_of_lt {g h : G} {s t : Bool} (hgh : g < h) :
    of g s + of h t = of h t := by
  change (if h < g then of g s else if g < h then of h t else of g true) = of h t
  simp [hgh, asymm hgh]

/-- Adding two elements with equal valuation `g` produces the ghost element `of g true`. -/
@[simp, grind =]
theorem of_add_of_eq (g : G) (s t : Bool) :
    of g s + of g t = of g true := by
  change (if g < g then of g s else if g < g then of g t else of g true) = of g true
  simp

private lemma of_add_assoc (f g h : G) (r s t : Bool) :
    (of f r + of g s) + of h t = of f r + (of g s + of h t) := by
  rcases lt_trichotomy f g with hfg | rfl | hgf
  · rcases lt_trichotomy g h with hgh | rfl | hhg
    · simp [hfg, hgh, hfg.trans hgh]
    · simp [hfg]
    · simp [hfg, hhg]
  · rcases lt_trichotomy f h with hfh | rfl | hhf
    · simp [hfh]
    · simp
    · simp [hhf]
  · rcases lt_trichotomy g h with hgh | rfl | hhg
    · rcases lt_trichotomy f h with hfh | rfl | hhf
      · simp [hgf, hgh, hfh]
      · simp [hgf]
      · simp [hgf, hgh, hhf]
    · simp [hgf]
    · simp [hgf, hhg, hhg.trans hgf]

/-- Under a linear order on `G`, supertropical addition makes `Supertropical G` an additive
commutative monoid. -/
instance instAddCommMonoid : AddCommMonoid (Supertropical G) where
  add_assoc x y z := by
    have hzero (a : Supertropical G) : a + 0 = a := by cases a <;> rfl
    cases x with
    | zero => rfl
    | of f r =>
      cases y with
      | zero => rfl
      | of g s =>
        cases z with
        | zero => rw [zero_eq, hzero, hzero]
        | of h t => exact of_add_assoc f g h r s t
  zero_add x := by cases x <;> rfl
  add_zero x := by cases x <;> rfl
  add_comm x y := by
    cases x with
    | zero =>
      cases y <;> rfl
    | of g s =>
      cases y with
      | zero => rfl
      | of h t =>
        rcases lt_trichotomy g h with hgh | rfl | hhg
        · simp [hgh]
        · simp
        · simp [hhg]
  nsmul := nsmulRec

/-- The valuation of a supertropical sum is the maximum of the valuations of its summands. -/
@[simp]
theorem valWithBot_add (x y : Supertropical G) :
    (x + y).valWithBot = max x.valWithBot y.valWithBot := by
  cases x with
  | zero => simp
  | of g s =>
    cases y with
    | zero => simp
    | of h t =>
      rcases lt_trichotomy g h with hgh | rfl | hhg
      · simp [hgh, le_of_lt hgh]
      · simp
      · simp [hhg, le_of_lt hhg]

/-- When `y` has strictly smaller valuation than `x`, `x + y = x`. -/
theorem add_eq_left_of_valWithBot_lt {x y : Supertropical G}
    (h : y.valWithBot < x.valWithBot) : x + y = x := by
  cases x with
  | zero => simp at h
  | of g s =>
    cases y with
    | zero => simp
    | of h' t =>
      simp only [valWithBot_of, WithBot.coe_lt_coe] at h
      exact of_add_of_gt h

/-- When `x` has strictly smaller valuation than `y`, `x + y = y`. -/
theorem add_eq_right_of_valWithBot_lt {x y : Supertropical G}
    (h : x.valWithBot < y.valWithBot) : x + y = y := by
  rw [add_comm]
  exact add_eq_left_of_valWithBot_lt h

/-- The ghost locus is closed under supertropical addition. -/
theorem IsGhost.add {x y : Supertropical G} (hx : x.IsGhost) (hy : y.IsGhost) :
    (x + y).IsGhost := by
  cases x with
  | zero => simpa using hy
  | of g s =>
    cases y with
    | zero => simpa using hx
    | of h t =>
      simp only [isGhost_of] at hx hy
      subst hx hy
      rcases lt_trichotomy g h with hgh | rfl | hhg
      · simp [hgh]
      · simp
      · simp [hhg]

end LinearOrder

section CommSemiring

variable {G : Type*} [CommMonoid G] [LinearOrder G] [IsOrderedCancelMonoid G]

private lemma mul_lt_mul_left_of_lt (f : G) {g h : G} (hgh : g < h) : f * g < f * h :=
  not_le.mp fun hle ↦ hgh.not_ge (IsOrderedCancelMonoid.le_of_mul_le_mul_left f h g hle)

private lemma mul_lt_mul_right_of_lt (f : G) {g h : G} (hgh : g < h) : g * f < h * f :=
  not_le.mp fun hle ↦ hgh.not_ge (IsOrderedCancelMonoid.le_of_mul_le_mul_right f h g hle)

/-- Over a totally ordered cancellative commutative monoid `G`, `Supertropical G` is a commutative
semiring. -/
instance instCommSemiring : CommSemiring (Supertropical G) where
  left_distrib x y z := by
    cases x with
    | zero => simp
    | of f r =>
      cases y with
      | zero => simp
      | of g s =>
        cases z with
        | zero => simp
        | of h t =>
          rcases lt_trichotomy g h with hgh | rfl | hhg
          · simp [hgh, mul_lt_mul_left_of_lt f hgh]
          · simp
          · simp [hhg, mul_lt_mul_left_of_lt f hhg]
  right_distrib x y z := by
    cases z with
    | zero => simp
    | of f r =>
      cases x with
      | zero => simp
      | of g s =>
        cases y with
        | zero => simp
        | of h t =>
          rcases lt_trichotomy g h with hgh | rfl | hhg
          · simp [hgh, mul_lt_mul_right_of_lt f hgh]
          · simp
          · simp [hhg, mul_lt_mul_right_of_lt f hhg]

/-- The ghost projection `ν : Supertropical G →ₙ+* Supertropical G` sending `0` to `0` and
`.of g _` to `.of g true`. -/
def ghostProj : Supertropical G →ₙ+* Supertropical G where
  toFun
    | .zero => 0
    | .of g _ => .of g true
  map_mul' x y := by
    cases x <;> cases y <;> simp
  map_zero' := rfl
  map_add' x y := by
    cases x with
    | zero => simp
    | of g s =>
      cases y with
      | zero => simp
      | of h t =>
        rcases lt_trichotomy g h with hgh | rfl | hhg
        · simp [hgh]
        · simp
        · simp [hhg]

/-- Definitional unfolding of `Supertropical.ghostProj`. -/
theorem ghostProj_def (x : Supertropical G) :
    ghostProj x = match x with | .zero => 0 | .of g _ => .of g true := rfl

/-- The ghost projection fixes `0`. -/
theorem ghostProj_zero : ghostProj (0 : Supertropical G) = 0 := rfl

/-- The ghost projection sends `of g b` to the ghost element `of g true`. -/
@[simp]
theorem ghostProj_of (g : G) (b : Bool) : ghostProj (of g b) = of g true := rfl

/-- The ghost projection sends `tangible g` to `ghostElem g`. -/
@[simp]
theorem ghostProj_tangible (g : G) : ghostProj (tangible g) = ghostElem g := rfl

/-- The ghost projection fixes every `ghostElem g`. -/
@[simp]
theorem ghostProj_ghostElem (g : G) : ghostProj (ghostElem g) = ghostElem g := rfl

/-- The ghost projection sends `1` to `ghostElem 1`. -/
@[simp]
theorem ghostProj_one : ghostProj (1 : Supertropical G) = ghostElem 1 := rfl

/-- The image of any element under `ghostProj` belongs to the ghost locus. -/
@[simp]
theorem isGhost_ghostProj (x : Supertropical G) : (ghostProj x).IsGhost := by
  cases x <;> simp

/-- An element of `Supertropical G` is fixed by `ghostProj` if and only if it is ghost. -/
@[simp]
theorem ghostProj_eq_self_iff {x : Supertropical G} : ghostProj x = x ↔ x.IsGhost := by
  cases x with
  | zero => simp
  | of g b => cases b <;> simp

/-- The ghost projection preserves valuations in `WithBot G`. -/
@[simp]
theorem valWithBot_ghostProj (x : Supertropical G) :
    (ghostProj x).valWithBot = x.valWithBot := by
  cases x <;> simp

/-- Adding two elements of equal valuation in `WithBot G` yields `ghostProj` of the left summand. -/
theorem add_eq_ghostProj_of_valWithBot_eq {x y : Supertropical G}
    (h : x.valWithBot = y.valWithBot) : x + y = ghostProj x := by
  cases x with
  | zero =>
    have hy : y = 0 := valWithBot_eq_bot_iff.mp h.symm
    subst hy
    simp
  | of g s =>
    cases y with
    | zero => simp at h
    | of h' t =>
      simp only [valWithBot_of, WithBot.coe_inj] at h
      subst h
      simp

/-- Adding any element of `Supertropical G` to itself equals its ghost projection. -/
@[simp]
theorem add_self_eq_ghostProj (x : Supertropical G) : x + x = ghostProj x :=
  add_eq_ghostProj_of_valWithBot_eq rfl

/-- Every diagonal sum `x + x` in `Supertropical G` lies in the ghost locus. -/
theorem isGhost_add_self (x : Supertropical G) : (x + x).IsGhost := by
  rw [add_self_eq_ghostProj]
  exact isGhost_ghostProj x

/-- If a finite set `s` admits a fixed-point-free involution `φ` preserving weights `w : α →
Supertropical G`, then the sum `∑ a ∈ s, w a` lies in the ghost locus. -/
theorem isGhost_sum_of_involution {α : Type*} (s : Finset α) (w : α → Supertropical G) (φ : α → α)
    (hmem : ∀ a ∈ s, φ a ∈ s) (hinv : ∀ a ∈ s, φ (φ a) = a) (hne : ∀ a ∈ s, φ a ≠ a)
    (hwt : ∀ a ∈ s, w (φ a) = w a) : (∑ a ∈ s, w a).IsGhost := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · have hphia : φ a ∈ s := hmem a ha
      have hne_a : φ a ≠ a := hne a ha
      have hphia_erase : φ a ∈ s.erase a := Finset.mem_erase.mpr ⟨hne_a, hphia⟩
      set t := (s.erase a).erase (φ a)
      have ht_sub : t ⊆ s := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have ht_ssub : t ⊂ s := by
        refine Finset.ssubset_iff_of_subset ht_sub |>.mpr ⟨a, ha, ?_⟩
        intro hat
        exact (Finset.mem_erase.mp (Finset.erase_subset _ _ hat)).1 rfl
      have hsum : ∑ x ∈ s, w x = (w a + w a) + ∑ x ∈ t, w x := by
        rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ hphia_erase,
          hwt a ha, add_assoc]
      rw [hsum]
      refine (isGhost_add_self (w a)).add (ih t ht_ssub ?_ ?_ ?_ ?_)
      · intro b hb
        have hb_ne_phia : b ≠ φ a := (Finset.mem_erase.mp hb).1
        have hb_erase : b ∈ s.erase a := (Finset.mem_erase.mp hb).2
        have hb_ne_a : b ≠ a := (Finset.mem_erase.mp hb_erase).1
        have hb_s : b ∈ s := (Finset.mem_erase.mp hb_erase).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem b hb_s⟩⟩
        · intro hEq
          have := congrArg φ hEq
          rw [hinv b hb_s, hinv a ha] at this
          exact hb_ne_a this
        · intro hEq
          have := congrArg φ hEq
          rw [hinv b hb_s] at this
          exact hb_ne_phia this
      · intro b hb
        exact hinv b (ht_sub hb)
      · intro b hb
        exact hne b (ht_sub hb)
      · intro b hb
        exact hwt b (ht_sub hb)

end CommSemiring

section GhostIdeal

/-- The ghost locus `{x : Supertropical G | x.IsGhost}` as an ideal of `Supertropical G`. -/
def ghostIdeal (G : Type*) [CommMonoid G] [LinearOrder G] [IsOrderedCancelMonoid G] :
    Ideal (Supertropical G) where
  carrier := {x : Supertropical G | x.IsGhost}
  add_mem' hx hy := hx.add hy
  zero_mem' := isGhost_zero (G := G)
  smul_mem' _ _ hx := isGhost_mul_right hx

variable {G : Type*} [CommMonoid G] [LinearOrder G] [IsOrderedCancelMonoid G]

/-- Carrier characterization of `Supertropical.ghostIdeal`. -/
theorem ghostIdeal_def : (ghostIdeal G : Set (Supertropical G)) = {x | x.IsGhost} := rfl

/-- An element of `Supertropical G` belongs to `ghostIdeal G` if and only if it is ghost. -/
@[simp, grind =]
theorem mem_ghostIdeal_iff {x : Supertropical G} : x ∈ ghostIdeal G ↔ x.IsGhost := Iff.rfl

/-- Whenever `G` contains elements `g < h`, `ghostIdeal G` fails to be subtractive:
`tangible g + ghostElem h ∈ ghostIdeal G` and `ghostElem h ∈ ghostIdeal G`, while
`tangible g ∉ ghostIdeal G`. -/
theorem ghostIdeal_not_subtractive {g h : G} (hgh : g < h) :
    tangible g + ghostElem h ∈ ghostIdeal G ∧
      ghostElem h ∈ ghostIdeal G ∧
      tangible g ∉ ghostIdeal G := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_ghostIdeal_iff, tangible_def, ghostElem_def, of_add_of_lt hgh]
    exact isGhost_ghostElem h
  · simp
  · simp

end GhostIdeal

section GhostSurpasses

variable {G : Type*} [LinearOrder G]

/-- The ghost surpassing relation `x ⪰_ν y`: `x = y + z` for some ghost element `z`. -/
def GhostSurpasses (x y : Supertropical G) : Prop :=
  ∃ z, z.IsGhost ∧ x = y + z

/-- Definitional unfolding of `Supertropical.GhostSurpasses`. -/
theorem ghostSurpasses_def (x y : Supertropical G) :
    x.GhostSurpasses y ↔ ∃ z, z.IsGhost ∧ x = y + z := Iff.rfl

/-- Characterization of ghost surpassing: `x` ghost-surpasses `y` if and only if either `x = y` or
`x` is ghost with `y.valWithBot ≤ x.valWithBot`. -/
@[grind =]
theorem ghostSurpasses_iff {x y : Supertropical G} :
    x.GhostSurpasses y ↔ x = y ∨ (x.IsGhost ∧ y.valWithBot ≤ x.valWithBot) := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases lt_or_ge z.valWithBot y.valWithBot with hlt | hle
    · exact Or.inl (add_eq_left_of_valWithBot_lt hlt)
    · refine Or.inr ⟨?_, ?_⟩
      · rcases eq_or_lt_of_le hle with hEq | hlt
        · cases y with
          | zero => simpa using hz
          | of g s =>
            cases z with
            | zero => simp at hEq
            | of h t =>
              simp only [valWithBot_of, WithBot.coe_inj] at hEq
              subst hEq
              simp
        · rw [add_eq_right_of_valWithBot_lt hlt]
          exact hz
      · rw [valWithBot_add]
        exact le_max_left _ _
  · rintro (rfl | ⟨hx, hval⟩)
    · exact ⟨0, isGhost_zero, (add_zero x).symm⟩
    · refine ⟨x, hx, ?_⟩
      rcases eq_or_lt_of_le hval with hEq | hlt
      · cases x with
        | zero =>
          have hy : y = 0 := valWithBot_eq_bot_iff.mp hEq
          subst hy
          simp
        | of g s =>
          cases y with
          | zero => simp at hEq
          | of h t =>
            simp only [isGhost_of] at hx
            simp only [valWithBot_of, WithBot.coe_inj] at hEq
            subst hx hEq
            simp
      · exact (add_eq_right_of_valWithBot_lt hlt).symm

/-- An element of `Supertropical G` ghost-surpasses `0` if and only if it belongs to the ghost
locus. -/
@[simp]
theorem ghostSurpasses_zero_iff {x : Supertropical G} :
    x.GhostSurpasses 0 ↔ x.IsGhost := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa using hz
  · intro hx
    exact ⟨x, hx, (zero_add x).symm⟩

/-- Ghost surpassing is reflexive. -/
@[simp]
theorem ghostSurpasses_refl (x : Supertropical G) : x.GhostSurpasses x :=
  ⟨0, isGhost_zero, (add_zero x).symm⟩

/-- Ghost surpassing is transitive. -/
protected theorem GhostSurpasses.trans {x y z : Supertropical G} (hxy : x.GhostSurpasses y)
    (hyz : y.GhostSurpasses z) : x.GhostSurpasses z := by
  obtain ⟨u, hu, rfl⟩ := hxy
  obtain ⟨v, hv, rfl⟩ := hyz
  exact ⟨v + u, hv.add hu, add_assoc z v u⟩

/-- Ghost surpassing is antisymmetric. -/
theorem ghostSurpasses_antisymm {x y : Supertropical G} (hxy : x.GhostSurpasses y)
    (hyx : y.GhostSurpasses x) : x = y := by
  rcases ghostSurpasses_iff.mp hxy with rfl | ⟨hx, hyx_val⟩
  · rfl
  rcases ghostSurpasses_iff.mp hyx with rfl | ⟨hy, hxy_val⟩
  · rfl
  exact eq_of_isGhost_of_valWithBot_eq hx hy (le_antisymm hxy_val hyx_val)

/-- `GhostSurpasses` is a partial order on `Supertropical G`. -/
instance instIsPartialOrderGhostSurpasses : IsPartialOrder (Supertropical G) GhostSurpasses where
  refl := ghostSurpasses_refl
  trans _ _ _ := GhostSurpasses.trans
  antisymm _ _ := ghostSurpasses_antisymm

/-- Ghost surpassing is preserved by adding an element on the left. -/
protected theorem GhostSurpasses.add_left {x y : Supertropical G} (h : x.GhostSurpasses y)
    (z : Supertropical G) : (z + x).GhostSurpasses (z + y) := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨w, hw, (add_assoc z y w).symm⟩

/-- Ghost surpassing is preserved by adding an element on the right. -/
protected theorem GhostSurpasses.add_right {x y : Supertropical G} (h : x.GhostSurpasses y)
    (z : Supertropical G) : (x + z).GhostSurpasses (y + z) := by
  simpa only [add_comm _ z] using h.add_left z

/-- Ghost surpassing is compatible with simultaneous addition in both arguments. -/
protected theorem GhostSurpasses.add {x₁ y₁ x₂ y₂ : Supertropical G}
    (h₁ : x₁.GhostSurpasses y₁) (h₂ : x₂.GhostSurpasses y₂) :
    (x₁ + x₂).GhostSurpasses (y₁ + y₂) :=
  (h₁.add_right x₂).trans (h₂.add_left y₁)

/-- Ghost surpassing is preserved under finite sums. -/
protected theorem GhostSurpasses.sum {α : Type*} {s : Finset α} {f g : α → Supertropical G}
    (h : ∀ a ∈ s, (f a).GhostSurpasses (g a)) :
    (∑ a ∈ s, f a).GhostSurpasses (∑ a ∈ s, g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

end GhostSurpasses

section GhostSurpassesMul

variable {G : Type*} [CommMonoid G] [LinearOrder G] [IsOrderedCancelMonoid G]

/-- Ghost surpassing is preserved by multiplying by an element on the left. -/
protected theorem GhostSurpasses.mul_left {x y : Supertropical G} (h : x.GhostSurpasses y)
    (z : Supertropical G) : (z * x).GhostSurpasses (z * y) := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨z * w, isGhost_mul_right hw, left_distrib z y w⟩

/-- Ghost surpassing is preserved by multiplying by an element on the right. -/
protected theorem GhostSurpasses.mul_right {x y : Supertropical G} (h : x.GhostSurpasses y)
    (z : Supertropical G) : (x * z).GhostSurpasses (y * z) := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨w * z, isGhost_mul_left hw, right_distrib y w z⟩

/-- Ghost surpassing is compatible with simultaneous multiplication in both arguments. -/
protected theorem GhostSurpasses.mul {x₁ y₁ x₂ y₂ : Supertropical G}
    (h₁ : x₁.GhostSurpasses y₁) (h₂ : x₂.GhostSurpasses y₂) :
    (x₁ * x₂).GhostSurpasses (y₁ * y₂) :=
  (h₁.mul_right x₂).trans (h₂.mul_left y₁)

end GhostSurpassesMul

section Witnesses

/-- Nontrivial positive witness for `IsTangible` on `Supertropical (Multiplicative ℕ)`. -/
theorem exists_isTangible_multiplicativeNat :
    ∃ x : Supertropical (Multiplicative ℕ), x.IsTangible :=
  ⟨1, isTangible_one⟩

/-- Nontrivial negative witness for `IsTangible` on `Supertropical (Multiplicative ℕ)`. -/
theorem exists_not_isTangible_multiplicativeNat :
    ∃ x : Supertropical (Multiplicative ℕ), ¬ x.IsTangible :=
  ⟨ghostElem 1, not_isTangible_ghostElem 1⟩

/-- Nontrivial positive witness for `IsGhost` on `Supertropical (Multiplicative ℕ)`. -/
theorem exists_isGhost_multiplicativeNat :
    ∃ x : Supertropical (Multiplicative ℕ), x ≠ 0 ∧ x.IsGhost :=
  ⟨ghostElem 1, ghostElem_ne_zero 1, isGhost_ghostElem 1⟩

/-- Nontrivial negative witness for `IsGhost` on `Supertropical (Multiplicative ℕ)`. -/
theorem exists_not_isGhost_multiplicativeNat :
    ∃ x : Supertropical (Multiplicative ℕ), ¬ x.IsGhost :=
  ⟨1, not_isGhost_one⟩

/-- Concrete non-subtractiveness witness for `ghostIdeal` on `Supertropical (Multiplicative ℕ)`. -/
theorem exists_not_subtractive_ghostIdeal_multiplicativeNat :
    ∃ x y : Supertropical (Multiplicative ℕ),
      x + y ∈ ghostIdeal (Multiplicative ℕ) ∧
        y ∈ ghostIdeal (Multiplicative ℕ) ∧
        x ∉ ghostIdeal (Multiplicative ℕ) := by
  have hlt : Multiplicative.ofAdd (0 : ℕ) < Multiplicative.ofAdd (1 : ℕ) :=
    Multiplicative.ofAdd_lt.mpr Nat.zero_lt_one
  exact ⟨tangible (Multiplicative.ofAdd 0), ghostElem (Multiplicative.ofAdd 1),
    ghostIdeal_not_subtractive hlt⟩

/-- Nontrivial strict witness (`x ≠ y`) for `GhostSurpasses` on
`Supertropical (Multiplicative ℕ)`. -/
theorem exists_ghostSurpasses_ne_multiplicativeNat :
    ∃ x y : Supertropical (Multiplicative ℕ), x ≠ y ∧ x.GhostSurpasses y := by
  refine ⟨ghostElem (Multiplicative.ofAdd 1), tangible (Multiplicative.ofAdd 0),
    ghostElem_ne_tangible _ _, ?_⟩
  rw [ghostSurpasses_iff]
  refine Or.inr ⟨isGhost_ghostElem _, ?_⟩
  simp only [valWithBot_tangible, valWithBot_ghostElem, WithBot.coe_le_coe]
  exact Multiplicative.ofAdd_le.mpr (Nat.zero_le 1)

/-- Nontrivial negative witness for `GhostSurpasses` on `Supertropical (Multiplicative ℕ)`. -/
theorem exists_not_ghostSurpasses_multiplicativeNat :
    ∃ x y : Supertropical (Multiplicative ℕ), ¬ x.GhostSurpasses y := by
  refine ⟨tangible (Multiplicative.ofAdd 1), tangible (Multiplicative.ofAdd 2), ?_⟩
  rw [ghostSurpasses_iff]
  push Not
  exact ⟨by simp, fun h ↦ absurd h (not_isGhost_tangible _)⟩

end Witnesses

end Supertropical
end
