module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Data.Nat.Basic

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Lex
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Shortlex
import Mathlib.Data.Ordering.Lemmas
import Mathlib.Order.RelClasses
import Mathlib.Order.WellFounded
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-!
# Three-Way Ordering Lexicographic Monoid and Comparator Algebra

This module develops the algebraic theory of three-way comparisons (`Ordering`) under the
non-commutative lexicographic tie-breaker `Ordering.then`, together with the contravariant
category of total-preorder comparators `Comparator α`, lexicographic and shortlex sequence
products, two-way merge and merge-sort invariants, and binary-search partition invariants.
All results are proved under standard Lean axioms.

## Main Definitions

* `PaperLib.Order.Compare.ComparatorAlgebra.orderingLexMonoid`: the non-commutative
  left-zero-adjoined monoid on `Ordering` with multiplication `Ordering.then` and identity
  `Ordering.eq`.
* `PaperLib.Order.Compare.ComparatorAlgebra.orderingSwapAut`: the involutive monoid automorphism
  `Ordering ≃* Ordering` induced by `Ordering.swap`.
* `PaperLib.Order.Compare.ComparatorAlgebra.orderingThenFold`: iterated lexicographic fold on
  `List Ordering`.
* `PaperLib.Order.Compare.ComparatorAlgebra.Comparator`: total-preorder three-way comparators with
  contravariant pullback (`contraMap`), lexicographic refinement (`lex`), reversal (`rev`),
  strict-weak order bijection (`ofStrictWeak`), and `LinearOrder` correspondence
  (`toLinearOrder`, `ofLinearOrder`).
* `PaperLib.Order.Compare.ComparatorAlgebra.Comparator.prod`, `piFin`, `listLex`, `shortlex`:
  lexicographic and shortlex products over pairs, finite tuples, and variable-length lists.
* `PaperLib.Order.Compare.ComparatorAlgebra.Comparator.merge`, `mergeSort`, `binSearch`:
  comparator-parametric sorting and lower-bound binary search with partition invariants.

## Main Results

* `orderingThen_eq_left`, `orderingThen_lt_left`, `orderingThen_gt_left`, `orderingSwap_then`,
  and `orderingSwap_not_antiHom`: left-identity, left-zero absorption, covariant monoid
  automorphism of `Ordering.swap`, and failure of anti-homomorphism.
* `orderingThenFold_eq_lt_iff` and `orderingThenFold_eq_gt_iff`: first non-`.eq` index
  characterizations for iterated three-way folds.
* `Comparator.shortlex_wellFounded`: shortlex comparison preserves well-foundedness for every
  comparator (without requiring antisymmetry).
* `Comparator.merge_isSorted`, `Comparator.merge_perm`, `Comparator.mergeSort_isSorted`,
  `Comparator.binSearch_partition`, and `Comparator.binSearch_eq_iff`: sorting and
  binary-search correctness invariants.
-/

public section

namespace PaperLib.Order.Compare.ComparatorAlgebra

universe u v w

/-! ## Section 1: The Three-Way Ordering Lexicographic Monoid -/

/-- Associativity of the lexicographic tie-breaker `Ordering.then`. -/
theorem orderingThen_assoc (o₁ o₂ o₃ : Ordering) :
    (o₁.then o₂).then o₃ = o₁.then (o₂.then o₃) := by cases o₁ <;> rfl

/-- `Ordering.eq` is a left identity for `Ordering.then`. -/
theorem orderingThen_eq_left (o : Ordering) : Ordering.eq.then o = o := rfl

/-- `Ordering.eq` is a right identity for `Ordering.then`. -/
theorem orderingThen_eq_right (o : Ordering) : o.then Ordering.eq = o := by cases o <;> rfl

/-- `Ordering.lt` is a left absorbing zero for `Ordering.then`. -/
theorem orderingThen_lt_left (o : Ordering) : Ordering.lt.then o = Ordering.lt := rfl

/-- `Ordering.gt` is a left absorbing zero for `Ordering.then`. -/
theorem orderingThen_gt_left (o : Ordering) : Ordering.gt.then o = Ordering.gt := rfl

/-- Every element of `Ordering` is idempotent under `Ordering.then`. -/
theorem orderingThen_self (o : Ordering) : o.then o = o := by cases o <;> rfl

/-- Any non-`.eq` left operand absorbs the right operand under `Ordering.then`. -/
theorem orderingThen_of_ne_eq {o₁ o₂ : Ordering} (h : o₁ ≠ .eq) : o₁.then o₂ = o₁ := by
  cases o₁
  · rfl
  · exact absurd rfl h
  · rfl

/-- Exact characterization of when `o₁.then o₂ = .eq`. -/
theorem orderingThen_eq_eq_iff (o₁ o₂ : Ordering) :
    o₁.then o₂ = .eq ↔ o₁ = .eq ∧ o₂ = .eq := by cases o₁ <;> cases o₂ <;> simp

/-- Exact characterization of when `o₁.then o₂ = .lt`. -/
theorem orderingThen_eq_lt_iff (o₁ o₂ : Ordering) :
    o₁.then o₂ = .lt ↔ o₁ = .lt ∨ o₁ = .eq ∧ o₂ = .lt := by cases o₁ <;> cases o₂ <;> simp

/-- Exact characterization of when `o₁.then o₂ = .gt`. -/
theorem orderingThen_eq_gt_iff (o₁ o₂ : Ordering) :
    o₁.then o₂ = .gt ↔ o₁ = .gt ∨ o₁ = .eq ∧ o₂ = .gt := by cases o₁ <;> cases o₂ <;> simp

/-- The lexicographic tie-breaker `Ordering.then` is non-commutative. -/
theorem orderingThen_not_comm : ∃ o₁ o₂ : Ordering, o₁.then o₂ ≠ o₂.then o₁ :=
  ⟨.lt, .gt, by decide⟩

/-- `Ordering.then` fails right cancellation. -/
theorem orderingThen_not_right_cancel :
    ∃ a b c : Ordering, a.then c = b.then c ∧ a ≠ b :=
  ⟨.lt, .eq, .lt, rfl, by decide⟩

/-- `Ordering.then` fails left cancellation. -/
theorem orderingThen_not_left_cancel :
    ∃ a b c : Ordering, a.then b = a.then c ∧ b ≠ c :=
  ⟨.lt, .lt, .gt, rfl, by decide⟩

/-- The non-commutative left-zero-adjoined monoid on `Ordering` with multiplication
`Ordering.then` and identity `Ordering.eq` (explicit `def`, not a global orphan instance). -/
@[expose, instance_reducible]
def orderingLexMonoid : Monoid Ordering where
  mul := Ordering.then
  mul_assoc := orderingThen_assoc
  one := Ordering.eq
  one_mul := orderingThen_eq_left
  mul_one := orderingThen_eq_right

/-- Multiplication in `orderingLexMonoid` is `Ordering.then`. -/
theorem orderingLexMonoid_mul (o₁ o₂ : Ordering) :
    let _ := orderingLexMonoid; o₁ * o₂ = o₁.then o₂ := by rfl

/-- The identity element of `orderingLexMonoid` is `Ordering.eq`. -/
theorem orderingLexMonoid_one :
    let _ := orderingLexMonoid; (1 : Ordering) = Ordering.eq := by rfl

/-- `Ordering.swap` is an involution. -/
theorem orderingSwap_involutive : Function.Involutive Ordering.swap := fun o => by
  cases o <;> rfl

/-- `Ordering.swap` distributes covariantly over `Ordering.then` (a monoid automorphism). -/
theorem orderingSwap_then (o₁ o₂ : Ordering) :
    (o₁.then o₂).swap = o₁.swap.then o₂.swap := by cases o₁ <;> cases o₂ <;> rfl

/-- `Ordering.swap` is not a monoid anti-homomorphism for `Ordering.then`. -/
theorem orderingSwap_not_antiHom :
    ∃ o₁ o₂ : Ordering, (o₁.then o₂).swap ≠ o₂.swap.then o₁.swap :=
  ⟨.lt, .gt, by decide⟩

/-- `Ordering.swap` bundled as an involutive monoid automorphism of `orderingLexMonoid`. -/
def orderingSwapAut :
    let _ := orderingLexMonoid; Ordering ≃* Ordering :=
  let _ := orderingLexMonoid
  { toFun := Ordering.swap
    invFun := Ordering.swap
    left_inv := orderingSwap_involutive
    right_inv := orderingSwap_involutive
    map_mul' := orderingSwap_then }

/-- Evaluation of `orderingSwapAut` on an ordering value. -/
@[simp]
theorem orderingSwapAut_apply (o : Ordering) : orderingSwapAut o = o.swap := by rfl

/-- `orderingSwapAut` is its own inverse. -/
theorem orderingSwapAut_symm :
    let _ := orderingLexMonoid; orderingSwapAut.symm = orderingSwapAut := by rfl

/-- Applying `orderingSwapAut` twice is the identity. -/
theorem orderingSwapAut_apply_apply (o : Ordering) :
    orderingSwapAut (orderingSwapAut o) = o := orderingSwap_involutive o

/-- Iterated lexicographic fold of a list of three-way comparison outcomes, returning
`Ordering.eq` on the empty list and the first non-`.eq` entry otherwise. -/
def orderingThenFold : List Ordering → Ordering
  | [] => .eq
  | o :: os => o.then (orderingThenFold os)

/-- The fold of the empty list is `Ordering.eq`. -/
@[simp]
theorem orderingThenFold_nil : orderingThenFold [] = .eq := by rfl

/-- Unfolding `orderingThenFold` on a `cons`. -/
@[simp]
theorem orderingThenFold_cons (o : Ordering) (os : List Ordering) :
    orderingThenFold (o :: os) = o.then (orderingThenFold os) := by rfl

/-- The fold of a singleton list is its unique element. -/
theorem orderingThenFold_singleton (o : Ordering) : orderingThenFold [o] = o :=
  orderingThen_eq_right o

/-- `orderingThenFold` is a monoid homomorphism from list concatenation to `Ordering.then`. -/
@[simp]
theorem orderingThenFold_append (os₁ os₂ : List Ordering) :
    orderingThenFold (os₁ ++ os₂) = (orderingThenFold os₁).then (orderingThenFold os₂) := by
  induction os₁ with
  | nil => rfl
  | cons o os ih => simp only [List.cons_append, orderingThenFold_cons, ih, orderingThen_assoc]

/-- Reversal commutes with `orderingThenFold` via pointwise `Ordering.swap`. -/
theorem orderingThenFold_swap (os : List Ordering) :
    (orderingThenFold os).swap = orderingThenFold (os.map Ordering.swap) := by
  induction os with
  | nil => rfl
  | cons o os ih => simp only [orderingThenFold_cons, List.map_cons, orderingSwap_then, ih]

/-- `orderingThenFold os = .eq` iff every element of `os` is `.eq`. -/
theorem orderingThenFold_eq_eq_iff (os : List Ordering) :
    orderingThenFold os = .eq ↔ ∀ o ∈ os, o = .eq := by
  induction os with
  | nil => simp
  | cons o os ih =>
    simp only [orderingThenFold_cons, orderingThen_eq_eq_iff, ih, List.mem_cons, forall_eq_or_imp]

/-- Index-based characterization of `orderingThenFold os = .eq`. -/
theorem orderingThenFold_eq_eq_iff_getElem (os : List Ordering) :
    orderingThenFold os = .eq ↔ ∀ (i : ℕ) (h : i < os.length), os[i] = .eq := by
  rw [orderingThenFold_eq_eq_iff]
  exact ⟨fun h i hi => h os[i] (List.getElem_mem hi),
    fun h o ho => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho; exact h i hi⟩

private theorem orderingThenFold_eq_of_ne_eq {target : Ordering} (ht : target ≠ .eq)
    (os : List Ordering) :
    orderingThenFold os = target ↔
      ∃ (i : ℕ) (h : i < os.length),
        (∀ (j : ℕ) (hj : j < i), os[j]'(Nat.lt_trans hj h) = .eq) ∧ os[i] = target := by
  induction os with
  | nil =>
    exact ⟨fun h => absurd h.symm ht, fun ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)⟩
  | cons o os ih =>
    simp only [orderingThenFold_cons]
    constructor
    · intro h
      cases o with
      | eq =>
        rw [orderingThen_eq_left] at h
        obtain ⟨i, hi, hpre, hit⟩ := ih.mp h
        refine ⟨i + 1, Nat.succ_lt_succ hi, fun j hj => ?_, hit⟩
        cases j with
        | zero => rfl
        | succ j' => exact hpre j' (Nat.lt_of_succ_lt_succ hj)
      | lt =>
        rw [orderingThen_lt_left] at h
        exact ⟨0, Nat.succ_pos _, fun _ hj => absurd hj (Nat.not_lt_zero _), h⟩
      | gt =>
        rw [orderingThen_gt_left] at h
        exact ⟨0, Nat.succ_pos _, fun _ hj => absurd hj (Nat.not_lt_zero _), h⟩
    · rintro ⟨i, hi, hpre, hit⟩
      cases i with
      | zero =>
        have ho : o = target := hit
        rw [ho, orderingThen_of_ne_eq ht]
      | succ i' =>
        have ho : o = .eq := hpre 0 (Nat.succ_pos i')
        rw [ho, orderingThen_eq_left]
        exact ih.mpr ⟨i', Nat.lt_of_succ_lt_succ hi,
          fun j hj => hpre (j + 1) (Nat.succ_lt_succ hj), hit⟩

/-- First non-`.eq` index characterization for `orderingThenFold os = .lt`. -/
theorem orderingThenFold_eq_lt_iff (os : List Ordering) :
    orderingThenFold os = .lt ↔
      ∃ (i : ℕ) (h : i < os.length),
        (∀ (j : ℕ) (hj : j < i), os[j]'(Nat.lt_trans hj h) = .eq) ∧ os[i] = .lt :=
  orderingThenFold_eq_of_ne_eq (by decide) os

/-- First non-`.eq` index characterization for `orderingThenFold os = .gt`. -/
theorem orderingThenFold_eq_gt_iff (os : List Ordering) :
    orderingThenFold os = .gt ↔
      ∃ (i : ℕ) (h : i < os.length),
        (∀ (j : ℕ) (hj : j < i), os[j]'(Nat.lt_trans hj h) = .eq) ∧ os[i] = .gt :=
  orderingThenFold_eq_of_ne_eq (by decide) os

/-! ## Section 2: Contravariant Comparator Category -/

/-- A three-way total-preorder comparator on `α`, axiomatized by reflexivity, swap-skew-symmetry,
and transitivity of the non-greater-than relation `toFun x y ≠ .gt`. -/
@[ext]
structure Comparator (α : Type u) where
  /-- Underlying three-way comparison function. -/
  toFun : α → α → Ordering
  /-- Every element compares equal to itself. -/
  refl : ∀ x, toFun x x = .eq
  /-- Reversing the arguments swaps the comparison outcome. -/
  swap : ∀ x y, (toFun x y).swap = toFun y x
  /-- Transitivity of the weak order `toFun x y ≠ .gt`. -/
  le_trans : ∀ {x y z}, toFun x y ≠ .gt → toFun y z ≠ .gt → toFun x z ≠ .gt

instance {α : Type u} : CoeFun (Comparator α) (fun _ => α → α → Ordering) where
  coe := Comparator.toFun

namespace Comparator

variable {α : Type u} {β : Type v} {γ : Type w}

/-- Function application of a constructed comparator. -/
theorem mk_apply (f : α → α → Ordering) (hr : ∀ x, f x x = .eq)
    (hs : ∀ x y, (f x y).swap = f y x)
    (ht : ∀ {x y z}, f x y ≠ .gt → f y z ≠ .gt → f x z ≠ .gt) (x y : α) :
    Comparator.mk f hr hs ht x y = f x y := by rfl

/-- Every element compares equal to itself under a comparator. -/
@[simp]
theorem apply_self (c : Comparator α) (x : α) : c x x = .eq := c.refl x

/-- Swapping the result of `c x y` yields `c y x`. -/
theorem swap_apply (c : Comparator α) (x y : α) : (c x y).swap = c y x := c.swap x y

/-- `c x y = .lt` iff `c y x = .gt`. -/
theorem lt_iff_swap_gt (c : Comparator α) (x y : α) : c x y = .lt ↔ c y x = .gt := by
  rw [← c.swap x y]; cases c x y <;> decide

/-- `c x y = .gt` iff `c y x = .lt`. -/
theorem gt_iff_swap_lt (c : Comparator α) (x y : α) : c x y = .gt ↔ c y x = .lt := by
  rw [← c.swap x y]; cases c x y <;> decide

/-- Equivalence under a comparator is symmetric. -/
theorem eq_iff_swap_eq (c : Comparator α) (x y : α) : c x y = .eq ↔ c y x = .eq := by
  rw [← c.swap x y]; cases c x y <;> decide

/-- Symmetry of comparator equality `c x y = .eq`. -/
theorem eq_symm (c : Comparator α) {x y : α} (h : c x y = .eq) : c y x = .eq :=
  (c.eq_iff_swap_eq x y).mp h

/-- Negative transitivity for `≠ .lt`: `c x y ≠ .lt` and `c y z ≠ .lt` imply `c x z ≠ .lt`. -/
theorem neg_trans (c : Comparator α) {x y z : α}
    (hxy : c x y ≠ .lt) (hyz : c y z ≠ .lt) : c x z ≠ .lt := by
  have hzx : c z x ≠ .gt :=
    c.le_trans (fun h => hyz ((c.lt_iff_swap_gt y z).mpr h))
      (fun h => hxy ((c.lt_iff_swap_gt x y).mpr h))
  exact fun h => hzx ((c.lt_iff_swap_gt x z).mp h)

/-- Mixed transitivity: `c x y = .lt` and `c y z ≠ .gt` imply `c x z = .lt`. -/
theorem lt_of_lt_of_ne_gt (c : Comparator α) {x y z : α}
    (hxy : c x y = .lt) (hyz : c y z ≠ .gt) : c x z = .lt := by
  by_contra hxz
  exact c.le_trans hyz (fun h => hxz ((c.lt_iff_swap_gt x z).mpr h))
    ((c.lt_iff_swap_gt x y).mp hxy)

/-- Mixed transitivity: `c x y ≠ .gt` and `c y z = .lt` imply `c x z = .lt`. -/
theorem lt_of_ne_gt_of_lt (c : Comparator α) {x y z : α}
    (hxy : c x y ≠ .gt) (hyz : c y z = .lt) : c x z = .lt := by
  by_contra hxz
  exact c.le_trans (fun h => hxz ((c.lt_iff_swap_gt x z).mpr h)) hxy
    ((c.lt_iff_swap_gt y z).mp hyz)

/-- Strict transitivity: `c x y = .lt` and `c y z = .lt` imply `c x z = .lt`. -/
theorem lt_trans (c : Comparator α) {x y z : α}
    (hxy : c x y = .lt) (hyz : c y z = .lt) : c x z = .lt :=
  c.lt_of_lt_of_ne_gt hxy (by rw [hyz]; decide)

/-- Strict greater-than transitivity: `c x y = .gt` and `c y z = .gt` imply `c x z = .gt`. -/
theorem gt_trans (c : Comparator α) {x y z : α}
    (hxy : c x y = .gt) (hyz : c y z = .gt) : c x z = .gt := by
  rw [c.gt_iff_swap_lt] at hxy hyz ⊢; exact c.lt_trans hyz hxy

/-- Transitivity of comparator equivalence `c x y = .eq`. -/
theorem eq_trans (c : Comparator α) {x y z : α}
    (hxy : c x y = .eq) (hyz : c y z = .eq) : c x z = .eq := by
  have h1 : c x z ≠ .gt := c.le_trans (by rw [hxy]; decide) (by rw [hyz]; decide)
  have h2 : c x z ≠ .lt := c.neg_trans (by rw [hxy]; decide) (by rw [hyz]; decide)
  cases h : c x z with
  | lt => exact absurd h h2
  | eq => rfl
  | gt => exact absurd h h1

/-- Comparison outcomes are invariant under replacing either argument by a `c`-equivalent
element. -/
theorem congr_eq (c : Comparator α) {x x' y y' : α}
    (hx : c x x' = .eq) (hy : c y y' = .eq) : c x y = c x' y' := by
  have hx' : c x' x = .eq := c.eq_symm hx
  have hy' : c y' y = .eq := c.eq_symm hy
  cases hxy : c x y with
  | lt =>
    exact (c.lt_of_lt_of_ne_gt (c.lt_of_ne_gt_of_lt (by rw [hx']; decide) hxy)
      (by rw [hy]; decide)).symm
  | eq => exact (c.eq_trans hx' (c.eq_trans hxy hy)).symm
  | gt =>
    have h2 := c.lt_of_lt_of_ne_gt
      (c.lt_of_ne_gt_of_lt (by rw [hy']; decide) ((c.gt_iff_swap_lt x y).mp hxy))
      (by rw [hx]; decide)
    exact ((c.gt_iff_swap_lt x' y').mpr h2).symm

/-! ### Contravariant Functoriality and Algebraic Combinators -/

/-- Contravariant pullback of a comparator along a key-extraction map `f : β → α`. -/
def contraMap (f : β → α) (c : Comparator α) : Comparator β where
  toFun x y := c (f x) (f y)
  refl x := c.refl (f x)
  swap x y := c.swap (f x) (f y)
  le_trans hxy hyz := c.le_trans hxy hyz

/-- Application of a pulled-back comparator. -/
theorem contraMap_apply (f : β → α) (c : Comparator α) (x y : β) :
    c.contraMap f x y = c (f x) (f y) := by rfl

/-- Pullback along the identity function is the identity on comparators. -/
@[simp]
theorem contraMap_id (c : Comparator α) : c.contraMap id = c := by ext x y; rfl

/-- Contravariant composition law for comparator pullback. -/
theorem contraMap_comp (f : β → α) (g : γ → β) (c : Comparator α) :
    c.contraMap (f ∘ g) = (c.contraMap f).contraMap g := by ext x y; rfl

/-- The trivial (indiscrete) comparator declaring every pair of elements equivalent. -/
def trivial (α : Type u) : Comparator α where
  toFun _ _ := .eq
  refl _ := rfl
  swap _ _ := rfl
  le_trans _ _ := by decide

/-- Evaluation of the trivial comparator. -/
theorem trivial_apply (x y : α) : trivial α x y = .eq := by rfl

private theorem then_le_trans_step {o₁ o₂ p₁ p₂ q₁ q₂ : Ordering}
    (h1 : o₁ ≠ .gt → p₁ ≠ .gt → q₁ ≠ .gt)
    (hlt1 : o₁ = .lt → p₁ ≠ .gt → q₁ = .lt)
    (hlt2 : o₁ ≠ .gt → p₁ = .lt → q₁ = .lt)
    (h2 : o₂ ≠ .gt → p₂ ≠ .gt → q₂ ≠ .gt)
    (ho : o₁.then o₂ ≠ .gt) (hp : p₁.then p₂ ≠ .gt) : q₁.then q₂ ≠ .gt := by
  have ho1 : o₁ ≠ .gt := fun h => by rw [h, orderingThen_gt_left] at ho; exact ho rfl
  have hp1 : p₁ ≠ .gt := fun h => by rw [h, orderingThen_gt_left] at hp; exact hp rfl
  have hq1 : q₁ ≠ .gt := h1 ho1 hp1
  cases hq : q₁ with
  | lt => rw [orderingThen_lt_left]; decide
  | gt => exact absurd hq hq1
  | eq =>
    have ho1_eq : o₁ = .eq := by
      cases hx : o₁ with
      | lt => exact absurd (hq ▸ hlt1 hx hp1) (by decide)
      | eq => rfl
      | gt => exact absurd hx ho1
    have hp1_eq : p₁ = .eq := by
      cases hy : p₁ with
      | lt => exact absurd (hq ▸ hlt2 ho1 hy) (by decide)
      | eq => rfl
      | gt => exact absurd hy hp1
    rw [ho1_eq, orderingThen_eq_left] at ho
    rw [hp1_eq, orderingThen_eq_left] at hp
    rw [orderingThen_eq_left]
    exact h2 ho hp

/-- Lexicographic refinement `c₁.lex c₂`, using `c₂` to break ties left by `c₁`. -/
def lex (c₁ c₂ : Comparator α) : Comparator α where
  toFun x y := (c₁ x y).then (c₂ x y)
  refl x := by simp
  swap x y := by rw [orderingSwap_then, c₁.swap, c₂.swap]
  le_trans hxy hyz :=
    then_le_trans_step c₁.le_trans c₁.lt_of_lt_of_ne_gt c₁.lt_of_ne_gt_of_lt c₂.le_trans hxy hyz

/-- Application of a lexicographically combined comparator. -/
theorem lex_apply (c₁ c₂ : Comparator α) (x y : α) :
    (c₁.lex c₂) x y = (c₁ x y).then (c₂ x y) := by rfl

/-- Lexicographic refinement of comparators is associative. -/
theorem lex_assoc (c₁ c₂ c₃ : Comparator α) :
    (c₁.lex c₂).lex c₃ = c₁.lex (c₂.lex c₃) := by
  ext x y; exact orderingThen_assoc (c₁ x y) (c₂ x y) (c₃ x y)

/-- `trivial α` is a left identity for `Comparator.lex`. -/
@[simp]
theorem trivial_lex (c : Comparator α) : (trivial α).lex c = c := by ext x y; rfl

/-- `trivial α` is a right identity for `Comparator.lex`. -/
@[simp]
theorem lex_trivial (c : Comparator α) : c.lex (trivial α) = c := by
  ext x y; exact orderingThen_eq_right (c x y)

/-- Lexicographic refinement is idempotent. -/
@[simp]
theorem lex_self (c : Comparator α) : c.lex c = c := by
  ext x y; exact orderingThen_self (c x y)

/-- Contravariant pullback is a monoid homomorphism with respect to `Comparator.lex`. -/
theorem lex_contraMap (f : β → α) (c₁ c₂ : Comparator α) :
    (c₁.lex c₂).contraMap f = (c₁.contraMap f).lex (c₂.contraMap f) := by ext x y; rfl

/-- The monoid on `Comparator α` with multiplication `lex` and identity `trivial α`. -/
@[expose, instance_reducible]
def lexMonoid (α : Type u) : Monoid (Comparator α) where
  mul := lex
  mul_assoc := lex_assoc
  one := trivial α
  one_mul := trivial_lex
  mul_one := lex_trivial

/-- Multiplication in `lexMonoid α` is `Comparator.lex`. -/
theorem lexMonoid_mul (c₁ c₂ : Comparator α) :
    let _ := lexMonoid α; c₁ * c₂ = c₁.lex c₂ := by rfl

/-- The identity element of `lexMonoid α` is `Comparator.trivial α`. -/
theorem lexMonoid_one :
    let _ := lexMonoid α; (1 : Comparator α) = trivial α := by rfl

/-- Order reversal on comparators, flipping `.lt` and `.gt` while preserving `.eq`. -/
def rev (c : Comparator α) : Comparator α where
  toFun x y := (c x y).swap
  refl x := by rw [c.refl]; rfl
  swap x y := by rw [orderingSwap_involutive, c.swap]
  le_trans hxy hyz := by rw [c.swap] at hxy hyz ⊢; exact c.le_trans hyz hxy

/-- Application of the reversed comparator in terms of `Ordering.swap`. -/
theorem rev_apply (c : Comparator α) (x y : α) : c.rev x y = (c x y).swap := by rfl

/-- Reversing a comparator is equivalent to swapping its arguments. -/
theorem rev_apply_eq_swap_args (c : Comparator α) (x y : α) : c.rev x y = c y x := c.swap x y

/-- Comparator reversal is an involution. -/
@[simp]
theorem rev_rev (c : Comparator α) : c.rev.rev = c := by
  ext x y; exact orderingSwap_involutive (c x y)

/-- Reversing the trivial comparator yields the trivial comparator. -/
@[simp]
theorem rev_trivial : (trivial α).rev = trivial α := by ext x y; rfl

/-- Comparator reversal distributes covariantly over `Comparator.lex`. -/
theorem rev_lex (c₁ c₂ : Comparator α) : (c₁.lex c₂).rev = c₁.rev.lex c₂.rev := by
  ext x y; exact orderingSwap_then (c₁ x y) (c₂ x y)

/-- Comparator reversal commutes with contravariant pullback. -/
theorem rev_contraMap (f : β → α) (c : Comparator α) :
    (c.contraMap f).rev = c.rev.contraMap f := by ext x y; rfl

/-! ### Equivalence with Strict-Weak Orders and `LinearOrder` -/

/-- Strict order relation induced by a comparator. -/
def ltRel (c : Comparator α) (x y : α) : Prop := c x y = .lt

/-- Weak order relation (total preorder) induced by a comparator. -/
def leRel (c : Comparator α) (x y : α) : Prop := c x y ≠ .gt

/-- Equivalence relation induced by a comparator. -/
def eqRel (c : Comparator α) (x y : α) : Prop := c x y = .eq

/-- Unfolding lemma for `Comparator.ltRel`. -/
@[simp] theorem ltRel_iff (c : Comparator α) (x y : α) : c.ltRel x y ↔ c x y = .lt := by rfl

/-- Unfolding lemma for `Comparator.leRel`. -/
@[simp] theorem leRel_iff (c : Comparator α) (x y : α) : c.leRel x y ↔ c x y ≠ .gt := by rfl

/-- Unfolding lemma for `Comparator.eqRel`. -/
@[simp] theorem eqRel_iff (c : Comparator α) (x y : α) : c.eqRel x y ↔ c x y = .eq := by rfl

/-- The strict relation `c.ltRel` is irreflexive. -/
theorem ltRel_irrefl (c : Comparator α) (x : α) : ¬ c.ltRel x x := by simp [ltRel]

/-- The strict relation `c.ltRel` is asymmetric. -/
theorem ltRel_asymm (c : Comparator α) {x y : α} (h : c.ltRel x y) : ¬ c.ltRel y x := by
  intro hyx; rw [ltRel_iff, (c.lt_iff_swap_gt x y).mp h] at hyx; exact absurd hyx (by decide)

/-- The strict relation `c.ltRel` is transitive. -/
theorem ltRel_trans (c : Comparator α) {x y z : α}
    (hxy : c.ltRel x y) (hyz : c.ltRel y z) : c.ltRel x z := c.lt_trans hxy hyz

/-- The strict relation `c.ltRel` is negatively transitive. -/
theorem ltRel_neg_trans (c : Comparator α) {x y z : α}
    (hxy : ¬ c.ltRel x y) (hyz : ¬ c.ltRel y z) : ¬ c.ltRel x z := c.neg_trans hxy hyz

/-- Construct a `Comparator α` from any decidable strict-weak order (asymmetric and
negatively transitive relation). -/
def ofStrictWeak (r : α → α → Prop) [DecidableRel r]
    (hasymm : ∀ {x y}, r x y → ¬ r y x)
    (hnt : ∀ {x y z}, ¬ r x y → ¬ r y z → ¬ r x z) : Comparator α where
  toFun x y := cmpUsing r x y
  refl x := by
    have hirr : ¬ r x x := fun h => hasymm h h
    simp [cmpUsing, hirr]
  swap x y := by
    unfold cmpUsing
    by_cases hxy : r x y
    · simp [hxy, hasymm hxy]
    · by_cases hyx : r y x <;> simp [hxy, hyx]
  le_trans hxy hyz := by
    have h_not_gt : ∀ a b, cmpUsing r a b ≠ .gt ↔ ¬ r b a := fun a b => by
      unfold cmpUsing
      by_cases hab : r a b
      · simp [hab, hasymm hab]
      · by_cases hba : r b a <;> simp [hab, hba]
    rw [h_not_gt] at hxy hyz ⊢
    exact hnt hyz hxy

/-- Evaluating `ofStrictWeak` recovers `cmpUsing r`. -/
theorem ofStrictWeak_apply (r : α → α → Prop) [DecidableRel r]
    (hasymm : ∀ {x y}, r x y → ¬ r y x)
    (hnt : ∀ {x y z}, ¬ r x y → ¬ r y z → ¬ r x z) (x y : α) :
    ofStrictWeak r hasymm hnt x y = cmpUsing r x y := by rfl

/-- The strict relation of `ofStrictWeak r` is exactly `r`. -/
theorem ofStrictWeak_ltRel_iff (r : α → α → Prop) [DecidableRel r]
    (hasymm : ∀ {x y}, r x y → ¬ r y x)
    (hnt : ∀ {x y z}, ¬ r x y → ¬ r y z → ¬ r x z) (x y : α) :
    (ofStrictWeak r hasymm hnt).ltRel x y ↔ r x y := by
  simp [ltRel, ofStrictWeak_apply, cmpUsing_eq_lt]

/-- Recovering a comparator from its induced strict-weak order is the identity. -/
theorem ofStrictWeak_ltRel (c : Comparator α) :
    @ofStrictWeak α c.ltRel (fun x y => inferInstanceAs (Decidable (c x y = .lt)))
      c.ltRel_asymm c.ltRel_neg_trans = c := by
  ext x y
  simp only [ofStrictWeak_apply, cmpUsing]
  cases h : c x y with
  | lt => simp [ltRel, h]
  | eq => simp [ltRel, h, c.eq_symm h]
  | gt => simp [ltRel, h, (c.gt_iff_swap_lt x y).mp h]

/-- A comparator is antisymmetric when comparator-equivalence implies propositional equality. -/
def IsAntisymm (c : Comparator α) : Prop := ∀ ⦃x y : α⦄, c x y = .eq → x = y

/-- Unfolding lemma for `Comparator.IsAntisymm`. -/
theorem isAntisymm_iff (c : Comparator α) :
    c.IsAntisymm ↔ ∀ ⦃x y : α⦄, c x y = .eq → x = y := by rfl

/-- An antisymmetric comparator induces a `LinearOrder α`. -/
@[expose, instance_reducible]
def toLinearOrder (c : Comparator α) (hc : c.IsAntisymm) : LinearOrder α where
  le x y := c x y ≠ .gt
  lt x y := c x y = .lt
  le_refl x := by rw [c.refl]; decide
  le_trans _ _ _ hxy hyz := c.le_trans hxy hyz
  lt_iff_le_not_ge x y := by
    cases h : c x y with
    | lt => simp [(c.lt_iff_swap_gt x y).mp h]
    | eq => simp [c.eq_symm h]
    | gt => simp [(c.gt_iff_swap_lt x y).mp h]
  le_antisymm x y hxy hyx := by
    apply hc
    cases h : c x y with
    | lt => exact absurd ((c.lt_iff_swap_gt x y).mp h) hyx
    | eq => rfl
    | gt => exact absurd h hxy
  le_total x y := by
    cases h : c x y with
    | lt => exact Or.inl (by decide)
    | eq => exact Or.inl (by decide)
    | gt => exact Or.inr (by rw [(c.gt_iff_swap_lt x y).mp h]; decide)
  toDecidableLE x y := inferInstanceAs (Decidable (c x y ≠ .gt))
  toDecidableLT x y := inferInstanceAs (Decidable (c x y = .lt))
  toDecidableEq x y :=
    if h : c x y = .eq then isTrue ((isAntisymm_iff c).mp hc h)
    else isFalse (fun hxy => h (hxy ▸ c.refl x))
  compare x y := c x y
  compare_eq_compareOfLessAndEq x y := by
    unfold compareOfLessAndEq
    split_ifs with hlt heq
    · exact hlt
    · exact heq ▸ c.refl x
    · cases h : c x y with
      | lt => exact absurd h hlt
      | eq => exact absurd (hc h) heq
      | gt => rfl

/-- The weak order of `c.toLinearOrder hc` agrees with `c x y ≠ .gt`. -/
@[simp]
theorem toLinearOrder_le_iff (c : Comparator α) (hc : c.IsAntisymm) (x y : α) :
    @LE.le α (c.toLinearOrder hc).toLE x y ↔ c x y ≠ .gt := by rfl

/-- The strict order of `c.toLinearOrder hc` agrees with `c x y = .lt`. -/
@[simp]
theorem toLinearOrder_lt_iff (c : Comparator α) (hc : c.IsAntisymm) (x y : α) :
    @LT.lt α (c.toLinearOrder hc).toLT x y ↔ c x y = .lt := by rfl

/-- Every `LinearOrder α` canonically defines an antisymmetric `Comparator α`. -/
def ofLinearOrder (α : Type u) [LinearOrder α] : Comparator α where
  toFun := compare
  refl x := by rw [LinearOrder.compare_eq_compareOfLessAndEq]; simp [compareOfLessAndEq]
  swap x y := by
    rw [LinearOrder.compare_eq_compareOfLessAndEq, LinearOrder.compare_eq_compareOfLessAndEq]
    unfold compareOfLessAndEq
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · simp [hlt, (ne_of_lt hlt).symm, not_lt_of_gt hlt]
    · simp
    · simp [hgt, ne_of_gt hgt, not_lt_of_gt hgt]
  le_trans hxy hyz := by
    have hle : ∀ a b : α, compare a b ≠ .gt ↔ a ≤ b := fun a b => by
      rw [LinearOrder.compare_eq_compareOfLessAndEq]
      unfold compareOfLessAndEq
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · simp [hlt, le_of_lt hlt]
      · simp
      · simp [not_lt_of_gt hgt, ne_of_gt hgt, not_le_of_gt hgt]
    rw [hle] at hxy hyz ⊢
    exact _root_.le_trans hxy hyz

/-- Application of `ofLinearOrder α` is `compare`. -/
theorem ofLinearOrder_apply (α : Type u) [LinearOrder α] (x y : α) :
    ofLinearOrder α x y = compare x y := by rfl

/-- `ofLinearOrder α x y = .lt` iff `x < y`. -/
@[simp]
theorem ofLinearOrder_eq_lt_iff (α : Type u) [LinearOrder α] (x y : α) :
    ofLinearOrder α x y = .lt ↔ x < y := by
  rw [ofLinearOrder_apply, LinearOrder.compare_eq_compareOfLessAndEq]
  unfold compareOfLessAndEq
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · simp [hlt]
  · simp
  · simp [not_lt_of_gt hgt, ne_of_gt hgt]

/-- `ofLinearOrder α x y = .eq` iff `x = y`. -/
@[simp]
theorem ofLinearOrder_eq_eq_iff (α : Type u) [LinearOrder α] (x y : α) :
    ofLinearOrder α x y = .eq ↔ x = y := by
  rw [ofLinearOrder_apply, LinearOrder.compare_eq_compareOfLessAndEq]
  unfold compareOfLessAndEq
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · simp [hlt, ne_of_lt hlt]
  · simp
  · simp [not_lt_of_gt hgt, ne_of_gt hgt]

/-- `ofLinearOrder α x y = .gt` iff `y < x`. -/
@[simp]
theorem ofLinearOrder_eq_gt_iff (α : Type u) [LinearOrder α] (x y : α) :
    ofLinearOrder α x y = .gt ↔ y < x := by
  rw [gt_iff_swap_lt, ofLinearOrder_eq_lt_iff]

/-- `ofLinearOrder α x y ≠ .gt` iff `x ≤ y`. -/
theorem ofLinearOrder_ne_gt_iff (α : Type u) [LinearOrder α] (x y : α) :
    ofLinearOrder α x y ≠ .gt ↔ x ≤ y := by
  rw [ne_eq, ofLinearOrder_eq_gt_iff, not_lt]

/-- Every comparator induced by a `LinearOrder` is antisymmetric. -/
theorem ofLinearOrder_isAntisymm (α : Type u) [LinearOrder α] :
    (ofLinearOrder α).IsAntisymm := fun _ _ h => (ofLinearOrder_eq_eq_iff α _ _).mp h

/-- Round-trip identity: converting an antisymmetric comparator to a `LinearOrder` and back
recovers the original comparator. -/
theorem ofLinearOrder_toLinearOrder (c : Comparator α) (hc : c.IsAntisymm) :
    @ofLinearOrder α (c.toLinearOrder hc) = c := by ext x y; rfl

/-! ## Section 3: Lexicographic and Shortlex Products -/

/-- Lexicographic product comparator on `α × β`, built from `contraMap` and `lex`. -/
def prod (c₁ : Comparator α) (c₂ : Comparator β) : Comparator (α × β) :=
  (c₁.contraMap Prod.fst).lex (c₂.contraMap Prod.snd)

/-- Application of the product comparator `c₁.prod c₂`. -/
theorem prod_apply (c₁ : Comparator α) (c₂ : Comparator β) (p q : α × β) :
    c₁.prod c₂ p q = (c₁ p.1 q.1).then (c₂ p.2 q.2) := by rfl

/-- Exact characterization of `c₁.prod c₂ p q = .lt`. -/
theorem prod_eq_lt_iff (c₁ : Comparator α) (c₂ : Comparator β) (p q : α × β) :
    c₁.prod c₂ p q = .lt ↔ c₁ p.1 q.1 = .lt ∨ c₁ p.1 q.1 = .eq ∧ c₂ p.2 q.2 = .lt :=
  orderingThen_eq_lt_iff (c₁ p.1 q.1) (c₂ p.2 q.2)

/-- Exact characterization of `c₁.prod c₂ p q = .eq`. -/
theorem prod_eq_eq_iff (c₁ : Comparator α) (c₂ : Comparator β) (p q : α × β) :
    c₁.prod c₂ p q = .eq ↔ c₁ p.1 q.1 = .eq ∧ c₂ p.2 q.2 = .eq :=
  orderingThen_eq_eq_iff (c₁ p.1 q.1) (c₂ p.2 q.2)

/-- Reversal distributes over product comparators. -/
theorem prod_rev (c₁ : Comparator α) (c₂ : Comparator β) :
    (c₁.prod c₂).rev = c₁.rev.prod c₂.rev := by
  ext p q; exact orderingSwap_then (c₁ p.1 q.1) (c₂ p.2 q.2)

/-- The product of two antisymmetric comparators is antisymmetric. -/
theorem prod_isAntisymm {c₁ : Comparator α} {c₂ : Comparator β}
    (h₁ : c₁.IsAntisymm) (h₂ : c₂.IsAntisymm) : (c₁.prod c₂).IsAntisymm := by
  intro p q hpq
  obtain ⟨h1, h2⟩ := (prod_eq_eq_iff c₁ c₂ p q).mp hpq
  exact Prod.ext (h₁ h1) (h₂ h2)

private theorem piFin_le_trans_aux :
    ∀ {n : ℕ} (c : Fin n → Comparator α) (f g h : Fin n → α),
      orderingThenFold (List.ofFn fun i : Fin n => c i (f i) (g i)) ≠ .gt →
      orderingThenFold (List.ofFn fun i : Fin n => c i (g i) (h i)) ≠ .gt →
      orderingThenFold (List.ofFn fun i : Fin n => c i (f i) (h i)) ≠ .gt
  | 0, _, _, _, _, _, _ => by simp
  | _ + 1, c, f, g, h, hfg, hgh => by
    simp only [List.ofFn_succ, orderingThenFold_cons] at hfg hgh ⊢
    exact then_le_trans_step (c 0).le_trans (c 0).lt_of_lt_of_ne_gt (c 0).lt_of_ne_gt_of_lt
      (piFin_le_trans_aux (fun i => c i.succ) (fun i => f i.succ)
        (fun i => g i.succ) (fun i => h i.succ)) hfg hgh

/-- Finite-tuple lexicographic product comparator on `Fin n → α`, defined by folding the
coordinatewise comparisons through `orderingThenFold`. -/
def piFin {n : ℕ} (c : Fin n → Comparator α) : Comparator (Fin n → α) where
  toFun f g := orderingThenFold (List.ofFn fun i : Fin n => c i (f i) (g i))
  refl f := by
    rw [orderingThenFold_eq_eq_iff_getElem]
    intro i hi
    simp only [List.length_ofFn] at hi
    simp
  swap f g := by
    rw [orderingThenFold_swap]
    congr 1
    apply List.ext_getElem (by simp)
    intro i h1 _
    simp only [List.length_map, List.length_ofFn] at h1
    simp [List.getElem_ofFn, (c ⟨i, h1⟩).swap]
  le_trans hfg hgh := piFin_le_trans_aux c _ _ _ hfg hgh

/-- Evaluation of `piFin c` as an `orderingThenFold`. -/
theorem piFin_apply {n : ℕ} (c : Fin n → Comparator α) (f g : Fin n → α) :
    piFin c f g = orderingThenFold (List.ofFn fun i : Fin n => c i (f i) (g i)) := by rfl

/-- Exact coordinatewise characterization of `piFin c f g = .eq`. -/
theorem piFin_eq_eq_iff {n : ℕ} (c : Fin n → Comparator α) (f g : Fin n → α) :
    piFin c f g = .eq ↔ ∀ i : Fin n, c i (f i) (g i) = .eq := by
  rw [piFin_apply, orderingThenFold_eq_eq_iff_getElem]
  exact ⟨fun h i => by simpa [List.getElem_ofFn] using h i.val (by simp),
    fun h i hi => by simp only [List.length_ofFn] at hi; simpa [List.getElem_ofFn] using h ⟨i, hi⟩⟩

/-- First-differing-index characterization of `piFin c f g = .lt`. -/
theorem piFin_eq_lt_iff {n : ℕ} (c : Fin n → Comparator α) (f g : Fin n → α) :
    piFin c f g = .lt ↔
      ∃ i : Fin n, (∀ j : Fin n, j < i → c j (f j) (g j) = .eq) ∧ c i (f i) (g i) = .lt := by
  rw [piFin_apply, orderingThenFold_eq_lt_iff]
  constructor
  · rintro ⟨i, hi, hpre, hlt⟩
    simp only [List.length_ofFn] at hi
    exact ⟨⟨i, hi⟩, fun j hj => by simpa [List.getElem_ofFn] using hpre j.val hj,
      by simpa [List.getElem_ofFn] using hlt⟩
  · rintro ⟨i, hpre, hlt⟩
    exact ⟨i.val, by simp,
      fun j hj => by simpa [List.getElem_ofFn] using hpre ⟨j, Nat.lt_trans hj i.isLt⟩ hj,
      by simpa [List.getElem_ofFn] using hlt⟩

/-- First-differing-index characterization of `piFin c f g = .gt`. -/
theorem piFin_eq_gt_iff {n : ℕ} (c : Fin n → Comparator α) (f g : Fin n → α) :
    piFin c f g = .gt ↔
      ∃ i : Fin n, (∀ j : Fin n, j < i → c j (f j) (g j) = .eq) ∧ c i (f i) (g i) = .gt := by
  rw [gt_iff_swap_lt, piFin_eq_lt_iff]
  constructor <;> rintro ⟨i, hpre, h⟩ <;>
    exact ⟨i, fun j hj => (c j).eq_symm (hpre j hj),
      by first | exact ((c i).gt_iff_swap_lt _ _).mpr h | exact ((c i).gt_iff_swap_lt _ _).mp h⟩

/-- Reversal distributes coordinatewise over `piFin`. -/
theorem piFin_rev {n : ℕ} (c : Fin n → Comparator α) :
    (piFin c).rev = piFin (fun i => (c i).rev) := by
  ext f g
  rw [rev_apply, piFin_apply, piFin_apply, orderingThenFold_swap]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 _
  simp only [List.length_map, List.length_ofFn] at h1
  simp [List.getElem_ofFn, rev_apply]

/-- `piFin` preserves antisymmetry. -/
theorem piFin_isAntisymm {n : ℕ} {c : Fin n → Comparator α}
    (hc : ∀ i, (c i).IsAntisymm) : (piFin c).IsAntisymm := by
  intro f g hfg; funext i; exact hc i ((piFin_eq_eq_iff c f g).mp hfg i)

private def listLexAux (c : Comparator α) : List α → List α → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: l₁, b :: l₂ => (c a b).then (listLexAux c l₁ l₂)

private theorem listLexAux_refl (c : Comparator α) : ∀ l : List α, listLexAux c l l = .eq
  | [] => rfl
  | _ :: l => by simp [listLexAux, listLexAux_refl c l]

private theorem listLexAux_swap (c : Comparator α) :
    ∀ l₁ l₂ : List α, (listLexAux c l₁ l₂).swap = listLexAux c l₂ l₁
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | _ :: l₁, _ :: l₂ => by
    simp only [listLexAux, orderingSwap_then, c.swap, listLexAux_swap c l₁ l₂]

private theorem listLexAux_le_trans (c : Comparator α) :
    ∀ l₁ l₂ l₃ : List α,
      listLexAux c l₁ l₂ ≠ .gt → listLexAux c l₂ l₃ ≠ .gt → listLexAux c l₁ l₃ ≠ .gt
  | [], [], l₃, _, _ => by cases l₃ <;> simp [listLexAux]
  | [], _ :: _, [], _, h23 => absurd rfl h23
  | [], _ :: _, _ :: _, _, _ => by simp [listLexAux]
  | _ :: _, [], _, h12, _ => absurd rfl h12
  | _ :: _, _ :: _, [], _, h23 => absurd rfl h23
  | _ :: t₁, _ :: t₂, _ :: t₃, h12, h23 =>
    then_le_trans_step c.le_trans c.lt_of_lt_of_ne_gt c.lt_of_ne_gt_of_lt
      (listLexAux_le_trans c t₁ t₂ t₃) h12 h23

/-- Variable-length lexicographic comparator on `List α`. -/
def listLex (c : Comparator α) : Comparator (List α) where
  toFun := listLexAux c
  refl := listLexAux_refl c
  swap := listLexAux_swap c
  le_trans := listLexAux_le_trans c _ _ _

/-- Comparing two empty lists under `listLex` yields `.eq`. -/
theorem listLex_nil_nil (c : Comparator α) : c.listLex [] [] = .eq := by rfl

/-- The empty list is strictly smaller than any nonempty list under `listLex`. -/
@[simp] theorem listLex_nil_cons (c : Comparator α) (b : α) (l : List α) :
    c.listLex [] (b :: l) = .lt := by rfl

/-- Any nonempty list is strictly greater than the empty list under `listLex`. -/
@[simp] theorem listLex_cons_nil (c : Comparator α) (a : α) (l : List α) :
    c.listLex (a :: l) [] = .gt := by rfl

/-- Recursive evaluation of `listLex` on two `cons` lists. -/
@[simp] theorem listLex_cons_cons (c : Comparator α) (a b : α) (l₁ l₂ : List α) :
    c.listLex (a :: l₁) (b :: l₂) = (c a b).then (c.listLex l₁ l₂) := by rfl

/-- Exact elementwise characterization of `c.listLex l₁ l₂ = .eq`. -/
theorem listLex_eq_eq_iff (c : Comparator α) (l₁ l₂ : List α) :
    c.listLex l₁ l₂ = .eq ↔
      l₁.length = l₂.length ∧
        ∀ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length), c l₁[i] l₂[i] = .eq := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp
  | cons a t₁ ih =>
    cases l₂ with
    | nil => simp
    | cons b t₂ =>
      simp only [listLex_cons_cons, orderingThen_eq_eq_iff, ih, List.length_cons, Nat.succ_inj]
      constructor
      · rintro ⟨hab, hlen, htail⟩
        refine ⟨hlen, fun i h₁ h₂ => ?_⟩
        cases i with
        | zero => exact hab
        | succ i' => exact htail i' (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)
      · rintro ⟨hlen, hall⟩
        exact ⟨hall 0 (Nat.succ_pos _) (Nat.succ_pos _), hlen,
          fun i h₁ h₂ => hall (i + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂)⟩

/-- Exact prefix-or-first-differing-index characterization of `c.listLex l₁ l₂ = .lt`. -/
theorem listLex_eq_lt_iff (c : Comparator α) (l₁ l₂ : List α) :
    c.listLex l₁ l₂ = .lt ↔
      (∃ hlen : l₁.length < l₂.length,
        ∀ (i : ℕ) (h₁ : i < l₁.length), c l₁[i] (l₂[i]'(Nat.lt_trans h₁ hlen)) = .eq) ∨
      ∃ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length),
        (∀ (j : ℕ) (hj : j < i),
          c (l₁[j]'(Nat.lt_trans hj h₁)) (l₂[j]'(Nat.lt_trans hj h₂)) = .eq) ∧
        c l₁[i] l₂[i] = .lt := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil =>
      exact ⟨fun h => by simp at h,
        by rintro (⟨h, _⟩ | ⟨i, hi, _⟩) <;> exact absurd (by assumption) (Nat.not_lt_zero _)⟩
    | cons b t₂ =>
      exact ⟨fun _ => Or.inl ⟨Nat.succ_pos _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
        fun _ => rfl⟩
  | cons a t₁ ih =>
    cases l₂ with
    | nil =>
      exact ⟨fun h => by simp at h,
        by rintro (⟨h, _⟩ | ⟨_, _, h₂, _⟩) <;> exact absurd (by assumption) (Nat.not_lt_zero _)⟩
    | cons b t₂ =>
      simp only [listLex_cons_cons, orderingThen_eq_lt_iff, ih]
      constructor
      · rintro (hab | ⟨hab, ⟨hlen, hall⟩ | ⟨i, h₁, h₂, hpre, hlt⟩⟩)
        · exact Or.inr ⟨0, Nat.succ_pos _, Nat.succ_pos _,
            fun _ hj => absurd hj (Nat.not_lt_zero _), hab⟩
        · refine Or.inl ⟨Nat.succ_lt_succ hlen, fun i hi => ?_⟩
          cases i with
          | zero => exact hab
          | succ i' => exact hall i' (Nat.lt_of_succ_lt_succ hi)
        · refine Or.inr ⟨i + 1, Nat.succ_lt_succ h₁, Nat.succ_lt_succ h₂, fun j hj => ?_, hlt⟩
          cases j with
          | zero => exact hab
          | succ j' => exact hpre j' (Nat.lt_of_succ_lt_succ hj)
      · rintro (⟨hlen, hall⟩ | ⟨i, h₁, h₂, hpre, hlt⟩)
        · exact Or.inr ⟨hall 0 (Nat.succ_pos _), Or.inl ⟨Nat.lt_of_succ_lt_succ hlen,
            fun i hi => hall (i + 1) (Nat.succ_lt_succ hi)⟩⟩
        · cases i with
          | zero => exact Or.inl hlt
          | succ i' =>
            exact Or.inr ⟨hpre 0 (Nat.succ_pos _),
              Or.inr ⟨i', Nat.lt_of_succ_lt_succ h₁, Nat.lt_of_succ_lt_succ h₂,
                fun j hj => hpre (j + 1) (Nat.succ_lt_succ hj), hlt⟩⟩

/-- `listLex` preserves antisymmetry. -/
theorem listLex_isAntisymm {c : Comparator α} (hc : c.IsAntisymm) : c.listLex.IsAntisymm := by
  intro l₁ l₂ h
  obtain ⟨hlen, hall⟩ := (listLex_eq_eq_iff c l₁ l₂).mp h
  exact List.ext_getElem hlen (fun i h₁ h₂ => hc (hall i h₁ h₂))

/-- Shortlex comparator on `List α`, comparing list lengths first and breaking length ties
with `c.listLex`. -/
def shortlex (c : Comparator α) : Comparator (List α) :=
  ((ofLinearOrder ℕ).contraMap List.length).lex c.listLex

/-- Evaluation of `shortlex` in terms of length comparison and `listLex`. -/
theorem shortlex_apply (c : Comparator α) (l₁ l₂ : List α) :
    c.shortlex l₁ l₂ = (compare l₁.length l₂.length).then (c.listLex l₁ l₂) := by rfl

/-- On equal-length lists, `shortlex` agrees identically with `listLex`. -/
theorem shortlex_eq_listLex_of_length_eq (c : Comparator α) {l₁ l₂ : List α}
    (h : l₁.length = l₂.length) : c.shortlex l₁ l₂ = c.listLex l₁ l₂ := by
  rw [shortlex_apply, h]
  have heq : compare l₂.length l₂.length = .eq := (ofLinearOrder ℕ).refl l₂.length
  rw [heq, orderingThen_eq_left]

/-- Exact characterization of `c.shortlex l₁ l₂ = .lt`. -/
theorem shortlex_eq_lt_iff (c : Comparator α) (l₁ l₂ : List α) :
    c.shortlex l₁ l₂ = .lt ↔
      l₁.length < l₂.length ∨ l₁.length = l₂.length ∧ c.listLex l₁ l₂ = .lt := by
  change (ofLinearOrder ℕ l₁.length l₂.length).then (c.listLex l₁ l₂) = .lt ↔ _
  rw [orderingThen_eq_lt_iff, ofLinearOrder_eq_lt_iff, ofLinearOrder_eq_eq_iff]

/-- Exact characterization of `c.shortlex l₁ l₂ = .eq`. -/
theorem shortlex_eq_eq_iff (c : Comparator α) (l₁ l₂ : List α) :
    c.shortlex l₁ l₂ = .eq ↔ l₁.length = l₂.length ∧ c.listLex l₁ l₂ = .eq := by
  change (ofLinearOrder ℕ l₁.length l₂.length).then (c.listLex l₁ l₂) = .eq ↔ _
  rw [orderingThen_eq_eq_iff, ofLinearOrder_eq_eq_iff]

/-- `shortlex` preserves antisymmetry. -/
theorem shortlex_isAntisymm {c : Comparator α} (hc : c.IsAntisymm) : c.shortlex.IsAntisymm :=
  fun _ _ h => listLex_isAntisymm hc ((shortlex_eq_eq_iff c _ _).mp h).2

private def eqSetoid (c : Comparator α) : Setoid α where
  r x y := c x y = .eq
  iseqv := ⟨c.refl, fun h => c.eq_symm h, fun h1 h2 => c.eq_trans h1 h2⟩

private def quotLtRel (c : Comparator α) :
    Quotient (eqSetoid c) → Quotient (eqSetoid c) → Prop :=
  Quotient.lift₂ (fun x y => c x y = .lt) (fun _ _ _ _ hx hy => propext (by rw [c.congr_eq hx hy]))

private theorem quotLtRel_wf (c : Comparator α) (h : WellFounded c.ltRel) :
    WellFounded (quotLtRel c) := by
  refine WellFounded.intro fun q => Quotient.inductionOn q fun x => ?_
  induction x using h.induction with
  | h x ih =>
    exact Acc.intro _ fun q' hq' => Quotient.inductionOn q' (fun y hy => ih y hy) hq'

private theorem listLex_imp_quot_lex (c : Comparator α) :
    ∀ l₁ l₂ : List α, c.listLex l₁ l₂ = .lt →
      List.Lex (quotLtRel c) (l₁.map (Quotient.mk (eqSetoid c)))
        (l₂.map (Quotient.mk (eqSetoid c)))
  | [], [], h => by simp at h
  | [], _ :: _, _ => List.Lex.nil
  | _ :: _, [], h => by simp at h
  | a :: t₁, b :: t₂, h => by
    rw [listLex_cons_cons, orderingThen_eq_lt_iff] at h
    rcases h with hab | ⟨hab, htail⟩
    · exact List.Lex.rel hab
    · rw [List.map_cons, List.map_cons, Quotient.sound (s := eqSetoid c) hab]
      exact List.Lex.cons (listLex_imp_quot_lex c t₁ t₂ htail)

private theorem shortlex_imp_quot_shortlex (c : Comparator α) {l₁ l₂ : List α}
    (h : c.shortlex.ltRel l₁ l₂) :
    List.Shortlex (quotLtRel c) (l₁.map (Quotient.mk (eqSetoid c)))
      (l₂.map (Quotient.mk (eqSetoid c))) := by
  rw [ltRel_iff, shortlex_eq_lt_iff] at h
  rw [List.shortlex_def, List.length_map, List.length_map]
  rcases h with hlen | ⟨hlen, hlex⟩
  · exact Or.inl hlen
  · exact Or.inr ⟨hlen, listLex_imp_quot_lex c l₁ l₂ hlex⟩

/-- Shortlex comparison preserves well-foundedness for every comparator `c` (without
requiring `c` to be antisymmetric). -/
theorem shortlex_wellFounded (c : Comparator α) (h : WellFounded c.ltRel) :
    WellFounded c.shortlex.ltRel := by
  have hwf : WellFounded (InvImage (List.Shortlex (quotLtRel c))
      (List.map (Quotient.mk (eqSetoid c)))) :=
    @InvImage.wf (List α) (List (Quotient (eqSetoid c)))
      (List.Shortlex (quotLtRel c)) (List.map (Quotient.mk (eqSetoid c)))
      (List.Shortlex.wf (quotLtRel_wf c h))
  exact Subrelation.wf (fun {_ _} hl => shortlex_imp_quot_shortlex c hl) hwf

/-- Concrete separation between variable-length lexicographic order and shortlex order on
`List ℕ`: `[1, 0]` precedes `[2]` lexicographically but succeeds `[2]` in shortlex. -/
theorem listLex_ne_shortlex_nat :
    (ofLinearOrder ℕ).listLex [1, 0] [2] = .lt ∧
      (ofLinearOrder ℕ).shortlex [1, 0] [2] = .gt := by
  constructor <;> decide

/-! ## Section 4: Merge, Merge-Sort, and Binary-Search Partition Invariants -/

/-- A list is sorted with respect to `c` when every earlier element is not greater than
every later element. -/
def IsSorted (c : Comparator α) (l : List α) : Prop :=
  l.Pairwise (fun x y => c x y ≠ .gt)

/-- Unfolding characterization of `Comparator.IsSorted` in terms of `List.Pairwise`. -/
theorem isSorted_iff (c : Comparator α) (l : List α) :
    c.IsSorted l ↔ l.Pairwise (fun x y => c x y ≠ .gt) := by rfl

/-- The empty list is sorted. -/
@[simp] theorem isSorted_nil (c : Comparator α) : c.IsSorted [] := List.Pairwise.nil

/-- Every singleton list is sorted. -/
@[simp] theorem isSorted_singleton (c : Comparator α) (a : α) : c.IsSorted [a] :=
  List.pairwise_singleton _ a

/-- Cons characterization of `Comparator.IsSorted`. -/
theorem isSorted_cons_iff (c : Comparator α) {a : α} {l : List α} :
    c.IsSorted (a :: l) ↔ (∀ b ∈ l, c a b ≠ .gt) ∧ c.IsSorted l := List.pairwise_cons

/-- Standard stable two-way merge parameterized by a comparator `c`. -/
def merge (c : Comparator α) : List α → List α → List α
  | [], l₂ => l₂
  | l₁, [] => l₁
  | a :: l₁, b :: l₂ =>
      if c a b ≠ .gt then a :: merge c l₁ (b :: l₂)
      else b :: merge c (a :: l₁) l₂

/-- Merging an empty left list returns the right list. -/
@[simp] theorem merge_nil_left (c : Comparator α) (l : List α) : c.merge [] l = l := by
  unfold merge; rfl

/-- Merging an empty right list returns the left list. -/
@[simp] theorem merge_nil_right (c : Comparator α) (l : List α) : c.merge l [] = l := by
  cases l <;> unfold merge <;> rfl

/-- Unfolding `merge` on two nonempty lists. -/
theorem merge_cons_cons (c : Comparator α) (a b : α) (l₁ l₂ : List α) :
    c.merge (a :: l₁) (b :: l₂) =
      if c a b ≠ .gt then a :: c.merge l₁ (b :: l₂)
      else b :: c.merge (a :: l₁) l₂ := by
  conv_lhs => unfold merge

/-- Two-way merge produces a permutation of the concatenation `l₁ ++ l₂`. -/
theorem merge_perm (c : Comparator α) (l₁ l₂ : List α) :
    (c.merge l₁ l₂).Perm (l₁ ++ l₂) := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t₁ ih₁ =>
    induction l₂ with
    | nil => simp
    | cons b t₂ ih₂ =>
      rw [merge_cons_cons]
      split_ifs
      · exact (ih₁ (b :: t₂)).cons a
      · exact (ih₂.cons b).trans List.perm_middle.symm

/-- Length of a two-way merge is the sum of the input lengths. -/
theorem merge_length (c : Comparator α) (l₁ l₂ : List α) :
    (c.merge l₁ l₂).length = l₁.length + l₂.length := by
  rw [(c.merge_perm l₁ l₂).length_eq, List.length_append]

/-- Membership in a two-way merge is the union of memberships. -/
theorem mem_merge_iff (c : Comparator α) {x : α} {l₁ l₂ : List α} :
    x ∈ c.merge l₁ l₂ ↔ x ∈ l₁ ∨ x ∈ l₂ := by
  rw [(c.merge_perm l₁ l₂).mem_iff, List.mem_append]

/-- Merging two `c`-sorted lists produces a `c`-sorted list. -/
theorem merge_isSorted (c : Comparator α) {l₁ l₂ : List α}
    (h₁ : c.IsSorted l₁) (h₂ : c.IsSorted l₂) : c.IsSorted (c.merge l₁ l₂) := by
  induction l₁ generalizing l₂ with
  | nil => simpa using h₂
  | cons a t₁ ih₁ =>
    induction l₂ with
    | nil => simpa using h₁
    | cons b t₂ ih₂ =>
      rw [isSorted_cons_iff] at h₁ h₂
      rw [merge_cons_cons]
      split_ifs with hab
      · rw [isSorted_cons_iff]
        refine ⟨fun x hx => ?_, ih₁ h₁.2 ((isSorted_cons_iff c).mpr h₂)⟩
        rcases (mem_merge_iff c).mp hx with hx | hx
        · exact h₁.1 x hx
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hab
          · exact c.le_trans hab (h₂.1 x hx)
      · rw [isSorted_cons_iff]
        have hba : c b a ≠ .gt := by
          rw [(c.gt_iff_swap_lt a b).mp (Classical.byContradiction hab)]; decide
        refine ⟨fun x hx => ?_, ih₂ h₂.2⟩
        rcases (mem_merge_iff c).mp hx with hx | hx
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hba
          · exact c.le_trans hba (h₁.1 x hx)
        · exact h₂.1 x hx

/-- Top-down merge sort parameterized by a comparator `c`. -/
def mergeSort (c : Comparator α) : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: t =>
      c.merge (c.mergeSort ((a :: b :: t).take ((a :: b :: t).length / 2)))
        (c.mergeSort ((a :: b :: t).drop ((a :: b :: t).length / 2)))
termination_by l => l.length
decreasing_by
  · simp only [List.length_take, List.length_cons]; omega
  · simp only [List.length_drop, List.length_cons]; omega

/-- Merge-sorting the empty list returns the empty list. -/
@[simp] theorem mergeSort_nil (c : Comparator α) : c.mergeSort [] = [] := by
  rw [mergeSort]

/-- Merge-sorting a singleton list returns that singleton list. -/
@[simp] theorem mergeSort_singleton (c : Comparator α) (a : α) : c.mergeSort [a] = [a] := by
  rw [mergeSort]

/-- Recursive equation for `mergeSort` on a list of length at least two. -/
theorem mergeSort_cons_cons (c : Comparator α) (a b : α) (t : List α) :
    c.mergeSort (a :: b :: t) =
      c.merge (c.mergeSort ((a :: b :: t).take ((a :: b :: t).length / 2)))
        (c.mergeSort ((a :: b :: t).drop ((a :: b :: t).length / 2))) := by
  conv_lhs => rw [mergeSort]

/-- `mergeSort` produces a permutation of its input list. -/
theorem mergeSort_perm (c : Comparator α) (l : List α) : (c.mergeSort l).Perm l := by
  fun_induction mergeSort c l with
  | case1 => exact List.Perm.refl []
  | case2 a => exact List.Perm.refl [a]
  | case3 a b t ih₁ ih₂ =>
    refine (c.merge_perm _ _).trans ((ih₁.append ih₂).trans ?_)
    rw [List.take_append_drop]

/-- `mergeSort` preserves list length. -/
theorem mergeSort_length (c : Comparator α) (l : List α) :
    (c.mergeSort l).length = l.length := (c.mergeSort_perm l).length_eq

/-- `mergeSort` always returns a `c`-sorted list. -/
theorem mergeSort_isSorted (c : Comparator α) (l : List α) : c.IsSorted (c.mergeSort l) := by
  fun_induction mergeSort c l with
  | case1 => exact isSorted_nil c
  | case2 a => exact isSorted_singleton c a
  | case3 a b t ih₁ ih₂ => exact c.merge_isSorted ih₁ ih₂

private def binSearchLoop (c : Comparator α) {n : ℕ} (f : Fin n → α) (key : α)
    (lo hi : ℕ) (hhi : hi ≤ n) : ℕ :=
  if h : lo < hi then
    let mid := lo + (hi - lo) / 2
    have hmid_lt_hi : mid < hi := by omega
    have hmid_lt_n : mid < n := Nat.lt_of_lt_of_le hmid_lt_hi hhi
    if c (f ⟨mid, hmid_lt_n⟩) key = .lt then
      binSearchLoop c f key (mid + 1) hi hhi
    else
      binSearchLoop c f key lo mid (Nat.le_of_lt hmid_lt_n)
  else lo
termination_by hi - lo
decreasing_by all_goals omega

private theorem binSearchLoop_bounds (c : Comparator α) {n : ℕ} (f : Fin n → α) (key : α)
    (lo hi : ℕ) (hhi : hi ≤ n) (hle : lo ≤ hi) :
    lo ≤ binSearchLoop c f key lo hi hhi ∧ binSearchLoop c f key lo hi hhi ≤ hi := by
  fun_induction binSearchLoop c f key lo hi hhi with
  | case1 lo hi _ _ mid _ _ _ ih =>
    have ⟨_, h2⟩ := ih (by omega); exact ⟨by omega, h2⟩
  | case2 lo hi _ _ mid _ _ _ ih =>
    have ⟨h1, _⟩ := ih (by omega); exact ⟨h1, by omega⟩
  | case3 lo hi _ _ => exact ⟨Nat.le_refl lo, hle⟩

private theorem binSearchLoop_partition (c : Comparator α) {n : ℕ} (f : Fin n → α) (key : α)
    (hf : ∀ i j : Fin n, i ≤ j → c (f i) (f j) ≠ .gt)
    (lo hi : ℕ) (hhi : hi ≤ n) (hle : lo ≤ hi)
    (hlo : ∀ i : Fin n, i.val < lo → c (f i) key = .lt)
    (hhi_inv : ∀ i : Fin n, hi ≤ i.val → c (f i) key ≠ .lt) :
    (∀ i : Fin n, i.val < binSearchLoop c f key lo hi hhi → c (f i) key = .lt) ∧
      (∀ i : Fin n, binSearchLoop c f key lo hi hhi ≤ i.val → c (f i) key ≠ .lt) := by
  fun_induction binSearchLoop c f key lo hi hhi with
  | case1 lo hi _ _ mid _ hmid_lt_n hlt ih =>
    exact ih (by omega) (fun i hi_lt =>
      c.lt_of_ne_gt_of_lt (hf i ⟨mid, hmid_lt_n⟩ (Nat.le_of_lt_succ hi_lt)) hlt) hhi_inv
  | case2 lo hi _ _ mid _ hmid_lt_n hnlt ih =>
    exact ih (by omega) hlo (fun i hi_ge hcontra =>
      hnlt (c.lt_of_ne_gt_of_lt (hf ⟨mid, hmid_lt_n⟩ i hi_ge) hcontra))
  | case3 lo hi _ _ =>
    have heq : lo = hi := by omega
    rw [heq] at hlo ⊢
    exact ⟨hlo, hhi_inv⟩

/-- Lower-bound binary search on `f : Fin n → α`, returning the first index `k ≤ n` at
which `c (f k) key ≠ .lt` whenever `f` is monotone with respect to `c`. -/
def binSearch (c : Comparator α) {n : ℕ} (f : Fin n → α) (key : α) : ℕ :=
  binSearchLoop c f key 0 n (Nat.le_refl n)

/-- The index returned by `binSearch` never exceeds the array length `n`. -/
theorem binSearch_le (c : Comparator α) {n : ℕ} (f : Fin n → α) (key : α) :
    c.binSearch f key ≤ n :=
  (binSearchLoop_bounds c f key 0 n (Nat.le_refl n) (Nat.zero_le n)).2

/-- Exact binary-search partition invariant: on a `c`-monotone array `f : Fin n → α`, every
index `< c.binSearch f key` compares `.lt` against `key` and every index `≥ c.binSearch f key`
does not compare `.lt` against `key`. -/
theorem binSearch_partition (c : Comparator α) {n : ℕ} (f : Fin n → α) (key : α)
    (hf : ∀ i j : Fin n, i ≤ j → c (f i) (f j) ≠ .gt) :
    (∀ i : Fin n, i.val < c.binSearch f key → c (f i) key = .lt) ∧
      (∀ i : Fin n, c.binSearch f key ≤ i.val → c (f i) key ≠ .lt) :=
  binSearchLoop_partition c f key hf 0 n (Nat.le_refl n) (Nat.zero_le n)
    (fun i hi => absurd hi (Nat.not_lt_zero i.val))
    (fun i hi => absurd (Nat.lt_of_lt_of_le i.isLt hi) (Nat.lt_irrefl _))

/-- Uniqueness of the binary-search partition index. -/
theorem binSearch_eq_of_partition (c : Comparator α) {n : ℕ} (f : Fin n → α) (key : α)
    (hf : ∀ i j : Fin n, i ≤ j → c (f i) (f j) ≠ .gt) {k : ℕ} (hk : k ≤ n)
    (hlt : ∀ i : Fin n, i.val < k → c (f i) key = .lt)
    (hge : ∀ i : Fin n, k ≤ i.val → c (f i) key ≠ .lt) :
    c.binSearch f key = k := by
  have ⟨h1, h2⟩ := c.binSearch_partition f key hf
  have hle_n : c.binSearch f key ≤ n := c.binSearch_le f key
  rcases lt_trichotomy (c.binSearch f key) k with hlt' | heq | hgt'
  · have hb : c.binSearch f key < n := Nat.lt_of_lt_of_le hlt' hk
    exact absurd (hlt ⟨c.binSearch f key, hb⟩ hlt') (h2 ⟨c.binSearch f key, hb⟩ (Nat.le_refl _))
  · exact heq
  · have hb : k < n := Nat.lt_of_lt_of_le hgt' hle_n
    exact absurd (h1 ⟨k, hb⟩ hgt') (hge ⟨k, hb⟩ (Nat.le_refl _))

/-- Exact membership characterization for `binSearch` on a monotone array `f`. -/
theorem binSearch_eq_iff (c : Comparator α) {n : ℕ} (f : Fin n → α) (key : α)
    (hf : ∀ i j : Fin n, i ≤ j → c (f i) (f j) ≠ .gt) :
    (∃ i : Fin n, c (f i) key = .eq) ↔
      ∃ h : c.binSearch f key < n, c (f ⟨c.binSearch f key, h⟩) key = .eq := by
  have ⟨h1, h2⟩ := c.binSearch_partition f key hf
  constructor
  · rintro ⟨i, hi⟩
    have hge : c.binSearch f key ≤ i.val := by
      by_contra hlt
      push Not at hlt
      have hc : c (f i) key = .lt := h1 i hlt
      rw [hi] at hc; exact absurd hc (by decide)
    have hlt_n : c.binSearch f key < n := Nat.lt_of_le_of_lt hge i.isLt
    refine ⟨hlt_n, ?_⟩
    have hne_lt := h2 ⟨c.binSearch f key, hlt_n⟩ (Nat.le_refl _)
    have hne_gt := c.le_trans (hf ⟨c.binSearch f key, hlt_n⟩ i hge) (by rw [hi]; decide)
    cases h : c (f ⟨c.binSearch f key, hlt_n⟩) key with
    | lt => exact absurd h hne_lt
    | eq => rfl
    | gt => exact absurd h hne_gt
  · rintro ⟨h, heq⟩; exact ⟨⟨c.binSearch f key, h⟩, heq⟩

end Comparator

/-! ## Section 5: Concrete Non-Vacuity and Multi-Key Dictionary Witness -/

/-- Concrete multi-key dictionary witness simultaneously exercising `orderingLexMonoid`
non-commutativity and `orderingSwapAut`, contravariant multi-key composition (`contraMap`,
`lex`, `rev`), `listLex` vs `shortlex` separation, two-way `merge` sortedness/permutation,
and exact `binSearch` partitioning on a sorted `Fin 5 → ℕ × ℕ` dictionary. -/
private theorem orderingLexMonoid_contraMap_dictionary_witness :
    let _ := orderingLexMonoid
    let keyCmp : Comparator (ℕ × ℕ) :=
      ((Comparator.ofLinearOrder ℕ).contraMap Prod.fst).lex
        (((Comparator.ofLinearOrder ℕ).contraMap Prod.snd).rev)
    let dict : Fin 5 → ℕ × ℕ := fun i =>
      match i.val with
      | 0 => (1, 5)
      | 1 => (1, 2)
      | 2 => (2, 7)
      | 3 => (2, 3)
      | _ => (4, 0)
    (Ordering.lt * Ordering.gt ≠ Ordering.gt * Ordering.lt) ∧
    (orderingSwapAut (Ordering.lt * Ordering.gt) =
      orderingSwapAut Ordering.lt * orderingSwapAut Ordering.gt) ∧
    ((Ordering.lt * Ordering.gt).swap ≠ Ordering.gt.swap * Ordering.lt.swap) ∧
    (keyCmp (1, 5) (1, 2) = .lt ∧ keyCmp (1, 2) (2, 7) = .lt) ∧
    ((Comparator.ofLinearOrder ℕ).listLex [1, 0] [2] = .lt ∧
      (Comparator.ofLinearOrder ℕ).shortlex [1, 0] [2] = .gt) ∧
    (keyCmp.IsSorted (keyCmp.merge [(1, 5), (2, 3)] [(1, 2), (2, 7)]) ∧
      (keyCmp.merge [(1, 5), (2, 3)] [(1, 2), (2, 7)]).Perm
        [(1, 5), (2, 3), (1, 2), (2, 7)]) ∧
    (keyCmp.binSearch dict (2, 7) = 2 ∧ keyCmp.binSearch dict (2, 5) = 3 ∧
      (∀ i : Fin 5, i.val < 3 → keyCmp (dict i) (2, 5) = .lt) ∧
      (∀ i : Fin 5, 3 ≤ i.val → keyCmp (dict i) (2, 5) ≠ .lt)) := by
  let _ := orderingLexMonoid
  let keyCmp : Comparator (ℕ × ℕ) :=
    ((Comparator.ofLinearOrder ℕ).contraMap Prod.fst).lex
      (((Comparator.ofLinearOrder ℕ).contraMap Prod.snd).rev)
  let dict : Fin 5 → ℕ × ℕ := fun i =>
    match i.val with
    | 0 => (1, 5)
    | 1 => (1, 2)
    | 2 => (2, 7)
    | 3 => (2, 3)
    | _ => (4, 0)
  have hdict_mono : ∀ i j : Fin 5, i ≤ j → keyCmp (dict i) (dict j) ≠ .gt := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
  have hleft_sorted : keyCmp.IsSorted [(1, 5), (2, 3)] := by
    rw [Comparator.isSorted_cons_iff]
    refine ⟨fun x hx => ?_, Comparator.isSorted_singleton _ _⟩
    rcases List.mem_singleton.mp hx with rfl; decide
  have hright_sorted : keyCmp.IsSorted [(1, 2), (2, 7)] := by
    rw [Comparator.isSorted_cons_iff]
    refine ⟨fun x hx => ?_, Comparator.isSorted_singleton _ _⟩
    rcases List.mem_singleton.mp hx with rfl; decide
  have hbs_hit : keyCmp.binSearch dict (2, 7) = 2 := by
    apply keyCmp.binSearch_eq_of_partition dict (2, 7) hdict_mono (by omega)
    · intro i hi; fin_cases i <;> first | exact absurd hi (by decide) | decide
    · intro i hi; fin_cases i <;> first | exact absurd hi (by decide) | decide
  have hbs_miss : keyCmp.binSearch dict (2, 5) = 3 := by
    apply keyCmp.binSearch_eq_of_partition dict (2, 5) hdict_mono (by omega)
    · intro i hi; fin_cases i <;> first | exact absurd hi (by decide) | decide
    · intro i hi; fin_cases i <;> first | exact absurd hi (by decide) | decide
  have hpart := keyCmp.binSearch_partition dict (2, 5) hdict_mono
  rw [hbs_miss] at hpart
  refine ⟨by decide, rfl, by decide, ⟨by decide, by decide⟩, Comparator.listLex_ne_shortlex_nat,
    ⟨keyCmp.merge_isSorted hleft_sorted hright_sorted, keyCmp.merge_perm _ _⟩,
    ⟨hbs_hit, hbs_miss, hpart.1, hpart.2⟩⟩

end PaperLib.Order.Compare.ComparatorAlgebra
