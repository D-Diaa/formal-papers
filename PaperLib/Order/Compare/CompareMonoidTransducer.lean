module

public import Mathlib.Combinatorics.Colex
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Shortlex
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Lex
import Mathlib.Data.List.OfFn
import Mathlib.Order.Compare
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.RelClasses
import Mathlib.Order.WellFounded
import Mathlib.Tactic.FinCases

/-!
# Three-Way Comparison Monoid, Certified Transducer, Shortlex `ω`, and Colex Binomial Encoding

This module develops the algebraic theory of three-way `Ordering` composition and certified
`LinearOrder` transduction, together with canonical realizations on shortlex lists and fixed-size
colexicographic finite sets.

## Main definitions

* `lexMul`, `orderingLexMonoid`, `lexFold`: lexicographic monoid with involution on `Ordering` and
  its finite-list fold.
* `IsPseudoCompare`, `IsLinearCompare`, `lexCombine`, `lexSeqCombine`, `pullbackCompare`,
  `reverseCompare`, `prodCompare`, `listLexCompare`, `linearOrderOfLinearCompare`: three-way
  comparator combinators and certified computable `LinearOrder` transduction.
* `shortlexCompare`, `shortlexLinearOrder`, `wordsOfLength`, `shortlexBelow`, `shortlexRank`,
  `shortlexOrderIsoNat`: shortlex comparison, ranking, and order isomorphism onto `ℕ`.
* `colexCompareFinset`, `colexFinsetLinearOrder`, `colexKSubsetLinearOrder`, `combNumSys`,
  `combNumSysOrderIso`, `colexKSubsetOrderIsoNat`, `combNumSysInitSeg`: colexicographic `k`-subset
  combinatorial number system and initial segments.

## Main results

* `lexCompareMonoid_assoc_id`, `lexFold_eq_lt_iff`: monoid-with-involution laws and first
  non-equal entry characterization.
* `shortlexCompare_isWellOrder`, `shortlexRank_bijective`: shortlex well-ordering and order type
  `ω` over finite nonempty linear orders.
* `combNumSys_strictMono`, `combNumSys_bijective`, `isInitSeg_iff_combNumSys_lt`,
  `colexCompare_finset_kruskalKatonaOrder`: combinatorial number-system bijection with `ℕ` and
  Kruskal–Katona initial segment characterization.

## References

* J. B. Kruskal, *The Number of Simplices in a Complex*, in *Mathematical Optimization Techniques*,
  University of California Press, 1963, pp. 251–278, DOI: 10.1525/9780520319875-014.
* G. Katona, *A Theorem of Finite Sets*, in *Theory of Graphs* (Tihany, 1966), Academic Press,
  1968, pp. 187–207, DOI: 10.1007/978-0-8176-4842-8_27.
* B. Bollobás, *Combinatorics: Set Systems, Hypergraphs, Families of Vectors and Combinatorial
  Probability*, Cambridge University Press, 1986.
* D. E. Knuth, *The Art of Computer Programming, Volume 3: Sorting and Searching*,
  Addison-Wesley, 1997, ISBN: 0-201-89685-0.
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  ISBN: 978-1-107-60262-5.
-/

public section

namespace PaperLib.Order.Compare.Transducer

universe u v

/-! ## Section 1: Algebra of `Ordering` as Lexicographic Monoid with Involution -/

/-- Lexicographic multiplication on `Ordering`: `eq` acts as two-sided identity while `lt` and
`gt` act as left zeros, matching `Ordering.then`. -/
@[expose] def lexMul (o₁ o₂ : Ordering) : Ordering := o₁.then o₂

/-- Definitional equation for `lexMul`. -/
theorem lexMul_def (o₁ o₂ : Ordering) : lexMul o₁ o₂ = o₁.then o₂ := rfl

/-- Left identity law for `lexMul`. -/
@[simp] theorem lexMul_eq_left (o : Ordering) : lexMul .eq o = o := rfl

/-- Left-zero absorption of `.lt` under `lexMul`. -/
@[simp] theorem lexMul_lt_left (o : Ordering) : lexMul .lt o = .lt := rfl

/-- Left-zero absorption of `.gt` under `lexMul`. -/
@[simp] theorem lexMul_gt_left (o : Ordering) : lexMul .gt o = .gt := rfl

/-- Right identity law for `lexMul`. -/
@[simp] theorem lexMul_eq_right (o : Ordering) : lexMul o .eq = o := by
  cases o <;> rfl

/-- Right `.lt` yields `.lt` whenever the left operand is not `.gt`. -/
@[simp] theorem lexMul_lt_right_of_ne_gt {o : Ordering} (h : o ≠ .gt) : lexMul o .lt = .lt := by
  cases o <;> simp_all

/-- Idempotence of `lexMul`. -/
@[simp] theorem lexMul_self (o : Ordering) : lexMul o o = o := by
  cases o <;> rfl

/-- Associativity of `lexMul`. -/
theorem lexMul_assoc (o₁ o₂ o₃ : Ordering) :
    lexMul (lexMul o₁ o₂) o₃ = lexMul o₁ (lexMul o₂ o₃) := by
  cases o₁ <;> cases o₂ <;> rfl

/-- `Ordering.swap` is a homomorphism of `lexMul`. -/
@[simp] theorem lexMul_swap (o₁ o₂ : Ordering) :
    (lexMul o₁ o₂).swap = lexMul o₁.swap o₂.swap := by
  cases o₁ <;> cases o₂ <;> rfl

/-- Characterization of `lexMul o₁ o₂ = .eq`. -/
theorem lexMul_eq_eq_iff (o₁ o₂ : Ordering) :
    lexMul o₁ o₂ = .eq ↔ o₁ = .eq ∧ o₂ = .eq := by
  cases o₁ <;> cases o₂ <;> decide

/-- Characterization of `lexMul o₁ o₂ = .lt`. -/
theorem lexMul_eq_lt_iff (o₁ o₂ : Ordering) :
    lexMul o₁ o₂ = .lt ↔ o₁ = .lt ∨ (o₁ = .eq ∧ o₂ = .lt) := by
  cases o₁ <;> cases o₂ <;> decide

/-- Characterization of `lexMul o₁ o₂ = .gt`. -/
theorem lexMul_eq_gt_iff (o₁ o₂ : Ordering) :
    lexMul o₁ o₂ = .gt ↔ o₁ = .gt ∨ (o₁ = .eq ∧ o₂ = .gt) := by
  cases o₁ <;> cases o₂ <;> decide

/-- Characterization of `lexMul o₁ o₂ ≠ .gt`. -/
theorem lexMul_ne_gt_iff (o₁ o₂ : Ordering) :
    lexMul o₁ o₂ ≠ .gt ↔ o₁ = .lt ∨ (o₁ = .eq ∧ o₂ ≠ .gt) := by
  cases o₁ <;> cases o₂ <;> decide

/-- Explicit monoid structure on `Ordering` under `lexMul` with identity `Ordering.eq`. -/
@[expose, instance_reducible]
def orderingLexMonoid : Monoid Ordering where
  mul := lexMul
  one := .eq
  mul_assoc := lexMul_assoc
  one_mul := lexMul_eq_left
  mul_one := lexMul_eq_right

/-- Multiplication in `orderingLexMonoid` is `lexMul`. -/
theorem orderingLexMonoid_mul (o₁ o₂ : Ordering) :
    let := orderingLexMonoid; o₁ * o₂ = lexMul o₁ o₂ := by rfl

/-- Identity element in `orderingLexMonoid` is `Ordering.eq`. -/
theorem orderingLexMonoid_one :
    let := orderingLexMonoid; (1 : Ordering) = .eq := by rfl

/-- Master algebraic summary of `Ordering` under `lexMul` and `Ordering.swap`: associativity,
two-sided identity `Ordering.eq`, left-zero absorption for `.lt`/`.gt`, idempotence, and swap
involution laws. -/
theorem lexCompareMonoid_assoc_id :
    (∀ o₁ o₂ o₃, lexMul (lexMul o₁ o₂) o₃ = lexMul o₁ (lexMul o₂ o₃)) ∧
    (∀ o, lexMul .eq o = o) ∧
    (∀ o, lexMul o .eq = o) ∧
    (∀ o, lexMul .lt o = .lt) ∧
    (∀ o, lexMul .gt o = .gt) ∧
    (∀ o, lexMul o o = o) ∧
    (∀ o₁ o₂, (lexMul o₁ o₂).swap = lexMul o₁.swap o₂.swap) ∧
    (∀ o : Ordering, o.swap.swap = o) :=
  ⟨lexMul_assoc, lexMul_eq_left, lexMul_eq_right, lexMul_lt_left,
    lexMul_gt_left, lexMul_self, lexMul_swap, fun _ ↦ Ordering.swap_swap⟩

/-- Iterated lexicographic product over a list of `Ordering` values, returning `.eq` on `[]`. -/
@[expose] def lexFold : List Ordering → Ordering
  | [] => .eq
  | o :: os => lexMul o (lexFold os)

/-- `lexFold` of the empty list is `.eq`. -/
@[simp] theorem lexFold_nil : lexFold [] = .eq := rfl

/-- Recursive step of `lexFold` on a nonempty list. -/
@[simp] theorem lexFold_cons (o : Ordering) (os : List Ordering) :
    lexFold (o :: os) = lexMul o (lexFold os) := rfl

/-- `lexFold` of a singleton list returns its sole element. -/
theorem lexFold_singleton (o : Ordering) : lexFold [o] = o := by simp [lexFold]

/-- `lexFold` distributes over list concatenation via `lexMul`. -/
@[simp] theorem lexFold_append (os₁ os₂ : List Ordering) :
    lexFold (os₁ ++ os₂) = lexMul (lexFold os₁) (lexFold os₂) := by
  induction os₁ with
  | nil => simp
  | cons o os₁ ih => simp [ih, lexMul_assoc]

/-- `lexFold` commutes with `Ordering.swap`. -/
@[simp] theorem lexFold_swap (os : List Ordering) :
    (lexFold os).swap = lexFold (os.map Ordering.swap) := by
  induction os with
  | nil => rfl
  | cons o os ih => simp [ih]

/-- `lexFold os = .eq` iff every entry of `os` is `.eq`. -/
theorem lexFold_eq_eq_iff (os : List Ordering) :
    lexFold os = .eq ↔ ∀ o ∈ os, o = .eq := by
  induction os with
  | nil => simp
  | cons o os ih => simp [lexMul_eq_eq_iff, ih]

/-- `lexFold os = .lt` iff the first non-`.eq` entry of `os` is `.lt`. -/
theorem lexFold_eq_lt_iff (os : List Ordering) :
    lexFold os = .lt ↔
      ∃ (i : ℕ) (hi : i < os.length), os[i] = .lt ∧ ∀ j (hj : j < i), os[j] = .eq := by
  induction os with
  | nil => simp
  | cons o os ih =>
    constructor
    · intro h
      rw [lexFold_cons, lexMul_eq_lt_iff] at h
      rcases h with rfl | ⟨rfl, htail⟩
      · exact ⟨0, by simp, rfl, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
      · obtain ⟨i, hi, hit, hpre⟩ := ih.mp htail
        refine ⟨i + 1, by simp [hi], by simpa using hit, fun j hj ↦ ?_⟩
        cases j with
        | zero => rfl
        | succ j => exact hpre j (Nat.succ_lt_succ_iff.mp hj)
    · rintro ⟨i, hi, hit, hpre⟩
      cases i with
      | zero => simp only [List.getElem_cons_zero] at hit; simp [hit]
      | succ i =>
        have ho : o = .eq := hpre 0 (Nat.zero_lt_succ i)
        rw [lexFold_cons, ho, lexMul_eq_left, ih]
        exact ⟨i, Nat.succ_lt_succ_iff.mp hi, by simpa using hit,
          fun j hj ↦ hpre (j + 1) (Nat.succ_lt_succ_iff.mpr hj)⟩

/-- `lexFold os = .gt` iff the first non-`.eq` entry of `os` is `.gt`. -/
theorem lexFold_eq_gt_iff (os : List Ordering) :
    lexFold os = .gt ↔
      ∃ (i : ℕ) (hi : i < os.length), os[i] = .gt ∧ ∀ j (hj : j < i), os[j] = .eq := by
  have hswap : lexFold os = .gt ↔ lexFold (os.map Ordering.swap) = .lt := by
    rw [← lexFold_swap]; cases lexFold os <;> decide
  rw [hswap, lexFold_eq_lt_iff]
  constructor
  · rintro ⟨i, hi, hit, hpre⟩
    simp only [List.length_map] at hi
    refine ⟨i, hi, ?_, fun j hj ↦ ?_⟩
    · simp only [List.getElem_map] at hit; cases h : os[i] <;> simp_all [Ordering.swap]
    · have hj' := hpre j hj; simp only [List.getElem_map] at hj'
      cases h : os[j] <;> simp_all [Ordering.swap]
  · rintro ⟨i, hi, hit, hpre⟩
    exact ⟨i, by simpa using hi, by simp [hit, Ordering.swap],
      fun j hj ↦ by simp [hpre j hj, Ordering.swap]⟩

/-! ## Section 2: Lexicographic Comparison Combinators & Certified Transducer -/

/-- Three-way comparator axioms for a total preorder on `α`: reflexivity (`c x x = .eq`),
skew-symmetry (`(c x y).swap = c y x`), and transitivity of non-strict preference
(`c x y ≠ .gt → c y z ≠ .gt → c x z ≠ .gt`). -/
structure IsPseudoCompare {α : Type u} (c : α → α → Ordering) : Prop where
  /-- Reflexivity: comparing an element with itself yields `.eq`. -/
  refl : ∀ x : α, c x x = .eq
  /-- Skew-symmetry: swapping arguments swaps the comparison outcome. -/
  swap : ∀ x y : α, (c x y).swap = c y x
  /-- Transitivity of the non-strict relation `c x y ≠ .gt`. -/
  le_trans : ∀ {x y z : α}, c x y ≠ .gt → c y z ≠ .gt → c x z ≠ .gt

/-- Three-way comparator axioms for a strict linear order on `α`: a pseudo-comparator that
separates distinct elements (`c x y = .eq → x = y`). -/
structure IsLinearCompare {α : Type u} (c : α → α → Ordering) : Prop
    extends IsPseudoCompare c where
  /-- Separation: equality of comparison outcome implies equality of arguments. -/
  eq_of_eq : ∀ {x y : α}, c x y = .eq → x = y

namespace IsPseudoCompare

/-- Construct an `IsPseudoCompare` from skew-symmetry and non-strict transitivity alone,
since `(c x x).swap = c x x` forces `c x x = .eq`. -/
theorem of_swap_le_trans {α : Type u} {c : α → α → Ordering}
    (swap : ∀ x y : α, (c x y).swap = c y x)
    (le_trans : ∀ {x y z : α}, c x y ≠ .gt → c y z ≠ .gt → c x z ≠ .gt) :
    IsPseudoCompare c where
  refl x := by
    have h := swap x x
    cases hc : c x x with
    | lt => rw [hc] at h; exact absurd h (by decide)
    | eq => rfl
    | gt => rw [hc] at h; exact absurd h (by decide)
  swap := swap
  le_trans := le_trans

variable {α : Type u} {c : α → α → Ordering} (hc : IsPseudoCompare c)
include hc

/-- Symmetry of the `.eq` relation for a pseudo-comparator. -/
theorem eq_symm {x y : α} : c x y = .eq ↔ c y x = .eq := by
  rw [← hc.swap x y]; cases c x y <;> decide

/-- `c x y = .lt` iff `c y x = .gt`. -/
theorem lt_iff_swap_gt {x y : α} : c x y = .lt ↔ c y x = .gt := by
  rw [← hc.swap x y]; cases c x y <;> decide

/-- `c x y = .gt` iff `c y x = .lt`. -/
theorem gt_iff_swap_lt {x y : α} : c x y = .gt ↔ c y x = .lt := by
  rw [← hc.swap x y]; cases c x y <;> decide

/-- `c x y ≠ .gt` iff `c y x ≠ .lt`. -/
theorem ne_gt_iff_swap_ne_lt {x y : α} : c x y ≠ .gt ↔ c y x ≠ .lt := by
  rw [← hc.swap x y]; cases c x y <;> decide

/-- Totality of the non-strict relation `c x y ≠ .gt`. -/
theorem ne_gt_or_ne_gt (x y : α) : c x y ≠ .gt ∨ c y x ≠ .gt := by
  rw [← hc.swap x y]; cases c x y <;> decide

/-- Mixed strict-nonstrict transitivity (`<` then `≤` yields `<`). -/
theorem lt_of_lt_of_ne_gt {x y z : α} (hxy : c x y = .lt) (hyz : c y z ≠ .gt) : c x z = .lt := by
  have hle : c x z ≠ .gt := hc.le_trans (by simp [hxy]) hyz
  have hneq : c x z ≠ .eq := fun heq ↦
    hc.le_trans hyz (by simp [hc.eq_symm.mp heq]) (hc.lt_iff_swap_gt.mp hxy)
  cases h : c x z <;> simp_all

/-- Mixed nonstrict-strict transitivity (`≤` then `<` yields `<`). -/
theorem lt_of_ne_gt_of_lt {x y z : α} (hxy : c x y ≠ .gt) (hyz : c y z = .lt) : c x z = .lt := by
  have hle : c x z ≠ .gt := hc.le_trans hxy (by simp [hyz])
  have hneq : c x z ≠ .eq := fun heq ↦
    hc.le_trans (by simp [hc.eq_symm.mp heq]) hxy (hc.lt_iff_swap_gt.mp hyz)
  cases h : c x z <;> simp_all

/-- Transitivity of the strict relation `c x y = .lt`. -/
theorem lt_trans {x y z : α} (hxy : c x y = .lt) (hyz : c y z = .lt) : c x z = .lt :=
  hc.lt_of_lt_of_ne_gt hxy (by simp [hyz])

/-- Transitivity of the equivalence relation `c x y = .eq`. -/
theorem eq_trans {x y z : α} (hxy : c x y = .eq) (hyz : c y z = .eq) : c x z = .eq := by
  have h1 : c x z ≠ .gt := hc.le_trans (y := y) (by simp [hxy]) (by simp [hyz])
  have h2 : c z x ≠ .gt :=
    hc.le_trans (y := y) (by simp [hc.eq_symm.mp hyz]) (by simp [hc.eq_symm.mp hxy])
  rw [← hc.swap x z] at h2
  cases h : c x z <;> simp_all

/-- Left congruence of a pseudo-comparator with respect to `.eq`. -/
theorem congr_left {x y z : α} (hxy : c x y = .eq) : c x z = c y z := by
  have hyx : c y x = .eq := hc.eq_symm.mp hxy
  have hle1 : c x z ≠ .gt ↔ c y z ≠ .gt :=
    ⟨fun h ↦ hc.le_trans (y := x) (by simp [hyx]) h,
     fun h ↦ hc.le_trans (y := y) (by simp [hxy]) h⟩
  have hle2 : c z x ≠ .gt ↔ c z y ≠ .gt :=
    ⟨fun h ↦ hc.le_trans (y := x) h (by simp [hxy]),
     fun h ↦ hc.le_trans (y := y) h (by simp [hyx])⟩
  rw [← hc.swap x z, ← hc.swap y z] at hle2
  cases hxz : c x z <;> cases hyz : c y z <;> simp_all

/-- Right congruence of a pseudo-comparator with respect to `.eq`. -/
theorem congr_right {x y z : α} (hyz : c y z = .eq) : c x y = c x z := by
  rw [← hc.swap y x, ← hc.swap z x, hc.congr_left hyz]

end IsPseudoCompare

namespace IsLinearCompare

/-- For a linear comparator, `c x y = .eq` iff `x = y`. -/
theorem eq_iff {α : Type u} {c : α → α → Ordering} (hc : IsLinearCompare c) (x y : α) :
    c x y = .eq ↔ x = y :=
  ⟨hc.eq_of_eq, fun h ↦ h ▸ hc.refl x⟩

end IsLinearCompare

/-- The canonical `cmp` on any `LinearOrder α` satisfies `IsLinearCompare`. -/
theorem isLinearCompare_cmp (α : Type u) [LinearOrder α] :
    IsLinearCompare (cmp : α → α → Ordering) where
  refl x := cmp_self_eq_eq x
  swap x y := cmp_swap x y
  le_trans {x y z} hxy hyz := by
    rw [ne_eq, cmp_eq_gt_iff, not_lt] at hxy hyz ⊢
    exact hxy.trans hyz
  eq_of_eq {x y} h := (cmp_eq_eq_iff x y).mp h

/-- Binary lexicographic composition of two three-way comparators. -/
@[expose] def lexCombine {α : Type u} (c₁ c₂ : α → α → Ordering) (x y : α) : Ordering :=
  lexMul (c₁ x y) (c₂ x y)

/-- Unapplied definitional equation for `lexCombine`. -/
theorem lexCombine_def {α : Type u} (c₁ c₂ : α → α → Ordering) :
    lexCombine c₁ c₂ = fun x y ↦ lexMul (c₁ x y) (c₂ x y) := rfl

/-- Pointwise evaluation of `lexCombine`. -/
theorem lexCombine_apply {α : Type u} (c₁ c₂ : α → α → Ordering) (x y : α) :
    lexCombine c₁ c₂ x y = lexMul (c₁ x y) (c₂ x y) := rfl

/-- Sequential lexicographic composition of a list of three-way comparators. -/
@[expose] def lexSeqCombine {α : Type u} (cs : List (α → α → Ordering)) (x y : α) : Ordering :=
  lexFold (cs.map fun c ↦ c x y)

/-- `lexSeqCombine` of an empty list of comparators returns `.eq`. -/
@[simp] theorem lexSeqCombine_nil {α : Type u} (x y : α) :
    lexSeqCombine ([] : List (α → α → Ordering)) x y = .eq := rfl

/-- Recursive step of `lexSeqCombine` on a nonempty comparator list. -/
@[simp] theorem lexSeqCombine_cons {α : Type u} (c : α → α → Ordering)
    (cs : List (α → α → Ordering)) (x y : α) :
    lexSeqCombine (c :: cs) x y = lexMul (c x y) (lexSeqCombine cs x y) := rfl

/-- Pullback of a comparator along a map `f : α → β`. -/
@[expose] def pullbackCompare {α : Type u} {β : Type v} (f : α → β)
    (c : β → β → Ordering) (x y : α) : Ordering :=
  c (f x) (f y)

/-- Pointwise evaluation of `pullbackCompare`. -/
theorem pullbackCompare_apply {α : Type u} {β : Type v} (f : α → β)
    (c : β → β → Ordering) (x y : α) : pullbackCompare f c x y = c (f x) (f y) := rfl

/-- Order reversal of a three-way comparator. -/
@[expose] def reverseCompare {α : Type u} (c : α → α → Ordering) (x y : α) : Ordering := c y x

/-- Pointwise evaluation of `reverseCompare`. -/
theorem reverseCompare_apply {α : Type u} (c : α → α → Ordering) (x y : α) :
    reverseCompare c x y = c y x := rfl

/-- For a pseudo-comparator, `reverseCompare` agrees with `Ordering.swap`. -/
theorem reverseCompare_eq_swap {α : Type u} {c : α → α → Ordering}
    (hc : IsPseudoCompare c) (x y : α) : reverseCompare c x y = (c x y).swap :=
  (hc.swap x y).symm

/-- Product lexicographic comparator on `α × β`. -/
@[expose] def prodCompare {α : Type u} {β : Type v}
    (c₁ : α → α → Ordering) (c₂ : β → β → Ordering) (x y : α × β) : Ordering :=
  lexMul (c₁ x.1 y.1) (c₂ x.2 y.2)

/-- Pointwise evaluation of `prodCompare`. -/
theorem prodCompare_apply {α : Type u} {β : Type v}
    (c₁ : α → α → Ordering) (c₂ : β → β → Ordering) (x y : α × β) :
    prodCompare c₁ c₂ x y = lexMul (c₁ x.1 y.1) (c₂ x.2 y.2) := rfl

/-- List lexicographic comparator induced by a comparator `c` on `α`. -/
@[expose] def listLexCompare {α : Type u} (c : α → α → Ordering) : List α → List α → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: s, b :: t => lexMul (c a b) (listLexCompare c s t)

/-- Comparing two empty lists under `listLexCompare` yields `.eq`. -/
@[simp] theorem listLexCompare_nil_nil {α : Type u} (c : α → α → Ordering) :
    listLexCompare c [] [] = .eq := rfl

/-- Comparing `[]` to a nonempty list under `listLexCompare` yields `.lt`. -/
@[simp] theorem listLexCompare_nil_cons {α : Type u} (c : α → α → Ordering) (b : α)
    (t : List α) : listLexCompare c [] (b :: t) = .lt := rfl

/-- Comparing a nonempty list to `[]` under `listLexCompare` yields `.gt`. -/
@[simp] theorem listLexCompare_cons_nil {α : Type u} (c : α → α → Ordering) (a : α)
    (s : List α) : listLexCompare c (a :: s) [] = .gt := rfl

/-- Recursive step of `listLexCompare` on two nonempty lists. -/
@[simp] theorem listLexCompare_cons_cons {α : Type u} (c : α → α → Ordering) (a b : α)
    (s t : List α) :
    listLexCompare c (a :: s) (b :: t) = lexMul (c a b) (listLexCompare c s t) := rfl

/-- `lexCombine` preserves `IsPseudoCompare`. -/
theorem isPseudoCompare_lexCombine {α : Type u} {c₁ c₂ : α → α → Ordering}
    (h₁ : IsPseudoCompare c₁) (h₂ : IsPseudoCompare c₂) :
    IsPseudoCompare (lexCombine c₁ c₂) where
  refl x := by simp [lexCombine_apply, h₁.refl, h₂.refl]
  swap x y := by simp [lexCombine_apply, h₁.swap, h₂.swap]
  le_trans {x y z} hxy hyz := by
    simp only [lexCombine_apply, lexMul_ne_gt_iff] at hxy hyz ⊢
    rcases hxy with h1 | ⟨e1, h2⟩ <;> rcases hyz with h1' | ⟨e1', h2'⟩
    · exact Or.inl (h₁.lt_of_lt_of_ne_gt h1 (by simp [h1']))
    · exact Or.inl (h₁.lt_of_lt_of_ne_gt h1 (by simp [e1']))
    · exact Or.inl (h₁.lt_of_ne_gt_of_lt (by simp [e1]) h1')
    · exact Or.inr ⟨h₁.eq_trans e1 e1', h₂.le_trans h2 h2'⟩

/-- `lexCombine` yields `IsLinearCompare` when `c₁` and `c₂` jointly separate points. -/
theorem isLinearCompare_lexCombine_of_joint {α : Type u} {c₁ c₂ : α → α → Ordering}
    (h₁ : IsPseudoCompare c₁) (h₂ : IsPseudoCompare c₂)
    (hsep : ∀ x y, c₁ x y = .eq → c₂ x y = .eq → x = y) :
    IsLinearCompare (lexCombine c₁ c₂) where
  toIsPseudoCompare := isPseudoCompare_lexCombine h₁ h₂
  eq_of_eq {x y} h := by
    simp only [lexCombine_apply, lexMul_eq_eq_iff] at h
    exact hsep x y h.1 h.2

/-- `lexCombine c₁ c₂` is a linear comparator when `c₁` is a linear comparator. -/
theorem isLinearCompare_lexCombine_left {α : Type u} {c₁ c₂ : α → α → Ordering}
    (h₁ : IsLinearCompare c₁) (h₂ : IsPseudoCompare c₂) :
    IsLinearCompare (lexCombine c₁ c₂) :=
  isLinearCompare_lexCombine_of_joint h₁.toIsPseudoCompare h₂ fun _ _ he₁ _ ↦ h₁.eq_of_eq he₁

/-- `lexCombine c₁ c₂` is a linear comparator when `c₂` is a linear comparator. -/
theorem isLinearCompare_lexCombine_right {α : Type u} {c₁ c₂ : α → α → Ordering}
    (h₁ : IsPseudoCompare c₁) (h₂ : IsLinearCompare c₂) :
    IsLinearCompare (lexCombine c₁ c₂) :=
  isLinearCompare_lexCombine_of_joint h₁ h₂.toIsPseudoCompare fun _ _ _ he₂ ↦ h₂.eq_of_eq he₂

/-- The constant-`.eq` comparator is a pseudo-comparator on any type `α`. -/
theorem isPseudoCompare_const_eq (α : Type u) :
    IsPseudoCompare (fun _ _ : α ↦ Ordering.eq) where
  refl _ := rfl; swap _ _ := rfl; le_trans _ _ := by decide

/-- Sequential lexicographic composition of pseudo-comparators is a pseudo-comparator. -/
theorem isPseudoCompare_lexSeqCombine {α : Type u} (cs : List (α → α → Ordering))
    (hcs : ∀ c ∈ cs, IsPseudoCompare c) : IsPseudoCompare (lexSeqCombine cs) := by
  induction cs with
  | nil => exact isPseudoCompare_const_eq α
  | cons c cs ih =>
    have hfun : lexSeqCombine (c :: cs) = lexCombine c (lexSeqCombine cs) := rfl
    rw [hfun]
    exact isPseudoCompare_lexCombine (hcs c (by simp)) (ih fun d hd ↦ hcs d (by simp [hd]))

/-- Sequential lexicographic composition yields `IsLinearCompare` when `cs` jointly separates. -/
theorem isLinearCompare_lexSeqCombine {α : Type u} (cs : List (α → α → Ordering))
    (hcs : ∀ c ∈ cs, IsPseudoCompare c)
    (hsep : ∀ x y, (∀ c ∈ cs, c x y = .eq) → x = y) :
    IsLinearCompare (lexSeqCombine cs) where
  toIsPseudoCompare := isPseudoCompare_lexSeqCombine cs hcs
  eq_of_eq {x y} h := by
    apply hsep x y
    intro c hc
    have hfold : lexFold (cs.map fun d ↦ d x y) = .eq := h
    rw [lexFold_eq_eq_iff] at hfold
    exact hfold (c x y) (List.mem_map.mpr ⟨c, hc, rfl⟩)

/-- Pulling back a pseudo-comparator along any map preserves `IsPseudoCompare`. -/
theorem isPseudoCompare_pullback {α : Type u} {β : Type v} (f : α → β)
    {c : β → β → Ordering} (hc : IsPseudoCompare c) :
    IsPseudoCompare (pullbackCompare f c) where
  refl x := hc.refl (f x); swap x y := hc.swap (f x) (f y); le_trans := hc.le_trans

/-- Pulling back a linear comparator along an injective map preserves `IsLinearCompare`. -/
theorem isLinearCompare_pullback {α : Type u} {β : Type v} {f : α → β}
    (hf : Function.Injective f) {c : β → β → Ordering} (hc : IsLinearCompare c) :
    IsLinearCompare (pullbackCompare f c) where
  toIsPseudoCompare := isPseudoCompare_pullback f hc.toIsPseudoCompare
  eq_of_eq h := hf (hc.eq_of_eq h)

/-- Order reversal preserves `IsPseudoCompare`. -/
theorem isPseudoCompare_reverse {α : Type u} {c : α → α → Ordering}
    (hc : IsPseudoCompare c) : IsPseudoCompare (reverseCompare c) where
  refl := hc.refl; swap x y := hc.swap y x; le_trans hxy hyz := hc.le_trans hyz hxy

/-- Order reversal preserves `IsLinearCompare`. -/
theorem isLinearCompare_reverse {α : Type u} {c : α → α → Ordering}
    (hc : IsLinearCompare c) : IsLinearCompare (reverseCompare c) where
  toIsPseudoCompare := isPseudoCompare_reverse hc.toIsPseudoCompare
  eq_of_eq h := (hc.eq_of_eq h).symm

/-- Product lexicographic composition preserves `IsPseudoCompare`. -/
theorem isPseudoCompare_prod {α : Type u} {β : Type v}
    {c₁ : α → α → Ordering} {c₂ : β → β → Ordering}
    (h₁ : IsPseudoCompare c₁) (h₂ : IsPseudoCompare c₂) :
    IsPseudoCompare (prodCompare c₁ c₂) :=
  isPseudoCompare_lexCombine (isPseudoCompare_pullback Prod.fst h₁)
    (isPseudoCompare_pullback Prod.snd h₂)

/-- Product lexicographic composition preserves `IsLinearCompare`. -/
theorem isLinearCompare_prod {α : Type u} {β : Type v}
    {c₁ : α → α → Ordering} {c₂ : β → β → Ordering}
    (h₁ : IsLinearCompare c₁) (h₂ : IsLinearCompare c₂) :
    IsLinearCompare (prodCompare c₁ c₂) :=
  isLinearCompare_lexCombine_of_joint
    (isPseudoCompare_pullback Prod.fst h₁.toIsPseudoCompare)
    (isPseudoCompare_pullback Prod.snd h₂.toIsPseudoCompare)
    fun _ _ he₁ he₂ ↦ Prod.ext (h₁.eq_of_eq he₁) (h₂.eq_of_eq he₂)

private theorem listLexCompare_refl_aux {α : Type u} {c : α → α → Ordering}
    (hc : IsPseudoCompare c) (s : List α) : listLexCompare c s s = .eq := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [hc.refl, ih]

private theorem listLexCompare_swap_aux {α : Type u} {c : α → α → Ordering}
    (hc : IsPseudoCompare c) (s t : List α) :
    (listLexCompare c s t).swap = listLexCompare c t s := by
  induction s generalizing t with
  | nil => cases t <;> rfl
  | cons a s ih => cases t with | nil => rfl | cons b t => simp [hc.swap, ih]

private theorem listLexCompare_le_trans_aux {α : Type u} {c : α → α → Ordering}
    (hc : IsPseudoCompare c) :
    ∀ {s t u : List α}, listLexCompare c s t ≠ .gt →
      listLexCompare c t u ≠ .gt → listLexCompare c s u ≠ .gt
  | [], _, _, _, _ => by cases ‹List α› <;> simp
  | _ :: _, [], _, hst, _ => by simp at hst
  | _ :: _, _ :: _, [], _, htu => by simp at htu
  | a :: s, b :: t, d :: u, hst, htu => by
    simp only [listLexCompare_cons_cons, lexMul_ne_gt_iff] at hst htu ⊢
    rcases hst with hab | ⟨hab, hst'⟩ <;> rcases htu with hbd | ⟨hbd, htu'⟩
    · exact Or.inl (hc.lt_of_lt_of_ne_gt hab (by simp [hbd]))
    · exact Or.inl (hc.lt_of_lt_of_ne_gt hab (by simp [hbd]))
    · exact Or.inl (hc.lt_of_ne_gt_of_lt (by simp [hab]) hbd)
    · exact Or.inr ⟨hc.eq_trans hab hbd, listLexCompare_le_trans_aux hc hst' htu'⟩

/-- `listLexCompare` lifts `IsPseudoCompare` from `α` to `List α`. -/
theorem isPseudoCompare_listLex {α : Type u} {c : α → α → Ordering}
    (hc : IsPseudoCompare c) : IsPseudoCompare (listLexCompare c) where
  refl := listLexCompare_refl_aux hc
  swap := listLexCompare_swap_aux hc
  le_trans := listLexCompare_le_trans_aux hc

/-- `listLexCompare` lifts `IsLinearCompare` from `α` to `List α`. -/
theorem isLinearCompare_listLex {α : Type u} {c : α → α → Ordering}
    (hc : IsLinearCompare c) : IsLinearCompare (listLexCompare c) where
  toIsPseudoCompare := isPseudoCompare_listLex hc.toIsPseudoCompare
  eq_of_eq {s t} h := by
    induction s generalizing t with
    | nil => cases t with | nil => rfl | cons _ _ => simp at h
    | cons a s ih => cases t with
      | nil => simp at h
      | cons b t =>
        simp only [listLexCompare_cons_cons, lexMul_eq_eq_iff] at h
        rw [hc.eq_of_eq h.1, ih h.2]

/-- On any `LinearOrder α`, `listLexCompare cmp` matches `List.Lex (· < ·)`. -/
theorem listLexCompare_eq_lt_iff_lex {α : Type u} [LinearOrder α] (s t : List α) :
    listLexCompare cmp s t = .lt ↔ List.Lex (· < ·) s t := by
  induction s generalizing t with
  | nil => cases t <;> simp
  | cons a s ih => cases t with
    | nil => simp
    | cons b t =>
      rw [listLexCompare_cons_cons, lexMul_eq_lt_iff, cmp_eq_lt_iff, cmp_eq_eq_iff, ih]
      exact ⟨fun h ↦ h.elim List.Lex.rel fun ⟨h1, h2⟩ ↦ h1 ▸ List.Lex.cons h2,
        fun h ↦ by cases h with | rel hab => exact Or.inl hab | cons hst => exact Or.inr ⟨rfl, hst⟩⟩

/-- Certified decidable `LinearOrder` transducer: turns any comparator `c` satisfying
`IsLinearCompare` into a computable `LinearOrder` without using `Classical`. -/
@[expose, instance_reducible]
def linearOrderOfLinearCompare {α : Type u} (c : α → α → Ordering)
    (hc : IsLinearCompare c) : LinearOrder α :=
  let inst : Preorder α :=
    { le := fun x y ↦ c x y ≠ .gt
      lt := fun x y ↦ c x y = .lt
      le_refl := fun x ↦ by simp [hc.refl]
      le_trans := fun _ _ _ ↦ hc.le_trans
      lt_iff_le_not_ge := fun x y ↦ by
        have hsw := hc.swap x y
        cases h : c x y <;> simp [h] at hsw <;> simp [← hsw] }
  @linearOrderOfCompares α inst c fun a b ↦ by
    have hswap : (c a b).swap = c b a := hc.swap a b
    cases h : c a b
    · change c a b = .lt; exact h
    · change a = b; exact hc.eq_of_eq h
    · change c b a = .lt; rw [← hswap, h]; rfl

/-- Non-strict order characterization for `linearOrderOfLinearCompare`. -/
@[simp] theorem linearOrderOfLinearCompare_le_iff {α : Type u} (c : α → α → Ordering)
    (hc : IsLinearCompare c) (x y : α) :
    @LE.le α (linearOrderOfLinearCompare c hc).toLE x y ↔ c x y ≠ .gt := Iff.rfl

/-- Strict order characterization for `linearOrderOfLinearCompare`. -/
@[simp] theorem linearOrderOfLinearCompare_lt_iff {α : Type u} (c : α → α → Ordering)
    (hc : IsLinearCompare c) (x y : α) :
    @LT.lt α (linearOrderOfLinearCompare c hc).toLT x y ↔ c x y = .lt := Iff.rfl

/-- Canonical `cmp` of `linearOrderOfLinearCompare c hc` coincides with `c`. -/
@[simp] theorem linearOrderOfLinearCompare_cmp_eq {α : Type u} (c : α → α → Ordering)
    (hc : IsLinearCompare c) (x y : α) :
    @cmp α (linearOrderOfLinearCompare c hc).toLT
      (linearOrderOfLinearCompare c hc).toDecidableLT x y = c x y := by
  let := linearOrderOfLinearCompare c hc
  exact Ordering.Compares.cmp_eq (by
    have hswap : (c x y).swap = c y x := hc.swap x y
    cases h : c x y
    · exact h
    · exact hc.eq_of_eq h
    · change c y x = .lt; rw [← hswap, h]; rfl)

/-! ## Section 3: Shortlex Comparison, Well-Ordering & Order Type `ω` -/

/-- Shortlex three-way comparator on `List α`: compares lengths first, then breaks ties
lexicographically using `c`. -/
@[expose] def shortlexCompare {α : Type u} (c : α → α → Ordering) (s t : List α) : Ordering :=
  lexMul (compare s.length t.length) (listLexCompare c s t)

/-- Pointwise definitional equation for `shortlexCompare`. -/
theorem shortlexCompare_def {α : Type u} (c : α → α → Ordering) (s t : List α) :
    shortlexCompare c s t = lexMul (compare s.length t.length) (listLexCompare c s t) := rfl

private theorem compare_nat_eq_cmp (n m : ℕ) : compare n m = cmp n m := by
  change compareOfLessAndEq n m = cmpUsing (· < ·) n m
  by_cases h1 : n < m <;> by_cases h2 : m < n
  · omega
  · simp [compareOfLessAndEq, cmpUsing, h1]
  · simp [compareOfLessAndEq, cmpUsing, h1, h2, Nat.ne_of_gt h2]
  · have heq : n = m := Nat.le_antisymm (Nat.le_of_not_gt h2) (Nat.le_of_not_gt h1)
    simp [compareOfLessAndEq, cmpUsing, heq]

private theorem shortlexCompare_eq_comb {α : Type u} (c : α → α → Ordering) :
    shortlexCompare c = lexCombine (pullbackCompare List.length cmp) (listLexCompare c) := by
  funext s t
  simp [shortlexCompare, lexCombine_apply, pullbackCompare_apply, compare_nat_eq_cmp]

/-- `shortlexCompare` lifts `IsPseudoCompare` from `α` to `List α`. -/
theorem isPseudoCompare_shortlex {α : Type u} {c : α → α → Ordering}
    (hc : IsPseudoCompare c) : IsPseudoCompare (shortlexCompare c) := by
  rw [shortlexCompare_eq_comb]
  exact isPseudoCompare_lexCombine
    (isPseudoCompare_pullback List.length (isLinearCompare_cmp ℕ).toIsPseudoCompare)
    (isPseudoCompare_listLex hc)

/-- `shortlexCompare` lifts `IsLinearCompare` from `α` to `List α`. -/
theorem isLinearCompare_shortlex {α : Type u} {c : α → α → Ordering}
    (hc : IsLinearCompare c) : IsLinearCompare (shortlexCompare c) := by
  rw [shortlexCompare_eq_comb]
  exact isLinearCompare_lexCombine_right
    (isPseudoCompare_pullback List.length (isLinearCompare_cmp ℕ).toIsPseudoCompare)
    (isLinearCompare_listLex hc)

/-- On any `LinearOrder α`, `shortlexCompare cmp` agrees with `List.Shortlex (· < ·)`. -/
theorem shortlexCompare_eq_lt_iff_shortlex {α : Type u} [LinearOrder α] (s t : List α) :
    shortlexCompare cmp s t = .lt ↔ List.Shortlex (· < ·) s t := by
  rw [shortlexCompare_def, compare_nat_eq_cmp, lexMul_eq_lt_iff, cmp_eq_lt_iff, cmp_eq_eq_iff,
    listLexCompare_eq_lt_iff_lex, List.shortlex_def]

/-- Explicit decidable shortlex `LinearOrder` on `List α` (registered as a `def`, not an
orphan global instance). -/
@[expose, instance_reducible]
def shortlexLinearOrder (α : Type u) [LinearOrder α] : LinearOrder (List α) :=
  linearOrderOfLinearCompare (shortlexCompare (cmp : α → α → Ordering))
    (isLinearCompare_shortlex (isLinearCompare_cmp α))

/-- Non-strict order characterization for `shortlexLinearOrder`. -/
theorem shortlexLinearOrder_le_iff {α : Type u} [LinearOrder α] (s t : List α) :
    @LE.le (List α) (shortlexLinearOrder α).toLE s t ↔ shortlexCompare cmp s t ≠ .gt := Iff.rfl

/-- Strict order characterization for `shortlexLinearOrder`. -/
theorem shortlexLinearOrder_lt_iff {α : Type u} [LinearOrder α] (s t : List α) :
    @LT.lt (List α) (shortlexLinearOrder α).toLT s t ↔ shortlexCompare cmp s t = .lt := Iff.rfl

/-- Strict shortlex comparison on `List α` is well-founded whenever `α` has `WellFoundedLT`. -/
theorem shortlexCompare_wf (α : Type u) [LinearOrder α] [WellFoundedLT α] :
    WellFounded (fun s t : List α ↦ shortlexCompare cmp s t = .lt) := by
  have hrel : (fun s t : List α ↦ shortlexCompare cmp s t = .lt) = List.Shortlex (· < ·) :=
    funext fun s ↦ funext fun t ↦ propext (shortlexCompare_eq_lt_iff_shortlex s t)
  rw [hrel]; exact List.Shortlex.wf wellFounded_lt

/-- When `[LinearOrder α] [WellFoundedLT α]`, the strict shortlex relation
`shortlexCompare cmp s t = .lt` is a well-order on `List α`. -/
theorem shortlexCompare_isWellOrder (α : Type u) [LinearOrder α] [WellFoundedLT α] :
    IsWellOrder (List α) (fun s t ↦ shortlexCompare cmp s t = .lt) := by
  have hrel : (fun s t : List α ↦ shortlexCompare cmp s t = .lt) = List.Shortlex (· < ·) :=
    funext fun s ↦ funext fun t ↦ propext (shortlexCompare_eq_lt_iff_shortlex s t)
  rw [hrel]
  exact { trichotomous := (List.Shortlex.trichotomous (r := (· < ·))).trichotomous
          wf := List.Shortlex.wf wellFounded_lt }

/-- Finset of all words over `α` of exact length `m`. -/
def wordsOfLength (α : Type u) [Fintype α] [DecidableEq α] (m : ℕ) : Finset (List α) :=
  Finset.univ.image (List.ofFn : (Fin m → α) → List α)

/-- Membership in `wordsOfLength α m` is equivalent to having length `m`. -/
theorem mem_wordsOfLength_iff {α : Type u} [Fintype α] [DecidableEq α]
    {m : ℕ} {t : List α} : t ∈ wordsOfLength α m ↔ t.length = m := by
  simp only [wordsOfLength, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨f, hf⟩ ↦ hf ▸ List.length_ofFn,
    fun h ↦ h ▸ ⟨fun i ↦ t[i], List.ofFn_getElem⟩⟩

/-- There are `(Fintype.card α) ^ m` words of length `m` over a finite alphabet `α`. -/
theorem card_wordsOfLength (α : Type u) [Fintype α] [DecidableEq α] (m : ℕ) :
    (wordsOfLength α m).card = Fintype.card α ^ m := by
  rw [wordsOfLength, Finset.card_image_of_injective _ List.ofFn_injective, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin]

/-- Finset of all words over a finite linear order `α` strictly preceding `s` in shortlex order. -/
def shortlexBelow (α : Type u) [LinearOrder α] [Fintype α] (s : List α) : Finset (List α) :=
  ((Finset.range (s.length + 1)).biUnion (wordsOfLength α)).filter
    fun t ↦ shortlexCompare cmp t s = .lt

/-- Membership in `shortlexBelow α s` is equivalent to strictly preceding `s` in shortlex. -/
theorem mem_shortlexBelow_iff {α : Type u} [LinearOrder α] [Fintype α] {s t : List α} :
    t ∈ shortlexBelow α s ↔ shortlexCompare cmp t s = .lt := by
  simp only [shortlexBelow, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    mem_wordsOfLength_iff, and_iff_right_iff_imp]
  intro h
  refine ⟨t.length, ?_, rfl⟩
  rw [shortlexCompare_def, compare_nat_eq_cmp, lexMul_eq_lt_iff, cmp_eq_lt_iff, cmp_eq_eq_iff] at h
  omega

/-- Shortlex rank of `s : List α` as the exact number of words strictly below `s`. -/
def shortlexRank {α : Type u} [LinearOrder α] [Fintype α] (s : List α) : ℕ :=
  (shortlexBelow α s).card

/-- Definitional equation for `shortlexRank`. -/
theorem shortlexRank_def {α : Type u} [LinearOrder α] [Fintype α] (s : List α) :
    shortlexRank s = (shortlexBelow α s).card := by rfl

/-- `shortlexRank` is strictly monotone with respect to `shortlexCompare cmp`. -/
theorem shortlexRank_strictMono {α : Type u} [LinearOrder α] [Fintype α] {s₁ s₂ : List α}
    (h : shortlexCompare cmp s₁ s₂ = .lt) : shortlexRank s₁ < shortlexRank s₂ := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨s₁, mem_shortlexBelow_iff.mpr h, fun hs ↦ ?_⟩
    have h' := mem_shortlexBelow_iff.mp hs
    rw [(isLinearCompare_shortlex (isLinearCompare_cmp α)).refl s₁] at h'
    simp at h'
  · intro t ht; rw [mem_shortlexBelow_iff] at ht ⊢
    exact (isPseudoCompare_shortlex (isLinearCompare_cmp α).toIsPseudoCompare).lt_trans ht h

/-- `shortlexRank` strictly preserves and reflects `shortlexCompare cmp`. -/
theorem shortlexRank_lt_iff {α : Type u} [LinearOrder α] [Fintype α] (s₁ s₂ : List α) :
    shortlexRank s₁ < shortlexRank s₂ ↔ shortlexCompare cmp s₁ s₂ = .lt := by
  refine ⟨fun hlt ↦ ?_, shortlexRank_strictMono⟩
  have hcomp := isLinearCompare_shortlex (isLinearCompare_cmp α)
  cases h : shortlexCompare cmp s₁ s₂
  · rfl
  · have heq := hcomp.eq_of_eq h; subst heq; exact (lt_irrefl _ hlt).elim
  · exact (lt_asymm hlt (shortlexRank_strictMono (hcomp.gt_iff_swap_lt.mp h))).elim

/-- `shortlexRank` preserves and reflects the non-strict shortlex order. -/
theorem shortlexRank_le_iff {α : Type u} [LinearOrder α] [Fintype α] (s₁ s₂ : List α) :
    shortlexRank s₁ ≤ shortlexRank s₂ ↔ shortlexCompare cmp s₁ s₂ ≠ .gt := by
  have hcomp := isLinearCompare_shortlex (isLinearCompare_cmp α)
  rw [← not_lt, shortlexRank_lt_iff, hcomp.ne_gt_iff_swap_ne_lt]

private theorem shortlexRank_replicate_ge {α : Type u} [LinearOrder α] [Fintype α]
    (a₀ : α) (n : ℕ) : n ≤ shortlexRank (List.replicate n a₀) := by
  let U := (Finset.range n).biUnion (wordsOfLength α)
  have hsub : U ⊆ shortlexBelow α (List.replicate n a₀) := by
    intro t ht
    simp only [U, Finset.mem_biUnion, Finset.mem_range, mem_wordsOfLength_iff] at ht
    obtain ⟨m, hm, hlen⟩ := ht
    rw [mem_shortlexBelow_iff, shortlexCompare_def, compare_nat_eq_cmp,
      lexMul_eq_lt_iff, cmp_eq_lt_iff]
    exact Or.inl (by simpa [hlen] using hm)
  have hdisj : Set.PairwiseDisjoint (Finset.range n : Set ℕ) (wordsOfLength α) := by
    intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro t hti htj; rw [mem_wordsOfLength_iff] at hti htj; exact hij (hti.symm.trans htj)
  have hcard : U.card = ∑ m ∈ Finset.range n, (Fintype.card α) ^ m := by
    rw [Finset.card_biUnion hdisj]; exact Finset.sum_congr rfl fun m _ ↦ card_wordsOfLength α m
  calc
    n = ∑ _m ∈ Finset.range n, (1 : ℕ) := by simp
    _ ≤ ∑ m ∈ Finset.range n, (Fintype.card α) ^ m :=
      Finset.sum_le_sum fun m _ ↦ Nat.one_le_pow m (Fintype.card α) (Fintype.card_pos_iff.mpr ⟨a₀⟩)
    _ = U.card := hcard.symm
    _ ≤ shortlexRank (List.replicate n a₀) := Finset.card_le_card hsub

private theorem shortlexRank_injective (α : Type u) [LinearOrder α] [Fintype α] :
    Function.Injective (shortlexRank (α := α)) := by
  intro x y hxy
  have hcomp := isLinearCompare_shortlex (isLinearCompare_cmp α)
  cases h : shortlexCompare cmp x y
  · exact ((shortlexRank_strictMono h).ne hxy).elim
  · exact hcomp.eq_of_eq h
  · exact ((shortlexRank_strictMono (hcomp.gt_iff_swap_lt.mp h)).ne hxy.symm).elim

/-- `shortlexRank` surjects onto `ℕ` for every finite nonempty linear order `α`. -/
theorem shortlexRank_surjective (α : Type u) [LinearOrder α] [Fintype α] [Nonempty α] :
    Function.Surjective (shortlexRank (α := α)) := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have : WellFoundedLT α := Finite.to_wellFoundedLT
  have hwf := shortlexCompare_wf α
  intro n
  obtain ⟨s, hsS, hsmin⟩ := hwf.has_min {x | n ≤ shortlexRank x}
    ⟨List.replicate n a₀, shortlexRank_replicate_ge a₀ n⟩
  have himg : (shortlexBelow α s).image shortlexRank ⊆ Finset.range n := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_range]
    by_contra! hge
    exact hsmin t hge (mem_shortlexBelow_iff.mp ht)
  have hle : shortlexRank s ≤ n := calc
    shortlexRank s = ((shortlexBelow α s).image shortlexRank).card :=
      (Finset.card_image_of_injective _ (shortlexRank_injective α)).symm
    _ ≤ (Finset.range n).card := Finset.card_le_card himg
    _ = n := Finset.card_range n
  exact ⟨s, le_antisymm hle hsS⟩

/-- `shortlexRank` is a bijection `List α → ℕ` for every finite nonempty linear order `α`. -/
theorem shortlexRank_bijective (α : Type u) [LinearOrder α] [Fintype α] [Nonempty α] :
    Function.Bijective (shortlexRank (α := α)) :=
  ⟨shortlexRank_injective α, shortlexRank_surjective α⟩

/-- Explicit order isomorphism of type `ω` between `List α` (ordered by `shortlexLinearOrder α`)
and `ℕ`, for any finite nonempty linear order `α`. -/
noncomputable def shortlexOrderIsoNat (α : Type u) [LinearOrder α] [Fintype α] [Nonempty α] :
    @OrderIso (List α) ℕ (shortlexLinearOrder α).toLE inferInstance :=
  @OrderIso.ofBijective (List α) ℕ (shortlexLinearOrder α).toLE inferInstance
    (shortlexRank (α := α)) (shortlexRank_bijective α) fun s t ↦ by simp [shortlexRank_le_iff]

/-- Pointwise evaluation of `shortlexOrderIsoNat`. -/
@[simp] theorem shortlexOrderIsoNat_apply (α : Type u) [LinearOrder α] [Fintype α] [Nonempty α]
    (s : List α) : shortlexOrderIsoNat α s = shortlexRank s := by rfl

/-! ## Section 4: Colexicographic `k`-Subsets & Combinatorial Number System -/

/-- Three-way colexicographic comparator on finite sets over a linear order `α`, agreeing with
`Finset.Colex`. -/
@[expose] def colexCompareFinset {α : Type u} [LinearOrder α] (s t : Finset α) : Ordering :=
  cmp (toColex s) (toColex t)

/-- Pointwise definitional equation for `colexCompareFinset`. -/
theorem colexCompareFinset_def {α : Type u} [LinearOrder α] (s t : Finset α) :
    colexCompareFinset s t = cmp (toColex s) (toColex t) := rfl

/-- `colexCompareFinset` is a linear three-way comparator on `Finset α`. -/
theorem isLinearCompare_colexCompareFinset {α : Type u} [LinearOrder α] :
    IsLinearCompare (colexCompareFinset (α := α)) :=
  isLinearCompare_pullback toColex.injective (isLinearCompare_cmp (Colex (Finset α)))

/-- `colexCompareFinset s t = .lt` iff `toColex s < toColex t`. -/
@[simp] theorem colexCompareFinset_eq_lt_iff {α : Type u} [LinearOrder α] (s t : Finset α) :
    colexCompareFinset s t = .lt ↔ toColex s < toColex t := cmp_eq_lt_iff (toColex s) (toColex t)

/-- `colexCompareFinset s t = .eq` iff `s = t`. -/
@[simp] theorem colexCompareFinset_eq_eq_iff {α : Type u} [LinearOrder α] (s t : Finset α) :
    colexCompareFinset s t = .eq ↔ s = t := by
  rw [colexCompareFinset, cmp_eq_eq_iff, toColex_inj]

/-- `colexCompareFinset s t = .gt` iff `toColex t < toColex s`. -/
@[simp] theorem colexCompareFinset_eq_gt_iff {α : Type u} [LinearOrder α] (s t : Finset α) :
    colexCompareFinset s t = .gt ↔ toColex t < toColex s := cmp_eq_gt_iff (toColex s) (toColex t)

/-- `colexCompareFinset s t ≠ .gt` iff `toColex s ≤ toColex t`. -/
theorem colexCompareFinset_ne_gt_iff {α : Type u} [LinearOrder α] (s t : Finset α) :
    colexCompareFinset s t ≠ .gt ↔ toColex s ≤ toColex t := by
  rw [colexCompareFinset, ne_eq, cmp_eq_gt_iff, not_lt]

open scoped symmDiff in
/-- Strict colex comparison characterizes membership of the largest differing element in `t`. -/
theorem colexCompareFinset_eq_lt_iff_max'_mem {α : Type u} [LinearOrder α] (s t : Finset α) :
    colexCompareFinset s t = .lt ↔
      ∃ hst : s ≠ t, (s ∆ t).max' (Finset.symmDiff_nonempty.2 hst) ∈ t := by
  rw [colexCompareFinset_eq_lt_iff, Finset.Colex.toColex_lt_toColex_iff_max'_mem]

/-- `colexCompareFinset` agrees with `cmp` on `ℕ` via `Finset.orderIsoColex`. -/
theorem colexCompareFinset_orderIsoColex_apply (m n : ℕ) :
    colexCompareFinset (ofColex (Finset.orderIsoColex m))
      (ofColex (Finset.orderIsoColex n)) = cmp m n := by
  rw [colexCompareFinset]
  exact Ordering.Compares.cmp_eq (by
    cases h : cmp m n
    · exact Finset.orderIsoColex.lt_iff_lt.mpr ((cmp_eq_lt_iff m n).mp h)
    · exact congrArg Finset.orderIsoColex ((cmp_eq_eq_iff m n).mp h)
    · exact Finset.orderIsoColex.lt_iff_lt.mpr ((cmp_eq_gt_iff m n).mp h))

/-- Explicit decidable colexicographic `LinearOrder` on `Finset α` via `colexCompareFinset`. -/
@[expose, instance_reducible]
def colexFinsetLinearOrder (α : Type u) [LinearOrder α] : LinearOrder (Finset α) :=
  linearOrderOfLinearCompare colexCompareFinset isLinearCompare_colexCompareFinset

/-- Non-strict order characterization for `colexFinsetLinearOrder`. -/
theorem colexFinsetLinearOrder_le_iff {α : Type u} [LinearOrder α] (s t : Finset α) :
    @LE.le (Finset α) (colexFinsetLinearOrder α).toLE s t ↔ toColex s ≤ toColex t :=
  colexCompareFinset_ne_gt_iff s t

/-- Strict order characterization for `colexFinsetLinearOrder`. -/
theorem colexFinsetLinearOrder_lt_iff {α : Type u} [LinearOrder α] (s t : Finset α) :
    @LT.lt (Finset α) (colexFinsetLinearOrder α).toLT s t ↔ toColex s < toColex t :=
  colexCompareFinset_eq_lt_iff s t

/-- Explicit decidable colexicographic `LinearOrder` on `k`-element subsets of `ℕ`. -/
@[expose, instance_reducible]
def colexKSubsetLinearOrder (k : ℕ) : LinearOrder {s : Finset ℕ // s.card = k} :=
  linearOrderOfLinearCompare (pullbackCompare Subtype.val colexCompareFinset)
    (isLinearCompare_pullback Subtype.val_injective isLinearCompare_colexCompareFinset)

/-- Non-strict order characterization for `colexKSubsetLinearOrder`. -/
theorem colexKSubsetLinearOrder_le_iff (k : ℕ) (s t : {s : Finset ℕ // s.card = k}) :
    @LE.le {s : Finset ℕ // s.card = k} (colexKSubsetLinearOrder k).toLE s t ↔
      toColex s.1 ≤ toColex t.1 := by
  change (pullbackCompare Subtype.val colexCompareFinset s t ≠ .gt) ↔ toColex s.1 ≤ toColex t.1
  simp only [pullbackCompare_apply, colexCompareFinset_ne_gt_iff]

/-- Strict order characterization for `colexKSubsetLinearOrder`. -/
theorem colexKSubsetLinearOrder_lt_iff (k : ℕ) (s t : {s : Finset ℕ // s.card = k}) :
    @LT.lt {s : Finset ℕ // s.card = k} (colexKSubsetLinearOrder k).toLT s t ↔
      toColex s.1 < toColex t.1 := by
  change (pullbackCompare Subtype.val colexCompareFinset s t = .lt) ↔ toColex s.1 < toColex t.1
  simp only [pullbackCompare_apply, colexCompareFinset_eq_lt_iff]

/-- Combinatorial number-system (Macaulay / binomial) encoding of a `k`-element subset of `ℕ`:
if `s = {a₀ < a₁ < ... < a_{k-1}}`, then `combNumSys k s = ∑ i, Nat.choose a_i (i + 1)`. -/
@[expose] def combNumSys (k : ℕ) (s : {s : Finset ℕ // s.card = k}) : ℕ :=
  ∑ i : Fin k, (s.1.orderEmbOfFin s.2 i).choose (i.1 + 1)

/-- Definitional formula for `combNumSys`. -/
theorem combNumSys_eq (k : ℕ) (s : {s : Finset ℕ // s.card = k}) :
    combNumSys k s = ∑ i : Fin k, (s.1.orderEmbOfFin s.2 i).choose (i.1 + 1) := rfl

/-- Hockey-stick identity shifted to diagonal sums:
`(∑ m ∈ Finset.range (j + 1), (d + m).choose (m + 1)) + 1 = (d + j + 1).choose (j + 1)`. -/
theorem sum_range_add_choose_succ_eq (d j : ℕ) :
    (∑ m ∈ Finset.range (j + 1), (d + m).choose (m + 1)) + 1 = (d + j + 1).choose (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih, add_assoc d j 1,
      Nat.choose_succ_succ (d + (j + 1)) (j + 1)]

/-- Subtraction form of the shifted diagonal hockey-stick identity. -/
theorem sum_range_add_choose_eq_sub_one (d j : ℕ) :
    ∑ m ∈ Finset.range (j + 1), (d + m).choose (m + 1) = (d + j + 1).choose (j + 1) - 1 := by
  have h := sum_range_add_choose_succ_eq d j; omega

private theorem strictMono_fin_add_le {k : ℕ} {a : Fin k → ℕ} (ha : StrictMono a) :
    ∀ {i j : Fin k}, i ≤ j → a i + (j.1 - i.1) ≤ a j := by
  intro i j hij
  have hind : ∀ d : ℕ, (hd : i.1 + d < k) → a i + d ≤ a ⟨i.1 + d, hd⟩ := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ihd =>
      intro hd
      have hd0 : i.1 + d < k := Nat.lt_of_succ_lt hd
      have hstep : a ⟨i.1 + d, hd0⟩ < a ⟨i.1 + (d + 1), hd⟩ := ha (Fin.mk_lt_mk.mpr (by omega))
      have hprev := ihd hd0; omega
  have hfin : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin k) = j := Fin.ext (Nat.add_sub_of_le hij)
  simpa [hfin] using hind (j.1 - i.1) (by omega)

private theorem strictMono_fin_self_le {k : ℕ} {a : Fin k → ℕ} (ha : StrictMono a) (i : Fin k) :
    i.1 ≤ a i := by
  have hk : 0 < k := Fin.pos i
  have hle := strictMono_fin_add_le ha (Fin.mk_le_mk.mpr (Nat.zero_le i.1) : ⟨0, hk⟩ ≤ i)
  exact (Nat.le_add_left i.1 (a ⟨0, hk⟩)).trans (by simpa using hle)

private theorem colex_lt_orderEmbOfFin_witness {k : ℕ} {s t : {u : Finset ℕ // u.card = k}}
    (hst : toColex s.1 < toColex t.1) :
    ∃ j : Fin k,
      s.1.orderEmbOfFin s.2 j < t.1.orderEmbOfFin t.2 j ∧
      ∀ i : Fin k, j < i → s.1.orderEmbOfFin s.2 i = t.1.orderEmbOfFin t.2 i := by
  let a := s.1.orderEmbOfFin s.2
  let b := t.1.orderEmbOfFin t.2
  let diffs : Finset (Fin k) := Finset.univ.filter fun i ↦ a i ≠ b i
  have hdiffs_ne : diffs.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hab : ∀ i, a i = b i := fun i ↦ by
      by_contra hne
      have hi : i ∈ diffs := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hemp] at hi; exact Finset.notMem_empty i hi
    apply ne_of_apply_ne toColex hst.ne
    calc s.1 = Finset.image a Finset.univ := (Finset.image_orderEmbOfFin_univ s.1 s.2).symm
      _ = Finset.image b Finset.univ := by congr 1; funext i; exact hab i
      _ = t.1 := Finset.image_orderEmbOfFin_univ t.1 t.2
  let j : Fin k := diffs.max' hdiffs_ne
  have hj_ne : a j ≠ b j := (Finset.mem_filter.mp (Finset.max'_mem diffs hdiffs_ne)).2
  have hj_eq : ∀ i : Fin k, j < i → a i = b i := fun i hji ↦ by
    by_contra hne
    exact (Finset.le_max' diffs i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)).not_gt hji
  refine ⟨j, ?_, hj_eq⟩
  obtain hlt | hgt := lt_or_gt_of_ne hj_ne
  · exact hlt
  · exfalso
    have haj_not_t : a j ∉ t.1 := by
      intro hat
      rw [← Finset.image_orderEmbOfFin_univ t.1 t.2, Finset.mem_image] at hat
      obtain ⟨i, _, hi⟩ := hat
      have hji : j < i := b.strictMono.lt_iff_lt.mp (hi ▸ hgt)
      exact hji.ne (a.strictMono.injective ((hj_eq i hji).trans hi)).symm
    obtain ⟨w, hwt, hws, hw⟩ := Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt.mp hst
    have hw_lt : w < a j := by
      rw [← Finset.image_orderEmbOfFin_univ t.1 t.2, Finset.mem_image] at hwt
      obtain ⟨i, _, rfl⟩ := hwt
      have hij : i ≤ j := by
        by_contra! hji; exact hws (hj_eq i hji ▸ Finset.orderEmbOfFin_mem s.1 s.2 i)
      exact (b.monotone hij).trans_lt hgt
    exact hw_lt.not_gt (hw (a j) (Finset.orderEmbOfFin_mem s.1 s.2 j) haj_not_t)

/-- `combNumSys k` is strictly monotone from colexicographic order on `k`-subsets to `ℕ`. -/
theorem combNumSys_strictMono {k : ℕ} :
    ∀ {s t : {u : Finset ℕ // u.card = k}},
      toColex s.1 < toColex t.1 → combNumSys k s < combNumSys k t := by
  intro s t hst
  obtain ⟨j, hjlt, hjeq⟩ := colex_lt_orderEmbOfFin_witness hst
  let a := s.1.orderEmbOfFin s.2
  let b := t.1.orderEmbOfFin t.2
  let d := a j - j.1
  have hdj : d + j.1 = a j := Nat.sub_add_cancel (strictMono_fin_self_le a.strictMono j)
  have hle_prefix : ∀ i : Fin k, i ≤ j → a i ≤ d + i.1 := fun i hij ↦ by
    have := strictMono_fin_add_le a.strictMono hij; omega
  have hsplit_s : combNumSys k s =
      (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i ≤ j), (a i).choose (i.1 + 1)) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ i ≤ j), (a i).choose (i.1 + 1)) := by
    rw [combNumSys, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ i ≤ j)]
  have hsplit_t : combNumSys k t =
      (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i ≤ j), (b i).choose (i.1 + 1)) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ i ≤ j), (b i).choose (i.1 + 1)) := by
    rw [combNumSys, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ i ≤ j)]
  have htail_eq :
      (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ i ≤ j), (a i).choose (i.1 + 1)) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ i ≤ j), (b i).choose (i.1 + 1)) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hjeq i (lt_of_not_ge (Finset.mem_filter.mp hi).2)]
  have hhead_bound :
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i ≤ j), (a i).choose (i.1 + 1) ≤
        ∑ m ∈ Finset.range (j.1 + 1), (d + m).choose (m + 1) := by
    refine (Finset.sum_le_sum fun i hi ↦
      Nat.choose_le_choose _ (hle_prefix i (Finset.mem_filter.mp hi).2)).trans_eq ?_
    refine Finset.sum_nbij Fin.val (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ?_) fun _ _ ↦ rfl
    · rw [Finset.mem_range, Nat.lt_succ_iff]; exact (Finset.mem_filter.mp hi).2
    · rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff] at hm
      exact ⟨⟨m, Nat.lt_of_le_of_lt hm j.2⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩), rfl⟩
  have hhead_lt :
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i ≤ j), (a i).choose (i.1 + 1) <
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i ≤ j), (b i).choose (i.1 + 1) := by
    have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i ≤ j), (a i).choose (i.1 + 1)) + 1 ≤
        (a j + 1).choose (j.1 + 1) := calc
      _ ≤ (∑ m ∈ Finset.range (j.1 + 1), (d + m).choose (m + 1)) + 1 :=
        Nat.add_le_add_right hhead_bound 1
      _ = (d + j.1 + 1).choose (j.1 + 1) := sum_range_add_choose_succ_eq d j.1
      _ = (a j + 1).choose (j.1 + 1) := by rw [hdj]
    have h2 : (a j + 1).choose (j.1 + 1) ≤ (b j).choose (j.1 + 1) := Nat.choose_le_choose _ hjlt
    have h3 : (b j).choose (j.1 + 1) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i ≤ j), (b i).choose (i.1 + 1) :=
      Finset.single_le_sum (f := fun i : Fin k ↦ (b i).choose (i.1 + 1))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩)
    omega
  rw [hsplit_s, hsplit_t, htail_eq]
  exact Nat.add_lt_add_right hhead_lt _

/-- `combNumSys k` strictly preserves and reflects the colex order on `k`-subsets of `ℕ`. -/
theorem combNumSys_lt_iff {k : ℕ} (s t : {u : Finset ℕ // u.card = k}) :
    combNumSys k s < combNumSys k t ↔ toColex s.1 < toColex t.1 := by
  refine ⟨fun hlt ↦ ?_, combNumSys_strictMono⟩
  rcases lt_trichotomy (toColex s.1) (toColex t.1) with h | h | h
  · exact h
  · have heq : s = t := Subtype.ext (toColex.injective h); subst heq; exact (lt_irrefl _ hlt).elim
  · exact (lt_asymm hlt (combNumSys_strictMono h)).elim

/-- `combNumSys k` preserves and reflects the non-strict colex order on `k`-subsets of `ℕ`. -/
theorem combNumSys_le_iff {k : ℕ} (s t : {u : Finset ℕ // u.card = k}) :
    combNumSys k s ≤ combNumSys k t ↔ toColex s.1 ≤ toColex t.1 := by
  rw [← not_lt, ← not_lt, combNumSys_lt_iff]

/-- `combNumSys k` is injective on `k`-element subsets of `ℕ`. -/
theorem combNumSys_injective (k : ℕ) : Function.Injective (combNumSys k) := fun s t h ↦
  Subtype.ext (toColex.injective (le_antisymm
    ((combNumSys_le_iff s t).mp h.le) ((combNumSys_le_iff t s).mp h.ge)))

private theorem lt_choose_add_self (n k : ℕ) (hk : 1 ≤ k) : n < (n + k).choose k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction r with
  | zero => simp
  | succ r ih => calc
      n < (n + (r + 1)).choose (r + 1) := ih
      _ ≤ (n + (r + 1)).choose (r + 1) + (n + (r + 1)).choose (r + 2) := Nat.le_add_right _ _
      _ = (n + (r + 2)).choose (r + 2) := (Nat.choose_succ_succ (n + (r + 1)) (r + 1)).symm

private theorem exists_max_choose_le (n k : ℕ) (hk : 1 ≤ k) :
    ∃ m : ℕ, m.choose k ≤ n ∧ n < (m + 1).choose k := by
  have hex : ∃ m, n < (m + 1).choose k :=
    ⟨n + k, lt_of_lt_of_le (lt_choose_add_self n k hk) (Nat.choose_le_choose k (Nat.le_succ _))⟩
  classical
  have hspec := Nat.find_spec hex
  cases hfind : Nat.find hex with
  | zero =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact ⟨0, by simp, by simpa [hfind] using hspec⟩
  | succ m =>
    have hnot : ¬ n < (m + 1).choose k := Nat.find_min hex (hfind ▸ Nat.lt_succ_self m)
    exact ⟨m + 1, Nat.le_of_not_lt hnot, by simpa [hfind] using hspec⟩

private theorem choose_lt_choose_imp_lt {a b k : ℕ} (h : a.choose k < b.choose k) : a < b := by
  by_contra! hba; exact h.not_ge (Nat.choose_le_choose k hba)

private theorem combNumSys_insert_max {r m : ℕ} {s' : {u : Finset ℕ // u.card = r + 1}}
    (hm : ∀ x ∈ s'.1, x < m) :
    ∃ (hs : (insert m s'.1).card = r + 2),
      combNumSys (r + 2) ⟨insert m s'.1, hs⟩ = combNumSys (r + 1) s' + m.choose (r + 2) := by
  have hs : (insert m s'.1).card = r + 2 := by
    rw [Finset.card_insert_of_notMem (fun h ↦ (hm m h).ne rfl), s'.2]
  refine ⟨hs, ?_⟩
  let f : Fin (r + 2) → ℕ := Fin.snoc (s'.1.orderEmbOfFin s'.2) m
  have hf_mem : ∀ i : Fin (r + 2), f i ∈ insert m s'.1 :=
    Fin.lastCases (by simp [f]) (fun i ↦ by simp [f, Finset.orderEmbOfFin_mem])
  have hf_mono : StrictMono f := fun i j hij ↦ by
    rcases Fin.eq_or_lt_of_le (Fin.le_last j) with rfl | hj
    · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hij)
      simp only [f, Fin.snoc_castSucc, Fin.snoc_last]
      exact hm _ (Finset.orderEmbOfFin_mem s'.1 s'.2 i')
    · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hj)
      obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt (lt_trans hij hj))
      simp only [f, Fin.snoc_castSucc]
      exact (s'.1.orderEmbOfFin s'.2).strictMono (Fin.castSucc_lt_castSucc_iff.mp hij)
  rw [combNumSys, ← Finset.orderEmbOfFin_unique hs hf_mem hf_mono, Fin.sum_univ_castSucc]
  simp only [f, Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]; rfl

/-- `combNumSys k` surjects onto `ℕ` for every `1 ≤ k` via greedy binomial decomposition. -/
theorem combNumSys_surjective {k : ℕ} (hk : 1 ≤ k) : Function.Surjective (combNumSys k) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction r with
  | zero => intro n; exact ⟨⟨{n}, Finset.card_singleton n⟩, by simp [combNumSys]⟩
  | succ r ih =>
    intro n
    obtain ⟨m, hm_le, hm_gt⟩ := exists_max_choose_le n (r + 2) (by omega)
    let n' := n - m.choose (r + 2)
    have hn'_lt : n' < m.choose (r + 1) := by
      have hpas : (m + 1).choose (r + 2) = m.choose (r + 1) + m.choose (r + 2) :=
        Nat.choose_succ_succ m (r + 1)
      omega
    obtain ⟨s', hs'⟩ := ih n'
    have hm_lt : ∀ x ∈ s'.1, x < m := by
      intro x hx
      have hs'_ne : s'.1.Nonempty := Finset.card_pos.mp (by rw [s'.2]; omega)
      have hx_le : x ≤ s'.1.max' hs'_ne := Finset.le_max' s'.1 x hx
      have hlast : s'.1.orderEmbOfFin s'.2 (Fin.last r) = s'.1.max' hs'_ne := by
        convert Finset.orderEmbOfFin_last s'.2 (by omega : 0 < r + 1)
        simp
      have hterm_le : (s'.1.max' hs'_ne).choose (r + 1) ≤ combNumSys (r + 1) s' := by
        rw [combNumSys, ← hlast]
        exact Finset.single_le_sum (f := fun i : Fin (r + 1) ↦
          (s'.1.orderEmbOfFin s'.2 i).choose (i.1 + 1))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Fin.last r))
      exact lt_of_le_of_lt hx_le
        (choose_lt_choose_imp_lt (lt_of_le_of_lt (hterm_le.trans_eq hs') hn'_lt))
    obtain ⟨hs, hcomb⟩ := combNumSys_insert_max hm_lt
    exact ⟨⟨insert m s'.1, hs⟩, by rw [hcomb, hs']; exact Nat.sub_add_cancel hm_le⟩

/-- `combNumSys k` is a bijection from `k`-element subsets of `ℕ` onto `ℕ` for `1 ≤ k`. -/
theorem combNumSys_bijective {k : ℕ} (hk : 1 ≤ k) : Function.Bijective (combNumSys k) :=
  ⟨combNumSys_injective k, combNumSys_surjective hk⟩

/-- Order isomorphism induced by `combNumSys k` between `k`-element subsets of `ℕ` (ordered by
`colexKSubsetLinearOrder k`) and `ℕ`, for `1 ≤ k`. -/
noncomputable def combNumSysOrderIso (k : ℕ) (hk : 1 ≤ k) :
    @OrderIso {s : Finset ℕ // s.card = k} ℕ (colexKSubsetLinearOrder k).toLE inferInstance :=
  @OrderIso.ofBijective {s : Finset ℕ // s.card = k} ℕ
    (colexKSubsetLinearOrder k).toLE inferInstance
    (combNumSys k) (combNumSys_bijective hk) fun s t ↦ by
      simp [combNumSys_le_iff, pullbackCompare_apply]

/-- Pointwise evaluation of `combNumSysOrderIso`. -/
@[simp] theorem combNumSysOrderIso_apply (k : ℕ) (hk : 1 ≤ k) (s : {s : Finset ℕ // s.card = k}) :
    combNumSysOrderIso k hk s = combNumSys k s := by rfl

/-- Explicit `OrderIso` version directly on `{x : Colex (Finset ℕ) // (ofColex x).card = k}`
using Mathlib's `Colex` subtype order. -/
noncomputable def colexKSubsetOrderIsoNat (k : ℕ) (hk : 1 ≤ k) :
    {x : Colex (Finset ℕ) // (ofColex x).card = k} ≃o ℕ :=
  OrderIso.ofBijective (fun x ↦ combNumSys k ⟨ofColex x.1, x.2⟩)
    ((combNumSys_bijective hk).comp
      ⟨fun _ _ h ↦ Subtype.ext (ofColex.injective (congrArg Subtype.val h)),
       fun s ↦ ⟨⟨toColex s.1, s.2⟩, rfl⟩⟩)
    fun _ _ ↦ by simp [combNumSys_le_iff]

/-- Pointwise evaluation of `colexKSubsetOrderIsoNat`. -/
@[simp] theorem colexKSubsetOrderIsoNat_apply (k : ℕ) (hk : 1 ≤ k)
    (x : {x : Colex (Finset ℕ) // (ofColex x).card = k}) :
    colexKSubsetOrderIsoNat k hk x = combNumSys k ⟨ofColex x.1, x.2⟩ := by rfl

/-- The finite colex initial segment of `k`-element subsets of `ℕ` of size `m`, constructed via
`colexKSubsetOrderIsoNat`. -/
noncomputable def combNumSysInitSeg (k m : ℕ) (hk : 1 ≤ k) : Finset (Finset ℕ) :=
  (Finset.range m).image fun r ↦ ofColex ((colexKSubsetOrderIsoNat k hk).symm r).1

/-- Membership in `combNumSysInitSeg k m hk` is equivalent to having cardinality `k` and
combinatorial number-system rank strictly below `m`. -/
theorem mem_combNumSysInitSeg_iff {k m : ℕ} (hk : 1 ≤ k) (u : Finset ℕ) :
    u ∈ combNumSysInitSeg k m hk ↔ ∃ h : u.card = k, combNumSys k ⟨u, h⟩ < m := by
  simp only [combNumSysInitSeg, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨((colexKSubsetOrderIsoNat k hk).symm r).2, ?_⟩
    have hback := (colexKSubsetOrderIsoNat k hk).apply_symm_apply r
    change combNumSys k ⟨ofColex ((colexKSubsetOrderIsoNat k hk).symm r).1, _⟩ = r at hback
    simpa [hback] using hr
  · rintro ⟨h, hlt⟩
    refine ⟨combNumSys k ⟨u, h⟩, hlt, ?_⟩
    exact congrArg (fun x : {x : Colex (Finset ℕ) // (ofColex x).card = k} ↦ ofColex x.1)
      ((colexKSubsetOrderIsoNat k hk).symm_apply_apply ⟨toColex u, h⟩)

/-- `combNumSysInitSeg k m hk` has exact cardinality `m`. -/
theorem card_combNumSysInitSeg (k m : ℕ) (hk : 1 ≤ k) : (combNumSysInitSeg k m hk).card = m := by
  rw [combNumSysInitSeg, Finset.card_image_of_injective, Finset.card_range]
  intro r₁ r₂ h
  exact (colexKSubsetOrderIsoNat k hk).symm.injective (Subtype.ext (ofColex.injective h))

/-- `combNumSysInitSeg k m hk` is a `k`-uniform colexicographic initial segment. -/
theorem isInitSeg_combNumSysInitSeg (k m : ℕ) (hk : 1 ≤ k) :
    Finset.Colex.IsInitSeg (combNumSysInitSeg k m hk) k := by
  refine ⟨fun u hu ↦ ((mem_combNumSysInitSeg_iff hk u).mp hu).1, fun s t hs ⟨ht_lt, ht_card⟩ ↦ ?_⟩
  obtain ⟨hs_card, hs_lt⟩ := (mem_combNumSysInitSeg_iff hk s).mp hs
  rw [mem_combNumSysInitSeg_iff]
  exact ⟨ht_card, lt_trans ((combNumSys_lt_iff ⟨t, ht_card⟩ ⟨s, hs_card⟩).mpr ht_lt) hs_lt⟩

/-- Characterization of `Finset.Colex.IsInitSeg 𝒜 k` as `{u | combNumSys k u < 𝒜.card}`. -/
theorem isInitSeg_iff_combNumSys_lt {k : ℕ} (hk : 1 ≤ k) (𝒜 : Finset (Finset ℕ)) :
    Finset.Colex.IsInitSeg 𝒜 k ↔
      (𝒜 : Set (Finset ℕ)) = {u : Finset ℕ | ∃ h : u.card = k, combNumSys k ⟨u, h⟩ < 𝒜.card} := by
  constructor
  · intro h𝒜
    obtain rfl | hne := 𝒜.eq_empty_or_nonempty
    · simp
    · let 𝒜colex : Finset (Colex (Finset ℕ)) := 𝒜.image toColex
      obtain ⟨smax, hsmax_mem, hsmax_eq⟩ :=
        Finset.mem_image.mp (Finset.max'_mem 𝒜colex (hne.image toColex))
      have hsmax_card : smax.card = k := h𝒜.1 hsmax_mem
      let m := combNumSys k ⟨smax, hsmax_card⟩ + 1
      have h𝒜_eq : 𝒜 = combNumSysInitSeg k m hk := by
        ext u; rw [mem_combNumSysInitSeg_iff]
        constructor
        · intro hu
          have hu_card : u.card = k := h𝒜.1 hu
          refine ⟨hu_card, Nat.lt_succ_of_le ((combNumSys_le_iff ⟨u, hu_card⟩
            ⟨smax, hsmax_card⟩).mpr ?_)⟩
          have hle := Finset.le_max' 𝒜colex (toColex u) (Finset.mem_image_of_mem toColex hu)
          simpa [← hsmax_eq] using hle
        · rintro ⟨hu_card, hlt⟩
          have hle := (combNumSys_le_iff ⟨u, hu_card⟩ ⟨smax,
            hsmax_card⟩).mp (Nat.lt_succ_iff.mp hlt)
          rcases eq_or_lt_of_le hle with heq | hlt'
          · have hu_eq : u = smax := toColex.injective heq
            rw [hu_eq]; exact hsmax_mem
          · exact h𝒜.2 hsmax_mem ⟨hlt', hu_card⟩
      rw [show 𝒜.card = m by rw [h𝒜_eq, card_combNumSysInitSeg]]
      ext u; simp [h𝒜_eq, mem_combNumSysInitSeg_iff]
  · intro hset
    refine ⟨fun u hu ↦ ?_, fun s t hs ⟨ht_lt, ht_card⟩ ↦ ?_⟩
    · have hu' : u ∈ (𝒜 : Set (Finset ℕ)) := hu; rw [hset] at hu'; exact hu'.1
    · have hs' : s ∈ (𝒜 : Set (Finset ℕ)) := hs; rw [hset] at hs'
      obtain ⟨hs_card, hs_lt⟩ := hs'
      change t ∈ (𝒜 : Set (Finset ℕ)); rw [hset]
      exact ⟨ht_card, lt_trans ((combNumSys_lt_iff ⟨t, ht_card⟩ ⟨s, hs_card⟩).mpr ht_lt) hs_lt⟩

/-- Master theorem on colexicographic `k`-subsets and the combinatorial number system for
`1 ≤ k`: `combNumSys k` induces an `OrderIso` onto `ℕ`, characterizes `Finset.Colex.IsInitSeg`
in `Finset ℕ` as initial segments `{u | combNumSys k u < 𝒜.card}`, and characterizes
`Finset.Colex.initSeg` on `Finset (Fin N)` via `combNumSys k`. -/
theorem colexCompare_finset_kruskalKatonaOrder (k : ℕ) (hk : 1 ≤ k) :
    (∀ s t : {u : Finset ℕ // u.card = k},
      colexCompareFinset s.1 t.1 = .lt ↔ combNumSys k s < combNumSys k t) ∧
    Function.Bijective (combNumSys k) ∧
    (∃ e : @OrderIso {u : Finset ℕ // u.card = k} ℕ
        (colexKSubsetLinearOrder k).toLE inferInstance, ∀ s, e s = combNumSys k s) ∧
    (∀ 𝒜 : Finset (Finset ℕ), Finset.Colex.IsInitSeg 𝒜 k ↔
      (𝒜 : Set (Finset ℕ)) = {u : Finset ℕ | ∃ h : u.card = k, combNumSys k ⟨u, h⟩ < 𝒜.card}) ∧
    (∀ (N : ℕ) (s : Finset (Fin N)) (hs : s.card = k) (t : Finset (Fin N)),
      t ∈ Finset.Colex.initSeg s ↔
        ∃ ht : t.card = k,
          combNumSys k ⟨t.image Fin.val,
            (Finset.card_image_of_injective t Fin.val_injective).trans ht⟩ ≤
          combNumSys k ⟨s.image Fin.val,
            (Finset.card_image_of_injective s Fin.val_injective).trans hs⟩) := by
  refine ⟨fun s t ↦ ?_, combNumSys_bijective hk, ⟨combNumSysOrderIso k hk, fun _ ↦ rfl⟩,
    fun 𝒜 ↦ isInitSeg_iff_combNumSys_lt hk 𝒜, fun N s hs t ↦ ?_⟩
  · rw [colexCompareFinset_eq_lt_iff, combNumSys_lt_iff]
  · rw [Finset.Colex.mem_initSeg]
    constructor
    · rintro ⟨ht, hle⟩
      refine ⟨ht.symm.trans hs, ?_⟩
      rw [combNumSys_le_iff]
      exact (Finset.Colex.toColex_image_le_toColex_image Fin.val_strictMono).mpr hle
    · rintro ⟨ht, hle⟩
      refine ⟨hs.trans ht.symm, ?_⟩
      rw [combNumSys_le_iff] at hle
      exact (Finset.Colex.toColex_image_le_toColex_image Fin.val_strictMono).mp hle

/-! ## Section 5: Concrete Non-Vacuity Witnesses -/

private theorem lexMul_lexFold_witness :
    lexMul .eq .lt = .lt ∧ lexMul .gt .lt = .gt ∧
    lexFold [.eq, .eq, .lt, .gt] = .lt ∧ lexFold [.eq, .eq] = .eq := by
  simp [lexFold]

private def fin2x3Compare : (Fin 2 × Fin 3) → (Fin 2 × Fin 3) → Ordering :=
  lexSeqCombine [pullbackCompare Prod.fst cmp, pullbackCompare Prod.snd cmp]

private theorem isLinearCompare_fin2x3 : IsLinearCompare fin2x3Compare := by
  refine isLinearCompare_lexSeqCombine _ (fun c hc ↦ ?_) (fun x y h ↦ ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact isPseudoCompare_pullback Prod.fst (isLinearCompare_cmp (Fin 2)).toIsPseudoCompare
    · exact isPseudoCompare_pullback Prod.snd (isLinearCompare_cmp (Fin 3)).toIsPseudoCompare
  · have h1 := h (pullbackCompare Prod.fst cmp) (by simp)
    have h2 := h (pullbackCompare Prod.snd cmp) (by simp)
    simp only [pullbackCompare_apply, cmp_eq_eq_iff] at h1 h2
    exact Prod.ext h1 h2

@[instance_reducible]
private def fin2x3LinearOrder : LinearOrder (Fin 2 × Fin 3) :=
  linearOrderOfLinearCompare fin2x3Compare isLinearCompare_fin2x3

private theorem fin2x3_witness :
    @LT.lt (Fin 2 × Fin 3) fin2x3LinearOrder.toLT (0, 2) (1, 0) ∧
    @LT.lt (Fin 2 × Fin 3) fin2x3LinearOrder.toLT (1, 0) (1, 2) ∧
    fin2x3Compare (0, 2) (1, 0) = .lt := by
  decide

private theorem shortlexBelow_fin2_eq_filter {s : List (Fin 2)} (hs : s.length ≤ 2) :
    shortlexBelow (Fin 2) s =
      ({[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1]} : Finset (List (Fin 2))).filter
        fun t ↦ shortlexCompare cmp t s = .lt := by
  ext t
  simp only [mem_shortlexBelow_iff, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun h ↦ ⟨?_, h⟩, And.right⟩
  have hlen : t.length ≤ 2 := by
    rw [shortlexCompare_def, compare_nat_eq_cmp, lexMul_eq_lt_iff, cmp_eq_lt_iff,
      cmp_eq_eq_iff] at h
    omega
  rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · exact Or.inl rfl
  · fin_cases a <;> simp
  · fin_cases a <;> fin_cases b <;> simp
  · simp at hlen

private theorem shortlexRank_fin2_witness :
    shortlexRank ([] : List (Fin 2)) = 0 ∧
    shortlexRank ([0] : List (Fin 2)) = 1 ∧
    shortlexRank ([1] : List (Fin 2)) = 2 ∧
    shortlexRank ([0, 0] : List (Fin 2)) = 3 ∧
    shortlexCompare cmp ([1] : List (Fin 2)) [0, 0] = .lt := by
  simp only [shortlexRank, shortlexBelow_fin2_eq_filter (s := []) (by decide),
    shortlexBelow_fin2_eq_filter (s := [0]) (by decide),
    shortlexBelow_fin2_eq_filter (s := [1]) (by decide),
    shortlexBelow_fin2_eq_filter (s := [0, 0]) (by decide)]
  decide

private theorem combNumSys_pair_eq {a b : ℕ} (hab : a < b) :
    combNumSys 2 ⟨{a, b}, Finset.card_pair hab.ne⟩ = a + b.choose 2 := by
  let s : Finset ℕ := {a, b}
  have hs : s.card = 2 := Finset.card_pair hab.ne
  let f : Fin 2 → ℕ := ![a, b]
  have hf_mem : ∀ i : Fin 2, f i ∈ s := fun i ↦ by fin_cases i <;> simp [f, s]
  have hf_mono : StrictMono f := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [f]
  rw [combNumSys, ← Finset.orderEmbOfFin_unique hs hf_mem hf_mono, Fin.sum_univ_two]
  simp [f]

private theorem combNumSys_two_witness :
    combNumSys 2 ⟨{0, 1}, Finset.card_pair (by decide)⟩ = 0 ∧
    combNumSys 2 ⟨{0, 2}, Finset.card_pair (by decide)⟩ = 1 ∧
    combNumSys 2 ⟨{1, 2}, Finset.card_pair (by decide)⟩ = 2 ∧
    combNumSys 2 ⟨{0, 3}, Finset.card_pair (by decide)⟩ = 3 ∧
    colexCompareFinset ({0, 1} : Finset ℕ) {0, 2} = .lt ∧
    colexCompareFinset ({0, 2} : Finset ℕ) {1, 2} = .lt ∧
    colexCompareFinset ({1, 2} : Finset ℕ) {0, 3} = .lt := by
  have hc01 : ({0, 1} : Finset ℕ).card = 2 := Finset.card_pair (by decide)
  have hc02 : ({0, 2} : Finset ℕ).card = 2 := Finset.card_pair (by decide)
  have hc12 : ({1, 2} : Finset ℕ).card = 2 := Finset.card_pair (by decide)
  have hc03 : ({0, 3} : Finset ℕ).card = 2 := Finset.card_pair (by decide)
  have h0 : combNumSys 2 ⟨{0, 1}, hc01⟩ = 0 := by
    simpa using combNumSys_pair_eq (a := 0) (b := 1) (by decide)
  have h1 : combNumSys 2 ⟨{0, 2}, hc02⟩ = 1 := by
    simpa using combNumSys_pair_eq (a := 0) (b := 2) (by decide)
  have h2 : combNumSys 2 ⟨{1, 2}, hc12⟩ = 2 := by
    simpa using combNumSys_pair_eq (a := 1) (b := 2) (by decide)
  have h3 : combNumSys 2 ⟨{0, 3}, hc03⟩ = 3 := by
    simpa using combNumSys_pair_eq (a := 0) (b := 3) (by decide)
  refine ⟨h0, h1, h2, h3, ?_, ?_, ?_⟩
  · rw [colexCompareFinset_eq_lt_iff, ← combNumSys_lt_iff ⟨{0, 1}, hc01⟩ ⟨{0, 2}, hc02⟩, h0,
    h1]; decide
  · rw [colexCompareFinset_eq_lt_iff, ← combNumSys_lt_iff ⟨{0, 2}, hc02⟩ ⟨{1, 2}, hc12⟩, h1,
    h2]; decide
  · rw [colexCompareFinset_eq_lt_iff, ← combNumSys_lt_iff ⟨{1, 2}, hc12⟩ ⟨{0, 3}, hc03⟩, h2,
    h3]; decide

end PaperLib.Order.Compare.Transducer
