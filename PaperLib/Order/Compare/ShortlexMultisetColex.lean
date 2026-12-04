module

public import Mathlib.Combinatorics.Colex
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Shortlex
public import Mathlib.Data.Multiset.DershowitzManna
public import Mathlib.Order.PiLex
public import Mathlib.SetTheory.Ordinal.Exponential

import Mathlib.Data.List.Lex
import Mathlib.Data.Multiset.Pairwise
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Ordering.Lemmas
import Mathlib.Order.Bounds.OrderIso
import Mathlib.Order.Std
import Mathlib.Order.WellFoundedSet
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Order
import Mathlib.Tactic.Zify

/-!
# Comparison Algebras, Shortlex Well-Ordering, Dershowitz–Manna CNF, and Colex Duality

Universe-polymorphic library for `Ordering`-valued comparison algebras, shortlex termination
and ordinal order types, the Dershowitz–Manna multiset order and its Cantor normal form
isomorphism, and finite-set colexicographic/lexicographic dualities, proved under standard Lean
axioms.

## Main definitions

- `lexPairCmp`, `reverseCmp`, `lexListCmp`, `shortlexCmp`, `colexListCmp`, `revlexListCmp`:
  three-way `Ordering` comparison combinators on products and lists.
- `finsetColexCmp`, `finsetVecLexCmp`, `multisetDMCmp`: finite-set and multiset comparators.
- `linearOrderOfCmp`: canonical `LinearOrder` induced by a transitive, equality-lawful comparator.
- `DMOrder`, `cnfOrdinal`, `dmRelIsoIio`, `dmOrderIsoIio`: Dershowitz–Manna multiset order wrapper
  and Cantor normal form ordinal isomorphisms.
- `indicatorVec`, `dualIndicatorVec`: characteristic indicator vectors on `α` and `αᵒᵈ`.

## Main results

- `shortlexCompare_wellFounded_monoidMono`, `shortlex_append_left`, `shortlex_append_right`,
  `shortlexCmp_ordinalType_eq_omega0`: shortlex agreement, two-sided monoid compatibility,
  well-foundedness, and ordinal order type `ω`.
- `dershowitzManna_multisetCompare_wfStrict`, `ordinalType_isDershowitzMannaLT`,
  `ordinalType_dmOrder`: Dershowitz–Manna characterizations and ordinal order type `ω ^ typeLT X`.
- `colexVsLex_finiteSet_comparisonDuality`, `finsetColexCmp_nat_eq_lt_iff_geomSum_lt`:
  finite-set colexicographic/lexicographic dualities and radix-`n` geometric-sum evaluation.

## References

- N. Dershowitz and Z. Manna, *Proving termination with multiset orderings*, Communications of the
  ACM 22(8) (1979), 465–476, DOI: 10.1145/359138.359142.
- F. Baader and T. Nipkow, *Term Rewriting and All That*, Cambridge University Press, 1998,
  DOI: 10.1017/CBO9781139172752.
- B. Bollobás, *Combinatorics: Set Systems, Hypergraphs, Families of Vectors and Combinatorial
  Probability*, Cambridge University Press, 1986.
- T. Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, 2003,
  DOI: 10.1007/3-540-44761-X.
-/

public section

namespace PaperLib.Order.Compare.ShortlexMultiset

universe u v

/-! ### Section 1: Ordering comparison-algebra combinators and Std/LinearOrder bridges -/

section OrderingHelpers

private theorem ordering_then_swap (a b : Ordering) :
    (a.then b).swap = a.swap.then b.swap := by cases a <;> cases b <;> rfl
private theorem ordering_then_eq_lt (a b : Ordering) :
    a.then b = .lt ↔ a = .lt ∨ (a = .eq ∧ b = .lt) := by cases a <;> cases b <;> simp
private theorem ordering_then_eq_eq (a b : Ordering) :
    a.then b = .eq ↔ a = .eq ∧ b = .eq := by cases a <;> cases b <;> simp
private theorem ordering_then_isLE (a b : Ordering) :
    (a.then b).isLE = true ↔ a = .lt ∨ (a = .eq ∧ b.isLE = true) := by cases a <;> cases b <;> simp

private theorem cmp_lt_of_lt_of_isLE {α : Type u} {cmp : α → α → Ordering}
    [Std.TransCmp cmp] {a b c : α} (hab : cmp a b = .lt) (hbc : (cmp b c).isLE = true) :
    cmp a c = .lt := by
  have hba : (cmp b a).isLE ≠ true := by
    rw [Std.OrientedCmp.eq_swap (cmp := cmp) (a := b) (b := a), hab]; decide
  cases h : cmp a c with
  | lt => rfl
  | eq | gt =>
    exact (hba (Std.TransCmp.isLE_trans hbc (by
      rw [Std.OrientedCmp.eq_swap (cmp := cmp) (a := c) (b := a), h]; rfl))).elim

private theorem cmp_lt_of_isLE_of_lt {α : Type u} {cmp : α → α → Ordering}
    [Std.TransCmp cmp] {a b c : α} (hab : (cmp a b).isLE = true) (hbc : cmp b c = .lt) :
    cmp a c = .lt := by
  have hcb : (cmp c b).isLE ≠ true := by
    rw [Std.OrientedCmp.eq_swap (cmp := cmp) (a := c) (b := b), hbc]; decide
  cases h : cmp a c with
  | lt => rfl
  | eq | gt =>
    exact (hcb (Std.TransCmp.isLE_trans (by
      rw [Std.OrientedCmp.eq_swap (cmp := cmp) (a := c) (b := a), h]; rfl) hab)).elim

private theorem lawfulEqCmp_compare {α : Type u} [LinearOrder α] :
    Std.LawfulEqCmp (compare : α → α → Ordering) where
  toReflCmp := ⟨fun {_a} ↦ compare_eq_iff_eq.mpr rfl⟩
  eq_of_compare h := compare_eq_iff_eq.mp h

end OrderingHelpers

/-! #### Pairwise lexicographic & order-reversal combinators -/

/-- Lexicographic comparison combinator on product types `α × β`. -/
@[expose] def lexPairCmp {α : Type u} {β : Type v} (cmp₁ : α → α → Ordering)
    (cmp₂ : β → β → Ordering) (x y : α × β) : Ordering := (cmp₁ x.1 y.1).then (cmp₂ x.2 y.2)

/-- Unapplied definitional equation for `lexPairCmp`. -/
theorem lexPairCmp_def {α : Type u} {β : Type v} (cmp₁ : α → α → Ordering)
    (cmp₂ : β → β → Ordering) :
    lexPairCmp cmp₁ cmp₂ = fun x y ↦ (cmp₁ x.1 y.1).then (cmp₂ x.2 y.2) := rfl
/-- Pointwise evaluation of `lexPairCmp`. -/
theorem lexPairCmp_apply {α : Type u} {β : Type v} (cmp₁ : α → α → Ordering)
    (cmp₂ : β → β → Ordering) (x y : α × β) :
    lexPairCmp cmp₁ cmp₂ x y = (cmp₁ x.1 y.1).then (cmp₂ x.2 y.2) := rfl
/-- Characterization of `lexPairCmp cmp₁ cmp₂ x y = .lt`. -/
theorem lexPairCmp_eq_lt_iff {α : Type u} {β : Type v} (cmp₁ : α → α → Ordering)
    (cmp₂ : β → β → Ordering) (x y : α × β) :
    lexPairCmp cmp₁ cmp₂ x y = .lt ↔
      cmp₁ x.1 y.1 = .lt ∨ (cmp₁ x.1 y.1 = .eq ∧ cmp₂ x.2 y.2 = .lt) := ordering_then_eq_lt _ _
/-- Characterization of `lexPairCmp cmp₁ cmp₂ x y = .eq`. -/
theorem lexPairCmp_eq_eq_iff {α : Type u} {β : Type v} (cmp₁ : α → α → Ordering)
    (cmp₂ : β → β → Ordering) (x y : α × β) :
    lexPairCmp cmp₁ cmp₂ x y = .eq ↔ cmp₁ x.1 y.1 = .eq ∧ cmp₂ x.2 y.2 = .eq :=
  ordering_then_eq_eq _ _

/-- `lexPairCmp` preserves `Std.OrientedCmp`. -/
theorem orientedCmp_lexPairCmp {α : Type u} {β : Type v} (cmp₁ : α → α → Ordering)
    (cmp₂ : β → β → Ordering) [Std.OrientedCmp cmp₁] [Std.OrientedCmp cmp₂] :
    Std.OrientedCmp (lexPairCmp cmp₁ cmp₂) where
  eq_swap {a b} := by
    simp only [lexPairCmp_apply]
    rw [Std.OrientedCmp.eq_swap (cmp := cmp₁) (a := a.1) (b := b.1),
      Std.OrientedCmp.eq_swap (cmp := cmp₂) (a := a.2) (b := b.2), ← ordering_then_swap]

/-- `lexPairCmp` preserves `Std.TransCmp`. -/
theorem transCmp_lexPairCmp {α : Type u} {β : Type v} (cmp₁ : α → α → Ordering)
    (cmp₂ : β → β → Ordering) [Std.TransCmp cmp₁] [Std.TransCmp cmp₂] :
    Std.TransCmp (lexPairCmp cmp₁ cmp₂) where
  toOrientedCmp := orientedCmp_lexPairCmp cmp₁ cmp₂
  isLE_trans {_a _b _c} hab hbc := by
    simp only [lexPairCmp_apply, ordering_then_isLE] at hab hbc ⊢
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
    · exact Or.inl (Std.TransCmp.lt_trans h1 h3)
    · exact Or.inl (cmp_lt_of_lt_of_isLE h1 (by rw [h3]; rfl))
    · exact Or.inl (cmp_lt_of_isLE_of_lt (by rw [h1]; rfl) h3)
    · exact Or.inr ⟨Std.TransCmp.eq_trans h1 h3, Std.TransCmp.isLE_trans h2 h4⟩

/-- `lexPairCmp` preserves `Std.LawfulEqCmp`. -/
theorem lawfulEqCmp_lexPairCmp {α : Type u} {β : Type v} (cmp₁ : α → α → Ordering)
    (cmp₂ : β → β → Ordering) [Std.LawfulEqCmp cmp₁] [Std.LawfulEqCmp cmp₂] :
    Std.LawfulEqCmp (lexPairCmp cmp₁ cmp₂) where
  toReflCmp := ⟨fun {_a} ↦ by simp [lexPairCmp_apply, Std.ReflCmp.compare_self]⟩
  eq_of_compare h := by
    rw [lexPairCmp_eq_eq_iff] at h
    exact Prod.ext (Std.LawfulEqCmp.eq_of_compare h.1) (Std.LawfulEqCmp.eq_of_compare h.2)

/-- Dual comparator reversing the argument order of `cmp`. -/
@[expose] def reverseCmp {α : Type u} (cmp : α → α → Ordering) (x y : α) : Ordering := cmp y x

/-- Unapplied definitional equation for `reverseCmp`. -/
theorem reverseCmp_def {α : Type u} (cmp : α → α → Ordering) :
    reverseCmp cmp = fun x y ↦ cmp y x := rfl
/-- Pointwise evaluation of `reverseCmp`. -/
theorem reverseCmp_apply {α : Type u} (cmp : α → α → Ordering) (x y : α) :
    reverseCmp cmp x y = cmp y x := rfl
/-- `reverseCmp` is an involution. -/
@[simp] theorem reverseCmp_reverseCmp {α : Type u} (cmp : α → α → Ordering) :
    reverseCmp (reverseCmp cmp) = cmp := rfl
/-- For an oriented comparator, `reverseCmp` agrees with `Ordering.swap`. -/
theorem reverseCmp_eq_swap {α : Type u} (cmp : α → α → Ordering)
    [Std.OrientedCmp cmp] (x y : α) : reverseCmp cmp x y = (cmp x y).swap :=
  Std.OrientedCmp.eq_swap (cmp := cmp) (a := y) (b := x)
/-- Characterization of `reverseCmp cmp x y = .lt`. -/
@[simp] theorem reverseCmp_eq_lt_iff {α : Type u} (cmp : α → α → Ordering) (x y : α) :
    reverseCmp cmp x y = .lt ↔ cmp y x = .lt := Iff.rfl
/-- Characterization of `reverseCmp cmp x y = .eq`. -/
@[simp] theorem reverseCmp_eq_eq_iff {α : Type u} (cmp : α → α → Ordering) (x y : α) :
    reverseCmp cmp x y = .eq ↔ cmp y x = .eq := Iff.rfl

/-- `reverseCmp` preserves `Std.OrientedCmp`. -/
theorem orientedCmp_reverseCmp {α : Type u} (cmp : α → α → Ordering)
    [Std.OrientedCmp cmp] : Std.OrientedCmp (reverseCmp cmp) where
  eq_swap {a b} := Std.OrientedCmp.eq_swap (cmp := cmp) (a := b) (b := a)
/-- `reverseCmp` preserves `Std.TransCmp`. -/
theorem transCmp_reverseCmp {α : Type u} (cmp : α → α → Ordering)
    [Std.TransCmp cmp] : Std.TransCmp (reverseCmp cmp) where
  toOrientedCmp := orientedCmp_reverseCmp cmp
  isLE_trans {a b c} hab hbc := by
    simp only [reverseCmp_apply] at hab hbc ⊢
    cases hca : cmp c a with
    | lt | eq => rfl
    | gt => have hca' : (cmp c a).isLE = true := Std.TransCmp.isLE_trans hbc hab
            rw [hca] at hca'; simp at hca'
/-- `reverseCmp` preserves `Std.LawfulEqCmp`. -/
theorem lawfulEqCmp_reverseCmp {α : Type u} (cmp : α → α → Ordering)
    [Std.LawfulEqCmp cmp] : Std.LawfulEqCmp (reverseCmp cmp) where
  toReflCmp := ⟨fun {_a} ↦ Std.ReflCmp.compare_self (cmp := cmp)⟩
  eq_of_compare h := (Std.LawfulEqCmp.eq_of_compare (cmp := cmp) h).symm

/-! #### List lexicographic, shortlex, colex, and revlex combinators -/

/-- Lexicographic comparison on `List α` induced by `cmp`. -/
@[expose] def lexListCmp {α : Type u} (cmp : α → α → Ordering) : List α → List α → Ordering
  | [], [] => .eq | [], _ :: _ => .lt | _ :: _, [] => .gt
  | a :: as, b :: bs => (cmp a b).then (lexListCmp cmp as bs)

/-- Comparing two empty lists under `lexListCmp` yields `.eq`. -/
@[simp] theorem lexListCmp_nil_nil {α : Type u} (cmp : α → α → Ordering) :
    lexListCmp cmp [] [] = .eq := rfl
/-- Comparing `[]` to a nonempty list under `lexListCmp` yields `.lt`. -/
@[simp] theorem lexListCmp_nil_cons {α : Type u} (cmp : α → α → Ordering) (b : α)
    (bs : List α) : lexListCmp cmp [] (b :: bs) = .lt := rfl
/-- Comparing a nonempty list to `[]` under `lexListCmp` yields `.gt`. -/
@[simp] theorem lexListCmp_cons_nil {α : Type u} (cmp : α → α → Ordering) (a : α)
    (as : List α) : lexListCmp cmp (a :: as) [] = .gt := rfl
/-- Recursive step for `lexListCmp` on two nonempty lists. -/
@[simp] theorem lexListCmp_cons_cons {α : Type u} (cmp : α → α → Ordering) (a b : α)
    (as bs : List α) : lexListCmp cmp (a :: as) (b :: bs) = (cmp a b).then (lexListCmp cmp as bs) :=
  rfl
/-- Unapplied definitional equation for `lexListCmp`. -/
theorem lexListCmp_def {α : Type u} (cmp : α → α → Ordering) : lexListCmp cmp = fun l₁ l₂ ↦
    match l₁, l₂ with
    | [], [] => .eq | [], _ :: _ => .lt | _ :: _, [] => .gt
    | a :: as, b :: bs => (cmp a b).then (lexListCmp cmp as bs) := by
  funext l₁ l₂; cases l₁ <;> cases l₂ <;> rfl

/-- `lexListCmp` preserves `Std.OrientedCmp`. -/
theorem orientedCmp_lexListCmp {α : Type u} (cmp : α → α → Ordering)
    [Std.OrientedCmp cmp] : Std.OrientedCmp (lexListCmp cmp) where
  eq_swap {l₁ l₂} := by
    induction l₁ generalizing l₂ with
    | nil => cases l₂ <;> rfl
    | cons a as ih => cases l₂ with
      | nil => rfl
      | cons b bs => simp only [lexListCmp_cons_cons]
                     rw [Std.OrientedCmp.eq_swap (cmp := cmp) (a := a) (b := b), ih,
                       ← ordering_then_swap]

/-- `lexListCmp` preserves `Std.TransCmp`. -/
theorem transCmp_lexListCmp {α : Type u} (cmp : α → α → Ordering)
    [Std.TransCmp cmp] : Std.TransCmp (lexListCmp cmp) where
  toOrientedCmp := orientedCmp_lexListCmp cmp
  isLE_trans {l₁ l₂ l₃} h₁₂ h₂₃ := by
    induction l₁ generalizing l₂ l₃ with
    | nil => cases l₃ <;> rfl
    | cons a as ih => cases l₂ with
      | nil => simp at h₁₂
      | cons b bs => cases l₃ with
        | nil => simp at h₂₃
        | cons c cs =>
          simp only [lexListCmp_cons_cons, ordering_then_isLE] at h₁₂ h₂₃ ⊢
          rcases h₁₂ with h₁ | ⟨h₁, h₂⟩ <;> rcases h₂₃ with h₃ | ⟨h₃, h₄⟩
          · exact Or.inl (Std.TransCmp.lt_trans h₁ h₃)
          · exact Or.inl (cmp_lt_of_lt_of_isLE h₁ (by rw [h₃]; rfl))
          · exact Or.inl (cmp_lt_of_isLE_of_lt (by rw [h₁]; rfl) h₃)
          · exact Or.inr ⟨Std.TransCmp.eq_trans h₁ h₃, ih h₂ h₄⟩

/-- `lexListCmp` preserves `Std.LawfulEqCmp`. -/
theorem lawfulEqCmp_lexListCmp {α : Type u} (cmp : α → α → Ordering)
    [Std.LawfulEqCmp cmp] : Std.LawfulEqCmp (lexListCmp cmp) where
  toReflCmp := ⟨fun {l} ↦ by induction l <;> simp_all [Std.ReflCmp.compare_self]⟩
  eq_of_compare {l₁ l₂} h := by
    induction l₁ generalizing l₂ with
    | nil => cases l₂ <;> simp_all
    | cons _ _ ih => cases l₂ with
      | nil => simp at h
      | cons _ _ =>
        simp only [lexListCmp_cons_cons, ordering_then_eq_eq] at h
        rw [Std.LawfulEqCmp.eq_of_compare h.1, ih h.2]

/-- Equivalence between `lexListCmp cmp l₁ l₂ = .lt` and `List.Lex r l₁ l₂`. -/
theorem lexListCmp_eq_lt_iff_lex_of_rel {α : Type u} (cmp : α → α → Ordering)
    {r : α → α → Prop} [Std.LawfulEqCmp cmp] (hr : ∀ a b, cmp a b = .lt ↔ r a b)
    (l₁ l₂ : List α) : lexListCmp cmp l₁ l₂ = .lt ↔ List.Lex r l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp
  | cons a as ih => cases l₂ with
    | nil => simp
    | cons b bs =>
      simp only [lexListCmp_cons_cons, ordering_then_eq_lt]
      refine ⟨fun h ↦ h.elim (fun hlt ↦ .rel ((hr a b).mp hlt)) fun ⟨heq, htail⟩ ↦
        (Std.LawfulEqCmp.eq_of_compare heq) ▸ .cons ((ih bs).mp htail), fun h ↦ by
        cases h with
        | rel hlt => exact Or.inl ((hr a b).mpr hlt)
        | cons htail => exact Or.inr ⟨Std.ReflCmp.compare_self, (ih bs).mpr htail⟩⟩

/-- `lexListCmp cmp l₁ l₂ = .lt` iff `List.Lex (fun a b ↦ cmp a b = .lt) l₁ l₂`. -/
theorem lexListCmp_eq_lt_iff_lex {α : Type u} (cmp : α → α → Ordering)
    [Std.LawfulEqCmp cmp] (l₁ l₂ : List α) :
    lexListCmp cmp l₁ l₂ = .lt ↔ List.Lex (fun a b ↦ cmp a b = .lt) l₁ l₂ :=
  lexListCmp_eq_lt_iff_lex_of_rel cmp (fun _ _ ↦ Iff.rfl) l₁ l₂

/-- Shortlex comparison on `List α`: first by length, then lexicographically via `cmp`. -/
@[expose] def shortlexCmp {α : Type u} (cmp : α → α → Ordering) (l₁ l₂ : List α) : Ordering :=
  (compare l₁.length l₂.length).then (lexListCmp cmp l₁ l₂)

/-- Unapplied definitional equation for `shortlexCmp`. -/
theorem shortlexCmp_def {α : Type u} (cmp : α → α → Ordering) :
    shortlexCmp cmp = fun l₁ l₂ ↦ (compare l₁.length l₂.length).then (lexListCmp cmp l₁ l₂) := rfl
/-- Pointwise evaluation of `shortlexCmp`. -/
theorem shortlexCmp_apply {α : Type u} (cmp : α → α → Ordering) (l₁ l₂ : List α) :
    shortlexCmp cmp l₁ l₂ = (compare l₁.length l₂.length).then (lexListCmp cmp l₁ l₂) := rfl
/-- Comparing two empty lists under `shortlexCmp` yields `.eq`. -/
@[simp] theorem shortlexCmp_nil_nil {α : Type u} (cmp : α → α → Ordering) :
    shortlexCmp cmp [] [] = .eq := rfl
/-- Comparing `[]` to a nonempty list under `shortlexCmp` yields `.lt`. -/
@[simp] theorem shortlexCmp_nil_cons {α : Type u} (cmp : α → α → Ordering) (b : α)
    (bs : List α) : shortlexCmp cmp [] (b :: bs) = .lt := by
  simp [shortlexCmp_apply, compare_lt_iff_lt.mpr (Nat.zero_lt_succ bs.length)]
/-- Comparing a nonempty list to `[]` under `shortlexCmp` yields `.gt`. -/
@[simp] theorem shortlexCmp_cons_nil {α : Type u} (cmp : α → α → Ordering) (a : α)
    (as : List α) : shortlexCmp cmp (a :: as) [] = .gt := by
  simp [shortlexCmp_apply, compare_gt_iff_gt.mpr (Nat.zero_lt_succ as.length)]

/-- Canceling a common head element under `shortlexCmp`. -/
theorem shortlexCmp_cons_cons {α : Type u} (cmp : α → α → Ordering)
    [Std.ReflCmp cmp] (a : α) (as bs : List α) :
    shortlexCmp cmp (a :: as) (a :: bs) = shortlexCmp cmp as bs := by
  simp only [shortlexCmp_apply, List.length_cons, lexListCmp_cons_cons,
    Std.ReflCmp.compare_self (cmp := cmp)]
  have hlen : compare (as.length + 1) (bs.length + 1) = compare as.length bs.length := by
    rcases lt_trichotomy as.length bs.length with h | h | h
    · simp [compare_lt_iff_lt.mpr h, compare_lt_iff_lt.mpr (Nat.succ_lt_succ h)]
    · simp [h]
    · simp [compare_gt_iff_gt.mpr h, compare_gt_iff_gt.mpr (Nat.succ_lt_succ h)]
  rw [hlen]; cases lexListCmp cmp as bs <;> rfl

/-- `shortlexCmp` preserves `Std.OrientedCmp`. -/
theorem orientedCmp_shortlexCmp {α : Type u} (cmp : α → α → Ordering)
    [Std.OrientedCmp cmp] : Std.OrientedCmp (shortlexCmp cmp) where
  eq_swap {l₁ l₂} := have := orientedCmp_lexListCmp cmp
    (orientedCmp_lexPairCmp compare (lexListCmp cmp)).eq_swap
      (a := (l₁.length, l₁)) (b := (l₂.length, l₂))
/-- `shortlexCmp` preserves `Std.TransCmp`. -/
theorem transCmp_shortlexCmp {α : Type u} (cmp : α → α → Ordering)
    [Std.TransCmp cmp] : Std.TransCmp (shortlexCmp cmp) where
  toOrientedCmp := orientedCmp_shortlexCmp cmp
  isLE_trans {l₁ l₂ l₃} h₁₂ h₂₃ := have := transCmp_lexListCmp cmp
    (transCmp_lexPairCmp compare (lexListCmp cmp)).isLE_trans
      (a := (l₁.length, l₁)) (b := (l₂.length, l₂)) (c := (l₃.length, l₃)) h₁₂ h₂₃
/-- `shortlexCmp` preserves `Std.LawfulEqCmp`. -/
theorem lawfulEqCmp_shortlexCmp {α : Type u} (cmp : α → α → Ordering)
    [Std.LawfulEqCmp cmp] : Std.LawfulEqCmp (shortlexCmp cmp) where
  toReflCmp := ⟨fun {l} ↦ by
    have := lawfulEqCmp_lexListCmp cmp; simp [shortlexCmp_apply, Std.ReflCmp.compare_self]⟩
  eq_of_compare h := by
    have := lawfulEqCmp_lexListCmp cmp
    simp only [shortlexCmp_apply, ordering_then_eq_eq] at h; exact Std.LawfulEqCmp.eq_of_compare h.2

/-- Colexicographic comparison on `List α`: lexicographic comparison of reversed lists. -/
@[expose] def colexListCmp {α : Type u} (cmp : α → α → Ordering) (l₁ l₂ : List α) : Ordering :=
  lexListCmp cmp l₁.reverse l₂.reverse

/-- Unapplied definitional equation for `colexListCmp`. -/
theorem colexListCmp_def {α : Type u} (cmp : α → α → Ordering) :
    colexListCmp cmp = fun l₁ l₂ ↦ lexListCmp cmp l₁.reverse l₂.reverse := rfl
/-- Pointwise evaluation of `colexListCmp`. -/
theorem colexListCmp_apply {α : Type u} (cmp : α → α → Ordering) (l₁ l₂ : List α) :
    colexListCmp cmp l₁ l₂ = lexListCmp cmp l₁.reverse l₂.reverse := rfl
/-- `colexListCmp` preserves `Std.OrientedCmp`. -/
theorem orientedCmp_colexListCmp {α : Type u} (cmp : α → α → Ordering)
    [Std.OrientedCmp cmp] : Std.OrientedCmp (colexListCmp cmp) :=
  ⟨fun {_ _} ↦ (orientedCmp_lexListCmp cmp).eq_swap⟩
/-- `colexListCmp` preserves `Std.TransCmp`. -/
theorem transCmp_colexListCmp {α : Type u} (cmp : α → α → Ordering)
    [Std.TransCmp cmp] : Std.TransCmp (colexListCmp cmp) :=
  { toOrientedCmp := orientedCmp_colexListCmp cmp
    isLE_trans := fun {_ _ _} ↦ (transCmp_lexListCmp cmp).isLE_trans }
/-- `colexListCmp` preserves `Std.LawfulEqCmp`. -/
theorem lawfulEqCmp_colexListCmp {α : Type u} (cmp : α → α → Ordering)
    [Std.LawfulEqCmp cmp] : Std.LawfulEqCmp (colexListCmp cmp) :=
  { toReflCmp := ⟨fun {_} ↦ (lawfulEqCmp_lexListCmp cmp).compare_self⟩
    eq_of_compare := fun h ↦ List.reverse_inj.mp ((lawfulEqCmp_lexListCmp cmp).eq_of_compare h) }
/-- `colexListCmp cmp l₁ l₂ = .lt` iff the reversed lists satisfy `List.Lex`. -/
theorem colexListCmp_eq_lt_iff_lex {α : Type u} (cmp : α → α → Ordering)
    [Std.LawfulEqCmp cmp] (l₁ l₂ : List α) :
    colexListCmp cmp l₁ l₂ = .lt ↔ List.Lex (fun a b ↦ cmp a b = .lt) l₁.reverse l₂.reverse :=
  lexListCmp_eq_lt_iff_lex cmp l₁.reverse l₂.reverse

/-- Reverse-lexicographic comparison on `List α`: right-to-left comparison with reversed
element comparator. -/
@[expose] def revlexListCmp {α : Type u} (cmp : α → α → Ordering) (l₁ l₂ : List α) : Ordering :=
  lexListCmp (reverseCmp cmp) l₁.reverse l₂.reverse

/-- Unapplied definitional equation for `revlexListCmp`. -/
theorem revlexListCmp_def {α : Type u} (cmp : α → α → Ordering) :
    revlexListCmp cmp = fun l₁ l₂ ↦ lexListCmp (reverseCmp cmp) l₁.reverse l₂.reverse := rfl
/-- Pointwise evaluation of `revlexListCmp`. -/
theorem revlexListCmp_apply {α : Type u} (cmp : α → α → Ordering) (l₁ l₂ : List α) :
    revlexListCmp cmp l₁ l₂ = lexListCmp (reverseCmp cmp) l₁.reverse l₂.reverse := rfl
/-- `revlexListCmp cmp` coincides with `colexListCmp (reverseCmp cmp)`. -/
theorem revlexListCmp_eq_colexListCmp_reverseCmp {α : Type u} (cmp : α → α → Ordering)
    (l₁ l₂ : List α) : revlexListCmp cmp l₁ l₂ = colexListCmp (reverseCmp cmp) l₁ l₂ := rfl
/-- `revlexListCmp` preserves `Std.OrientedCmp`. -/
theorem orientedCmp_revlexListCmp {α : Type u} (cmp : α → α → Ordering) [Std.OrientedCmp cmp] :
    Std.OrientedCmp (revlexListCmp cmp) :=
  have := orientedCmp_reverseCmp cmp; orientedCmp_colexListCmp (reverseCmp cmp)
/-- `revlexListCmp` preserves `Std.TransCmp`. -/
theorem transCmp_revlexListCmp {α : Type u} (cmp : α → α → Ordering) [Std.TransCmp cmp] :
    Std.TransCmp (revlexListCmp cmp) :=
  have := transCmp_reverseCmp cmp; transCmp_colexListCmp (reverseCmp cmp)
/-- `revlexListCmp` preserves `Std.LawfulEqCmp`. -/
theorem lawfulEqCmp_revlexListCmp {α : Type u} (cmp : α → α → Ordering) [Std.LawfulEqCmp cmp] :
    Std.LawfulEqCmp (revlexListCmp cmp) :=
  have := lawfulEqCmp_reverseCmp cmp; lawfulEqCmp_colexListCmp (reverseCmp cmp)

private theorem lexListCmp_reverseCmp_of_length_eq {α : Type u} (cmp : α → α → Ordering)
    [Std.OrientedCmp cmp] : ∀ {l₁ l₂ : List α}, l₁.length = l₂.length →
      lexListCmp (reverseCmp cmp) l₁ l₂ = (lexListCmp cmp l₁ l₂).swap
  | [], [], _ => rfl
  | _ :: as, _ :: bs, hlen => by
    simp only [lexListCmp_cons_cons, reverseCmp_eq_swap,
      lexListCmp_reverseCmp_of_length_eq cmp (Nat.succ_inj.mp hlen), ← ordering_then_swap]

/-- On equal-length lists, `revlexListCmp` is the swap of `colexListCmp`. -/
theorem revlexListCmp_eq_swap_colexListCmp {α : Type u} (cmp : α → α → Ordering)
    [Std.OrientedCmp cmp] {l₁ l₂ : List α} (hlen : l₁.length = l₂.length) :
    revlexListCmp cmp l₁ l₂ = (colexListCmp cmp l₁ l₂).swap :=
  lexListCmp_reverseCmp_of_length_eq cmp (by simp [hlen])

/-! #### Finite-set and multiset comparison combinators -/

/-- Colexicographic comparison on `Finset α` via ascending sorted lists. -/
@[expose] def finsetColexCmp {α : Type u} [LinearOrder α] (s t : Finset α) : Ordering :=
  colexListCmp compare (s.sort (· ≤ ·)) (t.sort (· ≤ ·))

/-- Unapplied definitional equation for `finsetColexCmp`. -/
theorem finsetColexCmp_def {α : Type u} [LinearOrder α] :
    (finsetColexCmp : Finset α → Finset α → Ordering) =
      fun s t ↦ colexListCmp compare (s.sort (· ≤ ·)) (t.sort (· ≤ ·)) := rfl
/-- Pointwise evaluation of `finsetColexCmp`. -/
theorem finsetColexCmp_apply {α : Type u} [LinearOrder α] (s t : Finset α) :
    finsetColexCmp s t = colexListCmp compare (s.sort (· ≤ ·)) (t.sort (· ≤ ·)) := rfl
/-- `finsetColexCmp` satisfies `Std.OrientedCmp`. -/
theorem orientedCmp_finsetColexCmp {α : Type u} [LinearOrder α] :
    Std.OrientedCmp (finsetColexCmp : Finset α → Finset α → Ordering) :=
  ⟨fun {_ _} ↦ (orientedCmp_colexListCmp compare).eq_swap⟩
/-- `finsetColexCmp` satisfies `Std.TransCmp`. -/
theorem transCmp_finsetColexCmp {α : Type u} [LinearOrder α] :
    Std.TransCmp (finsetColexCmp : Finset α → Finset α → Ordering) :=
  { toOrientedCmp := orientedCmp_finsetColexCmp
    isLE_trans := fun {_ _ _} ↦ (transCmp_colexListCmp compare).isLE_trans }
/-- `finsetColexCmp` satisfies `Std.LawfulEqCmp`. -/
theorem lawfulEqCmp_finsetColexCmp {α : Type u} [LinearOrder α] :
    Std.LawfulEqCmp (finsetColexCmp : Finset α → Finset α → Ordering) :=
  have := lawfulEqCmp_compare (α := α)
  { toReflCmp := ⟨fun {_} ↦ (lawfulEqCmp_colexListCmp (compare : α → α → Ordering)).compare_self⟩
    eq_of_compare {s t} h := by
      rw [← s.sort_toFinset (· ≤ ·), ← t.sort_toFinset (· ≤ ·),
        (lawfulEqCmp_colexListCmp (compare : α → α → Ordering)).eq_of_compare h] }

/-- Lexicographic indicator-vector comparison on `Finset α`. -/
@[expose] def finsetVecLexCmp {α : Type u} [LinearOrder α] (s t : Finset α) : Ordering :=
  lexListCmp (reverseCmp compare) (s.sort (· ≤ ·)) (t.sort (· ≤ ·))

/-- Unapplied definitional equation for `finsetVecLexCmp`. -/
theorem finsetVecLexCmp_def {α : Type u} [LinearOrder α] :
    (finsetVecLexCmp : Finset α → Finset α → Ordering) =
      fun s t ↦ lexListCmp (reverseCmp compare) (s.sort (· ≤ ·)) (t.sort (· ≤ ·)) := rfl
/-- Pointwise evaluation of `finsetVecLexCmp`. -/
theorem finsetVecLexCmp_apply {α : Type u} [LinearOrder α] (s t : Finset α) :
    finsetVecLexCmp s t = lexListCmp (reverseCmp compare) (s.sort (· ≤ ·)) (t.sort (· ≤ ·)) := rfl
/-- `finsetVecLexCmp` satisfies `Std.OrientedCmp`. -/
theorem orientedCmp_finsetVecLexCmp {α : Type u} [LinearOrder α] :
    Std.OrientedCmp (finsetVecLexCmp : Finset α → Finset α → Ordering) where
  eq_swap {_ _} := have := orientedCmp_reverseCmp (compare : α → α → Ordering)
    (orientedCmp_lexListCmp (reverseCmp (compare : α → α → Ordering))).eq_swap
/-- `finsetVecLexCmp` satisfies `Std.TransCmp`. -/
theorem transCmp_finsetVecLexCmp {α : Type u} [LinearOrder α] :
    Std.TransCmp (finsetVecLexCmp : Finset α → Finset α → Ordering) where
  toOrientedCmp := orientedCmp_finsetVecLexCmp
  isLE_trans {_ _ _} h₁ h₂ := have := transCmp_reverseCmp (compare : α → α → Ordering)
    (transCmp_lexListCmp (reverseCmp (compare : α → α → Ordering))).isLE_trans h₁ h₂
/-- `finsetVecLexCmp` satisfies `Std.LawfulEqCmp`. -/
theorem lawfulEqCmp_finsetVecLexCmp {α : Type u} [LinearOrder α] :
    Std.LawfulEqCmp (finsetVecLexCmp : Finset α → Finset α → Ordering) :=
  have := @lawfulEqCmp_reverseCmp α (compare : α → α → Ordering) lawfulEqCmp_compare
  { toReflCmp := ⟨fun {_} ↦
      (lawfulEqCmp_lexListCmp (reverseCmp (compare : α → α → Ordering))).compare_self⟩
    eq_of_compare {s t} h := by
      rw [← s.sort_toFinset (· ≤ ·), ← t.sort_toFinset (· ≤ ·),
        (lawfulEqCmp_lexListCmp (reverseCmp (compare : α → α → Ordering))).eq_of_compare h] }

/-- Dershowitz–Manna comparison on `Multiset α` via descending sorted lists. -/
@[expose] def multisetDMCmp {α : Type u} [LinearOrder α] (M N : Multiset α) : Ordering :=
  lexListCmp compare (M.sort (· ≥ ·)) (N.sort (· ≥ ·))

/-- Unapplied definitional equation for `multisetDMCmp`. -/
theorem multisetDMCmp_def {α : Type u} [LinearOrder α] :
    (multisetDMCmp : Multiset α → Multiset α → Ordering) =
      fun M N ↦ lexListCmp compare (M.sort (· ≥ ·)) (N.sort (· ≥ ·)) := rfl
/-- Pointwise evaluation of `multisetDMCmp`. -/
theorem multisetDMCmp_apply {α : Type u} [LinearOrder α] (M N : Multiset α) :
    multisetDMCmp M N = lexListCmp compare (M.sort (· ≥ ·)) (N.sort (· ≥ ·)) := rfl
/-- `multisetDMCmp` satisfies `Std.OrientedCmp`. -/
theorem orientedCmp_multisetDMCmp {α : Type u} [LinearOrder α] :
    Std.OrientedCmp (multisetDMCmp : Multiset α → Multiset α → Ordering) :=
  ⟨fun {_ _} ↦ (orientedCmp_lexListCmp compare).eq_swap⟩
/-- `multisetDMCmp` satisfies `Std.TransCmp`. -/
theorem transCmp_multisetDMCmp {α : Type u} [LinearOrder α] :
    Std.TransCmp (multisetDMCmp : Multiset α → Multiset α → Ordering) :=
  { toOrientedCmp := orientedCmp_multisetDMCmp
    isLE_trans := fun {_ _ _} ↦ (transCmp_lexListCmp compare).isLE_trans }
/-- `multisetDMCmp` satisfies `Std.LawfulEqCmp`. -/
theorem lawfulEqCmp_multisetDMCmp {α : Type u} [LinearOrder α] :
    Std.LawfulEqCmp (multisetDMCmp : Multiset α → Multiset α → Ordering) :=
  have := lawfulEqCmp_compare (α := α)
  { toReflCmp := ⟨fun {_} ↦ (lawfulEqCmp_lexListCmp (compare : α → α → Ordering)).compare_self⟩
    eq_of_compare {M N} h := by
      rw [← M.sort_eq (· ≥ ·), ← N.sort_eq (· ≥ ·),
        (lawfulEqCmp_lexListCmp (compare : α → α → Ordering)).eq_of_compare h] }

/-! #### `LinearOrder.ofStd` and `Std.LawfulOrd` bridges -/

/-- Construct a `LinearOrder α` from a transitive, equality-lawful comparator `cmp`. -/
@[expose, instance_reducible]
def linearOrderOfCmp {α : Type u} (cmp : α → α → Ordering)
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] : LinearOrder α where
  le a b := (cmp a b).isLE = true
  lt a b := cmp a b = .lt
  le_refl a := by rw [Std.ReflCmp.compare_self (cmp := cmp)]; rfl
  le_trans _ _ _ := Std.TransCmp.isLE_trans
  le_antisymm a b hab hba := by
    have h2 : (cmp b a).isLE = true := hba
    rw [Std.OrientedCmp.eq_swap (cmp := cmp) (a := b) (b := a)] at h2
    exact Std.LawfulEqCmp.eq_of_compare (cmp := cmp) (by cases h : cmp a b <;> simp_all)
  le_total a b := by
    show (cmp a b).isLE = true ∨ (cmp b a).isLE = true
    rw [Std.OrientedCmp.eq_swap (cmp := cmp) (a := b) (b := a)]; cases cmp a b <;> simp
  lt_iff_le_not_ge a b := by
    show cmp a b = .lt ↔ (cmp a b).isLE = true ∧ ¬(cmp b a).isLE = true
    rw [Std.OrientedCmp.eq_swap (cmp := cmp) (a := b) (b := a)]; cases cmp a b <;> simp
  toDecidableLE a b := inferInstanceAs (Decidable ((cmp a b).isLE = true))
  toDecidableLT a b := inferInstanceAs (Decidable (cmp a b = .lt))
  toDecidableEq a b := decidable_of_iff (cmp a b = .eq)
    ⟨Std.LawfulEqCmp.eq_of_compare, fun h ↦ h ▸ Std.ReflCmp.compare_self (cmp := cmp)⟩
  toOrd := ⟨cmp⟩
  compare_eq_compareOfLessAndEq a b := by
    rw [compareOfLessAndEq]; split_ifs with hlt heq
    · exact hlt
    · rw [heq]; exact Std.ReflCmp.compare_self (cmp := cmp) (a := b)
    · have hne : cmp a b ≠ .eq := fun h ↦ heq (Std.LawfulEqCmp.eq_of_compare h)
      cases h : cmp a b <;> simp_all

/-- The `Ord` comparison of `linearOrderOfCmp cmp` agrees with `cmp`. -/
theorem linearOrderOfCmp_compare {α : Type u} (cmp : α → α → Ordering)
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (a b : α) :
    @compare α (linearOrderOfCmp cmp).toOrd a b = cmp a b := rfl
/-- The non-strict order of `linearOrderOfCmp cmp` is `(cmp a b).isLE = true`. -/
theorem linearOrderOfCmp_le_iff {α : Type u} (cmp : α → α → Ordering)
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (a b : α) :
    @LE.le α (linearOrderOfCmp cmp).toLE a b ↔ (cmp a b).isLE = true := Iff.rfl
/-- The strict order of `linearOrderOfCmp cmp` is `cmp a b = .lt`. -/
theorem linearOrderOfCmp_lt_iff {α : Type u} (cmp : α → α → Ordering)
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (a b : α) :
    @LT.lt α (linearOrderOfCmp cmp).toLT a b ↔ cmp a b = .lt := Iff.rfl

/-- `linearOrderOfCmp cmp` satisfies `Std.LawfulOrd`. -/
theorem lawfulOrd_linearOrderOfCmp {α : Type u} (cmp : α → α → Ordering)
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] :
    @Std.LawfulOrd α (linearOrderOfCmp cmp).toLE
      (linearOrderOfCmp cmp).toLT (linearOrderOfCmp cmp).toOrd :=
  @Std.LawfulCmp.mk α (linearOrderOfCmp cmp).toLE (linearOrderOfCmp cmp).toLT
    (linearOrderOfCmp cmp).toOrd.compare
    (inferInstanceAs (Std.TransCmp cmp)) (inferInstanceAs (Std.LawfulEqCmp cmp))
    (fun {x y} ↦ (linearOrderOfCmp_lt_iff cmp x y).symm)
    (fun {x y} ↦ (linearOrderOfCmp_le_iff cmp x y).symm)

/-- `cmp` satisfies `Std.LawfulCmp` with respect to `linearOrderOfCmp cmp`. -/
theorem lawfulCmp_linearOrderOfCmp {α : Type u} (cmp : α → α → Ordering)
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] :
    @Std.LawfulCmp α (linearOrderOfCmp cmp).toLE (linearOrderOfCmp cmp).toLT cmp :=
  lawfulOrd_linearOrderOfCmp cmp

/-- Existence of a `LinearOrder` via `LinearOrder.ofStd` with `Std.LawfulOrd` matching `cmp`. -/
theorem exists_lawfulOrd_linearOrder_ofStd {α : Type u} (cmp : α → α → Ordering)
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] :
    ∃ inst : LinearOrder α,
      (∀ a b, @compare α inst.toOrd a b = cmp a b) ∧
      @Std.LawfulOrd α inst.toLE inst.toLT inst.toOrd := by
  let _ : Ord α := ⟨cmp⟩; let _ : LE α := LE.ofOrd α
  let inst : LinearOrder α := LinearOrder.ofStd α
  refine ⟨inst, fun _ _ ↦ rfl,
    @Std.LawfulCmp.mk α inst.toLE inst.toLT inst.toOrd.compare
      (inferInstanceAs (Std.TransCmp cmp)) (inferInstanceAs (Std.LawfulEqCmp cmp))
      ?_ fun {_ _} ↦ Iff.rfl⟩
  intro x y; change cmp x y = .lt ↔ ((cmp x y).isLE = true ∧ ¬ (cmp y x).isLE = true)
  rw [Std.OrientedCmp.eq_swap (cmp := cmp) (a := y) (b := x)]; cases cmp x y <;> simp

/-- Every `LinearOrder α` yields a `Std.LawfulOrd α` instance. -/
theorem lawfulOrd_of_linearOrder (α : Type u) [LinearOrder α] : Std.LawfulOrd α :=
  @Std.LawfulCmp.mk α _ _ compare inferInstance lawfulEqCmp_compare
    (fun {_ _} ↦ compare_lt_iff_lt)
    (fun {x y} ↦ by rw [← compare_le_iff_le]; cases compare x y <;> simp)

/-! ### Section 2: `shortlexCompare_wellFounded_monoidMono` -/

/-- Equivalence between `shortlexCmp cmp l₁ l₂ = .lt` and `List.Shortlex r l₁ l₂`. -/
theorem shortlexCmp_eq_lt_iff_shortlex {α : Type u} (cmp : α → α → Ordering)
    {r : α → α → Prop} [Std.LawfulEqCmp cmp] (hr : ∀ a b, cmp a b = .lt ↔ r a b)
    (l₁ l₂ : List α) : shortlexCmp cmp l₁ l₂ = .lt ↔ List.Shortlex r l₁ l₂ := by
  rw [shortlexCmp_apply, ordering_then_eq_lt, List.shortlex_def,
    compare_lt_iff_lt, compare_eq_iff_eq, lexListCmp_eq_lt_iff_lex_of_rel cmp hr]

/-- `shortlexCmp cmp l₁ l₂ = .lt` iff `List.Shortlex (fun a b ↦ cmp a b = .lt) l₁ l₂`. -/
theorem shortlexCmp_eq_lt_iff {α : Type u} (cmp : α → α → Ordering)
    [Std.LawfulEqCmp cmp] (l₁ l₂ : List α) :
    shortlexCmp cmp l₁ l₂ = .lt ↔ List.Shortlex (fun a b ↦ cmp a b = .lt) l₁ l₂ :=
  shortlexCmp_eq_lt_iff_shortlex cmp (fun _ _ ↦ Iff.rfl) l₁ l₂

private theorem listLex_append_right_of_length_eq {α : Type u} {r : α → α → Prop} :
    ∀ {x₁ x₂ : List α} (y : List α), x₁.length = x₂.length →
      List.Lex r x₁ x₂ → List.Lex r (x₁ ++ y) (x₂ ++ y)
  | [], [], _, _, h => by cases h
  | _ :: _, _ :: _, y, hlen, h => by cases h with
    | rel hab => exact .rel hab
    | cons ht => exact .cons (listLex_append_right_of_length_eq y (Nat.succ_inj.mp hlen) ht)

/-- Strict right monoid compatibility of `List.Shortlex` under list concatenation. -/
theorem shortlex_append_right {α : Type u} {r : α → α → Prop} {x₁ x₂ : List α}
    (y : List α) (h : List.Shortlex r x₁ x₂) : List.Shortlex r (x₁ ++ y) (x₂ ++ y) := by
  rw [List.shortlex_def] at h ⊢
  rcases h with hlen | ⟨hlen, hlex⟩
  · left; simp only [List.length_append]; bound
  · right; exact ⟨by simp [hlen], listLex_append_right_of_length_eq y hlen hlex⟩

/-- Strict left monoid compatibility of `List.Shortlex` under list concatenation. -/
theorem shortlex_append_left {α : Type u} {r : α → α → Prop} {x₁ x₂ : List α}
    (y : List α) (h : List.Shortlex r x₁ x₂) : List.Shortlex r (y ++ x₁) (y ++ x₂) :=
  List.Shortlex.append_left h y

/-- Strict right monoid compatibility of `shortlexCmp` under list concatenation. -/
theorem shortlexCmp_append_right {α : Type u} (cmp : α → α → Ordering) [Std.LawfulEqCmp cmp]
    {x₁ x₂ : List α} (y : List α) (h : shortlexCmp cmp x₁ x₂ = .lt) :
    shortlexCmp cmp (x₁ ++ y) (x₂ ++ y) = .lt := by
  rw [shortlexCmp_eq_lt_iff] at h ⊢; exact shortlex_append_right y h

/-- Strict left monoid compatibility of `shortlexCmp` under list concatenation. -/
theorem shortlexCmp_append_left {α : Type u} (cmp : α → α → Ordering) [Std.LawfulEqCmp cmp]
    {x₁ x₂ : List α} (y : List α) (h : shortlexCmp cmp x₁ x₂ = .lt) :
    shortlexCmp cmp (y ++ x₁) (y ++ x₂) = .lt := by
  rw [shortlexCmp_eq_lt_iff] at h ⊢; exact shortlex_append_left y h

/-- `List.Shortlex r` is well-founded iff `r` is well-founded. -/
theorem shortlex_wellFounded_iff {α : Type u} (r : α → α → Prop) :
    WellFounded (List.Shortlex r) ↔ WellFounded r :=
  ⟨fun hwf ↦ Subrelation.wf (fun {_ _} h ↦ (List.shortlex_singleton_iff _ _).mpr h)
    (InvImage.wf (fun a ↦ [a]) hwf), List.Shortlex.wf⟩

/-- Strict `shortlexCmp cmp` is well-founded iff strict `cmp` is well-founded. -/
theorem shortlexCmp_wellFounded_iff {α : Type u} (cmp : α → α → Ordering) [Std.LawfulEqCmp cmp] :
    WellFounded (fun x y : List α ↦ shortlexCmp cmp x y = .lt) ↔
      WellFounded (fun a b : α ↦ cmp a b = .lt) := by
  have hfun : (fun x y : List α ↦ shortlexCmp cmp x y = .lt) =
      List.Shortlex (fun a b ↦ cmp a b = .lt) :=
    funext fun x ↦ funext fun y ↦ propext (shortlexCmp_eq_lt_iff cmp x y)
  rw [hfun]; exact shortlex_wellFounded_iff _

private theorem trichotomous_cmp {α : Type u} (cmp : α → α → Ordering)
    [Std.OrientedCmp cmp] [Std.LawfulEqCmp cmp] :
    Std.Trichotomous (fun a b : α ↦ cmp a b = .lt) := ⟨fun a b h1 h2 ↦ by
  cases h : cmp a b with
  | lt => exact (h1 h).elim | eq => exact Std.LawfulEqCmp.eq_of_compare h
  | gt => rw [Std.OrientedCmp.eq_swap (cmp := cmp) (a := a) (b := b)] at h
          exact (h2 (by cases h' : cmp b a <;> simp_all)).elim⟩

/-- `shortlexCmp cmp` induces a well-order on `List α` when strict `cmp` is well-founded. -/
theorem isWellOrder_shortlexCmp {α : Type u} (cmp : α → α → Ordering)
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (hwf : WellFounded (fun a b : α ↦ cmp a b = .lt)) :
    IsWellOrder (List α) (fun x y ↦ shortlexCmp cmp x y = .lt) :=
  @IsWellOrder.mk _ _
    (have := orientedCmp_shortlexCmp cmp; have := lawfulEqCmp_shortlexCmp cmp
     trichotomous_cmp (shortlexCmp cmp)) ((shortlexCmp_wellFounded_iff cmp).mpr hwf)

/-- `shortlexCmp cmp` induces a well-order on `List α` whenever `α` is finite. -/
theorem isWellOrder_shortlexCmp_finite {α : Type u} [Finite α] (cmp : α → α → Ordering)
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] :
    IsWellOrder (List α) (fun x y ↦ shortlexCmp cmp x y = .lt) := by
  let inst := linearOrderOfCmp cmp
  have hlt : (fun a b : α ↦ cmp a b = .lt) = @LT.lt α inst.toLT :=
    funext fun _ ↦ funext fun _ ↦ propext (linearOrderOfCmp_lt_iff cmp _ _).symm
  exact isWellOrder_shortlexCmp cmp
    (hlt ▸ @Finite.wellFounded_of_trans_of_irrefl α _ inst.toLT.lt _ _)

private theorem finite_list_length_le {α : Type u} [Finite α] (n : ℕ) :
    Finite { u : List α // u.length ≤ n } := by
  refine Finite.of_injective (fun u : { u : List α // u.length ≤ n } ↦ (fun i : Fin n ↦ u.1[i]?))
    fun u v huv ↦ Subtype.ext (List.ext_getElem? fun k ↦ ?_)
  by_cases hk : k < n
  · exact congrFun huv ⟨k, hk⟩
  · simp [List.getElem?_eq_none (u.2.trans (Nat.le_of_not_lt hk)),
      List.getElem?_eq_none (v.2.trans (Nat.le_of_not_lt hk))]

private theorem length_le_of_shortlexCmp_lt {α : Type u} (cmp : α → α → Ordering)
    {u v : List α} (h : shortlexCmp cmp u v = .lt) : u.length ≤ v.length := by
  rw [shortlexCmp_apply, ordering_then_eq_lt] at h
  exact h.elim (fun hlt ↦ (compare_lt_iff_lt.mp hlt).le)
    fun ⟨heq, _⟩ ↦ (compare_eq_iff_eq.mp heq).le

/-- Exact ordinal order type of `shortlexCmp` on `List α` for finite nonempty `α` is `ω`. -/
theorem shortlexCmp_ordinalType_eq_omega0 {α : Type u} [Finite α] [Nonempty α]
    (cmp : α → α → Ordering) [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] :
    @Ordinal.type (List α) (fun x y ↦ shortlexCmp cmp x y = .lt)
        (isWellOrder_shortlexCmp_finite cmp) = Ordinal.omega0.{u} := by
  open Ordinal in
  have wo := isWellOrder_shortlexCmp_finite cmp
  let r : List α → List α → Prop := fun x y ↦ shortlexCmp cmp x y = .lt
  apply le_antisymm
  · refine le_of_forall_lt fun o ho ↦ ?_
    obtain ⟨v, rfl⟩ := Ordinal.typein_surj r ho
    have hfin : Finite { u : List α // r u v } :=
      have := finite_list_length_le (α := α) v.length
      let S := { u : List α // u.length ≤ v.length }
      Finite.of_injective (fun u : { u : List α // r u v } ↦
        (⟨u.1, length_le_of_shortlexCmp_lt cmp u.2⟩ : S))
        fun {_ _} h ↦ Subtype.ext (congrArg (Subtype.val : S → _) h)
    rw [← Cardinal.ord_aleph0, Cardinal.lt_ord, Ordinal.card_typein]
    exact Cardinal.lt_aleph0_of_finite _
  · obtain ⟨a₀⟩ := ‹Nonempty α›
    let f : ULift.{u} ℕ → List α := fun n ↦ List.replicate n.down a₀
    have hf : RelEmbedding (· < · : ULift.{u} ℕ → ULift.{u} ℕ → Prop) r :=
      RelEmbedding.ofMonotone f fun {m n} hmn ↦ by
        dsimp only [r]; rw [shortlexCmp_apply, ordering_then_eq_lt]
        exact Or.inl (compare_lt_iff_lt.mpr (by simpa [f] using hmn))
    have htype : typeLT (ULift.{u} ℕ) ≤ type r := hf.ordinal_type_le
    simpa [r, type_lt_ulift, type_nat_lt, lift_omega0] using htype

/-- Bundled shortlex agreement, two-sided monoid compatibility, and well-foundedness. -/
theorem shortlexCompare_wellFounded_monoidMono {α : Type u} (cmp : α → α → Ordering)
    {r : α → α → Prop} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (hr : ∀ a b, cmp a b = .lt ↔ r a b) :
    Std.TransCmp (shortlexCmp cmp) ∧ Std.LawfulEqCmp (shortlexCmp cmp) ∧
    (∀ l₁ l₂, shortlexCmp cmp l₁ l₂ = .lt ↔ List.Shortlex r l₁ l₂) ∧
    (∀ x₁ x₂ y, shortlexCmp cmp x₁ x₂ = .lt →
      shortlexCmp cmp (x₁ ++ y) (x₂ ++ y) = .lt ∧
      shortlexCmp cmp (y ++ x₁) (y ++ x₂) = .lt) ∧
    (WellFounded (fun x y : List α ↦ shortlexCmp cmp x y = .lt) ↔ WellFounded r) :=
  ⟨transCmp_shortlexCmp cmp, lawfulEqCmp_shortlexCmp cmp, shortlexCmp_eq_lt_iff_shortlex cmp hr,
    fun _ _ y h ↦ ⟨shortlexCmp_append_right cmp y h, shortlexCmp_append_left cmp y h⟩,
    by simpa [show (fun a b : α ↦ cmp a b = .lt) = r from funext fun _ ↦ funext fun _ ↦
      propext (hr _ _)] using shortlexCmp_wellFounded_iff cmp⟩

/-! ### Section 3: `dershowitzManna_multisetCompare_wfStrict` -/

/-- Exact subtraction characterization of the strict Dershowitz–Manna order on `LinearOrder α`. -/
theorem isDershowitzMannaLT_iff_sub_ne_zero {α : Type u} [LinearOrder α] {M N : Multiset α} :
    Multiset.IsDershowitzMannaLT M N ↔ N - M ≠ 0 ∧ ∀ y ∈ M - N, ∃ z ∈ N - M, y < z := by
  constructor
  · rintro ⟨X, Y, Z, hZ, rfl, rfl, hYZ⟩
    have hNM : (X + Z) - (X + Y) = Z - Y := by ext a; simp; omega
    have hMN : (X + Y) - (X + Z) = Y - Z := by ext a; simp; omega
    rw [hNM, hMN]
    have hZY : Z - Y ≠ 0 := fun hzero ↦ by
      obtain ⟨z₀, hz₀⟩ := Multiset.exists_mem_of_ne_zero hZ
      have hZne : Z.toFinset.Nonempty := ⟨z₀, Multiset.mem_toFinset.mpr hz₀⟩
      let m := Z.toFinset.max' hZne
      have hm_le : Z.count m ≤ Y.count m :=
        Nat.sub_eq_zero_iff_le.mp (by rw [← Multiset.count_sub, hzero]; rfl)
      obtain ⟨z, hzZ, hmz⟩ := hYZ m (Multiset.count_pos.mp
        ((Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (Z.toFinset.max'_mem hZne))).trans_le
          hm_le))
      have hzmax := Z.toFinset.le_max' z (Multiset.mem_toFinset.mpr hzZ); order
    refine ⟨hZY, fun y hy ↦ ?_⟩
    have hSne : (Z.toFinset.filter (y < ·)).Nonempty := by
      obtain ⟨z, hzZ, hyz⟩ := hYZ y (Multiset.mem_of_le (Multiset.sub_le_self Y Z) hy)
      exact ⟨z, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hzZ, hyz⟩⟩
    let z := (Z.toFinset.filter (y < ·)).max' hSne
    have hzmem := Finset.mem_filter.mp ((Z.toFinset.filter (y < ·)).max'_mem hSne)
    refine ⟨z, ?_, hzmem.2⟩
    by_contra hznot; rw [Multiset.mem_sub, not_lt] at hznot
    obtain ⟨z', hz'Z, hzz'⟩ := hYZ z (Multiset.count_pos.mp
      ((Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hzmem.1)).trans_le hznot))
    exact (lt_of_lt_of_le hzz' (Finset.le_max' _ z'
      (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hz'Z, hzmem.2.trans hzz'⟩))).false
  · rintro ⟨hNM, hYZ⟩
    refine ⟨M ∩ N, M - N, N - M, hNM, ?_, ?_, hYZ⟩ <;>
    · ext a; simp only [Multiset.count_add, Multiset.count_inter, Multiset.count_sub]; omega

private theorem listLex_lt_iff_multiset_sub {α : Type u} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· ≥ ·) → l₂.Pairwise (· ≥ ·) →
      (List.Lex (· < ·) l₁ l₂ ↔
        ((l₂ : Multiset α) - l₁ ≠ 0 ∧ ∀ y ∈ (l₁ : Multiset α) - l₂,
          ∃ z ∈ (l₂ : Multiset α) - l₁, y < z))
  | [], [], _, _ | [], _ :: _, _, _ | _ :: _, [], _, _ => by simp
  | a :: as, b :: bs, h₁, h₂ => by
    have ha_max : ∀ x ∈ as, x ≤ a := (List.pairwise_cons.mp h₁).1
    have hb_max : ∀ x ∈ bs, x ≤ b := (List.pairwise_cons.mp h₂).1
    rcases lt_trichotomy a b with hab | rfl | hba
    · have hb_notin : b ∉ a :: as := fun hm ↦ (List.mem_cons.mp hm).elim
        (fun h ↦ (h ▸ hab).false) fun hm' ↦ (lt_of_lt_of_le hab (ha_max b hm')).false
      have hb_sub : b ∈ (↑(b :: bs) : Multiset α) - ↑(a :: as) := by
        rw [Multiset.mem_sub, Multiset.coe_count, Multiset.coe_count, List.count_eq_zero.mpr
          hb_notin]; exact List.count_pos_iff.mpr List.mem_cons_self
      refine ⟨fun _ ↦ ⟨fun h0 ↦ Multiset.notMem_zero b (h0 ▸ hb_sub), fun y hy ↦ ⟨b, hb_sub, ?_⟩⟩,
        fun _ ↦ .rel hab⟩
      exact (List.mem_cons.mp (Multiset.mem_coe.mp (Multiset.mem_of_le (Multiset.sub_le_self _ _)
        hy))).elim (fun h ↦ h ▸ hab) fun hy' ↦ lt_of_le_of_lt (ha_max y hy') hab
    · have hsub₁ : (↑(a :: bs) : Multiset α) - ↑(a :: as) = ↑bs - ↑as := by
        ext x; simp only [Multiset.count_sub, Multiset.coe_count, List.count_cons]; omega
      have hsub₂ : (↑(a :: as) : Multiset α) - ↑(a :: bs) = ↑as - ↑bs := by
        ext x; simp only [Multiset.count_sub, Multiset.coe_count, List.count_cons]; omega
      rw [List.lex_cons_iff, hsub₁, hsub₂]
      exact listLex_lt_iff_multiset_sub (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2
    · have ha_notin : a ∉ b :: bs := fun hm ↦ (List.mem_cons.mp hm).elim
        (fun h ↦ (h ▸ hba).false) fun hm' ↦ (lt_of_lt_of_le hba (hb_max a hm')).false
      have ha_sub : a ∈ (↑(a :: as) : Multiset α) - ↑(b :: bs) := by
        rw [Multiset.mem_sub, Multiset.coe_count, Multiset.coe_count, List.count_eq_zero.mpr
          ha_notin]; exact List.count_pos_iff.mpr List.mem_cons_self
      refine ⟨fun hlex ↦ by cases hlex with
        | rel hab => exact (lt_asymm hab hba).elim | cons _ => exact (hba.ne rfl).elim,
        fun ⟨_, hdom⟩ ↦ ?_⟩
      obtain ⟨z, hz, haz⟩ := hdom a ha_sub
      exact (List.mem_cons.mp (Multiset.mem_coe.mp (Multiset.mem_of_le (Multiset.sub_le_self _ _)
        hz))).elim (fun h ↦ (lt_asymm hba (h ▸ haz)).elim)
        fun hz' ↦ (lt_of_lt_of_le (hba.trans haz) (hb_max z hz')).false.elim

/-- Descending-sorted-list lexicographic characterization of `IsDershowitzMannaLT`. -/
theorem isDershowitzMannaLT_iff_lex_sort_ge {α : Type u} [LinearOrder α] {M N : Multiset α} :
    Multiset.IsDershowitzMannaLT M N ↔ List.Lex (· < ·) (M.sort (· ≥ ·)) (N.sort (· ≥ ·)) := by
  rw [isDershowitzMannaLT_iff_sub_ne_zero]
  have hiff := listLex_lt_iff_multiset_sub (M.pairwise_sort (· ≥ ·)) (N.pairwise_sort (· ≥ ·))
  rw [M.sort_eq (· ≥ ·), N.sort_eq (· ≥ ·)] at hiff; exact hiff.symm

/-- `multisetDMCmp M N = .lt` if and only if `Multiset.IsDershowitzMannaLT M N`. -/
theorem multisetDMCmp_eq_lt_iff_isDershowitzMannaLT {α : Type u} [LinearOrder α]
    {M N : Multiset α} : multisetDMCmp M N = .lt ↔ Multiset.IsDershowitzMannaLT M N := by
  have := lawfulEqCmp_compare (α := α)
  rw [multisetDMCmp_apply, lexListCmp_eq_lt_iff_lex_of_rel (compare : α → α → Ordering)
    (fun a b ↦ compare_lt_iff_lt)]
  exact isDershowitzMannaLT_iff_lex_sort_ge.symm

/-- `Multiset.IsDershowitzMannaLT` is well-founded iff the base order `<` is well-founded. -/
theorem wellFounded_isDershowitzMannaLT_iff {α : Type u} [Preorder α] :
    WellFounded (Multiset.IsDershowitzMannaLT (α := α)) ↔
      WellFounded ((· < ·) : α → α → Prop) :=
  ⟨fun hwf ↦ Subrelation.wf (fun {a b} hab ↦ ⟨0, {a}, {b}, Multiset.singleton_ne_zero _,
      (zero_add _).symm, (zero_add _).symm, fun y hy ↦ by
        rw [Multiset.mem_singleton] at hy; subst hy; exact ⟨b, Multiset.mem_singleton_self _, hab⟩⟩)
      (InvImage.wf (fun a : α ↦ ({a} : Multiset α)) hwf),
    fun hwf ↦ @Multiset.wellFounded_isDershowitzMannaLT α _ hwf⟩

/-- Strict `multisetDMCmp` is well-founded iff `<` on `α` is well-founded. -/
theorem wellFounded_multisetDMCmp_iff {α : Type u} [LinearOrder α] :
    WellFounded (fun M N : Multiset α ↦ multisetDMCmp M N = .lt) ↔
      WellFounded ((· < ·) : α → α → Prop) := by
  have hfun : (fun M N : Multiset α ↦ multisetDMCmp M N = .lt) =
      Multiset.IsDershowitzMannaLT (α := α) :=
    funext fun M ↦ funext fun N ↦ propext multisetDMCmp_eq_lt_iff_isDershowitzMannaLT
  rw [hfun]; exact wellFounded_isDershowitzMannaLT_iff

/-- Well-order structure on `Multiset X` under `IsDershowitzMannaLT` when `X` is well-ordered. -/
theorem isWellOrder_isDershowitzMannaLT (X : Type u) [LinearOrder X] [WellFoundedLT X] :
    IsWellOrder (Multiset X) (Multiset.IsDershowitzMannaLT (α := X)) := by
  have hfun : Multiset.IsDershowitzMannaLT (α := X) = (fun M N ↦ multisetDMCmp M N = .lt) :=
    funext fun _ ↦ funext fun _ ↦ propext multisetDMCmp_eq_lt_iff_isDershowitzMannaLT.symm
  rw [hfun]
  exact @IsWellOrder.mk _ _
    (have := orientedCmp_multisetDMCmp (α := X); have := lawfulEqCmp_multisetDMCmp (α := X)
     trichotomous_cmp (multisetDMCmp (α := X)))
    ((wellFounded_multisetDMCmp_iff (α := X)).mpr wellFounded_lt)

/-! #### `DMOrder` wrapper and Cantor normal form `OrderIso` -/

/-- Type wrapper equipping `Multiset α` with the Dershowitz–Manna linear order. -/
@[ext] structure DMOrder (α : Type u) where
  /-- The underlying multiset. -/
  val : Multiset α

/-- Canonical equivalence wrapping a multiset in `DMOrder α`. -/
@[expose] def toDMOrder {α : Type u} : Multiset α ≃ DMOrder α :=
  ⟨fun M ↦ ⟨M⟩, fun x ↦ x.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Unwrapping `toDMOrder M` recovers `M`. -/
@[simp] theorem toDMOrder_val {α : Type u} (M : Multiset α) : (toDMOrder M).val = M := rfl
/-- Inverse of `toDMOrder` extracts the underlying multiset. -/
@[simp] theorem toDMOrder_symm_apply {α : Type u} (x : DMOrder α) : toDMOrder.symm x = x.val := rfl

/-- Decidable Dershowitz–Manna linear order on `DMOrder α`. -/
instance instLinearOrderDMOrder {α : Type u} [LinearOrder α] :
    LinearOrder (DMOrder α) :=
  let cmp : DMOrder α → DMOrder α → Ordering := fun x y ↦ multisetDMCmp x.val y.val
  have _ : Std.TransCmp cmp :=
    { toOrientedCmp := ⟨(orientedCmp_multisetDMCmp (α := α)).eq_swap⟩
      isLE_trans := (transCmp_multisetDMCmp (α := α)).isLE_trans }
  have _ : Std.LawfulEqCmp cmp :=
    { toReflCmp := ⟨(lawfulEqCmp_multisetDMCmp (α := α)).compare_self⟩
      eq_of_compare := fun h ↦ DMOrder.ext ((lawfulEqCmp_multisetDMCmp (α := α)).eq_of_compare h) }
  linearOrderOfCmp cmp

/-- Strict order on `DMOrder α` coincides with `Multiset.IsDershowitzMannaLT`. -/
theorem dmOrder_lt_iff {α : Type u} [LinearOrder α] {M N : Multiset α} :
    toDMOrder M < toDMOrder N ↔ Multiset.IsDershowitzMannaLT M N :=
  multisetDMCmp_eq_lt_iff_isDershowitzMannaLT

/-- Non-strict order on `DMOrder α` is equality or `Multiset.IsDershowitzMannaLT`. -/
theorem dmOrder_le_iff {α : Type u} [LinearOrder α] {M N : Multiset α} :
    toDMOrder M ≤ toDMOrder N ↔ M = N ∨ Multiset.IsDershowitzMannaLT M N := by
  rw [le_iff_eq_or_lt, toDMOrder.apply_eq_iff_eq, dmOrder_lt_iff]

/-- Well-foundedness of `DMOrder X` when `X` is well-ordered. -/
instance instWellFoundedLTDMOrder {X : Type u} [LinearOrder X] [WellFoundedLT X] :
    WellFoundedLT (DMOrder X) :=
  Subrelation.wf (fun {_ _} h ↦ dmOrder_lt_iff.mp h)
    (InvImage.wf DMOrder.val Multiset.wellFounded_isDershowitzMannaLT)

section CantorNormalFormIso

open Ordinal

/-- Ordinal value assigned to `M : Multiset X` by summing `ω ^ typein (<) a` over
`M.sort (· ≥ ·)`. -/
@[expose] noncomputable def cnfOrdinal {X : Type u} [LinearOrder X] [WellFoundedLT X]
    (M : Multiset X) : Ordinal.{u} :=
  (M.sort (· ≥ ·)).foldr (fun a o ↦ ω ^ typein (α := X) (· < ·) a + o) 0

private noncomputable def listCnf {X : Type u} [LinearOrder X] [WellFoundedLT X] :
    List X → Ordinal.{u}
  | [] => 0 | a :: l => ω ^ typein (α := X) (· < ·) a + listCnf l

private theorem cnfOrdinal_eq_listCnf {X : Type u} [LinearOrder X] [WellFoundedLT X]
    (M : Multiset X) : cnfOrdinal M = listCnf (M.sort (· ≥ ·)) := by
  dsimp only [cnfOrdinal]
  induction M.sort (· ≥ ·) with | nil => rfl | cons a l ih => simp [listCnf, ih]

/-- The Cantor normal form ordinal of the empty multiset is `0`. -/
@[simp] theorem cnfOrdinal_zero {X : Type u} [LinearOrder X] [WellFoundedLT X] :
    cnfOrdinal (0 : Multiset X) = 0 := by simp [cnfOrdinal]

private theorem listCnf_lt_of_forall_lt {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {b : X} : ∀ {l : List X}, (∀ x ∈ l, x < b) → listCnf l < ω ^ typein (α := X) (· < ·) b
  | [], _ => opow_pos _ omega0_pos
  | a :: _, hlt => isPrincipal_add_omega0_opow _ ((opow_lt_opow_iff_right one_lt_omega0).mpr
      ((typein_lt_typein (· < ·)).mpr (hlt a List.mem_cons_self)))
      (listCnf_lt_of_forall_lt fun x hx ↦ hlt x (List.mem_cons_of_mem _ hx))

private theorem listCnf_lt_omega0_opow_typeLT {X : Type u} [LinearOrder X] [WellFoundedLT X] :
    ∀ l : List X, listCnf l < ω ^ typeLT X
  | [] => opow_pos _ omega0_pos
  | a :: l => isPrincipal_add_omega0_opow (typeLT X)
    ((opow_lt_opow_iff_right one_lt_omega0).mpr (typein_lt_type _ a))
    (listCnf_lt_omega0_opow_typeLT l)

/-- Every multiset over `X` has Cantor normal form ordinal strictly below `ω ^ typeLT X`. -/
theorem cnfOrdinal_lt_omega0_opow_typeLT {X : Type u} [LinearOrder X] [WellFoundedLT X]
    (M : Multiset X) : cnfOrdinal M < ω ^ typeLT X := by
  rw [cnfOrdinal_eq_listCnf]; exact listCnf_lt_omega0_opow_typeLT _

private theorem listCnf_strictMono_of_lex {X : Type u} [LinearOrder X] [WellFoundedLT X] :
    ∀ {l₁ l₂ : List X}, l₁.Pairwise (· ≥ ·) → l₂.Pairwise (· ≥ ·) →
      List.Lex (· < ·) l₁ l₂ → listCnf l₁ < listCnf l₂
  | _, _, _, _, List.Lex.nil => (opow_pos _ omega0_pos).trans_le le_self_add
  | _ :: _, _ :: _, h₁, h₂, List.Lex.cons htail => add_lt_add_right
    (listCnf_strictMono_of_lex (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2 htail) _
  | _ :: _, _ :: _, h₁, _, List.Lex.rel hab =>
    (listCnf_lt_of_forall_lt fun x hx ↦ ((List.mem_cons.mp hx).elim (fun h ↦ h ▸ le_rfl)
      ((List.pairwise_cons.mp h₁).1 x)).trans_lt hab).trans_le le_self_add

private theorem exists_pairwise_listCnf_eq {X : Type u} [LinearOrder X] [WellFoundedLT X] :
    ∀ o : Ordinal.{u}, o < ω ^ typeLT X → ∃ l : List X, l.Pairwise (· ≥ ·) ∧ listCnf l = o
  | o, ho => by
    by_cases h0 : o = 0
    · subst h0; exact ⟨[], .nil, rfl⟩
    · have hlog_le : ω ^ log ω o ≤ o := opow_log_le_self ω h0
      have hlog_lt : log ω o < typeLT X :=
        (opow_lt_opow_iff_right one_lt_omega0).mp (hlog_le.trans_lt ho)
      let a : X := enum (α := X) (· < ·) ⟨log ω o, hlog_lt⟩
      have ha_eq : typein (α := X) (· < ·) a = log ω o := typein_enum _ hlog_lt
      let r : Ordinal.{u} := o - ω ^ log ω o; have hr_lt : r < o := sub_omega0_opow_log_lt h0
      obtain ⟨l', hl'pw, hl'eq⟩ := exists_pairwise_listCnf_eq r (hr_lt.trans ho)
      have ha_top : ∀ x ∈ l', a ≥ x := by
        cases l' with
        | nil => intro _ hx; cases hx
        | cons b l'' =>
          have hba : b ≤ a := by
            by_contra hlt
            have hpow_lt : ω ^ typein (α := X) (· < ·) a < ω ^ typein (α := X) (· < ·) b :=
              (opow_lt_opow_iff_right one_lt_omega0).mpr
                ((typein_lt_typein (· < ·)).mpr (lt_of_not_ge hlt))
            have ho_eq : o = r := by
              calc o = ω ^ log ω o + r := (Ordinal.add_sub_cancel_of_le hlog_le).symm
                _ = ω ^ typein (α := X) (· < ·) a + r := by rw [ha_eq]
                _ = r := add_of_omega0_opow_le hpow_lt (hl'eq ▸ le_self_add)
            exact hr_lt.ne ho_eq.symm
          intro x hx; exact (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hba)
            fun hx'' ↦ ((List.pairwise_cons.mp hl'pw).1 x hx'').trans hba
      refine ⟨a :: l', List.pairwise_cons.mpr ⟨ha_top, hl'pw⟩, ?_⟩
      change ω ^ typein (α := X) (· < ·) a + listCnf l' = o
      rw [ha_eq, hl'eq]; exact Ordinal.add_sub_cancel_of_le hlog_le
termination_by o => o

private theorem multiset_sort_ge_eq_self {X : Type u} [LinearOrder X]
    {l : List X} (hpw : l.Pairwise (· ≥ ·)) : (l : Multiset X).sort (· ≥ ·) = l :=
  (show List.Perm ((l : Multiset X).sort (· ≥ ·)) l by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq]).eq_of_pairwise' (Multiset.pairwise_sort _ _) hpw

/-- `cnfOrdinal` strictly preserves and reflects `Multiset.IsDershowitzMannaLT`. -/
theorem cnfOrdinal_strictMono_dm {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {M N : Multiset X} : Multiset.IsDershowitzMannaLT M N ↔ cnfOrdinal M < cnfOrdinal N := by
  have := isWellOrder_isDershowitzMannaLT X; simp only [cnfOrdinal_eq_listCnf]
  refine ⟨fun hMN ↦ listCnf_strictMono_of_lex (M.pairwise_sort _) (N.pairwise_sort _)
    (isDershowitzMannaLT_iff_lex_sort_ge.mp hMN), fun hlt ↦ ?_⟩
  rcases trichotomous_of (Multiset.IsDershowitzMannaLT (α := X)) M N with h | rfl | h
  · exact h
  · exact (lt_irrefl _ hlt).elim
  · exact (lt_asymm hlt (listCnf_strictMono_of_lex (N.pairwise_sort _) (M.pairwise_sort _)
      (isDershowitzMannaLT_iff_lex_sort_ge.mp h))).elim

/-- `cnfOrdinal` surjects onto the initial segment of ordinals below `ω ^ typeLT X`. -/
theorem cnfOrdinal_surjOn_Iio {X : Type u} [LinearOrder X] [WellFoundedLT X] :
    ∀ o < ω ^ typeLT X, ∃ M : Multiset X, cnfOrdinal M = o := fun o ho ↦ by
  obtain ⟨l, hpw, heq⟩ := exists_pairwise_listCnf_eq o ho
  exact ⟨(l : Multiset X), by rw [cnfOrdinal_eq_listCnf, multiset_sort_ge_eq_self hpw, heq]⟩

/-- Exact Cantor normal form relation isomorphism
`(Multiset X, IsDershowitzMannaLT) ≃r Set.Iio (ω ^ typeLT X)`. -/
@[expose] noncomputable def dmRelIsoIio (X : Type u) [LinearOrder X] [WellFoundedLT X] :
    Multiset.IsDershowitzMannaLT (α := X) ≃r
      (· < · : Set.Iio (ω ^ typeLT X) → Set.Iio (ω ^ typeLT X) → Prop) :=
  let f : Multiset X → Set.Iio (ω ^ typeLT X) :=
    fun M ↦ ⟨cnfOrdinal M, cnfOrdinal_lt_omega0_opow_typeLT M⟩
  have hinj : Function.Injective f := fun M N hMN ↦ by
    have := isWellOrder_isDershowitzMannaLT X
    have hval : cnfOrdinal M = cnfOrdinal N := congrArg Subtype.val hMN
    rcases trichotomous_of (Multiset.IsDershowitzMannaLT (α := X)) M N with h | rfl | h
    · exact (lt_irrefl _ (hval ▸ cnfOrdinal_strictMono_dm.mp h)).elim
    · rfl
    · exact (lt_irrefl _ (hval ▸ cnfOrdinal_strictMono_dm.mp h)).elim
  { toEquiv := Equiv.ofBijective f ⟨hinj, fun ⟨o, ho⟩ ↦
      let ⟨M, hM⟩ := cnfOrdinal_surjOn_Iio o ho; ⟨M, Subtype.ext hM⟩⟩
    map_rel_iff' := fun {M N} ↦ cnfOrdinal_strictMono_dm.symm }

/-- Exact Cantor normal form order isomorphism `DMOrder X ≃o Set.Iio (ω ^ typeLT X)`. -/
@[expose] noncomputable def dmOrderIsoIio (X : Type u) [LinearOrder X] [WellFoundedLT X] :
    DMOrder X ≃o Set.Iio (ω ^ typeLT X) :=
  { toEquiv := toDMOrder.symm.trans (dmRelIsoIio X).toEquiv
    map_rel_iff' := fun {x y} ↦ by
      change cnfOrdinal x.val ≤ cnfOrdinal y.val ↔ x ≤ y
      rw [le_iff_eq_or_lt, le_iff_eq_or_lt, ← cnfOrdinal_strictMono_dm, ← dmOrder_lt_iff,
        show toDMOrder x.val = x from rfl, show toDMOrder y.val = y from rfl]
      exact ⟨fun h ↦ h.elim (fun heq ↦ Or.inl (DMOrder.ext ((dmRelIsoIio X).injective
        (Subtype.ext heq : (⟨cnfOrdinal x.val, cnfOrdinal_lt_omega0_opow_typeLT x.val⟩ :
          Set.Iio (ω ^ typeLT X)) = ⟨cnfOrdinal y.val, _⟩)))) Or.inr,
        fun h ↦ h.elim (fun heq ↦ Or.inl (congrArg (fun z : DMOrder X ↦ cnfOrdinal z.val) heq))
          Or.inr⟩ }

/-- Pointwise ordinal value of `dmOrderIsoIio`. -/
theorem dmOrderIsoIio_apply {X : Type u} [LinearOrder X] [WellFoundedLT X] (x : DMOrder X) :
    (dmOrderIsoIio X x : Ordinal.{u}) = cnfOrdinal x.val := rfl

/-- The ordinal order type of `Multiset.IsDershowitzMannaLT` on `X` is `ω ^ typeLT X`. -/
theorem ordinalType_isDershowitzMannaLT (X : Type u) [LinearOrder X] [WellFoundedLT X] :
    @Ordinal.type (Multiset X) (Multiset.IsDershowitzMannaLT (α := X))
      (isWellOrder_isDershowitzMannaLT X) = ω ^ typeLT X := by
  let _ := isWellOrder_isDershowitzMannaLT X
  have h := (dmRelIsoIio X).ordinal_lift_type_eq
  rw [type_lt_Iio, lift_id'.{u, u + 1}] at h; exact lift_inj.mp h

/-- The ordinal order type of `DMOrder X` is `ω ^ typeLT X`. -/
theorem ordinalType_dmOrder (X : Type u) [LinearOrder X] [WellFoundedLT X] :
    typeLT (DMOrder X) = ω ^ typeLT X := by
  have h := (dmOrderIsoIio X).toRelIsoLT.ordinal_lift_type_eq
  rw [type_lt_Iio, lift_id'.{u, u + 1}] at h; exact lift_inj.mp h

end CantorNormalFormIso

/-- Bundled Dershowitz–Manna theorem: characterizations, `multisetDMCmp` agreement, and
well-foundedness equivalence. -/
theorem dershowitzManna_multisetCompare_wfStrict (X : Type u) [LinearOrder X] :
    (∀ M N : Multiset X,
      Multiset.IsDershowitzMannaLT M N ↔ List.Lex (· < ·) (M.sort (· ≥ ·)) (N.sort (· ≥ ·))) ∧
    (∀ M N : Multiset X,
      Multiset.IsDershowitzMannaLT M N ↔ N - M ≠ 0 ∧ ∀ y ∈ M - N, ∃ z ∈ N - M, y < z) ∧
    (∀ M N : Multiset X, multisetDMCmp M N = .lt ↔ Multiset.IsDershowitzMannaLT M N) ∧
    (WellFounded (Multiset.IsDershowitzMannaLT (α := X)) ↔
      WellFounded ((· < ·) : X → X → Prop)) :=
  ⟨fun _ _ ↦ isDershowitzMannaLT_iff_lex_sort_ge, fun _ _ ↦ isDershowitzMannaLT_iff_sub_ne_zero,
   fun _ _ ↦ multisetDMCmp_eq_lt_iff_isDershowitzMannaLT, wellFounded_isDershowitzMannaLT_iff⟩

/-! ### Section 4: `colexVsLex_finiteSet_comparisonDuality` -/

/-- Characteristic indicator vector `α → Bool` of a finite set `s : Finset α`. -/
@[expose] def indicatorVec {α : Type u} [DecidableEq α] (s : Finset α) (a : α) : Bool :=
  decide (a ∈ s)

/-- Order-dual characteristic indicator vector `αᵒᵈ → Bool` of `s : Finset α`. -/
@[expose] def dualIndicatorVec {α : Type u} [DecidableEq α] (s : Finset α) (a : αᵒᵈ) : Bool :=
  decide (OrderDual.ofDual a ∈ s)

/-- Unapplied definitional equation for `indicatorVec`. -/
theorem indicatorVec_def {α : Type u} [DecidableEq α] (s : Finset α) :
    indicatorVec s = fun a ↦ decide (a ∈ s) := rfl
/-- Pointwise evaluation of `indicatorVec`. -/
theorem indicatorVec_apply {α : Type u} [DecidableEq α] (s : Finset α) (a : α) :
    indicatorVec s a = decide (a ∈ s) := rfl
/-- Unapplied definitional equation for `dualIndicatorVec`. -/
theorem dualIndicatorVec_def {α : Type u} [DecidableEq α] (s : Finset α) :
    dualIndicatorVec s = fun a ↦ decide (OrderDual.ofDual a ∈ s) := rfl
/-- Pointwise evaluation of `dualIndicatorVec`. -/
theorem dualIndicatorVec_apply {α : Type u} [DecidableEq α] (s : Finset α) (a : αᵒᵈ) :
    dualIndicatorVec s a = decide (OrderDual.ofDual a ∈ s) := rfl

private theorem finset_sort_le_reverse_eq_sort_ge {α : Type u} [LinearOrder α] (s : Finset α) :
    (s.sort (· ≤ ·)).reverse = s.sort (· ≥ ·) := by
  have hperm : List.Perm (s.sort (· ≤ ·)).reverse (s.sort (· ≥ ·)) := by
    rw [← Multiset.coe_eq_coe, Multiset.coe_reverse]; simp
  exact hperm.eq_of_pairwise' (List.Pairwise.reverse (s.pairwise_sort (· ≤ ·)))
    (s.pairwise_sort (· ≥ ·))

/-- On finite sets (`Finset α`), colex order agrees with Dershowitz–Manna order on `s.1`. -/
theorem toColex_lt_iff_isDershowitzMannaLT {α : Type u} [LinearOrder α] (s t : Finset α) :
    toColex s < toColex t ↔ Multiset.IsDershowitzMannaLT s.1 t.1 := by
  rw [Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt, isDershowitzMannaLT_iff_sub_ne_zero]
  have hmem {A B : Finset α} {x : α} (hx : x ∈ A.1 - B.1) : x ∈ A ∧ x ∉ B := by
    refine ⟨Multiset.mem_of_le (Multiset.sub_le_self _ _) hx, fun hxB ↦ ?_⟩
    rw [Multiset.mem_sub] at hx
    have := Multiset.count_eq_one_of_mem B.nodup hxB
    have := Multiset.nodup_iff_count_le_one.mp A.nodup x; omega
  refine ⟨fun ⟨a, hat, has, hlt⟩ ↦ ?_, fun ⟨hne, hdom⟩ ↦ ?_⟩
  · have ha : a ∈ t.1 - s.1 := by
      rw [Multiset.mem_sub, Multiset.count_eq_zero_of_notMem has]; exact Multiset.count_pos.mpr hat
    exact ⟨fun h0 ↦ Multiset.notMem_zero a (h0 ▸ ha), fun y hy ↦
      let ⟨hys, hyt⟩ := hmem hy; ⟨a, ha, hlt y hys hyt⟩⟩
  · obtain ⟨w, hw⟩ := Multiset.exists_mem_of_ne_zero hne
    have hne' : (t \ s).Nonempty := ⟨w, Finset.mem_sdiff.mpr (hmem hw)⟩
    obtain ⟨hat, has⟩ := Finset.mem_sdiff.mp ((t \ s).max'_mem hne')
    refine ⟨(t \ s).max' hne', hat, has, fun b hbs hbt ↦ ?_⟩
    obtain ⟨z, hz, hbz⟩ := hdom b (by
      rw [Multiset.mem_sub, Multiset.count_eq_zero_of_notMem hbt]; exact Multiset.count_pos.mpr hbs)
    exact hbz.trans_le ((t \ s).le_max' z (Finset.mem_sdiff.mpr (hmem hz)))

/-- `finsetColexCmp s t = .lt` iff `toColex s < toColex t`. -/
theorem finsetColexCmp_eq_lt_iff_toColex_lt {α : Type u} [LinearOrder α] (s t : Finset α) :
    finsetColexCmp s t = .lt ↔ toColex s < toColex t := by
  have heq : finsetColexCmp s t = multisetDMCmp s.1 t.1 := by
    simp only [finsetColexCmp_apply, colexListCmp_apply, multisetDMCmp_apply,
      finset_sort_le_reverse_eq_sort_ge, Finset.sort_val]
  rw [heq, multisetDMCmp_eq_lt_iff_isDershowitzMannaLT, toColex_lt_iff_isDershowitzMannaLT]

/-- `(finsetColexCmp s t).isLE = true` iff `toColex s ≤ toColex t`. -/
theorem finsetColexCmp_isLE_iff_toColex_le {α : Type u} [LinearOrder α] (s t : Finset α) :
    (finsetColexCmp s t).isLE = true ↔ toColex s ≤ toColex t := by
  have := lawfulEqCmp_finsetColexCmp (α := α)
  rw [le_iff_eq_or_lt, ← finsetColexCmp_eq_lt_iff_toColex_lt]
  have h1 : (finsetColexCmp s t).isLE = true ↔
      finsetColexCmp s t = .lt ∨ finsetColexCmp s t = .eq := by
    cases finsetColexCmp s t <;> simp
  rw [h1, or_comm]
  exact or_congr ⟨fun h ↦ congrArg toColex
      (@Std.LawfulEqCmp.eq_of_compare _ finsetColexCmp _ s t h),
    fun h ↦ (toColex.injective h) ▸ @Std.ReflCmp.compare_self _ finsetColexCmp _ s⟩ Iff.rfl

private theorem notMem_of_lt_pairwise {α : Type u} [LinearOrder α] {a j : α} {l : List α}
    (hpw : (a :: l).Pairwise (· < ·)) (hj : j < a) : j ∉ a :: l := fun hm ↦
  (List.mem_cons.mp hm).elim (fun h ↦ (h ▸ hj).false)
    fun hm' ↦ (lt_asymm hj ((List.pairwise_cons.mp hpw).1 j hm')).elim

private theorem listLex_rev_iff_piLex_mem {α : Type u} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (List.Lex (fun a b ↦ b < a) l₁ l₂ ↔
        Pi.Lex (· < ·) (· < ·) (fun a ↦ decide (a ∈ l₁)) (fun a ↦ decide (a ∈ l₂)))
  | [], [], _, _ => by simp [Pi.Lex]
  | [], b :: bs, _, h₂ => by
    simp only [List.not_mem_nil, decide_false]
    exact ⟨fun _ ↦ ⟨b, fun j hj ↦ by simp [notMem_of_lt_pairwise h₂ hj], by simp⟩, fun _ ↦ .nil⟩
  | _ :: _, [], _, _ => ⟨fun h ↦ (List.not_lex_nil h).elim, fun ⟨i, _, hi⟩ ↦ by
    simp only [List.not_mem_nil, decide_false, Bool.lt_iff] at hi
    exact (Bool.false_ne_true hi.2).elim⟩
  | a :: as, b :: bs, h₁, h₂ => by
    have has := (List.pairwise_cons.mp h₁).2; have hbs := (List.pairwise_cons.mp h₂).2
    rcases lt_trichotomy a b with hab | rfl | hba
    · refine ⟨fun h ↦ match h with
        | .rel hba => (lt_asymm hab hba).elim | .cons _ => (hab.ne rfl).elim,
        fun ⟨i, heq, hi⟩ ↦ ?_⟩
      by_cases hia : i < a
      · simp [notMem_of_lt_pairwise h₁ hia, notMem_of_lt_pairwise h₂ (hia.trans hab)] at hi
      · rcases eq_or_lt_of_le (le_of_not_gt hia) with rfl | hlt
        · have h2 := notMem_of_lt_pairwise h₂ hab
          simp only [List.mem_cons_self, decide_true, h2, decide_false, Bool.lt_iff] at hi
          exact absurd hi.2 (by decide)
        · have hEq := heq a hlt; simp [notMem_of_lt_pairwise h₂ hab] at hEq
    · have ha1 : a ∉ as := fun hm ↦ ((List.pairwise_cons.mp h₁).1 a hm).false
      have ha2 : a ∉ bs := fun hm ↦ ((List.pairwise_cons.mp h₂).1 a hm).false
      have htail := listLex_rev_iff_piLex_mem has hbs
      have : Std.Irrefl (fun x y : α ↦ y < x) := ⟨fun _ h ↦ h.false⟩
      rw [List.lex_cons_iff]
      refine ⟨fun hlex ↦ ?_, fun ⟨i, heq, hi⟩ ↦ ?_⟩
      · obtain ⟨i, heq, hi⟩ := htail.mp hlex
        have hai : a < i := (List.pairwise_cons.mp h₂).1 i (of_decide_eq_true (Bool.lt_iff.mp hi).2)
        refine ⟨i, fun j hj ↦ ?_, by simpa [hai.ne'] using hi⟩
        rcases lt_trichotomy j a with hlt | rfl | hgt
        · simp [notMem_of_lt_pairwise h₁ hlt, notMem_of_lt_pairwise h₂ hlt]
        · simp
        · simpa [hgt.ne'] using heq j hj
      · have hai : a < i := by
          by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hia
          · simp at hi
          · simp [notMem_of_lt_pairwise h₁ hia, notMem_of_lt_pairwise h₂ hia] at hi
        refine htail.mpr ⟨i, fun j hj ↦ ?_, by simpa [hai.ne'] using hi⟩
        by_cases hja : j ≤ a
        · rcases eq_or_lt_of_le hja with rfl | hja'
          · simp [ha1, ha2]
          · simp [show j ∉ as from fun hm ↦ lt_asymm hja' ((List.pairwise_cons.mp h₁).1 j hm),
              show j ∉ bs from fun hm ↦ lt_asymm hja' ((List.pairwise_cons.mp h₂).1 j hm)]
        · simpa [(not_le.mp hja).ne'] using heq j hj
    · refine ⟨fun _ ↦ ⟨b, fun j hj ↦ ?_, ?_⟩, fun _ ↦ .rel hba⟩
      · simp [notMem_of_lt_pairwise h₁ (hj.trans hba), notMem_of_lt_pairwise h₂ hj]
      · simp [notMem_of_lt_pairwise h₁ hba]

/-- Indicator-vector `Pi.Lex` characterization of `finsetVecLexCmp`. -/
theorem finsetVecLexCmp_eq_lt_iff_piLex_indicator {α : Type u} [LinearOrder α]
    (s t : Finset α) :
    finsetVecLexCmp s t = .lt ↔ Pi.Lex (· < ·) (· < ·) (indicatorVec s) (indicatorVec t) := by
  have := @lawfulEqCmp_reverseCmp α (compare : α → α → Ordering) lawfulEqCmp_compare
  rw [finsetVecLexCmp_apply, lexListCmp_eq_lt_iff_lex_of_rel
    (reverseCmp (compare : α → α → Ordering))
    (fun a b ↦ by rw [reverseCmp_apply, compare_lt_iff_lt])]
  have hs : (fun a ↦ decide (a ∈ s.sort (· ≤ ·))) = indicatorVec s :=
    funext fun _ ↦ by simp [indicatorVec_apply]
  have ht : (fun a ↦ decide (a ∈ t.sort (· ≤ ·))) = indicatorVec t :=
    funext fun _ ↦ by simp [indicatorVec_apply]
  simpa only [hs, ht] using
    listLex_rev_iff_piLex_mem (s.sortedLT_sort).pairwise (t.sortedLT_sort).pairwise

private theorem finset_sort_map_toDual {α : Type u} [LinearOrder α] (s : Finset α) :
    (s.map OrderDual.toDual.toEmbedding).sort (· ≤ ·) = (s.sort (· ≥ ·)).map OrderDual.toDual :=
  (Finset.map_sort OrderDual.toDual.toEmbedding s (· ≥ ·) (· ≤ ·)
    fun _ _ _ _ ↦ OrderDual.toDual_le_toDual.symm).symm

private theorem lexListCmp_map_toDual {α : Type u} [LinearOrder α] :
    ∀ l₁ l₂ : List α, lexListCmp (reverseCmp (compare : αᵒᵈ → αᵒᵈ → Ordering))
      (l₁.map OrderDual.toDual) (l₂.map OrderDual.toDual) = lexListCmp compare l₁ l₂
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | _ :: as, _ :: bs => by
    simp only [List.map_cons, lexListCmp_cons_cons, reverseCmp_apply, lexListCmp_map_toDual as bs]
    rfl

/-- `finsetVecLexCmp` on order-dual images coincides with `finsetColexCmp`. -/
theorem finsetVecLexCmp_dual_eq_finsetColexCmp {α : Type u} [LinearOrder α] (s t : Finset α) :
    finsetVecLexCmp (s.map OrderDual.toDual.toEmbedding) (t.map OrderDual.toDual.toEmbedding) =
      finsetColexCmp s t := by
  simp only [finsetVecLexCmp_apply, finsetColexCmp_apply, colexListCmp_apply,
    finset_sort_map_toDual, finset_sort_le_reverse_eq_sort_ge]
  exact lexListCmp_map_toDual (s.sort (· ≥ ·)) (t.sort (· ≥ ·))

/-- Order-dual indicator-vector duality for colex order on `Finset α`. -/
theorem toColex_lt_iff_piLex_dualIndicator {α : Type u} [LinearOrder α] (s t : Finset α) :
    toColex s < toColex t ↔ Pi.Lex (· < ·) (· < ·) (dualIndicatorVec s) (dualIndicatorVec t) := by
  rw [← finsetColexCmp_eq_lt_iff_toColex_lt, ← finsetVecLexCmp_dual_eq_finsetColexCmp,
    finsetVecLexCmp_eq_lt_iff_piLex_indicator]
  have h1 : indicatorVec (s.map OrderDual.toDual.toEmbedding) = dualIndicatorVec s :=
    funext fun _ ↦ by simp [indicatorVec_apply, dualIndicatorVec_apply]
  have h2 : indicatorVec (t.map OrderDual.toDual.toEmbedding) = dualIndicatorVec t :=
    funext fun _ ↦ by simp [indicatorVec_apply, dualIndicatorVec_apply]
  rw [h1, h2]

private theorem min'_symmDiff_map_toDual {α : Type u} [LinearOrder α] {s t : Finset α}
    (hst : s ≠ t) :
    (symmDiff (s.map OrderDual.toDual.toEmbedding)
      (t.map OrderDual.toDual.toEmbedding)).min'
        (Finset.symmDiff_nonempty.mpr (by simpa [Finset.map_inj] using hst)) =
      OrderDual.toDual ((symmDiff s t).max' (Finset.symmDiff_nonempty.mpr hst)) := by
  apply le_antisymm
  · have hm := Finset.mem_symmDiff.mp
      ((symmDiff s t).max'_mem (Finset.symmDiff_nonempty.mpr hst))
    exact Finset.min'_le _ _ (by rw [Finset.mem_symmDiff]; simpa using hm)
  · refine Finset.le_min' _ _ _ fun y hy ↦ OrderDual.toDual_le_toDual.mpr
      (Finset.le_max' _ (OrderDual.ofDual y) ?_)
    rw [Finset.mem_symmDiff] at hy ⊢; simpa using hy

/-- Order-dual minimum symmetric-difference characterization of colex order. -/
theorem toColex_lt_iff_min'_symmDiff_dual {α : Type u} [LinearOrder α] (s t : Finset α) :
    toColex s < toColex t ↔ ∃ h : s ≠ t,
      (symmDiff (s.map OrderDual.toDual.toEmbedding)
        (t.map OrderDual.toDual.toEmbedding)).min'
          (Finset.symmDiff_nonempty.mpr (by simpa [Finset.map_inj] using h)) ∈
        t.map OrderDual.toDual.toEmbedding := by
  rw [Finset.Colex.toColex_lt_toColex_iff_max'_mem]
  exact ⟨fun ⟨hst, h⟩ ↦ ⟨hst, by rw [min'_symmDiff_map_toDual hst]; simpa using h⟩,
    fun ⟨hst, h⟩ ↦ ⟨hst, by rw [min'_symmDiff_map_toDual hst] at h; simpa using h⟩⟩

private theorem listLex_gt_swap_iff_lt_of_length_eq {α : Type u} [LT α] :
    ∀ {l₁ l₂ : List α}, l₁.length = l₂.length →
      (List.Lex (fun a b : α ↦ b < a) l₁ l₂ ↔ List.Lex (· < ·) l₂ l₁)
  | [], [], _ => by simp
  | _ :: _, _ :: _, hlen => by
    have ih := listLex_gt_swap_iff_lt_of_length_eq (Nat.succ_inj.mp hlen)
    exact ⟨fun h ↦ by cases h with | rel h => exact .rel h | cons ht => exact .cons (ih.mp ht),
      fun h ↦ by cases h with | rel h => exact .rel h | cons ht => exact .cons (ih.mpr ht)⟩

private theorem listLex_map_toDual_iff {α : Type u} [Preorder α] (l₁ l₂ : List α) :
    List.Lex (· < ·) (l₁.map OrderDual.toDual) (l₂.map OrderDual.toDual) ↔
      List.Lex (fun a b : α ↦ b < a) l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp
  | cons a as ih => cases l₂ with
    | nil => simp
    | cons b bs =>
      have : Std.Irrefl (· < · : αᵒᵈ → αᵒᵈ → Prop) := ⟨fun x ↦ lt_irrefl (OrderDual.ofDual x)⟩
      have : Std.Irrefl (fun x y : α ↦ y < x) := ⟨fun x ↦ lt_irrefl x⟩
      rcases eq_or_ne a b with rfl | hab
      · rw [List.map_cons, List.map_cons, List.lex_cons_iff, List.lex_cons_iff, ih bs]
      · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · cases h with
          | rel hlt => exact .rel (OrderDual.toDual_lt_toDual.mp hlt)
          | cons _ => exact (hab rfl).elim
        · cases h with
          | rel hba => exact .rel (OrderDual.toDual_lt_toDual.mpr hba)
          | cons _ => exact (hab rfl).elim

/-- Equal-cardinality sorted-list reversal duality for colex order on `Finset α`. -/
theorem toColex_lt_iff_lex_sort_dual_of_card_eq {α : Type u} [LinearOrder α]
    {s t : Finset α} (hcard : s.card = t.card) :
    toColex s < toColex t ↔
      List.Lex (· < ·) ((t.map OrderDual.toDual.toEmbedding).sort (· ≤ ·))
        ((s.map OrderDual.toDual.toEmbedding).sort (· ≤ ·)) := by
  rw [finset_sort_map_toDual, finset_sort_map_toDual, listLex_map_toDual_iff,
    listLex_gt_swap_iff_lt_of_length_eq (by simp [hcard]), ← Finset.sort_val, ← Finset.sort_val,
    ← isDershowitzMannaLT_iff_lex_sort_ge, toColex_lt_iff_isDershowitzMannaLT]

/-- Equal-cardinality characterization of `finsetColexCmp` via `revlexListCmp`. -/
theorem finsetColexCmp_eq_revlex_sort_of_card_eq {α : Type u} [LinearOrder α]
    {s t : Finset α} (hcard : s.card = t.card) :
    finsetColexCmp s t = revlexListCmp compare (t.sort (· ≤ ·)) (s.sort (· ≤ ·)) := by
  have hlen : (s.sort (· ≤ ·)).length = (t.sort (· ≤ ·)).length := by simp [hcard]
  rw [finsetColexCmp_apply, ← Ordering.swap_swap (o := colexListCmp compare _ _),
    ← revlexListCmp_eq_swap_colexListCmp compare hlen,
    ← (orientedCmp_revlexListCmp (compare : α → α → Ordering)).eq_swap]

/-- Complementation duality for strict colex order on `[Fintype α]`. -/
theorem toColex_lt_toColex_compl_iff {α : Type u} [LinearOrder α] [Fintype α]
    (s t : Finset α) : toColex s < toColex t ↔ toColex tᶜ < toColex sᶜ := by
  simp only [Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt, Finset.mem_compl, not_not]
  exact ⟨fun ⟨a, hat, has, hlt⟩ ↦ ⟨a, has, hat, fun b hbt hbs ↦ hlt b hbs hbt⟩,
    fun ⟨a, has, hat, hlt⟩ ↦ ⟨a, hat, has, fun b hbs hbt ↦ hlt b hbt hbs⟩⟩

/-- Complementation duality for non-strict colex order on `[Fintype α]`. -/
theorem toColex_le_toColex_compl_iff {α : Type u} [LinearOrder α] [Fintype α]
    (s t : Finset α) : toColex s ≤ toColex t ↔ toColex tᶜ ≤ toColex sᶜ := by
  rw [le_iff_eq_or_lt, le_iff_eq_or_lt, EmbeddingLike.apply_eq_iff_eq,
    EmbeddingLike.apply_eq_iff_eq, compl_inj_iff, eq_comm, toColex_lt_toColex_compl_iff]

/-- Complementation duality for `finsetColexCmp` on `[Fintype α]`. -/
theorem finsetColexCmp_compl {α : Type u} [LinearOrder α] [Fintype α] (s t : Finset α) :
    finsetColexCmp tᶜ sᶜ = finsetColexCmp s t := by
  have := lawfulEqCmp_finsetColexCmp (α := α); have := orientedCmp_finsetColexCmp (α := α)
  cases h : finsetColexCmp s t
  · exact (finsetColexCmp_eq_lt_iff_toColex_lt _ _).mpr
      ((toColex_lt_toColex_compl_iff s t).mp ((finsetColexCmp_eq_lt_iff_toColex_lt _ _).mp h))
  · obtain rfl : s = t := Std.LawfulEqCmp.eq_of_compare h; exact Std.ReflCmp.compare_self
  · have hcomp : finsetColexCmp sᶜ tᶜ = .lt := (finsetColexCmp_eq_lt_iff_toColex_lt _ _).mpr
      ((toColex_lt_toColex_compl_iff t s).mp ((finsetColexCmp_eq_lt_iff_toColex_lt _ _).mp
        (by rw [Std.OrientedCmp.eq_swap (cmp := finsetColexCmp) (a := t) (b := s), h]; rfl)))
    rw [Std.OrientedCmp.eq_swap (cmp := finsetColexCmp) (a := tᶜ) (b := sᶜ), hcomp]; rfl

/-- `Finset ℕ` binary / geometric-sum bridge for `finsetColexCmp`. -/
theorem finsetColexCmp_nat_eq_lt_iff_geomSum_lt {s t : Finset ℕ} {n : ℕ} (hn : 2 ≤ n) :
    finsetColexCmp s t = .lt ↔ ∑ i ∈ s, n ^ i < ∑ i ∈ t, n ^ i := by
  rw [finsetColexCmp_eq_lt_iff_toColex_lt, Finset.geomSum_lt_geomSum_iff_toColex_lt_toColex hn]

/-- `finsetColexCmp` on `Finset ℕ` coincides with comparing binary evaluations `∑ i ∈ s, 2 ^ i`. -/
theorem finsetColexCmp_nat_eq_compare_binary (s t : Finset ℕ) :
    finsetColexCmp s t = compare (∑ i ∈ s, 2 ^ i) (∑ i ∈ t, 2 ^ i) := by
  have := orientedCmp_finsetColexCmp (α := ℕ)
  rcases lt_trichotomy (∑ i ∈ s, 2 ^ i) (∑ i ∈ t, 2 ^ i) with h | h | h
  · rw [compare_lt_iff_lt.mpr h, (finsetColexCmp_nat_eq_lt_iff_geomSum_lt (n := 2) le_rfl).mpr h]
  · obtain rfl : s = t := Finset.geomSum_injective (n := 2) le_rfl h
    rw [compare_eq_iff_eq.mpr h]; exact (lawfulEqCmp_finsetColexCmp (α := ℕ)).compare_self
  · rw [compare_gt_iff_gt.mpr h, Std.OrientedCmp.eq_swap (cmp := finsetColexCmp) (a := s)
      (b := t), (finsetColexCmp_nat_eq_lt_iff_geomSum_lt (n := 2) le_rfl).mpr h]; rfl

/-- Bundled colex vs. lex finite-set comparison duality theorem. -/
theorem colexVsLex_finiteSet_comparisonDuality {α : Type u} [LinearOrder α] [Fintype α]
    (s t : Finset α) :
    (toColex s < toColex t ↔
      Pi.Lex (· < ·) (· < ·) (dualIndicatorVec s) (dualIndicatorVec t)) ∧
    (s.card = t.card → (toColex s < toColex t ↔
      List.Lex (· < ·) ((t.map OrderDual.toDual.toEmbedding).sort (· ≤ ·))
        ((s.map OrderDual.toDual.toEmbedding).sort (· ≤ ·)))) ∧
    (toColex s < toColex t ↔ toColex tᶜ < toColex sᶜ) :=
  ⟨toColex_lt_iff_piLex_dualIndicator s t,
   fun hcard ↦ toColex_lt_iff_lex_sort_dual_of_card_eq hcard, toColex_lt_toColex_compl_iff s t⟩

/-! ### Section 5: Explicit non-degenerate positive and negative witnesses -/

private theorem witness_fin3_combinators :
    lexPairCmp compare compare ((0 : Fin 3), (2 : Fin 3)) (1, 0) = .lt ∧
    reverseCmp compare (0 : Fin 3) 2 = .gt ∧ lexListCmp compare [(0 : Fin 3), 2] [1] = .lt ∧
    shortlexCmp compare [(1 : Fin 3)] [0, 0] = .lt ∧
    colexListCmp compare [(0 : Fin 3), 2] [1, 2] = .lt ∧
    revlexListCmp compare [(1 : Fin 3), 2] [0, 2] = .lt ∧
    finsetColexCmp ({0, 2} : Finset (Fin 3)) {1, 2} = .lt ∧
    finsetVecLexCmp ({0, 2} : Finset (Fin 3)) {1, 2} = .gt ∧
    multisetDMCmp ({0, 0, 1} : Multiset (Fin 3)) {2} = .lt ∧
    Multiset.IsDershowitzMannaLT ({0, 0, 1} : Multiset (Fin 3)) {2} := by
  have := orientedCmp_finsetVecLexCmp (α := Fin 3)
  have hdm : Multiset.IsDershowitzMannaLT ({0, 0, 1} : Multiset (Fin 3)) {2} :=
    ⟨0, {0, 0, 1}, {2}, by decide, (zero_add _).symm, (zero_add _).symm,
      fun y hy ↦ by fin_cases y <;> simp at hy <;> decide⟩
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    (finsetColexCmp_eq_lt_iff_toColex_lt _ _).mpr (by decide), ?_,
    (multisetDMCmp_eq_lt_iff_isDershowitzMannaLT).mpr hdm, hdm⟩
  have hlt : finsetVecLexCmp ({1, 2} : Finset (Fin 3)) {0, 2} = .lt := by
    rw [finsetVecLexCmp_eq_lt_iff_piLex_indicator]
    refine ⟨0, fun j hj ↦ ?_, by decide⟩; fin_cases j <;> simp at hj
  rw [Std.OrientedCmp.eq_swap (cmp := finsetVecLexCmp) (a := {0, 2}) (b := {1, 2}), hlt]; rfl

private theorem witness_shortlex_empty_type_one :
    let cmp : Empty → Empty → Ordering := fun a _ ↦ Empty.elim a
    have _ : Std.TransCmp cmp :=
      { eq_swap := fun {a} ↦ Empty.elim a, isLE_trans := fun {a} ↦ Empty.elim a }
    have _ : Std.LawfulEqCmp cmp :=
      { compare_self := fun {a} ↦ Empty.elim a, eq_of_compare := fun {a} ↦ Empty.elim a }
    @Ordinal.type (List Empty) (fun x y ↦ shortlexCmp cmp x y = .lt)
      (isWellOrder_shortlexCmp_finite cmp) = 1 ∧
    @Ordinal.type (List Empty) (fun x y ↦ shortlexCmp cmp x y = .lt)
      (isWellOrder_shortlexCmp_finite cmp) ≠ Ordinal.omega0.{0} := by
  intro cmp _ _
  have hsub : Subsingleton (List Empty) := ⟨fun l₁ l₂ ↦ match l₁, l₂ with
    | [], [] => rfl | a :: _, _ | _, a :: _ => Empty.elim a⟩
  have h1 : @Ordinal.type (List Empty) (fun x y ↦ shortlexCmp cmp x y = .lt)
      (isWellOrder_shortlexCmp_finite cmp) = 1 :=
    @Ordinal.type_eq_one_of_unique (List Empty) _ (isWellOrder_shortlexCmp_finite cmp) ⟨[]⟩ hsub
  exact ⟨h1, by rw [h1]; exact Ordinal.one_lt_omega0.ne⟩

private theorem witness_shortlex_nat_type_gt_omega0 :
    Ordinal.omega0.{0} <
      @Ordinal.type (List ℕ) (fun x y ↦ shortlexCmp compare x y = .lt)
        (isWellOrder_shortlexCmp compare (by
          simpa [show (fun a b : ℕ ↦ compare a b = .lt) = (· < ·) from
            funext fun _ ↦ funext fun _ ↦ propext compare_lt_iff_lt] using wellFounded_lt)) := by
  open Ordinal in
  have hwfN : WellFounded (fun a b : ℕ ↦ compare a b = .lt) := by
    simpa [show (fun a b : ℕ ↦ compare a b = .lt) = (· < ·) from
      funext fun _ ↦ funext fun _ ↦ propext compare_lt_iff_lt] using wellFounded_lt
  let _ := isWellOrder_shortlexCmp (α := ℕ) compare hwfN
  let r : List ℕ → List ℕ → Prop := fun x y ↦ shortlexCmp compare x y = .lt
  let f : ℕ ⊕ₗ PUnit.{1} → List ℕ :=
    (Sum.elim (fun n ↦ [n]) (fun _ ↦ [0, 0]) : ℕ ⊕ PUnit.{1} → List ℕ) ∘ ofLex
  have hf : RelEmbedding (· < · : ℕ ⊕ₗ PUnit.{1} → ℕ ⊕ₗ PUnit.{1} → Prop) r :=
    RelEmbedding.ofMonotone f fun {x y} hxy ↦ by
      have hxy' : toLex (ofLex x) < toLex (ofLex y) := by simpa using hxy
      cases hx : (ofLex x : ℕ ⊕ PUnit.{1}) <;> cases hy : (ofLex y : ℕ ⊕ PUnit.{1})
      · rw [hx, hy] at hxy'; simp [r, f, hx, hy, shortlexCmp_apply,
          compare_lt_iff_lt.mpr (Sum.Lex.inl_lt_inl_iff.mp hxy')]
      · simp [r, f, hx, hy, shortlexCmp_apply, compare_lt_iff_lt.mpr (by decide : (1 : ℕ) < 2)]
      · rw [hx, hy] at hxy'; exact absurd hxy' Sum.Lex.not_inr_lt_inl
      · rw [hx, hy] at hxy'; exact absurd hxy' (lt_irrefl _)
  have hle : typeLT (ℕ ⊕ₗ PUnit.{1}) ≤ type r := hf.ordinal_type_le
  rw [type_lt_sum_lex, type_nat_lt, type_eq_one_of_unique (· < ·)] at hle
  exact (Order.lt_succ omega0.{0}).trans_le hle

private theorem witness_lexListCmp_not_right_monoidMono :
    lexListCmp compare ([0] : List ℕ) [0, 0] = .lt ∧
    lexListCmp compare ([0] ++ [1] : List ℕ) ([0, 0] ++ [1]) = .gt := ⟨by decide, by decide⟩

private theorem witness_colex_unequal_card_separation :
    toColex ({1} : Finset ℕ) < toColex ({0, 1} : Finset ℕ) ∧
    ¬ List.Lex (· < ·)
      ((({0, 1} : Finset ℕ).map OrderDual.toDual.toEmbedding).sort (· ≤ ·))
      ((({1} : Finset ℕ).map OrderDual.toDual.toEmbedding).sort (· ≤ ·)) := by
  refine ⟨Finset.Colex.toColex_lt_toColex_of_ssubset (by decide), ?_⟩
  rw [finset_sort_map_toDual, finset_sort_map_toDual, listLex_map_toDual_iff]
  have h1 : ({0, 1} : Finset ℕ).sort (· ≥ ·) = [1, 0] :=
    (({0, 1} : Finset ℕ).sortedGT_sort).eq_of_mem_iff (by decide) fun _ ↦ by
      simp [Finset.mem_sort]; omega
  rw [h1, show ({1} : Finset ℕ).sort (· ≥ ·) = [1] by simp]
  intro h; cases h with | rel hlt => exact lt_irrefl 1 hlt | cons ht => cases ht

private theorem witness_int_not_wellFounded :
    ¬ WellFounded (fun x y : List ℤ ↦ shortlexCmp compare x y = .lt) ∧
    ¬ WellFounded (Multiset.IsDershowitzMannaLT (α := ℤ)) := by
  have hwfZ : ¬ WellFounded ((· < ·) : ℤ → ℤ → Prop) :=
    (RelEmbedding.natGT (fun n : ℕ ↦ -(n : ℤ)) fun n ↦ by zify; omega).not_wellFounded
  exact ⟨by rw [shortlexCmp_wellFounded_iff]; simpa [show (fun a b : ℤ ↦ compare a b = .lt) =
      (· < ·) from funext fun _ ↦ funext fun _ ↦ propext compare_lt_iff_lt] using hwfZ,
    by rwa [wellFounded_isDershowitzMannaLT_iff]⟩

end PaperLib.Order.Compare.ShortlexMultiset
