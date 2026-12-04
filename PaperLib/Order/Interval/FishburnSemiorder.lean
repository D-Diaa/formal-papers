module

public import PaperLib.Combinatorics.Enumerative.Fishburn.IntervalOrder
public import PaperLib.Order.Interval.Semiorder
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.List.TFAE

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Interval Orders, Semiorders, and Catalan Enumeration

This module develops Fishburn's interval-order representation theorem for countable posets,
the Scott--Suppes unit-interval representation theorem for finite semiorders via Bellman--Ford
potentials, and the Catalan enumeration of unlabeled finite semiorders.

All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.Order.GreeneBollobasFishburn.IsRealIntervalRep`,
  `PaperLib.Order.GreeneBollobasFishburn.IsIntervalOrder`: real closed-interval representations
  `[l x, r x]` with `x < y ↔ r x < l y`.
- `PaperLib.Order.GreeneBollobasFishburn.IsTwoPlusTwoFree`,
  `PaperLib.Order.GreeneBollobasFishburn.TwoPlusTwoPoset`: `(2 + 2)`-free posets, induced `2 + 2`
  avoidance, and linear ordering of strict down-sets.
- `PaperLib.Order.GreeneBollobasFishburn.fishburn_intervalOrder_iff_twoPlusTwoFree`,
  `PaperLib.Order.GreeneBollobasFishburn.fishburn_tfae`: Fishburn's theorem for countable posets.
- `PaperLib.Order.GreeneBollobasFishburn.IsThreePlusOneFree`,
  `PaperLib.Order.GreeneBollobasFishburn.ThreePlusOnePoset`,
  `PaperLib.Order.GreeneBollobasFishburn.IsSemiorder`: `(3 + 1)`-free posets, semiorders, and
  bridge to `Order.IsSemiorder`.
- `PaperLib.Order.GreeneBollobasFishburn.IsUnitIntervalRep`,
  `PaperLib.Order.GreeneBollobasFishburn.scottSuppes_semiorder_unitInterval_iff`: Scott--Suppes
  theorem for finite semiorders.
- `PaperLib.Order.GreeneBollobasFishburn.SemiorderCode`,
  `PaperLib.Order.GreeneBollobasFishburn.FinSemiorder`,
  `PaperLib.Order.GreeneBollobasFishburn.SemiorderClass`,
  `PaperLib.Order.GreeneBollobasFishburn.semiorderClassEquivCode`,
  `PaperLib.Order.GreeneBollobasFishburn.card_semiorderClass_eq_catalan`: Catalan enumeration `C_n`.
-/

public section

namespace PaperLib.Order.GreeneBollobasFishburn

section IntervalOrders

/-- A pair of real-valued endpoint functions `l, r : α → ℝ` is a real interval representation
of a relation `<` on `α` if `l x ≤ r x` for all `x` and `x < y ↔ r x < l y` for all `x, y`. -/
def IsRealIntervalRep {α : Type*} [LT α] (l r : α → ℝ) : Prop :=
  (∀ x, l x ≤ r x) ∧ ∀ x y, x < y ↔ r x < l y

/-- Definitional equality expanding `IsRealIntervalRep`. -/
theorem isRealIntervalRep_def {α : Type*} [LT α] (l r : α → ℝ) :
    IsRealIntervalRep l r = ((∀ x, l x ≤ r x) ∧ ∀ x y, x < y ↔ r x < l y) := by rfl

/-- Characterization of `IsRealIntervalRep`. -/
theorem isRealIntervalRep_iff {α : Type*} [LT α] {l r : α → ℝ} :
    IsRealIntervalRep l r ↔ (∀ x, l x ≤ r x) ∧ ∀ x y, x < y ↔ r x < l y := Iff.rfl

/-- A partial order `α` is an interval order if it admits a real interval representation. -/
def IsIntervalOrder (α : Type*) [PartialOrder α] : Prop := ∃ l r : α → ℝ, IsRealIntervalRep l r

/-- Definitional equality expanding `IsIntervalOrder`. -/
theorem isIntervalOrder_def (α : Type*) [PartialOrder α] :
    IsIntervalOrder α = ∃ l r : α → ℝ, IsRealIntervalRep l r := by rfl

/-- Characterization of `IsIntervalOrder`. -/
theorem isIntervalOrder_iff (α : Type*) [PartialOrder α] :
    IsIntervalOrder α ↔ ∃ l r : α → ℝ, IsRealIntervalRep l r := Iff.rfl

/-- Being an interval order transfers across order isomorphisms. -/
theorem isIntervalOrder_of_orderIso {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) (h : IsIntervalOrder α) : IsIntervalOrder β := by
  rcases h with ⟨l, r, hlr, hlt⟩
  exact ⟨fun b ↦ l (e.symm b), fun b ↦ r (e.symm b), fun _ ↦ hlr _, fun _ _ ↦ by
    rw [← e.symm.lt_iff_lt, hlt]⟩

/-- A partial order `α` is an interval order if and only if its order dual `αᵒᵈ` is. -/
theorem isIntervalOrder_dual_iff (α : Type*) [PartialOrder α] :
    IsIntervalOrder αᵒᵈ ↔ IsIntervalOrder α :=
  ⟨fun ⟨l, r, hlr, hlt⟩ ↦ ⟨fun a ↦ -r (OrderDual.toDual a), fun a ↦ -l (OrderDual.toDual a),
      fun _ ↦ neg_le_neg (hlr _), fun _ _ ↦ by rw [← OrderDual.toDual_lt_toDual, hlt,
        neg_lt_neg_iff]⟩,
   fun ⟨l, r, hlr, hlt⟩ ↦ ⟨fun a ↦ -r (OrderDual.ofDual a), fun a ↦ -l (OrderDual.ofDual a),
      fun _ ↦ neg_le_neg (hlr _), fun _ _ ↦ by rw [← OrderDual.ofDual_lt_ofDual, hlt,
        neg_lt_neg_iff]⟩⟩

end IntervalOrders

section TwoPlusTwo

/-- The canonical 4-element poset `2 + 2` consisting of two disjoint 2-element chains
`⟨Sum.inl 0⟩ < ⟨Sum.inl 1⟩` and `⟨Sum.inr 0⟩ < ⟨Sum.inr 1⟩`, reusing `PaperLib.Order.TwoPlusTwo`.
-/
abbrev TwoPlusTwoPoset : Type := PaperLib.Order.TwoPlusTwo

/-- A partial order `α` is `(2 + 2)`-free (abbreviating `PaperLib.Order.IsTwoPlusTwoFree α`),
equivalently meaning that whenever `a < b` and `c < d`, either `a < d` or `c < b`. -/
abbrev IsTwoPlusTwoFree (α : Type*) [PartialOrder α] : Prop :=
  PaperLib.Order.IsTwoPlusTwoFree α

/-- Characterization of `IsTwoPlusTwoFree`. -/
theorem isTwoPlusTwoFree_iff (α : Type*) [PartialOrder α] :
    IsTwoPlusTwoFree α ↔ ∀ a b c d : α, a < b → c < d → a < d ∨ c < b := by
  rw [IsTwoPlusTwoFree, PaperLib.Order.isTwoPlusTwoFree_iff_forall]
  constructor
  · intro h a b c d hab hcd
    rcases h a b c d hab hcd with had | hcb
    · rcases eq_or_lt_of_le had with rfl | hlt
      · exact Or.inr (lt_trans hcd hab)
      · exact Or.inl hlt
    · rcases eq_or_lt_of_le hcb with rfl | hlt
      · exact Or.inl (lt_trans hab hcd)
      · exact Or.inr hlt
  · intro h a b c d hab hcd
    exact (h a b c d hab hcd).imp le_of_lt le_of_lt

/-- Propositional equality expanding `IsTwoPlusTwoFree`. -/
theorem isTwoPlusTwoFree_def (α : Type*) [PartialOrder α] :
    IsTwoPlusTwoFree α = ∀ a b c d : α, a < b → c < d → a < d ∨ c < b :=
  propext (isTwoPlusTwoFree_iff α)

/-- A partial order is `(2 + 2)`-free if and only if it avoids `TwoPlusTwoPoset` as an induced
subposet. -/
theorem isTwoPlusTwoFree_iff_isEmpty_embedding (α : Type*) [PartialOrder α] :
    IsTwoPlusTwoFree α ↔ IsEmpty (TwoPlusTwoPoset ↪o α) :=
  PaperLib.Order.isTwoPlusTwoFree_iff α

/-- A partial order is `(2 + 2)`-free if and only if its strict down-sets `{z | z < x}` are
linearly ordered by inclusion. -/
theorem isTwoPlusTwoFree_iff_strictDownSets_linear (α : Type*) [PartialOrder α] :
    IsTwoPlusTwoFree α ↔
      ∀ x y : α, {z : α | z < x} ⊆ {z : α | z < y} ∨ {z : α | z < y} ⊆ {z : α | z < x} := by
  simpa only [Set.subset_def, PaperLib.Order.mem_strictDownSet, Set.mem_ofPred_eq] using
    PaperLib.Order.isTwoPlusTwoFree_iff_strictDownSet_chain α

end TwoPlusTwo

section FishburnTheorem

private def strictDown {α : Type*} [PartialOrder α] (x : α) : Set α := {z : α | z < x}

private def strictPredAbove {α : Type*} [PartialOrder α] (x : α) : Set α :=
  {z : α | ∀ y : α, x < y → z < y}

private lemma strictDown_ssubset_strictPredAbove {α : Type*} [PartialOrder α] (x : α) :
    strictDown x ⊂ strictPredAbove x :=
  ⟨fun _ hz _ hxy ↦ lt_trans hz hxy, fun hsub ↦ lt_irrefl x (hsub fun _ h ↦ h)⟩

private lemma lt_iff_strictPredAbove_subset_strictDown {α : Type*} [PartialOrder α] (x y : α) :
    x < y ↔ strictPredAbove x ⊆ strictDown y :=
  ⟨fun hxy _ hz ↦ hz y hxy, fun hsub ↦ hsub fun _ h ↦ h⟩

private lemma strictDown_ssubset_strictPredAbove_of_not_lt {α : Type*} [PartialOrder α]
    (h : IsTwoPlusTwoFree α) {x y : α} (hxy : ¬ x < y) : strictDown y ⊂ strictPredAbove x :=
  ⟨fun z hzy w hxw ↦ ((isTwoPlusTwoFree_iff α).mp h z y x w hzy hxw).resolve_right hxy,
    fun hsub ↦ hxy (hsub fun _ h ↦ h)⟩

/-- Every interval order is `(2 + 2)`-free. -/
theorem IsIntervalOrder.isTwoPlusTwoFree {α : Type*} [PartialOrder α]
    (h : IsIntervalOrder α) : IsTwoPlusTwoFree α := by
  rw [isTwoPlusTwoFree_iff]
  rcases h with ⟨l, r, _, hlt⟩
  intro a b c d hab hcd
  simp only [hlt] at hab hcd ⊢
  exact (le_total (r a) (r c)).elim (fun hac ↦ Or.inl (lt_of_le_of_lt hac hcd))
    fun hca ↦ Or.inr (lt_of_le_of_lt hca hab)

/-- **Fishburn's Theorem for Countable Posets**: a countable poset is an interval order if and
only if it is `(2 + 2)`-free. -/
theorem fishburn_intervalOrder_iff_twoPlusTwoFree (α : Type*) [Countable α] [PartialOrder α] :
    IsIntervalOrder α ↔ IsTwoPlusTwoFree α := by
  refine ⟨IsIntervalOrder.isTwoPlusTwoFree, fun hfree ↦ ?_⟩
  classical
  let S : Set (Set α) := Set.range strictDown ∪ Set.range strictPredAbove
  let _ : PartialOrder ↥S := Subtype.partialOrder _
  have hS_cnt : Countable ↥S :=
    ((Set.countable_range strictDown).union (Set.countable_range strictPredAbove)).to_subtype
  let _ : Countable (↥S ×ₗ Fin 2) := inferInstanceAs (Countable (↥S × Fin 2))
  let _ : Encodable (↥S ×ₗ Fin 2) := Encodable.ofCountable _
  let φ : ↥S ×ₗ Fin 2 → ℝ := fun p ↦
    ∑' q : ↥S ×ₗ Fin 2, if q < p then (1 / 2 : ℝ) ^ Encodable.encode q else 0
  have hsum : ∀ p : ↥S ×ₗ Fin 2,
      Summable (fun q : ↥S ×ₗ Fin 2 ↦ if q < p then (1 / 2 : ℝ) ^ Encodable.encode q else 0) :=
    fun p ↦ Summable.of_nonneg_of_le (fun q ↦ by split_ifs <;> positivity)
      (fun q ↦ by split_ifs <;> [exact le_rfl; positivity]) summable_geometric_two_encode
  have hφ_strict : StrictMono φ := fun p₁ p₂ hp ↦
    Summable.tsum_lt_tsum (i := p₁) (fun q ↦ by
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (lt_trans h1 hp) h2
      · positivity
      · exact le_rfl) (by simp [hp]) (hsum p₁) (hsum p₂)
  let l : α → ℝ := fun x ↦ φ (toLex (⟨strictDown x, Set.mem_union_left _ ⟨x, rfl⟩⟩, 1))
  let r : α → ℝ := fun x ↦ φ (toLex (⟨strictPredAbove x, Set.mem_union_right _ ⟨x, rfl⟩⟩, 0))
  refine ⟨l, r, fun x ↦ (hφ_strict (Prod.Lex.toLex_lt_toLex.mpr
    (Or.inl (strictDown_ssubset_strictPredAbove x)))).le, fun x y ↦ ⟨fun hxy ↦ ?_, fun hrlt ↦ ?_⟩⟩
  · refine hφ_strict (Prod.Lex.toLex_lt_toLex.mpr ?_)
    rcases eq_or_ssubset_of_subset ((lt_iff_strictPredAbove_subset_strictDown x y).mp hxy) with
      heq | hss
    · exact Or.inr ⟨Subtype.ext heq, Fin.zero_lt_one⟩
    · exact Or.inl (show (⟨strictPredAbove x, _⟩ : ↥S) < ⟨strictDown y, _⟩ from hss)
  · by_contra hnxy
    exact lt_asymm hrlt (hφ_strict (Prod.Lex.toLex_lt_toLex.mpr (Or.inl
      (show (⟨strictDown y, _⟩ : ↥S) < ⟨strictPredAbove x, _⟩ from
        strictDown_ssubset_strictPredAbove_of_not_lt hfree hnxy))))

/-- Four-way equivalence for Fishburn's theorem on countable posets. -/
theorem fishburn_tfae (α : Type*) [Countable α] [PartialOrder α] :
    List.TFAE
      [ IsIntervalOrder α,
        IsTwoPlusTwoFree α,
        IsEmpty (TwoPlusTwoPoset ↪o α),
        ∀ x y : α, {z : α | z < x} ⊆ {z : α | z < y} ∨ {z : α | z < y} ⊆ {z : α | z < x} ] := by
  exact List.tfae_of_forall fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact fishburn_intervalOrder_iff_twoPlusTwoFree α
    · exact Iff.rfl
    · exact (isTwoPlusTwoFree_iff_isEmpty_embedding α).symm
    · exact (isTwoPlusTwoFree_iff_strictDownSets_linear α).symm

end FishburnTheorem

section Semiorders

/-- The canonical 4-element poset `3 + 1` consisting of a 3-element chain `c0 < c1 < c2` and
an isolated element `d0`. -/
inductive ThreePlusOnePoset : Type
  | c0 | c1 | c2 | d0
  deriving DecidableEq

instance : PartialOrder ThreePlusOnePoset where
  le x y := (match x, y with
    | .c0, .c0 | .c0, .c1 | .c0, .c2 | .c1, .c1 | .c1, .c2 | .c2, .c2 | .d0, .d0 => true
    | _, _ => false) = true
  le_refl x := by cases x <;> rfl
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp_all
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp_all

instance : DecidableRel (α := ThreePlusOnePoset) (· ≤ ·) := fun x y ↦
  inferInstanceAs (Decidable ((match x, y with
    | .c0, .c0 | .c0, .c1 | .c0, .c2 | .c1, .c1 | .c1, .c2 | .c2, .c2 | .d0, .d0 => true
    | _, _ => false) = true))

instance : DecidableRel (α := ThreePlusOnePoset) (· < ·) :=
  fun x y ↦ inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))

noncomputable instance : Fintype ThreePlusOnePoset :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun | 0 => .c0 | 1 => .c1 | 2 => .c2 | 3 => .d0
      invFun := fun | .c0 => 0 | .c1 => 1 | .c2 => 2 | .d0 => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

/-- A partial order `α` is `(3 + 1)`-free if whenever `a < b` and `b < c`, for every `d` either
`a < d` or `d < c`. -/
def IsThreePlusOneFree (α : Type*) [PartialOrder α] : Prop :=
  ∀ a b c d : α, a < b → b < c → a < d ∨ d < c

/-- Definitional equality expanding `IsThreePlusOneFree`. -/
theorem isThreePlusOneFree_def (α : Type*) [PartialOrder α] :
    IsThreePlusOneFree α = ∀ a b c d : α, a < b → b < c → a < d ∨ d < c := by rfl

/-- Characterization of `IsThreePlusOneFree`. -/
theorem isThreePlusOneFree_iff (α : Type*) [PartialOrder α] :
    IsThreePlusOneFree α ↔ ∀ a b c d : α, a < b → b < c → a < d ∨ d < c := Iff.rfl

/-- A partial order is `(3 + 1)`-free if and only if it avoids `ThreePlusOnePoset` as an induced
subposet. -/
theorem isThreePlusOneFree_iff_isEmpty_embedding (α : Type*) [PartialOrder α] :
    IsThreePlusOneFree α ↔ IsEmpty (ThreePlusOnePoset ↪o α) := by
  constructor
  · intro h
    refine ⟨fun f ↦ ?_⟩
    rcases h (f .c0) (f .c1) (f .c2) (f .d0)
        (f.lt_iff_lt.mpr (by decide)) (f.lt_iff_lt.mpr (by decide)) with h' | h' <;>
      exact absurd (f.lt_iff_lt.mp h') (by decide)
  · intro ⟨hempty⟩ a b c d hab hbc
    by_contra hnot; push Not at hnot; rcases hnot with ⟨hnad, hndc⟩
    have hac : a < c := lt_trans hab hbc
    let g : ThreePlusOnePoset → α | .c0 => a | .c1 => b | .c2 => c | .d0 => d
    have hnle_ad : ¬ a ≤ d := fun h ↦ (lt_or_eq_of_le h).elim hnad fun heq ↦ hndc (heq ▸ hac)
    have hnle_dc : ¬ d ≤ c := fun h ↦ (lt_or_eq_of_le h).elim hndc fun heq ↦ hnad (heq ▸ hac)
    refine hempty (OrderEmbedding.ofMapLEIff g fun x y ↦ ?_)
    cases x <;> cases y <;> simp only [g] <;> constructor <;> intro h
    all_goals first
      | exact le_rfl | decide | exact hab.le | exact hac.le | exact hbc.le
      | exact absurd h (by decide)
      | exact absurd h (not_le_of_gt hab) | exact absurd h (not_le_of_gt hac)
      | exact absurd h (not_le_of_gt hbc) | exact absurd h hnle_ad | exact absurd h hnle_dc
      | exact absurd (lt_of_lt_of_le hab h) hnad | exact absurd (lt_of_lt_of_le hac h) hnad
      | exact absurd (lt_of_le_of_lt h hac) hndc | exact absurd (lt_of_le_of_lt h hbc) hndc

/-- A partial order `α` is a semiorder if it is both `(2 + 2)`-free and `(3 + 1)`-free. -/
def IsSemiorder (α : Type*) [PartialOrder α] : Prop :=
  IsTwoPlusTwoFree α ∧ IsThreePlusOneFree α

/-- Definitional equality expanding `IsSemiorder`. -/
theorem isSemiorder_def (α : Type*) [PartialOrder α] :
    IsSemiorder α = (IsTwoPlusTwoFree α ∧ IsThreePlusOneFree α) := by rfl

/-- Characterization of `IsSemiorder`. -/
@[grind =]
theorem isSemiorder_iff (α : Type*) [PartialOrder α] :
    IsSemiorder α ↔ IsTwoPlusTwoFree α ∧ IsThreePlusOneFree α := Iff.rfl

/-- Being a semiorder transfers across order isomorphisms. -/
theorem isSemiorder_of_orderIso {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) (h : IsSemiorder α) : IsSemiorder β :=
  ⟨(PaperLib.Order.isTwoPlusTwoFree_iff_of_orderIso e).mp h.1,
   fun a b c d hab hbc ↦
      (h.2 _ _ _ (e.symm d) (e.symm.lt_iff_lt.mpr hab) (e.symm.lt_iff_lt.mpr hbc)).imp
        (fun h' ↦ by simpa using e.lt_iff_lt.mpr h')
        (fun h' ↦ by simpa using e.lt_iff_lt.mpr h')⟩

private lemma isSemiorder_dual_of {α : Type*} [PartialOrder α] (h : IsSemiorder α) :
    IsSemiorder αᵒᵈ :=
  ⟨(PaperLib.Order.isTwoPlusTwoFree_dual_iff α).mpr h.1,
   fun _ _ _ d hab hbc ↦
      (h.2 _ _ _ (OrderDual.ofDual d) (OrderDual.ofDual_lt_ofDual.mpr hbc)
        (OrderDual.ofDual_lt_ofDual.mpr hab)).symm.imp
        OrderDual.ofDual_lt_ofDual.mp OrderDual.ofDual_lt_ofDual.mp⟩

/-- A partial order `α` is a semiorder if and only if its order dual `αᵒᵈ` is. -/
theorem isSemiorder_dual_iff (α : Type*) [PartialOrder α] :
    IsSemiorder αᵒᵈ ↔ IsSemiorder α :=
  ⟨fun h ↦ isSemiorder_of_orderIso (OrderIso.dualDual α) (isSemiorder_dual_of h),
   isSemiorder_dual_of⟩

/-- Bridge between poset semiorders `IsSemiorder α` and relational semiorders
`Order.IsSemiorder (fun x y : α ↦ ¬ y < x)` from `PaperLib.Order.Interval.Semiorder`. -/
theorem isSemiorder_iff_rel_isSemiorder (α : Type*) [PartialOrder α] :
    IsSemiorder α ↔ _root_.Order.IsSemiorder (fun x y : α ↦ ¬ y < x) := by
  constructor
  · intro ⟨h22, h31⟩
    rw [isTwoPlusTwoFree_iff] at h22
    rw [_root_.Order.isSemiorder_iff, _root_.Order.isIntervalOrderRel_iff_stdRefl_and_isBiorder]
    refine ⟨⟨⟨fun x ↦ lt_irrefl x⟩,
      _root_.Order.isBiorder_iff.mpr fun {x y z w} hxz hyw ↦ ?_⟩,
      fun {x y z w} hxy hyz ↦ ?_⟩
    · by_contra hnot; push Not at hnot
      exact (h22 w x z y hnot.1 hnot.2).elim hyw hxz
    · by_contra hnot; push Not at hnot
      exact (h31 z w x y hnot.2 hnot.1).elim hyz hxy
  · intro hR
    refine ⟨(isTwoPlusTwoFree_iff α).mpr fun a b c d hab hcd ↦ ?_,
      fun a b c d hab hbc ↦ ?_⟩
    · by_contra hnot; push Not at hnot
      exact (hR.ferrers hnot.1 hnot.2).elim (fun h ↦ h hcd) fun h ↦ h hab
    · by_contra hnot; push Not at hnot
      exact (hR.semitrans hnot.2 hnot.1 b).elim (fun h ↦ h hbc) fun h ↦ h hab

end Semiorders

section UnitInterval

/-- A function `f : α → ℝ` is a unit-interval representation of `<` on `α` if
`x < y ↔ f x + 1 < f y` for all `x, y : α`. -/
def IsUnitIntervalRep {α : Type*} [LT α] (f : α → ℝ) : Prop :=
  ∀ x y : α, x < y ↔ f x + 1 < f y

/-- Definitional equality expanding `IsUnitIntervalRep`. -/
theorem isUnitIntervalRep_def {α : Type*} [LT α] (f : α → ℝ) :
    IsUnitIntervalRep f = ∀ x y : α, x < y ↔ f x + 1 < f y := by
  rfl

/-- Characterization of `IsUnitIntervalRep`. -/
theorem isUnitIntervalRep_iff {α : Type*} [LT α] {f : α → ℝ} :
    IsUnitIntervalRep f ↔ ∀ x y : α, x < y ↔ f x + 1 < f y :=
  Iff.rfl

/-- Every unit-interval representation `f` yields a real interval representation with intervals
`[f x, f x + 1]`. -/
theorem IsUnitIntervalRep.isRealIntervalRep {α : Type*} [LT α] {f : α → ℝ}
    (hf : IsUnitIntervalRep f) : IsRealIntervalRep f (fun x ↦ f x + 1) :=
  ⟨fun x ↦ by linarith, hf⟩

/-- Every poset with a unit-interval representation is a semiorder. -/
theorem IsUnitIntervalRep.isSemiorder {α : Type*} [PartialOrder α] {f : α → ℝ}
    (hf : IsUnitIntervalRep f) : IsSemiorder α := by
  have hiff := isUnitIntervalRep_iff.mp hf
  refine ⟨(isTwoPlusTwoFree_iff α).mpr fun a b c d hab hcd ↦ ?_,
    fun a b c d hab hbc ↦ ?_⟩
  · simp only [hiff] at hab hcd ⊢
    rcases le_total (f a) (f c) with hac | hca
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · simp only [hiff] at hab hbc ⊢
    rcases le_total (f b) (f d) with hbd | hdb
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

end UnitInterval

section ScottSuppes

private def bfWeight {α : Type*} [PartialOrder α] [DecidableRel (α := α) (· < ·)]
    (n : ℕ) (u v : α) : ℤ :=
  if v < u then -(↑n + 1 : ℤ) else (↑n : ℤ)

private structure ClosedWalk (α : Type*) [PartialOrder α] (L : ℕ) where
  pos : 0 < L
  v : ℕ → α
  per : ∀ k, v (k + L) = v k
  valid : ∀ k, ¬ v k < v (k + 1)

private lemma closedWalk_v_mod {α : Type*} [PartialOrder α] {L : ℕ} (c : ClosedWalk α L) (k : ℕ) :
    c.v (k % L) = c.v k := by
  conv_rhs => rw [← Nat.mod_add_div k L]
  induction (k / L) with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← add_assoc, c.per]; exact ih

private def closedWalkDownCount {α : Type*} [PartialOrder α] [DecidableRel (α := α) (· < ·)]
    {L : ℕ} (c : ClosedWalk α L) : ℕ :=
  ∑ k ∈ Finset.range L, if c.v (k + 1) < c.v k then 1 else 0

private def closedWalkWeight {α : Type*} [PartialOrder α] [DecidableRel (α := α) (· < ·)]
    (n : ℕ) {L : ℕ} (c : ClosedWalk α L) : ℤ :=
  ∑ k ∈ Finset.range L, bfWeight n (c.v k) (c.v (k + 1))

private lemma closedWalkWeight_eq {α : Type*} [PartialOrder α] [DecidableRel (α := α) (· < ·)]
    (n : ℕ) {L : ℕ} (c : ClosedWalk α L) :
    closedWalkWeight n c = (L : ℤ) * n - (closedWalkDownCount c : ℤ) * (2 * n + 1) := by
  unfold closedWalkWeight closedWalkDownCount bfWeight
  push_cast
  have hterm : ∀ k : ℕ, (if c.v (k + 1) < c.v k then -(↑n + 1 : ℤ) else (↑n : ℤ)) =
      (n : ℤ) - (if c.v (k + 1) < c.v k then (1 : ℤ) else 0) * (2 * n + 1) := fun k ↦ by
    split_ifs <;> linarith
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]

private lemma sum_range_periodic_shift {M : Type*} [AddCommMonoid M] {L : ℕ} (f : ℕ → M)
    (hf : ∀ k, f (k + L) = f k) (s : ℕ) :
    ∑ k ∈ Finset.range L, f (s + k) = ∑ k ∈ Finset.range L, f k := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← ih]
    cases L with
    | zero => simp
    | succ L' =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [show ∀ x, s + 1 + x = s + (x + 1) by intro x; omega]
      rw [show f (s + (L' + 1)) = f (s + 0) by rw [Nat.add_zero]; exact hf s, add_comm]

private lemma sum_range_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) {a b c : ℕ}
    (h : a = b + c) :
    ∑ k ∈ Finset.range a, f k =
      (∑ k ∈ Finset.range b, f k) + ∑ t ∈ Finset.range c, f (b + t) := by
  subst h; exact Finset.sum_range_add f b c

private def closedWalkRotate {α : Type*} [PartialOrder α] {L : ℕ}
    (c : ClosedWalk α L) (s : ℕ) : ClosedWalk α L where
  pos := c.pos
  v k := c.v (s + k)
  per k := by rw [← add_assoc, c.per]
  valid k := by simpa [add_assoc] using c.valid (s + k)

private lemma closedWalkRotate_downCount {α : Type*} [PartialOrder α]
    [DecidableRel (α := α) (· < ·)] {L : ℕ} (c : ClosedWalk α L) (s : ℕ) :
    closedWalkDownCount (closedWalkRotate c s) = closedWalkDownCount c := by
  unfold closedWalkDownCount
  simp only [closedWalkRotate, ← add_assoc]
  exact sum_range_periodic_shift (fun k ↦ if c.v (k + 1) < c.v k then 1 else 0)
    (fun k ↦ by rw [add_right_comm, c.per, c.per]) s

private def closedWalkOfSegment {α : Type*} [PartialOrder α] (p : ℕ → α) {i d : ℕ}
    (hd : 0 < d) (hloop : p (i + d) = p i) (hval : ∀ t < d, ¬ p (i + t) < p (i + t + 1)) :
    ClosedWalk α d where
  pos := hd
  v t := p (i + t % d)
  per t := by rw [Nat.add_mod_right]
  valid t := by
    have htd : t % d < d := Nat.mod_lt t hd
    rw [show (t + 1) % d = (t % d + 1) % d by simp [Nat.add_mod]]
    by_cases hlast : t % d + 1 = d
    · rw [hlast, Nat.mod_self, add_zero, ← hloop, show i + d = i + t % d + 1 by omega]
      exact hval (t % d) htd
    · rw [Nat.mod_eq_of_lt (show t % d + 1 < d by omega)]
      simpa [Nat.add_assoc] using hval (t % d) htd

private lemma sum_range_ofSegment {α M : Type*} [PartialOrder α] [AddCommMonoid M]
    (f : α → α → M) (p : ℕ → α) {i d : ℕ} (hd : 0 < d) (hloop : p (i + d) = p i)
    (hval : ∀ t < d, ¬ p (i + t) < p (i + t + 1)) :
    ∑ t ∈ Finset.range d,
        f ((closedWalkOfSegment p hd hloop hval).v t)
          ((closedWalkOfSegment p hd hloop hval).v (t + 1)) =
      ∑ t ∈ Finset.range d, f (p (i + t)) (p (i + t + 1)) := by
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht_lt : t < d := Finset.mem_range.mp ht
  have h1 : (closedWalkOfSegment p hd hloop hval).v t = p (i + t) := by
    simp [closedWalkOfSegment, Nat.mod_eq_of_lt ht_lt]
  have h2 : (closedWalkOfSegment p hd hloop hval).v (t + 1) = p (i + t + 1) := by
    by_cases hlast : t + 1 = d
    · simp only [closedWalkOfSegment, hlast, Nat.mod_self, add_zero, ← hloop,
        show i + d = i + t + 1 by omega]
    · simp only [closedWalkOfSegment, Nat.mod_eq_of_lt (show t + 1 < d by omega), Nat.add_assoc]
  rw [h1, h2]

private def closedWalkShorten {α : Type*} [PartialOrder α] {L : ℕ}
    (hL : 4 ≤ L) (c : ClosedWalk α L) (h03 : c.v 3 < c.v 0) : ClosedWalk α (L - 2) :=
  closedWalkOfSegment (i := 0) (fun t ↦ if t = 0 then c.v 0 else c.v (t + 2)) (by omega)
    (by
      simp only [zero_add, show L - 2 ≠ 0 by omega, ↓reduceIte, show L - 2 + 2 = L by omega]
      simpa using c.per 0)
    fun t _ ↦ by
      by_cases ht : t = 0
      · subst ht; simpa using not_lt_of_gt h03
      · simp only [zero_add, ht, ↓reduceIte, show t + 1 ≠ 0 by omega]
        simpa [Nat.add_assoc] using c.valid (t + 2)

private lemma closedWalkShorten_downCount {α : Type*} [PartialOrder α]
    [DecidableRel (α := α) (· < ·)] {L : ℕ} (hL : 4 ≤ L) (c : ClosedWalk α L)
    (h03 : c.v 3 < c.v 0) (h01 : c.v 1 < c.v 0)
    (hsum12 : (if c.v 2 < c.v 1 then (1 : ℕ) else 0) +
      (if c.v 3 < c.v 2 then (1 : ℕ) else 0) = 1) :
    closedWalkDownCount (closedWalkShorten hL c h03) + 1 = closedWalkDownCount c := by
  unfold closedWalkDownCount closedWalkShorten
  rw [sum_range_ofSegment (fun x y ↦ if y < x then (1 : ℕ) else 0),
    sum_range_split _ (show L - 2 = 1 + (L - 3) by omega), Finset.sum_range_one,
    sum_range_split _ (show L = 3 + (L - 3) by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hrest : (∑ t ∈ Finset.range (L - 3),
        if (if 1 + t + 1 = 0 then c.v 0 else c.v (1 + t + 1 + 2)) <
            (if 1 + t = 0 then c.v 0 else c.v (1 + t + 2)) then (1 : ℕ) else 0) =
      ∑ t ∈ Finset.range (L - 3), if c.v (3 + t + 1) < c.v (3 + t) then 1 else 0 :=
    Finset.sum_congr rfl fun t _ ↦ by
      simp only [show 1 + t + 1 ≠ 0 by omega, show 1 + t ≠ 0 by omega, ↓reduceIte,
        show 1 + t + 1 + 2 = 3 + t + 1 by omega, show 1 + t + 2 = 3 + t by omega]
  simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega, Nat.reduceAdd, h03, h01]
  rw [hrest]; omega

private lemma closedWalk_v_mod_add {α : Type*} [PartialOrder α] {L : ℕ}
    (c : ClosedWalk α L) (k m : ℕ) : c.v (k % L + m) = c.v (k + m) := by
  rw [← closedWalk_v_mod c (k % L + m),
    show (k % L + m) % L = (k + m) % L by simp [Nat.add_mod], closedWalk_v_mod]

private lemma closedWalk_three_le_of_down {α : Type*} [PartialOrder α] {L : ℕ}
    (c : ClosedWalk α L) (h01 : c.v 1 < c.v 0) : 3 ≤ L := by
  by_contra hlt; have hLpos := c.pos
  rcases (show L = 1 ∨ L = 2 by omega) with rfl | rfl
  · rw [show c.v 1 = c.v 0 by simpa using c.per 0] at h01; exact lt_irrefl _ h01
  · have hv1 := c.valid 1
    rw [show c.v (1 + 1) = c.v 0 by simpa using c.per 0] at hv1; exact hv1 h01

private lemma two_mul_closedWalkDownCount_lt {α : Type*} [PartialOrder α]
    [DecidableRel (α := α) (· < ·)] (hsemi : IsSemiorder α) :
    ∀ L : ℕ, ∀ c : ClosedWalk α L, 2 * closedWalkDownCount c < L := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro c
    by_contra hle; push Not at hle
    have hLpos := c.pos; have hdown_pos : 1 ≤ closedWalkDownCount c := by omega
    by_cases hall_down : ∀ k < L, c.v (k + 1) < c.v k
    · have hdesc : ∀ k < L, c.v (k + 1) < c.v 0 := fun k hk ↦ by
        induction k with
        | zero => exact hall_down 0 hLpos
        | succ k ihk => exact lt_trans (hall_down (k + 1) hk) (ihk (by omega))
      have hcycle := hdesc (L - 1) (by omega)
      rw [show L - 1 + 1 = L by omega, show c.v L = c.v 0 by simpa using c.per 0] at hcycle
      exact lt_irrefl _ hcycle
    · push Not at hall_down; rcases hall_down with ⟨u, _, hu⟩
      by_cases hconsec : ∃ i, i < L ∧ c.v (i + 1) < c.v i ∧ c.v (i + 2) < c.v (i + 1)
      · rcases hconsec with ⟨i, _, hi0, hi1⟩
        have hex_t : ∃ t : ℕ, 2 ≤ t ∧ ¬ c.v (i + t + 1) < c.v (i + t) := by
          refine ⟨u + L - i, ?_, ?_⟩
          · by_contra hlt2
            have hu' : ¬ c.v (u + L + 1) < c.v (u + L) := by
              rw [add_right_comm u L 1, c.per, c.per]; exact hu
            rw [show u + L = i + 1 by omega] at hu'; exact hu' hi1
          · rw [show i + (u + L - i) = u + L by omega, add_right_comm u L 1, c.per, c.per]
            exact hu
        let t₀ := Nat.find hex_t
        have ⟨ht₀_ge2, ht₀_up⟩ := Nat.find_spec hex_t
        have ht₀_prev1 : c.v (i + (t₀ - 1) + 1) < c.v (i + (t₀ - 1)) := by
          by_cases h2 : t₀ = 2
          · rw [h2]; simpa [Nat.add_assoc] using hi1
          · by_contra hnot; exact Nat.find_min hex_t (show t₀ - 1 < t₀ by omega) ⟨by omega, hnot⟩
        have ht₀_prev2 : c.v (i + (t₀ - 2) + 1) < c.v (i + (t₀ - 2)) := by
          by_cases h2 : t₀ = 2
          · rw [h2]; simpa using hi0
          · by_cases h3 : t₀ = 3
            · rw [h3]; simpa [Nat.add_assoc] using hi1
            · by_contra hnot; exact Nat.find_min hex_t (show t₀ - 2 < t₀ by omega) ⟨by omega, hnot⟩
        set r := closedWalkRotate c (i + (t₀ - 2))
        have hr0 : r.v 1 < r.v 0 := by simpa [r, closedWalkRotate] using ht₀_prev2
        have hr1 : r.v 2 < r.v 1 := by
          simpa [r, closedWalkRotate, show i + (t₀ - 2) + 1 = i + (t₀ - 1) by omega,
            show i + (t₀ - 2) + 2 = i + (t₀ - 1) + 1 by omega] using ht₀_prev1
        have hr2_up : ¬ r.v 3 < r.v 2 := by
          simpa [r, closedWalkRotate, show i + (t₀ - 2) + 2 = i + t₀ by omega,
            show i + (t₀ - 2) + 3 = i + t₀ + 1 by omega] using ht₀_up
        rcases hsemi.2 (r.v 2) (r.v 1) (r.v 0) (r.v 3) hr1 hr0 with h23 | h30
        · exact r.valid 2 h23
        · have hL3 := closedWalk_three_le_of_down r hr0
          have hL4 : 4 ≤ L := by
            by_contra hlt4
            have h30' : r.v L = r.v 0 := by simpa using r.per 0
            rw [show (3 : ℕ) = L by omega, h30'] at h30; exact lt_irrefl _ h30
          have hcnt := closedWalkShorten_downCount hL4 r h30 hr0 (by simp [hr1, hr2_up])
          have hrc : closedWalkDownCount r = closedWalkDownCount c :=
            closedWalkRotate_downCount c (i + (t₀ - 2))
          have hih := ih (L - 2) (by omega) (closedWalkShorten hL4 r h30)
          omega
      · push Not at hconsec
        have hinj : ∀ k, c.v (k + 1) < c.v k → ¬ c.v (k + 2) < c.v (k + 1) := fun k hk ↦ by
          have hm := hconsec (k % L) (Nat.mod_lt k hLpos)
            (by rwa [closedWalk_v_mod_add, closedWalk_v_mod])
          rwa [closedWalk_v_mod_add, closedWalk_v_mod_add] at hm
        have hex_dud : ∃ s, s < L ∧ c.v (s + 1) < c.v s ∧ ¬ c.v (s + 2) < c.v (s + 1) ∧
            c.v (s + 3) < c.v (s + 2) := by
          by_contra hno; push Not at hno
          have hsum := Finset.sum_le_sum fun k hk ↦ show
              (if c.v (k + 1) < c.v k then (1 : ℕ) else 0) +
                (if c.v (k + 2) < c.v (k + 1) then 1 else 0) +
                (if c.v (k + 3) < c.v (k + 2) then 1 else 0) ≤ 1 by
            by_cases h0 : c.v (k + 1) < c.v k
            · have h1 := hinj k h0; have h2 := hno k (Finset.mem_range.mp hk) h0 h1
              simp [h0, h1, h2]
            · by_cases h1 : c.v (k + 2) < c.v (k + 1)
              · have h2 := hinj (k + 1) h1; simp [h0, h1, h2]
              · by_cases h2 : c.v (k + 3) < c.v (k + 2) <;> simp [h0, h1, h2]
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
            mul_one] at hsum
          have hs : ∀ m : ℕ, ∑ k ∈ Finset.range L,
              (if c.v (k + m + 1) < c.v (k + m) then (1 : ℕ) else 0) = closedWalkDownCount c :=
            fun m ↦ by simpa [closedWalkDownCount, closedWalkRotate, add_comm m _, add_assoc] using
              closedWalkRotate_downCount c m
          have h1 := hs 1; have h2 := hs 2
          change closedWalkDownCount c + _ + _ ≤ L at hsum; rw [h1, h2] at hsum; omega
        rcases hex_dud with ⟨s, _, hs0, hs1, hs2⟩
        set r := closedWalkRotate c s
        have hr0 : r.v 1 < r.v 0 := by simpa [r, closedWalkRotate] using hs0
        have hr1 : ¬ r.v 2 < r.v 1 := by simpa [r, closedWalkRotate, Nat.add_assoc] using hs1
        have hr2 : r.v 3 < r.v 2 := by simpa [r, closedWalkRotate, Nat.add_assoc] using hs2
        have hL3 := closedWalk_three_le_of_down r hr0
        have hL4 : 4 ≤ L := by
          by_contra hlt4
          have h34 : r.v 4 < r.v 3 := by
            rw [show (4 : ℕ) = 1 + L by omega, r.per 1, show (3 : ℕ) = 0 + L by omega, r.per 0]
            exact hr0
          exact hinj (s + 2) (by simpa [r, closedWalkRotate, Nat.add_assoc] using hr2)
            (by simpa [r, closedWalkRotate, Nat.add_assoc] using h34)
        rcases (isTwoPlusTwoFree_iff α).mp hsemi.1 (r.v 1) (r.v 0) (r.v 3) (r.v 2) hr0 hr2 with
            h12 | h30
        · exact r.valid 1 h12
        · have hcnt := closedWalkShorten_downCount hL4 r h30 hr0 (by simp [hr1, hr2])
          have hrc : closedWalkDownCount r = closedWalkDownCount c := closedWalkRotate_downCount c s
          have hih := ih (L - 2) (by omega) (closedWalkShorten hL4 r h30)
          omega

private lemma closedWalk_weight_pos {α : Type*} [Fintype α] [PartialOrder α]
    [DecidableRel (α := α) (· < ·)] (hsemi : IsSemiorder α) :
    ∀ L : ℕ, ∀ c : ClosedWalk α L, 0 < closedWalkWeight (Fintype.card α) c := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro c; have hLpos := c.pos
    by_cases hlen : L ≤ Fintype.card α
    · rw [closedWalkWeight_eq]
      have h1 : 2 * (closedWalkDownCount c : ℤ) + 1 ≤ L := by
        exact_mod_cast two_mul_closedWalkDownCount_lt hsemi L c
      nlinarith
    · have hcard : Fintype.card α < Fintype.card (Fin L) := by
        simpa [Fintype.card_fin] using Nat.lt_of_not_ge hlen
      rcases Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin L ↦ c.v i.val) hcard with
        ⟨a, b, hab, hveq⟩
      obtain ⟨i, j, hij, hjn, hcij⟩ : ∃ i j : ℕ, i < j ∧ j < L ∧ c.v i = c.v j :=
        (lt_or_gt_of_ne hab).elim (fun h ↦ ⟨a.val, b.val, h, b.isLt, hveq⟩)
          fun h ↦ ⟨b.val, a.val, h, a.isLt, hveq.symm⟩
      let r := closedWalkRotate c i; let d := j - i
      have hr0d : r.v (0 + d) = r.v 0 := by
        simpa [r, closedWalkRotate, d, show i + (j - i) = j by omega] using hcij.symm
      have hrLd : r.v (d + (L - d)) = r.v d := by
        rw [show d + (L - d) = L by omega, show r.v L = r.v 0 by simpa using r.per 0]
        simpa using hr0d.symm
      let c₁ := closedWalkOfSegment r.v (i := 0) (d := d) (by omega) hr0d
        fun t _ ↦ by simpa using r.valid t
      let c₂ := closedWalkOfSegment r.v (i := d) (d := L - d) (by omega) hrLd
        fun t _ ↦ r.valid (d + t)
      have hw1 := ih d (by omega) c₁; have hw2 := ih (L - d) (by omega) c₂
      have hw_r_eq : closedWalkWeight (Fintype.card α) r = closedWalkWeight (Fintype.card α) c := by
        rw [closedWalkWeight_eq, closedWalkWeight_eq, closedWalkRotate_downCount]
      have hw_split : closedWalkWeight (Fintype.card α) r =
          closedWalkWeight (Fintype.card α) c₁ + closedWalkWeight (Fintype.card α) c₂ := by
        unfold closedWalkWeight
        rw [sum_range_ofSegment (bfWeight (Fintype.card α)),
          sum_range_ofSegment (bfWeight (Fintype.card α)),
          sum_range_split _ (show L = d + (L - d) by omega)]
        simp only [zero_add]
      rw [← hw_r_eq, hw_split]; omega

private def bfDP {α : Type*} [Fintype α] [Nonempty α] [PartialOrder α]
    [DecidableRel (α := α) (· < ·)] : ℕ → α → ℤ
  | 0, _ => 0
  | k + 1, v =>
    min (bfDP k v)
      (Finset.univ.inf' Finset.univ_nonempty fun u ↦
        if ¬ u < v then bfDP k u + bfWeight (Fintype.card α) u v else bfDP k v)

private lemma bfDP_antitone {α : Type*} [Fintype α] [Nonempty α] [PartialOrder α]
    [DecidableRel (α := α) (· < ·)] {m k : ℕ} (h : m ≤ k) (v : α) : bfDP k v ≤ bfDP m v := by
  induction k with
  | zero => rw [Nat.eq_zero_of_le_zero h]
  | succ k ih =>
    exact (eq_or_lt_of_le h).elim (fun heq ↦ heq ▸ le_rfl) fun hlt ↦
      (min_le_left _ _ : bfDP (k + 1) v ≤ bfDP k v).trans (ih (Nat.lt_succ_iff.mp hlt))

private lemma bfDP_relax {α : Type*} [Fintype α] [Nonempty α] [PartialOrder α]
    [DecidableRel (α := α) (· < ·)] (k : ℕ) {u v : α} (huv : ¬ u < v) :
    bfDP (k + 1) v ≤ bfDP k u + bfWeight (Fintype.card α) u v :=
  (min_le_right _ _).trans <| (Finset.inf'_le (s := (Finset.univ : Finset α))
    (f := fun u' ↦ if ¬ u' < v then bfDP k u' + bfWeight (Fintype.card α) u' v else bfDP k v)
    (Finset.mem_univ u)).trans_eq (by simp [huv])

private lemma bfDP_le_walk {α : Type*} [Fintype α] [Nonempty α] [PartialOrder α]
    [DecidableRel (α := α) (· < ·)] :
    ∀ (m k : ℕ), m ≤ k → ∀ (p : ℕ → α), (∀ j < m, ¬ p j < p (j + 1)) →
      bfDP k (p m) ≤ ∑ j ∈ Finset.range m, bfWeight (Fintype.card α) (p j) (p (j + 1)) := by
  intro m
  induction m with
  | zero => intro k _ p _; exact (bfDP_antitone (Nat.zero_le k) (p 0)).trans (by simp [bfDP])
  | succ m ih =>
    intro k hk p hp
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_range_succ]
    exact (bfDP_relax k' (hp m (Nat.lt_succ_self m))).trans
      (add_le_add (ih k' (by omega) p fun j hj ↦ hp j (by omega)) le_rfl)

private lemma bfDP_exists_walk {α : Type*} [Fintype α] [Nonempty α] [PartialOrder α]
    [DecidableRel (α := α) (· < ·)] (k : ℕ) (v : α) :
    ∃ (m : ℕ) (_ : m ≤ k) (p : ℕ → α),
      p m = v ∧ (∀ j < m, ¬ p j < p (j + 1)) ∧
      ∑ j ∈ Finset.range m, bfWeight (Fintype.card α) (p j) (p (j + 1)) = bfDP k v := by
  induction k generalizing v with
  | zero => exact ⟨0, le_rfl, fun _ ↦ v, rfl, fun _ hj ↦ absurd hj (Nat.not_lt_zero _), rfl⟩
  | succ k ih =>
    by_cases hstay : bfDP (k + 1) v = bfDP k v
    · rcases ih v with ⟨m, hm, p, hlast, hvalid, hsum⟩
      exact ⟨m, Nat.le_succ_of_le hm, p, hlast, hvalid, hsum.trans hstay.symm⟩
    · have hmin : bfDP (k + 1) v = Finset.univ.inf' Finset.univ_nonempty (fun u ↦
          if ¬ u < v then bfDP k u + bfWeight (Fintype.card α) u v else bfDP k v) := by
        dsimp only [bfDP] at hstay ⊢
        exact (min_cases _ _).elim (fun h ↦ absurd h.1 hstay) fun h ↦ h.1
      rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun u ↦
          if ¬ u < v then bfDP k u + bfWeight (Fintype.card α) u v else bfDP k v) with ⟨u, _, hu_eq⟩
      have huv : ¬ u < v := by
        by_contra hu_lt; simp only [hu_lt, not_true_eq_false, ↓reduceIte] at hu_eq
        exact hstay (hmin.trans hu_eq)
      simp only [huv, not_false_eq_true, ↓reduceIte] at hu_eq
      rcases ih u with ⟨m, hm, p, hlast, hvalid, hsum⟩
      let p' : ℕ → α := fun t ↦ if t ≤ m then p t else v
      refine ⟨m + 1, Nat.succ_le_succ hm, p', by simp [p'], fun j hj ↦ ?_, ?_⟩
      · by_cases hjm : j = m
        · subst hjm; simpa [p', hlast] using huv
        · simpa [p', show j ≤ m by omega, show j + 1 ≤ m by omega] using hvalid j (by omega)
      · rw [Finset.sum_range_succ, Finset.sum_congr rfl (g := fun j ↦
              bfWeight (Fintype.card α) (p j) (p (j + 1))) fun j hj ↦ by
            have hj_lt : j < m := Finset.mem_range.mp hj
            simp [p', hj_lt.le, show j + 1 ≤ m by omega],
          show p' m = u by simp [p', hlast], show p' (m + 1) = v by simp [p'],
          hsum, ← hu_eq, ← hmin]

private lemma bfDP_stabilizes {α : Type*} [Fintype α] [Nonempty α] [PartialOrder α]
    [DecidableRel (α := α) (· < ·)] (hsemi : IsSemiorder α) (v : α) :
    bfDP (Fintype.card α) v ≤ bfDP (Fintype.card α + 1) v := by
  rcases bfDP_exists_walk (Fintype.card α + 1) v with ⟨m, hm, p, hlast, hvalid, hsum⟩
  by_cases hmn : m ≤ Fintype.card α
  · rw [← hsum, ← hlast]; exact bfDP_le_walk m (Fintype.card α) hmn p hvalid
  · have hm_eq : m = Fintype.card α + 1 := by omega
    subst hm_eq
    rcases Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card α + 2) ↦ p i.val)
        (by simp [Fintype.card_fin]) with ⟨a, b, hab, hpeq⟩
    obtain ⟨i, j, hij, hjn, hpij⟩ :
        ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card α + 1 ∧ p i = p j :=
      (lt_or_gt_of_ne hab).elim (fun h ↦ ⟨a.val, b.val, h, Nat.le_of_lt_succ b.isLt, hpeq⟩)
        fun h ↦ ⟨b.val, a.val, h, Nat.le_of_lt_succ a.isLt, hpeq.symm⟩
    let d := j - i; let m' := Fintype.card α + 1 - d
    let c := closedWalkOfSegment p (i := i) (d := d) (by omega)
      (by rw [show i + d = j by omega]; exact hpij.symm) fun t ht ↦ hvalid (i + t) (by omega)
    have hcw_pos := closedWalk_weight_pos hsemi d c
    let p' : ℕ → α := fun k ↦ if k ≤ i then p k else p (k + d)
    have hp'_last : p' m' = v := by
      by_cases hle : m' ≤ i
      · simp only [p', show m' = i by omega, le_rfl, ↓reduceIte, hpij,
          show j = Fintype.card α + 1 by omega, hlast]
      · simp [p', hle, show m' + d = Fintype.card α + 1 by omega, hlast]
    have hp'_valid : ∀ k < m', ¬ p' k < p' (k + 1) := fun k hk ↦ by
      by_cases hki : k < i
      · simpa [p', hki.le, show k + 1 ≤ i by omega] using hvalid k (by omega)
      · by_cases hkeq : k = i
        · subst hkeq; simp only [p', le_rfl, ↓reduceIte, show ¬ k + 1 ≤ k by omega]
          rw [hpij, show k + 1 + d = j + 1 by omega]; exact hvalid j (by omega)
        · simpa [p', show ¬ k ≤ i by omega, show ¬ k + 1 ≤ i by omega,
            show k + d + 1 = k + 1 + d by omega] using hvalid (k + d) (by omega)
    have hcw_eq : closedWalkWeight (Fintype.card α) c =
        ∑ t ∈ Finset.range d, bfWeight (Fintype.card α) (p (i + t)) (p (i + t + 1)) :=
      sum_range_ofSegment (bfWeight (Fintype.card α)) p (by omega) _ _
    have hsum_p : (∑ k ∈ Finset.range (Fintype.card α + 1),
          bfWeight (Fintype.card α) (p k) (p (k + 1))) =
        (∑ k ∈ Finset.range i, bfWeight (Fintype.card α) (p k) (p (k + 1))) +
          closedWalkWeight (Fintype.card α) c +
          ∑ t ∈ Finset.range (m' - i),
            bfWeight (Fintype.card α) (p (i + d + t)) (p (i + d + t + 1)) := by
      rw [sum_range_split _ (show Fintype.card α + 1 = (i + d) + (m' - i) by omega),
        sum_range_split _ (rfl : i + d = i + d), hcw_eq]
    have hsum_p' : (∑ k ∈ Finset.range m', bfWeight (Fintype.card α) (p' k) (p' (k + 1))) =
        (∑ k ∈ Finset.range i, bfWeight (Fintype.card α) (p k) (p (k + 1))) +
          ∑ t ∈ Finset.range (m' - i),
            bfWeight (Fintype.card α) (p (i + d + t)) (p (i + d + t + 1)) := by
      rw [sum_range_split _ (show m' = i + (m' - i) by omega)]
      congr 1
      · exact Finset.sum_congr rfl fun k hk ↦ by
          have hk_lt : k < i := Finset.mem_range.mp hk
          simp [p', hk_lt.le, show k + 1 ≤ i by omega]
      · refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases ht0 : t = 0
        · subst ht0
          simp [p', hpij, show j = i + d by omega, show i + 1 + d = i + d + 1 by omega]
        · simp only [p', show ¬ i + t ≤ i by omega, show ¬ i + t + 1 ≤ i by omega, ↓reduceIte,
            show i + t + d = i + d + t by omega, show i + t + 1 + d = i + d + t + 1 by omega]
    have hle_m' := bfDP_le_walk m' (Fintype.card α) (by omega) p' hp'_valid
    rw [hp'_last] at hle_m'; linarith

/-- **Scott--Suppes Theorem**: a finite partial order is a semiorder if and only if it admits a
unit-interval representation `x < y ↔ f x + 1 < f y`. -/
theorem scottSuppes_semiorder_unitInterval_iff (α : Type*) [Finite α] [PartialOrder α] :
    IsSemiorder α ↔ ∃ f : α → ℝ, IsUnitIntervalRep f := by
  classical
  refine ⟨fun hsemi ↦ ?_, fun ⟨_, hf⟩ ↦ hf.isSemiorder⟩
  by_cases hne : Nonempty α
  · let _ : Fintype α := Fintype.ofFinite α; let _ := hne
    let g : α → ℤ := fun v ↦ bfDP (Fintype.card α) v
    have hdiff : ∀ u v : α, ¬ u < v → g v ≤ g u + bfWeight (Fintype.card α) u v :=
      fun u v huv ↦ (bfDP_stabilizes hsemi v).trans (bfDP_relax (Fintype.card α) huv)
    let f : α → ℝ := fun x ↦ (g x : ℝ) / ((Fintype.card α : ℝ) + 1 / 2)
    have hden : (0 : ℝ) < (Fintype.card α : ℝ) + 1 / 2 := by positivity
    refine ⟨f, fun x y ↦ ⟨fun hxy ↦ ?_, fun hlt ↦ ?_⟩⟩
    · have hgx := hdiff y x (lt_asymm hxy); simp only [bfWeight, hxy, ↓reduceIte] at hgx
      have hreal : (g x : ℝ) + (Fintype.card α : ℝ) + 1 ≤ (g y : ℝ) := by
        exact_mod_cast (by linarith : g x + (Fintype.card α : ℤ) + 1 ≤ g y)
      change f x + 1 < f y; simp only [f]
      rw [div_add_one hden.ne', div_lt_div_iff_of_pos_right hden]; linarith
    · by_contra hnxy
      have hgy := hdiff x y hnxy
      have hwxy : bfWeight (Fintype.card α) x y ≤ (Fintype.card α : ℤ) := by
        dsimp only [bfWeight]; split_ifs <;> linarith [Int.natCast_nonneg (Fintype.card α)]
      have hreal : (g y : ℝ) ≤ (g x : ℝ) + (Fintype.card α : ℝ) := by
        exact_mod_cast hgy.trans (add_le_add le_rfl hwxy)
      change f x + 1 < f y at hlt; simp only [f] at hlt
      rw [div_add_one hden.ne', div_lt_div_iff_of_pos_right hden] at hlt; linarith
  · exact ⟨fun x ↦ False.elim (hne ⟨x⟩), fun x ↦ False.elim (hne ⟨x⟩)⟩

end ScottSuppes

section CatalanEnumeration

/-- A Catalan code of length `n`: a monotone sequence `toFun : Fin n → ℕ` with `toFun i ≤ i.val`
for all `i`. These codes biject with unlabeled semiorders on `n` elements and are counted by
`catalan n`. -/
@[ext]
structure SemiorderCode (n : ℕ) where
  /-- The underlying monotone subdiagonal sequence. -/
  toFun : Fin n → ℕ
  /-- Monotonicity of the sequence. -/
  monotone : Monotone toFun
  /-- Subdiagonality bound `toFun i ≤ i.val`. -/
  le_self : ∀ i : Fin n, toFun i ≤ i.val

instance (n : ℕ) : DecidableEq (SemiorderCode n) := fun a b ↦
  decidable_of_iff (a.toFun = b.toFun) ⟨SemiorderCode.ext, fun h ↦ congrArg _ h⟩

@[instance_reducible] private noncomputable def semiorderCodeFintype (n : ℕ) :
    Fintype (SemiorderCode n) :=
  let _ : Fintype (Fin n → Fin n) := Pi.instFintype
  Fintype.ofInjective (fun c (i : Fin n) ↦
    (⟨c.toFun i, Nat.lt_of_le_of_lt (c.le_self i) i.isLt⟩ : Fin n))
    fun _ _ h ↦ SemiorderCode.ext (funext fun i ↦ congrArg Fin.val (congrFun h i))

private lemma sigma_semiorderCode_ext {n : ℕ} {k₁ k₂ : Fin (n + 1)}
    {a₁ : SemiorderCode k₁.val} {b₁ : SemiorderCode (n - k₁.val)}
    {a₂ : SemiorderCode k₂.val} {b₂ : SemiorderCode (n - k₂.val)} (hk : k₁ = k₂)
    (ha : ∀ (i : ℕ) (h₁ : i < k₁.val) (h₂ : i < k₂.val), a₁.toFun ⟨i, h₁⟩ = a₂.toFun ⟨i, h₂⟩)
    (hb : ∀ (t : ℕ) (h₁ : t < n - k₁.val) (h₂ : t < n - k₂.val),
      b₁.toFun ⟨t, h₁⟩ = b₂.toFun ⟨t, h₂⟩) :
    (⟨k₁, (a₁, b₁)⟩ : Σ k : Fin (n + 1), SemiorderCode k.val × SemiorderCode (n - k.val)) =
      ⟨k₂, (a₂, b₂)⟩ := by
  subst hk
  exact congrArg (Sigma.mk k₁) <| Prod.ext (SemiorderCode.ext (funext fun i ↦ ha _ i.isLt i.isLt))
    (SemiorderCode.ext (funext fun t ↦ hb _ t.isLt t.isLt))

private def semiorderCodeLastTouch {n : ℕ} (c : SemiorderCode (n + 1)) : Fin (n + 1) :=
  (Finset.univ.filter fun j : Fin (n + 1) ↦ c.toFun j = j.val).max'
    ⟨0, by simp [Nat.eq_zero_of_le_zero (c.le_self 0)]⟩

private lemma semiorderCodeLastTouch_eq {n : ℕ} (c : SemiorderCode (n + 1)) :
    c.toFun (semiorderCodeLastTouch c) = (semiorderCodeLastTouch c).val :=
  (Finset.mem_filter.mp (Finset.max'_mem
    (Finset.univ.filter fun j : Fin (n + 1) ↦ c.toFun j = j.val)
    ⟨0, by simp [Nat.eq_zero_of_le_zero (c.le_self 0)]⟩)).2

private lemma semiorderCodeLastTouch_gt {n : ℕ} (c : SemiorderCode (n + 1)) {j : Fin (n + 1)}
    (hj : semiorderCodeLastTouch c < j) : c.toFun j < j.val :=
  lt_of_le_of_ne (c.le_self j) fun heq ↦
    not_le_of_gt hj (Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩))

private def semiorderCodeGlue {n : ℕ} (k : Fin (n + 1)) (c₁ : SemiorderCode k.val)
    (c₂ : SemiorderCode (n - k.val)) : SemiorderCode (n + 1) where
  toFun j :=
    if h1 : j.val < k.val then c₁.toFun ⟨j.val, h1⟩
    else if h2 : j.val = k.val then k.val
    else k.val + c₂.toFun ⟨j.val - k.val - 1, by have := j.isLt; omega⟩
  monotone i j hij := by
    dsimp only; have hij' : i.val ≤ j.val := hij
    split_ifs with hi1 hj1 hj2 hj1' hj2' hj1'' hj2'' <;> try omega
    · exact c₁.monotone hij'
    · have := c₁.le_self ⟨i.val, hi1⟩; omega
    · have := c₁.le_self ⟨i.val, hi1⟩; omega
    · have := c₂.monotone (show (⟨i.val - k.val - 1, by have := i.isLt; omega⟩ : Fin (n - k.val)) ≤
        ⟨j.val - k.val - 1, by have := j.isLt; omega⟩ from Fin.le_def.mpr (by dsimp; omega))
      omega
  le_self j := by
    split_ifs with h1 h2
    · exact c₁.le_self ⟨j.val, h1⟩
    · omega
    · have := c₂.le_self ⟨j.val - k.val - 1, by have := j.isLt; omega⟩; dsimp at this; omega

private def semiorderCodeSuccEquiv (n : ℕ) :
    SemiorderCode (n + 1) ≃
      Σ k : Fin (n + 1), SemiorderCode k.val × SemiorderCode (n - k.val) where
  toFun c :=
    let k := semiorderCodeLastTouch c
    ⟨k, ⟨fun i ↦ c.toFun ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩, fun _ _ h ↦ c.monotone h,
        fun _ ↦ c.le_self _⟩,
      ⟨fun t ↦ c.toFun ⟨k.val + 1 + t.val, by omega⟩ - k.val,
        fun _ _ h ↦ Nat.sub_le_sub_right (c.monotone (Fin.le_def.mpr (by dsimp; omega))) k.val,
        fun t ↦ by
          have hlt := semiorderCodeLastTouch_gt c
            (show k < ⟨k.val + 1 + t.val, by omega⟩ from Fin.lt_def.mpr (by dsimp; omega))
          dsimp at hlt; omega⟩⟩
  invFun p := semiorderCodeGlue p.1 p.2.1 p.2.2
  left_inv c := by
    ext j; set k := semiorderCodeLastTouch c; dsimp only [semiorderCodeGlue]
    split_ifs with h1 h2
    · rfl
    · rw [Fin.ext h2, semiorderCodeLastTouch_eq c]
    · have hm := c.monotone (Fin.le_def.mpr (show k.val ≤ j.val by omega))
      rw [semiorderCodeLastTouch_eq c] at hm
      rw [show (⟨k.val + 1 + (j.val - k.val - 1), by omega⟩ : Fin (n + 1)) = j from
        Fin.ext (by dsimp; omega)]; omega
  right_inv := fun ⟨k, c₁, c₂⟩ ↦ by
    set c := semiorderCodeGlue k c₁ c₂
    have hk_eq : semiorderCodeLastTouch c = k := le_antisymm
      (Finset.max'_le _ _ _ fun j hj ↦ by
        have hcj : c.toFun j = j.val := (Finset.mem_filter.mp hj).2
        by_contra hgt
        have hval : c.toFun j =
            k.val + c₂.toFun ⟨j.val - k.val - 1, by have := j.isLt; omega⟩ := by
          simp only [c, semiorderCodeGlue, show ¬ j.val < k.val by omega,
            show j.val ≠ k.val by omega, ↓reduceDIte]
        have hle := c₂.le_self ⟨j.val - k.val - 1, by have := j.isLt; omega⟩; dsimp at hle; omega)
      (Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, by
        simp [c, semiorderCodeGlue]⟩))
    refine sigma_semiorderCode_ext hk_eq
      (fun i _ h₂ ↦ by simp only [semiorderCodeGlue, h₂, ↓reduceDIte]) fun t _ h₂ ↦ ?_
    have hidx : (⟨(semiorderCodeLastTouch c).val + 1 + t, by omega⟩ : Fin (n + 1)) =
        ⟨k.val + 1 + t, by omega⟩ := Fin.ext (by dsimp; rw [hk_eq])
    have hsub : (⟨k.val + 1 + t - k.val - 1, by omega⟩ : Fin (n - k.val)) = ⟨t, h₂⟩ :=
      Fin.ext (by dsimp; omega)
    change c.toFun ⟨(semiorderCodeLastTouch c).val + 1 + t, _⟩ -
        (semiorderCodeLastTouch c).val = c₂.toFun ⟨t, h₂⟩
    rw [hidx, hk_eq]
    simp only [c, semiorderCodeGlue, show ¬ k.val + 1 + t < k.val by omega,
      show k.val + 1 + t ≠ k.val by omega, ↓reduceDIte, hsub]
    omega

private lemma card_semiorderCode_aux (n : ℕ) :
    @Fintype.card (SemiorderCode n) (semiorderCodeFintype n) = catalan n := by
  let _ : ∀ m, Fintype (SemiorderCode m) := semiorderCodeFintype
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [catalan_zero]
      let _ : Unique (SemiorderCode 0) :=
        ⟨⟨⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩,
          fun _ ↦ SemiorderCode.ext (funext fun i ↦ i.elim0)⟩
      exact Fintype.card_unique
    | succ n =>
      rw [Fintype.card_congr (semiorderCodeSuccEquiv n), Fintype.card_sigma, catalan_succ]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Fintype.card_prod, ih k.val k.isLt, ih (n - k.val) (by omega)]

/-- Bijection between `SemiorderCode n` and `Fin (catalan n)`. -/
noncomputable def semiorderCodeEquivFin (n : ℕ) : SemiorderCode n ≃ Fin (catalan n) :=
  (@Fintype.equivFin (SemiorderCode n) (semiorderCodeFintype n)).trans
    (finCongr (card_semiorderCode_aux n))

noncomputable instance (n : ℕ) : Fintype (SemiorderCode n) :=
  Fintype.ofEquiv (Fin (catalan n)) (semiorderCodeEquivFin n).symm

/-- The number of `SemiorderCode n` sequences equals the `n`-th Catalan number `catalan n`. -/
theorem card_semiorderCode_eq_catalan (n : ℕ) : Fintype.card (SemiorderCode n) = catalan n := by
  rw [Fintype.card_congr (semiorderCodeEquivFin n), Fintype.card_fin]

/-- A finite semiorder on `Fin n`: a partial order on `Fin n` satisfying `IsSemiorder`. -/
@[ext]
structure FinSemiorder (n : ℕ) where
  /-- The underlying partial order on `Fin n`. -/
  po : PartialOrder (Fin n)
  /-- Proof that the partial order is a semiorder. -/
  isSemiorder : @IsSemiorder (Fin n) po

/-- Two finite semiorders on `Fin n` are isomorphic if there is a permutation of `Fin n`
preserving and reflecting their partial order relations. -/
def FinSemiorder.IsIso {n : ℕ} (P Q : FinSemiorder n) : Prop :=
  ∃ e : Equiv.Perm (Fin n), ∀ x y : Fin n, P.po.le x y ↔ Q.po.le (e x) (e y)

/-- Definitional equality expanding `FinSemiorder.IsIso`. -/
theorem FinSemiorder.isIso_def {n : ℕ} (P Q : FinSemiorder n) :
    P.IsIso Q =
      (∃ e : Equiv.Perm (Fin n), ∀ x y : Fin n, P.po.le x y ↔ Q.po.le (e x) (e y)) := by rfl

/-- Characterization of `FinSemiorder.IsIso`. -/
theorem FinSemiorder.isIso_iff {n : ℕ} {P Q : FinSemiorder n} :
    P.IsIso Q ↔ ∃ e : Equiv.Perm (Fin n), ∀ x y : Fin n, P.po.le x y ↔ Q.po.le (e x) (e y) :=
  Iff.rfl

/-- The setoid of order isomorphism on `FinSemiorder n`. -/
def finSemiorderSetoid (n : ℕ) : Setoid (FinSemiorder n) where
  r := FinSemiorder.IsIso
  iseqv :=
    { refl := fun _ ↦ ⟨Equiv.refl _, fun _ _ ↦ Iff.rfl⟩
      symm := fun ⟨e, h⟩ ↦ ⟨e.symm, fun x y ↦ by simpa using (h (e.symm x) (e.symm y)).symm⟩
      trans := fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ ↦
        ⟨e₁.trans e₂, fun x y ↦ (h₁ x y).trans (h₂ (e₁ x) (e₁ y))⟩ }

/-- Unlabeled finite semiorders on `n` elements: isomorphism classes of semiorders on `Fin n`. -/
def SemiorderClass (n : ℕ) : Type := Quotient (finSemiorderSetoid n)

/-- Definitional equality expanding `SemiorderClass`. -/
theorem semiorderClass_def (n : ℕ) : SemiorderClass n = Quotient (finSemiorderSetoid n) := by rfl

/-- The isomorphism class of a finite semiorder `P : FinSemiorder n`. -/
def SemiorderClass.mk {n : ℕ} (P : FinSemiorder n) : SemiorderClass n :=
  Quotient.mk (finSemiorderSetoid n) P

/-- Two finite semiorders represent the same `SemiorderClass` if and only if they are isomorphic. -/
@[simp, grind =]
theorem SemiorderClass.mk_eq_mk_iff {n : ℕ} {P Q : FinSemiorder n} :
    SemiorderClass.mk P = SemiorderClass.mk Q ↔ P.IsIso Q :=
  Quotient.eq (r := finSemiorderSetoid n)

/-- Canonical semiorder on `Fin n` constructed from a `SemiorderCode n` via
`x < y ↔ x.val < c.toFun y`. -/
def SemiorderCode.toFinSemiorder {n : ℕ} (c : SemiorderCode n) : FinSemiorder n :=
  let po : PartialOrder (Fin n) :=
    { le := fun x y ↦ x = y ∨ x.val < c.toFun y
      lt := fun x y ↦ x.val < c.toFun y
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := fun _ y _ hxy hyz ↦ hxy.elim (fun h ↦ h ▸ hyz) fun hxy ↦
        hyz.elim (fun h ↦ h ▸ Or.inr hxy) fun hyz ↦
          Or.inr (lt_trans hxy (lt_of_le_of_lt (c.le_self y) hyz))
      le_antisymm := fun x y hxy hyx ↦ hxy.elim id fun hxy ↦ hyx.elim Eq.symm fun hyx ↦ by
        have := c.le_self x; have := c.le_self y; omega
      lt_iff_le_not_ge := fun x y ↦
        ⟨fun hxy ↦ ⟨Or.inr hxy, by
            rintro (rfl | hyx)
            · have := c.le_self y; omega
            · have := c.le_self x; have := c.le_self y; omega⟩,
          fun ⟨h, hnot⟩ ↦ h.elim (fun heq ↦ False.elim (hnot (heq ▸ Or.inl rfl))) id⟩ }
  ⟨po, ⟨(@isTwoPlusTwoFree_iff (Fin n) po).mpr fun a b c' d (hab : a.val < c.toFun b)
      (hcd : c'.val < c.toFun d) ↦
      (le_total (c.toFun b) (c.toFun d)).elim
        (fun h ↦ Or.inl (Nat.lt_of_lt_of_le hab h))
        fun h ↦ Or.inr (Nat.lt_of_lt_of_le hcd h),
    fun a b c' d (hab : a.val < c.toFun b) (hbc : b.val < c.toFun c') ↦ by
      by_cases hdc : d.val < c.toFun c'
      · exact Or.inr hdc
      · exact Or.inl (Nat.lt_of_lt_of_le hab (c.monotone (Fin.le_def.mpr (by omega))))⟩⟩

private lemma card_filter_lt_fin {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ j.val < m).card = m := by
  conv_rhs => rw [← Finset.card_range m]
  exact Finset.card_bij (fun j _ ↦ j.val)
    (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦ ⟨⟨k, Nat.lt_of_lt_of_le (Finset.mem_range.mp hk) hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩

private lemma downwardClosed_mem_iff_lt_card {n : ℕ} (S : Finset (Fin n))
    (hdown : ∀ a b : Fin n, a ≤ b → b ∈ S → a ∈ S) (j : Fin n) : j ∈ S ↔ j.val < S.card := by
  refine ⟨fun hj ↦ ?_, fun hlt ↦ ?_⟩
  · have hle := Finset.card_le_card (s := Finset.univ.filter fun a : Fin n ↦ a.val < j.val + 1)
      (t := S) fun a ha ↦
        hdown a j (Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp ha).2)) hj
    rw [card_filter_lt_fin j.isLt] at hle; omega
  · by_contra hnj
    have hle := Finset.card_le_card (s := S) (t := Finset.univ.filter fun a : Fin n ↦ a.val < j.val)
      fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ a, by
        by_contra hge; exact hnj (hdown j a (Fin.le_def.mpr (by omega)) ha)⟩
    rw [card_filter_lt_fin (Nat.le_of_lt j.isLt)] at hle; omega

private lemma monotone_eq_of_comp_perm {n : ℕ} {f g : Fin n → ℕ}
    (hf : Monotone f) (hg : Monotone g) (π : Equiv.Perm (Fin n)) (h : g = f ∘ π) : f = g := by
  have hle : ∀ {f₁ g₁ : Fin n → ℕ} (_ : Monotone f₁) (_ : Monotone g₁) (ρ : Equiv.Perm (Fin n)),
      g₁ = f₁ ∘ ρ → ∀ k : Fin n, g₁ k ≤ f₁ k := fun {f₁ g₁} hf₁ hg₁ ρ hρ k ↦ by
    by_contra hlt; push Not at hlt
    let A := Finset.univ.filter fun j : Fin n ↦ f₁ j ≤ f₁ k
    let B := Finset.univ.filter fun j : Fin n ↦ g₁ j ≤ f₁ k
    have hA : k.val + 1 ≤ A.card := by
      have hcard := Finset.card_le_card (s := Finset.univ.filter fun j : Fin n ↦ j.val < k.val + 1)
        (t := A) fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j,
          hf₁ (Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hj).2))⟩
      rwa [card_filter_lt_fin k.isLt] at hcard
    have hAB : B.card = A.card := Finset.card_bij (fun j _ ↦ ρ j)
      (fun _ hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [hρ] using (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h' ↦ ρ.injective h') fun j hj ↦ ⟨ρ.symm j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa [hρ] using (Finset.mem_filter.mp hj).2⟩, ρ.apply_symm_apply j⟩
    have hB : B.card ≤ k.val := by
      have hcard := Finset.card_le_card (s := B) (t :=
        Finset.univ.filter fun j : Fin n ↦ j.val < k.val)
        fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
          have hgj : g₁ j ≤ f₁ k := (Finset.mem_filter.mp hj).2
          by_contra hge; have := hg₁ (Fin.le_def.mpr (show k.val ≤ j.val by omega)); omega⟩
      rwa [card_filter_lt_fin (Nat.le_of_lt k.isLt)] at hcard
    omega
  exact funext fun i ↦ le_antisymm (hle hg hf π.symm (by funext k; simp [h]) i) (hle hf hg π h i)

private noncomputable def finSemiorderDown {n : ℕ} (P : FinSemiorder n) (x : Fin n) :
    Finset (Fin n) := by classical exact Finset.univ.filter fun z ↦ P.po.lt z x

private noncomputable def finSemiorderUp {n : ℕ} (P : FinSemiorder n) (x : Fin n) :
    Finset (Fin n) := by classical exact Finset.univ.filter fun z ↦ P.po.lt x z

private noncomputable def finSemiorderScore {n : ℕ} (P : FinSemiorder n) (x : Fin n) : ℕ :=
  (finSemiorderDown P x).card * (n + 1) + (n - (finSemiorderUp P x).card)

private lemma finSemiorderScore_le_subsets {n : ℕ} (P : FinSemiorder n) {x y : Fin n}
    (h : finSemiorderScore P x ≤ finSemiorderScore P y) :
    finSemiorderDown P x ⊆ finSemiorderDown P y ∧ finSemiorderUp P y ⊆ finSemiorderUp P x := by
  classical
  let _ : PartialOrder (Fin n) := P.po
  have hDlin : finSemiorderDown P x ⊆ finSemiorderDown P y ∨
      finSemiorderDown P y ⊆ finSemiorderDown P x := by
    by_contra hnot; push Not at hnot
    rcases Finset.not_subset.mp hnot.1 with ⟨a, ha, hnay⟩
    rcases Finset.not_subset.mp hnot.2 with ⟨c, hc, hncx⟩
    simp only [finSemiorderDown, Finset.mem_filter, Finset.mem_univ, true_and] at ha hnay hc hncx
    exact ((isTwoPlusTwoFree_iff (Fin n)).mp P.isSemiorder.1 a x c y ha hc).elim hnay hncx
  have hUlin : finSemiorderUp P y ⊆ finSemiorderUp P x ∨
      finSemiorderUp P x ⊆ finSemiorderUp P y := by
    by_contra hnot; push Not at hnot
    rcases Finset.not_subset.mp hnot.1 with ⟨a, ha, hnax⟩
    rcases Finset.not_subset.mp hnot.2 with ⟨c, hc, hncy⟩
    simp only [finSemiorderUp, Finset.mem_filter, Finset.mem_univ, true_and] at ha hnax hc hncy
    exact ((isTwoPlusTwoFree_iff (Fin n)).mp P.isSemiorder.1 y a x c ha hc).elim hncy hnax
  have hUx : (finSemiorderUp P x).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (finSemiorderUp P x)
  have hUy : (finSemiorderUp P y).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (finSemiorderUp P y)
  have hDcard : (finSemiorderDown P x).card ≤ (finSemiorderDown P y).card := by
    by_contra hgt
    have hmul := Nat.mul_le_mul_right (n + 1) (show (finSemiorderDown P y).card + 1 ≤
      (finSemiorderDown P x).card by omega)
    rw [Nat.add_mul, one_mul] at hmul; unfold finSemiorderScore at h; omega
  have hDsub : finSemiorderDown P x ⊆ finSemiorderDown P y :=
    hDlin.elim id fun hsub ↦ (Finset.eq_of_subset_of_card_le hsub hDcard).symm.subset
  refine ⟨hDsub, (eq_or_lt_of_le hDcard).elim (fun hDeq ↦ ?_) fun hDlt ↦ ?_⟩
  · have hUcard : (finSemiorderUp P y).card ≤ (finSemiorderUp P x).card := by
      unfold finSemiorderScore at h; rw [hDeq] at h; omega
    exact hUlin.elim id fun hsub ↦ (Finset.eq_of_subset_of_card_le hsub hUcard).symm.subset
  · rcases Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
        ⟨hDsub, fun heq ↦ by rw [heq] at hDlt; exact lt_irrefl _ hDlt⟩) with ⟨a, hay, hnax⟩
    intro b hby
    simp only [finSemiorderDown, finSemiorderUp, Finset.mem_filter, Finset.mem_univ,
      true_and] at hay hnax hby ⊢
    exact (P.isSemiorder.2 a y b x hay hby).resolve_left hnax

private lemma finSemiorder_sort_lt_iff {n : ℕ} (P : FinSemiorder n) (j i : Fin n) :
    P.po.lt (Tuple.sort (finSemiorderScore P) j) (Tuple.sort (finSemiorderScore P) i) ↔
      j.val < (finSemiorderDown P (Tuple.sort (finSemiorderScore P) i)).card := by
  classical
  let σ := Tuple.sort (finSemiorderScore P)
  let S := Finset.univ.filter fun k : Fin n ↦ P.po.lt (σ k) (σ i)
  have hcard : S.card = (finSemiorderDown P (σ i)).card := Finset.card_bij (fun k _ ↦ σ k)
    (fun _ hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ _ _ h ↦ σ.injective h) fun z hz ↦ ⟨σ.symm z, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa [finSemiorderDown] using hz⟩, σ.apply_symm_apply z⟩
  have hdown : ∀ a b : Fin n, a ≤ b → b ∈ S → a ∈ S := fun a b hab hb ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp
      ((finSemiorderScore_le_subsets P (Tuple.monotone_sort (finSemiorderScore P) hab)).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩))).2⟩
  have hmem := downwardClosed_mem_iff_lt_card S hdown j
  rw [hcard] at hmem; simpa [S] using hmem

private noncomputable def finSemiorderCode {n : ℕ} (P : FinSemiorder n) : SemiorderCode n where
  toFun i := (finSemiorderDown P (Tuple.sort (finSemiorderScore P) i)).card
  monotone i j hij := Finset.card_le_card
    (finSemiorderScore_le_subsets P (Tuple.monotone_sort (finSemiorderScore P) hij)).1
  le_self i := by
    have hirr : ¬ P.po.lt (Tuple.sort (finSemiorderScore P) i)
        (Tuple.sort (finSemiorderScore P) i) := @lt_irrefl _ P.po.toPreorder _
    rw [finSemiorder_sort_lt_iff] at hirr; omega

private lemma finSemiorder_iso_code {n : ℕ} (P : FinSemiorder n) :
    (finSemiorderCode P).toFinSemiorder.IsIso P := by
  let σ := Tuple.sort (finSemiorderScore P)
  refine ⟨σ, fun j i ↦ ?_⟩
  change j = i ∨ j.val < (finSemiorderCode P).toFun i ↔ P.po.le (σ j) (σ i)
  have hle : P.po.le (σ j) (σ i) ↔ σ j = σ i ∨ P.po.lt (σ j) (σ i) := @le_iff_eq_or_lt _ P.po _ _
  rw [hle, σ.injective.eq_iff, finSemiorder_sort_lt_iff P j i]; rfl

private lemma finSemiorderCode_eq_of_isIso {n : ℕ} {P Q : FinSemiorder n} (h : P.IsIso Q) :
    finSemiorderCode P = finSemiorderCode Q := by
  classical
  rcases h with ⟨e, he⟩
  have helt : ∀ x y : Fin n, P.po.lt x y ↔ Q.po.lt (e x) (e y) := fun x y ↦ by
    rw [P.po.lt_iff_le_not_ge, Q.po.lt_iff_le_not_ge, he x y, he y x]
  have hcard_e : ∀ x : Fin n, (finSemiorderDown Q (e x)).card = (finSemiorderDown P x).card :=
    fun x ↦ Finset.card_bij (fun z _ ↦ e.symm z)
      (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hz' := (Finset.mem_filter.mp hz).2; rw [helt, e.apply_symm_apply]; exact hz'⟩)
      (fun _ _ _ _ h' ↦ e.symm.injective h') fun z hz ↦ ⟨e z, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (helt z x).mp (Finset.mem_filter.mp hz).2⟩, e.symm_apply_apply z⟩
  let σP := Tuple.sort (finSemiorderScore P); let σQ := Tuple.sort (finSemiorderScore Q)
  let π : Equiv.Perm (Fin n) := σQ.trans (e.symm.trans σP.symm)
  refine SemiorderCode.ext <|
    monotone_eq_of_comp_perm (finSemiorderCode P).monotone (finSemiorderCode Q).monotone π ?_
  funext j; dsimp only [finSemiorderCode, Function.comp_apply, π, Equiv.trans_apply]
  rw [σP.apply_symm_apply, ← hcard_e, e.apply_symm_apply]

private lemma finSemiorderCode_toFinSemiorder {n : ℕ} (c : SemiorderCode n) :
    finSemiorderCode c.toFinSemiorder = c := by
  classical
  let σ := Tuple.sort (finSemiorderScore c.toFinSemiorder)
  refine SemiorderCode.ext <|
    (monotone_eq_of_comp_perm c.monotone (finSemiorderCode c.toFinSemiorder).monotone σ ?_).symm
  funext i; dsimp only [finSemiorderCode, Function.comp_apply]
  have hset : finSemiorderDown c.toFinSemiorder (σ i) =
      Finset.univ.filter fun j : Fin n ↦ j.val < c.toFun (σ i) := by
    ext j; simp only [finSemiorderDown, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  rw [hset]
  exact card_filter_lt_fin (Nat.le_of_lt (Nat.lt_of_le_of_lt (c.le_self (σ i)) (σ i).isLt))

/-- Bijection between isomorphism classes of finite semiorders on `Fin n` and `SemiorderCode n`. -/
noncomputable def semiorderClassEquivCode (n : ℕ) : SemiorderClass n ≃ SemiorderCode n where
  toFun := Quotient.lift finSemiorderCode fun _ _ h ↦ finSemiorderCode_eq_of_isIso h
  invFun c := SemiorderClass.mk c.toFinSemiorder
  left_inv x := Quotient.inductionOn x fun P ↦
    SemiorderClass.mk_eq_mk_iff.mpr (finSemiorder_iso_code P)
  right_inv c := finSemiorderCode_toFinSemiorder c

noncomputable instance (n : ℕ) : Fintype (SemiorderClass n) :=
  Fintype.ofEquiv (SemiorderCode n) (semiorderClassEquivCode n).symm

/-- **Catalan Enumeration of Unlabeled Semiorders**: the number of isomorphism classes of
semiorders on `n` elements equals the `n`-th Catalan number `catalan n`. -/
theorem card_semiorderClass_eq_catalan (n : ℕ) :
    Fintype.card (SemiorderClass n) = catalan n := by
  rw [Fintype.card_congr (semiorderClassEquivCode n), card_semiorderCode_eq_catalan]

end CatalanEnumeration

section Witnesses

/-- Concrete `2 + 2` witness: `TwoPlusTwoPoset` fails `IsTwoPlusTwoFree` and hence is not an
interval order. -/
theorem not_isIntervalOrder_twoPlusTwoPoset :
    ¬ IsTwoPlusTwoFree TwoPlusTwoPoset ∧ ¬ IsIntervalOrder TwoPlusTwoPoset := by
  have h22 : ¬ IsTwoPlusTwoFree TwoPlusTwoPoset :=
    PaperLib.Order.not_isTwoPlusTwoFree_twoPlusTwo
  exact ⟨h22, fun hint ↦ h22 hint.isTwoPlusTwoFree⟩

/-- Concrete `3 + 1` witness: `ThreePlusOnePoset` admits an explicit real interval representation
(hence is an interval order) while failing `IsSemiorder`, separating interval orders from
semiorders. -/
theorem threePlusOnePoset_intervalOrder_not_semiorder :
    IsIntervalOrder ThreePlusOnePoset ∧ ¬ IsSemiorder ThreePlusOnePoset := by
  let l : ThreePlusOnePoset → ℝ | .c0 => 0 | .c1 => 2 | .c2 => 4 | .d0 => 0
  let r : ThreePlusOnePoset → ℝ | .c0 => 1 | .c1 => 3 | .c2 => 5 | .d0 => 5
  refine ⟨⟨l, r, fun x ↦ by cases x <;> norm_num [l, r], fun x y ↦ by
      cases x <;> cases y <;> simp only [l, r] <;> constructor <;> intro h <;>
        first | decide | exact absurd h (by decide) | (norm_num; done) | linarith⟩,
    fun hsemi ↦ ?_⟩
  rcases hsemi.2 .c0 .c1 .c2 .d0 (by decide) (by decide) with h' | h' <;>
    exact absurd h' (by decide)

/-- Concrete `n = 3` Catalan enumeration witness: there are exactly `5 = catalan 3` unlabeled
semiorders on `3` elements. -/
theorem card_semiorderClass_three : Fintype.card (SemiorderClass 3) = 5 := by
  rw [card_semiorderClass_eq_catalan, catalan_three]

/-- Concrete unit-interval non-linear witness: a 3-element semiorder (`0 < 2`, with `1`
incomparable to both `0` and `2`) admitting an explicit unit-interval representation
`f = ![0, 1/2, 3/2]`. -/
theorem exists_nonLinear_unitInterval_semiorder :
    ∃ (po : PartialOrder (Fin 3)) (f : Fin 3 → ℝ),
      @IsUnitIntervalRep (Fin 3) po.toLT f ∧
      @IsSemiorder (Fin 3) po ∧
      (∃ x y : Fin 3, po.lt x y) ∧
      (∃ x y : Fin 3, x ≠ y ∧ ¬ po.le x y ∧ ¬ po.le y x) := by
  let c : SemiorderCode 3 := ⟨![0, 0, 1], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i ↦ by fin_cases i <;> simp⟩
  let f : Fin 3 → ℝ := ![0, 1 / 2, 3 / 2]
  refine ⟨c.toFinSemiorder.po, f, fun x y ↦ by
      change x.val < c.toFun y ↔ f x + 1 < f y
      fin_cases x <;> fin_cases y <;> simp [c, f] <;> norm_num,
    c.toFinSemiorder.isSemiorder, ⟨0, 2, by change (0 : ℕ) < 1; omega⟩,
    ⟨0, 1, by decide, by change ¬ ((0 : Fin 3) = 1 ∨ (0 : ℕ) < 0); decide,
      by change ¬ ((1 : Fin 3) = 0 ∨ (1 : ℕ) < 0); decide⟩⟩

end Witnesses

end PaperLib.Order.GreeneBollobasFishburn
