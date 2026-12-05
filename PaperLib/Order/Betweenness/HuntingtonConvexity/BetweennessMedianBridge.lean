module

public import PaperLib.Combinatorics.StructuralDecomposition.TreeMedian
public import PaperLib.Order.Betweenness.MedianAlgebra.Metric

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.WLOG

/-!
# Ternary Order Betweenness, Huntington–Kline Representation, and Sholander's Median Bridge

Axiomatic theory of non-strict ternary betweenness spaces, linear order representations, and
Sholander's bridge linking distributive lattices, ternary median algebras, median metric spaces,
and graph trees:

1. **Axiomatic ternary betweenness & convexity**: `BetweennessSpace` (omitting outer transitivity
   so distributive lattices and median algebras are instances), derived identities, segments
   (`betweenSegment`), and `IsBetweenConvex` closure under `∅`, `{x}`, `Set.univ`, `∩`, `⋂₀`, `⋂`.
2. **Huntington–Kline linear betweenness & Helly number `2`**: `IsHuntingtonLinear`,
   `betweennessOfLinearOrder`, `betweennessOfLinearOrder_satisfies_huntington`,
   `huntingtonLinearBetweenness_induces_totalOrder` (existence + uniqueness up to exact reversal),
   and Helly number `2` for `IsBetweenConvex` families.
3. **Sholander's bridge**: `betweennessOfMedianAlgebra`, `betweennessOfDistribLattice`,
   `medianAlgebra_to_latticeBetweenness` (coincidence with `DistribLattice.toMedianAlgebra` plus
   pointed `SemilatticeInf`/`OrderBot` and bounded `DistribLattice` reconstruction),
   `betweennessOfMetricSpace` under `IsMedianMetricSpace`, and `betweennessOfTree` (path/median
   equivalence and tree outer transitivity).
4. **Non-vacuity witnesses**: `ℤ`, `Fin 3`, `ℝ`, `Bool × Bool`, `pathGraph 3`, and `starGraph 0`.

All proofs use standard Lean axioms only.

## Main declarations

- `PaperLib.Order.AntisymCompareBetween.BetweennessSpace`,
  `PaperLib.Order.AntisymCompareBetween.betweenSegment`,
  `PaperLib.Order.AntisymCompareBetween.IsBetweenConvex`
- `PaperLib.Order.AntisymCompareBetween.IsHuntingtonLinear`,
  `PaperLib.Order.AntisymCompareBetween.betweennessOfLinearOrder`,
  `PaperLib.Order.AntisymCompareBetween.betweennessOfLinearOrder_satisfies_huntington`,
  `PaperLib.Order.AntisymCompareBetween.huntingtonLinearBetweenness_induces_totalOrder`
- `PaperLib.Order.AntisymCompareBetween.betweennessOfMedianAlgebra`,
  `PaperLib.Order.AntisymCompareBetween.betweennessOfDistribLattice`,
  `PaperLib.Order.AntisymCompareBetween.medianAlgebra_to_latticeBetweenness`,
  `PaperLib.Order.AntisymCompareBetween.betweennessOfMetricSpace`,
  `PaperLib.Order.AntisymCompareBetween.betweennessOfTree`

## Formalization notes

None.
-/

namespace PaperLib.Order.AntisymCompareBetween

open PaperLib

public section

/-! ### 1. Axiomatic Ternary `BetweennessSpace` and Betweenness-Convexity -/

section AxiomaticBetweenness

/-- Predicate bundling the five defining axioms of a non-strict ternary betweenness relation. -/
@[expose]
def IsBetweennessAxioms {X : Type*} (B : X → X → X → Prop) : Prop :=
  (∀ a b : X, B a a b) ∧
  (∀ {a b c : X}, B a b c → B c b a) ∧
  (∀ {a b : X}, B a b a → a = b) ∧
  (∀ {a b c d : X}, B a b c → B a d b → B a d c) ∧
  (∀ {a b c d : X}, B a b c → B a d b → B d b c)

/-- An axiomatic non-strict **ternary betweenness space** on `X`, equipped with `between a b c`
("`b` lies between `a` and `c`") satisfying left self-betweenness, symmetry, antisymmetry, and
both inner transitivity laws. -/
class BetweennessSpace (X : Type*) where
  /-- The ternary betweenness relation bundled with its five defining axioms. -/
  rel : {B : X → X → X → Prop // IsBetweennessAxioms B}

/-- The ternary betweenness relation `between a b c` ("`b` lies between `a` and `c`"). -/
@[expose]
def between {X : Type*} [B : BetweennessSpace X] : X → X → X → Prop := B.rel.1

/-- Every point lies between itself and any other point (`between a a b`). -/
theorem between_self_left {X : Type*} [B : BetweennessSpace X] (a b : X) : between a a b :=
  B.rel.2.1 a b

/-- Symmetry in the endpoints (`between a b c → between c b a`). -/
theorem between_symm {X : Type*} [B : BetweennessSpace X] {a b c : X} :
    between a b c → between c b a := B.rel.2.2.1

/-- Antisymmetry (`between a b a → a = b`). -/
theorem between_antisymm {X : Type*} [B : BetweennessSpace X] {a b : X} :
    between a b a → a = b := B.rel.2.2.2.1

/-- Left inner transitivity (`between a b c → between a d b → between a d c`). -/
theorem between_trans_inner {X : Type*} [B : BetweennessSpace X] {a b c d : X} :
    between a b c → between a d b → between a d c := B.rel.2.2.2.2.1

/-- Right inner transitivity (`between a b c → between a d b → between d b c`). -/
theorem between_trans_inner_right {X : Type*} [B : BetweennessSpace X] {a b c d : X} :
    between a b c → between a d b → between d b c := B.rel.2.2.2.2.2

/-- Two `BetweennessSpace` structures on `X` coincide if their `between` predicates agree. -/
@[ext]
theorem BetweennessSpace.ext {X : Type*} {B₁ B₂ : BetweennessSpace X}
    (h : ∀ a b c : X, @between X B₁ a b c ↔ @between X B₂ a b c) : B₁ = B₂ := by
  cases B₁ with | mk r₁ => cases B₂ with | mk r₂ =>
  congr 1; exact Subtype.ext (funext fun a ↦ funext fun b ↦ funext fun c ↦ propext (h a b c))

section DerivedBetweenness

variable {X : Type*} [BetweennessSpace X]

/-- Right endpoint self-betweenness: `between a b b`. -/
theorem between_self_right (a b : X) : between a b b := between_symm (between_self_left b a)

/-- Symmetry equivalence: `between a b c ↔ between c b a`. -/
theorem between_comm {a b c : X} : between a b c ↔ between c b a :=
  ⟨between_symm, between_symm⟩

/-- Middle-point collapse: `between a b a ↔ a = b`. -/
@[simp, grind =]
theorem between_self_mid_iff {a b : X} : between a b a ↔ a = b :=
  ⟨between_antisymm, fun h ↦ h ▸ between_self_left a a⟩

/-- Left-middle antisymmetry: `between a b c → between b a c → a = b`. -/
theorem between_swap_antisymm {a b c : X} (h₁ : between a b c) (h₂ : between b a c) : a = b :=
  between_antisymm (between_trans_inner_right (between_symm h₁) (between_symm h₂))

/-- Middle-right antisymmetry: `between a b c → between a c b → b = c`. -/
theorem between_swap_antisymm_right {a b c : X} (h₁ : between a b c) (h₂ : between a c b) :
    b = c :=
  (between_swap_antisymm (between_symm h₁) (between_symm h₂)).symm

/-- Symmetric inner transitivity from the right subsegment:
`between a b c → between b d c → between a d c`. -/
theorem between_trans_inner_right_symm {a b c d : X}
    (h₁ : between a b c) (h₂ : between b d c) : between a d c :=
  between_symm (between_trans_inner (between_symm h₁) (between_symm h₂))

/-- Left-outer subsegment extraction from the right subsegment:
`between a b c → between b d c → between a b d`. -/
theorem between_trans_left_of_right {a b c d : X}
    (h₁ : between a b c) (h₂ : between b d c) : between a b d :=
  between_symm (between_trans_inner_right (between_symm h₁) (between_symm h₂))

/-- The **betweenness segment** `betweenSegment a c := {b : X | between a b c}`. -/
@[expose]
def betweenSegment (a c : X) : Set X := {b : X | between a b c}

/-- Definitional equality for `betweenSegment`. -/
lemma betweenSegment_def (a c : X) : betweenSegment a c = {b : X | between a b c} := rfl

/-- Membership characterization for `betweenSegment`. -/
@[simp, grind =]
lemma mem_betweenSegment_iff {a b c : X} : b ∈ betweenSegment a c ↔ between a b c := Iff.rfl

/-- The left endpoint `a` belongs to `betweenSegment a c`. -/
theorem left_mem_betweenSegment (a c : X) : a ∈ betweenSegment a c := between_self_left a c

/-- The right endpoint `c` belongs to `betweenSegment a c`. -/
theorem right_mem_betweenSegment (a c : X) : c ∈ betweenSegment a c := between_self_right a c

/-- Symmetry of betweenness segments: `betweenSegment a c = betweenSegment c a`. -/
theorem betweenSegment_comm (a c : X) : betweenSegment a c = betweenSegment c a := by
  ext b; exact between_comm

/-- Degenerate segments collapse to singletons: `betweenSegment a a = {a}`. -/
@[simp]
theorem betweenSegment_self (a : X) : betweenSegment a a = {a} := by
  ext b; simp [between_self_mid_iff, eq_comm]

/-- Nested segment containment:
`b ∈ betweenSegment a c → betweenSegment a b ⊆ betweenSegment a c`. -/
theorem betweenSegment_subset_of_mem {a b c : X} (hb : b ∈ betweenSegment a c) :
    betweenSegment a b ⊆ betweenSegment a c := fun _ hd ↦ between_trans_inner hb hd

/-- If `b ∈ betweenSegment a c`, then `betweenSegment a b ∩ betweenSegment b c = {b}`. -/
theorem betweenSegment_inter_eq_of_mem {a b c : X} (hb : b ∈ betweenSegment a c) :
    betweenSegment a b ∩ betweenSegment b c = {b} := by
  ext x; simp only [Set.mem_inter_iff, mem_betweenSegment_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨haxb, hbxc⟩ ↦ ?_, ?_⟩
  · exact (between_swap_antisymm hbxc (between_trans_inner_right hb haxb)).symm
  · rintro rfl; exact ⟨between_self_right a x, between_self_left x c⟩

/-- A subset `C : Set X` is **betweenness-convex** if `betweenSegment a c ⊆ C` whenever
`a, c ∈ C`. -/
@[expose]
def IsBetweenConvex (C : Set X) : Prop :=
  ∀ ⦃a⦄, a ∈ C → ∀ ⦃c⦄, c ∈ C → betweenSegment a c ⊆ C

/-- Definitional equality for `IsBetweenConvex`. -/
lemma isBetweenConvex_def (C : Set X) :
    IsBetweenConvex C = (∀ ⦃a⦄, a ∈ C → ∀ ⦃c⦄, c ∈ C → betweenSegment a c ⊆ C) := rfl

/-- Characterization of `IsBetweenConvex` in terms of `between`. -/
@[grind =]
lemma isBetweenConvex_iff {C : Set X} :
    IsBetweenConvex C ↔ ∀ ⦃a b c : X⦄, a ∈ C → c ∈ C → between a b c → b ∈ C :=
  ⟨fun h _ _ _ ha hc habc ↦ h ha hc habc, fun h _ ha _ hc _ hmem ↦ h ha hc hmem⟩

/-- The empty set is betweenness-convex. -/
theorem isBetweenConvex_empty : IsBetweenConvex (∅ : Set X) := fun _ hx ↦ hx.elim

/-- Every singleton `{x}` is betweenness-convex. -/
theorem isBetweenConvex_singleton (x : X) : IsBetweenConvex ({x} : Set X) := by
  intro a ha c hc b hb; rw [Set.mem_singleton_iff] at ha hc; subst ha hc; simpa using hb

/-- The universal set `Set.univ` is betweenness-convex. -/
theorem isBetweenConvex_univ : IsBetweenConvex (Set.univ : Set X) := fun _ _ _ _ _ _ ↦ trivial

/-- The intersection of two betweenness-convex sets is betweenness-convex. -/
theorem IsBetweenConvex.inter {C D : Set X} (hC : IsBetweenConvex C) (hD : IsBetweenConvex D) :
    IsBetweenConvex (C ∩ D) := fun _ hx _ hy _ hb ↦ ⟨hC hx.1 hy.1 hb, hD hx.2 hy.2 hb⟩

/-- An arbitrary set-intersection of betweenness-convex sets is betweenness-convex. -/
theorem IsBetweenConvex.sInter {ℭ : Set (Set X)} (hℭ : ∀ C ∈ ℭ, IsBetweenConvex C) :
    IsBetweenConvex (⋂₀ ℭ) := fun _ hx _ hy _ hb C hC ↦ hℭ C hC (hx C hC) (hy C hC) hb

/-- An indexed intersection of betweenness-convex sets is betweenness-convex. -/
theorem IsBetweenConvex.iInter {ι : Type*} {C : ι → Set X} (hC : ∀ i, IsBetweenConvex (C i)) :
    IsBetweenConvex (⋂ i, C i) :=
  fun _ hx _ hy _ hb ↦
    Set.mem_iInter.mpr fun i ↦ hC i (Set.mem_iInter.mp hx i) (Set.mem_iInter.mp hy i) hb

end DerivedBetweenness

end AxiomaticBetweenness

/-! ### 2. Huntington–Kline Linear Betweenness, Representation, and Helly Number 2 -/

section HuntingtonLinear

/-- A `BetweennessSpace X` satisfies **Huntington–Kline linear betweenness** (`IsHuntingtonLinear`)
if every triple is linearly ordered by `between` and outer transitivity holds when `b ≠ c`. -/
@[expose]
def IsHuntingtonLinear (X : Type*) [BetweennessSpace X] : Prop :=
  (∀ a b c : X, between a b c ∨ between b c a ∨ between c a b) ∧
  (∀ a b c d : X, b ≠ c → between a b c → between b c d → between a c d)

/-- Definitional equality for `IsHuntingtonLinear`. -/
lemma isHuntingtonLinear_def (X : Type*) [BetweennessSpace X] :
    IsHuntingtonLinear X =
      ((∀ a b c : X, between a b c ∨ between b c a ∨ between c a b) ∧
       (∀ a b c d : X, b ≠ c → between a b c → between b c d → between a c d)) := rfl

/-- Characterization of `IsHuntingtonLinear`. -/
@[grind =]
lemma isHuntingtonLinear_iff (X : Type*) [BetweennessSpace X] :
    IsHuntingtonLinear X ↔
      (∀ a b c : X, between a b c ∨ between b c a ∨ between c a b) ∧
      (∀ a b c d : X, b ≠ c → between a b c → between b c d → between a c d) := Iff.rfl

section HuntingtonAPI

variable {X : Type*} [BetweennessSpace X]

/-- Triple totality extracted from `IsHuntingtonLinear`. -/
theorem IsHuntingtonLinear.total (hH : IsHuntingtonLinear X) (a b c : X) :
    between a b c ∨ between b c a ∨ between c a b := hH.1 a b c

/-- Outer transitivity extracted from `IsHuntingtonLinear`. -/
theorem IsHuntingtonLinear.trans_outer (hH : IsHuntingtonLinear X) {a b c d : X}
    (hbc : b ≠ c) (habc : between a b c) (hbcd : between b c d) : between a c d :=
  hH.2 a b c d hbc habc hbcd

/-- Left-shifted outer transitivity in an `IsHuntingtonLinear` space. -/
theorem IsHuntingtonLinear.trans_outer_left (hH : IsHuntingtonLinear X) {a b c d : X}
    (hbc : b ≠ c) (habc : between a b c) (hbcd : between b c d) : between a b d :=
  between_symm (hH.trans_outer hbc.symm (between_symm hbcd) (between_symm habc))

/-- Huntington–Kline Postulate 9 (point split): `between a b c → between a b d ∨ between d b c`. -/
theorem IsHuntingtonLinear.point_split (hH : IsHuntingtonLinear X) {a b c : X}
    (habc : between a b c) (d : X) : between a b d ∨ between d b c := by
  rcases hH.total a b d with habd | hbda | hdab
  · exact Or.inl habd
  · exact Or.inr (between_trans_inner_right habc (between_symm hbda))
  · rcases eq_or_ne a b with rfl | hab
    · exact Or.inl (between_self_left a d)
    · exact Or.inr (hH.trans_outer hab hdab habc)

/-- Cyclic antisymmetry: `between a b c → between b c a → b = c`. -/
theorem IsHuntingtonLinear.cyclic_antisymm {a b c : X}
    (habc : between a b c) (hbca : between b c a) : b = c :=
  between_swap_antisymm_right habc (between_symm hbca)

end HuntingtonAPI

/-- The canonical `BetweennessSpace` induced by a `LinearOrder X`:
`between a b c ↔ (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a)`. Registered as a `def`. -/
@[expose, instance_reducible]
def betweennessOfLinearOrder (X : Type*) [LinearOrder X] : BetweennessSpace X where
  rel := ⟨fun a b c ↦ (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a),
    fun a b ↦ by
      rcases le_total a b with hab | hba
      · exact Or.inl ⟨le_rfl, hab⟩
      · exact Or.inr ⟨hba, le_rfl⟩,
    fun h ↦ h.symm,
    by rintro a b (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> exact le_antisymm h₁ h₂,
    by
      rintro a b c d (⟨hab, hbc⟩ | ⟨hcb, hba⟩) (⟨had, hdb⟩ | ⟨hbd, hda⟩)
      · exact Or.inl ⟨had, hdb.trans hbc⟩
      · have h1 : a = b := le_antisymm hab (hbd.trans hda)
        have h2 : d = a := le_antisymm hda (h1 ▸ hbd)
        subst h2; exact Or.inl ⟨le_rfl, h1 ▸ hbc⟩
      · have h1 : a = b := le_antisymm (had.trans hdb) hba
        have h2 : d = a := le_antisymm (hdb.trans hba) had
        subst h2; exact Or.inr ⟨hcb.trans hba, le_rfl⟩
      · exact Or.inr ⟨hcb.trans hbd, hda⟩,
    by
      rintro a b c d (⟨hab, hbc⟩ | ⟨hcb, hba⟩) (⟨had, hdb⟩ | ⟨hbd, hda⟩)
      · exact Or.inl ⟨hdb, hbc⟩
      · have h1 : a = b := le_antisymm hab (hbd.trans hda)
        have h2 : d = b := le_antisymm (h1 ▸ hda) hbd
        subst h2; exact Or.inl ⟨le_rfl, hbc⟩
      · have h1 : a = b := le_antisymm (had.trans hdb) hba
        have h2 : d = b := le_antisymm hdb (h1 ▸ had)
        subst h2; exact Or.inr ⟨hcb, le_rfl⟩
      · exact Or.inr ⟨hcb, hbd⟩⟩

/-- Definitional formula for `@between X (betweennessOfLinearOrder X)`. -/
lemma betweennessOfLinearOrder_between_def (X : Type*) [LinearOrder X] :
    @between X (betweennessOfLinearOrder X) =
      fun a b c ↦ (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a) := rfl

/-- Characterization of betweenness in `betweennessOfLinearOrder X`. -/
lemma betweennessOfLinearOrder_between_iff {X : Type*} [LinearOrder X] (a b c : X) :
    @between X (betweennessOfLinearOrder X) a b c ↔ (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a) :=
  Iff.rfl

/-- Segments in `betweennessOfLinearOrder X` equal `Set.Icc (min a c) (max a c)`. -/
theorem betweennessOfLinearOrder_segment_eq_Icc {X : Type*} [LinearOrder X] (a c : X) :
    @betweenSegment X (betweennessOfLinearOrder X) a c = Set.Icc (min a c) (max a c) := by
  ext b; simp only [mem_betweenSegment_iff, betweennessOfLinearOrder_between_iff, Set.mem_Icc]
  rcases le_total a c with hac | hca
  · simp only [min_eq_left hac, max_eq_right hac]
    refine ⟨fun h ↦ ?_, Or.inl⟩
    rcases h with h | ⟨h1, h2⟩; · exact h
    · have h1' : a = c := le_antisymm hac (h1.trans h2); subst h1'
      have h2' : b = a := le_antisymm h2 h1; subst h2'; exact ⟨le_rfl, le_rfl⟩
  · simp only [min_eq_right hca, max_eq_left hca]
    refine ⟨fun h ↦ ?_, Or.inr⟩
    rcases h with ⟨h1, h2⟩ | h; swap; · exact h
    · have h1' : a = c := le_antisymm (h1.trans h2) hca; subst h1'
      have h2' : b = a := le_antisymm h2 h1; subst h2'; exact ⟨le_rfl, le_rfl⟩

/-- Canonical `BetweennessSpace` instance on `ℤ` induced by its linear order. -/
instance instBetweennessSpaceInt : BetweennessSpace ℤ := betweennessOfLinearOrder ℤ

/-- Canonical `BetweennessSpace` instance on `ℝ` induced by its linear order. -/
noncomputable instance instBetweennessSpaceReal : BetweennessSpace ℝ :=
  betweennessOfLinearOrder ℝ

/-- Reversal invariance of `betweennessOfLinearOrder` under `OrderDual`. -/
theorem betweennessOfLinearOrder_dual_iff {X : Type*} [LinearOrder X] (a b c : X) :
    @between Xᵒᵈ (betweennessOfLinearOrder Xᵒᵈ)
        (OrderDual.toDual a) (OrderDual.toDual b) (OrderDual.toDual c) ↔
      @between X (betweennessOfLinearOrder X) a b c := by
  simp only [betweennessOfLinearOrder_between_iff]
  change (b ≤ a ∧ c ≤ b) ∨ (b ≤ c ∧ a ≤ b) ↔ (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a); tauto

/-- Equality of underlying ternary relations for `betweennessOfLinearOrder X` and `Xᵒᵈ`. -/
theorem betweennessOfLinearOrder_dual_eq (X : Type*) [LinearOrder X] :
    @between X (betweennessOfLinearOrder X) = @between Xᵒᵈ (betweennessOfLinearOrder Xᵒᵈ) := by
  funext a b c; exact propext (betweennessOfLinearOrder_dual_iff a b c).symm

/-- `betweennessOfLinearOrder X` satisfies `IsHuntingtonLinear`, and its underlying relation
coincides with that of `betweennessOfLinearOrder Xᵒᵈ`. -/
theorem betweennessOfLinearOrder_satisfies_huntington (X : Type*) [LinearOrder X] :
    @IsHuntingtonLinear X (betweennessOfLinearOrder X) ∧
      (@between X (betweennessOfLinearOrder X) =
        @between Xᵒᵈ (betweennessOfLinearOrder Xᵒᵈ)) := by
  refine ⟨⟨?_, ?_⟩, betweennessOfLinearOrder_dual_eq X⟩
  · intro a b c; simp only [betweennessOfLinearOrder_between_iff]
    rcases le_total a b with _ | _ <;> rcases le_total b c with _ | _ <;>
      rcases le_total c a with _ | _ <;> tauto
  · intro a b c d hbc habc hbcd
    simp only [betweennessOfLinearOrder_between_iff] at habc hbcd ⊢
    rcases habc with ⟨hab, hbc'⟩ | ⟨hcb, hba⟩ <;> rcases hbcd with ⟨hbc'', hcd⟩ | ⟨hdc, hcb'⟩
    · exact Or.inl ⟨hab.trans hbc', hcd⟩
    · exact absurd (le_antisymm hbc' hcb') hbc
    · exact absurd (le_antisymm hbc'' hcb) hbc
    · exact Or.inr ⟨hdc, hcb'.trans hba⟩

/-- `betweennessOfLinearOrder X` satisfies `IsHuntingtonLinear` together with cyclic antisymmetry
and point-split (Huntington–Kline Postulates C and 9). -/
theorem betweennessOfLinearOrder_huntington_axioms (X : Type*) [LinearOrder X] :
    @IsHuntingtonLinear X (betweennessOfLinearOrder X) ∧
      (∀ a b c : X, @between X (betweennessOfLinearOrder X) a b c →
        @between X (betweennessOfLinearOrder X) b c a → b = c) ∧
      (∀ a b c d : X, @between X (betweennessOfLinearOrder X) a b c →
        @between X (betweennessOfLinearOrder X) a b d ∨
          @between X (betweennessOfLinearOrder X) d b c) := by
  let _ := betweennessOfLinearOrder X
  have hH : IsHuntingtonLinear X := (betweennessOfLinearOrder_satisfies_huntington X).1
  exact ⟨hH, fun _ _ _ h₁ h₂ ↦ IsHuntingtonLinear.cyclic_antisymm h₁ h₂,
    fun _ _ _ d h ↦ hH.point_split h d⟩

section HuntingtonRepresentation

private def rayLeft {X : Type*} [BetweennessSpace X] (o e x : X) : Prop := between x o e

private def rayRight {X : Type*} [BetweennessSpace X] (o e x : X) : Prop :=
  between o x e ∨ between o e x

private lemma rayLeft_or_rayRight {X : Type*} [BetweennessSpace X]
    (hH : IsHuntingtonLinear X) (o e x : X) : rayLeft o e x ∨ rayRight o e x := by
  rcases hH.total o e x with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl (between_symm h))
  · exact Or.inl h

private lemma rayLeft_and_rayRight_iff_eq {X : Type*} [BetweennessSpace X]
    {o e : X} (hoe : o ≠ e) {x : X} : (rayLeft o e x ∧ rayRight o e x) ↔ x = o := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hxoe, hoxe | hoex⟩
    · exact between_swap_antisymm hxoe hoxe
    · exact absurd (between_swap_antisymm hoex (between_symm hxoe)) hoe
  · rintro rfl; exact ⟨between_self_left x e, Or.inl (between_self_left x e)⟩

private lemma rayRight_total {X : Type*} [BetweennessSpace X] (hH : IsHuntingtonLinear X)
    {o e : X} (hoe : o ≠ e) {x y : X} (hx : rayRight o e x) (hy : rayRight o e y) :
    between o x y ∨ between o y x := by
  rcases hH.total o x y with hoxy | hxyo | hyox
  · exact Or.inl hoxy
  · exact Or.inr (between_symm hxyo)
  · rcases hx with hoxe | hoex
    · rcases eq_or_ne x o with hxo_eq | hxo
      · rw [hxo_eq]; exact Or.inl (between_self_left o y)
      · have hyo := (rayLeft_and_rayRight_iff_eq hoe).mp
          ⟨hH.trans_outer_left hxo.symm hyox hoxe, hy⟩
        rw [hyo]; exact Or.inr (between_self_left o x)
    · have heoy := between_trans_inner_right (between_symm hyox) (between_symm hoex)
      have hyo := (rayLeft_and_rayRight_iff_eq hoe).mp ⟨between_symm heoy, hy⟩
      rw [hyo]; exact Or.inr (between_self_left o x)

private lemma rayLeft_total {X : Type*} [BetweennessSpace X] (hH : IsHuntingtonLinear X)
    {o e : X} (hoe : o ≠ e) {x y : X} (hx : rayLeft o e x) (hy : rayLeft o e y) :
    between o y x ∨ between o x y := by
  rcases hH.total o x y with hoxy | hxyo | hyox
  · exact Or.inr hoxy
  · exact Or.inl (between_symm hxyo)
  · rcases eq_or_ne x o with hxo_eq | hxo
    · rw [hxo_eq]; exact Or.inr (between_self_left o y)
    · rcases eq_or_ne y o with hyo_eq | hyo
      · rw [hyo_eq]; exact Or.inl (between_self_left o x)
      · exfalso
        rcases hH.total x y e with hxye | hyex | hexy
        · exact hyo (between_swap_antisymm hyox
            (between_trans_inner_right (between_symm hxye) (between_symm hy)))
        · exact hoe (between_swap_antisymm_right hy
            (between_symm (between_trans_inner_right (between_symm hyex) hx)))
        · exact hxo (between_swap_antisymm (between_symm hyox)
            (between_trans_inner_right hexy (between_symm hx)))

private def rayLE {X : Type*} [BetweennessSpace X] (o e x y : X) : Prop :=
  (rayLeft o e x ∧ rayRight o e y) ∨
    (rayRight o e x ∧ rayRight o e y ∧ between o x y) ∨
    (rayLeft o e x ∧ rayLeft o e y ∧ between o y x)

private lemma rayLE_refl {X : Type*} [BetweennessSpace X] (hH : IsHuntingtonLinear X)
    (o e x : X) : rayLE o e x x := by
  rcases rayLeft_or_rayRight hH o e x with hx | hx
  · exact Or.inr (Or.inr ⟨hx, hx, between_self_right o x⟩)
  · exact Or.inr (Or.inl ⟨hx, hx, between_self_right o x⟩)

private lemma rayLE_rayRight_of_rayRight {X : Type*} [BetweennessSpace X]
    {o e : X} (hoe : o ≠ e) {x y : X} (hxy : rayLE o e x y) (hx : rayRight o e x) :
    rayRight o e y := by
  rcases hxy with ⟨_, hRy⟩ | ⟨_, hRy, _⟩ | ⟨hLx, _, hoyx⟩
  · exact hRy
  · exact hRy
  · rw [(rayLeft_and_rayRight_iff_eq hoe).mp ⟨hLx, hx⟩] at hoyx hx
    exact (between_antisymm hoyx) ▸ hx

private lemma rayLE_rayLeft_of_rayLeft {X : Type*} [BetweennessSpace X]
    {o e : X} (hoe : o ≠ e) {x y : X} (hxy : rayLE o e x y) (hy : rayLeft o e y) :
    rayLeft o e x := by
  rcases hxy with ⟨hLx, _⟩ | ⟨_, hRy, hoxy⟩ | ⟨hLx, _, _⟩
  · exact hLx
  · rw [(rayLeft_and_rayRight_iff_eq hoe).mp ⟨hy, hRy⟩] at hoxy hy
    exact (between_antisymm hoxy) ▸ hy
  · exact hLx

private lemma rayLE_antisymm {X : Type*} [BetweennessSpace X]
    {o e : X} (hoe : o ≠ e) {x y : X} (hxy : rayLE o e x y) (hyx : rayLE o e y x) :
    x = y := by
  rcases hxy with ⟨hLx, hRy⟩ | ⟨hRx, hRy, hoxy⟩ | ⟨hLx, hLy, hoyx⟩
  · exact ((rayLeft_and_rayRight_iff_eq hoe).mp
        ⟨hLx, rayLE_rayRight_of_rayRight hoe hyx hRy⟩).trans
      ((rayLeft_and_rayRight_iff_eq hoe).mp ⟨rayLE_rayLeft_of_rayLeft hoe hyx hLx, hRy⟩).symm
  · rcases hyx with ⟨hLy, _⟩ | ⟨_, _, hoyx⟩ | ⟨hLy, hLx, _⟩
    · rw [(rayLeft_and_rayRight_iff_eq hoe).mp ⟨hLy, hRy⟩] at hoxy ⊢
      exact (between_antisymm hoxy).symm
    · exact between_swap_antisymm_right hoxy hoyx
    · exact ((rayLeft_and_rayRight_iff_eq hoe).mp ⟨hLx, hRx⟩).trans
        ((rayLeft_and_rayRight_iff_eq hoe).mp ⟨hLy, hRy⟩).symm
  · rcases hyx with ⟨_, hRx⟩ | ⟨hRy, hRx, _⟩ | ⟨_, _, hoxy⟩
    · rw [(rayLeft_and_rayRight_iff_eq hoe).mp ⟨hLx, hRx⟩] at hoyx ⊢
      exact between_antisymm hoyx
    · exact ((rayLeft_and_rayRight_iff_eq hoe).mp ⟨hLx, hRx⟩).trans
        ((rayLeft_and_rayRight_iff_eq hoe).mp ⟨hLy, hRy⟩).symm
    · exact (between_swap_antisymm_right hoyx hoxy).symm

private lemma rayLE_trans {X : Type*} [BetweennessSpace X]
    {o e : X} (hoe : o ≠ e) {x y z : X} (hxy : rayLE o e x y) (hyz : rayLE o e y z) :
    rayLE o e x z := by
  rcases hxy with ⟨hLx, hRy⟩ | ⟨hRx, hRy, hoxy⟩ | ⟨hLx, _, hoyx⟩
  · exact Or.inl ⟨hLx, rayLE_rayRight_of_rayRight hoe hyz hRy⟩
  · have hRz := rayLE_rayRight_of_rayRight hoe hyz hRy
    rcases hyz with ⟨hLy, _⟩ | ⟨_, _, hoyz⟩ | ⟨hLy, _, hozy⟩
    · rw [(rayLeft_and_rayRight_iff_eq hoe).mp ⟨hLy, hRy⟩] at hoxy
      rw [← between_antisymm hoxy]; exact Or.inl ⟨between_self_left o e, hRz⟩
    · exact Or.inr (Or.inl ⟨hRx, hRz, between_trans_inner hoyz hoxy⟩)
    · rw [(rayLeft_and_rayRight_iff_eq hoe).mp ⟨hLy, hRy⟩] at hoxy hozy
      have hxo := (between_antisymm hoxy).symm
      have hzo := (between_antisymm hozy).symm
      rw [hxo, hzo]; exact Or.inr (Or.inl ⟨hxo ▸ hRx, hzo ▸ hRz, between_self_right o o⟩)
  · rcases hyz with ⟨_, hRz⟩ | ⟨_, hRz, _⟩ | ⟨_, hLz, hozy⟩
    · exact Or.inl ⟨hLx, hRz⟩
    · exact Or.inl ⟨hLx, hRz⟩
    · exact Or.inr (Or.inr ⟨hLx, hLz, between_trans_inner hoyx hozy⟩)

private lemma rayLE_total {X : Type*} [BetweennessSpace X] (hH : IsHuntingtonLinear X)
    {o e : X} (hoe : o ≠ e) (x y : X) : rayLE o e x y ∨ rayLE o e y x := by
  rcases rayLeft_or_rayRight hH o e x with hx | hx <;>
    rcases rayLeft_or_rayRight hH o e y with hy | hy
  · rcases rayLeft_total hH hoe hx hy with h | h
    · exact Or.inl (Or.inr (Or.inr ⟨hx, hy, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hy, hx, h⟩))
  · exact Or.inl (Or.inl ⟨hx, hy⟩)
  · exact Or.inr (Or.inl ⟨hy, hx⟩)
  · rcases rayRight_total hH hoe hx hy with h | h
    · exact Or.inl (Or.inr (Or.inl ⟨hx, hy, h⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hy, hx, h⟩))

private lemma between_origin_of_rayLeft_rayRight {X : Type*} [BetweennessSpace X]
    (hH : IsHuntingtonLinear X) {o e : X} (hoe : o ≠ e) {a c : X}
    (ha : rayLeft o e a) (hc : rayRight o e c) : between a o c := by
  rcases hc with hoce | hoec
  · exact between_symm (between_trans_inner_right (between_symm ha) (between_symm hoce))
  · exact hH.trans_outer_left hoe ha hoec

private lemma between_of_rayLE {X : Type*} [BetweennessSpace X] (hH : IsHuntingtonLinear X)
    {o e : X} (hoe : o ≠ e) {a b c : X} (hab : rayLE o e a b) (hbc : rayLE o e b c) :
    between a b c := by
  have hmidL {u v : X} (huv : rayLE o e u v) (hLv : rayLeft o e v) : between o v u := by
    rcases huv with ⟨_, hRv⟩ | ⟨_, hRv, houv⟩ | ⟨_, _, hovu⟩
    · rw [(rayLeft_and_rayRight_iff_eq hoe).mp ⟨hLv, hRv⟩]; exact between_self_left o u
    · rw [(rayLeft_and_rayRight_iff_eq hoe).mp ⟨hLv, hRv⟩] at houv ⊢
      rw [← between_antisymm houv]; exact between_self_left o o
    · exact hovu
  have hmidR {u v : X} (huv : rayLE o e u v) (hRu : rayRight o e u) : between o u v := by
    rcases huv with ⟨hLu, _⟩ | ⟨_, _, houv⟩ | ⟨hLu, _, hovu⟩
    · rw [(rayLeft_and_rayRight_iff_eq hoe).mp ⟨hLu, hRu⟩]; exact between_self_left o v
    · exact houv
    · rw [(rayLeft_and_rayRight_iff_eq hoe).mp ⟨hLu, hRu⟩] at hovu ⊢
      rw [← between_antisymm hovu]; exact between_self_right o o
  rcases rayLeft_or_rayRight hH o e b with hLb | hRb
  · have hLa := rayLE_rayLeft_of_rayLeft hoe hab hLb
    rcases rayLeft_or_rayRight hH o e c with hLc | hRc
    · exact between_symm (between_trans_inner_right (hmidL hab hLb) (hmidL hbc hLc))
    · rcases eq_or_ne b o with hbo_eq | hbo
      · rw [hbo_eq]; exact between_origin_of_rayLeft_rayRight hH hoe hLa hRc
      · exact between_symm (hH.trans_outer hbo.symm
          (between_symm (between_origin_of_rayLeft_rayRight hH hoe hLb hRc)) (hmidL hab hLb))
  · have hRc := rayLE_rayRight_of_rayRight hoe hbc hRb
    rcases rayLeft_or_rayRight hH o e a with hLa | hRa
    · rcases eq_or_ne b o with hbo_eq | hbo
      · rw [hbo_eq]; exact between_origin_of_rayLeft_rayRight hH hoe hLa hRc
      · exact hH.trans_outer hbo.symm (between_origin_of_rayLeft_rayRight hH hoe hLa hRb)
          (hmidR hbc hRb)
    · exact between_trans_inner_right (hmidR hbc hRb) (hmidR hab hRa)

private lemma between_iff_of_linearOrder_of_forward {X : Type*} [BetweennessSpace X]
    (L : LinearOrder X) (hfwd : ∀ a b c : X, L.le a b → L.le b c → between a b c)
    (a b c : X) :
    between a b c ↔ (L.le a b ∧ L.le b c) ∨ (L.le c b ∧ L.le b a) := by
  constructor
  · intro habc
    rcases L.le_total a b with hab | hba <;> rcases L.le_total b c with hbc | hcb
    · exact Or.inl ⟨hab, hbc⟩
    · rcases L.le_total a c with hac | hca
      · have heq := between_swap_antisymm_right habc (hfwd a c b hac hcb)
        subst heq; exact Or.inl ⟨hab, L.le_refl b⟩
      · have heq := between_swap_antisymm habc (between_symm (hfwd c a b hca hab))
        subst heq; exact Or.inr ⟨hcb, L.le_refl a⟩
    · rcases L.le_total a c with hac | hca
      · have heq := between_swap_antisymm habc (hfwd b a c hba hac)
        subst heq; exact Or.inl ⟨L.le_refl a, hbc⟩
      · have heq := between_swap_antisymm_right habc (between_symm (hfwd b c a hbc hca))
        subst heq; exact Or.inr ⟨L.le_refl b, hba⟩
    · exact Or.inr ⟨hcb, hba⟩
  · rintro (⟨hab, hbc⟩ | ⟨hcb, hba⟩)
    · exact hfwd a b c hab hbc
    · exact between_symm (hfwd c b a hcb hba)

@[instance_reducible]
private noncomputable def linearOrderOfRay {X : Type*} [BetweennessSpace X]
    (hH : IsHuntingtonLinear X) {o e : X} (hoe : o ≠ e) : LinearOrder X where
  le := rayLE o e
  le_refl x := rayLE_refl hH o e x
  le_trans _ _ _ := rayLE_trans hoe
  le_antisymm _ _ := rayLE_antisymm hoe
  le_total := rayLE_total hH hoe
  toDecidableLE _ _ := Classical.propDecidable _
  toDecidableLT _ _ := Classical.propDecidable _
  toDecidableEq _ _ := Classical.propDecidable _

end HuntingtonRepresentation

/-- **Huntington–Kline representation (existence)**: every `BetweennessSpace X` satisfying
`IsHuntingtonLinear X` admits a `LinearOrder X` whose induced betweenness coincides identically
with `between`. -/
theorem exists_linearOrder_of_isHuntingtonLinear (X : Type*) [BetweennessSpace X]
    (hH : IsHuntingtonLinear X) :
    ∃ L : LinearOrder X, ∀ a b c : X,
      between a b c ↔ (L.le a b ∧ L.le b c) ∨ (L.le c b ∧ L.le b a) := by
  classical
  by_cases hnt : Nontrivial X
  · obtain ⟨o, e, hoe⟩ := exists_pair_ne X
    let L : LinearOrder X := linearOrderOfRay hH hoe
    exact ⟨L, between_iff_of_linearOrder_of_forward L fun a b c hab hbc ↦
      between_of_rayLE hH hoe hab hbc⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    let L : LinearOrder X :=
      { le := fun _ _ ↦ True, le_refl := fun _ ↦ trivial, le_trans := fun _ _ _ _ _ ↦ trivial,
        le_antisymm := fun _ _ _ _ ↦ Subsingleton.elim _ _, le_total := fun _ _ ↦ Or.inl trivial,
        toDecidableLE := fun _ _ ↦ Classical.propDecidable _,
        toDecidableLT := fun _ _ ↦ Classical.propDecidable _,
        toDecidableEq := fun _ _ ↦ Classical.propDecidable _ }
    refine ⟨L, fun a b c ↦ ?_⟩; rw [Subsingleton.elim a b]
    exact ⟨fun _ ↦ Or.inl ⟨trivial, trivial⟩, fun _ ↦ between_self_left b c⟩

private lemma linearOrder_agree_of_lt_pair {X : Type*} [BetweennessSpace X]
    (L₁ L₂ : LinearOrder X)
    (h₁ : ∀ a b c : X, between a b c ↔ (L₁.le a b ∧ L₁.le b c) ∨ (L₁.le c b ∧ L₁.le b a))
    (h₂ : ∀ a b c : X, between a b c ↔ (L₂.le a b ∧ L₂.le b c) ∨ (L₂.le c b ∧ L₂.le b a))
    {o e : X} (h1oe : L₁.lt o e) (h2oe : L₂.lt o e) :
    ∀ a b : X, L₁.le a b ↔ L₂.le a b := by
  have hL_left (L : LinearOrder X)
      (hL : ∀ a b c : X, between a b c ↔ (L.le a b ∧ L.le b c) ∨ (L.le c b ∧ L.le b a))
      (hoe : L.lt o e) (x : X) : L.le x o ↔ between x o e := by
    have h := (L.lt_iff_le_not_ge o e).mp hoe; rw [hL x o e]
    exact ⟨fun hx ↦ Or.inl ⟨hx, h.1⟩, fun hx ↦ hx.elim (fun p ↦ p.1) fun p ↦ absurd p.1 h.2⟩
  have hleft (x : X) : L₁.le x o ↔ L₂.le x o :=
    (hL_left L₁ h₁ h1oe x).trans (hL_left L₂ h₂ h2oe x).symm
  have hL_right (L : LinearOrder X) (x : X) : L.le o x ↔ x = o ∨ ¬ L.le x o := by
    rcases L.le_total o x with hox | hxo
    · exact ⟨fun _ ↦ or_iff_not_imp_left.mpr fun hne hxo' ↦ hne (L.le_antisymm x o hxo' hox),
        fun _ ↦ hox⟩
    · exact ⟨fun h ↦ Or.inl (L.le_antisymm o x h hxo).symm,
        fun h ↦ h.elim (fun heq ↦ heq ▸ L.le_refl o) fun hn ↦ absurd hxo hn⟩
  have hright (x : X) : L₁.le o x ↔ L₂.le o x := by rw [hL_right L₁, hL_right L₂, hleft x]
  have hR_side (L : LinearOrder X)
      (hL : ∀ a b c : X, between a b c ↔ (L.le a b ∧ L.le b c) ∨ (L.le c b ∧ L.le b a))
      {a b : X} (ha : L.le o a) (hb : L.le o b) : L.le a b ↔ between o a b := by
    rw [hL o a b]
    exact ⟨fun hab ↦ Or.inl ⟨ha, hab⟩,
      fun h ↦ h.elim (fun p ↦ p.2) fun p ↦ (L.le_antisymm a o p.2 ha).symm ▸ hb⟩
  have hL_side (L : LinearOrder X)
      (hL : ∀ a b c : X, between a b c ↔ (L.le a b ∧ L.le b c) ∨ (L.le c b ∧ L.le b a))
      {a b : X} (ha : L.le a o) (hb : L.le b o) : L.le a b ↔ between o b a := by
    rw [hL o b a]
    exact ⟨fun hab ↦ Or.inr ⟨hab, hb⟩, fun h ↦ by
      rcases h with ⟨hob, hba⟩ | ⟨hab, _⟩
      · rw [L.le_antisymm a o ha (L.le_trans o b a hob hba), L.le_antisymm b o hb hob]
      · exact hab⟩
  intro a b
  rcases L₁.le_total o a with hoa | hao <;> rcases L₁.le_total o b with hob | hbo
  · exact (hR_side L₁ h₁ hoa hob).trans
      (hR_side L₂ h₂ ((hright a).mp hoa) ((hright b).mp hob)).symm
  · refine ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩
    · have h1 : a = b := L₁.le_antisymm a b hab (L₁.le_trans b o a hbo hoa)
      exact h1 ▸ L₂.le_refl b
    · have h2 : a = b :=
        L₂.le_antisymm a b hab (L₂.le_trans b o a ((hleft b).mp hbo) ((hright a).mp hoa))
      exact h2 ▸ L₁.le_refl b
  · exact iff_of_true (L₁.le_trans a o b hao hob)
      (L₂.le_trans a o b ((hleft a).mp hao) ((hright b).mp hob))
  · exact (hL_side L₁ h₁ hao hbo).trans
      (hL_side L₂ h₂ ((hleft a).mp hao) ((hleft b).mp hbo)).symm

/-- **Huntington–Kline uniqueness up to reversal**: any two `LinearOrder`s on `X` inducing the
same ternary betweenness relation coincide identically or up to exact order reversal. -/
theorem linearOrder_unique_up_to_dual_of_between {X : Type*} [BetweennessSpace X]
    (L₁ L₂ : LinearOrder X)
    (h₁ : ∀ a b c : X, between a b c ↔ (L₁.le a b ∧ L₁.le b c) ∨ (L₁.le c b ∧ L₁.le b a))
    (h₂ : ∀ a b c : X, between a b c ↔ (L₂.le a b ∧ L₂.le b c) ∨ (L₂.le c b ∧ L₂.le b a)) :
    (∀ a b : X, L₁.le a b ↔ L₂.le a b) ∨ (∀ a b : X, L₁.le a b ↔ L₂.le b a) := by
  by_cases hnt : Nontrivial X
  · obtain ⟨o, e, hoe⟩ := exists_pair_ne X
    have dual_btw (L : LinearOrder X)
        (hL : ∀ a b c : X, between a b c ↔ (L.le a b ∧ L.le b c) ∨ (L.le c b ∧ L.le b a)) :
        let Ld : LinearOrder X := @OrderDual.instLinearOrder X L
        ∀ a b c : X, between a b c ↔ (Ld.le a b ∧ Ld.le b c) ∨ (Ld.le c b ∧ Ld.le b a) := by
      intro Ld a b c; rw [hL a b c]
      change _ ↔ (L.le b a ∧ L.le c b) ∨ (L.le b c ∧ L.le a b); tauto
    rcases @lt_or_gt_of_ne X L₁ o e hoe with h1oe | h1eo <;>
      rcases @lt_or_gt_of_ne X L₂ o e hoe with h2oe | h2eo
    · exact Or.inl (linearOrder_agree_of_lt_pair L₁ L₂ h₁ h₂ h1oe h2oe)
    · exact Or.inr (linearOrder_agree_of_lt_pair L₁ (@OrderDual.instLinearOrder X L₂)
        h₁ (dual_btw L₂ h₂) h1oe h2eo)
    · exact Or.inr (linearOrder_agree_of_lt_pair L₁ (@OrderDual.instLinearOrder X L₂)
        h₁ (dual_btw L₂ h₂) h1eo h2oe)
    · exact Or.inl (linearOrder_agree_of_lt_pair L₁ L₂ h₁ h₂ h1eo h2eo)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine Or.inl fun a b ↦ ?_; rw [Subsingleton.elim a b]
    exact iff_of_true (L₁.le_refl b) (L₂.le_refl b)

/-- **Huntington–Kline representation theorem**: for any `BetweennessSpace X` satisfying
`IsHuntingtonLinear X`, there exists a `LinearOrder X` whose induced betweenness equals `between`,
and any two such `LinearOrder`s agree either identically or up to exact reversal. -/
theorem huntingtonLinearBetweenness_induces_totalOrder
    (X : Type*) [BetweennessSpace X] (hH : IsHuntingtonLinear X) :
    (∃ L : LinearOrder X, ∀ a b c : X,
      between a b c ↔ (L.le a b ∧ L.le b c) ∨ (L.le c b ∧ L.le b a)) ∧
    (∀ L₁ L₂ : LinearOrder X,
      (∀ a b c : X, between a b c ↔ (L₁.le a b ∧ L₁.le b c) ∨ (L₁.le c b ∧ L₁.le b a)) →
      (∀ a b c : X, between a b c ↔ (L₂.le a b ∧ L₂.le b c) ∨ (L₂.le c b ∧ L₂.le b a)) →
      (∀ a b : X, L₁.le a b ↔ L₂.le a b) ∨ (∀ a b : X, L₁.le a b ↔ L₂.le b a)) :=
  ⟨exists_linearOrder_of_isHuntingtonLinear X hH,
    fun L₁ L₂ h₁ h₂ ↦ linearOrder_unique_up_to_dual_of_between L₁ L₂ h₁ h₂⟩

end HuntingtonLinear

/-! ### 3. Sholander's Bridge: Distributive Lattice ↔ Median Algebra ↔ Metric & Tree Betweenness -/

section SholanderBridge

section MedianAndDistribLattice

/-- The canonical `BetweennessSpace` induced by a `MedianAlgebra M` (`median a c b = b`). -/
@[expose, instance_reducible]
def betweennessOfMedianAlgebra (M : Type*) [MedianAlgebra M] : BetweennessSpace M where
  rel := ⟨fun a b c ↦ MedianAlgebra.median a c b = b,
    fun a b ↦ MedianAlgebra.median_self_mid a b,
    fun h ↦ by dsimp only at h ⊢; rw [MedianAlgebra.median_comm_left]; exact h,
    fun h ↦ by dsimp only at h; rw [MedianAlgebra.median_self_left] at h; exact h,
    fun {a b c d} h₁ h₂ ↦ MedianAlgebra.interval_subset_of_mem h₁ h₂,
    fun {a b c d} h₁ h₂ ↦ by
      calc MedianAlgebra.median d c b
          = MedianAlgebra.median c b d := MedianAlgebra.median_rotate d c b
        _ = MedianAlgebra.median c b (MedianAlgebra.median a b d) := by rw [h₂]
        _ = MedianAlgebra.median (MedianAlgebra.median c b a) (MedianAlgebra.median c b b) d :=
            MedianAlgebra.median_distrib_right c b a b d
        _ = MedianAlgebra.median b b d := by
            rw [MedianAlgebra.median_comm_right c b a, MedianAlgebra.median_comm_left c a b, h₁,
              MedianAlgebra.median_self_right]
        _ = b := MedianAlgebra.median_self_left b d⟩

/-- Definitional formula for `@between M (betweennessOfMedianAlgebra M)`. -/
lemma betweennessOfMedianAlgebra_between_def (M : Type*) [MedianAlgebra M] :
    @between M (betweennessOfMedianAlgebra M) =
      fun a b c ↦ MedianAlgebra.median a c b = b := rfl

/-- Characterization of betweenness in `betweennessOfMedianAlgebra M`. -/
lemma betweennessOfMedianAlgebra_between_iff {M : Type*} [MedianAlgebra M] (a b c : M) :
    @between M (betweennessOfMedianAlgebra M) a b c ↔ MedianAlgebra.median a c b = b := Iff.rfl

/-- Segments in `betweennessOfMedianAlgebra M` coincide with `MedianAlgebra.interval`. -/
theorem betweennessOfMedianAlgebra_segment_eq_interval {M : Type*} [MedianAlgebra M] (a c : M) :
    @betweenSegment M (betweennessOfMedianAlgebra M) a c = MedianAlgebra.interval a c := rfl

/-- Betweenness-convexity in `betweennessOfMedianAlgebra M` agrees with `MedianAlgebra.IsConvex`. -/
theorem isBetweenConvex_betweennessOfMedianAlgebra_iff {M : Type*} [MedianAlgebra M]
    (C : Set M) :
    @IsBetweenConvex M (betweennessOfMedianAlgebra M) C ↔ MedianAlgebra.IsConvex C := by
  let _ := betweennessOfMedianAlgebra M
  rw [isBetweenConvex_def, MedianAlgebra.isConvex_def]
  simp only [betweennessOfMedianAlgebra_segment_eq_interval]

/-- The canonical `BetweennessSpace` induced by a `DistribLattice L`:
`between a b c ↔ a ⊓ c ≤ b ∧ b ≤ a ⊔ c`. Registered as a `def`. -/
@[expose, instance_reducible]
def betweennessOfDistribLattice (L : Type*) [DistribLattice L] : BetweennessSpace L where
  rel := ⟨fun a b c ↦ a ⊓ c ≤ b ∧ b ≤ a ⊔ c,
    fun _ _ ↦ ⟨inf_le_left, le_sup_left⟩,
    fun {a b c} ⟨h₁, h₂⟩ ↦ ⟨inf_comm a c ▸ h₁, sup_comm a c ▸ h₂⟩,
    fun {a b} ⟨h₁, h₂⟩ ↦ by rw [inf_idem] at h₁; rw [sup_idem] at h₂; exact le_antisymm h₁ h₂,
    fun {a b c d} ⟨hac_b, hb_ac⟩ ⟨hab_d, hd_ab⟩ ↦
      ⟨(le_inf inf_le_left hac_b).trans hab_d, hd_ab.trans (sup_le le_sup_left hb_ac)⟩,
    fun {a b c d} ⟨hac_b, hb_ac⟩ ⟨hab_d, hd_ab⟩ ↦ by
      refine ⟨?_, ?_⟩
      · calc d ⊓ c ≤ (a ⊔ b) ⊓ c := inf_le_inf_right c hd_ab
          _ = (a ⊓ c) ⊔ (b ⊓ c) := inf_sup_right a b c
          _ ≤ b ⊔ b := sup_le_sup hac_b inf_le_left
          _ = b := sup_idem b
      · calc b = b ⊓ (b ⊔ c) := (inf_le_left.antisymm (le_inf le_rfl le_sup_left)).symm
          _ ≤ (a ⊔ c) ⊓ (b ⊔ c) := inf_le_inf_right (b ⊔ c) hb_ac
          _ = (a ⊓ b) ⊔ c := (sup_inf_right a b c).symm
          _ ≤ d ⊔ c := sup_le_sup_right hab_d c⟩

/-- Definitional formula for `@between L (betweennessOfDistribLattice L)`. -/
lemma betweennessOfDistribLattice_between_def (L : Type*) [DistribLattice L] :
    @between L (betweennessOfDistribLattice L) = fun a b c ↦ a ⊓ c ≤ b ∧ b ≤ a ⊔ c := rfl

/-- Characterization of betweenness in `betweennessOfDistribLattice L`. -/
lemma betweennessOfDistribLattice_between_iff {L : Type*} [DistribLattice L] (a b c : L) :
    @between L (betweennessOfDistribLattice L) a b c ↔ a ⊓ c ≤ b ∧ b ≤ a ⊔ c := Iff.rfl

/-- Segments in `betweennessOfDistribLattice L` equal `Set.Icc (a ⊓ c) (a ⊔ c)`. -/
theorem betweennessOfDistribLattice_segment_eq_Icc {L : Type*} [DistribLattice L] (a c : L) :
    @betweenSegment L (betweennessOfDistribLattice L) a c = Set.Icc (a ⊓ c) (a ⊔ c) := rfl

/-- On any `DistribLattice L`, `betweennessOfDistribLattice L` coincides identically with
`betweennessOfMedianAlgebra` applied to `DistribLattice.toMedianAlgebra`. -/
theorem betweennessOfDistribLattice_eq_betweennessOfMedianAlgebra (L : Type*) [DistribLattice L] :
    betweennessOfDistribLattice L =
      @betweennessOfMedianAlgebra L DistribLattice.toMedianAlgebra := by
  ext a b c
  change a ⊓ c ≤ b ∧ b ≤ a ⊔ c ↔ @MedianAlgebra.median L DistribLattice.toMedianAlgebra a c b = b
  rw [← Set.mem_Icc, ← DistribLattice.interval_eq_Icc a c,
    @MedianAlgebra.mem_interval_iff L DistribLattice.toMedianAlgebra]

/-- Explicit equivalence `a ⊓ c ≤ b ∧ b ≤ a ⊔ c ↔ median a c b = b` in any `DistribLattice L`. -/
theorem betweennessOfDistribLattice_iff_median {L : Type*} [DistribLattice L] (a b c : L) :
    (a ⊓ c ≤ b ∧ b ≤ a ⊔ c) ↔
      @MedianAlgebra.median L DistribLattice.toMedianAlgebra a c b = b :=
  iff_of_eq (congrFun (congrFun (congrFun (congrArg (@between L)
    (betweennessOfDistribLattice_eq_betweennessOfMedianAlgebra L)) a) b) c)

private lemma exists_linear_medianAlgebra_of_isHuntingtonLinear
    {X : Type*} [BetweennessSpace X] (hH : IsHuntingtonLinear X) :
    ∃ M : MedianAlgebra X, ‹BetweennessSpace X› = @betweennessOfMedianAlgebra X M := by
  obtain ⟨L, hL⟩ := exists_linearOrder_of_isHuntingtonLinear X hH
  let _ : LinearOrder X := L
  let D : DistribLattice X := inferInstance
  refine ⟨@DistribLattice.toMedianAlgebra X D, ?_⟩
  rw [← @betweennessOfDistribLattice_eq_betweennessOfMedianAlgebra X D]
  ext a b c
  rw [hL a b c, @betweennessOfDistribLattice_between_iff X D a b c]
  rcases L.le_total a c with hac | hca
  · simp only [inf_eq_left.mpr hac, sup_eq_right.mpr hac]
    refine ⟨?_, Or.inl⟩
    rintro (h | ⟨h1, h2⟩)
    · exact h
    · have h1' : a = c := L.le_antisymm a c hac (L.le_trans c b a h1 h2)
      have h2' : a = b := L.le_antisymm a b (L.le_trans a c b hac h1) h2
      subst h1' h2'; exact ⟨L.le_refl a, L.le_refl a⟩
  · simp only [inf_eq_right.mpr hca, sup_eq_left.mpr hca]
    refine ⟨?_, Or.inr⟩
    rintro (⟨h1, h2⟩ | h)
    · have h1' : c = a := L.le_antisymm c a hca (L.le_trans a b c h1 h2)
      subst h1'
      have h2' : b = c := L.le_antisymm b c h2 h1
      subst h2'; exact ⟨L.le_refl b, L.le_refl b⟩
    · exact h

/-- Helly number `2` for linear betweenness (Finset version): any nonempty finite family of
pairwise-intersecting `IsBetweenConvex` subsets in an `IsHuntingtonLinear` space meets. -/
theorem isBetweenConvex_sInter_finset_nonempty_of_pairwise_nonempty_inter
    {X : Type*} [BetweennessSpace X] (hH : IsHuntingtonLinear X)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {C : ι → Set X}
    (hconv : ∀ i ∈ s, IsBetweenConvex (C i))
    (hpw : ∀ i ∈ s, ∀ j ∈ s, (C i ∩ C j).Nonempty) :
    (⋂ i ∈ s, C i).Nonempty := by
  obtain ⟨M, hB⟩ := exists_linear_medianAlgebra_of_isHuntingtonLinear hH
  let _ : MedianAlgebra X := M
  have hconvM : ∀ i ∈ s, MedianAlgebra.IsConvex (C i) := fun i hi ↦
    (isBetweenConvex_betweennessOfMedianAlgebra_iff (C i)).mp (hB ▸ hconv i hi)
  exact MedianAlgebra.sInter_finset_nonempty_of_pairwise_nonempty_inter hs hconvM hpw

/-- Helly number `2` for linear betweenness with strict pairwise condition `i ≠ j`
(`2 ≤ s.card`). -/
theorem isBetweenConvex_sInter_finset_nonempty_of_two_le_card
    {X : Type*} [BetweennessSpace X] (hH : IsHuntingtonLinear X)
    {ι : Type*} {s : Finset ι} (hcard : 2 ≤ s.card) {C : ι → Set X}
    (hconv : ∀ i ∈ s, IsBetweenConvex (C i))
    (hpw : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (C i ∩ C j).Nonempty) :
    (⋂ i ∈ s, C i).Nonempty := by
  refine isBetweenConvex_sInter_finset_nonempty_of_pairwise_nonempty_inter hH
    (Finset.card_pos.mp (by omega)) hconv fun i hi j hj ↦ ?_
  by_cases hij : i = j
  · subst hij; classical
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi]; omega :
      0 < (s.erase i).card)
    obtain ⟨x, hx, _⟩ := hpw i hi k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm
    exact ⟨x, hx, hx⟩
  · exact hpw i hi j hj hij

/-- Helly number `2` for linear betweenness (finite indexed family version). -/
theorem isBetweenConvex_iInter_nonempty_of_pairwise_nonempty_inter
    {X : Type*} [BetweennessSpace X] (hH : IsHuntingtonLinear X)
    {ι : Type*} [Finite ι] [Nonempty ι] {C : ι → Set X}
    (hconv : ∀ i, IsBetweenConvex (C i)) (hpw : ∀ i j, (C i ∩ C j).Nonempty) :
    (⋂ i, C i).Nonempty := by
  let _ := Fintype.ofFinite ι
  obtain ⟨x, hx⟩ := isBetweenConvex_sInter_finset_nonempty_of_pairwise_nonempty_inter hH
    Finset.univ_nonempty (fun i _ ↦ hconv i) (fun i _ j _ ↦ hpw i j)
  exact ⟨x, Set.mem_iInter.mpr fun i ↦ Set.mem_iInter₂.mp hx i (Finset.mem_univ i)⟩

/-- In an `IsHuntingtonLinear` space, every segment `betweenSegment a c` is betweenness-convex. -/
theorem isBetweenConvex_segment_of_isHuntingtonLinear
    {X : Type*} [BetweennessSpace X] (hH : IsHuntingtonLinear X) (a c : X) :
    IsBetweenConvex (betweenSegment a c) := by
  obtain ⟨M, hB⟩ := exists_linear_medianAlgebra_of_isHuntingtonLinear hH
  rw [hB, betweennessOfMedianAlgebra_segment_eq_interval,
    isBetweenConvex_betweennessOfMedianAlgebra_iff]
  exact MedianAlgebra.isConvex_interval a c

end MedianAndDistribLattice

section SholanderPointedReconstruction

/-- Sholander's pointed partial order `x ≤_o y ↔ between o x y` on a `MedianAlgebra M` with
basepoint `o`. Registered as `@[expose, instance_reducible] def`. -/
@[expose, instance_reducible]
def pointedPartialOrder (M : Type*) [MedianAlgebra M] (o : M) : PartialOrder M where
  le x y := @between M (betweennessOfMedianAlgebra M) o x y
  le_refl x := @between_self_right M (betweennessOfMedianAlgebra M) o x
  le_trans _ _ _ hxy hyz :=
    @between_trans_inner M (betweennessOfMedianAlgebra M) _ _ _ _ hyz hxy
  le_antisymm _ _ hxy hyx :=
    @between_swap_antisymm_right M (betweennessOfMedianAlgebra M) _ _ _ hxy hyx

/-- Characterization of `≤` in `pointedPartialOrder M o`. -/
lemma pointedPartialOrder_le_iff {M : Type*} [MedianAlgebra M] (o x y : M) :
    (pointedPartialOrder M o).le x y ↔ @between M (betweennessOfMedianAlgebra M) o x y := Iff.rfl

/-- Sholander's pointed meet-semilattice on `(M, ≤_o)` with meet `x ⊓ y = median o x y`. -/
@[expose, instance_reducible]
def pointedSemilatticeInf (M : Type*) [MedianAlgebra M] (o : M) : SemilatticeInf M where
  toPartialOrder := pointedPartialOrder M o
  inf x y := MedianAlgebra.median o x y
  inf_le_left x y := MedianAlgebra.median_absorb_right o x y
  inf_le_right x y := by
    change MedianAlgebra.median o y (MedianAlgebra.median o x y) = MedianAlgebra.median o x y
    calc MedianAlgebra.median o y (MedianAlgebra.median o x y)
        = MedianAlgebra.median o y (MedianAlgebra.median o y x) := by
          rw [MedianAlgebra.median_comm_right o x y]
      _ = MedianAlgebra.median o y x := MedianAlgebra.median_absorb_right o y x
      _ = MedianAlgebra.median o x y := MedianAlgebra.median_comm_right o y x
  le_inf x y z hzx hzy := by
    change MedianAlgebra.median o (MedianAlgebra.median o y z) x = x
    change MedianAlgebra.median o y x = x at hzx
    change MedianAlgebra.median o z x = x at hzy
    calc MedianAlgebra.median o (MedianAlgebra.median o y z) x
        = MedianAlgebra.median o x (MedianAlgebra.median o y z) :=
          MedianAlgebra.median_comm_right _ _ _
      _ = MedianAlgebra.median (MedianAlgebra.median o x o) (MedianAlgebra.median o x y) z :=
          MedianAlgebra.median_distrib_right o x o y z
      _ = MedianAlgebra.median o x z := by
          rw [MedianAlgebra.median_self_mid, MedianAlgebra.median_comm_right o x y, hzx]
      _ = x := by rw [MedianAlgebra.median_comm_right o x z, hzy]

/-- Characterization of `⊓` in `pointedSemilatticeInf M o`. -/
lemma pointedSemilatticeInf_inf_eq {M : Type*} [MedianAlgebra M] (o x y : M) :
    (pointedSemilatticeInf M o).inf x y = MedianAlgebra.median o x y := rfl

/-- The basepoint `o` is the bottom element of `pointedPartialOrder M o`. -/
@[expose, instance_reducible]
def pointedOrderBot (M : Type*) [MedianAlgebra M] (o : M) :
    @OrderBot M (pointedPartialOrder M o).toLE :=
  let _ := (pointedPartialOrder M o).toLE
  { bot := o
    bot_le := fun x ↦ @between_self_left M (betweennessOfMedianAlgebra M) o x }

/-- Characterization of `⊥` in `pointedOrderBot M o`. -/
lemma pointedOrderBot_bot_eq {M : Type*} [MedianAlgebra M] (o : M) :
    let _ := (pointedPartialOrder M o).toLE
    @Bot.bot M (pointedOrderBot M o).toBot = o := rfl

/-- Sholander's bounded distributive lattice reconstruction: when every `x : M` lies in
`interval o t`, `(M, ≤_o)` is a `DistribLattice` with `x ⊓ y = median o x y` and
`x ⊔ y = median t x y`. -/
@[expose, instance_reducible]
def pointedDistribLattice (M : Type*) [MedianAlgebra M] (o t : M)
    (ht : ∀ x : M, @between M (betweennessOfMedianAlgebra M) o x t) : DistribLattice M :=
  let D := MedianAlgebra.intervalDistribLattice o t
  let ι : M → MedianAlgebra.interval o t := fun x ↦ ⟨x, ht x⟩
  let hle {x y : M} : D.le (ι x) (ι y) ↔ (pointedSemilatticeInf M o).le x y := by
    change MedianAlgebra.median x y o = x ↔ MedianAlgebra.median o y x = x
    rw [MedianAlgebra.median_comm_outer]
  let hinf_eq (x y : M) : D.inf (ι x) (ι y) = ι (MedianAlgebra.median o x y) := Subtype.ext
    ((MedianAlgebra.intervalDistribLattice_inf_coe o t (ι x) (ι y)).trans
      (MedianAlgebra.median_rotate o x y).symm)
  let hsup_eq (x y : M) : D.sup (ι x) (ι y) = ι (MedianAlgebra.median t x y) := Subtype.ext
    ((MedianAlgebra.intervalDistribLattice_sup_coe o t (ι x) (ι y)).trans
      (MedianAlgebra.median_rotate t x y).symm)
  { pointedSemilatticeInf M o with
    sup := fun x y ↦ MedianAlgebra.median t x y
    le_sup_left := fun x y ↦ hle.mp (hsup_eq x y ▸ D.le_sup_left (ι x) (ι y))
    le_sup_right := fun x y ↦ hle.mp (hsup_eq x y ▸ D.le_sup_right (ι x) (ι y))
    sup_le := fun x y z hxz hyz ↦ hle.mp (hsup_eq x y ▸ D.sup_le (ι x) (ι y) (ι z)
      (hle.mpr hxz) (hle.mpr hyz))
    le_sup_inf := fun x y z ↦ hle.mp (by
      have h := D.le_sup_inf (ι x) (ι y) (ι z)
      change D.le (D.inf (D.sup (ι x) (ι y)) (D.sup (ι x) (ι z)))
        (D.sup (ι x) (D.inf (ι y) (ι z))) at h
      rw [hinf_eq y z, hsup_eq x (MedianAlgebra.median o y z), hsup_eq x y, hsup_eq x z,
        hinf_eq (MedianAlgebra.median t x y) (MedianAlgebra.median t x z)] at h
      exact h) }

/-- Characterization of `≤` in `pointedDistribLattice M o t ht`. -/
lemma pointedDistribLattice_le_iff {M : Type*} [MedianAlgebra M] (o t : M)
    (ht : ∀ x : M, @between M (betweennessOfMedianAlgebra M) o x t) (x y : M) :
    @LE.le M (pointedDistribLattice M o t ht).toLE x y ↔
      @between M (betweennessOfMedianAlgebra M) o x y := Iff.rfl

/-- Characterization of `⊓` in `pointedDistribLattice M o t ht`. -/
lemma pointedDistribLattice_inf_eq {M : Type*} [MedianAlgebra M] (o t : M)
    (ht : ∀ x : M, @between M (betweennessOfMedianAlgebra M) o x t) (x y : M) :
    @Min.min M (pointedDistribLattice M o t ht).toMin x y = MedianAlgebra.median o x y := rfl

/-- Characterization of `⊔` in `pointedDistribLattice M o t ht`. -/
lemma pointedDistribLattice_sup_eq {M : Type*} [MedianAlgebra M] (o t : M)
    (ht : ∀ x : M, @between M (betweennessOfMedianAlgebra M) o x t) (x y : M) :
    @Max.max M (pointedDistribLattice M o t ht).toMax x y = MedianAlgebra.median t x y := rfl

/-- The `DistribLattice.toMedianAlgebra` induced by `pointedDistribLattice M o t ht` coincides
with the original `MedianAlgebra M` structure. -/
theorem pointedDistribLattice_toMedianAlgebra_eq {M : Type*} [MedianAlgebra M] (o t : M)
    (ht : ∀ x : M, @between M (betweennessOfMedianAlgebra M) o x t) :
    @DistribLattice.toMedianAlgebra M (pointedDistribLattice M o t ht) = ‹MedianAlgebra M› := by
  let _ := pointedDistribLattice M o t ht
  let D := MedianAlgebra.intervalDistribLattice o t
  let ι : M → MedianAlgebra.interval o t := fun x ↦ ⟨x, ht x⟩
  have hinf (x y : M) : D.inf (ι x) (ι y) = ι (x ⊓ y) := Subtype.ext
    ((MedianAlgebra.intervalDistribLattice_inf_coe o t (ι x) (ι y)).trans
      (MedianAlgebra.median_rotate o x y).symm)
  have hsup (x y : M) : D.sup (ι x) (ι y) = ι (x ⊔ y) := Subtype.ext
    ((MedianAlgebra.intervalDistribLattice_sup_coe o t (ι x) (ι y)).trans
      (MedianAlgebra.median_rotate t x y).symm)
  ext x y z
  have hmed := congrArg
    (fun I : MedianAlgebra (MedianAlgebra.interval o t) ↦
      @MedianAlgebra.median _ I (ι x) (ι y) (ι z))
    (MedianAlgebra.intervalDistribLattice_toMedianAlgebra_eq o t)
  rw [@DistribLattice.toMedianAlgebra_median (MedianAlgebra.interval o t) D] at hmed
  change D.sup (D.sup (D.inf (ι x) (ι y)) (D.inf (ι y) (ι z))) (D.inf (ι z) (ι x)) =
    ⟨MedianAlgebra.median x y z, _⟩ at hmed
  rw [hinf x y, hinf y z, hinf z x, hsup, hsup] at hmed
  exact congrArg Subtype.val hmed

/-- The lattice betweenness of `pointedDistribLattice M o t ht` coincides with
`betweennessOfMedianAlgebra M`. -/
theorem betweennessOfDistribLattice_pointedDistribLattice {M : Type*} [MedianAlgebra M]
    (o t : M) (ht : ∀ x : M, @between M (betweennessOfMedianAlgebra M) o x t) :
    @betweennessOfDistribLattice M (pointedDistribLattice M o t ht) =
      betweennessOfMedianAlgebra M := by
  rw [@betweennessOfDistribLattice_eq_betweennessOfMedianAlgebra M (pointedDistribLattice M o t ht),
    pointedDistribLattice_toMedianAlgebra_eq o t ht]

/-- **Sholander's bridge** (`DistribLattice` ↔ `MedianAlgebra` betweenness):
1. On any `DistribLattice L`, `betweennessOfDistribLattice L` coincides identically with
   `betweennessOfMedianAlgebra` applied to `DistribLattice.toMedianAlgebra`.
2. On any `MedianAlgebra M` with basepoint `o : M`, `x ≤_o y ↔ between o x y` defines a
   `PartialOrder` with meet `median o x y` and bottom `o`, and whenever `∀ x, between o x t`,
   `(M, ≤_o)` is a `DistribLattice` with `x ⊓ y = median o x y`, `x ⊔ y = median t x y`, whose
   lattice betweenness recovers `betweennessOfMedianAlgebra M`. -/
theorem medianAlgebra_to_latticeBetweenness.{u} :
    (∀ (L : Type u) [DistribLattice L],
      betweennessOfDistribLattice L =
        @betweennessOfMedianAlgebra L DistribLattice.toMedianAlgebra) ∧
    (∀ (M : Type u) [MedianAlgebra M] (o : M),
      (∃ (S : SemilatticeInf M) (B : @OrderBot M S.toLE),
        (∀ x y : M, S.le x y ↔ @between M (betweennessOfMedianAlgebra M) o x y) ∧
        (∀ x y : M, S.inf x y = MedianAlgebra.median o x y) ∧
        @Bot.bot M B.toBot = o) ∧
      (∀ t : M, (∀ x : M, @between M (betweennessOfMedianAlgebra M) o x t) →
        ∃ D : DistribLattice M,
          (∀ x y : M, D.le x y ↔ @between M (betweennessOfMedianAlgebra M) o x y) ∧
          (∀ x y : M, D.inf x y = MedianAlgebra.median o x y) ∧
          (∀ x y : M, D.sup x y = MedianAlgebra.median t x y) ∧
          @betweennessOfDistribLattice M D = betweennessOfMedianAlgebra M)) := by
  refine ⟨fun L _ ↦ betweennessOfDistribLattice_eq_betweennessOfMedianAlgebra L,
    fun M _ o ↦ ⟨?_, fun t ht ↦ ?_⟩⟩
  · exact ⟨pointedSemilatticeInf M o, pointedOrderBot M o,
      fun _ _ ↦ Iff.rfl, fun _ _ ↦ rfl, rfl⟩
  · exact ⟨pointedDistribLattice M o t ht, fun _ _ ↦ Iff.rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
      betweennessOfDistribLattice_pointedDistribLattice o t ht⟩

end SholanderPointedReconstruction

section MetricAndTreeBridge

/-- The canonical `BetweennessSpace` induced by a `MetricSpace X`:
`between a b c ↔ dist a c = dist a b + dist b c`. Registered as a `def`. -/
@[expose, instance_reducible]
def betweennessOfMetricSpace (X : Type*) [MetricSpace X] : BetweennessSpace X where
  rel := ⟨fun a b c ↦ dist a c = dist a b + dist b c,
    fun a b ↦ by simp,
    fun {a b c} h ↦ by
      dsimp only at h ⊢; rw [dist_comm c a, dist_comm c b, dist_comm b a, add_comm]; exact h,
    fun {a b} h ↦ by
      dsimp only at h
      rw [dist_self, dist_comm b a] at h
      exact dist_eq_zero.mp (by linarith [dist_nonneg (x := a) (y := b)]),
    fun {a b c d} h₁ h₂ ↦ by linarith [dist_triangle a d c, dist_triangle d b c],
    fun {a b c d} h₁ h₂ ↦ by linarith [dist_triangle a d c, dist_triangle d b c]⟩

/-- Definitional formula for `@between X (betweennessOfMetricSpace X)`. -/
lemma betweennessOfMetricSpace_between_def (X : Type*) [MetricSpace X] :
    @between X (betweennessOfMetricSpace X) = fun a b c ↦ dist a c = dist a b + dist b c := rfl

/-- Characterization of betweenness in `betweennessOfMetricSpace X`. -/
lemma betweennessOfMetricSpace_between_iff {X : Type*} [MetricSpace X] (a b c : X) :
    @between X (betweennessOfMetricSpace X) a b c ↔ dist a c = dist a b + dist b c := Iff.rfl

/-- Under `IsMedianMetricSpace X`, metric betweenness coincides identically with median
betweenness (`dist a c = dist a b + dist b c ↔ median a c b = b`). -/
theorem betweennessOfMetricSpace_eq_betweennessOfMedianAlgebra
    (X : Type*) [MedianAlgebra X] [MetricSpace X] [MedianAlgebra.IsMedianMetricSpace X] :
    betweennessOfMetricSpace X = betweennessOfMedianAlgebra X := by
  ext a b c; exact (MedianAlgebra.mem_interval_iff_dist_eq (x := a) (y := c) (u := b)).symm

/-- Metric-betweenness characterization of the median in a median metric space. -/
theorem eq_median_of_betweennessOfMetricSpace
    {X : Type*} [MedianAlgebra X] [MetricSpace X] [MedianAlgebra.IsMedianMetricSpace X]
    {x y z m : X}
    (hxy : @between X (betweennessOfMetricSpace X) x m y)
    (hyz : @between X (betweennessOfMetricSpace X) y m z)
    (hzx : @between X (betweennessOfMetricSpace X) z m x) :
    m = MedianAlgebra.median x y z :=
  MedianAlgebra.eq_median_of_isMetricMedian hxy hyz hzx

/-- The canonical `BetweennessSpace` induced by a graph tree `T : SimpleGraph I` (`hT : T.IsTree`):
`between a b c ↔ T.dist a c = T.dist a b + T.dist b c`. -/
@[expose, instance_reducible]
def betweennessOfTree {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) : BetweennessSpace I where
  rel := ⟨fun a b c ↦ T.dist a c = T.dist a b + T.dist b c,
    fun a b ↦ by simp,
    fun {a b c} h ↦ by
      dsimp only at h ⊢
      rw [SimpleGraph.dist_comm (G := T) (u := c) (v := a),
        SimpleGraph.dist_comm (G := T) (u := c) (v := b),
        SimpleGraph.dist_comm (G := T) (u := b) (v := a), add_comm]
      exact h,
    fun {a b} h ↦ by
      dsimp only at h; rw [T.dist_self] at h; exact hT.connected.dist_eq_zero_iff.mp (by omega),
    fun {a b c d} h₁ h₂ ↦ by
      have t1 := hT.connected.dist_triangle (u := a) (v := d) (w := c)
      have t2 := hT.connected.dist_triangle (u := d) (v := b) (w := c); omega,
    fun {a b c d} h₁ h₂ ↦ by
      have t1 := hT.connected.dist_triangle (u := a) (v := d) (w := c)
      have t2 := hT.connected.dist_triangle (u := d) (v := b) (w := c); omega⟩

/-- Definitional formula for `@between I (betweennessOfTree hT)`. -/
lemma betweennessOfTree_between_def {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) :
    @between I (betweennessOfTree hT) = fun a b c ↦ T.dist a c = T.dist a b + T.dist b c := rfl

/-- Characterization of betweenness in `betweennessOfTree hT`. -/
lemma betweennessOfTree_between_iff {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (a b c : I) :
    @between I (betweennessOfTree hT) a b c ↔ T.dist a c = T.dist a b + T.dist b c := Iff.rfl

/-- In any tree `T`, tree metric betweenness coincides identically with unique-path membership
`b ∈ (hT.uniquePath a c).support` and with `hT.median a c b = b`. -/
theorem betweennessOfTree_iff_mem_uniquePath_and_median
    {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (a b c : I) :
    (@between I (betweennessOfTree hT) a b c ↔ b ∈ (hT.uniquePath a c).support) ∧
    (b ∈ (hT.uniquePath a c).support ↔ hT.median a c b = b) := by
  refine ⟨?_, ?_⟩
  · rw [betweennessOfTree_between_iff hT, ← hT.isAncestor_def a b c,
      hT.isAncestor_iff_dist_add_dist_eq]
    exact eq_comm
  · exact ⟨fun hb ↦ (hT.median_comm_right a b c).trans (hT.median_eq_of_mem_uniquePath hb),
      fun hm ↦ hm ▸ hT.median_mem_uniquePath_left a c b⟩

/-- Tree metric betweenness equals unique-path membership. -/
theorem betweennessOfTree_iff_mem_uniquePath {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    (a b c : I) :
    @between I (betweennessOfTree hT) a b c ↔ b ∈ (hT.uniquePath a c).support :=
  (betweennessOfTree_iff_mem_uniquePath_and_median hT a b c).1

/-- Tree metric betweenness equals the tree median identity `hT.median a c b = b`. -/
theorem betweennessOfTree_iff_median {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    (a b c : I) :
    @between I (betweennessOfTree hT) a b c ↔ hT.median a c b = b :=
  (betweennessOfTree_iff_mem_uniquePath_and_median hT a b c).1.trans
    (betweennessOfTree_iff_mem_uniquePath_and_median hT a b c).2

/-- **Tree outer transitivity**: in any graph tree `T`, if `b ≠ c`, `b` lies on `a ↝ c`, and `c`
lies on `b ↝ d`, then `c` lies on `a ↝ d`. -/
theorem betweennessOfTree_trans_outer {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {a b c d : I} (hbc : b ≠ c)
    (habc : @between I (betweennessOfTree hT) a b c)
    (hbcd : @between I (betweennessOfTree hT) b c d) :
    @between I (betweennessOfTree hT) a c d := by
  let m := hT.median a c d
  have hm_ac : m ∈ (hT.uniquePath a c).support := hT.median_mem_uniquePath_left a c d
  have hm_cd : m ∈ (hT.uniquePath c d).support := hT.median_mem_uniquePath_mid a c d
  have hm_ad : m ∈ (hT.uniquePath a d).support := hT.median_mem_uniquePath_right a c d
  have hb_ac := (betweennessOfTree_iff_mem_uniquePath hT a b c).mp habc
  have hsplit : m ∈ (hT.uniquePath a b).support ∨ m ∈ (hT.uniquePath b c).support := by
    rw [← hT.uniquePath_append_of_mem_support hb_ac,
      SimpleGraph.Walk.mem_support_append_iff] at hm_ac
    exact hm_ac
  have hmcd : T.dist c d = T.dist c m + T.dist m d :=
    (betweennessOfTree_iff_mem_uniquePath hT c m d).mpr hm_cd
  have htri := hT.connected.dist_triangle (u := b) (v := m) (w := d)
  have hbcd' : T.dist b d = T.dist b c + T.dist c d := hbcd
  rcases hsplit with hm_ab | hm_bc
  · exfalso
    have hamb := (betweennessOfTree_iff_mem_uniquePath hT a m b).mpr hm_ab
    have hmbc : T.dist m c = T.dist m b + T.dist b c :=
      @between_trans_inner_right I (betweennessOfTree hT) a b c m habc hamb
    rw [SimpleGraph.dist_comm (G := T) (u := m) (v := c),
      SimpleGraph.dist_comm (G := T) (u := m) (v := b)] at hmbc
    exact hbc (hT.connected.dist_eq_zero_iff.mp (by omega))
  · have hbmc : T.dist b c = T.dist b m + T.dist m c :=
      (betweennessOfTree_iff_mem_uniquePath hT b m c).mpr hm_bc
    rw [SimpleGraph.dist_comm (G := T) (u := c) (v := m)] at hmcd
    have hmc_eq : m = c := hT.connected.dist_eq_zero_iff.mp (by omega)
    rw [hmc_eq] at hm_ad
    exact (betweennessOfTree_iff_mem_uniquePath hT a c d).mpr hm_ad

/-- Left-shifted tree outer transitivity in any tree `T`. -/
theorem betweennessOfTree_trans_outer_left {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {a b c d : I} (hbc : b ≠ c)
    (habc : @between I (betweennessOfTree hT) a b c)
    (hbcd : @between I (betweennessOfTree hT) b c d) :
    @between I (betweennessOfTree hT) a b d :=
  @between_trans_inner I (betweennessOfTree hT) a c d b
    (betweennessOfTree_trans_outer hT hbc habc hbcd) habc

end MetricAndTreeBridge

end SholanderBridge

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Positive linear betweenness and Helly-number-`2` witness on `ℤ`. -/
private theorem int_linearBetweenness_witness :
    @IsHuntingtonLinear ℤ (betweennessOfLinearOrder ℤ) ∧
    @between ℤ (betweennessOfLinearOrder ℤ) 0 1 2 ∧
    @between ℤ (betweennessOfLinearOrder ℤ) 2 1 0 ∧
    ¬ @between ℤ (betweennessOfLinearOrder ℤ) 0 2 1 ∧
    (⋂ i : Fin 3, match i with
      | 0 => Set.Icc (0 : ℤ) 3
      | 1 => Set.Icc (1 : ℤ) 4
      | 2 => Set.Icc (2 : ℤ) 5).Nonempty := by
  let _ := betweennessOfLinearOrder ℤ
  have hH : IsHuntingtonLinear ℤ := (betweennessOfLinearOrder_satisfies_huntington ℤ).1
  let C : Fin 3 → Set ℤ := fun
    | 0 => Set.Icc 0 3 | 1 => Set.Icc 1 4 | 2 => Set.Icc 2 5
  have hconv : ∀ i : Fin 3, IsBetweenConvex (C i) := fun i ↦ by
    fin_cases i <;>
    · rw [isBetweenConvex_iff]; intro a b c ha hc habc
      simp only [betweennessOfLinearOrder_between_iff] at habc
      simp only [C, Set.mem_Icc] at ha hc ⊢; omega
  have hpw : ∀ i j : Fin 3, (C i ∩ C j).Nonempty := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> exact ⟨2, by simp [C], by simp [C]⟩
  exact ⟨hH, Or.inl ⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩,
    by rw [betweennessOfLinearOrder_between_iff]; omega,
    isBetweenConvex_iInter_nonempty_of_pairwise_nonempty_inter hH hconv hpw⟩

/-- Positive exact-reversal witness on `Fin 3`: `L₁` and `L₂ := OrderDual` induce identical
betweenness while `L₁.le 0 1 ∧ ¬ L₂.le 0 1`. -/
private theorem finThree_linearBetweenness_reversal_witness :
    let L₁ : LinearOrder (Fin 3) := inferInstance
    let L₂ : LinearOrder (Fin 3) := @OrderDual.instLinearOrder (Fin 3) inferInstance
    (∀ a b c : Fin 3,
      ((L₁.le a b ∧ L₁.le b c) ∨ (L₁.le c b ∧ L₁.le b a)) ↔
      ((L₂.le a b ∧ L₂.le b c) ∨ (L₂.le c b ∧ L₂.le b a))) ∧
    (L₁.le 0 1 ∧ ¬ L₂.le 0 1) :=
  ⟨fun a b c ↦ (betweennessOfLinearOrder_dual_iff a b c).symm, by decide⟩

/-- Four-way coincidence witness on `ℝ`: metric, median, distributive lattice, and linear order
betweennesses all coincide identically on `ℝ`. -/
private theorem real_four_betweenness_coincide_witness :
    betweennessOfMetricSpace ℝ = @betweennessOfMedianAlgebra ℝ DistribLattice.toMedianAlgebra ∧
    @betweennessOfMedianAlgebra ℝ DistribLattice.toMedianAlgebra =
      betweennessOfDistribLattice ℝ ∧
    betweennessOfDistribLattice ℝ = betweennessOfLinearOrder ℝ := by
  let _ := @DistribLattice.toMedianAlgebra ℝ _
  let _ := MedianAlgebra.real_isMedianMetricSpace
  refine ⟨betweennessOfMetricSpace_eq_betweennessOfMedianAlgebra ℝ,
    (betweennessOfDistribLattice_eq_betweennessOfMedianAlgebra ℝ).symm, ?_⟩
  ext a b c; rw [betweennessOfDistribLattice_between_iff, betweennessOfLinearOrder_between_iff]
  change min a c ≤ b ∧ b ≤ max a c ↔ (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a)
  rcases le_total a c with hac | hca
  · simp only [min_eq_left hac, max_eq_right hac]
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
  · simp only [min_eq_right hca, max_eq_left hca]
    exact ⟨Or.inr, fun h ↦ h.elim (fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩) id⟩

/-- Negative witness on `Bool × Bool`: distributive-lattice and median betweennesses coincide,
satisfy `BetweennessSpace`, and violate outer transitivity on the 4-cycle. -/
private theorem boolProd_not_isHuntingtonLinear_witness :
    betweennessOfDistribLattice (Bool × Bool) =
      betweennessOfMedianAlgebra (Bool × Bool) ∧
    @between (Bool × Bool) (betweennessOfDistribLattice (Bool × Bool))
      (false, false) (true, false) (true, true) ∧
    @between (Bool × Bool) (betweennessOfDistribLattice (Bool × Bool))
      (true, false) (true, true) (false, true) ∧
    ((true, false) : Bool × Bool) ≠ (true, true) ∧
    ¬ @between (Bool × Bool) (betweennessOfDistribLattice (Bool × Bool))
      (false, false) (true, true) (false, true) ∧
    ¬ @IsHuntingtonLinear (Bool × Bool) (betweennessOfDistribLattice (Bool × Bool)) ∧
    ¬ @IsHuntingtonLinear (Bool × Bool) (betweennessOfMedianAlgebra (Bool × Bool)) := by
  have heq : betweennessOfDistribLattice (Bool × Bool) =
      betweennessOfMedianAlgebra (Bool × Bool) := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
    rw [betweennessOfDistribLattice_between_iff, betweennessOfMedianAlgebra_between_iff]
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> decide
  have h1 : @between (Bool × Bool) (betweennessOfDistribLattice (Bool × Bool))
      (false, false) (true, false) (true, true) := by
    rw [betweennessOfDistribLattice_between_iff]; decide
  have h2 : @between (Bool × Bool) (betweennessOfDistribLattice (Bool × Bool))
      (true, false) (true, true) (false, true) := by
    rw [betweennessOfDistribLattice_between_iff]; decide
  have hne : ((true, false) : Bool × Bool) ≠ (true, true) := by decide
  have h3 : ¬ @between (Bool × Bool) (betweennessOfDistribLattice (Bool × Bool))
      (false, false) (true, true) (false, true) := by
    rw [betweennessOfDistribLattice_between_iff]; decide
  have hnot : ¬ @IsHuntingtonLinear (Bool × Bool) (betweennessOfDistribLattice (Bool × Bool)) :=
    fun hH ↦ h3 (@IsHuntingtonLinear.trans_outer _ (betweennessOfDistribLattice (Bool × Bool))
      hH _ _ _ _ hne h1 h2)
  exact ⟨heq, h1, h2, hne, h3, hnot, heq ▸ hnot⟩

/-- Positive Sholander reconstruction witness on `Bool × Bool` with basepoint `(false, false)`
and top `(true, true)`. -/
private theorem boolProd_pointedDistribLattice_witness :
    (∀ x : Bool × Bool, @between (Bool × Bool) (betweennessOfMedianAlgebra (Bool × Bool))
      (false, false) x (true, true)) ∧
    (∃ D : DistribLattice (Bool × Bool),
      (∀ x y : Bool × Bool, D.inf x y = MedianAlgebra.median (false, false) x y) ∧
      (∀ x y : Bool × Bool, D.sup x y = MedianAlgebra.median (true, true) x y) ∧
      @betweennessOfDistribLattice (Bool × Bool) D = betweennessOfMedianAlgebra (Bool × Bool)) := by
  have ht : ∀ x : Bool × Bool, @between (Bool × Bool) (betweennessOfMedianAlgebra (Bool × Bool))
      (false, false) x (true, true) := by
    rintro ⟨a, b⟩; rw [betweennessOfMedianAlgebra_between_iff]; cases a <;> cases b <;> decide
  obtain ⟨D, _, hinf, hsup, hbtw⟩ :=
    (medianAlgebra_to_latticeBetweenness.{0}.2 (Bool × Bool) (false, false)).2 (true, true) ht
  exact ⟨ht, D, hinf, hsup, hbtw⟩

/-- Positive tree-metric betweenness witness on `SimpleGraph.pathGraph 3`. -/
private theorem pathGraph_three_treeBetweenness_witness :
    let hT3 : (SimpleGraph.pathGraph 3).IsTree := SimpleGraph.isTree_pathGraph.mpr (by omega)
    @between (Fin 3) (betweennessOfTree hT3) 0 1 2 ∧
    ¬ @between (Fin 3) (betweennessOfTree hT3) 0 2 1 ∧
    (1 : Fin 3) ∈ (hT3.uniquePath 0 2).support ∧
    hT3.median (0 : Fin 3) 1 2 = 1 := by
  intro hT3
  have h01 : (SimpleGraph.pathGraph 3).Adj (0 : Fin 3) 1 := by simp [SimpleGraph.pathGraph_adj]
  have h12 : (SimpleGraph.pathGraph 3).Adj (1 : Fin 3) 2 := by simp [SimpleGraph.pathGraph_adj]
  let p : (SimpleGraph.pathGraph 3).Walk (0 : Fin 3) 2 :=
    SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 .nil)
  have hp : p.IsPath := by
    rw [SimpleGraph.Walk.cons_isPath_iff]; exact ⟨SimpleGraph.Walk.IsPath.of_adj h12, by simp⟩
  have h1_mem : (1 : Fin 3) ∈ (hT3.uniquePath 0 2).support := by
    rw [← hT3.uniquePath_eq_of_isPath hp]; simp [p]
  have hbtw012 := (betweennessOfTree_iff_mem_uniquePath hT3 0 1 2).mpr h1_mem
  have hnot021 : ¬ @between (Fin 3) (betweennessOfTree hT3) 0 2 1 := fun h2 ↦
    absurd (@between_swap_antisymm_right (Fin 3) (betweennessOfTree hT3) 0 1 2 hbtw012 h2)
      (by decide)
  exact ⟨hbtw012, hnot021, h1_mem, SimpleGraph.IsTree.median_pathGraph_three⟩

/-- Branching tree witness on `SimpleGraph.starGraph (0 : Fin 4)`: tree metric betweenness
satisfies outer transitivity, yet fails `IsHuntingtonLinear` on the leaves `(1, 2, 3)`. -/
private theorem starTree_finFour_witness :
    ∃ (T : SimpleGraph (Fin 4)) (hT : T.IsTree),
      (∀ a b c d : Fin 4, b ≠ c →
        @between (Fin 4) (betweennessOfTree hT) a b c →
        @between (Fin 4) (betweennessOfTree hT) b c d →
        @between (Fin 4) (betweennessOfTree hT) a c d) ∧
      ¬ @IsHuntingtonLinear (Fin 4) (betweennessOfTree hT) := by
  let T : SimpleGraph (Fin 4) := SimpleGraph.starGraph 0
  have hT : T.IsTree := SimpleGraph.isTree_starGraph 0
  have hdist_leaf {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) : T.dist i j = 2 := by
    let h0i : T.Adj i 0 := SimpleGraph.starGraph_center_adj' hi.symm
    let h0j : T.Adj 0 j := SimpleGraph.starGraph_center_adj hj.symm
    let p : T.Walk i j := SimpleGraph.Walk.cons h0i (SimpleGraph.Walk.cons h0j .nil)
    have hp : p.IsPath := by
      rw [SimpleGraph.Walk.cons_isPath_iff]
      exact ⟨SimpleGraph.Walk.IsPath.of_adj h0j, by simp [hi, hij]⟩
    rw [← hT.uniquePath_length_eq_dist i j, ← hT.uniquePath_eq_of_isPath hp]; rfl
  refine ⟨T, hT, fun _ _ _ _ hbc h1 h2 ↦ betweennessOfTree_trans_outer hT hbc h1 h2, fun hH ↦ ?_⟩
  rcases @IsHuntingtonLinear.total (Fin 4) (betweennessOfTree hT) hH 1 2 3 with
    h123 | h231 | h312 <;>
  · rw [betweennessOfTree_between_iff hT, hdist_leaf (by decide) (by decide) (by decide),
      hdist_leaf (by decide) (by decide) (by decide),
      hdist_leaf (by decide) (by decide) (by decide)] at *
    omega

end ConcreteWitnesses

end

end PaperLib.Order.AntisymCompareBetween
