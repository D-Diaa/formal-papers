module

public import PaperLib.Order.Hom.SigmaLex
public import PaperLib.Order.Hom.SumLex
public import PaperLib.Order.LinearOrder.LocallyFiniteBlock.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Order.Basic

import PaperLib.Order.Hom.LexicographicFiber
import PaperLib.Order.LinearOrder.LocallyFiniteBlock.Classification
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Denumerable
import Mathlib.Order.SuccPred.Int
import Mathlib.Topology.Order.LeftRightNhds
import TauCeti.Order.SuccPred.Sum

/-!
# Discrete Order Topologies, Partial Integer Iteration, and Continuum-Many Discrete Orders

Develops discrete linear orders via order topologies, partial integer covering powers,
condensation skeleta, and a continuum-sized family of pairwise non-isomorphic countable discrete
endless linear orders.

## Main declarations

- `Order.exists_covBy_of_lt`, `Order.exists_covBy_lt`, `DiscreteTopology.succOrder`,
  `DiscreteTopology.predOrder`, `Order.discreteTopology_iff_nonempty_predOrder_succOrder`,
  `Order.discreteTopology_iff_forall_covBy`: converse of `DiscreteTopology.of_predOrder_succOrder`.
- `Order.SuccPowRel`, `Order.SuccPowDom`, `Order.succPow`, `Order.SuccPowRel.unique`,
  `Order.succPowRel_zero`, `Order.succPowRel_one`, `Order.succPowRel_neg_one`,
  `Order.succPowRel_neg_iff`, `Order.succPowRel_add`, `Order.succPowRel_lt_iff`,
  `Order.succInt`, `OrderIso.succPowRel_iff`, `Order.finiteIntervalRel_univ_iff_exists_succPowRel`:
  partial integer covering iteration, `ℤ`-action, and finite-interval orbit equivalence.
- `Order.DiscreteSkeleton`, `Order.DiscreteSkeleton.mk`, `Order.DiscreteSkeleton.block`,
  `OrderIso.discreteSkeleton`, `Order.dBlockOf_univ_orderIso_int`,
  `Order.nonempty_orderIso_discreteSkeleton_prodLex_int`, `Order.discreteSkeletonProdLexInt`:
  condensation quotient, `ℤ`-block decomposition, and `L ×ₗ ℤ` skeleton recovery.
- `Order.IsLeftBlockAnchor`, `Order.CantorSkeleton`, `Order.CantorDiscreteOrder`,
  `Order.cantorDiscreteOrder_nonempty_orderIso_iff`, `Order.cardinalMk_nat_bool`,
  `Order.exists_continuum_countable_discrete_endless_linearOrder`: continuum family of pairwise
  non-isomorphic countable discrete endless linear orders.
- `Order.isEmpty_cantorDiscreteOrder_true_false_orderIso`,
  `Order.isEmpty_cantorDiscreteOrder_int_orderIso`, `Order.not_discreteTopology_rat`,
  `Order.exists_orderClosedTopology_discrete_no_covBy`,
  `Order.exists_succPowDom_and_not_succPowDom_finTwo`, `Order.not_exists_succPowRel_sumLex_int`:
  concrete non-isomorphism, non-tautology, and hypothesis-sharpness witnesses.
-/

@[expose] public section

open scoped Cardinal
open PaperLib.Order

namespace Order

section DiscreteOrderTopology

variable {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]

/-- In a discrete-order-topology linear order, `a < b` yields an immediate successor of `a`. -/
theorem exists_covBy_of_lt [DiscreteTopology α] {a b : α} (hab : a < b) : ∃ y, a ⋖ y := by
  have hbot : nhdsWithin a {a}ᶜ = ⊥ := discreteTopology_iff_nhds_ne.mp inferInstance a
  rw [← nhdsLT_sup_nhdsGT, sup_eq_bot_iff] at hbot
  exact (nhdsGT_eq_bot_iff.mp hbot.2).resolve_left fun ht ↦ (ht b).not_gt hab

/-- In a discrete-order-topology linear order, `b < a` yields an immediate predecessor of `a`. -/
theorem exists_covBy_lt [DiscreteTopology α] {a b : α} (hba : b < a) : ∃ y, y ⋖ a := by
  have hbot : nhdsWithin a {a}ᶜ = ⊥ := discreteTopology_iff_nhds_ne.mp inferInstance a
  rw [← nhdsLT_sup_nhdsGT, sup_eq_bot_iff] at hbot
  exact (nhdsLT_eq_bot_iff.mp hbot.1).resolve_left fun hb ↦ (hb b).not_gt hba

end DiscreteOrderTopology
end Order

namespace DiscreteTopology

variable {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]

/-- Canonical `SuccOrder` on a linear order with discrete order topology, via `SuccOrder.ofCore`. -/
@[instance_reducible] noncomputable def succOrder [DiscreteTopology α] : SuccOrder α :=
  let hex (a : α) : ∃ y, (IsMax a ∧ y = a) ∨ (¬ IsMax a ∧ a ⋖ y) := by
    classical
    exact if ha : IsMax a then ⟨a, Or.inl ⟨ha, rfl⟩⟩
    else let ⟨_, hab⟩ := not_isMax_iff.mp ha; let ⟨y, hy⟩ := Order.exists_covBy_of_lt hab
      ⟨y, Or.inr ⟨ha, hy⟩⟩
  SuccOrder.ofCore (fun a ↦ Classical.choose (hex a))
    (fun {a} ha b ↦ by
      rcases Classical.choose_spec (hex a) with ⟨hma, _⟩ | ⟨_, hcov⟩
      · exact absurd hma ha
      · exact ⟨fun hab ↦ not_lt.mp fun hlt ↦ (hcov.le_of_lt hlt).not_gt hab,
          fun hle ↦ hcov.lt.trans_le hle⟩)
    (fun a ha ↦ (Classical.choose_spec (hex a)).elim And.right fun ⟨hna, _⟩ ↦ absurd ha hna)

/-- Canonical `PredOrder` on a linear order with discrete order topology, via `PredOrder.ofCore`. -/
@[instance_reducible] noncomputable def predOrder [DiscreteTopology α] : PredOrder α :=
  let hex (a : α) : ∃ y, (IsMin a ∧ y = a) ∨ (¬ IsMin a ∧ y ⋖ a) := by
    classical
    exact if ha : IsMin a then ⟨a, Or.inl ⟨ha, rfl⟩⟩
    else let ⟨_, hba⟩ := not_isMin_iff.mp ha; let ⟨y, hy⟩ := Order.exists_covBy_lt hba
      ⟨y, Or.inr ⟨ha, hy⟩⟩
  PredOrder.ofCore (fun a ↦ Classical.choose (hex a))
    (fun {a} ha b ↦ by
      rcases Classical.choose_spec (hex a) with ⟨hma, _⟩ | ⟨_, hcov⟩
      · exact absurd hma ha
      · exact ⟨fun hba ↦ not_lt.mp fun hlt ↦ (hcov.ge_of_gt hlt).not_gt hba,
          fun hle ↦ hle.trans_lt hcov.lt⟩)
    (fun a ha ↦ (Classical.choose_spec (hex a)).elim And.right fun ⟨hna, _⟩ ↦ absurd ha hna)

end DiscreteTopology

namespace Order

section DiscreteOrderTopology

variable {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]

/-- A linear order with `OrderTopology` is discrete iff it admits `PredOrder` and `SuccOrder`. -/
theorem discreteTopology_iff_nonempty_predOrder_succOrder :
    DiscreteTopology α ↔ Nonempty (PredOrder α) ∧ Nonempty (SuccOrder α) := by
  refine ⟨fun _ ↦ ⟨⟨DiscreteTopology.predOrder⟩, ⟨DiscreteTopology.succOrder⟩⟩, ?_⟩
  rintro ⟨⟨_⟩, ⟨_⟩⟩; exact DiscreteTopology.of_predOrder_succOrder

/-- An endless linear order with its `OrderTopology` is discrete iff every element has both an
immediate successor and an immediate predecessor. -/
theorem discreteTopology_iff_forall_covBy [NoMinOrder α] [NoMaxOrder α] :
    DiscreteTopology α ↔ (∀ a : α, ∃ y, a ⋖ y) ∧ (∀ a : α, ∃ y, y ⋖ a) := by
  refine ⟨fun _ ↦ ⟨fun a ↦ let ⟨_, hab⟩ := exists_gt a; exists_covBy_of_lt hab,
    fun a ↦ let ⟨_, hba⟩ := exists_lt a; exists_covBy_lt hba⟩, ?_⟩
  rintro ⟨hsucc, hpred⟩
  let _ : SuccOrder α := SuccOrder.ofSuccLeIff (fun a ↦ Classical.choose (hsucc a))
    fun {a b} ↦ ⟨fun hle ↦ (Classical.choose_spec (hsucc a)).lt.trans_le hle,
      fun hab ↦ not_lt.mp fun hlt ↦ ((Classical.choose_spec (hsucc a)).le_of_lt hlt).not_gt hab⟩
  let _ : PredOrder α := PredOrder.ofPredLeIff (fun a ↦ Classical.choose (hpred a))
    fun {a b} ↦ ⟨fun hle ↦ hle.trans_lt (Classical.choose_spec (hpred a)).lt,
      fun hab ↦ not_lt.mp fun hlt ↦ ((Classical.choose_spec (hpred a)).ge_of_gt hlt).not_gt hab⟩
  exact DiscreteTopology.of_predOrder_succOrder

end DiscreteOrderTopology

section SuccPow

section Preorder

variable {α : Type*} [Preorder α]

/-- Exact `m`-step covering relation `S^m(x) = y` (`m : ℤ`) on a preorder `α`: `0` steps =
`x = y`, `(n + 1 : ℕ)` steps = `∃ z, SuccPowRel n x z ∧ z ⋖ y`, and `-(n + 1 : ℕ)` steps =
`∃ z, SuccPowRel (-n) x z ∧ y ⋖ z`. -/
def SuccPowRel (m : ℤ) (x y : α) : Prop :=
  let step : ℕ → α → α → Prop := Nat.rec (fun a b ↦ a = b) (fun _ r a b ↦ ∃ z, r a z ∧ z ⋖ b)
  match m with
  | Int.ofNat n => step n x y
  | Int.negSucc n => step (n + 1) y x

/-- Characterization of `Order.SuccPowRel` at `0`: `SuccPowRel 0 x y ↔ x = y`. -/
@[simp, grind =] theorem succPowRel_zero (x y : α) : SuccPowRel 0 x y ↔ x = y := Iff.rfl

/-- Characterization of `Order.SuccPowRel` at `(n + 1 : ℕ)`. -/
theorem succPowRel_natCast_succ (n : ℕ) (x y : α) :
    SuccPowRel ((n + 1 : ℕ) : ℤ) x y ↔ ∃ z, SuccPowRel (n : ℤ) x z ∧ z ⋖ y := Iff.rfl

private lemma succPowRel_natCast_succ_left :
    ∀ (n : ℕ) (x y : α), SuccPowRel ((n + 1 : ℕ) : ℤ) x y ↔ ∃ z, x ⋖ z ∧ SuccPowRel (n : ℤ) z y
  | 0, x, y => by simp [SuccPowRel]
  | n + 1, x, y =>
    ⟨fun ⟨w, hw, hwy⟩ ↦ let ⟨z, hxz, hzw⟩ := (succPowRel_natCast_succ_left n x w).mp hw
      ⟨z, hxz, w, hzw, hwy⟩,
    fun ⟨z, hxz, w, hzw, hwy⟩ ↦ ⟨w, (succPowRel_natCast_succ_left n x w).mpr ⟨z, hxz, hzw⟩, hwy⟩⟩

/-- Characterization of `Order.SuccPowRel` at `-(n + 1 : ℕ)`. -/
theorem succPowRel_neg_natCast_succ (n : ℕ) (x y : α) :
    SuccPowRel (-(n + 1 : ℕ) : ℤ) x y ↔ ∃ z, SuccPowRel (-(n : ℤ)) x z ∧ y ⋖ z := by
  cases n with
  | zero =>
    change (∃ z, y = z ∧ z ⋖ x) ↔ ∃ z, x = z ∧ y ⋖ z
    exact ⟨fun ⟨_, hz, hzx⟩ ↦ ⟨x, rfl, hz ▸ hzx⟩, fun ⟨_, hz, hyz⟩ ↦ ⟨y, rfl, hz ▸ hyz⟩⟩
  | succ k =>
    change SuccPowRel ((k + 2 : ℕ) : ℤ) y x ↔ ∃ z, SuccPowRel ((k + 1 : ℕ) : ℤ) z x ∧ y ⋖ z
    rw [succPowRel_natCast_succ_left]; simp only [and_comm]

/-- Characterization of `Order.SuccPowRel` at `1`: `SuccPowRel 1 x y ↔ x ⋖ y`. -/
@[simp, grind =] theorem succPowRel_one (x y : α) : SuccPowRel 1 x y ↔ x ⋖ y :=
  ⟨fun ⟨_, h, hy⟩ ↦ h ▸ hy, fun h ↦ ⟨x, rfl, h⟩⟩

/-- Characterization of `Order.SuccPowRel` at `-1`: `SuccPowRel (-1) x y ↔ y ⋖ x`. -/
@[simp, grind =] theorem succPowRel_neg_one (x y : α) : SuccPowRel (-1) x y ↔ y ⋖ x :=
  ⟨fun ⟨_, h, hy⟩ ↦ h ▸ hy, fun h ↦ ⟨y, rfl, h⟩⟩

/-- Reversing the sign of the step count swaps the endpoints in `Order.SuccPowRel`. -/
theorem succPowRel_neg_iff (m : ℤ) (x y : α) : SuccPowRel (-m) y x ↔ SuccPowRel m x y := by
  cases m with
  | ofNat n => cases n with
    | zero => exact eq_comm
    | succ _ => rfl
  | negSucc _ => rfl

/-- Composition of nonnegative covering steps in a preorder. -/
theorem succPowRel_natCast_add (a b : ℕ) {x y z : α}
    (hxy : SuccPowRel (a : ℤ) x y) (hyz : SuccPowRel (b : ℤ) y z) :
    SuccPowRel ((a + b : ℕ) : ℤ) x z := by
  induction b generalizing y z with
  | zero => rw [Nat.add_zero]; rw [Nat.cast_zero, succPowRel_zero] at hyz; exact hyz ▸ hxy
  | succ b ih =>
    obtain ⟨w, hyw, hwz⟩ := (succPowRel_natCast_succ b y z).mp hyz
    exact (succPowRel_natCast_succ (a + b) x z).mpr ⟨w, ih hxy hyw, hwz⟩

/-- Positive-step covering reaches strictly greater elements in any preorder. -/
theorem succPowRel_lt_of_pos {m : ℤ} {x y : α} (hm : 0 < m) (h : SuccPowRel m x y) : x < y := by
  cases m with
  | ofNat n =>
    induction n generalizing y with
    | zero => exact absurd hm (lt_irrefl 0)
    | succ k ih =>
      obtain ⟨z, hxz, hzy⟩ := (succPowRel_natCast_succ k x y).mp h
      rcases k with _ | k'
      · rw [Nat.cast_zero, succPowRel_zero] at hxz; exact hxz ▸ hzy.lt
      · exact (ih (Int.natCast_pos.mpr (Nat.succ_pos k')) hxz).trans hzy.lt
  | negSucc n => exact absurd hm (Int.not_lt_of_ge (Int.negSucc_lt_zero n).le)

/-- Domain predicate `Order.SuccPowDom m x`: `x` admits an `m`-step covering iterate. -/
def SuccPowDom (m : ℤ) (x : α) : Prop := ∃ y, SuccPowRel m x y

/-- Definitional characterization of `Order.SuccPowDom`. -/
theorem succPowDom_def (m : ℤ) (x : α) : SuccPowDom m x ↔ ∃ y, SuccPowRel m x y := Iff.rfl

/-- Membership criterion for `Order.SuccPowDom`. -/
@[simp, grind =] theorem succPowDom_iff (m : ℤ) (x : α) :
    SuccPowDom m x ↔ ∃ y, SuccPowRel m x y := Iff.rfl

/-- Every element lies in the `0`-step covering domain. -/
theorem succPowDom_zero (x : α) : SuccPowDom 0 x := ⟨x, (succPowRel_zero x x).mpr rfl⟩

/-- Partial `m`-step covering function `succPow m x`, guarded by `Order.SuccPowDom m x` (and
returning `x` outside its domain). -/
noncomputable def succPow (m : ℤ) (x : α) : α := by
  classical exact if h : SuccPowDom m x then Classical.choose h else x

/-- Definitional formula for `Order.succPow`. -/
theorem succPow_def (m : ℤ) (x : α) :
    succPow m x = by classical exact if h : SuccPowDom m x then Classical.choose h else x := rfl

/-- Inside its domain `SuccPowDom m x`, `succPow m x` satisfies `SuccPowRel m x (succPow m x)`. -/
theorem succPowRel_succPow {m : ℤ} {x : α} (h : SuccPowDom m x) :
    SuccPowRel m x (succPow m x) := by
  rw [succPow_def, dite_eq_left_of_eq_true (eq_true h)]; exact Classical.choose_spec h

/-- Outside its domain `SuccPowDom m x`, `succPow m x` defaults to `x`. -/
theorem succPow_of_not_dom {m : ℤ} {x : α} (h : ¬ SuccPowDom m x) : succPow m x = x := by
  rw [succPow_def, dite_eq_right_of_eq_false (eq_false h)]

end Preorder

section LinearOrder

variable {α : Type*} [LinearOrder α]

private lemma succPowRel_natCast_unique :
    ∀ {n : ℕ} {x y₁ y₂ : α}, SuccPowRel (n : ℤ) x y₁ → SuccPowRel (n : ℤ) x y₂ → y₁ = y₂
  | 0, _, _, _, h₁, h₂ => ((succPowRel_zero _ _).mp h₁).symm.trans ((succPowRel_zero _ _).mp h₂)
  | n + 1, _, _, _, ⟨z₁, hx₁, hz₁⟩, ⟨z₂, hx₂, hz₂⟩ => by
    have hz : z₁ = z₂ := succPowRel_natCast_unique hx₁ hx₂
    subst hz; exact hz₁.unique_right hz₂

private lemma succPowRel_natCast_unique_left :
    ∀ {n : ℕ} {x₁ x₂ y : α}, SuccPowRel (n : ℤ) x₁ y → SuccPowRel (n : ℤ) x₂ y → x₁ = x₂
  | 0, _, _, _, h₁, h₂ => ((succPowRel_zero _ _).mp h₁).trans ((succPowRel_zero _ _).mp h₂).symm
  | n + 1, _, _, _, ⟨z₁, hx₁, hz₁⟩, ⟨z₂, hx₂, hz₂⟩ => by
    have hz : z₁ = z₂ := hz₁.unique_left hz₂
    subst hz; exact succPowRel_natCast_unique_left hx₁ hx₂

private lemma succPowRel_natCast_mono_lt :
    ∀ {n : ℕ} {x₁ x₂ y₁ y₂ : α},
      SuccPowRel (n : ℤ) x₁ y₁ → SuccPowRel (n : ℤ) x₂ y₂ → x₁ < x₂ → y₁ < y₂
  | 0, _, _, _, _, h₁, h₂, hx => by
    rw [Nat.cast_zero, succPowRel_zero] at h₁ h₂; exact h₁ ▸ h₂ ▸ hx
  | n + 1, _, _, _, _, ⟨_, hx₁, hz₁⟩, ⟨_, hx₂, hz₂⟩, hx =>
    (not_lt.mp fun hlt ↦ (hz₁.le_of_lt hlt).not_gt
      (succPowRel_natCast_mono_lt hx₁ hx₂ hx)).trans_lt hz₂.lt

/-- Uniqueness of the target in `Order.SuccPowRel` over a linear order. -/
theorem SuccPowRel.unique {m : ℤ} {x y₁ y₂ : α}
    (h₁ : SuccPowRel m x y₁) (h₂ : SuccPowRel m x y₂) : y₁ = y₂ := by
  cases m with
  | ofNat n => exact succPowRel_natCast_unique h₁ h₂
  | negSucc n => exact succPowRel_natCast_unique_left (n := n + 1) h₁ h₂

/-- Uniqueness of the source in `Order.SuccPowRel` over a linear order. -/
theorem SuccPowRel.unique_left {m : ℤ} {x₁ x₂ y : α}
    (h₁ : SuccPowRel m x₁ y) (h₂ : SuccPowRel m x₂ y) : x₁ = x₂ :=
  ((succPowRel_neg_iff m x₁ y).mpr h₁).unique ((succPowRel_neg_iff m x₂ y).mpr h₂)

/-- At `m = 0`, `succPow 0 x = x`. -/
@[simp, grind =] theorem succPow_zero (x : α) : succPow 0 x = x :=
  ((succPowRel_zero x _).mp (succPowRel_succPow (succPowDom_zero x))).symm

/-- Whenever `SuccPowRel m x y` holds in a linear order, `succPow m x = y`. -/
theorem succPow_eq_of_succPowRel {m : ℤ} {x y : α} (h : SuccPowRel m x y) : succPow m x = y :=
  (succPowRel_succPow ⟨y, h⟩).unique h

/-- Over a linear order, `SuccPowRel m x y ↔ SuccPowDom m x ∧ succPow m x = y`. -/
theorem succPowRel_iff_succPowDom_and_succPow_eq {m : ℤ} {x y : α} :
    SuccPowRel m x y ↔ SuccPowDom m x ∧ succPow m x = y :=
  ⟨fun h ↦ ⟨⟨y, h⟩, succPow_eq_of_succPowRel h⟩, fun ⟨hd, heq⟩ ↦ heq ▸ succPowRel_succPow hd⟩

/-- Advancing one forward covering step after an `m`-step `Order.SuccPowRel` gives `m + 1`. -/
theorem succPowRel_add_one_of_succPowRel {m : ℤ} {x y z : α}
    (hxy : SuccPowRel m x y) (hyz : y ⋖ z) : SuccPowRel (m + 1) x z := by
  cases m with
  | ofNat n => exact (succPowRel_natCast_succ n x z).mpr ⟨y, hxy, hyz⟩
  | negSucc n =>
    cases n with
    | zero => exact (succPowRel_zero x z).mpr (((succPowRel_neg_one x y).mp hxy).unique_right hyz)
    | succ k =>
      have hxy' : SuccPowRel ((k + 2 : ℕ) : ℤ) y x := hxy
      obtain ⟨w, hyw, hwx⟩ := (succPowRel_natCast_succ_left (k + 1) y x).mp hxy'
      have hwz : w = z := hyw.unique_right hyz; subst hwz; exact hwx

/-- Stepping one covering step backwards after an `m`-step `Order.SuccPowRel` gives `m - 1`. -/
theorem succPowRel_sub_one_of_succPowRel {m : ℤ} {x y z : α}
    (hxy : SuccPowRel m x y) (hzy : z ⋖ y) : SuccPowRel (m - 1) x z := by
  cases m with
  | ofNat n =>
    cases n with
    | zero =>
      change SuccPowRel 0 x y at hxy
      rw [succPowRel_zero] at hxy; subst hxy; exact (succPowRel_neg_one x z).mpr hzy
    | succ k =>
      have hxy' : SuccPowRel ((k + 1 : ℕ) : ℤ) x y := hxy
      obtain ⟨w, hxw, hwy⟩ := (succPowRel_natCast_succ k x y).mp hxy'
      have hwz : w = z := hwy.unique_left hzy; subst hwz
      have heq : (Int.ofNat (k + 1) - 1 : ℤ) = (k : ℤ) := by
        rw [Int.ofNat_eq_natCast]; omega
      rw [heq]; exact hxw
  | negSucc n =>
    change SuccPowRel ((n + 2 : ℕ) : ℤ) z x
    exact (succPowRel_natCast_succ_left (n + 1) z x).mpr ⟨y, hzy, hxy⟩

/-- Composition law for `Order.SuccPowRel` in a linear order. -/
theorem succPowRel_add {m k : ℤ} {x y z : α}
    (hxy : SuccPowRel m x y) (hyz : SuccPowRel k y z) : SuccPowRel (m + k) x z := by
  cases k with
  | ofNat b =>
    induction b generalizing y z with
    | zero =>
      change SuccPowRel 0 y z at hyz
      rw [succPowRel_zero] at hyz; subst hyz; simpa using hxy
    | succ b ih =>
      obtain ⟨w, hyw, hwz⟩ := (succPowRel_natCast_succ b y z).mp hyz
      simpa [Int.natCast_add, add_assoc] using succPowRel_add_one_of_succPowRel (ih hxy hyw) hwz
  | negSucc b =>
    induction b generalizing y z with
    | zero =>
      change SuccPowRel (-1) y z at hyz; rw [succPowRel_neg_one] at hyz
      simpa [sub_eq_add_neg] using succPowRel_sub_one_of_succPowRel hxy hyz
    | succ b ih =>
      obtain ⟨w, hyw, hzw⟩ := (succPowRel_neg_natCast_succ (b + 1) y z).mp hyz
      have heq : m + Int.negSucc (b + 1) = (m + (-(b + 1 : ℕ) : ℤ)) - 1 := by omega
      rw [heq]; exact succPowRel_sub_one_of_succPowRel (ih hxy hyw) hzw

/-- Sign characterization of `x < y` when `SuccPowRel m x y` holds. -/
theorem succPowRel_lt_self_iff {m : ℤ} {x y : α} (h : SuccPowRel m x y) : x < y ↔ 0 < m := by
  refine ⟨fun hlt ↦ ?_, fun hm ↦ succPowRel_lt_of_pos hm h⟩
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · exact absurd (hlt.trans (succPowRel_lt_of_pos (neg_pos.mpr hm)
      ((succPowRel_neg_iff m x y).mpr h))) (lt_irrefl x)
  · rw [succPowRel_zero] at h; subst h; exact absurd hlt (lt_irrefl x)
  · exact hm

/-- Strict monotonicity in the integer step count along a `SuccPowRel` orbit. -/
theorem succPowRel_lt_iff {m₁ m₂ : ℤ} {x y₁ y₂ : α}
    (h₁ : SuccPowRel m₁ x y₁) (h₂ : SuccPowRel m₂ x y₂) : y₁ < y₂ ↔ m₁ < m₂ := by
  have h12 : SuccPowRel (m₂ - m₁) y₁ y₂ := by
    rw [sub_eq_add_neg, add_comm]
    exact succPowRel_add ((succPowRel_neg_iff m₁ x y₁).mpr h₁) h₂
  rw [succPowRel_lt_self_iff h12, sub_pos]

/-- Strict monotonicity of `Order.SuccPowRel m` in the starting point for fixed `m : ℤ`. -/
theorem succPowRel_lt_of_lt {m : ℤ} {x₁ x₂ y₁ y₂ : α}
    (h₁ : SuccPowRel m x₁ y₁) (h₂ : SuccPowRel m x₂ y₂) : y₁ < y₂ ↔ x₁ < x₂ := by
  cases m with
  | ofNat n =>
    refine ⟨fun hy ↦ ?_, fun hx ↦ succPowRel_natCast_mono_lt h₁ h₂ hx⟩
    rcases lt_trichotomy x₁ x₂ with hx | rfl | hx
    · exact hx
    · exact absurd (succPowRel_natCast_unique h₁ h₂) hy.ne
    · exact absurd (hy.trans (succPowRel_natCast_mono_lt h₂ h₁ hx)) (lt_irrefl y₁)
  | negSucc n =>
    have h₁' : SuccPowRel ((n + 1 : ℕ) : ℤ) y₁ x₁ := h₁
    have h₂' : SuccPowRel ((n + 1 : ℕ) : ℤ) y₂ x₂ := h₂
    refine ⟨fun hy ↦ succPowRel_natCast_mono_lt h₁' h₂' hy, fun hx ↦ ?_⟩
    rcases lt_trichotomy y₁ y₂ with hy | rfl | hy
    · exact hy
    · exact absurd (succPowRel_natCast_unique h₁' h₂') hx.ne
    · exact absurd (hx.trans (succPowRel_natCast_mono_lt h₂' h₁' hy)) (lt_irrefl x₁)

/-- Partial composition law for `Order.succPow`. -/
theorem succPow_add {m k : ℤ} {x : α}
    (hm : SuccPowDom m x) (hk : SuccPowDom k (succPow m x)) :
    succPow (m + k) x = succPow k (succPow m x) :=
  succPow_eq_of_succPowRel (succPowRel_add (succPowRel_succPow hm) (succPowRel_succPow hk))

/-- Left inverse law for `Order.succPow` on its domain. -/
theorem succPow_neg_succPow {m : ℤ} {x : α} (hm : SuccPowDom m x) :
    succPow (-m) (succPow m x) = x :=
  succPow_eq_of_succPowRel ((succPowRel_neg_iff m x (succPow m x)).mpr (succPowRel_succPow hm))

end LinearOrder

section SuccInt

/-- Total integer iteration `succInt m x` in a `SuccOrder` and `PredOrder`. -/
def succInt {α : Type*} [Preorder α] [SuccOrder α] [PredOrder α] (m : ℤ) (x : α) : α :=
  match m with
  | Int.ofNat n => Order.succ^[n] x
  | Int.negSucc n => Order.pred^[n + 1] x

/-- Definitional characterization of `Order.succInt`. -/
theorem succInt_def {α : Type*} [Preorder α] [SuccOrder α] [PredOrder α] (m : ℤ) (x : α) :
    succInt m x = match m with
      | Int.ofNat n => Order.succ^[n] x
      | Int.negSucc n => Order.pred^[n + 1] x := rfl

/-- Evaluating `Order.succInt` at `0` fixes `x`. -/
@[simp, grind =] theorem succInt_zero {α : Type*} [Preorder α] [SuccOrder α] [PredOrder α]
    (x : α) : succInt 0 x = x := rfl

/-- Evaluating `Order.succInt` at `1` computes `Order.succ x`. -/
@[simp, grind =] theorem succInt_one {α : Type*} [Preorder α] [SuccOrder α] [PredOrder α]
    (x : α) : succInt 1 x = Order.succ x := rfl

/-- Evaluating `Order.succInt` at `-1` computes `Order.pred x`. -/
@[simp, grind =] theorem succInt_neg_one {α : Type*} [Preorder α] [SuccOrder α] [PredOrder α]
    (x : α) : succInt (-1) x = Order.pred x := rfl

/-- Evaluating `Order.succInt` at `(n : ℤ)` yields `Order.succ^[n] x`. -/
@[simp, grind =] theorem succInt_natCast {α : Type*} [Preorder α] [SuccOrder α] [PredOrder α]
    (n : ℕ) (x : α) : succInt (n : ℤ) x = Order.succ^[n] x := rfl

/-- Evaluating `Order.succInt` at `-((n : ℤ) + 1)` yields `Order.pred^[n + 1] x`. -/
@[simp, grind =] theorem succInt_neg_natCast_succ {α : Type*} [Preorder α] [SuccOrder α]
    [PredOrder α] (n : ℕ) (x : α) : succInt (-((n : ℤ) + 1)) x = Order.pred^[n + 1] x := rfl

section Endless

variable {α : Type*} [LinearOrder α] [SuccOrder α] [PredOrder α] [NoMinOrder α] [NoMaxOrder α]

/-- In an endless discrete linear order, `succInt m x` realizes `SuccPowRel m x`. -/
theorem succPowRel_succInt (m : ℤ) (x : α) : SuccPowRel m x (succInt m x) := by
  cases m with
  | ofNat n =>
    induction n generalizing x with
    | zero => exact (succPowRel_zero x x).mpr rfl
    | succ n ih =>
      change SuccPowRel ((n + 1 : ℕ) : ℤ) x (Order.succ^[n + 1] x)
      rw [Function.iterate_succ_apply']
      exact (succPowRel_natCast_succ n x _).mpr ⟨Order.succ^[n] x, ih x, covBy_succ _⟩
  | negSucc n =>
    induction n generalizing x with
    | zero => exact (succPowRel_neg_one x (Order.pred x)).mpr (pred_covBy x)
    | succ k ih =>
      change SuccPowRel ((k + 2 : ℕ) : ℤ) (Order.pred^[k + 2] x) x
      rw [Function.iterate_succ_apply', succPowRel_natCast_succ_left]
      exact ⟨Order.pred^[k + 1] x, pred_covBy _, ih x⟩

/-- In an endless discrete linear order, `SuccPowRel m x y ↔ succInt m x = y`. -/
theorem succPowRel_iff_succInt {m : ℤ} {x y : α} : SuccPowRel m x y ↔ succInt m x = y :=
  ⟨fun h ↦ (succPowRel_succInt m x).unique h, fun h ↦ h ▸ succPowRel_succInt m x⟩

/-- In an endless discrete linear order, `succInt` agrees everywhere with `succPow`. -/
theorem succInt_eq_succPow (m : ℤ) (x : α) : succInt m x = succPow m x :=
  (succPow_eq_of_succPowRel (succPowRel_succInt m x)).symm

/-- Additive `ℤ`-action law for `Order.succInt`. -/
theorem succInt_add (m k : ℤ) (x : α) : succInt (m + k) x = succInt k (succInt m x) :=
  succPowRel_iff_succInt.mp (succPowRel_add (succPowRel_succInt m x) (succPowRel_succInt k _))

/-- Left inverse law for the `ℤ`-action `Order.succInt`. -/
@[simp, grind =] theorem succInt_neg_succInt (m : ℤ) (x : α) :
    succInt (-m) (succInt m x) = x := by rw [← succInt_add, add_neg_cancel, succInt_zero]

/-- Right inverse law for the `ℤ`-action `Order.succInt`. -/
@[simp, grind =] theorem succInt_succInt_neg (m : ℤ) (x : α) :
    succInt m (succInt (-m) x) = x := by rw [← succInt_add, neg_add_cancel, succInt_zero]

/-- Strict monotonicity of `m ↦ succInt m x`. -/
theorem succInt_lt_succInt_iff (m₁ m₂ : ℤ) (x : α) : succInt m₁ x < succInt m₂ x ↔ m₁ < m₂ :=
  succPowRel_lt_iff (succPowRel_succInt m₁ x) (succPowRel_succInt m₂ x)

/-- Strict monotonicity of `x ↦ succInt m x` for each `m : ℤ`. -/
theorem succInt_strictMono (m : ℤ) : StrictMono (succInt m : α → α) :=
  fun x₁ x₂ h ↦ (succPowRel_lt_of_lt (succPowRel_succInt m x₁) (succPowRel_succInt m x₂)).mpr h

/-- Each `m : ℤ` induces an order automorphism `succIntOrderIso m : α ≃o α`. -/
def succIntOrderIso (m : ℤ) : α ≃o α where
  toFun := succInt m
  invFun := succInt (-m)
  left_inv := succInt_neg_succInt m
  right_inv := succInt_succInt_neg m
  map_rel_iff' := (succInt_strictMono m).le_iff_le

/-- Evaluating `Order.succIntOrderIso m` at `x`. -/
@[simp, grind =] theorem succIntOrderIso_apply (m : ℤ) (x : α) :
    succIntOrderIso m x = succInt m x := rfl

/-- Evaluating `(Order.succIntOrderIso m).symm` at `x`. -/
@[simp, grind =] theorem succIntOrderIso_symm_apply (m : ℤ) (x : α) :
    (succIntOrderIso m).symm x = succInt (-m) x := rfl

end Endless

end SuccInt
end SuccPow
end Order

namespace OrderIso

open Order

private lemma orderIso_succNatRel_iff {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β) :
    ∀ (n : ℕ) (x y : α), SuccPowRel (n : ℤ) (e x) (e y) ↔ SuccPowRel (n : ℤ) x y
  | 0, x, y => by simp
  | n + 1, x, y => ⟨fun ⟨w, hxw, hwy⟩ ↦ let ⟨z, hz⟩ := e.surjective w
      ⟨z, (orderIso_succNatRel_iff e n x z).mp (hz ▸ hxw),
        (apply_covBy_apply_iff e).mp (hz ▸ hwy)⟩,
    fun ⟨z, hxz, hzy⟩ ↦
      ⟨e z, (orderIso_succNatRel_iff e n x z).mpr hxz, (apply_covBy_apply_iff e).mpr hzy⟩⟩

/-- Order isomorphisms preserve and reflect `Order.SuccPowRel`. -/
@[simp, grind =] theorem succPowRel_iff {α β : Type*} [Preorder α] [Preorder β]
    (e : α ≃o β) (m : ℤ) (x y : α) : SuccPowRel m (e x) (e y) ↔ SuccPowRel m x y := by
  cases m with
  | ofNat n => exact orderIso_succNatRel_iff e n x y
  | negSucc n => exact orderIso_succNatRel_iff e (n + 1) y x

/-- Order isomorphisms preserve and reflect `Order.SuccPowDom`. -/
@[grind =] theorem succPowDom_iff {α β : Type*} [Preorder α] [Preorder β]
    (e : α ≃o β) (m : ℤ) (x : α) : SuccPowDom m (e x) ↔ SuccPowDom m x := by
  simp only [Order.succPowDom_iff]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ⟨e y, (e.succPowRel_iff m x y).mpr hy⟩⟩
  obtain ⟨y', rfl⟩ := e.surjective y; exact ⟨y', (e.succPowRel_iff m x y').mp hy⟩

/-- Order isomorphisms commute with `Order.succPow` everywhere on linear orders. -/
theorem map_succPow {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) (m : ℤ) (x : α) : e (succPow m x) = succPow m (e x) := by
  by_cases h : SuccPowDom m x
  · exact (succPow_eq_of_succPowRel
      ((e.succPowRel_iff m x (succPow m x)).mpr (succPowRel_succPow h))).symm
  · have h' : ¬ SuccPowDom m (e x) := by rwa [e.succPowDom_iff]
    rw [succPow_of_not_dom h, succPow_of_not_dom h']

/-- Order isomorphisms commute with `Order.succInt`. -/
theorem map_succInt {α β : Type*} [PartialOrder α] [PartialOrder β]
    [SuccOrder α] [PredOrder α] [SuccOrder β] [PredOrder β]
    (e : α ≃o β) (m : ℤ) (x : α) : e (succInt m x) = succInt m (e x) := by
  cases m with
  | ofNat n =>
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      change e (Order.succ^[n + 1] x) = Order.succ^[n + 1] (e x)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e.map_succ]
      exact congrArg Order.succ (ih x)
  | negSucc n =>
    induction n generalizing x with
    | zero => exact e.map_pred x
    | succ k ih =>
      have ih' : e (Order.pred^[k + 1] x) = Order.pred^[k + 1] (e x) := ih x
      change e (Order.pred^[k + 2] x) = Order.pred^[k + 2] (e x)
      rw [Function.iterate_succ_apply' Order.pred (k + 1) x,
        Function.iterate_succ_apply' Order.pred (k + 1) (e x), e.map_pred, ih']

end OrderIso

namespace Order

section FiniteIntervalBridge

/-- Any pair linked by `Order.SuccPowRel m x y` has finite interval in `Set.univ`. -/
theorem finiteIntervalRel_univ_of_succPowRel {α : Type*} [LinearOrder α] {x y : α}
    (h : ∃ m : ℤ, SuccPowRel m x y) : FiniteIntervalRel (Set.univ : Set α) x y := by
  suffices hnat : ∀ (n : ℕ) (a b : α), SuccPowRel (n : ℤ) a b → (Set.Icc a b).Finite by
    rcases h with ⟨m, hm⟩
    cases m with
    | ofNat n =>
      rw [finiteIntervalRel_iff, Set.inter_univ, Set.uIcc_of_le (by
        rcases n with _ | k
        · exact ((succPowRel_zero x y).mp hm).le
        · exact (succPowRel_lt_of_pos (Int.natCast_pos.mpr (Nat.succ_pos k)) hm).le)]
      exact hnat n x y hm
    | negSucc n =>
      have hm' : SuccPowRel ((n + 1 : ℕ) : ℤ) y x := hm
      rw [finiteIntervalRel_iff, Set.inter_univ, Set.uIcc_comm, Set.uIcc_of_le
        (succPowRel_lt_of_pos (Int.natCast_pos.mpr (Nat.succ_pos n)) hm').le]
      exact hnat (n + 1) y x hm'
  intro n; induction n with
  | zero => intro a b hab; rw [Nat.cast_zero, succPowRel_zero] at hab; subst hab; simp
  | succ n ih =>
    rintro a b ⟨z, haz, hzb⟩
    refine ((ih a z haz).insert b).subset fun u hu ↦ ?_
    rcases hu.2.eq_or_lt with rfl | hub
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨hu.1, hzb.le_of_lt hub⟩

/-- In a linearly ordered `SuccOrder`, `FiniteIntervalRel Set.univ x y` holds iff
`SuccPowRel m x y` holds for some `m : ℤ`. -/
theorem finiteIntervalRel_univ_iff_exists_succPowRel {α : Type*} [LinearOrder α] [SuccOrder α]
    {x y : α} : FiniteIntervalRel (Set.univ : Set α) x y ↔ ∃ m : ℤ, SuccPowRel m x y := by
  refine ⟨fun hfin ↦ ?_, finiteIntervalRel_univ_of_succPowRel⟩
  suffices hle : ∀ (N : ℕ) (a b : α), a ≤ b →
      ∀ h : (Set.Icc a b).Finite, h.toFinset.card ≤ N → ∃ n : ℕ, SuccPowRel (n : ℤ) a b by
    rcases le_total x y with hxy | hyx
    · have hIcc : (Set.Icc x y).Finite := by
        simpa [finiteIntervalRel_iff, Set.uIcc_of_le hxy] using hfin
      obtain ⟨n, hn⟩ := hle hIcc.toFinset.card x y hxy hIcc le_rfl; exact ⟨n, hn⟩
    · have hIcc : (Set.Icc y x).Finite := by
        simpa [finiteIntervalRel_iff, Set.uIcc_of_le hyx] using finiteIntervalRel_comm.mp hfin
      obtain ⟨n, hn⟩ := hle hIcc.toFinset.card y x hyx hIcc le_rfl
      exact ⟨-(n : ℤ), (succPowRel_neg_iff (n : ℤ) y x).mpr hn⟩
  intro N; induction N with
  | zero =>
    intro a b hab hIcc hcard
    have hpos : 0 < hIcc.toFinset.card :=
      Finset.card_pos.mpr ⟨a, hIcc.mem_toFinset.mpr ⟨le_rfl, hab⟩⟩
    omega
  | succ N ih =>
    intro a b hab hIcc hcard
    rcases hab.eq_or_lt with rfl | hlt
    · exact ⟨0, by simp⟩
    · have hmax : ¬ IsMax a := not_isMax_of_lt hlt
      have hIcc' : (Set.Icc (Order.succ a) b).Finite :=
        hIcc.subset (Set.Icc_subset_Icc_left (le_succ a))
      have hssub : hIcc'.toFinset ⊂ hIcc.toFinset := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨a, hIcc.mem_toFinset.mpr ⟨le_rfl, hab⟩, fun ha ↦
            (lt_succ_of_not_isMax hmax).not_ge (hIcc'.mem_toFinset.mp ha).1⟩
        · exact fun u hu ↦ hIcc.mem_toFinset.mpr
            ⟨(le_succ a).trans (hIcc'.mem_toFinset.mp hu).1, (hIcc'.mem_toFinset.mp hu).2⟩
      obtain ⟨n, hn⟩ := ih (Order.succ a) b (succ_le_of_lt hlt) hIcc'
        (Nat.le_of_lt_succ ((Finset.card_lt_card hssub).trans_le hcard))
      exact ⟨1 + n, succPowRel_natCast_add 1 n
        ((succPowRel_one _ _).mpr (covBy_succ_of_not_isMax hmax)) hn⟩

end FiniteIntervalBridge

section DiscreteSkeleton

/-- The discrete condensation of a linear order `α`, defined as the quotient of `α` by
`PaperLib.Order.finiteIntervalSetoid (Set.univ : Set α)`. -/
def DiscreteSkeleton (α : Type*) [LinearOrder α] : Type _ :=
  Quotient (finiteIntervalSetoid (Set.univ : Set α))

namespace DiscreteSkeleton

variable {α : Type*} [LinearOrder α]

/-- Canonical quotient projection from `α` onto `Order.DiscreteSkeleton α`. -/
def mk (a : α) : DiscreteSkeleton α :=
  Quotient.mk (finiteIntervalSetoid (Set.univ : Set α)) ⟨a, trivial⟩

/-- `Order.DiscreteSkeleton.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk : α → DiscreteSkeleton α) := fun c ↦
  Quotient.inductionOn c fun x ↦ ⟨x.1, rfl⟩

/-- Equality in `Order.DiscreteSkeleton α` is `PaperLib.Order.FiniteIntervalRel Set.univ`. -/
@[simp, grind =] theorem mk_eq_mk_iff {a b : α} :
    mk a = mk b ↔ FiniteIntervalRel (Set.univ : Set α) a b :=
  Quotient.eq (r := finiteIntervalSetoid (Set.univ : Set α))

/-- Eliminator for `Order.DiscreteSkeleton α` reducing statements to representatives `mk a`. -/
@[elab_as_elim] theorem inductionOn {motive : DiscreteSkeleton α → Prop}
    (c : DiscreteSkeleton α) (h : ∀ a : α, motive (mk a)) : motive c :=
  Quotient.inductionOn c fun x ↦ h x.1

/-- The `Set.univ`-block in `α` corresponding to `c : Order.DiscreteSkeleton α`. -/
def block (c : DiscreteSkeleton α) : Set α :=
  Quotient.lift (fun x : ↥(Set.univ : Set α) ↦ dBlockOf (Set.univ : Set α) x.1)
    (fun _ _ h ↦ (dBlockOf_eq_of_mem (mem_dBlockOf_iff.mpr ⟨trivial, h⟩)).symm) c

/-- Evaluating `block` on `Order.DiscreteSkeleton.mk a` yields
`PaperLib.Order.dBlockOf Set.univ a`. -/
@[simp, grind =] theorem block_mk (a : α) : (mk a).block = dBlockOf (Set.univ : Set α) a := rfl

/-- Every class in `Order.DiscreteSkeleton α` corresponds to a `Set.univ`-block. -/
theorem isDBlock_block (c : DiscreteSkeleton α) : IsDBlock (Set.univ : Set α) c.block := by
  induction c using DiscreteSkeleton.inductionOn with
  | h a => exact isDBlock_dBlockOf (Set.mem_univ a)

/-- An element `a : α` belongs to `c.block` if and only if `DiscreteSkeleton.mk a = c`. -/
@[simp, grind =] theorem mem_block_iff {a : α} {c : DiscreteSkeleton α} :
    a ∈ c.block ↔ mk a = c := by
  induction c using DiscreteSkeleton.inductionOn with
  | h b =>
    rw [block_mk, mem_dBlockOf_iff, mk_eq_mk_iff]
    simp only [Set.mem_univ, true_and, finiteIntervalRel_comm]

/-- Distinct skeleton classes have distinct blocks. -/
theorem block_inj {c₁ c₂ : DiscreteSkeleton α} : c₁.block = c₂.block ↔ c₁ = c₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  induction c₁ using DiscreteSkeleton.inductionOn with
  | h a =>
    have ha : a ∈ c₂.block := by rw [← heq]; exact mem_block_iff.mpr rfl
    exact mem_block_iff.mp ha

/-- Induced linear order on `Order.DiscreteSkeleton α` ordering distinct blocks elementwise. -/
noncomputable instance instLinearOrder : LinearOrder (DiscreteSkeleton α) where
  le c₁ c₂ := c₁ = c₂ ∨ ∀ x ∈ c₁.block, ∀ y ∈ c₂.block, x < y
  lt c₁ c₂ := ∀ x ∈ c₁.block, ∀ y ∈ c₂.block, x < y
  le_refl c := Or.inl rfl
  le_trans c₁ c₂ c₃ h₁₂ h₂₃ := by
    rcases h₁₂ with rfl | h₁₂
    · exact h₂₃
    · rcases h₂₃ with rfl | h₂₃
      · exact Or.inr h₁₂
      · refine Or.inr fun x hx z hz ↦ ?_
        rcases (isDBlock_block c₂).nonempty with ⟨y, hy⟩
        exact (h₁₂ x hx y hy).trans (h₂₃ y hy z hz)
  le_antisymm c₁ c₂ h₁₂ h₂₁ := by
    rcases h₁₂ with rfl | h₁₂
    · rfl
    · rcases h₂₁ with rfl | h₂₁
      · rfl
      · rcases (isDBlock_block c₁).nonempty with ⟨x, hx⟩
        rcases (isDBlock_block c₂).nonempty with ⟨y, hy⟩
        exact absurd ((h₁₂ x hx y hy).trans (h₂₁ y hy x hx)) (lt_irrefl x)
  le_total c₁ c₂ := by
    by_cases heq : c₁ = c₂
    · exact Or.inl (Or.inl heq)
    · rcases (isDBlock_block c₁).lt_or_gt_of_ne (isDBlock_block c₂)
          (fun h ↦ heq (block_inj.mp h)) with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr fun y hy x hx ↦ h x hx y hy)
  lt_iff_le_not_ge := fun c₁ c₂ ↦ by
    refine ⟨fun h ↦ ⟨Or.inr h, ?_⟩, fun ⟨hle, hnge⟩ ↦ ?_⟩
    · rintro (heq | hge)
      · rcases (isDBlock_block c₁).nonempty with ⟨x, hx⟩
        exact (lt_irrefl x) (h x hx x (heq ▸ hx))
      · rcases (isDBlock_block c₁).nonempty with ⟨x, hx⟩
        rcases (isDBlock_block c₂).nonempty with ⟨y, hy⟩
        exact (lt_irrefl x) ((h x hx y hy).trans (hge y hy x hx))
    · rcases hle with rfl | hlt
      · exact absurd (Or.inl rfl) hnge
      · exact hlt
  toDecidableLE := Classical.decRel _
  toDecidableLT := Classical.decRel _
  toDecidableEq := Classical.decEq _

instance instNonempty [Nonempty α] : Nonempty (DiscreteSkeleton α) := Nonempty.map mk inferInstance

instance instCountable [Countable α] : Countable (DiscreteSkeleton α) := mk_surjective.countable

/-- Order comparison of `Order.DiscreteSkeleton.mk a` and `Order.DiscreteSkeleton.mk b`. -/
@[simp, grind =] theorem mk_le_mk_iff {a b : α} :
    mk a ≤ mk b ↔ a ≤ b ∨ FiniteIntervalRel (Set.univ : Set α) a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · change mk a = mk b ∨ ∀ x ∈ (mk a).block, ∀ y ∈ (mk b).block, x < y at h
    rcases h with heq | hlt
    · exact Or.inr (mk_eq_mk_iff.mp heq)
    · exact Or.inl (hlt a (mem_block_iff.mpr rfl) b (mem_block_iff.mpr rfl)).le
  · change mk a = mk b ∨ ∀ x ∈ (mk a).block, ∀ y ∈ (mk b).block, x < y
    by_cases heq : mk a = mk b
    · exact Or.inl heq
    · rcases h with hab | hrel
      · rcases (isDBlock_block (mk a)).lt_or_gt_of_ne (isDBlock_block (mk b))
            (fun hb ↦ heq (block_inj.mp hb)) with hlt | hgt
        · exact Or.inr hlt
        · exact absurd (hgt a (mem_block_iff.mpr rfl) b (mem_block_iff.mpr rfl))
            (not_lt_of_ge hab)
      · exact absurd (mk_eq_mk_iff.mpr hrel) heq

/-- Strict order comparison of `Order.DiscreteSkeleton.mk a` and `Order.DiscreteSkeleton.mk b`. -/
@[simp, grind =] theorem mk_lt_mk_iff {a b : α} :
    mk a < mk b ↔ a < b ∧ ¬ FiniteIntervalRel (Set.univ : Set α) a b := by
  nth_rw 1 [lt_iff_le_not_ge]; rw [mk_le_mk_iff, mk_le_mk_iff]
  refine ⟨fun ⟨hle, hnge⟩ ↦ ?_, fun ⟨hlt, hnrel⟩ ↦ ?_⟩
  · have hnrel : ¬ FiniteIntervalRel (Set.univ : Set α) a b :=
      fun h ↦ hnge (Or.inr (finiteIntervalRel_comm.mp h))
    refine ⟨?_, hnrel⟩
    rcases hle with hab | hrel
    · exact lt_of_le_of_ne hab (fun heq ↦ hnrel (heq ▸ finiteIntervalRel_refl (Set.univ : Set α) a))
    · exact absurd hrel hnrel
  · refine ⟨Or.inl hlt.le, ?_⟩
    rintro (hba | hrel) <;> [exact hlt.not_ge hba; exact hnrel (finiteIntervalRel_comm.mp hrel)]

/-- `Order.DiscreteSkeleton.mk` is monotone. -/
theorem mk_mono : Monotone (mk : α → DiscreteSkeleton α) :=
  fun _ _ hab ↦ mk_le_mk_iff.mpr (Or.inl hab)

/-- Bundled monotone projection `α →o Order.DiscreteSkeleton α`. -/
def mkHom : α →o DiscreteSkeleton α where
  toFun := mk
  monotone' := mk_mono

/-- Evaluating `Order.DiscreteSkeleton.mkHom` at `a`. -/
@[simp, grind =] theorem mkHom_apply (a : α) : mkHom a = mk a := rfl

/-- Canonical order isomorphism identifying `{x : α // mk x = c}` with `↥c.block`. -/
def subtypeMkOrderIsoBlock (c : DiscreteSkeleton α) : {x : α // mk x = c} ≃o ↥c.block where
  toFun x := ⟨x.1, mem_block_iff.mpr x.2⟩
  invFun x := ⟨x.1, mem_block_iff.mp x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Evaluating `Order.DiscreteSkeleton.subtypeMkOrderIsoBlock c` at `x`. -/
@[simp, grind =] theorem subtypeMkOrderIsoBlock_apply (c : DiscreteSkeleton α)
    (x : {x : α // mk x = c}) : (subtypeMkOrderIsoBlock c x : α) = x.1 := rfl

/-- Evaluating `(Order.DiscreteSkeleton.subtypeMkOrderIsoBlock c).symm` at `x`. -/
@[simp, grind =] theorem subtypeMkOrderIsoBlock_symm_apply (c : DiscreteSkeleton α) (x : ↥c.block) :
    ((subtypeMkOrderIsoBlock c).symm x : α) = x.1 := rfl

end DiscreteSkeleton
end DiscreteSkeleton
end Order

namespace OrderIso

open Order

/-- An order isomorphism `e : α ≃o β` induces an order isomorphism on `Order.DiscreteSkeleton`. -/
def discreteSkeleton {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) : DiscreteSkeleton α ≃o DiscreteSkeleton β where
  toFun := Quotient.lift (fun x : ↥(_root_.Set.univ : Set α) ↦ DiscreteSkeleton.mk (e x.1))
    fun x₁ x₂ h ↦ DiscreteSkeleton.mk_eq_mk_iff.mpr (by
      have h1 := (finiteIntervalRel_orderIso_iff e _root_.Set.univ x₁.1 x₂.1).mpr h
      rwa [_root_.Set.image_univ, e.surjective.range_eq] at h1)
  invFun := Quotient.lift (fun y : ↥(_root_.Set.univ : Set β) ↦ DiscreteSkeleton.mk (e.symm y.1))
    fun y₁ y₂ h ↦ DiscreteSkeleton.mk_eq_mk_iff.mpr (by
      have h1 := (finiteIntervalRel_orderIso_iff e.symm _root_.Set.univ y₁.1 y₂.1).mpr h
      rwa [_root_.Set.image_univ, e.symm.surjective.range_eq] at h1)
  left_inv c := by
    induction c using DiscreteSkeleton.inductionOn with
    | h a => exact DiscreteSkeleton.mk_eq_mk_iff.mpr (by simp)
  right_inv c := by
    induction c using DiscreteSkeleton.inductionOn with
    | h b => exact DiscreteSkeleton.mk_eq_mk_iff.mpr (by simp)
  map_rel_iff' {c₁ c₂} := by
    induction c₁ using DiscreteSkeleton.inductionOn with
    | h a₁ => induction c₂ using DiscreteSkeleton.inductionOn with
      | h a₂ =>
        change DiscreteSkeleton.mk (e a₁) ≤ DiscreteSkeleton.mk (e a₂) ↔
          DiscreteSkeleton.mk a₁ ≤ DiscreteSkeleton.mk a₂
        simp only [DiscreteSkeleton.mk_le_mk_iff, e.le_iff_le]
        have hrel := finiteIntervalRel_orderIso_iff e (_root_.Set.univ : Set α) a₁ a₂
        rw [_root_.Set.image_univ, e.surjective.range_eq] at hrel
        exact or_congr_right hrel

/-- Evaluating `e.discreteSkeleton` at `DiscreteSkeleton.mk a`. -/
@[simp, grind =] theorem discreteSkeleton_apply_mk {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) (a : α) :
    e.discreteSkeleton (DiscreteSkeleton.mk a) = DiscreteSkeleton.mk (e a) := rfl

/-- Evaluating `e.discreteSkeleton.symm` at `DiscreteSkeleton.mk b`. -/
@[simp, grind =] theorem discreteSkeleton_symm_apply_mk {α β : Type*} [LinearOrder α]
    [LinearOrder β] (e : α ≃o β) (b : β) :
    e.discreteSkeleton.symm (DiscreteSkeleton.mk b) = DiscreteSkeleton.mk (e.symm b) := rfl

end OrderIso

namespace Order

section DiscreteSkeleton

/-- In an endless linear order with discrete order topology, every `Set.univ`-block is `≃o ℤ`. -/
theorem dBlockOf_univ_orderIso_int {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [DiscreteTopology α] [NoMinOrder α] [NoMaxOrder α] (a : α) :
    Nonempty (↥(dBlockOf (Set.univ : Set α) a) ≃o ℤ) := by
  have hB : IsDBlock (Set.univ : Set α) (dBlockOf Set.univ a) := isDBlock_dBlockOf (Set.mem_univ a)
  refine hB.orderIso_int_of_not_isLeast_not_isGreatest ?_ ?_
  · rintro ⟨m, hmB, hmle⟩
    obtain ⟨_, hbm⟩ := exists_lt m; obtain ⟨y, hycov⟩ := exists_covBy_lt hbm
    have hyB : y ∈ dBlockOf (Set.univ : Set α) a := by
      rw [hB.eq_dBlockOf hmB, mem_dBlockOf_iff]
      refine ⟨trivial, ?_⟩
      rw [finiteIntervalRel_iff, Set.inter_univ, Set.uIcc_comm, Set.uIcc_of_le hycov.le,
        hycov.Icc_eq]
      exact Set.toFinite _
    exact hycov.lt.not_ge (hmle hyB)
  · rintro ⟨M, hMB, hMge⟩
    obtain ⟨_, hMb⟩ := exists_gt M; obtain ⟨y, hycov⟩ := exists_covBy_of_lt hMb
    have hyB : y ∈ dBlockOf (Set.univ : Set α) a := by
      rw [hB.eq_dBlockOf hMB, mem_dBlockOf_iff]
      refine ⟨trivial, ?_⟩
      rw [finiteIntervalRel_iff, Set.inter_univ, Set.uIcc_of_le hycov.le, hycov.Icc_eq]
      exact Set.toFinite _
    exact hycov.lt.not_ge (hMge hyB)

/-- Every block of `Order.DiscreteSkeleton α` in a discrete endless linear order is `≃o ℤ`. -/
theorem DiscreteSkeleton.block_orderIso_int {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [DiscreteTopology α] [NoMinOrder α] [NoMaxOrder α]
    (c : DiscreteSkeleton α) : Nonempty (↥c.block ≃o ℤ) :=
  DiscreteSkeleton.inductionOn c fun a ↦ dBlockOf_univ_orderIso_int a

/-- Every endless linear order with discrete order topology is order-isomorphic to
`Order.DiscreteSkeleton α ×ₗ ℤ`. -/
theorem nonempty_orderIso_discreteSkeleton_prodLex_int {α : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [DiscreteTopology α] [NoMinOrder α] [NoMaxOrder α] :
    Nonempty (α ≃o (DiscreteSkeleton α ×ₗ ℤ)) := by
  have he : ∀ c : DiscreteSkeleton α,
      Nonempty ((DiscreteSkeleton.mkHom (α := α)).fiber c ≃o
        (fun _ : DiscreteSkeleton α ↦ ℤ) ((OrderIso.refl (DiscreteSkeleton α)) c)) := fun c ↦
    let ⟨eInt⟩ := c.block_orderIso_int
    ⟨((OrderIso.refl _ : (DiscreteSkeleton.mkHom (α := α)).fiber c ≃o
      {x : α // DiscreteSkeleton.mk x = c}).trans
        (DiscreteSkeleton.subtypeMkOrderIsoBlock c)).trans eInt⟩
  let eFib : ∀ c : DiscreteSkeleton α, (DiscreteSkeleton.mkHom (α := α)).fiber c ≃o ℤ :=
    fun c ↦ Classical.choice (he c)
  let eTotal := OrderHom.fiberSigmaOrderIso (DiscreteSkeleton.mkHom (α := α))
  let eCongr := OrderIso.sigmaLexCongr (β₂ := fun _ : DiscreteSkeleton α ↦ ℤ)
    (OrderIso.refl (DiscreteSkeleton α)) eFib
  exact ⟨(eTotal.trans eCongr).trans (OrderIso.sigmaLexProdLex (DiscreteSkeleton α) ℤ)⟩

/-- In `L ×ₗ ℤ`, two pairs have finite interval iff they share the same first coordinate. -/
theorem finiteIntervalRel_univ_prodLex_int_iff {L : Type*} [LinearOrder L]
    (a b : L) (i j : ℤ) :
    FiniteIntervalRel (Set.univ : Set (L ×ₗ ℤ)) (toLex (a, i)) (toLex (b, j)) ↔ a = b := by
  refine ⟨fun hfin ↦ ?_, fun hab ↦ ?_⟩
  · by_contra hne
    suffices hlt : ∀ a' b' : L, ∀ i' j' : ℤ, a' < b' →
        ¬ FiniteIntervalRel (Set.univ : Set (L ×ₗ ℤ)) (toLex (a', i')) (toLex (b', j')) by
      rcases lt_or_gt_of_ne hne with hab | hba
      · exact hlt a b i j hab hfin
      · exact hlt b a j i hba (finiteIntervalRel_comm.mp hfin)
    intro a' b' i' j' hab' hfin'
    rw [finiteIntervalRel_iff, Set.inter_univ,
      Set.uIcc_of_le ((Prod.Lex.toLex_lt_toLex.mpr (Or.inl hab')).le)] at hfin'
    let f : ℕ → L ×ₗ ℤ := fun n ↦ toLex (a', i' + (n : ℤ))
    have hinj : Function.Injective f := fun m n hmn ↦ by
      have h1 : i' + (m : ℤ) = i' + (n : ℤ) := congrArg (fun p ↦ (ofLex p).2) hmn; omega
    have hrange : Set.range f ⊆ Set.Icc (toLex (a', i')) (toLex (b', j')) := by
      rintro _ ⟨n, rfl⟩
      exact ⟨Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, by omega⟩),
        (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hab')).le⟩
    exact (Set.infinite_range_of_injective hinj) (hfin'.subset hrange)
  · subst hab; rw [finiteIntervalRel_iff, Set.inter_univ]
    have hsub : Set.uIcc (toLex (a, i)) (toLex (a, j)) ⊆
        (fun k : ℤ ↦ toLex (a, k)) '' Set.uIcc i j := by
      intro p hp
      induction p using Lex.rec with
      | h p =>
        rcases p with ⟨c, k⟩; rw [Set.mem_uIcc] at hp
        rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hca : c = a :=
            le_antisymm (Prod.Lex.monotone_fst _ _ h2) (Prod.Lex.monotone_fst _ _ h1)
          subst hca; simp only [Prod.Lex.toLex_le_toLex, lt_self_iff_false, true_and,
            false_or] at h1 h2
          exact ⟨k, Set.mem_uIcc.mpr (Or.inl ⟨h1, h2⟩), rfl⟩
        · have hca : c = a :=
            le_antisymm (Prod.Lex.monotone_fst _ _ h2) (Prod.Lex.monotone_fst _ _ h1)
          subst hca; simp only [Prod.Lex.toLex_le_toLex, lt_self_iff_false, true_and,
            false_or] at h1 h2
          exact ⟨k, Set.mem_uIcc.mpr (Or.inr ⟨h1, h2⟩), rfl⟩
    exact ((Set.finite_Icc (min i j) (max i j)).image _).subset hsub

/-- For any linear order `L`, `Order.DiscreteSkeleton (L ×ₗ ℤ) ≃o L`. -/
def discreteSkeletonProdLexInt (L : Type*) [LinearOrder L] :
    DiscreteSkeleton (L ×ₗ ℤ) ≃o L where
  toFun := Quotient.lift (fun p : ↥(Set.univ : Set (L ×ₗ ℤ)) ↦ (ofLex p.1).1)
    fun p q h ↦ (finiteIntervalRel_univ_prodLex_int_iff (ofLex p.1).1 (ofLex q.1).1
      (ofLex p.1).2 (ofLex q.1).2).mp h
  invFun a := DiscreteSkeleton.mk (toLex (a, (0 : ℤ)))
  left_inv c := DiscreteSkeleton.inductionOn c fun p ↦ Lex.rec (fun ⟨a, i⟩ ↦
    DiscreteSkeleton.mk_eq_mk_iff.mpr ((finiteIntervalRel_univ_prodLex_int_iff a a 0 i).mpr rfl)) p
  right_inv _ := rfl
  map_rel_iff' {c₁ c₂} := DiscreteSkeleton.inductionOn c₁ fun p₁ ↦
    DiscreteSkeleton.inductionOn c₂ fun p₂ ↦ Lex.rec (fun ⟨a₁, i₁⟩ ↦ Lex.rec (fun ⟨a₂, i₂⟩ ↦ by
      change a₁ ≤ a₂ ↔ DiscreteSkeleton.mk (toLex (a₁, i₁)) ≤ DiscreteSkeleton.mk (toLex (a₂, i₂))
      rw [DiscreteSkeleton.mk_le_mk_iff, finiteIntervalRel_univ_prodLex_int_iff,
        Prod.Lex.toLex_le_toLex]
      refine ⟨fun h ↦ h.eq_or_lt.elim Or.inr fun hlt ↦ Or.inl (Or.inl hlt), fun h ↦ ?_⟩
      rcases h with (hlt | ⟨heq, _⟩) | heq <;> [exact hlt.le; exact heq.le; exact heq.le]) p₂) p₁

/-- Evaluating `Order.discreteSkeletonProdLexInt L` at `DiscreteSkeleton.mk (toLex (a, i))`. -/
@[simp, grind =] theorem discreteSkeletonProdLexInt_apply_mk {L : Type*} [LinearOrder L]
    (a : L) (i : ℤ) : discreteSkeletonProdLexInt L (DiscreteSkeleton.mk (toLex (a, i))) = a := rfl

/-- Evaluating `(Order.discreteSkeletonProdLexInt L).symm` at `a`. -/
@[simp, grind =] theorem discreteSkeletonProdLexInt_symm_apply {L : Type*} [LinearOrder L]
    (a : L) : (discreteSkeletonProdLexInt L).symm a = DiscreteSkeleton.mk (toLex (a, (0 : ℤ))) :=
  rfl

end DiscreteSkeleton

section CantorFamily

/-- An element `x` of a preorder is a *left block anchor* if it has an immediate successor and no
immediate predecessor. -/
def IsLeftBlockAnchor {α : Type*} [Preorder α] (x : α) : Prop := (¬ ∃ p, p ⋖ x) ∧ ∃ s, x ⋖ s

/-- Definitional formula for `Order.IsLeftBlockAnchor`. -/
theorem isLeftBlockAnchor_def {α : Type*} [Preorder α] (x : α) :
    IsLeftBlockAnchor x ↔ (¬ ∃ p, p ⋖ x) ∧ ∃ s, x ⋖ s := Iff.rfl

/-- Simplification equivalence for `Order.IsLeftBlockAnchor`. -/
@[simp, grind =] theorem isLeftBlockAnchor_iff {α : Type*} [Preorder α] (x : α) :
    IsLeftBlockAnchor x ↔ (¬ ∃ p, p ⋖ x) ∧ ∃ s, x ⋖ s := Iff.rfl

end CantorFamily
end Order

namespace OrderIso

open Order

/-- Order isomorphisms preserve and reflect left block anchors. -/
@[grind =] theorem isLeftBlockAnchor_iff {α β : Type*} [Preorder α] [Preorder β]
    (e : α ≃o β) (x : α) : IsLeftBlockAnchor (e x) ↔ IsLeftBlockAnchor x := by
  simp only [Order.isLeftBlockAnchor_iff]
  refine ⟨fun ⟨hn, s, hs⟩ ↦ ?_, fun ⟨hn, s, hs⟩ ↦ ?_⟩
  · obtain ⟨s', rfl⟩ := e.surjective s
    exact ⟨fun ⟨p, hp⟩ ↦ hn ⟨e p, (apply_covBy_apply_iff e).mpr hp⟩,
      s', (apply_covBy_apply_iff e).mp hs⟩
  · refine ⟨fun ⟨p, hp⟩ ↦ ?_, e s, (apply_covBy_apply_iff e).mpr hs⟩
    obtain ⟨p', rfl⟩ := e.surjective p; exact hn ⟨p', (apply_covBy_apply_iff e).mp hp⟩

end OrderIso

namespace Order

section CantorFamily

/-- The `CantorSkeleton z` associated to `z : ℕ → Bool`: a countable `ℕ`-indexed lexicographic sum
alternating rigid finite blocks of length `2` (`z n = true`) or `3` (`z n = false`) with `ℚ`. -/
def CantorSkeleton (z : ℕ → Bool) : Type := Σₗ n : ℕ, Fin (if z n then 2 else 3) ⊕ₗ ℚ

namespace CantorSkeleton

instance instLinearOrder (z : ℕ → Bool) : LinearOrder (CantorSkeleton z) :=
  inferInstanceAs (LinearOrder (Σₗ n : ℕ, Fin (if z n then 2 else 3) ⊕ₗ ℚ))

instance instNonempty (z : ℕ → Bool) : Nonempty (CantorSkeleton z) := ⟨toLex ⟨0, toLex (Sum.inl 0)⟩⟩

instance instCountable (z : ℕ → Bool) : Countable (CantorSkeleton z) :=
  Countable.of_equiv _ (ofLex.trans (Equiv.sigmaCongrRight fun _ ↦ ofLex)).symm

/-- Embeds a finite-block element `i` in block `n` into `Order.CantorSkeleton z`. -/
def finMk (z : ℕ → Bool) (n : ℕ) (i : Fin (if z n then 2 else 3)) : CantorSkeleton z :=
  toLex ⟨n, toLex (Sum.inl i)⟩

/-- Embeds a rational `q : ℚ` in block `n` into `Order.CantorSkeleton z`. -/
def ratMk (z : ℕ → Bool) (n : ℕ) (q : ℚ) : CantorSkeleton z := toLex ⟨n, toLex (Sum.inr q)⟩

/-- The `n`-th left block anchor `0` in `Fin (if z n then 2 else 3)`. -/
def anchor (z : ℕ → Bool) (n : ℕ) : CantorSkeleton z := finMk z n 0

/-- Same-block comparison of finite elements in `Order.CantorSkeleton z`. -/
@[simp, grind =] theorem finMk_lt_finMk_same_iff {z : ℕ → Bool} {n : ℕ}
    {i j : Fin (if z n then 2 else 3)} : finMk z n i < finMk z n j ↔ i < j := by
  change (toLex ⟨n, toLex (Sum.inl i)⟩ :
    Σₗ k : ℕ, Fin (if z k then 2 else 3) ⊕ₗ ℚ) < toLex ⟨n, toLex (Sum.inl j)⟩ ↔ i < j
  rw [Sigma.Lex.lt_def]
  exact ⟨fun h ↦ h.elim (fun hlt ↦ absurd hlt (lt_irrefl _)) fun ⟨_, hlt⟩ ↦
    Sum.Lex.inl_lt_inl_iff.mp hlt, fun hij ↦ Or.inr ⟨rfl, Sum.Lex.inl_lt_inl_iff.mpr hij⟩⟩

/-- Same-block comparison of rational elements in `Order.CantorSkeleton z`. -/
@[simp, grind =] theorem ratMk_lt_ratMk_same_iff {z : ℕ → Bool} {n : ℕ} {q₁ q₂ : ℚ} :
    ratMk z n q₁ < ratMk z n q₂ ↔ q₁ < q₂ := by
  change (toLex ⟨n, toLex (Sum.inr q₁)⟩ :
    Σₗ k : ℕ, Fin (if z k then 2 else 3) ⊕ₗ ℚ) < toLex ⟨n, toLex (Sum.inr q₂)⟩ ↔ q₁ < q₂
  rw [Sigma.Lex.lt_def]
  exact ⟨fun h ↦ h.elim (fun hlt ↦ absurd hlt (lt_irrefl _)) fun ⟨_, hlt⟩ ↦
    Sum.Lex.inr_lt_inr_iff.mp hlt, fun hq ↦ Or.inr ⟨rfl, Sum.Lex.inr_lt_inr_iff.mpr hq⟩⟩

/-- In block `n`, every finite element lies strictly below every rational element. -/
@[simp] theorem finMk_lt_ratMk_same {z : ℕ → Bool} {n : ℕ}
    (i : Fin (if z n then 2 else 3)) (q : ℚ) : finMk z n i < ratMk z n q :=
  Sigma.Lex.right _ _ (Sum.Lex.inl_lt_inr i q)

/-- Strict comparison of anchors in `Order.CantorSkeleton z` agrees with `<` on `ℕ`. -/
@[simp, grind =] theorem anchor_lt_anchor_iff {z : ℕ → Bool} {m n : ℕ} :
    anchor z m < anchor z n ↔ m < n := by
  refine ⟨fun h ↦ ?_, fun hmn ↦ Sigma.Lex.left _ _ hmn⟩
  rcases Sigma.Lex.lt_def.mp h with hlt | ⟨heq, hlt⟩
  · exact hlt
  · change m = n at heq; subst heq; exact absurd hlt (lt_irrefl _)

/-- Order comparison of anchors in `Order.CantorSkeleton z` agrees with `≤` on `ℕ`. -/
@[simp, grind =] theorem anchor_le_anchor_iff {z : ℕ → Bool} {m n : ℕ} :
    anchor z m ≤ anchor z n ↔ m ≤ n := by simp only [← not_lt, anchor_lt_anchor_iff]

private lemma not_covBy_ratMk_left (z : ℕ → Bool) (n : ℕ) (q : ℚ) (y : CantorSkeleton z) :
    ¬ (ratMk z n q ⋖ y) := fun hcov ↦ by
  induction y using Lex.rec with
  | h p =>
    obtain ⟨k, u⟩ := p
    rcases Sigma.Lex.lt_def.mp hcov.lt with hlt | ⟨heq, hlt⟩
    · exact hcov.2 (ratMk_lt_ratMk_same_iff.mpr (lt_add_one q)) (Sigma.Lex.left _ _ hlt)
    · change n = k at heq; subst heq
      induction u using Lex.rec with
      | h u =>
        rcases u with _ | q₂
        · exact absurd hlt Sum.Lex.not_inr_lt_inl
        · have hq : q < q₂ := Sum.Lex.inr_lt_inr_iff.mp hlt
          exact hcov.2 (ratMk_lt_ratMk_same_iff.mpr (left_lt_add_div_two.mpr hq))
            (ratMk_lt_ratMk_same_iff.mpr (add_div_two_lt_right.mpr hq))

private lemma not_covBy_finMk_zero (z : ℕ → Bool) (n : ℕ) (p : CantorSkeleton z) :
    ¬ (p ⋖ finMk z n 0) := fun hcov ↦ by
  induction p using Lex.rec with
  | h p =>
    obtain ⟨m, u⟩ := p
    rcases Sigma.Lex.lt_def.mp hcov.lt with hmn | ⟨heq, hsum⟩
    · induction u using Lex.rec with
      | h u =>
        rcases u with j | q
        · exact hcov.2 (Sigma.Lex.right _ _ (Sum.Lex.inl_lt_inr j 0)) (Sigma.Lex.left _ _ hmn)
        · exact hcov.2 (ratMk_lt_ratMk_same_iff.mpr (lt_add_one q)) (Sigma.Lex.left _ _ hmn)
    · change m = n at heq; subst heq
      induction u using Lex.rec with
      | h u =>
        rcases u with j | _
        · exact Fin.not_lt_zero j (Sum.Lex.inl_lt_inl_iff.mp hsum)
        · exact Sum.Lex.not_inr_lt_inl hsum

private lemma covBy_finMk_succ {z : ℕ → Bool} {n : ℕ} {i j : Fin (if z n then 2 else 3)}
    (hij : i.1 + 1 = j.1) : finMk z n i ⋖ finMk z n j := by
  refine ⟨finMk_lt_finMk_same_iff.mpr (Fin.lt_def.mpr (by omega)), fun w h₁ h₂ ↦ ?_⟩
  induction w using Lex.rec with
  | h w =>
    obtain ⟨m, u⟩ := w
    rcases Sigma.Lex.lt_def.mp h₁ with hlt₁ | ⟨heq₁, hsum₁⟩
    · rcases Sigma.Lex.lt_def.mp h₂ with hlt₂ | ⟨heq₂, _⟩
      · exact absurd (hlt₁.trans hlt₂) (lt_irrefl _)
      · change n < m at hlt₁; change m = n at heq₂; omega
    · change n = m at heq₁; subst heq₁
      rcases Sigma.Lex.lt_def.mp h₂ with hlt₂ | ⟨_, hsum₂⟩
      · exact (lt_irrefl n) hlt₂
      · induction u using Lex.rec with
        | h u =>
          rcases u with t | _
          · have hti : i.1 < t.1 := Fin.lt_def.mp (Sum.Lex.inl_lt_inl_iff.mp hsum₁)
            have htj : t.1 < j.1 := Fin.lt_def.mp (Sum.Lex.inl_lt_inl_iff.mp hsum₂)
            omega
          · exact Sum.Lex.not_inr_lt_inl hsum₂

private lemma not_covBy_finMk_last {z : ℕ → Bool} {n : ℕ} {i : Fin (if z n then 2 else 3)}
    (hlast : i.1 + 1 = if z n then 2 else 3) (y : CantorSkeleton z) :
    ¬ (finMk z n i ⋖ y) := fun hcov ↦ by
  induction y using Lex.rec with
  | h y =>
    obtain ⟨m, u⟩ := y
    rcases Sigma.Lex.lt_def.mp hcov.lt with hmn | ⟨heq, hsum⟩
    · exact hcov.2 (finMk_lt_ratMk_same i 0) (Sigma.Lex.left _ _ hmn)
    · change n = m at heq; subst heq
      induction u using Lex.rec with
      | h u =>
        rcases u with j | q
        · have hij : i.1 < j.1 := Fin.lt_def.mp (Sum.Lex.inl_lt_inl_iff.mp hsum); omega
        · exact hcov.2 (finMk_lt_ratMk_same i (q - 1))
            (ratMk_lt_ratMk_same_iff.mpr (sub_one_lt q))

/-- In `Order.CantorSkeleton z`, `IsLeftBlockAnchor x ↔ ∃ n, x = anchor z n`. -/
theorem isLeftBlockAnchor_iff {z : ℕ → Bool} (x : CantorSkeleton z) :
    IsLeftBlockAnchor x ↔ ∃ n : ℕ, x = anchor z n := by
  refine ⟨fun ⟨hnopred, s, hs⟩ ↦ ?_, ?_⟩
  · induction x using Lex.rec with
    | h x =>
      obtain ⟨n, u⟩ := x
      induction u using Lex.rec with
      | h u =>
        rcases u with i | q
        · by_cases hi : i.1 = 0
          · exact ⟨n, congrArg (finMk z n) (Fin.ext hi)⟩
          · let i' : Fin (if z n then 2 else 3) := ⟨i.1 - 1, by omega⟩
            exact absurd ⟨finMk z n i', covBy_finMk_succ (by dsimp [i']; omega)⟩ hnopred
        · exact absurd hs (not_covBy_ratMk_left z n q s)
  · rintro ⟨n, rfl⟩
    refine ⟨fun ⟨p, hp⟩ ↦ not_covBy_finMk_zero z n p hp,
      finMk z n ⟨1, by cases z n <;> simp⟩, covBy_finMk_succ rfl⟩

/-- Canonical order isomorphism identifying `ℕ` with left block anchors of `CantorSkeleton z`. -/
noncomputable def anchorOrderIso (z : ℕ → Bool) :
    ℕ ≃o {x : CantorSkeleton z // IsLeftBlockAnchor x} where
  toFun n := ⟨anchor z n, (isLeftBlockAnchor_iff (anchor z n)).mpr ⟨n, rfl⟩⟩
  invFun x := Classical.choose ((isLeftBlockAnchor_iff x.1).mp x.2)
  left_inv n := by
    have heq : anchor z (Classical.choose ((isLeftBlockAnchor_iff (anchor z n)).mp
        ((isLeftBlockAnchor_iff (anchor z n)).mpr ⟨n, rfl⟩))) = anchor z n :=
      (Classical.choose_spec ((isLeftBlockAnchor_iff (anchor z n)).mp
        ((isLeftBlockAnchor_iff (anchor z n)).mpr ⟨n, rfl⟩))).symm
    exact le_antisymm (anchor_le_anchor_iff.mp heq.le) (anchor_le_anchor_iff.mp heq.symm.le)
  right_inv x := Subtype.ext (Classical.choose_spec ((isLeftBlockAnchor_iff x.1).mp x.2)).symm
  map_rel_iff' := anchor_le_anchor_iff

/-- Evaluating `Order.CantorSkeleton.anchorOrderIso z` at `n`. -/
@[simp, grind =] theorem anchorOrderIso_apply_coe (z : ℕ → Bool) (n : ℕ) :
    (anchorOrderIso z n : CantorSkeleton z) = anchor z n := rfl

/-- Evaluating `(Order.CantorSkeleton.anchorOrderIso z).symm` at `anchor z n`. -/
@[simp, grind =] theorem anchorOrderIso_symm_apply_anchor (z : ℕ → Bool) (n : ℕ)
    (h : IsLeftBlockAnchor (anchor z n)) : (anchorOrderIso z).symm ⟨anchor z n, h⟩ = n :=
  (anchorOrderIso z).left_inv n

/-- At the `n`-th anchor of `Order.CantorSkeleton z`, `SuccPowDom 2` holds iff `z n = false`. -/
theorem succPowDom_two_anchor_iff (z : ℕ → Bool) (n : ℕ) :
    SuccPowDom 2 (anchor z n) ↔ z n = false := by
  let oneFin : Fin (if z n then 2 else 3) := ⟨1, by cases z n <;> simp⟩
  have hcov01 : anchor z n ⋖ finMk z n oneFin := covBy_finMk_succ rfl
  rw [succPowDom_iff]
  change (∃ y, SuccPowRel ((1 + 1 : ℕ) : ℤ) (anchor z n) y) ↔ z n = false
  simp only [succPowRel_natCast_succ, Nat.cast_one, succPowRel_one]
  refine ⟨fun ⟨y, w, hnw, hwy⟩ ↦ ?_, fun hfalse ↦ ?_⟩
  · have hweq : w = finMk z n oneFin := hnw.unique_right hcov01; subst hweq
    cases hz : z n
    · rfl
    · exact absurd hwy (not_covBy_finMk_last (by dsimp [oneFin]; simp [hz]) y)
  · exact ⟨finMk z n ⟨2, by simp [hfalse]⟩, finMk z n oneFin, hcov01, covBy_finMk_succ rfl⟩

end CantorSkeleton

/-- Two `Order.CantorSkeleton` orders are order-isomorphic iff their binary sequences match. -/
theorem cantorSkeleton_nonempty_orderIso_iff {z₁ z₂ : ℕ → Bool} :
    Nonempty (CantorSkeleton z₁ ≃o CantorSkeleton z₂) ↔ z₁ = z₂ := by
  refine ⟨fun ⟨e⟩ ↦ funext fun n ↦ ?_, fun h ↦ h ▸ ⟨OrderIso.refl _⟩⟩
  let eAnc : {x : CantorSkeleton z₁ // IsLeftBlockAnchor x} ≃o
      {y : CantorSkeleton z₂ // IsLeftBlockAnchor y} :=
    { toFun := fun x ↦ ⟨e x.1, (e.isLeftBlockAnchor_iff x.1).mpr x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, (e.symm.isLeftBlockAnchor_iff y.1).mpr y.2⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := fun {_ _} ↦ e.le_iff_le }
  let eNat : ℕ ≃o ℕ :=
    (CantorSkeleton.anchorOrderIso z₁).trans (eAnc.trans (CantorSkeleton.anchorOrderIso z₂).symm)
  have hval : (eNat n) = n :=
    congrArg (fun f : ℕ ≃o ℕ ↦ f n) (Subsingleton.elim eNat (OrderIso.refl ℕ))
  have hAnc : e (CantorSkeleton.anchor z₁ n) = CantorSkeleton.anchor z₂ n := by
    simpa [eNat, eAnc] using congrArg
      (fun k : ℕ ↦ (CantorSkeleton.anchorOrderIso z₂ k : CantorSkeleton z₂)) hval
  have hdom : SuccPowDom 2 (CantorSkeleton.anchor z₁ n) ↔
      SuccPowDom 2 (CantorSkeleton.anchor z₂ n) := by rw [← hAnc, e.succPowDom_iff]
  rw [CantorSkeleton.succPowDom_two_anchor_iff, CantorSkeleton.succPowDom_two_anchor_iff] at hdom
  cases h₁ : z₁ n <;> cases h₂ : z₂ n <;> simp_all

/-- Explicit countable discrete endless linear order `Order.CantorDiscreteOrder z` obtained by
replacing each element of `Order.CantorSkeleton z` with a copy of `ℤ`. -/
def CantorDiscreteOrder (z : ℕ → Bool) : Type := CantorSkeleton z ×ₗ ℤ

namespace CantorDiscreteOrder

instance instLinearOrder (z : ℕ → Bool) : LinearOrder (CantorDiscreteOrder z) :=
  inferInstanceAs (LinearOrder (CantorSkeleton z ×ₗ ℤ))

/-- Canonical constructor mapping `(s, k)` to `Order.CantorDiscreteOrder z`. -/
def mk (z : ℕ → Bool) (s : CantorSkeleton z) (k : ℤ) : CantorDiscreteOrder z := toLex (s, k)

/-- Canonical order isomorphism identifying `Order.CantorDiscreteOrder z` with
`CantorSkeleton z ×ₗ ℤ`. -/
def toProdLex (z : ℕ → Bool) : CantorDiscreteOrder z ≃o CantorSkeleton z ×ₗ ℤ := OrderIso.refl _

instance instNonempty (z : ℕ → Bool) : Nonempty (CantorDiscreteOrder z) :=
  ⟨mk z (CantorSkeleton.anchor z 0) 0⟩

instance instCountable (z : ℕ → Bool) : Countable (CantorDiscreteOrder z) :=
  Countable.of_equiv _ (ofLex : CantorDiscreteOrder z ≃ CantorSkeleton z × ℤ).symm

instance instNoMinOrder (z : ℕ → Bool) : NoMinOrder (CantorDiscreteOrder z) :=
  inferInstanceAs (NoMinOrder (CantorSkeleton z ×ₗ ℤ))

instance instNoMaxOrder (z : ℕ → Bool) : NoMaxOrder (CantorDiscreteOrder z) :=
  inferInstanceAs (NoMaxOrder (CantorSkeleton z ×ₗ ℤ))

instance instSuccOrder (z : ℕ → Bool) : SuccOrder (CantorDiscreteOrder z) :=
  SuccOrder.ofSuccLeIff
    (fun p ↦ let q := ofLex (toProdLex z p); (toProdLex z).symm (toLex (q.1, q.2 + 1)))
    (fun {a b} ↦ Lex.rec (fun ⟨s₁, k₁⟩ ↦ Lex.rec (fun ⟨s₂, k₂⟩ ↦ by
      change toLex (s₁, k₁ + 1) ≤ toLex (s₂, k₂) ↔ toLex (s₁, k₁) < toLex (s₂, k₂)
      simp only [Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_lt_toLex]
      exact ⟨fun h ↦ h.imp id fun ⟨he, _hk⟩ ↦ ⟨he, by omega⟩,
        fun h ↦ h.imp id fun ⟨he, _hk⟩ ↦ ⟨he, by omega⟩⟩) b) a)

instance instPredOrder (z : ℕ → Bool) : PredOrder (CantorDiscreteOrder z) :=
  PredOrder.ofPredLeIff
    (fun p ↦ let q := ofLex (toProdLex z p); (toProdLex z).symm (toLex (q.1, q.2 - 1)))
    (fun {a b} ↦ Lex.rec (fun ⟨s₁, k₁⟩ ↦ Lex.rec (fun ⟨s₂, k₂⟩ ↦ by
      change toLex (s₂, k₂) ≤ toLex (s₁, k₁ - 1) ↔ toLex (s₂, k₂) < toLex (s₁, k₁)
      simp only [Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_lt_toLex]
      exact ⟨fun h ↦ h.imp id fun ⟨he, _hk⟩ ↦ ⟨he, by omega⟩,
        fun h ↦ h.imp id fun ⟨he, _hk⟩ ↦ ⟨he, by omega⟩⟩) b) a)

instance instTopologicalSpace (z : ℕ → Bool) : TopologicalSpace (CantorDiscreteOrder z) :=
  Preorder.topology (CantorDiscreteOrder z)

instance instOrderTopology (z : ℕ → Bool) : OrderTopology (CantorDiscreteOrder z) := ⟨rfl⟩

instance instDiscreteTopology (z : ℕ → Bool) : DiscreteTopology (CantorDiscreteOrder z) :=
  DiscreteTopology.of_predOrder_succOrder

/-- Evaluating `Order.CantorDiscreteOrder.toProdLex z` at `mk z s k`. -/
@[simp, grind =] theorem toProdLex_mk (z : ℕ → Bool) (s : CantorSkeleton z) (k : ℤ) :
    toProdLex z (mk z s k) = toLex (s, k) := rfl

/-- Evaluating `(Order.CantorDiscreteOrder.toProdLex z).symm` at `toLex (s, k)`. -/
@[simp, grind =] theorem toProdLex_symm_toLex (z : ℕ → Bool) (s : CantorSkeleton z) (k : ℤ) :
    (toProdLex z).symm (toLex (s, k)) = mk z s k := rfl

/-- `Order.DiscreteSkeleton (Order.CantorDiscreteOrder z)` is order-isomorphic to
`Order.CantorSkeleton z`. -/
noncomputable def discreteSkeletonOrderIso (z : ℕ → Bool) :
    DiscreteSkeleton (CantorDiscreteOrder z) ≃o CantorSkeleton z :=
  (toProdLex z).discreteSkeleton.trans (discreteSkeletonProdLexInt (CantorSkeleton z))

/-- Evaluating `discreteSkeletonOrderIso z` at `DiscreteSkeleton.mk (mk z s k)` recovers `s`. -/
@[simp, grind =] theorem discreteSkeletonOrderIso_apply_mk (z : ℕ → Bool) (s : CantorSkeleton z)
    (k : ℤ) : discreteSkeletonOrderIso z (DiscreteSkeleton.mk (mk z s k)) = s := rfl

end CantorDiscreteOrder

/-- Two members of `Order.CantorDiscreteOrder` are order-isomorphic iff their indexing
sequences match. -/
theorem cantorDiscreteOrder_nonempty_orderIso_iff {z₁ z₂ : ℕ → Bool} :
    Nonempty (CantorDiscreteOrder z₁ ≃o CantorDiscreteOrder z₂) ↔ z₁ = z₂ := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨OrderIso.refl _⟩⟩
  exact cantorSkeleton_nonempty_orderIso_iff.mp
    ⟨(CantorDiscreteOrder.discreteSkeletonOrderIso z₁).symm.trans
      (e.discreteSkeleton.trans (CantorDiscreteOrder.discreteSkeletonOrderIso z₂))⟩

/-- The cardinality of `ℕ → Bool` equals the continuum `𝔠`. -/
theorem cardinalMk_nat_bool : Cardinal.mk (ℕ → Bool) = (Cardinal.continuum : Cardinal.{0}) := by
  rw [Cardinal.mk_arrow]; simp [Cardinal.two_power_aleph0]

/-- There exists a continuum-sized (`𝔠`) family of pairwise non-isomorphic nonempty countable
discrete endless linear orders (each equipped with its order topology). -/
theorem exists_continuum_countable_discrete_endless_linearOrder :
    ∃ (ι : Type) (L : ι → Type) (ord : ∀ i, LinearOrder (L i))
      (top : ∀ i, TopologicalSpace (L i)),
      Cardinal.mk ι = (Cardinal.continuum : Cardinal.{0}) ∧
      (∀ i, Nonempty (L i) ∧ Countable (L i) ∧
        @OrderTopology (L i) (top i) (ord i).toPreorder ∧
        @DiscreteTopology (L i) (top i) ∧
        @NoMinOrder (L i) (ord i).toLT ∧
        @NoMaxOrder (L i) (ord i).toLT) ∧
      (∀ i j, Nonempty (@OrderIso (L i) (L j) (ord i).toLE (ord j).toLE) → i = j) :=
  ⟨ℕ → Bool, CantorDiscreteOrder, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    cardinalMk_nat_bool,
    fun _ ↦ ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance⟩,
    fun _ _ h ↦ cantorDiscreteOrder_nonempty_orderIso_iff.mp h⟩

end CantorFamily

section Witnesses

/-- Concrete non-isomorphism witness: `CantorDiscreteOrder (fun _ ↦ true)` and
`CantorDiscreteOrder (fun _ ↦ false)` are not order-isomorphic. -/
theorem isEmpty_cantorDiscreteOrder_true_false_orderIso :
    IsEmpty (CantorDiscreteOrder (fun _ ↦ true) ≃o CantorDiscreteOrder (fun _ ↦ false)) := by
  refine ⟨fun e ↦ ?_⟩
  have h0 : true = false := congrFun (cantorDiscreteOrder_nonempty_orderIso_iff.mp ⟨e⟩) 0
  contradiction

/-- Concrete non-isomorphism witness against `ℤ`: no `CantorDiscreteOrder z` is `≃o ℤ`. -/
theorem isEmpty_cantorDiscreteOrder_int_orderIso (z : ℕ → Bool) :
    IsEmpty (CantorDiscreteOrder z ≃o ℤ) := by
  refine ⟨fun e ↦ ?_⟩
  have hsubℤ : Subsingleton (DiscreteSkeleton ℤ) := ⟨fun c₁ c₂ ↦ by
    induction c₁ using DiscreteSkeleton.inductionOn with
    | h a => induction c₂ using DiscreteSkeleton.inductionOn with
      | h b => exact DiscreteSkeleton.mk_eq_mk_iff.mpr (by simp [finiteIntervalRel_iff])⟩
  have hsubC : Subsingleton (CantorSkeleton z) := by
    let e' : CantorSkeleton z ≃o DiscreteSkeleton ℤ :=
      (CantorDiscreteOrder.discreteSkeletonOrderIso z).symm.trans e.discreteSkeleton
    exact ⟨fun _ _ ↦ e'.injective (Subsingleton.elim _ _)⟩
  exact (CantorSkeleton.anchor_lt_anchor_iff.mpr Nat.zero_lt_one).ne
    (Subsingleton.elim (CantorSkeleton.anchor z 0) (CantorSkeleton.anchor z 1))

/-- Non-tautology witness: `ℚ` equipped with its order topology is not discrete. -/
theorem not_discreteTopology_rat : ¬ @DiscreteTopology ℚ (Preorder.topology ℚ) := by
  let _ : TopologicalSpace ℚ := Preorder.topology ℚ
  have _ : OrderTopology ℚ := ⟨rfl⟩
  intro hdisc
  obtain ⟨_, hy⟩ := exists_covBy_of_lt (zero_lt_one' ℚ)
  obtain ⟨c, h0c, hcy⟩ := exists_between hy.lt
  exact hy.2 h0c hcy

/-- Hypothesis-sharpness witness for `OrderTopology`: `ℚ` equipped with `⊥` satisfies
`OrderClosedTopology`, `DiscreteTopology`, `NoMinOrder`, and `NoMaxOrder`, with no `⋖` pairs. -/
theorem exists_orderClosedTopology_discrete_no_covBy :
    ∃ (α : Type) (_ : LinearOrder α) (t : TopologicalSpace α),
      @OrderClosedTopology α t _ ∧ @DiscreteTopology α t ∧
        NoMinOrder α ∧ NoMaxOrder α ∧ ∀ a b : α, ¬ (a ⋖ b) := by
  let t : TopologicalSpace ℚ := ⊥
  have hdisc : @DiscreteTopology ℚ t := ⟨rfl⟩
  have hclosed : @OrderClosedTopology ℚ t _ :=
    { isClosed_le' := by
        let _ : TopologicalSpace ℚ := t; have _ : DiscreteTopology ℚ := hdisc
        exact isClosed_discrete _ }
  refine ⟨ℚ, inferInstance, t, hclosed, hdisc, inferInstance, inferInstance, fun a b hab ↦ ?_⟩
  obtain ⟨c, hac, hcb⟩ := exists_between hab.lt
  exact hab.2 hac hcb

/-- Partial-domain witness for `Order.SuccPowDom`: in `Fin 2`, `SuccPowDom 1 0` holds with
`succPow 1 0 = 1`, while `¬ SuccPowDom 2 0`. -/
theorem exists_succPowDom_and_not_succPowDom_finTwo :
    SuccPowDom (1 : ℤ) (0 : Fin 2) ∧ succPow (1 : ℤ) (0 : Fin 2) = 1 ∧
      ¬ SuccPowDom (2 : ℤ) (0 : Fin 2) := by
  have hcov : (0 : Fin 2) ⋖ (1 : Fin 2) :=
    ⟨Fin.mk_lt_mk.mpr Nat.zero_lt_one, fun c hc0 hc1 ↦ by omega⟩
  refine ⟨⟨1, (succPowRel_one (0 : Fin 2) 1).mpr hcov⟩,
    succPow_eq_of_succPowRel ((succPowRel_one (0 : Fin 2) 1).mpr hcov), ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨w, h0w, hwy⟩ := (succPowRel_natCast_succ 1 (0 : Fin 2) y).mp hy
  rw [Nat.cast_one, succPowRel_one] at h0w
  have hw : w = 1 := h0w.unique_right hcov; subst hw
  have hlt : (1 : Fin 2) < y := hwy.lt; omega

/-- Non-single-orbit witness in an endless discrete linear order: `ℤ ⊕ₗ ℤ` admits `SuccOrder`,
`PredOrder`, `NoMinOrder`, and `NoMaxOrder`, yet no `m : ℤ` links `toLex (Sum.inl 0)` and
`toLex (Sum.inr 0)`. -/
theorem not_exists_succPowRel_sumLex_int :
    Nonempty (SuccOrder (ℤ ⊕ₗ ℤ)) ∧ Nonempty (PredOrder (ℤ ⊕ₗ ℤ)) ∧
      NoMinOrder (ℤ ⊕ₗ ℤ) ∧ NoMaxOrder (ℤ ⊕ₗ ℤ) ∧
      ¬ ∃ m : ℤ, SuccPowRel m (toLex (Sum.inl (0 : ℤ) : ℤ ⊕ ℤ)) (toLex (Sum.inr 0)) := by
  refine ⟨⟨inferInstance⟩, ⟨inferInstance⟩, inferInstance, inferInstance, fun h ↦ ?_⟩
  have hfin := finiteIntervalRel_univ_of_succPowRel h
  rw [finiteIntervalRel_iff, Set.inter_univ,
    Set.uIcc_of_le (Sum.Lex.inl_le_inr (0 : ℤ) 0)] at hfin
  let f : ℕ → ℤ ⊕ₗ ℤ := fun n ↦ toLex (Sum.inl (n : ℤ))
  have hinj : Function.Injective f := fun m n hmn ↦ by
    have heq : (m : ℤ) = (n : ℤ) := Sum.inl.inj (toLex.injective hmn); omega
  have hsub : Set.range f ⊆ Set.Icc (toLex (Sum.inl (0 : ℤ) : ℤ ⊕ ℤ)) (toLex (Sum.inr 0)) := by
    rintro _ ⟨n, rfl⟩
    exact ⟨Sum.Lex.inl_le_inl_iff.mpr (Int.natCast_nonneg n), Sum.Lex.inl_le_inr _ _⟩
  exact (Set.infinite_range_of_injective hinj) (hfin.subset hsub)

end Witnesses

end Order
