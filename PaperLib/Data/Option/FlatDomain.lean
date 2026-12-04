module

public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.Control.Traversable.Basic
public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.Order.OmegaCompletePartialOrder

import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.Control.Applicative
import Mathlib.Control.Basic
import Mathlib.Control.Traversable.Instances
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Option.NAry
import Mathlib.Data.Set.Function
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Bounds.Image
import Mathlib.Order.Bounds.Lattice
import Mathlib.Order.Bounds.OrderIso
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr

/-!
# Flat CPO, Free Pointed Adjunction, Strength, Traversable, and Beck Distributive Law on `Option`

This module formalizes domain-theoretic, categorical, and monadic structures on `Option` under
standard Lean axioms.

## Main definitions

- `PaperLib.Data.Option.FlatDomain.OptionFlatLe`,
  `PaperLib.Data.Option.FlatDomain.optionFlatPartialOrder`,
  `PaperLib.Data.Option.FlatDomain.optionFlatOrderBot`,
  `PaperLib.Data.Option.FlatDomain.optionFlatOmegaCPO`: flat pointed information order and
  `ω`-complete partial order on `Option α` (kept explicit rather than global instances), with
  order embedding `optionFlatPartEmbedding` into `Part α`.
- `PaperLib.Data.Option.FlatDomain.optionKleisliComp`,
  `PaperLib.Data.Option.FlatDomain.optionFlatKleeneChain`,
  `PaperLib.Data.Option.FlatDomain.optionFlatKleeneLfp`: Kleisli composition and Kleene least
  fixed points for `ω`-Scott-continuous functionals on `α → Option β`.
- `PaperLib.Data.Option.FlatDomain.optionPointedAdjunction`: explicit free-pointed-object
  adjunction `typeToPointed ⊣ CategoryTheory.forget Pointed`.
- `PaperLib.Data.Option.FlatDomain.optionStrength`,
  `PaperLib.Data.Option.FlatDomain.optionStrengthCo`,
  `PaperLib.Data.Option.FlatDomain.optionDistribute`,
  `PaperLib.Data.Option.FlatDomain.optionTCompositeBind`,
  `PaperLib.Data.Option.FlatDomain.optionTMapMonad`,
  `PaperLib.Data.Option.FlatDomain.optionTReaderTEquiv`,
  `PaperLib.Data.Option.FlatDomain.optionRecover`,
  `PaperLib.Data.Option.FlatDomain.optionTRecover`: tensorial strength/costrength, canonical
  Beck distributive law, `OptionT` composite bind and `ReaderT` equivalence, and exception
  recovery.

## Main results

- `PaperLib.Data.Option.FlatDomain.optionFlat_dcpo`,
  `PaperLib.Data.Option.FlatDomain.optionFlat_isCompact`,
  `PaperLib.Data.Option.FlatDomain.optionBind_scottContinuous`,
  `PaperLib.Data.Option.FlatDomain.optionFlat_kleeneLfp_fixed`,
  `PaperLib.Data.Option.FlatDomain.optionFlat_park_induction`,
  `PaperLib.Data.Option.FlatDomain.optionFlatOrder_directedSup_bindContinuous`: directed
  completeness, compactness, Scott and `ω`-Scott continuity of `Option.map`, `Option.bind`, and
  Kleisli composition, and Kleene least fixed points with Park induction.
- `PaperLib.Data.Option.FlatDomain.optionPointed_universal_unique`: universal property and
  uniqueness of the free pointed morphism `Option.elim`.
- `PaperLib.Data.Option.FlatDomain.option_sequence_eq_traverse_id`,
  `PaperLib.Data.Option.FlatDomain.option_traverse_naturality`,
  `PaperLib.Data.Option.FlatDomain.option_traverse_comp`,
  `PaperLib.Data.Option.FlatDomain.optionDistribute_join_monad`,
  `PaperLib.Data.Option.FlatDomain.optionT_compositeBind_eq_optionT_bind`,
  `PaperLib.Data.Option.FlatDomain.optionT_pure_run`,
  `PaperLib.Data.Option.FlatDomain.optionT_bind_run`,
  `PaperLib.Data.Option.FlatDomain.optionRecover_bind_after_failure_ne_none`,
  `PaperLib.Data.Option.FlatDomain.optionMonad_applicativeDistributive_laws`: universe-polymorphic
  traversal and sequencing laws, all four Beck distributive-law axioms, `OptionT`/`ReaderT`
  commutativity, and recovery algebra with negative sharpness counterexamples.

## References

- S. Abramsky, D. M. Gabbay, and T. S. E. Maibaum (eds.), *Handbook of logic in computer science.
  Vol. 3: Semantic structures*, Oxford: Clarendon Press, 1994, ISBN 0-19-853762-X.
- J. Beck, *Distributive laws*, Lecture Notes in Mathematics, 1969,
  DOI `10.1007/bfb0083084`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, DOI `10.1017/cbo9780511809088`, ISBN 0-521-78451-4.
- C. A. Gunter, *Semantics of Programming Languages: Structures and Techniques*, MIT Press, 1992,
  ISBN 0262570955.
- C. T. McBride and R. Paterson, *Applicative programming with effects*, Journal of Functional
  Programming, 2008, DOI `10.1017/s0956796807006326`.
- E. Moggi, *Notions of computation and monads*, Information and Computation, 1991,
  DOI `10.1016/0890-5401(91)90052-4`.
- E. Riehl, *Category Theory in Context*, Dover Publications, 2017, ISBN 048680903X.
- G. Winskel, *The Formal Semantics of Programming Languages*, MIT Press, 1993,
  ISBN 978-0-262-29145-3.
-/

public section

namespace PaperLib.Data.Option.FlatDomain

universe u v w z

/-! ## Section 1: Flat Pointed Information Order and Domain Theory on `Option` -/

/-- The flat pointed information order on `Option α`: `x ⊑ y` iff `x = none` or `x = y`. -/
def OptionFlatLe {α : Type u} (x y : Option α) : Prop :=
  x = none ∨ x = y

theorem optionFlatLe_def {α : Type u} :
    (@OptionFlatLe α) = fun x y ↦ x = none ∨ x = y := by rfl

theorem optionFlatLe_iff {α : Type u} (x y : Option α) :
    OptionFlatLe x y ↔ x = none ∨ x = y := Iff.rfl

@[simp]
theorem optionFlatLe_none_left {α : Type u} (y : Option α) :
    OptionFlatLe none y := Or.inl rfl

theorem optionFlatLe_none_right {α : Type u} (x : Option α) :
    OptionFlatLe x none ↔ x = none := by cases x <;> simp [OptionFlatLe]

@[simp]
theorem optionFlatLe_some_left {α : Type u} (a : α) (y : Option α) :
    OptionFlatLe (some a) y ↔ some a = y := by simp [OptionFlatLe]

theorem optionFlatLe_some_iff {α : Type u} (a b : α) :
    OptionFlatLe (some a) (some b) ↔ a = b := by simp [OptionFlatLe]

@[simp]
theorem optionFlatLe_refl {α : Type u} (x : Option α) : OptionFlatLe x x := Or.inr rfl

theorem optionFlatLe_antisymm {α : Type u} {x y : Option α}
    (hxy : OptionFlatLe x y) (hyx : OptionFlatLe y x) : x = y := by
  cases x with
  | none => rcases hyx with h | h <;> exact h.symm
  | some _ => rcases hxy with h | h <;> [cases h; exact h]

theorem optionFlatLe_trans {α : Type u} {x y z : Option α}
    (hxy : OptionFlatLe x y) (hyz : OptionFlatLe y z) : OptionFlatLe x z := by
  rcases hxy with rfl | rfl <;> [exact Or.inl rfl; exact hyz]

/-- Explicit flat `PartialOrder` on `Option α` (kept local-only, not a global instance). -/
@[instance_reducible]
def optionFlatPartialOrder (α : Type u) : PartialOrder (Option α) where
  le := OptionFlatLe
  le_refl := optionFlatLe_refl
  le_trans _ _ _ := optionFlatLe_trans
  le_antisymm _ _ := optionFlatLe_antisymm

@[simp]
theorem optionFlatPartialOrder_le_iff {α : Type u} (x y : Option α) :
    (optionFlatPartialOrder α).le x y ↔ OptionFlatLe x y := Iff.rfl

@[simp]
theorem optionFlatPartialOrder_lt_iff {α : Type u} (x y : Option α) :
    (optionFlatPartialOrder α).lt x y ↔ x = none ∧ y.isSome := by
  change (OptionFlatLe x y ∧ ¬ OptionFlatLe y x) ↔ x = none ∧ y.isSome
  cases x <;> cases y <;> simp [OptionFlatLe, eq_comm]

/-- Explicit `OrderBot` on `Option α` with `⊥ = none` (kept local-only, not a global instance). -/
@[instance_reducible]
def optionFlatOrderBot (α : Type u) :
    let _ := optionFlatPartialOrder α
    OrderBot (Option α) :=
  let _ := optionFlatPartialOrder α
  { bot := none, bot_le := optionFlatLe_none_left }

@[simp]
theorem optionFlatOrderBot_bot (α : Type u) :
    (optionFlatOrderBot α).bot = (none : Option α) := by rfl

/-- `OptionFlatLe` coincides with the standard information order on `Part α` via `Part.ofOption`. -/
theorem optionFlatLe_iff_part_le {α : Type u} (x y : Option α) :
    OptionFlatLe x y ↔ Part.ofOption x ≤ Part.ofOption y := by
  cases x with
  | none =>
    simp only [optionFlatLe_none_left, Part.coe_none, true_iff]
    exact OrderBot.bot_le (Part.ofOption y)
  | some a =>
    cases y with
    | none =>
      simp only [optionFlatLe_some_left, reduceCtorEq, Part.coe_some, Part.coe_none, false_iff]
      exact fun h ↦ Part.notMem_none a (h a (Part.mem_some a))
    | some b =>
      simp only [optionFlatLe_some_iff, Part.coe_some]
      exact ⟨by rintro rfl; exact le_rfl, fun h ↦ Part.mem_some_iff.mp (h a (Part.mem_some a))⟩

/-- `Part.ofOption` as an `OrderEmbedding` from `optionFlatPartialOrder α` to `Part α`. -/
def optionFlatPartEmbedding (α : Type u) :
    @OrderEmbedding (Option α) (Part α) (optionFlatPartialOrder α).toLE inferInstance where
  toFun := Part.ofOption
  inj' x y h := by
    cases x <;> cases y
    · rfl
    · simp only [Part.coe_none, Part.coe_some] at h; exact False.elim (Part.none_ne_some _ h)
    · simp only [Part.coe_some, Part.coe_none] at h; exact False.elim (Part.some_ne_none _ h)
    · simp only [Part.coe_some, Part.some_inj] at h; exact congrArg some h
  map_rel_iff' {x y} := (optionFlatLe_iff_part_le x y).symm

@[simp]
theorem optionFlatPartEmbedding_apply {α : Type u} (x : Option α) :
    optionFlatPartEmbedding α x = Part.ofOption x := by rfl

theorem optionFlat_directedOn_iff {α : Type u} (D : Set (Option α)) :
    DirectedOn OptionFlatLe D ↔ ∀ a b, some a ∈ D → some b ∈ D → a = b := by
  constructor
  · intro hD a b ha hb
    obtain ⟨z, _, haz, hbz⟩ := hD (some a) ha (some b) hb
    rw [optionFlatLe_some_left] at haz hbz
    exact Option.some.inj (haz.trans hbz.symm)
  · intro hD x hx y hy
    cases x with
    | none => exact ⟨y, hy, optionFlatLe_none_left y, optionFlatLe_refl y⟩
    | some a =>
      cases y with
      | none => exact ⟨some a, hx, optionFlatLe_refl _, optionFlatLe_none_left _⟩
      | some b =>
        obtain rfl := hD a b hx hy
        exact ⟨some a, hx, optionFlatLe_refl _, optionFlatLe_refl _⟩

theorem optionFlat_directedOn_iff_exists_subset {α : Type u} (D : Set (Option α)) :
    DirectedOn OptionFlatLe D ↔ ∃ y : Option α, D ⊆ {none, y} := by
  rw [optionFlat_directedOn_iff]
  constructor
  · intro h
    by_cases hs : ∃ a, some a ∈ D
    · obtain ⟨a, ha⟩ := hs
      refine ⟨some a, fun z hz ↦ ?_⟩
      cases z with
      | none => simp
      | some b => obtain rfl := h b a hz ha; simp
    · refine ⟨none, fun z hz ↦ ?_⟩
      cases z with
      | none => simp
      | some b => exact False.elim (hs ⟨b, hz⟩)
  · rintro ⟨y, hy⟩ a b ha hb
    have ha' : some a = none ∨ some a = y := by simpa using hy ha
    have hb' : some b = none ∨ some b = y := by simpa using hy hb
    rcases ha' with h | h
    · cases h
    · rcases hb' with h2 | h2
      · cases h2
      · exact Option.some.inj (h.trans h2.symm)

theorem optionFlat_directedOn_nonempty_iff_exists_mem_subset {α : Type u}
    {D : Set (Option α)} (hD : D.Nonempty) :
    DirectedOn OptionFlatLe D ↔ ∃ y ∈ D, D ⊆ {none, y} := by
  constructor
  · intro hdir
    rw [optionFlat_directedOn_iff] at hdir
    by_cases hs : ∃ a, some a ∈ D
    · obtain ⟨a, ha⟩ := hs
      refine ⟨some a, ha, fun z hz ↦ ?_⟩
      cases z with
      | none => simp
      | some b => obtain rfl := hdir b a hz ha; simp
    · obtain ⟨x₀, hx₀⟩ := hD
      have hx₀_none : x₀ = none := by
        cases x₀ with
        | none => rfl
        | some a => exact False.elim (hs ⟨a, hx₀⟩)
      subst hx₀_none
      refine ⟨none, hx₀, fun z hz ↦ ?_⟩
      cases z with
      | none => simp
      | some b => exact False.elim (hs ⟨b, hz⟩)
  · rintro ⟨y, _, hy⟩
    exact (optionFlat_directedOn_iff_exists_subset D).2 ⟨y, hy⟩

theorem optionFlat_isGreatest_of_directedOn {α : Type u} {D : Set (Option α)}
    (hne : D.Nonempty)
    (hdir : let _ := optionFlatPartialOrder α; DirectedOn (· ≤ ·) D) :
    let _ := optionFlatPartialOrder α
    ∃ u : Option α, IsGreatest D u := by
  dsimp only
  let _ := optionFlatPartialOrder α
  have hdir' : DirectedOn OptionFlatLe D := hdir
  rw [optionFlat_directedOn_iff] at hdir'
  by_cases hs : ∃ a, some a ∈ D
  · obtain ⟨a, ha⟩ := hs
    refine ⟨some a, ha, fun x hx ↦ ?_⟩
    cases x with
    | none => exact optionFlatLe_none_left _
    | some b => obtain rfl := hdir' b a hx ha; exact optionFlatLe_refl _
  · obtain ⟨x₀, hx₀⟩ := hne
    have hx₀_none : x₀ = none := by
      cases x₀ with
      | none => rfl
      | some a => exact False.elim (hs ⟨a, hx₀⟩)
    subst hx₀_none
    refine ⟨none, hx₀, fun x hx ↦ ?_⟩
    cases x with
    | none => exact optionFlatLe_refl _
    | some b => exact False.elim (hs ⟨b, hx⟩)

theorem optionFlat_dcpo {α : Type u} {D : Set (Option α)} (hne : D.Nonempty)
    (hdir : let _ := optionFlatPartialOrder α; DirectedOn (· ≤ ·) D) :
    let _ := optionFlatPartialOrder α
    ∃ u : Option α, IsLUB D u := by
  dsimp only
  let _ := optionFlatPartialOrder α
  obtain ⟨u, hu⟩ := optionFlat_isGreatest_of_directedOn hne hdir
  exact ⟨u, hu.isLUB⟩

theorem optionFlat_no_three_chain {α : Type u} (x y z : Option α) :
    let _ := optionFlatPartialOrder α
    ¬ (x < y ∧ y < z) := by
  dsimp only
  let _ := optionFlatPartialOrder α
  rintro ⟨hxy, hyz⟩
  rw [optionFlatPartialOrder_lt_iff] at hxy hyz
  rcases hxy with ⟨rfl, hy⟩
  rcases hyz with ⟨rfl, _⟩
  simp at hy

theorem optionFlat_chain_height_le_one {α : Type u} {C : Set (Option α)}
    (hC : IsChain OptionFlatLe C) :
    ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x = y ∨ x = z ∨ y = z := by
  have hsome : ∀ {u v : Option α}, u ∈ C → v ∈ C → ∀ a b, u = some a → v = some b → u = v := by
    intro u v hu hv a b rfl rfl
    by_cases hab : a = b
    · exact congrArg some hab
    · rcases hC hu hv (fun h ↦ hab (Option.some.inj h)) with h | h <;>
        rw [optionFlatLe_some_left] at h
      · exact h
      · exact h.symm
  intro x hx y hy z hz
  cases x with
  | none =>
    cases y with
    | none => exact Or.inl rfl
    | some b =>
      cases z with
      | none => exact Or.inr (Or.inl rfl)
      | some c => exact Or.inr (Or.inr (hsome hy hz b c rfl rfl))
  | some a =>
    cases y with
    | none =>
      cases z with
      | none => exact Or.inr (Or.inr rfl)
      | some c => exact Or.inr (Or.inl (hsome hx hz a c rfl rfl))
    | some b => exact Or.inl (hsome hx hy a b rfl rfl)

private noncomputable def optionFlatωSup {α : Type u}
    (c : @OmegaCompletePartialOrder.Chain (Option α) (optionFlatPartialOrder α).toPreorder) :
    Option α :=
  let _ := Classical.propDecidable
  if h : ∃ a : α, some a ∈ c then some (Classical.choose h) else none

private theorem optionFlat_eq_of_chain {α : Type u}
    {c : @OmegaCompletePartialOrder.Chain (Option α) (optionFlatPartialOrder α).toPreorder}
    {a b : α} (ha : some a ∈ c) (hb : some b ∈ c) : a = b := by
  let _ := optionFlatPartialOrder α
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  rcases le_total i j with hij | hji
  · have hle : c i ≤ c j := c.monotone hij
    rw [← hi, ← hj, optionFlatPartialOrder_le_iff, optionFlatLe_some_iff] at hle; exact hle
  · have hle : c j ≤ c i := c.monotone hji
    rw [← hi, ← hj, optionFlatPartialOrder_le_iff, optionFlatLe_some_iff] at hle; exact hle.symm

/-- Explicit `OmegaCompletePartialOrder` on `Option α` extending `optionFlatPartialOrder α`. -/
@[instance_reducible]
noncomputable def optionFlatOmegaCPO (α : Type u) : OmegaCompletePartialOrder (Option α) :=
  let _ := optionFlatPartialOrder α
  { toPartialOrder := optionFlatPartialOrder α
    ωSup := optionFlatωSup
    le_ωSup := fun c i ↦ by
      classical
      change OptionFlatLe (c i) (optionFlatωSup c)
      cases hci : c i with
      | none => exact optionFlatLe_none_left _
      | some a =>
        have ha : some a ∈ c := ⟨i, hci.symm⟩
        have hex : ∃ x : α, some x ∈ c := ⟨a, ha⟩
        simp only [optionFlatωSup, hex, ↓reduceDIte, optionFlatLe_some_iff]
        exact optionFlat_eq_of_chain ha (Classical.choose_spec hex)
    ωSup_le := fun c x hx ↦ by
      classical
      change OptionFlatLe (optionFlatωSup c) x
      by_cases hex : ∃ a : α, some a ∈ c
      · simp only [optionFlatωSup, hex, ↓reduceDIte]
        obtain ⟨i, hi⟩ := Classical.choose_spec hex
        have hle : c i ≤ x := hx i
        rwa [← hi] at hle
      · simp only [optionFlatωSup, hex, ↓reduceDIte]
        exact optionFlatLe_none_left x }

theorem optionFlatOmegaCPO_toPartialOrder (α : Type u) :
    (optionFlatOmegaCPO α).toPartialOrder = optionFlatPartialOrder α := by rfl

theorem optionFlat_ωSup_eq_some_iff {α : Type u}
    (c : @OmegaCompletePartialOrder.Chain (Option α) (optionFlatOmegaCPO α).toPreorder)
    (a : α) :
    @OmegaCompletePartialOrder.ωSup (Option α) (optionFlatOmegaCPO α) c = some a ↔
      some a ∈ c := by
  let _ := Classical.propDecidable
  change optionFlatωSup c = some a ↔ some a ∈ c
  constructor
  · intro h
    by_cases hex : ∃ b : α, some b ∈ c
    · simp only [optionFlatωSup, hex, ↓reduceDIte, Option.some.injEq] at h
      subst h; exact Classical.choose_spec hex
    · simp only [optionFlatωSup, hex, ↓reduceDIte, reduceCtorEq] at h
  · intro ha
    have hex : ∃ b : α, some b ∈ c := ⟨a, ha⟩
    simp only [optionFlatωSup, hex, ↓reduceDIte, Option.some.injEq]
    exact optionFlat_eq_of_chain (Classical.choose_spec hex) ha

theorem optionFlat_ωSup_eq_none_iff {α : Type u}
    (c : @OmegaCompletePartialOrder.Chain (Option α) (optionFlatOmegaCPO α).toPreorder) :
    @OmegaCompletePartialOrder.ωSup (Option α) (optionFlatOmegaCPO α) c = none ↔
      ¬ ∃ a : α, some a ∈ c := by
  let _ := Classical.propDecidable
  change optionFlatωSup c = none ↔ ¬ ∃ a : α, some a ∈ c
  by_cases hex : ∃ a : α, some a ∈ c <;> simp [optionFlatωSup, hex]

theorem optionFlat_ωSup_eq_none_iff_forall {α : Type u}
    (c : @OmegaCompletePartialOrder.Chain (Option α) (optionFlatOmegaCPO α).toPreorder) :
    @OmegaCompletePartialOrder.ωSup (Option α) (optionFlatOmegaCPO α) c = none ↔
      ∀ i : ℕ, c i = none := by
  rw [optionFlat_ωSup_eq_none_iff]
  constructor
  · intro h i
    cases hci : c i with
    | none => rfl
    | some a => exact False.elim (h ⟨a, i, hci.symm⟩)
  · rintro h ⟨a, i, hi⟩; rw [h i] at hi; cases hi

theorem optionFlat_isLUB_ωSup {α : Type u}
    (c : @OmegaCompletePartialOrder.Chain (Option α) (optionFlatOmegaCPO α).toPreorder) :
    let _ := optionFlatOmegaCPO α
    IsLUB (Set.range c) (OmegaCompletePartialOrder.ωSup c) := by
  dsimp only; let _ := optionFlatOmegaCPO α; exact OmegaCompletePartialOrder.isLUB_range_ωSup c

theorem optionFlat_isCompact {α : Type u} (x : Option α) :
    let _ := optionFlatPartialOrder α
    IsCompactElement x := by
  dsimp only; let _ := optionFlatPartialOrder α
  intro D u hne hdir hlu hxu
  obtain ⟨m, hm⟩ := optionFlat_isGreatest_of_directedOn hne hdir
  exact ⟨m, hm.1, (hm.isLUB.unique hlu) ▸ hxu⟩

private theorem optionFlat_scottContinuous_of_monotone {α : Type u} {β : Type v}
    [Preorder β] {g : Option α → β}
    (hg : @Monotone (Option α) β (optionFlatPartialOrder α).toPreorder _ g) :
    let _ := optionFlatPartialOrder α
    ScottContinuous g := by
  dsimp only; let _ := optionFlatPartialOrder α
  intro D hne hdir u hlu
  obtain ⟨m, hm⟩ := optionFlat_isGreatest_of_directedOn hne hdir
  have hmu : m = u := hm.isLUB.unique hlu
  subst hmu
  exact IsGreatest.isLUB
    ⟨Set.mem_image_of_mem g hm.1, fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ hg (hm.2 hy)⟩

theorem optionMap_scottContinuous {α : Type u} {β : Type v} (f : α → β) :
    let _ := optionFlatPartialOrder α
    let _ := optionFlatPartialOrder β
    ScottContinuous (Option.map f) := by
  dsimp only
  let _ := optionFlatPartialOrder α
  let _ := optionFlatPartialOrder β
  refine optionFlat_scottContinuous_of_monotone fun x y hxy ↦ ?_
  cases x with
  | none => exact optionFlatLe_none_left _
  | some a =>
    rw [optionFlatPartialOrder_le_iff, optionFlatLe_some_left] at hxy
    subst hxy
    exact optionFlatLe_refl _

theorem optionMap_ωScottContinuous {α : Type u} {β : Type v} (f : α → β) :
    let _ := optionFlatOmegaCPO α
    let _ := optionFlatOmegaCPO β
    OmegaCompletePartialOrder.ωScottContinuous (Option.map f) := by
  dsimp only; let _ := optionFlatOmegaCPO α; let _ := optionFlatOmegaCPO β
  exact (optionMap_scottContinuous f).ωScottContinuous

theorem optionBind_monotone {α : Type u} {β : Type v} :
    @Monotone (Option α × (α → Option β)) (Option β)
      (@Prod.instPreorder _ _ (optionFlatPartialOrder α).toPreorder
        (@Pi.preorder α (fun _ ↦ Option β) (fun _ ↦ (optionFlatPartialOrder β).toPreorder)))
      (optionFlatPartialOrder β).toPreorder
      (fun p ↦ p.1.bind p.2) := by
  let _ := optionFlatPartialOrder α
  let _ := optionFlatPartialOrder β
  rintro ⟨x₁, f₁⟩ ⟨x₂, f₂⟩ ⟨hx, hf⟩
  cases x₁ with
  | none => exact optionFlatLe_none_left _
  | some a =>
    rw [optionFlatPartialOrder_le_iff, optionFlatLe_some_left] at hx
    subst hx
    exact hf a

theorem optionBind_scottContinuous {α : Type u} {β : Type v} :
    let _ := optionFlatPartialOrder α
    let _ := optionFlatPartialOrder β
    ScottContinuous (fun p : Option α × (α → Option β) ↦ p.1.bind p.2) := by
  dsimp only
  let _ := optionFlatPartialOrder α
  let _ := optionFlatPartialOrder β
  intro D hne hdir ⟨u, g⟩ hlu
  constructor
  · rintro _ ⟨⟨x, f⟩, hD, rfl⟩
    exact optionBind_monotone (hlu.1 hD)
  · intro w hw
    cases u with
    | none => exact optionFlatLe_none_left w
    | some a =>
      have hlu_fst : IsLUB (Prod.fst '' D) (some a) := (isLUB_prod.mp hlu).1
      have hdir_fst : DirectedOn (· ≤ ·) (Prod.fst '' D) := hdir.mono_comp fun _ _ h ↦ h.1
      obtain ⟨m, hm⟩ := optionFlat_isGreatest_of_directedOn (hne.image Prod.fst) hdir_fst
      have hma : m = some a := hm.isLUB.unique hlu_fst
      rw [hma] at hm
      obtain ⟨⟨x₀, f₀⟩, h₀, hx₀⟩ := hm.1
      dsimp only at hx₀
      subst hx₀
      cases hga : g a with
      | none =>
        change OptionFlatLe ((some a).bind g) w
        simp [hga]
      | some b =>
        have hex : ∃ p ∈ D, (p : Option α × (α → Option β)).2 a = some b := by
          classical
          by_contra hnone
          push Not at hnone
          let g' : α → Option β := Function.update g a none
          have hup : (some a, g') ∈ upperBounds D := by
            rintro ⟨x, f⟩ hxD
            have hle : (x, f) ≤ (some a, g) := hlu.1 hxD
            refine ⟨hle.1, fun z ↦ ?_⟩
            by_cases hza : z = a
            · subst hza
              have hfne : f z ≠ some b := hnone (x, f) hxD
              have hfz : f z ≤ some b := hga ▸ hle.2 z
              cases hfz' : f z with
              | none => simp [g', hfz']
              | some c =>
                rw [hfz', optionFlatPartialOrder_le_iff, optionFlatLe_some_iff] at hfz
                exact False.elim (hfne (by rw [hfz', hfz]))
            · simpa [g', Function.update, hza] using hle.2 z
          have hle_g : (some a, g) ≤ (some a, g') := hlu.2 hup
          have hba := hle_g.2 a
          simp [g', hga] at hba
        obtain ⟨⟨x₁, f₁⟩, h₁, hf₁⟩ := hex
        obtain ⟨⟨x₂, f₂⟩, h₂, h₀₂, h₁₂⟩ := hdir (some a, f₀) h₀ (x₁, f₁) h₁
        have h₂u : (x₂, f₂) ≤ (some a, g) := hlu.1 h₂
        have hx₂ : x₂ = some a := le_antisymm h₂u.1 h₀₂.1
        have hf₂ : f₂ a = some b :=
          le_antisymm (hga ▸ h₂u.2 a) (hf₁ ▸ h₁₂.2 a)
        have hbw : some b ≤ w := hw ⟨(x₂, f₂), h₂, by simp [hx₂, hf₂]⟩
        simpa [hga] using hbw

private theorem optionPi_eval_scottContinuous {α : Type u} {β : Type v}
    [Preorder β] (a : α) :
    ScottContinuous (fun f : α → β ↦ f a) := by
  intro D _ _ u hlu
  constructor
  · rintro _ ⟨f, hf, rfl⟩
    exact hlu.1 hf a
  · intro y hy
    classical
    let u' : α → β := Function.update u a y
    have hup : u' ∈ upperBounds D := by
      rintro f hf z
      by_cases hza : z = a
      · subst hza; simpa [u'] using hy ⟨f, hf, rfl⟩
      · simpa [u', Function.update, hza] using hlu.1 hf z
    simpa [u'] using hlu.2 hup a

theorem optionBind_scottContinuous_comp {α : Type u} {β : Type v} {γ : Type w}
    [Preorder γ] {f : γ → Option α} {g : γ → α → Option β}
    (hf : let _ := optionFlatPartialOrder α; ScottContinuous f)
    (hg : let _ := optionFlatPartialOrder β; ScottContinuous g) :
    let _ := optionFlatPartialOrder β
    ScottContinuous (fun x ↦ (f x).bind (g x)) := by
  dsimp only
  let _ := optionFlatPartialOrder α
  let _ := optionFlatPartialOrder β
  have hb : ScottContinuous (fun p : Option α × (α → Option β) ↦ p.1.bind p.2) :=
    optionBind_scottContinuous
  exact (hf.prodMk hg).comp hb

theorem optionBind_scottContinuous_left {α : Type u} {β : Type v} (g : α → Option β) :
    let _ := optionFlatPartialOrder α
    let _ := optionFlatPartialOrder β
    ScottContinuous (fun x : Option α ↦ x.bind g) := by
  dsimp only
  let _ := optionFlatPartialOrder α
  let _ := optionFlatPartialOrder β
  exact optionBind_scottContinuous_comp ScottContinuous.id (ScottContinuous.const g)

theorem optionBind_scottContinuous_right {α : Type u} {β : Type v} (x : Option α) :
    let _ := optionFlatPartialOrder β
    ScottContinuous (fun g : α → Option β ↦ x.bind g) := by
  dsimp only; let _ := optionFlatPartialOrder α; let _ := optionFlatPartialOrder β
  exact optionBind_scottContinuous_comp (ScottContinuous.const x) ScottContinuous.id

theorem optionBind_ωScottContinuous {α : Type u} {β : Type v} :
    let _ := optionFlatOmegaCPO α
    let _ := optionFlatOmegaCPO β
    OmegaCompletePartialOrder.ωScottContinuous
      (fun p : Option α × (α → Option β) ↦ p.1.bind p.2) := by
  dsimp only; let _ := optionFlatOmegaCPO α; let _ := optionFlatOmegaCPO β
  exact (@optionBind_scottContinuous α β).ωScottContinuous

theorem optionBind_ωScottContinuous_comp {α : Type u} {β : Type v} {γ : Type w}
    [OmegaCompletePartialOrder γ] {f : γ → Option α} {g : γ → α → Option β}
    (hf : let _ := optionFlatOmegaCPO α; OmegaCompletePartialOrder.ωScottContinuous f)
    (hg : let _ := optionFlatOmegaCPO β; OmegaCompletePartialOrder.ωScottContinuous g) :
    let _ := optionFlatOmegaCPO β
    OmegaCompletePartialOrder.ωScottContinuous (fun x ↦ (f x).bind (g x)) := by
  dsimp only; let _ := optionFlatOmegaCPO α; let _ := optionFlatOmegaCPO β
  have hb : OmegaCompletePartialOrder.ωScottContinuous
      (fun p : Option α × (α → Option β) ↦ p.1.bind p.2) :=
    optionBind_ωScottContinuous
  exact hb.comp (Prod.ωScottContinuous.prodMk hf hg)

theorem optionBind_ωScottContinuous_left {α : Type u} {β : Type v} (g : α → Option β) :
    let _ := optionFlatOmegaCPO α
    let _ := optionFlatOmegaCPO β
    OmegaCompletePartialOrder.ωScottContinuous (fun x : Option α ↦ x.bind g) := by
  dsimp only; let _ := optionFlatOmegaCPO α; let _ := optionFlatOmegaCPO β
  exact (optionBind_scottContinuous_left g).ωScottContinuous

theorem optionBind_ωScottContinuous_right {α : Type u} {β : Type v} (x : Option α) :
    let _ := optionFlatOmegaCPO β
    OmegaCompletePartialOrder.ωScottContinuous (fun g : α → Option β ↦ x.bind g) := by
  dsimp only; let _ := optionFlatOmegaCPO β
  exact (optionBind_scottContinuous_right x).ωScottContinuous

theorem optionBind_ωSup {α : Type u} {β : Type v}
    (c : @OmegaCompletePartialOrder.Chain (Option α) (optionFlatOmegaCPO α).toPreorder)
    (d : @OmegaCompletePartialOrder.Chain (α → Option β)
      (@Pi.instOmegaCompletePartialOrder α (fun _ ↦ Option β)
        (fun _ ↦ optionFlatOmegaCPO β)).toPreorder) :
    let _ := optionFlatOmegaCPO α
    let _ := optionFlatOmegaCPO β
    OmegaCompletePartialOrder.ωSup
      ((c.zip d).map ⟨fun p ↦ p.1.bind p.2, (@optionBind_ωScottContinuous α β).monotone⟩) =
      (OmegaCompletePartialOrder.ωSup c).bind (OmegaCompletePartialOrder.ωSup d) := by
  dsimp only; let _ := optionFlatOmegaCPO α; let _ := optionFlatOmegaCPO β
  exact ((@optionBind_ωScottContinuous α β).map_ωSup (c.zip d)).symm

/-- Kleisli composition for `Option` partial maps. -/
def optionKleisliComp {α : Type u} {β : Type v} {γ : Type w}
    (f : α → Option β) (g : β → Option γ) : α → Option γ := fun a ↦ (f a).bind g

theorem optionKleisli_def {α : Type u} {β : Type v} {γ : Type w} :
    (@optionKleisliComp α β γ) = fun f g a ↦ (f a).bind g := by rfl

@[simp]
theorem optionKleisli_apply {α : Type u} {β : Type v} {γ : Type w}
    (f : α → Option β) (g : β → Option γ) (a : α) :
    optionKleisliComp f g a = (f a).bind g := by rfl

theorem optionKleisli_pure_left {α : Type u} {β : Type v} (g : α → Option β) :
    optionKleisliComp some g = g := by rfl

theorem optionKleisli_pure_right {α : Type u} {β : Type v} (f : α → Option β) :
    optionKleisliComp f some = f := by funext a; simp

theorem optionKleisli_assoc {α : Type u} {β : Type v} {γ : Type w} {δ : Type z}
    (f : α → Option β) (g : β → Option γ) (h : γ → Option δ) :
    optionKleisliComp (optionKleisliComp f g) h =
      optionKleisliComp f (optionKleisliComp g h) := by funext a; simp [Option.bind_assoc]

private theorem optionPi_scottContinuous_of_apply {α : Type u} {β : Type v}
    {γ : Type w} [Preorder α] [Preorder γ] {F : α → β → γ}
    (hF : ∀ b : β, ScottContinuous (fun a ↦ F a b)) :
    ScottContinuous F := by
  intro D hne hdir u hlu
  constructor
  · rintro _ ⟨x, hx, rfl⟩ b
    exact (hF b hne hdir hlu).1 ⟨x, hx, rfl⟩
  · intro g hg b
    refine (hF b hne hdir hlu).2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hg ⟨x, hx, rfl⟩ b

theorem optionMap_comp_scottContinuous {α : Type u} {β : Type v} {γ : Type w} (f : β → γ) :
    let _ := optionFlatPartialOrder β
    let _ := optionFlatPartialOrder γ
    ScottContinuous (fun g : α → Option β ↦ Option.map f ∘ g) := by
  dsimp only; let _ := optionFlatPartialOrder β; let _ := optionFlatPartialOrder γ
  exact optionPi_scottContinuous_of_apply fun a ↦
    (optionPi_eval_scottContinuous a).comp (optionMap_scottContinuous f)

theorem optionMap_comp_ωScottContinuous {α : Type u} {β : Type v} {γ : Type w} (f : β → γ) :
    let _ := optionFlatOmegaCPO β
    let _ := optionFlatOmegaCPO γ
    OmegaCompletePartialOrder.ωScottContinuous (fun g : α → Option β ↦ Option.map f ∘ g) := by
  dsimp only; let _ := optionFlatOmegaCPO β; let _ := optionFlatOmegaCPO γ
  exact (@optionMap_comp_scottContinuous α β γ f).ωScottContinuous

theorem optionKleisli_scottContinuous {α : Type u} {β : Type v} {γ : Type w} :
    let _ := optionFlatPartialOrder β
    let _ := optionFlatPartialOrder γ
    ScottContinuous (fun p : (α → Option β) × (β → Option γ) ↦ optionKleisliComp p.1 p.2) := by
  dsimp only
  let _ := optionFlatPartialOrder β
  let _ := optionFlatPartialOrder γ
  refine optionPi_scottContinuous_of_apply fun a ↦ ?_
  have hev : ScottContinuous (fun p : (α → Option β) × (β → Option γ) ↦ p.1 a) :=
    ScottContinuous.fst.comp (optionPi_eval_scottContinuous a)
  exact optionBind_scottContinuous_comp hev ScottContinuous.snd

theorem optionKleisli_scottContinuous_left {α : Type u} {β : Type v} {γ : Type w}
    (g : β → Option γ) :
    let _ := optionFlatPartialOrder β
    let _ := optionFlatPartialOrder γ
    ScottContinuous (fun f : α → Option β ↦ optionKleisliComp f g) := by
  dsimp only
  let _ := optionFlatPartialOrder β
  let _ := optionFlatPartialOrder γ
  have hk : ScottContinuous
      (fun p : (α → Option β) × (β → Option γ) ↦ optionKleisliComp p.1 p.2) :=
    optionKleisli_scottContinuous
  exact (ScottContinuous.id.prodMk (ScottContinuous.const g)).comp hk

theorem optionKleisli_scottContinuous_right {α : Type u} {β : Type v} {γ : Type w}
    (f : α → Option β) :
    let _ := optionFlatPartialOrder γ
    ScottContinuous (fun g : β → Option γ ↦ optionKleisliComp f g) := by
  dsimp only
  let _ := optionFlatPartialOrder β
  let _ := optionFlatPartialOrder γ
  have hk : ScottContinuous
      (fun p : (α → Option β) × (β → Option γ) ↦ optionKleisliComp p.1 p.2) :=
    optionKleisli_scottContinuous
  exact ((ScottContinuous.const f).prodMk ScottContinuous.id).comp hk

theorem optionKleisli_ωScottContinuous {α : Type u} {β : Type v} {γ : Type w} :
    let _ := optionFlatOmegaCPO β
    let _ := optionFlatOmegaCPO γ
    OmegaCompletePartialOrder.ωScottContinuous
      (fun p : (α → Option β) × (β → Option γ) ↦ optionKleisliComp p.1 p.2) := by
  dsimp only
  let _ := optionFlatOmegaCPO β
  let _ := optionFlatOmegaCPO γ
  exact (@optionKleisli_scottContinuous α β γ).ωScottContinuous

theorem optionKleisli_ωScottContinuous_left {α : Type u} {β : Type v} {γ : Type w}
    (g : β → Option γ) :
    let _ := optionFlatOmegaCPO β
    let _ := optionFlatOmegaCPO γ
    OmegaCompletePartialOrder.ωScottContinuous
      (fun f : α → Option β ↦ optionKleisliComp f g) := by
  dsimp only
  let _ := optionFlatOmegaCPO β
  let _ := optionFlatOmegaCPO γ
  exact (optionKleisli_scottContinuous_left g).ωScottContinuous

theorem optionKleisli_ωScottContinuous_right {α : Type u} {β : Type v} {γ : Type w}
    (f : α → Option β) :
    let _ := optionFlatOmegaCPO γ
    OmegaCompletePartialOrder.ωScottContinuous
      (fun g : β → Option γ ↦ optionKleisliComp f g) := by
  dsimp only
  let _ := optionFlatOmegaCPO γ
  exact (optionKleisli_scottContinuous_right f).ωScottContinuous

/-- Kleene iteration chain starting at `fun _ ↦ none` for an `ω`-Scott-continuous functional. -/
noncomputable def optionFlatKleeneChain {α : Type u} {β : Type v}
    (F : (α → Option β) → (α → Option β))
    (hF : let _ := optionFlatOmegaCPO β; OmegaCompletePartialOrder.ωScottContinuous F) :
    @OmegaCompletePartialOrder.Chain (α → Option β)
      (@Pi.instOmegaCompletePartialOrder α (fun _ ↦ Option β)
        (fun _ ↦ optionFlatOmegaCPO β)).toPreorder :=
  let _ := optionFlatOmegaCPO β
  OmegaCompletePartialOrder.fixedPoints.iterateChain
    ⟨F, hF.monotone⟩ (fun _ ↦ none) (fun _ ↦ optionFlatLe_none_left _)

/-- Kleene least fixed point of an `ω`-Scott-continuous functional on `α → Option β`. -/
noncomputable def optionFlatKleeneLfp {α : Type u} {β : Type v}
    (F : (α → Option β) → (α → Option β))
    (hF : let _ := optionFlatOmegaCPO β; OmegaCompletePartialOrder.ωScottContinuous F) :
    α → Option β :=
  let _ := optionFlatOmegaCPO β
  OmegaCompletePartialOrder.ωSup (optionFlatKleeneChain F hF)

theorem optionFlat_kleeneLfp_apply_some_iff {α : Type u} {β : Type v}
    (F : (α → Option β) → (α → Option β))
    (hF : let _ := optionFlatOmegaCPO β; OmegaCompletePartialOrder.ωScottContinuous F)
    (a : α) (b : β) :
    optionFlatKleeneLfp F hF a = some b ↔ ∃ n : ℕ, F^[n] (fun _ ↦ none) a = some b := by
  let _ := optionFlatOmegaCPO β
  rw [optionFlatKleeneLfp, Pi.ωSup_apply, optionFlat_ωSup_eq_some_iff]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩, fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩⟩

theorem optionFlat_kleeneLfp_fixed {α : Type u} {β : Type v}
    (F : (α → Option β) → (α → Option β))
    (hF : let _ := optionFlatOmegaCPO β; OmegaCompletePartialOrder.ωScottContinuous F) :
    F (optionFlatKleeneLfp F hF) = optionFlatKleeneLfp F hF := by
  let _ := optionFlatOmegaCPO β
  exact OmegaCompletePartialOrder.fixedPoints.ωSup_iterate_mem_fixedPoint
    (OmegaCompletePartialOrder.ContinuousHom.ofFun F hF)
    (fun _ ↦ none) (fun _ ↦ optionFlatLe_none_left _)

theorem optionFlat_park_induction {α : Type u} {β : Type v}
    (F : (α → Option β) → (α → Option β))
    (hF : let _ := optionFlatOmegaCPO β; OmegaCompletePartialOrder.ωScottContinuous F)
    {g : α → Option β}
    (hg : let _ := optionFlatPartialOrder β; F g ≤ g) :
    let _ := optionFlatPartialOrder β
    optionFlatKleeneLfp F hF ≤ g := by
  dsimp only
  let _ := optionFlatOmegaCPO β
  exact OmegaCompletePartialOrder.fixedPoints.ωSup_iterate_le_prefixedPoint
    (OmegaCompletePartialOrder.ContinuousHom.ofFun F hF)
    (fun _ ↦ none) (fun _ ↦ optionFlatLe_none_left _) hg (fun _ ↦ optionFlatLe_none_left _)

theorem optionFlat_kleeneLfp_least {α : Type u} {β : Type v}
    (F : (α → Option β) → (α → Option β))
    (hF : let _ := optionFlatOmegaCPO β; OmegaCompletePartialOrder.ωScottContinuous F)
    {g : α → Option β} (hg : F g = g) :
    let _ := optionFlatPartialOrder β
    optionFlatKleeneLfp F hF ≤ g := by
  dsimp only
  let _ := optionFlatPartialOrder β
  exact optionFlat_park_induction F hF (le_of_eq hg)

/-- Bundle theorem for §1: flat CPO order, directed completeness, compactness, continuity of
`Option.map`/`Option.bind`/Kleisli composition, and Kleene least fixed points with Park
induction. -/
theorem optionFlatOrder_directedSup_bindContinuous {α : Type u} {β : Type v} {γ : Type w}
    (f : α → β) (g : β → Option γ) (k : α → Option β) :
    let _ := optionFlatOmegaCPO α
    let _ := optionFlatOmegaCPO β
    let _ := optionFlatOmegaCPO γ
    (∀ D : Set (Option α), D.Nonempty → DirectedOn (· ≤ ·) D → ∃ u, IsLUB D u) ∧
    (∀ x : Option α, IsCompactElement x) ∧
    (∀ x y z : Option α, ¬ (x < y ∧ y < z)) ∧
    OmegaCompletePartialOrder.ωScottContinuous (Option.map f) ∧
    OmegaCompletePartialOrder.ωScottContinuous
      (fun p : Option β × (β → Option γ) ↦ p.1.bind p.2) ∧
    OmegaCompletePartialOrder.ωScottContinuous
      (fun p : (α → Option β) × (β → Option γ) ↦ optionKleisliComp p.1 p.2) ∧
    (∀ (F : (α → Option β) → (α → Option β))
        (hF : OmegaCompletePartialOrder.ωScottContinuous F),
      F (optionFlatKleeneLfp F hF) = optionFlatKleeneLfp F hF ∧
      ∀ h : α → Option β, F h ≤ h → optionFlatKleeneLfp F hF ≤ h) ∧
    (optionKleisliComp k g = fun a ↦ (k a).bind g) := by
  dsimp only
  let _ := optionFlatOmegaCPO α
  let _ := optionFlatOmegaCPO β
  let _ := optionFlatOmegaCPO γ
  refine ⟨fun D hne hdir ↦ optionFlat_dcpo hne hdir, optionFlat_isCompact,
    optionFlat_no_three_chain, optionMap_ωScottContinuous f, optionBind_ωScottContinuous,
    optionKleisli_ωScottContinuous, fun F hF ↦
      ⟨optionFlat_kleeneLfp_fixed F hF, fun h hh ↦ optionFlat_park_induction F hF hh⟩, ?_⟩
  rfl

/-! ## Section 2: Universal Free-Pointed-Object Adjunction -/

section PointedAdjunction

open CategoryTheory

/-- Explicit free-pointed-object adjunction `typeToPointed.{u} ⊣ forget Pointed.{u}` built from
its unit `Option.some` and counit `Option.elim Y.point id`. -/
def optionPointedAdjunction :
    typeToPointed.{u} ⊣ forget Pointed.{u} where
  unit :=
    { app := fun _ ↦ TypeCat.ofHom Option.some
      naturality := fun _ _ _ ↦ rfl }
  counit :=
    { app := fun Y ↦ ⟨fun o ↦ o.elim Y.point id, rfl⟩
      naturality := fun _ _ f ↦ Pointed.Hom.ext <| funext fun o ↦ by
        cases o with
        | none => exact f.map_point.symm
        | some _ => rfl }
  left_triangle_components _ := Pointed.Hom.ext <| funext fun o ↦ by cases o <;> rfl
  right_triangle_components _ := rfl

theorem optionPointedAdjunction_unit_app (X : Type u) :
    optionPointedAdjunction.{u}.unit.app X = TypeCat.ofHom (Option.some : X → Option X) := by rfl

theorem optionPointedAdjunction_counit_app_toFun (Y : Pointed.{u}) (o : Option Y) :
    (optionPointedAdjunction.{u}.counit.app Y).toFun o = o.elim Y.point id := by rfl

theorem optionPointedAdjunction_homEquiv_apply {X : Type u} {Y : Pointed.{u}}
    (f : typeToPointed.obj X ⟶ Y) (x : X) :
    (optionPointedAdjunction.homEquiv X Y f) x = f.toFun (some x) := by rfl

theorem optionPointedAdjunction_homEquiv_symm_apply {X : Type u} {Y : Pointed.{u}}
    (f : X → Y) (o : Option X) :
    ((optionPointedAdjunction.homEquiv X Y).symm (TypeCat.ofHom f)).toFun o =
      o.elim Y.point f := by
  cases o <;> rfl

theorem optionPointedAdjunction_eq_typeToPointedForgetAdjunction :
    optionPointedAdjunction.{u} = typeToPointedForgetAdjunction.{u} := by
  ext X; rfl

theorem optionPointed_universal_unique {X : Type u} {Y : Pointed.{u}}
    (f : X → Y) (g : typeToPointed.obj X ⟶ Y) :
    (∀ x : X, g.toFun (some x) = f x) ↔
      g = (optionPointedAdjunction.homEquiv X Y).symm (TypeCat.ofHom f) := by
  constructor
  · intro h; apply Pointed.Hom.ext; funext o
    cases o with | none => exact g.map_point | some x => exact h x
  · rintro rfl x; rfl

theorem optionPointed_homEquiv_naturality_left {X' X : Type u} {Y : Pointed.{u}}
    (h : X' → X) (g : typeToPointed.obj X ⟶ Y) :
    optionPointedAdjunction.homEquiv X' Y (typeToPointed.map (TypeCat.ofHom h) ≫ g) =
      TypeCat.ofHom (fun x' ↦ (optionPointedAdjunction.homEquiv X Y g) (h x')) := by rfl

theorem optionPointed_homEquiv_naturality_right {X : Type u} {Y Y' : Pointed.{u}}
    (f : typeToPointed.obj X ⟶ Y) (k : Y ⟶ Y') :
    optionPointedAdjunction.homEquiv X Y' (f ≫ k) =
      TypeCat.ofHom (fun x ↦ k.toFun ((optionPointedAdjunction.homEquiv X Y f) x)) := by rfl

theorem optionPointed_unit_naturality {X Y : Type u} (f : X → Y) :
    TypeCat.ofHom f ≫ optionPointedAdjunction.unit.app Y =
      optionPointedAdjunction.unit.app X ≫
        (typeToPointed ⋙ forget Pointed).map (TypeCat.ofHom f) :=
  optionPointedAdjunction.unit.naturality (TypeCat.ofHom f)

theorem optionPointed_counit_naturality {X Y : Pointed.{u}} (f : X ⟶ Y) :
    (forget Pointed ⋙ typeToPointed).map f ≫ optionPointedAdjunction.counit.app Y =
      optionPointedAdjunction.counit.app X ≫ f :=
  optionPointedAdjunction.counit.naturality f

end PointedAdjunction

/-! ## Section 3: Strength, Traversable, Beck Distributive Law & Exception Recovery -/

/-- Tensorial strength for `Option`. -/
def optionStrength {α : Type u} {β : Type v} : α × Option β → Option (α × β)
  | (_, none) => none
  | (a, some b) => some (a, b)

theorem optionStrength_def {α : Type u} {β : Type v} :
    (@optionStrength α β) = fun p ↦ p.2.map (fun b ↦ (p.1, b)) := by
  funext ⟨_, x⟩; cases x <;> rfl

@[simp]
theorem optionStrength_none {α : Type u} {β : Type v} (a : α) :
    optionStrength (a, (none : Option β)) = none := by rfl

@[simp]
theorem optionStrength_some {α : Type u} {β : Type v} (a : α) (b : β) :
    optionStrength (a, some b) = some (a, b) := by rfl

theorem optionStrength_pure {α : Type u} {β : Type v} (a : α) (b : β) :
    optionStrength (a, (pure b : Option β)) = pure (a, b) := by rfl

theorem optionStrength_snd {α : Type u} {β : Type v} (a : α) (x : Option β) :
    Option.map Prod.snd (optionStrength (a, x)) = x := by cases x <;> rfl

theorem optionStrength_assoc {α : Type u} {β : Type v} {γ : Type w}
    (a : α) (b : β) (z : Option γ) :
    Option.map (fun p : α × β × γ ↦ ((p.1, p.2.1), p.2.2))
        (optionStrength (a, optionStrength (b, z))) =
      optionStrength ((a, b), z) := by cases z <;> rfl

theorem optionStrength_bind {α : Type u} {β : Type v} {γ : Type w}
    (a : α) (x : Option β) (f : β → Option γ) :
    optionStrength (a, x.bind f) =
      (optionStrength (a, x)).bind (fun p ↦ optionStrength (p.1, f p.2)) := by
  cases x <;> rfl

theorem optionStrength_join {α : Type u} {β : Type v} (a : α) (y : Option (Option β)) :
    Option.join (Option.map optionStrength (optionStrength (a, y))) =
      optionStrength (a, Option.join y) := by
  cases y with | none => rfl | some x => cases x <;> rfl

theorem optionStrength_naturality {α : Type u} {α' : Type v} {β : Type w} {β' : Type z}
    (f : α → α') (g : β → β') (a : α) (x : Option β) :
    Option.map (Prod.map f g) (optionStrength (a, x)) =
      optionStrength (f a, Option.map g x) := by cases x <;> rfl

/-- Tensorial costrength for `Option`. -/
def optionStrengthCo {α : Type u} {β : Type v} : Option α × β → Option (α × β)
  | (none, _) => none
  | (some a, b) => some (a, b)

theorem optionStrength_co_def {α : Type u} {β : Type v} :
    (@optionStrengthCo α β) = fun p ↦ p.1.map (fun a ↦ (a, p.2)) := by
  funext ⟨x, _⟩; cases x <;> rfl

@[simp]
theorem optionStrength_co_none {α : Type u} {β : Type v} (b : β) :
    optionStrengthCo ((none : Option α), b) = none := by rfl

@[simp]
theorem optionStrength_co_some {α : Type u} {β : Type v} (a : α) (b : β) :
    optionStrengthCo (some a, b) = some (a, b) := by rfl

theorem optionStrength_co_fst {α : Type u} {β : Type v} (x : Option α) (b : β) :
    Option.map Prod.fst (optionStrengthCo (x, b)) = x := by cases x <;> rfl

theorem optionStrength_co_comm {α : Type u} {β : Type v} (x : Option α) (y : Option β) :
    x.bind (fun a ↦ optionStrength (a, y)) =
      y.bind (fun b ↦ optionStrengthCo (x, b)) := by cases x <;> cases y <;> rfl

@[simp]
theorem option_traverse_none {f : Type u → Type v} [Applicative f] {α : Type w} {β : Type u}
    (g : α → f β) : Option.traverse g none = pure none := by rfl

@[simp]
theorem option_traverse_some {f : Type u → Type v} [Applicative f] {α : Type w} {β : Type u}
    (g : α → f β) (a : α) : Option.traverse g (some a) = some <$> g a := by rfl

theorem option_sequence_eq_traverse_id {f : Type u → Type u} [Applicative f] {α : Type u}
    (x : Option (f α)) : sequence x = Option.traverse id x := by rfl

theorem option_traverse_eq_map_traverse_id {f : Type u → Type v} [Applicative f]
    {α : Type w} {β : Type u} (g : α → f β) (x : Option α) :
    Option.traverse g x = Option.traverse id (x.map g) := by cases x <;> rfl

theorem option_traverse_naturality {F : Type u → Type v} {G : Type u → Type w}
    [Applicative F] [Applicative G] [LawfulApplicative F] [LawfulApplicative G]
    (η : ApplicativeTransformation F G) {α : Type z} {β : Type u} (g : α → F β)
    (x : Option α) :
    η (Option.traverse g x) = Option.traverse (@η _ ∘ g) x := by
  cases x with
  | none => simp [ApplicativeTransformation.preserves_pure]
  | some a => simp [ApplicativeTransformation.preserves_map]

private theorem option_lawfulTraversable_naturality {F G : Type u → Type u}
    [Applicative F] [Applicative G] [LawfulApplicative F] [LawfulApplicative G]
    (η : ApplicativeTransformation F G) {α β : Type u} (g : α → F β) (x : Option α) :
    η (traverse g x) = traverse (@η _ ∘ g) x :=
  LawfulTraversable.naturality η g x

theorem option_traverse_eq_map_id {α : Type w} {β : Type u} (g : α → β) (x : Option α) :
    Option.traverse ((pure : β → Id β) ∘ g) x = pure (x.map g) := by cases x <;> rfl

theorem option_traverse_comp {F : Type u → Type u} {G : Type u → Type v}
    [Applicative F] [Applicative G] [LawfulApplicative G]
    {α : Type w} {β γ : Type u} (f : β → F γ) (g : α → G β) (x : Option α) :
    Option.traverse (Functor.Comp.mk ∘ Functor.map f ∘ g) x =
      Functor.Comp.mk (Option.traverse f <$> Option.traverse g x) := by
  cases x with
  | none => apply Functor.Comp.ext; simp [Functor.Comp.run_mk, map_pure]
  | some a =>
    apply Functor.Comp.ext
    simp [Functor.Comp.run_mk, Functor.Comp.map_mk, Functor.map_map]

theorem option_sequence_comp {F : Type u → Type v} {G : Type v → Type u}
    [Applicative F] [Applicative G] [LawfulApplicative G]
    {α : Type u} (x : Option (G (F α))) :
    Option.traverse id (Functor.Comp.mk <$> x) =
      Functor.Comp.mk (Option.traverse id <$> Option.traverse id x) := by
  cases x with
  | none => apply Functor.Comp.ext; simp [Functor.Comp.run_mk, map_pure]
  | some gx =>
    apply Functor.Comp.ext
    simp [Functor.Comp.run_mk, Functor.Comp.map_mk, Functor.map_map]

/-- Canonical Beck distributive law `Option (m α) → m (Option α)` for a monad `m`. -/
def optionDistribute {m : Type u → Type v} [Monad m] {α : Type u} :
    Option (m α) → m (Option α)
  | none => pure none
  | some mx => some <$> mx

theorem optionDistribute_def {m : Type u → Type v} [Monad m] {α : Type u} :
    (@optionDistribute m _ α) = fun x ↦
      match x with | none => pure none | some mx => some <$> mx := by rfl

@[simp]
theorem optionDistribute_none {m : Type u → Type v} [Monad m] {α : Type u} :
    optionDistribute (none : Option (m α)) = pure none := by rfl

@[simp]
theorem optionDistribute_some {m : Type u → Type v} [Monad m] {α : Type u} (mx : m α) :
    optionDistribute (some mx) = some <$> mx := by rfl

theorem optionDistribute_eq_traverse_id {m : Type u → Type v} [Monad m] {α : Type u}
    (x : Option (m α)) : optionDistribute x = Option.traverse id x := by cases x <;> rfl

theorem optionDistribute_eq_sequence {m : Type u → Type u} [Monad m] {α : Type u}
    (x : Option (m α)) : optionDistribute x = sequence x := by cases x <;> rfl

theorem optionDistribute_naturality {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {α β : Type u} (f : α → β) (x : Option (m α)) :
    optionDistribute (x.map (Functor.map f)) = Option.map f <$> optionDistribute x := by
  cases x with | none => simp | some mx => simp [Functor.map_map]

/-- Beck distributive-law axiom 1: unit of `Option` (`some`). -/
theorem optionDistribute_unit_option {m : Type u → Type v} [Monad m] {α : Type u}
    (mx : m α) : optionDistribute (some mx) = some <$> mx := by rfl

/-- Beck distributive-law axiom 2: unit of `m` (`map pure`). -/
theorem optionDistribute_unit_monad {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {α : Type u} (x : Option α) :
    optionDistribute (x.map (pure : α → m α)) = pure x := by cases x <;> simp

/-- Beck distributive-law axiom 3: multiplication of `Option` (`Option.join`). -/
theorem optionDistribute_join_option {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {α : Type u} (x : Option (Option (m α))) :
    optionDistribute x.join =
      Option.join <$> optionDistribute (x.map optionDistribute) := by
  cases x with
  | none => simp
  | some y => cases y with | none => simp | some mx => simp [Functor.map_map]

/-- Kleisli-bind version of Beck distributive-law axiom 4 for arbitrary `m : Type u → Type v`. -/
theorem optionDistribute_bind_monad {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {α β : Type u} (f : α → m β) (x : Option (m α)) :
    optionDistribute (x.map (· >>= f)) =
      optionDistribute x >>= fun o ↦ optionDistribute (o.map f) := by
  cases x with | none => simp | some mx => simp [map_eq_bind_pure_comp, bind_assoc]

/-- Beck distributive-law axiom 4: multiplication of `m` via `· >>= id`. -/
theorem optionDistribute_join_monad {m : Type u → Type u} [Monad m] [LawfulMonad m]
    {α : Type u} (x : Option (m (m α))) :
    optionDistribute (x.map (· >>= id)) =
      (optionDistribute <$> optionDistribute x) >>= id := by
  rw [optionDistribute_bind_monad id x]
  simp [map_eq_bind_pure_comp, bind_assoc]

/-- Composite monad bind on `m (Option α)` induced by the Beck distributive law. -/
def optionTCompositeBind {m : Type u → Type v} [Monad m] {α β : Type u}
    (x : m (Option α)) (f : α → m (Option β)) : m (Option β) :=
  x >>= fun o ↦ Option.join <$> optionDistribute (o.map f)

theorem optionT_compositeBind_def {m : Type u → Type v} [Monad m] {α β : Type u} :
    (@optionTCompositeBind m _ α β) = fun x f ↦
      x >>= fun o ↦ Option.join <$> optionDistribute (o.map f) := by rfl

theorem optionT_compositeBind_eq_optionT_bind {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {α β : Type u} (x : m (Option α)) (f : α → m (Option β)) :
    optionTCompositeBind x f =
      (OptionT.mk x >>= fun a ↦ OptionT.mk (f a)).run := by
  rw [optionT_compositeBind_def, OptionT.run_bind]
  dsimp [Option.elimM]; congr 1; funext o
  cases o with | none => simp | some a => simp [Functor.map_map]

theorem optionT_kleisli_eq {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {α β γ : Type u} (f : α → OptionT m β) (g : β → OptionT m γ) (a : α) :
    ((f >=> g) a).run =
      optionTCompositeBind (f a).run (fun b ↦ (g b).run) := by
  rw [optionT_compositeBind_eq_optionT_bind]; rfl

theorem optionT_pure_run {m : Type u → Type v} [Monad m] {α : Type u} (a : α) :
    (pure a : OptionT m α).run = pure (some a) := OptionT.run_pure a

theorem optionT_bind_run {m : Type u → Type v} [Monad m] {α β : Type u}
    (x : OptionT m α) (f : α → OptionT m β) :
    (x >>= f).run = x.run >>= fun o ↦ match o with | none => pure none | some a => (f a).run := by
  rw [OptionT.run_bind]; dsimp [Option.elimM]; congr 1; funext o; cases o <;> rfl

theorem optionT_lift_pure {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {α : Type u} (a : α) :
    OptionT.lift (pure a : m α) = pure a := by
  apply OptionT.ext
  simp

theorem optionT_lift_bind {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {α β : Type u} (mx : m α) (f : α → m β) :
    OptionT.lift (mx >>= f) = OptionT.lift mx >>= fun a ↦ OptionT.lift (f a) := by
  apply OptionT.ext
  simp [OptionT.run_bind, Option.elimM]

/-- Lift a natural transformation between monads to `OptionT`. -/
def optionTMapMonad {m : Type u → Type v} {n : Type u → Type w}
    (η : ∀ {α : Type u}, m α → n α) {α : Type u} (x : OptionT m α) : OptionT n α :=
  OptionT.mk (η x.run)

theorem optionT_mapMonad_def {m : Type u → Type v} {n : Type u → Type w}
    (η : ∀ {α : Type u}, m α → n α) {α : Type u} (x : OptionT m α) :
    optionTMapMonad η x = OptionT.mk (η x.run) := by rfl

theorem optionT_mapMonad_pure {m : Type u → Type v} {n : Type u → Type w}
    [Monad m] [Monad n] (η : ∀ {α : Type u}, m α → n α)
    (h_pure : ∀ {α : Type u} (a : α), η (pure a) = pure a) {α : Type u} (a : α) :
    optionTMapMonad η (pure a : OptionT m α) = pure a := by
  apply OptionT.ext
  exact h_pure (some a)

theorem optionT_mapMonad_bind {m : Type u → Type v} {n : Type u → Type w}
    [Monad m] [Monad n] (η : ∀ {α : Type u}, m α → n α)
    (h_pure : ∀ {α : Type u} (a : α), η (pure a) = pure a)
    (h_bind : ∀ {α β : Type u} (x : m α) (f : α → m β), η (x >>= f) = η x >>= fun a ↦ η (f a))
    {α β : Type u} (x : OptionT m α) (f : α → OptionT m β) :
    optionTMapMonad η (x >>= f) =
      optionTMapMonad η x >>= fun a ↦ optionTMapMonad η (f a) := by
  apply OptionT.ext
  rw [optionT_mapMonad_def, OptionT.run_bind]
  change η (x.run >>= fun o ↦ o.elim (pure none) fun a ↦ (f a).run) =
    (optionTMapMonad η x >>= fun a ↦ optionTMapMonad η (f a)).run
  rw [h_bind, OptionT.run_bind]
  dsimp [Option.elimM, optionTMapMonad]
  congr 1; funext o
  cases o with | none => exact h_pure none | some a => rfl

/-- Canonical equivalence between `OptionT (ReaderT ρ m) α` and `ReaderT ρ (OptionT m) α`. -/
def optionTReaderTEquiv {ρ : Type u} {m : Type u → Type v} {α : Type u} :
    OptionT (ReaderT ρ m) α ≃ ReaderT ρ (OptionT m) α where
  toFun x r := OptionT.mk (x.run.run r)
  invFun y := OptionT.mk (ReaderT.mk fun r ↦ (y.run r).run)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem optionT_readerTEquiv_apply {ρ : Type u} {m : Type u → Type v} {α : Type u}
    (x : OptionT (ReaderT ρ m) α) (r : ρ) :
    (optionTReaderTEquiv x).run r = OptionT.mk (x.run.run r) := by rfl

theorem optionT_readerT_pure {ρ : Type u} {m : Type u → Type v} [Monad m]
    {α : Type u} (a : α) :
    optionTReaderTEquiv (pure a : OptionT (ReaderT ρ m) α) = pure a := by rfl

theorem optionT_readerT_bind {ρ : Type u} {m : Type u → Type v} [Monad m]
    {α β : Type u} (x : OptionT (ReaderT ρ m) α) (f : α → OptionT (ReaderT ρ m) β) :
    optionTReaderTEquiv (x >>= f) =
      optionTReaderTEquiv x >>= fun a ↦ optionTReaderTEquiv (f a) := by
  apply ReaderT.ext; intro r; apply OptionT.ext
  rw [ReaderT.run_bind]
  simp only [optionT_readerTEquiv_apply, OptionT.run_bind, OptionT.run_mk, Option.elimM]
  rw [ReaderT.run_bind]
  congr 1; funext o; cases o <;> rfl

/-- Exception recovery on `Option`: `x <|> y`. -/
def optionRecover {α : Type u} (x y : Option α) : Option α := x <|> y

theorem optionRecover_def {α : Type u} :
    (@optionRecover α) = fun x y ↦ x <|> y := by rfl

@[simp]
theorem optionRecover_none_left {α : Type u} (y : Option α) :
    optionRecover none y = y := by rfl

@[simp]
theorem optionRecover_none_right {α : Type u} (x : Option α) :
    optionRecover x none = x := by cases x <;> rfl

@[simp]
theorem optionRecover_some_left {α : Type u} (a : α) (y : Option α) :
    optionRecover (some a) y = some a := by rfl

theorem optionRecover_assoc {α : Type u} (x y z : Option α) :
    optionRecover (optionRecover x y) z = optionRecover x (optionRecover y z) := by
  cases x <;> rfl

theorem optionRecover_map {α : Type u} {β : Type v} (f : α → β) (x y : Option α) :
    (optionRecover x y).map f = optionRecover (x.map f) (y.map f) := by cases x <;> rfl

theorem optionRecover_bind_left_distrib {α : Type u} {β : Type v}
    (x : Option α) (f g : α → Option β) :
    x.bind (fun a ↦ optionRecover (f a) (g a)) =
      optionRecover (x.bind f) (x.bind g) := by cases x <;> rfl

theorem optionRecover_le_left {α : Type u} (x y : Option α) :
    OptionFlatLe x (optionRecover x y) := by cases x <;> simp [OptionFlatLe]

theorem optionRecover_mono_right {α : Type u} (x : Option α) :
    let _ := optionFlatPartialOrder α
    Monotone (optionRecover x) := by
  dsimp only; let _ := optionFlatPartialOrder α; intro y₁ y₂ hy
  cases x with | none => exact hy | some a => exact optionFlatLe_refl (some a)

/-- Exception recovery on `OptionT m`: executes `x` and falls back to `y` on `none`. -/
def optionTRecover {m : Type u → Type v} [Monad m] {α : Type u}
    (x y : OptionT m α) : OptionT m α :=
  OptionT.mk (x.run >>= fun o ↦ match o with | some a => pure (some a) | none => y.run)

theorem optionTRecover_def {m : Type u → Type v} [Monad m] {α : Type u} :
    (@optionTRecover m _ α) = fun x y ↦
      OptionT.mk (x.run >>= fun o ↦ match o with | some a => pure (some a) | none => y.run) := by
  rfl

theorem optionTRecover_failure_left {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {α : Type u} (y : OptionT m α) :
    optionTRecover (OptionT.mk (pure none)) y = y := by
  apply OptionT.ext; simp [optionTRecover]

theorem optionTRecover_failure_right {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {α : Type u} (x : OptionT m α) :
    optionTRecover x (OptionT.mk (pure none)) = x := by
  apply OptionT.ext; simp only [optionTRecover, OptionT.run_mk]
  conv_rhs => rw [← bind_pure x.run]
  congr 1; funext o; cases o <;> rfl

theorem optionTRecover_pure_left {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {α : Type u} (a : α) (y : OptionT m α) :
    optionTRecover (pure a) y = pure a := by
  apply OptionT.ext; simp [optionTRecover]

theorem optionTRecover_assoc {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {α : Type u} (x y z : OptionT m α) :
    optionTRecover (optionTRecover x y) z = optionTRecover x (optionTRecover y z) := by
  apply OptionT.ext; simp only [optionTRecover, OptionT.run_mk, bind_assoc]
  congr 1; funext o; cases o with | none => rfl | some a => simp

theorem optionTRecover_map {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {α β : Type u} (f : α → β) (x y : OptionT m α) :
    f <$> optionTRecover x y = optionTRecover (f <$> x) (f <$> y) := by
  apply OptionT.ext
  rw [OptionT.run_map, optionTRecover_def, optionTRecover_def]
  simp only [OptionT.run_mk]
  rw [OptionT.run_map, OptionT.run_map, map_eq_bind_pure_comp, map_eq_bind_pure_comp,
    map_eq_bind_pure_comp, bind_assoc, bind_assoc]
  congr 1; funext o; cases o <;> simp

/-! ### Non-vacuity and Sharpness Witnesses -/

attribute [-instance] instLEOption instLTOption in
private theorem optionFlat_chain_witness_fin2 :
    let _ := optionFlatOmegaCPO (Fin 2)
    let c : OmegaCompletePartialOrder.Chain (Option (Fin 2)) :=
      ⟨fun n ↦ if n = 0 then none else some 0, fun i j hij ↦ by
        cases i with
        | zero => simp [optionFlatPartialOrder_le_iff]
        | succ _ =>
          have hj : j ≠ 0 := by omega
          simp [hj]⟩
    OmegaCompletePartialOrder.ωSup c = some 0 ∧ (none : Option (Fin 2)) < some 0 := by
  dsimp only; let _ := optionFlatOmegaCPO (Fin 2); refine ⟨?_, by simp⟩
  rw [optionFlat_ωSup_eq_some_iff]; exact ⟨1, rfl⟩

attribute [-instance] instLEOption instLTOption in
private theorem optionFlat_chain_witness_nat :
    let _ := optionFlatPartialOrder ℕ
    ¬ IsChain (· ≤ ·) ({some 0, some 1} : Set (Option ℕ)) ∧
      (none : Option ℕ) < some 0 := by
  dsimp only; let _ := optionFlatPartialOrder ℕ; refine ⟨?_, by simp⟩
  intro h
  have hne : (some 0 : Option ℕ) ≠ some 1 := by decide
  have h01 := h (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _)) hne
  rcases h01 with hle | hle
  · change OptionFlatLe (some 0) (some 1) at hle; simp at hle
  · change OptionFlatLe (some 1) (some 0) at hle; simp at hle

theorem optionFlat_pair_not_directedOn :
    ¬ DirectedOn OptionFlatLe ({some (0 : ℕ), some 1} : Set (Option ℕ)) := by
  rw [optionFlat_directedOn_iff]
  intro h; exact absurd (h 0 1 (by simp) (by simp)) (by decide)

private theorem optionT_distribute_witness :
    optionDistribute (some ([1, 2] : List ℕ)) = [some 1, some 2] ∧
      optionDistribute (none : Option (List ℕ)) = [none] ∧
      optionTCompositeBind [some (1 : ℕ), none] (fun n ↦ [some (n + 10)]) =
        [some 11, none] := by
  refine ⟨rfl, rfl, ?_⟩; simp [optionTCompositeBind]

theorem optionRecover_bind_after_failure_ne_none :
    ((optionRecover none (some (1 : ℕ))).bind (fun n ↦ some (n + 1))) ≠ none := by decide

theorem optionRecover_bind_right_not_distrib :
    let f : ℕ → Option ℕ := fun n ↦ if n = 0 then none else some (n + 10)
    (optionRecover (some 0) (some 1)).bind f ≠
      optionRecover ((some 0).bind f) ((some 1).bind f) := by decide

theorem optionRecover_not_monotone_left :
    OptionFlatLe none (some (0 : ℕ)) ∧
      ¬ OptionFlatLe (optionRecover none (some 1)) (optionRecover (some 0) (some 1)) := by
  refine ⟨optionFlatLe_none_left _, ?_⟩; simp [OptionFlatLe]

/-- Bundle theorem for §§2–3: free-pointed adjunction universal property, tensorial strength,
universe-polymorphic `Option.traverse`, all four Beck distributive-law axioms, `OptionT` composite
bind & `ReaderT` equivalence, and exception-recovery absorption laws with negative sharpness. -/
theorem optionMonad_applicativeDistributive_laws
    {F : Type u → Type u} {G : Type u → Type v} {m : Type u → Type u}
    [Applicative F] [Applicative G] [LawfulApplicative G]
    [Monad m] [LawfulMonad m] :
    (∀ {X : Type u} {Y : Pointed.{u}} (h : X → Y)
        (φ : typeToPointed.obj X ⟶ Y),
      (∀ z : X, φ.toFun (some z) = h z) ↔
        φ = (optionPointedAdjunction.homEquiv X Y).symm (TypeCat.ofHom h)) ∧
    (∀ {α β γ : Type u} (a : α) (x : Option β) (s : β → Option γ),
      optionStrength (a, x.bind s) =
        (optionStrength (a, x)).bind (fun p ↦ optionStrength (p.1, s p.2))) ∧
    (∀ {α : Type u} (ox : Option α),
      Option.traverse (pure : α → Id α) ox = pure ox) ∧
    (∀ {α β γ : Type u} (f : β → F γ) (g : α → G β) (ox : Option α),
      Option.traverse (Functor.Comp.mk ∘ Functor.map f ∘ g) ox =
        Functor.Comp.mk (Option.traverse f <$> Option.traverse g ox)) ∧
    (∀ {α : Type u} (mx : m α), optionDistribute (some mx) = some <$> mx) ∧
    (∀ {α : Type u} (x : Option α),
      optionDistribute (x.map (pure : α → m α)) = pure x) ∧
    (∀ {α : Type u} (xo : Option (Option (m α))),
      optionDistribute xo.join =
        Option.join <$> optionDistribute (xo.map optionDistribute)) ∧
    (∀ {α : Type u} (xm : Option (m (m α))),
      optionDistribute (xm.map (· >>= id)) =
        (optionDistribute <$> optionDistribute xm) >>= id) ∧
    (∀ {α β : Type u} (xmopt : m (Option α)) (k : α → m (Option β)),
      optionTCompositeBind xmopt k =
        (OptionT.mk xmopt >>= fun z ↦ OptionT.mk (k z)).run) ∧
    (∀ {α β : Type u} (a : α) (u v w : Option α) (h₁ h₂ : α → Option β),
      optionRecover none v = v ∧ optionRecover u none = u ∧
        optionRecover (some a) v = some a ∧
        optionRecover (optionRecover u v) w = optionRecover u (optionRecover v w) ∧
        u.bind (fun z ↦ optionRecover (h₁ z) (h₂ z)) =
          optionRecover (u.bind h₁) (u.bind h₂)) ∧
    ((none <|> some (1 : ℕ)).bind (fun n ↦ some (n + 1)) ≠ none) ∧
    (∀ {α β ρ : Type u} (a : α) (rx : OptionT (ReaderT ρ m) α)
        (rk : α → OptionT (ReaderT ρ m) β),
      optionTReaderTEquiv (pure a : OptionT (ReaderT ρ m) α) = pure a ∧
        optionTReaderTEquiv (rx >>= rk) =
          optionTReaderTEquiv rx >>= fun z ↦ optionTReaderTEquiv (rk z)) := by
  refine ⟨fun h φ ↦ optionPointed_universal_unique h φ,
    fun a x s ↦ optionStrength_bind a x s,
    fun ox ↦ Option.id_traverse ox,
    fun f g ox ↦ option_traverse_comp f g ox,
    fun mx ↦ optionDistribute_unit_option mx,
    fun x ↦ optionDistribute_unit_monad x,
    fun xo ↦ optionDistribute_join_option xo,
    fun xm ↦ optionDistribute_join_monad xm,
    fun xmopt k ↦ optionT_compositeBind_eq_optionT_bind xmopt k,
    fun a u v w h₁ h₂ ↦ ⟨optionRecover_none_left v, optionRecover_none_right u,
      optionRecover_some_left a v, optionRecover_assoc u v w,
      optionRecover_bind_left_distrib u h₁ h₂⟩,
    ?_,
    fun a rx rk ↦ ⟨optionT_readerT_pure a, optionT_readerT_bind rx rk⟩⟩
  change ((optionRecover none (some (1 : ℕ))).bind (fun n ↦ some (n + 1))) ≠ none
  exact optionRecover_bind_after_failure_ne_none

end PaperLib.Data.Option.FlatDomain
