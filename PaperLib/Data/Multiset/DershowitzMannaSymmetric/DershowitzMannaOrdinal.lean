/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Data.Multiset.DershowitzManna
public import PaperLib.SetTheory.Ordinal.FormalCantor

import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Multiset.Sort

/-!
# Dershowitz–Manna Well-Foundedness, Order Type $\omega^\alpha$, and $\varepsilon_0$

This module develops the structural, order-theoretic, and ordinal-theoretic theory of the
Dershowitz–Manna multiset order over preorders and well-ordered linear orders, proved using only
standard Lean axioms:
- equivalence of `Multiset.IsDershowitzMannaLT` with `Relation.TransGen OneStepMultisetLT`, plus
  strict additive cancellation and monotonicity (`dershowitzManna_transitivity_strictCancelMono`);
- the well-foundedness characterization `dershowitzManna_strictOrder_isWellFounded_iff`, with
  descending-chain and minimal-element forms;
- the linear-order wrapper `DMOrder α` (`dmOrderEquivCantorNormalForm`) and initial-segment
  isomorphisms onto $\mathrm{Iio}(\omega^\alpha)$ (`dmOrderIioEquivIioOmegaPow`, `typeLT_dmOrder`);
- the type `NestedMultiset` (`NestedMultiset ≃ Multiset NestedMultiset`), its recursive
  Dershowitz–Manna linear well-order, and `nestedMultisetEquivIioEpsilonZero` onto
  $\mathrm{Iio}(\varepsilon_0)$;
- MacMahon monotonicity on `Multiset ℕ`, submultiset well-ordering, Ackermann worklist
  termination, and Kirby–Paris Hydra termination.

## Main definitions

- `PaperLib.Data.Multiset.OneStepMultisetLT`: one-step replacement of one element by strictly
  smaller elements.
- `PaperLib.Data.Multiset.DMOrder`: linear-order wrapper around `Multiset α` ordered by descending
  formal Cantor normal form.
- `PaperLib.Data.Multiset.dmOrderEquivCantorNormalForm`,
  `PaperLib.Data.Multiset.dmOrderIioEquivIioOmegaPow`: order isomorphisms with formal Cantor
  normal forms and $\mathrm{Iio}(\omega^\alpha)$.
- `PaperLib.Data.Multiset.NestedMultiset`, `PaperLib.Data.Multiset.NestedMultiset.nestedLT`,
  `PaperLib.Data.Multiset.nestedMultisetEquivIioEpsilonZero`: hereditarily finite nested multisets
  and their order isomorphism with $\mathrm{Iio}(\varepsilon_0)$.
- `PaperLib.Data.Multiset.AckermannWorklistStep`, `PaperLib.Data.Multiset.HydraStep`,
  `PaperLib.Data.Multiset.HydraBattleStep`: Ackermann worklist and Kirby–Paris Hydra transitions.

## Main results

- `PaperLib.Data.Multiset.transGen_oneStepMultisetLT_iff_isDershowitzMannaLT`,
  `PaperLib.Data.Multiset.dershowitzManna_transitivity_strictCancelMono`,
  `PaperLib.Data.Multiset.isDershowitzMannaLT_add_right_iff`,
  `PaperLib.Data.Multiset.isDershowitzMannaLT_add_left_iff`: one-step characterization and
  strict additive cancellation.
- `PaperLib.Data.Multiset.dershowitzManna_strictOrder_isWellFounded_iff`,
  `PaperLib.Data.Multiset.exists_descending_chain_of_not_wellFounded`,
  `PaperLib.Data.Multiset.exists_minimal_of_wellFounded`,
  `PaperLib.Data.Multiset.wellFounded_iff_forall_nonempty_has_minimal_multiset`: well-foundedness
  characterizations.
- `PaperLib.Data.Multiset.typeLT_dmOrder`, `PaperLib.Data.Multiset.typeLT_nestedMultiset`,
  `PaperLib.Data.Multiset.nestedMultiset_cantorNormalForm_omegaPowIso`: exact ordinal order types
  $\omega^\alpha$ and $\varepsilon_0$.
- `PaperLib.Data.Multiset.multiset_sum_lt_of_dmLT`,
  `PaperLib.Data.Multiset.wellFounded_submultiset_lt`,
  `PaperLib.Data.Multiset.wellFounded_ackermannWorklistStep`,
  `PaperLib.Data.Multiset.wellFounded_hydraBattleStep`,
  `PaperLib.Data.Multiset.hydra_terminates`: MacMahon monotonicity and termination theorems.

## References

- N. Dershowitz and Z. Manna, *Proving termination with multiset orderings*, Communications of the
  ACM **22** (1979), no. 8, 465–476, `doi:10.1145/359138.359142`.
- L. Kirby and J. Paris, *Accessible independence results for Peano arithmetic*, Bulletin of the
  London Mathematical Society **14** (1982), no. 4, 285–293, `doi:10.1112/blms/14.4.285`.
- F. Baader and T. Nipkow, *Term Rewriting and All That*, Cambridge University Press, 1998,
  `ISBN 978-0-521-45520-6`.
-/

public section

namespace PaperLib.Data.Multiset

universe u v

/-! ### Section 1: One-step reductions, strict cancellation, and monotonicity -/

section OneStepAndCancellation

variable {α : Type u} [Preorder α] {M N P K X Y Z : Multiset α} {a b : α}

/-- One-step Dershowitz–Manna reduction: `M` is obtained from `N` by replacing a single element
`a` in `N` with a finite multiset `Y` of elements strictly smaller than `a`. -/
def OneStepMultisetLT (M N : Multiset α) : Prop :=
  ∃ X Y, ∃ a : α, M = X + Y ∧ N = X + {a} ∧ ∀ y ∈ Y, y < a

/-- Unapplied definitional equation for `OneStepMultisetLT`. -/
theorem oneStepMultisetLT_def : (OneStepMultisetLT : Multiset α → Multiset α → Prop) =
    fun M N ↦ ∃ X Y, ∃ a : α, M = X + Y ∧ N = X + {a} ∧ ∀ y ∈ Y, y < a := by funext M N; rfl

/-- Unfolding characterization of `OneStepMultisetLT`. -/
theorem oneStepMultisetLT_iff :
    OneStepMultisetLT M N ↔ ∃ X Y, ∃ a : α, M = X + Y ∧ N = X + {a} ∧ ∀ y ∈ Y, y < a := by rfl

/-- Right addition preserves `OneStepMultisetLT`. -/
theorem oneStepMultisetLT_add_right (h : OneStepMultisetLT M N) :
    OneStepMultisetLT (M + K) (N + K) := by
  rcases h with ⟨X, Y, a, rfl, rfl, hYa⟩
  exact ⟨X + K, Y, a, add_right_comm X Y K, add_right_comm X {a} K, hYa⟩

/-- Left addition preserves `OneStepMultisetLT`. -/
theorem oneStepMultisetLT_add_left (h : OneStepMultisetLT M N) :
    OneStepMultisetLT (K + M) (K + N) := by
  rw [add_comm K M, add_comm K N]; exact oneStepMultisetLT_add_right h

/-- Every one-step reduction implies `Multiset.IsDershowitzMannaLT`. -/
theorem oneStepMultisetLT_imp_isDershowitzMannaLT (h : OneStepMultisetLT M N) :
    Multiset.IsDershowitzMannaLT M N := by
  rcases h with ⟨X, Y, a, rfl, rfl, hYa⟩
  exact PaperLib.Data.Multiset.isDershowitzMannaLT_of_singleton_replace hYa

/-- `OneStepMultisetLT` is irreflexive over any preorder. -/
theorem oneStepMultisetLT_irrefl : ¬ OneStepMultisetLT M M :=
  fun h ↦ isDershowitzMannaLT_irrefl (oneStepMultisetLT_imp_isDershowitzMannaLT h)

/-- **One-step reduction equivalence**: over any preorder, `Multiset.IsDershowitzMannaLT`
coincides with the transitive closure of `OneStepMultisetLT`. -/
theorem transGen_oneStepMultisetLT_iff_isDershowitzMannaLT :
    Relation.TransGen OneStepMultisetLT M N ↔ Multiset.IsDershowitzMannaLT M N := by
  constructor
  · exact fun h ↦ h.trans_induction_on
      (fun hS ↦ oneStepMultisetLT_imp_isDershowitzMannaLT hS) (fun _ _ h₁ h₂ ↦ h₁.trans h₂)
  · classical
    rintro ⟨X, Y, Z, hZ, hM, hN, hYZ⟩
    induction Z using Multiset.induction_on generalizing X Y M N with
    | empty => exact absurd rfl hZ
    | cons z Z ih =>
      obtain rfl | hZ' := eq_or_ne Z 0
      · refine Relation.TransGen.single ⟨X, Y, z, hM, hN, fun y hy ↦ ?_⟩
        obtain ⟨w, hw, hyw⟩ := hYZ y hy
        exact (Multiset.mem_cons.mp hw).elim (· ▸ hyw)
          (fun hw0 ↦ (Multiset.notMem_zero w hw0).elim)
      · let Y' : Multiset α := Y.filter (· < z)
        have hM' : M = (X + Y') + (Y - Y') := by
          rw [add_assoc, add_tsub_cancel_of_le (Multiset.filter_le _ _), hM]
        have hYZ' : ∀ y ∈ Y - Y', ∃ w ∈ Z, y < w := fun y hy ↦ by
          rw [Multiset.sub_filter_eq_filter_not, Multiset.mem_filter] at hy
          obtain ⟨w, hw, hyw⟩ := hYZ y hy.1
          exact (Multiset.mem_cons.mp hw).elim (fun h ↦ absurd (h ▸ hyw) hy.2) (⟨w, ·, hyw⟩)
        have hN' : N = (X + Z) + {z} := by
          rw [hN, Multiset.add_cons, ← Multiset.singleton_add]; ac_rfl
        exact Relation.TransGen.tail (ih (X + Y') (Y - Y') hZ' hM' rfl hYZ')
          ⟨X + Z, Y', z, add_right_comm X Y' Z, hN', fun y hy ↦ (Multiset.mem_filter.mp hy).2⟩

/-- Single-element cancellation for `Multiset.IsDershowitzMannaLT` over any preorder. -/
theorem isDershowitzMannaLT_of_cons_lt_cons (h : Multiset.IsDershowitzMannaLT (a ::ₘ M) (a ::ₘ N)) :
    Multiset.IsDershowitzMannaLT M N := by
  classical
  rcases h with ⟨X, Y, Z, hZ, hM, hN, hYZ⟩
  by_cases haX : a ∈ X
  · have hX := Multiset.cons_erase haX
    rw [← hX, Multiset.cons_add, Multiset.cons_inj_right] at hM hN
    exact ⟨X.erase a, Y, Z, hZ, hM, hN, hYZ⟩
  · have haY : a ∈ Y := (Multiset.mem_add.mp (hM ▸ Multiset.mem_cons_self a M)).resolve_left haX
    have haZ : a ∈ Z := (Multiset.mem_add.mp (hN ▸ Multiset.mem_cons_self a N)).resolve_left haX
    have hY := Multiset.cons_erase haY; have hZeq := Multiset.cons_erase haZ
    rw [← hY, Multiset.add_cons, Multiset.cons_inj_right] at hM
    rw [← hZeq, Multiset.add_cons, Multiset.cons_inj_right] at hN
    obtain ⟨w, hw, haw⟩ := hYZ a haY
    have hwZ' : w ∈ Z.erase a := (Multiset.mem_cons.mp (hZeq.symm ▸ hw)).resolve_left
      (fun hEq ↦ lt_irrefl a (by rwa [hEq] at haw))
    refine ⟨X, Y.erase a, Z.erase a,
      fun h0 ↦ by rw [h0] at hwZ'; exact Multiset.notMem_zero w hwZ', hM, hN, fun y hy ↦ ?_⟩
    obtain ⟨z, hz, hyz⟩ := hYZ y (Multiset.mem_of_le (Multiset.erase_le a Y) hy)
    exact (Multiset.mem_cons.mp (hZeq.symm ▸ hz)).elim (fun h ↦ ⟨w, hwZ', (h ▸ hyz).trans haw⟩)
      (⟨z, ·, hyz⟩)

/-- Single-element cons cancellation equivalence for `Multiset.IsDershowitzMannaLT`. -/
@[scoped simp] theorem isDershowitzMannaLT_cons_iff :
    Multiset.IsDershowitzMannaLT (a ::ₘ M) (a ::ₘ N) ↔ Multiset.IsDershowitzMannaLT M N :=
  ⟨isDershowitzMannaLT_of_cons_lt_cons, isDershowitzMannaLT_cons_cons⟩

/-- Right additive cancellation equivalence for `Multiset.IsDershowitzMannaLT`. -/
@[scoped simp] theorem isDershowitzMannaLT_add_right_iff :
    Multiset.IsDershowitzMannaLT (M + K) (N + K) ↔ Multiset.IsDershowitzMannaLT M N := by
  refine ⟨fun h ↦ ?_, isDershowitzMannaLT_add_right⟩
  induction K using Multiset.induction_on with
  | empty => simpa only [add_zero] using h
  | cons a K ih =>
    rw [Multiset.add_cons, Multiset.add_cons, isDershowitzMannaLT_cons_iff] at h; exact ih h

/-- Left additive cancellation equivalence for `Multiset.IsDershowitzMannaLT`. -/
@[scoped simp] theorem isDershowitzMannaLT_add_left_iff :
    Multiset.IsDershowitzMannaLT (K + M) (K + N) ↔ Multiset.IsDershowitzMannaLT M N := by
  rw [add_comm K M, add_comm K N, isDershowitzMannaLT_add_right_iff]

/-- Right additive cancellation equivalence for `PaperLib.Data.Multiset.IsDershowitzMannaLE`. -/
@[scoped simp] theorem isDershowitzMannaLE_add_right_iff :
    IsDershowitzMannaLE (M + K) (N + K) ↔ IsDershowitzMannaLE M N := by
  rw [isDershowitzMannaLE_iff, isDershowitzMannaLE_iff,
    add_left_inj, isDershowitzMannaLT_add_right_iff]

/-- Left additive cancellation equivalence for `PaperLib.Data.Multiset.IsDershowitzMannaLE`. -/
@[scoped simp] theorem isDershowitzMannaLE_add_left_iff :
    IsDershowitzMannaLE (K + M) (K + N) ↔ IsDershowitzMannaLE M N := by
  rw [add_comm K M, add_comm K N, isDershowitzMannaLE_add_right_iff]

/-- Single-element cons cancellation equivalence for
`PaperLib.Data.Multiset.IsDershowitzMannaLE`. -/
@[scoped simp] theorem isDershowitzMannaLE_cons_iff :
    IsDershowitzMannaLE (a ::ₘ M) (a ::ₘ N) ↔ IsDershowitzMannaLE M N := by
  rw [← Multiset.singleton_add a M, ← Multiset.singleton_add a N,
    isDershowitzMannaLE_add_left_iff]

private lemma map_pullback_add {α : Type u} {β : Type v} (f : α → β) :
    ∀ {M : Multiset α} {X' Y' : Multiset β}, M.map f = X' + Y' →
      ∃ X Y : Multiset α, M = X + Y ∧ X.map f = X' ∧ Y.map f = Y' := by
  classical
  intro M; induction M using Multiset.induction_on with
  | empty =>
    intro X' Y' h; rw [Multiset.map_zero] at h
    obtain ⟨rfl, rfl⟩ := add_eq_zero.mp h.symm; exact ⟨0, 0, rfl, rfl, rfl⟩
  | cons a M ih =>
    intro X' Y' h; rw [Multiset.map_cons] at h
    rcases Multiset.mem_add.mp (h ▸ Multiset.mem_cons_self (f a) (M.map f)) with haX | haY
    · have hX' := Multiset.cons_erase haX
      rw [← hX', Multiset.cons_add, Multiset.cons_inj_right] at h
      obtain ⟨X, Y, rfl, hXf, hYf⟩ := ih h
      exact ⟨a ::ₘ X, Y, (Multiset.cons_add a X Y).symm, by rw [Multiset.map_cons, hXf, hX'], hYf⟩
    · have hY' := Multiset.cons_erase haY
      rw [← hY', Multiset.add_cons, Multiset.cons_inj_right] at h
      obtain ⟨X, Y, rfl, hXf, hYf⟩ := ih h
      exact ⟨X, a ::ₘ Y, (Multiset.add_cons a X Y).symm, hXf, by rw [Multiset.map_cons, hYf, hY']⟩

/-- Pushing forward along an order embedding `f : α ↪o β` preserves and reflects
`Multiset.IsDershowitzMannaLT` over any preorders. -/
theorem isDershowitzMannaLT_map_orderEmbedding_iff {β : Type v} [Preorder β] (f : α ↪o β) :
    Multiset.IsDershowitzMannaLT (M.map f) (N.map f) ↔ Multiset.IsDershowitzMannaLT M N := by
  refine ⟨fun h ↦ ?_, isDershowitzMannaLT_map f.strictMono⟩; classical
  rcases h with ⟨X', Y', Z', hZ', hMf, hNf, hYZ'⟩
  obtain ⟨X₁, Y, rfl, hX₁, rfl⟩ := map_pullback_add f hMf
  obtain ⟨X₂, Z, hNXZ, hX₂, rfl⟩ := map_pullback_add f hNf
  have hXeq : X₁ = X₂ := Multiset.map_injective f.injective (hX₁.trans hX₂.symm)
  subst hXeq; refine ⟨X₁, Y, Z, fun h0 ↦ hZ' (by subst h0; simp), rfl, hNXZ, fun y hy ↦ ?_⟩
  obtain ⟨w, hw, hfyw⟩ := hYZ' (f y) (Multiset.mem_map_of_mem f hy)
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw; exact ⟨z, hz, f.lt_iff_lt.mp hfyw⟩

/-- **Transitivity, strict cancellation, and strict monotonicity** for the Dershowitz–Manna
multiset order over any preorder. -/
theorem dershowitzManna_transitivity_strictCancelMono :
    (∀ {M N P : Multiset α}, Multiset.IsDershowitzMannaLT M N →
      Multiset.IsDershowitzMannaLT N P → Multiset.IsDershowitzMannaLT M P) ∧
    (∀ (M N K : Multiset α),
      Multiset.IsDershowitzMannaLT (M + K) (N + K) ↔ Multiset.IsDershowitzMannaLT M N) ∧
    (∀ (M N K : Multiset α),
      IsDershowitzMannaLE (M + K) (N + K) ↔ IsDershowitzMannaLE M N) ∧
    (∀ {M₁ N₁ M₂ N₂ : Multiset α}, Multiset.IsDershowitzMannaLT M₁ N₁ →
      IsDershowitzMannaLE M₂ N₂ → Multiset.IsDershowitzMannaLT (M₁ + M₂) (N₁ + N₂)) :=
  ⟨fun h₁ h₂ ↦ h₁.trans h₂, fun _ _ _ ↦ isDershowitzMannaLT_add_right_iff,
   fun _ _ _ ↦ isDershowitzMannaLE_add_right_iff,
   fun h₁ h₂ ↦ IsDershowitzMannaLT.add_of_lt_of_le h₁ h₂⟩

end OneStepAndCancellation

/-! ### Section 2: Well-foundedness characterization -/

section WellFoundedness

variable {α : Type u} [Preorder α]

/-- **Dershowitz–Manna well-foundedness theorem**: over any preorder `α`, the strict
Dershowitz–Manna order on `Multiset α` is well-founded iff `<` on `α` is well-founded. -/
theorem dershowitzManna_strictOrder_isWellFounded_iff :
    WellFounded (Multiset.IsDershowitzMannaLT : Multiset α → Multiset α → Prop) ↔
      WellFounded ((· < ·) : α → α → Prop) := by
  constructor
  · exact fun hwf ↦ Subrelation.wf (fun hab ↦ isDershowitzMannaLT_of_lt_singleton hab)
      (InvImage.wf (fun a : α ↦ ({a} : Multiset α)) hwf)
  · intro hwf; have : WellFoundedLT α := hwf; exact Multiset.wellFounded_isDershowitzMannaLT

/-- Non-well-foundedness of `<` on `α` yields an infinite strictly descending chain for
`Multiset.IsDershowitzMannaLT`. -/
theorem exists_descending_chain_of_not_wellFounded (h : ¬ WellFounded ((· < ·) : α → α → Prop)) :
    ∃ f : ℕ → Multiset α, ∀ n : ℕ, Multiset.IsDershowitzMannaLT (f (n + 1)) (f n) := by
  have hnotwf := mt dershowitzManna_strictOrder_isWellFounded_iff.mp h
  rw [wellFounded_iff_isEmpty_descending_chain, not_isEmpty_iff] at hnotwf
  exact ⟨hnotwf.some.1, hnotwf.some.2⟩

/-- Well-foundedness of `Multiset.IsDershowitzMannaLT` is equivalent to the absence of infinite
descending chains. -/
theorem wellFounded_isDershowitzMannaLT_iff_isEmpty_descending_chain :
    WellFounded (Multiset.IsDershowitzMannaLT : Multiset α → Multiset α → Prop) ↔
      IsEmpty { f : ℕ → Multiset α // ∀ n : ℕ, Multiset.IsDershowitzMannaLT (f (n + 1)) (f n) } :=
  wellFounded_iff_isEmpty_descending_chain

/-- Every nonempty set of multisets over a well-founded preorder has a `IsDershowitzMannaLT`-minimal
element. -/
theorem exists_minimal_of_wellFounded
    (h : WellFounded ((· < ·) : α → α → Prop)) (S : Set (Multiset α)) (hS : S.Nonempty) :
    ∃ M ∈ S, ∀ N ∈ S, ¬ Multiset.IsDershowitzMannaLT N M :=
  (dershowitzManna_strictOrder_isWellFounded_iff.mpr h).has_min S hS

/-- Well-foundedness of `<` on `α` is equivalent to every nonempty subset of `Multiset α` having a
`IsDershowitzMannaLT`-minimal element. -/
theorem wellFounded_iff_forall_nonempty_has_minimal_multiset :
    WellFounded ((· < ·) : α → α → Prop) ↔ ∀ S : Set (Multiset α),
      S.Nonempty → ∃ M ∈ S, ∀ N ∈ S, ¬ Multiset.IsDershowitzMannaLT N M := by
  rw [← dershowitzManna_strictOrder_isWellFounded_iff, WellFounded.wellFounded_iff_has_min]

end WellFoundedness

/-! ### Section 3: Linear-order wrapper `DMOrder` and Cantor normal forms $\omega^\alpha$ -/

/-- Wrapper around `Multiset α` equipped with the total Dershowitz–Manna linear order via
lexicographic comparison of descending-sorted lists. -/
@[ext]
structure DMOrder (α : Type u) : Type u where
  /-- The underlying multiset. -/
  toMultiset : Multiset α

namespace DMOrder

/-- Embeds a finite multiset into `DMOrder α`. -/
@[expose] def ofMultiset {α : Type u} (M : Multiset α) : DMOrder α := ⟨M⟩

@[simp, grind =] theorem toMultiset_ofMultiset {α : Type u} (M : Multiset α) :
    (ofMultiset M).toMultiset = M := rfl

@[simp, grind =] theorem ofMultiset_toMultiset {α : Type u} (x : DMOrder α) :
    ofMultiset x.toMultiset = x := rfl

/-- `DMOrder.ofMultiset` is injective. -/
theorem ofMultiset_injective {α : Type u} :
    Function.Injective (ofMultiset : Multiset α → DMOrder α) := fun _ _ h ↦ congrArg toMultiset h

/-- `DMOrder.toMultiset` is injective. -/
theorem toMultiset_injective {α : Type u} :
    Function.Injective (toMultiset : DMOrder α → Multiset α) := fun _ _ h ↦ DMOrder.ext h

instance instZero {α : Type u} : Zero (DMOrder α) := ⟨⟨0⟩⟩

@[simp, grind =] theorem toMultiset_zero {α : Type u} : (0 : DMOrder α).toMultiset = 0 := rfl

@[simp, grind =] theorem ofMultiset_zero {α : Type u} : ofMultiset (0 : Multiset α) = 0 := rfl

instance instNontrivial {α : Type u} [Nonempty α] : Nontrivial (DMOrder α) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨⟨0, ofMultiset {a}, fun h ↦ by
    have := congrArg (fun x : DMOrder α ↦ x.toMultiset.card) h; simp at this⟩⟩

section LinearOrder

variable {α : Type u} [LinearOrder α]

/-- Canonical descending formal Cantor normal form representation of `x : DMOrder α`. -/
noncomputable def toCantorNormalForm (x : DMOrder α) : Order.CantorNormalForm α :=
  ⟨Multiset.sort x.toMultiset (· ≥ ·), (Multiset.pairwise_sort x.toMultiset (· ≥ ·)).sortedGE⟩

/-- `DMOrder.toCantorNormalForm` is injective. -/
theorem toCantorNormalForm_injective :
    Function.Injective (toCantorNormalForm : DMOrder α → _) := by
  intro x y h
  have hl : Multiset.sort x.toMultiset (· ≥ ·) = Multiset.sort y.toMultiset (· ≥ ·) :=
    congrArg Order.CantorNormalForm.toList h
  exact DMOrder.ext
    (by simpa only [Multiset.sort_eq] using congrArg (fun l : List α ↦ (l : Multiset α)) hl)

/-- Forgetting list order in `toCantorNormalForm x` recovers `x.toMultiset`. -/
theorem toList_toCantorNormalForm_coe (x : DMOrder α) :
    ((toCantorNormalForm x).toList : Multiset α) = x.toMultiset := Multiset.sort_eq _ _

/-- Lexicographic linear order on `DMOrder α` induced by descending-sorted list comparison. -/
noncomputable instance instLinearOrder : LinearOrder (DMOrder α) where
  le x y := toCantorNormalForm x ≤ toCantorNormalForm y
  lt x y := toCantorNormalForm x < toCantorNormalForm y
  le_refl x := le_refl (toCantorNormalForm x)
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := _root_.lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := toCantorNormalForm_injective (le_antisymm h₁ h₂)
  le_total _ _ := le_total _ _
  toDecidableLE _ _ := Classical.propDecidable _
  toDecidableLT _ _ := Classical.propDecidable _
  toDecidableEq _ _ := Classical.propDecidable _

/-- Unfolding of `≤` on `DMOrder α` via `toCantorNormalForm`. -/
theorem le_iff_toCantorNormalForm_le {x y : DMOrder α} :
    x ≤ y ↔ toCantorNormalForm x ≤ toCantorNormalForm y := Iff.rfl

/-- Unfolding of `<` on `DMOrder α` via `toCantorNormalForm`. -/
theorem lt_iff_toCantorNormalForm_lt {x y : DMOrder α} :
    x < y ↔ toCantorNormalForm x < toCantorNormalForm y := Iff.rfl

instance instOrderBot : OrderBot (DMOrder α) where
  bot := 0
  bot_le x := by
    have hzero : toCantorNormalForm (0 : DMOrder α) = 0 :=
      Order.CantorNormalForm.ext (Multiset.sort_zero _)
    rw [le_iff_toCantorNormalForm_le, hzero]; exact bot_le

@[simp, grind =] theorem bot_eq_zero : (⊥ : DMOrder α) = 0 := rfl

private lemma isDershowitzMannaLT_of_sortedGE_lt :
    ∀ {l₁ l₂ : List α}, l₁.SortedGE → l₂.SortedGE → l₁ < l₂ →
      Multiset.IsDershowitzMannaLT (l₁ : Multiset α) (l₂ : Multiset α)
  | [], _ :: _, _, _, _ => by
    rw [Multiset.coe_nil, PaperLib.Data.Multiset.isDershowitzMannaLT_zero_left_iff]; simp
  | _ :: _, [], _, _, h => False.elim (List.not_lt_nil _ h)
  | a :: l₁, b :: l₂, h₁, h₂, hlt => by
    rw [List.cons_lt_cons_iff] at hlt
    rcases hlt with hab | ⟨rfl, hll⟩
    · refine ⟨0, ↑(a :: l₁), ↑(b :: l₂), by simp, (zero_add _).symm, (zero_add _).symm,
        fun y hy ↦ ⟨b, Multiset.mem_coe.mpr List.mem_cons_self, ?_⟩⟩
      exact (List.mem_cons.mp (Multiset.mem_coe.mp hy)).elim (· ▸ hab)
        (fun hy' ↦ lt_of_le_of_lt (List.rel_of_pairwise_cons h₁.pairwise hy') hab)
    · exact PaperLib.Data.Multiset.isDershowitzMannaLT_cons_cons (isDershowitzMannaLT_of_sortedGE_lt
        h₁.pairwise.of_cons.sortedGE h₂.pairwise.of_cons.sortedGE hll)

private lemma sortedGE_lt_iff_isDershowitzMannaLT {l₁ l₂ : List α}
    (h₁ : l₁.SortedGE) (h₂ : l₂.SortedGE) :
    l₁ < l₂ ↔ Multiset.IsDershowitzMannaLT (l₁ : Multiset α) (l₂ : Multiset α) := by
  refine ⟨isDershowitzMannaLT_of_sortedGE_lt h₁ h₂, fun h ↦ ?_⟩
  rcases lt_trichotomy l₁ l₂ with hlt | rfl | hgt
  · exact hlt
  · exact absurd h PaperLib.Data.Multiset.isDershowitzMannaLT_irrefl
  · exact absurd (isDershowitzMannaLT_of_sortedGE_lt h₂ h₁ hgt)
      (PaperLib.Data.Multiset.isDershowitzMannaLT_asymm h)

/-- On `DMOrder α`, the strict order `<` coincides with `Multiset.IsDershowitzMannaLT`. -/
theorem lt_iff_isDershowitzMannaLT {x y : DMOrder α} :
    x < y ↔ Multiset.IsDershowitzMannaLT x.toMultiset y.toMultiset := by
  have h := sortedGE_lt_iff_isDershowitzMannaLT
    (toCantorNormalForm x).sortedGE (toCantorNormalForm y).sortedGE
  rw [toList_toCantorNormalForm_coe, toList_toCantorNormalForm_coe] at h
  rw [lt_iff_toCantorNormalForm_lt, ← Order.CantorNormalForm.toList_lt_toList]; exact h

/-- On `DMOrder α`, the non-strict order `≤` coincides with
`PaperLib.Data.Multiset.IsDershowitzMannaLE`. -/
theorem le_iff_isDershowitzMannaLE {x y : DMOrder α} :
    x ≤ y ↔ IsDershowitzMannaLE x.toMultiset y.toMultiset := by
  rw [le_iff_eq_or_lt, DMOrder.ext_iff, lt_iff_isDershowitzMannaLT,
    isDershowitzMannaLE_iff]

noncomputable instance instWellFoundedLT [WellFoundedLT α] : WellFoundedLT (DMOrder α) :=
  Subrelation.wf (fun h ↦ lt_iff_isDershowitzMannaLT.mp h)
    (InvImage.wf DMOrder.toMultiset Multiset.wellFounded_isDershowitzMannaLT)

/-- Functorial action of `DMOrder` on an order embedding `f : α ↪o β`. -/
noncomputable def map {β : Type v} [LinearOrder β] (f : α ↪o β) : DMOrder α ↪o DMOrder β where
  toFun x := ofMultiset (x.toMultiset.map f)
  inj' _ _ h := DMOrder.ext (Multiset.map_injective f.injective (congrArg DMOrder.toMultiset h))
  map_rel_iff' {x y} := by
    change ofMultiset (x.toMultiset.map f) ≤ ofMultiset (y.toMultiset.map f) ↔ x ≤ y
    rw [le_iff_isDershowitzMannaLE, le_iff_isDershowitzMannaLE,
      isDershowitzMannaLE_iff, isDershowitzMannaLE_iff]
    simp only [toMultiset_ofMultiset, (Multiset.map_injective f.injective).eq_iff,
      isDershowitzMannaLT_map_orderEmbedding_iff]

@[simp, grind =] theorem toMultiset_map {β : Type v} [LinearOrder β] (f : α ↪o β)
    (x : DMOrder α) : (map f x).toMultiset = x.toMultiset.map f := by rfl

/-- Order isomorphism `DMOrder α ≃o DMOrder β` induced by `e : α ≃o β`. -/
noncomputable def mapIso {β : Type v} [LinearOrder β] (e : α ≃o β) : DMOrder α ≃o DMOrder β where
  toFun := map e.toOrderEmbedding; invFun := map e.symm.toOrderEmbedding
  left_inv x := by ext : 1; simp [Multiset.map_map]
  right_inv y := by ext : 1; simp [Multiset.map_map]
  map_rel_iff' := (map e.toOrderEmbedding).map_rel_iff'

end LinearOrder

end DMOrder

/-- Canonical order isomorphism `DMOrder α ≃o Order.CantorNormalForm α` for any linear order `α`,
sending a multiset to its descending-sorted list of elements and inversely forgetting list order. -/
noncomputable def dmOrderEquivCantorNormalForm (α : Type u) [LinearOrder α] :
    DMOrder α ≃o Order.CantorNormalForm α where
  toFun := DMOrder.toCantorNormalForm
  invFun c := DMOrder.ofMultiset (c.toList : Multiset α)
  left_inv x := DMOrder.ext (DMOrder.toList_toCantorNormalForm_coe x)
  right_inv c := Order.CantorNormalForm.ext <| List.Perm.eq_of_sortedGE
    (DMOrder.toCantorNormalForm (DMOrder.ofMultiset (c.toList : Multiset α))).sortedGE c.sortedGE
    (Multiset.coe_eq_coe.mp (DMOrder.toList_toCantorNormalForm_coe _))
  map_rel_iff' := Iff.rfl

@[simp, grind =] theorem dmOrderEquivCantorNormalForm_apply {α : Type u} [LinearOrder α]
    (x : DMOrder α) : dmOrderEquivCantorNormalForm α x = DMOrder.toCantorNormalForm x := by rfl

@[simp, grind =] theorem dmOrderEquivCantorNormalForm_symm_apply {α : Type u} [LinearOrder α]
    (c : Order.CantorNormalForm α) :
    (dmOrderEquivCantorNormalForm α).symm c = DMOrder.ofMultiset (c.toList : Multiset α) := by rfl

/-- Coercing the list of `dmOrderEquivCantorNormalForm α x` to a multiset recovers
`x.toMultiset`. -/
@[grind =] theorem coe_toList_dmOrderEquivCantorNormalForm {α : Type u} [LinearOrder α]
    (x : DMOrder α) : ((dmOrderEquivCantorNormalForm α x).toList : Multiset α) = x.toMultiset :=
  DMOrder.toList_toCantorNormalForm_coe x

/-- Underlying multiset of `(dmOrderEquivCantorNormalForm α).symm c`. -/
@[grind =] theorem toMultiset_dmOrderEquivCantorNormalForm_symm {α : Type u} [LinearOrder α]
    (c : Order.CantorNormalForm α) :
    ((dmOrderEquivCantorNormalForm α).symm c).toMultiset = (c.toList : Multiset α) := by rfl

section OrdinalOrderType

open Ordinal
open scoped Ordinal

private lemma foldr_opow_lt_opow {b : Ordinal.{u}} :
    ∀ {l : List Ordinal.{u}}, (∀ z ∈ l, z < b) → l.foldr (fun a r ↦ ω ^ a + r) 0 < ω ^ b
  | [], _ => opow_pos b omega0_pos
  | a :: _, h => (isPrincipal_add_omega0_opow b)
    ((isNormal_opow one_lt_omega0).strictMono (h a List.mem_cons_self))
    (foldr_opow_lt_opow fun z hz ↦ h z (List.mem_cons_of_mem a hz))

private lemma pmap_sortedGE {α : Ordinal.{u}} :
    ∀ (l : List Ordinal.{u}) (_ : l.SortedGE) (hm : ∀ z ∈ l, z ∈ Set.Iio α),
      (l.pmap Subtype.mk hm).SortedGE
  | [], _, _ => List.sortedGE_nil
  | y :: ys, hl, hm => by
    rw [List.pmap, List.sortedGE_iff_pairwise, List.pairwise_cons]
    refine ⟨fun w hw ↦ ?_, (pmap_sortedGE ys hl.pairwise.of_cons.sortedGE
      fun _ hz ↦ hm _ (List.mem_cons_of_mem y hz)).pairwise⟩
    rcases List.mem_pmap.mp hw with ⟨z, hz, rfl⟩
    exact Subtype.mk_le_mk.mpr (List.rel_of_pairwise_cons hl.pairwise hz)

/-- Exact order isomorphism between `Order.CantorNormalForm (Set.Iio α)` and `Set.Iio (ω ^ α)`
for any ordinal `α : Ordinal.{u}`. -/
noncomputable def cantorNormalFormIioEquivIioOmegaPow (α : Ordinal.{u}) :
    Order.CantorNormalForm (Set.Iio α) ≃o Set.Iio (Ordinal.omega0 ^ α) :=
  let toFun : Order.CantorNormalForm (Set.Iio α) → Set.Iio (Ordinal.omega0 ^ α) := fun c ↦
    ⟨Order.CantorNormalForm.evalOrdinal
      (Order.CantorNormalForm.map (OrderEmbedding.subtype (· ∈ Set.Iio α)) c), by
        rw [Set.mem_Iio, Order.CantorNormalForm.evalOrdinal_def, Order.CantorNormalForm.toList_map]
        refine foldr_opow_lt_opow fun z hz ↦ ?_
        rcases List.mem_map.mp hz with ⟨s, _, rfl⟩; exact s.2⟩
  let invFun : Set.Iio (Ordinal.omega0 ^ α) → Order.CantorNormalForm (Set.Iio α) := fun x ↦
    ⟨(Order.CantorNormalForm.ofOrdinal x.1).toList.pmap Subtype.mk (fun z hz ↦ by
        have hle : ω ^ z ≤ x.1 := by
          rw [← Order.CantorNormalForm.evalOrdinal_ofOrdinal x.1]
          exact Order.CantorNormalForm.opow_le_evalOrdinal_of_mem_toList hz
        exact (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.mp (hle.trans_lt x.2)),
      pmap_sortedGE _ (Order.CantorNormalForm.ofOrdinal x.1).sortedGE _⟩
  StrictMono.orderIsoOfRightInverse toFun
    (fun _ _ h ↦ Subtype.mk_lt_mk.mpr (Order.CantorNormalForm.ordinalOrderIso.strictMono
      ((Order.CantorNormalForm.map _).strictMono h)))
    invFun (fun x ↦ Subtype.ext <| by
      have hmap : Order.CantorNormalForm.map (OrderEmbedding.subtype (· ∈ Set.Iio α))
          (invFun x) = Order.CantorNormalForm.ofOrdinal x.1 := by
        ext : 1; rw [Order.CantorNormalForm.toList_map]
        change List.map Subtype.val (List.pmap Subtype.mk _ _) = _
        rw [List.map_pmap]; exact List.pmap_eq_self.mpr fun _ _ ↦ rfl
      change Order.CantorNormalForm.evalOrdinal
        (Order.CantorNormalForm.map (OrderEmbedding.subtype (· ∈ Set.Iio α)) (invFun x)) = x.1
      rw [hmap, Order.CantorNormalForm.evalOrdinal_ofOrdinal])

/-- Exact order isomorphism `DMOrder (Set.Iio α) ≃o Set.Iio (ω ^ α)` for any ordinal
`α : Ordinal.{u}`. -/
noncomputable def dmOrderIioEquivIioOmegaPow (α : Ordinal.{u}) :
    DMOrder (Set.Iio α) ≃o Set.Iio (Ordinal.omega0 ^ α) :=
  (dmOrderEquivCantorNormalForm (Set.Iio α)).trans (cantorNormalFormIioEquivIioOmegaPow α)

/-- Ordinal order type of `DMOrder (Set.Iio α)` is `Ordinal.lift.{u + 1} (ω ^ α)`. -/
theorem typeLT_dmOrder_Iio (α : Ordinal.{u}) :
    typeLT (DMOrder (Set.Iio α)) = Ordinal.lift.{u + 1} (Ordinal.omega0 ^ α) := by
  rw [(dmOrderIioEquivIioOmegaPow α).ordinalType_congr, Ordinal.type_lt_Iio]

/-- Canonical order isomorphism `DMOrder α.ToType ≃o (ω ^ α).ToType`. -/
noncomputable def dmOrderToTypeEquivToTypeOmegaPow (α : Ordinal.{u}) :
    DMOrder α.ToType ≃o (Ordinal.omega0 ^ α).ToType :=
  ((DMOrder.mapIso ToType.mk.symm).trans (dmOrderIioEquivIioOmegaPow α)).trans ToType.mk

/-- Ordinal order type of `DMOrder α.ToType` is `ω ^ α`. -/
theorem typeLT_dmOrder_toType (α : Ordinal.{u}) :
    typeLT (DMOrder α.ToType) = Ordinal.omega0 ^ α := by
  rw [(dmOrderToTypeEquivToTypeOmegaPow α).ordinalType_congr, Ordinal.type_toType]

/-- For any well-ordered linear order `X`, the ordinal order type of `DMOrder X` is
`ω ^ typeLT X`. -/
theorem typeLT_dmOrder {X : Type u} [LinearOrder X] [WellFoundedLT X] :
    typeLT (DMOrder X) = Ordinal.omega0 ^ typeLT X := by
  let e : X ≃o (typeLT X).ToType :=
    (OrderIso.ofRelIsoLT (Ordinal.enum ((· < ·) : X → X → Prop)).symm).trans ToType.mk
  rw [(DMOrder.mapIso e).ordinalType_congr, typeLT_dmOrder_toType]

end OrdinalOrderType

/-! ### Section 4: Nested multisets and order isomorphism with $\mathrm{Iio}(\varepsilon_0)$ -/

section NestedMultisetSection

private inductive RawTree : Type | node (children : List RawTree)

mutual
  private def RawTree.depth : RawTree → ℕ | .node cs => 1 + rawTreeListDepth cs

  private def rawTreeListDepth : List RawTree → ℕ
    | [] => 0 | c :: cs => max c.depth (rawTreeListDepth cs)
end

private lemma rawTree_ind {P : RawTree → Prop}
    (h : ∀ cs : List RawTree, (∀ c ∈ cs, P c) → P (.node cs)) : ∀ t : RawTree, P t
  | .node cs => h cs (rawTreeList_ind h cs)
where
  rawTreeList_ind {P : RawTree → Prop}
      (h : ∀ cs : List RawTree, (∀ c ∈ cs, P c) → P (.node cs)) :
      ∀ cs : List RawTree, ∀ c ∈ cs, P c
    | [], _, hc => False.elim (List.not_mem_nil hc)
    | c :: cs, _, hx => (List.mem_cons.mp hx).elim (· ▸ rawTree_ind h c) (rawTreeList_ind h cs _)

private lemma rawTreeListDepth_perm :
    ∀ {cs₁ cs₂ : List RawTree}, List.Perm cs₁ cs₂ → rawTreeListDepth cs₁ = rawTreeListDepth cs₂
  | _, _, .nil => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [rawTreeListDepth, rawTreeListDepth_perm h]
  | _ :: _ :: _, _ :: _ :: _, .swap _ _ _ => by simp [rawTreeListDepth, max_left_comm]
  | _, _, .trans h₁ h₂ => (rawTreeListDepth_perm h₁).trans (rawTreeListDepth_perm h₂)

private lemma mem_rawTreeListDepth_le {c : RawTree} :
    ∀ {cs : List RawTree}, c ∈ cs → c.depth ≤ rawTreeListDepth cs
  | _ :: _, h => (List.mem_cons.mp h).elim (fun hc ↦ hc ▸ le_max_left _ _)
      (fun hm ↦ (mem_rawTreeListDepth_le hm).trans (le_max_right _ _))

mutual
  private inductive RawEquiv : RawTree → RawTree → Prop
    | node {cs₁ cs₁' cs₂ : List RawTree} :
        List.Perm cs₁ cs₁' → RawEquivList cs₁' cs₂ → RawEquiv (.node cs₁) (.node cs₂)

  private inductive RawEquivList : List RawTree → List RawTree → Prop
    | nil : RawEquivList [] []
    | cons {x y : RawTree} {xs ys : List RawTree} :
        RawEquiv x y → RawEquivList xs ys → RawEquivList (x :: xs) (y :: ys)
end

private lemma rawEquiv_inv {cs₁ cs₂ : List RawTree} :
    RawEquiv (.node cs₁) (.node cs₂) → ∃ cs₁', List.Perm cs₁ cs₁' ∧ RawEquivList cs₁' cs₂
  | .node hp hr => ⟨_, hp, hr⟩

private lemma rawEquiv_refl : ∀ t : RawTree, RawEquiv t t
  | .node cs => RawEquiv.node List.Perm.rfl (rawEquivList_refl cs)
where
  rawEquivList_refl : ∀ cs : List RawTree, RawEquivList cs cs
    | [] => .nil | c :: cs => .cons (rawEquiv_refl c) (rawEquivList_refl cs)

private lemma rawEquivList_perm_right :
    ∀ {b b' : List RawTree}, List.Perm b b' → ∀ {a : List RawTree},
      RawEquivList a b → ∃ a', List.Perm a a' ∧ RawEquivList a' b'
  | _, _, .nil, _, .nil => ⟨[], .nil, .nil⟩
  | _ :: _, _ :: _, .cons _ hp, _ :: _, .cons hx hxs => by
    obtain ⟨a', ha', ha'xs⟩ := rawEquivList_perm_right hp hxs
    exact ⟨_ :: a', ha'.cons _, .cons hx ha'xs⟩
  | _ :: _ :: _, _ :: _ :: _, .swap _ _ _, _ :: _ :: _, .cons hx (.cons hy hl) =>
    ⟨_, List.Perm.swap _ _ _, .cons hy (.cons hx hl)⟩
  | _, _, .trans hp₁ hp₂, _, ha => by
    obtain ⟨_, ha₁, h₁⟩ := rawEquivList_perm_right hp₁ ha
    obtain ⟨a₂, ha₂, h₂⟩ := rawEquivList_perm_right hp₂ h₁; exact ⟨a₂, ha₁.trans ha₂, h₂⟩

mutual
  private lemma rawEquiv_symm : ∀ {t₁ t₂ : RawTree}, RawEquiv t₁ t₂ → RawEquiv t₂ t₁
    | _, _, .node hp hl =>
      let ⟨_, hp', hl'⟩ := rawEquivList_perm_right hp.symm (rawEquivList_symm hl); .node hp' hl'

  private lemma rawEquivList_symm :
      ∀ {l₁ l₂ : List RawTree}, RawEquivList l₁ l₂ → RawEquivList l₂ l₁
    | _, _, .nil => .nil | _, _, .cons h₁ h₂ => .cons (rawEquiv_symm h₁) (rawEquivList_symm h₂)
end

mutual
  private lemma rawEquiv_trans :
      ∀ {t₁ t₂ t₃ : RawTree}, RawEquiv t₁ t₂ → RawEquiv t₂ t₃ → RawEquiv t₁ t₃
    | _, _, _, .node hp₁₂ hl₁₂, .node hp₂₃ hl₂₃ =>
      let ⟨_, hp', hl'⟩ := rawEquivList_perm_right hp₂₃ hl₁₂
      .node (hp₁₂.trans hp') (rawEquivList_trans hl' hl₂₃)

  private lemma rawEquivList_trans :
      ∀ {l₁ l₂ l₃ : List RawTree}, RawEquivList l₁ l₂ → RawEquivList l₂ l₃ → RawEquivList l₁ l₃
    | _, _, _, .nil, .nil => .nil
    | _, _, _, .cons h₁₂ hl₁₂,
      .cons h₂₃ hl₂₃ => .cons (rawEquiv_trans h₁₂ h₂₃) (rawEquivList_trans hl₁₂ hl₂₃)
end

private def rawTreeSetoid : Setoid RawTree where
  r := RawEquiv
  iseqv := ⟨rawEquiv_refl, fun h ↦ rawEquiv_symm h, fun h₁ h₂ ↦ rawEquiv_trans h₁ h₂⟩

mutual
  private lemma rawEquiv_depth : ∀ {t₁ t₂ : RawTree}, RawEquiv t₁ t₂ → t₁.depth = t₂.depth
    | _, _, .node hp hl => by simp only [RawTree.depth]; rw [rawTreeListDepth_perm hp,
      rawEquivList_depth hl]

  private lemma rawEquivList_depth :
      ∀ {l₁ l₂ : List RawTree}, RawEquivList l₁ l₂ → rawTreeListDepth l₁ = rawTreeListDepth l₂
    | _, _, .nil => rfl
    | _, _, .cons hx hl => by simp only [rawTreeListDepth]; rw [rawEquiv_depth hx,
      rawEquivList_depth hl]
end

/-- Hereditarily finite multisets (unlabeled finite unordered rooted trees), constructed as the
quotient of finite list trees modulo hereditary child permutation. -/
def NestedMultiset : Type := Quotient rawTreeSetoid

namespace NestedMultiset

private def mkRaw (r : RawTree) : NestedMultiset := Quotient.mk rawTreeSetoid r

private noncomputable def outRaw (t : NestedMultiset) : RawTree := @Quotient.out _ rawTreeSetoid t

private lemma mkRaw_outRaw (t : NestedMultiset) : mkRaw (outRaw t) = t := @Quotient.out_eq _ _ t

private lemma mkRaw_sound {a b : RawTree} (h : RawEquiv a b) : mkRaw a = mkRaw b :=
  Quotient.sound h

private lemma mkRaw_exact {a b : RawTree} (h : mkRaw a = mkRaw b) : RawEquiv a b :=
  Quotient.exact h

private lemma list_map_mkRaw_eq :
    ∀ {l₁ l₂ : List RawTree}, RawEquivList l₁ l₂ → l₁.map mkRaw = l₂.map mkRaw
  | _, _, .nil => rfl | _, _, .cons hx hl => by simp only [List.map_cons, mkRaw_sound hx,
    list_map_mkRaw_eq hl]

private lemma rawEquiv_of_map_mkRaw_perm :
    ∀ {l₁ l₂ : List RawTree}, List.Perm (l₁.map mkRaw) (l₂.map mkRaw) →
      RawEquiv (.node l₁) (.node l₂)
  | [], [], _ => RawEquiv.node .nil .nil
  | [], _ :: _, h => False.elim (by have := h.length_eq; simp at this)
  | _ :: _, [], h => False.elim (by have := h.length_eq; simp at this)
  | a :: l₁, cs, h => by
    classical
    obtain ⟨b, hbcs, hmk⟩ := List.mem_map.mp (h.mem_iff.mp List.mem_cons_self)
    have hperm_cs : List.Perm (b :: cs.erase b) cs := (List.perm_cons_erase hbcs).symm
    have hmap_perm : List.Perm (l₁.map mkRaw) ((cs.erase b).map mkRaw) := by
      have h1 := h.trans (List.Perm.map mkRaw hperm_cs.symm)
      rw [List.map_cons, List.map_cons, hmk] at h1; exact h1.cons_inv
    obtain ⟨l₁', hl₁', hrel⟩ := rawEquiv_inv (rawEquiv_of_map_mkRaw_perm hmap_perm)
    obtain ⟨_, hp', hrel''⟩ :=
      rawEquivList_perm_right hperm_cs (RawEquivList.cons (rawEquiv_symm (mkRaw_exact hmk)) hrel)
    exact RawEquiv.node ((hl₁'.cons a).trans hp') hrel''

/-- The multiset of immediate children of a nested multiset. -/
def children (t : NestedMultiset) : Multiset NestedMultiset := Quotient.lift
  (fun r : RawTree ↦ match r with | .node cs => (cs.map mkRaw : Multiset NestedMultiset))
  (fun a b hab ↦ by
    rcases a with ⟨cs₁⟩; rcases b with ⟨cs₂⟩; obtain ⟨_, hp, hr⟩ := rawEquiv_inv hab
    change (cs₁.map mkRaw : Multiset NestedMultiset) = (cs₂.map mkRaw : Multiset NestedMultiset)
    rw [Multiset.coe_eq_coe.mpr (List.Perm.map mkRaw hp), list_map_mkRaw_eq hr]) t

/-- Constructs a nested multiset node from its multiset of immediate children. -/
noncomputable def node (M : Multiset NestedMultiset) : NestedMultiset :=
  mkRaw (.node (M.map outRaw).toList)

@[simp, grind =] theorem children_node (M : Multiset NestedMultiset) : (node M).children = M := by
  change (((M.map outRaw).toList.map mkRaw : List NestedMultiset) : Multiset NestedMultiset) = M
  rw [← Multiset.map_coe, Multiset.coe_toList, Multiset.map_map]
  have hid : (mkRaw ∘ outRaw : NestedMultiset → NestedMultiset) = id := funext mkRaw_outRaw
  rw [hid, Multiset.map_id]

@[simp, grind =] theorem node_children (t : NestedMultiset) : node t.children = t := by
  rw [← mkRaw_outRaw t]; generalize outRaw t = r; rcases r with ⟨cs⟩
  refine mkRaw_sound (rawEquiv_of_map_mkRaw_perm ?_)
  change List.Perm (((cs.map mkRaw : Multiset NestedMultiset).map outRaw).toList.map mkRaw)
    (cs.map mkRaw)
  rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, Multiset.coe_toList, Multiset.map_map]
  have hid : (mkRaw ∘ outRaw : NestedMultiset → NestedMultiset) = id := funext mkRaw_outRaw
  rw [hid, Multiset.map_id]

/-- `NestedMultiset.node` is injective. -/
theorem node_injective : Function.Injective node := fun _ _ h ↦ by
  have := congrArg children h; simpa only [children_node] using this

@[simp, grind =] theorem node_inj {M₁ M₂ : Multiset NestedMultiset} :
    node M₁ = node M₂ ↔ M₁ = M₂ := node_injective.eq_iff

/-- Canonical equivalence between `NestedMultiset` and `Multiset NestedMultiset`. -/
noncomputable def equivMultiset : NestedMultiset ≃ Multiset NestedMultiset where
  toFun := children; invFun := node; left_inv := node_children; right_inv := children_node

/-- Structural induction principle for `NestedMultiset`. -/
@[elab_as_elim] theorem inductionOn {P : NestedMultiset → Prop}
    (h : ∀ M : Multiset NestedMultiset, (∀ x ∈ M, P x) →
      P (node M)) (t : NestedMultiset) : P t := by
  rw [← mkRaw_outRaw t]
  refine rawTree_ind (P := fun r ↦ P (mkRaw r)) (fun cs ih ↦ ?_) (outRaw t)
  rw [← node_children (mkRaw (.node cs))]; refine h _ fun x hx ↦ ?_
  change x ∈ (cs.map mkRaw : Multiset NestedMultiset) at hx
  rw [Multiset.mem_coe, List.mem_map] at hx; rcases hx with ⟨c, hc, rfl⟩; exact ih c hc

/-- Tree height (depth) of a nested multiset. -/
def depth (t : NestedMultiset) : ℕ := Quotient.lift RawTree.depth (fun _ _ h ↦ rawEquiv_depth h) t

/-- Every nested multiset has tree depth at least `1`. -/
theorem one_le_depth (t : NestedMultiset) : 1 ≤ t.depth := by
  rw [← mkRaw_outRaw t]; generalize outRaw t = r; rcases r with ⟨cs⟩; exact Nat.le_add_right 1 _

/-- Immediate children of a nested multiset have strictly smaller depth. -/
theorem depth_lt_of_mem_children {x t : NestedMultiset} (hx : x ∈ t.children) :
    x.depth < t.depth := by
  rw [← mkRaw_outRaw t] at hx ⊢; generalize outRaw t = r at hx ⊢; rcases r with ⟨cs⟩
  change x ∈ (cs.map mkRaw : Multiset NestedMultiset) at hx
  rw [Multiset.mem_coe, List.mem_map] at hx; rcases hx with ⟨c, hc, rfl⟩
  change c.depth < 1 + rawTreeListDepth cs; have := mem_rawTreeListDepth_le hc; omega

private lemma child_depth_le {s : NestedMultiset} {X Y : Multiset NestedMultiset} {k : ℕ}
    (hs : s.depth ≤ k + 1) (hXY : s.children = X + Y) {y : NestedMultiset} (hy : y ∈ Y) :
    y.depth ≤ k :=
  Nat.lt_succ_iff.mp
    ((depth_lt_of_mem_children (hXY ▸ Multiset.mem_add.mpr (.inr hy))).trans_le hs)

private def nestedLTAt : ℕ → NestedMultiset → NestedMultiset → Prop
  | 0, _, _ => False
  | k + 1, s, t => ∃ X Y Z : Multiset NestedMultiset,
      Z ≠ 0 ∧ s.children = X + Y ∧ t.children = X + Z ∧ ∀ y ∈ Y, ∃ z ∈ Z, nestedLTAt k y z

private lemma nestedLTAt_succ_iff_of_le :
    ∀ {k : ℕ} {s t : NestedMultiset}, s.depth ≤ k → t.depth ≤ k →
      (nestedLTAt (k + 1) s t ↔ nestedLTAt k s t)
  | 0, s, _, hs, _ => False.elim (by have := one_le_depth s; omega)
  | k + 1, s, t, hs, ht => by
    simp only [nestedLTAt]; constructor <;> rintro ⟨X, Y, Z, hZ, hs', ht', hYZ⟩ <;>
      refine ⟨X, Y, Z, hZ, hs', ht', fun y hy ↦ ?_⟩ <;> obtain ⟨z, hz, hyz⟩ := hYZ y hy
    · exact ⟨z, hz, (nestedLTAt_succ_iff_of_le (child_depth_le hs hs' hy)
        (child_depth_le ht ht' hz)).mp hyz⟩
    · exact ⟨z, hz, (nestedLTAt_succ_iff_of_le (child_depth_le hs hs' hy)
        (child_depth_le ht ht' hz)).mpr hyz⟩

private lemma nestedLTAt_add_iff {s t : NestedMultiset} :
    ∀ (d k : ℕ), s.depth ≤ k → t.depth ≤ k → (nestedLTAt (k + d) s t ↔ nestedLTAt k s t)
  | 0, _, _, _ => Iff.rfl
  | d + 1, k, hsk, htk => by
    rw [← add_assoc]
    exact (nestedLTAt_succ_iff_of_le (hsk.trans (Nat.le_add_right k d))
      (htk.trans (Nat.le_add_right k d))).trans (nestedLTAt_add_iff d k hsk htk)

private lemma nestedLTAt_eq_of_le {m n : ℕ} {s t : NestedMultiset}
    (hsm : s.depth ≤ m) (htm : t.depth ≤ m) (hsn : s.depth ≤ n) (htn : t.depth ≤ n) :
    nestedLTAt m s t ↔ nestedLTAt n s t := by
  rcases le_total m n with hmn | hnm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; exact (nestedLTAt_add_iff d m hsm htm).symm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm; exact nestedLTAt_add_iff d n hsn htn

/-- Strict recursive Dershowitz–Manna relation on `NestedMultiset`. -/
def nestedLT (s t : NestedMultiset) : Prop := nestedLTAt (max s.depth t.depth) s t

/-- Unfolding characterization of `NestedMultiset.nestedLT` in terms of child multisets. -/
theorem nestedLT_iff_exists {s t : NestedMultiset} :
    nestedLT s t ↔ ∃ X Y Z : Multiset NestedMultiset,
      Z ≠ 0 ∧ s.children = X + Y ∧ t.children = X + Z ∧ ∀ y ∈ Y, ∃ z ∈ Z, nestedLT y z := by
  let k := max s.depth t.depth
  have hkpos : 1 ≤ k := (one_le_depth s).trans (le_max_left _ _)
  obtain ⟨k₀, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_eq_add_one] at hk
  rw [show nestedLT s t ↔ nestedLTAt (k₀ + 1) s t by rw [nestedLT, ← hk], nestedLTAt]
  have hsk : s.depth ≤ k₀ + 1 := hk ▸ le_max_left _ _
  have htk : t.depth ≤ k₀ + 1 := hk ▸ le_max_right _ _
  have hiff : ∀ {a b : NestedMultiset}, a.depth ≤ k₀ → b.depth ≤ k₀ →
      (nestedLT a b ↔ nestedLTAt k₀ a b) :=
    fun ha hb ↦ nestedLTAt_eq_of_le (le_max_left _ _) (le_max_right _ _) ha hb
  constructor <;> rintro ⟨X, Y, Z, hZ, hs', ht', hYZ⟩ <;> refine ⟨X, Y, Z, hZ, hs', ht',
    fun y hy ↦ ?_⟩ <;> obtain ⟨z, hz, hyz⟩ := hYZ y hy
  · exact ⟨z, hz, (hiff (child_depth_le hsk hs' hy) (child_depth_le htk ht' hz)).mpr hyz⟩
  · exact ⟨z, hz, (hiff (child_depth_le hsk hs' hy) (child_depth_le htk ht' hz)).mp hyz⟩

end NestedMultiset

open Ordinal
open scoped Ordinal

/-- Evaluates a nested multiset into `Set.Iio (Ordinal.epsilon.{0} 0)` by well-founded recursion
on tree depth. -/
noncomputable def toIioEpsilonZero : NestedMultiset → Set.Iio (Ordinal.epsilon.{0} 0) :=
  WellFounded.fix (InvImage.wf NestedMultiset.depth Nat.lt_wfRel.wf) fun t f ↦
    Order.CantorNormalForm.epsilonZeroOrderIso
      (dmOrderEquivCantorNormalForm (Set.Iio (Ordinal.epsilon.{0} 0))
        (DMOrder.ofMultiset (t.children.attach.map
          fun x ↦ f x.1 (NestedMultiset.depth_lt_of_mem_children x.2))))

/-- Recursive unfolding equation for `toIioEpsilonZero`. -/
theorem toIioEpsilonZero_eq (t : NestedMultiset) :
    toIioEpsilonZero t = Order.CantorNormalForm.epsilonZeroOrderIso
      (dmOrderEquivCantorNormalForm (Set.Iio (Ordinal.epsilon.{0} 0))
        (DMOrder.ofMultiset (t.children.map toIioEpsilonZero))) := by
  conv_lhs => rw [toIioEpsilonZero, WellFounded.fix_eq]
  congr 3; (conv_rhs => rw [← Multiset.attach_map_val t.children, Multiset.map_map]); rfl

@[simp, grind =] theorem toIioEpsilonZero_node (M : Multiset NestedMultiset) :
    toIioEpsilonZero (NestedMultiset.node M) = Order.CantorNormalForm.epsilonZeroOrderIso
      (dmOrderEquivCantorNormalForm (Set.Iio (Ordinal.epsilon.{0} 0))
        (DMOrder.ofMultiset (M.map toIioEpsilonZero))) := by
  rw [toIioEpsilonZero_eq, NestedMultiset.children_node]

private lemma multiset_map_inj_on {α : Type*} {β : Type*} (f : α → β) :
    ∀ {M N : Multiset α}, M.map f = N.map f → (∀ x ∈ M, ∀ y ∈ N, f x = f y → x = y) → M = N := by
  classical
  intro M; induction M using Multiset.induction_on with
  | empty => intro N h _; rw [Multiset.map_zero] at h; exact (Multiset.map_eq_zero.mp h.symm).symm
  | cons a M ih =>
    intro N h hinj; rw [Multiset.map_cons] at h
    obtain ⟨b, hbN, hba⟩ := Multiset.mem_map.mp (h ▸ Multiset.mem_cons_self (f a) (M.map f))
    obtain rfl := hinj a (Multiset.mem_cons_self a M) b hbN hba.symm
    have hN := Multiset.cons_erase hbN; rw [← hN, Multiset.map_cons, Multiset.cons_inj_right] at h
    rw [← hN, ih h fun x hx y hy ↦
      hinj x (Multiset.mem_cons_of_mem hx) y (Multiset.mem_of_le (Multiset.erase_le a N) hy)]

private lemma toIioEpsilonZero_props_of_depth_le :
    ∀ d : ℕ, ∀ s t : NestedMultiset, s.depth ≤ d → t.depth ≤ d →
      (s.nestedLT t ↔ toIioEpsilonZero s < toIioEpsilonZero t) ∧
      (toIioEpsilonZero s = toIioEpsilonZero t → s = t)
  | 0, s, _, hs, _ => False.elim (by have := NestedMultiset.one_le_depth s; omega)
  | d + 1, s, t, hs, ht => by
    have ih := toIioEpsilonZero_props_of_depth_le d
    have hchild_inj : ∀ x ∈ s.children, ∀ y ∈ t.children,
        toIioEpsilonZero x = toIioEpsilonZero y → x = y := fun x hx y hy hxy ↦
      (ih x y (Nat.lt_succ_iff.mp ((NestedMultiset.depth_lt_of_mem_children hx).trans_le hs))
        (Nat.lt_succ_iff.mp ((NestedMultiset.depth_lt_of_mem_children hy).trans_le ht))).2 hxy
    have hlt_ord : toIioEpsilonZero s < toIioEpsilonZero t ↔
        Multiset.IsDershowitzMannaLT (s.children.map toIioEpsilonZero)
          (t.children.map toIioEpsilonZero) := by
      rw [toIioEpsilonZero_eq s, toIioEpsilonZero_eq t,
        Order.CantorNormalForm.epsilonZeroOrderIso.lt_iff_lt,
        (dmOrderEquivCantorNormalForm _).lt_iff_lt, DMOrder.lt_iff_isDershowitzMannaLT,
        DMOrder.toMultiset_ofMultiset, DMOrder.toMultiset_ofMultiset]
    refine ⟨?_, fun heq ↦ ?_⟩
    · rw [hlt_ord, NestedMultiset.nestedLT_iff_exists]; constructor
      · rintro ⟨X, Y, Z, hZ, hs', ht', hYZ⟩
        refine ⟨X.map toIioEpsilonZero, Y.map toIioEpsilonZero, Z.map toIioEpsilonZero,
          fun h0 ↦ hZ (Multiset.map_eq_zero.mp h0), by rw [hs', Multiset.map_add],
          by rw [ht', Multiset.map_add], fun y hy ↦ ?_⟩
        obtain ⟨y₀, hy₀, rfl⟩ := Multiset.mem_map.mp hy; obtain ⟨z₀, hz₀, hyz₀⟩ := hYZ y₀ hy₀
        exact ⟨toIioEpsilonZero z₀, Multiset.mem_map_of_mem _ hz₀,
          (ih y₀ z₀ (NestedMultiset.child_depth_le hs hs' hy₀)
            (NestedMultiset.child_depth_le ht ht' hz₀)).1.mp hyz₀⟩
      · rintro ⟨X', Y', Z', hZ', hsf, htf, hYZ'⟩
        obtain ⟨X₁, Y, hs', hX₁, rfl⟩ := map_pullback_add toIioEpsilonZero hsf
        obtain ⟨X₂, Z, ht', hX₂, rfl⟩ := map_pullback_add toIioEpsilonZero htf
        have hXeq : X₁ = X₂ := multiset_map_inj_on toIioEpsilonZero (hX₁.trans hX₂.symm)
          fun x hx y hy ↦ hchild_inj x (hs' ▸ Multiset.mem_add.mpr (.inl hx))
            y (ht' ▸ Multiset.mem_add.mpr (.inl hy))
        subst hXeq
        refine ⟨X₁, Y, Z, fun h0 ↦ hZ' (by subst h0; simp), hs', ht', fun y hy ↦ ?_⟩
        obtain ⟨w, hw, hyw⟩ := hYZ' (toIioEpsilonZero y) (Multiset.mem_map_of_mem _ hy)
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
        exact ⟨z, hz, (ih y z (NestedMultiset.child_depth_le hs hs' hy)
          (NestedMultiset.child_depth_le ht ht' hz)).1.mpr hyw⟩
    · rw [toIioEpsilonZero_eq s, toIioEpsilonZero_eq t] at heq
      have hmap : s.children.map toIioEpsilonZero = t.children.map toIioEpsilonZero := by
        simpa only [DMOrder.toMultiset_ofMultiset] using congrArg DMOrder.toMultiset
          ((dmOrderEquivCantorNormalForm _).injective
            (Order.CantorNormalForm.epsilonZeroOrderIso.injective heq))
      rw [← NestedMultiset.node_children s, ← NestedMultiset.node_children t,
        multiset_map_inj_on toIioEpsilonZero hmap hchild_inj]

/-- `NestedMultiset.nestedLT` agrees with ordinal comparison under `toIioEpsilonZero`. -/
theorem nestedLT_iff_toIioEpsilonZero {s t : NestedMultiset} :
    s.nestedLT t ↔ toIioEpsilonZero s < toIioEpsilonZero t :=
  (toIioEpsilonZero_props_of_depth_le (max s.depth t.depth) s t
    (le_max_left _ _) (le_max_right _ _)).1

/-- `toIioEpsilonZero` is injective on `NestedMultiset`. -/
theorem toIioEpsilonZero_injective : Function.Injective toIioEpsilonZero := fun s t h ↦
  (toIioEpsilonZero_props_of_depth_le (max s.depth t.depth) s t
    (le_max_left _ _) (le_max_right _ _)).2 h

namespace NestedMultiset

/-- Linear order on `NestedMultiset` given by the recursive Dershowitz–Manna multiset order. -/
noncomputable instance instLinearOrder : LinearOrder NestedMultiset :=
  LinearOrder.lift' toIioEpsilonZero toIioEpsilonZero_injective

/-- Zero (empty-children) element on `NestedMultiset`. -/
noncomputable instance instZero : Zero NestedMultiset := ⟨node 0⟩

/-- Definitional equation for `0 : NestedMultiset`. -/
theorem zero_def : (0 : NestedMultiset) = node 0 := rfl

@[simp, grind =] theorem children_zero : (0 : NestedMultiset).children = 0 := by
  rw [zero_def, children_node]

noncomputable instance instOrderBot : OrderBot NestedMultiset where
  bot := 0
  bot_le t := by
    by_cases ht : t = 0
    · exact le_of_eq ht.symm
    · exact le_of_lt (nestedLT_iff_toIioEpsilonZero.mp (nestedLT_iff_exists.mpr
        ⟨0, 0, t.children, fun h0 ↦ ht (by rw [← node_children t, h0, zero_def]),
          by rw [children_zero, zero_add], (zero_add _).symm,
          fun y hy ↦ (Multiset.notMem_zero y hy).elim⟩))

@[simp, grind =] theorem bot_eq_zero : (⊥ : NestedMultiset) = 0 := rfl

/-- Strict order on `NestedMultiset` coincides with `Multiset.IsDershowitzMannaLT` on `children`. -/
theorem lt_iff_isDershowitzMannaLT {s t : NestedMultiset} :
    s < t ↔ Multiset.IsDershowitzMannaLT s.children t.children := by
  change toIioEpsilonZero s < toIioEpsilonZero t ↔ _
  rw [← nestedLT_iff_toIioEpsilonZero, nestedLT_iff_exists]
  simp_rw [nestedLT_iff_toIioEpsilonZero]; rfl

/-- Non-strict order on `NestedMultiset` agrees with `IsDershowitzMannaLE` on `children`. -/
theorem le_iff_isDershowitzMannaLE {s t : NestedMultiset} :
    s ≤ t ↔ PaperLib.Data.Multiset.IsDershowitzMannaLE s.children t.children := by
  rw [le_iff_eq_or_lt, lt_iff_isDershowitzMannaLT, PaperLib.Data.Multiset.isDershowitzMannaLE_iff]
  exact ⟨fun h ↦ h.elim (fun heq ↦ Or.inl (congrArg children heq)) Or.inr,
    fun h ↦ h.elim (fun heq ↦ Or.inl (by rw [← node_children s, ← node_children t, heq])) Or.inr⟩

/-- `NestedMultiset` is well-ordered under the recursive Dershowitz–Manna order `<`. -/
noncomputable instance instWellFoundedLT : WellFoundedLT NestedMultiset :=
  InvImage.wf toIioEpsilonZero wellFounded_lt

end NestedMultiset

/-- `toIioEpsilonZero` is strictly monotone. -/
theorem toIioEpsilonZero_strictMono : StrictMono toIioEpsilonZero := fun _ _ h ↦ h

/-- `toIioEpsilonZero` is surjective onto `Set.Iio (Ordinal.epsilon.{0} 0)`. -/
theorem toIioEpsilonZero_surjective : Function.Surjective toIioEpsilonZero := by
  intro x; induction x using WellFoundedLT.induction with | ind x ih =>
  let c := Order.CantorNormalForm.epsilonZeroOrderIso.symm x
  have hc_lt : ∀ e ∈ c.toList, e < x := fun e he ↦ by
    have he' : e.1 ∈ (Order.CantorNormalForm.ofOrdinal x.1).toList := by
      rw [← Order.CantorNormalForm.map_subtype_ofIioEpsilonZero x,
        ← Order.CantorNormalForm.epsilonZeroOrderIso_symm_apply x,
          Order.CantorNormalForm.toList_map]
      exact List.mem_map_of_mem he
    have hpow : ω ^ e.1 ≤ x.1 := by
      rw [← Order.CantorNormalForm.evalOrdinal_ofOrdinal x.1]
      exact Order.CantorNormalForm.opow_le_evalOrdinal_of_mem_toList he'
    by_contra hle; rw [not_lt] at hle
    exact not_le_of_gt x.2 (Ordinal.epsilon_zero_le_of_omega0_opow_le
      (((isNormal_opow one_lt_omega0).strictMono.monotone hle).trans hpow))
  have hpre : ∀ l : List (Set.Iio (Ordinal.epsilon.{0} 0)),
      (∀ e ∈ l, e < x) → ∃ l' : List NestedMultiset, l'.map toIioEpsilonZero = l := fun l hl ↦ by
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons e es ih_l =>
      obtain ⟨t, ht⟩ := ih e (hl e List.mem_cons_self)
      obtain ⟨ts, hts⟩ := ih_l (fun z hz ↦ hl z (List.mem_cons_of_mem e hz))
      exact ⟨t :: ts, by rw [List.map_cons, ht, hts]⟩
  obtain ⟨l', hl'⟩ := hpre c.toList hc_lt
  refine ⟨NestedMultiset.node (l' : Multiset NestedMultiset), ?_⟩
  rw [toIioEpsilonZero_node, Multiset.map_coe, hl', ← dmOrderEquivCantorNormalForm_symm_apply,
    (dmOrderEquivCantorNormalForm _).apply_symm_apply,
    Order.CantorNormalForm.epsilonZeroOrderIso.apply_symm_apply]

/-- **Nested multisets order-isomorphism theorem**: `NestedMultiset` equipped with the
recursive Dershowitz–Manna order is canonically order-isomorphic to
`Set.Iio (Ordinal.epsilon 0)`. -/
noncomputable def nestedMultisetEquivIioEpsilonZero :
    NestedMultiset ≃o Set.Iio (Ordinal.epsilon.{0} 0) where
  toEquiv := Equiv.ofBijective toIioEpsilonZero
    ⟨toIioEpsilonZero_strictMono.injective, toIioEpsilonZero_surjective⟩
  map_rel_iff' := toIioEpsilonZero_strictMono.le_iff_le

@[simp, grind =] theorem nestedMultisetEquivIioEpsilonZero_apply (t : NestedMultiset) :
    nestedMultisetEquivIioEpsilonZero t = toIioEpsilonZero t := by rfl

/-- Evaluation of `0 : NestedMultiset` under `nestedMultisetEquivIioEpsilonZero` is `0`. -/
@[grind =] theorem coe_nestedMultisetEquivIioEpsilonZero_zero :
    (nestedMultisetEquivIioEpsilonZero 0 : Ordinal.{0}) = 0 := by
  rw [nestedMultisetEquivIioEpsilonZero_apply, NestedMultiset.zero_def, toIioEpsilonZero_node,
    Multiset.map_zero]
  have h0 : dmOrderEquivCantorNormalForm (Set.Iio (Ordinal.epsilon.{0} 0))
      (DMOrder.ofMultiset 0) = 0 := Order.CantorNormalForm.ext (Multiset.sort_zero _)
  rw [h0, Order.CantorNormalForm.coe_epsilonZeroOrderIso]
  simp only [Order.CantorNormalForm.map_zero, Order.CantorNormalForm.evalOrdinal_zero]

/-- Evaluation of a singleton node `NestedMultiset.node {t}` under
`nestedMultisetEquivIioEpsilonZero` is `ω ^ nestedMultisetEquivIioEpsilonZero t`. -/
@[grind =] theorem coe_nestedMultisetEquivIioEpsilonZero_singleton (t : NestedMultiset) :
    (nestedMultisetEquivIioEpsilonZero (NestedMultiset.node {t}) : Ordinal.{0}) =
      ω ^ (nestedMultisetEquivIioEpsilonZero t : Ordinal.{0}) := by
  rw [nestedMultisetEquivIioEpsilonZero_apply, nestedMultisetEquivIioEpsilonZero_apply,
    toIioEpsilonZero_node, Multiset.map_singleton]
  have hcnf : dmOrderEquivCantorNormalForm (Set.Iio (Ordinal.epsilon.{0} 0))
      (DMOrder.ofMultiset {toIioEpsilonZero t}) =
      Order.CantorNormalForm.monomial (toIioEpsilonZero t) :=
    Order.CantorNormalForm.ext (Multiset.sort_singleton _ _)
  rw [hcnf, Order.CantorNormalForm.coe_epsilonZeroOrderIso,
    Order.CantorNormalForm.map_monomial, Order.CantorNormalForm.evalOrdinal_monomial]; rfl

/-- Exact ordinal order type of `NestedMultiset`: `typeLT NestedMultiset = ε₀`. -/
theorem typeLT_nestedMultiset : typeLT NestedMultiset = Ordinal.epsilon.{0} 0 := by
  rw [← Ordinal.lift_inj.{1, 0}, nestedMultisetEquivIioEpsilonZero.toRelIsoLT.ordinal_lift_type_eq,
    Ordinal.lift_id'.{0, 1}, Ordinal.type_lt_Iio]

/-- **Master ordinal order-type theorem**: `DMOrder (Set.Iio α) ≃o Set.Iio (ω ^ α)` (with order
type `ω ^ α`) and `NestedMultiset ≃o Set.Iio ε₀` (with order type `ε₀`). -/
theorem nestedMultiset_cantorNormalForm_omegaPowIso (α : Ordinal.{u}) :
    Nonempty (DMOrder (Set.Iio α) ≃o Set.Iio (Ordinal.omega0 ^ α)) ∧
    typeLT (DMOrder (Set.Iio α)) = Ordinal.lift.{u + 1} (Ordinal.omega0 ^ α) ∧
    typeLT (DMOrder α.ToType) = Ordinal.omega0 ^ α ∧
    Nonempty (NestedMultiset ≃o Set.Iio (Ordinal.epsilon.{0} 0)) ∧
    typeLT NestedMultiset = Ordinal.epsilon.{0} 0 :=
  ⟨⟨dmOrderIioEquivIioOmegaPow α⟩, typeLT_dmOrder_Iio α, typeLT_dmOrder_toType α,
   ⟨nestedMultisetEquivIioEpsilonZero⟩, typeLT_nestedMultiset⟩

end NestedMultisetSection

/-! ### Section 5: MacMahon monotonicity, submultiset well-ordering, and termination -/

section ApplicationsAndWitnesses

private lemma multiset_map_pow_sum_le {Y : Multiset ℕ} {B m : ℕ}
    (hB : 0 < B) (hYm : ∀ y ∈ Y, y ≤ m) : (Y.map (fun k ↦ B ^ k)).sum ≤ Y.card * B ^ m := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons y Y ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.succ_mul,
      add_comm (Y.card * B ^ m)]
    exact Nat.add_le_add (Nat.pow_le_pow_right hB (hYm y (Multiset.mem_cons_self y Y)))
      (ih fun z hz ↦ hYm z (Multiset.mem_cons_of_mem hz))

private lemma multiset_exists_max_nat {Z : Multiset ℕ} (hZ : Z ≠ 0) :
    ∃ m ∈ Z, ∀ z ∈ Z, z ≤ m := by
  induction Z using Multiset.induction_on with
  | empty => exact absurd rfl hZ
  | cons z₀ Z' ih =>
    by_cases hZ'0 : Z' = 0
    · subst hZ'0; exact ⟨z₀, Multiset.mem_cons_self z₀ 0, fun z hz ↦
        (Multiset.mem_cons.mp hz).elim (· ▸ le_rfl) (fun h ↦ (Multiset.notMem_zero z h).elim)⟩
    · obtain ⟨m', hm', hmax'⟩ := ih hZ'0
      by_cases hm'z : m' ≤ z₀
      · exact ⟨z₀, Multiset.mem_cons_self z₀ Z', fun z hz ↦
          (Multiset.mem_cons.mp hz).elim (· ▸ le_rfl) (fun h ↦ (hmax' z h).trans hm'z)⟩
      · exact ⟨m', Multiset.mem_cons_of_mem hm', fun z hz ↦
          (Multiset.mem_cons.mp hz).elim (· ▸ le_of_not_ge hm'z) (hmax' z)⟩

/-- **MacMahon / exponential-weight monotonicity** on `Multiset ℕ`: whenever `M.card < B` and
`Multiset.IsDershowitzMannaLT M N`, weighting each element `k` by `B ^ k` strictly increases
the multiset sum. -/
theorem multiset_sum_lt_of_dmLT {M N : Multiset ℕ} {B : ℕ}
    (hB : M.card < B) (h : Multiset.IsDershowitzMannaLT M N) :
    (M.map (fun k ↦ B ^ k)).sum < (N.map (fun k ↦ B ^ k)).sum := by
  rcases h with ⟨X, Y, Z, hZ, rfl, rfl, hYZ⟩
  rw [Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add]
  refine Nat.add_lt_add_left ?_ _; have hBpos : 0 < B := Nat.zero_lt_of_lt hB
  by_cases hY : Y = 0
  · subst hY; rw [Multiset.map_zero, Multiset.sum_zero]
    obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hZ
    exact lt_of_lt_of_le (Nat.pow_pos hBpos)
      (Multiset.single_le_sum (fun x _ ↦ Nat.zero_le x) (B ^ z) (Multiset.mem_map_of_mem _ hz))
  · obtain ⟨m, hmZ, hmax⟩ := multiset_exists_max_nat hZ
    have hmpos : 1 ≤ m := by
      obtain ⟨y₀, hy₀⟩ := Multiset.exists_mem_of_ne_zero hY; obtain ⟨z₀, hz₀, hyz₀⟩ := hYZ y₀ hy₀
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le y₀) (lt_of_lt_of_le hyz₀ (hmax z₀ hz₀)))
    have hYm : ∀ y ∈ Y, y ≤ m - 1 := fun y hy ↦ by
      obtain ⟨z, hz, hyz⟩ := hYZ y hy; have hym : y < m := lt_of_lt_of_le hyz (hmax z hz); omega
    have hYcard : Y.card < B :=
      (Nat.le_add_left Y.card X.card).trans_lt (by simpa only [Multiset.card_add] using hB)
    have hlt_pow : Y.card * B ^ (m - 1) < B ^ m := by
      have hmul : Y.card * B ^ (m - 1) < B * B ^ (m - 1) :=
        Nat.mul_lt_mul_of_pos_right hYcard (Nat.pow_pos hBpos)
      rwa [mul_comm B _, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hmpos] at hmul
    exact lt_of_le_of_lt (multiset_map_pow_sum_le hBpos hYm) (lt_of_lt_of_le hlt_pow
      (Multiset.single_le_sum (fun x _ ↦ Nat.zero_le x) (B ^ m) (Multiset.mem_map_of_mem _ hmZ)))

/-- Pointwise `≤`-related multisets of natural numbers satisfy strict sum inequality when
distinct. -/
theorem multiset_sum_lt_of_rel_le_of_ne {M N : Multiset ℕ}
    (hrel : Multiset.Rel (· ≤ ·) M N) (hne : M ≠ N) : M.sum < N.sum := by
  induction hrel with
  | zero => exact absurd rfl hne
  | @cons a b as bs hab htail ih =>
    rw [Multiset.sum_cons, Multiset.sum_cons]
    rcases lt_or_eq_of_le hab with halt | rfl
    · exact Nat.add_lt_add_of_lt_of_le halt (Multiset.sum_le_sum_of_rel_le htail)
    · exact Nat.add_lt_add_left (ih (fun h0 ↦ hne (by rw [h0]))) a

/-- Strict submultiset inclusion `<` on `Multiset α` is well-founded for any type `α`. -/
theorem wellFounded_submultiset_lt (α : Type u) :
    WellFounded ((· < ·) : Multiset α → Multiset α → Prop) :=
  Multiset.instWellFoundedLT

/-- One-step rewrite transition on a finite worklist `Multiset (ℕ ×ₗ ℕ)` of pending Ackermann
calls `A(m, n)`. -/
inductive AckermannWorklistStep : Multiset (ℕ ×ₗ ℕ) → Multiset (ℕ ×ₗ ℕ) → Prop
  | base (R : Multiset (ℕ ×ₗ ℕ)) (n : ℕ) : AckermannWorklistStep R (toLex (0, n) ::ₘ R)
  | succZero (R : Multiset (ℕ ×ₗ ℕ)) (m : ℕ) :
      AckermannWorklistStep (toLex (m, 1) ::ₘ R) (toLex (m + 1, 0) ::ₘ R)
  | succSucc (R : Multiset (ℕ ×ₗ ℕ)) (m n k : ℕ) :
      AckermannWorklistStep (toLex (m, k) ::ₘ toLex (m + 1, n) ::ₘ R) (toLex (m + 1, n + 1) ::ₘ R)

/-- Every Ackermann worklist rewrite step strictly decreases in `Multiset.IsDershowitzMannaLT`. -/
theorem ackermannWorklistStep_lt_dm {W' W : Multiset (ℕ ×ₗ ℕ)}
    (h : AckermannWorklistStep W' W) : Multiset.IsDershowitzMannaLT W' W := by
  cases h with
  | base _ _ =>
    exact PaperLib.Data.Multiset.isDershowitzMannaLT_of_le_of_ne (Multiset.le_cons_self _ _)
      (fun h0 ↦ absurd (congrArg Multiset.card h0) (by simp))
  | succZero _ m =>
    exact PaperLib.Data.Multiset.isDershowitzMannaLT_of_lt_cons
      (Prod.Lex.toLex_lt_toLex.mpr (.inl (Nat.lt_succ_self m)))
  | succSucc R m n k =>
    have hrep := PaperLib.Data.Multiset.isDershowitzMannaLT_of_singleton_replace (X := R)
      (Y := {toLex (m, k), toLex (m + 1, n)}) (a := toLex (m + 1, n + 1)) fun y hy ↦ by
        rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact Prod.Lex.toLex_lt_toLex.mpr (.inl (Nat.lt_succ_self m))
        · exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, Nat.lt_succ_self n⟩)
    simpa only [← Multiset.singleton_add, Multiset.insert_eq_cons, add_comm, add_left_comm,
      add_assoc] using hrep

/-- **Ackermann worklist termination**: the Ackermann worklist rewrite relation on
`Multiset (ℕ ×ₗ ℕ)` is well-founded. -/
theorem wellFounded_ackermannWorklistStep : WellFounded AckermannWorklistStep :=
  Subrelation.wf ackermannWorklistStep_lt_dm Multiset.wellFounded_isDershowitzMannaLT

/-- One-step Kirby–Paris Hydra chop-and-sprout move with sprouting parameter `n : ℕ` on
`NestedMultiset`. -/
inductive HydraStep (n : ℕ) : NestedMultiset → NestedMultiset → Prop
  | chopRootLeaf (M : Multiset NestedMultiset) :
      HydraStep n (NestedMultiset.node M) (NestedMultiset.node (0 ::ₘ M))
  | chopGrandchildLeaf (M C : Multiset NestedMultiset) :
      HydraStep n (NestedMultiset.node (Multiset.replicate n (NestedMultiset.node C) + M))
        (NestedMultiset.node (NestedMultiset.node (0 ::ₘ C) ::ₘ M))
  | descend (M : Multiset NestedMultiset) {u u' : NestedMultiset} : HydraStep n u' u →
      HydraStep n (NestedMultiset.node (u' ::ₘ M)) (NestedMultiset.node (u ::ₘ M))

/-- Unrestricted Kirby–Paris Hydra battle step over an arbitrary sprouting parameter `n`. -/
def HydraBattleStep (H' H : NestedMultiset) : Prop := ∃ n : ℕ, HydraStep n H' H

private lemma node_lt_node_zero_cons (M : Multiset NestedMultiset) :
    NestedMultiset.node M < NestedMultiset.node (0 ::ₘ M) := by
  rw [NestedMultiset.lt_iff_isDershowitzMannaLT, NestedMultiset.children_node,
    NestedMultiset.children_node]
  exact PaperLib.Data.Multiset.isDershowitzMannaLT_of_le_of_ne (Multiset.le_cons_self M 0)
    (fun h0 ↦ absurd (congrArg Multiset.card h0) (by simp))

/-- Every parameter-indexed Hydra step strictly decreases in `NestedMultiset`. -/
theorem hydraStep_lt {n : ℕ} {H' H : NestedMultiset} (h : HydraStep n H' H) : H' < H := by
  induction h with
  | chopRootLeaf M => exact node_lt_node_zero_cons M
  | chopGrandchildLeaf M C =>
    have hC : NestedMultiset.node C < NestedMultiset.node (0 ::ₘ C) :=
      node_lt_node_zero_cons C
    rw [NestedMultiset.lt_iff_isDershowitzMannaLT, NestedMultiset.children_node,
      NestedMultiset.children_node]
    have hrep := PaperLib.Data.Multiset.isDershowitzMannaLT_of_singleton_replace (X := M)
      (Y := Multiset.replicate n (NestedMultiset.node C)) (a := NestedMultiset.node (0 ::ₘ C))
      fun y hy ↦ (Multiset.mem_replicate.mp hy).2 ▸ hC
    simpa only [← Multiset.singleton_add, add_comm, add_left_comm, add_assoc] using hrep
  | descend M _ ih =>
    rw [NestedMultiset.lt_iff_isDershowitzMannaLT, NestedMultiset.children_node,
      NestedMultiset.children_node]; exact PaperLib.Data.Multiset.isDershowitzMannaLT_of_lt_cons ih

/-- Every unrestricted Hydra battle step strictly decreases in `NestedMultiset`. -/
theorem hydraBattleStep_lt {H' H : NestedMultiset} (h : HydraBattleStep H' H) : H' < H := by
  rcases h with ⟨n, hn⟩; exact hydraStep_lt hn

/-- **Kirby–Paris Hydra termination**: the unrestricted Hydra battle relation on
`NestedMultiset` is well-founded. -/
theorem wellFounded_hydraBattleStep : WellFounded HydraBattleStep :=
  Subrelation.wf hydraBattleStep_lt wellFounded_lt

/-- No infinite sequence of Kirby–Paris Hydra battle steps exists. -/
theorem hydra_terminates (f : ℕ → NestedMultiset) :
    ¬ ∀ k : ℕ, HydraBattleStep (f (k + 1)) (f k) := fun hf ↦
  (wellFounded_iff_isEmpty_descending_chain.mp wellFounded_hydraBattleStep).false ⟨f, hf⟩

/-! #### Non-vacuity and separation witnesses -/

example : Multiset.IsDershowitzMannaLT ({0, 0} : Multiset ℕ) {1} ∧
    DMOrder.ofMultiset ({0, 0} : Multiset ℕ) < DMOrder.ofMultiset {1} :=
  have hdm : Multiset.IsDershowitzMannaLT ({0, 0} : Multiset ℕ) {1} := by
    simpa only [zero_add] using PaperLib.Data.Multiset.isDershowitzMannaLT_of_singleton_replace
      (X := (0 : Multiset ℕ)) (Y := {0, 0}) (a := (1 : ℕ)) (by decide)
  ⟨hdm, DMOrder.lt_iff_isDershowitzMannaLT.mpr hdm⟩

example : Multiset.IsDershowitzMannaLT ({1, 1} : Multiset ℕ) {2} ∧
    ({1, 1} : Multiset ℕ).sum = ({2} : Multiset ℕ).sum ∧
    (({1, 1} : Multiset ℕ).map (fun k ↦ 3 ^ k)).sum <
      (({2} : Multiset ℕ).map (fun k ↦ 3 ^ k)).sum :=
  have hdm : Multiset.IsDershowitzMannaLT ({1, 1} : Multiset ℕ) {2} := by
    simpa only [zero_add] using PaperLib.Data.Multiset.isDershowitzMannaLT_of_singleton_replace
      (X := (0 : Multiset ℕ)) (Y := {1, 1}) (a := (2 : ℕ)) (by decide)
  ⟨hdm, by decide, multiset_sum_lt_of_dmLT (by decide) hdm⟩

private noncomputable def nmZero : NestedMultiset := 0

private noncomputable def nmOne : NestedMultiset := NestedMultiset.node {nmZero}

private noncomputable def nmTwo : NestedMultiset := NestedMultiset.node {nmZero, nmZero}

private noncomputable def nmOmega : NestedMultiset := NestedMultiset.node {nmOne}

private noncomputable def nmOmegaPowOmega : NestedMultiset := NestedMultiset.node {nmOmega}

example :
    nmZero < nmOne ∧ nmOne < nmTwo ∧ nmTwo < nmOmega ∧ nmOmega < nmOmegaPowOmega ∧
    (nestedMultisetEquivIioEpsilonZero nmZero : Ordinal.{0}) = 0 ∧
    (nestedMultisetEquivIioEpsilonZero nmOne : Ordinal.{0}) = 1 ∧
    (nestedMultisetEquivIioEpsilonZero nmTwo : Ordinal.{0}) = 2 ∧
    (nestedMultisetEquivIioEpsilonZero nmOmega : Ordinal.{0}) = Ordinal.omega0 ∧
    (nestedMultisetEquivIioEpsilonZero nmOmegaPowOmega : Ordinal.{0}) =
      Ordinal.omega0 ^ Ordinal.omega0 := by
  have he0 : (nestedMultisetEquivIioEpsilonZero nmZero : Ordinal.{0}) = 0 :=
    coe_nestedMultisetEquivIioEpsilonZero_zero
  have he1 : (nestedMultisetEquivIioEpsilonZero nmOne : Ordinal.{0}) = 1 := by
    rw [nmOne, coe_nestedMultisetEquivIioEpsilonZero_singleton, he0, Ordinal.opow_zero]
  have he2 : (nestedMultisetEquivIioEpsilonZero nmTwo : Ordinal.{0}) = 2 := by
    rw [nmTwo, nestedMultisetEquivIioEpsilonZero_apply, toIioEpsilonZero_node]
    let z : Set.Iio (Ordinal.epsilon.{0} 0) := ⟨0, Ordinal.epsilon_pos 0⟩
    have hz : toIioEpsilonZero nmZero = z := Subtype.ext he0
    have hsorted : ([z, z] : List (Set.Iio (Ordinal.epsilon.{0} 0))).SortedGE := by
      rw [List.sortedGE_cons, List.sortedGE_iff_pairwise]; simp
    have hcnf2 : dmOrderEquivCantorNormalForm (Set.Iio (Ordinal.epsilon.{0} 0))
        (DMOrder.ofMultiset ({z, z} : Multiset _)) = ⟨[z, z], hsorted⟩ :=
      Order.CantorNormalForm.ext (by
        change Multiset.sort ({z, z} : Multiset _) (· ≥ ·) = [z, z]
        rw [Multiset.insert_eq_cons, Multiset.sort_cons z {z} (· ≥ ·)
          (fun _ hb ↦ by rw [Multiset.mem_singleton.mp hb]), Multiset.sort_singleton])
    have hmap2 : ({nmZero, nmZero} : Multiset NestedMultiset).map toIioEpsilonZero = {z, z} := by
      rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, hz]; rfl
    rw [hmap2, hcnf2, Order.CantorNormalForm.coe_epsilonZeroOrderIso]
    change Order.CantorNormalForm.evalOrdinal
      (Order.CantorNormalForm.map (OrderEmbedding.subtype _) ⟨[z, z], hsorted⟩) = 2
    rw [Order.CantorNormalForm.evalOrdinal_def, Order.CantorNormalForm.toList_map]
    simp [z, Ordinal.opow_zero, one_add_one_eq_two]
  have hew : (nestedMultisetEquivIioEpsilonZero nmOmega : Ordinal.{0}) = Ordinal.omega0 := by
    rw [nmOmega, coe_nestedMultisetEquivIioEpsilonZero_singleton, he1, Ordinal.opow_one]
  have heww : (nestedMultisetEquivIioEpsilonZero nmOmegaPowOmega : Ordinal.{0}) =
      Ordinal.omega0 ^ Ordinal.omega0 := by
    rw [nmOmegaPowOmega, coe_nestedMultisetEquivIioEpsilonZero_singleton, hew]
  have hlt : ∀ {a b : NestedMultiset}, (nestedMultisetEquivIioEpsilonZero a : Ordinal.{0}) <
      (nestedMultisetEquivIioEpsilonZero b : Ordinal.{0}) → a < b :=
    fun h ↦ nestedMultisetEquivIioEpsilonZero.lt_iff_lt.mp h
  exact ⟨hlt (by rw [he0, he1]; exact zero_lt_one), hlt (by rw [he1, he2]; exact one_lt_two),
    hlt (by rw [he2, hew]; exact Ordinal.natCast_lt_omega0 2),
    hlt (by rw [hew, heww]; simpa only [Ordinal.opow_one] using
      (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono Ordinal.one_lt_omega0),
    he0, he1, he2, hew, heww⟩

example : AckermannWorklistStep {toLex (0, 5), toLex (1, 0)} {toLex (1, 1)} := by
  simpa using AckermannWorklistStep.succSucc 0 0 0 5

example (n : ℕ) : HydraStep n
    (NestedMultiset.node {NestedMultiset.node (Multiset.replicate n (0 : NestedMultiset))})
    nmOmegaPowOmega := by
  have h1 : HydraStep n
      (NestedMultiset.node (Multiset.replicate n (0 : NestedMultiset))) nmOmega := by
    simpa only [add_zero, nmOmega, nmOne, nmZero, NestedMultiset.zero_def,
      Multiset.insert_eq_cons, Multiset.cons_zero] using HydraStep.chopGrandchildLeaf (n := n) 0 0
  simpa only [nmOmegaPowOmega, Multiset.cons_zero, Multiset.insert_eq_cons] using
    HydraStep.descend 0 h1

end ApplicationsAndWitnesses

end PaperLib.Data.Multiset
