/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Distributed.TimestampedStackBase
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Atomic and Interval Timestamp Reductions for Timestamped Concurrent Stacks

Formalizes the order-theoretic reductions from plain atomic and interval timestamp executions to
full timestamped-stack key invariants and base-domain visibility axioms, proved under standard Lean
axioms:

1. **Strict partial order on abstract timestamps**: irreflexivity and transitivity of
   `Order.AbstractTimestamp.lt`.
2. **Atomic timestamp reduction**: pop-totality, key invariants, full invariants, and base-domain
   visibility axioms for linearly ordered raw timestamps (including `AtomicStamp`) under
   per-push timestamp injectivity.
3. **Plain-to-abstract lifting**: lifting plain-timestamp miss and negative-transitivity
   hypotheses to abstract timestamps using `TSStackStructuralInvariants`.
4. **Interval timestamp reduction**: `TSIntervalStampProps`, strict partial order and pop-totality
   of `d.intervalOrderExt`, lifted key invariants, and base-domain visibility axioms.
5. **Non-vacuity witness**: a three-event `IntervalStamp` execution satisfying all structural,
   interval, and key invariants as well as `StackVisAxioms`, where `d.intervalOrderExt` strictly
   refines `Order.AbstractTimestamp.lt`.

## Main definitions

* `Distributed.Stack.TSIntervalStampProps`: bundled plain-timestamp trace properties (disjoint-push
  monotonicity, late misses under `Order.AbstractTimestamp.lt`, and negative transitivity across
  pop end orderings).

## Main results

* `Distributed.Stack.abstractTimestamp_lt_irrefl`, `Distributed.Stack.abstractTimestamp_lt_trans`:
  strict partial order on `Order.AbstractTimestamp`.
* `Distributed.Stack.atomic_popTotal`, `Distributed.Stack.atomic_keyInvariants`,
  `Distributed.Stack.atomic_invariants`, `Distributed.Stack.atomic_base_visAxioms_of_disjoint`,
  `Distributed.Stack.atomic_base_visAxioms`: atomic-timestamp reduction to `StackVisAxioms`.
* `Distributed.Stack.misses_abstract_of_plain`, `Distributed.Stack.negative_trans_of_plain`:
  plain-to-abstract lifting lemmas.
* `Distributed.Stack.intervalOrderExt_irrefl`, `Distributed.Stack.intervalOrderExt_trans`,
  `Distributed.Stack.intervalOrderExt_trans_of_props`, `Distributed.Stack.interval_popTotal`,
  `Distributed.Stack.interval_disjoint_push`, `Distributed.Stack.interval_misses_are_late`,
  `Distributed.Stack.interval_keyInvariants`, `Distributed.Stack.interval_invariants`,
  `Distributed.Stack.interval_base_visAxioms_of_disjoint`,
  `Distributed.Stack.interval_base_visAxioms`: interval-order extension reduction to
  `StackVisAxioms`.

## References

* M. Dodds, A. Haas, and C. M. Kirsch, *A scalable, correct time-stamped stack*, Proceedings of the
  42nd ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL 2015), pp. 633–646,
  doi:10.1145/2676726.2676963, Zbl 1345.68116.
* N. A. Lynch, *Distributed Algorithms*, Morgan Kaufmann (1996), ISBN 1-55860-348-4,
  Zbl 0877.68061.
* P. C. Fishburn, *Interval Orders and Interval Graphs: A Study of Partially Ordered Sets*, Wiley,
  New York (1985), ISBN 978-0-471-81284-5, Zbl 0551.06001.
-/

public section

namespace Distributed.Stack

open Distributed Order

universe u u₁ u₂ u₃ u₄ u₅

/-! ### Strict partial order on abstract timestamps -/

/-- `Order.AbstractTimestamp.lt` is irreflexive over any preordered raw timestamp domain. -/
theorem abstractTimestamp_lt_irrefl {Id : Type u₄} {τ : Type u₅} [Preorder τ]
    (a : Order.AbstractTimestamp Id τ) : ¬ a.lt a :=
  Order.AbstractTimestamp.lt_irrefl a

/-- `Order.AbstractTimestamp.lt` is transitive over any preordered raw timestamp domain. -/
theorem abstractTimestamp_lt_trans {Id : Type u₄} {τ : Type u₅} [Preorder τ]
    {a b c : Order.AbstractTimestamp Id τ} (hab : a.lt b) (hbc : b.lt c) : a.lt c :=
  Order.AbstractTimestamp.lt_trans hab hbc

/-! ### Internal helpers on abstract timestamps and spans -/

section Helpers

variable {Ev : Type u₁} {Rep : Type u₂} [LinearOrder Rep] {Val : Type u₃}
  {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)} {clock : RepClock Rep}
  {Id : Type u₄} {τ : Type u₅}

private theorem abs_leRel_refl [LT τ] (a : Order.AbstractTimestamp Id τ) : a.leRel a :=
  (Order.AbstractTimestamp.leRel_iff a a).mpr (Or.inl rfl)

private theorem abs_leRel_trans [Preorder τ] {a b c : Order.AbstractTimestamp Id τ}
    (hab : a.leRel b) (hbc : b.leRel c) : a.leRel c := by
  rw [Order.AbstractTimestamp.leRel_iff] at hab hbc ⊢
  rcases hab with rfl | hab
  · exact hbc
  · rcases hbc with rfl | hbc
    · exact Or.inr hab
    · exact Or.inr (lt_trans hab hbc)

private theorem abs_lt_of_lt_of_leRel [Preorder τ] {a b c : Order.AbstractTimestamp Id τ}
    (hab : a.lt b) (hbc : b.leRel c) : a.lt c := by
  rw [Order.AbstractTimestamp.lt_iff] at hab ⊢
  rw [Order.AbstractTimestamp.leRel_iff] at hbc
  rcases hbc with rfl | hbc
  · exact hab
  · exact lt_trans hab hbc

private theorem abs_lt_of_leRel_of_lt [Preorder τ] {a b c : Order.AbstractTimestamp Id τ}
    (hab : a.leRel b) (hbc : b.lt c) : a.lt c := by
  rw [Order.AbstractTimestamp.leRel_iff] at hab
  rw [Order.AbstractTimestamp.lt_iff] at hbc ⊢
  rcases hab with rfl | hab
  · exact hbc
  · exact lt_trans hab hbc

private theorem abs_eq_of_leRel_of_not_lt [LT τ] {a b : Order.AbstractTimestamp Id τ}
    (hle : a.leRel b) (hnlt : ¬ a.lt b) : a = b := by
  rw [Order.AbstractTimestamp.leRel_iff] at hle
  rw [Order.AbstractTimestamp.lt_iff] at hnlt
  exact hle.resolve_right hnlt

private theorem eqSome_of_some_eq {α : Type*} {a b : Option α} {x : α}
    (ha : a = some x) (hb : b = some x) : EqSome a b :=
  (EqSome_iff a b).mpr ⟨x, ha, hb⟩

private theorem endRep_lt_trans {a b c : Option (Span Rep)}
    (hab : RelSome (fun s₁ s₂ : Span Rep ↦ s₁.endRep < s₂.endRep) a b)
    (hbc : RelSome (fun s₁ s₂ : Span Rep ↦ s₁.endRep < s₂.endRep) b c) :
    RelSome (fun s₁ s₂ : Span Rep ↦ s₁.endRep < s₂.endRep) a c := by
  rcases (RelSome_iff _ a b).mp hab with ⟨sa, sb, hsa, hsb1, hlt1⟩
  rcases (RelSome_iff _ b c).mp hbc with ⟨sb', sc, hsb2, hsc, hlt2⟩
  have hsb : sb = sb' := Option.some.inj (hsb1.symm.trans hsb2)
  subst hsb
  exact (RelSome_iff _ a c).mpr ⟨sa, sc, hsa, hsc, lt_trans hlt1 hlt2⟩

private theorem endRep_lt_irrefl {a : Option (Span Rep)}
    (h : RelSome (fun s₁ s₂ : Span Rep ↦ s₁.endRep < s₂.endRep) a a) : False := by
  rcases (RelSome_iff _ a a).mp h with ⟨s₁, s₂, h1, h2, hlt⟩
  have hs : s₁ = s₂ := Option.some.inj (h1.symm.trans h2)
  subst hs
  exact lt_irrefl _ hlt

private theorem endRep_lt_asymm {a b : Option (Span Rep)}
    (hab : RelSome (fun s₁ s₂ : Span Rep ↦ s₁.endRep < s₂.endRep) a b)
    (hba : RelSome (fun s₁ s₂ : Span Rep ↦ s₁.endRep < s₂.endRep) b a) : False :=
  endRep_lt_irrefl (endRep_lt_trans hab hba)

private theorem push_eq_of_absStampOf_eq {d : TSStackTrace H clock Id τ}
    (hstruct : TSStackStructuralInvariants d) {u₁ u₂ : Ev} {a : Order.AbstractTimestamp Id τ}
    (hu₁ : isPushEvent H u₁) (hu₂ : isPushEvent H u₂)
    (h1 : d.absStampOf u₁ = some a) (h2 : d.absStampOf u₂ = some a) : u₁ = u₂ := by
  have hid₁ : d.nodeId u₁ = some a.id := ((d.absStampOf_eq_some_iff u₁ a).mp h1).1
  have hid₂ : d.nodeId u₂ = some a.id := ((d.absStampOf_eq_some_iff u₂ a).mp h2).1
  exact hstruct.push_id_injective u₁ u₂ hu₁ hu₂ (eqSome_of_some_eq hid₁ hid₂)

private theorem pop_eq_of_absStampOf_eqSome {d : TSStackTrace H clock Id τ}
    (hstruct : TSStackStructuralInvariants d) {o₁ o₂ : Ev}
    (ho₁ : isPopEvent H o₁) (ho₂ : isPopEvent H o₂)
    (heq : EqSome (d.absStampOf o₁) (d.absStampOf o₂)) : o₁ = o₂ := by
  rcases (EqSome_iff _ _).mp heq with ⟨a, h1, h2⟩
  have hid₁ : d.nodeId o₁ = some a.id := ((d.absStampOf_eq_some_iff o₁ a).mp h1).1
  have hid₂ : d.nodeId o₂ = some a.id := ((d.absStampOf_eq_some_iff o₂ a).mp h2).1
  exact hstruct.pop_id_injective o₁ o₂ ho₁ ho₂ (eqSome_of_some_eq hid₁ hid₂)

private theorem span_exists_of_absStampOf_eq_some {d : TSStackTrace H clock Id τ}
    (hstruct : TSStackStructuralInvariants d) {x : Ev} {a : Order.AbstractTimestamp Id τ}
    (hx : d.absStampOf x = some a) : ∃ s, d.spanOf x = some s := by
  have hsome : (d.absStampOf x).isSome := by rw [hx]; rfl
  exact Option.isSome_iff_exists.mp ((hstruct.absStampOf_isSome_iff_spanOf_isSome x).mp hsome)

private theorem event_eq_of_endRep_eq {d : TSStackTrace H clock Id τ}
    (hstruct : TSStackStructuralInvariants d) {x y : Ev} {sx sy : Span Rep}
    (hx : d.spanOf x = some sx) (hy : d.spanOf y = some sy)
    (hend : sx.endRep = sy.endRep) : x = y := by
  have hsp : sx = sy := hstruct.endRep_injective x y sx sy hx hy hend
  subst hsp
  exact hstruct.span_injective x y (eqSome_of_some_eq hx hy)

end Helpers

/-! ### Atomic timestamp reduction -/

section AtomicReduction

variable {Ev : Type u₁} {Rep : Type u₂} [LinearOrder Rep] {Val : Type u₃}
  {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)} {clock : RepClock Rep}
  {Id : Type u₄} {τ : Type u₅} [LinearOrder τ]

/-- Pop totality for linearly ordered raw timestamps (such as `AtomicStamp`): if non-eliminated
push timestamps are unique per push, then `Order.AbstractTimestamp.lt` is pop-total. -/
theorem atomic_popTotal {d : TSStackTrace H clock Id τ}
    (hstamp_inj : ∀ u₁ u₂, u₁ ∉ d.elimSet → u₂ ∉ d.elimSet →
      isPushEvent H u₁ → isPushEvent H u₂ →
      ∀ t₁ t₂ : τ, d.stampOf u₁ = some t₁ → d.stampOf u₂ = some t₂ →
        t₁ = t₂ → u₁ = u₂) :
    d.PopTotal Order.AbstractTimestamp.lt := by
  rw [TSStackTrace.PopTotal_iff]
  intro u₁ u₂ _ hu₁_not hu₂_not _ hu₁ hu₂ _ _ a₁ a₂ ha₁ ha₂
  have hst₁ : d.stampOf u₁ = some a₁.stamp := ((d.absStampOf_eq_some_iff u₁ a₁).mp ha₁).2
  have hst₂ : d.stampOf u₂ = some a₂.stamp := ((d.absStampOf_eq_some_iff u₂ a₂).mp ha₂).2
  rcases lt_trichotomy a₁.stamp a₂.stamp with hlt | heq | hgt
  · exact Or.inl ((Order.AbstractTimestamp.lt_iff a₁ a₂).mpr hlt)
  · have hu : u₁ = u₂ := hstamp_inj u₁ u₂ hu₁_not hu₂_not hu₁ hu₂ a₁.stamp a₂.stamp hst₁ hst₂ heq
    subst hu
    exact Or.inr (Or.inr (Option.some.inj (ha₁.symm.trans ha₂)))
  · exact Or.inr (Or.inl ((Order.AbstractTimestamp.lt_iff a₂ a₁).mpr hgt))

/-- Key invariants for linearly ordered raw timestamps (including `AtomicStamp`) under per-push
timestamp injectivity, disjoint-push monotonicity, and late misses. -/
theorem atomic_keyInvariants {d : TSStackTrace H clock Id τ}
    (hstamp_inj : ∀ u₁ u₂, u₁ ∉ d.elimSet → u₂ ∉ d.elimSet →
      isPushEvent H u₁ → isPushEvent H u₂ →
      ∀ t₁ t₂ : τ, d.stampOf u₁ = some t₁ → d.stampOf u₂ = some t₂ →
        t₁ = t₂ → u₁ = u₂)
    (hdisj : ∀ u₁ u₂, isPushEvent H u₁ → isPushEvent H u₂ →
      RelSome Span.precedes (d.spanOf u₁) (d.spanOf u₂) →
      RelSome Order.AbstractTimestamp.lt (d.absStampOf u₁) (d.absStampOf u₂))
    (hmisses : ∀ o u, d.misses Order.AbstractTimestamp.lt o u →
      RelSome (fun s₁ s₂ ↦ s₁.startRep < s₂.startRep) (d.spanOf o) (d.spanOf u)) :
    TSStackKeyInvariants d Order.AbstractTimestamp.lt where
  R_irrefl := abstractTimestamp_lt_irrefl
  R_trans := fun _ _ _ ↦ abstractTimestamp_lt_trans
  R_popTotal := atomic_popTotal hstamp_inj
  disjoint_push := hdisj
  misses_are_late := hmisses

/-- Combined structural and key invariants for linearly ordered raw timestamps (including
`AtomicStamp`). -/
theorem atomic_invariants {d : TSStackTrace H clock Id τ}
    (hstruct : TSStackStructuralInvariants d)
    (hstamp_inj : ∀ u₁ u₂, u₁ ∉ d.elimSet → u₂ ∉ d.elimSet →
      isPushEvent H u₁ → isPushEvent H u₂ →
      ∀ t₁ t₂ : τ, d.stampOf u₁ = some t₁ → d.stampOf u₂ = some t₂ →
        t₁ = t₂ → u₁ = u₂)
    (hdisj : ∀ u₁ u₂, isPushEvent H u₁ → isPushEvent H u₂ →
      RelSome Span.precedes (d.spanOf u₁) (d.spanOf u₂) →
      RelSome Order.AbstractTimestamp.lt (d.absStampOf u₁) (d.absStampOf u₂))
    (hmisses : ∀ o u, d.misses Order.AbstractTimestamp.lt o u →
      RelSome (fun s₁ s₂ ↦ s₁.startRep < s₂.startRep) (d.spanOf o) (d.spanOf u)) :
    TSStackInvariants d Order.AbstractTimestamp.lt where
  structural := hstruct
  key := atomic_keyInvariants hstamp_inj hdisj hmisses

/-- Base-domain visibility axioms for linearly ordered raw timestamps when `H.terminatedSet` is
disjoint from `d.elimSet`. -/
theorem atomic_base_visAxioms_of_disjoint {d : TSStackTrace H clock Id τ}
    (hstruct : TSStackStructuralInvariants d)
    (hstamp_inj : ∀ u₁ u₂, u₁ ∉ d.elimSet → u₂ ∉ d.elimSet →
      isPushEvent H u₁ → isPushEvent H u₂ →
      ∀ t₁ t₂ : τ, d.stampOf u₁ = some t₁ → d.stampOf u₂ = some t₂ →
        t₁ = t₂ → u₁ = u₂)
    (hdisj : ∀ u₁ u₂, isPushEvent H u₁ → isPushEvent H u₂ →
      RelSome Span.precedes (d.spanOf u₁) (d.spanOf u₂) →
      RelSome Order.AbstractTimestamp.lt (d.absStampOf u₁) (d.absStampOf u₂))
    (hmisses : ∀ o u, d.misses Order.AbstractTimestamp.lt o u →
      RelSome (fun s₁ s₂ ↦ s₁.startRep < s₂.startRep) (d.spanOf o) (d.spanOf u))
    (hdisj_elim : Disjoint H.terminatedSet d.elimSet) :
    StackVisAxioms H d.baseVis (d.baseSep Order.AbstractTimestamp.lt) :=
  base_visAxioms_of_disjoint (atomic_invariants hstruct hstamp_inj hdisj hmisses) hdisj_elim

/-- Base-domain visibility axioms for linearly ordered raw timestamps when `d.elimSet = ∅`. -/
theorem atomic_base_visAxioms {d : TSStackTrace H clock Id τ}
    (hstruct : TSStackStructuralInvariants d)
    (hstamp_inj : ∀ u₁ u₂, u₁ ∉ d.elimSet → u₂ ∉ d.elimSet →
      isPushEvent H u₁ → isPushEvent H u₂ →
      ∀ t₁ t₂ : τ, d.stampOf u₁ = some t₁ → d.stampOf u₂ = some t₂ →
        t₁ = t₂ → u₁ = u₂)
    (hdisj : ∀ u₁ u₂, isPushEvent H u₁ → isPushEvent H u₂ →
      RelSome Span.precedes (d.spanOf u₁) (d.spanOf u₂) →
      RelSome Order.AbstractTimestamp.lt (d.absStampOf u₁) (d.absStampOf u₂))
    (hmisses : ∀ o u, d.misses Order.AbstractTimestamp.lt o u →
      RelSome (fun s₁ s₂ ↦ s₁.startRep < s₂.startRep) (d.spanOf o) (d.spanOf u))
    (helim : d.elimSet = ∅) :
    StackVisAxioms H d.baseVis (d.baseSep Order.AbstractTimestamp.lt) :=
  base_visAxioms_of_elimSet_empty (atomic_invariants hstruct hstamp_inj hdisj hmisses) helim

end AtomicReduction

/-! ### Lifting plain-timestamp properties to abstract timestamps -/

section PlainLifting

variable {Ev : Type u₁} {Rep : Type u₂} [LinearOrder Rep] {Val : Type u₃}
  {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)} {clock : RepClock Rep}
  {Id : Type u₄} {τ : Type u₅} [LT τ]

/-- Lift a plain-timestamp misses-start-late lemma to abstract timestamps via
`TSStackStructuralInvariants` and `eq_id_implies_eq_timestamp`. -/
theorem misses_abstract_of_plain {d : TSStackTrace H clock Id τ}
    (hstruct : TSStackStructuralInvariants d) {o u : Ev}
    (hplain : o ∉ d.elimSet → u ∉ d.elimSet → isPopEvent H o → isPushEvent H u →
      RelSome (· < ·) (d.stampOf o) (d.stampOf u) →
      (∀ o', o' ∉ d.elimSet → isPopEvent H o' → EqSome (d.nodeId u) (d.nodeId o') →
        RelSome (fun s₁ s₂ ↦ s₁.endRep < s₂.endRep) (d.spanOf o) (d.spanOf o')) →
      RelSome (fun s₁ s₂ ↦ s₁.startRep < s₂.startRep) (d.spanOf o) (d.spanOf u))
    (hmiss : d.misses Order.AbstractTimestamp.lt o u) :
    RelSome (fun s₁ s₂ ↦ s₁.startRep < s₂.startRep) (d.spanOf o) (d.spanOf u) := by
  rcases (d.misses_iff Order.AbstractTimestamp.lt o u).mp hmiss with
    ⟨ho_not, hu_not, ho, hu, hrel, hfor⟩
  rcases (RelSome_iff Order.AbstractTimestamp.lt _ _).mp hrel with ⟨ao, au, hao, hau, hlt⟩
  have hst_o : d.stampOf o = some ao.stamp := ((d.absStampOf_eq_some_iff o ao).mp hao).2
  have hst_u : d.stampOf u = some au.stamp := ((d.absStampOf_eq_some_iff u au).mp hau).2
  have hplain_rel : RelSome (· < ·) (d.stampOf o) (d.stampOf u) :=
    (RelSome_iff (· < ·) _ _).mpr
      ⟨ao.stamp, au.stamp, hst_o, hst_u, (Order.AbstractTimestamp.lt_iff ao au).mp hlt⟩
  refine hplain ho_not hu_not ho hu hplain_rel ?_
  intro o' ho'_not ho' hid
  have habs : EqSome (d.absStampOf u) (d.absStampOf o') :=
    (eq_id_implies_eq_timestamp hstruct hu ho' (Or.inr ho'_not) hid).2
  exact hfor o' ho'_not ho' habs

/-- Lift a plain-timestamp negative-transitivity lemma to abstract timestamps via
`TSStackStructuralInvariants` and `eq_id_implies_eq_timestamp`. -/
theorem negative_trans_of_plain {d : TSStackTrace H clock Id τ}
    (hstruct : TSStackStructuralInvariants d) {u₁ u₂ u₃ o₁ o₂ : Ev}
    {a₁ a₂ a₃ : Order.AbstractTimestamp Id τ}
    (hu₁_not : u₁ ∉ d.elimSet) (hu₂_not : u₂ ∉ d.elimSet) (hu₃_not : u₃ ∉ d.elimSet)
    (hu₁ : isPushEvent H u₁) (hu₂ : isPushEvent H u₂) (hu₃ : isPushEvent H u₃)
    (ho₁ : isPopEvent H o₁) (ho₂ : isPopEvent H o₂)
    (hsu₁ : d.absStampOf u₁ = some a₁) (hsu₂ : d.absStampOf u₂ = some a₂)
    (hsu₃ : d.absStampOf u₃ = some a₃)
    (hn12 : ¬ a₁.lt a₂) (hn23 : ¬ a₂.lt a₃)
    (huo₁ : EqSome (d.absStampOf u₁) (d.absStampOf o₁))
    (huo₂ : EqSome (d.absStampOf u₂) (d.absStampOf o₂))
    (hend₁₂ : RelSome (fun s₁ s₂ ↦ s₁.endRep < s₂.endRep) (d.spanOf o₁) (d.spanOf o₂))
    (hfor₃ : ∀ o₃, o₃ ∉ d.elimSet → isPopEvent H o₃ → EqSome (d.absStampOf u₃) (d.absStampOf o₃) →
      RelSome (fun s₁ s₂ ↦ s₁.endRep < s₂.endRep) (d.spanOf o₂) (d.spanOf o₃))
    (hplain : u₁ ∉ d.elimSet → u₂ ∉ d.elimSet → u₃ ∉ d.elimSet →
      isPushEvent H u₁ → isPushEvent H u₂ → isPushEvent H u₃ →
      isPopEvent H o₁ → isPopEvent H o₂ →
      d.stampOf u₁ = some a₁.stamp → d.stampOf u₂ = some a₂.stamp →
      d.stampOf u₃ = some a₃.stamp →
      ¬ a₁.stamp < a₂.stamp → ¬ a₂.stamp < a₃.stamp →
      EqSome (d.nodeId u₁) (d.nodeId o₁) → EqSome (d.nodeId u₂) (d.nodeId o₂) →
      RelSome (fun s₁ s₂ ↦ s₁.endRep < s₂.endRep) (d.spanOf o₁) (d.spanOf o₂) →
      (∀ o₃, o₃ ∉ d.elimSet → isPopEvent H o₃ → EqSome (d.nodeId u₃) (d.nodeId o₃) →
        RelSome (fun s₁ s₂ ↦ s₁.endRep < s₂.endRep) (d.spanOf o₂) (d.spanOf o₃)) →
      ¬ a₁.stamp < a₃.stamp) :
    ¬ a₁.lt a₃ := by
  have hst₁ : d.stampOf u₁ = some a₁.stamp := ((d.absStampOf_eq_some_iff u₁ a₁).mp hsu₁).2
  have hst₂ : d.stampOf u₂ = some a₂.stamp := ((d.absStampOf_eq_some_iff u₂ a₂).mp hsu₂).2
  have hst₃ : d.stampOf u₃ = some a₃.stamp := ((d.absStampOf_eq_some_iff u₃ a₃).mp hsu₃).2
  have hid₁ : EqSome (d.nodeId u₁) (d.nodeId o₁) := by
    rcases (EqSome_iff _ _).mp huo₁ with ⟨a, h1, h2⟩
    exact eqSome_of_some_eq ((d.absStampOf_eq_some_iff u₁ a).mp h1).1
      ((d.absStampOf_eq_some_iff o₁ a).mp h2).1
  have hid₂ : EqSome (d.nodeId u₂) (d.nodeId o₂) := by
    rcases (EqSome_iff _ _).mp huo₂ with ⟨a, h1, h2⟩
    exact eqSome_of_some_eq ((d.absStampOf_eq_some_iff u₂ a).mp h1).1
      ((d.absStampOf_eq_some_iff o₂ a).mp h2).1
  rw [Order.AbstractTimestamp.lt_iff] at hn12 hn23 ⊢
  refine hplain hu₁_not hu₂_not hu₃_not hu₁ hu₂ hu₃ ho₁ ho₂ hst₁ hst₂ hst₃ hn12 hn23
    hid₁ hid₂ hend₁₂ ?_
  intro o₃ ho₃_not ho₃ hid₃
  have habs₃ : EqSome (d.absStampOf u₃) (d.absStampOf o₃) :=
    (eq_id_implies_eq_timestamp hstruct hu₃ ho₃ (Or.inr ho₃_not) hid₃).2
  exact hfor₃ o₃ ho₃_not ho₃ habs₃

end PlainLifting

/-! ### Interval timestamp trace properties and order-extension reduction -/

section IntervalReduction

variable {Ev : Type u₁} {Rep : Type u₂} [LinearOrder Rep] {Val : Type u₃}
  {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)} {clock : RepClock Rep}
  {Id : Type u₄} {τ : Type u₅}

/-- Bundled plain-timestamp trace properties (disjoint-push monotonicity, late misses under
`Order.AbstractTimestamp.lt`, and negative transitivity across pop end orderings) sufficient to
lift `d.intervalOrderExt` to a full set of `TSStackKeyInvariants`. -/
structure TSIntervalStampProps [LT τ] (d : TSStackTrace H clock Id τ) : Prop where
  /-- Disjoint push spans induce strictly ordered abstract timestamps. -/
  disjoint_gen_ts :
    ∀ u₁ u₂, isPushEvent H u₁ → isPushEvent H u₂ →
      RelSome Span.precedes (d.spanOf u₁) (d.spanOf u₂) →
      RelSome Order.AbstractTimestamp.lt (d.absStampOf u₁) (d.absStampOf u₂)
  /-- Any push missed under `Order.AbstractTimestamp.lt` starts its span strictly after the pop's
  span starts. -/
  plain_misses_are_late :
    ∀ o u, d.misses Order.AbstractTimestamp.lt o u →
      RelSome (fun s₁ s₂ ↦ s₁.startRep < s₂.startRep) (d.spanOf o) (d.spanOf u)
  /-- Negative transitivity across three non-eliminated pushes ordered by the end representatives
  of their matching pops. -/
  negative_trans :
    ∀ u₁ u₂ u₃ o₁ o₂ : Ev, ∀ a₁ a₂ a₃ : Order.AbstractTimestamp Id τ,
      u₁ ∉ d.elimSet → u₂ ∉ d.elimSet → u₃ ∉ d.elimSet →
      isPushEvent H u₁ → isPushEvent H u₂ → isPushEvent H u₃ →
      isPopEvent H o₁ → isPopEvent H o₂ →
      d.absStampOf u₁ = some a₁ → d.absStampOf u₂ = some a₂ → d.absStampOf u₃ = some a₃ →
      ¬ a₁.lt a₂ → ¬ a₂.lt a₃ →
      EqSome (d.absStampOf u₁) (d.absStampOf o₁) →
      EqSome (d.absStampOf u₂) (d.absStampOf o₂) →
      RelSome (fun s₁ s₂ ↦ s₁.endRep < s₂.endRep) (d.spanOf o₁) (d.spanOf o₂) →
      (∀ o₃, o₃ ∉ d.elimSet → isPopEvent H o₃ → EqSome (d.absStampOf u₃) (d.absStampOf o₃) →
        RelSome (fun s₁ s₂ ↦ s₁.endRep < s₂.endRep) (d.spanOf o₂) (d.spanOf o₃)) →
      ¬ a₁.lt a₃

/-- Characterization of `TSIntervalStampProps` as the conjunction of its three trace properties. -/
theorem TSIntervalStampProps_iff [LT τ] (d : TSStackTrace H clock Id τ) :
    TSIntervalStampProps d ↔
      (∀ u₁ u₂, isPushEvent H u₁ → isPushEvent H u₂ →
        RelSome Span.precedes (d.spanOf u₁) (d.spanOf u₂) →
        RelSome Order.AbstractTimestamp.lt (d.absStampOf u₁) (d.absStampOf u₂)) ∧
      (∀ o u, d.misses Order.AbstractTimestamp.lt o u →
        RelSome (fun s₁ s₂ ↦ s₁.startRep < s₂.startRep) (d.spanOf o) (d.spanOf u)) ∧
      (∀ u₁ u₂ u₃ o₁ o₂ : Ev, ∀ a₁ a₂ a₃ : Order.AbstractTimestamp Id τ,
        u₁ ∉ d.elimSet → u₂ ∉ d.elimSet → u₃ ∉ d.elimSet →
        isPushEvent H u₁ → isPushEvent H u₂ → isPushEvent H u₃ →
        isPopEvent H o₁ → isPopEvent H o₂ →
        d.absStampOf u₁ = some a₁ → d.absStampOf u₂ = some a₂ → d.absStampOf u₃ = some a₃ →
        ¬ a₁.lt a₂ → ¬ a₂.lt a₃ →
        EqSome (d.absStampOf u₁) (d.absStampOf o₁) →
        EqSome (d.absStampOf u₂) (d.absStampOf o₂) →
        RelSome (fun s₁ s₂ ↦ s₁.endRep < s₂.endRep) (d.spanOf o₁) (d.spanOf o₂) →
        (∀ o₃, o₃ ∉ d.elimSet → isPopEvent H o₃ → EqSome (d.absStampOf u₃) (d.absStampOf o₃) →
          RelSome (fun s₁ s₂ ↦ s₁.endRep < s₂.endRep) (d.spanOf o₂) (d.spanOf o₃)) →
        ¬ a₁.lt a₃) :=
  ⟨fun h ↦ ⟨h.disjoint_gen_ts, h.plain_misses_are_late, h.negative_trans⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Propositional unfolding of `TSIntervalStampProps`. -/
theorem TSIntervalStampProps_def [LT τ] (d : TSStackTrace H clock Id τ) :
    TSIntervalStampProps d =
      ((∀ u₁ u₂, isPushEvent H u₁ → isPushEvent H u₂ →
        RelSome Span.precedes (d.spanOf u₁) (d.spanOf u₂) →
        RelSome Order.AbstractTimestamp.lt (d.absStampOf u₁) (d.absStampOf u₂)) ∧
      (∀ o u, d.misses Order.AbstractTimestamp.lt o u →
        RelSome (fun s₁ s₂ ↦ s₁.startRep < s₂.startRep) (d.spanOf o) (d.spanOf u)) ∧
      (∀ u₁ u₂ u₃ o₁ o₂ : Ev, ∀ a₁ a₂ a₃ : Order.AbstractTimestamp Id τ,
        u₁ ∉ d.elimSet → u₂ ∉ d.elimSet → u₃ ∉ d.elimSet →
        isPushEvent H u₁ → isPushEvent H u₂ → isPushEvent H u₃ →
        isPopEvent H o₁ → isPopEvent H o₂ →
        d.absStampOf u₁ = some a₁ → d.absStampOf u₂ = some a₂ → d.absStampOf u₃ = some a₃ →
        ¬ a₁.lt a₂ → ¬ a₂.lt a₃ →
        EqSome (d.absStampOf u₁) (d.absStampOf o₁) →
        EqSome (d.absStampOf u₂) (d.absStampOf o₂) →
        RelSome (fun s₁ s₂ ↦ s₁.endRep < s₂.endRep) (d.spanOf o₁) (d.spanOf o₂) →
        (∀ o₃, o₃ ∉ d.elimSet → isPopEvent H o₃ → EqSome (d.absStampOf u₃) (d.absStampOf o₃) →
          RelSome (fun s₁ s₂ ↦ s₁.endRep < s₂.endRep) (d.spanOf o₂) (d.spanOf o₃)) →
        ¬ a₁.lt a₃)) :=
  propext (TSIntervalStampProps_iff d)

/-- Under `TSStackStructuralInvariants`, `d.intervalOrderExt` is irreflexive. -/
theorem intervalOrderExt_irrefl [Preorder τ] {d : TSStackTrace H clock Id τ}
    (hstruct : TSStackStructuralInvariants d) (t : Order.AbstractTimestamp Id τ) :
    ¬ d.intervalOrderExt t t := by
  intro h
  rcases (d.intervalOrderExt_iff t t).mp h with hlt |
    ⟨u₁, u₂, a₁, a₂, _, _, hu₁, hu₂, hsu₁, hsu₂, htb, hnlt, hta₂, ha₁t⟩
  · exact abstractTimestamp_lt_irrefl t hlt
  · have ha₁a₂ : a₁ = a₂ := abs_eq_of_leRel_of_not_lt (abs_leRel_trans ha₁t hta₂) hnlt
    subst ha₁a₂
    have hu : u₁ = u₂ := push_eq_of_absStampOf_eq hstruct hu₁ hu₂ hsu₁ hsu₂
    subst hu
    rcases (d.takenBefore_iff u₁ u₁).mp htb with ⟨_, _, _, _, o₁, ho₁_not, ho₁, huo₁, hfor⟩
    exact endRep_lt_irrefl (hfor o₁ ho₁_not ho₁ huo₁)

/-- Under `TSStackStructuralInvariants` and negative transitivity, `d.intervalOrderExt` is
transitive. -/
theorem intervalOrderExt_trans [Preorder τ] {d : TSStackTrace H clock Id τ}
    (hstruct : TSStackStructuralInvariants d)
    (hneg : ∀ u₁ u₂ u₃ o₁ o₂ : Ev, ∀ a₁ a₂ a₃ : Order.AbstractTimestamp Id τ,
      u₁ ∉ d.elimSet → u₂ ∉ d.elimSet → u₃ ∉ d.elimSet →
      isPushEvent H u₁ → isPushEvent H u₂ → isPushEvent H u₃ →
      isPopEvent H o₁ → isPopEvent H o₂ →
      d.absStampOf u₁ = some a₁ → d.absStampOf u₂ = some a₂ → d.absStampOf u₃ = some a₃ →
      ¬ a₁.lt a₂ → ¬ a₂.lt a₃ →
      EqSome (d.absStampOf u₁) (d.absStampOf o₁) →
      EqSome (d.absStampOf u₂) (d.absStampOf o₂) →
      RelSome (fun s₁ s₂ ↦ s₁.endRep < s₂.endRep) (d.spanOf o₁) (d.spanOf o₂) →
      (∀ o₃, o₃ ∉ d.elimSet → isPopEvent H o₃ → EqSome (d.absStampOf u₃) (d.absStampOf o₃) →
        RelSome (fun s₁ s₂ ↦ s₁.endRep < s₂.endRep) (d.spanOf o₂) (d.spanOf o₃)) →
      ¬ a₁.lt a₃)
    ⦃t₁ t₂ t₃ : Order.AbstractTimestamp Id τ⦄
    (h12 : d.intervalOrderExt t₁ t₂) (h23 : d.intervalOrderExt t₂ t₃) :
    d.intervalOrderExt t₁ t₃ := by
  rcases (d.intervalOrderExt_iff t₁ t₂).mp h12 with hlt12 |
    ⟨uh1, ul1, ah1, al1, huh1_not, hul1_not, huh1, hul1, hsuh1, hsul1, htb1, hn1, ht1_al1, hah1_t2⟩
  · rcases (d.intervalOrderExt_iff t₂ t₃).mp h23 with hlt23 |
      ⟨uh2, ul2, ah2, al2, huh2_not, hul2_not, huh2, hul2, hsuh2, hsul2, htb2, hn2, ht2_al2,
        hah2_t3⟩
    · exact d.intervalOrderExt_of_lt (abstractTimestamp_lt_trans hlt12 hlt23)
    · refine (d.intervalOrderExt_iff t₁ t₃).mpr (Or.inr ⟨uh2, ul2, ah2, al2,
        huh2_not, hul2_not, huh2, hul2, hsuh2, hsul2, htb2, hn2, ?_, hah2_t3⟩)
      exact (Order.AbstractTimestamp.leRel_iff t₁ al2).mpr
        (Or.inr ((Order.AbstractTimestamp.lt_iff t₁ al2).mp (abs_lt_of_lt_of_leRel hlt12 ht2_al2)))
  · rcases (d.intervalOrderExt_iff t₂ t₃).mp h23 with hlt23 |
      ⟨uh2, ul2, ah2, al2, huh2_not, hul2_not, huh2, hul2, hsuh2, hsul2, htb2, hn2, ht2_al2,
        hah2_t3⟩
    · refine (d.intervalOrderExt_iff t₁ t₃).mpr (Or.inr ⟨uh1, ul1, ah1, al1,
        huh1_not, hul1_not, huh1, hul1, hsuh1, hsul1, htb1, hn1, ht1_al1, ?_⟩)
      exact (Order.AbstractTimestamp.leRel_iff ah1 t₃).mpr
        (Or.inr ((Order.AbstractTimestamp.lt_iff ah1 t₃).mp (abs_lt_of_leRel_of_lt hah1_t2 hlt23)))
    · by_cases h_h1_h2 : ah1.lt ah2
      · refine (d.intervalOrderExt_iff t₁ t₃).mpr (Or.inr ⟨uh1, ul1, ah1, al1,
          huh1_not, hul1_not, huh1, hul1, hsuh1, hsul1, htb1, hn1, ht1_al1, ?_⟩)
        exact (Order.AbstractTimestamp.leRel_iff ah1 t₃).mpr
          (Or.inr ((Order.AbstractTimestamp.lt_iff ah1 t₃).mp
            (abs_lt_of_lt_of_leRel h_h1_h2 hah2_t3)))
      · have h_h1_l2_le : ah1.leRel al2 := abs_leRel_trans hah1_t2 ht2_al2
        have h_not_h2_h1 : ¬ ah2.lt ah1 := fun h ↦ hn2 (abs_lt_of_lt_of_leRel h h_h1_l2_le)
        rcases (d.takenBefore_iff uh1 ul1).mp htb1 with
          ⟨_, _, _, _, oh1, hoh1_not, hoh1, huo1, hfor1⟩
        rcases (d.takenBefore_iff uh2 ul2).mp htb2 with
          ⟨_, _, _, _, oh2, hoh2_not, hoh2, huo2, hfor2⟩
        have hoh1_st : d.absStampOf oh1 = some ah1 := huo1.eq.symm.trans hsuh1
        have hoh2_st : d.absStampOf oh2 = some ah2 := huo2.eq.symm.trans hsuh2
        have hend21 : RelSome (fun s₁ s₂ ↦ s₁.endRep < s₂.endRep)
            (d.spanOf oh2) (d.spanOf oh1) := by
          rcases (Order.AbstractTimestamp.leRel_iff ah1 al2).mp h_h1_l2_le with heq | hlt
          · have hu_l2_o1 : EqSome (d.absStampOf ul2) (d.absStampOf oh1) :=
              eqSome_of_some_eq hsul2 (heq ▸ hoh1_st)
            exact hfor2 oh1 hoh1_not hoh1 hu_l2_o1
          · have hlt' : ah1.lt al2 := (Order.AbstractTimestamp.lt_iff ah1 al2).mpr hlt
            rcases span_exists_of_absStampOf_eq_some hstruct hoh1_st with ⟨so1, hso1⟩
            rcases span_exists_of_absStampOf_eq_some hstruct hoh2_st with ⟨so2, hso2⟩
            rcases lt_trichotomy so2.endRep so1.endRep with h21 | heq_end | h12_end
            · exact (RelSome_iff _ _ _).mpr ⟨so2, so1, hso2, hso1, h21⟩
            · have ho_eq : oh2 = oh1 := event_eq_of_endRep_eq hstruct hso2 hso1 heq_end
              subst ho_eq
              have ha_eq : ah2 = ah1 := Option.some.inj (hoh2_st.symm.trans hoh1_st)
              subst ha_eq
              exact (hn2 hlt').elim
            · have hend12 : RelSome (fun s₁ s₂ ↦ s₁.endRep < s₂.endRep)
                  (d.spanOf oh1) (d.spanOf oh2) :=
                (RelSome_iff _ _ _).mpr ⟨so1, so2, hso1, hso2, h12_end⟩
              exact (hneg uh1 uh2 ul2 oh1 oh2 ah1 ah2 al2 huh1_not huh2_not hul2_not
                huh1 huh2 hul2 hoh1 hoh2 hsuh1 hsuh2 hsul2 h_h1_h2 hn2 huo1 huo2 hend12 hfor2
                hlt').elim
        have hfor21 : ∀ o_l1, o_l1 ∉ d.elimSet → isPopEvent H o_l1 →
            EqSome (d.absStampOf ul1) (d.absStampOf o_l1) →
            RelSome (fun s₁ s₂ ↦ s₁.endRep < s₂.endRep) (d.spanOf oh2) (d.spanOf o_l1) :=
          fun o_l1 ho_not ho huo ↦ endRep_lt_trans hend21 (hfor1 o_l1 ho_not ho huo)
        have htb21 : d.takenBefore uh2 ul1 :=
          (d.takenBefore_iff uh2 ul1).mpr
            ⟨huh2_not, hul1_not, huh2, hul1, oh2, hoh2_not, hoh2, huo2, hfor21⟩
        have hnot21 : ¬ ah2.lt al1 :=
          hneg uh2 uh1 ul1 oh2 oh1 ah2 ah1 al1 huh2_not huh1_not hul1_not
            huh2 huh1 hul1 hoh2 hoh1 hsuh2 hsuh1 hsul1 h_not_h2_h1 hn1 huo2 huo1 hend21 hfor1
        exact (d.intervalOrderExt_iff t₁ t₃).mpr
          (Or.inr ⟨uh2, ul1, ah2, al1, huh2_not, hul1_not, huh2, hul1,
            hsuh2, hsul1, htb21, hnot21, ht1_al1, hah2_t3⟩)

/-- Transitivity of `d.intervalOrderExt` from `TSStackStructuralInvariants` and
`TSIntervalStampProps`. -/
theorem intervalOrderExt_trans_of_props [Preorder τ] {d : TSStackTrace H clock Id τ}
    (hstruct : TSStackStructuralInvariants d) (hprops : TSIntervalStampProps d)
    ⦃t₁ t₂ t₃ : Order.AbstractTimestamp Id τ⦄
    (h12 : d.intervalOrderExt t₁ t₂) (h23 : d.intervalOrderExt t₂ t₃) :
    d.intervalOrderExt t₁ t₃ :=
  intervalOrderExt_trans hstruct hprops.negative_trans h12 h23

private theorem interval_popTotal_aux [LT τ] {d : TSStackTrace H clock Id τ}
    (hstruct : TSStackStructuralInvariants d) {u₁ u₂ o : Ev}
    (hu₁_not : u₁ ∉ d.elimSet) (hu₂_not : u₂ ∉ d.elimSet) (ho_not : o ∉ d.elimSet)
    (hu₁ : isPushEvent H u₁) (hu₂ : isPushEvent H u₂) (ho : isPopEvent H o)
    (huo₁ : EqSome (d.absStampOf u₁) (d.absStampOf o))
    {a₁ a₂ : Order.AbstractTimestamp Id τ}
    (ha₁ : d.absStampOf u₁ = some a₁) (ha₂ : d.absStampOf u₂ = some a₂) :
    d.intervalOrderExt a₁ a₂ ∨ d.intervalOrderExt a₂ a₁ ∨ a₁ = a₂ := by
  by_cases h12 : a₁.lt a₂
  · exact Or.inl (d.intervalOrderExt_of_lt h12)
  · by_cases h21 : a₂.lt a₁
    · exact Or.inr (Or.inl (d.intervalOrderExt_of_lt h21))
    · have ho_st : d.absStampOf o = some a₁ := huo₁.eq.symm.trans ha₁
      by_cases hex : ∃ o₂, o₂ ∉ d.elimSet ∧ isPopEvent H o₂ ∧
          EqSome (d.absStampOf u₂) (d.absStampOf o₂)
      · rcases hex with ⟨o₂, ho₂_not, ho₂, huo₂⟩
        have ho₂_st : d.absStampOf o₂ = some a₂ := huo₂.eq.symm.trans ha₂
        rcases span_exists_of_absStampOf_eq_some hstruct ho_st with ⟨so, hso⟩
        rcases span_exists_of_absStampOf_eq_some hstruct ho₂_st with ⟨so₂, hso₂⟩
        rcases lt_trichotomy so.endRep so₂.endRep with hlt | heq | hgt
        · have htb : d.takenBefore u₁ u₂ := by
            refine (d.takenBefore_iff u₁ u₂).mpr
              ⟨hu₁_not, hu₂_not, hu₁, hu₂, o, ho_not, ho, huo₁, ?_⟩
            intro o₂' _ ho₂' huo₂'
            have ho_eq : o₂' = o₂ :=
              pop_eq_of_absStampOf_eqSome hstruct ho₂' ho₂ (huo₂'.symm.trans huo₂)
            subst ho_eq
            exact (RelSome_iff _ _ _).mpr ⟨so, so₂, hso, hso₂, hlt⟩
          exact Or.inr (Or.inl ((d.intervalOrderExt_iff a₂ a₁).mpr
            (Or.inr ⟨u₁, u₂, a₁, a₂, hu₁_not, hu₂_not, hu₁, hu₂, ha₁, ha₂, htb, h12,
              abs_leRel_refl a₂, abs_leRel_refl a₁⟩)))
        · have ho_eq : o = o₂ := event_eq_of_endRep_eq hstruct hso hso₂ heq
          subst ho_eq
          exact Or.inr (Or.inr (Option.some.inj (ho_st.symm.trans ho₂_st)))
        · have htb : d.takenBefore u₂ u₁ := by
            refine (d.takenBefore_iff u₂ u₁).mpr
              ⟨hu₂_not, hu₁_not, hu₂, hu₁, o₂, ho₂_not, ho₂, huo₂, ?_⟩
            intro o₁' _ ho₁' huo₁'
            have ho_eq : o₁' = o :=
              pop_eq_of_absStampOf_eqSome hstruct ho₁' ho (huo₁'.symm.trans huo₁)
            subst ho_eq
            exact (RelSome_iff _ _ _).mpr ⟨so₂, so, hso₂, hso, hgt⟩
          exact Or.inl ((d.intervalOrderExt_iff a₁ a₂).mpr
            (Or.inr ⟨u₂, u₁, a₂, a₁, hu₂_not, hu₁_not, hu₂, hu₁, ha₂, ha₁, htb, h21,
              abs_leRel_refl a₁, abs_leRel_refl a₂⟩))
      · push Not at hex
        have htb : d.takenBefore u₁ u₂ :=
          (d.takenBefore_iff u₁ u₂).mpr
            ⟨hu₁_not, hu₂_not, hu₁, hu₂, o, ho_not, ho, huo₁,
              fun o₂ ho₂_not ho₂ huo₂ ↦ (hex o₂ ho₂_not ho₂ huo₂).elim⟩
        exact Or.inr (Or.inl ((d.intervalOrderExt_iff a₂ a₁).mpr
          (Or.inr ⟨u₁, u₂, a₁, a₂, hu₁_not, hu₂_not, hu₁, hu₂, ha₁, ha₂, htb, h12,
            abs_leRel_refl a₂, abs_leRel_refl a₁⟩)))

/-- Under `TSStackStructuralInvariants` alone, `d.intervalOrderExt` is pop-total. -/
theorem interval_popTotal [LT τ] {d : TSStackTrace H clock Id τ}
    (hstruct : TSStackStructuralInvariants d) :
    d.PopTotal d.intervalOrderExt := by
  rw [TSStackTrace.PopTotal_iff]
  intro u₁ u₂ o hu₁_not hu₂_not ho_not hu₁ hu₂ ho hor a₁ a₂ ha₁ ha₂
  rcases hor with huo₁ | huo₂
  · exact interval_popTotal_aux hstruct hu₁_not hu₂_not ho_not hu₁ hu₂ ho huo₁ ha₁ ha₂
  · rcases interval_popTotal_aux hstruct hu₂_not hu₁_not ho_not hu₂ hu₁ ho huo₂ ha₂ ha₁ with
      h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)

/-- Disjoint push spans induce `d.intervalOrderExt`-ordered abstract timestamps whenever they induce
`Order.AbstractTimestamp.lt`-ordered abstract timestamps. -/
theorem interval_disjoint_push [LT τ] {d : TSStackTrace H clock Id τ}
    (hdisj : ∀ u₁ u₂, isPushEvent H u₁ → isPushEvent H u₂ →
      RelSome Span.precedes (d.spanOf u₁) (d.spanOf u₂) →
      RelSome Order.AbstractTimestamp.lt (d.absStampOf u₁) (d.absStampOf u₂))
    (u₁ u₂ : Ev) (hu₁ : isPushEvent H u₁) (hu₂ : isPushEvent H u₂)
    (hprec : RelSome Span.precedes (d.spanOf u₁) (d.spanOf u₂)) :
    RelSome d.intervalOrderExt (d.absStampOf u₁) (d.absStampOf u₂) :=
  (hdisj u₁ u₂ hu₁ hu₂ hprec).mono fun _ _ h ↦ d.intervalOrderExt_of_lt h

/-- Any push missed under `d.intervalOrderExt` starts its span strictly after the missing pop's
span starts, given `TSStackStructuralInvariants`, plain-order late misses, and negative
transitivity. -/
theorem interval_misses_are_late [Preorder τ] {d : TSStackTrace H clock Id τ}
    (hstruct : TSStackStructuralInvariants d)
    (hplain_misses : ∀ o u, d.misses Order.AbstractTimestamp.lt o u →
      RelSome (fun s₁ s₂ ↦ s₁.startRep < s₂.startRep) (d.spanOf o) (d.spanOf u))
    (hneg : ∀ u₁ u₂ u₃ o₁ o₂ : Ev, ∀ a₁ a₂ a₃ : Order.AbstractTimestamp Id τ,
      u₁ ∉ d.elimSet → u₂ ∉ d.elimSet → u₃ ∉ d.elimSet →
      isPushEvent H u₁ → isPushEvent H u₂ → isPushEvent H u₃ →
      isPopEvent H o₁ → isPopEvent H o₂ →
      d.absStampOf u₁ = some a₁ → d.absStampOf u₂ = some a₂ → d.absStampOf u₃ = some a₃ →
      ¬ a₁.lt a₂ → ¬ a₂.lt a₃ →
      EqSome (d.absStampOf u₁) (d.absStampOf o₁) →
      EqSome (d.absStampOf u₂) (d.absStampOf o₂) →
      RelSome (fun s₁ s₂ ↦ s₁.endRep < s₂.endRep) (d.spanOf o₁) (d.spanOf o₂) →
      (∀ o₃, o₃ ∉ d.elimSet → isPopEvent H o₃ → EqSome (d.absStampOf u₃) (d.absStampOf o₃) →
        RelSome (fun s₁ s₂ ↦ s₁.endRep < s₂.endRep) (d.spanOf o₂) (d.spanOf o₃)) →
      ¬ a₁.lt a₃)
    (o u : Ev) (hmiss : d.misses d.intervalOrderExt o u) :
    RelSome (fun s₁ s₂ ↦ s₁.startRep < s₂.startRep) (d.spanOf o) (d.spanOf u) := by
  -- Step 1: Reduce direct `Order.AbstractTimestamp.lt` cases to `hplain_misses`.
  rcases (d.misses_iff d.intervalOrderExt o u).mp hmiss with
    ⟨ho_not, hu_not, ho, hu, hrel, hfor⟩
  rcases (RelSome_iff d.intervalOrderExt _ _).mp hrel with ⟨ao, au, hao, hau, hext⟩
  have hfrom_lt : ao.lt au →
      RelSome (fun s₁ s₂ ↦ s₁.startRep < s₂.startRep) (d.spanOf o) (d.spanOf u) := fun hlt ↦
    hplain_misses o u ((d.misses_iff Order.AbstractTimestamp.lt o u).mpr
      ⟨ho_not, hu_not, ho, hu, (RelSome_iff _ _ _).mpr ⟨ao, au, hao, hau, hlt⟩, hfor⟩)
  rcases (d.intervalOrderExt_iff ao au).mp hext with hlt |
    ⟨u₁, u₂, a₁, a₂, hu₁_not, hu₂_not, hu₁, hu₂, hsu₁, hsu₂, htb, hn12, hao_a2, ha1_au⟩
  · exact hfrom_lt hlt
  · by_cases h_ou : ao.lt au
    · exact hfrom_lt h_ou
    · by_cases h_o1 : ao.lt a₁
      · exact hfrom_lt (abs_lt_of_lt_of_leRel h_o1 ha1_au)
      · -- Step 2: Rule out the remaining `takenBefore` case by trichotomy on `endRep`.
        exfalso
        have h_1o : ¬ a₁.lt ao := fun h ↦ hn12 (abs_lt_of_lt_of_leRel h hao_a2)
        have hao_some : (d.absStampOf o).isSome := by rw [hao]; rfl
        rcases eq_id_implies_eq_timestamp_pop hstruct ho ho_not hao_some with
          ⟨u_o, hu_o_not, hu_o, huo_eq, _⟩
        have hsu_o : d.absStampOf u_o = some ao := huo_eq.eq.trans hao
        rcases (d.takenBefore_iff u₁ u₂).mp htb with
          ⟨_, _, _, _, o₁, ho₁_not, ho₁, huo₁, hfor12⟩
        have ho₁_st : d.absStampOf o₁ = some a₁ := huo₁.eq.symm.trans hsu₁
        rcases span_exists_of_absStampOf_eq_some hstruct hao with ⟨so, hso⟩
        rcases span_exists_of_absStampOf_eq_some hstruct ho₁_st with ⟨so₁, hso₁⟩
        rcases lt_trichotomy so.endRep so₁.endRep with hlt | heq | hgt
        · have hend_oo1 : RelSome (fun s₁ s₂ ↦ s₁.endRep < s₂.endRep)
              (d.spanOf o) (d.spanOf o₁) :=
            (RelSome_iff _ _ _).mpr ⟨so, so₁, hso, hso₁, hlt⟩
          have hnot_o2 : ¬ ao.lt a₂ :=
            hneg u_o u₁ u₂ o o₁ ao a₁ a₂ hu_o_not hu₁_not hu₂_not hu_o hu₁ hu₂ ho ho₁
              hsu_o hsu₁ hsu₂ h_o1 hn12 huo_eq huo₁ hend_oo1 hfor12
          have hao_eq_a2 : ao = a₂ := abs_eq_of_leRel_of_not_lt hao_a2 hnot_o2
          have hu₂o : EqSome (d.absStampOf u₂) (d.absStampOf o) :=
            eqSome_of_some_eq hsu₂ (hao_eq_a2 ▸ hao)
          exact endRep_lt_asymm hend_oo1 (hfor12 o ho_not ho hu₂o)
        · have ho_eq : o = o₁ := event_eq_of_endRep_eq hstruct hso hso₁ heq
          subst ho_eq
          have ha₁_eq : a₁ = ao := Option.some.inj (ho₁_st.symm.trans hao)
          subst a₁
          have hao_eq_a2 : ao = a₂ := abs_eq_of_leRel_of_not_lt hao_a2 hn12
          have hu₂o : EqSome (d.absStampOf u₂) (d.absStampOf o) :=
            eqSome_of_some_eq hsu₂ (hao_eq_a2 ▸ hao)
          exact endRep_lt_irrefl (hfor12 o ho_not ho hu₂o)
        · have hend_o1o : RelSome (fun s₁ s₂ ↦ s₁.endRep < s₂.endRep)
              (d.spanOf o₁) (d.spanOf o) :=
            (RelSome_iff _ _ _).mpr ⟨so₁, so, hso₁, hso, hgt⟩
          have hnot_1u : ¬ a₁.lt au :=
            hneg u₁ u_o u o₁ o a₁ ao au hu₁_not hu_o_not hu_not hu₁ hu_o hu ho₁ ho
              hsu₁ hsu_o hau h_1o h_ou huo₁ huo_eq hend_o1o hfor
          have ha1_eq_au : a₁ = au := abs_eq_of_leRel_of_not_lt ha1_au hnot_1u
          have huo₁' : EqSome (d.absStampOf u) (d.absStampOf o₁) :=
            eqSome_of_some_eq hau (ha1_eq_au ▸ ho₁_st)
          exact endRep_lt_asymm hend_o1o (hfor o₁ ho₁_not ho₁ huo₁')

/-- Key invariants for `d.intervalOrderExt` under `TSStackStructuralInvariants` and
`TSIntervalStampProps`. -/
theorem interval_keyInvariants [Preorder τ] {d : TSStackTrace H clock Id τ}
    (hstruct : TSStackStructuralInvariants d) (hprops : TSIntervalStampProps d) :
    TSStackKeyInvariants d d.intervalOrderExt where
  R_irrefl := intervalOrderExt_irrefl hstruct
  R_trans := intervalOrderExt_trans hstruct hprops.negative_trans
  R_popTotal := interval_popTotal hstruct
  disjoint_push := interval_disjoint_push hprops.disjoint_gen_ts
  misses_are_late :=
    interval_misses_are_late hstruct hprops.plain_misses_are_late hprops.negative_trans

/-- Combined structural and key invariants for `d.intervalOrderExt`. -/
theorem interval_invariants [Preorder τ] {d : TSStackTrace H clock Id τ}
    (hstruct : TSStackStructuralInvariants d) (hprops : TSIntervalStampProps d) :
    TSStackInvariants d d.intervalOrderExt where
  structural := hstruct
  key := interval_keyInvariants hstruct hprops

/-- Base-domain visibility axioms for `d.intervalOrderExt` when `H.terminatedSet` is disjoint from
`d.elimSet`. -/
theorem interval_base_visAxioms_of_disjoint [Preorder τ] {d : TSStackTrace H clock Id τ}
    (hstruct : TSStackStructuralInvariants d) (hprops : TSIntervalStampProps d)
    (hdisj_elim : Disjoint H.terminatedSet d.elimSet) :
    StackVisAxioms H d.baseVis (d.baseSep d.intervalOrderExt) :=
  base_visAxioms_of_disjoint (interval_invariants hstruct hprops) hdisj_elim

/-- Base-domain visibility axioms for `d.intervalOrderExt` when `d.elimSet = ∅`. -/
theorem interval_base_visAxioms [Preorder τ] {d : TSStackTrace H clock Id τ}
    (hstruct : TSStackStructuralInvariants d) (hprops : TSIntervalStampProps d)
    (helim : d.elimSet = ∅) :
    StackVisAxioms H d.baseVis (d.baseSep d.intervalOrderExt) :=
  base_visAxioms_of_elimSet_empty (interval_invariants hstruct hprops) helim

end IntervalReduction

/-! ### Non-vacuity witness for interval-timestamp reduction -/

private def witnessIntClock : RepClock ℕ := ⟨id, strictMono_id⟩

private theorem witnessIntClock_time (n : ℕ) : witnessIntClock.time n = n := rfl

private def witnessZeroInterval : IntervalStamp :=
  Order.ExtendedStamp.finite ⟨0, 0, le_rfl⟩

private def witnessIntHistory {Val : Type u} (v : Val) :
    ConcurrentHistory (Fin 3) (StackOp Val) (StackOut Val) where
  op := ![.push v, .push v, .pop]
  startTime := ![0, 0, 3]
  endTime := ![some 2, some 2, some 4]
  output := ![some .unit, some .unit, some (.val v)]
  start_le_end := by
    intro e t ht
    fin_cases e
    · simp at ht ⊢
    · simp at ht ⊢
    · simp at ht ⊢; omega
  output_isSome_iff := by intro e; fin_cases e <;> simp

private def witnessIntData {Val : Type u} (v : Val) :
    TSStackTrace (witnessIntHistory v) witnessIntClock ℕ IntervalStamp where
  spanOf := ![some ⟨0, 1⟩, some ⟨1, 2⟩, some ⟨3, 4⟩]
  nodeId := ![some 0, some 1, some 1]
  stampOf := ![some witnessZeroInterval, some witnessZeroInterval, some witnessZeroInterval]
  spanOut := ![some .unit, some .unit, some (.val v)]

private theorem witnessInt_isPush_iff {Val : Type u} (v : Val) (e : Fin 3) :
    isPushEvent (witnessIntHistory v) e ↔ e = 0 ∨ e = 1 := by
  fin_cases e
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ isPushEvent_of_op (v := v) rfl⟩
  · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ isPushEvent_of_op (v := v) rfl⟩
  · refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with h | h <;> cases h⟩
    rw [isPushEvent_def] at h
    exact False.elim (StackOp.isPush_pop h)

private theorem witnessInt_isPop_eq_two {Val : Type u} (v : Val) {e : Fin 3}
    (h : isPopEvent (witnessIntHistory v) e) : e = 2 := by
  fin_cases e
  · rw [isPopEvent_def] at h; exact False.elim (StackOp.isPop_push v h)
  · rw [isPopEvent_def] at h; exact False.elim (StackOp.isPop_push v h)
  · rfl

private theorem witnessInt_absStampOf_stamp {Val : Type u} (v : Val) {e : Fin 3}
    {a : Order.AbstractTimestamp ℕ IntervalStamp}
    (h : (witnessIntData v).absStampOf e = some a) : a.stamp = witnessZeroInterval := by
  have hst := ((witnessIntData v).absStampOf_eq_some_iff e a).mp h |>.2
  fin_cases e <;> exact Option.some.inj hst.symm

private theorem witnessInt_not_elim_pair {Val : Type u} (v : Val) {u o : Fin 3}
    (hu : isPushEvent (witnessIntHistory v) u) (ho : isPopEvent (witnessIntHistory v) o)
    (hid : EqSome ((witnessIntData v).nodeId u) ((witnessIntData v).nodeId o))
    (hrb : ¬ (witnessIntHistory v).returnsBefore u o) : False := by
  have ho2 := witnessInt_isPop_eq_two v ho
  subst ho2
  rcases (witnessInt_isPush_iff v u).mp hu with rfl | rfl
  · rcases (EqSome_iff _ _).mp hid with ⟨i, h1, h2⟩
    exact absurd ((Option.some.inj h1).trans (Option.some.inj h2).symm) (by decide)
  · exact hrb ((ConcurrentHistory.returnsBefore_iff _ _ _).mpr
      ⟨2, rfl, by simp [witnessIntHistory]⟩)

private theorem witnessInt_elimSet_empty {Val : Type u} (v : Val) :
    (witnessIntData v).elimSet = ∅ := by
  ext x
  simp only [TSStackTrace.mem_elimSet_iff, TSStackTrace.elimPair_iff, Set.mem_empty_iff_false,
    iff_false, not_exists, not_or, not_and]
  intro y
  exact ⟨fun hx hy hid hrb ↦ witnessInt_not_elim_pair v hx hy hid hrb,
    fun hy hx hid hrb ↦ witnessInt_not_elim_pair v hy hx hid hrb⟩

private theorem witnessInt_structural {Val : Type u} (v : Val) :
    TSStackStructuralInvariants (witnessIntData v) := by
  refine
    { pop_not_precedes_push := ?_, start_le_end_span := ?_, timestamps_equal := ?_
      pop_id_implies_span := ?_, stamp_implies_span := ?_,
      terminated_implies_span_and_out := ?_, span_implies_all_props := ?_,
      span_injective := ?_, endRep_injective := ?_, push_id_injective := ?_,
      pop_id_injective := ?_, start_le_span_start := ?_, span_end_le_end := ?_,
      pop_takes_push := ?_, push_spanOut := ?_ }
  · intro u o hu ho _ s hs
    have ho2 := witnessInt_isPop_eq_two v ho; subst ho2
    have hs' : s = ⟨3, 4⟩ := Option.some.inj hs.symm; subst hs'
    rcases (witnessInt_isPush_iff v u).mp hu with rfl | rfl <;>
      (rw [witnessIntClock_time]; simp [witnessIntHistory])
  · intro x s hs
    fin_cases x <;>
      (have hs' : s = _ := Option.some.inj hs.symm; subst hs'; rw [Span.IsOrdered_iff]; decide)
  · intro u o hu ho _ _
    have ho2 := witnessInt_isPop_eq_two v ho; subst ho2
    rcases (witnessInt_isPush_iff v u).mp hu with rfl | rfl <;>
      exact (EqSome_some_some _ _).mpr rfl
  · intro o _ _; fin_cases o <;> rfl
  · intro x _; fin_cases x <;> rfl
  · intro x _; fin_cases x <;> exact ⟨rfl, rfl⟩
  · intro x _; fin_cases x <;> exact ⟨rfl, rfl, rfl⟩
  · intro x y hxy
    rcases (EqSome_iff _ _).mp hxy with ⟨s, hx, hy⟩
    fin_cases x <;> fin_cases y <;>
      first | rfl | exact absurd ((Option.some.inj hx).trans (Option.some.inj hy).symm) (by decide)
  · intro x y sx sy hx hy hend
    fin_cases x <;> fin_cases y <;>
      (have h1 : sx = _ := Option.some.inj hx.symm
       have h2 : sy = _ := Option.some.inj hy.symm
       subst h1; subst h2; first | rfl | cases hend)
  · intro u₁ u₂ hu₁ hu₂ hid
    rcases (EqSome_iff _ _).mp hid with ⟨i, h1, h2⟩
    rcases (witnessInt_isPush_iff v u₁).mp hu₁ with rfl | rfl <;>
      rcases (witnessInt_isPush_iff v u₂).mp hu₂ with rfl | rfl <;>
      first | rfl | exact absurd ((Option.some.inj h1).trans (Option.some.inj h2).symm) (by decide)
  · intro o₁ o₂ ho₁ ho₂ _
    exact (witnessInt_isPop_eq_two v ho₁).trans (witnessInt_isPop_eq_two v ho₂).symm
  · intro x s hs
    fin_cases x <;>
      (have hs' : s = _ := Option.some.inj hs.symm; subst hs'; rw [witnessIntClock_time]
       simp [witnessIntHistory])
  · intro x t s ht hs
    fin_cases x <;>
      (have ht' : t = _ := Option.some.inj ht.symm
       have hs' : s = _ := Option.some.inj hs.symm
       subst ht'; subst hs'; simp [witnessIntClock_time])
  · intro o ho _
    have ho2 := witnessInt_isPop_eq_two v ho; subst ho2
    exact ⟨1, v, rfl, (EqSome_some_some 1 1).mpr rfl, rfl⟩
  · intro u hu _
    rcases (witnessInt_isPush_iff v u).mp hu with rfl | rfl <;> rfl

private theorem witnessInt_props {Val : Type u} (v : Val) :
    TSIntervalStampProps (witnessIntData v) where
  disjoint_gen_ts := by
    intro u₁ u₂ hu₁ hu₂ hprec
    rcases (RelSome_iff Span.precedes _ _).mp hprec with ⟨s₁, s₂, hs₁, hs₂, hlt⟩
    rcases (witnessInt_isPush_iff v u₁).mp hu₁ with rfl | rfl <;>
      rcases (witnessInt_isPush_iff v u₂).mp hu₂ with rfl | rfl <;>
      (have h1 : s₁ = _ := Option.some.inj hs₁.symm
       have h2 : s₂ = _ := Option.some.inj hs₂.symm
       subst h1; subst h2; rw [Span.precedes_iff] at hlt; exact absurd hlt (by decide))
  plain_misses_are_late := by
    intro o u hmiss
    rcases ((witnessIntData v).misses_iff Order.AbstractTimestamp.lt o u).mp hmiss with
      ⟨_, _, _, _, hrel, _⟩
    rcases (RelSome_iff Order.AbstractTimestamp.lt _ _).mp hrel with ⟨ao, au, hao, hau, hlt⟩
    rw [Order.AbstractTimestamp.lt_iff, witnessInt_absStampOf_stamp v hao,
      witnessInt_absStampOf_stamp v hau] at hlt
    exact (lt_irrefl _ hlt).elim
  negative_trans := by
    intro u₁ _ u₃ _ _ a₁ _ a₃ _ _ _ _ _ _ _ _ hsu₁ _ hsu₃ _ _ _ _ _ _ hlt
    rw [Order.AbstractTimestamp.lt_iff, witnessInt_absStampOf_stamp v hsu₁,
      witnessInt_absStampOf_stamp v hsu₃] at hlt
    exact lt_irrefl _ hlt

/-- Concrete three-event interval-timestamp execution witness (overlapping pushes `0` and `1`
receiving equal interval timestamp `[0, 0]`, followed by pop `2` taking push `1`) establishing
joint satisfiability of `TSStackStructuralInvariants`, `TSIntervalStampProps`,
`TSStackInvariants d d.intervalOrderExt`, and `StackVisAxioms`, while demonstrating that
`d.intervalOrderExt` strictly refines `Order.AbstractTimestamp.lt`. -/
theorem exists_intervalOrderExt_invariants_witness {Val : Type u} (v : Val) :
    ∃ (H : ConcurrentHistory (Fin 3) (StackOp Val) (StackOut Val))
      (d : TSStackTrace H ⟨id, strictMono_id⟩ ℕ IntervalStamp),
      TSStackStructuralInvariants d ∧
      TSIntervalStampProps d ∧
      TSStackInvariants d d.intervalOrderExt ∧
      StackVisAxioms H d.baseVis (d.baseSep d.intervalOrderExt) ∧
      ∃ a₀ a₁, d.absStampOf 0 = some a₀ ∧ d.absStampOf 1 = some a₁ ∧
        ¬ a₀.lt a₁ ∧ d.intervalOrderExt a₀ a₁ := by
  have hstruct := witnessInt_structural v
  have hprops := witnessInt_props v
  have hinv := interval_invariants hstruct hprops
  have hvis := interval_base_visAxioms hstruct hprops (witnessInt_elimSet_empty v)
  refine ⟨witnessIntHistory v, witnessIntData v, hstruct, hprops, hinv, hvis, ?_⟩
  let a₀ : Order.AbstractTimestamp ℕ IntervalStamp := ⟨0, witnessZeroInterval⟩
  let a₁ : Order.AbstractTimestamp ℕ IntervalStamp := ⟨1, witnessZeroInterval⟩
  have h0 : (witnessIntData v).absStampOf 0 = some a₀ := by
    rw [TSStackTrace.absStampOf_eq_some_iff]; exact ⟨rfl, rfl⟩
  have h1 : (witnessIntData v).absStampOf 1 = some a₁ := by
    rw [TSStackTrace.absStampOf_eq_some_iff]; exact ⟨rfl, rfl⟩
  have h2 : (witnessIntData v).absStampOf 2 = some a₁ := by
    rw [TSStackTrace.absStampOf_eq_some_iff]; exact ⟨rfl, rfl⟩
  have helim := witnessInt_elimSet_empty v
  have hnot0 : (0 : Fin 3) ∉ (witnessIntData v).elimSet := by rw [helim]; simp
  have hnot1 : (1 : Fin 3) ∉ (witnessIntData v).elimSet := by rw [helim]; simp
  have hnot2 : (2 : Fin 3) ∉ (witnessIntData v).elimSet := by rw [helim]; simp
  have hp0 : isPushEvent (witnessIntHistory v) 0 := (witnessInt_isPush_iff v 0).mpr (Or.inl rfl)
  have hp1 : isPushEvent (witnessIntHistory v) 1 := (witnessInt_isPush_iff v 1).mpr (Or.inr rfl)
  have hpop2 : isPopEvent (witnessIntHistory v) 2 := (isPopEvent_iff _ _).mpr rfl
  have htb : (witnessIntData v).takenBefore 1 0 := by
    refine ((witnessIntData v).takenBefore_iff 1 0).mpr
      ⟨hnot1, hnot0, hp1, hp0, 2, hnot2, hpop2, eqSome_of_some_eq h1 h2, ?_⟩
    intro o' _ ho' huo'
    have ho2 := witnessInt_isPop_eq_two v ho'; subst ho2
    rcases (EqSome_iff _ _).mp huo' with ⟨a, h0a, h2a⟩
    have ha0 : a = a₀ := Option.some.inj (h0a.symm.trans h0)
    have ha1 : a = a₁ := Option.some.inj (h2a.symm.trans h2)
    have h01 : a₀ = a₁ := ha0.symm.trans ha1
    exact absurd (congrArg Order.AbstractTimestamp.id h01) (by decide)
  have hn10 : ¬ a₁.lt a₀ := by
    rw [Order.AbstractTimestamp.lt_iff]; exact lt_irrefl _
  have hn01 : ¬ a₀.lt a₁ := by
    rw [Order.AbstractTimestamp.lt_iff]; exact lt_irrefl _
  refine ⟨a₀, a₁, h0, h1, hn01, ((witnessIntData v).intervalOrderExt_iff a₀ a₁).mpr (Or.inr ?_)⟩
  exact ⟨1, 0, a₁, a₀, hnot1, hnot0, hp1, hp0, h1, h0, htb, hn10,
    abs_leRel_refl a₀, abs_leRel_refl a₁⟩

end Distributed.Stack
