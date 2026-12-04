module

public import PaperLib.Computability.Distributed.StackSpec
public import PaperLib.Order.Interval.TimestampOrder
import Mathlib.Order.Extension.Linear

/-!
# Linearizability of Concurrent Stacks from Visibility-Style Axioms

This module proves that the concurrent visibility-style stack axioms (`StackVisAxiomsOn` and
`StackVisAxioms`) imply sequential soundness of any linear extension of the combined
happens-before relation, and hence imply linearizability of finite concurrent stack histories
and concurrent stack implementations with respect to `stackSeqSpec`.

## Main definitions

* `Distributed.Stack.returnsBeforeEqPartialOrder`: the partial order induced on events by
  reflexive real-time precedence `ConcurrentHistory.returnsBeforeEq`.
* `Distributed.Stack.happensBeforeEqOnPartialOrder`: the partial order induced on a subset `D`
  of events by reflexive happens-before `ConcurrentHistory.happensBeforeEqOn` under
  `StackVisAxiomsOn`.
* `Distributed.Stack.unpoppedPushesBelow`: the ordered list of values pushed before a given
  index bound that have not been observed by any pop event within a length-`n` prefix.

## Main results

* `Distributed.Stack.constraintRel_acyclic`: under `StackVisAxiomsOn`, the constraint relation
  `constraintRel vis sep` is acyclic on `↥D`.
* `Distributed.Stack.returnsBeforeEq_isPartialOrder`: reflexive real-time precedence is a
  partial order on events.
* `Distributed.Stack.no_mixed_cycles`: no non-empty mixed path of constraint and real-time
  precedence edges can close against reflexive real-time precedence.
* `Distributed.Stack.happensBeforeOn_irrefl`: under `StackVisAxiomsOn`, the combined
  happens-before relation is irreflexive on `↥D`.
* `Distributed.Stack.closedSet_constraintRel_downward_closed`: the closure
  `H.closedSet (constraintRel vis sep)` is downward closed under `constraintRel vis sep`.
* `Distributed.Stack.stackTotalOrderProps_of_linearExtension`: any linear order on `↥D`
  extending reflexive happens-before satisfies `StackTotalOrderProps`.
* `Distributed.Stack.exists_linearOrder_stackTotalOrderProps`: under `StackVisAxiomsOn`, there
  exists a linear order on `↥D` extending both real-time precedence and `constraintRel vis sep`
  and satisfying `StackTotalOrderProps`.
* `Distributed.Stack.stackLemma_state`, `Distributed.Stack.stackLemma_active`,
  `Distributed.Stack.stackLemma_empty`: characterization of the stack state after any matching
  length-`n` prefix in terms of unpopped pushes.
* `Distributed.Stack.exists_matching_executionPath`: existence of a matching sequential stack
  execution path for every prefix length `n ≤ N`.
* `Distributed.Stack.sequentiallySound_of_stackTotalOrderProps`: sequential soundness of any
  linear order on a finite subset `↥D` satisfying `StackTotalOrderProps` and extending `vis`.
* `Distributed.Stack.historyLinearizable_of_stackVisAxioms`: any finite concurrent stack history
  admitting visibility and separation relations satisfying `StackVisAxioms` is linearizable.
* `Distributed.Stack.stackLinearizable_of_stackVisAxioms`: any concurrent stack implementation
  whose executions admit visibility and separation relations satisfying `StackVisAxioms` is
  linearizable.
* `Distributed.Stack.exists_stackLinearizable_of_visAxioms_witness`: unconditional non-vacuity
  witness of a linearizable concurrent stack implementation satisfying `StackVisAxioms`.
-/

public section

namespace Distributed.Stack

open Distributed

universe u u' v w

/-! ### Acyclicity and existence of a linear extension -/

/-- Under `StackVisAxiomsOn`, the constraint relation `constraintRel vis sep` is acyclic on
`↥D`. -/
theorem constraintRel_acyclic {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)}
    {D : Set Ev} {vis sep : Ev → Ev → Prop}
    (hax : StackVisAxiomsOn H D vis sep) (x : ↥D) :
    ¬ Relation.TransGen (fun a b : ↥D => constraintRel vis sep a.1 b.1) x x :=
  fun hxx => hax.no_future_dependence x x hxx (H.returnsBeforeEq_refl x.1)

/-- Reflexive real-time precedence `H.returnsBeforeEq` is a partial order on events. -/
theorem returnsBeforeEq_isPartialOrder {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)) :
    IsPartialOrder Ev H.returnsBeforeEq where
  refl := H.returnsBeforeEq_refl
  trans _ _ _ := H.returnsBeforeEq_trans
  antisymm _ _ := H.returnsBeforeEq_antisymm

/-- The `PartialOrder` structure on events induced by strict real-time precedence
`H.returnsBefore`. -/
@[instance_reducible]
def returnsBeforeEqPartialOrder {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)) : PartialOrder Ev :=
  Order.partialOrderOfStrictOrder H.returnsBefore H.returnsBefore_irrefl
    (fun _ _ _ => H.returnsBefore_trans)

/-- Definitional unfolding of `returnsBeforeEqPartialOrder`. -/
theorem returnsBeforeEqPartialOrder_def {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)) :
    returnsBeforeEqPartialOrder H =
      Order.partialOrderOfStrictOrder H.returnsBefore H.returnsBefore_irrefl
        (fun _ _ _ => H.returnsBefore_trans) := by
  rfl

/-- Characterization of `≤` in `returnsBeforeEqPartialOrder`. -/
theorem returnsBeforeEqPartialOrder_le_iff {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)) (x y : Ev) :
    (returnsBeforeEqPartialOrder H).le x y ↔ H.returnsBeforeEq x y := by
  rw [returnsBeforeEqPartialOrder_def, Order.partialOrderOfStrictOrder_le_iff,
    ConcurrentHistory.returnsBeforeEq_iff]

/-- Characterization of `<` in `returnsBeforeEqPartialOrder`. -/
theorem returnsBeforeEqPartialOrder_lt_iff {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)) (x y : Ev) :
    (returnsBeforeEqPartialOrder H).lt x y ↔ H.returnsBefore x y := by
  rw [returnsBeforeEqPartialOrder_def, Order.partialOrderOfStrictOrder_lt_iff]

private theorem transGen_of_path {α : Type u} {R : α → α → Prop} :
    ∀ {n : ℕ} (_hn : 0 < n) (a : Fin (n + 1) → α),
      (∀ i : Fin n, R (a i.castSucc) (a i.succ)) →
      Relation.TransGen R (a 0) (a (Fin.last n))
  | 0, hn, _, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, a, hsteps => Relation.TransGen.single (hsteps 0)
  | n + 2, _, a, hsteps => by
    have ih := transGen_of_path (Nat.succ_pos n) (fun i => a i.castSucc)
      (fun i => hsteps i.castSucc)
    exact Relation.TransGen.tail ih (hsteps (Fin.last (n + 1)))

private theorem exists_path_of_transGen {α : Type u} {R : α → α → Prop} {x y : α}
    (h : Relation.TransGen R x y) :
    ∃ (n : ℕ) (_hn : 0 < n) (a : Fin (n + 1) → α),
      a 0 = x ∧ a (Fin.last n) = y ∧ ∀ i : Fin n, R (a i.castSucc) (a i.succ) := by
  induction h with
  | @single b hxy =>
    refine ⟨1, Nat.zero_lt_one, fun i => if i = 0 then x else b, rfl, by simp, ?_⟩
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    simpa using hxy
  | @tail b c _ hbc ih =>
    rcases ih with ⟨n, hn, a, ha0, han, hsteps⟩
    refine ⟨n + 1, Nat.succ_pos n, Fin.snoc a c, ?_, by simp [Fin.snoc_last], ?_⟩
    · have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
      rw [h0, Fin.snoc_castSucc, ha0]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hsucc : (Fin.last n).succ = Fin.last (n + 1) := rfl
        rw [Fin.snoc_castSucc, hsucc, Fin.snoc_last, han]
        exact hbc
      · have hsucc : j.castSucc.succ = j.succ.castSucc := rfl
        rw [Fin.snoc_castSucc, hsucc, Fin.snoc_castSucc]
        exact hsteps j

/-- Under `StackVisAxiomsOn`, no non-empty mixed path of `constraintRel vis sep` and
`H.returnsBefore` steps in `↥D` can have its final event satisfy `H.returnsBeforeEq` to its
initial event. -/
theorem no_mixed_cycles {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)}
    {D : Set Ev} {vis sep : Ev → Ev → Prop}
    (hax : StackVisAxiomsOn H D vis sep) :
    ∀ {n : ℕ} (_hn : 0 < n) (a : Fin (n + 1) → ↥D),
      (∀ i : Fin n,
        constraintRel vis sep (a i.castSucc).1 (a i.succ).1 ∨
        H.returnsBefore (a i.castSucc).1 (a i.succ).1) →
      ¬ H.returnsBeforeEq (a (Fin.last n)).1 (a 0).1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn a hsteps hback
    by_cases hall : ∀ i : Fin n, constraintRel vis sep (a i.castSucc).1 (a i.succ).1
    · exact hax.no_future_dependence (a 0) (a (Fin.last n)) (transGen_of_path hn a hall) hback
    · push Not at hall
      rcases hall with ⟨k, hknot⟩
      have hk : H.returnsBefore (a k.castSucc).1 (a k.succ).1 :=
        (hsteps k).resolve_left hknot
      rw [ConcurrentHistory.returnsBeforeEq_iff] at hback
      rcases hback with heq | hrb
      · by_cases hn1 : n = 1
        · subst hn1
          have hk0 : k = 0 := Fin.eq_zero k
          subst hk0
          have hc0 : (a (Fin.castSucc (0 : Fin 1))).1 = (a 0).1 := rfl
          have hs0 : (a (Fin.succ (0 : Fin 1))).1 = (a (Fin.last 1)).1 := rfl
          rw [hc0, hs0, heq] at hk
          exact H.returnsBefore_irrefl (a 0).1 hk
        · let m := n - 1
          have hm_pos : 0 < m := by omega
          have hm_lt : m < n := by omega
          let b : Fin (m + 1) → ↥D := fun j =>
            if hj : j.val ≤ m - k.val then
              a ⟨k.val + 1 + j.val, by omega⟩
            else
              a ⟨j.val - (m - k.val), by omega⟩
          have hb0 : b 0 = a k.succ := by
            have hle : (0 : Fin (m + 1)).val ≤ m - k.val := Nat.zero_le _
            simp only [b, hle, ↓reduceDIte]
            exact congrArg a (Fin.ext (by simp))
          have hbm : b (Fin.last m) = a k.castSucc := by
            by_cases hk0 : k.val = 0
            · have hle : (Fin.last m).val ≤ m - k.val := by simp [hk0]
              simp only [b, hle, ↓reduceDIte]
              apply Subtype.ext
              have hidx : (⟨k.val + 1 + (Fin.last m).val, by omega⟩ : Fin (n + 1)) =
                  Fin.last n := Fin.ext (by simp [m, hk0]; omega)
              have hk_eq : k.castSucc = (0 : Fin (n + 1)) := Fin.ext (by simp [hk0])
              rw [hidx, heq, hk_eq]
            · have hgt : ¬ (Fin.last m).val ≤ m - k.val := by
                simp only [Fin.val_last]
                omega
              simp only [b, hgt, ↓reduceDIte]
              exact congrArg a (Fin.ext (by simp only [Fin.val_last, Fin.val_castSucc]; omega))
          have hbsteps : ∀ j : Fin m,
              constraintRel vis sep (b j.castSucc).1 (b j.succ).1 ∨
              H.returnsBefore (b j.castSucc).1 (b j.succ).1 := by
            intro j
            by_cases h1 : j.val < m - k.val
            · have hle1 : j.castSucc.val ≤ m - k.val := by simp; omega
              have hle2 : j.succ.val ≤ m - k.val := by simp; omega
              simp only [b, hle1, hle2, ↓reduceDIte]
              let idx : Fin n := ⟨k.val + 1 + j.val, by omega⟩
              have hc : (⟨k.val + 1 + j.castSucc.val, by omega⟩ : Fin (n + 1)) = idx.castSucc :=
                Fin.ext (by simp [idx])
              have hs : (⟨k.val + 1 + j.succ.val, by omega⟩ : Fin (n + 1)) = idx.succ :=
                Fin.ext (by simp [idx]; omega)
              rw [hc, hs]
              exact hsteps idx
            · by_cases h2 : j.val = m - k.val
              · have hle1 : j.castSucc.val ≤ m - k.val := by simp [h2]
                have hgt2 : ¬ j.succ.val ≤ m - k.val := by simp; omega
                simp only [b, hle1, hgt2, ↓reduceDIte]
                have hlast : (⟨k.val + 1 + j.castSucc.val, by omega⟩ : Fin (n + 1)) =
                    Fin.last n := Fin.ext (by simp [h2, m]; omega)
                have h1idx : (⟨j.succ.val - (m - k.val), by omega⟩ : Fin (n + 1)) =
                    (⟨0, hn⟩ : Fin n).succ := Fin.ext (by simp [h2])
                rw [hlast, h1idx, heq]
                exact hsteps ⟨0, hn⟩
              · have hgt1 : ¬ j.castSucc.val ≤ m - k.val := by simp; omega
                have hgt2 : ¬ j.succ.val ≤ m - k.val := by simp; omega
                simp only [b, hgt1, hgt2, ↓reduceDIte]
                let idx : Fin n := ⟨j.val - (m - k.val), by omega⟩
                have hc : (⟨j.castSucc.val - (m - k.val), by omega⟩ : Fin (n + 1)) =
                    idx.castSucc := Fin.ext (by simp [idx])
                have hs : (⟨j.succ.val - (m - k.val), by omega⟩ : Fin (n + 1)) = idx.succ :=
                  Fin.ext (by simp [idx]; omega)
                rw [hc, hs]
                exact hsteps idx
          have hno := ih m hm_lt hm_pos b hbsteps
          rw [hb0, hbm] at hno
          exact hno ((ConcurrentHistory.returnsBeforeEq_iff _ _ _).mpr (Or.inr hk))
      · by_cases hn1 : n = 1
        · subst hn1
          have hk0 : k = 0 := Fin.eq_zero k
          subst hk0
          exact H.returnsBefore_asymm hk hrb
        · have hsub : ∀ {s len : ℕ} (_hlen_pos : 0 < len) (_hlen_lt : len < n)
              (hs_end : s + len ≤ n),
              ¬ H.returnsBefore (a ⟨s + len, by omega⟩).1 (a ⟨s, by omega⟩).1 := by
            intro s len hlen_pos hlen_lt hs_end hback_sub
            let b : Fin (len + 1) → ↥D := fun j => a ⟨s + j.val, by omega⟩
            have hbsteps : ∀ j : Fin len,
                constraintRel vis sep (b j.castSucc).1 (b j.succ).1 ∨
                H.returnsBefore (b j.castSucc).1 (b j.succ).1 := by
              intro j
              let idx : Fin n := ⟨s + j.val, by omega⟩
              have hc : b j.castSucc = a idx.castSucc :=
                congrArg a (Fin.ext (by simp [idx]))
              have hs : b j.succ = a idx.succ :=
                congrArg a (Fin.ext (by simp [idx]; omega))
              rw [hc, hs]
              exact hsteps idx
            have hno := ih len hlen_lt hlen_pos b hbsteps
            have hb0 : b 0 = a ⟨s, by omega⟩ := congrArg a (Fin.ext (by simp))
            have hbm : b (Fin.last len) = a ⟨s + len, by omega⟩ :=
              congrArg a (Fin.ext (by simp))
            rw [hb0, hbm] at hno
            exact hno ((ConcurrentHistory.returnsBeforeEq_iff _ _ _).mpr (Or.inr hback_sub))
          by_cases hk0 : k.val = 0
          · have h0 : a 0 = a k.castSucc := congrArg a (Fin.ext (by simp [hk0]))
            rw [h0] at hrb
            have htrans : H.returnsBefore (a ⟨1 + (n - 1), by omega⟩).1
                (a ⟨1, by omega⟩).1 := by
              have h1 : (⟨1, by omega⟩ : Fin (n + 1)) = k.succ := Fin.ext (by simp [hk0])
              have hl : (⟨1 + (n - 1), by omega⟩ : Fin (n + 1)) = Fin.last n :=
                Fin.ext (by simp; omega)
              rw [h1, hl]
              exact H.returnsBefore_trans hrb hk
            exact hsub (s := 1) (len := n - 1) (by omega) (by omega) (by omega) htrans
          · by_cases hklast : k.val = n - 1
            · have hl : a k.succ = a (Fin.last n) :=
                congrArg a (Fin.ext (by simp [hklast]; omega))
              rw [hl] at hk
              have htrans : H.returnsBefore (a ⟨0 + (n - 1), by omega⟩).1
                  (a ⟨0, by omega⟩).1 := by
                have hk_eq : (⟨0 + (n - 1), by omega⟩ : Fin (n + 1)) = k.castSucc :=
                  Fin.ext (by simp [hklast])
                rw [hk_eq]
                exact H.returnsBefore_trans hk hrb
              exact hsub (s := 0) (len := n - 1) (by omega) (by omega) (by omega) htrans
            · rcases H.returnsBefore_interval_order hk hrb with hleft | hright
              · have hl : H.returnsBefore (a ⟨0 + k.val, by omega⟩).1 (a ⟨0, by omega⟩).1 := by
                  have hk_eq : (⟨0 + k.val, by omega⟩ : Fin (n + 1)) = k.castSucc :=
                    Fin.ext (by simp)
                  rw [hk_eq]
                  exact hleft
                exact hsub (s := 0) (len := k.val) (by omega) k.isLt (by omega) hl
              · have hr : H.returnsBefore (a ⟨(k.val + 1) + (n - (k.val + 1)), by omega⟩).1
                    (a ⟨k.val + 1, by omega⟩).1 := by
                  have hk_eq : (⟨k.val + 1, by omega⟩ : Fin (n + 1)) = k.succ :=
                    Fin.ext (by simp)
                  have hl_eq : (⟨(k.val + 1) + (n - (k.val + 1)), by omega⟩ : Fin (n + 1)) =
                      Fin.last n := Fin.ext (by simp; omega)
                  rw [hk_eq, hl_eq]
                  exact hright
                exact hsub (s := k.val + 1) (len := n - (k.val + 1))
                  (by omega) (by omega) (by omega) hr

private theorem not_returnsBeforeEq_of_happensBeforeOn {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)}
    {D : Set Ev} {vis sep : Ev → Ev → Prop}
    (hax : StackVisAxiomsOn H D vis sep) {x y : ↥D}
    (hxy : H.happensBeforeOn D (constraintRel vis sep) x y) :
    ¬ H.returnsBeforeEq y.1 x.1 := by
  rw [ConcurrentHistory.happensBeforeOn_iff] at hxy
  rcases exists_path_of_transGen hxy with ⟨n, hn, a, ha0, han, hsteps⟩
  have hno := no_mixed_cycles hax hn a hsteps
  rw [ha0, han] at hno
  exact hno

/-- Under `StackVisAxiomsOn`, the transitive happens-before relation
`H.happensBeforeOn D (constraintRel vis sep)` is irreflexive on `↥D`. -/
theorem happensBeforeOn_irrefl {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)}
    {D : Set Ev} {vis sep : Ev → Ev → Prop}
    (hax : StackVisAxiomsOn H D vis sep) (x : ↥D) :
    ¬ H.happensBeforeOn D (constraintRel vis sep) x x :=
  fun hxx => not_returnsBeforeEq_of_happensBeforeOn hax hxx (H.returnsBeforeEq_refl x.1)

/-- Under `StackVisAxiomsOn`, the reflexive happens-before relation
`H.happensBeforeEqOn D (constraintRel vis sep)` is a partial order on `↥D`. -/
theorem happensBeforeEqOn_isPartialOrder {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)}
    {D : Set Ev} {vis sep : Ev → Ev → Prop}
    (hax : StackVisAxiomsOn H D vis sep) :
    IsPartialOrder ↥D (H.happensBeforeEqOn D (constraintRel vis sep)) where
  refl := H.happensBeforeEqOn_refl D (constraintRel vis sep)
  trans _ _ _ := H.happensBeforeEqOn_trans
  antisymm x y hxy hyx := by
    rw [ConcurrentHistory.happensBeforeEqOn_iff] at hxy hyx
    rcases hxy with rfl | hxy
    · rfl
    · rcases hyx with rfl | hyx
      · rfl
      · exact (happensBeforeOn_irrefl hax x (H.happensBeforeOn_trans hxy hyx)).elim

/-- The `PartialOrder` structure on `↥D` induced by `H.happensBeforeOn D (constraintRel vis sep)`
under `StackVisAxiomsOn`. -/
@[instance_reducible]
def happensBeforeEqOnPartialOrder {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)}
    {D : Set Ev} {vis sep : Ev → Ev → Prop}
    (hax : StackVisAxiomsOn H D vis sep) : PartialOrder ↥D :=
  Order.partialOrderOfStrictOrder (H.happensBeforeOn D (constraintRel vis sep))
    (happensBeforeOn_irrefl hax) (fun _ _ _ => H.happensBeforeOn_trans)

/-- Definitional unfolding of `happensBeforeEqOnPartialOrder`. -/
theorem happensBeforeEqOnPartialOrder_def {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)}
    {D : Set Ev} {vis sep : Ev → Ev → Prop}
    (hax : StackVisAxiomsOn H D vis sep) :
    happensBeforeEqOnPartialOrder hax =
      Order.partialOrderOfStrictOrder (H.happensBeforeOn D (constraintRel vis sep))
        (happensBeforeOn_irrefl hax) (fun _ _ _ => H.happensBeforeOn_trans) := by
  rfl

/-- Characterization of `≤` in `happensBeforeEqOnPartialOrder`. -/
theorem happensBeforeEqOnPartialOrder_le_iff {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)}
    {D : Set Ev} {vis sep : Ev → Ev → Prop}
    (hax : StackVisAxiomsOn H D vis sep) (x y : ↥D) :
    (happensBeforeEqOnPartialOrder hax).le x y ↔
      H.happensBeforeEqOn D (constraintRel vis sep) x y := by
  rw [happensBeforeEqOnPartialOrder_def, Order.partialOrderOfStrictOrder_le_iff,
    ConcurrentHistory.happensBeforeEqOn_iff]

/-- Characterization of `<` in `happensBeforeEqOnPartialOrder`. -/
theorem happensBeforeEqOnPartialOrder_lt_iff {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)}
    {D : Set Ev} {vis sep : Ev → Ev → Prop}
    (hax : StackVisAxiomsOn H D vis sep) (x y : ↥D) :
    (happensBeforeEqOnPartialOrder hax).lt x y ↔
      H.happensBeforeOn D (constraintRel vis sep) x y := by
  rw [happensBeforeEqOnPartialOrder_def, Order.partialOrderOfStrictOrder_lt_iff]

/-- The downward closure `H.closedSet (constraintRel vis sep)` of terminated events is closed
under single `constraintRel vis sep` steps. -/
theorem closedSet_constraintRel_downward_closed {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    {vis sep : Ev → Ev → Prop} {x y : Ev}
    (hx : x ∈ H.closedSet (constraintRel vis sep))
    (hC : constraintRel vis sep y x) :
    y ∈ H.closedSet (constraintRel vis sep) :=
  H.closedSet_downward_closed hx hC

private theorem linearExtension_lt_of_constraintRel {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)}
    {D : Set Ev} {vis sep : Ev → Ev → Prop}
    (hax : StackVisAxiomsOn H D vis sep) {L : LinearOrder ↥D}
    (hext : ∀ x y : ↥D, H.happensBeforeEqOn D (constraintRel vis sep) x y → L.le x y)
    {x y : ↥D} (hC : constraintRel vis sep x.1 y.1) : L.lt x y := by
  let _ := L
  have hhb : H.happensBeforeOn D (constraintRel vis sep) x y :=
    (ConcurrentHistory.happensBeforeOn_iff _ _ _ _ _).mpr
      (Relation.TransGen.single (Or.inl hC))
  have hle : x ≤ y :=
    hext x y ((ConcurrentHistory.happensBeforeEqOn_iff _ _ _ _ _).mpr (Or.inr hhb))
  have hne : x ≠ y := by
    rintro rfl
    exact happensBeforeOn_irrefl hax x hhb
  exact lt_of_le_of_ne hle hne

/-- Any linear order `L` on `↥D` extending `H.happensBeforeEqOn D (constraintRel vis sep)`
satisfies all total-order stack properties `StackTotalOrderProps H D vis L`. -/
theorem stackTotalOrderProps_of_linearExtension {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)}
    {D : Set Ev} {vis sep : Ev → Ev → Prop}
    (hax : StackVisAxiomsOn H D vis sep) (L : LinearOrder ↥D)
    (hext : ∀ x y : ↥D, H.happensBeforeEqOn D (constraintRel vis sep) x y → L.le x y) :
    StackTotalOrderProps H D vis L := by
  let _ := L
  have hlt_vis : ∀ {x y : ↥D}, vis x.1 y.1 → x < y :=
    fun h => linearExtension_lt_of_constraintRel hax hext
      ((constraintRel_iff vis sep _ _).mpr (Or.inl h))
  have hlt_sep : ∀ {x y : ↥D}, sep x.1 y.1 → x < y :=
    fun h => linearExtension_lt_of_constraintRel hax hext
      ((constraintRel_iff vis sep _ _).mpr (Or.inr h))
  have hnot_sepRefl : ∀ {x y : ↥D}, x < y → ¬ sepRefl sep y.1 x.1 := by
    intro x y hxy hsep
    rw [sepRefl_iff] at hsep
    rcases hsep with heq | hs
    · exact ne_of_lt hxy (Subtype.ext heq.symm)
    · exact lt_asymm hxy (hlt_sep hs)
  have hlifo : ∀ u₁ u₂ o₁ : ↥D,
      isPushEvent H u₁.1 → isPushEvent H u₂.1 → isPopEvent H o₁.1 →
      vis u₁.1 o₁.1 → u₁ < u₂ → u₂ < o₁ →
      ∃ o₂ : ↥D, isPopEvent H o₂.1 ∧ vis u₂.1 o₂.1 ∧ o₂ < o₁ := by
    intro u₁ u₂ o₁ hu₁ hu₂ ho₁ hvis h12 h2o
    rcases hax.concurrent_lifo u₁.1 u₁.2 u₂.1 u₂.2 o₁.1 o₁.2 hu₁ hu₂ ho₁ hvis
      (hnot_sepRefl h2o) (hnot_sepRefl h12) with ⟨o₂, ho₂D, ho₂pop, hvis₂, hsep₂⟩
    exact ⟨⟨o₂, ho₂D⟩, ho₂pop, hvis₂, hlt_sep hsep₂⟩
  have hpop_uniq : ∀ u o₁ o₂ : ↥D,
      isPushEvent H u.1 → isPopEvent H o₁.1 → isPopEvent H o₂.1 →
      vis u.1 o₁.1 → vis u.1 o₂.1 → o₁ = o₂ := by
    intro u o₁ o₂ hu ho₁ ho₂ h₁ h₂
    exact Subtype.ext (hax.pop_uniqueness u.1 u.2 o₁.1 o₁.2 o₂.1 o₂.2 hu ho₁ ho₂ h₁ h₂)
  refine
    { lifo := hlifo
      pop_uniqueness := hpop_uniq
      push_uniqueness := ?_
      return_completion := ?_ }
  · intro u₁ u₂ o hu₁ hu₂ ho h₁ h₂
    rcases lt_trichotomy u₁ u₂ with hlt | heq | hgt
    · rcases hlifo u₁ u₂ o hu₁ hu₂ ho h₁ hlt (hlt_vis h₂) with ⟨o₂, ho₂pop, hvis₂, ho₂lt⟩
      have ho_eq : o₂ = o := hpop_uniq u₂ o₂ o hu₂ ho₂pop ho hvis₂ h₂
      subst ho_eq
      exact (lt_irrefl o₂ ho₂lt).elim
    · exact heq
    · rcases hlifo u₂ u₁ o hu₂ hu₁ ho h₂ hgt (hlt_vis h₁) with ⟨o₂, ho₂pop, hvis₂, ho₂lt⟩
      have ho_eq : o₂ = o := hpop_uniq u₁ o₂ o hu₁ ho₂pop ho hvis₂ h₁
      subst ho_eq
      exact (lt_irrefl o₂ ho₂lt).elim
  · intro x
    rcases hax.return_completion x.1 x.2 with ⟨v, hpost, hterm⟩
    refine ⟨v, ?_, hterm⟩
    rcases isPushEvent_or_isPopEvent H x.1 with hx | hx
    · have hv : v = .unit := (stackPostPred_push_iff H D vis sep hx v).mp hpost
      exact (stackPostPredTotal_push_iff H D vis L hx v).mpr hv
    · cases v with
      | unit =>
        exact ((stackPostPred_pop_unit_iff H D vis sep hx).mp hpost).elim
      | val a =>
        rcases (stackPostPred_pop_val_iff H D vis sep hx a).mp hpost with ⟨u, huD, hop, hvis⟩
        exact (stackPostPredTotal_pop_val_iff H D vis L hx a).mpr ⟨⟨u, huD⟩, hop, hvis⟩
      | empty =>
        have hempty := (stackPostPred_pop_empty_iff H D vis sep hx).mp hpost
        refine (stackPostPredTotal_pop_empty_iff H D vis L hx).mpr ?_
        intro u hu hux
        rcases hempty u.1 u.2 hu (hnot_sepRefl hux) with ⟨o₂, ho₂D, ho₂pop, hvis₂, hsep₂⟩
        exact ⟨⟨o₂, ho₂D⟩, ho₂pop, hvis₂, hlt_sep hsep₂⟩

/-- Under `StackVisAxiomsOn`, there exists a linear order `L` on `↥D` extending both real-time
precedence and `constraintRel vis sep` and satisfying `StackTotalOrderProps H D vis L`. -/
theorem exists_linearOrder_stackTotalOrderProps {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)}
    {D : Set Ev} {vis sep : Ev → Ev → Prop}
    (hax : StackVisAxiomsOn H D vis sep) :
    ∃ L : LinearOrder ↥D,
      (∀ x y : ↥D, H.returnsBefore x.1 y.1 → L.le x y) ∧
      (∀ x y : ↥D, constraintRel vis sep x.1 y.1 → L.le x y) ∧
      StackTotalOrderProps H D vis L := by
  have _ : IsPartialOrder ↥D (H.happensBeforeEqOn D (constraintRel vis sep)) :=
    happensBeforeEqOn_isPartialOrder hax
  rcases extend_partialOrder (H.happensBeforeEqOn D (constraintRel vis sep)) with ⟨s, hs, hrs⟩
  let L : LinearOrder ↥D :=
    { le := s
      lt := fun a b => s a b ∧ ¬ s b a
      le_refl := hs.refl
      le_trans := fun a b c => hs.trans a b c
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_antisymm := fun a b => hs.antisymm a b
      le_total := hs.total
      toDecidableLE := Classical.decRel s
      toDecidableEq := Classical.decEq ↥D
      toDecidableLT := Classical.decRel (fun a b => s a b ∧ ¬ s b a) }
  have hext : ∀ x y : ↥D, H.happensBeforeEqOn D (constraintRel vis sep) x y → L.le x y :=
    fun x y h => hrs x y h
  refine ⟨L, ?_, ?_, stackTotalOrderProps_of_linearExtension hax L hext⟩
  · intro x y hrb
    exact hext x y ((ConcurrentHistory.happensBeforeEqOn_iff _ _ _ _ _).mpr
      (Or.inr ((ConcurrentHistory.happensBeforeOn_iff _ _ _ _ _).mpr
        (Relation.TransGen.single (Or.inr hrb)))))
  · intro x y hC
    exact hext x y ((ConcurrentHistory.happensBeforeEqOn_iff _ _ _ _ _).mpr
      (Or.inr ((ConcurrentHistory.happensBeforeOn_iff _ _ _ _ _).mpr
        (Relation.TransGen.single (Or.inl hC)))))

/-! ### Stack lemma and sequential soundness -/

private noncomputable def unpoppedEntry {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    {D : Set Ev} (vis : Ev → Ev → Prop) {N : ℕ} (ord : Fin N ≃ ↥D)
    {n : ℕ} (hn : n ≤ N) (bound : ℕ) (l : Fin n) : Option Val :=
  let e := (ord ⟨l.val, Nat.lt_of_lt_of_le l.isLt hn⟩).1
  @ite (Option Val)
    (l.val < bound ∧
      ¬ ∃ k : Fin n,
        isPopEvent H (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩).1 ∧
        vis e (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩).1)
    (Classical.propDecidable _)
    (pushInput H e)
    none

/-- Ordered list of values pushed by events strictly before index `bound` in the length-`n` prefix
of `ord` that are not observed by any pop event in that length-`n` prefix. -/
noncomputable def unpoppedPushesBelow {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    {D : Set Ev} (vis : Ev → Ev → Prop) {N : ℕ} (ord : Fin N ≃ ↥D)
    {n : ℕ} (hn : n ≤ N) (bound : ℕ) : List Val :=
  (List.finRange n).filterMap (unpoppedEntry H vis ord hn bound)

/-- Definitional unfolding of `unpoppedPushesBelow`. -/
theorem unpoppedPushesBelow_def {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    {D : Set Ev} (vis : Ev → Ev → Prop) {N : ℕ} (ord : Fin N ≃ ↥D)
    {n : ℕ} (hn : n ≤ N) (bound : ℕ) :
    unpoppedPushesBelow H vis ord hn bound =
      (List.finRange n).filterMap fun l =>
        let e := (ord ⟨l.val, Nat.lt_of_lt_of_le l.isLt hn⟩).1
        @ite (Option Val)
          (l.val < bound ∧
            ¬ ∃ k : Fin n,
              isPopEvent H (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩).1 ∧
              vis e (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩).1)
          (Classical.propDecidable _)
          (pushInput H e)
          none := by
  rfl

private theorem unpoppedEntry_eq_some {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)}
    {D : Set Ev} {vis : Ev → Ev → Prop} {N : ℕ} {ord : Fin N ≃ ↥D}
    {n : ℕ} {hn : n ≤ N} {bound : ℕ} {l : Fin n} {v : Val}
    (hlt : l.val < bound)
    (hpush : H.op (ord ⟨l.val, Nat.lt_of_lt_of_le l.isLt hn⟩).1 = .push v)
    (hunpop : ¬ ∃ k : Fin n,
      isPopEvent H (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩).1 ∧
      vis (ord ⟨l.val, Nat.lt_of_lt_of_le l.isLt hn⟩).1
        (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩).1) :
    unpoppedEntry H vis ord hn bound l = some v := by
  unfold unpoppedEntry
  dsimp only
  split_ifs with h
  · exact pushInput_of_op_push hpush
  · exact (h ⟨hlt, hunpop⟩).elim

private theorem unpoppedEntry_eq_none_of_not_lt {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)}
    {D : Set Ev} {vis : Ev → Ev → Prop} {N : ℕ} {ord : Fin N ≃ ↥D}
    {n : ℕ} {hn : n ≤ N} {bound : ℕ} {l : Fin n} (hge : ¬ l.val < bound) :
    unpoppedEntry H vis ord hn bound l = none := by
  unfold unpoppedEntry
  dsimp only
  split_ifs with h
  · exact (hge h.1).elim
  · rfl

/-- Below bound `0`, the list of unpopped pushes is empty. -/
@[simp]
theorem unpoppedPushesBelow_zero {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val))
    {D : Set Ev} (vis : Ev → Ev → Prop) {N : ℕ} (ord : Fin N ≃ ↥D)
    {n : ℕ} (hn : n ≤ N) :
    unpoppedPushesBelow H vis ord hn 0 = [] := by
  unfold unpoppedPushesBelow
  rw [List.filterMap_eq_nil_iff]
  intro l _
  exact unpoppedEntry_eq_none_of_not_lt (Nat.not_lt_zero _)

private theorem unpoppedEntry_eq_none_of_pop {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)}
    {D : Set Ev} {vis : Ev → Ev → Prop} {N : ℕ} {ord : Fin N ≃ ↥D}
    {n : ℕ} {hn : n ≤ N} {bound : ℕ} {l : Fin n}
    (hpop : isPopEvent H (ord ⟨l.val, Nat.lt_of_lt_of_le l.isLt hn⟩).1) :
    unpoppedEntry H vis ord hn bound l = none := by
  unfold unpoppedEntry
  dsimp only
  split_ifs
  · exact pushInput_of_op_pop ((isPopEvent_iff H _).mp hpop)
  · rfl

private theorem unpoppedEntry_eq_none_of_popped {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)}
    {D : Set Ev} {vis : Ev → Ev → Prop} {N : ℕ} {ord : Fin N ≃ ↥D}
    {n : ℕ} {hn : n ≤ N} {bound : ℕ} {l : Fin n}
    (hpopped : ∃ k : Fin n,
      isPopEvent H (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩).1 ∧
      vis (ord ⟨l.val, Nat.lt_of_lt_of_le l.isLt hn⟩).1
        (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩).1) :
    unpoppedEntry H vis ord hn bound l = none := by
  unfold unpoppedEntry
  dsimp only
  split_ifs with h
  · exact (h.2 hpopped).elim
  · rfl

private theorem unpoppedEntry_congr_iff {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)}
    {D : Set Ev} {vis : Ev → Ev → Prop} {N : ℕ} {ord : Fin N ≃ ↥D}
    {n₁ n₂ : ℕ} {hn₁ : n₁ ≤ N} {hn₂ : n₂ ≤ N} {b₁ b₂ : ℕ} {l₁ : Fin n₁} {l₂ : Fin n₂}
    (hl : l₁.val = l₂.val)
    (hb : l₁.val < b₁ ↔ l₂.val < b₂)
    (hpop :
      (∃ k : Fin n₁,
        isPopEvent H (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn₁⟩).1 ∧
        vis (ord ⟨l₁.val, Nat.lt_of_lt_of_le l₁.isLt hn₁⟩).1
          (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn₁⟩).1) ↔
      (∃ k : Fin n₂,
        isPopEvent H (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn₂⟩).1 ∧
        vis (ord ⟨l₂.val, Nat.lt_of_lt_of_le l₂.isLt hn₂⟩).1
          (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn₂⟩).1)) :
    unpoppedEntry H vis ord hn₁ b₁ l₁ = unpoppedEntry H vis ord hn₂ b₂ l₂ := by
  unfold unpoppedEntry
  dsimp only
  have he : (ord ⟨l₁.val, Nat.lt_of_lt_of_le l₁.isLt hn₁⟩).1 =
      (ord ⟨l₂.val, Nat.lt_of_lt_of_le l₂.isLt hn₂⟩).1 :=
    congrArg (fun idx => (ord idx).1) (Fin.ext hl)
  have hcond :
      (l₁.val < b₁ ∧ ¬ ∃ k : Fin n₁,
        isPopEvent H (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn₁⟩).1 ∧
        vis (ord ⟨l₁.val, Nat.lt_of_lt_of_le l₁.isLt hn₁⟩).1
          (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn₁⟩).1) ↔
      (l₂.val < b₂ ∧ ¬ ∃ k : Fin n₂,
        isPopEvent H (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn₂⟩).1 ∧
        vis (ord ⟨l₂.val, Nat.lt_of_lt_of_le l₂.isLt hn₂⟩).1
          (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn₂⟩).1) :=
    and_congr hb (not_congr hpop)
  split_ifs with h₁ h₂ h₃
  · rw [he]
  · exact (h₂ (hcond.mp h₁)).elim
  · exact (h₁ (hcond.mpr h₃)).elim
  · rfl

private theorem filterMap_congr_finRange {n : ℕ} {α : Type v} {f g : Fin n → Option α}
    (h : ∀ i : Fin n, f i = g i) :
    (List.finRange n).filterMap f = (List.finRange n).filterMap g := by
  congr 1
  exact funext h

private theorem filterMap_finRange_split_last_some {α : Type v} :
    ∀ {n : ℕ} (f : Fin n → Option α) (i : Fin n) (v : α),
      f i = some v → (∀ l : Fin n, i < l → f l = none) →
      (List.finRange n).filterMap f =
        (List.finRange n).filterMap (fun l => if l.val < i.val then f l else none) ++ [v]
  | 0, _, i, _, _, _ => Fin.elim0 i
  | n + 1, f, i, v, hfi, hnone => by
    rw [List.finRange_succ_last, List.filterMap_append, List.filterMap_append,
      List.filterMap_map, List.filterMap_map]
    refine Fin.lastCases ?_ (fun j => ?_) i hfi hnone
    · intro hfi' _
      have hfl : [Fin.last n].filterMap f = [v] := by
        simp [hfi']
      have hfl2 : [Fin.last n].filterMap
          (fun l => if l.val < (Fin.last n).val then f l else none) = [] := by
        simp
      rw [hfl, hfl2, List.append_nil]
      congr 1
      apply filterMap_congr_finRange
      intro l
      simp [l.isLt]
    · intro hfi' hnone'
      have hlast_none : f (Fin.last n) = none := hnone' (Fin.last n) j.castSucc_lt_last
      have hfl : [Fin.last n].filterMap f = [] := by
        simp [hlast_none]
      have hfl2 : [Fin.last n].filterMap
          (fun l => if l.val < j.castSucc.val then f l else none) = [] := by
        simp only [List.filterMap_cons, List.filterMap_nil, Fin.val_last, Fin.val_castSucc]
        rw [ite_eq_right_iff.mpr (fun h => by omega)]
      rw [hfl, hfl2, List.append_nil, List.append_nil]
      exact filterMap_finRange_split_last_some (f ∘ Fin.castSucc) j v hfi'
        (fun l hjl => hnone' l.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hjl))

private theorem unpoppedPushesBelow_split_at {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)}
    {D : Set Ev} {vis : Ev → Ev → Prop} {N : ℕ} {ord : Fin N ≃ ↥D}
    {n : ℕ} (hn : n ≤ N) (i : Fin n) (v : Val)
    (hi_push : H.op (ord ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩).1 = .push v)
    (hi_unpop : ¬ ∃ k : Fin n,
      isPopEvent H (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩).1 ∧
      vis (ord ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩).1
        (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩).1)
    (hafter : ∀ l : Fin n,
      isPushEvent H (ord ⟨l.val, Nat.lt_of_lt_of_le l.isLt hn⟩).1 →
      i < l →
      ∃ k : Fin n,
        isPopEvent H (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩).1 ∧
        vis (ord ⟨l.val, Nat.lt_of_lt_of_le l.isLt hn⟩).1
          (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩).1) :
    unpoppedPushesBelow H vis ord hn n =
      unpoppedPushesBelow H vis ord hn i.val ++ [v] := by
  unfold unpoppedPushesBelow
  have hfi : unpoppedEntry H vis ord hn n i = some v :=
    unpoppedEntry_eq_some i.isLt hi_push hi_unpop
  have hnone : ∀ l : Fin n, i < l → unpoppedEntry H vis ord hn n l = none := by
    intro l hil
    by_cases hlpush : isPushEvent H (ord ⟨l.val, Nat.lt_of_lt_of_le l.isLt hn⟩).1
    · exact unpoppedEntry_eq_none_of_popped (hafter l hlpush hil)
    · exact unpoppedEntry_eq_none_of_pop
        ((isPushEvent_or_isPopEvent H _).resolve_left hlpush)
  rw [filterMap_finRange_split_last_some _ i v hfi hnone]
  congr 1
  apply filterMap_congr_finRange
  intro l
  by_cases hli : l.val < i.val
  · rw [ite_eq_left_iff.mpr (fun h => (h hli).elim)]
    exact unpoppedEntry_congr_iff rfl (by simp [hli, l.isLt]) Iff.rfl
  · rw [ite_eq_right_iff.mpr (fun h => (hli h).elim)]
    exact (unpoppedEntry_eq_none_of_not_lt hli).symm

private theorem vis_implies_lt {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)}
    {D : Set Ev} {vis : Ev → Ev → Prop} {L : LinearOrder ↥D}
    (hvis : ∀ x y : ↥D, vis x.1 y.1 → L.le x y)
    {u o : ↥D} (hu : isPushEvent H u.1) (ho : isPopEvent H o.1) (h : vis u.1 o.1) :
    L.lt u o := by
  let _ := L
  have hle : u ≤ o := hvis u o h
  have hne : u ≠ o := by
    rintro rfl
    exact not_isPushEvent_and_isPopEvent H u.1 ⟨hu, ho⟩
  exact lt_of_le_of_ne hle hne

private theorem ord_lt_iff {α : Type u} {N : ℕ} (L : LinearOrder α)
    (ord : @OrderIso (Fin N) α _ L.toLE) (i j : Fin N) :
    L.lt (ord i) (ord j) ↔ i < j := by
  let _ := L
  exact ord.lt_iff_lt

private theorem matchesPrefix_take {Ev : Type u} {State : Type u'} {Op : Type v} {Out : Type w}
    {spec : SequentialSpec State Op Out} {H : ConcurrentHistory Ev Op Out}
    {D : Set Ev} {N : ℕ} {ord : Fin N ≃ ↥D} {n m : ℕ} (hmn : m ≤ n) (hn : n ≤ N)
    {P : ExecutionPath spec n} (hP : MatchesPrefix H ord hn P) :
    MatchesPrefix H ord (Nat.le_trans hmn hn) (P.take m hmn) := by
  rw [MatchesPrefix_iff] at hP ⊢
  intro i
  rw [ExecutionPath.take_op, ExecutionPath.take_output]
  exact hP (Fin.castLE hmn i)

/-- Unified stack invariant: for any matching prefix of length `n ≤ N` under a linear order `L`
satisfying `StackTotalOrderProps` and extending `vis`, the stack state after `n` steps is the
reverse of `unpoppedPushesBelow H vis ord.toEquiv hn n`. -/
theorem stackLemma_state {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)}
    {D : Set Ev} {vis : Ev → Ev → Prop} {L : LinearOrder ↥D}
    (htot : StackTotalOrderProps H D vis L)
    (hvis : ∀ x y : ↥D, vis x.1 y.1 → L.le x y)
    {N : ℕ} (ord : @OrderIso (Fin N) ↥D _ L.toLE) :
    ∀ {n : ℕ} (hn : n ≤ N) (P : ExecutionPath (stackSeqSpec Val) n),
      MatchesPrefix H ord.toEquiv hn P →
      P.states (Fin.last n) = (unpoppedPushesBelow H vis ord.toEquiv hn n).reverse := by
  intro n
  induction n with
  | zero =>
    intro hn P _
    have h0 : Fin.last 0 = (0 : Fin 1) := rfl
    rw [h0, P.init_eq, stackSeqSpec_init]
    simp [unpoppedPushesBelow]
  | succ n ih =>
    intro hn1 P hP
    have hn : n ≤ N := Nat.le_of_succ_le hn1
    have hP' : MatchesPrefix H ord.toEquiv hn (P.take n (Nat.le_succ n)) :=
      matchesPrefix_take (Nat.le_succ n) hn1 hP
    have hSn : P.states (Fin.last n).castSucc =
        (unpoppedPushesBelow H vis ord.toEquiv hn n).reverse := by
      have htake := ih hn (P.take n (Nat.le_succ n)) hP'
      have hlast : Fin.castLE (Nat.add_le_add_right (Nat.le_succ n) 1) (Fin.last n) =
          (Fin.last n).castSucc := Fin.ext (by simp)
      rw [ExecutionPath.take_states, hlast] at htake
      exact htake
    let en : ↥D := ord ⟨n, hn1⟩
    have hstep : StackStep (P.states (Fin.last n).castSucc) (H.op en.1)
        (P.output (Fin.last n)) (P.states (Fin.last (n + 1))) := by
      have hop := ((MatchesPrefix_iff H ord.toEquiv hn1 P).mp hP (Fin.last n)).1
      have hs := P.step_ok (Fin.last n)
      rw [stackSeqSpec_step, hop] at hs
      exact hs
    rw [hSn] at hstep
    cases hopen : H.op en.1 with
    | push v =>
      rw [hopen, stackStep_push_iff] at hstep
      rw [hstep.2]
      have hpush_en : isPushEvent H en.1 := isPushEvent_of_op hopen
      have hunpop : unpoppedPushesBelow H vis ord.toEquiv hn1 (n + 1) =
          unpoppedPushesBelow H vis ord.toEquiv hn n ++ [v] := by
        unfold unpoppedPushesBelow
        rw [List.finRange_succ_last, List.filterMap_append, List.filterMap_map]
        have hlast_unpop : ¬ ∃ k : Fin (n + 1),
            isPopEvent H (ord.toEquiv ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn1⟩).1 ∧
            vis (ord.toEquiv ⟨(Fin.last n).val,
                Nat.lt_of_lt_of_le (Fin.last n).isLt hn1⟩).1
              (ord.toEquiv ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn1⟩).1 := by
          rintro ⟨k, hkpop, hkvis⟩
          have hlt : L.lt en (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn1⟩) :=
            vis_implies_lt hvis hpush_en hkpop hkvis
          have hkn : n < k.val := (ord_lt_iff L ord ⟨n, hn1⟩ ⟨k.val, _⟩).mp hlt
          omega
        have hlast_val :
            unpoppedEntry H vis ord.toEquiv hn1 (n + 1) (Fin.last n) = some v :=
          unpoppedEntry_eq_some (Nat.lt_succ_self n) hopen hlast_unpop
        simp only [List.filterMap_cons, List.filterMap_nil, hlast_val]
        congr 1
        apply filterMap_congr_finRange
        intro l
        refine unpoppedEntry_congr_iff (by simp) (by simp [l.isLt, Nat.lt_succ_of_lt l.isLt]) ?_
        constructor
        · rintro ⟨k, hkpop, hkvis⟩
          refine Fin.lastCases ?_ (fun k' => ?_) k hkpop hkvis
          · intro hpop_en _
            exact (not_isPushEvent_and_isPopEvent H en.1 ⟨hpush_en, hpop_en⟩).elim
          · intro hpop' hvis'
            exact ⟨k', hpop', hvis'⟩
        · rintro ⟨k, hkpop, hkvis⟩
          exact ⟨k.castSucc, hkpop, hkvis⟩
      rw [hunpop, List.reverse_append, List.reverse_singleton, List.singleton_append]
    | pop =>
      have hpop_en : isPopEvent H en.1 := isPopEvent_of_op hopen
      rcases htot.return_completion en with ⟨r, hpost, _⟩
      cases r with
      | unit =>
        exact ((stackPostPredTotal_pop_unit_iff H D vis L hpop_en).mp hpost).elim
      | empty =>
        have hempty := (stackPostPredTotal_pop_empty_iff H D vis L hpop_en).mp hpost
        have hall_popped : ∀ l : Fin n,
            isPushEvent H (ord ⟨l.val, Nat.lt_of_lt_of_le l.isLt hn⟩).1 →
            ∃ k : Fin n,
              isPopEvent H (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩).1 ∧
              vis (ord ⟨l.val, Nat.lt_of_lt_of_le l.isLt hn⟩).1
                (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩).1 := by
          intro l hlpush
          have hlt : L.lt (ord ⟨l.val, Nat.lt_of_lt_of_le l.isLt hn⟩) en :=
            (ord_lt_iff L ord ⟨l.val, _⟩ ⟨n, hn1⟩).mpr l.isLt
          rcases hempty _ hlpush hlt with ⟨o₂, ho₂pop, ho₂vis, ho₂lt⟩
          let kN : Fin N := ord.symm o₂
          have hkN_eq : ord kN = o₂ := ord.apply_symm_apply o₂
          have hkn : kN.val < n := by
            rw [← hkN_eq] at ho₂lt
            exact (ord_lt_iff L ord kN ⟨n, hn1⟩).mp ho₂lt
          exact ⟨⟨kN.val, hkn⟩, by simpa [hkN_eq] using ho₂pop, by simpa [hkN_eq] using ho₂vis⟩
        have hUn_nil : unpoppedPushesBelow H vis ord.toEquiv hn n = [] := by
          unfold unpoppedPushesBelow
          rw [List.filterMap_eq_nil_iff]
          intro l _
          by_cases hlpush : isPushEvent H (ord ⟨l.val, Nat.lt_of_lt_of_le l.isLt hn⟩).1
          · exact unpoppedEntry_eq_none_of_popped (hall_popped l hlpush)
          · exact unpoppedEntry_eq_none_of_pop
              ((isPushEvent_or_isPopEvent H _).resolve_left hlpush)
        have hUn1_nil : unpoppedPushesBelow H vis ord.toEquiv hn1 (n + 1) = [] := by
          unfold unpoppedPushesBelow
          rw [List.filterMap_eq_nil_iff]
          intro l _
          refine Fin.lastCases ?_ (fun l' => ?_) l
          · exact unpoppedEntry_eq_none_of_pop hpop_en
          · by_cases hlpush : isPushEvent H (ord ⟨l'.val, Nat.lt_of_lt_of_le l'.isLt hn⟩).1
            · rcases hall_popped l' hlpush with ⟨k, hkpop, hkvis⟩
              exact unpoppedEntry_eq_none_of_popped ⟨k.castSucc, hkpop, hkvis⟩
            · exact unpoppedEntry_eq_none_of_pop
                ((isPushEvent_or_isPopEvent H _).resolve_left hlpush)
        rw [hUn_nil, List.reverse_nil, hopen, stackStep_pop_nil_iff] at hstep
        rw [hstep.2, hUn1_nil, List.reverse_nil]
      | val a =>
        rcases (stackPostPredTotal_pop_val_iff H D vis L hpop_en a).mp hpost with
          ⟨u, huop, huvis⟩
        have hupush : isPushEvent H u.1 := isPushEvent_of_op huop
        have hult : L.lt u en := vis_implies_lt hvis hupush hpop_en huvis
        let jN : Fin N := ord.symm u
        have hjN_eq : ord jN = u := ord.apply_symm_apply u
        have hjn : jN.val < n := by
          rw [← hjN_eq] at hult
          exact (ord_lt_iff L ord jN ⟨n, hn1⟩).mp hult
        let j : Fin n := ⟨jN.val, hjn⟩
        have hevj : ord ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩ = u := by
          simpa [j] using hjN_eq
        have hj_unpopped_n : ¬ ∃ k : Fin n,
            isPopEvent H (ord.toEquiv ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩).1 ∧
            vis (ord.toEquiv ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩).1
              (ord.toEquiv ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩).1 := by
          rintro ⟨k, hkpop, hkvis⟩
          have heq := htot.pop_uniqueness u
            (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩) en hupush hkpop hpop_en
            (by simpa [hevj] using hkvis) huvis
          have hkinj : (⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩ : Fin N) = ⟨n, hn1⟩ :=
            ord.injective heq
          have : k.val = n := congrArg Fin.val hkinj
          omega
        have hafter_j_popped : ∀ l : Fin n,
            isPushEvent H (ord.toEquiv ⟨l.val, Nat.lt_of_lt_of_le l.isLt hn⟩).1 →
            j < l →
            ∃ k : Fin n,
              isPopEvent H (ord.toEquiv ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩).1 ∧
              vis (ord.toEquiv ⟨l.val, Nat.lt_of_lt_of_le l.isLt hn⟩).1
                (ord.toEquiv ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩).1 := by
          intro l hlpush hjl
          have h1 : L.lt u (ord ⟨l.val, Nat.lt_of_lt_of_le l.isLt hn⟩) := by
            rw [← hevj]
            exact (ord_lt_iff L ord ⟨j.val, _⟩ ⟨l.val, _⟩).mpr hjl
          have h2 : L.lt (ord ⟨l.val, Nat.lt_of_lt_of_le l.isLt hn⟩) en :=
            (ord_lt_iff L ord ⟨l.val, _⟩ ⟨n, hn1⟩).mpr l.isLt
          rcases htot.lifo u _ en hupush hlpush hpop_en huvis h1 h2 with
            ⟨o₂, ho₂pop, ho₂vis, ho₂lt⟩
          let kN : Fin N := ord.symm o₂
          have hkN_eq : ord kN = o₂ := ord.apply_symm_apply o₂
          have hkn : kN.val < n := by
            rw [← hkN_eq] at ho₂lt
            exact (ord_lt_iff L ord kN ⟨n, hn1⟩).mp ho₂lt
          exact ⟨⟨kN.val, hkn⟩, by simpa [hkN_eq] using ho₂pop, by simpa [hkN_eq] using ho₂vis⟩
        have hUn_split :
            unpoppedPushesBelow H vis ord.toEquiv hn n =
              unpoppedPushesBelow H vis ord.toEquiv hn j.val ++ [a] :=
          unpoppedPushesBelow_split_at hn j a (by simpa [hevj] using huop)
            hj_unpopped_n hafter_j_popped
        have hUn1_eq :
            unpoppedPushesBelow H vis ord.toEquiv hn1 (n + 1) =
              unpoppedPushesBelow H vis ord.toEquiv hn j.val := by
          unfold unpoppedPushesBelow
          rw [List.finRange_succ_last, List.filterMap_append, List.filterMap_map]
          have hlast_none :
              unpoppedEntry H vis ord.toEquiv hn1 (n + 1) (Fin.last n) = none :=
            unpoppedEntry_eq_none_of_pop hpop_en
          simp only [List.filterMap_cons, List.filterMap_nil, hlast_none, List.append_nil]
          apply filterMap_congr_finRange
          intro l
          rcases lt_trichotomy l j with hlj | rfl | hjl
          · by_cases hlpush : isPushEvent H (ord ⟨l.val, Nat.lt_of_lt_of_le l.isLt hn⟩).1
            · refine unpoppedEntry_congr_iff (by simp)
                (by simp [hlj, Nat.lt_succ_of_lt l.isLt]) ?_
              constructor
              · rintro ⟨k, hkpop, hkvis⟩
                refine Fin.lastCases ?_ (fun k' => ?_) k hkpop hkvis
                · intro _ hvis_en
                  have heq := htot.push_uniqueness
                    (ord ⟨l.val, Nat.lt_of_lt_of_le l.isLt hn⟩) u en
                    hlpush hupush hpop_en hvis_en huvis
                  rw [← hevj] at heq
                  have hlinj : (⟨l.val, Nat.lt_of_lt_of_le l.isLt hn⟩ : Fin N) =
                      ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩ := ord.injective heq
                  have : l.val = j.val := congrArg (Fin.val : Fin N → ℕ) hlinj
                  omega
                · intro hpop' hvis'
                  exact ⟨k', hpop', hvis'⟩
              · rintro ⟨k, hkpop, hkvis⟩
                exact ⟨k.castSucc, hkpop, hkvis⟩
            · have hlpop := (isPushEvent_or_isPopEvent H _).resolve_left hlpush
              rw [Function.comp_apply,
                unpoppedEntry_eq_none_of_pop (l := l.castSucc) (by simpa using hlpop),
                unpoppedEntry_eq_none_of_pop hlpop]
          · rw [Function.comp_apply,
              unpoppedEntry_eq_none_of_popped
                ⟨Fin.last n, hpop_en, by simpa [hevj] using huvis⟩,
              unpoppedEntry_eq_none_of_not_lt (Nat.lt_irrefl j.val)]
          · have hnotlt : ¬ l.val < j.val := by
              have : j.val < l.val := hjl
              omega
            rw [Function.comp_apply, unpoppedEntry_eq_none_of_not_lt hnotlt]
            by_cases hlpush : isPushEvent H (ord ⟨l.val, Nat.lt_of_lt_of_le l.isLt hn⟩).1
            · rcases hafter_j_popped l hlpush hjl with ⟨k, hkpop, hkvis⟩
              exact unpoppedEntry_eq_none_of_popped ⟨k.castSucc, hkpop, hkvis⟩
            · exact unpoppedEntry_eq_none_of_pop
                ((isPushEvent_or_isPopEvent H _).resolve_left hlpush)
        rw [hUn_split, List.reverse_append, List.reverse_singleton, List.singleton_append,
          hopen, stackStep_pop_cons_iff] at hstep
        rw [hstep.2, hUn1_eq]

/-- Stack lemma, Part 1: if index `i : Fin n` is an unpopped push of value `v` in a matching
length-`n` prefix and every later push in the prefix is popped within the prefix, then the
resulting stack has `v` at its top followed by the reverse of `unpoppedPushesBelow` below `i`. -/
theorem stackLemma_active {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)}
    {D : Set Ev} {vis : Ev → Ev → Prop} {L : LinearOrder ↥D}
    (htot : StackTotalOrderProps H D vis L)
    (hvis : ∀ x y : ↥D, vis x.1 y.1 → L.le x y)
    {N : ℕ} (ord : @OrderIso (Fin N) ↥D _ L.toLE)
    {n : ℕ} (hn : n ≤ N) {P : ExecutionPath (stackSeqSpec Val) n}
    (hP : MatchesPrefix H ord.toEquiv hn P)
    {i : Fin n} {v : Val}
    (hi_push : H.op (ord ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩).1 = .push v)
    (hi_unpopped : ¬ ∃ k : Fin n,
      isPopEvent H (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩).1 ∧
      vis (ord ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩).1
        (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩).1)
    (hafter : ∀ k : Fin n,
      isPushEvent H (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩).1 →
      i < k →
      ∃ j : Fin n,
        isPopEvent H (ord ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩).1 ∧
        vis (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩).1
          (ord ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩).1) :
    P.states (Fin.last n) = v :: (unpoppedPushesBelow H vis ord.toEquiv hn i.val).reverse := by
  rw [stackLemma_state htot hvis ord hn P hP,
    unpoppedPushesBelow_split_at hn i v hi_push hi_unpopped hafter,
    List.reverse_append, List.reverse_singleton, List.singleton_append]

/-- Stack lemma, Part 2: if every push event in a matching length-`n` prefix is observed by some
pop event in that prefix, then the resulting stack is empty. -/
theorem stackLemma_empty {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)}
    {D : Set Ev} {vis : Ev → Ev → Prop} {L : LinearOrder ↥D}
    (htot : StackTotalOrderProps H D vis L)
    (hvis : ∀ x y : ↥D, vis x.1 y.1 → L.le x y)
    {N : ℕ} (ord : @OrderIso (Fin N) ↥D _ L.toLE)
    {n : ℕ} (hn : n ≤ N) {P : ExecutionPath (stackSeqSpec Val) n}
    (hP : MatchesPrefix H ord.toEquiv hn P)
    (hall : ∀ i : Fin n,
      isPushEvent H (ord ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩).1 →
      ∃ j : Fin n,
        isPopEvent H (ord ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩).1 ∧
        vis (ord ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩).1
          (ord ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩).1) :
    P.states (Fin.last n) = [] := by
  rw [stackLemma_state htot hvis ord hn P hP]
  have hnil : unpoppedPushesBelow H vis ord.toEquiv hn n = [] := by
    unfold unpoppedPushesBelow
    rw [List.filterMap_eq_nil_iff]
    intro l _
    by_cases hlpush : isPushEvent H (ord ⟨l.val, Nat.lt_of_lt_of_le l.isLt hn⟩).1
    · exact unpoppedEntry_eq_none_of_popped (hall l hlpush)
    · exact unpoppedEntry_eq_none_of_pop ((isPushEvent_or_isPopEvent H _).resolve_left hlpush)
  rw [hnil, List.reverse_nil]

/-- Path existence: under `StackTotalOrderProps` with `vis` contained in `L`, every prefix of
length `n ≤ N` admits a valid matching sequential stack execution path starting from `[]`. -/
theorem exists_matching_executionPath {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)}
    {D : Set Ev} {vis : Ev → Ev → Prop} {L : LinearOrder ↥D}
    (htot : StackTotalOrderProps H D vis L)
    (hvis : ∀ x y : ↥D, vis x.1 y.1 → L.le x y)
    {N : ℕ} (ord : @OrderIso (Fin N) ↥D _ L.toLE) :
    ∀ {n : ℕ} (hn : n ≤ N),
      ∃ P : ExecutionPath (stackSeqSpec Val) n, MatchesPrefix H ord.toEquiv hn P := by
  intro n
  induction n with
  | zero =>
    intro hn
    exact ⟨ExecutionPath.empty (stackSeqSpec Val),
      (MatchesPrefix_iff H ord.toEquiv hn _).mpr (fun i => Fin.elim0 i)⟩
  | succ n ih =>
    intro hn1
    have hn : n ≤ N := Nat.le_of_succ_le hn1
    rcases ih hn with ⟨P, hP⟩
    let xn : ↥D := ord ⟨n, hn1⟩
    rcases htot.return_completion xn with ⟨r, hpost, hterm⟩
    have hmatch_snoc : ∀ (o : StackOp Val) (out : StackOut Val) (s' : List Val)
        (hstep : (stackSeqSpec Val).step (P.states (Fin.last n)) o out s'),
        o = H.op xn.1 → (xn.1 ∈ H.terminatedSet → H.output xn.1 = some out) →
        MatchesPrefix H ord.toEquiv hn1 (P.snoc o out s' hstep) := by
      intro o out s' hstep hop hout
      rw [MatchesPrefix_iff]
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · refine ⟨by simpa using hop, ?_⟩
        intro w hw
        have hxn_eq :
            (ord.toEquiv ⟨(Fin.last n).val,
              Nat.lt_of_lt_of_le (Fin.last n).isLt hn1⟩).1 = xn.1 := rfl
        rw [hxn_eq] at hw
        have hterm_xn : xn.1 ∈ H.terminatedSet :=
          (H.mem_terminatedSet_iff_output_isSome xn.1).mpr (by rw [hw]; rfl)
        have hEq := (hout hterm_xn).symm.trans hw
        simpa using Option.some.inj hEq
      · simpa using (MatchesPrefix_iff H ord.toEquiv hn P).mp hP j
    cases hopen : H.op xn.1 with
    | push v =>
      have hr : r = .unit :=
        (stackPostPredTotal_push_iff H D vis L (isPushEvent_of_op hopen) r).mp hpost
      subst hr
      have hstep : (stackSeqSpec Val).step (P.states (Fin.last n)) (.push v) .unit
          (v :: P.states (Fin.last n)) := by
        rw [stackSeqSpec_step]
        exact StackStep.push v (P.states (Fin.last n))
      exact ⟨P.snoc (.push v) .unit (v :: P.states (Fin.last n)) hstep,
        hmatch_snoc _ _ _ hstep hopen.symm hterm⟩
    | pop =>
      have hpop_xn : isPopEvent H xn.1 := isPopEvent_of_op hopen
      cases r with
      | unit =>
        exact ((stackPostPredTotal_pop_unit_iff H D vis L hpop_xn).mp hpost).elim
      | empty =>
        have hempty := (stackPostPredTotal_pop_empty_iff H D vis L hpop_xn).mp hpost
        have hall : ∀ i : Fin n,
            isPushEvent H (ord ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩).1 →
            ∃ j : Fin n,
              isPopEvent H (ord ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩).1 ∧
              vis (ord ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩).1
                (ord ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩).1 := by
          intro i hipush
          have hlt : L.lt (ord ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩) xn :=
            (ord_lt_iff L ord ⟨i.val, _⟩ ⟨n, hn1⟩).mpr i.isLt
          rcases hempty _ hipush hlt with ⟨o₂, ho₂pop, ho₂vis, ho₂lt⟩
          let jN : Fin N := ord.symm o₂
          have hjN_eq : ord jN = o₂ := ord.apply_symm_apply o₂
          have hjn : jN.val < n := by
            rw [← hjN_eq] at ho₂lt
            exact (ord_lt_iff L ord jN ⟨n, hn1⟩).mp ho₂lt
          exact ⟨⟨jN.val, hjn⟩, by simpa [hjN_eq] using ho₂pop, by simpa [hjN_eq] using ho₂vis⟩
        have hSn_nil : P.states (Fin.last n) = [] := stackLemma_empty htot hvis ord hn hP hall
        have hstep : (stackSeqSpec Val).step (P.states (Fin.last n)) .pop .empty [] := by
          rw [stackSeqSpec_step, hSn_nil]
          exact StackStep.popEmpty
        exact ⟨P.snoc .pop .empty [] hstep, hmatch_snoc _ _ _ hstep hopen.symm hterm⟩
      | val a =>
        rcases (stackPostPredTotal_pop_val_iff H D vis L hpop_xn a).mp hpost with
          ⟨u, huop, huvis⟩
        have hupush : isPushEvent H u.1 := isPushEvent_of_op huop
        have hult : L.lt u xn := vis_implies_lt hvis hupush hpop_xn huvis
        let iN : Fin N := ord.symm u
        have hiN_eq : ord iN = u := ord.apply_symm_apply u
        have hin : iN.val < n := by
          rw [← hiN_eq] at hult
          exact (ord_lt_iff L ord iN ⟨n, hn1⟩).mp hult
        let i : Fin n := ⟨iN.val, hin⟩
        have hevi : ord ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩ = u := by
          simpa [i] using hiN_eq
        have hi_unpopped : ¬ ∃ k : Fin n,
            isPopEvent H (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩).1 ∧
            vis (ord ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩).1
              (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩).1 := by
          rintro ⟨k, hkpop, hkvis⟩
          rw [hevi] at hkvis
          have heq := htot.pop_uniqueness u
            (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩) xn hupush hkpop hpop_xn hkvis huvis
          have hkinj : (⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩ : Fin N) = ⟨n, hn1⟩ :=
            ord.injective heq
          have : k.val = n := congrArg Fin.val hkinj
          omega
        have hafter : ∀ k : Fin n,
            isPushEvent H (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩).1 →
            i < k →
            ∃ j : Fin n,
              isPopEvent H (ord ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩).1 ∧
              vis (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩).1
                (ord ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩).1 := by
          intro k hkpush hik
          have h1 : L.lt u (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩) := by
            rw [← hevi]
            exact (ord_lt_iff L ord ⟨i.val, _⟩ ⟨k.val, _⟩).mpr hik
          have h2 : L.lt (ord ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩) xn :=
            (ord_lt_iff L ord ⟨k.val, _⟩ ⟨n, hn1⟩).mpr k.isLt
          rcases htot.lifo u _ xn hupush hkpush hpop_xn huvis h1 h2 with
            ⟨o₂, ho₂pop, ho₂vis, ho₂lt⟩
          let jN : Fin N := ord.symm o₂
          have hjN_eq : ord jN = o₂ := ord.apply_symm_apply o₂
          have hjn : jN.val < n := by
            rw [← hjN_eq] at ho₂lt
            exact (ord_lt_iff L ord jN ⟨n, hn1⟩).mp ho₂lt
          exact ⟨⟨jN.val, hjn⟩, by simpa [hjN_eq] using ho₂pop, by simpa [hjN_eq] using ho₂vis⟩
        have hSn_cons : P.states (Fin.last n) =
            a :: (unpoppedPushesBelow H vis ord.toEquiv hn i.val).reverse :=
          stackLemma_active htot hvis ord hn hP (by simpa [hevi] using huop) hi_unpopped hafter
        let tail := (unpoppedPushesBelow H vis ord.toEquiv hn i.val).reverse
        have hstep : (stackSeqSpec Val).step (P.states (Fin.last n)) .pop (.val a) tail := by
          rw [stackSeqSpec_step, hSn_cons]
          exact StackStep.popVal a tail
        exact ⟨P.snoc .pop (.val a) tail hstep, hmatch_snoc _ _ _ hstep hopen.symm hterm⟩

/-- Any linear order `L` on a finite subset `↥D` extending `vis` and satisfying
`StackTotalOrderProps` is sequentially sound with respect to `stackSeqSpec Val`. -/
theorem sequentiallySound_of_stackTotalOrderProps {Ev : Type u} {Val : Type v}
    {H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)}
    {D : Set Ev} [Fintype ↥D] {vis : Ev → Ev → Prop} (L : LinearOrder ↥D)
    (hvis : ∀ x y : ↥D, vis x.1 y.1 → L.le x y)
    (htot : StackTotalOrderProps H D vis L) :
    SequentiallySound (stackSeqSpec Val) H L :=
  (SequentiallySound_iff (stackSeqSpec Val) H L).mpr
    (exists_matching_executionPath htot hvis (@Fintype.orderIsoFinOfCardEq ↥D L _ _ rfl) le_rfl)

/-! ### Main linearizability theorems and non-vacuity witness -/

/-- Any finite concurrent stack history admitting visibility and separation relations satisfying
`StackVisAxioms` is linearizable with respect to `stackSeqSpec Val`. -/
theorem historyLinearizable_of_stackVisAxioms {Ev : Type u} {Val : Type v}
    (H : ConcurrentHistory Ev (StackOp Val) (StackOut Val)) [Finite Ev]
    (hax : ∃ vis sep, StackVisAxioms H vis sep) :
    HistoryLinearizable (stackSeqSpec Val) H := by
  rcases hax with ⟨vis, sep, hvis⟩
  rw [StackVisAxioms_iff] at hvis
  rcases exists_linearOrder_stackTotalOrderProps hvis with ⟨L, hrb, hC, htot⟩
  rw [HistoryLinearizable_iff]
  refine ⟨constraintRel vis sep, L, hrb, hC, ?_⟩
  let _ : Fintype ↥(H.closedSet (constraintRel vis sep)) := Fintype.ofFinite _
  exact sequentiallySound_of_stackTotalOrderProps L
    (fun x y h => hC x y ((constraintRel_iff vis sep x.1 y.1).mpr (Or.inl h))) htot

/-- Any concurrent stack implementation whose executions admit visibility and separation
relations satisfying `StackVisAxioms` is linearizable with respect to `stackSeqSpec Val`. -/
theorem stackLinearizable_of_stackVisAxioms {Val : Type v}
    (D : ConcurrentImpl.{u, u'} (StackOp Val) (StackOut Val))
    (hax : ∀ exec, ∃ vis sep, StackVisAxioms (D.history exec) vis sep) :
    D.IsLinearizable (stackSeqSpec Val) := by
  rw [ConcurrentImpl.IsLinearizable_iff]
  intro exec
  have : Finite (D.Ev exec) := D.finiteEv exec
  exact historyLinearizable_of_stackVisAxioms (D.history exec) (hax exec)

/-- Unconditional non-vacuity witness: for every value `v : Val`, there exists a non-degenerate
concurrent stack implementation whose histories satisfy `StackVisAxioms` and which is
therefore linearizable with respect to `stackSeqSpec Val`. -/
theorem exists_stackLinearizable_of_visAxioms_witness {Val : Type u} (v : Val) :
    ∃ (D : ConcurrentImpl.{0, 0} (StackOp Val) (StackOut Val)),
      (∀ exec, ∃ vis sep, StackVisAxioms (D.history exec) vis sep) ∧
      D.IsLinearizable (stackSeqSpec Val) := by
  rcases exists_stackVisAxioms_witness v with ⟨H, vis, sep, _, hax⟩
  let D : ConcurrentImpl.{0, 0} (StackOp Val) (StackOut Val) :=
    { Exec := PUnit
      Ev := fun _ => Fin 3
      finiteEv := fun _ => inferInstance
      history := fun _ => H }
  have hD : ∀ exec, ∃ vis' sep', StackVisAxioms (D.history exec) vis' sep' :=
    fun _ => ⟨vis, sep, hax⟩
  exact ⟨D, hD, stackLinearizable_of_stackVisAxioms D hD⟩

end Distributed.Stack
