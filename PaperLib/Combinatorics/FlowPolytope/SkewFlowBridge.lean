module

public import PaperLib.Combinatorics.FlowPolytope.SkewChains

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strongly Planar Duals and Order–Flow Equivalence for Skew Young Diagrams

Completes the planar Hasse dual construction `YoungDiagram.skewPlanarHasseDual` for every skew
Young diagram poset `YoungDiagram.SkewCell inner outer` (`inner ≤ outer`), proving
`Order.IsStronglyPlanar (SkewCell inner outer)`, instantiating the Mészáros–Morales–Striker
integral equivalence between `Order.orderPolytope (SkewCell inner outer)` and the unit-flow
polytope of its truncated dual, and providing concrete nontrivial witnesses including the
`4 × 5` skew shape `(4, 2, 2) / (3, 1)`.

## Main declarations

- **Skew planar Hasse duals and integral equivalence**:
  `YoungDiagram.skewPlanarHasseDual`, `YoungDiagram.isStronglyPlanar_skewCell`,
  `YoungDiagram.isIntegralEquiv_skewCell_flow`,
  `YoungDiagram.integrallyEquivalent_skewCell_flow`.
- **Concrete witnesses**:
  `YoungDiagram.skewPlanarHasseDual_twoTwo_bot`,
  `YoungDiagram.skewPlanarHasseDual_fourTwoTwo_threeOne`.
-/

@[expose] public section

open Finset

namespace YoungDiagram

open PaperLib.YoungDiagram

/-! ### 1. Face-Endpoint Coincidence and `PlanarHasseDual` Assembly -/

section SkewDualAssembly

private lemma skewTraceOut_top_eq_traceIn_top {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) {w : ℕ × ℕ}
    (hw : w ∈ skewFaceCells inner outer) :
    (skewTraceOutFrom inner outer true w).2 =
      (skewTraceInFrom inner outer true (skewFaceInStart hne hw)).2 := by
  have hw_mem : w ∈ outer.cells \ inner.cells := ((mem_skewFaceCells_iff hne).mp hw).1
  have hst := skewFaceInStart_spec hne hw
  set v := skewFaceInStart hne hw
  have hv_mem := hst.1
  have hv_dst := hst.2.1
  have hout_stop : ∀ (n : ℕ) (c : ℕ × ℕ) (hc : c ∈ outer.cells \ inner.cells),
      outer.colLen 0 + outer.rowLen 0 - (c.1 + c.2) = n →
      ((skewTraceOutFrom inner outer true c).2 = ⊤) ∨
      ∃ (i j : ℕ) (hup : (i, j + 1) ∈ outer.cells \ inner.cells)
        (hleft : (i + 1, j) ∈ outer.cells \ inner.cells)
        (hbr : (i + 1, j + 1) ∈ outer.cells \ inner.cells),
        (skewTraceOutFrom inner outer true c).2 = Order.toBounded ⟨(i + 1, j + 1), hbr⟩ ∧
        skewSrcRoot hne (i, j + 1) = skewSrcRoot hne c := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro c hc hn
      rcases c with ⟨i, j⟩
      rw [skewTraceOutFrom_def, dite_eq_left hc]
      by_cases hdown : (i + 1, j) ∈ outer.cells \ inner.cells
      · rw [dite_eq_left hdown]
        by_cases hstop : true = true ∧ 0 < j ∧ (i + 1, j - 1) ∈ outer.cells \ inner.cells
        · rw [ite_eq_left hstop]
          right
          have hc' : (i, j - 1 + 1) ∈ outer.cells \ inner.cells := by
            rw [Nat.sub_add_cancel hstop.2.1]; exact hc
          have hdown' : (i + 1, j - 1 + 1) ∈ outer.cells \ inner.cells := by
            rw [Nat.sub_add_cancel hstop.2.1]; exact hdown
          refine ⟨i, j - 1, hc', hstop.2.2, hdown', ?_, ?_⟩
          · dsimp only
            exact congrArg Order.toBounded (Subtype.ext (Prod.ext rfl
              (Nat.sub_add_cancel hstop.2.1).symm))
          · rw [Nat.sub_add_cancel hstop.2.1]
        · rw [ite_eq_right hstop]
          have hnoleft : j = 0 ∨ (i + 1, j - 1) ∉ outer.cells \ inner.cells := by
            by_cases hj0 : j = 0
            · exact Or.inl hj0
            · exact Or.inr fun hl ↦ hstop ⟨rfl, Nat.pos_of_ne_zero hj0, hl⟩
          have hsum := skewCell_sum_lt hdown
          rcases ih (outer.colLen 0 + outer.rowLen 0 - ((i + 1) + j))
              (by dsimp at hn; omega) (i + 1, j) hdown rfl with htop | hjoin
          · exact Or.inl htop
          · rcases hjoin with ⟨i', j', hup', hleft', hbr', hres_eq, hsrc_eq⟩
            exact Or.inr ⟨i', j', hup', hleft', hbr', hres_eq,
              hsrc_eq.trans (skewSrcRoot_step_down hne hc hdown hnoleft)⟩
      · rw [dite_eq_right hdown]
        by_cases hright : (i, j + 1) ∈ outer.cells \ inner.cells
        · rw [dite_eq_left hright]
          have hsum := skewCell_sum_lt hright
          rcases ih (outer.colLen 0 + outer.rowLen 0 - (i + (j + 1)))
              (by dsimp at hn; omega) (i, j + 1) hright rfl with htop | hjoin
          · exact Or.inl htop
          · rcases hjoin with ⟨i', j', hup', hleft', hbr', hres_eq, hsrc_eq⟩
            exact Or.inr ⟨i', j', hup', hleft', hbr', hres_eq,
              hsrc_eq.trans (skewSrcRoot_step_right hne hc hright hdown)⟩
        · rw [dite_eq_right hright]; exact Or.inl rfl
  have hin_stop : ∀ (n : ℕ) (c : ℕ × ℕ) (hc : c ∈ outer.cells \ inner.cells),
      outer.colLen 0 + outer.rowLen 0 - (c.1 + c.2) = n →
      ((skewTraceInFrom inner outer true c).2 = ⊤) ∨
      ∃ (i j : ℕ) (hup : (i, j + 1) ∈ outer.cells \ inner.cells)
        (hleft : (i + 1, j) ∈ outer.cells \ inner.cells)
        (hbr : (i + 1, j + 1) ∈ outer.cells \ inner.cells),
        (skewTraceInFrom inner outer true c).2 = Order.toBounded ⟨(i + 1, j + 1), hbr⟩ ∧
        skewDstRoot inner outer (i + 1, j) = skewDstRoot inner outer c := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro c hc hn
      rcases c with ⟨i, j⟩
      rw [skewTraceInFrom_def, dite_eq_left hc]
      by_cases hright : (i, j + 1) ∈ outer.cells \ inner.cells
      · rw [dite_eq_left hright]
        by_cases hstop : true = true ∧ 0 < i ∧ (i - 1, j + 1) ∈ outer.cells \ inner.cells
        · rw [ite_eq_left hstop]
          right
          have hc' : (i - 1 + 1, j) ∈ outer.cells \ inner.cells := by
            rw [Nat.sub_add_cancel hstop.2.1]; exact hc
          have hright' : (i - 1 + 1, j + 1) ∈ outer.cells \ inner.cells := by
            rw [Nat.sub_add_cancel hstop.2.1]; exact hright
          refine ⟨i - 1, j, hstop.2.2, hc', hright', ?_, ?_⟩
          · dsimp only
            exact congrArg Order.toBounded (Subtype.ext (Prod.ext
              (Nat.sub_add_cancel hstop.2.1).symm rfl))
          · rw [Nat.sub_add_cancel hstop.2.1]
        · rw [ite_eq_right hstop]
          have hnoup : i = 0 ∨ (i - 1, j + 1) ∉ outer.cells \ inner.cells := by
            by_cases hi0 : i = 0
            · exact Or.inl hi0
            · exact Or.inr fun hu ↦ hstop ⟨rfl, Nat.pos_of_ne_zero hi0, hu⟩
          have hsum := skewCell_sum_lt hright
          rcases ih (outer.colLen 0 + outer.rowLen 0 - (i + (j + 1)))
              (by dsimp at hn; omega) (i, j + 1) hright rfl with htop | hjoin
          · exact Or.inl htop
          · rcases hjoin with ⟨i', j', hup', hleft', hbr', hres_eq, hdst_eq⟩
            exact Or.inr ⟨i', j', hup', hleft', hbr', hres_eq,
              hdst_eq.trans (skewDstRoot_step_right hc hright hnoup)⟩
      · rw [dite_eq_right hright]
        by_cases hdown : (i + 1, j) ∈ outer.cells \ inner.cells
        · rw [dite_eq_left hdown]
          have hsum := skewCell_sum_lt hdown
          rcases ih (outer.colLen 0 + outer.rowLen 0 - ((i + 1) + j))
              (by dsimp at hn; omega) (i + 1, j) hdown rfl with htop | hjoin
          · exact Or.inl htop
          · rcases hjoin with ⟨i', j', hup', hleft', hbr', hres_eq, hdst_eq⟩
            exact Or.inr ⟨i', j', hup', hleft', hbr', hres_eq,
              hdst_eq.trans (skewDstRoot_step_down hc hdown hright)⟩
        · rw [dite_eq_right hdown]; exact Or.inl rfl
  have hin_last_of_mem : ∀ (n : ℕ) (c : ℕ × ℕ) (hc : c ∈ outer.cells \ inner.cells),
      outer.colLen 0 + outer.rowLen 0 - (c.1 + c.2) = n →
      ∀ (i j : ℕ) (hup : (i, j + 1) ∈ outer.cells \ inner.cells)
        (hleft : (i + 1, j) ∈ outer.cells \ inner.cells)
        (hbr : (i + 1, j + 1) ∈ outer.cells \ inner.cells),
        (⟨(Order.toBounded ⟨(i + 1, j), hleft⟩, Order.toBounded ⟨(i + 1, j + 1), hbr⟩),
          covBy_skewCell_right hleft hbr⟩ : Order.HasseEdge (SkewCell inner outer)) ∈
          (skewTraceInFrom inner outer true c).1 →
        (skewTraceInFrom inner outer true c).2 = Order.toBounded ⟨(i + 1, j + 1), hbr⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro c hc hn i j hup hleft hbr he
      rcases c with ⟨a, b⟩
      rw [skewTraceInFrom_def, dite_eq_left hc] at he ⊢
      by_cases hright : (a, b + 1) ∈ outer.cells \ inner.cells
      · rw [dite_eq_left hright] at he ⊢
        by_cases hstop : true = true ∧ 0 < a ∧ (a - 1, b + 1) ∈ outer.cells \ inner.cells
        · rw [ite_eq_left hstop, List.mem_singleton] at he
          rw [ite_eq_left hstop]
          exact (congrArg Order.HasseEdge.top he).symm
        · rw [ite_eq_right hstop, List.mem_cons] at he
          rw [ite_eq_right hstop]
          rcases he with he_head | he_tail
          · exfalso
            have he_eq := congrArg Order.HasseEdge.top he_head
            have hab : a = i + 1 ∧ b + 1 = j + 1 := by
              have h1 := congrArg (fun u : SkewCell inner outer ↦ u.1)
                (Option.some.inj (Option.some.inj he_eq))
              simpa using h1.symm
            apply hstop
            refine ⟨rfl, by omega, ?_⟩
            rw [hab.1, hab.2]; simpa using hup
          · have hsum := skewCell_sum_lt hright
            exact ih (outer.colLen 0 + outer.rowLen 0 - (a + (b + 1)))
              (by dsimp at hn; omega) (a, b + 1) hright rfl i j hup hleft hbr he_tail
      · rw [dite_eq_right hright] at he ⊢
        by_cases hdown : (a + 1, b) ∈ outer.cells \ inner.cells
        · rw [dite_eq_left hdown, List.mem_cons] at he
          rw [dite_eq_left hdown]
          rcases he with he_head | he_tail
          · exfalso
            have he_bot := congrArg Order.HasseEdge.bot he_head
            have he_top := congrArg Order.HasseEdge.top he_head
            have h1 := congrArg (fun u : SkewCell inner outer ↦ u.1)
              (Option.some.inj (Option.some.inj he_bot))
            have h2 := congrArg (fun u : SkewCell inner outer ↦ u.1)
              (Option.some.inj (Option.some.inj he_top))
            simp only [Prod.mk.injEq] at h1 h2; omega
          · have hsum := skewCell_sum_lt hdown
            exact ih (outer.colLen 0 + outer.rowLen 0 - ((a + 1) + b))
              (by dsimp at hn; omega) (a + 1, b) hdown rfl i j hup hleft hbr he_tail
        · rw [dite_eq_right hdown, List.mem_singleton] at he
          have he_top := congrArg Order.HasseEdge.top he
          exact False.elim (Order.toBounded_ne_top _ he_top)
  have hout_last_of_mem : ∀ (n : ℕ) (c : ℕ × ℕ) (hc : c ∈ outer.cells \ inner.cells),
      outer.colLen 0 + outer.rowLen 0 - (c.1 + c.2) = n →
      ∀ (i j : ℕ) (hup : (i, j + 1) ∈ outer.cells \ inner.cells)
        (hleft : (i + 1, j) ∈ outer.cells \ inner.cells)
        (hbr : (i + 1, j + 1) ∈ outer.cells \ inner.cells),
        (⟨(Order.toBounded ⟨(i, j + 1), hup⟩, Order.toBounded ⟨(i + 1, j + 1), hbr⟩),
          covBy_skewCell_down hup hbr⟩ : Order.HasseEdge (SkewCell inner outer)) ∈
          (skewTraceOutFrom inner outer true c).1 →
        (skewTraceOutFrom inner outer true c).2 = Order.toBounded ⟨(i + 1, j + 1), hbr⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro c hc hn i j hup hleft hbr he
      rcases c with ⟨a, b⟩
      rw [skewTraceOutFrom_def, dite_eq_left hc] at he ⊢
      by_cases hdown : (a + 1, b) ∈ outer.cells \ inner.cells
      · rw [dite_eq_left hdown] at he ⊢
        by_cases hstop : true = true ∧ 0 < b ∧ (a + 1, b - 1) ∈ outer.cells \ inner.cells
        · rw [ite_eq_left hstop, List.mem_singleton] at he
          rw [ite_eq_left hstop]
          exact (congrArg Order.HasseEdge.top he).symm
        · rw [ite_eq_right hstop, List.mem_cons] at he
          rw [ite_eq_right hstop]
          rcases he with he_head | he_tail
          · exfalso
            have he_eq := congrArg Order.HasseEdge.top he_head
            have hab : a + 1 = i + 1 ∧ b = j + 1 := by
              have h1 := congrArg (fun u : SkewCell inner outer ↦ u.1)
                (Option.some.inj (Option.some.inj he_eq))
              simpa using h1.symm
            apply hstop
            refine ⟨rfl, by omega, ?_⟩
            rw [hab.1, hab.2]; simpa using hleft
          · have hsum := skewCell_sum_lt hdown
            exact ih (outer.colLen 0 + outer.rowLen 0 - ((a + 1) + b))
              (by dsimp at hn; omega) (a + 1, b) hdown rfl i j hup hleft hbr he_tail
      · rw [dite_eq_right hdown] at he ⊢
        by_cases hright : (a, b + 1) ∈ outer.cells \ inner.cells
        · rw [dite_eq_left hright, List.mem_cons] at he
          rw [dite_eq_left hright]
          rcases he with he_head | he_tail
          · exfalso
            have he_bot := congrArg Order.HasseEdge.bot he_head
            have he_top := congrArg Order.HasseEdge.top he_head
            have h1 := congrArg (fun u : SkewCell inner outer ↦ u.1)
              (Option.some.inj (Option.some.inj he_bot))
            have h2 := congrArg (fun u : SkewCell inner outer ↦ u.1)
              (Option.some.inj (Option.some.inj he_top))
            simp only [Prod.mk.injEq] at h1 h2; omega
          · have hsum := skewCell_sum_lt hright
            exact ih (outer.colLen 0 + outer.rowLen 0 - (a + (b + 1)))
              (by dsimp at hn; omega) (a, b + 1) hright rfl i j hup hleft hbr he_tail
        · rw [dite_eq_right hright, List.mem_singleton] at he
          have he_top := congrArg Order.HasseEdge.top he
          exact False.elim (Order.toBounded_ne_top _ he_top)
  rcases hout_stop _ w hw_mem rfl with hout_top | ⟨i, j, hup, hleft, hbr, hout_eq, hsrc_eq⟩
  · rcases hin_stop _ v hv_mem rfl with hin_top | ⟨i, j, hup, hleft, hbr, _, hdst_eq⟩
    · rw [hout_top, hin_top]
    · exfalso
      obtain ⟨w', _, _, _, hsrc_w', hdst_w'⟩ := skewSrcRoot_eq_dstRoot_of_corner hne hup hleft hbr
      have hsame_w : w' = w := Option.some.inj (hdst_w'.symm.trans (hdst_eq.trans hv_dst))
      subst hsame_w
      have hsrc_up : skewSrcRoot hne (i, j + 1) = some w' := hsrc_w'
      let e_down : Order.HasseEdge (SkewCell inner outer) :=
        ⟨(Order.toBounded ⟨(i, j + 1), hup⟩, Order.toBounded ⟨(i + 1, j + 1), hbr⟩),
          covBy_skewCell_down hup hbr⟩
      have he_mem : e_down ∈ (skewTraceOutFrom inner outer true w').1 := by
        refine (skewTraceOutFrom_mem_iff hne true w' hw_mem (Or.inr ⟨rfl, hw⟩)).mpr ⟨?_, ?_⟩
        · have hnotR : ¬ ((j + 1 : ℕ) = j + 1 + 1 ∧
              ((i, j + 1).1 + 1, (i, j + 1).2) ∈ outer.cells \ inner.cells) := fun h ↦ by omega
          change skewEdgeSrc hne e_down = skewOptToSrcIdx (some w')
          rw [skewEdgeSrc_cell, dite_eq_right hnotR, hsrc_up]
        · intro heq
          have h1 := congrArg (fun x ↦ match x with | some (some u) => u.1.1 | _ => 0) heq
          have hle := skewSrcRoot_mem_faceCells hne hsrc_up
          change i + 1 = w'.1 at h1
          omega
      have hout_eq' := hout_last_of_mem _ w' hw_mem rfl i j hup hleft hbr he_mem
      rw [hout_top] at hout_eq'
      cases hout_eq'
  · rw [hout_eq]
    obtain ⟨w', _, _, _, hsrc_w', hdst_w'⟩ := skewSrcRoot_eq_dstRoot_of_corner hne hup hleft hbr
    have hsame_w : w' = w := Option.some.inj
      (hsrc_w'.symm.trans (hsrc_eq.trans (skewSrcRoot_eq_self_of_mem_faceCells hne hw)))
    subst hsame_w
    let e_right : Order.HasseEdge (SkewCell inner outer) :=
      ⟨(Order.toBounded ⟨(i + 1, j), hleft⟩, Order.toBounded ⟨(i + 1, j + 1), hbr⟩),
        covBy_skewCell_right hleft hbr⟩
    have he_mem : e_right ∈ (skewTraceInFrom inner outer true v).1 := by
      refine (skewTraceInFrom_mem_iff hne true v hv_mem (Or.inr ⟨rfl, w', hw, rfl⟩)).mpr ⟨?_, ?_⟩
      · have hnotD : ¬ ((i + 1 : ℕ) = (i + 1) + 1 ∧
            ((i + 1, j).1, (i + 1, j).2 + 1) ∈ outer.cells \ inner.cells) := fun h ↦ by omega
        change skewEdgeDst hne e_right = skewOptToDstIdx (skewDstRoot inner outer v)
        rw [skewEdgeDst_cell, dite_eq_right hnotD, hdst_w', hv_dst]
      · intro heq
        have h2 := congrArg (fun x ↦ match x with | some (some u) => u.1.2 | _ => 0) heq
        have hlt := skewDstRoot_spec hne hleft hdst_w'
        have hst_bd : v.2 < w'.2 := by
          by_cases hwm : w' ∈ skewMinCells inner outer
          · exact (hst.2.2.1 hwm).2.1
          · rw [(hst.2.2.2 hwm).1]; omega
        change j + 1 = v.2 at h2
        dsimp only at hlt
        omega
    exact (hin_last_of_mem _ v hv_mem rfl i j hup hleft hbr he_mem).symm

private lemma skewTraceOutFrom_internal_prop {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) {w : ℕ × ℕ} :
    ∀ (n : ℕ) (c : ℕ × ℕ) (_hc : c ∈ outer.cells \ inner.cells),
      outer.colLen 0 + outer.rowLen 0 - (c.1 + c.2) = n →
      w.2 ≤ c.2 →
      skewSrcRoot hne c = some w →
      ∀ e ∈ (skewTraceOutFrom inner outer true c).1,
        e.top ≠ (skewTraceOutFrom inner outer true c).2 →
        ∃ u : SkewCell inner outer, e.top = Order.toBounded u ∧
          skewSrcRoot hne u.1 = some w ∧
          w.2 ≤ u.1.2 ∧
          (0 < u.1.2 → (u.1.1, u.1.2 - 1) ∈ outer.cells \ inner.cells → w.2 < u.1.2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c hc hn hcol_le hsrc e he_mem he_top
    rcases c with ⟨i, j⟩
    rw [skewTraceOutFrom_def, dite_eq_left hc] at he_mem he_top
    by_cases hdown : (i + 1, j) ∈ outer.cells \ inner.cells
    · rw [dite_eq_left hdown] at he_mem he_top
      by_cases hstop : true = true ∧ 0 < j ∧ (i + 1, j - 1) ∈ outer.cells \ inner.cells
      · rw [ite_eq_left hstop, List.mem_singleton] at he_mem
        rw [ite_eq_left hstop] at he_top
        exact absurd (congrArg Order.HasseEdge.top he_mem) he_top
      · rw [ite_eq_right hstop, List.mem_cons] at he_mem
        rw [ite_eq_right hstop] at he_top
        have hnoleft : j = 0 ∨ (i + 1, j - 1) ∉ outer.cells \ inner.cells := by
          by_cases hj0 : j = 0
          · exact Or.inl hj0
          · exact Or.inr fun hl ↦ hstop ⟨rfl, Nat.pos_of_ne_zero hj0, hl⟩
        have hsrc' : skewSrcRoot hne (i + 1, j) = some w :=
          (skewSrcRoot_step_down hne hc hdown hnoleft).trans hsrc
        rcases he_mem with rfl | he_tail
        · exact ⟨⟨(i + 1, j), hdown⟩, rfl, hsrc', hcol_le, fun hj0 hl ↦
            False.elim (hnoleft.elim (fun h0 ↦ absurd h0 hj0.ne') (· hl))⟩
        · have hsum := skewCell_sum_lt hdown
          exact ih (outer.colLen 0 + outer.rowLen 0 - ((i + 1) + j))
            (by dsimp at hn; omega) (i + 1, j) hdown rfl hcol_le hsrc' e he_tail he_top
    · rw [dite_eq_right hdown] at he_mem he_top
      by_cases hright : (i, j + 1) ∈ outer.cells \ inner.cells
      · rw [dite_eq_left hright, List.mem_cons] at he_mem
        rw [dite_eq_left hright] at he_top
        have hsrc' : skewSrcRoot hne (i, j + 1) = some w :=
          (skewSrcRoot_step_right hne hc hright hdown).trans hsrc
        rcases he_mem with rfl | he_tail
        · refine ⟨⟨(i, j + 1), hright⟩, rfl, hsrc', ?_, fun _ _ ↦ ?_⟩ <;>
            · dsimp at hcol_le ⊢; omega
        · have hsum := skewCell_sum_lt hright
          exact ih (outer.colLen 0 + outer.rowLen 0 - (i + (j + 1)))
            (by dsimp at hn; omega) (i, j + 1) hright rfl (by dsimp at hcol_le ⊢; omega)
            hsrc' e he_tail he_top
      · rw [dite_eq_right hright, List.mem_singleton] at he_mem
        rw [dite_eq_right hright] at he_top
        exact absurd (congrArg Order.HasseEdge.top he_mem) he_top

/-- Lower boundary vertex `faceBot k` of the `k`-th interior face. -/
noncomputable def skewFaceBot {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) (k : Fin (skewFaceCells inner outer).card) :
    WithTop (WithBot (SkewCell inner outer)) :=
  let w := skewFaceCellOfIdx inner outer k
  if hwm : w ∈ skewMinCells inner outer then ⊥
  else Order.toBounded ⟨(w.1, w.2 - 1), by
    have hw := (skewFaceCellOfIdx_spec inner outer k).1
    rcases ((mem_skewFaceCells_iff hne).mp hw).2 with ⟨hm, _⟩ | ⟨_, hl, _⟩
    · exact absurd hm hwm
    · exact hl⟩

/-- Evaluation of `skewFaceBot` when `skewFaceCellOfIdx inner outer k ∈ skewMinCells`. -/
@[simp]
theorem skewFaceBot_of_mem_min {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) {k : Fin (skewFaceCells inner outer).card}
    (hwm : skewFaceCellOfIdx inner outer k ∈ skewMinCells inner outer) :
    skewFaceBot hne k = ⊥ :=
  dite_eq_left hwm

/-- Evaluation of `skewFaceBot` when `skewFaceCellOfIdx inner outer k ∉ skewMinCells`. -/
@[simp]
theorem skewFaceBot_of_not_mem_min {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) {k : Fin (skewFaceCells inner outer).card}
    (hwm : skewFaceCellOfIdx inner outer k ∉ skewMinCells inner outer)
    (hl : ((skewFaceCellOfIdx inner outer k).1,
      (skewFaceCellOfIdx inner outer k).2 - 1) ∈ outer.cells \ inner.cells) :
    skewFaceBot hne k = Order.toBounded
      ⟨((skewFaceCellOfIdx inner outer k).1, (skewFaceCellOfIdx inner outer k).2 - 1), hl⟩ :=
  dite_eq_right hwm

/-- Initial edge of `inChain k` leaving `faceBot k`. -/
noncomputable def skewInHeadEdge {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) (k : Fin (skewFaceCells inner outer).card) :
    Order.HasseEdge (SkewCell inner outer) :=
  let w := skewFaceCellOfIdx inner outer k
  have hw := (skewFaceCellOfIdx_spec inner outer k).1
  let v := skewFaceInStart hne hw
  have hv := skewFaceInStart_spec hne hw
  ⟨(skewFaceBot hne k, Order.toBounded ⟨v, hv.1⟩), by
    by_cases hwm : w ∈ skewMinCells inner outer
    · rw [skewFaceBot_of_mem_min hne hwm]
      exact covBy_bot_skewCell (hv.2.2.1 hwm).1
    · have hst := hv.2.2.2 hwm
      rw [skewFaceBot_of_not_mem_min hne hwm hst.2.2.1]
      refine (skewCell_covBy_iff _ _).mpr
        (Or.inr (Or.inr (Or.inr ⟨⟨(w.1, w.2 - 1), hst.2.2.1⟩, ⟨v, hv.1⟩, rfl, rfl,
          Or.inl ⟨by dsimp; rw [show v = (w.1 + 1, w.2 - 1) from hst.1],
                  by dsimp; rw [show v = (w.1 + 1, w.2 - 1) from hst.1]⟩⟩)))⟩

/-- Initial edge of `outChain k` leaving `faceBot k`. -/
noncomputable def skewOutHeadEdge {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) (k : Fin (skewFaceCells inner outer).card) :
    Order.HasseEdge (SkewCell inner outer) :=
  let w := skewFaceCellOfIdx inner outer k
  have hw := (skewFaceCellOfIdx_spec inner outer k).1
  have hw_mem := ((mem_skewFaceCells_iff hne).mp hw).1
  ⟨(skewFaceBot hne k, Order.toBounded ⟨w, hw_mem⟩), by
    by_cases hwm : w ∈ skewMinCells inner outer
    · rw [skewFaceBot_of_mem_min hne hwm]
      exact covBy_bot_skewCell hwm
    · rcases ((mem_skewFaceCells_iff hne).mp hw).2 with ⟨hm, _⟩ | ⟨hj, hl, _⟩
      · exact absurd hm hwm
      · rw [skewFaceBot_of_not_mem_min hne hwm hl]
        refine (skewCell_covBy_iff _ _).mpr
          (Or.inr (Or.inr (Or.inr ⟨⟨(w.1, w.2 - 1), hl⟩, ⟨w, hw_mem⟩, rfl, rfl,
            Or.inr ⟨rfl, (Nat.sub_add_cancel hj).symm⟩⟩)))⟩

private lemma skew_fresh_internal {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty)
    (k : Fin (skewFaceCells inner outer).card)
    (e : Order.HasseEdge (SkewCell inner outer))
    (hw : skewFaceCellOfIdx inner outer k ∈ skewFaceCells inner outer)
    (he_mem : e ∈ skewOutHeadEdge hne k ::
      (skewTraceOutFrom inner outer true (skewFaceCellOfIdx inner outer k)).1)
    (he_top : e.top ≠ (skewTraceOutFrom inner outer true (skewFaceCellOfIdx inner outer k)).2)
    (f : Order.HasseEdge (SkewCell inner outer))
    (hf_src : skewEdgeSrc hne f < k.succ.castSucc) :
    f.bot ≠ e.top ∧ f.top ≠ e.top := by
  set w := skewFaceCellOfIdx inner outer k
  have hw_mem := ((mem_skewFaceCells_iff hne).mp hw).1
  have hu : ∃ u : SkewCell inner outer, e.top = Order.toBounded u ∧
      skewSrcRoot hne u.1 = some w ∧ w.2 ≤ u.1.2 ∧
      (u.1 = w ∨ (0 < u.1.2 → (u.1.1, u.1.2 - 1) ∈ outer.cells \ inner.cells → w.2 < u.1.2)) := by
    rw [List.mem_cons] at he_mem
    rcases he_mem with rfl | he_tail
    · exact ⟨⟨w, hw_mem⟩, rfl, skewSrcRoot_eq_self_of_mem_faceCells hne hw, le_rfl, Or.inl rfl⟩
    · have hc := skewTraceOutFrom_internal_prop hne _ w hw_mem rfl le_rfl
        (skewSrcRoot_eq_self_of_mem_faceCells hne hw) e he_tail he_top
      rcases hc with ⟨u, hutop, husrc, hule, hult⟩
      exact ⟨u, hutop, husrc, hule, Or.inr fun hj hl ↦ hult hj hl⟩
  rcases hu with ⟨u, hu_top, hu_src, hu_le, hu_cases⟩
  have hlt_src_iff : ∀ {w' : ℕ × ℕ} (hw' : w' ∈ skewFaceCells inner outer),
      skewOptToSrcIdx (some w') < k.succ.castSucc ↔ skewFaceKey w' < skewFaceKey w := by
    intro w' hw'
    rw [skewOptToSrcIdx_some_of_mem hw', Fin.castSucc_lt_castSucc_iff, Fin.succ_lt_succ_iff,
      ← skewIdxOfFaceCell_cellOf inner outer k]
    exact skewIdxOfFaceCell_lt_iff inner outer hw' hw
  rw [hu_top]
  constructor
  · intro hfbot
    rcases f with ⟨⟨a, b⟩, hab⟩
    rcases (skewCell_covBy_iff a b).mp hab with
      ⟨rfl, rfl, hem⟩ | ⟨rfl, b', rfl, _⟩ | ⟨a', rfl, rfl, _⟩ | ⟨a', b', rfl, rfl, hstep⟩
    · exact hem.elim u
    · exact absurd hfbot (Order.toBounded_ne_bot u).symm
    · have hau : a' = u := (Order.toBounded_inj a' u).mp hfbot
      rw [skewEdgeSrc_top, hau, hu_src, skewOptToSrcIdx_some_of_mem hw, skewIdxOfFaceCell_cellOf]
        at hf_src
      exact lt_irrefl _ hf_src
    · have hau : a' = u := (Order.toBounded_inj a' u).mp hfbot
      rw [skewEdgeSrc_cell] at hf_src
      by_cases hR : b'.1.2 = a'.1.2 + 1 ∧ (a'.1.1 + 1, a'.1.2) ∈ outer.cells \ inner.cells
      · rw [dite_eq_left hR] at hf_src
        have hba_row : b'.1.1 = a'.1.1 := by
          rcases hstep with ⟨_, hj⟩ | ⟨hi, _⟩
          · omega
          · exact hi
        have hba_col : b'.1.2 = a'.1.2 + 1 := hR.1
        have hb'W : b'.1 ∈ skewFaceCells inner outer :=
          (mem_skewFaceCells_iff hne).mpr ⟨b'.2, Or.inr ⟨by omega,
            by have h : (b'.1.1, b'.1.2 - 1) = a'.1 := by ext <;> omega
               exact h ▸ a'.2,
            by have h : (b'.1.1 + 1, b'.1.2 - 1) = (a'.1.1 + 1, a'.1.2) := by ext <;> omega
               exact h ▸ hR.2⟩⟩
        have hkey := (hlt_src_iff hb'W).mp hf_src
        rw [skewFaceKey_lt_iff, hba_col, hau] at hkey
        omega
      · rw [dite_eq_right hR, hau, hu_src, skewOptToSrcIdx_some_of_mem hw,
          skewIdxOfFaceCell_cellOf] at hf_src
        exact lt_irrefl _ hf_src
  · intro hftop
    rcases f with ⟨⟨a, b⟩, hab⟩
    rcases (skewCell_covBy_iff a b).mp hab with
      ⟨rfl, rfl, hem⟩ | ⟨rfl, b', rfl, hb'⟩ | ⟨a', rfl, rfl, _⟩ | ⟨a', b', rfl, rfl, hstep⟩
    · exact hem.elim u
    · have hbu : b' = u := (Order.toBounded_inj b' u).mp hftop
      rw [skewEdgeSrc_bot] at hf_src
      by_cases huW : u.1 ∈ skewFaceCells inner outer
      · rw [hbu] at hf_src
        have hu_self : skewSrcRoot hne u.1 = some u.1 :=
          skewSrcRoot_eq_self_of_mem_faceCells hne huW
        rw [hu_src, Option.some.injEq] at hu_self
        rw [← hu_self, skewOptToSrcIdx_some_of_mem hw, skewIdxOfFaceCell_cellOf] at hf_src
        exact lt_irrefl _ hf_src
      · have hmin : u.1 ∈ skewMinCells inner outer := hbu ▸ (mem_skewMinCells_iff_isMin b').mpr hb'
        have hfirst : u.1 = skewFirstMin hne := by
          by_contra hne_f
          exact huW ((mem_skewFaceCells_iff hne).mpr ⟨u.2, Or.inl ⟨hmin, hne_f⟩⟩)
        rw [hfirst, skewSrcRoot_firstMin hne] at hu_src
        cases hu_src
    · exact absurd hftop.symm (Order.toBounded_ne_top u)
    · have hbu : b' = u := (Order.toBounded_inj b' u).mp hftop
      rw [skewEdgeSrc_cell] at hf_src
      rcases hstep with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · have hnotR : ¬ (b'.1.2 = a'.1.2 + 1 ∧
            (a'.1.1 + 1, a'.1.2) ∈ outer.cells \ inner.cells) := fun h ↦ by omega
        rw [dite_eq_right hnotR] at hf_src
        by_cases hleft_u : 0 < u.1.2 ∧ (u.1.1, u.1.2 - 1) ∈ outer.cells \ inner.cells
        · have hcorner_up : (u.1.1 - 1, u.1.2) ∈ outer.cells \ inner.cells := by
            rw [hbu] at hi hj
            have h1 : a'.1 = (u.1.1 - 1, u.1.2) := by ext <;> omega
            exact h1 ▸ a'.2
          have hi_pos : 0 < u.1.1 := by rw [hbu] at hi; omega
          obtain ⟨w', hw', _, hw'_col, hsrc_up, _⟩ :=
            skewSrcRoot_eq_dstRoot_of_corner hne
              (by rw [Nat.sub_add_cancel hleft_u.1]; exact hcorner_up)
              (by rw [Nat.sub_add_cancel hi_pos]; exact hleft_u.2)
              (by rw [Nat.sub_add_cancel hi_pos, Nat.sub_add_cancel hleft_u.1]
                  exact u.2)
          rw [Nat.sub_add_cancel hleft_u.1] at hsrc_up hw'_col
          have ha'_eq : a'.1 = (u.1.1 - 1, u.1.2) := by
            rw [hbu] at hi hj; ext <;> dsimp <;> omega
          rw [ha'_eq, hsrc_up] at hf_src
          have hkey := (hlt_src_iff hw').mp hf_src
          rw [skewFaceKey_lt_iff] at hkey
          rcases hu_cases with huw | hult
          · have hlt_w : w.2 < u.1.2 ∨ w.2 = u.1.2 ∧ u.1.1 ≤ w.1 := by
              rw [huw]; exact Or.inr ⟨rfl, le_rfl⟩
            rw [hw'_col] at hkey
            rcases hkey with hcol | ⟨hcol, _⟩ <;> omega
          · have hlt := hult hleft_u.1 hleft_u.2
            rw [hw'_col] at hkey
            rcases hkey with hcol | ⟨hcol, _⟩ <;> omega
        · have hnoleft : u.1.2 = 0 ∨ (u.1.1, u.1.2 - 1) ∉ outer.cells \ inner.cells := by
            by_cases hj0 : u.1.2 = 0
            · exact Or.inl hj0
            · exact Or.inr fun hm ↦ hleft_u ⟨Nat.pos_of_ne_zero hj0, hm⟩
          have hstep_down : skewSrcRoot hne u.1 = skewSrcRoot hne a'.1 := by
            have ha'_eq : a'.1 = (u.1.1 - 1, u.1.2) := by
              rw [hbu] at hi hj; ext <;> dsimp <;> omega
            have hi_pos : 0 < u.1.1 := by rw [hbu] at hi; omega
            have h1 := skewSrcRoot_step_down hne (by rw [← ha'_eq]; exact a'.2)
              (by rw [Nat.sub_add_cancel hi_pos]; exact u.2)
              (by rw [Nat.sub_add_cancel hi_pos]; exact hnoleft)
            rw [Nat.sub_add_cancel hi_pos] at h1
            exact h1.trans (congrArg (skewSrcRoot hne) ha'_eq.symm)
          rw [← hstep_down, hu_src, skewOptToSrcIdx_some_of_mem hw, skewIdxOfFaceCell_cellOf]
            at hf_src
          exact lt_irrefl _ hf_src
      · by_cases hdown : (a'.1.1 + 1, a'.1.2) ∈ outer.cells \ inner.cells
        · have hR : b'.1.2 = a'.1.2 + 1 ∧ (a'.1.1 + 1, a'.1.2) ∈ outer.cells \ inner.cells :=
            ⟨hj, hdown⟩
          rw [dite_eq_left hR, hbu] at hf_src
          have huW : u.1 ∈ skewFaceCells inner outer :=
            (mem_skewFaceCells_iff hne).mpr ⟨u.2, Or.inr ⟨by rw [hbu] at hj; omega,
              by rw [hbu] at hi hj; exact (by ext <;> omega : (u.1.1, u.1.2 - 1) = a'.1) ▸ a'.2,
              by rw [hbu] at hi hj
                 exact (by ext <;> omega :
                   (u.1.1 + 1, u.1.2 - 1) = (a'.1.1 + 1, a'.1.2)) ▸ hdown⟩⟩
          have hu_self := skewSrcRoot_eq_self_of_mem_faceCells hne huW
          rw [hu_src, Option.some.injEq] at hu_self
          rw [← hu_self, skewOptToSrcIdx_some_of_mem hw, skewIdxOfFaceCell_cellOf] at hf_src
          exact lt_irrefl _ hf_src
        · have hnotR : ¬ (b'.1.2 = a'.1.2 + 1 ∧ (a'.1.1 + 1, a'.1.2) ∈ outer.cells \ inner.cells) :=
            fun h ↦ hdown h.2
          rw [dite_eq_right hnotR] at hf_src
          have hstep_right : skewSrcRoot hne u.1 = skewSrcRoot hne a'.1 := by
            have hb'_eq : b'.1 = (a'.1.1, a'.1.2 + 1) := by ext <;> dsimp <;> assumption
            have h1 := skewSrcRoot_step_right hne a'.2 (by rw [← hb'_eq]; exact b'.2) hdown
            rw [← hb'_eq, hbu] at h1
            exact h1
          rw [← hstep_right, hu_src, skewOptToSrcIdx_some_of_mem hw, skewIdxOfFaceCell_cellOf]
            at hf_src
          exact lt_irrefl _ hf_src

/-- Truncated planar Hasse dual for nonempty skew Young diagrams. -/
noncomputable def skewPlanarHasseDualNonempty (inner outer : YoungDiagram)
    (hne : (outer.cells \ inner.cells).Nonempty) :
    Order.PlanarHasseDual (SkewCell inner outer) where
  numIntFaces := (skewFaceCells inner outer).card
  graph :=
    { src := skewEdgeSrc hne
      dst := skewEdgeDst hne
      src_lt_dst := skewEdgeSrc_lt_dst hne }
  pos := skewPos inner outer
  pos_strictMono_y := skewPos_strictMono_y inner outer
  pos_injective := skewPos_injective inner outer
  leftChain :=
    let fm := skewFirstMin hne
    let hfm : fm ∈ skewMinCells inner outer := skewFirstMin_mem hne
    ⟨(⊥, Order.toBounded ⟨fm, (mem_skewMinCells_iff.mp hfm).1⟩), covBy_bot_skewCell hfm⟩ ::
      (skewTraceOutFrom inner outer false fm).1
  rightChain :=
    let lm := skewLastMin hne
    let hlm : lm ∈ skewMinCells inner outer := skewLastMin_mem hne
    ⟨(⊥, Order.toBounded ⟨lm, (mem_skewMinCells_iff.mp hlm).1⟩), covBy_bot_skewCell hlm⟩ ::
      (skewTraceInFrom inner outer false lm).1
  faceBot := skewFaceBot hne
  faceTop k :=
    (skewTraceOutFrom inner outer true (skewFaceCellOfIdx inner outer k)).2
  inChain k :=
    skewInHeadEdge hne k ::
      (skewTraceInFrom inner outer true
        (skewFaceInStart hne (skewFaceCellOfIdx_spec inner outer k).1)).1
  outChain k :=
    skewOutHeadEdge hne k ::
      (skewTraceOutFrom inner outer true (skewFaceCellOfIdx inner outer k)).1
  inEdges_zero_empty := fun e ↦
    (lt_of_le_of_lt (Fin.zero_le _) (skewEdgeSrc_lt_dst hne e)).ne'
  leftChain_nodup := by
    dsimp only
    set fm := skewFirstMin hne
    have hfm : fm ∈ skewMinCells inner outer := skewFirstMin_mem hne
    have hfm_mem : fm ∈ outer.cells \ inner.cells := (mem_skewMinCells_iff.mp hfm).1
    have hvalid := skewTraceOutFrom_valid (inner := inner) (outer := outer) false hfm_mem
    refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, skewIsHasseChain_nodup hvalid.1⟩
    have hge := skewIsHasseChain_mem_bot_ge hvalid.1 hm
    exact not_le_of_gt (Order.bot_lt_toBounded (⟨fm, hfm_mem⟩ : SkewCell inner outer)) hge
  leftChain_valid := by
    dsimp only
    set fm := skewFirstMin hne
    have hfm : fm ∈ skewMinCells inner outer := skewFirstMin_mem hne
    have hfm_mem : fm ∈ outer.cells \ inner.cells := (mem_skewMinCells_iff.mp hfm).1
    have hvalid := skewTraceOutFrom_valid (inner := inner) (outer := outer) false hfm_mem
    have htop := hvalid.2 rfl
    have hch := hvalid.1
    rw [htop] at hch
    exact skewIsHasseChain_cons hch
  mem_leftChain_iff := fun e ↦ by
    dsimp only
    set fm := skewFirstMin hne
    have hfm : fm ∈ skewMinCells inner outer := skewFirstMin_mem hne
    have hfm_mem : fm ∈ outer.cells \ inner.cells := (mem_skewMinCells_iff.mp hfm).1
    rw [List.mem_cons, skewTraceOutFrom_mem_iff hne false fm hfm_mem (Or.inl ⟨rfl, rfl⟩)]
    simp only [Bool.false_eq_true, ↓reduceIte, skewOptToSrcIdx_none]
    constructor
    · rintro (rfl | ⟨hsrc, _⟩)
      · rw [skewEdgeSrc_bot]
        have hnotW : fm ∉ skewFaceCells inner outer := by
          rw [mem_skewFaceCells_iff hne]
          rintro ⟨_, ⟨_, hne'⟩ | ⟨hj, hl, _⟩⟩
          · exact hne' rfl
          · exact (mem_skewMinCells_iff.mp hfm).2.2.elim (by omega) (· hl)
        exact skewOptToSrcIdx_some_of_not_mem hnotW
      · exact hsrc
    · intro hsrc
      by_cases htop_eq : e.top = Order.toBounded ⟨fm, hfm_mem⟩
      · left
        rcases e with ⟨⟨u, v⟩, huv⟩
        rcases (skewCell_covBy_iff u v).mp huv with
          ⟨rfl, rfl, hem⟩ | ⟨rfl, b, rfl, _⟩ | ⟨a, rfl, rfl, _⟩ | ⟨a, b, rfl, rfl, hstep⟩
        · exact False.elim (hem.elim ⟨fm, hfm_mem⟩)
        · ext1; exact Prod.ext rfl htop_eq
        · exact False.elim (Order.toBounded_ne_top _ htop_eq.symm)
        · exfalso
          dsimp only [Order.HasseEdge.top_def] at htop_eq
          have hbfm : b.1 = fm :=
            congrArg Subtype.val ((Order.toBounded_inj b ⟨fm, hfm_mem⟩).mp htop_eq)
          rcases hstep with ⟨hi, hj⟩ | ⟨hi, hj⟩
          · exact (mem_skewMinCells_iff.mp hfm).2.1.elim
              (by rw [← hbfm, hi]; exact Nat.succ_ne_zero _)
              (· (by have : (fm.1 - 1, fm.2) = a.1 := by
                       rw [← hbfm, hi, hj]; ext <;> omega
                     exact this ▸ a.2))
          · exact (mem_skewMinCells_iff.mp hfm).2.2.elim
              (by rw [← hbfm, hj]; exact Nat.succ_ne_zero _)
              (· (by have : (fm.1, fm.2 - 1) = a.1 := by
                       rw [← hbfm, hi, hj]; ext <;> omega
                     exact this ▸ a.2))
      · exact Or.inr ⟨hsrc, htop_eq⟩
  outEdges_last_empty := fun e ↦
    (lt_of_lt_of_le (skewEdgeSrc_lt_dst hne e) (Fin.le_last _)).ne
  rightChain_nodup := by
    dsimp only
    set lm := skewLastMin hne
    have hlm : lm ∈ skewMinCells inner outer := skewLastMin_mem hne
    have hlm_mem : lm ∈ outer.cells \ inner.cells := (mem_skewMinCells_iff.mp hlm).1
    have hvalid := skewTraceInFrom_valid (inner := inner) (outer := outer) false hlm_mem
    refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, skewIsHasseChain_nodup hvalid.1⟩
    have hge := skewIsHasseChain_mem_bot_ge hvalid.1 hm
    exact not_le_of_gt (Order.bot_lt_toBounded (⟨lm, hlm_mem⟩ : SkewCell inner outer)) hge
  rightChain_valid := by
    dsimp only
    set lm := skewLastMin hne
    have hlm : lm ∈ skewMinCells inner outer := skewLastMin_mem hne
    have hlm_mem : lm ∈ outer.cells \ inner.cells := (mem_skewMinCells_iff.mp hlm).1
    have hvalid := skewTraceInFrom_valid (inner := inner) (outer := outer) false hlm_mem
    have htop := hvalid.2 rfl
    have hch := hvalid.1
    rw [htop] at hch
    exact skewIsHasseChain_cons hch
  mem_rightChain_iff := fun e ↦ by
    dsimp only
    set lm := skewLastMin hne
    have hlm : lm ∈ skewMinCells inner outer := skewLastMin_mem hne
    have hlm_mem : lm ∈ outer.cells \ inner.cells := (mem_skewMinCells_iff.mp hlm).1
    rw [List.mem_cons, skewTraceInFrom_mem_iff hne false lm hlm_mem (Or.inl ⟨rfl, rfl⟩)]
    simp only [Bool.false_eq_true, ↓reduceIte, skewOptToDstIdx_none]
    constructor
    · rintro (rfl | ⟨hdst, _⟩)
      · rw [skewEdgeDst_bot, skewLastMin_nextMin_none hne, skewOptToDstIdx_none]
      · exact hdst
    · intro hdst
      by_cases htop_eq : e.top = Order.toBounded ⟨lm, hlm_mem⟩
      · left
        rcases e with ⟨⟨u, v⟩, huv⟩
        rcases (skewCell_covBy_iff u v).mp huv with
          ⟨rfl, rfl, hem⟩ | ⟨rfl, b, rfl, _⟩ | ⟨a, rfl, rfl, _⟩ | ⟨a, b, rfl, rfl, hstep⟩
        · exact False.elim (hem.elim ⟨lm, hlm_mem⟩)
        · ext1; exact Prod.ext rfl htop_eq
        · exact False.elim (Order.toBounded_ne_top _ htop_eq.symm)
        · exfalso
          dsimp only [Order.HasseEdge.top_def] at htop_eq
          have hblm : b.1 = lm :=
            congrArg Subtype.val ((Order.toBounded_inj b ⟨lm, hlm_mem⟩).mp htop_eq)
          rcases hstep with ⟨hi, hj⟩ | ⟨hi, hj⟩
          · exact (mem_skewMinCells_iff.mp hlm).2.1.elim
              (by rw [← hblm, hi]; exact Nat.succ_ne_zero _)
              (· (by have : (lm.1 - 1, lm.2) = a.1 := by
                       rw [← hblm, hi, hj]; ext <;> omega
                     exact this ▸ a.2))
          · exact (mem_skewMinCells_iff.mp hlm).2.2.elim
              (by rw [← hblm, hj]; exact Nat.succ_ne_zero _)
              (· (by have : (lm.1, lm.2 - 1) = a.1 := by
                       rw [← hblm, hi, hj]; ext <;> omega
                     exact this ▸ a.2))
      · exact Or.inr ⟨hdst, htop_eq⟩
  inChain_nodup := fun k ↦ by
    have hw := (skewFaceCellOfIdx_spec inner outer k).1
    have hv := skewFaceInStart_spec hne hw
    have hvalid := skewTraceInFrom_valid (inner := inner) (outer := outer) true hv.1
    refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, skewIsHasseChain_nodup hvalid.1⟩
    have hge := skewIsHasseChain_mem_bot_ge hvalid.1 hm
    change Order.toBounded ⟨skewFaceInStart hne hw, hv.1⟩ ≤ skewFaceBot hne k at hge
    by_cases hwm : skewFaceCellOfIdx inner outer k ∈ skewMinCells inner outer
    · rw [skewFaceBot_of_mem_min hne hwm] at hge
      exact not_le_of_gt (Order.bot_lt_toBounded (⟨skewFaceInStart hne hw, hv.1⟩ :
        SkewCell inner outer)) hge
    · have hst := hv.2.2.2 hwm
      rw [skewFaceBot_of_not_mem_min hne hwm hst.2.2.1] at hge
      have hlt : Order.toBounded (⟨((skewFaceCellOfIdx inner outer k).1,
          (skewFaceCellOfIdx inner outer k).2 - 1), hst.2.2.1⟩ : SkewCell inner outer) <
          Order.toBounded ⟨skewFaceInStart hne hw, hv.1⟩ := by
        rw [Order.toBounded_lt_iff]
        have hst1 : skewFaceInStart hne hw =
            ((skewFaceCellOfIdx inner outer k).1 + 1,
              (skewFaceCellOfIdx inner outer k).2 - 1) := hst.1
        have h1 : (skewFaceInStart hne hw).1 = (skewFaceCellOfIdx inner outer k).1 + 1 := by
          rw [hst1]
        have h2 : (skewFaceInStart hne hw).2 = (skewFaceCellOfIdx inner outer k).2 - 1 := by
          rw [hst1]
        exact Prod.lt_iff.mpr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)
      exact not_le_of_gt hlt hge
  inChain_valid := fun k ↦ by
    have hw := (skewFaceCellOfIdx_spec inner outer k).1
    have hv := skewFaceInStart_spec hne hw
    have hvalid := skewTraceInFrom_valid (inner := inner) (outer := outer) true hv.1
    rw [skewTraceOut_top_eq_traceIn_top hne hw]
    exact skewIsHasseChain_cons hvalid.1
  mem_inChain_iff := fun k e ↦ by
    dsimp only
    have hw := (skewFaceCellOfIdx_spec inner outer k).1
    have hv := skewFaceInStart_spec hne hw
    set w := skewFaceCellOfIdx inner outer k
    set v := skewFaceInStart hne hw
    rw [List.mem_cons, skewTraceInFrom_mem_iff hne true v hv.1 (Or.inr ⟨rfl, w, hw, rfl⟩)]
    simp only [↓reduceIte, hv.2.1]
    constructor
    · rintro (rfl | ⟨hdst, _⟩)
      · by_cases hwm : w ∈ skewMinCells inner outer
        · have hbot_eq : (skewInHeadEdge hne k).bot = ⊥ := skewFaceBot_of_mem_min hne hwm
          have he_eq : skewInHeadEdge hne k =
              ⟨(⊥, Order.toBounded ⟨v, hv.1⟩), covBy_bot_skewCell (hv.2.2.1 hwm).1⟩ := by
            ext1; exact Prod.ext hbot_eq rfl
          rw [he_eq, skewEdgeDst_bot]
          have hnm : skewNextMin (inner := inner) (outer := outer) v = some w := by
            have h1 := hv.2.1
            have hv_min := (hv.2.2.1 hwm).1
            rw [← Prod.mk.eta (p := v)] at h1 hv_min ⊢
            rw [skewDstRoot_def, ite_eq_left hv_min] at h1
            exact h1
          rw [hnm, skewOptToDstIdx_some_of_mem hw, skewIdxOfFaceCell_cellOf]
        · have hst := hv.2.2.2 hwm
          have hbot_eq : (skewInHeadEdge hne k).bot =
              Order.toBounded ⟨(w.1, w.2 - 1), hst.2.2.1⟩ :=
            skewFaceBot_of_not_mem_min hne hwm hst.2.2.1
          have he_eq : skewInHeadEdge hne k =
              ⟨(Order.toBounded ⟨(w.1, w.2 - 1), hst.2.2.1⟩, Order.toBounded ⟨v, hv.1⟩),
                (skewCell_covBy_iff _ _).mpr
                  (Or.inr (Or.inr (Or.inr ⟨⟨(w.1, w.2 - 1), hst.2.2.1⟩, ⟨v, hv.1⟩, rfl, rfl,
                    Or.inl ⟨by dsimp; rw [hst.1], by dsimp; rw [hst.1]⟩⟩)))⟩ := by
            ext1; exact Prod.ext hbot_eq rfl
          rw [he_eq, skewEdgeDst_cell]
          have hD : v.1 = w.1 + 1 ∧ (w.1, w.2 - 1 + 1) ∈ outer.cells \ inner.cells := by
            rw [hst.1, Nat.sub_add_cancel hst.2.1]
            exact ⟨rfl, ((mem_skewFaceCells_iff hne).mp hw).1⟩
          rw [dite_eq_left hD, Nat.sub_add_cancel hst.2.1, skewOptToDstIdx_some_of_mem hw,
            skewIdxOfFaceCell_cellOf]
      · rw [skewOptToDstIdx_some_of_mem hw, skewIdxOfFaceCell_cellOf] at hdst
        exact hdst
    · intro hdst
      by_cases htop_eq : e.top = Order.toBounded ⟨v, hv.1⟩
      · left
        rcases e with ⟨⟨u, u'⟩, huv⟩
        rcases (skewCell_covBy_iff u u').mp huv with
          ⟨rfl, rfl, hem⟩ | ⟨rfl, b, rfl, _⟩ | ⟨a, rfl, rfl, _⟩ | ⟨a, b, rfl, rfl, hstep⟩
        · exact False.elim (hem.elim ⟨v, hv.1⟩)
        · ext1
          refine Prod.ext ?_ htop_eq
          change (⊥ : WithTop (WithBot (SkewCell inner outer))) = skewFaceBot hne k
          have hbv : b.1 = v :=
            congrArg Subtype.val ((Order.toBounded_inj b ⟨v, hv.1⟩).mp htop_eq)
          by_cases hwm : w ∈ skewMinCells inner outer
          · exact (skewFaceBot_of_mem_min hne hwm).symm
          · exfalso
            have hv_notmin : v ∉ skewMinCells inner outer := by
              have hst := hv.2.2.2 hwm
              rw [mem_skewMinCells_iff, hst.1]
              exact fun ⟨_, h1, _⟩ ↦ h1.elim (Nat.succ_ne_zero _) (· (by simpa using hst.2.2.1))
            have hb_min : IsMin b := by
              have hcov := huv
              rw [skewCell_covBy_iff] at hcov
              rcases hcov with
                ⟨_, _, hem⟩ | ⟨_, w', heq, hb'⟩ | ⟨a, hbot, _, _⟩ | ⟨a, _, hbot, _, _⟩
              · exact False.elim (hem.elim b)
              · exact ((Order.toBounded_inj b w').mp heq) ▸ hb'
              · exact False.elim (Order.toBounded_ne_bot a hbot.symm)
              · exact False.elim (Order.toBounded_ne_bot a hbot.symm)
            exact hv_notmin (hbv ▸ (mem_skewMinCells_iff_isMin b).mpr hb_min)
        · exact False.elim (Order.toBounded_ne_top _ htop_eq.symm)
        · ext1
          refine Prod.ext ?_ htop_eq
          change Order.toBounded a = skewFaceBot hne k
          have hbv : b.1 = v :=
            congrArg Subtype.val ((Order.toBounded_inj b ⟨v, hv.1⟩).mp htop_eq)
          by_cases hwm : w ∈ skewMinCells inner outer
          · exfalso
            have hv_min := (hv.2.2.1 hwm).1
            rcases hstep with ⟨hi, hj⟩ | ⟨hi, hj⟩
            · exact (mem_skewMinCells_iff.mp hv_min).2.1.elim
                (by rw [← hbv, hi]; exact Nat.succ_ne_zero _)
                (· (by have : (v.1 - 1, v.2) = a.1 := by
                         rw [← hbv, hi, hj]; ext <;> omega
                       exact this ▸ a.2))
            · exact (mem_skewMinCells_iff.mp hv_min).2.2.elim
                (by rw [← hbv, hj]; exact Nat.succ_ne_zero _)
                (· (by have : (v.1, v.2 - 1) = a.1 := by
                         rw [← hbv, hi, hj]; ext <;> omega
                       exact this ▸ a.2))
          · have hst := hv.2.2.2 hwm
            rw [skewFaceBot_of_not_mem_min hne hwm hst.2.2.1]
            rw [skewEdgeDst_cell] at hdst
            rcases hstep with ⟨hi, hj⟩ | ⟨hi, hj⟩
            · have hright : (a.1.1, a.1.2 + 1) ∈ outer.cells \ inner.cells := by
                by_contra hnr
                have hnotD : ¬ (b.1.1 = a.1.1 + 1 ∧
                    (a.1.1, a.1.2 + 1) ∈ outer.cells \ inner.cells) := fun h ↦ hnr h.2
                rw [dite_eq_right hnotD, ← skewIdxOfFaceCell_cellOf inner outer k,
                  ← skewOptToDstIdx_some_of_mem hw] at hdst
                have hdst_a := skewOptToDstIdx_inj
                  (fun _ h ↦ (skewDstRoot_spec hne a.2 h).1)
                  (fun _ h ↦ by simp only [Option.some.injEq] at h; exact h ▸ hw) hdst
                have hspec_a := skewDstRoot_spec hne a.2 hdst_a
                have h1 : b.1.1 = w.1 + 1 := by rw [hbv, hst.1]
                have h2 : b.1.2 = w.2 - 1 := by rw [hbv, hst.1]
                have ha_eq : a.1 = (w.1, w.2 - 1) := by ext <;> omega
                rw [ha_eq] at hspec_a
                omega
              have h1 : b.1.1 = w.1 + 1 := by rw [hbv, hst.1]
              have h2 : b.1.2 = w.2 - 1 := by rw [hbv, hst.1]
              have ha_eq : a.1 = (w.1, w.2 - 1) := by ext <;> omega
              exact congrArg Order.toBounded (Subtype.ext ha_eq)
            · exfalso
              have hnotD : ¬ (b.1.1 = a.1.1 + 1 ∧ (a.1.1, a.1.2 + 1) ∈ outer.cells \ inner.cells) :=
                fun h ↦ by omega
              rw [dite_eq_right hnotD, ← skewIdxOfFaceCell_cellOf inner outer k,
                ← skewOptToDstIdx_some_of_mem hw] at hdst
              have hdst_a := skewOptToDstIdx_inj
                (fun _ h ↦ (skewDstRoot_spec hne a.2 h).1)
                (fun _ h ↦ by simp only [Option.some.injEq] at h; exact h ▸ hw) hdst
              have hspec_a := skewDstRoot_spec hne a.2 hdst_a
              have h1 : b.1.1 = w.1 + 1 := by rw [hbv, hst.1]
              have h2 : b.1.2 = w.2 - 1 := by rw [hbv, hst.1]
              have ha2 : a.1.2 + 1 = b.1.2 := hj.symm
              have hcol_le : ∀ (m : ℕ) (x : ℕ × ℕ), x.1 + x.2 = m →
                  skewDstRoot inner outer x = some w → w ∉ skewMinCells inner outer →
                  w.2 ≤ x.2 + 1 := by
                intro m
                induction m using Nat.strong_induction_on with
                | ind m ih =>
                  intro x hm hx hwm'
                  rcases x with ⟨xi, xj⟩
                  rw [skewDstRoot_def] at hx
                  split_ifs at hx with hmin hsq hu hl
                  · obtain ⟨hwm'', _, _⟩ := skewNextMin_eq_some_iff.mp hx
                    exact absurd hwm'' hwm'
                  · rw [Option.some.injEq] at hx
                    rw [← hx]
                  · exact le_trans (ih _ (by dsimp at hm; omega) _ rfl hx hwm') (by dsimp; omega)
                  · exact le_trans (ih _ (by dsimp at hm; omega) _ rfl hx hwm') (by dsimp; omega)
              have hle := hcol_le _ a.1 rfl hdst_a hwm
              have hw2_pos : 0 < w.2 := hst.2.1
              omega
      · right
        rw [skewOptToDstIdx_some_of_mem hw, skewIdxOfFaceCell_cellOf]
        exact ⟨hdst, htop_eq⟩
  outChain_nodup := fun k ↦ by
    have hw := (skewFaceCellOfIdx_spec inner outer k).1
    have hw_mem := ((mem_skewFaceCells_iff hne).mp hw).1
    have hvalid := skewTraceOutFrom_valid (inner := inner) (outer := outer) true hw_mem
    refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, skewIsHasseChain_nodup hvalid.1⟩
    have hge := skewIsHasseChain_mem_bot_ge hvalid.1 hm
    change Order.toBounded ⟨skewFaceCellOfIdx inner outer k, hw_mem⟩ ≤ skewFaceBot hne k at hge
    by_cases hwm : skewFaceCellOfIdx inner outer k ∈ skewMinCells inner outer
    · rw [skewFaceBot_of_mem_min hne hwm] at hge
      exact not_le_of_gt (Order.bot_lt_toBounded (⟨skewFaceCellOfIdx inner outer k, hw_mem⟩ :
        SkewCell inner outer)) hge
    · rcases ((mem_skewFaceCells_iff hne).mp hw).2 with ⟨hm', _⟩ | ⟨hj, hl, _⟩
      · exact absurd hm' hwm
      · rw [skewFaceBot_of_not_mem_min hne hwm hl] at hge
        have hlt : Order.toBounded (⟨((skewFaceCellOfIdx inner outer k).1,
            (skewFaceCellOfIdx inner outer k).2 - 1), hl⟩ : SkewCell inner outer) <
            Order.toBounded ⟨skewFaceCellOfIdx inner outer k, hw_mem⟩ := by
          rw [Order.toBounded_lt_iff]
          exact Prod.lt_iff.mpr (Or.inr ⟨le_rfl, Nat.sub_lt hj Nat.zero_lt_one⟩)
        exact not_le_of_gt hlt hge
  outChain_valid := fun k ↦ by
    have hw := (skewFaceCellOfIdx_spec inner outer k).1
    have hw_mem := ((mem_skewFaceCells_iff hne).mp hw).1
    have hvalid := skewTraceOutFrom_valid (inner := inner) (outer := outer) true hw_mem
    exact skewIsHasseChain_cons hvalid.1
  mem_outChain_iff := fun k e ↦ by
    dsimp only
    have hw := (skewFaceCellOfIdx_spec inner outer k).1
    have hw_mem := ((mem_skewFaceCells_iff hne).mp hw).1
    set w := skewFaceCellOfIdx inner outer k
    rw [List.mem_cons, skewTraceOutFrom_mem_iff hne true w hw_mem (Or.inr ⟨rfl, hw⟩)]
    simp only [↓reduceIte, skewOptToSrcIdx_some_of_mem hw, skewIdxOfFaceCell_cellOf]
    constructor
    · rintro (rfl | ⟨hsrc, _⟩)
      · by_cases hwm : w ∈ skewMinCells inner outer
        · have hbot_eq : (skewOutHeadEdge hne k).bot = ⊥ := skewFaceBot_of_mem_min hne hwm
          have he_eq : skewOutHeadEdge hne k =
              ⟨(⊥, Order.toBounded ⟨w, hw_mem⟩), covBy_bot_skewCell hwm⟩ := by
            ext1; exact Prod.ext hbot_eq rfl
          rw [he_eq, skewEdgeSrc_bot, skewOptToSrcIdx_some_of_mem hw, skewIdxOfFaceCell_cellOf]
        · rcases ((mem_skewFaceCells_iff hne).mp hw).2 with ⟨hm', _⟩ | ⟨hj, hl, hdl⟩
          · exact absurd hm' hwm
          · have hbot_eq : (skewOutHeadEdge hne k).bot = Order.toBounded ⟨(w.1, w.2 - 1), hl⟩ :=
              skewFaceBot_of_not_mem_min hne hwm hl
            have he_eq : skewOutHeadEdge hne k =
                ⟨(Order.toBounded ⟨(w.1, w.2 - 1), hl⟩, Order.toBounded ⟨w, hw_mem⟩),
                  (skewCell_covBy_iff _ _).mpr
                    (Or.inr (Or.inr (Or.inr ⟨⟨(w.1, w.2 - 1), hl⟩, ⟨w, hw_mem⟩, rfl, rfl,
                      Or.inr ⟨rfl, (Nat.sub_add_cancel hj).symm⟩⟩)))⟩ := by
              ext1; exact Prod.ext hbot_eq rfl
            rw [he_eq, skewEdgeSrc_cell]
            have hR : w.2 = w.2 - 1 + 1 ∧ (w.1 + 1, w.2 - 1) ∈ outer.cells \ inner.cells :=
              ⟨(Nat.sub_add_cancel hj).symm, hdl⟩
            rw [dite_eq_left hR, skewOptToSrcIdx_some_of_mem hw, skewIdxOfFaceCell_cellOf]
      · exact hsrc
    · intro hsrc
      by_cases htop_eq : e.top = Order.toBounded ⟨w, hw_mem⟩
      · left
        rcases e with ⟨⟨u, v⟩, huv⟩
        rcases (skewCell_covBy_iff u v).mp huv with
          ⟨rfl, rfl, hem⟩ | ⟨rfl, b, rfl, _⟩ | ⟨a, rfl, rfl, _⟩ | ⟨a, b, rfl, rfl, hstep⟩
        · exact False.elim (hem.elim ⟨w, hw_mem⟩)
        · ext1
          refine Prod.ext ?_ htop_eq
          change (⊥ : WithTop (WithBot (SkewCell inner outer))) = skewFaceBot hne k
          have hbw : b.1 = w :=
            congrArg Subtype.val ((Order.toBounded_inj b ⟨w, hw_mem⟩).mp htop_eq)
          by_cases hwm : w ∈ skewMinCells inner outer
          · exact (skewFaceBot_of_mem_min hne hwm).symm
          · exfalso
            rcases ((mem_skewFaceCells_iff hne).mp hw).2 with ⟨hm', _⟩ | ⟨hj, hl, _⟩
            · exact hwm hm'
            · have hb_min : IsMin b := by
                have hcov := huv
                rw [skewCell_covBy_iff] at hcov
                rcases hcov with
                  ⟨_, _, hem⟩ | ⟨_, w', heq, hb'⟩ | ⟨a, hbot, _, _⟩ | ⟨a, _, hbot, _, _⟩
                · exact False.elim (hem.elim b)
                · exact ((Order.toBounded_inj b w').mp heq) ▸ hb'
                · exact False.elim (Order.toBounded_ne_bot a hbot.symm)
                · exact False.elim (Order.toBounded_ne_bot a hbot.symm)
              have hmin_b : b.1 ∈ skewMinCells inner outer :=
                (mem_skewMinCells_iff_isMin b).mpr hb_min
              exact (mem_skewMinCells_iff.mp hmin_b).2.2.elim
                (by rw [hbw]; omega) (· (by rw [hbw]; exact hl))
        · exact False.elim (Order.toBounded_ne_top _ htop_eq.symm)
        · ext1
          refine Prod.ext ?_ htop_eq
          change Order.toBounded a = skewFaceBot hne k
          have hbw : b.1 = w :=
            congrArg Subtype.val ((Order.toBounded_inj b ⟨w, hw_mem⟩).mp htop_eq)
          by_cases hwm : w ∈ skewMinCells inner outer
          · exfalso
            rcases hstep with ⟨hi, hj⟩ | ⟨hi, hj⟩
            · exact (mem_skewMinCells_iff.mp hwm).2.1.elim
                (by rw [← hbw, hi]; exact Nat.succ_ne_zero _)
                (· (by have : (w.1 - 1, w.2) = a.1 := by
                         rw [← hbw, hi, hj]; ext <;> omega
                       exact this ▸ a.2))
            · exact (mem_skewMinCells_iff.mp hwm).2.2.elim
                (by rw [← hbw, hj]; exact Nat.succ_ne_zero _)
                (· (by have : (w.1, w.2 - 1) = a.1 := by
                         rw [← hbw, hi, hj]; ext <;> omega
                       exact this ▸ a.2))
          · rcases ((mem_skewFaceCells_iff hne).mp hw).2 with ⟨hm', _⟩ | ⟨hj, hl, _⟩
            · exact absurd hm' hwm
            · rw [skewFaceBot_of_not_mem_min hne hwm hl]
              rw [skewEdgeSrc_cell] at hsrc
              rcases hstep with ⟨hi, hj'⟩ | ⟨hi, hj'⟩
              · exfalso
                have hnotR : ¬ (b.1.2 = a.1.2 + 1 ∧
                    (a.1.1 + 1, a.1.2) ∈ outer.cells \ inner.cells) := fun h ↦ by omega
                rw [dite_eq_right hnotR, ← skewIdxOfFaceCell_cellOf inner outer k,
                  ← skewOptToSrcIdx_some_of_mem hw] at hsrc
                have hsrc_a := skewOptToSrcIdx_inj
                  (fun _ h ↦ (skewSrcRoot_mem_faceCells hne h).1)
                  (fun _ h ↦ (Option.some.inj h) ▸ hw) hsrc
                have hbd := skewSrcRoot_mem_faceCells hne hsrc_a
                have h1 : b.1.1 = w.1 := by rw [hbw]
                omega
              · have ha_eq : a.1 = (w.1, w.2 - 1) := by
                  have h1 : b.1.1 = w.1 := by rw [hbw]
                  have h2 : b.1.2 = w.2 := by rw [hbw]
                  ext <;> omega
                exact congrArg Order.toBounded (Subtype.ext ha_eq)
      · exact Or.inr ⟨hsrc, htop_eq⟩
  fresh_internal := fun k e he he_top f hf_src ↦ by
    have hw := (skewFaceCellOfIdx_spec inner outer k).1
    exact skew_fresh_internal hne k e hw he he_top f hf_src

/-- Truncated planar Hasse dual for empty skew Young diagrams. -/
noncomputable def skewPlanarHasseDualEmpty (inner outer : YoungDiagram)
    (hem : IsEmpty (SkewCell inner outer)) : Order.PlanarHasseDual (SkewCell inner outer) where
  numIntFaces := 0
  graph :=
    { src := fun _ ↦ 0
      dst := fun _ ↦ 1
      src_lt_dst := fun _ ↦ by decide }
  pos := skewPos inner outer
  pos_strictMono_y := skewPos_strictMono_y inner outer
  pos_injective := skewPos_injective inner outer
  leftChain := [⟨(⊥, ⊤), (skewCell_covBy_iff _ _).mpr (Or.inl ⟨rfl, rfl, hem⟩)⟩]
  rightChain := [⟨(⊥, ⊤), (skewCell_covBy_iff _ _).mpr (Or.inl ⟨rfl, rfl, hem⟩)⟩]
  faceBot := Fin.elim0
  faceTop := Fin.elim0
  inChain := Fin.elim0
  outChain := Fin.elim0
  inEdges_zero_empty := fun _ ↦ by simp
  leftChain_nodup := List.nodup_singleton _
  leftChain_valid := ⟨by simp, List.isChain_singleton _, rfl, rfl⟩
  mem_leftChain_iff := fun e ↦ by
    rcases e with ⟨⟨u, v⟩, huv⟩
    rcases (skewCell_covBy_iff u v).mp huv with
      ⟨rfl, rfl, _⟩ | ⟨_, b, _, _⟩ | ⟨a, _, _, _⟩ | ⟨a, _, _, _, _⟩
    · simp
    · exact hem.elim b
    · exact hem.elim a
    · exact hem.elim a
  outEdges_last_empty := fun _ ↦ by simp
  rightChain_nodup := List.nodup_singleton _
  rightChain_valid := ⟨by simp, List.isChain_singleton _, rfl, rfl⟩
  mem_rightChain_iff := fun e ↦ by
    rcases e with ⟨⟨u, v⟩, huv⟩
    rcases (skewCell_covBy_iff u v).mp huv with
      ⟨rfl, rfl, _⟩ | ⟨_, b, _, _⟩ | ⟨a, _, _, _⟩ | ⟨a, _, _, _, _⟩
    · simp
    · exact hem.elim b
    · exact hem.elim a
    · exact hem.elim a
  inChain_nodup v := Fin.elim0 v
  inChain_valid v := Fin.elim0 v
  mem_inChain_iff v := Fin.elim0 v
  outChain_nodup v := Fin.elim0 v
  outChain_valid v := Fin.elim0 v
  mem_outChain_iff v := Fin.elim0 v
  fresh_internal v := Fin.elim0 v

/-- Explicit truncated planar Hasse dual `Order.PlanarHasseDual (SkewCell inner outer)` for any
skew Young diagram `outer / inner`. -/
noncomputable def skewPlanarHasseDual (inner outer : YoungDiagram) :
    Order.PlanarHasseDual (SkewCell inner outer) :=
  if hne : (outer.cells \ inner.cells).Nonempty then
    skewPlanarHasseDualNonempty inner outer hne
  else
    skewPlanarHasseDualEmpty inner outer ⟨fun c ↦ hne ⟨c.1, c.2⟩⟩

/-- Every skew Young diagram poset `YoungDiagram.SkewCell inner outer` is strongly planar. -/
theorem isStronglyPlanar_skewCell (inner outer : YoungDiagram) :
    Order.IsStronglyPlanar (SkewCell inner outer) :=
  ⟨skewPlanarHasseDual inner outer⟩

/-- **Mészáros–Morales–Striker (2019, Theorem 3.14) for skew Young diagrams**:
for any skew Young diagram `outer / inner`, `Order.PlanarHasseDual.toFlowMap` is an integral
equivalence from `Order.orderPolytope (SkewCell inner outer)` onto the unit-flow polytope of
`(skewPlanarHasseDual inner outer).graph`. -/
theorem isIntegralEquiv_skewCell_flow (inner outer : YoungDiagram) :
    PaperLib.LatticePolytope.IsIntegralEquiv (skewPlanarHasseDual inner outer).toFlowMap
      (Order.orderPolytope (SkewCell inner outer))
      (FlowPolytope.realFlowPolytope
        (skewPlanarHasseDual inner outer).graph.src
        (skewPlanarHasseDual inner outer).graph.dst
        (FlowPolytope.unitNetFlow (skewPlanarHasseDual inner outer).numIntFaces)) :=
  (skewPlanarHasseDual inner outer).isIntegralEquiv_orderPolytope_flowPolytope

/-- For any skew Young diagram `outer / inner`, the order polytope
`Order.orderPolytope (SkewCell inner outer)` is integrally equivalent to the unit-flow polytope of
`(skewPlanarHasseDual inner outer).graph`. -/
theorem integrallyEquivalent_skewCell_flow (inner outer : YoungDiagram) :
    PaperLib.LatticePolytope.IntegrallyEquivalent
      (Order.orderPolytope (SkewCell inner outer))
      (FlowPolytope.realFlowPolytope
        (skewPlanarHasseDual inner outer).graph.src
        (skewPlanarHasseDual inner outer).graph.dst
        (FlowPolytope.unitNetFlow (skewPlanarHasseDual inner outer).numIntFaces)) :=
  (skewPlanarHasseDual inner outer).integrallyEquivalent_orderPolytope_flowPolytope

private lemma skewPlanarHasseDual_numIntFaces_eq (inner outer : YoungDiagram)
    (hne : (outer.cells \ inner.cells).Nonempty) :
    (skewPlanarHasseDual inner outer).numIntFaces = (skewFaceCells inner outer).card := by
  rw [skewPlanarHasseDual, dite_eq_left hne]
  rfl

/-- Concrete witness: the `2 × 2` rectangle `YoungDiagram.ofRowLens [2, 2] / ⊥` has `1` interior
dual face (the unit square) and `Order.IsStronglyPlanar`. -/
theorem skewPlanarHasseDual_twoTwo_bot :
    Order.IsStronglyPlanar (SkewCell ⊥ (YoungDiagram.ofRowLens [2, 2] (by decide))) ∧
      (skewPlanarHasseDual ⊥ (YoungDiagram.ofRowLens [2, 2] (by decide))).numIntFaces = 1 := by
  let inner : YoungDiagram := ⊥
  let outer : YoungDiagram := YoungDiagram.ofRowLens [2, 2] (by decide)
  have hne : (outer.cells \ inner.cells).Nonempty := ⟨(0, 0), by decide⟩
  refine ⟨isStronglyPlanar_skewCell inner outer, ?_⟩
  rw [skewPlanarHasseDual_numIntFaces_eq inner outer hne]
  have hcells : outer.cells \ inner.cells = {(0, 0), (0, 1), (1, 0), (1, 1)} := by decide
  have hmins : skewMinCells inner outer = {(0, 0)} := by
    ext ⟨i, j⟩
    rw [mem_skewMinCells_iff, hcells]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), h1, h2⟩
      · exact ⟨rfl, rfl⟩
      · exfalso; exact h2.elim (by omega) (· (Or.inl ⟨rfl, rfl⟩))
      · exfalso; exact h1.elim (by omega) (· (Or.inl ⟨rfl, rfl⟩))
      · exfalso; exact h1.elim (by omega) (· (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · rintro ⟨rfl, rfl⟩
      exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inl rfl, Or.inl rfl⟩
  have hfirst : skewFirstMin hne = (0, 0) := by
    have hm := skewFirstMin_mem hne
    rw [hmins, Finset.mem_singleton] at hm
    exact hm
  have hset : skewFaceCells inner outer = {(0, 1)} := by
    ext ⟨i, j⟩
    rw [mem_skewFaceCells_iff hne, hcells, hmins, hfirst, Finset.mem_singleton]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hc, ⟨hm, hne_f⟩ | ⟨hj, hl, hdl⟩⟩
      · exact absurd (Prod.ext hm.1 hm.2) hne_f
      · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · omega
        · exact ⟨rfl, rfl⟩
        · omega
        · simp at hdl
    · rintro ⟨rfl, rfl⟩
      exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩),
        Or.inr ⟨by decide, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩⟩
  rw [hset, Finset.card_singleton]

/-- Concrete witness on the `4 × 5` skew shape `(4, 2, 2) / (3, 1)`: it has `4` cells, `2`
interior dual faces, and is strongly planar with order polytope integrally equivalent to its
unit-flow polytope. -/
theorem skewPlanarHasseDual_fourTwoTwo_threeOne :
    Order.IsStronglyPlanar
      (SkewCell (YoungDiagram.ofRowLens [3, 1] (by decide))
        (YoungDiagram.ofRowLens [4, 2, 2] (by decide))) ∧
      Fintype.card
        (SkewCell (YoungDiagram.ofRowLens [3, 1] (by decide))
          (YoungDiagram.ofRowLens [4, 2, 2] (by decide))) = 4 ∧
      (skewPlanarHasseDual
        (YoungDiagram.ofRowLens [3, 1] (by decide))
        (YoungDiagram.ofRowLens [4, 2, 2] (by decide))).numIntFaces = 2 := by
  let inner : YoungDiagram := YoungDiagram.ofRowLens [3, 1] (by decide)
  let outer : YoungDiagram := YoungDiagram.ofRowLens [4, 2, 2] (by decide)
  have hne : (outer.cells \ inner.cells).Nonempty := ⟨(2, 0), by decide⟩
  refine ⟨isStronglyPlanar_skewCell inner outer, ?_, ?_⟩
  · rw [card_skewCell]; decide
  · rw [skewPlanarHasseDual_numIntFaces_eq inner outer hne]
    have hcells : outer.cells \ inner.cells = {(2, 0), (2, 1), (1, 1), (0, 3)} := by decide
    have hmins : skewMinCells inner outer = {(2, 0), (1, 1), (0, 3)} := by
      ext c
      rw [mem_skewMinCells_iff, hcells]
      rcases c with ⟨i, j⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), h1, h2⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exfalso; exact h2.elim (by decide) (· (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (by decide), Or.inl rfl⟩
        · exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), Or.inr (by decide), Or.inr (by decide)⟩
        · exact ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), Or.inl rfl, Or.inr (by decide)⟩
    have hfirst : skewFirstMin hne = (2, 0) := by
      have hmem := skewFirstMin_mem hne
      rw [hmins] at hmem
      have hle := skewFirstMin_le_col hne (by rw [hmins]; simp : (2, 0) ∈ skewMinCells inner outer)
      rcases Finset.mem_insert.mp hmem with h1 | hrest
      · exact h1
      · rcases Finset.mem_insert.mp hrest with h2 | h3
        · rw [h2] at hle; omega
        · rw [Finset.mem_singleton.mp h3] at hle; omega
    have hset : skewFaceCells inner outer = {(1, 1), (0, 3)} := by
      ext c
      rw [mem_skewFaceCells_iff hne, hcells, hmins, hfirst]
      rcases c with ⟨i, j⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hc, ⟨hm, hne_f⟩ | ⟨hj, hl, hdl⟩⟩
        · rcases hm with h1 | h2 | h3
          · exact absurd (Prod.ext h1.1 h1.2) hne_f
          · exact Or.inl h2
          · exact Or.inr h3
        · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
            Or.inl ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), by decide⟩⟩
        · exact ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)),
            Or.inl ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), by decide⟩⟩
    rw [hset]
    decide

end SkewDualAssembly

end YoungDiagram
