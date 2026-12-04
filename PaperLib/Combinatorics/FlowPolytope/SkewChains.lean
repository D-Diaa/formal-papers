module

public import PaperLib.Combinatorics.FlowPolytope.SkewPlanarDual

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ray-Tracing Boundary Chains for Skew Young Diagram Duals

Defines the leftmost (`YoungDiagram.skewTraceOutFrom`) and rightmost
(`YoungDiagram.skewTraceInFrom`) ray-tracing Hasse chains on `SkewCell inner outer`, proves their
chain validity, nodup, and exact edge membership characterizations
(`YoungDiagram.skewTraceOutFrom_mem_iff`, `YoungDiagram.skewTraceInFrom_mem_iff`).

## Main declarations

- **Cover-edge constructors and chain utilities**:
  `YoungDiagram.covBy_bot_skewCell`, `YoungDiagram.covBy_skewCell_top`,
  `YoungDiagram.covBy_skewCell_down`, `YoungDiagram.covBy_skewCell_right`,
  `YoungDiagram.skewIsHasseChain_cons`, `YoungDiagram.skewIsHasseChain_mem_bot_ge`,
  `YoungDiagram.skewIsHasseChain_nodup`.
- **Ray-tracing chains and face boundaries**:
  `YoungDiagram.skewTraceOutFrom`, `YoungDiagram.skewTraceInFrom`,
  `YoungDiagram.skewLastMin`, `YoungDiagram.skewFaceInStart`,
  `YoungDiagram.skewTraceOutFrom_mem_iff`, `YoungDiagram.skewTraceInFrom_mem_iff`.
-/

@[expose] public section

open Finset

namespace YoungDiagram

open PaperLib.YoungDiagram

/-! ### 1. Cover Constructors and Ray-Tracing Chains -/

section SkewChains

/-- Cover relation `⊥ ⋖ Order.toBounded c` for a minimal cell `c ∈ skewMinCells inner outer`. -/
theorem covBy_bot_skewCell {inner outer : YoungDiagram} {c : ℕ × ℕ}
    (hc : c ∈ skewMinCells inner outer) :
    (⊥ : WithTop (WithBot (SkewCell inner outer))) ⋖
      Order.toBounded (⟨c, (mem_skewMinCells_iff.mp hc).1⟩ : SkewCell inner outer) :=
  (skewCell_covBy_iff _ _).mpr (Or.inr (Or.inl ⟨rfl, ⟨c, (mem_skewMinCells_iff.mp hc).1⟩,
    rfl, (mem_skewMinCells_iff_isMin ⟨c, (mem_skewMinCells_iff.mp hc).1⟩).mp hc⟩))

/-- Cover relation `Order.toBounded c ⋖ ⊤` for a maximal cell `c` with no down/right neighbor. -/
theorem covBy_skewCell_top {inner outer : YoungDiagram} {c : ℕ × ℕ}
    (hc : c ∈ outer.cells \ inner.cells)
    (hd : (c.1 + 1, c.2) ∉ outer.cells \ inner.cells)
    (hr : (c.1, c.2 + 1) ∉ outer.cells \ inner.cells) :
    Order.toBounded (⟨c, hc⟩ : SkewCell inner outer) ⋖
      (⊤ : WithTop (WithBot (SkewCell inner outer))) := by
  refine (skewCell_covBy_iff _ _).mpr
    (Or.inr (Or.inr (Or.inl ⟨⟨c, hc⟩, rfl, rfl, fun d hcd ↦ ?_⟩)))
  by_contra hnot
  have hlt : (⟨c, hc⟩ : SkewCell inner outer) < d := hcd.lt_of_not_ge hnot
  rcases Prod.lt_iff.mp hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hd (convex_skew_pub hc d.2 ⟨Nat.le_succ _, le_rfl⟩ ⟨h1, h2⟩)
  · exact hr (convex_skew_pub hc d.2 ⟨le_rfl, Nat.le_succ _⟩ ⟨h1, h2⟩)
where
  convex_skew_pub {a b d : ℕ × ℕ}
      (ha : a ∈ outer.cells \ inner.cells) (hd : d ∈ outer.cells \ inner.cells)
      (hab : a ≤ b) (hbd : b ≤ d) : b ∈ outer.cells \ inner.cells := by
    simp only [Finset.mem_sdiff, mem_cells] at ha hd ⊢
    exact ⟨outer.up_left_mem hbd.1 hbd.2 hd.1, fun hb ↦ ha.2 (inner.up_left_mem hab.1 hab.2 hb)⟩

/-- Cover relation `Order.toBounded (i, j) ⋖ Order.toBounded (i + 1, j)`. -/
theorem covBy_skewCell_down {inner outer : YoungDiagram} {i j : ℕ}
    (hcur : (i, j) ∈ outer.cells \ inner.cells)
    (hdown : (i + 1, j) ∈ outer.cells \ inner.cells) :
    Order.toBounded (⟨(i, j), hcur⟩ : SkewCell inner outer) ⋖
      Order.toBounded (⟨(i + 1, j), hdown⟩ : SkewCell inner outer) :=
  (skewCell_covBy_iff _ _).mpr (Or.inr (Or.inr (Or.inr ⟨⟨(i, j), hcur⟩, ⟨(i + 1, j), hdown⟩,
    rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩)))

/-- Cover relation `Order.toBounded (i, j) ⋖ Order.toBounded (i, j + 1)`. -/
theorem covBy_skewCell_right {inner outer : YoungDiagram} {i j : ℕ}
    (hcur : (i, j) ∈ outer.cells \ inner.cells)
    (hright : (i, j + 1) ∈ outer.cells \ inner.cells) :
    Order.toBounded (⟨(i, j), hcur⟩ : SkewCell inner outer) ⋖
      Order.toBounded (⟨(i, j + 1), hright⟩ : SkewCell inner outer) :=
  (skewCell_covBy_iff _ _).mpr (Or.inr (Or.inr (Or.inr ⟨⟨(i, j), hcur⟩, ⟨(i, j + 1), hright⟩,
    rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩)))

/-- Strict coordinate-sum bound for any skew cell in `outer / inner`. -/
theorem skewCell_sum_lt {inner outer : YoungDiagram} {c : ℕ × ℕ}
    (hc : c ∈ outer.cells \ inner.cells) :
    c.1 + c.2 < outer.colLen 0 + outer.rowLen 0 := by
  have hb := skewCell_bounds ⟨c, hc⟩
  change (⟨c, hc⟩ : SkewCell inner outer).1.1 < outer.colLen 0 ∧
    (⟨c, hc⟩ : SkewCell inner outer).1.2 < outer.rowLen 0 at hb
  dsimp only at hb
  omega

/-- Leftmost chain starting at cell `c` (down-then-right), stopping at `top` if
`stopAtJoin = false`, or stopping at the first cell `(i + 1, j)` with
`(i + 1, j - 1) ∈ outer / inner` if `stopAtJoin = true`. -/
noncomputable def skewTraceOutFrom (inner outer : YoungDiagram) (stopAtJoin : Bool) :
    ℕ × ℕ → List (Order.HasseEdge (SkewCell inner outer)) ×
      WithTop (WithBot (SkewCell inner outer))
  | (i, j) =>
      if hcur : (i, j) ∈ outer.cells \ inner.cells then
        if hdown : (i + 1, j) ∈ outer.cells \ inner.cells then
          let e : Order.HasseEdge (SkewCell inner outer) :=
            ⟨(Order.toBounded ⟨(i, j), hcur⟩, Order.toBounded ⟨(i + 1, j), hdown⟩),
              covBy_skewCell_down hcur hdown⟩
          if stopAtJoin ∧ 0 < j ∧ (i + 1, j - 1) ∈ outer.cells \ inner.cells then
            ([e], Order.toBounded ⟨(i + 1, j), hdown⟩)
          else
            let res := skewTraceOutFrom inner outer stopAtJoin (i + 1, j)
            (e :: res.1, res.2)
        else if hright : (i, j + 1) ∈ outer.cells \ inner.cells then
          let e : Order.HasseEdge (SkewCell inner outer) :=
            ⟨(Order.toBounded ⟨(i, j), hcur⟩, Order.toBounded ⟨(i, j + 1), hright⟩),
              covBy_skewCell_right hcur hright⟩
          let res := skewTraceOutFrom inner outer stopAtJoin (i, j + 1)
          (e :: res.1, res.2)
        else
          ([⟨(Order.toBounded ⟨(i, j), hcur⟩, ⊤), covBy_skewCell_top hcur hdown hright⟩], ⊤)
      else ([], ⊤)
termination_by c => outer.colLen 0 + outer.rowLen 0 - (c.1 + c.2)
decreasing_by
  · have := skewCell_sum_lt hdown; omega
  · have := skewCell_sum_lt hright; omega

/-- Rightmost chain starting at cell `c` (right-then-down), stopping at `top` if
`stopAtJoin = false`, or stopping at the first cell `(i, j + 1)` with
`(i - 1, j + 1) ∈ outer / inner` if `stopAtJoin = true`. -/
noncomputable def skewTraceInFrom (inner outer : YoungDiagram) (stopAtJoin : Bool) :
    ℕ × ℕ → List (Order.HasseEdge (SkewCell inner outer)) ×
      WithTop (WithBot (SkewCell inner outer))
  | (i, j) =>
      if hcur : (i, j) ∈ outer.cells \ inner.cells then
        if hright : (i, j + 1) ∈ outer.cells \ inner.cells then
          let e : Order.HasseEdge (SkewCell inner outer) :=
            ⟨(Order.toBounded ⟨(i, j), hcur⟩, Order.toBounded ⟨(i, j + 1), hright⟩),
              covBy_skewCell_right hcur hright⟩
          if stopAtJoin ∧ 0 < i ∧ (i - 1, j + 1) ∈ outer.cells \ inner.cells then
            ([e], Order.toBounded ⟨(i, j + 1), hright⟩)
          else
            let res := skewTraceInFrom inner outer stopAtJoin (i, j + 1)
            (e :: res.1, res.2)
        else if hdown : (i + 1, j) ∈ outer.cells \ inner.cells then
          let e : Order.HasseEdge (SkewCell inner outer) :=
            ⟨(Order.toBounded ⟨(i, j), hcur⟩, Order.toBounded ⟨(i + 1, j), hdown⟩),
              covBy_skewCell_down hcur hdown⟩
          let res := skewTraceInFrom inner outer stopAtJoin (i + 1, j)
          (e :: res.1, res.2)
        else
          ([⟨(Order.toBounded ⟨(i, j), hcur⟩, ⊤), covBy_skewCell_top hcur hdown hright⟩], ⊤)
      else ([], ⊤)
termination_by c => outer.colLen 0 + outer.rowLen 0 - (c.1 + c.2)
decreasing_by
  · have := skewCell_sum_lt hright; omega
  · have := skewCell_sum_lt hdown; omega

/-- Equational unfolding lemma for `YoungDiagram.skewTraceOutFrom`. -/
theorem skewTraceOutFrom_def (inner outer : YoungDiagram) (stopAtJoin : Bool) (i j : ℕ) :
    skewTraceOutFrom inner outer stopAtJoin (i, j) =
      if hcur : (i, j) ∈ outer.cells \ inner.cells then
        if hdown : (i + 1, j) ∈ outer.cells \ inner.cells then
          let e : Order.HasseEdge (SkewCell inner outer) :=
            ⟨(Order.toBounded ⟨(i, j), hcur⟩, Order.toBounded ⟨(i + 1, j), hdown⟩),
              covBy_skewCell_down hcur hdown⟩
          if stopAtJoin ∧ 0 < j ∧ (i + 1, j - 1) ∈ outer.cells \ inner.cells then
            ([e], Order.toBounded ⟨(i + 1, j), hdown⟩)
          else
            let res := skewTraceOutFrom inner outer stopAtJoin (i + 1, j)
            (e :: res.1, res.2)
        else if hright : (i, j + 1) ∈ outer.cells \ inner.cells then
          let e : Order.HasseEdge (SkewCell inner outer) :=
            ⟨(Order.toBounded ⟨(i, j), hcur⟩, Order.toBounded ⟨(i, j + 1), hright⟩),
              covBy_skewCell_right hcur hright⟩
          let res := skewTraceOutFrom inner outer stopAtJoin (i, j + 1)
          (e :: res.1, res.2)
        else
          ([⟨(Order.toBounded ⟨(i, j), hcur⟩, ⊤), covBy_skewCell_top hcur hdown hright⟩], ⊤)
      else ([], ⊤) := by
  rw [skewTraceOutFrom]

/-- Equational unfolding lemma for `YoungDiagram.skewTraceInFrom`. -/
theorem skewTraceInFrom_def (inner outer : YoungDiagram) (stopAtJoin : Bool) (i j : ℕ) :
    skewTraceInFrom inner outer stopAtJoin (i, j) =
      if hcur : (i, j) ∈ outer.cells \ inner.cells then
        if hright : (i, j + 1) ∈ outer.cells \ inner.cells then
          let e : Order.HasseEdge (SkewCell inner outer) :=
            ⟨(Order.toBounded ⟨(i, j), hcur⟩, Order.toBounded ⟨(i, j + 1), hright⟩),
              covBy_skewCell_right hcur hright⟩
          if stopAtJoin ∧ 0 < i ∧ (i - 1, j + 1) ∈ outer.cells \ inner.cells then
            ([e], Order.toBounded ⟨(i, j + 1), hright⟩)
          else
            let res := skewTraceInFrom inner outer stopAtJoin (i, j + 1)
            (e :: res.1, res.2)
        else if hdown : (i + 1, j) ∈ outer.cells \ inner.cells then
          let e : Order.HasseEdge (SkewCell inner outer) :=
            ⟨(Order.toBounded ⟨(i, j), hcur⟩, Order.toBounded ⟨(i + 1, j), hdown⟩),
              covBy_skewCell_down hcur hdown⟩
          let res := skewTraceInFrom inner outer stopAtJoin (i + 1, j)
          (e :: res.1, res.2)
        else
          ([⟨(Order.toBounded ⟨(i, j), hcur⟩, ⊤), covBy_skewCell_top hcur hdown hright⟩], ⊤)
      else ([], ⊤) := by
  rw [skewTraceInFrom]

/-- Base step of `YoungDiagram.skewTraceOutFrom` when `c` lies outside `outer / inner`. -/
@[simp]
theorem skewTraceOutFrom_of_not_mem {inner outer : YoungDiagram} (stopAtJoin : Bool)
    {c : ℕ × ℕ} (hc : c ∉ outer.cells \ inner.cells) :
    skewTraceOutFrom inner outer stopAtJoin c = ([], ⊤) := by
  rw [skewTraceOutFrom, dite_eq_right hc]

/-- Base step of `YoungDiagram.skewTraceInFrom` when `c` lies outside `outer / inner`. -/
@[simp]
theorem skewTraceInFrom_of_not_mem {inner outer : YoungDiagram} (stopAtJoin : Bool)
    {c : ℕ × ℕ} (hc : c ∉ outer.cells \ inner.cells) :
    skewTraceInFrom inner outer stopAtJoin c = ([], ⊤) := by
  rw [skewTraceInFrom, dite_eq_right hc]

/-- Prepending a matching edge `e` onto an `Order.IsHasseChain` yields an `Order.IsHasseChain`. -/
theorem skewIsHasseChain_cons {P : Type*} [PartialOrder P]
    {e : Order.HasseEdge P} {L : List (Order.HasseEdge P)} {b : WithTop (WithBot P)}
    (hL : Order.IsHasseChain L e.top b) :
    Order.IsHasseChain (e :: L) e.bot b := by
  rcases hL with ⟨hne, hchain, hhead, hlast⟩
  cases L with
  | nil => exact absurd rfl hne
  | cons e' t =>
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead
    refine ⟨List.cons_ne_nil _ _, List.isChain_cons_cons.mpr ⟨hhead.symm, hchain⟩, rfl, ?_⟩
    simpa using hlast

/-- Every edge in an `Order.IsHasseChain L a b` has lower endpoint `≥ a`. -/
theorem skewIsHasseChain_mem_bot_ge {P : Type*} [PartialOrder P]
    {L : List (Order.HasseEdge P)} {a b : WithTop (WithBot P)} (hL : Order.IsHasseChain L a b)
    {e : Order.HasseEdge P} (he : e ∈ L) : a ≤ e.bot := by
  induction L generalizing a with
  | nil => simp at he
  | cons x t ih =>
    rcases hL with ⟨_, hchain, hhead, hlast⟩
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead
    rcases List.mem_cons.mp he with rfl | he_t
    · exact hhead.symm.le
    · cases t with
      | nil => simp at he_t
      | cons y t' =>
        rw [List.isChain_cons_cons] at hchain
        have hhead' : Option.map Order.HasseEdge.bot (y :: t').head? = some x.top := by
          simpa only [List.head?_cons, Option.map_some, Option.some.injEq] using hchain.1.symm
        exact (hhead ▸ x.le).trans (ih ⟨List.cons_ne_nil _ _, hchain.2, hhead',
          by simpa using hlast⟩ he_t)

/-- Every `Order.IsHasseChain` is duplicate-free. -/
theorem skewIsHasseChain_nodup {P : Type*} [PartialOrder P]
    {L : List (Order.HasseEdge P)} {a b : WithTop (WithBot P)} (hL : Order.IsHasseChain L a b) :
    L.Nodup := by
  rcases hL with ⟨_, hchain, hhead, hlast⟩
  induction L generalizing a with
  | nil => exact List.nodup_nil
  | cons e L ih =>
    cases L with
    | nil => exact List.nodup_singleton e
    | cons e' t =>
      rw [List.isChain_cons_cons] at hchain
      have hhead' : Option.map Order.HasseEdge.bot (e' :: t).head? = some e.top := by
        simpa only [List.head?_cons, Option.map_some, Option.some.injEq] using hchain.1.symm
      have htail : Order.IsHasseChain (e' :: t) e.top b :=
        ⟨List.cons_ne_nil _ _, hchain.2, hhead', by simpa using hlast⟩
      rw [List.nodup_cons]
      exact ⟨fun hm ↦ not_lt_of_ge (skewIsHasseChain_mem_bot_ge htail hm) e.lt,
        ih (List.cons_ne_nil _ _) hchain.2 hhead' (by simpa using hlast)⟩

/-- Validity of `YoungDiagram.skewTraceOutFrom`. -/
theorem skewTraceOutFrom_valid {inner outer : YoungDiagram} (stopAtJoin : Bool)
    {c : ℕ × ℕ} (hc : c ∈ outer.cells \ inner.cells) :
    let res := skewTraceOutFrom inner outer stopAtJoin c
    Order.IsHasseChain res.1 (Order.toBounded ⟨c, hc⟩) res.2 ∧
      (stopAtJoin = false → res.2 = ⊤) := by
  induction n : outer.colLen 0 + outer.rowLen 0 - (c.1 + c.2)
      using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    rcases c with ⟨i, j⟩
    have hlt : i + j < outer.colLen 0 + outer.rowLen 0 := skewCell_sum_lt hc
    dsimp only
    rw [skewTraceOutFrom, dite_eq_left hc]
    by_cases hdown : (i + 1, j) ∈ outer.cells \ inner.cells
    · rw [dite_eq_left hdown]
      by_cases hstop : stopAtJoin ∧ 0 < j ∧ (i + 1, j - 1) ∈ outer.cells \ inner.cells
      · rw [ite_eq_left hstop]
        exact ⟨⟨List.cons_ne_nil _ _, List.isChain_singleton _, rfl, rfl⟩,
          fun h ↦ by simp [h] at hstop⟩
      · rw [ite_eq_right hstop]
        have hsum := skewCell_sum_lt hdown
        obtain ⟨hch, htop⟩ := ih (outer.colLen 0 + outer.rowLen 0 - ((i + 1) + j))
          (by dsimp at n; omega) hdown rfl
        exact ⟨skewIsHasseChain_cons hch, htop⟩
    · rw [dite_eq_right hdown]
      by_cases hright : (i, j + 1) ∈ outer.cells \ inner.cells
      · rw [dite_eq_left hright]
        have hsum := skewCell_sum_lt hright
        obtain ⟨hch, htop⟩ := ih (outer.colLen 0 + outer.rowLen 0 - (i + (j + 1)))
          (by dsimp at n; omega) hright rfl
        exact ⟨skewIsHasseChain_cons hch, htop⟩
      · rw [dite_eq_right hright]
        exact ⟨⟨List.cons_ne_nil _ _, List.isChain_singleton _, rfl, rfl⟩, fun _ ↦ rfl⟩

/-- Validity of `YoungDiagram.skewTraceInFrom`. -/
theorem skewTraceInFrom_valid {inner outer : YoungDiagram} (stopAtJoin : Bool)
    {c : ℕ × ℕ} (hc : c ∈ outer.cells \ inner.cells) :
    let res := skewTraceInFrom inner outer stopAtJoin c
    Order.IsHasseChain res.1 (Order.toBounded ⟨c, hc⟩) res.2 ∧
      (stopAtJoin = false → res.2 = ⊤) := by
  induction n : outer.colLen 0 + outer.rowLen 0 - (c.1 + c.2)
      using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    rcases c with ⟨i, j⟩
    have hlt : i + j < outer.colLen 0 + outer.rowLen 0 := skewCell_sum_lt hc
    dsimp only
    rw [skewTraceInFrom, dite_eq_left hc]
    by_cases hright : (i, j + 1) ∈ outer.cells \ inner.cells
    · rw [dite_eq_left hright]
      by_cases hstop : stopAtJoin ∧ 0 < i ∧ (i - 1, j + 1) ∈ outer.cells \ inner.cells
      · rw [ite_eq_left hstop]
        exact ⟨⟨List.cons_ne_nil _ _, List.isChain_singleton _, rfl, rfl⟩,
          fun h ↦ by simp [h] at hstop⟩
      · rw [ite_eq_right hstop]
        have hsum := skewCell_sum_lt hright
        obtain ⟨hch, htop⟩ := ih (outer.colLen 0 + outer.rowLen 0 - (i + (j + 1)))
          (by dsimp at n; omega) hright rfl
        exact ⟨skewIsHasseChain_cons hch, htop⟩
    · rw [dite_eq_right hright]
      by_cases hdown : (i + 1, j) ∈ outer.cells \ inner.cells
      · rw [dite_eq_left hdown]
        have hsum := skewCell_sum_lt hdown
        obtain ⟨hch, htop⟩ := ih (outer.colLen 0 + outer.rowLen 0 - ((i + 1) + j))
          (by dsimp at n; omega) hdown rfl
        exact ⟨skewIsHasseChain_cons hch, htop⟩
      · rw [dite_eq_right hdown]
        exact ⟨⟨List.cons_ne_nil _ _, List.isChain_singleton _, rfl, rfl⟩, fun _ ↦ rfl⟩

/-- Injectivity of `YoungDiagram.skewOptToSrcIdx` on valid roots. -/
theorem skewOptToSrcIdx_inj {inner outer : YoungDiagram} {o₁ o₂ : Option (ℕ × ℕ)}
    (h₁ : ∀ w, o₁ = some w → w ∈ skewFaceCells inner outer)
    (h₂ : ∀ w, o₂ = some w → w ∈ skewFaceCells inner outer)
    (h : skewOptToSrcIdx (inner := inner) (outer := outer) o₁ = skewOptToSrcIdx o₂) :
    o₁ = o₂ := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => rfl
    | some w₂ =>
      rw [skewOptToSrcIdx_none, skewOptToSrcIdx_some_of_mem (h₂ w₂ rfl)] at h
      exact absurd h.symm (Fin.castSucc_pos (Fin.succ_pos _)).ne'
  | some w₁ =>
    cases o₂ with
    | none =>
      rw [skewOptToSrcIdx_none, skewOptToSrcIdx_some_of_mem (h₁ w₁ rfl)] at h
      exact absurd h (Fin.castSucc_pos (Fin.succ_pos _)).ne'
    | some w₂ =>
      have hw₁ := h₁ w₁ rfl
      have hw₂ := h₂ w₂ rfl
      rw [skewOptToSrcIdx_some_of_mem hw₁, skewOptToSrcIdx_some_of_mem hw₂] at h
      have hidx : skewIdxOfFaceCell inner outer hw₁ = skewIdxOfFaceCell inner outer hw₂ :=
        Fin.succ_injective _ (Fin.castSucc_injective _ h)
      have hcell := congrArg (skewFaceCellOfIdx inner outer) hidx
      rw [skewFaceCellOfIdx_idxOf, skewFaceCellOfIdx_idxOf] at hcell
      exact congrArg some hcell

/-- Injectivity of `YoungDiagram.skewOptToDstIdx` on valid roots. -/
theorem skewOptToDstIdx_inj {inner outer : YoungDiagram} {o₁ o₂ : Option (ℕ × ℕ)}
    (h₁ : ∀ w, o₁ = some w → w ∈ skewFaceCells inner outer)
    (h₂ : ∀ w, o₂ = some w → w ∈ skewFaceCells inner outer)
    (h : skewOptToDstIdx (inner := inner) (outer := outer) o₁ = skewOptToDstIdx o₂) :
    o₁ = o₂ := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => rfl
    | some w₂ =>
      rw [skewOptToDstIdx_none, skewOptToDstIdx_some_of_mem (h₂ w₂ rfl)] at h
      exact absurd h.symm (Fin.castSucc_lt_last _).ne
  | some w₁ =>
    cases o₂ with
    | none =>
      rw [skewOptToDstIdx_none, skewOptToDstIdx_some_of_mem (h₁ w₁ rfl)] at h
      exact absurd h (Fin.castSucc_lt_last _).ne
    | some w₂ =>
      have hw₁ := h₁ w₁ rfl
      have hw₂ := h₂ w₂ rfl
      rw [skewOptToDstIdx_some_of_mem hw₁, skewOptToDstIdx_some_of_mem hw₂] at h
      have hidx : skewIdxOfFaceCell inner outer hw₁ = skewIdxOfFaceCell inner outer hw₂ :=
        Fin.succ_injective _ (Fin.castSucc_injective _ h)
      have hcell := congrArg (skewFaceCellOfIdx inner outer) hidx
      rw [skewFaceCellOfIdx_idxOf, skewFaceCellOfIdx_idxOf] at hcell
      exact congrArg some hcell

private lemma skewTraceOutFrom_step_mem {inner outer : YoungDiagram} (stopAtJoin : Bool)
    {i j : ℕ} (hcur : (i, j) ∈ outer.cells \ inner.cells)
    (hdown : (i + 1, j) ∈ outer.cells \ inner.cells)
    (hnojoin : ¬ (stopAtJoin ∧ 0 < j ∧ (i + 1, j - 1) ∈ outer.cells \ inner.cells))
    {e : Order.HasseEdge (SkewCell inner outer)} :
    e ∈ (skewTraceOutFrom inner outer stopAtJoin (i + 1, j)).1 →
      e ∈ (skewTraceOutFrom inner outer stopAtJoin (i, j)).1 := by
  intro he
  rw [skewTraceOutFrom, dite_eq_left hcur, dite_eq_left hdown, ite_eq_right hnojoin]
  exact List.mem_cons_of_mem _ he

private lemma skewTraceOutFrom_step_right_mem {inner outer : YoungDiagram} (stopAtJoin : Bool)
    {i j : ℕ} (hcur : (i, j) ∈ outer.cells \ inner.cells)
    (hndown : (i + 1, j) ∉ outer.cells \ inner.cells)
    (hright : (i, j + 1) ∈ outer.cells \ inner.cells)
    {e : Order.HasseEdge (SkewCell inner outer)} :
    e ∈ (skewTraceOutFrom inner outer stopAtJoin (i, j + 1)).1 →
      e ∈ (skewTraceOutFrom inner outer stopAtJoin (i, j)).1 := by
  intro he
  rw [skewTraceOutFrom, dite_eq_left hcur, dite_eq_right hndown, dite_eq_left hright]
  exact List.mem_cons_of_mem _ he

private lemma skewTraceOutFrom_head_mem {inner outer : YoungDiagram} (stopAtJoin : Bool)
    {c : ℕ × ℕ} (hc : c ∈ outer.cells \ inner.cells)
    (e : Order.HasseEdge (SkewCell inner outer))
    (hbot : e.bot = Order.toBounded ⟨c, hc⟩)
    (htop : e.top = ⊤ ∨ ∃ b : SkewCell inner outer, e.top = Order.toBounded b ∧
      (b.1.1 = c.1 + 1 ∧ b.1.2 = c.2 ∨
        b.1.1 = c.1 ∧ b.1.2 = c.2 + 1 ∧ (c.1 + 1, c.2) ∉ outer.cells \ inner.cells)) :
    e ∈ (skewTraceOutFrom inner outer stopAtJoin c).1 := by
  rcases c with ⟨i, j⟩
  rw [skewTraceOutFrom, dite_eq_left hc]
  rcases htop with htop | ⟨b, htop, ⟨hi, hj⟩ | ⟨hi, hj, hndown⟩⟩
  · have hnd : (i + 1, j) ∉ outer.cells \ inner.cells := fun hm ↦ by
      have hcov := e.covBy
      rw [hbot, htop] at hcov
      exact hcov.2 ((Order.toBounded_lt_iff (⟨(i, j), hc⟩ : SkewCell inner outer)
          ⟨(i + 1, j), hm⟩).mpr
        (Prod.lt_iff.mpr (Or.inl ⟨Nat.lt_succ_self _, le_rfl⟩))) (Order.toBounded_lt_top _)
    have hnr : (i, j + 1) ∉ outer.cells \ inner.cells := fun hm ↦ by
      have hcov := e.covBy
      rw [hbot, htop] at hcov
      exact hcov.2 ((Order.toBounded_lt_iff (⟨(i, j), hc⟩ : SkewCell inner outer)
          ⟨(i, j + 1), hm⟩).mpr
        (Prod.lt_iff.mpr (Or.inr ⟨le_rfl, Nat.lt_succ_self _⟩))) (Order.toBounded_lt_top _)
    rw [dite_eq_right hnd, dite_eq_right hnr]
    have heq : e = ⟨(Order.toBounded ⟨(i, j), hc⟩, ⊤), covBy_skewCell_top hc hnd hnr⟩ := by
      ext1; exact Prod.ext hbot htop
    simp [heq]
  · dsimp only at hi hj
    have hdown : (i + 1, j) ∈ outer.cells \ inner.cells := by rw [← hi, ← hj]; exact b.2
    rw [dite_eq_left hdown]
    have heq : e = ⟨(Order.toBounded ⟨(i, j), hc⟩, Order.toBounded ⟨(i + 1, j), hdown⟩),
        covBy_skewCell_down hc hdown⟩ := by
      ext1; refine Prod.ext hbot ?_
      change e.top = Order.toBounded ⟨(i + 1, j), hdown⟩
      rw [htop]; exact congrArg Order.toBounded (Subtype.ext (Prod.ext hi hj))
    split_ifs <;> simp [heq]
  · dsimp only at hi hj hndown
    have hright : (i, j + 1) ∈ outer.cells \ inner.cells := by rw [← hi, ← hj]; exact b.2
    rw [dite_eq_right hndown, dite_eq_left hright]
    have heq : e = ⟨(Order.toBounded ⟨(i, j), hc⟩, Order.toBounded ⟨(i, j + 1), hright⟩),
        covBy_skewCell_right hc hright⟩ := by
      ext1; refine Prod.ext hbot ?_
      change e.top = Order.toBounded ⟨(i, j + 1), hright⟩
      rw [htop]; exact congrArg Order.toBounded (Subtype.ext (Prod.ext hi hj))
    simp [heq]

private lemma skewSrcRoot_eq_none_of_mem_sdiff {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) {c : ℕ × ℕ}
    (hc : c ∈ outer.cells \ inner.cells) (h : skewSrcRoot hne c = none) :
    c = skewFirstMin hne ∨
      (0 < c.2 ∧ (c.1, c.2 - 1) ∈ outer.cells \ inner.cells ∧
        skewSrcRoot hne (c.1, c.2 - 1) = none) ∨
      ((c.2 = 0 ∨ (c.1, c.2 - 1) ∉ outer.cells \ inner.cells) ∧
        0 < c.1 ∧ (c.1 - 1, c.2) ∈ outer.cells \ inner.cells ∧
        skewSrcRoot hne (c.1 - 1, c.2) = none) := by
  rcases c with ⟨i, j⟩
  rw [skewSrcRoot_def] at h
  by_cases hW : (i, j) ∈ skewFaceCells inner outer
  · rw [ite_eq_left hW] at h; cases h
  · rw [ite_eq_right hW] at h
    by_cases hf : (i, j) = skewFirstMin hne
    · exact Or.inl hf
    · rw [ite_eq_right hf] at h
      by_cases hl : 0 < j ∧ (i, j - 1) ∈ outer.cells \ inner.cells
      · rw [ite_eq_left hl] at h; exact Or.inr (Or.inl ⟨hl.1, hl.2, h⟩)
      · rw [ite_eq_right hl] at h
        by_cases hu : 0 < i ∧ (i - 1, j) ∈ outer.cells \ inner.cells
        · rw [ite_eq_left hu] at h
          have hl' : j = 0 ∨ (i, j - 1) ∉ outer.cells \ inner.cells := by
            by_cases hj : j = 0
            · exact Or.inl hj
            · exact Or.inr fun hm ↦ hl ⟨Nat.pos_of_ne_zero hj, hm⟩
          exact Or.inr (Or.inr ⟨hl', hu.1, hu.2, h⟩)
        · exfalso
          rw [mem_skewFaceCells_iff hne] at hW
          have hup' : i = 0 ∨ (i - 1, j) ∉ outer.cells \ inner.cells := by
            by_cases hi : i = 0
            · exact Or.inl hi
            · exact Or.inr fun hm ↦ hu ⟨Nat.pos_of_ne_zero hi, hm⟩
          have hleft' : j = 0 ∨ (i, j - 1) ∉ outer.cells \ inner.cells := by
            by_cases hj : j = 0
            · exact Or.inl hj
            · exact Or.inr fun hm ↦ hl ⟨Nat.pos_of_ne_zero hj, hm⟩
          exact hW ⟨hc, Or.inl ⟨mem_skewMinCells_iff.mpr ⟨hc, hup', hleft'⟩, hf⟩⟩

private lemma skewSrcRoot_eq_some_of_ne {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) {c w : ℕ × ℕ}
    (hc : c ∈ outer.cells \ inner.cells) (h : skewSrcRoot hne c = some w) (hne_cw : c ≠ w) :
    (0 < c.2 ∧ (c.1, c.2 - 1) ∈ outer.cells \ inner.cells ∧
      skewSrcRoot hne (c.1, c.2 - 1) = some w) ∨
    ((c.2 = 0 ∨ (c.1, c.2 - 1) ∉ outer.cells \ inner.cells) ∧
      0 < c.1 ∧ (c.1 - 1, c.2) ∈ outer.cells \ inner.cells ∧
      skewSrcRoot hne (c.1 - 1, c.2) = some w) := by
  rcases c with ⟨i, j⟩
  rw [skewSrcRoot_def] at h
  by_cases hW : (i, j) ∈ skewFaceCells inner outer
  · rw [ite_eq_left hW, Option.some.injEq] at h; exact absurd h hne_cw
  · rw [ite_eq_right hW] at h
    by_cases hf : (i, j) = skewFirstMin hne
    · rw [ite_eq_left hf] at h; cases h
    · rw [ite_eq_right hf] at h
      by_cases hl : 0 < j ∧ (i, j - 1) ∈ outer.cells \ inner.cells
      · rw [ite_eq_left hl] at h; exact Or.inl ⟨hl.1, hl.2, h⟩
      · rw [ite_eq_right hl] at h
        by_cases hu : 0 < i ∧ (i - 1, j) ∈ outer.cells \ inner.cells
        · rw [ite_eq_left hu] at h
          have hl' : j = 0 ∨ (i, j - 1) ∉ outer.cells \ inner.cells := by
            by_cases hj : j = 0
            · exact Or.inl hj
            · exact Or.inr fun hm ↦ hl ⟨Nat.pos_of_ne_zero hj, hm⟩
          exact Or.inr ⟨hl', hu.1, hu.2, h⟩
        · exfalso
          rw [mem_skewFaceCells_iff hne] at hW
          have hup' : i = 0 ∨ (i - 1, j) ∉ outer.cells \ inner.cells := by
            by_cases hi : i = 0
            · exact Or.inl hi
            · exact Or.inr fun hm ↦ hu ⟨Nat.pos_of_ne_zero hi, hm⟩
          have hleft' : j = 0 ∨ (i, j - 1) ∉ outer.cells \ inner.cells := by
            by_cases hj : j = 0
            · exact Or.inl hj
            · exact Or.inr fun hm ↦ hl ⟨Nat.pos_of_ne_zero hj, hm⟩
          exact hW ⟨hc, Or.inl ⟨mem_skewMinCells_iff.mpr ⟨hc, hup', hleft'⟩, hf⟩⟩

/-- Exact edge-membership characterization for `YoungDiagram.skewTraceOutFrom`. -/
theorem skewTraceOutFrom_mem_iff {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) (stopAtJoin : Bool)
    (c₀ : ℕ × ℕ) (hc₀ : c₀ ∈ outer.cells \ inner.cells)
    (htarget : (stopAtJoin = false ∧ c₀ = skewFirstMin hne) ∨
      (stopAtJoin = true ∧ c₀ ∈ skewFaceCells inner outer))
    {e : Order.HasseEdge (SkewCell inner outer)} :
    e ∈ (skewTraceOutFrom inner outer stopAtJoin c₀).1 ↔
      skewEdgeSrc hne e = skewOptToSrcIdx (if stopAtJoin then some c₀ else none) ∧
        e.top ≠ Order.toBounded ⟨c₀, hc₀⟩ := by
  have hsrc_c₀ : skewSrcRoot hne c₀ = (if stopAtJoin then some c₀ else none) := by
    rcases htarget with ⟨rfl, rfl⟩ | ⟨rfl, hc₀W⟩
    · exact skewSrcRoot_firstMin hne
    · exact skewSrcRoot_eq_self_of_mem_faceCells hne hc₀W
  have htarget_valid : ∀ w, (if stopAtJoin then some c₀ else none) = some w →
      w ∈ skewFaceCells inner outer := fun w hw ↦ by
    rcases htarget with ⟨rfl, _⟩ | ⟨rfl, hc₀W⟩
    · cases hw
    · simp only [↓reduceIte, Option.some.injEq] at hw
      exact hw ▸ hc₀W
  have hfwd : ∀ (n : ℕ) (c : ℕ × ℕ) (hc : c ∈ outer.cells \ inner.cells),
      outer.colLen 0 + outer.rowLen 0 - (c.1 + c.2) = n →
      c₀.1 ≤ c.1 ∧ c₀.2 ≤ c.2 →
      skewSrcRoot hne c = (if stopAtJoin then some c₀ else none) →
      e ∈ (skewTraceOutFrom inner outer stopAtJoin c).1 →
      skewEdgeSrc hne e = skewOptToSrcIdx (if stopAtJoin then some c₀ else none) ∧
        e.top ≠ Order.toBounded ⟨c₀, hc₀⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro c hc hn hle hsrc he
      rcases c with ⟨i, j⟩
      have hne_top_down : ∀ (hdown : (i + 1, j) ∈ outer.cells \ inner.cells),
          Order.toBounded (⟨(i + 1, j), hdown⟩ : SkewCell inner outer) ≠
            Order.toBounded ⟨c₀, hc₀⟩ := fun hdown heq ↦ by
        have h1 : i + 1 = c₀.1 := congrArg (fun u : SkewCell inner outer ↦ u.1.1)
          (Option.some.inj (Option.some.inj heq))
        dsimp at hle; omega
      have hne_top_right : ∀ (hright : (i, j + 1) ∈ outer.cells \ inner.cells),
          Order.toBounded (⟨(i, j + 1), hright⟩ : SkewCell inner outer) ≠
            Order.toBounded ⟨c₀, hc₀⟩ := fun hright heq ↦ by
        have h1 : j + 1 = c₀.2 := congrArg (fun u : SkewCell inner outer ↦ u.1.2)
          (Option.some.inj (Option.some.inj heq))
        dsimp at hle; omega
      rw [skewTraceOutFrom, dite_eq_left hc] at he
      by_cases hdown : (i + 1, j) ∈ outer.cells \ inner.cells
      · rw [dite_eq_left hdown] at he
        by_cases hstop : stopAtJoin ∧ 0 < j ∧ (i + 1, j - 1) ∈ outer.cells \ inner.cells
        · rw [ite_eq_left hstop, List.mem_singleton] at he
          subst he
          refine ⟨?_, hne_top_down hdown⟩
          have hnotR : ¬ ((j : ℕ) = j + 1 ∧ (i + 1, j) ∈ outer.cells \ inner.cells) :=
            fun h ↦ by omega
          rw [skewEdgeSrc_cell, dite_eq_right hnotR, hsrc]
        · rw [ite_eq_right hstop, List.mem_cons] at he
          rcases he with rfl | he_tail
          · refine ⟨?_, hne_top_down hdown⟩
            have hnotR : ¬ ((j : ℕ) = j + 1 ∧ (i + 1, j) ∈ outer.cells \ inner.cells) :=
              fun h ↦ by omega
            rw [skewEdgeSrc_cell, dite_eq_right hnotR, hsrc]
          · have hnoleft : j = 0 ∨ (i + 1, j - 1) ∉ outer.cells \ inner.cells := by
              by_cases hj0 : j = 0
              · exact Or.inl hj0
              · right; intro hl
                rcases htarget with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · have hposj := Nat.pos_of_ne_zero hj0
                  obtain ⟨w, _, _, _, hsome, _⟩ := skewSrcRoot_eq_dstRoot_of_corner hne
                    (by rw [Nat.sub_add_cancel hposj]; exact hc) hl
                    (by rw [Nat.sub_add_cancel hposj]; exact hdown)
                  rw [Nat.sub_add_cancel hposj, hsrc] at hsome
                  cases hsome
                · exact hstop ⟨rfl, Nat.pos_of_ne_zero hj0, hl⟩
            have hsum := skewCell_sum_lt hdown
            exact ih (outer.colLen 0 + outer.rowLen 0 - ((i + 1) + j))
              (by dsimp at hn; omega) (i + 1, j) hdown rfl ⟨by dsimp at hle; omega, hle.2⟩
              ((skewSrcRoot_step_down hne hc hdown hnoleft).trans hsrc) he_tail
      · rw [dite_eq_right hdown] at he
        by_cases hright : (i, j + 1) ∈ outer.cells \ inner.cells
        · rw [dite_eq_left hright, List.mem_cons] at he
          rcases he with rfl | he_tail
          · refine ⟨?_, hne_top_right hright⟩
            have hnotR : ¬ (j + 1 = j + 1 ∧ (i + 1, j) ∈ outer.cells \ inner.cells) :=
              fun h ↦ hdown h.2
            rw [skewEdgeSrc_cell, dite_eq_right hnotR, hsrc]
          · have hsum := skewCell_sum_lt hright
            exact ih (outer.colLen 0 + outer.rowLen 0 - (i + (j + 1)))
              (by dsimp at hn; omega) (i, j + 1) hright rfl ⟨hle.1, by dsimp at hle; omega⟩
              ((skewSrcRoot_step_right hne hc hright hdown).trans hsrc) he_tail
        · rw [dite_eq_right hright, List.mem_singleton] at he
          subst he
          refine ⟨?_, fun hbot ↦ Order.toBounded_ne_top _ hbot.symm⟩
          rw [skewEdgeSrc_top, hsrc]
  have hbwd_reach : ∀ (m : ℕ) (a : ℕ × ℕ) (ha : a ∈ outer.cells \ inner.cells),
      a.1 + a.2 = m →
      skewSrcRoot hne a = (if stopAtJoin then some c₀ else none) →
      ∀ e : Order.HasseEdge (SkewCell inner outer),
        e ∈ (skewTraceOutFrom inner outer stopAtJoin a).1 →
        e ∈ (skewTraceOutFrom inner outer stopAtJoin c₀).1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro a ha hm hsrc_a e he_a
      rcases htarget with ⟨rfl, rfl⟩ | ⟨rfl, hc₀W⟩
      · simp only [Bool.false_eq_true, ↓reduceIte] at hsrc_a
        rcases skewSrcRoot_eq_none_of_mem_sdiff hne ha hsrc_a with rfl | hL | hU
        · exact he_a
        · rcases hL with ⟨hj_pos, hleft, hsrc_left⟩
          have hndown : (a.1 + 1, a.2 - 1) ∉ outer.cells \ inner.cells := fun hbr ↦ by
            have hW : a ∈ skewFaceCells inner outer :=
              (mem_skewFaceCells_iff hne).mpr ⟨ha, Or.inr ⟨hj_pos, hleft, hbr⟩⟩
            rw [skewSrcRoot_eq_self_of_mem_faceCells hne hW] at hsrc_a
            cases hsrc_a
          have hstep := skewTraceOutFrom_step_right_mem false hleft hndown
            (by rw [Nat.sub_add_cancel hj_pos]; exact ha) (by
              rw [Nat.sub_add_cancel hj_pos]; exact he_a)
          exact ih (a.1 + (a.2 - 1)) (by omega) (a.1, a.2 - 1) hleft rfl hsrc_left e hstep
        · rcases hU with ⟨_, hi_pos, hup, hsrc_up⟩
          have hstep := skewTraceOutFrom_step_mem false hup
            (by rw [Nat.sub_add_cancel hi_pos]; exact ha) (by simp) (by
              rw [Nat.sub_add_cancel hi_pos]; exact he_a)
          exact ih ((a.1 - 1) + a.2) (by omega) (a.1 - 1, a.2) hup rfl hsrc_up e hstep
      · simp only [↓reduceIte] at hsrc_a
        by_cases heq : a = c₀
        · subst heq; exact he_a
        · rcases skewSrcRoot_eq_some_of_ne hne ha hsrc_a heq with hL | hU
          · rcases hL with ⟨hj_pos, hleft, hsrc_left⟩
            have hndown : (a.1 + 1, a.2 - 1) ∉ outer.cells \ inner.cells := fun hbr ↦ by
              have hW : a ∈ skewFaceCells inner outer :=
                (mem_skewFaceCells_iff hne).mpr ⟨ha, Or.inr ⟨hj_pos, hleft, hbr⟩⟩
              rw [skewSrcRoot_eq_self_of_mem_faceCells hne hW, Option.some.injEq] at hsrc_a
              exact heq hsrc_a
            have hstep := skewTraceOutFrom_step_right_mem true hleft hndown
              (by rw [Nat.sub_add_cancel hj_pos]; exact ha) (by
                rw [Nat.sub_add_cancel hj_pos]; exact he_a)
            exact ih (a.1 + (a.2 - 1)) (by omega) (a.1, a.2 - 1) hleft rfl hsrc_left e hstep
          · rcases hU with ⟨hnl, hi_pos, hup, hsrc_up⟩
            have hnojoin : ¬ (true = true ∧ 0 < a.2 ∧
                (a.1 - 1 + 1, a.2 - 1) ∈ outer.cells \ inner.cells) := by
              rintro ⟨_, _, hmem⟩
              rw [Nat.sub_add_cancel hi_pos] at hmem
              exact hnl.elim (by omega) (· hmem)
            have hstep := skewTraceOutFrom_step_mem true hup
              (by rw [Nat.sub_add_cancel hi_pos]; exact ha) hnojoin (by
                rw [Nat.sub_add_cancel hi_pos]; exact he_a)
            exact ih ((a.1 - 1) + a.2) (by omega) (a.1 - 1, a.2) hup rfl hsrc_up e hstep
  constructor
  · exact fun he ↦ hfwd _ c₀ hc₀ rfl ⟨le_rfl, le_rfl⟩ hsrc_c₀ he
  · rintro ⟨hsrc_e, hnot_c₀⟩
    rcases e with ⟨⟨u, v⟩, huv⟩
    rcases (skewCell_covBy_iff u v).mp huv with
      ⟨rfl, rfl, hem⟩ | ⟨rfl, b, rfl, hb⟩ | ⟨a, rfl, rfl, _⟩ | ⟨a, b, rfl, rfl, hstep⟩
    · exact False.elim (hem.elim ⟨c₀, hc₀⟩)
    · exfalso
      rw [skewEdgeSrc_bot] at hsrc_e
      by_cases hbW : b.1 ∈ skewFaceCells inner outer
      · have hsome := skewOptToSrcIdx_inj
          (fun _ h ↦ by simp only [Option.some.injEq] at h; exact h ▸ hbW)
          htarget_valid hsrc_e
        rcases htarget with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · cases hsome
        · simp only [↓reduceIte, Option.some.injEq] at hsome
          exact hnot_c₀ (congrArg Order.toBounded (Subtype.ext hsome))
      · have hzero : skewOptToSrcIdx (inner := inner) (outer := outer) (some b.1) = 0 :=
          skewOptToSrcIdx_some_of_not_mem hbW
        rw [hzero] at hsrc_e
        rcases htarget with ⟨rfl, rfl⟩ | ⟨rfl, hc₀W⟩
        · have hb_min : b.1 ∈ skewMinCells inner outer := (mem_skewMinCells_iff_isMin b).mpr hb
          have hb_first : b.1 = skewFirstMin hne := by
            by_contra hne_b
            exact hbW ((mem_skewFaceCells_iff hne).mpr ⟨b.2, Or.inl ⟨hb_min, hne_b⟩⟩)
          exact hnot_c₀ (congrArg Order.toBounded (Subtype.ext hb_first))
        · simp only [↓reduceIte, skewOptToSrcIdx_some_of_mem hc₀W] at hsrc_e
          exact absurd hsrc_e (Fin.castSucc_pos (Fin.succ_pos _)).ne
    · have hsrc_a : skewSrcRoot hne a.1 = (if stopAtJoin then some c₀ else none) := by
        rw [skewEdgeSrc_top] at hsrc_e
        exact skewOptToSrcIdx_inj (fun _ h ↦ (skewSrcRoot_mem_faceCells hne h).1) htarget_valid
          hsrc_e
      exact hbwd_reach _ a.1 a.2 rfl hsrc_a _
        (skewTraceOutFrom_head_mem stopAtJoin a.2 _ rfl (Or.inl rfl))
    · rcases hstep with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · have hnotR : ¬ (b.1.2 = a.1.2 + 1 ∧ (a.1.1 + 1, a.1.2) ∈ outer.cells \ inner.cells) :=
          fun h ↦ by omega
        have hsrc_a : skewSrcRoot hne a.1 = (if stopAtJoin then some c₀ else none) := by
          rw [skewEdgeSrc_cell, dite_eq_right hnotR] at hsrc_e
          exact skewOptToSrcIdx_inj (fun _ h ↦ (skewSrcRoot_mem_faceCells hne h).1) htarget_valid
            hsrc_e
        exact hbwd_reach _ a.1 a.2 rfl hsrc_a _
          (skewTraceOutFrom_head_mem stopAtJoin a.2 _ rfl
            (Or.inr ⟨b, rfl, Or.inl ⟨hi, hj⟩⟩))
      · by_cases hdown : (a.1.1 + 1, a.1.2) ∈ outer.cells \ inner.cells
        · exfalso
          have hR : b.1.2 = a.1.2 + 1 ∧ (a.1.1 + 1, a.1.2) ∈ outer.cells \ inner.cells :=
            ⟨hj, hdown⟩
          rw [skewEdgeSrc_cell, dite_eq_left hR] at hsrc_e
          have hbW : b.1 ∈ skewFaceCells inner outer :=
            (mem_skewFaceCells_iff hne).mpr ⟨b.2, Or.inr ⟨by omega,
              by simp [hi, hj, a.2], by simpa [hi, hj] using hdown⟩⟩
          have hsome := skewOptToSrcIdx_inj
            (fun _ h ↦ by simp only [Option.some.injEq] at h; exact h ▸ hbW)
            htarget_valid hsrc_e
          rcases htarget with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · cases hsome
          · simp only [↓reduceIte, Option.some.injEq] at hsome
            exact hnot_c₀ (congrArg Order.toBounded (Subtype.ext hsome))
        · have hnotR : ¬ (b.1.2 = a.1.2 + 1 ∧ (a.1.1 + 1, a.1.2) ∈ outer.cells \ inner.cells) :=
            fun h ↦ hdown h.2
          have hsrc_a : skewSrcRoot hne a.1 = (if stopAtJoin then some c₀ else none) := by
            rw [skewEdgeSrc_cell, dite_eq_right hnotR] at hsrc_e
            exact skewOptToSrcIdx_inj (fun _ h ↦ (skewSrcRoot_mem_faceCells hne h).1)
              htarget_valid hsrc_e
          exact hbwd_reach _ a.1 a.2 rfl hsrc_a _
            (skewTraceOutFrom_head_mem stopAtJoin a.2 _ rfl
              (Or.inr ⟨b, rfl, Or.inr ⟨hi, hj, hdown⟩⟩))

private lemma skewTraceInFrom_step_right_mem {inner outer : YoungDiagram} (stopAtJoin : Bool)
    {i j : ℕ} (hcur : (i, j) ∈ outer.cells \ inner.cells)
    (hright : (i, j + 1) ∈ outer.cells \ inner.cells)
    (hnojoin : ¬ (stopAtJoin ∧ 0 < i ∧ (i - 1, j + 1) ∈ outer.cells \ inner.cells))
    {e : Order.HasseEdge (SkewCell inner outer)} :
    e ∈ (skewTraceInFrom inner outer stopAtJoin (i, j + 1)).1 →
      e ∈ (skewTraceInFrom inner outer stopAtJoin (i, j)).1 := by
  intro he
  rw [skewTraceInFrom, dite_eq_left hcur, dite_eq_left hright, ite_eq_right hnojoin]
  exact List.mem_cons_of_mem _ he

private lemma skewTraceInFrom_step_down_mem {inner outer : YoungDiagram} (stopAtJoin : Bool)
    {i j : ℕ} (hcur : (i, j) ∈ outer.cells \ inner.cells)
    (hnright : (i, j + 1) ∉ outer.cells \ inner.cells)
    (hdown : (i + 1, j) ∈ outer.cells \ inner.cells)
    {e : Order.HasseEdge (SkewCell inner outer)} :
    e ∈ (skewTraceInFrom inner outer stopAtJoin (i + 1, j)).1 →
      e ∈ (skewTraceInFrom inner outer stopAtJoin (i, j)).1 := by
  intro he
  rw [skewTraceInFrom, dite_eq_left hcur, dite_eq_right hnright, dite_eq_left hdown]
  exact List.mem_cons_of_mem _ he

private lemma skewTraceInFrom_head_mem {inner outer : YoungDiagram} (stopAtJoin : Bool)
    {c : ℕ × ℕ} (hc : c ∈ outer.cells \ inner.cells)
    (e : Order.HasseEdge (SkewCell inner outer))
    (hbot : e.bot = Order.toBounded ⟨c, hc⟩)
    (htop : e.top = ⊤ ∨ ∃ b : SkewCell inner outer, e.top = Order.toBounded b ∧
      (b.1.1 = c.1 ∧ b.1.2 = c.2 + 1 ∨
        b.1.1 = c.1 + 1 ∧ b.1.2 = c.2 ∧ (c.1, c.2 + 1) ∉ outer.cells \ inner.cells)) :
    e ∈ (skewTraceInFrom inner outer stopAtJoin c).1 := by
  rcases c with ⟨i, j⟩
  rw [skewTraceInFrom, dite_eq_left hc]
  rcases htop with htop | ⟨b, htop, ⟨hi, hj⟩ | ⟨hi, hj, hnright⟩⟩
  · have hnr : (i, j + 1) ∉ outer.cells \ inner.cells := fun hm ↦ by
      have hcov := e.covBy
      rw [hbot, htop] at hcov
      exact hcov.2 ((Order.toBounded_lt_iff (⟨(i, j), hc⟩ : SkewCell inner outer)
          ⟨(i, j + 1), hm⟩).mpr
        (Prod.lt_iff.mpr (Or.inr ⟨le_rfl, Nat.lt_succ_self _⟩))) (Order.toBounded_lt_top _)
    have hnd : (i + 1, j) ∉ outer.cells \ inner.cells := fun hm ↦ by
      have hcov := e.covBy
      rw [hbot, htop] at hcov
      exact hcov.2 ((Order.toBounded_lt_iff (⟨(i, j), hc⟩ : SkewCell inner outer)
          ⟨(i + 1, j), hm⟩).mpr
        (Prod.lt_iff.mpr (Or.inl ⟨Nat.lt_succ_self _, le_rfl⟩))) (Order.toBounded_lt_top _)
    rw [dite_eq_right hnr, dite_eq_right hnd]
    have heq : e = ⟨(Order.toBounded ⟨(i, j), hc⟩, ⊤), covBy_skewCell_top hc hnd hnr⟩ := by
      ext1; exact Prod.ext hbot htop
    simp [heq]
  · dsimp only at hi hj
    have hright : (i, j + 1) ∈ outer.cells \ inner.cells := by rw [← hi, ← hj]; exact b.2
    rw [dite_eq_left hright]
    have heq : e = ⟨(Order.toBounded ⟨(i, j), hc⟩, Order.toBounded ⟨(i, j + 1), hright⟩),
        covBy_skewCell_right hc hright⟩ := by
      ext1; refine Prod.ext hbot ?_
      change e.top = Order.toBounded ⟨(i, j + 1), hright⟩
      rw [htop]; exact congrArg Order.toBounded (Subtype.ext (Prod.ext hi hj))
    split_ifs <;> simp [heq]
  · dsimp only at hi hj hnright
    have hdown : (i + 1, j) ∈ outer.cells \ inner.cells := by rw [← hi, ← hj]; exact b.2
    rw [dite_eq_right hnright, dite_eq_left hdown]
    have heq : e = ⟨(Order.toBounded ⟨(i, j), hc⟩, Order.toBounded ⟨(i + 1, j), hdown⟩),
        covBy_skewCell_down hc hdown⟩ := by
      ext1; refine Prod.ext hbot ?_
      change e.top = Order.toBounded ⟨(i + 1, j), hdown⟩
      rw [htop]; exact congrArg Order.toBounded (Subtype.ext (Prod.ext hi hj))
    simp [heq]

/-- Rightmost minimal cell of a nonempty skew shape `outer / inner`. -/
noncomputable def skewLastMin {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) : ℕ × ℕ :=
  ((skewMinCells inner outer).exists_max_image Prod.snd (skewMinCells_nonempty hne)).choose

/-- Membership of `YoungDiagram.skewLastMin` in `skewMinCells`. -/
theorem skewLastMin_mem {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) :
    skewLastMin hne ∈ skewMinCells inner outer :=
  ((skewMinCells inner outer).exists_max_image Prod.snd (skewMinCells_nonempty hne)).choose_spec.1

/-- Column maximality of `YoungDiagram.skewLastMin` among `skewMinCells`. -/
theorem skewLastMin_ge_col {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) {c : ℕ × ℕ}
    (hc : c ∈ skewMinCells inner outer) : c.2 ≤ (skewLastMin hne).2 :=
  ((skewMinCells inner outer).exists_max_image Prod.snd (skewMinCells_nonempty hne)).choose_spec.2
    c hc

/-- `YoungDiagram.skewNextMin` evaluates to `none` at `skewLastMin`. -/
theorem skewLastMin_nextMin_none {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) :
    skewNextMin (inner := inner) (outer := outer) (skewLastMin hne) = none :=
  skewNextMin_eq_none_iff.mpr fun _ hm ↦ skewLastMin_ge_col hne hm

private lemma skewDstRoot_lastMin {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) :
    skewDstRoot inner outer (skewLastMin hne) = none := by
  rw [skewDstRoot_def, ite_eq_left (skewLastMin_mem hne), skewLastMin_nextMin_none hne]

private lemma skewDstRoot_eq_none_of_mem_sdiff {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) {c : ℕ × ℕ}
    (hc : c ∈ outer.cells \ inner.cells) (h : skewDstRoot inner outer c = none) :
    c = skewLastMin hne ∨
      (0 < c.1 ∧ (c.1 - 1, c.2) ∈ outer.cells \ inner.cells ∧
        skewDstRoot inner outer (c.1 - 1, c.2) = none) ∨
      ((c.1 = 0 ∨ (c.1 - 1, c.2) ∉ outer.cells \ inner.cells) ∧
        0 < c.2 ∧ (c.1, c.2 - 1) ∈ outer.cells \ inner.cells ∧
        skewDstRoot inner outer (c.1, c.2 - 1) = none) := by
  rcases c with ⟨i, j⟩
  rw [skewDstRoot_def] at h
  by_cases hm : (i, j) ∈ skewMinCells inner outer
  · rw [ite_eq_left hm, skewNextMin_eq_none_iff] at h
    left
    by_contra hne_last
    have _ := h (skewLastMin hne) (skewLastMin_mem hne)
    rcases skewMinCells_anti hm (skewLastMin_mem hne) hne_last with _ | _
    · omega
    · have := skewLastMin_ge_col hne hm; omega
  · rw [ite_eq_right hm] at h
    by_cases hsq : 0 < i ∧ (i - 1, j) ∈ outer.cells \ inner.cells ∧
        (i - 1, j + 1) ∈ outer.cells \ inner.cells
    · rw [ite_eq_left hsq] at h; cases h
    · rw [ite_eq_right hsq] at h
      by_cases hu : 0 < i ∧ (i - 1, j) ∈ outer.cells \ inner.cells
      · rw [ite_eq_left hu] at h; exact Or.inr (Or.inl ⟨hu.1, hu.2, h⟩)
      · rw [ite_eq_right hu] at h
        by_cases hl : 0 < j ∧ (i, j - 1) ∈ outer.cells \ inner.cells
        · rw [ite_eq_left hl] at h
          have hu' : i = 0 ∨ (i - 1, j) ∉ outer.cells \ inner.cells := by
            by_cases hi : i = 0
            · exact Or.inl hi
            · exact Or.inr fun hm' ↦ hu ⟨Nat.pos_of_ne_zero hi, hm'⟩
          exact Or.inr (Or.inr ⟨hu', hl.1, hl.2, h⟩)
        · exfalso
          have hu' : i = 0 ∨ (i - 1, j) ∉ outer.cells \ inner.cells := by
            by_cases hi : i = 0
            · exact Or.inl hi
            · exact Or.inr fun hm' ↦ hu ⟨Nat.pos_of_ne_zero hi, hm'⟩
          have hl' : j = 0 ∨ (i, j - 1) ∉ outer.cells \ inner.cells := by
            by_cases hj : j = 0
            · exact Or.inl hj
            · exact Or.inr fun hm' ↦ hl ⟨Nat.pos_of_ne_zero hj, hm'⟩
          exact hm (mem_skewMinCells_iff.mpr ⟨hc, hu', hl'⟩)

/-- Initial cell of the left boundary chain `inChain` for the interior face represented by `w`. -/
noncomputable def skewFaceInStart {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) {w : ℕ × ℕ}
    (hw : w ∈ skewFaceCells inner outer) : ℕ × ℕ :=
  if hmin : w ∈ skewMinCells inner outer then
    have hne_first : w ≠ skewFirstMin hne := by
      rcases ((mem_skewFaceCells_iff hne).mp hw).2 with ⟨_, hne'⟩ | ⟨_, hl, _⟩
      · exact hne'
      · exfalso; exact (mem_skewMinCells_iff.mp hmin).2.2.elim (by omega) (· hl)
    skewPrevMin hne hmin hne_first
  else (w.1 + 1, w.2 - 1)

/-- Specification of `YoungDiagram.skewFaceInStart`. -/
theorem skewFaceInStart_spec {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) {w : ℕ × ℕ}
    (hw : w ∈ skewFaceCells inner outer) :
    let v := skewFaceInStart hne hw
    v ∈ outer.cells \ inner.cells ∧
      skewDstRoot inner outer v = some w ∧
      (w ∈ skewMinCells inner outer → v ∈ skewMinCells inner outer ∧ v.2 < w.2 ∧ w.1 < v.1) ∧
      (w ∉ skewMinCells inner outer → v = (w.1 + 1, w.2 - 1) ∧
        0 < w.2 ∧ (w.1, w.2 - 1) ∈ outer.cells \ inner.cells ∧
        (w.1 + 1, w.2 - 1) ∈ outer.cells \ inner.cells) := by
  have hw_cases := (mem_skewFaceCells_iff hne).mp hw
  by_cases hmin : w ∈ skewMinCells inner outer
  · have hne_first : w ≠ skewFirstMin hne := by
      rcases hw_cases.2 with ⟨_, hne'⟩ | ⟨_, hl, _⟩
      · exact hne'
      · exfalso; exact (mem_skewMinCells_iff.mp hmin).2.2.elim (by omega) (· hl)
    have hdef : skewFaceInStart hne hw = skewPrevMin hne hmin hne_first := dite_eq_left hmin
    have hspec := skewPrevMin_spec hne hmin hne_first
    dsimp only at hspec ⊢
    rw [hdef]
    refine ⟨(mem_skewMinCells_iff.mp hspec.1).1, ?_, fun _ ↦ ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩,
      fun h ↦ absurd hmin h⟩
    rw [skewDstRoot_def, ite_eq_left hspec.1, hspec.2.2.2]
  · rcases hw_cases.2 with ⟨hm, _⟩ | ⟨hj, hl, hdl⟩
    · exact absurd hm hmin
    · have hdef : skewFaceInStart hne hw = (w.1 + 1, w.2 - 1) := dite_eq_right hmin
      dsimp only; rw [hdef]
      refine ⟨hdl, ?_, fun h ↦ absurd h hmin, fun _ ↦ ⟨rfl, hj, hl, hdl⟩⟩
      have hnot_min : (w.1 + 1, w.2 - 1) ∉ skewMinCells inner outer := fun hm ↦
        (mem_skewMinCells_iff.mp hm).2.1.elim (Nat.succ_ne_zero _) (fun hm' ↦ hm' (by simp [hl]))
      rw [skewDstRoot_def, ite_eq_right hnot_min, ite_eq_left ⟨Nat.zero_lt_succ _,
        by simpa using hl, by simpa [Nat.sub_add_cancel hj] using hw_cases.1⟩]
      simp [Nat.sub_add_cancel hj]

/-- Backward propagation step characterization for `YoungDiagram.skewDstRoot`. -/
theorem skewDstRoot_eq_some_of_ne {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) {c w : ℕ × ℕ}
    (hc : c ∈ outer.cells \ inner.cells) (h : skewDstRoot inner outer c = some w)
    (hw : w ∈ skewFaceCells inner outer) (hne_cw : c ≠ skewFaceInStart hne hw) :
    (0 < c.1 ∧ (c.1 - 1, c.2) ∈ outer.cells \ inner.cells ∧
      skewDstRoot inner outer (c.1 - 1, c.2) = some w) ∨
    ((c.1 = 0 ∨ (c.1 - 1, c.2) ∉ outer.cells \ inner.cells) ∧
      0 < c.2 ∧ (c.1, c.2 - 1) ∈ outer.cells \ inner.cells ∧
      skewDstRoot inner outer (c.1, c.2 - 1) = some w) := by
  have hstart := skewFaceInStart_spec hne hw
  rcases c with ⟨i, j⟩
  rw [skewDstRoot_def] at h
  by_cases hm : (i, j) ∈ skewMinCells inner outer
  · rw [ite_eq_left hm] at h
    exfalso
    by_cases hwmin : w ∈ skewMinCells inner outer
    · have hp := hstart.2.2.1 hwmin
      have heq_c : (i, j) = skewFaceInStart hne hw := by
        by_contra hne'
        have hst := hstart.2.1
        rw [skewDstRoot_def, ite_eq_left hp.1] at hst
        rcases skewMinCells_anti hm hp.1 hne' with hlt | hlt
        · have hle1 := (skewNextMin_eq_some_iff.mp h).2.2 (skewFaceInStart hne hw) hp.1 hlt.1
          omega
        · have hlt_cw := (skewNextMin_eq_some_iff.mp h).2.1
          have hle2 := (skewNextMin_eq_some_iff.mp hst).2.2 (i, j) hm hlt.1
          omega
      exact hne_cw heq_c
    · obtain ⟨hw_min, _, _⟩ := skewNextMin_eq_some_iff.mp h
      exact hwmin hw_min
  · rw [ite_eq_right hm] at h
    by_cases hsq : 0 < i ∧ (i - 1, j) ∈ outer.cells \ inner.cells ∧
        (i - 1, j + 1) ∈ outer.cells \ inner.cells
    · rw [ite_eq_left hsq, Option.some.injEq] at h
      exfalso
      have hw_notmin : w ∉ skewMinCells inner outer := by
        rw [← h, mem_skewMinCells_iff]
        intro ⟨_, _, h2⟩
        exact h2.elim (Nat.succ_ne_zero _) (· (by simpa using hsq.2.1))
      obtain ⟨hstart_eq, _, _, _⟩ := hstart.2.2.2 hw_notmin
      apply hne_cw
      rw [hstart_eq, ← h]
      ext <;> dsimp; omega
    · rw [ite_eq_right hsq] at h
      by_cases hu : 0 < i ∧ (i - 1, j) ∈ outer.cells \ inner.cells
      · rw [ite_eq_left hu] at h; exact Or.inl ⟨hu.1, hu.2, h⟩
      · rw [ite_eq_right hu] at h
        by_cases hl : 0 < j ∧ (i, j - 1) ∈ outer.cells \ inner.cells
        · rw [ite_eq_left hl] at h
          have hu' : i = 0 ∨ (i - 1, j) ∉ outer.cells \ inner.cells := by
            by_cases hi : i = 0
            · exact Or.inl hi
            · exact Or.inr fun hm' ↦ hu ⟨Nat.pos_of_ne_zero hi, hm'⟩
          exact Or.inr ⟨hu', hl.1, hl.2, h⟩
        · exfalso
          have hu' : i = 0 ∨ (i - 1, j) ∉ outer.cells \ inner.cells := by
            by_cases hi : i = 0
            · exact Or.inl hi
            · exact Or.inr fun hm' ↦ hu ⟨Nat.pos_of_ne_zero hi, hm'⟩
          have hl' : j = 0 ∨ (i, j - 1) ∉ outer.cells \ inner.cells := by
            by_cases hj : j = 0
            · exact Or.inl hj
            · exact Or.inr fun hm' ↦ hl ⟨Nat.pos_of_ne_zero hj, hm'⟩
          exact hm (mem_skewMinCells_iff.mpr ⟨hc, hu', hl'⟩)

/-- Exact edge-membership characterization for `YoungDiagram.skewTraceInFrom`. -/
theorem skewTraceInFrom_mem_iff {inner outer : YoungDiagram}
    (hne : (outer.cells \ inner.cells).Nonempty) (stopAtJoin : Bool)
    (c₀ : ℕ × ℕ) (hc₀ : c₀ ∈ outer.cells \ inner.cells)
    (htarget : (stopAtJoin = false ∧ c₀ = skewLastMin hne) ∨
      (stopAtJoin = true ∧ ∃ w, ∃ hw : w ∈ skewFaceCells inner outer,
        c₀ = skewFaceInStart hne hw))
    {e : Order.HasseEdge (SkewCell inner outer)} :
    e ∈ (skewTraceInFrom inner outer stopAtJoin c₀).1 ↔
      skewEdgeDst hne e =
          skewOptToDstIdx (if stopAtJoin then skewDstRoot inner outer c₀ else none) ∧
        e.top ≠ Order.toBounded ⟨c₀, hc₀⟩ := by
  have hdst_c₀ : skewDstRoot inner outer c₀ =
      (if stopAtJoin then skewDstRoot inner outer c₀ else none) := by
    rcases htarget with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
    · exact skewDstRoot_lastMin hne
    · rfl
  have htarget_valid : ∀ w, (if stopAtJoin then skewDstRoot inner outer c₀ else none) = some w →
      w ∈ skewFaceCells inner outer := fun w hw ↦ by
    rcases htarget with ⟨rfl, _⟩ | ⟨rfl, w', hw', hc₀_eq⟩
    · cases hw
    · simp only [↓reduceIte] at hw
      exact (skewDstRoot_spec hne hc₀ hw).1
  have hfwd : ∀ (n : ℕ) (c : ℕ × ℕ) (hc : c ∈ outer.cells \ inner.cells),
      outer.colLen 0 + outer.rowLen 0 - (c.1 + c.2) = n →
      c₀.1 ≤ c.1 ∧ c₀.2 ≤ c.2 →
      skewDstRoot inner outer c = (if stopAtJoin then skewDstRoot inner outer c₀ else none) →
      e ∈ (skewTraceInFrom inner outer stopAtJoin c).1 →
      skewEdgeDst hne e =
          skewOptToDstIdx (if stopAtJoin then skewDstRoot inner outer c₀ else none) ∧
        e.top ≠ Order.toBounded ⟨c₀, hc₀⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro c hc hn hle hdst he
      rcases c with ⟨i, j⟩
      have hne_top_right : ∀ (hright : (i, j + 1) ∈ outer.cells \ inner.cells),
          Order.toBounded (⟨(i, j + 1), hright⟩ : SkewCell inner outer) ≠
            Order.toBounded ⟨c₀, hc₀⟩ := fun hright heq ↦ by
        have h1 : j + 1 = c₀.2 := congrArg (fun u : SkewCell inner outer ↦ u.1.2)
          (Option.some.inj (Option.some.inj heq))
        dsimp at hle; omega
      have hne_top_down : ∀ (hdown : (i + 1, j) ∈ outer.cells \ inner.cells),
          Order.toBounded (⟨(i + 1, j), hdown⟩ : SkewCell inner outer) ≠
            Order.toBounded ⟨c₀, hc₀⟩ := fun hdown heq ↦ by
        have h1 : i + 1 = c₀.1 := congrArg (fun u : SkewCell inner outer ↦ u.1.1)
          (Option.some.inj (Option.some.inj heq))
        dsimp at hle; omega
      rw [skewTraceInFrom, dite_eq_left hc] at he
      by_cases hright : (i, j + 1) ∈ outer.cells \ inner.cells
      · rw [dite_eq_left hright] at he
        by_cases hstop : stopAtJoin ∧ 0 < i ∧ (i - 1, j + 1) ∈ outer.cells \ inner.cells
        · rw [ite_eq_left hstop, List.mem_singleton] at he
          subst he
          refine ⟨?_, hne_top_right hright⟩
          have hnotD : ¬ ((i : ℕ) = i + 1 ∧ (i, j + 1) ∈ outer.cells \ inner.cells) :=
            fun h ↦ by omega
          rw [skewEdgeDst_cell, dite_eq_right hnotD, hdst]
        · rw [ite_eq_right hstop, List.mem_cons] at he
          rcases he with rfl | he_tail
          · refine ⟨?_, hne_top_right hright⟩
            have hnotD : ¬ ((i : ℕ) = i + 1 ∧ (i, j + 1) ∈ outer.cells \ inner.cells) :=
              fun h ↦ by omega
            rw [skewEdgeDst_cell, dite_eq_right hnotD, hdst]
          · have hnoup : i = 0 ∨ (i - 1, j + 1) ∉ outer.cells \ inner.cells := by
              by_cases hi0 : i = 0
              · exact Or.inl hi0
              · right; intro hu
                rcases htarget with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · have hposi := Nat.pos_of_ne_zero hi0
                  obtain ⟨w, _, _, _, _, hsome⟩ := skewSrcRoot_eq_dstRoot_of_corner hne hu
                    (by rw [Nat.sub_add_cancel hposi]; exact hc)
                    (by rw [Nat.sub_add_cancel hposi]; exact hright)
                  rw [Nat.sub_add_cancel hposi, hdst] at hsome
                  cases hsome
                · exact hstop ⟨rfl, Nat.pos_of_ne_zero hi0, hu⟩
            have hsum := skewCell_sum_lt hright
            exact ih (outer.colLen 0 + outer.rowLen 0 - (i + (j + 1)))
              (by dsimp at hn; omega) (i, j + 1) hright rfl ⟨hle.1, by dsimp at hle; omega⟩
              ((skewDstRoot_step_right hc hright hnoup).trans hdst) he_tail
      · rw [dite_eq_right hright] at he
        by_cases hdown : (i + 1, j) ∈ outer.cells \ inner.cells
        · rw [dite_eq_left hdown, List.mem_cons] at he
          rcases he with rfl | he_tail
          · refine ⟨?_, hne_top_down hdown⟩
            have hnotD : ¬ (i + 1 = i + 1 ∧ (i, j + 1) ∈ outer.cells \ inner.cells) :=
              fun h ↦ hright h.2
            rw [skewEdgeDst_cell, dite_eq_right hnotD, hdst]
          · have hsum := skewCell_sum_lt hdown
            exact ih (outer.colLen 0 + outer.rowLen 0 - ((i + 1) + j))
              (by dsimp at hn; omega) (i + 1, j) hdown rfl ⟨by dsimp at hle; omega, hle.2⟩
              ((skewDstRoot_step_down hc hdown hright).trans hdst) he_tail
        · rw [dite_eq_right hdown, List.mem_singleton] at he
          subst he
          refine ⟨?_, fun hbot ↦ Order.toBounded_ne_top _ hbot.symm⟩
          rw [skewEdgeDst_top, hdst]
  have hbwd_reach : ∀ (m : ℕ) (a : ℕ × ℕ) (ha : a ∈ outer.cells \ inner.cells),
      a.1 + a.2 = m →
      skewDstRoot inner outer a = (if stopAtJoin then skewDstRoot inner outer c₀ else none) →
      ∀ e : Order.HasseEdge (SkewCell inner outer),
        e ∈ (skewTraceInFrom inner outer stopAtJoin a).1 →
        e ∈ (skewTraceInFrom inner outer stopAtJoin c₀).1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro a ha hm hdst_a e he_a
      rcases htarget with ⟨rfl, rfl⟩ | ⟨rfl, w, hw, rfl⟩
      · simp only [Bool.false_eq_true, ↓reduceIte] at hdst_a
        rcases skewDstRoot_eq_none_of_mem_sdiff hne ha hdst_a with rfl | hU | hL
        · exact he_a
        · rcases hU with ⟨hi_pos, hup, hdst_up⟩
          have hnright : (a.1 - 1, a.2 + 1) ∉ outer.cells \ inner.cells := fun htr ↦ by
            have hnot_min : a ∉ skewMinCells inner outer := fun hm' ↦
              (mem_skewMinCells_iff.mp hm').2.1.elim (by omega) (· hup)
            rcases a with ⟨ai, aj⟩
            rw [skewDstRoot_def, ite_eq_right hnot_min, ite_eq_left ⟨hi_pos, hup, htr⟩] at hdst_a
            cases hdst_a
          have hstep := skewTraceInFrom_step_down_mem false hup hnright
            (by rw [Nat.sub_add_cancel hi_pos]; exact ha) (by
              rw [Nat.sub_add_cancel hi_pos]; exact he_a)
          exact ih ((a.1 - 1) + a.2) (by omega) (a.1 - 1, a.2) hup rfl hdst_up e hstep
        · rcases hL with ⟨_, hj_pos, hleft, hdst_left⟩
          have hstep := skewTraceInFrom_step_right_mem false hleft
            (by rw [Nat.sub_add_cancel hj_pos]; exact ha) (by simp) (by
              rw [Nat.sub_add_cancel hj_pos]; exact he_a)
          exact ih (a.1 + (a.2 - 1)) (by omega) (a.1, a.2 - 1) hleft rfl hdst_left e hstep
      · simp only [↓reduceIte] at hdst_a
        rw [(skewFaceInStart_spec hne hw).2.1] at hdst_a
        by_cases heq : a = skewFaceInStart hne hw
        · subst heq; exact he_a
        · rcases skewDstRoot_eq_some_of_ne hne ha hdst_a hw heq with hU | hL
          · rcases hU with ⟨hi_pos, hup, hdst_up⟩
            have hnright : (a.1 - 1, a.2 + 1) ∉ outer.cells \ inner.cells := fun htr ↦ by
              have hnot_min : a ∉ skewMinCells inner outer := fun hm' ↦
                (mem_skewMinCells_iff.mp hm').2.1.elim (by omega) (· hup)
              have hdst_a' : some (a.1 - 1, a.2 + 1) = some w := by
                rcases a with ⟨ai, aj⟩
                rw [skewDstRoot_def, ite_eq_right hnot_min,
                  ite_eq_left ⟨hi_pos, hup, htr⟩] at hdst_a
                exact hdst_a
              rw [Option.some.injEq] at hdst_a'
              have hw_notmin : w ∉ skewMinCells inner outer := by
                rw [← hdst_a', mem_skewMinCells_iff]
                intro ⟨_, _, h2⟩
                exact h2.elim (Nat.succ_ne_zero _) (· (by simpa using hup))
              have hst_eq := ((skewFaceInStart_spec hne hw).2.2.2 hw_notmin).1
              apply heq; rw [hst_eq, ← hdst_a']; ext <;> dsimp; omega
            have hstep := skewTraceInFrom_step_down_mem true hup hnright
              (by rw [Nat.sub_add_cancel hi_pos]; exact ha) (by
                rw [Nat.sub_add_cancel hi_pos]; exact he_a)
            have hdst_up' : skewDstRoot inner outer (a.1 - 1, a.2) =
                if true = true then skewDstRoot inner outer (skewFaceInStart hne hw) else none := by
              simpa [(skewFaceInStart_spec hne hw).2.1] using hdst_up
            exact ih ((a.1 - 1) + a.2) (by omega) (a.1 - 1, a.2) hup rfl hdst_up' e hstep
          · rcases hL with ⟨hnu, hj_pos, hleft, hdst_left⟩
            have hnojoin : ¬ (true = true ∧ 0 < a.1 ∧
                (a.1 - 1, a.2 - 1 + 1) ∈ outer.cells \ inner.cells) := by
              rintro ⟨_, _, hmem⟩
              rw [Nat.sub_add_cancel hj_pos] at hmem
              exact hnu.elim (by omega) (· hmem)
            have hstep := skewTraceInFrom_step_right_mem true hleft
              (by rw [Nat.sub_add_cancel hj_pos]; exact ha) hnojoin (by
                rw [Nat.sub_add_cancel hj_pos]; exact he_a)
            have hdst_left' : skewDstRoot inner outer (a.1, a.2 - 1) =
                if true = true then skewDstRoot inner outer (skewFaceInStart hne hw) else none := by
              simpa [(skewFaceInStart_spec hne hw).2.1] using hdst_left
            exact ih (a.1 + (a.2 - 1)) (by omega) (a.1, a.2 - 1) hleft rfl hdst_left' e hstep
  constructor
  · exact fun he ↦ hfwd _ c₀ hc₀ rfl ⟨le_rfl, le_rfl⟩ hdst_c₀ he
  · rintro ⟨hdst_e, hnot_c₀⟩
    rcases e with ⟨⟨u, v⟩, huv⟩
    rcases (skewCell_covBy_iff u v).mp huv with
      ⟨rfl, rfl, hem⟩ | ⟨rfl, b, rfl, hb⟩ | ⟨a, rfl, rfl, _⟩ | ⟨a, b, rfl, rfl, hstep⟩
    · exact False.elim (hem.elim ⟨c₀, hc₀⟩)
    · exfalso
      rw [skewEdgeDst_bot] at hdst_e
      have hb_min : b.1 ∈ skewMinCells inner outer := (mem_skewMinCells_iff_isMin b).mpr hb
      cases hnm : skewNextMin (inner := inner) (outer := outer) b.1 with
      | none =>
        have hzero : skewOptToDstIdx (inner := inner) (outer := outer) none =
            Fin.last ((skewFaceCells inner outer).card + 1) := skewOptToDstIdx_none inner outer
        rw [hnm, hzero] at hdst_e
        rcases htarget with ⟨rfl, rfl⟩ | ⟨rfl, w, hw, rfl⟩
        · have hb_last : b.1 = skewLastMin hne := by
            by_contra hne_b
            have _ := skewNextMin_eq_none_iff.mp hnm (skewLastMin hne) (skewLastMin_mem hne)
            rcases skewMinCells_anti hb_min (skewLastMin_mem hne) hne_b with _ | _
            · omega
            · have := skewLastMin_ge_col hne hb_min; omega
          exact hnot_c₀ (congrArg Order.toBounded (Subtype.ext hb_last))
        · have hspec := skewFaceInStart_spec hne hw
          simp only [↓reduceIte, hspec.2.1, skewOptToDstIdx_some_of_mem hw] at hdst_e
          exact absurd hdst_e.symm (Fin.castSucc_lt_last _).ne
      | some w₁ =>
        obtain ⟨hw₁_min, _, _⟩ := skewNextMin_eq_some_iff.mp hnm
        have hw₁_ne : w₁ ≠ skewFirstMin hne := fun heq ↦ by
          have := skewFirstMin_le_col hne hb_min; rw [← heq] at this; omega
        have hw₁W : w₁ ∈ skewFaceCells inner outer :=
          (mem_skewFaceCells_iff hne).mpr ⟨(mem_skewMinCells_iff.mp hw₁_min).1,
            Or.inl ⟨hw₁_min, hw₁_ne⟩⟩
        rw [hnm] at hdst_e
        have hsome := skewOptToDstIdx_inj
          (fun _ h ↦ by simp only [Option.some.injEq] at h; exact h ▸ hw₁W)
          htarget_valid hdst_e
        rcases htarget with ⟨rfl, _⟩ | ⟨rfl, w₂, hw₂, rfl⟩
        · cases hsome
        · simp only [↓reduceIte, (skewFaceInStart_spec hne hw₂).2.1, Option.some.injEq] at hsome
          subst hsome
          have hdst_b : skewDstRoot inner outer b.1 = some w₁ := by
            rcases hb_eq : b.1 with ⟨bi, bj⟩
            rw [skewDstRoot_def, ite_eq_left (hb_eq ▸ hb_min), ← hb_eq, hnm]
          have heq_b : b.1 = skewFaceInStart hne hw₁W := by
            by_contra hne_b
            rcases skewDstRoot_eq_some_of_ne hne b.2 hdst_b hw₁W hne_b with hU | hL
            · exact (mem_skewMinCells_iff.mp hb_min).2.1.elim (by omega) (· hU.2.1)
            · exact (mem_skewMinCells_iff.mp hb_min).2.2.elim (by omega) (· hL.2.2.1)
          exact hnot_c₀ (congrArg Order.toBounded (Subtype.ext heq_b))
    · have hdst_a : skewDstRoot inner outer a.1 =
          (if stopAtJoin then skewDstRoot inner outer c₀ else none) := by
        rw [skewEdgeDst_top] at hdst_e
        exact skewOptToDstIdx_inj (fun _ h ↦ (skewDstRoot_spec hne a.2 h).1) htarget_valid
          hdst_e
      exact hbwd_reach _ a.1 a.2 rfl hdst_a _
        (skewTraceInFrom_head_mem stopAtJoin a.2 _ rfl (Or.inl rfl))
    · rcases hstep with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · by_cases hright : (a.1.1, a.1.2 + 1) ∈ outer.cells \ inner.cells
        · exfalso
          have hD : b.1.1 = a.1.1 + 1 ∧ (a.1.1, a.1.2 + 1) ∈ outer.cells \ inner.cells :=
            ⟨hi, hright⟩
          rw [skewEdgeDst_cell, dite_eq_left hD] at hdst_e
          have hwW : (a.1.1, a.1.2 + 1) ∈ skewFaceCells inner outer :=
            (mem_skewFaceCells_iff hne).mpr ⟨hright, Or.inr ⟨Nat.zero_lt_succ _,
              by simp [a.2], by simp [← hi, ← hj, b.2]⟩⟩
          have hsome := skewOptToDstIdx_inj
            (fun _ h ↦ by simp only [Option.some.injEq] at h; exact h ▸ hwW)
            htarget_valid hdst_e
          rcases htarget with ⟨rfl, _⟩ | ⟨rfl, w, hw, rfl⟩
          · cases hsome
          · simp only [↓reduceIte, (skewFaceInStart_spec hne hw).2.1, Option.some.injEq] at hsome
            have hw_notmin : (a.1.1, a.1.2 + 1) ∉ skewMinCells inner outer := fun hm ↦
              (mem_skewMinCells_iff.mp hm).2.2.elim (Nat.succ_ne_zero _) (· (by simp [a.2]))
            have hst := ((skewFaceInStart_spec hne hw).2.2.2 (hsome ▸ hw_notmin)).1
            have hb_eq : b.1 = skewFaceInStart hne hw := by
              rw [hst, ← hsome]; ext <;> dsimp <;> omega
            exact hnot_c₀ (congrArg Order.toBounded (Subtype.ext hb_eq))
        · have hnotD : ¬ (b.1.1 = a.1.1 + 1 ∧ (a.1.1, a.1.2 + 1) ∈ outer.cells \ inner.cells) :=
            fun h ↦ hright h.2
          have hdst_a : skewDstRoot inner outer a.1 =
              (if stopAtJoin then skewDstRoot inner outer c₀ else none) := by
            rw [skewEdgeDst_cell, dite_eq_right hnotD] at hdst_e
            exact skewOptToDstIdx_inj (fun _ h ↦ (skewDstRoot_spec hne a.2 h).1) htarget_valid
              hdst_e
          exact hbwd_reach _ a.1 a.2 rfl hdst_a _
            (skewTraceInFrom_head_mem stopAtJoin a.2 _ rfl
              (Or.inr ⟨b, rfl, Or.inr ⟨hi, hj, hright⟩⟩))
      · have hnotD : ¬ (b.1.1 = a.1.1 + 1 ∧ (a.1.1, a.1.2 + 1) ∈ outer.cells \ inner.cells) :=
          fun h ↦ by omega
        have hdst_a : skewDstRoot inner outer a.1 =
            (if stopAtJoin then skewDstRoot inner outer c₀ else none) := by
          rw [skewEdgeDst_cell, dite_eq_right hnotD] at hdst_e
          exact skewOptToDstIdx_inj (fun _ h ↦ (skewDstRoot_spec hne a.2 h).1) htarget_valid
            hdst_e
        exact hbwd_reach _ a.1 a.2 rfl hdst_a _
          (skewTraceInFrom_head_mem stopAtJoin a.2 _ rfl
            (Or.inr ⟨b, rfl, Or.inl ⟨hi, hj⟩⟩))

end SkewChains

end YoungDiagram
