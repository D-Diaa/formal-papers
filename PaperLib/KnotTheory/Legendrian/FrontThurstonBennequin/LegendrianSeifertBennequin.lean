/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Legendrian.FrontThurstonBennequin.FrontDiagramInvariants
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Parity

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Count
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Link Components, Odd-Parity Identity, and Seifert Bennequin Bound

This module develops open-arc link component counts, the odd-parity identity, and the oriented
Seifert front-resolution Bennequin bound for Legendrian front diagrams under standard Lean axioms,
building on `FrontDiagramInvariants` (Chekanov–Pushkar normal rulings are developed in the
companion module):

* Exact link component counts (`frontComponentCount`) via left-to-right open-arc matching
  (`shiftUp2`, `unshift2`, `swapAdj`, `stepArcs`, `runArcs`).
* The odd-parity identity `tb_add_rot_odd_parity` showing that `tb(D) + rot(D)` is odd for every
  Legendrian knot (`frontComponentCount D = 1`).
* Crossing-free oriented Seifert front resolutions (`orientedResolutionEvents`,
  `orientedResolution`, `seifertCircleCount`, `seifertFrontGenus`) and the Seifert Bennequin upper
  bound in circle form (`tb_add_abs_rot_le_seifert`) and genus form
  (`two_mul_seifertFrontGenus_sub_one`, `tb_add_abs_rot_le_two_mul_seifertFrontGenus_sub_one`).
-/

public section

namespace KnotTheory.LegendrianHyperbolicRandom

/-! ### Section 1: Open Arcs, Odd Parity, and Oriented Seifert Front Resolutions -/

/-- Shift strand indices `≥ pos` up by `2` when inserting a left cusp at `pos`. -/
def shiftUp2 (pos x : ℕ) : ℕ := if x < pos then x else x + 2

/-- Shift strand indices `≥ pos` down by `2` when removing a right cusp at `pos`. -/
def unshift2 (pos x : ℕ) : ℕ := if x < pos then x else x - 2

/-- Adjacent transposition swapping `pos` and `pos + 1`. -/
def swapAdj (pos x : ℕ) : ℕ :=
  if x = pos then pos + 1 else if x = pos + 1 then pos else x

theorem shiftUp2_def (pos x : ℕ) : shiftUp2 pos x = if x < pos then x else x + 2 := by
  simp only [shiftUp2]

@[simp] theorem shiftUp2_of_lt {pos x : ℕ} (h : x < pos) : shiftUp2 pos x = x := by
  simp [shiftUp2, h]

@[simp] theorem shiftUp2_of_le {pos x : ℕ} (h : pos ≤ x) : shiftUp2 pos x = x + 2 := by
  simp [shiftUp2, Nat.not_lt.mpr h]

theorem unshift2_def (pos x : ℕ) : unshift2 pos x = if x < pos then x else x - 2 := by
  simp only [unshift2]

@[simp] theorem unshift2_of_lt {pos x : ℕ} (h : x < pos) : unshift2 pos x = x := by
  simp [unshift2, h]

@[simp] theorem unshift2_of_le {pos x : ℕ} (h : pos ≤ x) : unshift2 pos x = x - 2 := by
  simp [unshift2, Nat.not_lt.mpr h]

@[simp] theorem unshift2_shiftUp2 (pos x : ℕ) : unshift2 pos (shiftUp2 pos x) = x := by
  by_cases h : x < pos <;> simp [shiftUp2, unshift2, h]; omega

theorem swapAdj_def (pos x : ℕ) :
    swapAdj pos x = if x = pos then pos + 1 else if x = pos + 1 then pos else x := by
  simp only [swapAdj]

@[simp] theorem swapAdj_left (pos : ℕ) : swapAdj pos pos = pos + 1 := by simp [swapAdj]

@[simp] theorem swapAdj_right (pos : ℕ) : swapAdj pos (pos + 1) = pos := by simp [swapAdj]

@[simp] theorem swapAdj_swapAdj (pos x : ℕ) : swapAdj pos (swapAdj pos x) = x := by
  unfold swapAdj; split_ifs <;> omega

private def mapPair (f : ℕ → ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (f p.1, f p.2)

/-- Update open-arc list `(r, l)` across a front event, returning `(closedLoop, arcs')`. -/
def stepArcs (arcs : List (ℕ × ℕ)) : FrontEvent → Bool × List (ℕ × ℕ)
  | .leftCusp pos upward =>
      let pair := if upward then (pos + 1, pos) else (pos, pos + 1)
      (false, pair :: arcs.map (mapPair (shiftUp2 pos)))
  | .crossing pos => (false, arcs.map (mapPair (swapAdj pos)))
  | .rightCusp pos upward =>
      let rPos := if upward then pos else pos + 1
      let lPos := if upward then pos + 1 else pos
      match arcs.find? (fun p => p.1 == rPos), arcs.find? (fun p => p.2 == lPos) with
      | some (_, l), some (r, _) =>
          if l == lPos then
            (true, (arcs.filter (fun p => p.1 != rPos)).map (mapPair (unshift2 pos)))
          else
            (false, ((r, l) :: arcs.filter (fun p => p.1 != rPos && p.2 != lPos)).map
              (mapPair (unshift2 pos)))
      | _, _ => (false, arcs)

@[simp] theorem stepArcs_leftCusp_fst (arcs : List (ℕ × ℕ)) (pos : ℕ) (upward : Bool) :
    (stepArcs arcs (.leftCusp pos upward)).1 = false := by simp only [stepArcs]

@[simp] theorem stepArcs_crossing_fst (arcs : List (ℕ × ℕ)) (pos : ℕ) :
    (stepArcs arcs (.crossing pos)).1 = false := by simp only [stepArcs]

theorem stepArcs_leftCusp (arcs : List (ℕ × ℕ)) (pos : ℕ) (upward : Bool) :
    stepArcs arcs (.leftCusp pos upward) =
      (false, (if upward then (pos + 1, pos) else (pos, pos + 1)) ::
        arcs.map (fun p => (shiftUp2 pos p.1, shiftUp2 pos p.2))) := by
  simp only [stepArcs]; rfl

theorem stepArcs_crossing (arcs : List (ℕ × ℕ)) (pos : ℕ) :
    stepArcs arcs (.crossing pos) =
      (false, arcs.map (fun p => (swapAdj pos p.1, swapAdj pos p.2))) := by
  simp only [stepArcs]; rfl

theorem stepArcs_rightCusp (arcs : List (ℕ × ℕ)) (pos : ℕ) (upward : Bool) :
    stepArcs arcs (.rightCusp pos upward) =
      let rPos := if upward then pos else pos + 1
      let lPos := if upward then pos + 1 else pos
      match arcs.find? (fun p => p.1 == rPos), arcs.find? (fun p => p.2 == lPos) with
      | some (_, l), some (r, _) =>
          if l == lPos then
            (true, (arcs.filter (fun p => p.1 != rPos)).map
              (fun p => (unshift2 pos p.1, unshift2 pos p.2)))
          else
            (false, ((r, l) :: arcs.filter (fun p => p.1 != rPos && p.2 != lPos)).map
              (fun p => (unshift2 pos p.1, unshift2 pos p.2)))
      | _, _ => (false, arcs) := by
  simp only [stepArcs]; rfl

/-- Execute open-arc transitions across a list of front events, counting link components. -/
def runArcs : ℕ → List (ℕ × ℕ) → List FrontEvent → ℕ × List (ℕ × ℕ)
  | closed, arcs, [] => (closed, arcs)
  | closed, arcs, e :: es =>
      let res := stepArcs arcs e
      runArcs (closed + if res.1 then 1 else 0) res.2 es

@[simp] theorem runArcs_nil (closed : ℕ) (arcs : List (ℕ × ℕ)) :
    runArcs closed arcs [] = (closed, arcs) := by simp only [runArcs]

theorem runArcs_cons (closed : ℕ) (arcs : List (ℕ × ℕ)) (e : FrontEvent) (es : List FrontEvent) :
    runArcs closed arcs (e :: es) =
      let res := stepArcs arcs e
      runArcs (closed + if res.1 then 1 else 0) res.2 es := by simp only [runArcs]

/-- Exact number of link components of an oriented Legendrian front diagram. -/
def frontComponentCount (D : LegendrianFrontDiagram) : ℕ := (runArcs 0 [] D.events).1

theorem frontComponentCount_def (D : LegendrianFrontDiagram) :
    frontComponentCount D = (runArcs 0 [] D.events).1 := by
  simp only [frontComponentCount]

private def ValidArcs (s : List FrontStrandDir) (arcs : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ arcs, p.1 < s.length ∧ p.2 < s.length ∧
    s[p.1]? = some .right ∧ s[p.2]? = some .left) ∧
  (arcs.map Prod.fst).Nodup ∧ (arcs.map Prod.snd).Nodup ∧
  (∀ i < s.length, (s[i]? = some .right → ∃ l, (i, l) ∈ arcs) ∧
    (s[i]? = some .left → ∃ r, (r, i) ∈ arcs))

private theorem perm_cons_filter {α : Type*} (L : List α) (P : α → Bool) (a : α)
    (hmem : a ∈ L) (hPa : P a = false) (huniq : ∀ b ∈ L, P b = false → b = a)
    (hnd : L.Nodup) : L.Perm (a :: L.filter P) := by
  induction L with
  | nil => simp at hmem
  | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · simp only [List.filter_cons, hPa, Bool.false_eq_true, ↓reduceIte]
        rw [List.filter_eq_self.mpr fun b hb => by
          cases h : P b with | true => rfl | false =>
            exact absurd (huniq b (.tail _ hb) h) (fun e => hnd.1 (e ▸ hb))]
      · have hPx : P x = true := by
          cases h : P x with | true => rfl | false =>
            exact absurd (huniq x (.head _) h) (fun e => hnd.1 (e ▸ hmem'))
        simp only [List.filter_cons, hPx, ↓reduceIte]
        exact ((ih hmem' (fun b hb => huniq b (.tail _ hb)) hnd.2).cons x).trans (.swap a x _)

private theorem mem_eq_of_proj {α β : Type*} {L : List α} {f : α → β} (h : (L.map f).Nodup)
    {p q : α} (hp : p ∈ L) (hq : q ∈ L) (heq : f p = f q) : p = q := by
  induction L with
  | nil => simp at hp
  | cons x xs ih =>
      rw [List.map_cons, List.nodup_cons] at h
      rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
      · rfl
      · exact absurd (List.mem_map.mpr ⟨q, hq', heq.symm⟩) h.1
      · exact absurd (List.mem_map.mpr ⟨p, hp', heq⟩) h.1
      · exact ih h.2 hp' hq'

private theorem find?_eq_some_of_mem {L : List (ℕ × ℕ)} {P : ℕ × ℕ → Bool} {a : ℕ × ℕ}
    (hmem : a ∈ L) (hPa : P a = true) (huniq : ∀ b ∈ L, P b = true → b = a) :
    L.find? P = some a := by
  cases hf : L.find? P with
  | none => exact absurd hPa (by simp [List.find?_eq_none.mp hf a hmem])
  | some b => rw [huniq b (List.mem_of_find?_eq_some hf) (List.find?_some hf)]

private theorem getElem?_leftCusp_sh {s : List FrontStrandDir} {pos x : ℕ} {u : Bool}
    (hp : pos ≤ s.length) (hx : x < s.length) :
    (s.take pos ++ frontLeftPair u ++ s.drop pos)[shiftUp2 pos x]? = s[x]? := by
  unfold shiftUp2; split_ifs with hlt
  · rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hlt]
  · rw [List.append_assoc, List.getElem?_append_right (by simp; omega), List.length_take_of_le hp,
      List.getElem?_append_right (by simp [frontLeftPair_length]; omega)]
    simp only [frontLeftPair_length, List.getElem?_drop]; congr 1; omega

private theorem getElem?_rightCusp_unsh {s : List FrontStrandDir} {pos x : ℕ}
    (hp : pos + 1 < s.length) (hn0 : x ≠ pos) (hn1 : x ≠ pos + 1) :
    (s.take pos ++ s.drop (pos + 2))[unshift2 pos x]? = s[x]? := by
  unfold unshift2; split_ifs with hlt
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hlt]
  · rw [List.getElem?_append_right (by simp; omega), List.length_take_of_le (by omega),
      List.getElem?_drop]; congr 1; omega

private theorem getElem?_crossing_sw {s : List FrontStrandDir} {pos x : ℕ}
    {a b : FrontStrandDir} (ha : s[pos]? = some a) (hb : s[pos + 1]? = some b) :
    (s.take pos ++ [b, a] ++ s.drop (pos + 2))[swapAdj pos x]? = s[x]? := by
  have hp : pos + 1 < s.length := (List.getElem?_eq_some_iff.mp hb).1
  unfold swapAdj; split_ifs with h1 h2
  · rw [h1, List.append_assoc, List.getElem?_append_right (by simp),
      List.length_take_of_le (by omega), show pos + 1 - pos = 1 by omega]; simpa using ha.symm
  · rw [h2, List.append_assoc, List.getElem?_append_right (by simp),
      List.length_take_of_le (by omega), Nat.sub_self]; simpa using hb.symm
  · by_cases hlt : x < pos
    · rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
        List.getElem?_take_of_lt hlt]
    · rw [List.append_assoc, List.getElem?_append_right (by simp; omega),
        List.length_take_of_le (by omega), List.getElem?_append_right (by simp; omega)]
      simp only [List.length_cons, List.length_nil, List.getElem?_drop]; congr 1; omega

private def betweenZ2 (z x y : ℕ) : ZMod 2 := if min x y < z ∧ z < max x y then 1 else 0

private def arcsInterlaceZ2 (c d x y : ℕ) : ZMod 2 := betweenZ2 c x y + betweenZ2 d x y

private def interlaceList : List (ℕ × ℕ) → ZMod 2
  | [] => 0
  | e :: es => (es.map fun f => arcsInterlaceZ2 e.1 e.2 f.1 f.2).sum + interlaceList es

private def rlList (arcs : List (ℕ × ℕ)) : ℕ := arcs.countP fun p => decide (p.1 < p.2)

private def lrList (arcs : List (ℕ × ℕ)) : ℕ := arcs.countP fun p => decide (p.2 < p.1)

private theorem rlList_cons (p : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    rlList (p :: L) = rlList L + if p.1 < p.2 then 1 else 0 := by
  by_cases h : p.1 < p.2 <;> simp [rlList, h]

private theorem lrList_cons (p : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    lrList (p :: L) = lrList L + if p.2 < p.1 then 1 else 0 := by
  by_cases h : p.2 < p.1 <;> simp [lrList, h]

private theorem betweenZ2_eq {z x y : ℕ} (hzx : z ≠ x) (hzy : z ≠ y) :
    betweenZ2 z x y = (if z < x then 1 else 0) + (if z < y then 1 else 0) := by
  unfold betweenZ2; split_ifs <;> first | rfl | omega

private theorem arcsInterlaceZ2_comm {a b c d : ℕ} (_hab : a ≠ b) (_hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    arcsInterlaceZ2 a b c d = arcsInterlaceZ2 c d a b := by
  unfold arcsInterlaceZ2 betweenZ2; split_ifs <;> first | rfl | omega

private theorem arcsInterlaceZ2_swap_snd (c d a b : ℕ) :
    arcsInterlaceZ2 c d a b = arcsInterlaceZ2 c d b a := by
  unfold arcsInterlaceZ2 betweenZ2; rw [min_comm a b, max_comm a b]

private theorem arcsInterlaceZ2_merge {c d a b pos : ℕ}
    (hc0 : c ≠ pos) (hc1 : c ≠ pos + 1) (hd0 : d ≠ pos) (hd1 : d ≠ pos + 1)
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) :
    arcsInterlaceZ2 c d a b = arcsInterlaceZ2 c d a pos + arcsInterlaceZ2 c d b (pos + 1) := by
  simp only [arcsInterlaceZ2, betweenZ2_eq hca hcb, betweenZ2_eq hda hdb,
    betweenZ2_eq hca hc0, betweenZ2_eq hda hd0, betweenZ2_eq hcb hc1, betweenZ2_eq hdb hd1,
    show (c < pos) ↔ (c < pos + 1) by omega, show (d < pos) ↔ (d < pos + 1) by omega]
  ring_nf; simp [show (2 : ZMod 2) = 0 by decide]

private theorem rightCusp_merge_z2 (u : Bool) {r0 l0 pos : ℕ}
    (hr0 : r0 ≠ pos) (hr1 : r0 ≠ pos + 1) (hl0 : l0 ≠ pos) (hl1 : l0 ≠ pos + 1)
    (hrm : r0 ≠ l0) :
    ((if r0 < l0 then 1 else 0 : ℕ) : ZMod 2) +
        arcsInterlaceZ2 (if u then pos else pos + 1) l0 r0 (if u then pos + 1 else pos) =
      ((if (if u then pos else pos + 1) < l0 then 1 else 0 : ℕ) : ZMod 2) +
        ((if r0 < if u then pos + 1 else pos then 1 else 0 : ℕ) : ZMod 2) +
        (if u then 0 else 1) := by
  cases u <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
    (unfold arcsInterlaceZ2 betweenZ2; split_ifs <;> first | decide | omega)

private theorem rightCusp_merge_bounds (u : Bool) {r0 l0 pos : ℕ} :
    (if r0 < l0 then 1 else 0) ≤
      (if (if u then pos else pos + 1) < l0 then 1 else 0) +
        (if r0 < if u then pos + 1 else pos then 1 else 0) + (if u then 0 else 1) ∧
    (if l0 < r0 then 1 else 0) ≤
      (if l0 < (if u then pos else pos + 1) then 1 else 0) +
        (if (if u then pos + 1 else pos) < r0 then 1 else 0) + (if u then 1 else 0) := by
  cases u <;> simp only [↓reduceIte, Bool.false_eq_true] <;> constructor <;> split_ifs <;> omega

private theorem arcsInterlaceZ2_map {f : ℕ → ℕ} {P : ℕ → Prop}
    (hf : ∀ x y, P x → P y → (f x < f y ↔ x < y)) {a b c d : ℕ}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) :
    arcsInterlaceZ2 (f a) (f b) (f c) (f d) = arcsInterlaceZ2 a b c d := by
  have hb' : ∀ z, P z → betweenZ2 (f z) (f c) (f d) = betweenZ2 z c d := fun z hz => by
    have h1 := hf z c hz hc; have h2 := hf c z hc hz; have h3 := hf z d hz hd
    have h4 := hf d z hd hz; have h5 := hf c d hc hd; have h6 := hf d c hd hc
    unfold betweenZ2; split_ifs <;> first | rfl | omega
  simp only [arcsInterlaceZ2, hb' a ha, hb' b hb]

private def DisjointPairs (L : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ L, p.1 ≠ p.2) ∧
  ∀ p ∈ L, ∀ q ∈ L, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

private theorem validArcs_disjoint {s : List FrontStrandDir} {L : List (ℕ × ℕ)}
    (hV : ValidArcs s L) : DisjointPairs L := by
  refine ⟨fun p hp h => by have := hV.1 p hp; rw [h] at this; simp [this.2.2.1] at this,
    fun p hp q hq hne => ⟨fun h => hne (mem_eq_of_proj hV.2.1 hp hq h),
      fun h => by have h1 := hV.1 p hp; have h2 := hV.1 q hq; rw [h] at h1; simp [h1.2.2.1] at h2,
      fun h => by have h1 := hV.1 p hp; have h2 := hV.1 q hq; rw [h] at h1; simp [h1.2.2.2] at h2,
      fun h => hne (mem_eq_of_proj hV.2.2.1 hp hq h)⟩⟩

private theorem interlaceList_perm {L₁ L₂ : List (ℕ × ℕ)} (hP : L₁.Perm L₂)
    (hD : DisjointPairs L₁) (hnd : L₁.Nodup) : interlaceList L₁ = interlaceList L₂ := by
  induction hP with
  | nil => rfl
  | cons x hP' ih =>
      simp only [interlaceList, (hP'.map _).sum_eq, ih ⟨fun p hp => hD.1 p (.tail _ hp),
        fun p hp q hq => hD.2 p (.tail _ hp) q (.tail _ hq)⟩ (List.nodup_cons.mp hnd).2]
  | swap x y l =>
      have hne : x ≠ y := fun h => (List.nodup_cons.mp hnd).1 (h ▸ .head _)
      have hxy := hD.2 y (.head _) x (.tail _ (.head _)) hne.symm
      simp only [interlaceList, List.map_cons, List.sum_cons]
      rw [arcsInterlaceZ2_comm (hD.1 y (.head _)) (hD.1 x (.tail _ (.head _)))
        hxy.1 hxy.2.1 hxy.2.2.1 hxy.2.2.2]; ring
  | trans h1 _ ih1 ih2 =>
      exact (ih1 hD hnd).trans (ih2 ⟨fun p hp => hD.1 p (h1.symm.subset hp),
        fun p hp q hq => hD.2 p (h1.symm.subset hp) q (h1.symm.subset hq)⟩ (h1.nodup_iff.mp hnd))

private theorem interlaceList_map_mono {L : List (ℕ × ℕ)} {f : ℕ → ℕ} {P : ℕ → Prop}
    (hf : ∀ x y, P x → P y → (f x < f y ↔ x < y)) (hL : ∀ p ∈ L, P p.1 ∧ P p.2) :
    interlaceList (L.map (mapPair f)) = interlaceList L := by
  induction L with
  | nil => rfl
  | cons e es ih =>
      simp only [List.map_cons, interlaceList, List.map_map]; congr 1
      · congr 1; apply List.map_congr_left; intro g hg
        exact arcsInterlaceZ2_map hf (hL e (.head _)).1 (hL e (.head _)).2
          (hL g (.tail _ hg)).1 (hL g (.tail _ hg)).2
      · exact ih (fun p hp => hL p (.tail _ hp))

private theorem validArcs_map_inv {s s' : List FrontStrandDir} {L : List (ℕ × ℕ)}
    {f g : ℕ → ℕ} {P : ℕ → Prop}
    (h1 : ∀ p ∈ L, P p.1 ∧ P p.2 ∧ f p.1 < s'.length ∧ f p.2 < s'.length ∧
      s'[f p.1]? = some .right ∧ s'[f p.2]? = some .left)
    (hinj : ∀ x y, P x → P y → f x = f y → x = y)
    (hnd1 : (L.map Prod.fst).Nodup) (hnd2 : (L.map Prod.snd).Nodup)
    (hcov : ∀ i < s'.length, P (g i) ∧ f (g i) = i ∧ s'[i]? = s[g i]? ∧
      (s[g i]? = some .right → ∃ l, (g i, l) ∈ L) ∧
      (s[g i]? = some .left → ∃ r, (r, g i) ∈ L)) :
    ValidArcs s' (L.map (mapPair f)) := by
  refine ⟨fun p hp => by
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact (h1 q hq).2.2, ?_, ?_, ?_⟩
  · rw [List.map_map, show Prod.fst ∘ mapPair f = f ∘ Prod.fst from rfl, ← List.map_map]
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) hnd1
    rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩; rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
    exact hinj _ _ (h1 a ha).1 (h1 b hb).1 hxy
  · rw [List.map_map, show Prod.snd ∘ mapPair f = f ∘ Prod.snd from rfl, ← List.map_map]
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) hnd2
    rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩; rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
    exact hinj _ _ (h1 a ha).2.1 (h1 b hb).2.1 hxy
  · intro i hi; rcases hcov i hi with ⟨_, hfg, hdir, hR, hL⟩; rw [hdir]
    exact ⟨fun h => let ⟨l, hl⟩ := hR h; ⟨f l, List.mem_map.mpr ⟨(g i, l), hl, by
        simp [mapPair, hfg]⟩⟩,
      fun h => let ⟨r, hr⟩ := hL h; ⟨f r, List.mem_map.mpr ⟨(r, g i), hr, by
        simp [mapPair, hfg]⟩⟩⟩

private theorem stepArcs_props {s s' : List FrontStrandDir} {arcs : List (ℕ × ℕ)} {e : FrontEvent}
    (hV : ValidArcs s arcs) (hstep : stepFrontSlice s e = some s') :
    let res := stepArcs arcs e
    ValidArcs s' res.2 ∧
    ((if res.1 then (1 : ZMod 2) else 0) + (rlList res.2 : ZMod 2) + interlaceList res.2 =
      (rlList arcs : ZMod 2) + interlaceList arcs +
        match e with | .leftCusp _ false | .rightCusp _ false | .crossing _ => 1 | _ => 0) ∧
    ((∀ k, e ≠ .crossing k) →
      (if res.1 then 1 else 0) + rlList res.2 ≤
        rlList arcs + (match e with | .leftCusp _ false | .rightCusp _ false => 1 | _ => 0) ∧
      (if res.1 then 1 else 0) + lrList res.2 ≤
        lrList arcs + (match e with | .leftCusp _ true | .rightCusp _ true => 1 | _ => 0)) := by
  have hD := validArcs_disjoint hV; have hnd := List.Nodup.of_map Prod.fst hV.2.1
  cases e with
  | leftCusp pos u =>
      rw [stepFrontSlice_leftCusp] at hstep; split_ifs at hstep with hp; cases hstep
      set s' := s.take pos ++ frontLeftPair u ++ s.drop pos
      have hlen : s'.length = s.length + 2 := by simp [s', frontLeftPair_length]; omega
      have g0 : s'[pos]? = some (if u then .left else .right) := by
        simp only [s', List.append_assoc]; rw [List.getElem?_append_right (by simp),
          List.length_take_of_le hp, Nat.sub_self]
        cases u <;> simp [frontLeftPair_true, frontLeftPair_false]
      have g1 : s'[pos + 1]? = some (if u then .right else .left) := by
        simp only [s', List.append_assoc]; rw [List.getElem?_append_right (by simp),
          List.length_take_of_le hp, show pos + 1 - pos = 1 by omega]
        cases u <;> simp [frontLeftPair_true, frontLeftPair_false]
      have hsh_lt : ∀ x y, shiftUp2 pos x < shiftUp2 pos y ↔ x < y := fun _ _ => by
        unfold shiftUp2; split_ifs <;> omega
      have hsh_inj : Function.Injective (shiftUp2 pos) := fun _ _ h => by
        unfold shiftUp2 at h; split_ifs at h <;> omega
      have hsh_n : ∀ x, shiftUp2 pos x ≠ pos ∧ shiftUp2 pos x ≠ pos + 1 := fun _ => by
        unfold shiftUp2; split_ifs <;> omega
      set np := if u then (pos + 1, pos) else (pos, pos + 1)
      have hV' : ValidArcs s' (np :: arcs.map (mapPair (shiftUp2 pos))) := by
        refine ⟨fun p hp' => ?_, ?_, ?_, fun i hi => ?_⟩
        · rcases List.mem_cons.mp hp' with rfl | hm
          · cases u <;> simp [np, hlen, g0, g1] <;> omega
          · rcases List.mem_map.mp hm with ⟨q, hq, rfl⟩; rcases hV.1 q hq with ⟨h1, h2, h3, h4⟩
            exact ⟨by simp only [mapPair, hlen]; unfold shiftUp2; split_ifs <;> omega,
              by simp only [mapPair, hlen]; unfold shiftUp2; split_ifs <;> omega,
              by simp only [mapPair]
                 rw [show s'[shiftUp2 pos q.1]? = s[q.1]? from getElem?_leftCusp_sh hp h1, h3],
              by simp only [mapPair]
                 rw [show s'[shiftUp2 pos q.2]? = s[q.2]? from getElem?_leftCusp_sh hp h2, h4]⟩
        · rw [List.map_cons, List.nodup_cons, List.map_map]
          refine ⟨fun h => ?_, by
            rw [show Prod.fst ∘ mapPair (shiftUp2 pos) = shiftUp2 pos ∘ Prod.fst from rfl,
              ← List.map_map]; exact hV.2.1.map hsh_inj⟩
          rcases List.mem_map.mp h with ⟨q, _, hq⟩; have := hsh_n q.1
          cases u <;> simp [np, mapPair] at hq <;> omega
        · rw [List.map_cons, List.nodup_cons, List.map_map]
          refine ⟨fun h => ?_, by
            rw [show Prod.snd ∘ mapPair (shiftUp2 pos) = shiftUp2 pos ∘ Prod.snd from rfl,
              ← List.map_map]; exact hV.2.2.1.map hsh_inj⟩
          rcases List.mem_map.mp h with ⟨q, _, hq⟩; have := hsh_n q.2
          cases u <;> simp [np, mapPair] at hq <;> omega
        · by_cases h0 : i = pos
          · subst h0; cases u <;> simp [np, g0]
          · by_cases h1 : i = pos + 1
            · subst h1; cases u <;> simp [np, g1]
            · have hi' : unshift2 pos i < s.length := by unfold unshift2; split_ifs <;> omega
              have hsh_i : shiftUp2 pos (unshift2 pos i) = i := by
                unfold shiftUp2 unshift2; split_ifs <;> omega
              have hg := getElem?_leftCusp_sh (u := u) hp hi'
              rw [hsh_i] at hg; rw [show s'[i]? = s[unshift2 pos i]? from hg]
              rcases hV.2.2.2 (unshift2 pos i) hi' with ⟨hR, hL⟩
              exact ⟨fun h => let ⟨l, hl⟩ := hR h; ⟨shiftUp2 pos l,
                  .tail _ (List.mem_map.mpr ⟨(_, l), hl, by simp [mapPair, hsh_i]⟩)⟩,
                fun h => let ⟨r, hr⟩ := hL h; ⟨shiftUp2 pos r,
                  .tail _ (List.mem_map.mpr ⟨(r, _), hr, by simp [mapPair, hsh_i]⟩)⟩⟩
      have hrl : rlList (np :: arcs.map (mapPair (shiftUp2 pos))) =
          rlList arcs + if u then 0 else 1 := by
        unfold rlList; rw [List.countP_cons, List.countP_map]
        have hc : arcs.countP ((fun p : ℕ × ℕ => decide (p.1 < p.2)) ∘ mapPair (shiftUp2 pos)) =
            arcs.countP (fun p : ℕ × ℕ => decide (p.1 < p.2)) :=
          List.countP_congr fun q _ => by simp [mapPair, hsh_lt]
        rw [hc]; cases u <;> simp [np]
      have hlr : lrList (np :: arcs.map (mapPair (shiftUp2 pos))) =
          lrList arcs + if u then 1 else 0 := by
        unfold lrList; rw [List.countP_cons, List.countP_map]
        have hc : arcs.countP ((fun p : ℕ × ℕ => decide (p.2 < p.1)) ∘ mapPair (shiftUp2 pos)) =
            arcs.countP (fun p : ℕ × ℕ => decide (p.2 < p.1)) :=
          List.countP_congr fun q _ => by simp [mapPair, hsh_lt]
        rw [hc]; cases u <;> simp [np]
      have hinter : interlaceList (np :: arcs.map (mapPair (shiftUp2 pos))) =
          interlaceList arcs := by
        simp only [interlaceList, List.map_map]
        rw [List.sum_eq_zero (fun x hx => by
            rcases List.mem_map.mp hx with ⟨q, _, rfl⟩
            change arcsInterlaceZ2 np.1 np.2 (shiftUp2 pos q.1) (shiftUp2 pos q.2) = 0
            unfold arcsInterlaceZ2 betweenZ2 shiftUp2
            cases u <;> (
              simp only [np, ↓reduceIte, Bool.false_eq_true]
              split_ifs <;> first | rfl | omega)),
          zero_add, interlaceList_map_mono (P := fun _ => True) (fun x y _ _ => hsh_lt x y)
            (fun _ _ => ⟨trivial, trivial⟩)]
      have hst : stepArcs arcs (.leftCusp pos u) =
          (false, np :: arcs.map (mapPair (shiftUp2 pos))) := rfl
      rw [hst]
      refine ⟨hV', by
          simp only [Bool.false_eq_true, ↓reduceIte, zero_add, hrl, hinter]
          cases u
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
          · simp only [↓reduceIte, add_zero],
        fun _ =>
          ⟨by simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hrl]; cases u <;> simp,
           by simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hlr]; cases u <;> simp⟩⟩
  | crossing pos =>
      rw [stepFrontSlice_crossing] at hstep
      cases ha : s[pos]? with | none => simp [ha] at hstep | some a =>
        cases hb : s[pos + 1]? with | none => simp [ha, hb] at hstep | some b =>
          simp only [ha, hb, Option.some.injEq] at hstep; subst hstep
          have hp : pos + 1 < s.length := (List.getElem?_eq_some_iff.mp hb).1
          have hlen : (s.take pos ++ [b, a] ++ s.drop (pos + 2)).length = s.length := by simp; omega
          have hsw_inv : ∀ x, swapAdj pos (swapAdj pos x) = x := fun _ => by
            unfold swapAdj; split_ifs <;> omega
          have hV' : ValidArcs (s.take pos ++ [b, a] ++ s.drop (pos + 2))
              (arcs.map (mapPair (swapAdj pos))) :=
            validArcs_map_inv (P := fun _ => True) (g := swapAdj pos)
              (fun q hq => by
                rcases hV.1 q hq with ⟨h1, h2, h3, h4⟩
                exact ⟨trivial, trivial, by rw [hlen]; unfold swapAdj; split_ifs <;> omega,
                  by rw [hlen]; unfold swapAdj; split_ifs <;> omega,
                  by rw [getElem?_crossing_sw ha hb, h3], by rw [getElem?_crossing_sw ha hb, h4]⟩)
              (fun x y _ _ h => by have := congrArg (swapAdj pos) h; rwa [hsw_inv, hsw_inv] at this)
              hV.2.1 hV.2.2.1 (fun i hi => by
                have hi' : swapAdj pos i < s.length := by
                  rw [hlen] at hi; unfold swapAdj; split_ifs <;> omega
                have hg := getElem?_crossing_sw ha hb (x := swapAdj pos i); rw [hsw_inv] at hg
                exact ⟨trivial, hsw_inv i, hg, hV.2.2.2 _ hi'⟩)
          have hpar : (rlList (arcs.map (mapPair (swapAdj pos))) : ZMod 2) +
              interlaceList (arcs.map (mapPair (swapAdj pos))) =
              (rlList arcs : ZMod 2) + interlaceList arcs + 1 := by
            have hex : ∀ k d, k < s.length → s[k]? = some d →
                ∃ p ∈ arcs, p.1 = k ∨ p.2 = k := fun k d hk hd => by
              cases d
              · rcases (hV.2.2.2 k hk).1 hd with ⟨l, hl⟩; exact ⟨(k, l), hl, .inl rfl⟩
              · rcases (hV.2.2.2 k hk).2 hd with ⟨r, hr⟩; exact ⟨(r, k), hr, .inr rfl⟩
            rcases hex pos a (by omega) ha with ⟨p, hp_m, hp_eq⟩
            rcases hex (pos + 1) b hp hb with ⟨q, hq_m, hq_eq⟩
            have hP1 := perm_cons_filter arcs (fun x => decide (x ≠ p)) p hp_m (by simp)
              (fun _ _ hb => by simpa using hb) hnd
            by_cases hpq : p = q
            · subst hpq; set rest := arcs.filter (fun x => decide (x ≠ p))
              have hro : ∀ r ∈ rest, r.1 ≠ pos ∧ r.1 ≠ pos + 1 ∧ r.2 ≠ pos ∧ r.2 ≠ pos + 1 :=
                fun r hr => by
                  have hd := hD.2 r (List.mem_of_mem_filter hr) p hp_m
                    (by simpa using (List.mem_filter.mp hr).2)
                  rcases hp_eq with h0 | h0 <;> rcases hq_eq with h1 | h1 <;> omega
              have hmr : rest.map (mapPair (swapAdj pos)) = rest := by
                conv_rhs => rw [← List.map_id rest]
                exact List.map_congr_left fun r hr => by
                  rcases hro r hr with ⟨h1, h2, h3, h4⟩; simp [mapPair, swapAdj, h1, h2, h3, h4]
              unfold rlList; rw [hP1.countP_eq _, interlaceList_perm hP1 hD hnd,
                (hP1.map _).countP_eq _,
                interlaceList_perm (hP1.map _) (validArcs_disjoint hV')
                  (List.Nodup.of_map Prod.fst hV'.2.1)]
              simp only [List.map_cons, hmr]
              have hp_pr : (p.1 = pos ∧ p.2 = pos + 1) ∨ (p.1 = pos + 1 ∧ p.2 = pos) := by
                have := hD.1 p hp_m
                rcases hp_eq with h0 | h0 <;> rcases hq_eq with h1 | h1 <;> omega
              have hswp : mapPair (swapAdj pos) p = (p.2, p.1) := by
                rcases hp_pr with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [mapPair, swapAdj, h0, h1]
              have hs_eq : interlaceList ((p.2, p.1) :: rest) = interlaceList (p :: rest) := by
                simp only [interlaceList]; congr 1; congr 1
                apply List.map_congr_left; intro r _; unfold arcsInterlaceZ2; ring
              rw [hswp, hs_eq]; simp only [List.countP_cons]
              rcases hp_pr with ⟨h0, h1⟩ | ⟨h0, h1⟩
              · simp [h0, h1, Nat.cast_add]; ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
              · simp [h0, h1, Nat.cast_add]; ring
            · have hq_in : q ∈ arcs.filter (fun x => decide (x ≠ p)) :=
                List.mem_filter.mpr ⟨hq_m, by simp [Ne.symm hpq]⟩
              have hP := hP1.trans ((perm_cons_filter _ (fun x => decide (x ≠ q)) q hq_in (by simp)
                (fun _ _ hb => by simpa using hb) (hnd.filter _)).cons p)
              set rest := (arcs.filter (fun x => decide (x ≠ p))).filter (fun x => decide (x ≠ q))
              have hro : ∀ r ∈ rest, r.1 ≠ pos ∧ r.1 ≠ pos + 1 ∧ r.2 ≠ pos ∧ r.2 ≠ pos + 1 :=
                fun r hr => by
                  have hrm := List.mem_of_mem_filter (List.mem_of_mem_filter hr)
                  have d1 := hD.2 r hrm p hp_m
                    (by simpa using (List.mem_filter.mp (List.mem_of_mem_filter hr)).2)
                  have d2 := hD.2 r hrm q hq_m (by simpa using (List.mem_filter.mp hr).2)
                  rcases hp_eq with h0 | h0 <;> rcases hq_eq with h1 | h1 <;> omega
              have hmr : rest.map (mapPair (swapAdj pos)) = rest := by
                conv_rhs => rw [← List.map_id rest]
                exact List.map_congr_left fun r hr => by
                  rcases hro r hr with ⟨h1, h2, h3, h4⟩; simp [mapPair, swapAdj, h1, h2, h3, h4]
              unfold rlList; rw [hP.countP_eq _, interlaceList_perm hP hD hnd,
                (hP.map _).countP_eq _,
                interlaceList_perm (hP.map _) (validArcs_disjoint hV')
                  (List.Nodup.of_map Prod.fst hV'.2.1)]
              simp only [List.map_cons, hmr]
              have hp_d := hD.1 p hp_m; have hq_d := hD.1 q hq_m
              have hpq_d := hD.2 p hp_m q hq_m hpq
              have hrl_s : rlList (mapPair (swapAdj pos) p :: mapPair (swapAdj pos) q :: rest) =
                  rlList (p :: q :: rest) := by
                unfold rlList; simp only [List.countP_cons, mapPair]
                have h1 : (swapAdj pos p.1 < swapAdj pos p.2) ↔ (p.1 < p.2) := by
                  unfold swapAdj; rcases hp_eq with h0 | h0 <;> rcases hq_eq with h1 | h1 <;>
                    (split_ifs <;> omega)
                have h2 : (swapAdj pos q.1 < swapAdj pos q.2) ↔ (q.1 < q.2) := by
                  unfold swapAdj; rcases hp_eq with h0 | h0 <;> rcases hq_eq with h1 | h1 <;>
                    (split_ifs <;> omega)
                simp [h1, h2]
              have hr_inv : ∀ z : ℕ × ℕ, ∀ r ∈ rest,
                  arcsInterlaceZ2 (swapAdj pos z.1) (swapAdj pos z.2) r.1 r.2 =
                    arcsInterlaceZ2 z.1 z.2 r.1 r.2 := fun z r hr => by
                rcases hro r hr with ⟨h1, h2, h3, h4⟩
                have hb : ∀ x, betweenZ2 (swapAdj pos x) r.1 r.2 = betweenZ2 x r.1 r.2 :=
                  fun x => by unfold betweenZ2 swapAdj; split_ifs <;> first | rfl | omega
                simp only [arcsInterlaceZ2, hb]
              have hpq_f : arcsInterlaceZ2 (swapAdj pos p.1) (swapAdj pos p.2)
                  (swapAdj pos q.1) (swapAdj pos q.2) = arcsInterlaceZ2 p.1 p.2 q.1 q.2 + 1 := by
                have hfl : ∀ a b : ℕ, a ≠ pos → a ≠ pos + 1 → b ≠ pos → b ≠ pos + 1 → a ≠ b →
                    arcsInterlaceZ2 (pos + 1) a pos b = arcsInterlaceZ2 pos a (pos + 1) b + 1 := by
                  intro x y hx0 hx1 hy0 hy1 hxy
                  unfold arcsInterlaceZ2 betweenZ2; split_ifs <;> first | decide | omega
                have hsym : ∀ a b c d : ℕ, arcsInterlaceZ2 a b c d = arcsInterlaceZ2 b a c d ∧
                    arcsInterlaceZ2 a b c d = arcsInterlaceZ2 a b d c := fun a b c d => by
                  unfold arcsInterlaceZ2 betweenZ2
                  rw [min_comm c d, max_comm c d]; exact ⟨add_comm _ _, rfl⟩
                rcases hp_eq with h0 | h0 <;> rcases hq_eq with h1 | h1
                · simp only [h0, h1, swapAdj, ↓reduceIte, show pos + 1 ≠ pos by omega,
                    show p.2 ≠ pos by omega, show p.2 ≠ pos + 1 by omega,
                    show q.2 ≠ pos by omega, show q.2 ≠ pos + 1 by omega]
                  exact hfl p.2 q.2 (by omega) (by omega) (by omega) (by omega) (by omega)
                · simp only [h0, h1, swapAdj, ↓reduceIte, show pos + 1 ≠ pos by omega,
                    show p.2 ≠ pos by omega, show p.2 ≠ pos + 1 by omega,
                    show q.1 ≠ pos by omega, show q.1 ≠ pos + 1 by omega]
                  rw [(hsym _ _ q.1 pos).2, (hsym _ _ q.1 (pos + 1)).2]
                  exact hfl p.2 q.1 (by omega) (by omega) (by omega) (by omega) (by omega)
                · simp only [h0, h1, swapAdj, ↓reduceIte, show pos + 1 ≠ pos by omega,
                    show p.1 ≠ pos by omega, show p.1 ≠ pos + 1 by omega,
                    show q.2 ≠ pos by omega, show q.2 ≠ pos + 1 by omega]
                  rw [(hsym p.1 (pos + 1) _ _).1, (hsym p.1 pos _ _).1]
                  exact hfl p.1 q.2 (by omega) (by omega) (by omega) (by omega) (by omega)
                · simp only [h0, h1, swapAdj, ↓reduceIte, show pos + 1 ≠ pos by omega,
                    show p.1 ≠ pos by omega, show p.1 ≠ pos + 1 by omega,
                    show q.1 ≠ pos by omega, show q.1 ≠ pos + 1 by omega]
                  rw [(hsym p.1 (pos + 1) _ _).1, (hsym p.1 pos _ _).1,
                    (hsym _ _ q.1 pos).2, (hsym _ _ q.1 (pos + 1)).2]
                  exact hfl p.1 q.1 (by omega) (by omega) (by omega) (by omega) (by omega)
              change (rlList _ : ZMod 2) + _ = (rlList _ : ZMod 2) + _ + 1
              rw [hrl_s]; simp only [interlaceList, List.map_cons, List.sum_cons, mapPair]
              rw [hpq_f, List.map_congr_left (hr_inv p), List.map_congr_left (hr_inv q)]; ring
          exact ⟨hV', by simp [stepArcs, hpar], fun hk => (hk pos rfl).elim⟩
  | rightCusp pos u =>
      rw [stepFrontSlice_rightCusp] at hstep
      cases ha : s[pos]? with | none => simp [ha] at hstep | some a0 =>
        cases hb : s[pos + 1]? with | none => simp [ha, hb] at hstep | some b0 =>
          simp only [ha, hb] at hstep; split_ifs at hstep with heq; cases hstep
          have hp : pos + 1 < s.length := (List.getElem?_eq_some_iff.mp hb).1
          have hlen : (s.take pos ++ s.drop (pos + 2)).length = s.length - 2 := by simp; omega
          let Pout : ℕ → Prop := fun x => x ≠ pos ∧ x ≠ pos + 1
          have hun_lt : ∀ x y, Pout x → Pout y → (unshift2 pos x < unshift2 pos y ↔ x < y) :=
            fun _ _ h1 h2 => by unfold unshift2; split_ifs <;> omega
          have hun_inj : ∀ x y, Pout x → Pout y → unshift2 pos x = unshift2 pos y → x = y :=
            fun _ _ h1 h2 h => by unfold unshift2 at h; split_ifs at h <;> omega
          set rPos := if u then pos else pos + 1
          set lPos := if u then pos + 1 else pos
          have hsr : s[rPos]? = some .right ∧ s[lPos]? = some .left := by
            cases u <;>
              simp only [frontRightPair_true, frontRightPair_false, List.cons.injEq, and_true]
                at heq <;>
              rcases heq with ⟨rfl, rfl⟩ <;> simp [rPos, lPos, ha, hb]
          rcases (hV.2.2.2 rPos (by cases u <;> simp [rPos] <;> omega)).1 hsr.1 with ⟨l0, hp_m⟩
          rcases (hV.2.2.2 lPos (by cases u <;> simp [lPos] <;> omega)).2 hsr.2 with ⟨r0, hq_m⟩
          set p : ℕ × ℕ := (rPos, l0); set q : ℕ × ℕ := (r0, lPos)
          have hf1 : arcs.find? (fun x => x.1 == rPos) = some p :=
            find?_eq_some_of_mem hp_m (by simp [p])
              (fun b hb h => mem_eq_of_proj hV.2.1 hb hp_m (by simpa [p] using h))
          have hf2 : arcs.find? (fun x => x.2 == lPos) = some q :=
            find?_eq_some_of_mem hq_m (by simp [q])
              (fun b hb h => mem_eq_of_proj hV.2.2.1 hb hq_m (by simpa [q] using h))
          have hP1 := perm_cons_filter arcs (fun x => decide (x ≠ p)) p hp_m (by simp)
            (fun _ _ h => by simpa using h) hnd
          have mkV : ∀ L' : List (ℕ × ℕ),
              (∀ x ∈ L', x.1 < s.length ∧ x.2 < s.length ∧ Pout x.1 ∧ Pout x.2 ∧
                s[x.1]? = some .right ∧ s[x.2]? = some .left) →
              (L'.map Prod.fst).Nodup → (L'.map Prod.snd).Nodup →
              (∀ i < s.length, Pout i → (s[i]? = some .right → ∃ l, (i, l) ∈ L') ∧
                (s[i]? = some .left → ∃ r, (r, i) ∈ L')) →
              ValidArcs (s.take pos ++ s.drop (pos + 2)) (L'.map (mapPair (unshift2 pos))) :=
            fun L' h1 h2 h3 h4 => validArcs_map_inv (P := Pout) (g := shiftUp2 pos)
              (fun x hx => by
                rcases h1 x hx with ⟨y1, y2, n1, n2, d1, d2⟩
                exact ⟨n1, n2, by rw [hlen]; unfold unshift2; split_ifs <;> omega,
                  by rw [hlen]; unfold unshift2; split_ifs <;> omega,
                  by rw [getElem?_rightCusp_unsh hp n1.1 n1.2, d1],
                  by rw [getElem?_rightCusp_unsh hp n2.1 n2.2, d2]⟩)
              hun_inj h2 h3 (fun i hi => by
                have hsh_lt : shiftUp2 pos i < s.length := by
                  rw [hlen] at hi; unfold shiftUp2; split_ifs <;> omega
                have hsh_n : Pout (shiftUp2 pos i) := by unfold shiftUp2; split_ifs <;> omega
                have hun_sh : unshift2 pos (shiftUp2 pos i) = i := by
                  unfold shiftUp2 unshift2; split_ifs <;> omega
                have hg := getElem?_rightCusp_unsh hp hsh_n.1 hsh_n.2; rw [hun_sh] at hg
                exact ⟨hsh_n, hun_sh, hg, h4 _ hsh_lt hsh_n⟩)
          have hrl_unsh : ∀ L' : List (ℕ × ℕ), (∀ r ∈ L', Pout r.1 ∧ Pout r.2) →
              rlList (L'.map (mapPair (unshift2 pos))) = rlList L' ∧
              lrList (L'.map (mapPair (unshift2 pos))) = lrList L' := fun L' hL =>
            ⟨by unfold rlList; rw [List.countP_map]
                exact List.countP_congr fun r hr => by simp [mapPair,
                  hun_lt _ _ (hL r hr).1 (hL r hr).2],
             by unfold lrList; rw [List.countP_map]
                exact List.countP_congr fun r hr => by simp [mapPair,
                  hun_lt _ _ (hL r hr).2 (hL r hr).1]⟩
          by_cases hpq : p = q
          · have hl0 : l0 = lPos := congrArg Prod.snd hpq
            set rest := arcs.filter (fun x => decide (x ≠ p))
            have hstep_eq : stepArcs arcs (.rightCusp pos u) =
                (true, rest.map (mapPair (unshift2 pos))) := by
              simp only [stepArcs]
              change (match arcs.find? (fun x => x.1 == rPos),
                  arcs.find? (fun x => x.2 == lPos) with
                | some (_, l), some (r, _) => _
                | _, _ => _) = _
              simp only [hf1, hf2, p, hl0]; dsimp only [lPos]; simp only [beq_self_eq_true,
                ↓reduceIte]
              congr 2; exact List.filter_congr fun x hx => Bool.eq_iff_iff.mpr (by
                simp only [bne_iff_ne, ne_eq, decide_not, Bool.not_eq_true',
                  decide_eq_false_iff_not]
                exact ⟨fun h e => h (e ▸ rfl), fun h e => h (mem_eq_of_proj hV.2.1 hx hp_m e)⟩)
            have hro : ∀ r ∈ rest, r.1 < s.length ∧ r.2 < s.length ∧ Pout r.1 ∧ Pout r.2 ∧
                s[r.1]? = some .right ∧ s[r.2]? = some .left := fun r hr => by
              have hrm := List.mem_of_mem_filter hr; have h1 := hV.1 r hrm
              have hd := hD.2 r hrm p hp_m (by simpa using (List.mem_filter.mp hr).2)
              simp only [p, hl0] at hd
              cases u <;> simp [rPos, lPos] at hd <;>
                exact ⟨h1.1, h1.2.1, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, h1.2.2.1, h1.2.2.2⟩
            have hV' := mkV rest hro (List.nodup_cons.mp ((hP1.map Prod.fst).nodup_iff.mp hV.2.1)).2
              (List.nodup_cons.mp ((hP1.map Prod.snd).nodup_iff.mp hV.2.2.1)).2 (fun i hi ho => by
                rcases hV.2.2.2 i hi with ⟨hR, hL⟩
                exact ⟨fun h => let ⟨l, hl⟩ := hR h; ⟨l, List.mem_filter.mpr ⟨hl, by
                    simp only [p, ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
                    intro e; have :=
                      congrArg Prod.fst e; cases u <;> simp [rPos] at this <;> omega⟩⟩,
                  fun h => let ⟨r, hr⟩ := hL h; ⟨r, List.mem_filter.mpr ⟨hr, by
                    simp only [p, hl0, ne_eq, decide_not, Bool.not_eq_true',
                      decide_eq_false_iff_not]
                    intro e; have :=
                      congrArg Prod.snd e; cases u <;> simp [lPos] at this <;> omega⟩⟩⟩)
            have hint : interlaceList (rest.map (mapPair (unshift2 pos))) = interlaceList arcs := by
              rw [interlaceList_map_mono hun_lt (fun r hr => ⟨(hro r hr).2.2.1,
                (hro r hr).2.2.2.1⟩),
                interlaceList_perm hP1 hD hnd]; simp only [interlaceList]
              rw [List.sum_eq_zero (fun x hx => by
                rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩; have hr' := hro r hr
                simp only [p, hl0]; cases u <;>
                  (simp only [rPos, lPos, ↓reduceIte, Bool.false_eq_true]
                   unfold arcsInterlaceZ2 betweenZ2; split_ifs <;> first | rfl | omega)),
                zero_add]
            rcases hrl_unsh rest (fun r hr => ⟨(hro r hr).2.2.1, (hro r hr).2.2.2.1⟩) with ⟨hrl_r,
              hlr_r⟩
            rw [hstep_eq]; refine ⟨hV', ?_, fun _ => ⟨?_, ?_⟩⟩
            · rw [hint, hrl_r]; unfold rlList; rw [hP1.countP_eq _, List.countP_cons]
              simp only [p, hl0]; cases u
              · simp only [rPos, lPos, Bool.false_eq_true, ↓reduceIte,
                  show ¬(pos + 1 < pos) by omega, decide_false, Nat.add_zero]; ring
              · simp only [rPos, lPos, ↓reduceIte, Nat.lt_add_one, decide_true,
                  Nat.cast_add, Nat.cast_one, add_zero]; ring
            · rw [hrl_r]; unfold rlList; rw [hP1.countP_eq _, List.countP_cons]
              simp only [p, hl0]; cases u <;> simp only [rPos, lPos, Bool.false_eq_true, ↓reduceIte,
                Nat.lt_add_one, show ¬(pos + 1 < pos) by omega, decide_true, decide_false] <;> omega
            · rw [hlr_r]; unfold lrList; rw [hP1.countP_eq _, List.countP_cons]
              simp only [p, hl0]; cases u <;> simp only [rPos, lPos, Bool.false_eq_true, ↓reduceIte,
                Nat.lt_add_one, show ¬(pos + 1 < pos) by omega, decide_true, decide_false] <;> omega
          · have hq_in : q ∈ arcs.filter (fun x => decide (x ≠ p)) :=
              List.mem_filter.mpr ⟨hq_m, by simp [Ne.symm hpq]⟩
            have hP := hP1.trans ((perm_cons_filter _ (fun x => decide (x ≠ q)) q hq_in (by simp)
              (fun _ _ h => by simpa using h) (hnd.filter _)).cons p)
            set rest := (arcs.filter (fun x => decide (x ≠ p))).filter (fun x => decide (x ≠ q))
            set m : ℕ × ℕ := (r0, l0)
            have hl0_ne : l0 ≠ lPos := fun h => hpq (mem_eq_of_proj hV.2.2.1 hp_m hq_m h)
            have hstep_eq : stepArcs arcs (.rightCusp pos u) =
                (false, (m :: rest).map (mapPair (unshift2 pos))) := by
              simp only [stepArcs]
              change (match arcs.find? (fun x => x.1 == rPos),
                  arcs.find? (fun x => x.2 == lPos) with
                | some (_, l), some (r, _) => _
                | _, _ => _) = _
              simp only [hf1, hf2, p, q, m]
              rw [show (l0 == if u then pos + 1 else pos) = false from
                beq_eq_false_iff_ne.mpr hl0_ne]
              simp only [Bool.false_eq_true, ↓reduceIte]
              congr 3; dsimp only [rest]; rw [List.filter_filter]
              exact List.filter_congr fun x hx => Bool.eq_iff_iff.mpr (by
                simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_not, Bool.not_eq_true',
                  decide_eq_false_iff_not]
                exact ⟨fun ⟨h1, h2⟩ => ⟨fun e => h2 (e ▸ rfl), fun e => h1 (e ▸ rfl)⟩,
                  fun ⟨h1, h2⟩ => ⟨fun e => h2 (mem_eq_of_proj hV.2.1 hx hp_m e),
                    fun e => h1 (mem_eq_of_proj hV.2.2.1 hx hq_m e)⟩⟩)
            have hmo : m.1 < s.length ∧ m.2 < s.length ∧ Pout m.1 ∧ Pout m.2 ∧
                s[m.1]? = some .right ∧ s[m.2]? = some .left := by
              have h1 := hV.1 p hp_m; have h2 := hV.1 q hq_m; have hd := hD.2 p hp_m q hq_m hpq
              have hdp := hD.1 p hp_m; have hdq := hD.1 q hq_m
              cases u <;>
                simp only [p, q, rPos, lPos, ↓reduceIte, Bool.false_eq_true] at hd hdp hdq h1 h2 <;>
                exact ⟨h2.1, h1.2.1, ⟨by dsimp [m]; omega, by dsimp [m]; omega⟩,
                  ⟨by dsimp [m]; omega, by dsimp [m]; omega⟩, h2.2.2.1, h1.2.2.2⟩
            have hro : ∀ r ∈ rest, r.1 < s.length ∧ r.2 < s.length ∧ Pout r.1 ∧ Pout r.2 ∧
                s[r.1]? = some .right ∧ s[r.2]? = some .left ∧
                r.1 ≠ m.1 ∧ r.1 ≠ m.2 ∧ r.2 ≠ m.1 ∧ r.2 ≠ m.2 := fun r hr => by
              have hrm := List.mem_of_mem_filter (List.mem_of_mem_filter hr)
              have h1 := hV.1 r hrm
              have d1 := hD.2 r hrm p hp_m
                (by simpa using (List.mem_filter.mp (List.mem_of_mem_filter hr)).2)
              have d2 := hD.2 r hrm q hq_m (by simpa using (List.mem_filter.mp hr).2)
              cases u <;> simp [p, q, rPos, lPos] at d1 d2 <;>
                exact ⟨h1.1, h1.2.1, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, h1.2.2.1, h1.2.2.2,
                  by dsimp [m]; omega, by dsimp [m]; omega, by dsimp [m]; omega,
                    by dsimp [m]; omega⟩
            have hmr_out : ∀ z ∈ m :: rest, Pout z.1 ∧ Pout z.2 := fun z hz => by
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact ⟨hmo.2.2.1, hmo.2.2.2.1⟩
              · exact ⟨(hro z hz').2.2.1, (hro z hz').2.2.2.1⟩
            have hV' := mkV (m :: rest)
              (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx'; · exact hmo
                · have := hro x hx'; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1,
                    this.2.2.2.2.1, this.2.2.2.2.2.1⟩)
              (by rw [List.map_cons, List.nodup_cons]
                  refine ⟨fun h => ?_, ?_⟩
                  · rcases List.mem_map.mp h with ⟨r, hr, e⟩
                    exact (hro r hr).2.2.2.2.2.2.1 e
                  · exact (List.nodup_cons.mp
                      (List.nodup_cons.mp ((hP.map Prod.fst).nodup_iff.mp hV.2.1)).2).2)
              (by rw [List.map_cons, List.nodup_cons]
                  refine ⟨fun h => ?_, ?_⟩
                  · rcases List.mem_map.mp h with ⟨r, hr, e⟩
                    exact (hro r hr).2.2.2.2.2.2.2.2.2 e
                  · exact (List.nodup_cons.mp
                      (List.nodup_cons.mp ((hP.map Prod.snd).nodup_iff.mp hV.2.2.1)).2).2)
              (fun i hi ho => by
                rcases hV.2.2.2 i hi with ⟨hR, hL⟩; constructor
                · intro h; rcases hR h with ⟨l, hl⟩
                  by_cases h1 : (i, l) = p
                  · exfalso; have := congrArg Prod.fst h1
                    cases u <;> simp [p, rPos] at this <;> omega
                  · by_cases h2 : (i, l) = q
                    · exact ⟨l0, by rw [show i = r0 from congrArg Prod.fst h2]; exact .head _⟩
                    · exact ⟨l, .tail _ (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hl,
                        by simp [h1]⟩, by simp [h2]⟩)⟩
                · intro h; rcases hL h with ⟨r, hr⟩
                  by_cases h1 : (r, i) = p
                  · exact ⟨r0, by rw [show i = l0 from congrArg Prod.snd h1]; exact .head _⟩
                  · by_cases h2 : (r, i) = q
                    · exfalso; have := congrArg Prod.snd h2
                      cases u <;> simp [q, lPos] at this <;> omega
                    · exact ⟨r, .tail _ (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hr,
                        by simp [h1]⟩, by simp [h2]⟩)⟩)
            have hdm : m.1 ≠ m.2 := fun h => by rw [h, hmo.2.2.2.2.2] at hmo; simp at hmo
            have hmerge_r : ∀ r ∈ rest, arcsInterlaceZ2 m.1 m.2 r.1 r.2 =
                arcsInterlaceZ2 p.1 p.2 r.1 r.2 + arcsInterlaceZ2 q.1 q.2 r.1 r.2 := fun r hr => by
              have hr' := hro r hr; have hrm := List.mem_of_mem_filter (List.mem_of_mem_filter hr)
              have d1 := hD.2 r hrm p hp_m
                (by simpa using (List.mem_filter.mp (List.mem_of_mem_filter hr)).2)
              have d2 := hD.2 r hrm q hq_m (by simpa using (List.mem_filter.mp hr).2)
              rw [arcsInterlaceZ2_comm hdm (hD.1 r hrm) hr'.2.2.2.2.2.2.1.symm
                  hr'.2.2.2.2.2.2.2.2.1.symm hr'.2.2.2.2.2.2.2.1.symm hr'.2.2.2.2.2.2.2.2.2.symm,
                arcsInterlaceZ2_comm (hD.1 p hp_m)
                  (hD.1 r hrm) d1.1.symm d1.2.2.1.symm d1.2.1.symm d1.2.2.2.symm,
                arcsInterlaceZ2_comm (hD.1 q hq_m)
                  (hD.1 r hrm) d2.1.symm d2.2.2.1.symm d2.2.1.symm d2.2.2.2.symm]
              cases u <;> simp only [p, q, m, rPos, lPos, ↓reduceIte, Bool.false_eq_true]
              · rw [arcsInterlaceZ2_swap_snd r.1 r.2 (pos + 1) l0, add_comm]
                exact arcsInterlaceZ2_merge (pos := pos) hr'.2.2.1.1 hr'.2.2.1.2 hr'.2.2.2.1.1
                  hr'.2.2.2.1.2 hr'.2.2.2.2.2.2.1 hr'.2.2.2.2.2.2.2.1 hr'.2.2.2.2.2.2.2.2.1
                  hr'.2.2.2.2.2.2.2.2.2
              · rw [arcsInterlaceZ2_swap_snd r.1 r.2 r0 l0, arcsInterlaceZ2_swap_snd r.1 r.2 pos l0]
                exact arcsInterlaceZ2_merge (pos := pos) (a := l0) (b := r0) hr'.2.2.1.1
                  hr'.2.2.1.2 hr'.2.2.2.1.1 hr'.2.2.2.1.2 hr'.2.2.2.2.2.2.2.1 hr'.2.2.2.2.2.2.1
                  hr'.2.2.2.2.2.2.2.2.2 hr'.2.2.2.2.2.2.2.2.1
            have hint : interlaceList ((m :: rest).map (mapPair (unshift2 pos))) =
                interlaceList arcs + arcsInterlaceZ2 p.1 p.2 q.1 q.2 := by
              rw [interlaceList_map_mono hun_lt hmr_out, interlaceList_perm hP hD hnd]
              simp only [interlaceList, List.map_cons, List.sum_cons]
              have hsum : (rest.map fun r => arcsInterlaceZ2 m.1 m.2 r.1 r.2).sum =
                  (rest.map fun r => arcsInterlaceZ2 p.1 p.2 r.1 r.2).sum +
                  (rest.map fun r => arcsInterlaceZ2 q.1 q.2 r.1 r.2).sum := by
                rw [List.map_congr_left hmerge_r]; clear hmerge_r; induction rest with
                | nil => simp | cons _ _ ih => simp [ih]; ring
              rw [hsum]; ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
            rcases hrl_unsh (m :: rest) hmr_out with ⟨hrl_m, hlr_m⟩
            have hrl_p : rlList arcs = rlList (p :: q :: rest) := hP.countP_eq _
            have hlr_p : lrList arcs = lrList (p :: q :: rest) := hP.countP_eq _
            have hmo' := hmo; dsimp only [m] at hmo'
            have hdm' : r0 ≠ l0 := hdm
            have hs := rightCusp_merge_z2 u hmo'.2.2.1.1 hmo'.2.2.1.2 hmo'.2.2.2.1.1
              hmo'.2.2.2.1.2 hdm'
            have hb := rightCusp_merge_bounds u (r0 := r0) (l0 := l0) (pos := pos)
            rw [hstep_eq]; refine ⟨hV', ?_, fun _ => ⟨?_, ?_⟩⟩
            · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
              rw [hint, hrl_m, rlList_cons, hrl_p, rlList_cons, rlList_cons]
              simp only [Nat.cast_add]
              rw [show (rlList rest : ZMod 2) + ((if m.1 < m.2 then 1 else 0 : ℕ) : ZMod 2) +
                  (interlaceList arcs + arcsInterlaceZ2 p.1 p.2 q.1 q.2) =
                  (rlList rest : ZMod 2) + interlaceList arcs +
                  (((if r0 < l0 then 1 else 0 : ℕ) : ZMod 2) +
                    arcsInterlaceZ2 (if u then pos else pos + 1) l0 r0
                      (if u then pos + 1 else pos)) by
                  dsimp only [p, q, m, rPos, lPos]; ring, hs]
              dsimp only [p, q, rPos, lPos]; cases u <;> simp <;> ring
            · rw [hrl_m, rlList_cons, hrl_p, rlList_cons, rlList_cons]
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              dsimp only [p, q, m, rPos, lPos]; have := hb.1; cases u <;> simp at this ⊢ <;> omega
            · rw [hlr_m, lrList_cons, hlr_p, lrList_cons, lrList_cons]
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              dsimp only [p, q, m, rPos, lPos]; have := hb.2; cases u <;> simp at this ⊢ <;> omega

private theorem front_parity_and_cf_bounds :
    ∀ (es : List FrontEvent) (s : List FrontStrandDir) (arcs : List (ℕ × ℕ)) (closed : ℕ),
      ValidArcs s arcs → runFrontEvents s es = some [] →
      ((runArcs closed arcs es).1 : ZMod 2) =
        (closed : ZMod 2) + (rlList arcs : ZMod 2) + interlaceList arcs +
        (frontDownCuspCountList es : ZMod 2) + (frontCrossingCountList es : ZMod 2) ∧
      (frontCrossingCountList es = 0 →
        (runArcs closed arcs es).1 ≤ closed + rlList arcs + frontDownCuspCountList es ∧
        (runArcs closed arcs es).1 ≤ closed + lrList arcs + frontUpCuspCountList es) := by
  intro es; induction es with
  | nil =>
      intro s arcs closed hV hrun; simp only [runFrontEvents_nil,
        Option.some.injEq] at hrun; subst hrun
      have harcs : arcs = [] := by
        cases arcs with | nil => rfl | cons p _ => have := (hV.1 p (.head _)).1; simp at this
      subst harcs; simp [runArcs, rlList, lrList, interlaceList]
  | cons e es ih =>
      intro s arcs closed hV hrun; rcases run_split_one_step hrun with ⟨s₁, hstep, htail⟩
      rcases stepArcs_props hV hstep with ⟨hV1, hpar1, hnc1⟩
      rcases ih s₁ (stepArcs arcs e).2 (closed +
        if (stepArcs arcs e).1 then 1 else 0) hV1 htail with
        ⟨hpar_t, hcf_t⟩
      refine ⟨?_, fun hcf => ?_⟩
      · simp only [runArcs, hpar_t, Nat.cast_add]
        have hEq : (closed : ZMod 2) +
            ((if (stepArcs arcs e).1 = true then 1 else 0 : ℕ) : ZMod 2) +
            (rlList (stepArcs arcs e).2 : ZMod 2) + interlaceList (stepArcs arcs e).2 =
            (closed : ZMod 2) + ((if (stepArcs arcs e).1 = true then (1 : ZMod 2) else 0) +
              (rlList (stepArcs arcs e).2 : ZMod 2) + interlaceList (stepArcs arcs e).2) := by
          split_ifs <;> simp <;> ring
        rw [hEq, hpar1]
        cases e with
        | leftCusp _ u | rightCusp _ u => cases u <;> simp <;> ring
        | crossing _ => simp; ring
      · cases e with
        | crossing _ => simp at hcf
        | leftCusp _ u =>
            have hcf' : frontCrossingCountList es = 0 := by simpa using hcf
            rcases hnc1 (by intro _ h; cases h) with ⟨hrl1, hlr1⟩
            rcases hcf_t hcf' with ⟨h1, h2⟩
            cases u <;>
              simp only [runArcs, stepArcs_leftCusp_fst, Bool.false_eq_true, ↓reduceIte,
                add_zero, frontDownCuspCountList_cons_leftCusp,
                frontUpCuspCountList_cons_leftCusp] at h1 h2 hrl1 hlr1 ⊢ <;>
              exact ⟨by omega, by omega⟩
        | rightCusp _ u =>
            have hcf' : frontCrossingCountList es = 0 := by simpa using hcf
            rcases hnc1 (by intro _ h; cases h) with ⟨hrl1, hlr1⟩
            rcases hcf_t hcf' with ⟨h1, h2⟩
            cases u <;>
              simp only [runArcs, Bool.false_eq_true, ↓reduceIte, add_zero,
                frontDownCuspCountList_cons_rightCusp,
                frontUpCuspCountList_cons_rightCusp] at h1 h2 hrl1 hlr1 ⊢ <;>
              exact ⟨by omega, by omega⟩

private theorem frontWritheAux_mod2 (s : List FrontStrandDir) (es : List FrontEvent)
    (h : ∃ s', runFrontEvents s es = some s') :
    Even (frontWritheAux s es - (frontCrossingCountList es : ℤ)) := by
  induction es generalizing s with
  | nil => simp
  | cons e es ih =>
      rcases h with ⟨s', hrun⟩; rcases run_split_one_step hrun with ⟨s₁, hstep, htail⟩
      rcases ih s₁ ⟨s', htail⟩ with ⟨k, hk⟩
      cases e with
      | leftCusp _ _ =>
          simp only [frontWritheAux_cons_leftCusp, frontCrossingCountList_cons_leftCusp,
            hstep] at hk ⊢; exact ⟨k, hk⟩
      | rightCusp _ _ =>
          simp only [frontWritheAux_cons_rightCusp, frontCrossingCountList_cons_rightCusp,
            hstep] at hk ⊢; exact ⟨k, hk⟩
      | crossing pos =>
          have hstep' := hstep; rw [stepFrontSlice_crossing] at hstep'
          cases ha : s[pos]? with | none => simp [ha] at hstep' | some a =>
            cases hb : s[pos + 1]? with | none => simp [ha, hb] at hstep' | some b =>
              simp only [frontWritheAux_cons_crossing, frontCrossingCountList_cons_crossing,
                hstep, ha, hb, Nat.cast_add, Nat.cast_one] at hk ⊢
              cases a <;> cases b <;>
                simp only [frontCrossingSign_def, ↓reduceIte, reduceCtorEq]
              · exact ⟨k, by linarith⟩
              · exact ⟨k - 1, by linarith⟩
              · exact ⟨k - 1, by linarith⟩
              · exact ⟨k, by linarith⟩

/-- Odd-parity identity: for every Legendrian knot (`frontComponentCount D = 1`),
`tb(D) + rot(D)` is odd. -/
theorem tb_add_rot_odd_parity (D : LegendrianFrontDiagram) (hknot : frontComponentCount D = 1) :
    Odd (thurstonBennequinNumber D + rotationNumber D) := by
  have hpar := (front_parity_and_cf_bounds D.events [] [] 0
    ⟨by simp, by simp, by simp, fun _ h => by simp at h⟩ D.valid).1
  rcases frontWritheAux_mod2 [] D.events ⟨[], D.valid⟩ with ⟨kw, hkw⟩
  have hrot := rotationNumber_eq_down_sub_right D
  change (frontComponentCount D : ZMod 2) = _ at hpar
  simp only [hknot, Nat.cast_one, Nat.cast_zero, rlList, interlaceList, List.countP_nil,
    zero_add] at hpar
  have hodd : (frontDownCuspCount D + frontCrossingCount D) % 2 = 1 := by
    have h1 : ((frontDownCuspCount D + frontCrossingCount D : ℕ) : ZMod 2) = 1 := by
      simp only [frontDownCuspCount_def, frontCrossingCount_def, Nat.cast_add]; exact hpar.symm
    have hmod := (ZMod.natCast_eq_zero_iff (frontDownCuspCount D + frontCrossingCount D + 1) 2).mp
      (by rw [Nat.cast_add, h1]; decide)
    omega
  refine ⟨kw + ((frontDownCuspCount D + frontCrossingCount D) / 2 : ℤ) -
    (frontRightCuspCount D : ℤ), ?_⟩
  simp only [thurstonBennequinNumber_def, frontWrithe_def, frontCrossingCount_def] at hkw hodd ⊢
  omega

/-- Oriented Seifert front resolution event sequence obtained by smoothing every crossing
according to strand orientation. -/
def orientedResolutionEvents : List FrontStrandDir → List FrontEvent → List FrontEvent
  | _, [] => []
  | s, e :: es =>
      let s' := (stepFrontSlice s e).getD []
      match e with
      | .leftCusp pos u => .leftCusp pos u :: orientedResolutionEvents s' es
      | .rightCusp pos u => .rightCusp pos u :: orientedResolutionEvents s' es
      | .crossing pos =>
          match s[pos]?, s[pos + 1]? with
          | some .right, some .left =>
              .rightCusp pos true :: .leftCusp pos true :: orientedResolutionEvents s' es
          | some .left, some .right =>
              .rightCusp pos false :: .leftCusp pos false :: orientedResolutionEvents s' es
          | _, _ => orientedResolutionEvents s' es

@[simp] theorem orientedResolutionEvents_nil (s : List FrontStrandDir) :
    orientedResolutionEvents s [] = [] := by simp only [orientedResolutionEvents]

@[simp] theorem orientedResolutionEvents_cons_leftCusp (s : List FrontStrandDir) (pos : ℕ)
    (u : Bool) (es : List FrontEvent) :
    orientedResolutionEvents s (.leftCusp pos u :: es) =
      .leftCusp pos u ::
        orientedResolutionEvents ((stepFrontSlice s (.leftCusp pos u)).getD []) es := by
  simp only [orientedResolutionEvents]

@[simp] theorem orientedResolutionEvents_cons_rightCusp (s : List FrontStrandDir) (pos : ℕ)
    (u : Bool) (es : List FrontEvent) :
    orientedResolutionEvents s (.rightCusp pos u :: es) =
      .rightCusp pos u ::
        orientedResolutionEvents ((stepFrontSlice s (.rightCusp pos u)).getD []) es := by
  simp only [orientedResolutionEvents]

@[simp] theorem orientedResolutionEvents_cons_crossing (s : List FrontStrandDir) (pos : ℕ)
    (es : List FrontEvent) :
    orientedResolutionEvents s (.crossing pos :: es) =
      let s' := (stepFrontSlice s (.crossing pos)).getD []
      match s[pos]?, s[pos + 1]? with
      | some .right, some .left =>
          .rightCusp pos true :: .leftCusp pos true :: orientedResolutionEvents s' es
      | some .left, some .right =>
          .rightCusp pos false :: .leftCusp pos false :: orientedResolutionEvents s' es
      | _, _ => orientedResolutionEvents s' es := by
  simp only [orientedResolutionEvents]; rfl

private theorem runFrontEvents_orientedResolutionEvents {s s' : List FrontStrandDir}
    {es : List FrontEvent} (h : runFrontEvents s es = some s') :
    runFrontEvents s (orientedResolutionEvents s es) = some s' := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih =>
      rcases run_split_one_step h with ⟨s₁, hstep, htail⟩
      cases e with
      | leftCusp pos u =>
          simp only [orientedResolutionEvents_cons_leftCusp, hstep, Option.getD_some,
            runFrontEvents_cons, Option.bind_some]; exact ih htail
      | rightCusp pos u =>
          simp only [orientedResolutionEvents_cons_rightCusp, hstep, Option.getD_some,
            runFrontEvents_cons, Option.bind_some]; exact ih htail
      | crossing pos =>
          have hstep' := hstep; rw [stepFrontSlice_crossing] at hstep'
          cases ha : s[pos]? with | none => simp [ha] at hstep' | some a =>
            cases hb : s[pos + 1]? with | none => simp [ha, hb] at hstep' | some b =>
              simp only [ha, hb, Option.some.injEq] at hstep'; subst hstep'
              have hp : pos + 1 < s.length := (List.getElem?_eq_some_iff.mp hb).1
              have htake_eq : s.take pos ++ [a, b] ++ s.drop (pos + 2) = s := by
                have h1 := List.take_append_drop pos s
                rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hp,
                  (List.getElem?_eq_some_iff.mp ha).2, (List.getElem?_eq_some_iff.mp hb).2] at h1
                simpa [List.append_assoc] using h1
              have hmid : (s.take pos ++ s.drop (pos + 2)).take pos = s.take pos ∧
                  (s.take pos ++ s.drop (pos + 2)).drop pos = s.drop (pos + 2) :=
                ⟨by rw [List.take_append_of_le_length (by simp; omega), List.take_take, min_self],
                 by rw [List.drop_append_of_le_length (by simp; omega)]; simp⟩
              have hlen : pos ≤ (s.take pos ++ s.drop (pos + 2)).length := by simp; omega
              cases a <;> cases b
              · simp only [orientedResolutionEvents, hstep, Option.getD_some, ha, hb]
                rw [htake_eq] at htail ⊢; exact ih htail
              · simp only [orientedResolutionEvents, hstep, Option.getD_some, ha, hb,
                  runFrontEvents_cons, stepFrontSlice_rightCusp, stepFrontSlice_leftCusp,
                  frontRightPair_true, frontLeftPair_true, ↓reduceIte,
                  Option.bind_some, hlen, hmid.1, hmid.2]; exact ih htail
              · simp only [orientedResolutionEvents, hstep, Option.getD_some, ha, hb,
                  runFrontEvents_cons, stepFrontSlice_rightCusp, stepFrontSlice_leftCusp,
                  frontRightPair_false, frontLeftPair_false, ↓reduceIte,
                  Option.bind_some, hlen, hmid.1, hmid.2]; exact ih htail
              · simp only [orientedResolutionEvents, hstep, Option.getD_some, ha, hb]
                rw [htake_eq] at htail ⊢; exact ih htail

/-- The crossing-free oriented Seifert front resolution of a Legendrian front diagram. -/
def orientedResolution (D : LegendrianFrontDiagram) : LegendrianFrontDiagram where
  events := orientedResolutionEvents [] D.events
  valid := runFrontEvents_orientedResolutionEvents D.valid

@[simp] theorem orientedResolution_events (D : LegendrianFrontDiagram) :
    (orientedResolution D).events = orientedResolutionEvents [] D.events := by
  simp only [orientedResolution]

/-- Exact number of Seifert circles of a Legendrian front diagram. -/
def seifertCircleCount (D : LegendrianFrontDiagram) : ℕ :=
  frontComponentCount (orientedResolution D)

theorem seifertCircleCount_def (D : LegendrianFrontDiagram) :
    seifertCircleCount D = frontComponentCount (orientedResolution D) := by
  simp only [seifertCircleCount]

/-- Seifert surface genus `g_S(D) = (c(D) + 2 - comp(D) - s(D)) / 2` of a front diagram,
reducing to `(c(D) + 1 - s(D)) / 2` for a Legendrian knot (`comp(D) = 1`). -/
def seifertFrontGenus (D : LegendrianFrontDiagram) : ℤ :=
  ((frontCrossingCount D : ℤ) + 2 - (frontComponentCount D : ℤ) - (seifertCircleCount D : ℤ)) / 2

theorem seifertFrontGenus_def (D : LegendrianFrontDiagram) :
    seifertFrontGenus D =
      ((frontCrossingCount D : ℤ) + 2 - (frontComponentCount D : ℤ) -
        (seifertCircleCount D : ℤ)) / 2 := by
  simp only [seifertFrontGenus]

private theorem orientedResolution_crossingFree (s : List FrontStrandDir) (es : List FrontEvent) :
    frontCrossingCountList (orientedResolutionEvents s es) = 0 := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
      cases e with
      | leftCusp _ _ =>
          simp only [orientedResolutionEvents_cons_leftCusp, frontCrossingCountList_cons_leftCusp]
          exact ih _
      | rightCusp _ _ =>
          simp only [orientedResolutionEvents_cons_rightCusp,
            frontCrossingCountList_cons_rightCusp]
          exact ih _
      | crossing pos =>
          simp only [orientedResolutionEvents]
          cases s[pos]? with
          | none => exact ih _
          | some a =>
              cases s[pos + 1]? with
              | none => cases a <;> exact ih _
              | some b => cases a <;> cases b <;> simp [ih]

private def negCrossCount (first : FrontStrandDir) : List FrontStrandDir → List FrontEvent → ℕ
  | _, [] => 0
  | s, e :: es =>
      let inc := match e with
        | .crossing pos => if s[pos]? = some first ∧ s[pos + 1]? = some first.flip then 1 else 0
        | _ => 0
      match stepFrontSlice s e with | some s' => inc + negCrossCount first s' es | none => 0

private theorem orientedResolution_counts {s s' : List FrontStrandDir} {es : List FrontEvent}
    (h : runFrontEvents s es = some s') :
    frontUpCuspCountList (orientedResolutionEvents s es) =
      frontUpCuspCountList es + 2 * negCrossCount .right s es ∧
    frontDownCuspCountList (orientedResolutionEvents s es) =
      frontDownCuspCountList es + 2 * negCrossCount .left s es ∧
    frontWritheAux s es +
      2 * ((negCrossCount .right s es : ℤ) + (negCrossCount .left s es : ℤ)) =
      (frontCrossingCountList es : ℤ) := by
  induction es generalizing s with
  | nil => simp [orientedResolutionEvents, negCrossCount]
  | cons e es ih =>
      rcases run_split_one_step h with ⟨s₁, hstep, htail⟩; rcases ih htail with ⟨hu, hd, hw⟩
      cases e with
      | leftCusp _ u =>
          cases u <;> simp only [orientedResolutionEvents_cons_leftCusp, hstep, Option.getD_some,
            frontUpCuspCountList_cons_leftCusp, frontDownCuspCountList_cons_leftCusp,
            frontCrossingCountList_cons_leftCusp, frontWritheAux_cons_leftCusp, negCrossCount,
            Bool.false_eq_true, ↓reduceIte, Nat.add_zero, zero_add] at hu hd hw ⊢ <;> omega
      | rightCusp _ u =>
          cases u <;> simp only [orientedResolutionEvents_cons_rightCusp, hstep, Option.getD_some,
            frontUpCuspCountList_cons_rightCusp, frontDownCuspCountList_cons_rightCusp,
            frontCrossingCountList_cons_rightCusp, frontWritheAux_cons_rightCusp, negCrossCount,
            Bool.false_eq_true, ↓reduceIte, Nat.add_zero, zero_add] at hu hd hw ⊢ <;> omega
      | crossing pos =>
          have hstep' := hstep; rw [stepFrontSlice_crossing] at hstep'
          cases ha : s[pos]? with | none => simp [ha] at hstep' | some a =>
            cases hb : s[pos + 1]? with | none => simp [ha, hb] at hstep' | some b =>
              cases a <;> cases b <;>
                simp only [orientedResolutionEvents, hstep, ha, hb, negCrossCount, Option.getD_some,
                  FrontStrandDir.flip_right, FrontStrandDir.flip_left,
                  Option.some.injEq, and_self, ↓reduceIte, reduceCtorEq, and_false, false_and,
                  frontUpCuspCountList_cons_rightCusp, frontUpCuspCountList_cons_leftCusp,
                  frontUpCuspCountList_cons_crossing,
                  frontDownCuspCountList_cons_rightCusp, frontDownCuspCountList_cons_leftCusp,
                  frontDownCuspCountList_cons_crossing,
                  frontCrossingCountList_cons_crossing, frontWritheAux_cons_crossing,
                  frontCrossingSign_def, Bool.false_eq_true, Nat.add_zero,
                  zero_add] at hu hd hw ⊢ <;>
                exact ⟨by omega, by omega, by push_cast; linarith⟩

/-- Front-resolution Seifert Bennequin upper bound:
`tb(D) + |rot(D)| ≤ #crossings(D) - seifertCircleCount(D)`. -/
theorem tb_add_abs_rot_le_seifert (D : LegendrianFrontDiagram) :
    thurstonBennequinNumber D + |rotationNumber D| ≤
      (frontCrossingCount D : ℤ) - (seifertCircleCount D : ℤ) := by
  have hcnt := orientedResolution_counts D.valid
  have hcf := (front_parity_and_cf_bounds (orientedResolutionEvents [] D.events) [] [] 0
    ⟨by simp, by simp, by simp, fun _ h => by simp at h⟩
    (runFrontEvents_orientedResolutionEvents D.valid)).2
    (orientedResolution_crossingFree [] D.events)
  have hrot := rotationNumber_eq_down_sub_right D; have h2rot := two_mul_rotationNumber D
  simp only [seifertCircleCount_def, frontComponentCount_def, orientedResolution_events,
    frontCrossingCount_def, frontDownCuspCount_def, frontUpCuspCount_def, frontWrithe_def,
    thurstonBennequinNumber_def, rlList, lrList, List.countP_nil, Nat.zero_add]
    at hrot h2rot hcf hcnt ⊢
  rcases abs_cases (rotationNumber D) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> omega

/-- Upper bound on the Seifert circle count in terms of right cusps and negative crossings:
`2 * seifertCircleCount D ≤ 2 * frontRightCuspCount D + frontCrossingCount D - frontWrithe D`. -/
theorem two_mul_seifertCircleCount_le (D : LegendrianFrontDiagram) :
    2 * (seifertCircleCount D : ℤ) ≤
      2 * (frontRightCuspCount D : ℤ) + (frontCrossingCount D : ℤ) - frontWrithe D := by
  have hcnt := orientedResolution_counts D.valid
  have hcf := (front_parity_and_cf_bounds (orientedResolutionEvents [] D.events) [] [] 0
    ⟨by simp, by simp, by simp, fun _ h => by simp at h⟩
    (runFrontEvents_orientedResolutionEvents D.valid)).2
    (orientedResolution_crossingFree [] D.events)
  have hud := frontUpCuspCount_add_downCuspCount D
  have hlr := frontLeftCuspCount_eq_rightCuspCount D
  simp only [seifertCircleCount_def, frontComponentCount_def, orientedResolution_events,
    frontCrossingCount_def, frontDownCuspCount_def, frontUpCuspCount_def, frontWrithe_def,
    frontCuspCount_def, rlList, lrList, List.countP_nil, Nat.zero_add] at hcf hcnt hud hlr ⊢
  omega

/-- Exact genus identity for a Legendrian knot:
`2 * seifertFrontGenus D - 1 = #crossings(D) - seifertCircleCount(D)`. -/
theorem two_mul_seifertFrontGenus_sub_one (D : LegendrianFrontDiagram)
    (hknot : frontComponentCount D = 1) :
    2 * seifertFrontGenus D - 1 = (frontCrossingCount D : ℤ) - (seifertCircleCount D : ℤ) := by
  have hp1 := (front_parity_and_cf_bounds D.events [] [] 0
    ⟨by simp, by simp, by simp, fun _ h => by simp at h⟩ D.valid).1
  have hp2 := (front_parity_and_cf_bounds (orientedResolutionEvents [] D.events) [] [] 0
    ⟨by simp, by simp, by simp, fun _ h => by simp at h⟩
    (runFrontEvents_orientedResolutionEvents D.valid)).1
  have hcnt := orientedResolution_counts D.valid
  have hcf0 := orientedResolution_crossingFree [] D.events
  have hmod : ((frontCrossingCount D + frontComponentCount D : ℕ) : ZMod 2) =
      (seifertCircleCount D : ZMod 2) := by
    simp only [seifertCircleCount_def, frontComponentCount_def, orientedResolution_events,
      frontCrossingCount_def] at *
    simp only [rlList, interlaceList, List.countP_nil, Nat.cast_zero, zero_add, hcf0, add_zero]
      at hp1 hp2
    rw [hp2, hcnt.2.1]; push_cast; rw [hp1]; ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
  have h0 : ((((frontCrossingCount D + frontComponentCount D : ℕ) : ℤ) -
      (seifertCircleCount D : ℤ) : ℤ) : ZMod 2) = 0 := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hmod, sub_self]
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0 with ⟨k, hk⟩
  simp only [seifertFrontGenus_def, hknot] at hk ⊢; push_cast at hk; omega

/-- Front-resolution Seifert Bennequin bound in genus form:
`tb(D) + |rot(D)| ≤ 2 * seifertFrontGenus(D) - 1` for every Legendrian knot `D`. -/
theorem tb_add_abs_rot_le_two_mul_seifertFrontGenus_sub_one (D : LegendrianFrontDiagram)
    (hknot : frontComponentCount D = 1) :
    thurstonBennequinNumber D + |rotationNumber D| ≤ 2 * seifertFrontGenus D - 1 := by
  rw [two_mul_seifertFrontGenus_sub_one D hknot]; exact tb_add_abs_rot_le_seifert D

end KnotTheory.LegendrianHyperbolicRandom
