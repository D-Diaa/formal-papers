/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Legendrian.FrontThurstonBennequin.LegendrianSeifertBennequin

import Mathlib.Data.List.Basic
import Mathlib.Data.List.Count
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Chekanov–Pushkar Normal Rulings, Stabilization Obstruction, and Front Witnesses

This module develops ungraded, oriented (2-graded), and Maslov-graded Chekanov–Pushkar /
Fuchs–Rutherford normal rulings of oriented Legendrian front diagrams under standard Lean axioms,
building on `FrontDiagramInvariants` and `LegendrianSeifertBennequin`:

* Canonical slice pairings (`SlicePairing`, `pairingLeftCusp`, `pairingRightCusp`,
  `pairingPass`), the Chekanov–Pushkar normality predicate (`isNormalSwitch`), ungraded and
  oriented normal rulings (`IsNormalRuling`, `IsOrientedNormalRuling`), Maslov potentials
  (`FrontMaslovPotential`, `IsMaslovGradedNormalRuling`), and ruling polynomial enumeration
  (`orientedNormalRulings`, `orientedNormalRulingCount`, `orientedRulingPolyCoeff`).
* Slice-pairing preservation across left cusps, right cusps, and crossing steps.
* The Chekanov–Pushkar stabilization obstruction (`not_isNormalRuling_posStabilize`,
  `not_isNormalRuling_negStabilize`, vanishing of normal ruling counts under stabilization).
* Concrete non-degenerate witnesses: `standardUnknotFront`, `maxTbRightTrefoilFront`,
  `posStabilizedUnknotFront`, and `negStabilizedUnknotFront`.
-/

public section

namespace KnotTheory.LegendrianHyperbolicRandom

/-! ### Section 1: Slice Pairings, Normal Switches, Maslov Grading, and Enumeration -/

/-- A valid pairing of `n` active front strands: a fixed-point-free involution `p` of length `n`
where `p[i]? = some j` records that strand `i` is paired with strand `j`. -/
def SlicePairing (n : ℕ) (p : List ℕ) : Prop :=
  p.length = n ∧ ∀ i, i < n → ∃ j, p[i]? = some j ∧ j < n ∧ j ≠ i ∧ p[j]? = some i

theorem slicePairing_def (n : ℕ) (p : List ℕ) :
    SlicePairing n p ↔
      p.length = n ∧ ∀ i, i < n → ∃ j, p[i]? = some j ∧ j < n ∧ j ≠ i ∧ p[j]? = some i :=
  Iff.rfl

@[simp] theorem slicePairing_nil : SlicePairing 0 [] :=
  ⟨rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩

/-- The Chekanov–Pushkar normality condition for switching two crossing strands at `(pos, pos + 1)`
whose companion strands lie at `a` and `b`: the intervals `[min pos a, max pos a]` and
`[min (pos + 1) b, max (pos + 1) b]` are nested or disjoint, never interlaced. -/
@[expose] def isNormalSwitch (pos a b : ℕ) : Bool :=
  decide ((a < pos ∧ pos + 1 < b) ∨ (b < a ∧ a < pos) ∨ (pos + 1 < b ∧ b < a))

theorem isNormalSwitch_def (pos a b : ℕ) :
    isNormalSwitch pos a b =
      decide ((a < pos ∧ pos + 1 < b) ∨ (b < a ∧ a < pos) ∨ (pos + 1 < b ∧ b < a)) := rfl

/-- Update a slice pairing across a left cusp inserted at `pos`. -/
@[expose] def pairingLeftCusp (pos : ℕ) (p : List ℕ) : List ℕ :=
  (p.take pos).map (shiftUp2 pos) ++ [pos + 1, pos] ++ (p.drop pos).map (shiftUp2 pos)

theorem pairingLeftCusp_def (pos : ℕ) (p : List ℕ) :
    pairingLeftCusp pos p =
      (p.take pos).map (shiftUp2 pos) ++ [pos + 1, pos] ++ (p.drop pos).map (shiftUp2 pos) := rfl

/-- Update a slice pairing across a right cusp at `pos`: strands `pos` and `pos + 1` must be
paired with each other. -/
@[expose] def pairingRightCusp (pos : ℕ) (p : List ℕ) : Option (List ℕ) :=
  if p[pos]? = some (pos + 1) ∧ p[pos + 1]? = some pos then
    some ((p.take pos ++ p.drop (pos + 2)).map (unshift2 pos))
  else none

theorem pairingRightCusp_def (pos : ℕ) (p : List ℕ) :
    pairingRightCusp pos p =
      if p[pos]? = some (pos + 1) ∧ p[pos + 1]? = some pos then
        some ((p.take pos ++ p.drop (pos + 2)).map (unshift2 pos))
      else none := rfl

/-- Update a slice pairing across a non-switching crossing at `pos` (conjugation by `swapAdj`). -/
@[expose] def pairingPass (pos : ℕ) (p : List ℕ) : Option (List ℕ) :=
  match p[pos]?, p[pos + 1]? with
  | some a, some b => some ((p.take pos ++ [b, a] ++ p.drop (pos + 2)).map (swapAdj pos))
  | _, _ => none

theorem pairingPass_def (pos : ℕ) (p : List ℕ) :
    pairingPass pos p =
      match p[pos]?, p[pos + 1]? with
      | some a, some b => some ((p.take pos ++ [b, a] ++ p.drop (pos + 2)).map (swapAdj pos))
      | _, _ => none := rfl

/-- Update a slice pairing across a crossing at `pos` with switch choice `sw`. Companion strands
may never cross (`a ≠ pos + 1`); switches require `isNormalSwitch pos a b`, and when
`oriented = true` also require a positive crossing (`d₁ = d₂`). -/
@[expose] def stepCrossingPairing (oriented : Bool) (s : List FrontStrandDir) (p : List ℕ)
    (pos : ℕ) (sw : Bool) : Option (List ℕ) :=
  match s[pos]?, s[pos + 1]?, p[pos]?, p[pos + 1]? with
  | some d₁, some d₂, some a, some b =>
      if a = pos + 1 then none
      else if sw then
        if (!oriented || decide (d₁ = d₂)) && isNormalSwitch pos a b then some p else none
      else
        pairingPass pos p
  | _, _, _, _ => none

theorem stepCrossingPairing_def (oriented : Bool) (s : List FrontStrandDir) (p : List ℕ)
    (pos : ℕ) (sw : Bool) :
    stepCrossingPairing oriented s p pos sw =
      match s[pos]?, s[pos + 1]?, p[pos]?, p[pos + 1]? with
      | some d₁, some d₂, some a, some b =>
          if a = pos + 1 then none
          else if sw then
            if (!oriented || decide (d₁ = d₂)) && isNormalSwitch pos a b then some p else none
          else pairingPass pos p
      | _, _, _, _ => none := rfl

/-- Execute a switch schedule across a list of front events, returning the final slice pairing. -/
@[expose] def runNormalRuling (oriented : Bool) :
    List FrontStrandDir → List ℕ → List FrontEvent → List Bool → Option (List ℕ)
  | _, p, [], [] => some p
  | _, _, [], _ :: _ => none
  | s, p, .leftCusp pos u :: es, sws =>
      match stepFrontSlice s (.leftCusp pos u) with
      | some s' => runNormalRuling oriented s' (pairingLeftCusp pos p) es sws
      | none => none
  | s, p, .rightCusp pos u :: es, sws =>
      match stepFrontSlice s (.rightCusp pos u), pairingRightCusp pos p with
      | some s', some p' => runNormalRuling oriented s' p' es sws
      | _, _ => none
  | _, _, .crossing _ :: _, [] => none
  | s, p, .crossing pos :: es, sw :: sws =>
      match stepFrontSlice s (.crossing pos), stepCrossingPairing oriented s p pos sw with
      | some s', some p' => runNormalRuling oriented s' p' es sws
      | _, _ => none

@[simp] theorem runNormalRuling_nil_nil (oriented : Bool) (s : List FrontStrandDir) (p : List ℕ) :
    runNormalRuling oriented s p [] [] = some p := rfl

@[simp] theorem runNormalRuling_nil_cons (oriented : Bool) (s : List FrontStrandDir) (p : List ℕ)
    (b : Bool) (sws : List Bool) :
    runNormalRuling oriented s p [] (b :: sws) = none := rfl

theorem runNormalRuling_leftCusp (oriented : Bool) (s : List FrontStrandDir) (p : List ℕ)
    (pos : ℕ) (u : Bool) (es : List FrontEvent) (sws : List Bool) :
    runNormalRuling oriented s p (.leftCusp pos u :: es) sws =
      match stepFrontSlice s (.leftCusp pos u) with
      | some s' => runNormalRuling oriented s' (pairingLeftCusp pos p) es sws
      | none => none := rfl

theorem runNormalRuling_rightCusp (oriented : Bool) (s : List FrontStrandDir) (p : List ℕ)
    (pos : ℕ) (u : Bool) (es : List FrontEvent) (sws : List Bool) :
    runNormalRuling oriented s p (.rightCusp pos u :: es) sws =
      match stepFrontSlice s (.rightCusp pos u), pairingRightCusp pos p with
      | some s', some p' => runNormalRuling oriented s' p' es sws
      | _, _ => none := rfl

@[simp] theorem runNormalRuling_crossing_nil (oriented : Bool) (s : List FrontStrandDir)
    (p : List ℕ) (pos : ℕ) (es : List FrontEvent) :
    runNormalRuling oriented s p (.crossing pos :: es) [] = none := rfl

theorem runNormalRuling_crossing_cons (oriented : Bool) (s : List FrontStrandDir) (p : List ℕ)
    (pos : ℕ) (es : List FrontEvent) (sw : Bool) (sws : List Bool) :
    runNormalRuling oriented s p (.crossing pos :: es) (sw :: sws) =
      match stepFrontSlice s (.crossing pos), stepCrossingPairing oriented s p pos sw with
      | some s', some p' => runNormalRuling oriented s' p' es sws
      | _, _ => none := rfl

/-- Predicate asserting that `switches` defines an ungraded normal ruling of `D`. -/
def IsNormalRuling (D : LegendrianFrontDiagram) (switches : List Bool) : Prop :=
  runNormalRuling false [] [] D.events switches = some []

/-- Predicate asserting that `switches` defines an oriented (2-graded) normal ruling of `D`. -/
def IsOrientedNormalRuling (D : LegendrianFrontDiagram) (switches : List Bool) : Prop :=
  runNormalRuling true [] [] D.events switches = some []

theorem isNormalRuling_def (D : LegendrianFrontDiagram) (switches : List Bool) :
    IsNormalRuling D switches ↔ runNormalRuling false [] [] D.events switches = some [] :=
  Iff.rfl

theorem isOrientedNormalRuling_def (D : LegendrianFrontDiagram) (switches : List Bool) :
    IsOrientedNormalRuling D switches ↔ runNormalRuling true [] [] D.events switches = some [] :=
  Iff.rfl

private theorem stepCrossingPairing_of_oriented {s : List FrontStrandDir} {p p' : List ℕ}
    {pos : ℕ} {sw : Bool} (h : stepCrossingPairing true s p pos sw = some p') :
    stepCrossingPairing false s p pos sw = some p' := by
  simp only [stepCrossingPairing] at h ⊢
  cases h1 : s[pos]? <;> cases h2 : s[pos + 1]? <;>
    cases h3 : p[pos]? <;> cases h4 : p[pos + 1]? <;>
    simp only [h1, h2, h3, h4] at h ⊢ <;> try exact h
  split_ifs at h ⊢ <;> simp_all

private theorem runNormalRuling_of_oriented {s : List FrontStrandDir} {p p' : List ℕ}
    {es : List FrontEvent} {sws : List Bool}
    (h : runNormalRuling true s p es sws = some p') :
    runNormalRuling false s p es sws = some p' := by
  induction es generalizing s p sws with
  | nil => cases sws <;> exact h
  | cons e es ih =>
      cases e with
      | leftCusp pos u =>
          simp only [runNormalRuling] at h ⊢
          cases hs : stepFrontSlice s (.leftCusp pos u) <;> simp only [hs] at h ⊢
          · cases h
          · exact ih h
      | rightCusp pos u =>
          simp only [runNormalRuling] at h ⊢
          cases hs : stepFrontSlice s (.rightCusp pos u) <;> cases hp : pairingRightCusp pos p <;>
            simp only [hs, hp] at h ⊢ <;> try cases h
          exact ih h
      | crossing pos =>
          cases sws with
          | nil => exact h
          | cons sw rest =>
              simp only [runNormalRuling] at h ⊢
              cases hs : stepFrontSlice s (.crossing pos) <;>
                cases hp : stepCrossingPairing true s p pos sw <;>
                simp only [hs, hp] at h ⊢ <;> try cases h
              rw [stepCrossingPairing_of_oriented hp]; exact ih h

/-- Every oriented (2-graded) normal ruling is an ungraded normal ruling. -/
theorem IsOrientedNormalRuling.isNormalRuling {D : LegendrianFrontDiagram} {switches : List Bool}
    (h : IsOrientedNormalRuling D switches) : IsNormalRuling D switches :=
  runNormalRuling_of_oriented h

/-- Execute a 2-grading-compatible integer Maslov potential across front events: at every left
cusp, `[m, m + 1]` is inserted (lower strand `m`, upper strand `m + 1`) with
`m % 2 = if upward then 1 else 0` (so `.right` strands carry even Maslov labels, `.left` strands
carry odd Maslov labels, and `μ` increases by `1` across upward cusps and decreases by `1` across
downward cusps); right cusps close `[a, a + 1]`, and crossings swap adjacent labels. -/
@[expose] def runMaslov :
    List FrontStrandDir → List ℤ → List FrontEvent → List ℤ → Option (List ℤ)
  | _, μ, [], [] => some μ
  | _, _, [], _ :: _ => none
  | _, _, .leftCusp _ _ :: _, [] => none
  | s, μ, .leftCusp pos u :: es, m :: ms =>
      if m % 2 = (if u then 1 else 0) then
        match stepFrontSlice s (.leftCusp pos u) with
        | some s' => runMaslov s' (μ.take pos ++ [m, m + 1] ++ μ.drop pos) es ms
        | none => none
      else none
  | s, μ, .rightCusp pos u :: es, ms =>
      match stepFrontSlice s (.rightCusp pos u), μ[pos]?, μ[pos + 1]? with
      | some s', some a, some b =>
          if b = a + 1 then runMaslov s' (μ.take pos ++ μ.drop (pos + 2)) es ms else none
      | _, _, _ => none
  | s, μ, .crossing pos :: es, ms =>
      match stepFrontSlice s (.crossing pos), μ[pos]?, μ[pos + 1]? with
      | some s', some a, some b =>
          runMaslov s' (μ.take pos ++ [b, a] ++ μ.drop (pos + 2)) es ms
      | _, _, _ => none

/-- A 2-grading-compatible integer Maslov potential on a Legendrian front diagram `D`, specified
by the lower-strand Maslov integer at each left cusp. -/
@[ext]
structure FrontMaslovPotential (D : LegendrianFrontDiagram) : Type where
  /-- Lower-strand Maslov label assigned at each left cusp of `D`, left to right. -/
  leftLabels : List ℤ
  /-- Compatibility of the Maslov potential across all events of `D`. -/
  valid : runMaslov [] [] D.events leftLabels = some []
  deriving DecidableEq

/-- Execute a Maslov-graded normal ruling across front events, requiring `μ[pos]? = μ[pos + 1]?`
at every switching crossing. -/
@[expose] def runMaslovNormalRuling :
    List FrontStrandDir → List ℤ → List ℕ → List FrontEvent → List ℤ → List Bool →
      Option (List ℕ)
  | _, _, p, [], [], [] => some p
  | _, _, _, [], _, _ => none
  | _, _, _, .leftCusp _ _ :: _, [], _ => none
  | s, μ, p, .leftCusp pos u :: es, m :: ms, sws =>
      if m % 2 = (if u then 1 else 0) then
        match stepFrontSlice s (.leftCusp pos u) with
        | some s' =>
            runMaslovNormalRuling s' (μ.take pos ++ [m, m + 1] ++ μ.drop pos)
              (pairingLeftCusp pos p) es ms sws
        | none => none
      else none
  | s, μ, p, .rightCusp pos u :: es, ms, sws =>
      match stepFrontSlice s (.rightCusp pos u), μ[pos]?, μ[pos + 1]?, pairingRightCusp pos p with
      | some s', some a, some b, some p' =>
          if b = a + 1 then
            runMaslovNormalRuling s' (μ.take pos ++ μ.drop (pos + 2)) p' es ms sws
          else none
      | _, _, _, _ => none
  | _, _, _, .crossing _ :: _, _, [] => none
  | s, μ, p, .crossing pos :: es, ms, sw :: sws =>
      match stepFrontSlice s (.crossing pos), μ[pos]?, μ[pos + 1]? with
      | some s', some a, some b =>
          if sw && !(a == b) then none
          else
            match stepCrossingPairing false s p pos sw with
            | some p' =>
                runMaslovNormalRuling s' (μ.take pos ++ [b, a] ++ μ.drop (pos + 2)) p' es ms sws
            | none => none
      | _, _, _ => none

/-- Predicate asserting that `switches` defines a Maslov-graded normal ruling of `D` with respect
to the Maslov potential `μ`. -/
def IsMaslovGradedNormalRuling (D : LegendrianFrontDiagram) (μ : FrontMaslovPotential D)
    (switches : List Bool) : Prop :=
  runMaslovNormalRuling [] [] [] D.events μ.leftLabels switches = some []

theorem isMaslovGradedNormalRuling_def (D : LegendrianFrontDiagram) (μ : FrontMaslovPotential D)
    (switches : List Bool) :
    IsMaslovGradedNormalRuling D μ switches ↔
      runMaslovNormalRuling [] [] [] D.events μ.leftLabels switches = some [] :=
  Iff.rfl

private def MaslovParityOk (s : List FrontStrandDir) (μ : List ℤ) : Prop :=
  μ.length = s.length ∧
    ∀ k, k < s.length → ∀ d m, s[k]? = some d → μ[k]? = some m →
      (m % 2 = 0 ↔ d = .right)

private theorem getElem?_insert2 {α : Type*} (L : List α) {pos : ℕ} (x y : α)
    (hp : pos ≤ L.length) (k : ℕ) :
    (L.take pos ++ [x, y] ++ L.drop pos)[k]? =
      if k < pos then L[k]? else if k = pos then some x else if k = pos + 1 then some y
      else L[k - 2]? := by
  have ht : (L.take pos).length = pos := List.length_take_of_le hp
  rw [List.append_assoc]
  split_ifs with h1 h2 h3
  · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt h1]
  · subst h2; rw [List.getElem?_append_right (by omega), ht, Nat.sub_self]; rfl
  · subst h3; rw [List.getElem?_append_right (by omega), ht, show pos + 1 - pos = 1 by omega]; rfl
  · rw [List.getElem?_append_right (by omega), ht,
      List.getElem?_append_right (by simp; omega), List.length_cons, List.length_cons,
      List.length_nil, List.getElem?_drop]; congr 1; omega

private theorem getElem?_remove2 {α : Type*} (L : List α) {pos : ℕ} (hp : pos + 1 < L.length)
    (k : ℕ) :
    (L.take pos ++ L.drop (pos + 2))[k]? = if k < pos then L[k]? else L[k + 2]? := by
  have ht : (L.take pos).length = pos := List.length_take_of_le (by omega)
  split_ifs with h1
  · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt h1]
  · rw [List.getElem?_append_right (by omega), ht, List.getElem?_drop]; congr 1; omega

private theorem getElem?_swap2 {α : Type*} (L : List α) {pos : ℕ} {a b : α}
    (ha : L[pos]? = some a) (hb : L[pos + 1]? = some b) (k : ℕ) :
    (L.take pos ++ [b, a] ++ L.drop (pos + 2))[k]? = L[swapAdj pos k]? := by
  have hp : pos + 1 < L.length := (List.getElem?_eq_some_iff.mp hb).1
  have ht : (L.take pos).length = pos := List.length_take_of_le (by omega)
  rw [List.append_assoc, swapAdj_def]; split_ifs with h1 h2
  · subst h1; rw [List.getElem?_append_right (by omega), ht, Nat.sub_self]; simpa using hb.symm
  · subst h2; rw [List.getElem?_append_right (by omega), ht, show pos + 1 - pos = 1 by omega]
    simpa using ha.symm
  · by_cases hlt : k < pos
    · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt]
    · rw [List.getElem?_append_right (by omega), ht,
        List.getElem?_append_right (by simp; omega), List.length_cons, List.length_cons,
        List.length_nil, List.getElem?_drop]; congr 1; omega

private theorem maslovParityOk_leftCusp {s : List FrontStrandDir} {μ : List ℤ}
    {pos : ℕ} {u : Bool} {m : ℤ} (hM : MaslovParityOk s μ) (hp : pos ≤ s.length)
    (hm : m % 2 = if u then 1 else 0) :
    MaslovParityOk (s.take pos ++ frontLeftPair u ++ s.drop pos)
      (μ.take pos ++ [m, m + 1] ++ μ.drop pos) := by
  have hlen := hM.1
  refine ⟨by simp [frontLeftPair_length, hlen]; omega, fun k hk d v hd hv => ?_⟩
  cases u <;> simp only [frontLeftPair_false, frontLeftPair_true, Bool.false_eq_true,
    ↓reduceIte] at hd hk hm <;>
    (rw [getElem?_insert2 s _ _ hp] at hd; rw [getElem?_insert2 μ m (m + 1) (by omega)] at hv;
     split_ifs at hd hv with h1 h2 h3)
  all_goals first
    | exact hM.2 k (by omega) d v hd hv
    | (simp only [Option.some.injEq] at hd hv; subst hd hv; simp; omega)
    | exact hM.2 (k - 2) (by simp at hk; omega) d v hd hv

private theorem maslovParityOk_rightCusp {s : List FrontStrandDir} {μ : List ℤ}
    {pos : ℕ} (hM : MaslovParityOk s μ) (hp : pos + 1 < s.length) :
    MaslovParityOk (s.take pos ++ s.drop (pos + 2)) (μ.take pos ++ μ.drop (pos + 2)) := by
  have hlen := hM.1
  refine ⟨by simp [hlen], fun k hk d v hd hv => ?_⟩
  rw [getElem?_remove2 s hp] at hd; rw [getElem?_remove2 μ (by omega)] at hv
  split_ifs at hd hv with h1
  · exact hM.2 k (by omega) d v hd hv
  · exact hM.2 (k + 2) (by simp at hk; omega) d v hd hv

private theorem maslovParityOk_crossing {s : List FrontStrandDir} {μ : List ℤ}
    {pos : ℕ} {d₁ d₂ : FrontStrandDir} {a b : ℤ} (hM : MaslovParityOk s μ)
    (hd₁ : s[pos]? = some d₁) (hd₂ : s[pos + 1]? = some d₂)
    (ha : μ[pos]? = some a) (hb : μ[pos + 1]? = some b) :
    MaslovParityOk (s.take pos ++ [d₂, d₁] ++ s.drop (pos + 2))
      (μ.take pos ++ [b, a] ++ μ.drop (pos + 2)) := by
  have hp : pos + 1 < s.length := (List.getElem?_eq_some_iff.mp hd₂).1
  have hlen := hM.1
  refine ⟨by simp [hlen], fun k hk d v hd hv => ?_⟩
  rw [getElem?_swap2 s hd₁ hd₂] at hd; rw [getElem?_swap2 μ ha hb] at hv
  exact hM.2 (swapAdj pos k) (by simp at hk; rw [swapAdj_def]; split_ifs <;> omega) d v hd hv

private theorem runMaslovNormalRuling_isOriented {s : List FrontStrandDir} {μ : List ℤ}
    {p p' : List ℕ} {es : List FrontEvent} {ms : List ℤ} {sws : List Bool}
    (hM : MaslovParityOk s μ)
    (h : runMaslovNormalRuling s μ p es ms sws = some p') :
    runNormalRuling true s p es sws = some p' := by
  induction es generalizing s μ p ms sws with
  | nil => cases ms <;> cases sws <;> simp [runMaslovNormalRuling] at h; simp [runNormalRuling, h]
  | cons e es ih =>
      cases e with
      | leftCusp pos u =>
          cases ms with
          | nil => simp [runMaslovNormalRuling] at h
          | cons m ms' =>
              simp only [runMaslovNormalRuling] at h
              by_cases hm : m % 2 = if u then 1 else 0
              · simp only [hm, ↓reduceIte] at h
                cases hs : stepFrontSlice s (.leftCusp pos u) <;> simp only [hs] at h
                · cases h
                · rename_i s'
                  have hp := step_leftCusp_le hs
                  have hs' : s' = s.take pos ++ frontLeftPair u ++ s.drop pos := by
                    rw [stepFrontSlice_leftCusp] at hs
                    simp only [hp, ↓reduceIte, Option.some.injEq] at hs; exact hs.symm
                  subst hs'; simp only [runNormalRuling, hs]
                  exact ih (maslovParityOk_leftCusp hM hp hm) h
              · simp only [hm, ↓reduceIte] at h; cases h
      | rightCusp pos u =>
          simp only [runMaslovNormalRuling] at h
          cases hs : stepFrontSlice s (.rightCusp pos u) <;> cases ha : μ[pos]? <;>
            cases hb : μ[pos + 1]? <;> cases hp : pairingRightCusp pos p <;>
            simp only [hs, ha, hb, hp] at h <;> try cases h
          rename_i s' a b p₁; split_ifs at h with hab
          have hlt := step_rightCusp_lt hs
          have hs' : s' = s.take pos ++ s.drop (pos + 2) := by
            rw [stepFrontSlice_rightCusp] at hs
            cases g1 : s[pos]? <;> cases g2 : s[pos + 1]? <;> simp only [g1, g2] at hs <;>
              try cases hs
            split_ifs at hs; exact (Option.some.inj hs).symm
          subst hs'; simp only [runNormalRuling, hs, hp]
          exact ih (maslovParityOk_rightCusp hM hlt) h
      | crossing pos =>
          cases sws with
          | nil => simp [runMaslovNormalRuling] at h
          | cons sw rest =>
              simp only [runMaslovNormalRuling] at h
              cases hs : stepFrontSlice s (.crossing pos) <;> cases ha : μ[pos]? <;>
                cases hb : μ[pos + 1]? <;> simp only [hs, ha, hb] at h <;> try cases h
              rename_i s' a b; split_ifs at h with hsw
              cases hcp : stepCrossingPairing false s p pos sw <;> simp only [hcp] at h
              · cases h
              · rename_i p₁
                have hlt := step_crossing_lt hs
                have hs'' := hs; rw [stepFrontSlice_crossing] at hs''
                cases hd₁ : s[pos]? <;> cases hd₂ : s[pos + 1]? <;>
                  simp only [hd₁, hd₂] at hs'' <;> cases hs''
                rename_i d₁ d₂
                have hcp_ori : stepCrossingPairing true s p pos sw = some p₁ := by
                  cases sw with
                  | false => simpa [stepCrossingPairing, hd₁, hd₂] using hcp
                  | true =>
                      have hab : a = b := by simpa using hsw
                      subst hab
                      have h1 := hM.2 pos (by omega) d₁ a hd₁ ha
                      have h2 := hM.2 (pos + 1) hlt d₂ a hd₂ hb
                      have hdeq : d₁ = d₂ := by cases d₁ <;> cases d₂ <;> simp_all
                      subst hdeq
                      simp only [stepCrossingPairing, hd₁, hd₂] at hcp ⊢
                      cases hp1 : p[pos]? <;> cases hp2 : p[pos + 1]? <;>
                        simp only [hp1, hp2, Bool.not_true, Bool.not_false, Bool.false_or,
                          Bool.true_or, Bool.true_and, decide_true] at hcp ⊢ <;> exact hcp
                simp only [runNormalRuling, hs, hcp_ori]
                exact ih (maslovParityOk_crossing hM hd₁ hd₂ ha hb) h

/-- Every Maslov-graded normal ruling is an oriented (2-graded) normal ruling. -/
theorem IsMaslovGradedNormalRuling.isOrientedNormalRuling {D : LegendrianFrontDiagram}
    {μ : FrontMaslovPotential D} {switches : List Bool}
    (h : IsMaslovGradedNormalRuling D μ switches) : IsOrientedNormalRuling D switches :=
  runMaslovNormalRuling_isOriented ⟨rfl, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩ h

/-- Number of switches `s(R)` in a ruling switch schedule. -/
@[expose] def rulingSwitchCount (switches : List Bool) : ℕ := switches.count true

theorem rulingSwitchCount_def (switches : List Bool) :
    rulingSwitchCount switches = switches.count true := rfl

@[simp] theorem rulingSwitchCount_nil : rulingSwitchCount [] = 0 := rfl

@[simp] theorem rulingSwitchCount_cons (b : Bool) (bs : List Bool) :
    rulingSwitchCount (b :: bs) = rulingSwitchCount bs + if b then 1 else 0 := by
  cases b <;> simp [rulingSwitchCount]

@[simp] theorem rulingSwitchCount_append (a b : List Bool) :
    rulingSwitchCount (a ++ b) = rulingSwitchCount a + rulingSwitchCount b := by
  simp [rulingSwitchCount, List.count_append]

/-- Ruling Euler-characteristic difference `j(R) = s(R) - r(D)` (so `χ(Σ_R) = -j(R)`). -/
@[expose] def rulingEulerDiff (D : LegendrianFrontDiagram) (switches : List Bool) : ℤ :=
  (rulingSwitchCount switches : ℤ) - (frontRightCuspCount D : ℤ)

theorem rulingEulerDiff_def (D : LegendrianFrontDiagram) (switches : List Bool) :
    rulingEulerDiff D switches =
      (rulingSwitchCount switches : ℤ) - (frontRightCuspCount D : ℤ) := rfl

/-- Genus of the ruling surface associated with a normal ruling of `D`:
`g(R) = (j(R) + 2 - comp(D)) / 2`, reducing to `(j(R) + 1) / 2` for a Legendrian knot. -/
@[expose] def rulingGenus (D : LegendrianFrontDiagram) (switches : List Bool) : ℤ :=
  (rulingEulerDiff D switches + 2 - (frontComponentCount D : ℤ)) / 2

theorem rulingGenus_def (D : LegendrianFrontDiagram) (switches : List Bool) :
    rulingGenus D switches =
      (rulingEulerDiff D switches + 2 - (frontComponentCount D : ℤ)) / 2 := rfl

/-- Exact finite enumeration of all normal ruling switch schedules from `(s, p)` across `es`. -/
@[expose] def normalRulingsAux (oriented : Bool) :
    List FrontStrandDir → List ℕ → List FrontEvent → List (List Bool)
  | _, p, [] => if p = [] then [[]] else []
  | s, p, .leftCusp pos u :: es =>
      match stepFrontSlice s (.leftCusp pos u) with
      | some s' => normalRulingsAux oriented s' (pairingLeftCusp pos p) es
      | none => []
  | s, p, .rightCusp pos u :: es =>
      match stepFrontSlice s (.rightCusp pos u), pairingRightCusp pos p with
      | some s', some p' => normalRulingsAux oriented s' p' es
      | _, _ => []
  | s, p, .crossing pos :: es =>
      match stepFrontSlice s (.crossing pos) with
      | none => []
      | some s' =>
          let pass := match stepCrossingPairing oriented s p pos false with
            | some p' => (normalRulingsAux oriented s' p' es).map (false :: ·)
            | none => []
          let sw := match stepCrossingPairing oriented s p pos true with
            | some p' => (normalRulingsAux oriented s' p' es).map (true :: ·)
            | none => []
          pass ++ sw

theorem normalRulingsAux_nil (oriented : Bool) (s : List FrontStrandDir) (p : List ℕ) :
    normalRulingsAux oriented s p [] = if p = [] then [[]] else [] := rfl

theorem normalRulingsAux_leftCusp (oriented : Bool) (s : List FrontStrandDir) (p : List ℕ)
    (pos : ℕ) (u : Bool) (es : List FrontEvent) :
    normalRulingsAux oriented s p (.leftCusp pos u :: es) =
      match stepFrontSlice s (.leftCusp pos u) with
      | some s' => normalRulingsAux oriented s' (pairingLeftCusp pos p) es
      | none => [] := rfl

theorem normalRulingsAux_rightCusp (oriented : Bool) (s : List FrontStrandDir) (p : List ℕ)
    (pos : ℕ) (u : Bool) (es : List FrontEvent) :
    normalRulingsAux oriented s p (.rightCusp pos u :: es) =
      match stepFrontSlice s (.rightCusp pos u), pairingRightCusp pos p with
      | some s', some p' => normalRulingsAux oriented s' p' es
      | _, _ => [] := rfl

theorem normalRulingsAux_crossing (oriented : Bool) (s : List FrontStrandDir) (p : List ℕ)
    (pos : ℕ) (es : List FrontEvent) :
    normalRulingsAux oriented s p (.crossing pos :: es) =
      match stepFrontSlice s (.crossing pos) with
      | none => []
      | some s' =>
          (match stepCrossingPairing oriented s p pos false with
            | some p' => (normalRulingsAux oriented s' p' es).map (false :: ·)
            | none => []) ++
          (match stepCrossingPairing oriented s p pos true with
            | some p' => (normalRulingsAux oriented s' p' es).map (true :: ·)
            | none => []) := rfl

/-- Complete duplicate-free list of all ungraded normal rulings of `D`. -/
def normalRulings (D : LegendrianFrontDiagram) : List (List Bool) :=
  normalRulingsAux false [] [] D.events

/-- Complete duplicate-free list of all oriented (2-graded) normal rulings of `D`. -/
def orientedNormalRulings (D : LegendrianFrontDiagram) : List (List Bool) :=
  normalRulingsAux true [] [] D.events

/-- Total number of ungraded normal rulings of `D`. -/
def normalRulingCount (D : LegendrianFrontDiagram) : ℕ := (normalRulings D).length

/-- Total number of oriented (2-graded) normal rulings of `D`. -/
def orientedNormalRulingCount (D : LegendrianFrontDiagram) : ℕ := (orientedNormalRulings D).length

/-- Coefficient of `z^j` in the ungraded Chekanov–Pushkar ruling polynomial of `D`. -/
def ungradedRulingPolyCoeff (D : LegendrianFrontDiagram) (j : ℤ) : ℕ :=
  (normalRulings D).countP fun sw => decide (rulingEulerDiff D sw = j)

/-- Coefficient of `z^j` in the oriented (2-graded) Chekanov–Pushkar ruling polynomial of `D`. -/
def orientedRulingPolyCoeff (D : LegendrianFrontDiagram) (j : ℤ) : ℕ :=
  (orientedNormalRulings D).countP fun sw => decide (rulingEulerDiff D sw = j)

theorem normalRulings_def (D : LegendrianFrontDiagram) :
    normalRulings D = normalRulingsAux false [] [] D.events := by simp only [normalRulings]

theorem orientedNormalRulings_def (D : LegendrianFrontDiagram) :
    orientedNormalRulings D = normalRulingsAux true [] [] D.events := by
  simp only [orientedNormalRulings]

theorem normalRulingCount_def (D : LegendrianFrontDiagram) :
    normalRulingCount D = (normalRulings D).length := by simp only [normalRulingCount]

theorem orientedNormalRulingCount_def (D : LegendrianFrontDiagram) :
    orientedNormalRulingCount D = (orientedNormalRulings D).length := by
  simp only [orientedNormalRulingCount]

theorem ungradedRulingPolyCoeff_def (D : LegendrianFrontDiagram) (j : ℤ) :
    ungradedRulingPolyCoeff D j =
      (normalRulings D).countP fun sw => decide (rulingEulerDiff D sw = j) := by
  simp only [ungradedRulingPolyCoeff]

theorem orientedRulingPolyCoeff_def (D : LegendrianFrontDiagram) (j : ℤ) :
    orientedRulingPolyCoeff D j =
      (orientedNormalRulings D).countP fun sw => decide (rulingEulerDiff D sw = j) := by
  simp only [orientedRulingPolyCoeff]

private theorem mem_normalRulingsAux_iff (oriented : Bool) (s : List FrontStrandDir)
    (p : List ℕ) (es : List FrontEvent) (sws : List Bool) :
    sws ∈ normalRulingsAux oriented s p es ↔ runNormalRuling oriented s p es sws = some [] := by
  induction es generalizing s p sws with
  | nil => cases sws <;> by_cases hp : p = [] <;> simp [normalRulingsAux, runNormalRuling, hp]
  | cons e es ih =>
      cases e with
      | leftCusp pos u =>
          simp only [normalRulingsAux, runNormalRuling]
          cases stepFrontSlice s (.leftCusp pos u) <;> [simp; exact ih _ _ sws]
      | rightCusp pos u =>
          simp only [normalRulingsAux, runNormalRuling]
          cases stepFrontSlice s (.rightCusp pos u) <;> [simp;
            cases pairingRightCusp pos p <;> [simp; exact ih _ _ sws]]
      | crossing pos =>
          simp only [normalRulingsAux]
          cases hs : stepFrontSlice s (.crossing pos) with
          | none => cases sws <;> simp [runNormalRuling, hs]
          | some s' =>
              cases sws with
              | nil =>
                  simp only [runNormalRuling, List.mem_append, reduceCtorEq, iff_false, not_or]
                  exact ⟨by cases stepCrossingPairing oriented s p pos false <;> simp,
                         by cases stepCrossingPairing oriented s p pos true <;> simp⟩
              | cons sw rest =>
                  simp only [runNormalRuling, hs, List.mem_append]
                  cases sw <;>
                    (cases h1 : stepCrossingPairing oriented s p pos false <;>
                     cases h2 : stepCrossingPairing oriented s p pos true <;>
                     simp [ih])

private theorem nodup_normalRulingsAux (oriented : Bool) (s : List FrontStrandDir)
    (p : List ℕ) (es : List FrontEvent) : (normalRulingsAux oriented s p es).Nodup := by
  induction es generalizing s p with
  | nil => by_cases hp : p = [] <;> simp [normalRulingsAux, hp]
  | cons e es ih =>
      cases e with
      | leftCusp pos u =>
          simp only [normalRulingsAux]
          cases stepFrontSlice s (.leftCusp pos u) <;> [simp; exact ih _ _]
      | rightCusp pos u =>
          simp only [normalRulingsAux]
          cases stepFrontSlice s (.rightCusp pos u) <;> [simp;
            cases pairingRightCusp pos p <;> [simp; exact ih _ _]]
      | crossing pos =>
          simp only [normalRulingsAux]
          cases stepFrontSlice s (.crossing pos) with
          | none => simp
          | some s' =>
              refine List.nodup_append.mpr ⟨?_, ?_, fun x hx y hy hxy => ?_⟩
              · cases stepCrossingPairing oriented s p pos false <;>
                  [simp; exact (ih s' _).map fun _ _ h => (List.cons.inj h).2]
              · cases stepCrossingPairing oriented s p pos true <;>
                  [simp; exact (ih s' _).map fun _ _ h => (List.cons.inj h).2]
              · subst hxy
                cases h1 : stepCrossingPairing oriented s p pos false <;>
                  cases h2 : stepCrossingPairing oriented s p pos true <;>
                  simp only [h1, h2, List.mem_map] at hx hy <;> try contradiction
                rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, h⟩; cases h

theorem mem_normalRulings_iff (D : LegendrianFrontDiagram) (switches : List Bool) :
    switches ∈ normalRulings D ↔ IsNormalRuling D switches :=
  mem_normalRulingsAux_iff false [] [] D.events switches

theorem mem_orientedNormalRulings_iff (D : LegendrianFrontDiagram) (switches : List Bool) :
    switches ∈ orientedNormalRulings D ↔ IsOrientedNormalRuling D switches :=
  mem_normalRulingsAux_iff true [] [] D.events switches

theorem nodup_normalRulings (D : LegendrianFrontDiagram) : (normalRulings D).Nodup :=
  nodup_normalRulingsAux false [] [] D.events

theorem nodup_orientedNormalRulings (D : LegendrianFrontDiagram) :
    (orientedNormalRulings D).Nodup :=
  nodup_normalRulingsAux true [] [] D.events

theorem orientedNormalRulingCount_pos_iff_exists (D : LegendrianFrontDiagram) :
    0 < orientedNormalRulingCount D ↔ ∃ switches, IsOrientedNormalRuling D switches := by
  simp only [orientedNormalRulingCount, List.length_pos_iff_exists_mem,
    mem_orientedNormalRulings_iff]

theorem normalRulingCount_pos_iff_exists (D : LegendrianFrontDiagram) :
    0 < normalRulingCount D ↔ ∃ switches, IsNormalRuling D switches := by
  simp only [normalRulingCount, List.length_pos_iff_exists_mem, mem_normalRulings_iff]

/-! ### Section 2: Slice Pairing Preservation API -/

theorem SlicePairing.inj {n : ℕ} {p : List ℕ} (hP : SlicePairing n p) {k m j : ℕ}
    (hk : p[k]? = some j) (hm : p[m]? = some j) : k = m := by
  have hklt : k < n := hP.1 ▸ (List.getElem?_eq_some_iff.mp hk).1
  have hmlt : m < n := hP.1 ▸ (List.getElem?_eq_some_iff.mp hm).1
  rcases hP.2 k hklt with ⟨j₁, hj₁, _, _, h1⟩; rcases hP.2 m hmlt with ⟨j₂, hj₂, _, _, h2⟩
  rw [hk] at hj₁; rw [hm] at hj₂; cases hj₁; cases hj₂
  rw [h1] at h2; exact Option.some.inj h2

theorem getElem?_pairingLeftCusp (pos : ℕ) (p : List ℕ) (hp : pos ≤ p.length) (k : ℕ) :
    (pairingLeftCusp pos p)[k]? =
      if k < pos then (p[k]?).map (shiftUp2 pos)
      else if k = pos then some (pos + 1)
      else if k = pos + 1 then some pos
      else (p[k - 2]?).map (shiftUp2 pos) := by
  have h1 : pairingLeftCusp pos p =
      (p.map (shiftUp2 pos)).take pos ++ [pos + 1, pos] ++ (p.map (shiftUp2 pos)).drop pos := by
    simp [pairingLeftCusp, List.map_take, List.map_drop]
  rw [h1, getElem?_insert2 _ (pos + 1) pos (by simp [hp])]; simp [List.getElem?_map]

theorem getElem?_pairingRightCusp {pos : ℕ} {p p' : List ℕ}
    (h : pairingRightCusp pos p = some p') (k : ℕ) :
    p'[k]? = (if k < pos then p[k]? else p[k + 2]?).map (unshift2 pos) := by
  simp only [pairingRightCusp] at h; split_ifs at h with hc
  have hlt : pos + 1 < p.length := (List.getElem?_eq_some_iff.mp hc.2).1
  cases h; rw [List.getElem?_map, getElem?_remove2 p hlt]

theorem getElem?_pairingPass {pos : ℕ} {p p' : List ℕ}
    (h : pairingPass pos p = some p') (k : ℕ) :
    p'[k]? = (p[swapAdj pos k]?).map (swapAdj pos) := by
  simp only [pairingPass] at h
  cases ha : p[pos]? <;> cases hb : p[pos + 1]? <;> simp only [ha, hb, Option.some.injEq] at h
  · cases h
  · cases h
  · cases h
  · subst h; rw [List.getElem?_map, getElem?_swap2 p ha hb]

theorem slicePairing_leftCusp {n pos : ℕ} {p : List ℕ}
    (hP : SlicePairing n p) (hp : pos ≤ n) : SlicePairing (n + 2) (pairingLeftCusp pos p) := by
  have hlen := hP.1
  refine ⟨by simp [pairingLeftCusp, hlen]; omega, fun i hi => ?_⟩
  rw [getElem?_pairingLeftCusp pos p (by omega)]; split_ifs with h1 h2 h3
  · rcases hP.2 i (by omega) with ⟨j, hj, hjn, hne, hji⟩
    refine ⟨shiftUp2 pos j, by simp [hj], by rw [shiftUp2_def]; split_ifs <;> omega,
      by rw [shiftUp2_def]; split_ifs <;> omega, ?_⟩
    rw [getElem?_pairingLeftCusp pos p (by omega), shiftUp2_def]
    split_ifs <;> try omega
    · simp [hji, h1]
    · simp [show j + 2 - 2 = j by omega, hji, h1]
  · exact ⟨pos + 1, rfl, by omega, by omega,
      by rw [getElem?_pairingLeftCusp pos p (by omega)]; simp [h2]⟩
  · exact ⟨pos, rfl, by omega, by omega,
      by rw [getElem?_pairingLeftCusp pos p (by omega)]; simp [h3]⟩
  · rcases hP.2 (i - 2) (by omega) with ⟨j, hj, hjn, hne, hji⟩
    refine ⟨shiftUp2 pos j, by simp [hj], by rw [shiftUp2_def]; split_ifs <;> omega,
      by rw [shiftUp2_def]; split_ifs <;> omega, ?_⟩
    rw [getElem?_pairingLeftCusp pos p (by omega), shiftUp2_def]
    split_ifs <;> try omega
    · simp only [hji, Option.map_some, shiftUp2_of_le (show pos ≤ i - 2 by omega),
        Option.some.injEq]; omega
    · simp only [show j + 2 - 2 = j by omega, hji, Option.map_some,
        shiftUp2_of_le (show pos ≤ i - 2 by omega), Option.some.injEq]; omega

theorem slicePairing_rightCusp {n pos : ℕ} {p p' : List ℕ}
    (hP : SlicePairing n p) (h : pairingRightCusp pos p = some p') : SlicePairing (n - 2) p' := by
  have hlen := hP.1
  have hc : p[pos]? = some (pos + 1) ∧ p[pos + 1]? = some pos := by
    simp only [pairingRightCusp] at h; split_ifs at h with hc; exact hc
  have hlt : pos + 1 < n := hlen ▸ (List.getElem?_eq_some_iff.mp hc.2).1
  have hp'len : p'.length = n - 2 := by
    simp only [pairingRightCusp, hc, and_self, ↓reduceIte, Option.some.injEq] at h
    subst h; simp [hlen]; omega
  refine ⟨hp'len, fun i hi => ?_⟩
  rw [getElem?_pairingRightCusp h]; split_ifs with h1
  · rcases hP.2 i (by omega) with ⟨j, hj, hjn, hjk, hji⟩
    have hj0 : j ≠ pos := fun e => by have := hP.inj hj (e ▸ hc.2); omega
    have hj1 : j ≠ pos + 1 := fun e => by have := hP.inj hj (e ▸ hc.1); omega
    refine ⟨unshift2 pos j, by simp [hj], by rw [unshift2_def]; split_ifs <;> omega,
      by rw [unshift2_def]; split_ifs <;> omega, ?_⟩
    rw [getElem?_pairingRightCusp h, unshift2_def]; split_ifs <;> try omega
    · simp [hji, h1]
    · simp [show j - 2 + 2 = j by omega, hji, h1]
  · rcases hP.2 (i + 2) (by omega) with ⟨j, hj, hjn, hjk, hji⟩
    have hj0 : j ≠ pos := fun e => by have := hP.inj hj (e ▸ hc.2); omega
    have hj1 : j ≠ pos + 1 := fun e => by have := hP.inj hj (e ▸ hc.1); omega
    refine ⟨unshift2 pos j, by simp [hj], by rw [unshift2_def]; split_ifs <;> omega,
      by rw [unshift2_def]; split_ifs <;> omega, ?_⟩
    rw [getElem?_pairingRightCusp h, unshift2_def]; split_ifs <;> try omega
    · simp [hji, unshift2_of_le (show pos ≤ i + 2 by omega)]
    · simp [show j - 2 + 2 = j by omega, hji, unshift2_of_le (show pos ≤ i + 2 by omega)]

theorem slicePairing_pass {n pos : ℕ} {p p' : List ℕ}
    (hP : SlicePairing n p) (h : pairingPass pos p = some p') : SlicePairing n p' := by
  have hlen := hP.1
  have hp' : pos + 1 < n ∧ p'.length = n := by
    simp only [pairingPass] at h
    cases ha : p[pos]? <;> cases hb : p[pos + 1]? <;> simp only [ha, hb, Option.some.injEq] at h
    · cases h
    · cases h
    · cases h
    · subst h; have := (List.getElem?_eq_some_iff.mp hb).1; exact ⟨by omega, by simp [hlen]; omega⟩
  refine ⟨hp'.2, fun i hi => ?_⟩
  rcases hP.2 (swapAdj pos i) (by rw [swapAdj_def]; split_ifs <;> omega) with ⟨j, hj, hjn, hne, hji⟩
  refine ⟨swapAdj pos j, by rw [getElem?_pairingPass h, hj]; rfl,
    by rw [swapAdj_def]; split_ifs <;> omega,
    fun e => hne (by simpa using congrArg (swapAdj pos) e),
    by rw [getElem?_pairingPass h, swapAdj_swapAdj, hji, Option.map_some, swapAdj_swapAdj]⟩

theorem slicePairing_stepCrossing {oriented : Bool} {s : List FrontStrandDir}
    {p p' : List ℕ} {pos : ℕ} {sw : Bool}
    (hP : SlicePairing s.length p) (h : stepCrossingPairing oriented s p pos sw = some p') :
    SlicePairing s.length p' := by
  simp only [stepCrossingPairing] at h
  cases h1 : s[pos]? <;> cases h2 : s[pos + 1]? <;> cases h3 : p[pos]? <;>
    cases h4 : p[pos + 1]? <;> simp only [h1, h2, h3, h4] at h <;> try cases h
  split_ifs at h
  · cases h; exact hP
  · exact slicePairing_pass hP h

/-! ### Section 3: Stabilization Obstruction -/

private theorem runNormalRuling_append_none {oriented : Bool} {s : List FrontStrandDir}
    {p : List ℕ} {pre mid post : List FrontEvent} {sws : List Bool}
    (hnone : ∀ s₁ p₁ sws₁, SlicePairing s₁.length p₁ → runFrontEvents s pre = some s₁ →
      runNormalRuling oriented s₁ p₁ (mid ++ post) sws₁ = none)
    (hP : SlicePairing s.length p) :
    runNormalRuling oriented s p (pre ++ mid ++ post) sws = none := by
  induction pre generalizing s p sws with
  | nil => exact hnone s p sws hP (runFrontEvents_nil s)
  | cons e pre ih =>
      have hnone' : ∀ s₁, stepFrontSlice s e = some s₁ →
          ∀ s₂ p₂ sws₂, SlicePairing s₂.length p₂ → runFrontEvents s₁ pre = some s₂ →
            runNormalRuling oriented s₂ p₂ (mid ++ post) sws₂ = none :=
        fun s₁ hs s₂ p₂ sws₂ hP₂ hr =>
          hnone s₂ p₂ sws₂ hP₂ (by rw [runFrontEvents_cons, hs]; exact hr)
      cases e with
      | leftCusp pos u =>
          simp only [List.cons_append, runNormalRuling]
          cases hs : stepFrontSlice s (.leftCusp pos u) with
          | none => rfl
          | some s₁ =>
              have hlen := stepFrontSlice_length hs; dsimp at hlen
              have hP1 : SlicePairing s₁.length (pairingLeftCusp pos p) := by
                have := slicePairing_leftCusp hP (step_leftCusp_le hs)
                rwa [show s.length + 2 = s₁.length by omega] at this
              exact ih (hnone' s₁ hs) hP1
      | rightCusp pos u =>
          simp only [List.cons_append, runNormalRuling]
          cases hs : stepFrontSlice s (.rightCusp pos u) with
          | none => rfl
          | some s₁ =>
              cases hp : pairingRightCusp pos p with
              | none => rfl
              | some p₁ =>
                  have hlen := stepFrontSlice_length hs; dsimp at hlen
                  have hP1 : SlicePairing s₁.length p₁ := by
                    have := slicePairing_rightCusp hP hp
                    rwa [show s.length - 2 = s₁.length by omega] at this
                  exact ih (hnone' s₁ hs) hP1
      | crossing pos =>
          cases sws with
          | nil => rfl
          | cons sw rest =>
              simp only [List.cons_append, runNormalRuling]
              cases hs : stepFrontSlice s (.crossing pos) with
              | none => rfl
              | some s₁ =>
                  cases hp : stepCrossingPairing oriented s p pos sw with
                  | none => rfl
                  | some p₁ =>
                      have hlen := stepFrontSlice_length hs; dsimp at hlen
                      have hP1 : SlicePairing s₁.length p₁ := by
                        have := slicePairing_stepCrossing hP hp
                        rwa [show s.length = s₁.length by omega] at this
                      exact ih (hnone' s₁ hs) hP1

private theorem pairingRightCusp_stabilizeZigZag_none {n i : ℕ} {p : List ℕ}
    (hP : SlicePairing n p) (hi : i < n) :
    pairingRightCusp (i + 1) (pairingLeftCusp i p) = none ∧
      pairingRightCusp i (pairingLeftCusp (i + 1) p) = none := by
  have hlen := hP.1
  constructor
  · have g1 : (pairingLeftCusp i p)[i + 1]? = some i := by
      rw [getElem?_pairingLeftCusp i p (by omega)]; simp
    simp [pairingRightCusp, g1, show i ≠ i + 1 + 1 by omega]
  · rcases hP.2 i hi with ⟨a, ha, _, _, _⟩
    have g0 : (pairingLeftCusp (i + 1) p)[i]? = some (shiftUp2 (i + 1) a) := by
      rw [getElem?_pairingLeftCusp (i + 1) p (by omega)]; simp [ha]
    have hne : shiftUp2 (i + 1) a ≠ i + 1 := by rw [shiftUp2_def]; split_ifs <;> omega
    simp [pairingRightCusp, g0, hne]

/-- Stabilization obstruction: positively stabilized Legendrian fronts admit no normal ruling
(graded or ungraded). -/
theorem not_isNormalRuling_posStabilize (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) (switches : List Bool) :
    ¬ IsNormalRuling (posStabilize D k i hi) switches := by
  rw [isNormalRuling_def, posStabilize_events]
  have hnone : runNormalRuling false [] []
      (D.events.take k ++ stabilizeZigZag true i ((D.sliceAt k)[i]'hi) ++ D.events.drop k)
      switches = none := by
    refine runNormalRuling_append_none (fun s₁ p₁ sws₁ hP₁ hr => ?_) slicePairing_nil
    have hs1 : s₁ = D.sliceAt k := Option.some.inj (hr.symm.trans (D.runFrontEvents_take k))
    subst hs1
    have hzz := pairingRightCusp_stabilizeZigZag_none hP₁ hi
    cases (D.sliceAt k)[i]'hi <;>
      simp only [stabilizeZigZag_def, List.cons_append, List.nil_append, runNormalRuling]
    · cases stepFrontSlice (D.sliceAt k) (.leftCusp i false) <;> simp [hzz.1]
    · cases stepFrontSlice (D.sliceAt k) (.leftCusp (i + 1) false) <;> simp [hzz.2]
  rw [hnone]; simp

/-- Stabilization obstruction: negatively stabilized Legendrian fronts admit no normal ruling
(graded or ungraded). -/
theorem not_isNormalRuling_negStabilize (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) (switches : List Bool) :
    ¬ IsNormalRuling (negStabilize D k i hi) switches := by
  rw [isNormalRuling_def, negStabilize_events]
  have hnone : runNormalRuling false [] []
      (D.events.take k ++ stabilizeZigZag false i ((D.sliceAt k)[i]'hi) ++ D.events.drop k)
      switches = none := by
    refine runNormalRuling_append_none (fun s₁ p₁ sws₁ hP₁ hr => ?_) slicePairing_nil
    have hs1 : s₁ = D.sliceAt k := Option.some.inj (hr.symm.trans (D.runFrontEvents_take k))
    subst hs1
    have hzz := pairingRightCusp_stabilizeZigZag_none hP₁ hi
    cases (D.sliceAt k)[i]'hi <;>
      simp only [stabilizeZigZag_def, List.cons_append, List.nil_append, runNormalRuling]
    · cases stepFrontSlice (D.sliceAt k) (.leftCusp (i + 1) true) <;> simp [hzz.2]
    · cases stepFrontSlice (D.sliceAt k) (.leftCusp i true) <;> simp [hzz.1]
  rw [hnone]; simp

theorem normalRulingCount_posStabilize (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) :
    normalRulingCount (posStabilize D k i hi) = 0 := by
  by_contra h
  rcases (normalRulingCount_pos_iff_exists _).mp (Nat.pos_of_ne_zero h) with ⟨sw, hsw⟩
  exact not_isNormalRuling_posStabilize D k i hi sw hsw

theorem normalRulingCount_negStabilize (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) :
    normalRulingCount (negStabilize D k i hi) = 0 := by
  by_contra h
  rcases (normalRulingCount_pos_iff_exists _).mp (Nat.pos_of_ne_zero h) with ⟨sw, hsw⟩
  exact not_isNormalRuling_negStabilize D k i hi sw hsw

theorem orientedNormalRulingCount_posStabilize (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) :
    orientedNormalRulingCount (posStabilize D k i hi) = 0 := by
  by_contra h
  rcases (orientedNormalRulingCount_pos_iff_exists _).mp (Nat.pos_of_ne_zero h) with ⟨sw, hsw⟩
  exact not_isNormalRuling_posStabilize D k i hi sw hsw.isNormalRuling

theorem orientedNormalRulingCount_negStabilize (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) :
    orientedNormalRulingCount (negStabilize D k i hi) = 0 := by
  by_contra h
  rcases (orientedNormalRulingCount_pos_iff_exists _).mp (Nat.pos_of_ne_zero h) with ⟨sw, hsw⟩
  exact not_isNormalRuling_negStabilize D k i hi sw hsw.isNormalRuling

/-! ### Section 4: Concrete Non-Degenerate Legendrian Front Witnesses -/

/-- The standard maximal-`tb` Legendrian unknot front diagram (`tb = -1`, `rot = 0`, `g = 0`,
unique oriented normal ruling `[]`). -/
@[expose] def standardUnknotFront : LegendrianFrontDiagram where
  events := [.leftCusp 0 true, .rightCusp 0 false]
  valid := rfl

/-- The standard maximal-`tb` Legendrian right-handed trefoil front diagram (`tb = 1`, `rot = 0`,
`g = 1`, 3 oriented normal rulings with ruling polynomial `2 z⁻¹ + z`). -/
@[expose] def maxTbRightTrefoilFront : LegendrianFrontDiagram where
  events := [.leftCusp 0 false, .leftCusp 1 false, .crossing 0, .crossing 0, .crossing 0,
    .rightCusp 1 true, .rightCusp 0 true]
  valid := rfl

private theorem standardUnknotFront_sliceAt_one :
    standardUnknotFront.sliceAt 1 = [.left, .right] :=
  Option.some.inj ((standardUnknotFront.runFrontEvents_take 1).symm.trans rfl)

private theorem standardUnknotFront_sliceAt_one_pos :
    0 < (standardUnknotFront.sliceAt 1).length := by
  rw [standardUnknotFront_sliceAt_one]; decide

/-- Positively stabilized Legendrian unknot (`tb = -2`, `rot = 1`, no normal rulings). -/
def posStabilizedUnknotFront : LegendrianFrontDiagram :=
  posStabilize standardUnknotFront 1 0 standardUnknotFront_sliceAt_one_pos

/-- Negatively stabilized Legendrian unknot (`tb = -2`, `rot = -1`, no normal rulings). -/
def negStabilizedUnknotFront : LegendrianFrontDiagram :=
  negStabilize standardUnknotFront 1 0 standardUnknotFront_sliceAt_one_pos

/-- Non-degenerate witness properties of `standardUnknotFront`. -/
theorem standardUnknotFront_invariants :
    thurstonBennequinNumber standardUnknotFront = -1 ∧
      rotationNumber standardUnknotFront = 0 ∧
      frontComponentCount standardUnknotFront = 1 ∧
      seifertFrontGenus standardUnknotFront = 0 ∧
      orientedNormalRulingCount standardUnknotFront = 1 ∧
      orientedRulingPolyCoeff standardUnknotFront (-1) = 1 ∧
      IsMaslovGradedNormalRuling standardUnknotFront ⟨[1], by decide⟩ [] := by
  have hcomp : frontComponentCount standardUnknotFront = 1 := by
    simp [frontComponentCount_def, standardUnknotFront, runArcs_cons, stepArcs_leftCusp,
      stepArcs_rightCusp]
  refine ⟨rfl, rfl, hcomp, ?_, ?_, ?_, ?_⟩
  · simp [seifertFrontGenus_def, seifertCircleCount_def, frontComponentCount_def,
      orientedResolution_events, standardUnknotFront, frontCrossingCount_def,
      stepFrontSlice_leftCusp, stepFrontSlice_rightCusp, runArcs_cons, stepArcs_leftCusp,
      stepArcs_rightCusp]
  · rw [orientedNormalRulingCount_def, orientedNormalRulings_def]; rfl
  · rw [orientedRulingPolyCoeff_def, orientedNormalRulings_def]; rfl
  · rw [isMaslovGradedNormalRuling_def]; rfl

/-- Non-degenerate witness properties of `maxTbRightTrefoilFront`. -/
theorem maxTbRightTrefoilFront_invariants :
    thurstonBennequinNumber maxTbRightTrefoilFront = 1 ∧
      rotationNumber maxTbRightTrefoilFront = 0 ∧
      frontComponentCount maxTbRightTrefoilFront = 1 ∧
      seifertFrontGenus maxTbRightTrefoilFront = 1 ∧
      orientedNormalRulingCount maxTbRightTrefoilFront = 3 ∧
      orientedRulingPolyCoeff maxTbRightTrefoilFront 1 = 1 ∧
      orientedRulingPolyCoeff maxTbRightTrefoilFront (-1) = 2 ∧
      IsMaslovGradedNormalRuling maxTbRightTrefoilFront ⟨[0, 0], by decide⟩
        [true, true, true] := by
  have hcomp : frontComponentCount maxTbRightTrefoilFront = 1 := by
    simp [frontComponentCount_def, maxTbRightTrefoilFront, runArcs_cons, stepArcs_leftCusp,
      stepArcs_rightCusp, stepArcs_crossing, shiftUp2_def, unshift2_def, swapAdj_def]
  have hrul : orientedNormalRulings maxTbRightTrefoilFront =
      [[false, false, true], [true, false, false], [true, true, true]] := by
    simp [orientedNormalRulings_def, maxTbRightTrefoilFront, normalRulingsAux,
      stepFrontSlice_leftCusp, stepFrontSlice_rightCusp, stepFrontSlice_crossing,
      pairingLeftCusp, pairingRightCusp, stepCrossingPairing, pairingPass, isNormalSwitch_def,
      swapAdj_def]
  refine ⟨rfl, rfl, hcomp, ?_, ?_, ?_, ?_, ?_⟩
  · simp [seifertFrontGenus_def, seifertCircleCount_def, frontComponentCount_def,
      orientedResolution_events, maxTbRightTrefoilFront, frontCrossingCount_def,
      stepFrontSlice_leftCusp, stepFrontSlice_rightCusp, stepFrontSlice_crossing,
      runArcs_cons, stepArcs_leftCusp, stepArcs_rightCusp, stepArcs_crossing,
      shiftUp2_def, unshift2_def, swapAdj_def]
  · simp [orientedNormalRulingCount_def, hrul]
  · rw [orientedRulingPolyCoeff_def, hrul]
    simp [rulingEulerDiff_def, frontRightCuspCount_def, frontRightCuspCountList_def,
      maxTbRightTrefoilFront]
  · rw [orientedRulingPolyCoeff_def, hrul]
    simp [rulingEulerDiff_def, frontRightCuspCount_def, frontRightCuspCountList_def,
      maxTbRightTrefoilFront]
  · simp [isMaslovGradedNormalRuling_def, maxTbRightTrefoilFront, runMaslovNormalRuling,
      stepFrontSlice_leftCusp, stepFrontSlice_rightCusp, stepFrontSlice_crossing,
      pairingLeftCusp, pairingRightCusp, stepCrossingPairing, isNormalSwitch_def]

/-- Non-degenerate witness properties of `posStabilizedUnknotFront` and
`negStabilizedUnknotFront`. -/
theorem stabilizedUnknotFront_invariants :
    thurstonBennequinNumber posStabilizedUnknotFront = -2 ∧
      rotationNumber posStabilizedUnknotFront = 1 ∧
      normalRulingCount posStabilizedUnknotFront = 0 ∧
      thurstonBennequinNumber negStabilizedUnknotFront = -2 ∧
      rotationNumber negStabilizedUnknotFront = -1 ∧
      normalRulingCount negStabilizedUnknotFront = 0 := by
  have hp := tb_rot_posStabilize standardUnknotFront 1 0 standardUnknotFront_sliceAt_one_pos
  have hn := tb_rot_negStabilize standardUnknotFront 1 0 standardUnknotFront_sliceAt_one_pos
  have hu := standardUnknotFront_invariants
  exact ⟨by rw [posStabilizedUnknotFront, hp.1, hu.1]; norm_num,
    by rw [posStabilizedUnknotFront, hp.2, hu.2.1]; norm_num,
    normalRulingCount_posStabilize standardUnknotFront 1 0 standardUnknotFront_sliceAt_one_pos,
    by rw [negStabilizedUnknotFront, hn.1, hu.1]; norm_num,
    by rw [negStabilizedUnknotFront, hn.2, hu.2.1]; norm_num,
    normalRulingCount_negStabilize standardUnknotFront 1 0 standardUnknotFront_sliceAt_one_pos⟩

end KnotTheory.LegendrianHyperbolicRandom
