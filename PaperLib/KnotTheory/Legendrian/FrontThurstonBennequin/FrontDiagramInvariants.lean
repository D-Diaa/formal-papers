/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Count

/-!
# Legendrian Front Diagrams, Reidemeister Moves, and Classical Invariants

This module develops the combinatorial foundation of oriented Legendrian front diagrams in
$(\mathbb{R}^3, \xi_{\mathrm{std}})$ under standard Lean axioms, including:

* Front strand orientations (`FrontStrandDir`), front events (`FrontEvent`), slice transitions
  (`stepFrontSlice`, `runFrontEvents`), and well-formed diagrams (`LegendrianFrontDiagram`).
* Classical Legendrian invariants (`frontWrithe`, `thurstonBennequinNumber`, `rotationNumber`)
  and the Kauffman front upper bound `thurstonBennequinNumber_le_crossing_sub_rightCusp`.
* Legendrian Reidemeister moves (`LegendrianReidemeisterMove` for LR1, LR2, LR3), front isotopy
  (`LegendrianFrontIsotopic`), invariance of `(tb, rot)` (`tb_rot_legendrianReidemeister_inv`,
  `tb_rot_legendrianFrontIsotopic_inv`), and positive/negative cusp stabilizations
  (`posStabilize`, `negStabilize`, `tb_rot_posStabilize`, `tb_rot_negStabilize`).
-/

public section

namespace KnotTheory.LegendrianHyperbolicRandom

/-! ### Section 1: Front Strands, Events, and Classical Invariants -/

/-- Horizontal orientation of a strand in a Legendrian front projection in $(\mathbb{R}^3, \xi)$. -/
inductive FrontStrandDir : Type
  | right
  | left
  deriving DecidableEq, Repr, BEq

/-- Reversing the orientation of a front strand. -/
@[expose] def FrontStrandDir.flip : FrontStrandDir → FrontStrandDir
  | .right => .left | .left => .right

@[simp] theorem FrontStrandDir.flip_right : FrontStrandDir.flip .right = .left := rfl

@[simp] theorem FrontStrandDir.flip_left : FrontStrandDir.flip .left = .right := rfl

@[simp] theorem FrontStrandDir.flip_flip (d : FrontStrandDir) : d.flip.flip = d := by
  cases d <;> rfl

/-- Elementary singular events of an oriented Legendrian front diagram scanned left-to-right. -/
inductive FrontEvent : Type
  | leftCusp (pos : ℕ) (upward : Bool)
  | rightCusp (pos : ℕ) (upward : Bool)
  | crossing (pos : ℕ)
  deriving DecidableEq, Repr, BEq

/-- The two adjacent strand orientations inserted at a left cusp. -/
@[expose] def frontLeftPair (upward : Bool) : List FrontStrandDir :=
  if upward then [.left, .right] else [.right, .left]

theorem frontLeftPair_def (u : Bool) :
    frontLeftPair u = if u then [.left, .right] else [.right, .left] := rfl

@[simp] theorem frontLeftPair_true : frontLeftPair true = [.left, .right] := rfl

@[simp] theorem frontLeftPair_false : frontLeftPair false = [.right, .left] := rfl

/-- The two adjacent strand orientations removed at a right cusp. -/
@[expose] def frontRightPair (upward : Bool) : List FrontStrandDir :=
  if upward then [.right, .left] else [.left, .right]

theorem frontRightPair_def (u : Bool) :
    frontRightPair u = if u then [.right, .left] else [.left, .right] := rfl

@[simp] theorem frontRightPair_true : frontRightPair true = [.right, .left] := rfl

@[simp] theorem frontRightPair_false : frontRightPair false = [.left, .right] := rfl

@[simp] theorem frontLeftPair_length (u : Bool) : (frontLeftPair u).length = 2 := by cases u <;> rfl

@[simp] theorem frontRightPair_length (u : Bool) : (frontRightPair u).length = 2 := by
  cases u <;> rfl

/-- Crossing sign of two adjacent strands in a Legendrian front: `+1` iff same orientation. -/
@[expose] def frontCrossingSign (a b : FrontStrandDir) : ℤ := if a = b then 1 else -1

theorem frontCrossingSign_def (a b : FrontStrandDir) :
    frontCrossingSign a b = if a = b then 1 else -1 := rfl

@[simp] theorem frontCrossingSign_self (a : FrontStrandDir) : frontCrossingSign a a = 1 := by
  cases a <;> rfl

@[simp] theorem frontCrossingSign_right_left : frontCrossingSign .right .left = -1 := rfl

@[simp] theorem frontCrossingSign_left_right : frontCrossingSign .left .right = -1 := rfl

theorem frontCrossingSign_flip (a : FrontStrandDir) : frontCrossingSign a a.flip = -1 := by
  cases a <;> rfl

/-- Update a vertical strand slice across a single front event, returning `none` if invalid. -/
@[expose] def stepFrontSlice (s : List FrontStrandDir) : FrontEvent → Option (List FrontStrandDir)
  | .leftCusp pos upward =>
      if pos ≤ s.length then some (s.take pos ++ frontLeftPair upward ++ s.drop pos) else none
  | .rightCusp pos upward =>
      match s[pos]?, s[pos + 1]? with
      | some a, some b =>
          if [a, b] = frontRightPair upward then some (s.take pos ++ s.drop (pos + 2)) else none
      | _, _ => none
  | .crossing pos =>
      match s[pos]?, s[pos + 1]? with
      | some a, some b => some (s.take pos ++ [b, a] ++ s.drop (pos + 2))
      | _, _ => none

theorem stepFrontSlice_leftCusp (s : List FrontStrandDir) (pos : ℕ) (upward : Bool) :
    stepFrontSlice s (.leftCusp pos upward) =
      if pos ≤ s.length then some (s.take pos ++ frontLeftPair upward ++ s.drop pos) else none :=
  rfl

theorem stepFrontSlice_rightCusp (s : List FrontStrandDir) (pos : ℕ) (upward : Bool) :
    stepFrontSlice s (.rightCusp pos upward) =
      match s[pos]?, s[pos + 1]? with
      | some a, some b =>
          if [a, b] = frontRightPair upward then some (s.take pos ++ s.drop (pos + 2)) else none
      | _, _ => none := rfl

theorem stepFrontSlice_crossing (s : List FrontStrandDir) (pos : ℕ) :
    stepFrontSlice s (.crossing pos) =
      match s[pos]?, s[pos + 1]? with
      | some a, some b => some (s.take pos ++ [b, a] ++ s.drop (pos + 2))
      | _, _ => none := rfl

/-- Execute a list of front events on a starting vertical strand slice. -/
@[expose] def runFrontEvents (s : List FrontStrandDir) :
    List FrontEvent → Option (List FrontStrandDir)
  | [] => some s
  | e :: es => match stepFrontSlice s e with | some s' => runFrontEvents s' es | none => none

@[simp] theorem runFrontEvents_nil (s : List FrontStrandDir) : runFrontEvents s [] = some s := by
  simp [runFrontEvents]

theorem runFrontEvents_cons (s : List FrontStrandDir) (e : FrontEvent) (es : List FrontEvent) :
    runFrontEvents s (e :: es) = (stepFrontSlice s e).bind (fun s' => runFrontEvents s' es) := by
  simp only [runFrontEvents]; cases stepFrontSlice s e <;> rfl

theorem runFrontEvents_append (s : List FrontStrandDir) (es₁ es₂ : List FrontEvent) :
    runFrontEvents s (es₁ ++ es₂) =
      (runFrontEvents s es₁).bind (fun s' => runFrontEvents s' es₂) := by
  induction es₁ generalizing s with
  | nil => simp [runFrontEvents]
  | cons e es ih =>
      simp only [List.cons_append, runFrontEvents_cons]
      cases h : stepFrontSlice s e with | none => rfl | some s' => exact ih s'

theorem runFrontEvents_append_some {s s₁ s₂ : List FrontStrandDir} {es₁ es₂ : List FrontEvent}
    (h₁ : runFrontEvents s es₁ = some s₁) (h₂ : runFrontEvents s₁ es₂ = some s₂) :
    runFrontEvents s (es₁ ++ es₂) = some s₂ := by rw [runFrontEvents_append, h₁]; exact h₂

/-- A valid oriented Legendrian front diagram in $(\mathbb{R}^3, \xi_{\mathrm{std}})$. -/
@[ext]
structure LegendrianFrontDiagram : Type where
  /-- Left-to-right sequence of cusps and crossings. -/
  events : List FrontEvent
  /-- The strand slice starts empty and ends empty after all events. -/
  valid : runFrontEvents [] events = some []
  deriving DecidableEq

/-- The vertical strand slice after executing the first `k` events of a front diagram. -/
def LegendrianFrontDiagram.sliceAt (D : LegendrianFrontDiagram) (k : ℕ) : List FrontStrandDir :=
  (runFrontEvents [] (D.events.take k)).getD []

theorem LegendrianFrontDiagram.sliceAt_def (D : LegendrianFrontDiagram) (k : ℕ) :
    D.sliceAt k = (runFrontEvents [] (D.events.take k)).getD [] := by
  simp only [LegendrianFrontDiagram.sliceAt]

theorem runFrontEvents_prefix_isSome {s s' : List FrontStrandDir}
    {es₁ es₂ : List FrontEvent} (h : runFrontEvents s (es₁ ++ es₂) = some s') :
    ∃ s₁, runFrontEvents s es₁ = some s₁ ∧ runFrontEvents s₁ es₂ = some s' := by
  rw [runFrontEvents_append] at h
  cases h₁ : runFrontEvents s es₁ with
  | none => rw [h₁, Option.bind_none] at h; cases h
  | some s₁ => rw [h₁, Option.bind_some] at h; exact ⟨s₁, rfl, h⟩

theorem LegendrianFrontDiagram.runFrontEvents_take (D : LegendrianFrontDiagram) (k : ℕ) :
    runFrontEvents [] (D.events.take k) = some (D.sliceAt k) := by
  have hvalid := D.valid; rw [← List.take_append_drop k D.events] at hvalid
  rcases runFrontEvents_prefix_isSome hvalid with ⟨s₁, h₁, _⟩
  simp [LegendrianFrontDiagram.sliceAt, h₁]

/-- Auxiliary writhe accumulator starting from a given strand slice. -/
@[expose] def frontWritheAux : List FrontStrandDir → List FrontEvent → ℤ
  | _, [] => 0
  | s, e :: es =>
      let w := match e with
        | .crossing pos =>
            match s[pos]?, s[pos + 1]? with | some a, some b => frontCrossingSign a b | _, _ => 0
        | _ => 0
      match stepFrontSlice s e with | some s' => w + frontWritheAux s' es | none => 0

@[simp] theorem frontWritheAux_nil (s : List FrontStrandDir) : frontWritheAux s [] = 0 := rfl

theorem frontWritheAux_cons (s : List FrontStrandDir) (e : FrontEvent) (es : List FrontEvent) :
    frontWritheAux s (e :: es) = (let w := match e with
      | .crossing p =>
          match s[p]?, s[p + 1]? with | some a, some b => frontCrossingSign a b | _, _ => 0
      | _ => 0
      match stepFrontSlice s e with | some s' => w + frontWritheAux s' es | none => 0) := rfl

@[simp] theorem frontWritheAux_cons_leftCusp (s : List FrontStrandDir) (p : ℕ) (u : Bool)
    (es : List FrontEvent) :
    frontWritheAux s (.leftCusp p u :: es) =
      match stepFrontSlice s (.leftCusp p u) with
      | some s' => frontWritheAux s' es | none => 0 := by
  cases h : stepFrontSlice s (.leftCusp p u) <;> simp [frontWritheAux, h]

@[simp] theorem frontWritheAux_cons_rightCusp (s : List FrontStrandDir) (p : ℕ) (u : Bool)
    (es : List FrontEvent) :
    frontWritheAux s (.rightCusp p u :: es) =
      match stepFrontSlice s (.rightCusp p u) with
      | some s' => frontWritheAux s' es | none => 0 := by
  cases h : stepFrontSlice s (.rightCusp p u) <;> simp [frontWritheAux, h]

@[simp] theorem frontWritheAux_cons_crossing (s : List FrontStrandDir) (p : ℕ)
    (es : List FrontEvent) :
    frontWritheAux s (.crossing p :: es) = match stepFrontSlice s (.crossing p) with
      | some s' => (match s[p]?, s[p + 1]? with
          | some a, some b => frontCrossingSign a b | _, _ => 0) + frontWritheAux s' es
      | none => 0 := rfl

theorem frontWritheAux_append {s s₁ : List FrontStrandDir} {es₁ es₂ : List FrontEvent}
    (h : runFrontEvents s es₁ = some s₁) :
    frontWritheAux s (es₁ ++ es₂) = frontWritheAux s es₁ + frontWritheAux s₁ es₂ := by
  induction es₁ generalizing s with
  | nil => simp only [runFrontEvents_nil, Option.some.injEq] at h; subst h; simp [frontWritheAux]
  | cons e es ih =>
      rw [runFrontEvents_cons] at h
      cases hs : stepFrontSlice s e with
      | none => simp [hs] at h
      | some s' =>
          simp only [hs, Option.bind_some] at h
          simp only [List.cons_append, frontWritheAux, hs, ih h]; omega

/-- Writhe of an oriented Legendrian front diagram. -/
@[expose] def frontWrithe (D : LegendrianFrontDiagram) : ℤ := frontWritheAux [] D.events

/-- Number of left cusps in a front event list. -/
@[expose] def frontLeftCuspCountList (es : List FrontEvent) : ℕ :=
  es.countP fun | .leftCusp _ _ => true | _ => false

/-- Number of right cusps in a front event list. -/
@[expose] def frontRightCuspCountList (es : List FrontEvent) : ℕ :=
  es.countP fun | .rightCusp _ _ => true | _ => false

/-- Number of upward cusps in a front event list. -/
@[expose] def frontUpCuspCountList (es : List FrontEvent) : ℕ :=
  es.countP fun | .leftCusp _ true | .rightCusp _ true => true | _ => false

/-- Number of downward cusps in a front event list. -/
@[expose] def frontDownCuspCountList (es : List FrontEvent) : ℕ :=
  es.countP fun | .leftCusp _ false | .rightCusp _ false => true | _ => false

/-- Number of crossings in a front event list. -/
@[expose] def frontCrossingCountList (es : List FrontEvent) : ℕ :=
  es.countP fun | .crossing _ => true | _ => false

theorem frontLeftCuspCountList_def (es : List FrontEvent) :
    frontLeftCuspCountList es = es.countP fun | .leftCusp _ _ => true | _ => false := rfl

@[simp] theorem frontLeftCuspCountList_nil : frontLeftCuspCountList [] = 0 := rfl

@[simp] theorem frontLeftCuspCountList_cons (e : FrontEvent) (es : List FrontEvent) :
    frontLeftCuspCountList (e :: es) =
      frontLeftCuspCountList es + match e with | .leftCusp _ _ => 1 | _ => 0 := by
  cases e <;> simp [frontLeftCuspCountList]

@[simp] theorem frontLeftCuspCountList_append (a b : List FrontEvent) :
    frontLeftCuspCountList (a ++ b) = frontLeftCuspCountList a + frontLeftCuspCountList b := by
  simp [frontLeftCuspCountList, List.countP_append]

theorem frontRightCuspCountList_def (es : List FrontEvent) :
    frontRightCuspCountList es = es.countP fun | .rightCusp _ _ => true | _ => false := rfl

@[simp] theorem frontRightCuspCountList_nil : frontRightCuspCountList [] = 0 := rfl

@[simp] theorem frontRightCuspCountList_cons (e : FrontEvent) (es : List FrontEvent) :
    frontRightCuspCountList (e :: es) =
      frontRightCuspCountList es + match e with | .rightCusp _ _ => 1 | _ => 0 := by
  cases e <;> simp [frontRightCuspCountList]

@[simp] theorem frontRightCuspCountList_append (a b : List FrontEvent) :
    frontRightCuspCountList (a ++ b) = frontRightCuspCountList a + frontRightCuspCountList b := by
  simp [frontRightCuspCountList, List.countP_append]

theorem frontUpCuspCountList_def (es : List FrontEvent) :
    frontUpCuspCountList es =
      es.countP fun | .leftCusp _ true | .rightCusp _ true => true | _ => false := rfl

@[simp] theorem frontUpCuspCountList_nil : frontUpCuspCountList [] = 0 := rfl

@[simp] theorem frontUpCuspCountList_cons_leftCusp (p : ℕ) (u : Bool) (es : List FrontEvent) :
    frontUpCuspCountList (.leftCusp p u :: es) = frontUpCuspCountList es + if u then 1 else 0 := by
  cases u <;> simp [frontUpCuspCountList]

@[simp] theorem frontUpCuspCountList_cons_rightCusp (p : ℕ) (u : Bool) (es : List FrontEvent) :
    frontUpCuspCountList (.rightCusp p u :: es) =
      frontUpCuspCountList es + if u then 1 else 0 := by
  cases u <;> simp [frontUpCuspCountList]

@[simp] theorem frontUpCuspCountList_cons_crossing (p : ℕ) (es : List FrontEvent) :
    frontUpCuspCountList (.crossing p :: es) = frontUpCuspCountList es := by
  simp [frontUpCuspCountList]

theorem frontUpCuspCountList_cons (e : FrontEvent) (es : List FrontEvent) :
    frontUpCuspCountList (e :: es) = frontUpCuspCountList es +
      match e with | .leftCusp _ true | .rightCusp _ true => 1 | _ => 0 := by
  cases e with | leftCusp _ u | rightCusp _ u => cases u <;> simp | crossing _ => simp

@[simp] theorem frontUpCuspCountList_append (a b : List FrontEvent) :
    frontUpCuspCountList (a ++ b) = frontUpCuspCountList a + frontUpCuspCountList b := by
  simp [frontUpCuspCountList, List.countP_append]

theorem frontDownCuspCountList_def (es : List FrontEvent) :
    frontDownCuspCountList es =
      es.countP fun | .leftCusp _ false | .rightCusp _ false => true | _ => false := rfl

@[simp] theorem frontDownCuspCountList_nil : frontDownCuspCountList [] = 0 := rfl

@[simp] theorem frontDownCuspCountList_cons_leftCusp (p : ℕ) (u : Bool) (es : List FrontEvent) :
    frontDownCuspCountList (.leftCusp p u :: es) =
      frontDownCuspCountList es + if u then 0 else 1 := by
  cases u <;> simp [frontDownCuspCountList]

@[simp] theorem frontDownCuspCountList_cons_rightCusp (p : ℕ) (u : Bool) (es : List FrontEvent) :
    frontDownCuspCountList (.rightCusp p u :: es) =
      frontDownCuspCountList es + if u then 0 else 1 := by
  cases u <;> simp [frontDownCuspCountList]

@[simp] theorem frontDownCuspCountList_cons_crossing (p : ℕ) (es : List FrontEvent) :
    frontDownCuspCountList (.crossing p :: es) = frontDownCuspCountList es := by
  simp [frontDownCuspCountList]

theorem frontDownCuspCountList_cons (e : FrontEvent) (es : List FrontEvent) :
    frontDownCuspCountList (e :: es) = frontDownCuspCountList es +
      match e with | .leftCusp _ false | .rightCusp _ false => 1 | _ => 0 := by
  cases e with | leftCusp _ u | rightCusp _ u => cases u <;> simp | crossing _ => simp

@[simp] theorem frontDownCuspCountList_append (a b : List FrontEvent) :
    frontDownCuspCountList (a ++ b) = frontDownCuspCountList a + frontDownCuspCountList b := by
  simp [frontDownCuspCountList, List.countP_append]

theorem frontCrossingCountList_def (es : List FrontEvent) :
    frontCrossingCountList es = es.countP fun | .crossing _ => true | _ => false := rfl

@[simp] theorem frontCrossingCountList_nil : frontCrossingCountList [] = 0 := rfl

@[simp] theorem frontCrossingCountList_cons_leftCusp (p : ℕ) (u : Bool) (es : List FrontEvent) :
    frontCrossingCountList (.leftCusp p u :: es) = frontCrossingCountList es := by
  simp [frontCrossingCountList]

@[simp] theorem frontCrossingCountList_cons_rightCusp (p : ℕ) (u : Bool) (es : List FrontEvent) :
    frontCrossingCountList (.rightCusp p u :: es) = frontCrossingCountList es := by
  simp [frontCrossingCountList]

@[simp] theorem frontCrossingCountList_cons_crossing (p : ℕ) (es : List FrontEvent) :
    frontCrossingCountList (.crossing p :: es) = frontCrossingCountList es + 1 := by
  simp [frontCrossingCountList]

theorem frontCrossingCountList_cons (e : FrontEvent) (es : List FrontEvent) :
    frontCrossingCountList (e :: es) =
      frontCrossingCountList es + match e with | .crossing _ => 1 | _ => 0 := by
  cases e <;> simp

@[simp] theorem frontCrossingCountList_append (a b : List FrontEvent) :
    frontCrossingCountList (a ++ b) = frontCrossingCountList a + frontCrossingCountList b := by
  simp [frontCrossingCountList, List.countP_append]

/-- Number of left cusps of a front diagram. -/
@[expose] def frontLeftCuspCount (D : LegendrianFrontDiagram) : ℕ :=
  frontLeftCuspCountList D.events

/-- Number of right cusps of a front diagram. -/
@[expose] def frontRightCuspCount (D : LegendrianFrontDiagram) : ℕ :=
  frontRightCuspCountList D.events

/-- Total number of cusps (left plus right) of a front diagram. -/
@[expose] def frontCuspCount (D : LegendrianFrontDiagram) : ℕ :=
  frontLeftCuspCount D + frontRightCuspCount D

/-- Number of upward cusps of a front diagram. -/
@[expose] def frontUpCuspCount (D : LegendrianFrontDiagram) : ℕ :=
  frontUpCuspCountList D.events

/-- Number of downward cusps of a front diagram. -/
@[expose] def frontDownCuspCount (D : LegendrianFrontDiagram) : ℕ :=
  frontDownCuspCountList D.events

/-- Number of crossings of a front diagram. -/
@[expose] def frontCrossingCount (D : LegendrianFrontDiagram) : ℕ :=
  frontCrossingCountList D.events

theorem frontWrithe_def (D : LegendrianFrontDiagram) :
    frontWrithe D = frontWritheAux [] D.events := rfl

theorem frontLeftCuspCount_def (D : LegendrianFrontDiagram) :
    frontLeftCuspCount D = frontLeftCuspCountList D.events := rfl

theorem frontRightCuspCount_def (D : LegendrianFrontDiagram) :
    frontRightCuspCount D = frontRightCuspCountList D.events := rfl

theorem frontCuspCount_def (D : LegendrianFrontDiagram) :
    frontCuspCount D = frontLeftCuspCount D + frontRightCuspCount D := rfl

theorem frontUpCuspCount_def (D : LegendrianFrontDiagram) :
    frontUpCuspCount D = frontUpCuspCountList D.events := rfl

theorem frontDownCuspCount_def (D : LegendrianFrontDiagram) :
    frontDownCuspCount D = frontDownCuspCountList D.events := rfl

theorem frontCrossingCount_def (D : LegendrianFrontDiagram) :
    frontCrossingCount D = frontCrossingCountList D.events := rfl

/-- The Thurston–Bennequin number `tb(D) = w(D) - #rightCusps(D)` of a front diagram. -/
@[expose] def thurstonBennequinNumber (D : LegendrianFrontDiagram) : ℤ :=
  frontWrithe D - (frontRightCuspCount D : ℤ)

/-- The rotation number `rot(D) = (#downCusps(D) - #upCusps(D)) / 2` of a front diagram. -/
@[expose] def rotationNumber (D : LegendrianFrontDiagram) : ℤ :=
  ((frontDownCuspCount D : ℤ) - (frontUpCuspCount D : ℤ)) / 2

theorem thurstonBennequinNumber_def (D : LegendrianFrontDiagram) :
    thurstonBennequinNumber D = frontWrithe D - (frontRightCuspCount D : ℤ) := by
  simp only [thurstonBennequinNumber]

theorem rotationNumber_def (D : LegendrianFrontDiagram) :
    rotationNumber D = ((frontDownCuspCount D : ℤ) - (frontUpCuspCount D : ℤ)) / 2 := by
  simp only [rotationNumber]

theorem stepFrontSlice_length {s s' : List FrontStrandDir} {e : FrontEvent}
    (h : stepFrontSlice s e = some s') :
    (s'.length : ℤ) = (s.length : ℤ) +
      match e with | .leftCusp _ _ => 2 | .rightCusp _ _ => -2 | .crossing _ => 0 := by
  cases e with
  | leftCusp pos u =>
      simp only [stepFrontSlice] at h; split_ifs at h with hle
      · cases h; simp [frontLeftPair_length]; omega
  | rightCusp pos u =>
      simp only [stepFrontSlice] at h
      cases h1 : s[pos]? <;> cases h2 : s[pos + 1]? <;> simp only [h1, h2] at h
      · simp at h
      · simp at h
      · simp at h
      · split_ifs at h; cases h; have := (List.getElem?_eq_some_iff.mp h2).1; simp; omega
  | crossing pos =>
      simp only [stepFrontSlice] at h
      cases h1 : s[pos]? <;> cases h2 : s[pos + 1]? <;> simp only [h1, h2, Option.some.injEq] at h
      · cases h
      · cases h
      · cases h
      · subst h; have := (List.getElem?_eq_some_iff.mp h2).1; simp; omega

private theorem runFrontEvents_length {s s' : List FrontStrandDir} {es : List FrontEvent}
    (h : runFrontEvents s es = some s') :
    (s'.length : ℤ) = (s.length : ℤ) +
      2 * (frontLeftCuspCountList es : ℤ) - 2 * (frontRightCuspCountList es : ℤ) := by
  induction es generalizing s with
  | nil =>
      simp only [runFrontEvents_nil, Option.some.injEq] at h; subst h; simp
  | cons e es ih =>
      rw [runFrontEvents_cons] at h
      cases hs : stepFrontSlice s e with
      | none => simp [hs] at h
      | some s₁ =>
          simp only [hs, Option.bind_some] at h
          have hstep := stepFrontSlice_length hs; have htail := ih h
          cases e <;> simp at hstep htail ⊢ <;> omega

/-- Every valid Legendrian front diagram has equal numbers of left and right cusps. -/
theorem frontLeftCuspCount_eq_rightCuspCount (D : LegendrianFrontDiagram) :
    frontLeftCuspCount D = frontRightCuspCount D := by
  have h := runFrontEvents_length D.valid
  simp only [List.length_nil, Nat.cast_zero] at h
  change (0 : ℤ) = 0 + 2 * (frontLeftCuspCount D : ℤ) - 2 * (frontRightCuspCount D : ℤ) at h
  omega

theorem frontUpCuspCount_add_downCuspCount (D : LegendrianFrontDiagram) :
    frontUpCuspCount D + frontDownCuspCount D = frontCuspCount D := by
  change frontUpCuspCountList D.events + frontDownCuspCountList D.events =
    frontLeftCuspCountList D.events + frontRightCuspCountList D.events
  induction D.events with
  | nil => rfl
  | cons e es ih =>
      cases e with
      | leftCusp _ u | rightCusp _ u => cases u <;> simp at ih ⊢ <;> omega
      | crossing _ => simpa using ih

/-- `2 * tb(D) = 2 * writhe(D) - #cusps(D)`. -/
theorem two_mul_thurstonBennequinNumber (D : LegendrianFrontDiagram) :
    2 * thurstonBennequinNumber D = 2 * frontWrithe D - (frontCuspCount D : ℤ) := by
  have hlr := frontLeftCuspCount_eq_rightCuspCount D
  simp only [thurstonBennequinNumber, frontCuspCount]; omega

/-- `2 * rot(D) = #downCusps(D) - #upCusps(D)`. -/
theorem two_mul_rotationNumber (D : LegendrianFrontDiagram) :
    2 * rotationNumber D = (frontDownCuspCount D : ℤ) - (frontUpCuspCount D : ℤ) := by
  have hlr := frontLeftCuspCount_eq_rightCuspCount D
  have hud := frontUpCuspCount_add_downCuspCount D
  simp only [frontCuspCount] at hud; simp only [rotationNumber]; omega

/-- Equivalent formula `rot(D) = #downCusps(D) - #rightCusps(D)`. -/
theorem rotationNumber_eq_down_sub_right (D : LegendrianFrontDiagram) :
    rotationNumber D = (frontDownCuspCount D : ℤ) - (frontRightCuspCount D : ℤ) := by
  have h2 := two_mul_rotationNumber D; have hlr := frontLeftCuspCount_eq_rightCuspCount D
  have hud := frontUpCuspCount_add_downCuspCount D; simp only [frontCuspCount] at hud; omega

private theorem frontWritheAux_le_crossingCount (s : List FrontStrandDir) (es : List FrontEvent) :
    frontWritheAux s es ≤ (frontCrossingCountList es : ℤ) := by
  induction es generalizing s with
  | nil => simp
  | cons e es ih =>
      simp only [frontWritheAux, frontCrossingCountList, List.countP_cons] at ih ⊢
      cases e with
      | leftCusp pos u | rightCusp pos u =>
          cases h : stepFrontSlice s _ with
          | none => simp
          | some s' =>
              have := ih s'; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
      | crossing pos =>
          cases h : stepFrontSlice s (.crossing pos) with
          | none => simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]; omega
          | some s' =>
              have htail := ih s'
              cases h1 : s[pos]? <;> cases h2 : s[pos + 1]? <;> simp [stepFrontSlice, h1, h2] at h
              rename_i a b
              have hw : frontCrossingSign a b ≤ 1 := by cases a <;> cases b <;> decide
              simp only [↓reduceIte, Nat.cast_add, Nat.cast_one, h1, h2]; omega

/-- Front-crossing Kauffman upper bound: `tb(D) ≤ #crossings(D) - #rightCusps(D)`. -/
theorem thurstonBennequinNumber_le_crossing_sub_rightCusp (D : LegendrianFrontDiagram) :
    thurstonBennequinNumber D ≤ (frontCrossingCount D : ℤ) - (frontRightCuspCount D : ℤ) := by
  have hw := frontWritheAux_le_crossingCount [] D.events
  simp only [thurstonBennequinNumber, frontWrithe, frontCrossingCount]; omega

/-! ### Section 2: Legendrian Reidemeister Moves (LR1, LR2, LR3) and Stabilizations -/

/-- Local event block for LR1 (kink above/below strand `i`). -/
@[expose] def lr1Block (above : Bool) (i : ℕ) (u : Bool) : List FrontEvent :=
  if above then [.leftCusp (i + 1) u, .crossing i, .rightCusp (i + 1) (!u)]
  else [.leftCusp i u, .crossing (i + 1), .rightCusp i (!u)]

/-- Local event pair `(mid₁, mid₂)` for LR2 (left/right cusp passing strand above/below). -/
@[expose] def lr2Blocks (isLeft above : Bool) (i : ℕ) (u : Bool) :
    List FrontEvent × List FrontEvent :=
  match isLeft, above with
  | true, false => ([.leftCusp (i + 1) u], [.leftCusp i u, .crossing (i + 1), .crossing i])
  | true, true => ([.leftCusp i u], [.leftCusp (i + 1) u, .crossing i, .crossing (i + 1)])
  | false, false => ([.rightCusp (i + 1) u], [.crossing i, .crossing (i + 1), .rightCusp i u])
  | false, true => ([.rightCusp i u], [.crossing (i + 1), .crossing i, .rightCusp (i + 1) u])

theorem lr1Block_def (above : Bool) (i : ℕ) (u : Bool) :
    lr1Block above i u = if above then [.leftCusp (i + 1) u, .crossing i, .rightCusp (i + 1) (!u)]
      else [.leftCusp i u, .crossing (i + 1), .rightCusp i (!u)] := rfl

theorem lr2Blocks_def (isLeft above : Bool) (i : ℕ) (u : Bool) :
    lr2Blocks isLeft above i u = match isLeft, above with
      | true, false => ([.leftCusp (i + 1) u], [.leftCusp i u, .crossing (i + 1), .crossing i])
      | true, true => ([.leftCusp i u], [.leftCusp (i + 1) u, .crossing i, .crossing (i + 1)])
      | false, false => ([.rightCusp (i + 1) u], [.crossing i, .crossing (i + 1), .rightCusp i u])
      | false, true =>
          ([.rightCusp i u], [.crossing (i + 1), .crossing i, .rightCusp (i + 1) u]) := rfl

/-- Local Legendrian Reidemeister moves (LR1, LR2, LR3) on oriented front diagrams. -/
inductive LegendrianReidemeisterMove : LegendrianFrontDiagram → LegendrianFrontDiagram → Prop
  | lr1 (D₁ D₂ : LegendrianFrontDiagram) (pre post : List FrontEvent)
      (above : Bool) (i : ℕ) (u : Bool)
      (h₁ : D₁.events = pre ++ post) (h₂ : D₂.events = pre ++ lr1Block above i u ++ post) :
      LegendrianReidemeisterMove D₁ D₂
  | lr2 (D₁ D₂ : LegendrianFrontDiagram) (pre post : List FrontEvent)
      (isLeft above : Bool) (i : ℕ) (u : Bool)
      (h₁ : D₁.events = pre ++ (lr2Blocks isLeft above i u).1 ++ post)
      (h₂ : D₂.events = pre ++ (lr2Blocks isLeft above i u).2 ++ post) :
      LegendrianReidemeisterMove D₁ D₂
  | lr3 (D₁ D₂ : LegendrianFrontDiagram) (pre post : List FrontEvent) (i : ℕ)
      (h₁ : D₁.events = pre ++ [.crossing i, .crossing (i + 1), .crossing i] ++ post)
      (h₂ : D₂.events = pre ++ [.crossing (i + 1), .crossing i, .crossing (i + 1)] ++ post) :
      LegendrianReidemeisterMove D₁ D₂
  | symm {D₁ D₂ : LegendrianFrontDiagram} :
      LegendrianReidemeisterMove D₁ D₂ → LegendrianReidemeisterMove D₂ D₁

/-- Reflexive-symmetric-transitive closure of Legendrian Reidemeister moves. -/
inductive LegendrianFrontIsotopic : LegendrianFrontDiagram → LegendrianFrontDiagram → Prop
  | refl (D : LegendrianFrontDiagram) : LegendrianFrontIsotopic D D
  | step {D₁ D₂ D₃ : LegendrianFrontDiagram} :
      LegendrianReidemeisterMove D₁ D₂ → LegendrianFrontIsotopic D₂ D₃ →
      LegendrianFrontIsotopic D₁ D₃

theorem LegendrianFrontIsotopic.trans {D₁ D₂ D₃ : LegendrianFrontDiagram}
    (h₁ : LegendrianFrontIsotopic D₁ D₂) (h₂ : LegendrianFrontIsotopic D₂ D₃) :
    LegendrianFrontIsotopic D₁ D₃ := by
  induction h₁ with | refl _ => exact h₂ | step hs _ ih => exact .step hs (ih h₂)

theorem LegendrianFrontIsotopic.symm {D₁ D₂ : LegendrianFrontDiagram}
    (h : LegendrianFrontIsotopic D₁ D₂) : LegendrianFrontIsotopic D₂ D₁ := by
  induction h with
  | refl D => exact .refl D
  | step hstep _ ih => exact ih.trans (.step (.symm hstep) (.refl _))

private def shiftEvent (k : ℕ) : FrontEvent → FrontEvent
  | .leftCusp pos u => .leftCusp (k + pos) u
  | .rightCusp pos u => .rightCusp (k + pos) u
  | .crossing pos => .crossing (k + pos)

private def eventsFitB : ℕ → List FrontEvent → Bool
  | _, [] => true
  | n, .leftCusp pos _ :: es => decide (pos ≤ n) && eventsFitB (n + 2) es
  | n, .rightCusp pos _ :: es => decide (pos + 1 < n) && eventsFitB (n - 2) es
  | n, .crossing pos :: es => decide (pos + 1 < n) && eventsFitB n es

private def eventFits (n : ℕ) : FrontEvent → Prop
  | .leftCusp pos _ => pos ≤ n | .rightCusp pos _ => pos + 1 < n | .crossing pos => pos + 1 < n

private theorem list_take_frame {α : Type*} (A M B : List α) {p : ℕ} (hp : p ≤ M.length) :
    (A ++ M ++ B).take (A.length + p) = A ++ M.take p := by
  rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega)]
  simp [List.take_append, hp]

private theorem list_drop_frame {α : Type*} (A M B : List α) {p : ℕ} (hp : p ≤ M.length) :
    (A ++ M ++ B).drop (A.length + p) = M.drop p ++ B := by
  rw [List.append_assoc, List.drop_append, List.drop_of_length_le (by omega), List.nil_append]
  simp [List.drop_append, hp]

private theorem list_getElem?_frame {α : Type*} (A M B : List α) {p : ℕ} (hp : p < M.length) :
    (A ++ M ++ B)[A.length + p]? = M[p]? := by
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hp]

private theorem stepFrontSlice_frame (A M B : List FrontStrandDir) (e : FrontEvent)
    (hfit : eventFits M.length e) :
    stepFrontSlice (A ++ M ++ B) (shiftEvent A.length e) =
      (stepFrontSlice M e).map (fun M' => A ++ M' ++ B) := by
  cases e with
  | leftCusp pos u =>
      have hp : pos ≤ M.length := hfit
      have hlen : A.length + pos ≤ (A ++ M ++ B).length := by simp; omega
      simp only [shiftEvent, stepFrontSlice, hp, hlen, ↓reduceIte, Option.map_some]
      rw [list_take_frame A M B hp, list_drop_frame A M B hp]; simp [List.append_assoc]
  | rightCusp pos u =>
      have hp : pos + 1 < M.length := hfit
      simp only [shiftEvent, stepFrontSlice, Nat.add_assoc,
        list_getElem?_frame A M B (p := pos) (by omega), list_getElem?_frame A M B hp,
        list_take_frame A M B (p := pos) (by omega),
        list_drop_frame A M B (p := pos + 2) (by omega)]
      cases M[pos]? <;> cases M[pos + 1]? <;> simp [List.append_assoc]
  | crossing pos =>
      have hp : pos + 1 < M.length := hfit
      simp only [shiftEvent, stepFrontSlice, Nat.add_assoc,
        list_getElem?_frame A M B (p := pos) (by omega), list_getElem?_frame A M B hp,
        list_take_frame A M B (p := pos) (by omega),
        list_drop_frame A M B (p := pos + 2) (by omega)]
      cases M[pos]? <;> cases M[pos + 1]? <;> simp [List.append_assoc]

private theorem run_and_writhe_frame (A M B : List FrontStrandDir) (es : List FrontEvent)
    (hfit : eventsFitB M.length es = true) :
    runFrontEvents (A ++ M ++ B) (es.map (shiftEvent A.length)) =
      (runFrontEvents M es).map (fun M'' => A ++ M'' ++ B) ∧
    (∀ M', runFrontEvents M es = some M' →
      frontWritheAux (A ++ M ++ B) (es.map (shiftEvent A.length)) = frontWritheAux M es) := by
  induction es generalizing M with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons e es ih =>
      have hstep_fit : eventFits M.length e := by
        cases e <;>
          simp only [eventsFitB, eventFits, Bool.and_eq_true, decide_eq_true_eq] at hfit ⊢ <;>
          exact hfit.1
      have hstep := stepFrontSlice_frame A M B e hstep_fit
      have hnext_fit : ∀ M₁, stepFrontSlice M e = some M₁ → eventsFitB M₁.length es = true := by
        intro M₁ hM₁; have hlen := stepFrontSlice_length hM₁
        cases e <;> simp only [eventsFitB, Bool.and_eq_true, decide_eq_true_eq] at hfit <;>
          dsimp only at hlen
        · rw [show M₁.length = M.length + 2 by omega]; exact hfit.2
        · rw [show M₁.length = M.length - 2 by omega]; exact hfit.2
        · rw [show M₁.length = M.length by omega]; exact hfit.2
      constructor
      · simp only [List.map_cons, runFrontEvents_cons, hstep]
        cases hM₁ : stepFrontSlice M e with
        | none => rfl
        | some M₁ =>
            simp only [Option.map_some, Option.bind_some]
            exact (ih M₁ (hnext_fit M₁ hM₁)).1
      · intro M' hrun; rw [runFrontEvents_cons] at hrun
        cases hM₁ : stepFrontSlice M e with
        | none => simp [hM₁] at hrun
        | some M₁ =>
            simp only [hM₁, Option.bind_some] at hrun
            have htail := (ih M₁ (hnext_fit M₁ hM₁)).2 M' hrun
            simp only [List.map_cons, frontWritheAux, hstep, hM₁, Option.map_some, htail]
            cases e with
            | leftCusp _ _ | rightCusp _ _ => rfl
            | crossing pos =>
                have hp : pos + 1 < M.length := hstep_fit
                simp only [shiftEvent, Nat.add_assoc,
                  list_getElem?_frame A M B (p := pos) (by omega), list_getElem?_frame A M B hp]

private theorem list_split_at_one {α : Type*} (s : List α) {i : ℕ} (hi : i < s.length) :
    s = s.take i ++ [s[i]'hi] ++ s.drop (i + 1) := by
  have h1 := List.take_append_drop i s; rw [List.drop_eq_getElem_cons hi] at h1; simp

private theorem list_split_at_three {α : Type*} (s : List α) {i : ℕ} (hi : i + 2 < s.length) :
    s = s.take i ++ [s[i]'(by omega), s[i + 1]'(by omega), s[i + 2]'hi] ++ s.drop (i + 3) := by
  have h1 := List.take_append_drop i s
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons hi] at h1
  simp [List.append_assoc]

theorem run_split_one_step {s s' : List FrontStrandDir} {e : FrontEvent}
    {es : List FrontEvent} (h : runFrontEvents s (e :: es) = some s') :
    ∃ s₁, stepFrontSlice s e = some s₁ ∧ runFrontEvents s₁ es = some s' := by
  rw [runFrontEvents_cons] at h
  cases hs : stepFrontSlice s e with
  | none => simp [hs] at h | some s₁ => rw [hs] at h; exact ⟨s₁, rfl, h⟩

theorem step_leftCusp_le {s s' : List FrontStrandDir} {pos : ℕ} {u : Bool}
    (h : stepFrontSlice s (.leftCusp pos u) = some s') : pos ≤ s.length := by
  simp only [stepFrontSlice] at h; split_ifs at h with hl; exact hl

theorem step_rightCusp_lt {s s' : List FrontStrandDir} {pos : ℕ} {u : Bool}
    (h : stepFrontSlice s (.rightCusp pos u) = some s') : pos + 1 < s.length := by
  simp only [stepFrontSlice] at h
  cases hg : s[pos + 1]? with
  | none => cases s[pos]? <;> simp [hg] at h | some _ => exact (List.getElem?_eq_some_iff.mp hg).1

theorem step_crossing_lt {s s' : List FrontStrandDir} {pos : ℕ}
    (h : stepFrontSlice s (.crossing pos) = some s') : pos + 1 < s.length := by
  simp only [stepFrontSlice] at h
  cases hg : s[pos + 1]? with
  | none => cases s[pos]? <;> simp [hg] at h | some _ => exact (List.getElem?_eq_some_iff.mp hg).1

private theorem lr23_local_gen {A M B s₁ s₂ : List FrontStrandDir} {k : ℕ}
    {es₁ es₂ : List FrontEvent} (hAlen : A.length = k)
    (hfit1 : eventsFitB M.length es₁ = true) (hfit2 : eventsFitB M.length es₂ = true)
    (hrun : runFrontEvents M es₁ = runFrontEvents M es₂)
    (hw : ∀ M', runFrontEvents M es₁ = some M' → frontWritheAux M es₁ = frontWritheAux M es₂)
    (h₁ : runFrontEvents (A ++ M ++ B) (es₁.map (shiftEvent k)) = some s₁)
    (h₂ : runFrontEvents (A ++ M ++ B) (es₂.map (shiftEvent k)) = some s₂) :
    s₁ = s₂ ∧
      frontWritheAux (A ++ M ++ B) (es₁.map (shiftEvent k)) =
        frontWritheAux (A ++ M ++ B) (es₂.map (shiftEvent k)) := by
  subst hAlen
  have hfr1 := run_and_writhe_frame A M B es₁ hfit1
  have hfr2 := run_and_writhe_frame A M B es₂ hfit2
  rw [hfr1.1] at h₁; rw [hfr2.1] at h₂
  cases hr : runFrontEvents M es₁ with
  | none => simp [hr] at h₁
  | some M' =>
      have hr2 : runFrontEvents M es₂ = some M' := hrun.symm.trans hr
      rw [hr, Option.map_some, Option.some.injEq] at h₁
      rw [hr2, Option.map_some, Option.some.injEq] at h₂
      exact ⟨h₁.symm.trans h₂, (hfr1.2 M' hr).trans ((hw M' hr).trans (hfr2.2 M' hr2).symm)⟩

private theorem lr2_right_aux (above u : Bool) (a b c : FrontStrandDir) :
    (let es₁ := if above then [.rightCusp 0 u] else [.rightCusp 1 u]
     let es₂ := if above then [.crossing 1, .crossing 0, .rightCusp 1 u]
       else [.crossing 0, .crossing 1, .rightCusp 0 u]
     runFrontEvents [a, b, c] es₁ = runFrontEvents [a, b, c] es₂ ∧
     ∀ M', runFrontEvents [a, b, c] es₁ = some M' →
       frontWritheAux [a, b, c] es₁ = frontWritheAux [a, b, c] es₂) := by
  cases above <;> cases u <;> cases a <;> cases b <;> cases c <;>
    exact ⟨by decide, fun _ hM => by
      first | (simp [runFrontEvents, stepFrontSlice, frontRightPair] at hM; done) | decide⟩

/-- Invariance of `(tb, rot)` under every Legendrian Reidemeister move (LR1, LR2, LR3). -/
theorem tb_rot_legendrianReidemeister_inv {D₁ D₂ : LegendrianFrontDiagram}
    (h : LegendrianReidemeisterMove D₁ D₂) :
    thurstonBennequinNumber D₁ = thurstonBennequinNumber D₂ ∧
      rotationNumber D₁ = rotationNumber D₂ := by
  induction h with
  | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | lr1 D₁ D₂ pre post above i u h₁ h₂ =>
      have hv1 := D₁.valid; rw [h₁] at hv1; have hv2 := D₂.valid; rw [h₂] at hv2
      rcases runFrontEvents_prefix_isSome hv1 with ⟨s, hpre, _⟩
      rcases runFrontEvents_prefix_isSome hv2 with ⟨s_mid, hpm, _⟩
      rw [runFrontEvents_append, hpre, Option.bind_some] at hpm
      have hi : i < s.length := by
        cases above <;> simp only [lr1Block, Bool.false_eq_true, ↓reduceIte] at hpm
        · rcases run_split_one_step hpm with ⟨_, hl, ht⟩
          rcases run_split_one_step ht with ⟨_, hc, _⟩
          have := step_crossing_lt hc; have hlen := stepFrontSlice_length hl; dsimp at hlen; omega
        · rcases run_split_one_step hpm with ⟨_, hl, _⟩; have := step_leftCusp_le hl; omega
      have hAlen : (s.take i).length = i := List.length_take_of_le (by omega)
      have hloc : s_mid = s ∧ frontWritheAux s (lr1Block above i u) = 1 := by
        have hmap : (lr1Block above 0 u).map (shiftEvent i) = lr1Block above i u := by
          cases above <;> simp [lr1Block, shiftEvent]
        have hfr := run_and_writhe_frame (s.take i) [s[i]'hi] (s.drop (i + 1)) (lr1Block above 0 u)
          (by cases above <;> cases u <;> rfl)
        rw [hAlen, hmap] at hfr; rw [list_split_at_one s hi] at hpm ⊢; rw [hfr.1] at hpm
        have hchk : runFrontEvents [s[i]'hi] (lr1Block above 0 u) = none ∨
            (runFrontEvents [s[i]'hi] (lr1Block above 0 u) = some [s[i]'hi] ∧
              frontWritheAux [s[i]'hi] (lr1Block above 0 u) = 1) := by
          cases above <;> cases u <;> cases s[i]'hi <;> decide
        rcases hchk with hn | ⟨hs, hw⟩
        · simp [hn] at hpm
        · rw [hs, Option.map_some, Option.some.injEq] at hpm
          exact ⟨hpm.symm, (hfr.2 [s[i]'hi] hs).trans hw⟩
      have hw1 : frontWrithe D₁ = frontWritheAux [] pre + frontWritheAux s post := by
        simp only [frontWrithe, h₁]; exact frontWritheAux_append hpre
      have hw2 : frontWrithe D₂ = frontWritheAux [] pre + 1 + frontWritheAux s post := by
        simp only [frontWrithe, h₂]
        rw [frontWritheAux_append (runFrontEvents_append_some hpre hpm),
          frontWritheAux_append hpre, hloc.2, hloc.1]
      cases above <;> cases u <;>
        simp [thurstonBennequinNumber, rotationNumber, frontRightCuspCount, frontUpCuspCount,
          frontDownCuspCount, hw1, hw2, h₁, h₂, lr1Block] <;> omega
  | lr2 D₁ D₂ pre post isLeft above i u h₁ h₂ =>
      have hv1 := D₁.valid; rw [h₁] at hv1; have hv2 := D₂.valid; rw [h₂] at hv2
      rcases runFrontEvents_prefix_isSome hv1 with ⟨s₁, hpm1, _⟩
      rcases runFrontEvents_prefix_isSome hpm1 with ⟨s, hpre, hm1⟩
      rcases runFrontEvents_prefix_isSome hv2 with ⟨s₂, hpm2, _⟩
      rw [runFrontEvents_append, hpre, Option.bind_some] at hpm2
      have hloc : s₁ = s₂ ∧ frontWritheAux s (lr2Blocks isLeft above i u).1 =
          frontWritheAux s (lr2Blocks isLeft above i u).2 := by
        cases isLeft with
        | true =>
            have hi : i < s.length := by
              cases above <;> simp only [lr2Blocks] at hm1 hpm2
              · rcases run_split_one_step hm1 with ⟨_, hl, _⟩; have := step_leftCusp_le hl; omega
              · rcases run_split_one_step hpm2 with ⟨_, hl, _⟩; have := step_leftCusp_le hl; omega
            have hAlen : (s.take i).length = i := List.length_take_of_le (by omega)
            rw [list_split_at_one s hi] at hm1 hpm2 ⊢
            cases above <;> simp only [lr2Blocks] at hm1 hpm2 ⊢
            · exact lr23_local_gen (es₁ := [.leftCusp 1 u])
                (es₂ := [.leftCusp 0 u, .crossing 1, .crossing 0]) hAlen (by cases u <;> rfl)
                (by cases u <;> rfl) (by cases u <;> cases s[i]'hi <;> decide)
                (fun _ _ => by cases u <;> cases s[i]'hi <;> decide) hm1 hpm2
            · exact lr23_local_gen (es₁ := [.leftCusp 0 u])
                (es₂ := [.leftCusp 1 u, .crossing 0, .crossing 1]) hAlen (by cases u <;> rfl)
                (by cases u <;> rfl) (by cases u <;> cases s[i]'hi <;> decide)
                (fun _ _ => by cases u <;> cases s[i]'hi <;> decide) hm1 hpm2
        | false =>
            have hi2 : i + 2 < s.length := by
              cases above <;> simp only [lr2Blocks] at hm1 hpm2
              · rcases run_split_one_step hm1 with ⟨_, hR, _⟩; exact step_rightCusp_lt hR
              · rcases run_split_one_step hpm2 with ⟨_, hC, _⟩; exact step_crossing_lt hC
            have hAlen : (s.take i).length = i := List.length_take_of_le (by omega)
            rw [list_split_at_three s hi2] at hm1 hpm2 ⊢
            have hax := lr2_right_aux above u (s[i]'(by omega)) (s[i + 1]'(by omega)) (s[i + 2]'hi2)
            cases above <;> simp only [lr2Blocks, Bool.false_eq_true, ↓reduceIte] at hax hm1 hpm2 ⊢
            · exact lr23_local_gen (es₁ := [.rightCusp 1 u])
                (es₂ := [.crossing 0, .crossing 1, .rightCusp 0 u]) hAlen
                (by cases u <;> rfl) (by cases u <;> rfl) hax.1 hax.2 hm1 hpm2
            · exact lr23_local_gen (es₁ := [.rightCusp 0 u])
                (es₂ := [.crossing 1, .crossing 0, .rightCusp 1 u]) hAlen
                (by cases u <;> rfl) (by cases u <;> rfl) hax.1 hax.2 hm1 hpm2
      have hw : frontWrithe D₁ = frontWrithe D₂ := by
        simp only [frontWrithe, h₁, h₂]
        rw [frontWritheAux_append (runFrontEvents_append_some hpre hm1),
          frontWritheAux_append (runFrontEvents_append_some hpre hpm2),
          frontWritheAux_append hpre, frontWritheAux_append hpre, hloc.1, hloc.2]
      cases isLeft <;> cases above <;> cases u <;>
        simp [thurstonBennequinNumber, rotationNumber, frontRightCuspCount, frontUpCuspCount,
          frontDownCuspCount, lr2Blocks, h₁, h₂, hw]
  | lr3 D₁ D₂ pre post i h₁ h₂ =>
      have hv1 := D₁.valid; rw [h₁] at hv1; have hv2 := D₂.valid; rw [h₂] at hv2
      rcases runFrontEvents_prefix_isSome hv1 with ⟨s₁, hpm1, _⟩
      rcases runFrontEvents_prefix_isSome hpm1 with ⟨s, hpre, hm1⟩
      rcases runFrontEvents_prefix_isSome hv2 with ⟨s₂, hpm2, _⟩
      rw [runFrontEvents_append, hpre, Option.bind_some] at hpm2
      rcases run_split_one_step hpm2 with ⟨_, hc, _⟩
      have hi2 : i + 2 < s.length := step_crossing_lt hc
      have hAlen : (s.take i).length = i := List.length_take_of_le (by omega)
      have hloc : s₁ = s₂ ∧ frontWritheAux s [.crossing i, .crossing (i + 1), .crossing i] =
          frontWritheAux s [.crossing (i + 1), .crossing i, .crossing (i + 1)] := by
        rw [list_split_at_three s hi2] at hm1 hpm2 ⊢
        exact lr23_local_gen (es₁ := [.crossing 0, .crossing 1, .crossing 0])
          (es₂ := [.crossing 1, .crossing 0, .crossing 1]) hAlen rfl rfl
          (by cases s[i]'(by omega) <;> cases s[i + 1]'(by omega) <;> cases s[i + 2]'hi2 <;> decide)
          (fun _ _ => by
            cases s[i]'(by omega) <;> cases s[i + 1]'(by omega) <;> cases s[i + 2]'hi2 <;> decide)
          hm1 hpm2
      have hw : frontWrithe D₁ = frontWrithe D₂ := by
        simp only [frontWrithe, h₁, h₂]
        rw [frontWritheAux_append (runFrontEvents_append_some hpre hm1),
          frontWritheAux_append (runFrontEvents_append_some hpre hpm2),
          frontWritheAux_append hpre, frontWritheAux_append hpre, hloc.1, hloc.2]
      simp [thurstonBennequinNumber, rotationNumber, frontRightCuspCount, frontUpCuspCount,
        frontDownCuspCount, frontRightCuspCountList, frontUpCuspCountList, frontDownCuspCountList,
        h₁, h₂, hw]

/-- Invariance of `(tb, rot)` under Legendrian front isotopy. -/
theorem tb_rot_legendrianFrontIsotopic_inv {D₁ D₂ : LegendrianFrontDiagram}
    (h : LegendrianFrontIsotopic D₁ D₂) :
    thurstonBennequinNumber D₁ = thurstonBennequinNumber D₂ ∧
      rotationNumber D₁ = rotationNumber D₂ := by
  induction h with
  | refl _ => exact ⟨rfl, rfl⟩
  | step hs _ ih =>
      have h1 := tb_rot_legendrianReidemeister_inv hs; exact ⟨h1.1.trans ih.1, h1.2.trans ih.2⟩

/-- Local zig-zag insertion events for positive (`isPos = true`) or negative (`isPos = false`)
stabilization on a strand of orientation `d` at index `i`. -/
@[expose] def stabilizeZigZag (isPos : Bool) (i : ℕ) (d : FrontStrandDir) : List FrontEvent :=
  match isPos, d with
  | true, .right => [.leftCusp i false, .rightCusp (i + 1) false]
  | true, .left => [.leftCusp (i + 1) false, .rightCusp i false]
  | false, .right => [.leftCusp (i + 1) true, .rightCusp i true]
  | false, .left => [.leftCusp i true, .rightCusp (i + 1) true]

theorem stabilizeZigZag_def (isPos : Bool) (i : ℕ) (d : FrontStrandDir) :
    stabilizeZigZag isPos i d = match isPos, d with
      | true, .right => [.leftCusp i false, .rightCusp (i + 1) false]
      | true, .left => [.leftCusp (i + 1) false, .rightCusp i false]
      | false, .right => [.leftCusp (i + 1) true, .rightCusp i true]
      | false, .left => [.leftCusp i true, .rightCusp (i + 1) true] := rfl

private theorem runFrontEvents_stabilizeZigZag (isPos : Bool) (s : List FrontStrandDir) {i : ℕ}
    (hi : i < s.length) :
    runFrontEvents s (stabilizeZigZag isPos i (s[i]'hi)) = some s := by
  have hs := list_split_at_one s hi
  have hAlen : (s.take i).length = i := List.length_take_of_le (by omega)
  have hfr := (run_and_writhe_frame (s.take i) [s[i]'hi] (s.drop (i + 1))
    (stabilizeZigZag isPos 0 (s[i]'hi)) (by cases isPos <;> cases s[i]'hi <;> rfl)).1
  have hmap : (stabilizeZigZag isPos 0 (s[i]'hi)).map (shiftEvent i) =
      stabilizeZigZag isPos i (s[i]'hi) := by
    cases isPos <;> cases s[i]'hi <;> simp [stabilizeZigZag, shiftEvent]
  have hloc : runFrontEvents [s[i]'hi] (stabilizeZigZag isPos 0 (s[i]'hi)) = some [s[i]'hi] := by
    cases isPos <;> cases s[i]'hi <;> decide
  rw [hAlen, hmap, hloc, Option.map_some, ← hs] at hfr; exact hfr

private def stabilizeFront (isPos : Bool) (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) : LegendrianFrontDiagram where
  events := D.events.take k ++ stabilizeZigZag isPos i ((D.sliceAt k)[i]'hi) ++ D.events.drop k
  valid := by
    have hvalid := D.valid; rw [← List.take_append_drop k D.events] at hvalid
    rcases runFrontEvents_prefix_isSome hvalid with ⟨s, hpre, hpost⟩
    have hs : s = D.sliceAt k := Option.some.inj (hpre.symm.trans (D.runFrontEvents_take k))
    subst hs
    exact runFrontEvents_append_some
      (runFrontEvents_append_some hpre (runFrontEvents_stabilizeZigZag isPos _ hi)) hpost

/-- Positive stabilization $S_+$ inserting two downward cusps on strand `i` at slice `k`. -/
def posStabilize (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) : LegendrianFrontDiagram := stabilizeFront true D k i hi

/-- Negative stabilization $S_-$ inserting two upward cusps on strand `i` at slice `k`. -/
def negStabilize (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) : LegendrianFrontDiagram := stabilizeFront false D k i hi

@[simp] theorem posStabilize_events (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) :
    (posStabilize D k i hi).events =
      D.events.take k ++ stabilizeZigZag true i ((D.sliceAt k)[i]'hi) ++ D.events.drop k := by
  simp only [posStabilize, stabilizeFront]

@[simp] theorem negStabilize_events (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) :
    (negStabilize D k i hi).events =
      D.events.take k ++ stabilizeZigZag false i ((D.sliceAt k)[i]'hi) ++ D.events.drop k := by
  simp only [negStabilize, stabilizeFront]

private theorem tb_rot_stabilizeFront (isPos : Bool) (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) :
    thurstonBennequinNumber (stabilizeFront isPos D k i hi) = thurstonBennequinNumber D - 1 ∧
      rotationNumber (stabilizeFront isPos D k i hi) =
        rotationNumber D + if isPos then 1 else -1 := by
  have hpre := D.runFrontEvents_take k
  have hzz := runFrontEvents_stabilizeZigZag isPos (D.sliceAt k) hi
  have hw0 : frontWritheAux (D.sliceAt k) (stabilizeZigZag isPos i ((D.sliceAt k)[i]'hi)) = 0 := by
    cases isPos <;> cases (D.sliceAt k)[i]'hi <;>
      (simp only [stabilizeZigZag, frontWritheAux]; split; · (simp only [zero_add]; split <;> rfl)
       · rfl)
  have hsplit : D.events = D.events.take k ++ D.events.drop k := (List.take_append_drop k _).symm
  have hw : frontWrithe (stabilizeFront isPos D k i hi) = frontWrithe D := by
    simp only [frontWrithe, stabilizeFront]
    rw [frontWritheAux_append (runFrontEvents_append_some hpre hzz),
      frontWritheAux_append hpre, hw0, add_zero]
    conv_rhs => rw [hsplit]; rw [frontWritheAux_append hpre]
  have hr : frontRightCuspCount (stabilizeFront isPos D k i hi) = frontRightCuspCount D + 1 := by
    simp only [frontRightCuspCount, frontRightCuspCountList, stabilizeFront]
    conv_rhs => rw [hsplit]; simp only [List.countP_append]
    cases isPos <;> cases (D.sliceAt k)[i]'hi <;> simp [stabilizeZigZag] <;> omega
  have hu : frontUpCuspCount (stabilizeFront isPos D k i hi) =
      frontUpCuspCount D + if isPos then 0 else 2 := by
    simp only [frontUpCuspCount, frontUpCuspCountList, stabilizeFront]
    conv_rhs => rw [hsplit]; simp only [List.countP_append]
    cases isPos <;> cases (D.sliceAt k)[i]'hi <;> simp [stabilizeZigZag] <;> omega
  have hd : frontDownCuspCount (stabilizeFront isPos D k i hi) =
      frontDownCuspCount D + if isPos then 2 else 0 := by
    simp only [frontDownCuspCount, frontDownCuspCountList, stabilizeFront]
    conv_rhs => rw [hsplit]; simp only [List.countP_append]
    cases isPos <;> cases (D.sliceAt k)[i]'hi <;> simp [stabilizeZigZag] <;> omega
  have h2 := two_mul_rotationNumber D
  have h2' := two_mul_rotationNumber (stabilizeFront isPos D k i hi)
  exact ⟨by simp only [thurstonBennequinNumber, hw, hr]; omega,
    by cases isPos <;> simp only [↓reduceIte, Bool.false_eq_true] at hu hd ⊢ <;> omega⟩

/-- Positive stabilization shifts `(tb, rot) ↦ (tb - 1, rot + 1)`. -/
theorem tb_rot_posStabilize (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) :
    thurstonBennequinNumber (posStabilize D k i hi) = thurstonBennequinNumber D - 1 ∧
      rotationNumber (posStabilize D k i hi) = rotationNumber D + 1 :=
  tb_rot_stabilizeFront true D k i hi

/-- Negative stabilization shifts `(tb, rot) ↦ (tb - 1, rot - 1)`. -/
theorem tb_rot_negStabilize (D : LegendrianFrontDiagram) (k i : ℕ)
    (hi : i < (D.sliceAt k).length) :
    thurstonBennequinNumber (negStabilize D k i hi) = thurstonBennequinNumber D - 1 ∧
      rotationNumber (negStabilize D k i hi) = rotationNumber D - 1 :=
  tb_rot_stabilizeFront false D k i hi

end KnotTheory.LegendrianHyperbolicRandom
