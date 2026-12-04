module

public import PaperLib.Algebra.Quandle.Biquandle.DiagramLabeling
public import PaperLib.GroupTheory.Braid.VirtualBraid.Word
public import PaperLib.KnotTheory.BraidWord.Planarity
public import PaperLib.KnotTheory.PDCode.AlexanderNumbering

import TauCeti.KnotTheory.BraidWord.PDCode

/-!
# Virtual Planar Diagram Codes and Semiarc Alexander Numberings

This module defines virtual oriented planar diagram codes `PaperLib.KnotTheory.VirtualPDCode n` as
oriented planar diagram codes equipped with a classical/virtual crossing partition
`isVirtual : Fin n → Bool`. From each virtual diagram code `D`, we extract its finite types of
oriented arcs `D.Arc`, semiarcs `D.Semiarc`, classical crossings `D.ClassicalCrossing`, virtual
crossings `D.VirtualCrossing`, and its canonical classical biquandle diagram
`D.toOrientedDiagram : PaperLib.Biquandle.OrientedDiagram`.

Given an Alexander numbering `lam : D.toPDCode.Face → ℤ` of the underlying oriented PD-code, we
lift `TauCeti.OrientedPDCode.arcAlexanderNumber` to `D.semiarcAlexanderNumber lam : D.Semiarc → ℤ`
and prove the exact unit-jump laws at positive classical crossings, negative classical crossings,
and virtual crossings. Every planar virtual PD-code admits an Alexander numbering. Finally, we
construct planar virtual PD-codes from virtual braid words via `ofVirtualBraidWord`, exhibiting the
planar virtual trefoil diagram `virtualTrefoilPDCode` alongside the non-planar 1-crossing virtual
diagram `nonplanarOneCrossingVirtual`.

## Main declarations

- `PaperLib.KnotTheory.VirtualPDCode`: oriented planar diagram code with a classical/virtual
  crossing flag.
- `PaperLib.KnotTheory.VirtualPDCode.Arc`, `PaperLib.KnotTheory.VirtualPDCode.arcOf`,
  `PaperLib.KnotTheory.VirtualPDCode.Semiarc`, `PaperLib.KnotTheory.VirtualPDCode.semiarcOf`:
  oriented arcs and semiarcs of a virtual PD-code with edge-pair invariance.
- `PaperLib.KnotTheory.VirtualPDCode.ClassicalCrossing`,
  `PaperLib.KnotTheory.VirtualPDCode.VirtualCrossing`,
  `PaperLib.KnotTheory.VirtualPDCode.classicalInc`,
  `PaperLib.KnotTheory.VirtualPDCode.virtLeftIn`,
  `PaperLib.KnotTheory.VirtualPDCode.virtLeftOut`,
  `PaperLib.KnotTheory.VirtualPDCode.virtRightOut`,
  `PaperLib.KnotTheory.VirtualPDCode.virtRightIn`,
  `PaperLib.KnotTheory.VirtualPDCode.toOrientedDiagram`: crossing incidences and the induced
  `PaperLib.Biquandle.OrientedDiagram`.
- `PaperLib.KnotTheory.VirtualPDCode.semiarcAlexanderNumber`,
  `PaperLib.KnotTheory.VirtualPDCode.semiarcAlexanderNumber_classical_pos`,
  `PaperLib.KnotTheory.VirtualPDCode.semiarcAlexanderNumber_classical_neg`,
  `PaperLib.KnotTheory.VirtualPDCode.semiarcAlexanderNumber_virt`,
  `PaperLib.KnotTheory.VirtualPDCode.exists_isAlexanderNumbering`: semiarc Alexander numbers,
  crossing jump laws, and existence on planar virtual PD-codes.
- `PaperLib.KnotTheory.VirtualPDCode.underlyingBraidWord`,
  `PaperLib.KnotTheory.VirtualPDCode.ofVirtualBraidWord`,
  `PaperLib.KnotTheory.VirtualPDCode.isPlanar_ofVirtualBraidWord`,
  `PaperLib.KnotTheory.VirtualPDCode.virtualTrefoilPDCode`,
  `PaperLib.KnotTheory.VirtualPDCode.nonplanarOneCrossingVirtual`: virtual braid closure PD-codes,
  planar virtual trefoil, and non-planar one-crossing virtual witness.
-/

public section

namespace PaperLib.KnotTheory

open PaperLib.VirtualBraid

/-- A **virtual oriented planar diagram code** with `n` crossings: an oriented planar diagram code
equipped with a Boolean indicator `isVirtual` partitioning crossings into classical (`false`) and
virtual (`true`). -/
structure VirtualPDCode (n : ℕ) extends TauCeti.OrientedPDCode n where
  /-- Indicator of whether crossing `i` is virtual (`true`) or classical (`false`). -/
  isVirtual : Fin n → Bool

namespace VirtualPDCode

variable {n : ℕ}

/-! ### Oriented Arcs, Semiarcs, and Crossing Incidences -/

/-- Oriented arcs of `D` lying on crossing-bearing components, canonically represented by their
unique outgoing half-edge (`orientation h = true`). -/
abbrev Arc (D : VirtualPDCode n) : Type :=
  { h : Fin (4 * n) // D.orientation h = true }

/-- The canonical oriented arc containing half-edge `h`: `h` itself when `h` is outgoing, or its
paired outgoing half-edge `D.edgePair.val h` when `h` is incoming. -/
def arcOf (D : VirtualPDCode n) (h : Fin (4 * n)) : D.Arc :=
  if ho : D.orientation h = true then
    ⟨h, ho⟩
  else
    ⟨D.edgePair.val h, by
      rw [D.orientation_edgePair]
      simp [Bool.eq_false_iff.mpr ho]⟩

/-- Definitional unfolding of `VirtualPDCode.arcOf`. -/
theorem arcOf_def (D : VirtualPDCode n) (h : Fin (4 * n)) :
    D.arcOf h =
      if ho : D.orientation h = true then
        ⟨h, ho⟩
      else
        ⟨D.edgePair.val h, by
          rw [D.orientation_edgePair]
          simp [Bool.eq_false_iff.mpr ho]⟩ := by
  rfl

/-- An outgoing half-edge represents its own oriented arc. -/
@[simp] theorem arcOf_of_orientation_true (D : VirtualPDCode n) {h : Fin (4 * n)}
    (ho : D.orientation h = true) :
    D.arcOf h = ⟨h, ho⟩ := by
  rw [arcOf_def]
  simp [ho]

/-- An incoming half-edge represents the oriented arc of its paired outgoing half-edge. -/
@[simp] theorem arcOf_of_orientation_false (D : VirtualPDCode n) {h : Fin (4 * n)}
    (ho : D.orientation h = false) :
    D.arcOf h = ⟨D.edgePair.val h, by rw [D.orientation_edgePair, ho]; rfl⟩ := by
  rw [arcOf_def]
  simp [ho]

/-- Paired half-edges determine the same oriented arc. -/
@[simp, grind =] theorem arcOf_edgePair (D : VirtualPDCode n) (h : Fin (4 * n)) :
    D.arcOf (D.edgePair.val h) = D.arcOf h := by
  cases ho : D.orientation h
  · have ho' : D.orientation (D.edgePair.val h) = true := by
      rw [D.orientation_edgePair, ho]; rfl
    rw [arcOf_of_orientation_true D ho', arcOf_of_orientation_false D ho]
  · have ho' : D.orientation (D.edgePair.val h) = false := by
      rw [D.orientation_edgePair, ho]; rfl
    rw [arcOf_of_orientation_false D ho', arcOf_of_orientation_true D ho]
    exact Subtype.ext (D.edgePair.prop.apply_apply h)

/-- Semiarcs of `D`: oriented arcs on crossing-bearing components together with one semiarc per
crossing-free component. -/
abbrev Semiarc (D : VirtualPDCode n) : Type :=
  D.Arc ⊕ Fin D.crossinglessComponentCount

/-- The semiarc carried by half-edge `h`. -/
def semiarcOf (D : VirtualPDCode n) (h : Fin (4 * n)) : D.Semiarc :=
  .inl (D.arcOf h)

/-- Definitional unfolding of `VirtualPDCode.semiarcOf`. -/
theorem semiarcOf_def (D : VirtualPDCode n) (h : Fin (4 * n)) :
    D.semiarcOf h = .inl (D.arcOf h) := by
  rfl

/-- Paired half-edges determine the same semiarc. -/
@[simp, grind =] theorem semiarcOf_edgePair (D : VirtualPDCode n) (h : Fin (4 * n)) :
    D.semiarcOf (D.edgePair.val h) = D.semiarcOf h := by
  rw [semiarcOf_def, semiarcOf_def, arcOf_edgePair]

/-- Classical crossings of `D`, where `isVirtual i = false`. -/
abbrev ClassicalCrossing (D : VirtualPDCode n) : Type :=
  { i : Fin n // D.isVirtual i = false }

/-- Virtual crossings of `D`, where `isVirtual i = true`. -/
abbrev VirtualCrossing (D : VirtualPDCode n) : Type :=
  { i : Fin n // D.isVirtual i = true }

/-- Local biquandle crossing incidence at a classical crossing `k` of `D`. Using the canonical
incoming-left slot `s = D.toOrientedPDCode.leftInSlot k.1`, a positive crossing has over-strand
`s + 3 → s + 1` and under-strand `s → s + 2`, while a negative crossing has over-strand
`s → s + 2` and under-strand `s + 3 → s + 1`. -/
def classicalInc (D : VirtualPDCode n) (k : D.ClassicalCrossing) :
    PaperLib.Biquandle.CrossingIncidence D.Semiarc :=
  let i := k.1
  let s := D.toOrientedPDCode.leftInSlot i
  let inL := D.semiarcOf (D.crossing i s)
  let outL := D.semiarcOf (D.crossing i (s + 1))
  let outR := D.semiarcOf (D.crossing i (s + 2))
  let inR := D.semiarcOf (D.crossing i (s + 3))
  if D.toOrientedPDCode.crossingSign i = 1 then
    ⟨inR, outL, inL, outR, true⟩
  else
    ⟨inL, outR, inR, outL, false⟩

/-- Definitional unfolding of `VirtualPDCode.classicalInc`. -/
theorem classicalInc_def (D : VirtualPDCode n) (k : D.ClassicalCrossing) :
    D.classicalInc k =
      let i := k.1
      let s := D.toOrientedPDCode.leftInSlot i
      let inL := D.semiarcOf (D.crossing i s)
      let outL := D.semiarcOf (D.crossing i (s + 1))
      let outR := D.semiarcOf (D.crossing i (s + 2))
      let inR := D.semiarcOf (D.crossing i (s + 3))
      if D.toOrientedPDCode.crossingSign i = 1 then
        ⟨inR, outL, inL, outR, true⟩
      else
        ⟨inL, outR, inR, outL, false⟩ := by
  rfl

/-- A classical crossing incidence is positive iff the underlying PD-code crossing sign is `1`. -/
@[simp] theorem classicalInc_isPositive_iff (D : VirtualPDCode n) (k : D.ClassicalCrossing) :
    (D.classicalInc k).isPositive = true ↔ D.toOrientedPDCode.crossingSign k.1 = 1 := by
  rw [classicalInc_def]
  dsimp only
  split_ifs with h <;> simp [h]

/-- Incoming-left semiarc at a virtual crossing `v` (slot `leftInSlot v.1`). -/
def virtLeftIn (D : VirtualPDCode n) (v : D.VirtualCrossing) : D.Semiarc :=
  D.semiarcOf (D.crossing v.1 (D.toOrientedPDCode.leftInSlot v.1))

/-- Definitional unfolding of `VirtualPDCode.virtLeftIn`. -/
theorem virtLeftIn_def (D : VirtualPDCode n) (v : D.VirtualCrossing) :
    D.virtLeftIn v = D.semiarcOf (D.crossing v.1 (D.toOrientedPDCode.leftInSlot v.1)) := by
  rfl

/-- Outgoing-left semiarc at a virtual crossing `v` (slot `leftInSlot v.1 + 1`). -/
def virtLeftOut (D : VirtualPDCode n) (v : D.VirtualCrossing) : D.Semiarc :=
  D.semiarcOf (D.crossing v.1 (D.toOrientedPDCode.leftInSlot v.1 + 1))

/-- Definitional unfolding of `VirtualPDCode.virtLeftOut`. -/
theorem virtLeftOut_def (D : VirtualPDCode n) (v : D.VirtualCrossing) :
    D.virtLeftOut v = D.semiarcOf (D.crossing v.1 (D.toOrientedPDCode.leftInSlot v.1 + 1)) := by
  rfl

/-- Outgoing-right semiarc at a virtual crossing `v` (slot `leftInSlot v.1 + 2`). -/
def virtRightOut (D : VirtualPDCode n) (v : D.VirtualCrossing) : D.Semiarc :=
  D.semiarcOf (D.crossing v.1 (D.toOrientedPDCode.leftInSlot v.1 + 2))

/-- Definitional unfolding of `VirtualPDCode.virtRightOut`. -/
theorem virtRightOut_def (D : VirtualPDCode n) (v : D.VirtualCrossing) :
    D.virtRightOut v = D.semiarcOf (D.crossing v.1 (D.toOrientedPDCode.leftInSlot v.1 + 2)) := by
  rfl

/-- Incoming-right semiarc at a virtual crossing `v` (slot `leftInSlot v.1 + 3`). -/
def virtRightIn (D : VirtualPDCode n) (v : D.VirtualCrossing) : D.Semiarc :=
  D.semiarcOf (D.crossing v.1 (D.toOrientedPDCode.leftInSlot v.1 + 3))

/-- Definitional unfolding of `VirtualPDCode.virtRightIn`. -/
theorem virtRightIn_def (D : VirtualPDCode n) (v : D.VirtualCrossing) :
    D.virtRightIn v = D.semiarcOf (D.crossing v.1 (D.toOrientedPDCode.leftInSlot v.1 + 3)) := by
  rfl

/-- The classical oriented diagram associated to `D` for biquandle semiarc labelings, retaining all
semiarcs and restricting crossing relations to the classical crossings of `D`. -/
@[expose] def toOrientedDiagram (D : VirtualPDCode n) : PaperLib.Biquandle.OrientedDiagram where
  Semiarc := D.Semiarc
  fintypeSemiarc := inferInstance
  decEqSemiarc := inferInstance
  Crossing := D.ClassicalCrossing
  fintypeCrossing := inferInstance
  decEqCrossing := inferInstance
  inc := D.classicalInc

/-! ### Semiarc Alexander Numbers and Crossing Jump Laws -/

/-- Lift of `TauCeti.OrientedPDCode.arcAlexanderNumber` to semiarcs of `D`, assigning `0` to
crossing-free components. -/
def semiarcAlexanderNumber (D : VirtualPDCode n) (lam : D.toPDCode.Face → ℤ) :
    D.Semiarc → ℤ
  | .inl a => D.toOrientedPDCode.arcAlexanderNumber lam a.1
  | .inr _ => 0

/-- Evaluation of `semiarcAlexanderNumber` on an oriented arc. -/
@[simp] theorem semiarcAlexanderNumber_inl (D : VirtualPDCode n) (lam : D.toPDCode.Face → ℤ)
    (a : D.Arc) :
    D.semiarcAlexanderNumber lam (.inl a) = D.toOrientedPDCode.arcAlexanderNumber lam a.1 := by
  rfl

/-- Evaluation of `semiarcAlexanderNumber` on a crossing-free component semiarc. -/
@[simp] theorem semiarcAlexanderNumber_inr (D : VirtualPDCode n) (lam : D.toPDCode.Face → ℤ)
    (c : Fin D.crossinglessComponentCount) :
    D.semiarcAlexanderNumber lam (.inr c) = 0 := by
  rfl

/-- The semiarc Alexander number of `semiarcOf h` agrees with the half-edge arc Alexander number. -/
@[simp, grind =] theorem semiarcAlexanderNumber_semiarcOf (D : VirtualPDCode n)
    (lam : D.toPDCode.Face → ℤ) (h : Fin (4 * n)) :
    D.semiarcAlexanderNumber lam (D.semiarcOf h) =
      D.toOrientedPDCode.arcAlexanderNumber lam h := by
  rw [semiarcOf_def, semiarcAlexanderNumber_inl]
  cases ho : D.orientation h
  · rw [arcOf_of_orientation_false D ho]
    exact D.toOrientedPDCode.arcAlexanderNumber_edgePair lam h
  · rw [arcOf_of_orientation_true D ho]

/-- Semiarc Alexander number jump law at a positive classical crossing `k`:
`overIn = underIn + 1`, `overOut = underIn`, and `underOut = underIn + 1`. -/
theorem semiarcAlexanderNumber_classical_pos (D : VirtualPDCode n) {lam : D.toPDCode.Face → ℤ}
    (hlam : D.toOrientedPDCode.IsAlexanderNumbering lam) (k : D.ClassicalCrossing)
    (hpos : (D.classicalInc k).isPositive = true) :
    D.semiarcAlexanderNumber lam (D.classicalInc k).overIn =
        D.semiarcAlexanderNumber lam (D.classicalInc k).underIn + 1 ∧
      D.semiarcAlexanderNumber lam (D.classicalInc k).overOut =
        D.semiarcAlexanderNumber lam (D.classicalInc k).underIn ∧
      D.semiarcAlexanderNumber lam (D.classicalInc k).underOut =
        D.semiarcAlexanderNumber lam (D.classicalInc k).underIn + 1 := by
  have hsign : D.toOrientedPDCode.crossingSign k.1 = 1 :=
    (D.classicalInc_isPositive_iff k).mp hpos
  rw [classicalInc_def]
  simp only [hsign, ↓reduceIte, semiarcAlexanderNumber_semiarcOf]
  exact ⟨D.toOrientedPDCode.arcAlexanderNumber_rightIn hlam k.1,
    D.toOrientedPDCode.arcAlexanderNumber_leftOut lam k.1,
    D.toOrientedPDCode.arcAlexanderNumber_rightOut hlam k.1⟩

/-- Semiarc Alexander number jump law at a negative classical crossing `k`:
`underIn = overIn + 1`, `underOut = overIn`, and `overOut = overIn + 1`. -/
theorem semiarcAlexanderNumber_classical_neg (D : VirtualPDCode n) {lam : D.toPDCode.Face → ℤ}
    (hlam : D.toOrientedPDCode.IsAlexanderNumbering lam) (k : D.ClassicalCrossing)
    (hneg : (D.classicalInc k).isPositive = false) :
    D.semiarcAlexanderNumber lam (D.classicalInc k).underIn =
        D.semiarcAlexanderNumber lam (D.classicalInc k).overIn + 1 ∧
      D.semiarcAlexanderNumber lam (D.classicalInc k).underOut =
        D.semiarcAlexanderNumber lam (D.classicalInc k).overIn ∧
      D.semiarcAlexanderNumber lam (D.classicalInc k).overOut =
        D.semiarcAlexanderNumber lam (D.classicalInc k).overIn + 1 := by
  have hsign : D.toOrientedPDCode.crossingSign k.1 ≠ 1 := by
    intro h
    have hpos := (D.classicalInc_isPositive_iff k).mpr h
    simp [hneg] at hpos
  rw [classicalInc_def]
  simp only [hsign, ↓reduceIte, semiarcAlexanderNumber_semiarcOf]
  exact ⟨D.toOrientedPDCode.arcAlexanderNumber_rightIn hlam k.1,
    D.toOrientedPDCode.arcAlexanderNumber_leftOut lam k.1,
    D.toOrientedPDCode.arcAlexanderNumber_rightOut hlam k.1⟩

/-- Semiarc Alexander number jump law at a virtual crossing `v`:
`leftOut = leftIn`, `rightOut = leftIn + 1`, and `rightIn = leftIn + 1`. -/
theorem semiarcAlexanderNumber_virt (D : VirtualPDCode n) {lam : D.toPDCode.Face → ℤ}
    (hlam : D.toOrientedPDCode.IsAlexanderNumbering lam) (v : D.VirtualCrossing) :
    D.semiarcAlexanderNumber lam (D.virtLeftOut v) =
        D.semiarcAlexanderNumber lam (D.virtLeftIn v) ∧
      D.semiarcAlexanderNumber lam (D.virtRightOut v) =
        D.semiarcAlexanderNumber lam (D.virtLeftIn v) + 1 ∧
      D.semiarcAlexanderNumber lam (D.virtRightIn v) =
        D.semiarcAlexanderNumber lam (D.virtLeftIn v) + 1 := by
  rw [virtLeftIn_def, virtLeftOut_def, virtRightOut_def, virtRightIn_def]
  simp only [semiarcAlexanderNumber_semiarcOf]
  exact ⟨D.toOrientedPDCode.arcAlexanderNumber_leftOut lam v.1,
    D.toOrientedPDCode.arcAlexanderNumber_rightOut hlam v.1,
    D.toOrientedPDCode.arcAlexanderNumber_rightIn hlam v.1⟩

/-- Every planar virtual PD-code admits an integer Alexander numbering. -/
theorem exists_isAlexanderNumbering (D : VirtualPDCode n) (hP : D.toPDCode.IsPlanar) :
    ∃ lam : D.toPDCode.Face → ℤ, D.toOrientedPDCode.IsAlexanderNumbering lam :=
  D.toOrientedPDCode.exists_isAlexanderNumbering hP

/-! ### Virtual Braid Closures and Planar/Non-Planar Witnesses -/

/-- Underlying classical braid word obtained from a virtual braid word by replacing each virtual
letter `ρ_i` with a positive crossing `(i, 1)` (preserving the 4-valent shadow graph). -/
def underlyingBraidWord {m : ℕ} (w : VirtualBraidWord m) : TauCeti.BraidWord m :=
  w.map fun
    | .sigmaPos i => (i, 1)
    | .sigmaNeg i => (i, -1)
    | .rho i => (i, 1)

/-- Definitional unfolding of `VirtualPDCode.underlyingBraidWord`. -/
theorem underlyingBraidWord_def {m : ℕ} (w : VirtualBraidWord m) :
    underlyingBraidWord w =
      w.map fun
        | .sigmaPos i => (i, 1)
        | .sigmaNeg i => (i, -1)
        | .rho i => (i, 1) := by
  rfl

/-- `underlyingBraidWord` preserves word length. -/
@[simp] theorem length_underlyingBraidWord {m : ℕ} (w : VirtualBraidWord m) :
    (underlyingBraidWord w).length = w.length := by
  rw [underlyingBraidWord_def, List.length_map]

/-- The virtual PD-code of the braid closure of a virtual braid word `w`, obtained by relabeling
the closure of `underlyingBraidWord w` to index `Fin w.length` and marking virtual letters. -/
def ofVirtualBraidWord {m : ℕ} (w : VirtualBraidWord m) : VirtualPDCode w.length where
  toOrientedPDCode :=
    (underlyingBraidWord w).closure.relabel
      (finCongr (congrArg (4 * ·) (length_underlyingBraidWord w)))
      (finCongr (length_underlyingBraidWord w))
  isVirtual i := w[i.1].isVirtual

/-- Virtual-crossing indicator of `ofVirtualBraidWord w`. -/
@[simp] theorem isVirtual_ofVirtualBraidWord {m : ℕ} (w : VirtualBraidWord m)
    (i : Fin w.length) :
    (ofVirtualBraidWord w).isVirtual i = w[i.1].isVirtual := by
  rfl

/-- Every virtual braid closure PD-code has a planar underlying 4-valent shadow. -/
theorem isPlanar_ofVirtualBraidWord {m : ℕ} (w : VirtualBraidWord m) :
    (ofVirtualBraidWord w).toPDCode.IsPlanar := by
  have hcode : (ofVirtualBraidWord w).toOrientedPDCode =
      (underlyingBraidWord w).closure.relabel
        (finCongr (congrArg (4 * ·) (length_underlyingBraidWord w)))
        (finCongr (length_underlyingBraidWord w)) := rfl
  rw [hcode, TauCeti.OrientedPDCode.relabel_toPDCode, TauCeti.PDCode.isPlanar_relabel]
  exact TauCeti.BraidWord.isPlanar_closure (underlyingBraidWord w)

/-- The planar 2-crossing virtual trefoil PD-code realized as the closure of `σ₀ ρ₀` on 2 strands.
-/
def virtualTrefoilPDCode : VirtualPDCode 2 :=
  ofVirtualBraidWord (m := 2) [.sigmaPos ⟨0, Nat.zero_lt_one⟩, .rho ⟨0, Nat.zero_lt_one⟩]

/-- Definitional unfolding of `VirtualPDCode.virtualTrefoilPDCode`. -/
theorem virtualTrefoilPDCode_def :
    virtualTrefoilPDCode =
      ofVirtualBraidWord (m := 2) [.sigmaPos ⟨0, Nat.zero_lt_one⟩, .rho ⟨0, Nat.zero_lt_one⟩] := by
  rfl

/-- The virtual trefoil PD-code is planar. -/
theorem isPlanar_virtualTrefoilPDCode : virtualTrefoilPDCode.toPDCode.IsPlanar :=
  isPlanar_ofVirtualBraidWord _

/-- Crossing `0` of `virtualTrefoilPDCode` is classical. -/
theorem virtualTrefoilPDCode_isVirtual_zero : virtualTrefoilPDCode.isVirtual 0 = false := by
  rw [virtualTrefoilPDCode_def, isVirtual_ofVirtualBraidWord]
  exact VirtualLetter.isVirtual_sigmaPos _

/-- Crossing `1` of `virtualTrefoilPDCode` is virtual. -/
theorem virtualTrefoilPDCode_isVirtual_one : virtualTrefoilPDCode.isVirtual 1 = true := by
  rw [virtualTrefoilPDCode_def, isVirtual_ofVirtualBraidWord]
  exact VirtualLetter.isVirtual_rho _

/-- The non-planar 1-crossing virtual PD-code obtained by marking the unique crossing of
`TauCeti.OrientedPDCode.nonplanarOneCrossing` as virtual. -/
@[expose] def nonplanarOneCrossingVirtual : VirtualPDCode 1 :=
  ⟨TauCeti.OrientedPDCode.nonplanarOneCrossing, fun _ ↦ true⟩

/-- `nonplanarOneCrossingVirtual` is not planar. -/
theorem not_isPlanar_nonplanarOneCrossingVirtual :
    ¬ nonplanarOneCrossingVirtual.toPDCode.IsPlanar :=
  TauCeti.OrientedPDCode.not_isPlanar_nonplanarOneCrossing

private theorem leftInSlot_nonplanarOneCrossing :
    TauCeti.OrientedPDCode.nonplanarOneCrossing.leftInSlot 0 = 0 := by
  rw [TauCeti.OrientedPDCode.leftInSlot_def]
  have hc0 : TauCeti.OrientedPDCode.nonplanarOneCrossing.crossing 0 0 =
      TauCeti.PDCode.crossingSlotEquiv 1 (0, 0) := by
    rw [TauCeti.PDCode.crossing_apply, TauCeti.OrientedPDCode.halfEdge_nonplanarOneCrossing]
    rfl
  have hc1 : TauCeti.OrientedPDCode.nonplanarOneCrossing.crossing 0 1 =
      TauCeti.PDCode.crossingSlotEquiv 1 (0, 1) := by
    rw [TauCeti.PDCode.crossing_apply, TauCeti.OrientedPDCode.halfEdge_nonplanarOneCrossing]
    rfl
  rw [hc0, hc1, TauCeti.OrientedPDCode.orientation_nonplanarOneCrossing,
    TauCeti.OrientedPDCode.orientation_nonplanarOneCrossing]
  rfl

/-- At the unique virtual crossing of `nonplanarOneCrossingVirtual`, the left-outgoing semiarc
equals the right-incoming semiarc and the right-outgoing semiarc equals the left-incoming semiarc.
-/
theorem nonplanarOneCrossingVirtual_virt_loop :
    nonplanarOneCrossingVirtual.virtLeftOut ⟨0, rfl⟩ =
        nonplanarOneCrossingVirtual.virtRightIn ⟨0, rfl⟩ ∧
      nonplanarOneCrossingVirtual.virtRightOut ⟨0, rfl⟩ =
        nonplanarOneCrossingVirtual.virtLeftIn ⟨0, rfl⟩ := by
  have hc (s : Fin 4) :
      nonplanarOneCrossingVirtual.crossing 0 s = TauCeti.PDCode.crossingSlotEquiv 1 (0, s) := by
    change TauCeti.OrientedPDCode.nonplanarOneCrossing.crossing 0 s = _
    rw [TauCeti.PDCode.crossing_apply, TauCeti.OrientedPDCode.halfEdge_nonplanarOneCrossing]
    rfl
  have hslot : nonplanarOneCrossingVirtual.toOrientedPDCode.leftInSlot 0 = 0 :=
    leftInSlot_nonplanarOneCrossing
  rw [virtLeftIn_def, virtLeftOut_def, virtRightOut_def, virtRightIn_def]
  simp only [hslot, zero_add, hc]
  constructor
  · have hpair : nonplanarOneCrossingVirtual.edgePair.val
        (TauCeti.PDCode.crossingSlotEquiv 1 (0, 1)) =
        TauCeti.PDCode.crossingSlotEquiv 1 (0, 3) := by
      change TauCeti.OrientedPDCode.nonplanarOneCrossing.edgePair.val _ = _
      rw [TauCeti.OrientedPDCode.edgePair_nonplanarOneCrossing]
      rfl
    rw [← hpair, semiarcOf_edgePair]
  · have hpair : nonplanarOneCrossingVirtual.edgePair.val
        (TauCeti.PDCode.crossingSlotEquiv 1 (0, 2)) =
        TauCeti.PDCode.crossingSlotEquiv 1 (0, 0) := by
      change TauCeti.OrientedPDCode.nonplanarOneCrossing.edgePair.val _ = _
      rw [TauCeti.OrientedPDCode.edgePair_nonplanarOneCrossing]
      rfl
    rw [← hpair, semiarcOf_edgePair]

/-- The two incoming semiarcs at the unique virtual crossing of `nonplanarOneCrossingVirtual` are
distinct. -/
theorem nonplanarOneCrossingVirtual_virt_ne :
    nonplanarOneCrossingVirtual.virtLeftIn ⟨0, rfl⟩ ≠
      nonplanarOneCrossingVirtual.virtRightIn ⟨0, rfl⟩ := by
  have hc (s : Fin 4) :
      nonplanarOneCrossingVirtual.crossing 0 s = TauCeti.PDCode.crossingSlotEquiv 1 (0, s) := by
    change TauCeti.OrientedPDCode.nonplanarOneCrossing.crossing 0 s = _
    rw [TauCeti.PDCode.crossing_apply, TauCeti.OrientedPDCode.halfEdge_nonplanarOneCrossing]
    rfl
  have hslot : nonplanarOneCrossingVirtual.toOrientedPDCode.leftInSlot 0 = 0 :=
    leftInSlot_nonplanarOneCrossing
  rw [virtLeftIn_def, virtRightIn_def]
  simp only [hslot, zero_add, hc, semiarcOf_def]
  have ho0 : nonplanarOneCrossingVirtual.orientation
      (TauCeti.PDCode.crossingSlotEquiv 1 (0, 0)) = false := by
    change TauCeti.OrientedPDCode.nonplanarOneCrossing.orientation _ = false
    rw [TauCeti.OrientedPDCode.orientation_nonplanarOneCrossing]
    rfl
  have ho3 : nonplanarOneCrossingVirtual.orientation
      (TauCeti.PDCode.crossingSlotEquiv 1 (0, 3)) = false := by
    change TauCeti.OrientedPDCode.nonplanarOneCrossing.orientation _ = false
    rw [TauCeti.OrientedPDCode.orientation_nonplanarOneCrossing]
    rfl
  rw [arcOf_of_orientation_false _ ho0, arcOf_of_orientation_false _ ho3]
  intro heq
  have hval : nonplanarOneCrossingVirtual.edgePair.val
      (TauCeti.PDCode.crossingSlotEquiv 1 (0, 0)) =
      nonplanarOneCrossingVirtual.edgePair.val
      (TauCeti.PDCode.crossingSlotEquiv 1 (0, 3)) :=
    congrArg Subtype.val (Sum.inl.inj heq)
  change TauCeti.OrientedPDCode.nonplanarOneCrossing.edgePair.val _ =
    TauCeti.OrientedPDCode.nonplanarOneCrossing.edgePair.val _ at hval
  rw [TauCeti.OrientedPDCode.edgePair_nonplanarOneCrossing,
    TauCeti.OrientedPDCode.edgePair_nonplanarOneCrossing] at hval
  have hinj := (TauCeti.PDCode.crossingSlotEquiv 1).injective hval
  exact absurd hinj (by decide)

end VirtualPDCode

end PaperLib.KnotTheory
