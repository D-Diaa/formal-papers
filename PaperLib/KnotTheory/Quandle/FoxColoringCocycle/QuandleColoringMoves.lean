module

public import PaperLib.Algebra.Quandle.Constructions
public import PaperLib.Algebra.Quandle.YangBaxter
public import PaperLib.KnotTheory.PDCode.RegularIsotopy
public import Mathlib.Algebra.MonoidAlgebra.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.KnotTheory.PDCode.Alexander.Basic
import TauCeti.KnotTheory.PDCode.Oriented.ClaspInsertion
import TauCeti.KnotTheory.PDCode.Oriented.DisjointUnion
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Circle.Basic
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.One.Basic
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Two.Basic
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Two.Circles
import TauCeti.KnotTheory.PDCode.RotateCrossing

/-!
# Racks, Quandles, Colorings, and Reidemeister I--II Boltzmann Invariance

Canonical rack and quandle instances (conjugation with `conjugation_act_eq` and
`conjugation_invAct_eq`, Takasaki dihedral, affine Alexander), `QuandleColoring` /
`EdgeQuandleColoring` / `FoxColoring` equivalences, Alexander module correspondence,
Reidemeister I--II coloring bijections, CJKLS Boltzmann weights, coboundary invariance,
and Reidemeister I--II Boltzmann weight preservation under the standard Lean axioms.
-/

public section

open scoped Quandles
open LaurentPolynomial TauCeti TauCeti.OrientedPDCode TauCeti.PDCode

namespace KnotTheory.QuandleKauffmanSurface

/-! ### Racks, Quandles, and Canonical Instances -/
/-- Canonical rack typeclass alias reusing `Mathlib.Algebra.Quandle`. -/
abbrev RackStruct := _root_.Rack
/-- Canonical quandle typeclass alias reusing `Mathlib.Algebra.Quandle`. -/
abbrev QuandleStruct := _root_.Quandle
/-- Right-handed shelf action `x ▷ y := y ◃ x`. -/
@[expose] def rightAct {S : Type*} [Shelf S] (x y : S) : S := y ◃ x
/-- Scoped infix notation `x ▷ y` for the right-handed shelf action `y ◃ x`. -/
scoped[KnotTheory.QuandleKauffmanSurface] infixl:65 " ▷ " => rightAct
/-- Definitional unfolding of `rightAct`. -/
theorem rightAct_def {S : Type*} [Shelf S] (x y : S) : rightAct x y = y ◃ x := rfl
/-- Evaluation of `x ▷ y` as `y ◃ x`. -/
@[simp, grind =] theorem rightAct_apply {S : Type*} [Shelf S] (x y : S) : x ▷ y = y ◃ x := rfl
/-- Idempotency `x ▷ x = x` for any quandle. -/
theorem rightAct_fix {Q : Type*} [QuandleStruct Q] (x : Q) : x ▷ x = x := Quandle.fix
/-- Conjugation quandle instance on `Quandle.Conj G`. -/
@[instance_reducible] def conjugationQuandle (G : Type*) [Group G] :
    QuandleStruct (Quandle.Conj G) := inferInstance
/-- Forward action in `Quandle.Conj G` is left conjugation `x * y * x⁻¹`. -/
theorem conjugation_act_eq {G : Type*} [Group G] (x y : Quandle.Conj G) :
    x ◃ y = ((x : G) * (y : G) * (x : G)⁻¹ : G) := Quandle.conj_act_eq_conj x y
/-- Inverse action in `Quandle.Conj G` is right conjugation `x⁻¹ * y * x`. -/
theorem conjugation_invAct_eq {G : Type*} [Group G] (x y : Quandle.Conj G) :
    x ◃⁻¹ y = ((x : G)⁻¹ * (y : G) * (x : G) : G) := Quandle.conj_invAct_eq x y
/-- Right-action notation `x ▷ y` in `Quandle.Conj G` equals `y * x * y⁻¹`. -/
@[grind =] theorem conjugation_rightAct_eq {G : Type*} [Group G] (x y : Quandle.Conj G) :
    x ▷ y = ((y : G) * (x : G) * (y : G)⁻¹ : G) := Quandle.conj_act_eq_conj y x
/-- Takasaki dihedral quandle instance on `Quandle.Dihedral n`. -/
@[instance_reducible] def dihedralTakasakiQuandle (n : ℕ) :
    QuandleStruct (Quandle.Dihedral n) := inferInstance
/-- Forward action in `Quandle.Dihedral n` is `2 * x - y` in `ZMod n`. -/
theorem dihedral_act_eq {n : ℕ} (x y : Quandle.Dihedral n) :
    x ◃ y = Quandle.Dihedral.ofZMod (2 * x.toZMod - y.toZMod) :=
  Quandle.Dihedral.ext (Quandle.Dihedral.toZMod_act x y)
/-- Inverse action in `Quandle.Dihedral n` coincides with `2 * x - y`. -/
theorem dihedral_invAct_eq {n : ℕ} (x y : Quandle.Dihedral n) :
    x ◃⁻¹ y = Quandle.Dihedral.ofZMod (2 * x.toZMod - y.toZMod) :=
  Quandle.Dihedral.ext (Quandle.Dihedral.toZMod_invAct x y)
/-- Right-action notation `x ▷ y` in `Quandle.Dihedral n` is `2 * y - x`. -/
@[grind =] theorem dihedral_rightAct_eq {n : ℕ} (x y : Quandle.Dihedral n) :
    x ▷ y = Quandle.Dihedral.ofZMod (2 * y.toZMod - x.toZMod) := dihedral_act_eq y x
/-- Affine Alexander quandle instance on `Quandle.Alexander R M t`. -/
@[instance_reducible] def alexanderModuleQuandle (R M : Type*) [Ring R] [AddCommGroup M]
    [Module R M] (t : Rˣ) : QuandleStruct (Quandle.Alexander R M t) := inferInstance
/-- Forward action in `Quandle.Alexander R M t` is `t • y + (1 - t) • x`. -/
theorem alexander_act_eq {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {t : Rˣ} (x y : Quandle.Alexander R M t) :
    x ◃ y = Quandle.Alexander.ofVal ((t : R) • y.val + (1 - (t : R)) • x.val) :=
  Quandle.Alexander.act_eq x y
/-- Inverse action in `Quandle.Alexander R M t` is `t⁻¹ • y + (1 - t⁻¹) • x`. -/
theorem alexander_invAct_eq {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {t : Rˣ} (x y : Quandle.Alexander R M t) :
    x ◃⁻¹ y = Quandle.Alexander.ofVal ((↑t⁻¹ : R) • y.val + (1 - (↑t⁻¹ : R)) • x.val) :=
  Quandle.Alexander.invAct_eq x y
/-- Right-action notation `x ▷ y` in `Quandle.Alexander R M t` is `t • x + (1 - t) • y`. -/
@[grind =] theorem alexander_rightAct_eq {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {t : Rˣ} (x y : Quandle.Alexander R M t) :
    x ▷ y = Quandle.Alexander.ofVal ((t : R) • x.val + (1 - (t : R)) • y.val) :=
  alexander_act_eq y x
/-- Distinguished unit `T 1 : ℤ[T;T⁻¹]ˣ`. -/
noncomputable def laurentTUnit : ℤ[T;T⁻¹]ˣ := (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit
/-- Underlying Laurent polynomial of `laurentTUnit` is `T 1`. -/
@[simp] theorem laurentTUnit_val : (laurentTUnit : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
/-- Inverse of `laurentTUnit` has underlying Laurent polynomial `T (-1)`. -/
@[simp] theorem laurentTUnit_inv_val : ((laurentTUnit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
  have h : laurentTUnit * (LaurentPolynomial.isUnit_T (R := ℤ) (-1)).unit = 1 := by
    ext; rw [Units.val_mul, laurentTUnit_val, IsUnit.unit_spec, ← T_add]; simp
  rw [inv_eq_of_mul_eq_one_right h, IsUnit.unit_spec]

/-! ### Quandle Colorings, Slot Operations, Edge Formulation, and Alexander/Fox Equivalences -/
section ColoringDef
/-- Unique incoming under-strand slot `q_i : Fin 4` at crossing `i : Fin n` of `D`. -/
@[expose] def underIncomingSlot {n : ℕ} (D : OrientedPDCode n) (i : Fin n) : Fin 4 :=
  if D.overPair i then if D.orientation (D.crossing i 0) then 2 else 0
  else if D.orientation (D.crossing i 1) then 3 else 1
/-- `underIncomingSlot D i` is an under-strand slot. -/
@[simp] theorem isOver_underIncomingSlot {n : ℕ} (D : OrientedPDCode n) (i : Fin n) :
    D.isOver i (underIncomingSlot D i) = false := by
  dsimp [underIncomingSlot]; cases hb : D.overPair i <;> split_ifs <;>
    first | contradiction | (rw [PDCode.isOver_def, hb]; decide)
/-- `underIncomingSlot D i` is oriented toward crossing `i` (`orientation = false`). -/
theorem orientation_underIncomingSlot {n : ℕ} (D : OrientedPDCode n) (i : Fin n) :
    D.orientation (D.crossing i (underIncomingSlot D i)) = false := by
  have h02 := D.orientation_crossing_of_add_two_eq i (s := 0) (t := 2) rfl
  have h13 := D.orientation_crossing_of_add_two_eq i (s := 1) (t := 3) rfl
  dsimp [underIncomingSlot]; cases D.overPair i <;> split_ifs <;> simp_all
/-- Uniqueness characterization of `underIncomingSlot D i` as the incoming under-slot. -/
theorem underIncomingSlot_eq_iff {n : ℕ} (D : OrientedPDCode n) (i : Fin n) (s : Fin 4) :
    underIncomingSlot D i = s ↔
      D.isOver i s = false ∧ D.orientation (D.crossing i s) = false := by
  refine ⟨fun h ↦ h ▸ ⟨isOver_underIncomingSlot D i, orientation_underIncomingSlot D i⟩, ?_⟩
  have h02 := D.orientation_crossing_of_add_two_eq i (s := 0) (t := 2) rfl
  have h13 := D.orientation_crossing_of_add_two_eq i (s := 1) (t := 3) rfl
  dsimp [underIncomingSlot]
  fin_cases s <;> cases hb : D.overPair i <;> simp_all [PDCode.isOver_def]
private lemma isOver_underIncomingSlot_add_one {n : ℕ} (D : OrientedPDCode n) (i : Fin n) :
    D.isOver i (underIncomingSlot D i + 1) = true := by
  dsimp [underIncomingSlot]; cases hb : D.overPair i <;> split_ifs <;>
    first | contradiction | (rw [PDCode.isOver_def, hb]; decide)
private lemma isOver_underIncomingSlot_add_two {n : ℕ} (D : OrientedPDCode n) (i : Fin n) :
    D.isOver i (underIncomingSlot D i + 2) = false := by
  dsimp [underIncomingSlot]; cases hb : D.overPair i <;> split_ifs <;>
    first | contradiction | (rw [PDCode.isOver_def, hb]; decide)
private lemma isOver_underIncomingSlot_add_three {n : ℕ} (D : OrientedPDCode n) (i : Fin n) :
    D.isOver i (underIncomingSlot D i + 3) = true := by
  dsimp [underIncomingSlot]; cases hb : D.overPair i <;> split_ifs <;>
    first | contradiction | (rw [PDCode.isOver_def, hb]; decide)
private lemma orientation_underIncomingSlot_add_two {n : ℕ} (D : OrientedPDCode n) (i : Fin n) :
    D.orientation (D.crossing i (underIncomingSlot D i + 2)) = true := by
  rw [D.orientation_crossing_of_add_two_eq i rfl, orientation_underIncomingSlot D i, Bool.not_false]
/-- Arcs (edges) of `D : PDCode n`, as the quotient of `Fin (4 * n)` by `D.edgePair`. -/
@[expose] def DiagramEdge {n : ℕ} (D : PDCode n) : Type :=
  Quotient (Equiv.Perm.SameCycle.setoid D.edgePair.val)
/-- The arc of `D : PDCode n` incident to half-edge `h : Fin (4 * n)`. -/
@[expose] def diagramEdge {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) : DiagramEdge D :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid D.edgePair.val) h
private lemma diagramEdge_edgePair {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) :
    diagramEdge D (D.edgePair.val h) = diagramEdge D h :=
  Quotient.sound ⟨1, by simp [D.edgePair.prop.involutive h]⟩
private lemma diagramEdge_eq_iff {n : ℕ} (D : PDCode n) (x y : Fin (4 * n)) :
    diagramEdge D x = diagramEdge D y ↔ x = y ∨ x = D.edgePair.val y :=
  Quotient.eq.trans (D.edgePair.prop.involutive.sameCycle_iff x y)
private lemma diagramEdge_surjective {n : ℕ} (D : PDCode n) :
    Function.Surjective (diagramEdge D) := Quotient.mk_surjective
/-- Directed crossing action of over-color `ov` on slot `s` of crossing `i` with value `u`. -/
@[expose] def crossingSlotAct {n : ℕ} (D : OrientedPDCode n) (Q : Type*) [RackStruct Q]
    (i : Fin n) (s : Fin 4) (ov u : Q) : Q :=
  if D.isOver i s then u
  else if D.crossingSign i = (if D.orientation (D.crossing i s) then -1 else 1) then ov ◃ u
  else ov ◃⁻¹ u
/-- Definitional unfolding of `crossingSlotAct`. -/
theorem crossingSlotAct_def {n : ℕ} (D : OrientedPDCode n) (Q : Type*) [RackStruct Q]
    (i : Fin n) (s : Fin 4) (ov u : Q) :
    crossingSlotAct D Q i s ov u = if D.isOver i s then u
      else if D.crossingSign i = (if D.orientation (D.crossing i s) then -1 else 1) then ov ◃ u
      else ov ◃⁻¹ u := rfl
/-- On an over-strand slot, `crossingSlotAct` is the identity `u`. -/
@[simp] theorem crossingSlotAct_of_isOver {n : ℕ} (D : OrientedPDCode n) (Q : Type*) [RackStruct Q]
    {i : Fin n} {s : Fin 4} (h : D.isOver i s = true) (ov u : Q) :
    crossingSlotAct D Q i s ov u = u := by simp [crossingSlotAct, h]
/-- At `underIncomingSlot D i`, `crossingSlotAct` applies `ov ◃ u` at `+1` and `ov ◃⁻¹ u`
at `-1`. -/
@[simp] theorem crossingSlotAct_underIncomingSlot {n : ℕ} (D : OrientedPDCode n) (Q : Type*)
    [RackStruct Q] (i : Fin n) (ov u : Q) :
    crossingSlotAct D Q i (underIncomingSlot D i) ov u =
      if D.crossingSign i = 1 then ov ◃ u else ov ◃⁻¹ u := by
  rw [crossingSlotAct_def, isOver_underIncomingSlot D i, orientation_underIncomingSlot D i]; simp
/-- Opposite slots `s + 2` and `s` have mutually inverse `crossingSlotAct` maps. -/
@[simp] theorem crossingSlotAct_add_two_cancel {n : ℕ} (D : OrientedPDCode n) (Q : Type*)
    [RackStruct Q] (i : Fin n) (s : Fin 4) (ov u : Q) :
    crossingSlotAct D Q i (s + 2) ov (crossingSlotAct D Q i s ov u) = u := by
  have ho : D.isOver i (s + 2) = D.isOver i s := by
    rw [← oppositeCrossingSlot_apply, isOver_oppositeCrossingSlot]
  simp only [crossingSlotAct, ho, D.orientation_crossing_of_add_two_eq i (s := s) (t := s + 2) rfl]
  cases D.isOver i s
  · rcases D.crossingSign_eq_one_or_neg_one i with hs | hs <;>
      cases D.orientation (D.crossing i s) <;> simp [hs]
  · rfl
/-- Over-strand and under-strand consistency at crossing `i` implies all four slot relations. -/
theorem crossingSlotAct_all_of_underIncoming {n : ℕ} (D : OrientedPDCode n) {Q : Type*}
    [RackStruct Q] (v : Fin (4 * n) → Q) (i : Fin n)
    (hover : v (D.crossing i (underIncomingSlot D i + 3)) =
      v (D.crossing i (underIncomingSlot D i + 1)))
    (hcross : v (D.crossing i (underIncomingSlot D i + 2)) =
      if D.crossingSign i = 1 then
        v (D.crossing i (underIncomingSlot D i + 1)) ◃ v (D.crossing i (underIncomingSlot D i))
      else v (D.crossing i (underIncomingSlot D i + 1)) ◃⁻¹
        v (D.crossing i (underIncomingSlot D i))) (s : Fin 4) :
    v (D.crossing i (s + 2)) =
      crossingSlotAct D Q i s (v (D.crossing i (s + 1))) (v (D.crossing i s)) := by
  obtain ⟨k, rfl⟩ : ∃ k : Fin 4, s = underIncomingSlot D i + k := ⟨_, (add_sub_cancel _ _).symm⟩
  have ho2 := orientation_underIncomingSlot_add_two D i
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, add_assoc]
  · simpa using hcross
  · rw [show (1 + 2 : Fin 4) = 3 from rfl, show (1 + 1 : Fin 4) = 2 from rfl,
      crossingSlotAct_of_isOver D Q (isOver_underIncomingSlot_add_one D i)]; exact hover
  · rw [show (2 + 2 : Fin 4) = 0 from rfl, add_zero, show (2 + 1 : Fin 4) = 3 from rfl, hover,
      crossingSlotAct_def, isOver_underIncomingSlot_add_two D i, ho2]
    rcases D.crossingSign_eq_one_or_neg_one i with hs | hs <;>
      simp [hs] at hcross ⊢ <;> simp [hcross]
  · rw [show (3 + 2 : Fin 4) = 1 from rfl, show (3 + 1 : Fin 4) = 0 from rfl,
      crossingSlotAct_of_isOver D Q (isOver_underIncomingSlot_add_three D i)]; exact hover.symm
/-- A quandle coloring of an oriented PD-code `D : OrientedPDCode n` by a rack/quandle `Q`. -/
@[ext] structure QuandleColoring {n : ℕ} (D : OrientedPDCode n) (Q : Type*) [RackStruct Q] where
  /-- Color on each half-edge. -/ halfEdgeColor : Fin (4 * n) → Q
  /-- Color on each circle. -/ circleColor : Fin D.crossinglessComponentCount → Q
  /-- Paired half-edges match. -/ edgePair_eq : ∀ h, halfEdgeColor (D.edgePair.val h) =
    halfEdgeColor h
  /-- Over-strand slots match. -/ over_eq : ∀ i : Fin n,
    halfEdgeColor (D.crossing i (underIncomingSlot D i + 3)) =
      halfEdgeColor (D.crossing i (underIncomingSlot D i + 1))
  /-- Under-strand colors transform by `ov ◃ u` at `+1` crossings and `ov ◃⁻¹ u` at `-1`. -/
  crossing_eq : ∀ i : Fin n, halfEdgeColor (D.crossing i (underIncomingSlot D i + 2)) =
    if D.crossingSign i = 1 then halfEdgeColor (D.crossing i (underIncomingSlot D i + 1)) ◃
      halfEdgeColor (D.crossing i (underIncomingSlot D i))
    else halfEdgeColor (D.crossing i (underIncomingSlot D i + 1)) ◃⁻¹
      halfEdgeColor (D.crossing i (underIncomingSlot D i))
namespace QuandleColoring
section API
variable {n : ℕ} {D : OrientedPDCode n} {Q : Type*} [RackStruct Q]
/-- Over-strand color at crossing `i`. -/
@[expose] def overColor (c : QuandleColoring D Q) (i : Fin n) : Q :=
  c.halfEdgeColor (D.crossing i (underIncomingSlot D i + 1))
/-- Definitional unfolding of `overColor`. -/
theorem overColor_def (c : QuandleColoring D Q) (i : Fin n) :
    c.overColor i = c.halfEdgeColor (D.crossing i (underIncomingSlot D i + 1)) := rfl
/-- Incoming under-strand color at crossing `i`. -/
@[expose] def underInColor (c : QuandleColoring D Q) (i : Fin n) : Q :=
  c.halfEdgeColor (D.crossing i (underIncomingSlot D i))
/-- Definitional unfolding of `underInColor`. -/
theorem underInColor_def (c : QuandleColoring D Q) (i : Fin n) :
    c.underInColor i = c.halfEdgeColor (D.crossing i (underIncomingSlot D i)) := rfl
/-- Outgoing under-strand color at crossing `i`. -/
@[expose] def underOutColor (c : QuandleColoring D Q) (i : Fin n) : Q :=
  c.halfEdgeColor (D.crossing i (underIncomingSlot D i + 2))
/-- Definitional unfolding of `underOutColor`. -/
theorem underOutColor_def (c : QuandleColoring D Q) (i : Fin n) :
    c.underOutColor i = c.halfEdgeColor (D.crossing i (underIncomingSlot D i + 2)) := rfl
/-- Canonical pre-action under-strand color at crossing `i`. -/
@[expose] def canonicalUnderColor (c : QuandleColoring D Q) (i : Fin n) : Q :=
  if D.crossingSign i = 1 then c.underInColor i else c.underOutColor i
/-- Definitional unfolding of `canonicalUnderColor`. -/
theorem canonicalUnderColor_def (c : QuandleColoring D Q) (i : Fin n) :
    c.canonicalUnderColor i =
      if D.crossingSign i = 1 then c.underInColor i else c.underOutColor i := rfl
/-- `overColor i ◃ canonicalUnderColor i` evaluates to the opposite under-strand color. -/
theorem act_canonicalUnderColor (c : QuandleColoring D Q) (i : Fin n) :
    c.overColor i ◃ c.canonicalUnderColor i =
      if D.crossingSign i = 1 then c.underOutColor i else c.underInColor i := by
  simp only [overColor, canonicalUnderColor, underInColor, underOutColor]
  have hc := c.crossing_eq i; split_ifs with h <;> simp [h] at hc ⊢ <;> simp [hc]
/-- Every slot `s` of crossing `i` satisfies the `crossingSlotAct` relation. -/
theorem slot_eq (c : QuandleColoring D Q) (i : Fin n) (s : Fin 4) :
    c.halfEdgeColor (D.crossing i (s + 2)) = crossingSlotAct D Q i s
      (c.halfEdgeColor (D.crossing i (s + 1))) (c.halfEdgeColor (D.crossing i s)) :=
  crossingSlotAct_all_of_underIncoming D c.halfEdgeColor i (c.over_eq i) (c.crossing_eq i) s
/-- On any over-strand slot `s`, the opposite slot `s + 2` has the same color. -/
theorem of_isOver (c : QuandleColoring D Q) {i : Fin n} {s : Fin 4} (h : D.isOver i s = true) :
    c.halfEdgeColor (D.crossing i (s + 2)) = c.halfEdgeColor (D.crossing i s) := by
  simpa [crossingSlotAct_of_isOver D Q h] using c.slot_eq i s
/-- Construct a `QuandleColoring D Q` from all four `crossingSlotAct` relations. -/
@[expose] def mkOfZeroOne (v : Fin (4 * n) → Q) (w : Fin D.crossinglessComponentCount → Q)
    (harc : ∀ h, v (D.edgePair.val h) = v h) (hslot : ∀ i s, v (D.crossing i (s + 2)) =
      crossingSlotAct D Q i s (v (D.crossing i (s + 1))) (v (D.crossing i s))) :
    QuandleColoring D Q where
  halfEdgeColor := v; circleColor := w; edgePair_eq := harc
  over_eq i := by
    have h := hslot i (underIncomingSlot D i + 1)
    rwa [crossingSlotAct_of_isOver D Q (isOver_underIncomingSlot_add_one D i),
      add_assoc, show (1 + 2 : Fin 4) = 3 from rfl] at h
  crossing_eq i := by
    have h := hslot i (underIncomingSlot D i); rwa [crossingSlotAct_underIncomingSlot] at h
/-- Evaluation of `mkOfZeroOne` on half-edges. -/
@[simp] theorem mkOfZeroOne_halfEdgeColor (v : Fin (4 * n) → Q)
    (w : Fin D.crossinglessComponentCount → Q) (harc : ∀ h, v (D.edgePair.val h) = v h)
    (hslot : ∀ i s, v (D.crossing i (s + 2)) =
      crossingSlotAct D Q i s (v (D.crossing i (s + 1))) (v (D.crossing i s)))
    (h : Fin (4 * n)) :
    (mkOfZeroOne v w harc hslot).halfEdgeColor h = v h := rfl
end API
/-- Equivalence with the subtype of pairs satisfying the coloring axioms. -/
def equivSubtype {n : ℕ} (D : OrientedPDCode n) (Q : Type*) [RackStruct Q] :
    QuandleColoring D Q ≃ { p : (Fin (4 * n) → Q) × (Fin D.crossinglessComponentCount → Q) //
      (∀ h : Fin (4 * n), p.1 (D.edgePair.val h) = p.1 h) ∧
      (∀ i : Fin n, p.1 (D.crossing i (underIncomingSlot D i + 3)) =
        p.1 (D.crossing i (underIncomingSlot D i + 1))) ∧
      (∀ i : Fin n, p.1 (D.crossing i (underIncomingSlot D i + 2)) = if D.crossingSign i = 1 then
        p.1 (D.crossing i (underIncomingSlot D i + 1)) ◃ p.1 (D.crossing i (underIncomingSlot D i))
      else p.1 (D.crossing i (underIncomingSlot D i + 1)) ◃⁻¹
        p.1 (D.crossing i (underIncomingSlot D i))) } where
  toFun c := ⟨(c.halfEdgeColor, c.circleColor), c.edgePair_eq, c.over_eq, c.crossing_eq⟩
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl; right_inv _ := rfl
/-- `DecidableEq` on `QuandleColoring D Q` whenever `Q` has decidable equality. -/
instance instDecidableEq {n : ℕ} {D : OrientedPDCode n} {Q : Type*} [RackStruct Q]
    [DecidableEq Q] : DecidableEq (QuandleColoring D Q) := (equivSubtype D Q).decidableEq
/-- `Fintype` on `QuandleColoring D Q` whenever `Q` is finite with decidable equality. -/
noncomputable instance instFintype {n : ℕ} {D : OrientedPDCode n} {Q : Type*} [RackStruct Q]
    [Fintype Q] [DecidableEq Q] : Fintype (QuandleColoring D Q) :=
  Fintype.ofEquiv _ (equivSubtype D Q).symm
section MapAPI
variable {n : ℕ} {D : OrientedPDCode n}
/-- Functorial pushforward of a `QuandleColoring` along a shelf homomorphism `f : Q₁ →◃ Q₂`. -/
@[expose] def map {Q₁ Q₂ : Type*} [RackStruct Q₁] [RackStruct Q₂] (f : Q₁ →◃ Q₂)
    (c : QuandleColoring D Q₁) : QuandleColoring D Q₂ where
  halfEdgeColor h := f (c.halfEdgeColor h); circleColor j := f (c.circleColor j)
  edgePair_eq h := congrArg f (c.edgePair_eq h); over_eq i := congrArg f (c.over_eq i)
  crossing_eq i := by
    have hc := congrArg f (c.crossing_eq i); split_ifs with hs <;> simp [hs] at hc ⊢ <;> simp [hc]
/-- Evaluation of `QuandleColoring.map f c` on half-edges. -/
@[simp, grind =] theorem map_halfEdgeColor {Q₁ Q₂ : Type*} [RackStruct Q₁] [RackStruct Q₂]
    (f : Q₁ →◃ Q₂) (c : QuandleColoring D Q₁) (h : Fin (4 * n)) :
    (c.map f).halfEdgeColor h = f (c.halfEdgeColor h) := rfl
/-- Evaluation of `QuandleColoring.map f c` on crossing-free circles. -/
@[simp, grind =] theorem map_circleColor {Q₁ Q₂ : Type*} [RackStruct Q₁] [RackStruct Q₂]
    (f : Q₁ →◃ Q₂) (c : QuandleColoring D Q₁) (j : Fin D.crossinglessComponentCount) :
    (c.map f).circleColor j = f (c.circleColor j) := rfl
/-- Shelf isomorphism `e : Q₁ ≃◃ Q₂` induces a bijection on quandle colorings. -/
def mapEquiv {Q₁ Q₂ : Type*} [RackStruct Q₁] [RackStruct Q₂] (e : Q₁ ≃◃ Q₂) :
    QuandleColoring D Q₁ ≃ QuandleColoring D Q₂ where
  toFun := map e.toShelfHom; invFun := map e.symm.toShelfHom
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp
/-- Isomorphic quandles give equal coloring counts on every oriented PD-code. -/
theorem card_congr_shelfEquiv {Q₁ Q₂ : Type*} [RackStruct Q₁] [RackStruct Q₂]
    [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂] (e : Q₁ ≃◃ Q₂) :
    Fintype.card (QuandleColoring D Q₁) = Fintype.card (QuandleColoring D Q₂) :=
  Fintype.card_congr (mapEquiv e)
end MapAPI
end QuandleColoring
/-- Arc-based quandle coloring on `DiagramEdge D.toPDCode` and crossing-free circles. -/
@[ext] structure EdgeQuandleColoring {n : ℕ} (D : OrientedPDCode n) (Q : Type*) [RackStruct Q] where
  /-- Color on each arc. -/ edgeColor : DiagramEdge D.toPDCode → Q
  /-- Color on each circle. -/ circleColor : Fin D.crossinglessComponentCount → Q
  /-- Over-strand slots match. -/ over_eq : ∀ i : Fin n,
    edgeColor (diagramEdge D.toPDCode (D.crossing i (underIncomingSlot D i + 3))) =
      edgeColor (diagramEdge D.toPDCode (D.crossing i (underIncomingSlot D i + 1)))
  /-- Under-strand colors transform by `ov ◃ u` at `+1` crossings and `ov ◃⁻¹ u` at `-1`. -/
  crossing_eq : ∀ i : Fin n,
    edgeColor (diagramEdge D.toPDCode (D.crossing i (underIncomingSlot D i + 2))) =
      if D.crossingSign i = 1 then
        edgeColor (diagramEdge D.toPDCode (D.crossing i (underIncomingSlot D i + 1))) ◃
          edgeColor (diagramEdge D.toPDCode (D.crossing i (underIncomingSlot D i)))
      else edgeColor (diagramEdge D.toPDCode (D.crossing i (underIncomingSlot D i + 1))) ◃⁻¹
        edgeColor (diagramEdge D.toPDCode (D.crossing i (underIncomingSlot D i)))
/-- Equivalence between half-edge `QuandleColoring` and arc-based `EdgeQuandleColoring`. -/
def quandleColoringEquivEdge {n : ℕ} (D : OrientedPDCode n) (Q : Type*) [RackStruct Q] :
    QuandleColoring D Q ≃ EdgeQuandleColoring D Q where
  toFun c := ⟨Quotient.lift c.halfEdgeColor fun a b hab ↦ (diagramEdge_eq_iff D.toPDCode a b).mp
      (Quotient.sound hab) |>.elim (fun h ↦ h ▸ rfl) (fun h ↦ h ▸ c.edgePair_eq b),
    c.circleColor, c.over_eq, c.crossing_eq⟩
  invFun e := ⟨fun h ↦ e.edgeColor (diagramEdge D.toPDCode h), e.circleColor,
    fun h ↦ by rw [diagramEdge_edgePair], e.over_eq, e.crossing_eq⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by
    ext x <;> first | (obtain ⟨_, rfl⟩ := diagramEdge_surjective D.toPDCode x; rfl) | rfl
/-- Unoriented Fox `m`-coloring of a `PDCode n`: `2 * c(over) = c(under₁) + c(under₂)`. -/
@[ext] structure FoxColoring {n : ℕ} (D : PDCode n) (m : ℕ) where
  /-- Color on each half-edge. -/ halfEdgeColor : Fin (4 * n) → ZMod m
  /-- Color on each circle. -/ circleColor : Fin D.crossinglessComponentCount → ZMod m
  /-- Paired half-edges match. -/ edgePair_eq : ∀ h, halfEdgeColor (D.edgePair.val h) =
    halfEdgeColor h
  /-- Over-strand slots match. -/ over_eq : ∀ i : Fin n, if D.overPair i then
    halfEdgeColor (D.crossing i 3) = halfEdgeColor (D.crossing i 1)
    else halfEdgeColor (D.crossing i 2) = halfEdgeColor (D.crossing i 0)
  /-- Fox `m`-coloring equation `2 * over = under₁ + under₂` at each crossing. -/
  fox_eq : ∀ i : Fin n, if D.overPair i then 2 * halfEdgeColor (D.crossing i 1) =
    halfEdgeColor (D.crossing i 0) + halfEdgeColor (D.crossing i 2)
    else 2 * halfEdgeColor (D.crossing i 0) =
      halfEdgeColor (D.crossing i 1) + halfEdgeColor (D.crossing i 3)
private lemma underIncomingSlot_cases {n : ℕ} (D : OrientedPDCode n) (i : Fin n) :
    (D.overPair i = false ∧ underIncomingSlot D i = 3) ∨
    (D.overPair i = false ∧ underIncomingSlot D i = 1) ∨
    (D.overPair i = true ∧ underIncomingSlot D i = 2) ∨
    (D.overPair i = true ∧ underIncomingSlot D i = 0) := by
  have h02 := D.orientation_crossing_of_add_two_eq i (s := 0) (t := 2) rfl
  have h13 := D.orientation_crossing_of_add_two_eq i (s := 1) (t := 3) rfl
  have mk (s : Fin 4) (h : D.isOver i s = false) (ho : D.orientation (D.crossing i s) = false) :=
    (underIncomingSlot_eq_iff D i s).mpr ⟨h, ho⟩
  cases hb : D.overPair i <;>
    [cases ho : D.orientation (D.crossing i 1); cases ho : D.orientation (D.crossing i 0)]
  · exact .inr (.inl ⟨rfl, mk 1 (by simp [isOver_def, hb]) ho⟩)
  · exact .inl ⟨rfl, mk 3 (by simp [isOver_def, hb]) (by rw [h13, ho]; rfl)⟩
  · exact .inr (.inr (.inr ⟨rfl, mk 0 (by simp [isOver_def, hb]) ho⟩))
  · exact .inr (.inr (.inl ⟨rfl, mk 2 (by simp [isOver_def, hb]) (by rw [h02, ho]; rfl)⟩))
private lemma fox_eq_iff {n m : ℕ} (D : OrientedPDCode n) (v : Fin (4 * n) → ZMod m) (i : Fin n) :
    ((if D.overPair i then v (D.crossing i 3) = v (D.crossing i 1)
      else v (D.crossing i 2) = v (D.crossing i 0)) ∧
     (if D.overPair i then 2 * v (D.crossing i 1) = v (D.crossing i 0) + v (D.crossing i 2)
      else 2 * v (D.crossing i 0) = v (D.crossing i 1) + v (D.crossing i 3))) ↔
    v (D.crossing i (underIncomingSlot D i + 3)) = v (D.crossing i (underIncomingSlot D i + 1)) ∧
    v (D.crossing i (underIncomingSlot D i + 2)) =
      2 * v (D.crossing i (underIncomingSlot D i + 1)) -
        v (D.crossing i (underIncomingSlot D i)) := by
  rcases underIncomingSlot_cases D i with ⟨hb, hq⟩ | ⟨hb, hq⟩ | ⟨hb, hq⟩ | ⟨hb, hq⟩ <;>
    simp only [hb, hq, Bool.false_eq_true, ↓reduceIte, Fin.reduceAdd, zero_add] <;>
    exact ⟨fun ⟨o, f⟩ ↦ ⟨by first | exact o | exact o.symm,
      by first | linear_combination -f | (rw [o]; linear_combination -f)⟩,
      fun ⟨o, f⟩ ↦ ⟨by first | exact o | exact o.symm,
        by first | linear_combination -f | (rw [o]; linear_combination -f)⟩⟩
/-- Canonical equivalence between `FoxColoring D.toPDCode m` and dihedral quandle colorings. -/
def foxColoringEquivDihedral {n : ℕ} (D : OrientedPDCode n) (m : ℕ) :
    FoxColoring D.toPDCode m ≃ QuandleColoring D (Quandle.Dihedral m) where
  toFun f :=
    have h (i) := (fox_eq_iff D f.halfEdgeColor i).mp ⟨f.over_eq i, f.fox_eq i⟩
    ⟨fun x ↦ .ofZMod (f.halfEdgeColor x), fun j ↦ .ofZMod (f.circleColor j),
      fun x ↦ congrArg _ (f.edgePair_eq x), fun i ↦ congrArg _ (h i).1,
      fun i ↦ by split_ifs <;> simp only [dihedral_act_eq, dihedral_invAct_eq,
        Quandle.Dihedral.toZMod_ofZMod] <;> exact congrArg _ (h i).2⟩
  invFun c :=
    have h (i) := (fox_eq_iff D (fun x ↦ (c.halfEdgeColor x).toZMod) i).mpr
      ⟨congrArg Quandle.Dihedral.toZMod (c.over_eq i), by
        have hc := congrArg Quandle.Dihedral.toZMod (c.crossing_eq i)
        split_ifs at hc <;> simpa using hc⟩
    ⟨fun x ↦ (c.halfEdgeColor x).toZMod, fun j ↦ (c.circleColor j).toZMod,
      fun x ↦ congrArg _ (c.edgePair_eq x), fun i ↦ (h i).1, fun i ↦ (h i).2⟩
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp
/-- Evaluation of `foxColoringEquivDihedral` on half-edges. -/
@[simp] theorem foxColoringEquivDihedral_halfEdge {n : ℕ} (D : OrientedPDCode n) (m : ℕ)
    (f : FoxColoring D.toPDCode m) (h : Fin (4 * n)) :
    (foxColoringEquivDihedral D m f).halfEdgeColor h =
      Quandle.Dihedral.ofZMod (f.halfEdgeColor h) := by rfl
private lemma crossingSlotAct_alexander {n : ℕ} (D : OrientedPDCode n) (M : Type*)
    [AddCommGroup M] [Module ℤ[T;T⁻¹] M] (i : Fin n) (s : Fin 4)
    (ov u : Quandle.Alexander ℤ[T;T⁻¹] M laurentTUnit) :
    (crossingSlotAct D (Quandle.Alexander ℤ[T;T⁻¹] M laurentTUnit) i s ov u).val =
      D.alexanderWeight i s • u.val + (1 - D.alexanderWeight i s) • ov.val := by
  rw [crossingSlotAct_def, D.alexanderWeight_def]; cases D.isOver i s
  · rcases D.crossingSign_eq_one_or_neg_one i with hs | hs <;>
      cases D.orientation (D.crossing i s) <;> simp [hs]
  · simp
/-- Canonical equivalence between Alexander quandle colorings and `D.AlexanderModule →ₗ M`. -/
noncomputable def quandleColoringAlexanderEquiv {n : ℕ} (D : OrientedPDCode n) (M : Type*)
    [AddCommGroup M] [Module ℤ[T;T⁻¹] M] :
    QuandleColoring D (Quandle.Alexander ℤ[T;T⁻¹] M laurentTUnit) ≃
      (D.AlexanderModule →ₗ[ℤ[T;T⁻¹]] M) where
  toFun c := D.alexanderLift
    (Sum.elim (fun h ↦ (c.halfEdgeColor h).val) (fun j ↦ (c.circleColor j).val))
    (fun h ↦ by simp [c.edgePair_eq h]) fun i s ↦ by
      have hs := congrArg Quandle.Alexander.val (c.slot_eq i s)
      rwa [crossingSlotAct_alexander] at hs
  invFun f := QuandleColoring.mkOfZeroOne (fun h ↦ .ofVal (f (D.alexanderGenerator (.inl h))))
    (fun j ↦ .ofVal (f (D.alexanderGenerator (.inr j))))
    (fun h ↦ congrArg _ (by rw [D.alexanderGenerator_edgePair])) fun i s ↦ by
      apply Quandle.Alexander.ext; rw [crossingSlotAct_alexander]
      simpa only [map_add, map_smul] using congrArg f (D.alexanderGenerator_crossing_add_two i s)
  left_inv c := by ext h <;> exact D.alexanderLift_alexanderGenerator _ _ _ _
  right_inv f := by ext g; rcases g with h | j <;> simp [QuandleColoring.mkOfZeroOne]
end ColoringDef

/-! ### Reidemeister Invariance of Quandle Coloring Counts -/
section ReidemeisterColoring
private lemma slot_act_eq {n m : ℕ} {D₁ : OrientedPDCode n} {D₂ : OrientedPDCode m}
    {Q : Type*} [RackStruct Q] (c : QuandleColoring D₁ Q) (i₁ : Fin n) {i₂ : Fin m} {s : Fin 4}
    (d : Fin 4) {a₀ a₁ a₂ : Q} (hov : D₂.isOver i₂ s = D₁.isOver i₁ (s + d))
    (hsign : D₂.crossingSign i₂ = D₁.crossingSign i₁)
    (hor : D₂.orientation (D₂.crossing i₂ s) = D₁.orientation (D₁.crossing i₁ (s + d)))
    (ha2 : a₂ = c.halfEdgeColor (D₁.crossing i₁ (s + 2 + d)))
    (ha1 : a₁ = c.halfEdgeColor (D₁.crossing i₁ (s + 1 + d)))
    (ha0 : a₀ = c.halfEdgeColor (D₁.crossing i₁ (s + d))) :
    a₂ = crossingSlotAct D₂ Q i₂ s a₁ a₀ := by
  rw [crossingSlotAct_def, hov, hsign, hor, ← crossingSlotAct_def, ha2, ha1, ha0,
    show s + 2 + d = s + d + 2 by abel, show s + 1 + d = s + d + 1 by abel]
  exact c.slot_eq i₁ (s + d)
private lemma slot_act_eq₀ {n m : ℕ} {D₁ : OrientedPDCode n} {D₂ : OrientedPDCode m}
    {Q : Type*} [RackStruct Q] (c : QuandleColoring D₁ Q) (i₁ : Fin n) {i₂ : Fin m} {s : Fin 4}
    {a₀ a₁ a₂ : Q} (hov : D₂.isOver i₂ s = D₁.isOver i₁ s)
    (hsign : D₂.crossingSign i₂ = D₁.crossingSign i₁)
    (hor : D₂.orientation (D₂.crossing i₂ s) = D₁.orientation (D₁.crossing i₁ s))
    (ha2 : a₂ = c.halfEdgeColor (D₁.crossing i₁ (s + 2)))
    (ha1 : a₁ = c.halfEdgeColor (D₁.crossing i₁ (s + 1)))
    (ha0 : a₀ = c.halfEdgeColor (D₁.crossing i₁ s)) : a₂ = crossingSlotAct D₂ Q i₂ s a₁ a₀ :=
  slot_act_eq c i₁ 0 (by simpa using hov) hsign (by simpa using hor)
    (by simpa using ha2) (by simpa using ha1) (by simpa using ha0)
private lemma quandle_crossingSlotAct_diag {m : ℕ} (D : OrientedPDCode m) {Q : Type*}
    [QuandleStruct Q] (i : Fin m) (s : Fin 4) (x : Q) : x = crossingSlotAct D Q i s x x := by
  rw [crossingSlotAct_def]; cases D.isOver i s <;> [split_ifs <;> simp; rfl]
private lemma succ_old_slot_eq {n : ℕ} {D₁ : OrientedPDCode n} {D₂ : OrientedPDCode (n + 1)}
    {Q : Type*} [RackStruct Q] (c : QuandleColoring D₁ Q) (x₀ : Q) (i : Fin n) (s : Fin 4)
    (hov : D₂.isOver i.castSucc s = D₁.isOver i s := by simp [isOver_def])
    (hsign : D₂.crossingSign i.castSucc = D₁.crossingSign i := by simp)
    (hcr : ∀ t, D₂.crossing i.castSucc t = halfEdgeSuccEquiv n (.inl (D₁.crossing i t)) := by
      intro _; simp [PDCode.crossing_apply])
    (hor : D₂.orientation (D₂.crossing i.castSucc s) = D₁.orientation (D₁.crossing i s) := by
      simp [PDCode.crossing_apply]) :
    let v := fun z ↦ Sum.elim c.halfEdgeColor (fun _ ↦ x₀) ((halfEdgeSuccEquiv n).symm z)
    v (D₂.crossing i.castSucc (s + 2)) = crossingSlotAct D₂ Q i.castSucc s
      (v (D₂.crossing i.castSucc (s + 1))) (v (D₂.crossing i.castSucc s)) := by
  refine slot_act_eq₀ c i hov hsign hor ?_ ?_ ?_ <;>
    simp only [hcr, Equiv.symm_apply_apply, Sum.elim_inl]
/-- Relabelling a diagram gives an explicit equivalence of quandle colorings. -/
def quandleColoringRelabelEquiv {n m : ℕ} (D : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (Q : Type*) [RackStruct Q] :
    QuandleColoring (D.relabel half cross) Q ≃ QuandleColoring D Q where
  toFun c := QuandleColoring.mkOfZeroOne (fun h ↦ c.halfEdgeColor (half h))
    (fun j ↦ c.circleColor (Fin.cast (by simp) j)) (fun h ↦ by
      simpa [relabel_edgePair, PerfectMatching.congr_val_apply] using c.edgePair_eq (half h))
    (fun i _ ↦ slot_act_eq₀ c (cross i) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
  invFun c := QuandleColoring.mkOfZeroOne (fun h ↦ c.halfEdgeColor (half.symm h))
    (fun j ↦ c.circleColor (Fin.cast (by simp) j)) (fun h ↦ by
      simpa [relabel_edgePair, PerfectMatching.congr_val_apply] using c.edgePair_eq (half.symm h))
    (fun i _ ↦ slot_act_eq₀ c (cross.symm i) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp))
  left_inv _ := by ext <;> simp [QuandleColoring.mkOfZeroOne]
  right_inv _ := by ext <;> simp [QuandleColoring.mkOfZeroOne]
/-- Evaluation of `quandleColoringRelabelEquiv` on half-edges. -/
@[simp] theorem quandleColoringRelabelEquiv_halfEdge {n m : ℕ} (D : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (Q : Type*) [RackStruct Q]
    (c : QuandleColoring (D.relabel half cross) Q) (h : Fin (4 * n)) :
    (quandleColoringRelabelEquiv D half cross Q c).halfEdgeColor h = c.halfEdgeColor (half h) := by
  simp [quandleColoringRelabelEquiv, QuandleColoring.mkOfZeroOne]
/-- Rotating a crossing induces an explicit equivalence of quandle colorings. -/
def quandleColoringRotateCrossingEquiv {n : ℕ} (D : OrientedPDCode n) (i : Fin n)
    (Q : Type*) [RackStruct Q] : QuandleColoring (D.rotateCrossing i) Q ≃ QuandleColoring D Q where
  toFun c := QuandleColoring.mkOfZeroOne c.halfEdgeColor
    (fun j ↦ c.circleColor (Fin.cast (by simp) j))
    (fun h ↦ by simpa [rotateCrossing_edgePair] using c.edgePair_eq h) fun j s ↦ by
      by_cases hj : j = i
      · subst hj; refine slot_act_eq c j 3 (by fin_cases s <;> simp [isOver_def]) (by simp)
          ?_ ?_ ?_ ?_ <;> simp [PDCode.crossing_apply, add_assoc]
      · refine slot_act_eq₀ c j (by simp [isOver_def, hj]) (by simp)
          (by simp [PDCode.crossing_apply, hj]) ?_ ?_ ?_ <;> simp [PDCode.crossing_apply, hj]
  invFun c := QuandleColoring.mkOfZeroOne c.halfEdgeColor
    (fun j ↦ c.circleColor (Fin.cast (by simp) j))
    (fun h ↦ by simpa [rotateCrossing_edgePair] using c.edgePair_eq h) fun j s ↦ by
      by_cases hj : j = i
      · subst hj; refine slot_act_eq c j 1 (by fin_cases s <;> simp [isOver_def]) (by simp)
          ?_ ?_ ?_ ?_ <;> simp [PDCode.crossing_apply, add_assoc]
      · refine slot_act_eq₀ c j (by simp [isOver_def, hj]) (by simp)
          (by simp [PDCode.crossing_apply, hj]) ?_ ?_ ?_ <;> simp [PDCode.crossing_apply, hj]
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl
/-- Evaluation of `quandleColoringRotateCrossingEquiv` on half-edges. -/
@[simp] theorem quandleColoringRotateCrossingEquiv_halfEdge {n : ℕ} (D : OrientedPDCode n)
    (i : Fin n) (Q : Type*) [RackStruct Q]
    (c : QuandleColoring (D.rotateCrossing i) Q) (h : Fin (4 * n)) :
    (quandleColoringRotateCrossingEquiv D i Q c).halfEdgeColor h = c.halfEdgeColor h := by
  simp [quandleColoringRotateCrossingEquiv, QuandleColoring.mkOfZeroOne]
private lemma r1_kink_eq {n : ℕ} (D : OrientedPDCode n) (h : Fin (4 * n)) (b : Bool)
    {Q : Type*} [QuandleStruct Q] (c : QuandleColoring (D.reidemeisterOne h b) Q) :
    (∀ s : Fin 4, c.halfEdgeColor (halfEdgeSuccEquiv n (.inr s)) =
      c.halfEdgeColor (halfEdgeSuccEquiv n (.inl h))) ∧
    c.halfEdgeColor (halfEdgeSuccEquiv n (.inl (D.edgePair.val h))) =
      c.halfEdgeColor (halfEdgeSuccEquiv n (.inl h)) := by
  have eo {x y} (hp : (D.toPDCode.reidemeisterOne h b).edgePair.val x = y) :
      c.halfEdgeColor x = c.halfEdgeColor y := by
    have he := c.edgePair_eq x; rw [toPDCode_reidemeisterOne, hp] at he; exact he.symm
  have a0 := eo (reidemeisterOne_edgePair_inr_zero D.toPDCode h b)
  have a1 := eo (reidemeisterOne_edgePair_inr_one D.toPDCode h b)
  have a23 := eo (reidemeisterOne_edgePair_inr_two D.toPDCode h b)
  have r0 := c.slot_eq (Fin.last n) 0; have r1 := c.slot_eq (Fin.last n) 1
  simp only [crossingSlotAct_def, PDCode.crossing_apply, crossingSlotEquiv_succ_last,
    toPDCode_reidemeisterOne, reidemeisterOne_crossing_last, isOver_zero, isOver_one,
    reidemeisterOne_overPair_last, zero_add, show (0 + 1 : Fin 4) = 1 from rfl,
    show (1 + 2 : Fin 4) = 3 from rfl, show (1 + 1 : Fin 4) = 2 from rfl] at r0 r1
  have hm : c.halfEdgeColor (halfEdgeSuccEquiv n (.inr 2)) =
    c.halfEdgeColor (halfEdgeSuccEquiv n (.inr 0)) ∧
      c.halfEdgeColor (halfEdgeSuccEquiv n (.inr 1)) =
        c.halfEdgeColor (halfEdgeSuccEquiv n (.inr 0)) := by
    cases b <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at r0 r1
    · have h30 := a23.symm.trans r0; rw [r0, h30] at r1; refine ⟨r0, ?_⟩
      split_ifs at r1 <;> first | exact ((Rack.left_cancel _).mp (Quandle.fix.trans r1)).symm |
        exact ((Rack.left_cancel_inv _).mp (Quandle.fix_inv.trans r1)).symm
    · have h21 := a23.trans r1; rw [h21] at r0; refine ⟨h21.trans ?_, ?_⟩ <;> (split_ifs at r0 <;>
        first | exact (Rack.left_cancel _).mp (Quandle.fix.trans r0) |
          exact (Rack.left_cancel_inv _).mp (Quandle.fix_inv.trans r0))
  refine ⟨fun s ↦ ?_, a1.symm.trans (hm.2.trans a0)⟩
  fin_cases s <;>
    [exact a0; exact hm.2.trans a0; exact hm.1.trans a0; exact a23.symm.trans (hm.1.trans a0)]
/-- Reidemeister I move on an arc induces an explicit equivalence of quandle colorings. -/
def quandleColoringReidemeisterOneEquiv {n : ℕ} (D : OrientedPDCode n) (h : Fin (4 * n))
    (b : Bool) (Q : Type*) [QuandleStruct Q] :
    QuandleColoring (D.reidemeisterOne h b) Q ≃ QuandleColoring D Q where
  toFun c := QuandleColoring.mkOfZeroOne (fun y ↦ c.halfEdgeColor (halfEdgeSuccEquiv n (.inl y)))
    (fun j ↦ c.circleColor (Fin.cast (by simp) j)) (fun y ↦ by
      have hk := (r1_kink_eq D h b c).2
      by_cases hy : y = h; · subst hy; exact hk
      by_cases hy' : y = D.edgePair.val h; · subst hy'; rw [D.edgePair.apply_apply]; exact hk.symm
      have he := c.edgePair_eq (halfEdgeSuccEquiv n (.inl y))
      rwa [toPDCode_reidemeisterOne,
        reidemeisterOne_edgePair_inl_of_ne D.toPDCode h b hy hy'] at he)
    (fun i _ ↦ slot_act_eq₀ c i.castSucc (by simp [isOver_def]) (by simp)
      (by simp [PDCode.crossing_apply]) (by simp [PDCode.crossing_apply])
      (by simp [PDCode.crossing_apply]) (by simp [PDCode.crossing_apply]))
  invFun c := QuandleColoring.mkOfZeroOne
    (fun x ↦ Sum.elim c.halfEdgeColor (fun _ ↦ c.halfEdgeColor h)
      ((halfEdgeSuccEquiv n).symm x))
    (fun j ↦ c.circleColor (Fin.cast (by simp) j)) (fun x ↦ by
      obtain ⟨y | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective x
      · by_cases hy : y = h; · subst hy; simp [toPDCode_reidemeisterOne]
        by_cases hy' : y = D.edgePair.val h
        · subst hy'; simp [toPDCode_reidemeisterOne, c.edgePair_eq h]
        simp [toPDCode_reidemeisterOne, reidemeisterOne_edgePair_inl_of_ne D.toPDCode h b hy hy',
          c.edgePair_eq y]
      · rw [toPDCode_reidemeisterOne]; fin_cases s <;> simp [c.edgePair_eq h])
    (fun i s ↦ Fin.lastCases (by simpa [PDCode.crossing_apply] using
        quandle_crossingSlotAct_diag (D.reidemeisterOne h b) (Fin.last n) s (c.halfEdgeColor h))
      (fun i ↦ succ_old_slot_eq c (c.halfEdgeColor h) i s) i)
  left_inv c := by
    ext x
    · obtain ⟨y | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective x
      · simp [QuandleColoring.mkOfZeroOne]
      · simpa [QuandleColoring.mkOfZeroOne] using ((r1_kink_eq D h b c).1 s).symm
    · rfl
  right_inv _ := by
    ext <;> simp [QuandleColoring.mkOfZeroOne]
/-- Evaluation of `quandleColoringReidemeisterOneEquiv` on half-edges. -/
@[simp] theorem quandleColoringReidemeisterOneEquiv_halfEdge {n : ℕ} (D : OrientedPDCode n)
    (h : Fin (4 * n)) (b : Bool) (Q : Type*) [QuandleStruct Q]
    (c : QuandleColoring (D.reidemeisterOne h b) Q) (y : Fin (4 * n)) :
    (quandleColoringReidemeisterOneEquiv D h b Q c).halfEdgeColor y =
      c.halfEdgeColor (halfEdgeSuccEquiv n (.inl y)) := by
  simp [quandleColoringReidemeisterOneEquiv, QuandleColoring.mkOfZeroOne]
private lemma adjoinKink_kink_eq {n : ℕ} (D : OrientedPDCode n) (o b : Bool)
    {Q : Type*} [RackStruct Q] (c : QuandleColoring (D.adjoinKink o b) Q) (s : Fin 4) :
    c.halfEdgeColor (halfEdgeSuccEquiv n (.inr s)) =
      c.halfEdgeColor (halfEdgeSuccEquiv n (.inr 0)) := by
  have a01 : c.halfEdgeColor (halfEdgeSuccEquiv n (.inr 1)) =
    c.halfEdgeColor (halfEdgeSuccEquiv n (.inr 0)) := by
    simpa [toPDCode_adjoinKink,
      Equiv.swap_apply_def] using c.edgePair_eq (halfEdgeSuccEquiv n (.inr 0))
  have a23 : c.halfEdgeColor (halfEdgeSuccEquiv n (.inr 3)) =
    c.halfEdgeColor (halfEdgeSuccEquiv n (.inr 2)) := by
    simpa [toPDCode_adjoinKink,
      Equiv.swap_apply_def] using c.edgePair_eq (halfEdgeSuccEquiv n (.inr 2))
  have h20 : c.halfEdgeColor (halfEdgeSuccEquiv n (.inr 2)) =
    c.halfEdgeColor (halfEdgeSuccEquiv n (.inr 0)) := by
    cases b
    · simpa [PDCode.crossing_apply] using
        c.of_isOver (i := Fin.last n) (s := 0) (by simp [isOver_def])
    · have r1 := c.of_isOver (i := Fin.last n) (s := 1) (by simp [isOver_def])
      simp only [show (1 + 2 : Fin 4) = 3 from rfl, toPDCode_adjoinKink,
        adjoinKink_crossing_last] at r1
      exact a23.symm.trans (r1.trans a01)
  fin_cases s <;> [rfl; exact a01; exact h20; exact a23.trans h20]
/-- Reidemeister I move on a crossing-free circle induces an explicit equivalence of colorings. -/
def quandleColoringAdjoinKinkEquiv {n : ℕ} (D : OrientedPDCode n) (o b : Bool)
    (Q : Type*) [QuandleStruct Q] :
    QuandleColoring (D.adjoinKink o b) Q ≃ QuandleColoring (D.adjoinCircle o) Q where
  toFun c := QuandleColoring.mkOfZeroOne (fun y ↦ c.halfEdgeColor (halfEdgeSuccEquiv n (.inl y)))
    (fun j ↦ if hj : j.1 < D.crossinglessComponentCount then c.circleColor ⟨j.1, by simpa using hj⟩
      else c.halfEdgeColor (halfEdgeSuccEquiv n (.inr 0))) (fun y ↦ by
      have he := c.edgePair_eq (halfEdgeSuccEquiv n (.inl y))
      rwa [toPDCode_adjoinKink, adjoinKink_edgePair_inl, ← adjoinCircle_edgePair,
        ← toPDCode_adjoinCircle] at he)
    (fun i _ ↦ slot_act_eq₀ c i.castSucc (by simp [isOver_def]) (by simp)
      (by simp [PDCode.crossing_apply]) (by simp [PDCode.crossing_apply])
      (by simp [PDCode.crossing_apply]) (by simp [PDCode.crossing_apply]))
  invFun c :=
    let x₀ := c.circleColor ⟨D.crossinglessComponentCount, by simp⟩
    QuandleColoring.mkOfZeroOne
      (fun x ↦ Sum.elim c.halfEdgeColor (fun _ ↦ x₀) ((halfEdgeSuccEquiv n).symm x))
      (fun j ↦ c.circleColor ⟨j.1, by have := j.2; simp at this ⊢; omega⟩) (fun x ↦ by
        obtain ⟨y | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective x
        · have he := c.edgePair_eq y; rw [toPDCode_adjoinCircle, adjoinCircle_edgePair] at he
          simp [toPDCode_adjoinKink, he]
        · simp [toPDCode_adjoinKink])
      (fun i s ↦ Fin.lastCases (by simpa [PDCode.crossing_apply] using
          quandle_crossingSlotAct_diag (D.adjoinKink o b) (Fin.last n) s x₀)
        (fun i ↦ succ_old_slot_eq c x₀ i s) i)
  left_inv c := by
    ext x
    · obtain ⟨y | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective x
      · simp [QuandleColoring.mkOfZeroOne]
      · simpa [QuandleColoring.mkOfZeroOne] using (adjoinKink_kink_eq D o b c s).symm
    · have hx : x.1 < D.crossinglessComponentCount := by simpa using x.isLt
      simp [QuandleColoring.mkOfZeroOne, hx]
  right_inv c := by
    ext x
    · simp [QuandleColoring.mkOfZeroOne]
    · simp only [QuandleColoring.mkOfZeroOne, Equiv.symm_apply_apply, Sum.elim_inr]
      split_ifs with hx; · rfl
      exact congrArg c.circleColor (Fin.ext (by
        have hxlt : x.1 < D.crossinglessComponentCount + 1 := Nat.lt_of_lt_of_eq x.isLt (by simp)
        dsimp; omega))
/-- Evaluation of `quandleColoringAdjoinKinkEquiv` on half-edges. -/
@[simp] theorem quandleColoringAdjoinKinkEquiv_halfEdge {n : ℕ} (D : OrientedPDCode n)
    (o b : Bool) (Q : Type*) [QuandleStruct Q]
    (c : QuandleColoring (D.adjoinKink o b) Q) (y : Fin (4 * n)) :
    (quandleColoringAdjoinKinkEquiv D o b Q c).halfEdgeColor y =
      c.halfEdgeColor (halfEdgeSuccEquiv n (.inl y)) := by
  simp [quandleColoringAdjoinKinkEquiv, QuandleColoring.mkOfZeroOne]

/-! #### Reidemeister II moves (two arcs, circle-arc, two circles) -/
private def claspA {Q : Type*} [RackStruct Q] (b op oq : Bool) (x y : Q) : Fin 4 → Q :=
  ![x, y, if !b then x else if !oq then y ◃ x else y ◃⁻¹ x,
    if b then y else if op then x ◃ y else x ◃⁻¹ y]
private def claspB {Q : Type*} [RackStruct Q] (b op oq : Bool) (x y : Q) : Fin 4 → Q :=
  ![if b then y else if op then x ◃ y else x ◃⁻¹ y,
    if !b then x else if !oq then y ◃ x else y ◃⁻¹ x, y, x]
private lemma clasp_signs {m : ℕ} (D : OrientedPDCode m) (cA cB : Fin m) (b op oq : Bool)
    (hovA : D.overPair cA = b) (hovB : D.overPair cB = !b)
    (horA : ∀ s, D.orientation (D.crossing cA s) = ![!op, !oq, op, oq] s)
    (horB : ∀ s, D.orientation (D.crossing cB s) = ![!oq, !op, oq, op] s) :
    D.crossingSign cA = (if (op ^^ oq) = b then 1 else -1) ∧
      D.crossingSign cB = -(if (op ^^ oq) = b then 1 else -1) := by
  refine ⟨?_, ?_⟩ <;> rw [crossingSign_def]
  · rw [hovA, horA 0, horA 1]; cases op <;> cases oq <;> cases b <;> rfl
  · rw [hovB, horB 0, horB 1]; cases op <;> cases oq <;> cases b <;> rfl
private lemma clasp_slots_recover {m : ℕ} (D : OrientedPDCode m) (cA cB : Fin m)
    (b op oq : Bool) {Q : Type*} [RackStruct Q] (c : QuandleColoring D Q)
    (hovA : D.overPair cA = b) (hovB : D.overPair cB = !b)
    (horA : ∀ s, D.orientation (D.crossing cA s) = ![!op, !oq, op, oq] s)
    (horB : ∀ s, D.orientation (D.crossing cB s) = ![!oq, !op, oq, op] s)
    (hc03 : c.halfEdgeColor (D.crossing cB 0) = c.halfEdgeColor (D.crossing cA 3))
    (hc12 : c.halfEdgeColor (D.crossing cB 1) = c.halfEdgeColor (D.crossing cA 2)) :
    let x := c.halfEdgeColor (D.crossing cA 0); let y := c.halfEdgeColor (D.crossing cA 1)
    (c.halfEdgeColor (D.crossing cB 2) = y ∧ c.halfEdgeColor (D.crossing cB 3) = x) ∧
    (∀ s : Fin 4, c.halfEdgeColor (D.crossing cA s) = claspA b op oq x y s) ∧
    (∀ s : Fin 4, c.halfEdgeColor (D.crossing cB s) = claspB b op oq x y s) := by
  obtain ⟨hsA, hsB⟩ := clasp_signs D cA cB b op oq hovA hovB horA horB
  have rA0 := c.slot_eq cA 0; have rA1 := c.slot_eq cA 1
  have rB0 := c.slot_eq cB 0; have rB1 := c.slot_eq cB 1
  rw [crossingSlotAct_def] at rA0 rA1 rB0 rB1
  simp only [isOver_zero, isOver_one, hovA, hovB, hsA, hsB, horA, horB, zero_add,
    show (1 + 2 : Fin 4) = 3 from rfl, show (1 + 1 : Fin 4) = 2 from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Bool.not_not] at rA0 rA1 rB0 rB1
  set vA : Fin 4 → Q := fun s ↦ c.halfEdgeColor (D.crossing cA s)
  set vB : Fin 4 → Q := fun s ↦ c.halfEdgeColor (D.crossing cB s)
  have hm : vA 2 = claspA b op oq (vA 0) (vA 1) 2 ∧ vA 3 = claspA b op oq (vA 0) (vA 1) 3 ∧
      vB 2 = vA 1 ∧ vB 3 = vA 0 := by
    cases b <;> cases op <;> cases oq <;> simp_all [vA, vB, claspA]
  rcases hm with ⟨hA2, hA3, hB2, hB3⟩
  refine ⟨⟨hB2, hB3⟩, fun s ↦ ?_, fun s ↦ ?_⟩
  · fin_cases s <;> [rfl; rfl; exact hA2; exact hA3]
  · fin_cases s <;> [exact hc03.trans hA3; exact hc12.trans hA2; exact hB2; exact hB3]
private lemma clasp_slots_valid {m : ℕ} (D : OrientedPDCode m) (cA cB : Fin m)
    (b op oq : Bool) {Q : Type*} [RackStruct Q] (x y : Q) (v : Fin (4 * m) → Q)
    (hovA : D.overPair cA = b) (hovB : D.overPair cB = !b)
    (horA : ∀ s, D.orientation (D.crossing cA s) = ![!op, !oq, op, oq] s)
    (horB : ∀ s, D.orientation (D.crossing cB s) = ![!oq, !op, oq, op] s)
    (hvA : ∀ s : Fin 4, v (D.crossing cA s) = claspA b op oq x y s)
    (hvB : ∀ s : Fin 4, v (D.crossing cB s) = claspB b op oq x y s) :
    (∀ s : Fin 4, v (D.crossing cA (s + 2)) =
      crossingSlotAct D Q cA s (v (D.crossing cA (s + 1))) (v (D.crossing cA s))) ∧
    (∀ s : Fin 4, v (D.crossing cB (s + 2)) =
      crossingSlotAct D Q cB s (v (D.crossing cB (s + 1))) (v (D.crossing cB s))) := by
  obtain ⟨hsA, hsB⟩ := clasp_signs D cA cB b op oq hovA hovB horA horB
  refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩ <;> rw [crossingSlotAct_def]
  · rw [hvA, hvA, hvA, isOver_def, hovA, horA s, hsA]
    cases b <;> cases op <;> cases oq <;> fin_cases s <;> simp [claspA]
  · rw [hvB, hvB, hvB, isOver_def, hovB, horB s, hsB]
    cases b <;> cases op <;> cases oq <;> fin_cases s <;> simp [claspB]
private def claspHE (n : ℕ) : Fin (4 * n) ⊕ (Fin 2 × Fin 4) ≃ Fin (4 * (n + 2)) where
  toFun s := halfEdgeSuccEquiv (n + 1) (Sum.elim (fun y ↦ .inl (halfEdgeSuccEquiv n (.inl y)))
    (fun p ↦ if p.1 = 0 then .inl (halfEdgeSuccEquiv n (.inr p.2)) else .inr p.2) s)
  invFun z := match (halfEdgeSuccEquiv (n + 1)).symm z with
    | .inr s => .inr (1, s)
    | .inl x => match (halfEdgeSuccEquiv n).symm x with | .inl y => .inl y | .inr s => .inr (0, s)
  left_inv s := by
    rcases s with y | ⟨i, s⟩
    · simp
    · fin_cases i <;> simp
  right_inv z := by
    obtain ⟨x | s, rfl⟩ := (halfEdgeSuccEquiv (n + 1)).surjective z
    · obtain ⟨y | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective x <;> simp
    · simp
private abbrev twoCircleHE (n : ℕ) : Fin (4 * n) ⊕ (Fin 2 × Fin 4) ≃ Fin (4 * (n + 2)) :=
  (Equiv.sumCongr (Equiv.refl _) (crossingSlotEquiv 2)).trans (disjointUnionHalfEdgeEquiv n 2)
private lemma twoCircleHE_inl {n : ℕ} (h : Fin (4 * n)) :
    twoCircleHE n (.inl h) = disjointUnionHalfEdgeEquiv n 2 (.inl h) := rfl
private lemma twoCircleHE_inr {n : ℕ} (i : Fin 2) (s : Fin 4) :
    twoCircleHE n (.inr (i, s)) =
      disjointUnionHalfEdgeEquiv n 2 (.inr (crossingSlotEquiv 2 (i, s))) := rfl
private lemma adjoinCircle_crossing {n : ℕ} (D : OrientedPDCode n) (o : Bool) (i : Fin n)
    (s : Fin 4) :
    (D.adjoinCircle o).crossing i s = D.crossing i s := by
  simp [PDCode.crossing_apply, toPDCode_adjoinCircle, adjoinCircle_halfEdge]
private def claspLift {n : ℕ} {Q : Type*} [RackStruct Q]
    (e : Fin (4 * n) ⊕ (Fin 2 × Fin 4) ≃ Fin (4 * (n + 2))) (b op oq : Bool)
    (v : Fin (4 * n) → Q) (x₀ y₀ : Q) (z : Fin (4 * (n + 2))) : Q :=
  Sum.elim v (fun p ↦ if p.1 = 0 then claspA b op oq x₀ y₀ p.2 else claspB b op oq x₀ y₀ p.2)
    (e.symm z)
private def claspEquivCore {n : ℕ} (D₀ : OrientedPDCode n) (D' : OrientedPDCode (n + 2))
    {Q : Type*} [RackStruct Q] (e : Fin (4 * n) ⊕ (Fin 2 × Fin 4) ≃ Fin (4 * (n + 2)))
    (oldIdx : Fin n → Fin (n + 2)) (cA cB : Fin (n + 2)) (b op oq : Bool)
    (x₀ y₀ : (Fin (4 * n) → Q) → (Fin D₀.crossinglessComponentCount → Q) → Q)
    (wTo : (Fin (4 * (n + 2)) → Q) → (Fin D'.crossinglessComponentCount → Q) →
      Fin D₀.crossinglessComponentCount → Q)
    (wInv : (Fin D₀.crossinglessComponentCount → Q) → Fin D'.crossinglessComponentCount → Q)
    (heTo : ∀ c : QuandleColoring D' Q, ∀ y,
      c.halfEdgeColor (e (.inl (D₀.edgePair.val y))) = c.halfEdgeColor (e (.inl y)))
    (heInv : ∀ (c : QuandleColoring D₀ Q) z,
      let f := claspLift e b op oq c.halfEdgeColor (x₀ c.halfEdgeColor c.circleColor)
        (y₀ c.halfEdgeColor c.circleColor)
      f (D'.edgePair.val z) = f z)
    (hRec : ∀ c : QuandleColoring D' Q, let v := fun y ↦ c.halfEdgeColor (e (.inl y))
      (∀ s, c.halfEdgeColor (e (.inr (0, s))) =
        claspA b op oq (x₀ v (wTo c.halfEdgeColor c.circleColor))
          (y₀ v (wTo c.halfEdgeColor c.circleColor)) s) ∧
      (∀ s, c.halfEdgeColor (e (.inr (1, s))) =
        claspB b op oq (x₀ v (wTo c.halfEdgeColor c.circleColor))
          (y₀ v (wTo c.halfEdgeColor c.circleColor)) s))
    (hSplit : ∀ P : Fin (n + 2) → Prop, (∀ i, P (oldIdx i)) → P cA → P cB → ∀ k, P k)
    (hovOld : ∀ i, D'.overPair (oldIdx i) = D₀.overPair i)
    (hsignOld : ∀ i, D'.crossingSign (oldIdx i) = D₀.crossingSign i)
    (hcrOld : ∀ i s, D'.crossing (oldIdx i) s = e (.inl (D₀.crossing i s)))
    (horOld : ∀ i s, D'.orientation (D'.crossing (oldIdx i) s) = D₀.orientation (D₀.crossing i s))
    (hovA : D'.overPair cA = b) (hovB : D'.overPair cB = !b)
    (hA : ∀ s, D'.crossing cA s = e (.inr (0, s))) (hB : ∀ s, D'.crossing cB s = e (.inr (1, s)))
    (horA : ∀ s, D'.orientation (D'.crossing cA s) = ![!op, !oq, op, oq] s)
    (horB : ∀ s, D'.orientation (D'.crossing cB s) = ![!oq, !op, oq, op] s)
    (hwL : ∀ v w j, wInv (wTo v w) j = w j)
    (hwR : ∀ (c : QuandleColoring D₀ Q) j, wTo (claspLift e b op oq c.halfEdgeColor
      (x₀ c.halfEdgeColor c.circleColor) (y₀ c.halfEdgeColor c.circleColor))
      (wInv c.circleColor) j = c.circleColor j) :
    QuandleColoring D' Q ≃ QuandleColoring D₀ Q where
  toFun c := QuandleColoring.mkOfZeroOne (fun y ↦ c.halfEdgeColor (e (.inl y)))
    (wTo c.halfEdgeColor c.circleColor) (heTo c) fun i s ↦
    slot_act_eq₀ c (oldIdx i) (by simp [isOver_def, hovOld]) (hsignOld i).symm (horOld i s).symm
      (by rw [hcrOld]) (by rw [hcrOld]) (by rw [hcrOld])
  invFun c :=
    let x' := x₀ c.halfEdgeColor c.circleColor; let y' := y₀ c.halfEdgeColor c.circleColor
    let f := claspLift e b op oq c.halfEdgeColor x' y'
    QuandleColoring.mkOfZeroOne f (wInv c.circleColor) (heInv c) fun k s ↦ by
      have hsv := clasp_slots_valid D' cA cB b op oq x' y' f hovA hovB horA horB
        (fun t ↦ by rw [hA t]; simp [f, claspLift]) (fun t ↦ by rw [hB t]; simp [f, claspLift])
      refine hSplit (fun k ↦ f (D'.crossing k (s + 2)) =
        crossingSlotAct D' Q k s (f (D'.crossing k (s + 1))) (f (D'.crossing k s)))
        (fun i ↦ ?_) (hsv.1 s) (hsv.2 s) k
      rw [hcrOld, hcrOld, hcrOld]
      exact slot_act_eq₀ c i (by simp [isOver_def, hovOld]) (hsignOld i) (horOld i s)
        (by simp [f, claspLift]) (by simp [f, claspLift]) (by simp [f, claspLift])
  left_inv c := by
    obtain ⟨hA', hB'⟩ := hRec c; ext z
    · obtain ⟨y | ⟨i, s⟩, rfl⟩ := e.surjective z
      · simp [QuandleColoring.mkOfZeroOne, claspLift]
      · fin_cases i
        · simpa [QuandleColoring.mkOfZeroOne, claspLift] using (hA' s).symm
        · simpa [QuandleColoring.mkOfZeroOne, claspLift] using (hB' s).symm
    · exact hwL c.halfEdgeColor c.circleColor z
  right_inv c := by
    ext x
    · simp [QuandleColoring.mkOfZeroOne, claspLift]
    · exact hwR c x
private lemma clasp_last_split {n : ℕ} (P : Fin (n + 2) → Prop)
    (ho : ∀ i : Fin n, P i.castSucc.castSucc) (ha : P (Fin.last n).castSucc)
    (hb : P (Fin.last (n + 1))) (k : Fin (n + 2)) : P k :=
  Fin.lastCases hb (Fin.lastCases ha ho) k
private lemma insertClasp_recover {n : ℕ} (D : OrientedPDCode n) (p q : Fin (4 * n)) (b : Bool)
    (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) {Q : Type*} [RackStruct Q]
    (c : QuandleColoring (D.insertClasp p q b hqp hqe) Q) :
    let x := c.halfEdgeColor (claspHE n (.inl p))
    let y := c.halfEdgeColor (claspHE n (.inl q))
    (x = c.halfEdgeColor (claspHE n (.inl (D.edgePair.val p))) ∧
      y = c.halfEdgeColor (claspHE n (.inl (D.edgePair.val q)))) ∧
    (∀ s, c.halfEdgeColor (claspHE n (.inr (0, s))) =
      claspA b (D.orientation p) (D.orientation q) x y s) ∧
    (∀ s, c.halfEdgeColor (claspHE n (.inr (1, s))) =
      claspB b (D.orientation p) (D.orientation q) x y s) := by
  have eo {x y} (hp : (D.toPDCode.insertClasp p q b hqp hqe).edgePair.val x = y) :
      c.halfEdgeColor x = c.halfEdgeColor y := by
    have he := c.edgePair_eq x; rw [toPDCode_insertClasp, hp] at he; exact he.symm
  obtain ⟨⟨hB2, hB3⟩, hA, hB⟩ := clasp_slots_recover (D.insertClasp p q b hqp hqe)
    (Fin.last n).castSucc (Fin.last (n + 1)) b (D.orientation p) (D.orientation q) c (by simp)
    (by simp) (fun _ ↦ by simp [PDCode.crossing_apply]) (fun _ ↦ by simp [PDCode.crossing_apply])
    (by simpa [PDCode.crossing_apply] using eo (insertClasp_edgePair_inr_zero ..))
    (by simpa [PDCode.crossing_apply] using eo (insertClasp_edgePair_inr_one ..))
  have hcA0 := eo (insertClasp_edgePair_inl_inr_zero D.toPDCode p q b hqp hqe)
  have hcA1 := eo (insertClasp_edgePair_inl_inr_one D.toPDCode p q b hqp hqe)
  have hcB2 := eo (insertClasp_edgePair_inr_two D.toPDCode p q b hqp hqe)
  have hcB3 := eo (insertClasp_edgePair_inr_three D.toPDCode p q b hqp hqe)
  simp only [PDCode.crossing_apply, crossingSlotEquiv_succ_castSucc, crossingSlotEquiv_succ_last,
    toPDCode_insertClasp, insertClasp_crossing_castSucc_last, insertClasp_crossing_last,
    hcA0, hcA1] at hB2 hB3 hA hB
  exact ⟨⟨hB3.symm.trans hcB3, hB2.symm.trans hcB2⟩,
    fun s ↦ by simpa [claspHE, PDCode.crossing_apply] using hA s,
    fun s ↦ by simpa [claspHE, PDCode.crossing_apply] using hB s⟩
/-- Reidemeister II move inserting a clasp between two arcs induces a coloring equivalence. -/
def quandleColoringInsertClaspEquiv {n : ℕ} (D : OrientedPDCode n) (p q : Fin (4 * n))
    (b : Bool) (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) (Q : Type*) [RackStruct Q] :
    QuandleColoring (D.insertClasp p q b hqp hqe) Q ≃ QuandleColoring D Q :=
  claspEquivCore D (D.insertClasp p q b hqp hqe) (claspHE n) (fun i ↦ i.castSucc.castSucc)
    (Fin.last n).castSucc (Fin.last (n + 1)) b (D.orientation p) (D.orientation q)
    (fun v _ ↦ v p) (fun v _ ↦ v q) (fun _ w j ↦ w (Fin.cast (by simp) j))
    (fun w j ↦ w (Fin.cast (by simp) j))
    (fun c y ↦ by
      obtain ⟨⟨hp, hq⟩, _, _⟩ := insertClasp_recover D p q b hqp hqe c
      by_cases hyp : y = p; · subst hyp; exact hp.symm
      by_cases hye : y = D.edgePair.val p; · subst hye; rw [D.edgePair.apply_apply]; exact hp
      by_cases hyq : y = q; · subst hyq; exact hq.symm
      by_cases hye' : y = D.edgePair.val q; · subst hye'; rw [D.edgePair.apply_apply]; exact hq
      have he := c.edgePair_eq (claspHE n (.inl y))
      dsimp [claspHE] at he ⊢
      rwa [toPDCode_insertClasp,
        insertClasp_edgePair_inl_inl_of_ne D.toPDCode p q b hqp hqe hyp hye hyq hye'] at he)
    (fun c z ↦ by
      have hec (y : Fin (4 * n)) := c.edgePair_eq y
      obtain ⟨y | ⟨i, s⟩, rfl⟩ := (claspHE n).surjective z
      · by_cases hyp : y = p; · subst hyp; simp [claspLift, claspA, claspHE]
        by_cases hye : y = D.edgePair.val p
        · subst hye; simp [claspLift, claspB, claspHE, hec p]
        by_cases hyq : y = q; · subst hyq; simp [claspLift, claspA, claspHE]
        by_cases hye' : y = D.edgePair.val q
        · subst hye'; simp [claspLift, claspB, claspHE, hec q]
        dsimp [claspHE]
        rw [toPDCode_insertClasp, insertClasp_edgePair_inl_inl_of_ne D.toPDCode p q b hqp hqe
          hyp hye hyq hye']
        simp [claspLift, hec y]
      · fin_cases i <;> dsimp [claspHE] <;> rw [toPDCode_insertClasp] <;>
          fin_cases s <;> simp [claspLift, claspA, claspB, hec p, hec q])
    (fun c ↦ (insertClasp_recover D p q b hqp hqe c).2) clasp_last_split
    (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ _ ↦ by simp [claspHE, PDCode.crossing_apply]) (fun _ _ ↦ by simp [PDCode.crossing_apply])
    (by simp) (by simp) (fun _ ↦ by simp [claspHE, PDCode.crossing_apply])
    (fun _ ↦ by simp [claspHE, PDCode.crossing_apply]) (fun _ ↦ by simp [PDCode.crossing_apply])
    (fun _ ↦ by simp [PDCode.crossing_apply]) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Evaluation of `quandleColoringInsertClaspEquiv` on half-edges. -/
@[simp] theorem quandleColoringInsertClaspEquiv_halfEdge {n : ℕ} (D : OrientedPDCode n)
    (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p)
    (Q : Type*) [RackStruct Q] (c : QuandleColoring (D.insertClasp p q b hqp hqe) Q)
    (y : Fin (4 * n)) :
    (quandleColoringInsertClaspEquiv D p q b hqp hqe Q c).halfEdgeColor y =
      c.halfEdgeColor (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl y)))) := by
  dsimp [quandleColoringInsertClaspEquiv, claspEquivCore, claspHE, QuandleColoring.mkOfZeroOne]
  rfl
private lemma insertCircleClasp_recover {n : ℕ} (D : OrientedPDCode n) (p : Fin (4 * n))
    (o b : Bool) {Q : Type*} [RackStruct Q] (c : QuandleColoring (D.insertCircleClasp p o b) Q) :
    let x := c.halfEdgeColor (claspHE n (.inl p))
    let y := c.halfEdgeColor (claspHE n (.inr (0, 1)))
    x = c.halfEdgeColor (claspHE n (.inl (D.edgePair.val p))) ∧
    (∀ s, c.halfEdgeColor (claspHE n (.inr (0, s))) = claspA b (D.orientation p) o x y s) ∧
    (∀ s, c.halfEdgeColor (claspHE n (.inr (1, s))) = claspB b (D.orientation p) o x y s) := by
  have eo {x y} (hp : (D.toPDCode.insertCircleClasp p b).edgePair.val x = y) :
      c.halfEdgeColor x = c.halfEdgeColor y := by
    have he := c.edgePair_eq x; rw [toPDCode_insertCircleClasp, hp] at he; exact he.symm
  have hcA0 := eo (insertCircleClasp_edgePair_first D.toPDCode p b 0)
  have hcB0 := eo (insertCircleClasp_edgePair_second D.toPDCode p b 0)
  have hcB1 := eo (insertCircleClasp_edgePair_second D.toPDCode p b 1)
  have hcB3 := eo (insertCircleClasp_edgePair_second D.toPDCode p b 3)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three]
    at hcA0 hcB0 hcB1 hcB3
  obtain ⟨⟨_, hB3⟩, hA, hB⟩ := clasp_slots_recover (D.insertCircleClasp p o b)
    (Fin.last n).castSucc (Fin.last (n + 1)) b (D.orientation p) o c (by simp) (by simp)
    (fun _ ↦ by simp [PDCode.crossing_apply]) (fun _ ↦ by simp [PDCode.crossing_apply])
    (by simpa [PDCode.crossing_apply] using hcB0) (by simpa [PDCode.crossing_apply] using hcB1)
  simp only [PDCode.crossing_apply, crossingSlotEquiv_succ_castSucc, crossingSlotEquiv_succ_last,
    toPDCode_insertCircleClasp, insertCircleClasp_crossing_castSucc_last,
    insertCircleClasp_crossing_last] at hB3 hA hB hcA0 hcB3
  rw [hcA0] at hB3 hA hB; exact ⟨hB3.symm.trans hcB3,
    fun s ↦ by simpa [claspHE, PDCode.crossing_apply] using hA s,
    fun s ↦ by simpa [claspHE, PDCode.crossing_apply] using hB s⟩
/-- Reidemeister II move between an arc and a crossing-free circle induces a coloring
equivalence. -/
def quandleColoringInsertCircleClaspEquiv {n : ℕ} (D : OrientedPDCode n)
    (p : Fin (4 * n)) (o b : Bool) (Q : Type*) [RackStruct Q] :
    QuandleColoring (D.insertCircleClasp p o b) Q ≃ QuandleColoring (D.adjoinCircle o) Q :=
  claspEquivCore (D.adjoinCircle o) (D.insertCircleClasp p o b) (claspHE n)
    (fun i ↦ i.castSucc.castSucc) (Fin.last n).castSucc (Fin.last (n + 1)) b (D.orientation p) o
    (fun v _ ↦ v p) (fun _ w ↦ w ⟨D.crossinglessComponentCount, by simp⟩)
    (fun v w j ↦ if hj : j.1 < D.crossinglessComponentCount then w ⟨j.1, by simpa using hj⟩
      else v (claspHE n (.inr (0, 1))))
    (fun w j ↦ w ⟨j.1, by have := j.2; simp at this ⊢; omega⟩)
    (fun c y ↦ by
      obtain ⟨hp, _, _⟩ := insertCircleClasp_recover D p o b c
      rw [toPDCode_adjoinCircle, adjoinCircle_edgePair]
      by_cases hyp : y = p; · subst hyp; exact hp.symm
      by_cases hye : y = D.edgePair.val p; · subst hye; rw [D.edgePair.apply_apply]; exact hp
      have he := c.edgePair_eq (claspHE n (.inl y))
      dsimp [claspHE] at he ⊢
      rwa [toPDCode_insertCircleClasp, insertCircleClasp_edgePair_old D.toPDCode p b hyp hye] at he)
    (fun c z ↦ by
      have hec (y : Fin (4 * n)) := c.edgePair_eq y
      rw [toPDCode_adjoinCircle, adjoinCircle_edgePair] at hec
      obtain ⟨y | ⟨i, s⟩, rfl⟩ := (claspHE n).surjective z
      · by_cases hyp : y = p; · subst hyp; simp [claspLift, claspA, claspHE]
        by_cases hye : y = D.edgePair.val p
        · subst hye; simp [claspLift, claspB, claspHE, hec p]
        dsimp [claspHE]
        rw [toPDCode_insertCircleClasp, insertCircleClasp_edgePair_old D.toPDCode p b hyp hye]
        simp [claspLift, hec y]
      · fin_cases i <;> dsimp [claspHE] <;> rw [toPDCode_insertCircleClasp] <;>
          fin_cases s <;> simp [claspLift, claspA, claspB, hec p])
    (fun c ↦ by simpa [Nat.lt_irrefl] using (insertCircleClasp_recover D p o b c).2)
    clasp_last_split (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ _ ↦ by simp [claspHE, PDCode.crossing_apply]) (fun _ _ ↦ by simp [PDCode.crossing_apply])
    (by simp) (by simp) (fun _ ↦ by simp [claspHE, PDCode.crossing_apply])
    (fun _ ↦ by simp [claspHE, PDCode.crossing_apply]) (fun _ ↦ by simp [PDCode.crossing_apply])
    (fun _ ↦ by simp [PDCode.crossing_apply])
    (fun v w j ↦ by
      have hj : j.1 < D.crossinglessComponentCount := by simpa using j.isLt
      dsimp only; simp [hj])
    (fun c j ↦ by
      simp only [claspLift, Equiv.symm_apply_apply, Sum.elim_inr, ↓reduceIte]
      split_ifs with hj; · rfl
      exact congrArg c.circleColor (Fin.ext (by
        have hjlt : j.1 < D.crossinglessComponentCount + 1 := Nat.lt_of_lt_of_eq j.isLt (by simp)
        cases b <;> dsimp [claspA] <;> omega)))
/-- Evaluation of `quandleColoringInsertCircleClaspEquiv` on half-edges. -/
@[simp] theorem quandleColoringInsertCircleClaspEquiv_halfEdge {n : ℕ} (D : OrientedPDCode n)
    (p : Fin (4 * n)) (o b : Bool) (Q : Type*) [RackStruct Q]
    (c : QuandleColoring (D.insertCircleClasp p o b) Q) (y : Fin (4 * n)) :
    (quandleColoringInsertCircleClaspEquiv D p o b Q c).halfEdgeColor y =
      c.halfEdgeColor (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl y)))) := by
  dsimp [quandleColoringInsertCircleClaspEquiv, claspEquivCore, claspHE,
    QuandleColoring.mkOfZeroOne]
  rfl
private lemma twoCircle_cr_inl {n : ℕ} (D : OrientedPDCode n) (o₁ o₂ b : Bool) (i : Fin n)
    (s : Fin 4) : (D.adjoinTwoCircleClasp o₁ o₂ b).crossing (Fin.castAdd 2 i) s =
      twoCircleHE n (.inl (D.crossing i s)) := by
  rw [OrientedPDCode.adjoinTwoCircleClasp_def, toPDCode_disjointUnion,
    crossing_disjointUnion_castAdd]; rfl
private lemma twoCircle_cr_inr {n : ℕ} (D : OrientedPDCode n) (o₁ o₂ b : Bool) (i : Fin 2)
    (s : Fin 4) : (D.adjoinTwoCircleClasp o₁ o₂ b).crossing (Fin.natAdd n i) s =
      twoCircleHE n (.inr (i, s)) := by
  rw [OrientedPDCode.adjoinTwoCircleClasp_def, toPDCode_disjointUnion,
    crossing_disjointUnion_natAdd,
    crossing_apply]; simp [twoCircleHE]
private lemma twoCircle_ep_inl {n : ℕ} (D : OrientedPDCode n) (o₁ o₂ b : Bool) (h : Fin (4 * n)) :
    (D.adjoinTwoCircleClasp o₁ o₂ b).edgePair.val (twoCircleHE n (.inl h)) =
      twoCircleHE n (.inl (D.edgePair.val h)) := by
  rw [twoCircleHE_inl, OrientedPDCode.adjoinTwoCircleClasp_def, toPDCode_disjointUnion,
    disjointUnion_edgePair_val, Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl
private lemma twoCircle_ep_inr {n : ℕ} (D : OrientedPDCode n) (o₁ o₂ b : Bool) (i : Fin 2)
    (s : Fin 4) : (D.adjoinTwoCircleClasp o₁ o₂ b).edgePair.val (twoCircleHE n (.inr (i, s))) =
      twoCircleHE n (.inr (Fin.rev i, Fin.rev s)) := by
  dsimp [twoCircleHE]; rw [OrientedPDCode.adjoinTwoCircleClasp_def, toPDCode_disjointUnion,
    disjointUnion_edgePair_val, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  change disjointUnionHalfEdgeEquiv n 2
    (.inr ((twoCircleClasp o₁ o₂ b).edgePair.val (crossingSlotEquiv 2 (i, s)))) = _
  rw [toPDCode_twoCircleClasp, twoCircleClasp_edgePair_val, Equiv.permCongr_apply,
    Equiv.symm_apply_apply]; rfl
private lemma twoCircleClasp_recover {n : ℕ} (D : OrientedPDCode n) (o₁ o₂ b : Bool)
    {Q : Type*} [RackStruct Q] (c : QuandleColoring (D.adjoinTwoCircleClasp o₁ o₂ b) Q) :
    let x := c.halfEdgeColor (twoCircleHE n (.inr (0, 0)))
    let y := c.halfEdgeColor (twoCircleHE n (.inr (0, 1)))
    (∀ s, c.halfEdgeColor (twoCircleHE n (.inr (0, s))) = claspA b o₁ o₂ x y s) ∧
    (∀ s, c.halfEdgeColor (twoCircleHE n (.inr (1, s))) = claspB b o₁ o₂ x y s) := by
  have hep (i i' : Fin 2) (s s' : Fin 4) (hi : Fin.rev i = i') (hs : Fin.rev s = s') :
      c.halfEdgeColor (twoCircleHE n (.inr (i', s'))) =
        c.halfEdgeColor (twoCircleHE n (.inr (i, s))) := by
    subst hi hs; have he :=
      c.edgePair_eq (twoCircleHE n (.inr (i, s))); rwa [twoCircle_ep_inr] at he
  obtain ⟨_, h0, h1⟩ := clasp_slots_recover (D.adjoinTwoCircleClasp o₁ o₂ b) (Fin.natAdd n 0)
    (Fin.natAdd n 1) b o₁ o₂ c (by simp [OrientedPDCode.adjoinTwoCircleClasp_def])
    (by simp [OrientedPDCode.adjoinTwoCircleClasp_def])
    (fun _ ↦ by
      rw [twoCircle_cr_inr, twoCircleHE_inr, OrientedPDCode.adjoinTwoCircleClasp_def,
        orientation_disjointUnion_inr, orientation_twoCircleClasp]; rfl)
    (fun _ ↦ by
      rw [twoCircle_cr_inr, twoCircleHE_inr, OrientedPDCode.adjoinTwoCircleClasp_def,
        orientation_disjointUnion_inr, orientation_twoCircleClasp]; rfl)
    (by rw [twoCircle_cr_inr, twoCircle_cr_inr]; exact hep 0 1 3 0 rfl rfl)
    (by rw [twoCircle_cr_inr, twoCircle_cr_inr]; exact hep 0 1 2 1 rfl rfl)
  simp only [twoCircle_cr_inr] at h0 h1; exact ⟨h0, h1⟩
/-- Reidemeister II move between two crossing-free circles induces a coloring equivalence. -/
def quandleColoringAdjoinTwoCircleClaspEquiv {n : ℕ} (D : OrientedPDCode n)
    (o₁ o₂ b : Bool) (Q : Type*) [RackStruct Q] :
    QuandleColoring (D.adjoinTwoCircleClasp o₁ o₂ b) Q ≃
      QuandleColoring ((D.adjoinCircle o₁).adjoinCircle o₂) Q :=
  claspEquivCore ((D.adjoinCircle o₁).adjoinCircle o₂) (D.adjoinTwoCircleClasp o₁ o₂ b)
    (twoCircleHE n) (Fin.castAdd 2) (Fin.natAdd n 0) (Fin.natAdd n 1) b o₁ o₂
    (fun _ w ↦ w ⟨D.crossinglessComponentCount, by simp⟩)
    (fun _ w ↦ w ⟨D.crossinglessComponentCount + 1, by simp⟩)
    (fun v w j ↦ if hj : j.1 < D.crossinglessComponentCount then w ⟨j.1, by simpa using hj⟩
      else if j.1 = D.crossinglessComponentCount then v (twoCircleHE n (.inr (0, 0)))
      else v (twoCircleHE n (.inr (0, 1))))
    (fun w j ↦ w ⟨j.1, by have := j.2; simp at this ⊢; omega⟩)
    (fun c h ↦ by
      have he := c.edgePair_eq (twoCircleHE n (.inl h))
      rwa [twoCircle_ep_inl, ← adjoinCircle_edgePair, ← adjoinCircle_edgePair,
        ← toPDCode_adjoinCircle, ← toPDCode_adjoinCircle] at he)
    (fun c z ↦ by
      have hec (y : Fin (4 * n)) : c.halfEdgeColor (D.edgePair.val y) = c.halfEdgeColor y := by
        simpa [toPDCode_adjoinCircle, adjoinCircle_edgePair] using c.edgePair_eq y
      obtain ⟨h | ⟨i, s⟩, rfl⟩ := (twoCircleHE n).surjective z
      · rw [twoCircle_ep_inl]; simp [claspLift, hec h]
      · rw [twoCircle_ep_inr]; simp only [claspLift, Equiv.symm_apply_apply, Sum.elim_inr]
        fin_cases i <;> fin_cases s <;> simp [claspA, claspB])
    (fun c ↦ by
      simpa [Nat.lt_irrefl, show D.crossinglessComponentCount + 1 ≠ D.crossinglessComponentCount
        from by omega, show ¬(D.crossinglessComponentCount + 1 < D.crossinglessComponentCount)
        from by omega] using twoCircleClasp_recover D o₁ o₂ b c)
    (fun P ho ha hb k ↦ Fin.addCases (motive := P) ho
      (fun j ↦ by fin_cases j <;> [exact ha; exact hb]) k)
    (fun _ ↦ by simp [OrientedPDCode.adjoinTwoCircleClasp_def])
    (fun _ ↦ by simp [OrientedPDCode.adjoinTwoCircleClasp_def])
    (fun i s ↦ by rw [adjoinCircle_crossing,
      adjoinCircle_crossing]; exact twoCircle_cr_inl D o₁ o₂ b i s)
    (fun i s ↦ by
      rw [twoCircle_cr_inl, twoCircleHE_inl, OrientedPDCode.adjoinTwoCircleClasp_def,
        orientation_disjointUnion_inl, adjoinCircle_crossing, adjoinCircle_crossing,
        orientation_adjoinCircle, orientation_adjoinCircle])
    (by simp [OrientedPDCode.adjoinTwoCircleClasp_def])
    (by simp [OrientedPDCode.adjoinTwoCircleClasp_def])
    (twoCircle_cr_inr D o₁ o₂ b 0) (twoCircle_cr_inr D o₁ o₂ b 1)
    (fun _ ↦ by
      rw [twoCircle_cr_inr, twoCircleHE_inr, OrientedPDCode.adjoinTwoCircleClasp_def,
        orientation_disjointUnion_inr, orientation_twoCircleClasp]; rfl)
    (fun _ ↦ by
      rw [twoCircle_cr_inr, twoCircleHE_inr, OrientedPDCode.adjoinTwoCircleClasp_def,
        orientation_disjointUnion_inr, orientation_twoCircleClasp]; rfl)
    (fun v w j ↦ by
      have hj : j.1 < D.crossinglessComponentCount := by simpa using j.isLt
      dsimp only; simp [hj])
    (fun c j ↦ by
      simp only [claspLift, Equiv.symm_apply_apply, Sum.elim_inr, ↓reduceIte]
      split_ifs with hj h0
      · rfl
      · exact congrArg c.circleColor (Fin.ext (by dsimp; omega))
      · dsimp [claspA]
        exact congrArg c.circleColor (Fin.ext (by
          have hjlt : j.1 < D.crossinglessComponentCount + 2 := Nat.lt_of_lt_of_eq j.isLt (by simp)
          dsimp; omega)))
/-- Evaluation of `quandleColoringAdjoinTwoCircleClaspEquiv` on half-edges. -/
@[simp] theorem quandleColoringAdjoinTwoCircleClaspEquiv_halfEdge {n : ℕ} (D : OrientedPDCode n)
    (o₁ o₂ b : Bool) (Q : Type*) [RackStruct Q]
    (c : QuandleColoring (D.adjoinTwoCircleClasp o₁ o₂ b) Q) (h : Fin (4 * n)) :
    (quandleColoringAdjoinTwoCircleClaspEquiv D o₁ o₂ b Q c).halfEdgeColor h =
      c.halfEdgeColor (disjointUnionHalfEdgeEquiv n 2 (.inl h)) := by
  dsimp [quandleColoringAdjoinTwoCircleClaspEquiv, claspEquivCore, twoCircleHE,
    QuandleColoring.mkOfZeroOne]
  rfl
end ReidemeisterColoring

/-! ### CJKLS Quandle 2-Cocycle Boltzmann State-Sum Invariant -/
section BoltzmannInvariant
/-- Signed CJKLS 2-cocycle Boltzmann weight of a quandle coloring `c : QuandleColoring D Q`. -/
@[expose] def boltzmannWeight {n : ℕ} (D : OrientedPDCode n) (Q : Type*) [RackStruct Q]
    (A : Type*) [AddCommGroup A] (φ : Q × Q → A) (c : QuandleColoring D Q) : A :=
  ∑ i : Fin n, D.crossingSign i • φ (c.overColor i, c.canonicalUnderColor i)
/-- Definitional unfolding of `boltzmannWeight`. -/
theorem boltzmannWeight_def {n : ℕ} (D : OrientedPDCode n) (Q : Type*) [RackStruct Q]
    (A : Type*) [AddCommGroup A] (φ : Q × Q → A) (c : QuandleColoring D Q) :
    boltzmannWeight D Q A φ c =
      ∑ i : Fin n, D.crossingSign i • φ (c.overColor i, c.canonicalUnderColor i) := rfl
/-- CJKLS quandle 2-cocycle Boltzmann partition function in `AddMonoidAlgebra ℤ A`. -/
@[expose] noncomputable def quandleCocyclePartition {n : ℕ} (D : OrientedPDCode n)
    (Q : Type*) [RackStruct Q] [Fintype Q] [DecidableEq Q] (A : Type*) [AddCommGroup A]
    (φ : Q × Q → A) : AddMonoidAlgebra ℤ A :=
  ∑ c : QuandleColoring D Q, AddMonoidAlgebra.single (boltzmannWeight D Q A φ c) 1
/-- Definitional unfolding of `quandleCocyclePartition`. -/
theorem quandleCocyclePartition_def {n : ℕ} (D : OrientedPDCode n) (Q : Type*) [RackStruct Q]
    [Fintype Q] [DecidableEq Q] (A : Type*) [AddCommGroup A] (φ : Q × Q → A) :
    quandleCocyclePartition D Q A φ =
      ∑ c : QuandleColoring D Q, AddMonoidAlgebra.single (boltzmannWeight D Q A φ c) 1 := rfl
private lemma crossingTerm_congr {n m : ℕ} {D₁ : OrientedPDCode n} {D₂ : OrientedPDCode m}
    {Q A : Type*} [RackStruct Q] [AddCommGroup A] (φ : Q × Q → A) (c₁ : QuandleColoring D₁ Q)
    (c₂ : QuandleColoring D₂ Q) (i₁ : Fin n) (i₂ : Fin m) (d : Fin 4)
    (hsign : D₁.crossingSign i₁ = D₂.crossingSign i₂)
    (hov : ∀ s, D₁.isOver i₁ s = D₂.isOver i₂ (s + d))
    (hor : ∀ s, D₁.orientation (D₁.crossing i₁ s) = D₂.orientation (D₂.crossing i₂ (s + d)))
    (hcol : ∀ s, c₁.halfEdgeColor (D₁.crossing i₁ s) = c₂.halfEdgeColor (D₂.crossing i₂ (s + d))) :
    D₁.crossingSign i₁ • φ (c₁.overColor i₁, c₁.canonicalUnderColor i₁) =
      D₂.crossingSign i₂ • φ (c₂.overColor i₂, c₂.canonicalUnderColor i₂) := by
  have hu : underIncomingSlot D₁ i₁ + d = underIncomingSlot D₂ i₂ :=
    ((underIncomingSlot_eq_iff D₂ i₂ _).mpr ⟨by rw [← hov, isOver_underIncomingSlot],
      by rw [← hor, orientation_underIncomingSlot]⟩).symm
  have hovC : c₁.overColor i₁ = c₂.overColor i₂ := by
    simp only [QuandleColoring.overColor, hcol, ← hu]; congr 2; abel
  have hinC : c₁.underInColor i₁ = c₂.underInColor i₂ := by
    simp only [QuandleColoring.underInColor, hcol, ← hu]
  have houtC : c₁.underOutColor i₁ = c₂.underOutColor i₂ := by
    simp only [QuandleColoring.underOutColor, hcol, ← hu]; congr 2; abel
  simp only [QuandleColoring.canonicalUnderColor, hsign, hovC, hinC, houtC]
private lemma boltzmannWeight_succ_diag {n : ℕ} {D' : OrientedPDCode (n + 1)} {D : OrientedPDCode n}
    {Q A : Type*} [QuandleStruct Q] [AddCommGroup A] (φ : Q × Q → A)
    (hφ : Shelf.IsQuandleTwoCocycle φ) (c' : QuandleColoring D' Q) (c : QuandleColoring D Q)
    (x₀ : Q) (hdiag : ∀ s : Fin 4, c'.halfEdgeColor (D'.crossing (Fin.last n) s) = x₀)
    (hsign : ∀ i : Fin n, D.crossingSign i = D'.crossingSign i.castSucc := by simp)
    (hov : ∀ i s, D.isOver i s = D'.isOver i.castSucc s := by simp [isOver_def])
    (hor : ∀ i s, D.orientation (D.crossing i s) = D'.orientation (D'.crossing i.castSucc s) := by
      simp [PDCode.crossing_apply])
    (hcol : ∀ i s, c.halfEdgeColor (D.crossing i s) =
      c'.halfEdgeColor (D'.crossing i.castSucc s) := by simp [PDCode.crossing_apply]) :
    boltzmannWeight D Q A φ c = boltzmannWeight D' Q A φ c' := by
  have hlast : D'.crossingSign (Fin.last n) •
      φ (c'.overColor (Fin.last n), c'.canonicalUnderColor (Fin.last n)) = 0 := by
    have hu : c'.canonicalUnderColor (Fin.last n) = x₀ := by
      dsimp [QuandleColoring.canonicalUnderColor, QuandleColoring.underInColor,
        QuandleColoring.underOutColor]
      split_ifs <;> exact hdiag _
    rw [show c'.overColor (Fin.last n) = x₀ from hdiag _, hu, hφ.2, smul_zero]
  rw [boltzmannWeight_def, boltzmannWeight_def, Fin.sum_univ_castSucc, hlast, add_zero]
  exact Finset.sum_congr rfl fun i _ ↦ crossingTerm_congr φ c c' i i.castSucc 0 (hsign i)
    (fun s ↦ by simpa using hov i s) (fun s ↦ by simpa using hor i s)
    (fun s ↦ by simpa using hcol i s)
private lemma clasp_boltzmann_cancel {m : ℕ} (D : OrientedPDCode m) (cA cB : Fin m)
    (b op oq : Bool) {Q A : Type*} [RackStruct Q] [AddCommGroup A] (φ : Q × Q → A)
    (c : QuandleColoring D Q) (x y : Q) (hovA : D.overPair cA = b) (hovB : D.overPair cB = !b)
    (horA : ∀ s, D.orientation (D.crossing cA s) = ![!op, !oq, op, oq] s)
    (horB : ∀ s, D.orientation (D.crossing cB s) = ![!oq, !op, oq, op] s)
    (hvA : ∀ s : Fin 4, c.halfEdgeColor (D.crossing cA s) = claspA b op oq x y s)
    (hvB : ∀ s : Fin 4, c.halfEdgeColor (D.crossing cB s) = claspB b op oq x y s) :
    D.crossingSign cA • φ (c.overColor cA, c.canonicalUnderColor cA) +
      D.crossingSign cB • φ (c.overColor cB, c.canonicalUnderColor cB) = 0 := by
  obtain ⟨hsA, hsB⟩ := clasp_signs D cA cB b op oq hovA hovB horA horB
  have ui (k : Fin m) (s : Fin 4) (h1 : D.isOver k s = false)
      (h2 : D.orientation (D.crossing k s) = false) : underIncomingSlot D k = s :=
    (underIncomingSlot_eq_iff D k s).mpr ⟨h1, h2⟩
  have uA : underIncomingSlot D cA = if !b then (if oq then 1 else 3) else if op then 0 else 2 := by
    cases b <;> cases op <;> cases oq <;> exact ui cA _ (by simp [isOver_def,
      hovA]) (by rw [horA]; rfl)
  have uB : underIncomingSlot D cB = if !b then (if oq then 0 else 2) else if op then 1 else 3 := by
    cases b <;> cases op <;> cases oq <;> exact ui cB _ (by simp [isOver_def,
      hovB]) (by rw [horB]; rfl)
  cases b <;> cases op <;> cases oq <;> (simp only [QuandleColoring.overColor,
    QuandleColoring.canonicalUnderColor, QuandleColoring.underInColor,
    QuandleColoring.underOutColor, hsA, hsB, uA, uB, hvA, hvB, claspA, claspB]; simp)
private lemma boltzmannWeight_clasp_of {n : ℕ} {D' : OrientedPDCode (n + 2)}
    {D₀ : OrientedPDCode n} {Q A : Type*} [RackStruct Q] [AddCommGroup A] (φ : Q × Q → A)
    (oldIdx : Fin n → Fin (n + 2)) (cA cB : Fin (n + 2)) (b op oq : Bool)
    (c' : QuandleColoring D' Q) (c₀ : QuandleColoring D₀ Q) (x y : Q)
    (hsum : ∀ f : Fin (n + 2) → A, ∑ k, f k = (∑ i, f (oldIdx i)) + (f cA + f cB))
    (hvA : ∀ s, c'.halfEdgeColor (D'.crossing cA s) = claspA b op oq x y s)
    (hvB : ∀ s, c'.halfEdgeColor (D'.crossing cB s) = claspB b op oq x y s)
    (hsign : ∀ i, D₀.crossingSign i = D'.crossingSign (oldIdx i) := by simp)
    (hov : ∀ i s, D₀.isOver i s = D'.isOver (oldIdx i) s := by simp [isOver_def])
    (hor : ∀ i s, D₀.orientation (D₀.crossing i s) =
      D'.orientation (D'.crossing (oldIdx i) s) := by simp [PDCode.crossing_apply])
    (hcol : ∀ i s, c₀.halfEdgeColor (D₀.crossing i s) =
      c'.halfEdgeColor (D'.crossing (oldIdx i) s) := by simp [PDCode.crossing_apply])
    (hovA : D'.overPair cA = b := by simp) (hovB : D'.overPair cB = !b := by simp)
    (horA : ∀ s, D'.orientation (D'.crossing cA s) = ![!op, !oq, op, oq] s := by
      simp [PDCode.crossing_apply])
    (horB : ∀ s, D'.orientation (D'.crossing cB s) = ![!oq, !op, oq, op] s := by
      simp [PDCode.crossing_apply]) :
    boltzmannWeight D₀ Q A φ c₀ = boltzmannWeight D' Q A φ c' := by
  rw [boltzmannWeight_def, boltzmannWeight_def, hsum,
    clasp_boltzmann_cancel D' cA cB b op oq φ c' x y hovA hovB horA horB hvA hvB, add_zero]
  exact Finset.sum_congr rfl fun i _ ↦ crossingTerm_congr φ c₀ c' i (oldIdx i) 0 (hsign i)
    (fun s ↦ by simpa using hov i s) (fun s ↦ by simpa using hor i s)
    (fun s ↦ by simpa using hcol i s)
/-- Relabelling preserves `boltzmannWeight`. -/
theorem boltzmannWeight_relabel {n m : ℕ} (D : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (Q : Type*) [RackStruct Q]
    (A : Type*) [AddCommGroup A] (φ : Q × Q → A) (c : QuandleColoring (D.relabel half cross) Q) :
    boltzmannWeight D Q A φ (quandleColoringRelabelEquiv D half cross Q c) =
      boltzmannWeight (D.relabel half cross) Q A φ c := by
  rw [boltzmannWeight_def, boltzmannWeight_def, ← Equiv.sum_comp cross]
  exact Finset.sum_congr rfl fun i _ ↦ crossingTerm_congr φ _ c i (cross i) 0 (by simp) (by simp)
    (by simp) (by simp [quandleColoringRelabelEquiv_halfEdge])
/-- Rotating a crossing preserves `boltzmannWeight`. -/
theorem boltzmannWeight_rotateCrossing {n : ℕ} (D : OrientedPDCode n) (i : Fin n)
    (Q : Type*) [RackStruct Q] (A : Type*) [AddCommGroup A] (φ : Q × Q → A)
    (c : QuandleColoring (D.rotateCrossing i) Q) :
    boltzmannWeight D Q A φ (quandleColoringRotateCrossingEquiv D i Q c) =
      boltzmannWeight (D.rotateCrossing i) Q A φ c := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hj : j = i
  · subst hj; exact crossingTerm_congr φ _ c j j 3 (by simp)
      (fun s ↦ by fin_cases s <;> simp [isOver_def])
      (fun s ↦ by simp [PDCode.crossing_apply, add_assoc])
      (fun s ↦ by simp [PDCode.crossing_apply, add_assoc])
  · exact crossingTerm_congr φ _ c j j 0 (by simp) (fun s ↦ by simp [isOver_def, hj])
      (fun s ↦ by simp [PDCode.crossing_apply, hj]) (fun s ↦ by simp [PDCode.crossing_apply, hj])
/-- Reidemeister I kink removal preserves `boltzmannWeight` for any quandle 2-cocycle. -/
theorem boltzmannWeight_reidemeisterOne {n : ℕ} (D : OrientedPDCode n) (h : Fin (4 * n))
    (b : Bool) (Q : Type*) [QuandleStruct Q] (A : Type*) [AddCommGroup A] (φ : Q × Q → A)
    (hφ : Shelf.IsQuandleTwoCocycle φ) (c : QuandleColoring (D.reidemeisterOne h b) Q) :
    boltzmannWeight D Q A φ (quandleColoringReidemeisterOneEquiv D h b Q c) =
      boltzmannWeight (D.reidemeisterOne h b) Q A φ c :=
  boltzmannWeight_succ_diag φ hφ c _ (c.halfEdgeColor (halfEdgeSuccEquiv n (.inl h))) fun s ↦ by
    simpa [PDCode.crossing_apply, crossingSlotEquiv_succ_last, toPDCode_reidemeisterOne,
      reidemeisterOne_crossing_last] using (r1_kink_eq D h b c).1 s
/-- Reidemeister I kink removal on an isolated circle preserves `boltzmannWeight`. -/
theorem boltzmannWeight_adjoinKink {n : ℕ} (D : OrientedPDCode n) (o b : Bool) (Q : Type*)
    [QuandleStruct Q] (A : Type*) [AddCommGroup A] (φ : Q × Q → A)
    (hφ : Shelf.IsQuandleTwoCocycle φ) (c : QuandleColoring (D.adjoinKink o b) Q) :
    boltzmannWeight (D.adjoinCircle o) Q A φ (quandleColoringAdjoinKinkEquiv D o b Q c) =
      boltzmannWeight (D.adjoinKink o b) Q A φ c :=
  boltzmannWeight_succ_diag φ hφ c _ (c.halfEdgeColor (halfEdgeSuccEquiv n (.inr 0))) fun s ↦ by
    simpa [PDCode.crossing_apply, crossingSlotEquiv_succ_last, toPDCode_adjoinKink,
      adjoinKink_halfEdge] using adjoinKink_kink_eq D o b c s
/-- Reidemeister II clasp insertion between two arcs preserves `boltzmannWeight`. -/
theorem boltzmannWeight_insertClasp {n : ℕ} (D : OrientedPDCode n) (p q : Fin (4 * n))
    (b : Bool) (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) (Q : Type*) [RackStruct Q]
    (A : Type*) [AddCommGroup A] (φ : Q × Q → A)
    (c : QuandleColoring (D.insertClasp p q b hqp hqe) Q) :
    boltzmannWeight D Q A φ (quandleColoringInsertClaspEquiv D p q b hqp hqe Q c) =
      boltzmannWeight (D.insertClasp p q b hqp hqe) Q A φ c := by
  obtain ⟨_, hA, hB⟩ := insertClasp_recover D p q b hqp hqe c
  exact boltzmannWeight_clasp_of φ (fun i ↦ i.castSucc.castSucc) (Fin.last n).castSucc
    (Fin.last (n + 1)) b (D.orientation p) (D.orientation q) c _ _ _
    (fun f ↦ by rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_assoc])
    (fun s ↦ by simpa [claspHE, PDCode.crossing_apply] using hA s)
    (fun s ↦ by simpa [claspHE, PDCode.crossing_apply] using hB s)
/-- Reidemeister II circle-and-arc clasp insertion preserves `boltzmannWeight`. -/
theorem boltzmannWeight_insertCircleClasp {n : ℕ} (D : OrientedPDCode n) (p : Fin (4 * n))
    (o b : Bool) (Q : Type*) [RackStruct Q] (A : Type*) [AddCommGroup A] (φ : Q × Q → A)
    (c : QuandleColoring (D.insertCircleClasp p o b) Q) :
    boltzmannWeight (D.adjoinCircle o) Q A φ (quandleColoringInsertCircleClaspEquiv D p o b Q c) =
      boltzmannWeight (D.insertCircleClasp p o b) Q A φ c := by
  obtain ⟨_, hA, hB⟩ := insertCircleClasp_recover D p o b c
  exact boltzmannWeight_clasp_of φ (fun i ↦ i.castSucc.castSucc) (Fin.last n).castSucc
    (Fin.last (n + 1)) b (D.orientation p) o c _ _ _
    (fun f ↦ by rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_assoc])
    (fun s ↦ by simpa [claspHE, PDCode.crossing_apply] using hA s)
    (fun s ↦ by simpa [claspHE, PDCode.crossing_apply] using hB s)
/-- Reidemeister II two-circle clasp insertion preserves `boltzmannWeight`. -/
theorem boltzmannWeight_adjoinTwoCircleClasp {n : ℕ} (D : OrientedPDCode n) (o₁ o₂ b : Bool)
    (Q : Type*) [RackStruct Q] (A : Type*) [AddCommGroup A] (φ : Q × Q → A)
    (c : QuandleColoring (D.adjoinTwoCircleClasp o₁ o₂ b) Q) :
    boltzmannWeight ((D.adjoinCircle o₁).adjoinCircle o₂) Q A φ
        (quandleColoringAdjoinTwoCircleClaspEquiv D o₁ o₂ b Q c) =
      boltzmannWeight (D.adjoinTwoCircleClasp o₁ o₂ b) Q A φ c := by
  obtain ⟨hA, hB⟩ := twoCircleClasp_recover D o₁ o₂ b c
  exact boltzmannWeight_clasp_of φ (Fin.castAdd 2) (Fin.natAdd n 0) (Fin.natAdd n 1) b o₁ o₂ c _
    _ _ (fun f ↦ by rw [Fin.sum_univ_add, Fin.sum_univ_two])
    (fun s ↦ by rw [twoCircle_cr_inr]; exact hA s) (fun s ↦ by rw [twoCircle_cr_inr]; exact hB s)
    (fun i ↦ by
      rw [crossingSign_adjoinCircle, crossingSign_adjoinCircle,
        OrientedPDCode.adjoinTwoCircleClasp_def, crossingSign_disjointUnion_castAdd])
    (fun i s ↦ by
      simp only [isOver_def, OrientedPDCode.adjoinTwoCircleClasp_def, toPDCode_disjointUnion,
        disjointUnion_overPair_castAdd, toPDCode_adjoinCircle, adjoinCircle_overPair])
    (fun i s ↦ by
      rw [adjoinCircle_crossing, adjoinCircle_crossing, orientation_adjoinCircle,
        orientation_adjoinCircle, twoCircle_cr_inl, twoCircleHE_inl,
        OrientedPDCode.adjoinTwoCircleClasp_def, orientation_disjointUnion_inl])
    (fun i s ↦ by
      rw [adjoinCircle_crossing, adjoinCircle_crossing, twoCircle_cr_inl,
        quandleColoringAdjoinTwoCircleClaspEquiv_halfEdge]; rfl)
    (by simp [OrientedPDCode.adjoinTwoCircleClasp_def])
    (by simp [OrientedPDCode.adjoinTwoCircleClasp_def])
    (fun _ ↦ by
      rw [twoCircle_cr_inr, twoCircleHE_inr, OrientedPDCode.adjoinTwoCircleClasp_def,
        orientation_disjointUnion_inr, orientation_twoCircleClasp]; rfl)
    (fun _ ↦ by
      rw [twoCircle_cr_inr, twoCircleHE_inr, OrientedPDCode.adjoinTwoCircleClasp_def,
        orientation_disjointUnion_inr, orientation_twoCircleClasp]; rfl)
/-- The Boltzmann weight of any 2-coboundary `Shelf.twoCoboundary γ` vanishes on every coloring. -/
theorem boltzmannWeight_twoCoboundary {n : ℕ} (D : OrientedPDCode n) (Q : Type*) [RackStruct Q]
    (A : Type*) [AddCommGroup A] (γ : Q → A) (c : QuandleColoring D Q) :
    boltzmannWeight D Q A (Shelf.twoCoboundary γ) c = 0 := by
  let g (h : Fin (4 * n)) : A :=
    if D.orientation h then γ (c.halfEdgeColor h) else -γ (c.halfEdgeColor h)
  have hterm (i : Fin n) : D.crossingSign i •
      Shelf.twoCoboundary γ (c.overColor i, c.canonicalUnderColor i) =
        ∑ s : Fin 4, g (D.crossing i s) := by
    have hl : D.crossingSign i • Shelf.twoCoboundary γ (c.overColor i, c.canonicalUnderColor i) =
        γ (c.underOutColor i) - γ (c.underInColor i) := by
      rw [Shelf.twoCoboundary_apply, c.act_canonicalUnderColor i]
      rcases D.crossingSign_eq_one_or_neg_one i with hs | hs <;>
        simp [hs, QuandleColoring.canonicalUnderColor, sub_eq_add_neg, add_comm]
    have hs4 : ∑ s : Fin 4, g (D.crossing i s) =
        ∑ k : Fin 4, g (D.crossing i (underIncomingSlot D i + k)) :=
      (Equiv.sum_comp (Equiv.addLeft (underIncomingSlot D i)) (fun k ↦ g (D.crossing i k))).symm
    have h13 : D.orientation (D.crossing i (underIncomingSlot D i + 3)) =
        !D.orientation (D.crossing i (underIncomingSlot D i + 1)) := by
      simpa [add_assoc] using D.orientation_crossing_of_add_two_eq i
        (s := underIncomingSlot D i + 1) (t := underIncomingSlot D i + 3) (by rw [add_assoc]; rfl)
    rw [hl, hs4, Fin.sum_univ_four]
    simp only [g, orientation_underIncomingSlot, orientation_underIncomingSlot_add_two,
      add_zero, h13, c.over_eq i]
    cases D.orientation (D.crossing i (underIncomingSlot D i + 1)) <;>
      simp [QuandleColoring.underOutColor, QuandleColoring.underInColor] <;> abel
  have hsum : ∑ i : Fin n, ∑ s : Fin 4, g (D.crossing i s) = ∑ h : Fin (4 * n), g h := by
    simpa [Fintype.sum_prod_type,
      PDCode.crossing_apply] using Equiv.sum_comp ((crossingSlotEquiv n).trans D.halfEdge) g
  rw [boltzmannWeight_def, Finset.sum_congr rfl fun i _ ↦ hterm i, hsum]
  refine Finset.sum_ninvolution D.edgePair.val (fun h ↦ ?_) (fun h _ ↦ D.edgePair.apply_ne h)
    (fun _ ↦ Finset.mem_univ _) (fun h ↦ D.edgePair.apply_apply h)
  simp only [g, D.orientation_edgePair, c.edgePair_eq]; cases D.orientation h <;> simp
/-- Adding a 2-coboundary `Shelf.twoCoboundary γ` leaves `quandleCocyclePartition` invariant. -/
theorem quandleCocyclePartition_add_twoCoboundary {n : ℕ} (D : OrientedPDCode n) (Q : Type*)
    [RackStruct Q] [Fintype Q] [DecidableEq Q] (A : Type*) [AddCommGroup A] (φ : Q × Q → A)
    (γ : Q → A) :
    quandleCocyclePartition D Q A (φ + Shelf.twoCoboundary γ) =
      quandleCocyclePartition D Q A φ := by
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hw : boltzmannWeight D Q A (φ + Shelf.twoCoboundary γ) c = boltzmannWeight D Q A φ c := by
    simp only [boltzmannWeight_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]
    rw [← boltzmannWeight_def, ← boltzmannWeight_def, boltzmannWeight_twoCoboundary, add_zero]
  rw [hw]
end BoltzmannInvariant

end KnotTheory.QuandleKauffmanSurface
