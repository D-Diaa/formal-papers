module

public import TauCeti.KnotTheory.PDCode.Alexander.Basic
public import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Equivalence

import TauCeti.KnotTheory.PDCode.Alexander.Equivalence
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Symmetry
import TauCeti.KnotTheory.PDCode.Reidemeister.One.Planar
import TauCeti.KnotTheory.PDCode.Reidemeister.Three.Planar

/-!
# Unoriented Reidemeister Equivalence and Kauffman Regular Isotopy of PD-Codes

Omitting the first Reidemeister move from ambient isotopy isolates Kauffman's *regular isotopy* of
link diagrams, under which both the unnormalized Kauffman bracket and the oriented writhe are
invariants.

This module defines `TauCeti.PDCode.IsReidemeisterMove` as the single canonical 8-constructor
unoriented counterpart of `TauCeti.OrientedPDCode.IsReidemeisterMove`, and defines both
`TauCeti.PDCode.IsRegularMove` and `TauCeti.OrientedPDCode.IsRegularMove` directly as
crossing-parity-preserving Reidemeister moves (`IsReidemeisterMove x y ∧ x.1 ≡ y.1 [MOD 2]`), with
their 6 move constructors, 6-case eliminators, and generated equivalence relations (`RegularEquiv`
and `ReidemeisterEquiv`). It establishes the four-corner hierarchy relating oriented/unoriented and
regular/full Reidemeister equivalences, mirroring and orientation-reversal symmetries, invariance of
planarity, component count, crossing-number parity, writhe, Kauffman brackets, Jones polynomials,
and Alexander elementary ideals, and strict separation witnesses at distinct parities ($n = 1$ vs.
$n = 0$) and equal crossing counts ($n = 1$).

## Main declarations

* `TauCeti.PDCode.IsReidemeisterMove`, `TauCeti.PDCode.ReidemeisterEquiv`: canonical 8-constructor
  unoriented counterpart of `TauCeti.OrientedPDCode.IsReidemeisterMove` and generated equivalence.
* `TauCeti.PDCode.IsRegularMove`, `TauCeti.PDCode.IsRegularMove.elim`,
  `TauCeti.PDCode.RegularEquiv`: parity-preserving unoriented regular moves and regular isotopy.
* `TauCeti.PDCode.isPlanar_adjoinCircle`, `TauCeti.PDCode.ReidemeisterEquiv.isPlanar_iff`,
  `TauCeti.PDCode.ReidemeisterEquiv.componentCount_eq`,
  `TauCeti.PDCode.ReidemeisterEquiv.exists_kauffmanBracket_eq`,
  `TauCeti.PDCode.RegularEquiv.modEq_two`, `TauCeti.PDCode.RegularEquiv.even_iff`,
  `TauCeti.PDCode.RegularEquiv.kauffmanBracket_eq`: unoriented Reidemeister and regular invariants.
* `TauCeti.OrientedPDCode.IsRegularMove`, `TauCeti.OrientedPDCode.IsRegularMove.elim`,
  `TauCeti.OrientedPDCode.RegularEquiv`: oriented regular moves built directly on
  `TauCeti.OrientedPDCode.IsReidemeisterMove`, bridges, symmetries, and invariants.
* Strict separation and distinct-crossing witnesses for `positiveKink`, `kink`, `unknot`,
  `twoCircleClasp`, and their mirrors.
-/

public section

universe u

namespace TauCeti

open LaurentPolynomial

private theorem eqvGen_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} (f : α → β)
    (hf : ∀ x y, r x y → s (f x) (f y)) {x y : α} (h : Relation.EqvGen r x y) :
    Relation.EqvGen s (f x) (f y) :=
  Relation.EqvGen.rec (motive := fun x y _ ↦ Relation.EqvGen s (f x) (f y))
    (fun _ _ hm ↦ .rel _ _ (hf _ _ hm)) (fun _ ↦ .refl _)
    (fun _ _ _ ih ↦ .symm _ _ ih) (fun _ _ _ _ _ ih₁ ih₂ ↦ .trans _ _ _ ih₁ ih₂) h

/-! ### Unoriented Reidemeister moves, regular moves, and generated equivalences -/

namespace PDCode

/-- Elementary unoriented Reidemeister moves between planar-diagram codes with arbitrary crossing
counts: diagram isomorphisms (`relabel`, `rotateCrossing`), Reidemeister I (`reidemeisterOne`,
`adjoinKink`), Reidemeister II (`insertClasp`, `insertCircleClasp`, `adjoinTwoCircleClasp`), and
Reidemeister III (`reidemeisterThree`). Canonical unoriented counterpart of
`TauCeti.OrientedPDCode.IsReidemeisterMove`. -/
inductive IsReidemeisterMove : (Σ n, PDCode n) → (Σ n, PDCode n) → Prop
  /-- Relabelling half-edges and crossings along bijections of their index types. -/
  | relabel {n m : ℕ} (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
      IsReidemeisterMove ⟨n, D⟩ ⟨m, D.relabel half cross⟩
  /-- Reading crossing `i` counterclockwise from its next slot and flipping its over-strand bit. -/
  | rotateCrossing {n : ℕ} (D : PDCode n) (i : Fin n) :
      IsReidemeisterMove ⟨n, D⟩ ⟨n, D.rotateCrossing i⟩
  /-- Arc kink insertion (first Reidemeister move) at half-edge `h`. -/
  | reidemeisterOne {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) (b : Bool) :
      IsReidemeisterMove ⟨n, D⟩ ⟨n + 1, D.reidemeisterOne h b⟩
  /-- Isolated circle kink insertion (first Reidemeister move on a crossing-free circle). -/
  | adjoinKink {n : ℕ} (D : PDCode n) (b : Bool) :
      IsReidemeisterMove ⟨n, D.adjoinCircle⟩ ⟨n + 1, D.adjoinKink b⟩
  /-- Two-arc Reidemeister II clasp insertion across a common face or distinct graph components. -/
  | insertClasp {n : ℕ} (D : PDCode n) (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p)
      (hqe : q ≠ D.edgePair.val p)
      (hpq : D.face (D.edgePair.val p) = D.face q ∨
        q ∉ MulAction.orbit D.toPermutationTriple.monodromyGroup p) :
      IsReidemeisterMove ⟨n, D⟩ ⟨n + 2, D.insertClasp p q b hqp hqe⟩
  /-- Circle-and-arc Reidemeister II clasp insertion pushing a circle across an arc. -/
  | insertCircleClasp {n : ℕ} (D : PDCode n) (p : Fin (4 * n)) (b : Bool) :
      IsReidemeisterMove ⟨n, D.adjoinCircle⟩ ⟨n + 2, D.insertCircleClasp p b⟩
  /-- Two-circle Reidemeister II clasp insertion replacing two circles by a closed clasp. -/
  | adjoinTwoCircleClasp {n : ℕ} (D : PDCode n) (b : Bool) :
      IsReidemeisterMove ⟨n, D.adjoinCircle.adjoinCircle⟩ ⟨n + 2, D.adjoinTwoCircleClasp b⟩
  /-- Reidemeister III move across a triangular face with an acyclic strand height order. -/
  | reidemeisterThree {n : ℕ} (D : PDCode n) (c : Fin 3 ↪ Fin n)
      (h : D.HasReidemeisterThreeTriangle c) :
      IsReidemeisterMove ⟨n, D⟩ ⟨n, D.reidemeisterThree c⟩

/-- Elementary unoriented regular moves: elementary unoriented Reidemeister moves
(`TauCeti.PDCode.IsReidemeisterMove`) preserving crossing count modulo `2`, equivalently omitting
`reidemeisterOne` and `adjoinKink`. -/
def IsRegularMove (x y : Σ n, PDCode n) : Prop :=
  IsReidemeisterMove x y ∧ x.1 ≡ y.1 [MOD 2]

/-- Defining characterization of `TauCeti.PDCode.IsRegularMove`. -/
theorem isRegularMove_def (x y : Σ n, PDCode n) :
    IsRegularMove x y ↔ IsReidemeisterMove x y ∧ x.1 ≡ y.1 [MOD 2] := Iff.rfl

/-- An elementary unoriented regular move is a parity-preserving unoriented Reidemeister move. -/
@[grind =] theorem isRegularMove_iff (x y : Σ n, PDCode n) :
    IsRegularMove x y ↔ IsReidemeisterMove x y ∧ x.1 ≡ y.1 [MOD 2] := Iff.rfl

namespace IsRegularMove

/-- Every elementary unoriented regular move is an elementary unoriented Reidemeister move. -/
theorem isReidemeisterMove {x y : Σ n, PDCode n} (h : IsRegularMove x y) :
    IsReidemeisterMove x y := h.1

/-- Every elementary unoriented regular move preserves crossing count modulo `2`. -/
theorem modEq_two {x y : Σ n, PDCode n} (h : IsRegularMove x y) : x.1 ≡ y.1 [MOD 2] := h.2

/-- Relabelling half-edges and crossings is an elementary unoriented regular move. -/
theorem relabel {n m : ℕ} (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) : IsRegularMove ⟨n, D⟩ ⟨m, D.relabel half cross⟩ :=
  ⟨.relabel D half cross, (by simpa using Fintype.card_congr cross : n = m) ▸ .rfl⟩

/-- Rotating the starting slot of crossing `i` is an elementary unoriented regular move. -/
theorem rotateCrossing {n : ℕ} (D : PDCode n) (i : Fin n) :
    IsRegularMove ⟨n, D⟩ ⟨n, D.rotateCrossing i⟩ := ⟨.rotateCrossing D i, .rfl⟩

/-- Two-arc Reidemeister II clasp insertion is an elementary unoriented regular move. -/
theorem insertClasp {n : ℕ} (D : PDCode n) (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p)
    (hqe : q ≠ D.edgePair.val p)
    (hpq : D.face (D.edgePair.val p) = D.face q ∨
      q ∉ MulAction.orbit D.toPermutationTriple.monodromyGroup p) :
    IsRegularMove ⟨n, D⟩ ⟨n + 2, D.insertClasp p q b hqp hqe⟩ :=
  ⟨.insertClasp D p q b hqp hqe hpq, (Nat.add_mod_right n 2).symm⟩

/-- Circle-and-arc Reidemeister II clasp insertion is an elementary unoriented regular move. -/
theorem insertCircleClasp {n : ℕ} (D : PDCode n) (p : Fin (4 * n)) (b : Bool) :
    IsRegularMove ⟨n, D.adjoinCircle⟩ ⟨n + 2, D.insertCircleClasp p b⟩ :=
  ⟨.insertCircleClasp D p b, (Nat.add_mod_right n 2).symm⟩

/-- Two-circle Reidemeister II clasp insertion is an elementary unoriented regular move. -/
theorem adjoinTwoCircleClasp {n : ℕ} (D : PDCode n) (b : Bool) :
    IsRegularMove ⟨n, D.adjoinCircle.adjoinCircle⟩ ⟨n + 2, D.adjoinTwoCircleClasp b⟩ :=
  ⟨.adjoinTwoCircleClasp D b, (Nat.add_mod_right n 2).symm⟩

/-- Reidemeister III triangle slide is an elementary unoriented regular move. -/
theorem reidemeisterThree {n : ℕ} (D : PDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.HasReidemeisterThreeTriangle c) : IsRegularMove ⟨n, D⟩ ⟨n, D.reidemeisterThree c⟩ :=
  ⟨.reidemeisterThree D c h, .rfl⟩

/-- Six-case eliminator for `TauCeti.PDCode.IsRegularMove`, ruling out `reidemeisterOne` and
`adjoinKink` by crossing-count parity. -/
theorem elim {motive : (Σ n, PDCode n) → (Σ n, PDCode n) → Prop}
    (relabel : ∀ {n m} (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m),
      motive ⟨n, D⟩ ⟨m, D.relabel half cross⟩)
    (rotateCrossing : ∀ {n} (D : PDCode n) (i : Fin n), motive ⟨n, D⟩ ⟨n, D.rotateCrossing i⟩)
    (insertClasp : ∀ {n} (D : PDCode n) (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p)
      (hqe : q ≠ D.edgePair.val p), (D.face (D.edgePair.val p) = D.face q ∨
        q ∉ MulAction.orbit D.toPermutationTriple.monodromyGroup p) →
      motive ⟨n, D⟩ ⟨n + 2, D.insertClasp p q b hqp hqe⟩)
    (insertCircleClasp : ∀ {n} (D : PDCode n) (p : Fin (4 * n)) (b : Bool),
      motive ⟨n, D.adjoinCircle⟩ ⟨n + 2, D.insertCircleClasp p b⟩)
    (adjoinTwoCircleClasp : ∀ {n} (D : PDCode n) (b : Bool),
      motive ⟨n, D.adjoinCircle.adjoinCircle⟩ ⟨n + 2, D.adjoinTwoCircleClasp b⟩)
    (reidemeisterThree : ∀ {n} (D : PDCode n) (c : Fin 3 ↪ Fin n),
      D.HasReidemeisterThreeTriangle c → motive ⟨n, D⟩ ⟨n, D.reidemeisterThree c⟩)
    {x y : Σ n, PDCode n} (h : IsRegularMove x y) : motive x y := by
  rcases h with ⟨hmove, hmod⟩
  cases hmove with
  | relabel D half cross => exact relabel D half cross
  | rotateCrossing D i => exact rotateCrossing D i
  | reidemeisterOne | adjoinKink => dsimp [Nat.ModEq] at hmod; omega
  | insertClasp D p q b hqp hqe hpq => exact insertClasp D p q b hqp hqe hpq
  | insertCircleClasp D p b => exact insertCircleClasp D p b
  | adjoinTwoCircleClasp D b => exact adjoinTwoCircleClasp D b
  | reidemeisterThree D c htri => exact reidemeisterThree D c htri

end IsRegularMove

/-- **Unoriented regular isotopy** of planar-diagram codes: the equivalence relation generated by
`TauCeti.PDCode.IsRegularMove`. -/
def RegularEquiv {n m : ℕ} (D : PDCode n) (D' : PDCode m) : Prop :=
  Relation.EqvGen IsRegularMove ⟨n, D⟩ ⟨m, D'⟩

/-- Defining characterization of `TauCeti.PDCode.RegularEquiv` via `Relation.EqvGen`. -/
theorem regularEquiv_def {n m : ℕ} (D : PDCode n) (D' : PDCode m) :
    RegularEquiv D D' ↔ Relation.EqvGen IsRegularMove ⟨n, D⟩ ⟨m, D'⟩ := Iff.rfl

section RegularEquivAPI
variable {n m k : ℕ}

namespace RegularEquiv

/-- Every unoriented PD-code is regularly isotopic to itself. -/
@[refl] theorem refl (D : PDCode n) : RegularEquiv D D := Relation.EqvGen.refl _

/-- Unoriented regular isotopy is symmetric. -/
@[symm] theorem symm {D : PDCode n} {D' : PDCode m} (h : RegularEquiv D D') : RegularEquiv D' D :=
  Relation.EqvGen.symm _ _ h

/-- Unoriented regular isotopy is transitive. -/
@[trans] theorem trans {D : PDCode n} {D' : PDCode m} {D'' : PDCode k}
    (h : RegularEquiv D D') (h' : RegularEquiv D' D'') : RegularEquiv D D'' :=
  Relation.EqvGen.trans _ _ _ h h'

/-- Elimination principle for `TauCeti.PDCode.RegularEquiv`. -/
theorem induction {motive : (Σ n, PDCode n) → (Σ n, PDCode n) → Prop}
    (move : ∀ {x y}, IsRegularMove x y → motive x y) (refl : ∀ x, motive x x)
    (symm : ∀ {x y : Σ n, PDCode n}, RegularEquiv x.2 y.2 → motive x y → motive y x)
    (trans : ∀ {x y z : Σ n, PDCode n}, RegularEquiv x.2 y.2 → RegularEquiv y.2 z.2 →
      motive x y → motive y z → motive x z)
    {D : PDCode n} {D' : PDCode m} (h : RegularEquiv D D') : motive ⟨n, D⟩ ⟨m, D'⟩ :=
  Relation.EqvGen.rec (motive := fun x y _ ↦ motive x y)
    (fun _ _ ↦ move) refl (fun _ _ ↦ symm) (fun _ _ _ ↦ trans) h

/-- Any quantity preserved by every unoriented regular move is regular-isotopy invariant. -/
theorem eq_of_isRegularMove {α : Sort*} (f : (Σ n, PDCode n) → α)
    (hf : ∀ x y, IsRegularMove x y → f x = f y) {D : PDCode n} {D' : PDCode m}
    (h : RegularEquiv D D') : f ⟨n, D⟩ = f ⟨m, D'⟩ :=
  congrArg (Quot.lift f hf) (Quot.eqvGen_sound h)

end RegularEquiv

/-- Every elementary unoriented regular move yields an unoriented regular isotopy. -/
theorem IsRegularMove.regularEquiv {D : PDCode n} {D' : PDCode m}
    (h : IsRegularMove ⟨n, D⟩ ⟨m, D'⟩) : RegularEquiv D D' := Relation.EqvGen.rel _ _ h

/-- Relabelling half-edges and crossings gives a regularly isotopic unoriented PD-code. -/
theorem regularEquiv_relabel (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) : RegularEquiv D (D.relabel half cross) :=
  (IsRegularMove.relabel D half cross).regularEquiv

/-- Rotating the starting slot of a crossing gives a regularly isotopic unoriented PD-code. -/
theorem regularEquiv_rotateCrossing (D : PDCode n) (i : Fin n) :
    RegularEquiv D (D.rotateCrossing i) := (IsRegularMove.rotateCrossing D i).regularEquiv

/-- Two-arc Reidemeister II clasp insertion gives a regularly isotopic unoriented PD-code. -/
theorem regularEquiv_insertClasp (D : PDCode n) (p q : Fin (4 * n)) (b : Bool)
    (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p)
    (hpq : D.face (D.edgePair.val p) = D.face q ∨
      q ∉ MulAction.orbit D.toPermutationTriple.monodromyGroup p) :
    RegularEquiv D (D.insertClasp p q b hqp hqe) :=
  (IsRegularMove.insertClasp D p q b hqp hqe hpq).regularEquiv

/-- Circle-and-arc Reidemeister II clasp insertion gives a regularly isotopic unoriented PD-code. -/
theorem regularEquiv_insertCircleClasp (D : PDCode n) (p : Fin (4 * n)) (b : Bool) :
    RegularEquiv D.adjoinCircle (D.insertCircleClasp p b) :=
  (IsRegularMove.insertCircleClasp D p b).regularEquiv

/-- Two-circle Reidemeister II clasp insertion gives a regularly isotopic unoriented PD-code. -/
theorem regularEquiv_adjoinTwoCircleClasp (D : PDCode n) (b : Bool) :
    RegularEquiv D.adjoinCircle.adjoinCircle (D.adjoinTwoCircleClasp b) :=
  (IsRegularMove.adjoinTwoCircleClasp D b).regularEquiv

/-- Performing a Reidemeister III triangle move gives a regularly isotopic unoriented PD-code. -/
theorem regularEquiv_reidemeisterThree (D : PDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.HasReidemeisterThreeTriangle c) : RegularEquiv D (D.reidemeisterThree c) :=
  (IsRegularMove.reidemeisterThree D c h).regularEquiv

end RegularEquivAPI

/-- **Unoriented Reidemeister equivalence** of planar-diagram codes, generated by
`TauCeti.PDCode.IsReidemeisterMove`. -/
def ReidemeisterEquiv {n m : ℕ} (D : PDCode n) (D' : PDCode m) : Prop :=
  Relation.EqvGen IsReidemeisterMove ⟨n, D⟩ ⟨m, D'⟩

/-- Defining characterization of `TauCeti.PDCode.ReidemeisterEquiv` via `Relation.EqvGen`. -/
theorem reidemeisterEquiv_def {n m : ℕ} (D : PDCode n) (D' : PDCode m) :
    ReidemeisterEquiv D D' ↔ Relation.EqvGen IsReidemeisterMove ⟨n, D⟩ ⟨m, D'⟩ := Iff.rfl

section ReidemeisterEquivAPI
variable {n m k : ℕ}

namespace ReidemeisterEquiv

/-- Every unoriented PD-code is Reidemeister equivalent to itself. -/
@[refl] theorem refl (D : PDCode n) : ReidemeisterEquiv D D := Relation.EqvGen.refl _

/-- Unoriented Reidemeister equivalence is symmetric. -/
@[symm] theorem symm {D : PDCode n} {D' : PDCode m} (h : ReidemeisterEquiv D D') :
    ReidemeisterEquiv D' D := Relation.EqvGen.symm _ _ h

/-- Unoriented Reidemeister equivalence is transitive. -/
@[trans] theorem trans {D : PDCode n} {D' : PDCode m} {D'' : PDCode k}
    (h : ReidemeisterEquiv D D') (h' : ReidemeisterEquiv D' D'') : ReidemeisterEquiv D D'' :=
  Relation.EqvGen.trans _ _ _ h h'

/-- Elimination principle for `TauCeti.PDCode.ReidemeisterEquiv`. -/
theorem induction {motive : (Σ n, PDCode n) → (Σ n, PDCode n) → Prop}
    (move : ∀ {x y}, IsReidemeisterMove x y → motive x y) (refl : ∀ x, motive x x)
    (symm : ∀ {x y : Σ n, PDCode n}, ReidemeisterEquiv x.2 y.2 → motive x y → motive y x)
    (trans : ∀ {x y z : Σ n, PDCode n}, ReidemeisterEquiv x.2 y.2 →
      ReidemeisterEquiv y.2 z.2 → motive x y → motive y z → motive x z)
    {D : PDCode n} {D' : PDCode m} (h : ReidemeisterEquiv D D') : motive ⟨n, D⟩ ⟨m, D'⟩ :=
  Relation.EqvGen.rec (motive := fun x y _ ↦ motive x y)
    (fun _ _ ↦ move) refl (fun _ _ ↦ symm) (fun _ _ _ ↦ trans) h

/-- Any quantity preserved by every unoriented Reidemeister move is Reidemeister invariant. -/
theorem eq_of_isReidemeisterMove {α : Sort*} (f : (Σ n, PDCode n) → α)
    (hf : ∀ x y, IsReidemeisterMove x y → f x = f y) {D : PDCode n} {D' : PDCode m}
    (h : ReidemeisterEquiv D D') : f ⟨n, D⟩ = f ⟨m, D'⟩ :=
  congrArg (Quot.lift f hf) (Quot.eqvGen_sound h)

end ReidemeisterEquiv

/-- Every elementary unoriented Reidemeister move yields an unoriented Reidemeister equivalence. -/
theorem IsReidemeisterMove.reidemeisterEquiv {D : PDCode n} {D' : PDCode m}
    (h : IsReidemeisterMove ⟨n, D⟩ ⟨m, D'⟩) : ReidemeisterEquiv D D' := Relation.EqvGen.rel _ _ h

/-- Unoriented regular isotopy implies unoriented Reidemeister equivalence. -/
theorem RegularEquiv.reidemeisterEquiv {D : PDCode n} {D' : PDCode m} (h : RegularEquiv D D') :
    ReidemeisterEquiv D D' := eqvGen_map id (fun _ _ ↦ IsRegularMove.isReidemeisterMove) h

/-- Relabelling half-edges and crossings gives a Reidemeister equivalent unoriented PD-code. -/
theorem reidemeisterEquiv_relabel (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) : ReidemeisterEquiv D (D.relabel half cross) :=
  (IsReidemeisterMove.relabel D half cross).reidemeisterEquiv

/-- Rotating the starting slot of a crossing gives a Reidemeister equivalent unoriented PD-code. -/
theorem reidemeisterEquiv_rotateCrossing (D : PDCode n) (i : Fin n) :
    ReidemeisterEquiv D (D.rotateCrossing i) :=
  (IsReidemeisterMove.rotateCrossing D i).reidemeisterEquiv

/-- Adding a kink to an arc gives a Reidemeister equivalent unoriented PD-code. -/
theorem reidemeisterEquiv_reidemeisterOne (D : PDCode n) (h : Fin (4 * n)) (b : Bool) :
    ReidemeisterEquiv D (D.reidemeisterOne h b) :=
  (IsReidemeisterMove.reidemeisterOne D h b).reidemeisterEquiv

/-- Adding a kink to a crossing-free circle gives a Reidemeister equivalent unoriented PD-code. -/
theorem reidemeisterEquiv_adjoinKink (D : PDCode n) (b : Bool) :
    ReidemeisterEquiv D.adjoinCircle (D.adjoinKink b) :=
  (IsReidemeisterMove.adjoinKink D b).reidemeisterEquiv

/-- Two-arc Reidemeister II clasp insertion gives a Reidemeister equivalent unoriented PD-code. -/
theorem reidemeisterEquiv_insertClasp (D : PDCode n) (p q : Fin (4 * n)) (b : Bool)
    (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p)
    (hpq : D.face (D.edgePair.val p) = D.face q ∨
      q ∉ MulAction.orbit D.toPermutationTriple.monodromyGroup p) :
    ReidemeisterEquiv D (D.insertClasp p q b hqp hqe) :=
  (IsReidemeisterMove.insertClasp D p q b hqp hqe hpq).reidemeisterEquiv

/-- Circle-and-arc Reidemeister II clasp insertion gives a Reidemeister equivalent PD-code. -/
theorem reidemeisterEquiv_insertCircleClasp (D : PDCode n) (p : Fin (4 * n)) (b : Bool) :
    ReidemeisterEquiv D.adjoinCircle (D.insertCircleClasp p b) :=
  (IsReidemeisterMove.insertCircleClasp D p b).reidemeisterEquiv

/-- Two-circle Reidemeister II clasp insertion gives a Reidemeister equivalent PD-code. -/
theorem reidemeisterEquiv_adjoinTwoCircleClasp (D : PDCode n) (b : Bool) :
    ReidemeisterEquiv D.adjoinCircle.adjoinCircle (D.adjoinTwoCircleClasp b) :=
  (IsReidemeisterMove.adjoinTwoCircleClasp D b).reidemeisterEquiv

/-- Performing a Reidemeister III triangle move gives a Reidemeister equivalent PD-code. -/
theorem reidemeisterEquiv_reidemeisterThree (D : PDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.HasReidemeisterThreeTriangle c) : ReidemeisterEquiv D (D.reidemeisterThree c) :=
  (IsReidemeisterMove.reidemeisterThree D c h).reidemeisterEquiv

end ReidemeisterEquivAPI

/-! ### Symmetries and invariants on unoriented PD-codes -/

section UnorientedInvariants
variable {n m : ℕ} {D : PDCode n} {D' : PDCode m}

private theorem face_or_not_mem_orbit_mirror {p q : Fin (4 * n)}
    (hpq : D.face (D.edgePair.val p) = D.face q ∨
      q ∉ MulAction.orbit D.toPermutationTriple.monodromyGroup p) :
    D.mirror.face (D.mirror.edgePair.val p) = D.mirror.face q ∨
      q ∉ MulAction.orbit D.mirror.toPermutationTriple.monodromyGroup p := by
  rcases hpq with hface | hcomp
  · left; simpa only [face_eq_face_iff, mirror_edgePair, facePerm_mirror] using hface
  · right; rwa [toPermutationTriple_mirror]

/-- Mirror reflection carries every elementary unoriented Reidemeister move to one. -/
theorem IsReidemeisterMove.mirror (h : IsReidemeisterMove ⟨n, D⟩ ⟨m, D'⟩) :
    IsReidemeisterMove ⟨n, D.mirror⟩ ⟨m, D'.mirror⟩ := by
  cases h with
  | relabel D half cross => simpa only [mirror_relabel] using .relabel D.mirror half cross
  | rotateCrossing D i => simpa only [mirror_rotateCrossing] using .rotateCrossing D.mirror i
  | reidemeisterOne D p b =>
      simpa only [mirror_reidemeisterOne] using .reidemeisterOne D.mirror p (!b)
  | adjoinKink D b =>
      simpa only [mirror_adjoinCircle, mirror_adjoinKink] using .adjoinKink D.mirror (!b)
  | insertClasp D p q b hqp hqe hpq =>
      simpa only [mirror_insertClasp] using .insertClasp D.mirror p q (!b) hqp
        (by simpa using hqe) (face_or_not_mem_orbit_mirror hpq)
  | insertCircleClasp D p b =>
      simpa only [mirror_adjoinCircle, mirror_insertCircleClasp] using
        .insertCircleClasp D.mirror p (!b)
  | adjoinTwoCircleClasp D b =>
      simpa only [mirror_adjoinCircle, mirror_adjoinTwoCircleClasp] using
        .adjoinTwoCircleClasp D.mirror (!b)
  | reidemeisterThree D c htri =>
      simpa only [mirror_reidemeisterThree] using
        .reidemeisterThree D.mirror c (by simpa using htri)

/-- Mirror reflection carries every elementary unoriented regular move to one. -/
theorem IsRegularMove.mirror (h : IsRegularMove ⟨n, D⟩ ⟨m, D'⟩) :
    IsRegularMove ⟨n, D.mirror⟩ ⟨m, D'.mirror⟩ := ⟨h.1.mirror, h.2⟩

/-- Mirror reflection preserves unoriented regular isotopy. -/
theorem RegularEquiv.mirror (h : RegularEquiv D D') : RegularEquiv D.mirror D'.mirror :=
  eqvGen_map (Sigma.map id fun _ ↦ PDCode.mirror) (fun _ _ ↦ IsRegularMove.mirror) h

/-- Mirror reflection preserves and reflects unoriented regular isotopy. -/
@[simp] theorem regularEquiv_mirror_iff : RegularEquiv D.mirror D'.mirror ↔ RegularEquiv D D' :=
  ⟨fun h ↦ by simpa only [mirror_mirror] using h.mirror, RegularEquiv.mirror⟩

/-- Mirror reflection preserves unoriented Reidemeister equivalence. -/
theorem ReidemeisterEquiv.mirror (h : ReidemeisterEquiv D D') :
    ReidemeisterEquiv D.mirror D'.mirror :=
  eqvGen_map (Sigma.map id fun _ ↦ PDCode.mirror) (fun _ _ ↦ IsReidemeisterMove.mirror) h

/-- Mirror reflection preserves and reflects unoriented Reidemeister equivalence. -/
@[simp] theorem reidemeisterEquiv_mirror_iff :
    ReidemeisterEquiv D.mirror D'.mirror ↔ ReidemeisterEquiv D D' :=
  ⟨fun h ↦ by simpa only [mirror_mirror] using h.mirror, ReidemeisterEquiv.mirror⟩

/-- Adjoining a crossing-free circle leaves spherical planarity unchanged. -/
@[simp] theorem isPlanar_adjoinCircle (D : PDCode n) : D.adjoinCircle.IsPlanar ↔ D.IsPlanar := by
  have ht : D.adjoinCircle.toPermutationTriple = D.toPermutationTriple :=
    PermutationTriple.ext_of_two (by simp [crossingRotation_def]) (by simp)
  rw [isPlanar_def, isPlanar_def, ht]

/-- Every elementary unoriented Reidemeister move preserves spherical planarity. -/
theorem IsReidemeisterMove.isPlanar_iff {x y : Σ n, PDCode n} (h : IsReidemeisterMove x y) :
    x.2.IsPlanar ↔ y.2.IsPlanar := by
  cases h with
  | relabel | rotateCrossing | reidemeisterOne | adjoinKink | insertCircleClasp
  | adjoinTwoCircleClasp => simp
  | insertClasp _ _ _ _ _ _ hpq => simp [hpq]
  | reidemeisterThree D c h => exact (isPlanar_reidemeisterThree_iff D c h.arcs).symm

/-- Unoriented Reidemeister equivalent PD-codes are planar simultaneously. -/
theorem ReidemeisterEquiv.isPlanar_iff (h : ReidemeisterEquiv D D') : D.IsPlanar ↔ D'.IsPlanar :=
  h.induction (fun hm ↦ hm.isPlanar_iff) (fun _ ↦ Iff.rfl) (fun _ ih ↦ ih.symm)
    (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

/-- Unoriented regularly isotopic PD-codes are planar simultaneously. -/
theorem RegularEquiv.isPlanar_iff (h : RegularEquiv D D') : D.IsPlanar ↔ D'.IsPlanar :=
  h.reidemeisterEquiv.isPlanar_iff

/-- Every elementary unoriented Reidemeister move preserves the total number of link components. -/
theorem IsReidemeisterMove.componentCount_eq {x y : Σ n, PDCode n} (h : IsReidemeisterMove x y) :
    x.2.componentCount = y.2.componentCount := by
  rcases x with ⟨n, D⟩; rcases y with ⟨m, D'⟩
  cases h with
  | reidemeisterOne D p b => simp [PDCode.componentCount_eq]
  | insertClasp D p q b hqp hqe => simp [PDCode.componentCount_eq]
  | relabel | rotateCrossing | adjoinKink | insertCircleClasp | adjoinTwoCircleClasp
  | reidemeisterThree => simp

/-- Unoriented Reidemeister equivalent PD-codes have the same number of link components. -/
theorem ReidemeisterEquiv.componentCount_eq (h : ReidemeisterEquiv D D') :
    D.componentCount = D'.componentCount :=
  ReidemeisterEquiv.eq_of_isReidemeisterMove (fun x ↦ x.2.componentCount)
    (fun _ _ ↦ IsReidemeisterMove.componentCount_eq) h

/-- Unoriented regularly isotopic PD-codes have the same number of link components. -/
theorem RegularEquiv.componentCount_eq (h : RegularEquiv D D') :
    D.componentCount = D'.componentCount := h.reidemeisterEquiv.componentCount_eq

/-- Unoriented regular isotopy preserves the parity of the number of crossings (`n ≡ m [MOD 2]`). -/
theorem RegularEquiv.modEq_two (h : RegularEquiv D D') : n ≡ m [MOD 2] :=
  h.induction (fun hm ↦ hm.modEq_two) (fun _ ↦ Nat.ModEq.refl _) (fun _ ih ↦ ih.symm)
    (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

/-- Unoriented regular isotopy preserves evenness of the crossing count. -/
theorem RegularEquiv.even_iff (h : RegularEquiv D D') : Even n ↔ Even m := by
  have hm : n % 2 = m % 2 := h.modEq_two
  rw [Nat.even_iff, Nat.even_iff, hm]

/-- Every elementary unoriented regular move preserves the unnormalized Kauffman bracket over
every commutative ring. -/
theorem IsRegularMove.kauffmanBracket_eq {R : Type*} [CommRing R] {x y : Σ n, PDCode n}
    (h : IsRegularMove x y) (a : Rˣ) : x.2.kauffmanBracket a = y.2.kauffmanBracket a :=
  h.elim (motive := fun x y ↦ x.2.kauffmanBracket a = y.2.kauffmanBracket a)
    (fun D half cross ↦ (kauffmanBracket_relabel D a half cross).symm)
    (fun D i ↦ (kauffmanBracket_rotateCrossing D i a).symm)
    (fun D p q b hqp hqe _ ↦ (kauffmanBracket_insertClasp D p q b hqp hqe a).symm)
    (fun D p b ↦ (kauffmanBracket_insertCircleClasp D p b a).symm)
    (fun D b ↦ (kauffmanBracket_adjoinTwoCircleClasp D b a).symm)
    (fun D c htri ↦ (kauffmanBracket_reidemeisterThree D c htri a).symm)

/-- **Kauffman's regular-isotopy theorem for unoriented PD-codes**: the unnormalized Kauffman
bracket is invariant under unoriented regular isotopy over every commutative ring. -/
theorem RegularEquiv.kauffmanBracket_eq {R : Type*} [CommRing R] (h : RegularEquiv D D')
    (a : Rˣ) : D.kauffmanBracket a = D'.kauffmanBracket a :=
  RegularEquiv.eq_of_isRegularMove (fun x ↦ x.2.kauffmanBracket a)
    (fun _ _ hm ↦ hm.kauffmanBracket_eq a) h

private theorem neg_bif_pow_three_eq_zpow {R : Type*} [CommRing R] (b : Bool) (a : Rˣ) :
    (-(((bif b then a else a⁻¹ : Rˣ) : R) ^ 3)) =
      (((-a ^ 3) ^ (if b then 1 else -1 : ℤ) : Rˣ) : R) := by cases b <;> simp

/-- Every elementary unoriented Reidemeister move multiplies the unnormalized Kauffman bracket by
`(-a ^ 3) ^ k` for a universal exponent `k ∈ { -1, 0, 1 }` independent of `R` and `a`. -/
theorem IsReidemeisterMove.exists_kauffmanBracket_eq {x y : Σ n, PDCode n}
    (h : IsReidemeisterMove x y) :
    ∃ k : ℤ, ∀ {R : Type u} [CommRing R] (a : Rˣ),
      y.2.kauffmanBracket a = (((-a ^ 3) ^ k : Rˣ) : R) * x.2.kauffmanBracket a := by
  by_cases hmod : x.1 ≡ y.1 [MOD 2]
  · exact ⟨0, fun a ↦ by simpa using (IsRegularMove.kauffmanBracket_eq ⟨h, hmod⟩ a).symm⟩
  · cases h with
    | reidemeisterOne D p b =>
        exact ⟨if b then 1 else -1, fun a ↦ by
          rw [kauffmanBracket_reidemeisterOne, neg_bif_pow_three_eq_zpow]⟩
    | adjoinKink D b =>
        exact ⟨if b then 1 else -1, fun a ↦ by
          rw [kauffmanBracket_adjoinKink, neg_bif_pow_three_eq_zpow]⟩
    | relabel _ _ cross =>
        obtain rfl : _ = _ := by simpa using Fintype.card_congr cross
        exact absurd .rfl hmod
    | rotateCrossing | reidemeisterThree => exact absurd .rfl hmod
    | insertClasp | insertCircleClasp | adjoinTwoCircleClasp =>
        exact absurd (Nat.add_mod_right _ 2).symm hmod

/-- Under unoriented Reidemeister equivalence, the unnormalized Kauffman bracket changes by a
single universal framing power `(-a ^ 3) ^ k` (`k : ℤ`) uniformly over all rings `R` and `a`. -/
theorem ReidemeisterEquiv.exists_kauffmanBracket_eq (h : ReidemeisterEquiv D D') :
    ∃ k : ℤ, ∀ {R : Type u} [CommRing R] (a : Rˣ),
      D'.kauffmanBracket a = (((-a ^ 3) ^ k : Rˣ) : R) * D.kauffmanBracket a := by
  refine ReidemeisterEquiv.induction
    (motive := fun x y ↦ ∃ k : ℤ, ∀ {R : Type u} [CommRing R] (a : Rˣ),
      y.2.kauffmanBracket a = (((-a ^ 3) ^ k : Rˣ) : R) * x.2.kauffmanBracket a)
    (fun hm ↦ hm.exists_kauffmanBracket_eq) (fun _ ↦ ⟨0, fun _ ↦ by simp⟩)
    (fun _ ih ↦ ?_) (fun _ _ ih₁ ih₂ ↦ ?_) h
  · obtain ⟨k, hk⟩ := ih
    exact ⟨-k, fun a ↦ by
      rw [hk a, ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
        Units.val_one, one_mul]⟩
  · obtain ⟨k₁, hk₁⟩ := ih₁; obtain ⟨k₂, hk₂⟩ := ih₂
    exact ⟨k₂ + k₁, fun a ↦ by rw [hk₂ a, hk₁ a, ← mul_assoc, ← Units.val_mul, ← zpow_add]⟩

end UnorientedInvariants

end PDCode

/-! ### Oriented regular moves, hierarchy, symmetries, and invariants -/

namespace OrientedPDCode

/-- Elementary oriented regular moves: elementary oriented Reidemeister moves
(`TauCeti.OrientedPDCode.IsReidemeisterMove`) preserving crossing count modulo `2`, equivalently
omitting `reidemeisterOne` and `adjoinKink`. -/
def IsRegularMove (x y : Σ n, OrientedPDCode n) : Prop :=
  IsReidemeisterMove x y ∧ x.1 ≡ y.1 [MOD 2]

/-- Defining characterization of `TauCeti.OrientedPDCode.IsRegularMove`. -/
theorem isRegularMove_def (x y : Σ n, OrientedPDCode n) :
    IsRegularMove x y ↔ IsReidemeisterMove x y ∧ x.1 ≡ y.1 [MOD 2] := Iff.rfl

/-- An elementary oriented regular move is a parity-preserving oriented Reidemeister move. -/
@[grind =] theorem isRegularMove_iff (x y : Σ n, OrientedPDCode n) :
    IsRegularMove x y ↔ IsReidemeisterMove x y ∧ x.1 ≡ y.1 [MOD 2] := Iff.rfl

namespace IsRegularMove

/-- Every elementary oriented regular move is an elementary oriented Reidemeister move. -/
theorem isReidemeisterMove {x y : Σ n, OrientedPDCode n} (h : IsRegularMove x y) :
    IsReidemeisterMove x y := h.1

/-- Every elementary oriented regular move preserves crossing count modulo `2`. -/
theorem modEq_two {x y : Σ n, OrientedPDCode n} (h : IsRegularMove x y) : x.1 ≡ y.1 [MOD 2] := h.2

/-- Relabelling half-edges and crossings is an elementary oriented regular move. -/
theorem relabel {n m : ℕ} (D : OrientedPDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) : IsRegularMove ⟨n, D⟩ ⟨m, D.relabel half cross⟩ :=
  ⟨.relabel D half cross, (by simpa using Fintype.card_congr cross : n = m) ▸ .rfl⟩

/-- Rotating the starting slot of crossing `i` is an elementary oriented regular move. -/
theorem rotateCrossing {n : ℕ} (D : OrientedPDCode n) (i : Fin n) :
    IsRegularMove ⟨n, D⟩ ⟨n, D.rotateCrossing i⟩ := ⟨.rotateCrossing D i, .rfl⟩

/-- Oriented two-arc Reidemeister II clasp insertion is an elementary oriented regular move. -/
theorem insertClasp {n : ℕ} (D : OrientedPDCode n) (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p)
    (hqe : q ≠ D.edgePair.val p)
    (hpq : D.face (D.edgePair.val p) = D.face q ∨
      q ∉ MulAction.orbit D.toPermutationTriple.monodromyGroup p) :
    IsRegularMove ⟨n, D⟩ ⟨n + 2, D.insertClasp p q b hqp hqe⟩ :=
  ⟨.insertClasp D p q b hqp hqe hpq, (Nat.add_mod_right n 2).symm⟩

/-- Oriented circle-and-arc Reidemeister II clasp insertion is an elementary regular move. -/
theorem insertCircleClasp {n : ℕ} (D : OrientedPDCode n) (p : Fin (4 * n)) (o b : Bool) :
    IsRegularMove ⟨n, D.adjoinCircle o⟩ ⟨n + 2, D.insertCircleClasp p o b⟩ :=
  ⟨.insertCircleClasp D p o b, (Nat.add_mod_right n 2).symm⟩

/-- Oriented two-circle Reidemeister II clasp insertion is an elementary oriented regular move. -/
theorem adjoinTwoCircleClasp {n : ℕ} (D : OrientedPDCode n) (o₁ o₂ b : Bool) :
    IsRegularMove ⟨n, (D.adjoinCircle o₁).adjoinCircle o₂⟩
      ⟨n + 2, D.adjoinTwoCircleClasp o₁ o₂ b⟩ :=
  ⟨.adjoinTwoCircleClasp D o₁ o₂ b, (Nat.add_mod_right n 2).symm⟩

/-- Oriented Reidemeister III triangle slide is an elementary oriented regular move. -/
theorem reidemeisterThree {n : ℕ} (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.HasReidemeisterThreeTriangle c) : IsRegularMove ⟨n, D⟩ ⟨n, D.reidemeisterThree c⟩ :=
  ⟨.reidemeisterThree D c h, .rfl⟩

/-- Six-case eliminator for `TauCeti.OrientedPDCode.IsRegularMove`, ruling out `reidemeisterOne`
and `adjoinKink` by crossing-count parity. -/
theorem elim {motive : (Σ n, OrientedPDCode n) → (Σ n, OrientedPDCode n) → Prop}
    (relabel : ∀ {n m} (D : OrientedPDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
      (cross : Fin n ≃ Fin m), motive ⟨n, D⟩ ⟨m, D.relabel half cross⟩)
    (rotateCrossing : ∀ {n} (D : OrientedPDCode n) (i : Fin n),
      motive ⟨n, D⟩ ⟨n, D.rotateCrossing i⟩)
    (insertClasp : ∀ {n} (D : OrientedPDCode n) (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p)
      (hqe : q ≠ D.edgePair.val p), (D.face (D.edgePair.val p) = D.face q ∨
        q ∉ MulAction.orbit D.toPermutationTriple.monodromyGroup p) →
      motive ⟨n, D⟩ ⟨n + 2, D.insertClasp p q b hqp hqe⟩)
    (insertCircleClasp : ∀ {n} (D : OrientedPDCode n) (p : Fin (4 * n)) (o b : Bool),
      motive ⟨n, D.adjoinCircle o⟩ ⟨n + 2, D.insertCircleClasp p o b⟩)
    (adjoinTwoCircleClasp : ∀ {n} (D : OrientedPDCode n) (o₁ o₂ b : Bool),
      motive ⟨n, (D.adjoinCircle o₁).adjoinCircle o₂⟩ ⟨n + 2, D.adjoinTwoCircleClasp o₁ o₂ b⟩)
    (reidemeisterThree : ∀ {n} (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n),
      D.HasReidemeisterThreeTriangle c → motive ⟨n, D⟩ ⟨n, D.reidemeisterThree c⟩)
    {x y : Σ n, OrientedPDCode n} (h : IsRegularMove x y) : motive x y := by
  rcases h with ⟨hmove, hmod⟩
  cases hmove with
  | relabel D half cross => exact relabel D half cross
  | rotateCrossing D i => exact rotateCrossing D i
  | reidemeisterOne | adjoinKink => dsimp [Nat.ModEq] at hmod; omega
  | insertClasp D p q b hqp hqe hpq => exact insertClasp D p q b hqp hqe hpq
  | insertCircleClasp D p o b => exact insertCircleClasp D p o b
  | adjoinTwoCircleClasp D o₁ o₂ b => exact adjoinTwoCircleClasp D o₁ o₂ b
  | reidemeisterThree D c htri => exact reidemeisterThree D c htri

end IsRegularMove

/-- **Oriented regular isotopy** of oriented planar-diagram codes, generated by
`TauCeti.OrientedPDCode.IsRegularMove`. -/
def RegularEquiv {n m : ℕ} (D : OrientedPDCode n) (D' : OrientedPDCode m) : Prop :=
  Relation.EqvGen IsRegularMove ⟨n, D⟩ ⟨m, D'⟩

/-- Defining characterization of `TauCeti.OrientedPDCode.RegularEquiv` via `Relation.EqvGen`. -/
theorem regularEquiv_def {n m : ℕ} (D : OrientedPDCode n) (D' : OrientedPDCode m) :
    RegularEquiv D D' ↔ Relation.EqvGen IsRegularMove ⟨n, D⟩ ⟨m, D'⟩ := Iff.rfl

section OrientedRegularAPI
variable {n m k : ℕ}

namespace RegularEquiv

/-- Every oriented PD-code is regularly isotopic to itself. -/
@[refl] theorem refl (D : OrientedPDCode n) : RegularEquiv D D := Relation.EqvGen.refl _

/-- Oriented regular isotopy is symmetric. -/
@[symm] theorem symm {D : OrientedPDCode n} {D' : OrientedPDCode m} (h : RegularEquiv D D') :
    RegularEquiv D' D := Relation.EqvGen.symm _ _ h

/-- Oriented regular isotopy is transitive. -/
@[trans] theorem trans {D : OrientedPDCode n} {D' : OrientedPDCode m} {D'' : OrientedPDCode k}
    (h : RegularEquiv D D') (h' : RegularEquiv D' D'') : RegularEquiv D D'' :=
  Relation.EqvGen.trans _ _ _ h h'

/-- Elimination principle for `TauCeti.OrientedPDCode.RegularEquiv`. -/
theorem induction {motive : (Σ n, OrientedPDCode n) → (Σ n, OrientedPDCode n) → Prop}
    (move : ∀ {x y}, IsRegularMove x y → motive x y) (refl : ∀ x, motive x x)
    (symm : ∀ {x y : Σ n, OrientedPDCode n}, RegularEquiv x.2 y.2 → motive x y → motive y x)
    (trans : ∀ {x y z : Σ n, OrientedPDCode n}, RegularEquiv x.2 y.2 →
      RegularEquiv y.2 z.2 → motive x y → motive y z → motive x z)
    {D : OrientedPDCode n} {D' : OrientedPDCode m} (h : RegularEquiv D D') :
    motive ⟨n, D⟩ ⟨m, D'⟩ :=
  Relation.EqvGen.rec (motive := fun x y _ ↦ motive x y)
    (fun _ _ ↦ move) refl (fun _ _ ↦ symm) (fun _ _ _ ↦ trans) h

/-- Any quantity preserved by every oriented regular move is regular-isotopy invariant. -/
theorem eq_of_isRegularMove {α : Sort*} (f : (Σ n, OrientedPDCode n) → α)
    (hf : ∀ x y, IsRegularMove x y → f x = f y) {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (h : RegularEquiv D D') : f ⟨n, D⟩ = f ⟨m, D'⟩ :=
  congrArg (Quot.lift f hf) (Quot.eqvGen_sound h)

end RegularEquiv

/-- Every elementary oriented regular move yields an oriented regular isotopy. -/
theorem IsRegularMove.regularEquiv {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (h : IsRegularMove ⟨n, D⟩ ⟨m, D'⟩) : RegularEquiv D D' := Relation.EqvGen.rel _ _ h

/-- Relabelling half-edges and crossings gives a regularly isotopic oriented PD-code. -/
theorem regularEquiv_relabel (D : OrientedPDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) : RegularEquiv D (D.relabel half cross) :=
  (IsRegularMove.relabel D half cross).regularEquiv

/-- Rotating the starting slot of a crossing gives a regularly isotopic oriented PD-code. -/
theorem regularEquiv_rotateCrossing (D : OrientedPDCode n) (i : Fin n) :
    RegularEquiv D (D.rotateCrossing i) := (IsRegularMove.rotateCrossing D i).regularEquiv

/-- Oriented two-arc Reidemeister II clasp insertion gives a regularly isotopic PD-code. -/
theorem regularEquiv_insertClasp (D : OrientedPDCode n) (p q : Fin (4 * n)) (b : Bool)
    (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p)
    (hpq : D.face (D.edgePair.val p) = D.face q ∨
      q ∉ MulAction.orbit D.toPermutationTriple.monodromyGroup p) :
    RegularEquiv D (D.insertClasp p q b hqp hqe) :=
  (IsRegularMove.insertClasp D p q b hqp hqe hpq).regularEquiv

/-- Oriented circle-and-arc Reidemeister II clasp insertion gives a regularly isotopic PD-code. -/
theorem regularEquiv_insertCircleClasp (D : OrientedPDCode n) (p : Fin (4 * n)) (o b : Bool) :
    RegularEquiv (D.adjoinCircle o) (D.insertCircleClasp p o b) :=
  (IsRegularMove.insertCircleClasp D p o b).regularEquiv

/-- Oriented two-circle Reidemeister II clasp insertion gives a regularly isotopic PD-code. -/
theorem regularEquiv_adjoinTwoCircleClasp (D : OrientedPDCode n) (o₁ o₂ b : Bool) :
    RegularEquiv ((D.adjoinCircle o₁).adjoinCircle o₂) (D.adjoinTwoCircleClasp o₁ o₂ b) :=
  (IsRegularMove.adjoinTwoCircleClasp D o₁ o₂ b).regularEquiv

/-- Performing an oriented Reidemeister III triangle move gives a regularly isotopic PD-code. -/
theorem regularEquiv_reidemeisterThree (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.HasReidemeisterThreeTriangle c) : RegularEquiv D (D.reidemeisterThree c) :=
  (IsRegularMove.reidemeisterThree D c h).regularEquiv

end OrientedRegularAPI

section HierarchyAndInvariants
variable {n m : ℕ} {D : OrientedPDCode n} {D' : OrientedPDCode m}

/-- Oriented regular isotopy implies oriented Reidemeister equivalence. -/
theorem RegularEquiv.reidemeisterEquiv (h : RegularEquiv D D') : ReidemeisterEquiv D D' :=
  (reidemeisterEquiv_def D D').mpr (eqvGen_map id (fun _ _ ↦ IsRegularMove.isReidemeisterMove) h)

/-- Forgetting orientations carries an elementary oriented Reidemeister move to an unoriented
one. -/
theorem IsReidemeisterMove.toPDCode {x y : Σ n, OrientedPDCode n} (h : IsReidemeisterMove x y) :
    PDCode.IsReidemeisterMove ⟨x.1, x.2.toPDCode⟩ ⟨y.1, y.2.toPDCode⟩ := by
  cases h with
  | relabel D half cross => simpa only [relabel_toPDCode] using .relabel D.toPDCode half cross
  | rotateCrossing D i => simpa only [toPDCode_rotateCrossing] using .rotateCrossing D.toPDCode i
  | reidemeisterOne D p b =>
      simpa only [toPDCode_reidemeisterOne] using .reidemeisterOne D.toPDCode p b
  | adjoinKink D o b =>
      simpa only [toPDCode_adjoinCircle, toPDCode_adjoinKink] using .adjoinKink D.toPDCode b
  | insertClasp D p q b hqp hqe hpq =>
      simpa only [toPDCode_insertClasp] using .insertClasp D.toPDCode p q b hqp hqe hpq
  | insertCircleClasp D p o b =>
      simpa only [toPDCode_adjoinCircle, toPDCode_insertCircleClasp] using
        .insertCircleClasp D.toPDCode p b
  | adjoinTwoCircleClasp D o₁ o₂ b =>
      simpa only [toPDCode_adjoinCircle, toPDCode_adjoinTwoCircleClasp] using
        .adjoinTwoCircleClasp D.toPDCode b
  | reidemeisterThree D c h =>
      simpa only [toPDCode_reidemeisterThree] using .reidemeisterThree D.toPDCode c h

/-- Forgetting orientations carries oriented Reidemeister equivalence to unoriented Reidemeister
equivalence. -/
theorem ReidemeisterEquiv.toPDCode (h : ReidemeisterEquiv D D') :
    PDCode.ReidemeisterEquiv D.toPDCode D'.toPDCode :=
  eqvGen_map (Sigma.map id fun _ ↦ OrientedPDCode.toPDCode)
    (fun _ _ ↦ IsReidemeisterMove.toPDCode) ((reidemeisterEquiv_def D D').mp h)

/-- Forgetting orientations carries an elementary oriented regular move to an unoriented one. -/
theorem IsRegularMove.toPDCode {x y : Σ n, OrientedPDCode n} (h : IsRegularMove x y) :
    PDCode.IsRegularMove ⟨x.1, x.2.toPDCode⟩ ⟨y.1, y.2.toPDCode⟩ := ⟨h.1.toPDCode, h.2⟩

/-- Forgetting orientations carries oriented regular isotopy to unoriented regular isotopy. -/
theorem RegularEquiv.toPDCode (h : RegularEquiv D D') :
    PDCode.RegularEquiv D.toPDCode D'.toPDCode :=
  eqvGen_map (Sigma.map id fun _ ↦ OrientedPDCode.toPDCode) (fun _ _ ↦ IsRegularMove.toPDCode) h

/-- Mirror reflection carries every elementary oriented regular move to one. -/
theorem IsRegularMove.mirror (h : IsRegularMove ⟨n, D⟩ ⟨m, D'⟩) :
    IsRegularMove ⟨n, D.mirror⟩ ⟨m, D'.mirror⟩ := ⟨h.1.mirror, h.2⟩

/-- Mirror reflection preserves oriented regular isotopy. -/
theorem RegularEquiv.mirror (h : RegularEquiv D D') : RegularEquiv D.mirror D'.mirror :=
  eqvGen_map (Sigma.map id fun _ ↦ OrientedPDCode.mirror) (fun _ _ ↦ IsRegularMove.mirror) h

/-- Mirror reflection preserves and reflects oriented regular isotopy. -/
@[simp] theorem regularEquiv_mirror_iff : RegularEquiv D.mirror D'.mirror ↔ RegularEquiv D D' :=
  ⟨fun h ↦ by simpa only [mirror_mirror] using h.mirror, RegularEquiv.mirror⟩

/-- Global orientation reversal carries every elementary oriented regular move to one. -/
theorem IsRegularMove.reverse (h : IsRegularMove ⟨n, D⟩ ⟨m, D'⟩) :
    IsRegularMove ⟨n, D.reverse⟩ ⟨m, D'.reverse⟩ := ⟨h.1.reverse, h.2⟩

/-- Global orientation reversal preserves oriented regular isotopy. -/
theorem RegularEquiv.reverse (h : RegularEquiv D D') : RegularEquiv D.reverse D'.reverse :=
  eqvGen_map (Sigma.map id fun _ ↦ OrientedPDCode.reverse) (fun _ _ ↦ IsRegularMove.reverse) h

/-- Global orientation reversal preserves and reflects oriented regular isotopy. -/
@[simp] theorem regularEquiv_reverse_iff :
    RegularEquiv D.reverse D'.reverse ↔ RegularEquiv D D' :=
  ⟨fun h ↦ by simpa only [reverse_reverse] using h.reverse, RegularEquiv.reverse⟩

/-- Every elementary oriented regular move preserves the diagram writhe. -/
theorem IsRegularMove.writhe_eq {x y : Σ n, OrientedPDCode n} (h : IsRegularMove x y) :
    x.2.writhe = y.2.writhe :=
  h.elim (motive := fun x y ↦ x.2.writhe = y.2.writhe)
    (fun _ _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ _ _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    (fun D c htri ↦ (writhe_reidemeisterThree D c htri.arcs).symm)

/-- **Oriented writhe is an invariant of oriented regular isotopy.** -/
theorem RegularEquiv.writhe_eq (h : RegularEquiv D D') : D.writhe = D'.writhe :=
  RegularEquiv.eq_of_isRegularMove (fun x ↦ x.2.writhe) (fun _ _ ↦ IsRegularMove.writhe_eq) h

/-- Oriented regular isotopy preserves the parity of the crossing count (`n ≡ m [MOD 2]`). -/
theorem RegularEquiv.modEq_two (h : RegularEquiv D D') : n ≡ m [MOD 2] := h.toPDCode.modEq_two

/-- Oriented regular isotopy preserves the unnormalized Kauffman bracket over every ring. -/
theorem RegularEquiv.kauffmanBracket_eq {R : Type*} [CommRing R] (h : RegularEquiv D D')
    (a : Rˣ) : D.toPDCode.kauffmanBracket a = D'.toPDCode.kauffmanBracket a :=
  h.toPDCode.kauffmanBracket_eq a

/-- Oriented regular isotopy preserves the writhe-normalized Kauffman bracket over every ring. -/
theorem RegularEquiv.normalizedKauffmanBracket_eq {R : Type*} [CommRing R]
    (h : RegularEquiv D D') (a : Rˣ) :
    D.normalizedKauffmanBracket a = D'.normalizedKauffmanBracket a :=
  h.reidemeisterEquiv.normalizedKauffmanBracket_eq a

/-- Oriented regular isotopy preserves the Jones polynomial. -/
theorem RegularEquiv.jonesPolynomial_eq (h : RegularEquiv D D') :
    D.jonesPolynomial = D'.jonesPolynomial := h.reidemeisterEquiv.jonesPolynomial_eq

/-- Oriented regular isotopy preserves the number of link components. -/
theorem RegularEquiv.componentCount_eq (h : RegularEquiv D D') :
    D.componentCount = D'.componentCount := h.reidemeisterEquiv.componentCount_eq

/-- Oriented regular isotopy preserves spherical planarity of the underlying PD-code. -/
theorem RegularEquiv.isPlanar_iff (h : RegularEquiv D D') :
    D.toPDCode.IsPlanar ↔ D'.toPDCode.IsPlanar := h.toPDCode.isPlanar_iff

/-- Oriented regular isotopy preserves all elementary ideals of the Alexander module. -/
theorem RegularEquiv.elementaryIdeal_eq (h : RegularEquiv D D') (k : ℕ) :
    D.elementaryIdeal k = D'.elementaryIdeal k := h.reidemeisterEquiv.elementaryIdeal_eq k

end HierarchyAndInvariants

/-! ### Non-vacuity and strict separation witnesses -/

/-- Adjoining a crossing-free circle of orientation `o` to `empty` gives `unknot o`. -/
@[simp] theorem empty_adjoinCircle_eq_unknot (o : Bool) : empty.adjoinCircle o = unknot o := by
  rw [eq_unlink (empty.adjoinCircle o), eq_unlink (unknot o)]; congr 1; simp

private theorem empty_adjoinKink_true_true : empty.adjoinKink true true = positiveKink := by
  have hs (s : Fin 4) : PDCode.halfEdgeSuccEquiv 0 (.inr s) = PDCode.crossingSlotEquiv 1 (0, s) :=
    (PDCode.crossingSlotEquiv_succ_last s).symm
  have hsurj (P : Fin (4 * 1) → Prop) (h : ∀ s, P (PDCode.halfEdgeSuccEquiv 0 (.inr s)))
      (x : Fin (4 * 1)) : P x := by
    obtain ⟨y | s, rfl⟩ := (PDCode.halfEdgeSuccEquiv 0).surjective x; exacts [y.elim0, h s]
  apply OrientedPDCode.ext
  · apply PDCode.ext
    · exact Equiv.ext (hsurj _ fun s ↦ by simp)
    · exact Subtype.ext (Equiv.ext (hsurj _ fun s ↦ by
        rw [toPDCode_adjoinKink, PDCode.adjoinKink_edgePair_inr, toPDCode_positiveKink, hs, hs,
          PDCode.kink_edgePair_apply]))
    · simp [← empty.card_crossinglessComponents]
    · funext i; obtain rfl : i = Fin.last 0 := Fin.ext (by omega)
      rw [toPDCode_adjoinKink, PDCode.adjoinKink_overPair, Fin.snoc_last,
        toPDCode_positiveKink, PDCode.kink_overPair]
  · refine funext (hsurj _ fun s ↦ ?_)
    rw [orientation_adjoinKink_inr, orientation_positiveKink]
    have hv (t : Fin 4) : (PDCode.halfEdgeSuccEquiv 0 (.inr t)).val = t.val := by
      simpa using PDCode.halfEdgeSuccEquiv_apply_inr_val (n := 0) t
    fin_cases s <;> simp [Fin.ext_iff, hv]
  · simp

private theorem relabel_empty_disjointUnion {m : ℕ} (E : OrientedPDCode m) :
    (empty.disjointUnion E).relabel (finCongr (by omega)) (finCongr (Nat.zero_add m)) = E := by
  let half : Fin (4 * (0 + m)) ≃ Fin (4 * m) := finCongr (by omega)
  let cross : Fin (0 + m) ≃ Fin m := finCongr (Nat.zero_add m)
  have heq (x : Fin (4 * m)) : PDCode.disjointUnionHalfEdgeEquiv 0 m (.inr x) = half.symm x := by
    obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv m).surjective x
    rw [PDCode.disjointUnionHalfEdgeEquiv_inr_crossingSlot]
    exact Fin.ext (by simp [half, PDCode.crossingSlotEquiv_apply_val])
  have hnat (i : Fin m) : cross.symm i = Fin.natAdd 0 i := Fin.ext (by simp [cross])
  apply OrientedPDCode.ext
  · apply PDCode.ext
    · refine Equiv.ext fun x ↦ ?_
      obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv m).surjective x
      rw [relabel_toPDCode, ← PDCode.crossing_apply, PDCode.crossing_relabel,
        toPDCode_disjointUnion, hnat, PDCode.crossing_disjointUnion_natAdd, heq,
        Equiv.apply_symm_apply, PDCode.crossing_apply]
    · apply Subtype.ext; refine Equiv.ext fun x ↦ ?_
      rw [relabel_toPDCode, PDCode.relabel_edgePair, PerfectMatching.congr_val_apply,
        toPDCode_disjointUnion, PDCode.disjointUnion_edgePair_val, ← heq, Equiv.permCongr_apply,
        Equiv.symm_apply_apply, Equiv.Perm.sumCongr_apply, Sum.map_inr, heq,
        Equiv.apply_symm_apply]
    · simp [← empty.card_crossinglessComponents]
    · funext i
      rw [relabel_toPDCode, PDCode.relabel_overPair, hnat, toPDCode_disjointUnion,
        PDCode.disjointUnion_overPair_natAdd]
  · funext x; rw [relabel_orientation, ← heq, orientation_disjointUnion_inr]
  · simp

/-- The `1`-crossing positive kink `positiveKink` is Reidemeister equivalent to `unknot true`. -/
theorem reidemeisterEquiv_positiveKink_unknot : ReidemeisterEquiv positiveKink (unknot true) := by
  rw [← empty_adjoinKink_true_true, ← empty_adjoinCircle_eq_unknot]
  exact (reidemeisterEquiv_adjoinKink empty true true).symm

/-- `positiveKink` and its mirror `positiveKink.mirror` are oriented Reidemeister equivalent. -/
theorem reidemeisterEquiv_positiveKink_mirror :
    ReidemeisterEquiv positiveKink positiveKink.mirror := by
  have hm := reidemeisterEquiv_positiveKink_unknot.mirror
  rw [mirror_eq_self_of_zero_crossings] at hm
  exact reidemeisterEquiv_positiveKink_unknot.trans hm.symm

/-- Positive witness of oriented regular isotopy across distinct crossing counts (`0` vs. `2`):
`unlink (o₂ ::ₘ {o₁})` is regularly isotopic to `twoCircleClasp o₁ o₂ b`. -/
theorem regularEquiv_unlink_twoCircleClasp (o₁ o₂ b : Bool) :
    RegularEquiv (unlink (o₂ ::ₘ {o₁})) (twoCircleClasp o₁ o₂ b) := by
  have hunlink : (empty.adjoinCircle o₁).adjoinCircle o₂ = unlink (o₂ ::ₘ {o₁}) := by
    rw [eq_unlink ((empty.adjoinCircle o₁).adjoinCircle o₂)]; simp
  have hstep : RegularEquiv (unlink (o₂ ::ₘ {o₁})) (empty.adjoinTwoCircleClasp o₁ o₂ b) := by
    simpa only [hunlink] using regularEquiv_adjoinTwoCircleClasp empty o₁ o₂ b
  have hrel : RegularEquiv (empty.adjoinTwoCircleClasp o₁ o₂ b) (twoCircleClasp o₁ o₂ b) := by
    simpa only [adjoinTwoCircleClasp_def, relabel_empty_disjointUnion] using
      regularEquiv_relabel (empty.adjoinTwoCircleClasp o₁ o₂ b)
        (finCongr (by omega)) (finCongr (Nat.zero_add 2))
  exact hstep.trans hrel

end OrientedPDCode

namespace PDCode

/-- `PDCode.kink` is Reidemeister equivalent to `(OrientedPDCode.unknot true).toPDCode`. -/
theorem reidemeisterEquiv_kink_unknot :
    ReidemeisterEquiv kink (OrientedPDCode.unknot true).toPDCode := by
  simpa only [OrientedPDCode.toPDCode_positiveKink] using
    OrientedPDCode.reidemeisterEquiv_positiveKink_unknot.toPDCode

/-- No elementary unoriented Reidemeister move carries `PDCode.kink` to the empty PD-code, since
elementary Reidemeister moves preserve link component count. -/
theorem not_isReidemeisterMove_kink_empty :
    ¬ IsReidemeisterMove ⟨1, kink⟩ ⟨0, OrientedPDCode.empty.toPDCode⟩ := by
  intro h
  have hc : kink.componentCount = OrientedPDCode.empty.toPDCode.componentCount :=
    h.componentCount_eq
  have h1 : 0 < kink.componentCount := kink.componentCount_pos (by decide)
  have h0 : OrientedPDCode.empty.toPDCode.componentCount = 0 := by
    simp [componentCount_eq, ← OrientedPDCode.empty.card_crossinglessComponents]
  omega

/-- **Strictness across distinct crossing parities (unoriented)**: `PDCode.kink` is not regularly
isotopic to `(OrientedPDCode.unknot true).toPDCode`. -/
theorem not_regularEquiv_kink_unknot :
    ¬ RegularEquiv kink (OrientedPDCode.unknot true).toPDCode := by
  intro h
  have h3 := congrArg (fun f : ℤ[T;T⁻¹] ↦ f.coeff 3) (h.kauffmanBracket_eq (genericUnit ℤ))
  rw [kauffmanBracket_kink, kauffmanBracket_eq_jonesDelta_pow,
    ← (OrientedPDCode.unknot true).card_crossinglessComponents,
    OrientedPDCode.crossinglessComponents_unknot] at h3
  simp [T_pow, ← T_zero] at h3

/-- No elementary unoriented regular move carries `PDCode.kink` to
`(OrientedPDCode.unknot true).toPDCode`. -/
theorem not_isRegularMove_kink_unknot :
    ¬ IsRegularMove ⟨1, kink⟩ ⟨0, (OrientedPDCode.unknot true).toPDCode⟩ :=
  fun h ↦ not_regularEquiv_kink_unknot h.regularEquiv

/-- `PDCode.kink` and `PDCode.kink.mirror` are unoriented Reidemeister equivalent. -/
theorem reidemeisterEquiv_kink_mirror : ReidemeisterEquiv kink kink.mirror := by
  simpa only [OrientedPDCode.toPDCode_positiveKink, OrientedPDCode.mirror_toPDCode] using
    OrientedPDCode.reidemeisterEquiv_positiveKink_mirror.toPDCode

/-- **Strictness at equal crossing count `n = 1` (unoriented)**: `PDCode.kink` and
`PDCode.kink.mirror` are not regularly isotopic, since their brackets `-T³` and `-T⁻³` differ. -/
theorem not_regularEquiv_kink_mirror : ¬ RegularEquiv kink kink.mirror := by
  intro h
  have h3 := congrArg (fun f : ℤ[T;T⁻¹] ↦ f.coeff 3) (h.kauffmanBracket_eq (genericUnit ℤ))
  rw [kauffmanBracket_mirror, kauffmanBracket_kink, kauffmanBracket_kink] at h3
  simp [T_pow] at h3

/-- Positive witness of unoriented regular isotopy across distinct crossing counts (`0` vs. `2`):
two crossing-free circles are regularly isotopic to `twoCircleClasp b`. -/
theorem regularEquiv_adjoinCircle_twoCircleClasp (b : Bool) :
    RegularEquiv OrientedPDCode.empty.toPDCode.adjoinCircle.adjoinCircle (twoCircleClasp b) := by
  have hunlink : (OrientedPDCode.unlink (true ::ₘ {true})).toPDCode =
      OrientedPDCode.empty.toPDCode.adjoinCircle.adjoinCircle := by
    have h : (OrientedPDCode.empty.adjoinCircle true).adjoinCircle true =
        OrientedPDCode.unlink (true ::ₘ {true}) := by
      rw [OrientedPDCode.eq_unlink ((OrientedPDCode.empty.adjoinCircle true).adjoinCircle true)]
      simp
    simpa only [OrientedPDCode.toPDCode_adjoinCircle] using congrArg OrientedPDCode.toPDCode h.symm
  simpa only [hunlink, OrientedPDCode.toPDCode_twoCircleClasp] using
    (OrientedPDCode.regularEquiv_unlink_twoCircleClasp true true b).toPDCode

end PDCode

namespace OrientedPDCode

/-- **Strictness across distinct crossing parities (oriented)**: `positiveKink` is not oriented
regularly isotopic to `unknot true`. -/
theorem not_regularEquiv_positiveKink_unknot : ¬ RegularEquiv positiveKink (unknot true) :=
  fun h ↦ PDCode.not_regularEquiv_kink_unknot (by simpa using h.toPDCode)

/-- No elementary oriented regular move carries `positiveKink` to `unknot true`. -/
theorem not_isRegularMove_positiveKink_unknot :
    ¬ IsRegularMove ⟨1, positiveKink⟩ ⟨0, unknot true⟩ :=
  fun h ↦ not_regularEquiv_positiveKink_unknot h.regularEquiv

/-- **Strictness at equal crossing count `n = 1` (oriented)**: `positiveKink` is not oriented
regularly isotopic to `positiveKink.mirror`. -/
theorem not_regularEquiv_positiveKink_mirror : ¬ RegularEquiv positiveKink positiveKink.mirror :=
  fun h ↦ PDCode.not_regularEquiv_kink_mirror (by simpa using h.toPDCode)

end OrientedPDCode

end TauCeti
