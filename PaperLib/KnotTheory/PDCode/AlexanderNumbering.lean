module

public import PaperLib.KnotTheory.PDCode.Region.Basic

import PaperLib.KnotTheory.BraidWord.Planarity
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Alexander Numberings of Planar Oriented PD-Codes

This module defines integer Alexander numberings on the faces of an oriented planar diagram code
`D : TauCeti.OrientedPDCode n`, extracts the canonical incoming-left slot `leftInSlot` and
semiarc Alexander number `arcAlexanderNumber` at every crossing, and proves unconditionally that
every planar oriented PD-code (`D.toPDCode.IsPlanar`) admits an Alexander numbering.

The existence proof works via cellular cohomology of the underlying 4-valent ribbon graph over
`ℚ`: the 0-coboundary map on faces and the 1-coboundary (signed crossing-arc incidence) map form a
cochain complex whose first Betti number vanishes by Euler's formula `faceCount = n + 2 * c`. The
constant cocycle `1` therefore integrates to a rational face potential `lam₀ : D.Face → ℚ`, whose
pointwise floor `fun f ↦ ⌊lam₀ f⌋` yields an integer Alexander numbering via
`Int.floor_add_intCast`.

## Main declarations

- `TauCeti.OrientedPDCode.IsAlexanderNumbering`,
  `TauCeti.OrientedPDCode.isAlexanderNumbering_def`,
  `TauCeti.OrientedPDCode.isAlexanderNumbering_iff`: face-difference predicate for an integer
  Alexander numbering.
- `TauCeti.OrientedPDCode.leftInSlot`, `TauCeti.OrientedPDCode.eq_leftInSlot_iff`,
  `TauCeti.OrientedPDCode.isOver_leftInSlot`: canonical incoming-left slot at each crossing and its
  over/under relation with `crossingSign`.
- `TauCeti.OrientedPDCode.arcAlexanderNumber`,
  `TauCeti.OrientedPDCode.arcAlexanderNumber_edgePair`,
  `TauCeti.OrientedPDCode.arcAlexanderNumber_leftOut`,
  `TauCeti.OrientedPDCode.arcAlexanderNumber_rightOut`,
  `TauCeti.OrientedPDCode.arcAlexanderNumber_rightIn`: arc-invariant Alexander number and the exact
  `(k, k, k + 1, k + 1)` crossing-slot increment law.
- `TauCeti.OrientedPDCode.exists_isAlexanderNumbering`: every planar oriented PD-code admits an
  integer Alexander numbering.
- `KnotTheory.exists_isAlexanderNumbering_positiveKink`,
  `KnotTheory.exists_not_isAlexanderNumbering`: planar base case and non-planar
  sharpness counterexample.
-/

public section

namespace TauCeti.OrientedPDCode

open Equiv Equiv.Perm
open scoped Matrix

variable {n : ℕ}

/-! ### Definition and Canonical Crossing Slots -/

/-- An integer **Alexander numbering** on the faces of `D : OrientedPDCode n`: crossing any
oriented arc from its right face to its left face increments the face label by `1`.

Since `D.toPDCode.face h` is the face immediately to the left of the outward half-edge `h` and
`D.toPDCode.face (D.edgePair.val h)` is the face to its right, the condition reads
`lam (face h) - lam (face (edgePair h)) = 1` when `h` is outgoing (`orientation h = true`) and
`-1` when `h` is incoming (`orientation h = false`). -/
def IsAlexanderNumbering (D : OrientedPDCode n) (lam : D.toPDCode.Face → ℤ) : Prop :=
  ∀ h : Fin (4 * n),
    lam (D.toPDCode.face h) - lam (D.toPDCode.face (D.edgePair.val h)) =
      if D.orientation h then 1 else -1

/-- Definitional unfolding of `TauCeti.OrientedPDCode.IsAlexanderNumbering`. -/
theorem isAlexanderNumbering_def (D : OrientedPDCode n) (lam : D.toPDCode.Face → ℤ) :
    D.IsAlexanderNumbering lam =
      ∀ h : Fin (4 * n),
        lam (D.toPDCode.face h) - lam (D.toPDCode.face (D.edgePair.val h)) =
          if D.orientation h then 1 else -1 := by
  rfl

/-- Characterization of `TauCeti.OrientedPDCode.IsAlexanderNumbering`. -/
@[simp, grind =] theorem isAlexanderNumbering_iff (D : OrientedPDCode n)
    (lam : D.toPDCode.Face → ℤ) :
    D.IsAlexanderNumbering lam ↔
      ∀ h : Fin (4 * n),
        lam (D.toPDCode.face h) - lam (D.toPDCode.face (D.edgePair.val h)) =
          if D.orientation h then 1 else -1 := Iff.rfl

/-- The unique incoming-left slot `s : Fin 4` at crossing `i`: viewed with both strands pointing
downward, `s` is top-left (incoming), `s + 1` is bottom-left (outgoing), `s + 2` is bottom-right
(outgoing), and `s + 3` is top-right (incoming). -/
def leftInSlot (D : OrientedPDCode n) (i : Fin n) : Fin 4 :=
  match D.orientation (D.crossing i 0), D.orientation (D.crossing i 1) with
  | false, true  => 0
  | false, false => 1
  | true,  false => 2
  | true,  true  => 3

/-- Definitional unfolding of `TauCeti.OrientedPDCode.leftInSlot`. -/
theorem leftInSlot_def (D : OrientedPDCode n) (i : Fin n) :
    D.leftInSlot i =
      match D.orientation (D.crossing i 0), D.orientation (D.crossing i 1) with
      | false, true  => 0
      | false, false => 1
      | true,  false => 2
      | true,  true  => 3 := by
  rfl

private theorem orientation_leftInSlot_add (D : OrientedPDCode n) (i : Fin n) (k : Fin 4) :
    D.orientation (D.crossing i (D.leftInSlot i + k)) = decide (k = 1 ∨ k = 2) := by
  have h2 := D.orientation_crossing_of_add_two_eq i (s := 0) (t := 2) rfl
  have h3 := D.orientation_crossing_of_add_two_eq i (s := 1) (t := 3) rfl
  rw [leftInSlot_def]
  cases h0 : D.orientation (D.crossing i 0) <;>
    cases h1 : D.orientation (D.crossing i 1) <;> fin_cases k <;> simp_all

/-- Slot `leftInSlot i` is incoming (`orientation = false`). -/
theorem orientation_leftInSlot (D : OrientedPDCode n) (i : Fin n) :
    D.orientation (D.crossing i (D.leftInSlot i)) = false := by
  simpa using D.orientation_leftInSlot_add i 0

/-- Slot `leftInSlot i + 1` (bottom-left) is outgoing (`orientation = true`). -/
theorem orientation_leftInSlot_add_one (D : OrientedPDCode n) (i : Fin n) :
    D.orientation (D.crossing i (D.leftInSlot i + 1)) = true :=
  D.orientation_leftInSlot_add i 1

/-- Slot `leftInSlot i + 2` (bottom-right) is outgoing (`orientation = true`). -/
theorem orientation_leftInSlot_add_two (D : OrientedPDCode n) (i : Fin n) :
    D.orientation (D.crossing i (D.leftInSlot i + 2)) = true :=
  D.orientation_leftInSlot_add i 2

/-- Slot `leftInSlot i + 3` (top-right) is incoming (`orientation = false`). -/
theorem orientation_leftInSlot_add_three (D : OrientedPDCode n) (i : Fin n) :
    D.orientation (D.crossing i (D.leftInSlot i + 3)) = false :=
  D.orientation_leftInSlot_add i 3

/-- Characterization of `leftInSlot i` as the unique slot `s` that is incoming while `s + 1` is
outgoing. -/
theorem eq_leftInSlot_iff (D : OrientedPDCode n) (i : Fin n) (s : Fin 4) :
    s = D.leftInSlot i ↔
      D.orientation (D.crossing i s) = false ∧ D.orientation (D.crossing i (s + 1)) = true := by
  constructor
  · rintro rfl
    exact ⟨D.orientation_leftInSlot i, D.orientation_leftInSlot_add_one i⟩
  · rintro ⟨hs, hs1⟩
    have h2 := D.orientation_crossing_of_add_two_eq i (s := 0) (t := 2) rfl
    have h3 := D.orientation_crossing_of_add_two_eq i (s := 1) (t := 3) rfl
    rw [leftInSlot_def]
    cases h0 : D.orientation (D.crossing i 0) <;>
      cases h1 : D.orientation (D.crossing i 1) <;> fin_cases s <;> simp_all

/-- The incoming-left strand (`leftInSlot i`) is the over-strand iff the crossing is negative
(`crossingSign i = -1`), and the under-strand iff the crossing is positive (`crossingSign i = 1`).
-/
theorem isOver_leftInSlot (D : OrientedPDCode n) (i : Fin n) :
    D.isOver i (D.leftInSlot i) = decide (D.crossingSign i = -1) := by
  rw [leftInSlot_def, PDCode.isOver_def, crossingSign_def]
  cases hop : D.overPair i <;>
    cases h0 : D.orientation (D.crossing i 0) <;>
    cases h1 : D.orientation (D.crossing i 1) <;> decide

/-! ### Arc Alexander Numbers and Crossing Jump Laws -/

/-- The Alexander number of the oriented arc carrying half-edge `h`, equal to the Alexander number
of the face immediately to the right of the oriented arc. -/
def arcAlexanderNumber (D : OrientedPDCode n) (lam : D.toPDCode.Face → ℤ)
    (h : Fin (4 * n)) : ℤ :=
  if D.orientation h then lam (D.toPDCode.face (D.edgePair.val h)) else lam (D.toPDCode.face h)

/-- Definitional unfolding of `TauCeti.OrientedPDCode.arcAlexanderNumber`. -/
theorem arcAlexanderNumber_def (D : OrientedPDCode n) (lam : D.toPDCode.Face → ℤ)
    (h : Fin (4 * n)) :
    D.arcAlexanderNumber lam h =
      if D.orientation h then lam (D.toPDCode.face (D.edgePair.val h))
      else lam (D.toPDCode.face h) := by
  rfl

/-- `arcAlexanderNumber` is invariant under `edgePair`, so it depends only on the oriented arc. -/
@[simp, grind =] theorem arcAlexanderNumber_edgePair (D : OrientedPDCode n)
    (lam : D.toPDCode.Face → ℤ) (h : Fin (4 * n)) :
    D.arcAlexanderNumber lam (D.edgePair.val h) = D.arcAlexanderNumber lam h := by
  rw [arcAlexanderNumber_def, arcAlexanderNumber_def, D.orientation_edgePair,
    D.edgePair.prop.apply_apply]
  cases D.orientation h <;> rfl

private theorem face_edgePair_crossing_add_one (D : OrientedPDCode n) (i : Fin n) (s : Fin 4) :
    D.toPDCode.face (D.edgePair.val (D.crossing i (s + 1))) =
      D.toPDCode.face (D.crossing i s) := by
  have hfp : D.toPDCode.facePerm (D.crossing i s) = D.edgePair.val (D.crossing i (s + 1)) := by
    rw [PDCode.facePerm_apply, PDCode.crossing_apply, PDCode.crossingRotation_crossing]
  rw [← hfp, PDCode.face_facePerm]

/-- At every crossing `i`, the outgoing-left semiarc (`leftInSlot i + 1`) has the same Alexander
number as the incoming-left semiarc (`leftInSlot i`). -/
theorem arcAlexanderNumber_leftOut (D : OrientedPDCode n) (lam : D.toPDCode.Face → ℤ) (i : Fin n) :
    D.arcAlexanderNumber lam (D.crossing i (D.leftInSlot i + 1)) =
      D.arcAlexanderNumber lam (D.crossing i (D.leftInSlot i)) := by
  rw [arcAlexanderNumber_def, arcAlexanderNumber_def, D.orientation_leftInSlot_add_one,
    D.orientation_leftInSlot]
  simp only [↓reduceIte, Bool.false_eq_true]
  exact congrArg lam (face_edgePair_crossing_add_one D i (D.leftInSlot i))

/-- At every crossing `i`, the outgoing-right semiarc (`leftInSlot i + 2`) has Alexander number one
greater than the incoming-left semiarc (`leftInSlot i`). -/
theorem arcAlexanderNumber_rightOut {D : OrientedPDCode n} {lam : D.toPDCode.Face → ℤ}
    (hlam : D.IsAlexanderNumbering lam) (i : Fin n) :
    D.arcAlexanderNumber lam (D.crossing i (D.leftInSlot i + 2)) =
      D.arcAlexanderNumber lam (D.crossing i (D.leftInSlot i)) + 1 := by
  rw [arcAlexanderNumber_def, arcAlexanderNumber_def, D.orientation_leftInSlot_add_two,
    D.orientation_leftInSlot]
  simp only [↓reduceIte, Bool.false_eq_true]
  have hstep : D.leftInSlot i + 2 = (D.leftInSlot i + 1) + 1 := by abel
  rw [hstep, face_edgePair_crossing_add_one]
  have hdiff := hlam (D.crossing i (D.leftInSlot i + 1))
  simp only [D.orientation_leftInSlot_add_one, ↓reduceIte, face_edgePair_crossing_add_one] at hdiff
  omega

/-- At every crossing `i`, the incoming-right semiarc (`leftInSlot i + 3`) has Alexander number one
greater than the incoming-left semiarc (`leftInSlot i`). -/
theorem arcAlexanderNumber_rightIn {D : OrientedPDCode n} {lam : D.toPDCode.Face → ℤ}
    (hlam : D.IsAlexanderNumbering lam) (i : Fin n) :
    D.arcAlexanderNumber lam (D.crossing i (D.leftInSlot i + 3)) =
      D.arcAlexanderNumber lam (D.crossing i (D.leftInSlot i)) + 1 := by
  rw [arcAlexanderNumber_def, arcAlexanderNumber_def, D.orientation_leftInSlot_add_three,
    D.orientation_leftInSlot]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hwrap : (D.leftInSlot i + 3) + 1 = D.leftInSlot i := by
    rw [add_assoc]; exact add_zero _
  have hface : D.toPDCode.face (D.crossing i (D.leftInSlot i + 3)) =
      D.toPDCode.face (D.edgePair.val (D.crossing i (D.leftInSlot i))) := by
    conv_rhs => rw [← hwrap]
    exact (face_edgePair_crossing_add_one D i (D.leftInSlot i + 3)).symm
  rw [hface]
  have hdiff := hlam (D.crossing i (D.leftInSlot i))
  rw [D.orientation_leftInSlot] at hdiff
  simp only [Bool.false_eq_true, ↓reduceIte] at hdiff
  omega

/-! ### Cellular Cohomology and Existence on Planar Oriented PD-Codes -/

section CellularCohomology

private abbrev OutHalfEdge (D : OrientedPDCode n) : Type :=
  { h : Fin (4 * n) // D.orientation h = true }

private theorem card_outHalfEdge (D : OrientedPDCode n) :
    Fintype.card (OutHalfEdge D) = 2 * n := by
  have heq : Fintype.card (OutHalfEdge D) = Fintype.card (Fin n × Bool) :=
    Fintype.card_congr D.outgoingHalfEdgeDataEquiv
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at heq
  omega

private def crossOf (D : OrientedPDCode n) (h : Fin (4 * n)) : Fin n :=
  ((PDCode.crossingSlotEquiv n).symm (D.halfEdge.symm h)).1

private theorem crossOf_crossing (D : OrientedPDCode n) (i : Fin n) (s : Fin 4) :
    crossOf D (D.crossing i s) = i := by
  simp [crossOf, PDCode.crossing_apply]

private theorem crossOf_crossingRotation (D : OrientedPDCode n) (h : Fin (4 * n)) :
    crossOf D (D.toPDCode.crossingRotation h) = crossOf D h := by
  obtain ⟨x, rfl⟩ := D.halfEdge.surjective h
  obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective x
  rw [PDCode.crossingRotation_crossing, crossOf_crossing, ← PDCode.crossing_apply,
    crossOf_crossing]

private def coboundary0 (D : OrientedPDCode n) :
    (D.toPDCode.Face → ℚ) →ₗ[ℚ] (OutHalfEdge D → ℚ) where
  toFun lam e := lam (D.toPDCode.face e.1) - lam (D.toPDCode.face (D.edgePair.val e.1))
  map_add' f g := by ext e; simp only [Pi.add_apply]; ring
  map_smul' r f := by ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private def incidenceMat (D : OrientedPDCode n) : Matrix (Fin n) (OutHalfEdge D) ℚ :=
  fun i e ↦
    (if crossOf D e.1 = i then (1 : ℚ) else 0) -
      (if crossOf D (D.edgePair.val e.1) = i then (1 : ℚ) else 0)

private theorem incidenceMat_transpose_mulVec (D : OrientedPDCode n) (c : Fin n → ℚ)
    (e : OutHalfEdge D) :
    ((incidenceMat D)ᵀ.mulVec c) e =
      c (crossOf D e.1) - c (crossOf D (D.edgePair.val e.1)) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, incidenceMat, sub_mul,
    ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

private def outHalfEdgeEquivSlot (D : OrientedPDCode n) :
    Fin (4 * n) ≃ OutHalfEdge D ⊕ OutHalfEdge D where
  toFun h :=
    if ho : D.orientation h = true then .inl ⟨h, ho⟩
    else .inr ⟨D.edgePair.val h, by simp [D.orientation_edgePair, ho]⟩
  invFun
    | .inl e => e.1
    | .inr e => D.edgePair.val e.1
  left_inv h := by
    by_cases ho : D.orientation h = true
    · simp [ho]
    · simp [ho, D.edgePair.prop.apply_apply]
  right_inv x := by
    rcases x with ⟨h, ho⟩ | ⟨h, ho⟩
    · simp [ho]
    · have hne : D.orientation (D.edgePair.val h) ≠ true := by
        simp [D.orientation_edgePair, ho]
      simp [hne, D.edgePair.prop.apply_apply]

private theorem orientation_edgePair_eq_true {D : OrientedPDCode n} {h : Fin (4 * n)}
    (ho : D.orientation h ≠ true) : D.orientation (D.edgePair.val h) = true := by
  rw [D.orientation_edgePair]
  cases hc : D.orientation h
  · rfl
  · exact (ho hc).elim

private theorem incidenceMat_mulVec_eq_sum_slots (D : OrientedPDCode n)
    (ω : OutHalfEdge D → ℚ) (i : Fin n) :
    ((incidenceMat D).mulVec ω) i =
      ∑ s : Fin 4,
        (if ho : D.orientation (D.crossing i s) = true then ω ⟨D.crossing i s, ho⟩
         else -ω ⟨D.edgePair.val (D.crossing i s), orientation_edgePair_eq_true ho⟩) := by
  let extω : Fin (4 * n) → ℚ := fun h ↦
    if ho : D.orientation h = true then ω ⟨h, ho⟩
    else -ω ⟨D.edgePair.val h, orientation_edgePair_eq_true ho⟩
  have hsum1 : ((incidenceMat D).mulVec ω) i =
      ∑ h : Fin (4 * n), if crossOf D h = i then extω h else 0 := by
    rw [← Equiv.sum_comp (outHalfEdgeEquivSlot D).symm]
    rw [Fintype.sum_sum_type]
    have hl : ∀ e : OutHalfEdge D,
        (if crossOf D ((outHalfEdgeEquivSlot D).symm (.inl e)) = i then
            extω ((outHalfEdgeEquivSlot D).symm (.inl e)) else 0) =
          (if crossOf D e.1 = i then (1 : ℚ) else 0) * ω e := by
      intro e
      simp only [outHalfEdgeEquivSlot, Equiv.coe_fn_symm_mk, extω, e.2, ↓reduceDIte, ite_mul,
        one_mul, zero_mul]
    have hr : ∀ e : OutHalfEdge D,
        (if crossOf D ((outHalfEdgeEquivSlot D).symm (.inr e)) = i then
            extω ((outHalfEdgeEquivSlot D).symm (.inr e)) else 0) =
          -((if crossOf D (D.edgePair.val e.1) = i then (1 : ℚ) else 0) * ω e) := by
      intro e
      have hne : D.orientation (D.edgePair.val e.1) ≠ true := by
        simp [D.orientation_edgePair, e.2]
      have hext : extω (D.edgePair.val e.1) = -ω e := by
        simp only [extω, hne]
        exact congrArg (fun x ↦ -ω x) (Subtype.ext (D.edgePair.prop.apply_apply e.1))
      change (if crossOf D (D.edgePair.val e.1) = i then extω (D.edgePair.val e.1) else 0) = _
      rw [hext]
      split_ifs <;> ring
    simp only [hl, hr, Finset.sum_neg_distrib, ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
      ← sub_mul]
    rfl
  rw [hsum1]
  let eCross : Fin n × Fin 4 ≃ Fin (4 * n) := (PDCode.crossingSlotEquiv n).trans D.halfEdge
  rw [← Equiv.sum_comp eCross, Fintype.sum_prod_type]
  have hinner : ∀ j : Fin n,
      (∑ s : Fin 4, if crossOf D (eCross (j, s)) = i then extω (eCross (j, s)) else 0) =
        if j = i then ∑ s : Fin 4, extω (D.crossing j s) else 0 := by
    intro j
    have he : ∀ s : Fin 4, eCross (j, s) = D.crossing j s := fun s ↦ by
      simp [eCross, PDCode.crossing_apply]
    simp only [he, crossOf_crossing]
    split_ifs <;> simp
  simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

private theorem range_coboundary0_le_ker_mulVecLin (D : OrientedPDCode n) :
    LinearMap.range (coboundary0 D) ≤ LinearMap.ker (incidenceMat D).mulVecLin := by
  rintro _ ⟨lam, rfl⟩
  rw [LinearMap.mem_ker]
  ext i
  change ((incidenceMat D).mulVec (coboundary0 D lam)) i = 0
  rw [incidenceMat_mulVec_eq_sum_slots]
  have hterm : ∀ s : Fin 4,
      (if ho : D.orientation (D.crossing i s) = true then
          coboundary0 D lam ⟨D.crossing i s, ho⟩
        else -coboundary0 D lam ⟨D.edgePair.val (D.crossing i s),
          orientation_edgePair_eq_true ho⟩) =
        lam (D.toPDCode.face (D.crossing i s)) -
          lam (D.toPDCode.face (D.edgePair.val (D.crossing i s))) := by
    intro s
    by_cases ho : D.orientation (D.crossing i s) = true
    · simp only [ho, ↓reduceDIte]; rfl
    · simp only [ho]
      change -(lam (D.toPDCode.face (D.edgePair.val (D.crossing i s))) -
        lam (D.toPDCode.face (D.edgePair.val (D.edgePair.val (D.crossing i s))))) = _
      rw [D.edgePair.prop.apply_apply, neg_sub]
  simp only [hterm, Finset.sum_sub_distrib]
  have hshift :
      (∑ s : Fin 4, lam (D.toPDCode.face (D.edgePair.val (D.crossing i s)))) =
        ∑ s : Fin 4, lam (D.toPDCode.face (D.crossing i s)) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 4))]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Equiv.coe_addRight, face_edgePair_crossing_add_one]
  rw [hshift, sub_self]

private theorem ones_mem_ker_mulVecLin (D : OrientedPDCode n) :
    (fun _ : OutHalfEdge D ↦ (1 : ℚ)) ∈ LinearMap.ker (incidenceMat D).mulVecLin := by
  rw [LinearMap.mem_ker]
  ext i
  change ((incidenceMat D).mulVec (fun _ ↦ 1)) i = 0
  rw [incidenceMat_mulVec_eq_sum_slots]
  rw [Fin.sum_univ_four]
  have h2 := D.orientation_crossing_of_add_two_eq i (s := 0) (t := 2) rfl
  have h3 := D.orientation_crossing_of_add_two_eq i (s := 1) (t := 3) rfl
  cases h0 : D.orientation (D.crossing i 0) <;>
    cases h1 : D.orientation (D.crossing i 1) <;> simp_all

private theorem mem_ker_coboundary0_iff (D : OrientedPDCode n) (lam : D.toPDCode.Face → ℚ) :
    lam ∈ LinearMap.ker (coboundary0 D) ↔
      ∀ h : Fin (4 * n), lam (D.toPDCode.face (D.edgePair.val h)) = lam (D.toPDCode.face h) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hker h
    by_cases ho : D.orientation h = true
    · have he := congrFun hker ⟨h, ho⟩
      change lam (D.toPDCode.face h) - lam (D.toPDCode.face (D.edgePair.val h)) = 0 at he
      linarith
    · have ho' : D.orientation (D.edgePair.val h) = true := orientation_edgePair_eq_true ho
      have he := congrFun hker ⟨D.edgePair.val h, ho'⟩
      change lam (D.toPDCode.face (D.edgePair.val h)) -
        lam (D.toPDCode.face (D.edgePair.val (D.edgePair.val h))) = 0 at he
      rw [D.edgePair.prop.apply_apply] at he
      linarith
  · intro hinv
    ext e
    change lam (D.toPDCode.face e.1) - lam (D.toPDCode.face (D.edgePair.val e.1)) = 0
    rw [hinv e.1, sub_self]

private noncomputable def kerCoboundary0Equiv (D : OrientedPDCode n) :
    LinearMap.ker (coboundary0 D) ≃ₗ[ℚ]
      (D.toPDCode.toPermutationTriple.MonodromyOrbit → ℚ) where
  toFun x :=
    Quotient.lift (fun h ↦ x.1 (D.toPDCode.face h)) (by
      intro a b hab
      have hinv := (mem_ker_coboundary0_iff D x.1).mp x.2
      obtain ⟨⟨g, hg⟩, hgb⟩ := hab
      have h0 : ∀ y, x.1 (D.toPDCode.face (D.toPDCode.toPermutationTriple.σ0 y)) =
          x.1 (D.toPDCode.face y) := fun y ↦ by
        rw [PDCode.toPermutationTriple_σ0]
        have hfp : D.toPDCode.facePerm y = D.edgePair.val (D.toPDCode.crossingRotation y) :=
          PDCode.facePerm_apply D.toPDCode y
        rw [← hinv (D.toPDCode.crossingRotation y), ← hfp, PDCode.face_facePerm]
      have h1 : ∀ y, x.1 (D.toPDCode.face (D.toPDCode.toPermutationTriple.σ1 y)) =
          x.1 (D.toPDCode.face y) := fun y ↦ by
        rw [PDCode.toPermutationTriple_σ1]
        exact hinv y
      have heq := D.toPDCode.toPermutationTriple.apply_eq_of_mem_monodromyGroup
        (f := fun y ↦ x.1 (D.toPDCode.face y)) h0 h1 hg b
      change g b = a at hgb
      rw [hgb] at heq
      exact heq)
  map_add' x y := by ext o; refine Quotient.inductionOn o fun _ ↦ rfl
  map_smul' r x := by ext o; refine Quotient.inductionOn o fun _ ↦ rfl
  invFun ψ :=
    ⟨PDCode.faceLift D.toPDCode (fun h ↦ ψ (Quotient.mk _ h)) (by
      intro a b hab
      have horb : b ∈ MulAction.orbit D.toPDCode.toPermutationTriple.monodromyGroup a :=
        D.toPDCode.mem_orbit_of_face_eq_face ((D.toPDCode.face_eq_face_iff).mpr hab)
      exact (congrArg ψ (Quotient.sound horb)).symm),
     (mem_ker_coboundary0_iff D _).mpr fun h ↦ by
       rw [PDCode.faceLift_face, PDCode.faceLift_face]
       have horb : D.edgePair.val h ∈
           MulAction.orbit D.toPDCode.toPermutationTriple.monodromyGroup h :=
         ⟨⟨D.edgePair.val, D.toPDCode.edgePair_mem_monodromyGroup⟩, rfl⟩
       exact congrArg ψ (Quotient.sound horb)⟩
  left_inv x := by
    ext f
    obtain ⟨h, rfl⟩ := D.toPDCode.face_surjective f
    exact PDCode.faceLift_face D.toPDCode _ _ h
  right_inv ψ := by
    ext o
    refine Quotient.inductionOn o fun h ↦ ?_
    exact PDCode.faceLift_face D.toPDCode _ _ h

private theorem mem_ker_transpose_iff (D : OrientedPDCode n) (c : Fin n → ℚ) :
    c ∈ LinearMap.ker (incidenceMat D)ᵀ.mulVecLin ↔
      ∀ h : Fin (4 * n), c (crossOf D (D.edgePair.val h)) = c (crossOf D h) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hker h
    by_cases ho : D.orientation h = true
    · have he := congrFun hker ⟨h, ho⟩
      change ((incidenceMat D)ᵀ.mulVec c) ⟨h, ho⟩ = 0 at he
      rw [incidenceMat_transpose_mulVec] at he
      linarith
    · have ho' : D.orientation (D.edgePair.val h) = true := orientation_edgePair_eq_true ho
      have he := congrFun hker ⟨D.edgePair.val h, ho'⟩
      change ((incidenceMat D)ᵀ.mulVec c) ⟨D.edgePair.val h, ho'⟩ = 0 at he
      rw [incidenceMat_transpose_mulVec, D.edgePair.prop.apply_apply] at he
      linarith
  · intro hinv
    ext e
    change ((incidenceMat D)ᵀ.mulVec c) e = 0
    rw [incidenceMat_transpose_mulVec, hinv e.1, sub_self]

private theorem crossingRotation_pow_zero (D : OrientedPDCode n) (i : Fin n) (s : Fin 4) :
    (D.toPDCode.crossingRotation ^ s.1) (D.crossing i 0) = D.crossing i s := by
  fin_cases s
  · rfl
  · simp [PDCode.crossing_apply]
  · rw [pow_succ', Perm.mul_apply, pow_one]
    have h0 : D.toPDCode.crossingRotation (D.crossing i 0) = D.crossing i 1 := by
      simp [PDCode.crossing_apply]
    rw [h0]
    simp [PDCode.crossing_apply]
  · rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, pow_one]
    have h0 : D.toPDCode.crossingRotation (D.crossing i 0) = D.crossing i 1 := by
      simp [PDCode.crossing_apply]
    have h1 : D.toPDCode.crossingRotation (D.crossing i 1) = D.crossing i 2 := by
      simp [PDCode.crossing_apply]
    rw [h0, h1]
    simp [PDCode.crossing_apply]

private noncomputable def kerTransposeEquiv (D : OrientedPDCode n) :
    LinearMap.ker (incidenceMat D)ᵀ.mulVecLin ≃ₗ[ℚ]
      (D.toPDCode.toPermutationTriple.MonodromyOrbit → ℚ) where
  toFun x :=
    Quotient.lift (fun h ↦ x.1 (crossOf D h)) (by
      intro a b hab
      have hinv := (mem_ker_transpose_iff D x.1).mp x.2
      obtain ⟨⟨g, hg⟩, hgb⟩ := hab
      have h0 : ∀ y, x.1 (crossOf D (D.toPDCode.toPermutationTriple.σ0 y)) =
          x.1 (crossOf D y) := fun y ↦ by
        rw [PDCode.toPermutationTriple_σ0, crossOf_crossingRotation]
      have h1 : ∀ y, x.1 (crossOf D (D.toPDCode.toPermutationTriple.σ1 y)) =
          x.1 (crossOf D y) := fun y ↦ by
        rw [PDCode.toPermutationTriple_σ1]
        exact hinv y
      have heq := D.toPDCode.toPermutationTriple.apply_eq_of_mem_monodromyGroup
        (f := fun y ↦ x.1 (crossOf D y)) h0 h1 hg b
      change g b = a at hgb
      rw [hgb] at heq
      exact heq)
  map_add' x y := by ext o; refine Quotient.inductionOn o fun _ ↦ rfl
  map_smul' r x := by ext o; refine Quotient.inductionOn o fun _ ↦ rfl
  invFun ψ :=
    ⟨fun i ↦ ψ (Quotient.mk _ (D.crossing i 0)),
     (mem_ker_transpose_iff D _).mpr fun h ↦ by
       have hsame : ∀ x : Fin (4 * n),
           (Quotient.mk _ (D.crossing (crossOf D x) 0) :
             D.toPDCode.toPermutationTriple.MonodromyOrbit) = Quotient.mk _ x := by
         intro x
         obtain ⟨y, rfl⟩ := D.halfEdge.surjective x
         obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective y
         rw [← PDCode.crossing_apply, crossOf_crossing]
         have horb : D.crossing i s ∈
             MulAction.orbit D.toPDCode.toPermutationTriple.monodromyGroup (D.crossing i 0) :=
           ⟨⟨D.toPDCode.crossingRotation ^ s.1,
             pow_mem D.toPDCode.crossingRotation_mem_monodromyGroup s.1⟩,
             crossingRotation_pow_zero D i s⟩
         exact (Quotient.sound horb).symm
       rw [hsame (D.edgePair.val h), hsame h]
       have horb : D.edgePair.val h ∈
           MulAction.orbit D.toPDCode.toPermutationTriple.monodromyGroup h :=
         ⟨⟨D.edgePair.val, D.toPDCode.edgePair_mem_monodromyGroup⟩, rfl⟩
       exact congrArg ψ (Quotient.sound horb)⟩
  left_inv x := by
    ext i
    change x.1 (crossOf D (D.crossing i 0)) = x.1 i
    rw [crossOf_crossing]
  right_inv ψ := by
    ext o
    refine Quotient.inductionOn o fun h ↦ ?_
    obtain ⟨y, rfl⟩ := D.halfEdge.surjective h
    obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective y
    change ψ (Quotient.mk _
      (D.crossing (crossOf D (D.halfEdge (PDCode.crossingSlotEquiv n (i, s)))) 0)) =
      ψ (Quotient.mk _ (D.halfEdge (PDCode.crossingSlotEquiv n (i, s))))
    rw [← PDCode.crossing_apply, crossOf_crossing]
    have horb : D.crossing i s ∈
        MulAction.orbit D.toPDCode.toPermutationTriple.monodromyGroup (D.crossing i 0) :=
      ⟨⟨D.toPDCode.crossingRotation ^ s.1,
        pow_mem D.toPDCode.crossingRotation_mem_monodromyGroup s.1⟩,
        crossingRotation_pow_zero D i s⟩
    exact (congrArg ψ (Quotient.sound horb)).symm

private theorem range_coboundary0_eq_ker_mulVecLin (D : OrientedPDCode n)
    (hP : D.toPDCode.IsPlanar) :
    LinearMap.range (coboundary0 D) = LinearMap.ker (incidenceMat D).mulVecLin := by
  classical
  have hle := range_coboundary0_le_ker_mulVecLin D
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hF : D.toPDCode.faceCount = n + 2 * Nat.card D.toPDCode.toPermutationTriple.MonodromyOrbit :=
    (D.toPDCode.isPlanar_iff_faceCount_eq).mp hP
  have hker0 : Module.finrank ℚ (LinearMap.ker (coboundary0 D)) =
      Nat.card D.toPDCode.toPermutationTriple.MonodromyOrbit := by
    rw [(kerCoboundary0Equiv D).finrank_eq, Module.finrank_fintype_fun_eq_card,
      Nat.card_eq_fintype_card]
  have hkerT : Module.finrank ℚ (LinearMap.ker (incidenceMat D)ᵀ.mulVecLin) =
      Nat.card D.toPDCode.toPermutationTriple.MonodromyOrbit := by
    rw [(kerTransposeEquiv D).finrank_eq, Module.finrank_fintype_fun_eq_card,
      Nat.card_eq_fintype_card]
  have hrn0 := LinearMap.finrank_range_add_finrank_ker (coboundary0 D)
  have hrn1 := LinearMap.finrank_range_add_finrank_ker (incidenceMat D).mulVecLin
  have hrnT := LinearMap.finrank_range_add_finrank_ker (incidenceMat D)ᵀ.mulVecLin
  have hdom0 : Module.finrank ℚ (D.toPDCode.Face → ℚ) = D.toPDCode.faceCount := by
    rw [Module.finrank_fintype_fun_eq_card, PDCode.card_face_eq_faceCount]
  have hdom1 : Module.finrank ℚ (OutHalfEdge D → ℚ) = 2 * n := by
    rw [Module.finrank_fintype_fun_eq_card, card_outHalfEdge]
  have hdomT : Module.finrank ℚ (Fin n → ℚ) = n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hrank : Module.finrank ℚ (LinearMap.range (incidenceMat D)ᵀ.mulVecLin) =
      Module.finrank ℚ (LinearMap.range (incidenceMat D).mulVecLin) :=
    Matrix.rank_transpose (incidenceMat D)
  omega

end CellularCohomology

/-- Every planar oriented PD-code admits an integer Alexander numbering on its faces. -/
theorem exists_isAlexanderNumbering (D : OrientedPDCode n) (hP : D.toPDCode.IsPlanar) :
    ∃ lam : D.toPDCode.Face → ℤ, D.IsAlexanderNumbering lam := by
  have hmem : (fun _ : OutHalfEdge D ↦ (1 : ℚ)) ∈ LinearMap.range (coboundary0 D) := by
    rw [range_coboundary0_eq_ker_mulVecLin D hP]
    exact ones_mem_ker_mulVecLin D
  rcases hmem with ⟨lamQ, hlamQ⟩
  refine ⟨fun f ↦ ⌊lamQ f⌋, fun h ↦ ?_⟩
  by_cases ho : D.orientation h = true
  · have he := congrFun hlamQ ⟨h, ho⟩
    change lamQ (D.toPDCode.face h) - lamQ (D.toPDCode.face (D.edgePair.val h)) = 1 at he
    have hadd : lamQ (D.toPDCode.face h) = lamQ (D.toPDCode.face (D.edgePair.val h)) + (1 : ℤ) := by
      push_cast; linarith
    have hfl : ⌊lamQ (D.toPDCode.face h)⌋ = ⌊lamQ (D.toPDCode.face (D.edgePair.val h))⌋ + 1 := by
      rw [hadd, Int.floor_add_intCast]
    dsimp only
    simp only [ho, ↓reduceIte]
    omega
  · have ho' : D.orientation (D.edgePair.val h) = true := orientation_edgePair_eq_true ho
    have he := congrFun hlamQ ⟨D.edgePair.val h, ho'⟩
    change lamQ (D.toPDCode.face (D.edgePair.val h)) -
      lamQ (D.toPDCode.face (D.edgePair.val (D.edgePair.val h))) = 1 at he
    rw [D.edgePair.prop.apply_apply] at he
    have hadd : lamQ (D.toPDCode.face (D.edgePair.val h)) = lamQ (D.toPDCode.face h) + (1 : ℤ) := by
      push_cast; linarith
    have hfl : ⌊lamQ (D.toPDCode.face (D.edgePair.val h))⌋ = ⌊lamQ (D.toPDCode.face h)⌋ + 1 := by
      rw [hadd, Int.floor_add_intCast]
    have hfalse : D.orientation h = false := Bool.eq_false_iff.mpr ho
    dsimp only
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    omega

end TauCeti.OrientedPDCode

namespace KnotTheory

section BaseAndSharpness

open TauCeti OrientedPDCode

/-! ### Base Case and Planarity Sharpness -/

/-- Base case: the planar positive kink `TauCeti.OrientedPDCode.positiveKink` admits an integer
Alexander numbering. -/
theorem exists_isAlexanderNumbering_positiveKink :
    ∃ lam : positiveKink.toPDCode.Face → ℤ, positiveKink.IsAlexanderNumbering lam :=
  exists_isAlexanderNumbering positiveKink
    (by rw [toPDCode_positiveKink]; exact PDCode.isPlanar_kink)

/-- Planarity sharpness: there exists a non-planar 1-crossing oriented PD-code (two oriented
circles meeting in a single transverse crossing on the torus) admitting no Alexander numbering. -/
theorem exists_not_isAlexanderNumbering :
    ∃ D : OrientedPDCode 1,
      ¬ D.toPDCode.IsPlanar ∧ ¬ ∃ lam : D.toPDCode.Face → ℤ, D.IsAlexanderNumbering lam := by
  refine ⟨nonplanarOneCrossing, not_isPlanar_nonplanarOneCrossing, ?_⟩
  rintro ⟨lam, hlam⟩
  have h0 := hlam (PDCode.crossingSlotEquiv 1 (0, 0))
  have hep : nonplanarOneCrossing.edgePair.val (PDCode.crossingSlotEquiv 1 (0, 0)) =
      PDCode.crossingSlotEquiv 1 (0, 2) := by
    rw [edgePair_nonplanarOneCrossing]
    rfl
  have hfp0 : nonplanarOneCrossing.toPDCode.facePerm (PDCode.crossingSlotEquiv 1 (0, 0)) =
      PDCode.crossingSlotEquiv 1 (0, 3) := by
    rw [PDCode.facePerm_apply]
    have hrot : nonplanarOneCrossing.toPDCode.crossingRotation (PDCode.crossingSlotEquiv 1 (0, 0)) =
        PDCode.crossingSlotEquiv 1 (0, 1) := by
      simpa [halfEdge_nonplanarOneCrossing, PDCode.crossing_apply] using
        nonplanarOneCrossing.toPDCode.crossingRotation_crossing 0 0
    rw [hrot, edgePair_nonplanarOneCrossing]
    rfl
  have hfp3 : nonplanarOneCrossing.toPDCode.facePerm (PDCode.crossingSlotEquiv 1 (0, 3)) =
      PDCode.crossingSlotEquiv 1 (0, 2) := by
    rw [PDCode.facePerm_apply]
    have hrot : nonplanarOneCrossing.toPDCode.crossingRotation (PDCode.crossingSlotEquiv 1 (0, 3)) =
        PDCode.crossingSlotEquiv 1 (0, 0) := by
      simpa [halfEdge_nonplanarOneCrossing, PDCode.crossing_apply] using
        nonplanarOneCrossing.toPDCode.crossingRotation_crossing 0 3
    rw [hrot, edgePair_nonplanarOneCrossing]
    rfl
  have hsame : nonplanarOneCrossing.toPDCode.face (PDCode.crossingSlotEquiv 1 (0, 0)) =
      nonplanarOneCrossing.toPDCode.face (PDCode.crossingSlotEquiv 1 (0, 2)) := by
    rw [← hfp3, PDCode.face_facePerm, ← hfp0, PDCode.face_facePerm]
  rw [hep, hsame, sub_self] at h0
  rw [orientation_nonplanarOneCrossing] at h0
  norm_num at h0

end BaseAndSharpness

end KnotTheory
