/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.KnotTheory.PDCode.Planar
public import TauCeti.KnotTheory.PDCode.ResolvedCircle.Seifert
public import TauCeti.Combinatorics.PermutationTriple.OrbitDecomposition.Invariants
import TauCeti.GroupTheory.Perm.SigmaCongr
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The Seifert region tree of a planar oriented link diagram

Smoothing every crossing of an oriented link diagram to respect strand orientations produces a
disjoint union of oriented Seifert circles. For an oriented PD-code `D : TauCeti.OrientedPDCode n`,
the complementary surface decomposition is encoded by the **Seifert permutation triple**
`PaperLib.OrientedPDCode.seifertPermTriple` on `Fin (4 * n)` with
`σ0 = D.facePerm`, `σ1 = D.statePerm D.seifertState`, and `σinf = D.seifertCornerSwap`, where
`D.seifertCornerSwap = D.crossingRotation⁻¹ * D.smoothingTurn (D.smoothingChoice D.seifertState)`.
Its monodromy orbits are the **Seifert regions** `PaperLib.OrientedPDCode.SeifertRegion`.

When the underlying graph of `D` is connected and planar, Euler's formula forces the Seifert region
multigraph (whose edges are crossing-bearing Seifert circles joining their left and right regions)
to be a finite tree (`card SeifertRegion = card CrossingCircle + 1`) and every Seifert region to
have restricted Euler characteristic `2` (genus `0`). Moreover, two distinct Seifert circles
sharing a left or right Seifert region witness a face containing two same-orientation darts on
distinct Seifert circles—the combinatorial fork lemma for Vogel's braiding algorithm.

All proofs use only standard Lean axioms.

## Main definitions

* `PaperLib.OrientedPDCode.seifertCornerSwap`: involution fixing Seifert corners and swapping
  opposite non-Seifert corners at each crossing.
* `PaperLib.OrientedPDCode.seifertPermTriple`: the Seifert permutation triple.
* `PaperLib.OrientedPDCode.SeifertRegion`, `PaperLib.OrientedPDCode.seifertRegion`: monodromy orbits
  of `seifertPermTriple` and their quotient map.
* `PaperLib.OrientedPDCode.seifertLeftRegion`, `PaperLib.OrientedPDCode.seifertRightRegion`: left
  and right Seifert regions of each crossing-bearing Seifert circle.

## Main results

* `PaperLib.OrientedPDCode.orbitCount_seifertCornerSwap`: `orbitCount D.seifertCornerSwap = 3 * n`.
* `PaperLib.OrientedPDCode.eulerChar_seifertPermTriple_of_connected_planar`: for connected planar
  `D`, `D.seifertPermTriple.eulerChar = 2 * card (CrossingCircle) + 2`.
* `PaperLib.OrientedPDCode.seifertRegion_connected`,
  `PaperLib.OrientedPDCode.card_seifertRegion_eq`,
  `PaperLib.OrientedPDCode.eulerChar_restrictToOrbit_seifertPermTriple_eq_two`: tree structure and
  genus-zero property of Seifert regions.
* `PaperLib.OrientedPDCode.exists_same_face_of_seifertRightRegion_eq` and
  `PaperLib.OrientedPDCode.exists_same_face_of_seifertLeftRegion_eq`: face-level fork existence.

## References

* P. Vogel, *Representation of links by braids: a new algorithm*, Comment. Math. Helv. 65 (1990),
  104-113.
* S. Yamada, *The minimal number of Seifert circles equals the braid index of a link*, Invent.
  Math. 89 (1987), 347-356.
-/

public section

namespace PaperLib.OrientedPDCode

open Equiv Equiv.Perm TauCeti TauCeti.PDCode TauCeti.OrientedPDCode

variable {n : ℕ} (D : OrientedPDCode n)

/-! ### The Seifert corner swap and permutation triple -/

/-- The local slot permutation `(finRotate 4)⁻¹ * slotSmoothing b` at a single crossing. -/
private def slotCornerSwap (b : Bool) : Perm (Fin 4) :=
  (finRotate 4)⁻¹ * slotSmoothing b

private theorem slotCornerSwap_true : slotCornerSwap true = Equiv.swap 1 3 := by
  rw [slotCornerSwap, inv_mul_eq_iff_eq_mul, slotSmoothing_true]
  ext k
  revert k
  decide

private theorem slotCornerSwap_false : slotCornerSwap false = Equiv.swap 0 2 := by
  rw [slotCornerSwap, inv_mul_eq_iff_eq_mul, slotSmoothing_false]
  ext k
  revert k
  decide

private theorem slotCornerSwap_apply_apply (b : Bool) (k : Fin 4) :
    slotCornerSwap b (slotCornerSwap b k) = k := by
  cases b <;> simp [slotCornerSwap_true, slotCornerSwap_false]

private theorem orbitCount_slotCornerSwap (b : Bool) :
    orbitCount (slotCornerSwap b) = 3 := by
  cases b
  · rw [slotCornerSwap_false]
    have h := orbitCount_mul_swap_add_one (τ := (1 : Perm (Fin 4))) (p := (2 : Fin 4))
      (a := (0 : Fin 4)) rfl (by decide)
    simp only [one_mul, orbitCount_one, Nat.card_fin] at h
    omega
  · rw [slotCornerSwap_true]
    have h := orbitCount_mul_swap_add_one (τ := (1 : Perm (Fin 4))) (p := (3 : Fin 4))
      (a := (1 : Fin 4)) rfl (by decide)
    simp only [one_mul, orbitCount_one, Nat.card_fin] at h
    omega

private theorem slotCornerSwap_eq_ite (a b : Bool) (k : Fin 4) :
    slotCornerSwap (Bool.xor a b) k =
      if ![a, b, !a, !b] k = ![a, b, !a, !b] (k + 1) then k + 2 else k := by
  cases a <;> cases b <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      slotCornerSwap_true, slotCornerSwap_false] <;>
    fin_cases k <;> decide

/-- The **Seifert corner swap** of an oriented PD-code: at each crossing it fixes the two Seifert
corners (where adjacent slots have opposite orientations) and swaps the two non-Seifert corners
(where adjacent slots have equal orientations). -/
def seifertCornerSwap : Perm (Fin (4 * n)) :=
  D.crossingRotation⁻¹ * D.smoothingTurn (D.smoothingChoice D.seifertState)

/-- The defining equation of the Seifert corner swap. -/
theorem seifertCornerSwap_def :
    (seifertCornerSwap D) =
      D.crossingRotation⁻¹ * D.smoothingTurn (D.smoothingChoice D.seifertState) :=
  (rfl)

/-- Applying the Seifert corner swap follows the Seifert smoothing and then rotates clockwise by
one slot. -/
theorem seifertCornerSwap_apply (h : Fin (4 * n)) :
    (seifertCornerSwap D) h =
      D.crossingRotation⁻¹ (D.smoothingTurn (D.smoothingChoice D.seifertState) h) :=
  (rfl)

private theorem seifertCornerSwap_eq_permCongr :
    (seifertCornerSwap D) =
      D.halfEdge.permCongr
        ((crossingSlotEquiv n).permCongr
          (prodCongrRight fun i ↦ slotCornerSwap (D.smoothingChoice D.seifertState i))) := by
  rw [seifertCornerSwap_def, inv_mul_eq_iff_eq_mul, crossingRotation_def, smoothingTurn_def]
  apply Equiv.ext
  intro h
  obtain ⟨x, rfl⟩ := D.halfEdge.surjective h
  obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
  simp [slotCornerSwap]

private theorem seifertCornerSwap_crossing (i : Fin n) (k : Fin 4) :
    (seifertCornerSwap D) (D.crossing i k) =
      D.crossing i (slotCornerSwap (D.smoothingChoice D.seifertState i) k) := by
  rw [seifertCornerSwap_eq_permCongr, crossing_apply]
  simp

/-- The Seifert corner swap is an involution. -/
@[simp]
theorem seifertCornerSwap_apply_apply (h : Fin (4 * n)) :
    (seifertCornerSwap D) ((seifertCornerSwap D) h) = h := by
  obtain ⟨x, rfl⟩ := D.halfEdge.surjective h
  obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
  rw [← crossing_apply, seifertCornerSwap_crossing, seifertCornerSwap_crossing,
    slotCornerSwap_apply_apply]

/-- The Seifert corner swap equals its own inverse. -/
@[simp]
theorem seifertCornerSwap_inv : (seifertCornerSwap D)⁻¹ = (seifertCornerSwap D) := by
  apply inv_eq_of_mul_eq_one_right
  apply Equiv.ext
  intro h
  exact (seifertCornerSwap_apply_apply D) h

/-- At a Seifert corner (where adjacent slots have opposite orientations), the Seifert corner swap
fixes the half-edge. -/
theorem seifertCornerSwap_eq_self_of_orientation_ne {h : Fin (4 * n)}
    (hne : D.orientation h ≠ D.orientation (D.crossingRotation h)) :
    (seifertCornerSwap D) h = h := by
  obtain ⟨x, rfl⟩ := D.halfEdge.surjective h
  obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
  rw [crossingRotation_crossing, ← crossing_apply] at hne
  rw [← crossing_apply, seifertCornerSwap_crossing, smoothingChoice_seifertState,
    slotCornerSwap_eq_ite]
  rw [D.orientation_crossing_eq i k, D.orientation_crossing_eq i (k + 1)] at hne
  rw [ite_eq_right_iff.mpr (fun heq ↦ (hne heq).elim)]

/-- At a non-Seifert corner (where adjacent slots have the same orientation), the Seifert corner
swap maps the half-edge to the opposite slot at the same crossing. -/
theorem seifertCornerSwap_eq_crossingRotation_sq_of_orientation_eq {h : Fin (4 * n)}
    (heq : D.orientation h = D.orientation (D.crossingRotation h)) :
    (seifertCornerSwap D) h = D.crossingRotation (D.crossingRotation h) := by
  obtain ⟨x, rfl⟩ := D.halfEdge.surjective h
  obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
  rw [crossingRotation_crossing, ← crossing_apply] at heq
  rw [← crossing_apply, seifertCornerSwap_crossing, smoothingChoice_seifertState,
    slotCornerSwap_eq_ite]
  rw [D.orientation_crossing_eq i k, D.orientation_crossing_eq i (k + 1)] at heq
  rw [ite_eq_left_iff.mpr (fun hne ↦ (hne heq).elim)]
  symm
  rw [D.crossing_apply, crossingRotation_crossing, D.crossing_apply, crossingRotation_crossing]
  congr 1
  rw [add_assoc]
  rfl

/-- The Seifert corner swap has `3 * n` orbits: two fixed points and one 2-cycle at each
crossing. -/
@[simp]
theorem orbitCount_seifertCornerSwap : orbitCount (seifertCornerSwap D) = 3 * n := by
  rw [seifertCornerSwap_eq_permCongr, orbitCount_permCongr, orbitCount_permCongr]
  have hconj :
      (prodCongrRight fun i : Fin n ↦ slotCornerSwap (D.smoothingChoice D.seifertState i)) =
        (Equiv.sigmaEquivProd (Fin n) (Fin 4)).permCongr
          (Equiv.Perm.sigmaCongrRight
            fun i : Fin n ↦ slotCornerSwap (D.smoothingChoice D.seifertState i)) := by
    ext ⟨i, k⟩ <;> rfl
  rw [hconj, orbitCount_permCongr, Equiv.Perm.orbitCount_sigmaCongrRight]
  simp [orbitCount_slotCornerSwap, mul_comm]

/-- The **Seifert permutation triple** of an oriented PD-code:
`σ0 = D.facePerm`, `σ1 = D.statePerm D.seifertState`, and `σinf = D.seifertCornerSwap`.
Its monodromy orbits are the Seifert regions of the diagram. -/
def seifertPermTriple : PermutationTriple (4 * n) where
  σ0 := D.facePerm
  σ1 := D.statePerm D.seifertState
  σinf := (seifertCornerSwap D)
  product_eq_one := by
    ext h
    simp only [Perm.mul_apply, Perm.one_apply, seifertCornerSwap_apply, statePerm_apply,
      facePerm_apply, smoothingTurn_apply_apply, D.edgePair.apply_apply, Perm.inv_def,
      Equiv.symm_apply_apply]

/-- The first component of the Seifert permutation triple is the face traversal. -/
@[simp]
theorem seifertPermTriple_σ0 : (seifertPermTriple D).σ0 = D.facePerm :=
  (rfl)

/-- The second component of the Seifert permutation triple is the Seifert state traversal. -/
@[simp]
theorem seifertPermTriple_σ1 : (seifertPermTriple D).σ1 = D.statePerm D.seifertState :=
  (rfl)

/-- The third component of the Seifert permutation triple is the Seifert corner swap. -/
@[simp]
theorem seifertPermTriple_σinf : (seifertPermTriple D).σinf = (seifertCornerSwap D) :=
  (rfl)

/-- The Euler characteristic of the Seifert permutation triple in terms of the crossing-bearing
Seifert circles, the diagram faces, and the crossing count. -/
theorem eulerChar_seifertPermTriple :
    (seifertPermTriple D).eulerChar =
      2 * (Fintype.card (D.CrossingCircle D.seifertState) : ℤ) + (D.faceCount : ℤ) - n := by
  rw [PermutationTriple.eulerChar_def, seifertPermTriple_σ0, seifertPermTriple_σ1,
    seifertPermTriple_σinf, ← faceCount_def, ← D.two_mul_card_crossingCircle D.seifertState,
    orbitCount_seifertCornerSwap]
  push_cast
  ring

/-- For a connected planar oriented PD-code, the Euler characteristic of the Seifert permutation
triple equals `2 * card (CrossingCircle) + 2`. -/
theorem eulerChar_seifertPermTriple_of_connected_planar
    (hconn : D.toPermutationTriple.IsConnected) (hplanar : D.toPDCode.IsPlanar) :
    (seifertPermTriple D).eulerChar =
      2 * (Fintype.card (D.CrossingCircle D.seifertState) : ℤ) + 2 := by
  rw [eulerChar_seifertPermTriple,
    (PDCode.isPlanar_iff_faceCount_eq_of_isConnected hconn).mp hplanar]
  push_cast
  ring

/-! ### Seifert regions and left/right boundary maps -/

/-- The **Seifert regions** of an oriented PD-code: the monodromy orbits of its Seifert
permutation triple. -/
abbrev SeifertRegion : Type :=
  (seifertPermTriple D).MonodromyOrbit

/-- The Seifert region containing a half-edge. -/
def seifertRegion (h : Fin (4 * n)) : (SeifertRegion D) :=
  Quotient.mk _ h

/-- The face traversal stays inside the same Seifert region. -/
@[simp]
theorem seifertRegion_facePerm (h : Fin (4 * n)) :
    (seifertRegion D) (D.facePerm h) = (seifertRegion D) h :=
  (seifertPermTriple D).mk_σ0_apply h

/-- The Seifert state traversal stays inside the same Seifert region. -/
theorem seifertRegion_statePerm (h : Fin (4 * n)) :
    (seifertRegion D) (D.statePerm D.seifertState h) = (seifertRegion D) h :=
  (seifertPermTriple D).mk_σ1_apply h

/-- The inverse Seifert state traversal stays inside the same Seifert region. -/
private theorem seifertRegion_statePerm_inv (h : Fin (4 * n)) :
    (seifertRegion D) ((D.statePerm D.seifertState)⁻¹ h) = (seifertRegion D) h := by
  have h1 := (seifertRegion_statePerm D) ((D.statePerm D.seifertState)⁻¹ h)
  simpa only [Perm.inv_def, Equiv.apply_symm_apply] using h1.symm

/-- The Seifert corner swap stays inside the same Seifert region. -/
@[simp]
theorem seifertRegion_seifertCornerSwap (h : Fin (4 * n)) :
    (seifertRegion D) ((seifertCornerSwap D) h) = (seifertRegion D) h :=
  Quotient.sound ⟨⟨(seifertCornerSwap D), (seifertPermTriple D).σinf_mem_monodromyGroup⟩, rfl⟩

/-- Half-edges on the same face lie in the same Seifert region. -/
theorem seifertRegion_eq_of_face_eq {h₁ h₂ : Fin (4 * n)} (hf : D.face h₁ = D.face h₂) :
    (seifertRegion D) h₁ = (seifertRegion D) h₂ := by
  obtain ⟨k, hk⟩ := (D.face_eq_face_iff).mp hf
  symm
  rw [← hk]
  exact Quotient.sound
    ⟨⟨D.facePerm ^ k, zpow_mem (seifertPermTriple D).σ0_mem_monodromyGroup k⟩, rfl⟩

private theorem seifertRegion_smoothingTurn_eq_of_false {h : Fin (4 * n)} :
    (seifertRegion D) (D.smoothingTurn (D.smoothingChoice D.seifertState) h) =
      (seifertRegion D) (D.edgePair.val h) := by
  have h1 : D.smoothingTurn (D.smoothingChoice D.seifertState) h =
      D.statePerm D.seifertState (D.edgePair.val h) := by
    simp [statePerm_apply, D.edgePair.apply_apply]
  rw [h1, seifertRegion_statePerm]

private theorem seifertRegion_edgePair_smoothingTurn (h : Fin (4 * n)) :
    (seifertRegion D) (D.edgePair.val (D.smoothingTurn (D.smoothingChoice D.seifertState) h)) =
      (seifertRegion D) h := by
  have h1 : D.edgePair.val (D.smoothingTurn (D.smoothingChoice D.seifertState) h) =
      (D.statePerm D.seifertState)⁻¹ h := by
    rw [Perm.eq_inv_iff_eq, statePerm_apply, D.edgePair.apply_apply, smoothingTurn_apply_apply]
  rw [h1, seifertRegion_statePerm_inv]

private def seifertSideRegion (b : Bool) : D.CrossingCircle D.seifertState → (SeifertRegion D) :=
  Quotient.lift
    (fun h ↦ if D.orientation h = b then seifertRegion D h
      else seifertRegion D (D.edgePair.val h))
    (fun a b' hab ↦ by
      induction hab with
      | rel x y hxy =>
        rcases hxy with rfl | rfl
        · cases b <;> cases hx : D.orientation x <;> simp [hx, D.edgePair.apply_apply]
        · cases b <;> cases hx : D.orientation x <;>
            simp [hx, seifertRegion_smoothingTurn_eq_of_false, seifertRegion_edgePair_smoothingTurn]
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)

/-- The Seifert region lying immediately to the **left** of a crossing-bearing Seifert circle. -/
def seifertLeftRegion : D.CrossingCircle D.seifertState → (SeifertRegion D) :=
  (seifertSideRegion D) true

/-- The Seifert region lying immediately to the **right** of a crossing-bearing Seifert circle. -/
def seifertRightRegion : D.CrossingCircle D.seifertState → (SeifertRegion D) :=
  (seifertSideRegion D) false

/-- Evaluating `seifertLeftRegion` on the Seifert circle of a half-edge. -/
theorem seifertLeftRegion_mk (h : Fin (4 * n)) :
    (seifertLeftRegion D) ⟦h⟧ =
      if D.orientation h then (seifertRegion D) h else (seifertRegion D) (D.edgePair.val h) := by
  simp [seifertLeftRegion, seifertSideRegion]

/-- Evaluating `seifertRightRegion` on the Seifert circle of a half-edge. -/
theorem seifertRightRegion_mk (h : Fin (4 * n)) :
    (seifertRightRegion D) ⟦h⟧ =
      if D.orientation h then (seifertRegion D) (D.edgePair.val h) else (seifertRegion D) h := by
  cases ho : D.orientation h <;> simp [seifertRightRegion, seifertSideRegion, ho]

/-- For an outgoing half-edge `h`, the left region of its Seifert circle is `D.seifertRegion h`. -/
@[simp]
theorem seifertLeftRegion_mk_of_true (h : Fin (4 * n)) (ho : D.orientation h = true) :
    (seifertLeftRegion D) ⟦h⟧ = (seifertRegion D) h := by
  simp [seifertLeftRegion_mk, ho]

/-- For an incoming half-edge `h`, the right region of its Seifert circle is
`D.seifertRegion h`. -/
@[simp]
theorem seifertRightRegion_mk_of_false (h : Fin (4 * n)) (ho : D.orientation h = false) :
    (seifertRightRegion D) ⟦h⟧ = (seifertRegion D) h := by
  simp [seifertRightRegion_mk, ho]

/-- For an outgoing half-edge `h`, the right region of its Seifert circle is
`D.seifertRegion (D.edgePair.val h)`. -/
@[simp]
theorem seifertRightRegion_mk_of_true (h : Fin (4 * n)) (ho : D.orientation h = true) :
    (seifertRightRegion D) ⟦h⟧ = (seifertRegion D) (D.edgePair.val h) := by
  simp [seifertRightRegion_mk, ho]

/-- For an incoming half-edge `h`, the left region of its Seifert circle is
`D.seifertRegion (D.edgePair.val h)`. -/
@[simp]
theorem seifertLeftRegion_mk_of_false (h : Fin (4 * n)) (ho : D.orientation h = false) :
    (seifertLeftRegion D) ⟦h⟧ = (seifertRegion D) (D.edgePair.val h) := by
  simp [seifertLeftRegion_mk, ho]

/-! ### Connectedness, multigraph bound, tree count, and genus zero -/

private theorem reflTransGen_symm {α : Type*} {r : α → α → Prop}
    (hsym : ∀ a b, r a b → r b a) {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (hsym _ _ hbc)).trans ih

/-- When the underlying graph of `D` is connected, the Seifert region multigraph (with edges given
by crossing-bearing Seifert circles joining their left and right regions) is connected. -/
theorem seifertRegion_connected (hconn : D.toPermutationTriple.IsConnected)
    (R₁ R₂ : (SeifertRegion D)) :
    Relation.ReflTransGen
      (fun a b ↦ ∃ C : D.CrossingCircle D.seifertState,
        ((seifertLeftRegion D) C = a ∧ (seifertRightRegion D) C = b) ∨
        ((seifertLeftRegion D) C = b ∧ (seifertRightRegion D) C = a))
      R₁ R₂ := by
  let Adj : (SeifertRegion D) → (SeifertRegion D) → Prop :=
    fun a b ↦ ∃ C : D.CrossingCircle D.seifertState,
      ((seifertLeftRegion D) C = a ∧ (seifertRightRegion D) C = b) ∨
      ((seifertLeftRegion D) C = b ∧ (seifertRightRegion D) C = a)
  have hadj_symm : ∀ a b, Adj a b → Adj b a := by
    rintro a b ⟨C, h | h⟩
    · exact ⟨C, Or.inr h⟩
    · exact ⟨C, Or.inl h⟩
  have hadj_edge : ∀ h : Fin (4 * n),
    Adj ((seifertRegion D) h) ((seifertRegion D) (D.edgePair.val h)) :=
    fun h ↦ by
      refine ⟨⟦h⟧, ?_⟩
      cases ho : D.orientation h
      · exact Or.inr
          ⟨seifertLeftRegion_mk_of_false D h ho, seifertRightRegion_mk_of_false D h ho⟩
      · exact Or.inl ⟨(seifertLeftRegion_mk_of_true D) h ho, (seifertRightRegion_mk_of_true D) h ho⟩
  have hadj_rot : ∀ h : Fin (4 * n),
      Adj ((seifertRegion D) h) ((seifertRegion D) (D.crossingRotation h)) := fun h ↦ by
    have hrot : D.crossingRotation h = D.edgePair.val (D.facePerm h) := by
      simp [facePerm_apply, D.edgePair.apply_apply]
    rw [hrot, ← (seifertRegion_facePerm D) h]
    exact hadj_edge (D.facePerm h)
  have hstep : ∀ g ∈ D.toPermutationTriple.monodromyGroup,
      ∀ h : Fin (4 * n),
        Relation.ReflTransGen Adj (seifertRegion D h) (seifertRegion D (g h)) := by
    intro g hg
    rw [← PermutationTriple.closure_pair_eq_monodromyGroup] at hg
    refine Subgroup.closure_induction (p := fun g _ ↦ ∀ h : Fin (4 * n),
        Relation.ReflTransGen Adj ((seifertRegion D) h) ((seifertRegion D) (g h)))
      ?_ ?_ ?_ ?_ hg
    · rintro g (rfl | rfl) h
      · rw [toPermutationTriple_σ0]
        exact Relation.ReflTransGen.single (hadj_rot h)
      · rw [toPermutationTriple_σ1]
        exact Relation.ReflTransGen.single (hadj_edge h)
    · intro h
      exact Relation.ReflTransGen.refl
    · intro g₁ g₂ _ _ ih1 ih2 h
      exact (ih2 h).trans (ih1 (g₂ h))
    · intro g _ ih h
      have hback := ih (g⁻¹ h)
      rw [Perm.inv_def, Equiv.apply_symm_apply] at hback
      exact reflTransGen_symm hadj_symm hback
  induction R₁ using Quotient.ind with
  | _ h₁ =>
    induction R₂ using Quotient.ind with
    | _ h₂ =>
      obtain ⟨⟨g, hg⟩, hgh⟩ := hconn.isPretransitive.exists_smul_eq h₁ h₂
      have hgh' : g h₁ = h₂ := hgh
      rw [← hgh']
      exact hstep g hg h₁

private theorem exists_crossing_edge {V E : Type*} (src tgt : E → V) (S : Finset V)
    {u w : V} (hu : u ∈ S) (hw : w ∉ S)
    (h : Relation.ReflTransGen
      (fun a b ↦ ∃ e : E, (src e = a ∧ tgt e = b) ∨ (src e = b ∧ tgt e = a)) u w) :
    ∃ e : E, (src e ∈ S ∧ tgt e ∉ S) ∨ (tgt e ∈ S ∧ src e ∉ S) := by
  induction h with
  | refl => exact absurd hu hw
  | @tail b c _ hbc ih =>
    by_cases hb : b ∈ S
    · rcases hbc with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨e, Or.inl ⟨hb, hw⟩⟩
      · exact ⟨e, Or.inr ⟨hb, hw⟩⟩
    · exact ih hb

/-- In any connected finite multigraph `(V, E, src, tgt)`, `card V ≤ card E + 1`. -/
private theorem card_le_card_add_one_of_connected {V E : Type*} [Fintype V] [Fintype E]
    (src tgt : E → V)
    (hconn : ∀ u v : V, Relation.ReflTransGen
      (fun a b ↦ ∃ e : E, (src e = a ∧ tgt e = b) ∨ (src e = b ∧ tgt e = a)) u v) :
    Fintype.card V ≤ Fintype.card E + 1 := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · simp [Fintype.card_eq_zero]
  let out : Finset V → Finset E := fun S ↦ Finset.univ.filter fun e ↦ ¬(src e ∈ S ∧ tgt e ∈ S)
  suffices h : ∀ (k : ℕ) (S : Finset V), S.Nonempty → Fintype.card V - S.card = k →
      Fintype.card V ≤ S.card + (out S).card by
    have h1 := h (Fintype.card V - 1) {v₀} ⟨v₀, Finset.mem_singleton_self v₀⟩ (by simp)
    have h2 : (out {v₀}).card ≤ Fintype.card E := Finset.card_le_univ (out {v₀})
    simp only [Finset.card_singleton] at h1
    omega
  intro k
  induction k with
  | zero => intro S _ hk; omega
  | succ k ih =>
    intro S ⟨u, hu⟩ hk
    have hlt : S.card < (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hstep : ∀ (v : V) (e : E), v ∉ S →
        (src e ∈ insert v S ∧ tgt e ∈ insert v S) → ¬(src e ∈ S ∧ tgt e ∈ S) →
        Fintype.card V ≤ S.card + (out S).card := by
      intro v e hv hins hout
      have hsub : out (insert v S) ⊆ (out S).erase e := by
        intro e' he'
        simp only [out, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
        refine ⟨fun hEq ↦ by subst hEq; exact he' hins,
          fun ⟨h1, h2⟩ ↦ he' ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2⟩⟩
      have he_mem : e ∈ out S := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hout⟩
      have hcard_out : (out (insert v S)).card + 1 ≤ (out S).card := by
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem he_mem] at this
        have hpos : 0 < (out S).card := Finset.card_pos.mpr ⟨e, he_mem⟩
        omega
      have hih := ih (insert v S) ⟨u, Finset.mem_insert_of_mem hu⟩
        (by rw [Finset.card_insert_of_notMem hv]; omega)
      rw [Finset.card_insert_of_notMem hv] at hih
      omega
    obtain ⟨e, ⟨hs, ht⟩ | ⟨ht, hs⟩⟩ := exists_crossing_edge src tgt S hu hw (hconn u w)
    · exact hstep (tgt e) e ht ⟨Finset.mem_insert_of_mem hs, Finset.mem_insert_self _ _⟩
        (fun h ↦ ht h.2)
    · exact hstep (src e) e hs ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ht⟩
        (fun h ↦ hs h.1)

/-- For a connected planar oriented PD-code, the number of Seifert regions is one more than the
number of crossing-bearing Seifert circles (`Nat.card` form). -/
theorem natCard_seifertRegion_eq
    (hconn : D.toPermutationTriple.IsConnected) (hplanar : D.toPDCode.IsPlanar) :
    Nat.card (SeifertRegion D) = Fintype.card (D.CrossingCircle D.seifertState) + 1 := by
  have hlower :
      2 * (Fintype.card (D.CrossingCircle D.seifertState) : ℤ) + 2 ≤
        2 * (Nat.card (SeifertRegion D) : ℤ) := by
    rw [← (eulerChar_seifertPermTriple_of_connected_planar D) hconn hplanar]
    exact (seifertPermTriple D).eulerChar_le_two_mul_card_monodromyOrbits
  have hupper : Nat.card (SeifertRegion D) ≤
      Fintype.card (D.CrossingCircle D.seifertState) + 1 := by
    let _ : Fintype (SeifertRegion D) := Fintype.ofFinite (SeifertRegion D)
    rw [Nat.card_eq_fintype_card]
    exact card_le_card_add_one_of_connected (seifertLeftRegion D) (seifertRightRegion D)
      ((seifertRegion_connected D) hconn)
  omega

/-- For a connected planar oriented PD-code, the Seifert region graph is a finite tree:
`Fintype.card D.SeifertRegion = Fintype.card (D.CrossingCircle D.seifertState) + 1`. -/
theorem card_seifertRegion_eq [Fintype (SeifertRegion D)]
    (hconn : D.toPermutationTriple.IsConnected) (hplanar : D.toPDCode.IsPlanar) :
    Fintype.card (SeifertRegion D) = Fintype.card (D.CrossingCircle D.seifertState) + 1 := by
  rw [← Nat.card_eq_fintype_card]
  exact (natCard_seifertRegion_eq D) hconn hplanar

/-- For a connected planar oriented PD-code, every Seifert region has restricted Euler
characteristic `2` (equivalently, genus `0`). -/
theorem eulerChar_restrictToOrbit_seifertPermTriple_eq_two
    (hconn : D.toPermutationTriple.IsConnected) (hplanar : D.toPDCode.IsPlanar)
    (R : (SeifertRegion D)) :
    ((seifertPermTriple D).restrictToOrbit R).eulerChar = 2 := by
  classical
  let _ : Fintype (SeifertRegion D) := Fintype.ofFinite (SeifertRegion D)
  have hsum :
      (seifertPermTriple D).eulerChar =
        2 * (Nat.card (SeifertRegion D) : ℤ) -
          2 * ∑ O : (SeifertRegion D), (((seifertPermTriple D).restrictToOrbit O).genus : ℤ) :=
    (seifertPermTriple D).eulerChar_eq_two_mul_card_sub_two_mul_sum_genus
  rw [(eulerChar_seifertPermTriple_of_connected_planar D) hconn hplanar,
    (natCard_seifertRegion_eq D) hconn hplanar] at hsum
  have hzero :
      ∑ O : (SeifertRegion D), (((seifertPermTriple D).restrictToOrbit O).genus : ℤ) = 0 := by
    push_cast at hsum
    omega
  have hR : (((seifertPermTriple D).restrictToOrbit R).genus : ℤ) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun O _ ↦ Int.natCast_nonneg _)).mp hzero R
      (Finset.mem_univ R)
  have hconnR := (seifertPermTriple D).isConnected_restrictToOrbit R
  have htwo := hconnR.two_sub_two_mul_genus
  omega

/-! ### Face-level fork existence at shared Seifert regions -/

private theorem crossingRotation_seifertCornerSwap (h : Fin (4 * n)) :
    D.crossingRotation ((seifertCornerSwap D) h) =
      D.smoothingTurn (D.smoothingChoice D.seifertState) h := by
  rw [seifertCornerSwap_apply, Perm.inv_def, Equiv.apply_symm_apply]

private theorem orientation_crossingRotation_sq (h : Fin (4 * n)) :
    D.orientation (D.crossingRotation (D.crossingRotation h)) = !D.orientation h := by
  obtain ⟨x, rfl⟩ := D.halfEdge.surjective h
  obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
  rw [crossingRotation_crossing, crossing_apply, crossingRotation_crossing, ← crossing_apply]
  exact D.orientation_crossing_of_add_two_eq i (by rw [add_assoc]; rfl)

private theorem exists_rep_with_orientation (b : Bool) (C : D.CrossingCircle D.seifertState) :
    ∃ x : Fin (4 * n), D.orientation x = b ∧ (⟦x⟧ : D.CrossingCircle D.seifertState) = C := by
  induction C using Quotient.ind with
  | _ u =>
    by_cases hu : D.orientation u = b
    · exact ⟨u, hu, rfl⟩
    · refine ⟨D.edgePair.val u, ?_, CrossingCircle.mk_edgePair u⟩
      rw [orientation_edgePair]
      cases hb : b <;> cases hdu : D.orientation u <;> simp_all

private theorem exists_same_face_of_seifertRegion_eq_aux (b : Bool)
    {C₁ C₂ : D.CrossingCircle D.seifertState} (hC : C₁ ≠ C₂)
    {x₁ x₂ : Fin (4 * n)}
    (ho₁ : D.orientation x₁ = b) (hc₁ : (⟦x₁⟧ : D.CrossingCircle D.seifertState) = C₁)
    (ho₂ : D.orientation x₂ = b) (hc₂ : (⟦x₂⟧ : D.CrossingCircle D.seifertState) = C₂)
    (hR : (seifertRegion D) x₁ = (seifertRegion D) x₂) :
    ∃ q₁ q₂ : Fin (4 * n),
      D.orientation q₁ = b ∧ D.orientation q₂ = b ∧
      D.face q₁ = D.face q₂ ∧
      (⟦q₁⟧ : D.CrossingCircle D.seifertState) ≠ ⟦q₂⟧ := by
  by_contra hno
  push Not at hno
  let HasCircle : Fin (4 * n) → Prop :=
    fun x ↦ ∃ q : Fin (4 * n),
      D.face q = D.face x ∧ D.orientation q = b ∧ (⟦q⟧ : D.CrossingCircle D.seifertState) = C₁
  have hface_inv : ∀ x, HasCircle (D.facePerm x) ↔ HasCircle x := by
    intro x
    simp [HasCircle]
  have hswap_imp : ∀ x, HasCircle x → HasCircle ((seifertCornerSwap D) x) := by
    intro x ⟨q, hfq, hoq, hcq⟩
    by_cases hfix : (seifertCornerSwap D) x = x
    · rw [hfix]
      exact ⟨q, hfq, hoq, hcq⟩
    · have hor : D.orientation x = D.orientation (D.crossingRotation x) := by
        by_contra hne
        exact hfix ((seifertCornerSwap_eq_self_of_orientation_ne D) hne)
      have hsq : (seifertCornerSwap D) x = D.crossingRotation (D.crossingRotation x) :=
        (seifertCornerSwap_eq_crossingRotation_sq_of_orientation_eq D) hor
      by_cases hxb : D.orientation x = b
      · have hcx : (⟦x⟧ : D.CrossingCircle D.seifertState) = C₁ :=
          (hno x q hxb hoq hfq.symm).trans hcq
        refine ⟨D.facePerm ((seifertCornerSwap D) x), D.face_facePerm _, ?_, ?_⟩
        · rw [facePerm_apply, (crossingRotation_seifertCornerSwap D), orientation_edgePair,
            orientation_smoothingTurn_seifertState, Bool.not_not, hxb]
        · rw [facePerm_apply, (crossingRotation_seifertCornerSwap D), CrossingCircle.mk_edgePair,
            CrossingCircle.mk_smoothingTurn, hcx]
      · have hxb' : D.orientation x = !b := by
          cases hb : b <;> cases hdx : D.orientation x <;> simp_all
        let z := D.facePerm x
        have hfz : D.face z = D.face x := D.face_facePerm x
        have hoz : D.orientation z = b := by
          simp [z, facePerm_apply, ← hor, hxb']
        have hcz : (⟦z⟧ : D.CrossingCircle D.seifertState) = C₁ :=
          (hno z q hoz hoq (hfz.trans hfq.symm)).trans hcq
        let w := (seifertCornerSwap D) x
        refine ⟨w, rfl, ?_, ?_⟩
        · rw [show w = D.crossingRotation (D.crossingRotation x) from hsq,
            (orientation_crossingRotation_sq D), hxb', Bool.not_not]
        · have hsm : D.smoothingTurn (D.smoothingChoice D.seifertState) w =
              D.crossingRotation x := by
            rw [← (crossingRotation_seifertCornerSwap D) w, show (seifertCornerSwap D) w = x from
              (seifertCornerSwap_apply_apply D) x]
          have hcw : (⟦w⟧ : D.CrossingCircle D.seifertState) = ⟦z⟧ := by
            rw [← CrossingCircle.mk_smoothingTurn w, hsm,
              ← CrossingCircle.mk_edgePair (D.crossingRotation x), ← facePerm_apply]
          exact hcw.trans hcz
  have hswap_inv : ∀ x, HasCircle ((seifertCornerSwap D) x) ↔ HasCircle x := fun x ↦
    ⟨fun h ↦ by simpa only [(seifertCornerSwap_apply_apply D)] using hswap_imp _ h, hswap_imp x⟩
  have hstate_inv : ∀ x, HasCircle (D.statePerm D.seifertState x) ↔ HasCircle x := by
    intro x
    have hprod : D.statePerm D.seifertState x = (seifertCornerSwap D) (D.facePerm⁻¹ x) := by
      have h1 := (seifertPermTriple D).product_eq_one
      have h2 : D.statePerm D.seifertState = (seifertCornerSwap D) * D.facePerm⁻¹ := by
        rw [← (seifertCornerSwap_inv D)]
        simpa only [seifertPermTriple_σ0, seifertPermTriple_σ1, seifertPermTriple_σinf,
          one_mul] using (eq_inv_mul_of_mul_eq (eq_mul_inv_of_mul_eq h1))
      simp [h2]
    rw [hprod, hswap_inv]
    have hinv := hface_inv (D.facePerm⁻¹ x)
    simpa only [Perm.inv_def, Equiv.apply_symm_apply] using hinv.symm
  have hmono : ∀ g ∈ (seifertPermTriple D).monodromyGroup, ∀ x, HasCircle (g x) ↔ HasCircle x := by
    intro g hg
    rw [← PermutationTriple.closure_pair_eq_monodromyGroup] at hg
    refine Subgroup.closure_induction (p := fun g _ ↦ ∀ x, HasCircle (g x) ↔ HasCircle x)
      ?_ ?_ ?_ ?_ hg
    · rintro g (rfl | rfl) x
      · exact hface_inv x
      · exact hstate_inv x
    · intro x
      exact Iff.rfl
    · intro g₁ g₂ _ _ ih1 ih2 x
      exact (ih1 (g₂ x)).trans (ih2 x)
    · intro g _ ih x
      simpa only [Perm.inv_def, Equiv.apply_symm_apply] using (ih (g⁻¹ x)).symm
  obtain ⟨⟨g, hg⟩, hgx⟩ := Quotient.exact hR
  have hgx' : g x₂ = x₁ := hgx
  have hx₁ : HasCircle x₁ := ⟨x₁, rfl, ho₁, hc₁⟩
  have hx₂ : HasCircle x₂ := (hmono g hg x₂).mp (hgx'.symm ▸ hx₁)
  obtain ⟨q, hfq, hoq, hcq⟩ := hx₂
  exact hC (hcq.symm.trans ((hno q x₂ hoq ho₂ hfq).trans hc₂))

/-- If two distinct crossing-bearing Seifert circles share the same right Seifert region, then
there is a face of `D` containing two incoming (`orientation = false`) half-edges belonging to
distinct Seifert circles. -/
theorem exists_same_face_of_seifertRightRegion_eq
    {C₁ C₂ : D.CrossingCircle D.seifertState} (hC : C₁ ≠ C₂)
    (hR : (seifertRightRegion D) C₁ = (seifertRightRegion D) C₂) :
    ∃ q₁ q₂ : Fin (4 * n),
      D.orientation q₁ = false ∧ D.orientation q₂ = false ∧
      D.face q₁ = D.face q₂ ∧
      (⟦q₁⟧ : D.CrossingCircle D.seifertState) ≠ ⟦q₂⟧ := by
  obtain ⟨x₁, ho₁, hc₁⟩ := (exists_rep_with_orientation D) false C₁
  obtain ⟨x₂, ho₂, hc₂⟩ := (exists_rep_with_orientation D) false C₂
  have hreg : (seifertRegion D) x₁ = (seifertRegion D) x₂ := by
    rw [← (seifertRightRegion_mk_of_false D) x₁ ho₁, ← (seifertRightRegion_mk_of_false D) x₂ ho₂,
      hc₁, hc₂, hR]
  exact (exists_same_face_of_seifertRegion_eq_aux D) false hC ho₁ hc₁ ho₂ hc₂ hreg

/-- If two distinct crossing-bearing Seifert circles share the same left Seifert region, then
there is a face of `D` containing two outgoing (`orientation = true`) half-edges belonging to
distinct Seifert circles. -/
theorem exists_same_face_of_seifertLeftRegion_eq
    {C₁ C₂ : D.CrossingCircle D.seifertState} (hC : C₁ ≠ C₂)
    (hR : (seifertLeftRegion D) C₁ = (seifertLeftRegion D) C₂) :
    ∃ q₁ q₂ : Fin (4 * n),
      D.orientation q₁ = true ∧ D.orientation q₂ = true ∧
      D.face q₁ = D.face q₂ ∧
      (⟦q₁⟧ : D.CrossingCircle D.seifertState) ≠ ⟦q₂⟧ := by
  obtain ⟨x₁, ho₁, hc₁⟩ := (exists_rep_with_orientation D) true C₁
  obtain ⟨x₂, ho₂, hc₂⟩ := (exists_rep_with_orientation D) true C₂
  have hreg : (seifertRegion D) x₁ = (seifertRegion D) x₂ := by
    rw [← (seifertLeftRegion_mk_of_true D) x₁ ho₁, ← (seifertLeftRegion_mk_of_true D) x₂ ho₂,
      hc₁, hc₂, hR]
  exact (exists_same_face_of_seifertRegion_eq_aux D) true hC ho₁ hc₁ ho₂ hc₂ hreg

end PaperLib.OrientedPDCode
