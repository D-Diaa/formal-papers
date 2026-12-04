/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.PDCode.AlexanderNumbering
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.KnotTheory.PDCode.Components

import PaperLib.KnotTheory.PDCode.Region.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.KnotTheory.PDCode.Oriented.Component
import TauCeti.KnotTheory.PDCode.Planar

/-!
# Viro–Shumakovich Formulas for Arnold's Plane-Curve Invariants `J⁺`, `J⁻`, and `St`

This module develops genuine diagram-based Viro–Shumakovich formulas for V. I. Arnold's
regular-homotopy invariants `(J⁺, J⁻, St)` directly on `TauCeti.OrientedPDCode`:
1. **Alexander (winding) numberings & crossing indices**: built on
   `TauCeti.OrientedPDCode.IsAlexanderNumbering` and `TauCeti.OrientedPDCode.leftInSlot`,
   defining `crossingAlexIndex` and proving the corner-average identity
   `four_mul_crossingAlexIndex_eq_sum_corners`.
2. **Viro's `J⁻` and `J⁺` formulas**: `arnoldJMinus`, `arnoldJPlus`, the universal difference
   identity `J⁺ - J⁻ = n`, and the universal parity theorem `2 ∣ J⁺` for every single-component
   oriented planar diagram (`even_arnoldJPlus_of_crossingComponentCount_eq_one`).
3. **Shumakovich's `St` formula & full basepoint invariance**: `IsGaussTraversal`,
   `shumakovichSign`, `arnoldSt`, single-step basepoint-rotation invariance
   (`arnoldSt_rotate_basepoint`), and full independence of the Gauss traversal
   (`arnoldSt_eq_of_isGaussTraversal`).

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.KnotTheory.BKLDowkerPolyak.crossingAlexIndex`
* `PaperLib.KnotTheory.BKLDowkerPolyak.arnoldJMinus`
* `PaperLib.KnotTheory.BKLDowkerPolyak.arnoldJPlus`
* `PaperLib.KnotTheory.BKLDowkerPolyak.IsGaussTraversal`
* `PaperLib.KnotTheory.BKLDowkerPolyak.shumakovichSign`
* `PaperLib.KnotTheory.BKLDowkerPolyak.arnoldSt`

## Main results

* `PaperLib.KnotTheory.BKLDowkerPolyak.even_arnoldJPlus_of_crossingComponentCount_eq_one`
* `PaperLib.KnotTheory.BKLDowkerPolyak.arnoldSt_rotate_basepoint`
* `PaperLib.KnotTheory.BKLDowkerPolyak.arnoldSt_eq_of_isGaussTraversal`

## References

* V. I. Arnold, *Topological Invariants of Plane Curves and Caustics*, University Lecture Series 5,
  AMS (1994).
* O. Viro, *Generic immersions of the circle to surfaces and the complex topology of real algebraic
  curves*, Amer. Math. Soc. Transl. Ser. 2, 173 (1996), 231–252.
* A. Shumakovich, *Explicit formulas for the strangeness of plane curves*, Algebra i Analiz 7
  (1995), 165–199.
-/

namespace PaperLib.KnotTheory.BKLDowkerPolyak

public section

open TauCeti

/-! ### 1. Alexander (Winding) Numberings and Crossing Indices -/

/-- Adding a constant to every face label preserves
`TauCeti.OrientedPDCode.IsAlexanderNumbering`. -/
theorem isAlexanderNumbering_add_const {n : ℕ} {D : OrientedPDCode n}
    {lam : D.toPDCode.Face → ℤ} (hlam : D.IsAlexanderNumbering lam) (c : ℤ) :
    D.IsAlexanderNumbering (fun f => lam f + c) := by
  rw [OrientedPDCode.isAlexanderNumbering_iff] at hlam ⊢
  intro h; have := hlam h; omega

private theorem crossing_inj {n : ℕ} (D : OrientedPDCode n) {i j : Fin n} {s t : Fin 4}
    (h : D.crossing i s = D.crossing j t) : i = j ∧ s = t := by
  rw [PDCode.crossing_apply, PDCode.crossing_apply] at h
  have hp := (PDCode.crossingSlotEquiv n).injective (D.halfEdge.injective h)
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

private theorem face_edgePair_crossing_add_one {n : ℕ} (D : OrientedPDCode n) (i : Fin n)
    (s : Fin 4) :
    D.toPDCode.face (D.edgePair.val (D.crossing i (s + 1))) =
      D.toPDCode.face (D.crossing i s) := by
  have hfp : D.toPDCode.facePerm (D.crossing i s) = D.edgePair.val (D.crossing i (s + 1)) := by
    rw [PDCode.facePerm_apply, PDCode.crossing_apply, PDCode.crossingRotation_crossing]
  rw [← hfp, PDCode.face_facePerm]

/-- The Viro–Alexander index `ind(i)` of crossing `i`, equal to the average of the four adjacent
face winding numbers (which take values `a, a + 1, a + 2, a + 1` around `i`, so `ind(i) = a + 1`).
-/
def crossingAlexIndex {n : ℕ} (D : OrientedPDCode n) (lam : D.toPDCode.Face → ℤ)
    (i : Fin n) : ℤ :=
  lam (D.toPDCode.face (D.crossing i (D.leftInSlot i))) + 1

/-- Definitional unfolding of `crossingAlexIndex`. -/
theorem crossingAlexIndex_def {n : ℕ} (D : OrientedPDCode n) (lam : D.toPDCode.Face → ℤ)
    (i : Fin n) :
    crossingAlexIndex D lam i =
      lam (D.toPDCode.face (D.crossing i (D.leftInSlot i))) + 1 := by rfl

/-- Around crossing `i`, the four corner face winding numbers at slots `s₀, s₀+1, s₀+2, s₀+3`
(where `s₀ = D.leftInSlot i`) are `ind - 1, ind, ind + 1, ind`. -/
theorem windingNum_crossing_corners {n : ℕ} {D : OrientedPDCode n}
    {lam : D.toPDCode.Face → ℤ} (hlam : D.IsAlexanderNumbering lam) (i : Fin n) :
    lam (D.toPDCode.face (D.crossing i (D.leftInSlot i))) = crossingAlexIndex D lam i - 1 ∧
    lam (D.toPDCode.face (D.crossing i (D.leftInSlot i + 1))) = crossingAlexIndex D lam i ∧
    lam (D.toPDCode.face (D.crossing i (D.leftInSlot i + 2))) = crossingAlexIndex D lam i + 1 ∧
    lam (D.toPDCode.face (D.crossing i (D.leftInSlot i + 3))) = crossingAlexIndex D lam i := by
  rw [OrientedPDCode.isAlexanderNumbering_iff] at hlam
  have h1 := hlam (D.crossing i (D.leftInSlot i + 1))
  rw [D.orientation_leftInSlot_add_one, face_edgePair_crossing_add_one] at h1
  have h2 := hlam (D.crossing i (D.leftInSlot i + 2))
  have hs2 : D.leftInSlot i + 2 = (D.leftInSlot i + 1) + 1 := by abel
  have hf2 : D.toPDCode.face (D.edgePair.val (D.crossing i (D.leftInSlot i + 2))) =
      D.toPDCode.face (D.crossing i (D.leftInSlot i + 1)) := by
    rw [hs2]; exact face_edgePair_crossing_add_one D i (D.leftInSlot i + 1)
  rw [D.orientation_leftInSlot_add_two, hf2] at h2
  have h3 := hlam (D.crossing i (D.leftInSlot i + 3))
  have hs3 : D.leftInSlot i + 3 = (D.leftInSlot i + 2) + 1 := by abel
  have hf3 : D.toPDCode.face (D.edgePair.val (D.crossing i (D.leftInSlot i + 3))) =
      D.toPDCode.face (D.crossing i (D.leftInSlot i + 2)) := by
    rw [hs3]; exact face_edgePair_crossing_add_one D i (D.leftInSlot i + 2)
  rw [D.orientation_leftInSlot_add_three, hf3] at h3
  simp only [↓reduceIte, Bool.false_eq_true] at h1 h2 h3
  rw [crossingAlexIndex_def]; refine ⟨by omega, by omega, by omega, by omega⟩

/-- The crossing index `crossingAlexIndex D lam i` is genuinely the average of all four corner
face winding numbers around crossing `i` (independent of slot ordering). -/
theorem four_mul_crossingAlexIndex_eq_sum_corners {n : ℕ} {D : OrientedPDCode n}
    {lam : D.toPDCode.Face → ℤ} (hlam : D.IsAlexanderNumbering lam) (i : Fin n) :
    4 * crossingAlexIndex D lam i =
      ∑ s : Fin 4, lam (D.toPDCode.face (D.crossing i s)) := by
  have hc := windingNum_crossing_corners hlam i
  have hsum : (∑ s : Fin 4, lam (D.toPDCode.face (D.crossing i s))) =
      ∑ k : Fin 4, lam (D.toPDCode.face (D.crossing i (D.leftInSlot i + k))) :=
    (Equiv.sum_comp (Equiv.addLeft (D.leftInSlot i))
      (fun s : Fin 4 => lam (D.toPDCode.face (D.crossing i s)))).symm
  rw [hsum, Fin.sum_univ_four]
  simp only [add_zero]
  omega

/-! ### 2. Viro's `J⁻` and `J⁺` Formulas, Difference Identity, and Universal Parity -/

/-- Viro's explicit diagram formula for Arnold's `J⁻` invariant on an oriented planar diagram
with winding numbering `lam`: `J⁻(D, λ) = 1 - ∑_{f ∈ Faces} λ(f)² + ∑_{i ∈ Crossings} ind(i)²`. -/
noncomputable def arnoldJMinus {n : ℕ} (D : OrientedPDCode n)
    (lam : D.toPDCode.Face → ℤ) : ℤ :=
  1 - (∑ f : D.toPDCode.Face, (lam f) ^ 2) + ∑ i : Fin n, (crossingAlexIndex D lam i) ^ 2

/-- Definitional unfolding of `arnoldJMinus`. -/
theorem arnoldJMinus_def {n : ℕ} (D : OrientedPDCode n) (lam : D.toPDCode.Face → ℤ)
    [inst : Fintype D.toPDCode.Face] :
    arnoldJMinus D lam =
      1 - (∑ f : D.toPDCode.Face, (lam f) ^ 2) +
        ∑ i : Fin n, (crossingAlexIndex D lam i) ^ 2 := by
  unfold arnoldJMinus
  rw [Subsingleton.elim (PDCode.instFintypeFace D.toPDCode) inst]

/-- Viro's explicit diagram formula for Arnold's `J⁺` invariant on an oriented planar diagram
with winding numbering `lam`: `J⁺(D, λ) = J⁻(D, λ) + n`. -/
noncomputable def arnoldJPlus {n : ℕ} (D : OrientedPDCode n)
    (lam : D.toPDCode.Face → ℤ) : ℤ :=
  arnoldJMinus D lam + (n : ℤ)

/-- Definitional unfolding of `arnoldJPlus`. -/
theorem arnoldJPlus_def {n : ℕ} (D : OrientedPDCode n) (lam : D.toPDCode.Face → ℤ) :
    arnoldJPlus D lam = arnoldJMinus D lam + (n : ℤ) := by rfl

/-- Universal Arnold difference identity: `J⁺(D, λ) - J⁻(D, λ) = n` (the double-point count). -/
@[simp] theorem arnoldJPlus_sub_arnoldJMinus {n : ℕ} (D : OrientedPDCode n)
    (lam : D.toPDCode.Face → ℤ) :
    arnoldJPlus D lam - arnoldJMinus D lam = (n : ℤ) := by
  rw [arnoldJPlus_def]; ring

private theorem sign_val_eq_neg_one_pow {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ (Fintype.card α - TauCeti.orbitCount σ) := by
  rw [Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount]
  simp

private theorem sum_sq_mod_two_eq_card_odd {α : Type*} [Fintype α] (f : α → ℤ) :
    (∑ a : α, (f a) ^ 2) % 2 = ((Finset.univ.filter fun a : α => Odd (f a)).card : ℤ) % 2 := by
  classical
  have h1 : ∀ s : Finset α,
      (∑ a ∈ s, (f a) ^ 2) % 2 = ((s.filter fun a : α => Odd (f a)).card : ℤ) % 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.filter_insert]
      by_cases ho : Odd (f a)
      · have hnot : a ∉ s.filter (fun a : α => Odd (f a)) := fun h =>
          ha (Finset.mem_filter.mp h).1
        simp only [ho, ↓reduceIte, Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
        rcases ho with ⟨k, hk⟩
        have hsq : (f a) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by rw [hk]; ring
        omega
      · simp only [ho, ↓reduceIte]
        rcases Int.not_odd_iff_even.mp ho with ⟨k, hk⟩
        have hsq : (f a) ^ 2 = 2 * (2 * k ^ 2) := by rw [hk]; ring
        omega
  exact h1 Finset.univ

private theorem list_prod_swap_inl_inr {n : ℕ} (l : List (Fin n)) (hnd : l.Nodup)
    (x : Fin n ⊕ Fin n) :
    (l.map fun i : Fin n => Equiv.swap (Sum.inl i) (Sum.inr i)).prod x =
      match x with
      | .inl j => if j ∈ l then .inr j else .inl j
      | .inr j => if j ∈ l then .inl j else .inr j := by
  induction l with
  | nil => cases x <;> simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih hnd.2]
    cases x with
    | inl j =>
      by_cases hj : j ∈ t
      · have hja : j ≠ a := fun h => hnd.1 (h ▸ hj)
        simp [hj, Equiv.swap_apply_of_ne_of_ne, hja]
      · by_cases hja : j = a
        · subst hja; simp [hj]
        · simp [hj, hja, Equiv.swap_apply_of_ne_of_ne]
    | inr j =>
      by_cases hj : j ∈ t
      · have hja : j ≠ a := fun h => hnd.1 (h ▸ hj)
        simp [hj, Equiv.swap_apply_of_ne_of_ne, hja]
      · by_cases hja : j = a
        · subst hja; simp [hj]
        · simp [hj, hja, Equiv.swap_apply_of_ne_of_ne]

private theorem sign_list_prod_swap_inl_inr {n : ℕ} (l : List (Fin n)) :
    (Equiv.Perm.sign (l.map fun i : Fin n => Equiv.swap (Sum.inl i) (Sum.inr i)).prod : ℤ) =
      (-1 : ℤ) ^ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, map_mul, Units.val_mul,
      Equiv.Perm.sign_swap (by simp), Units.val_neg, Units.val_one, ih, List.length_cons,
      pow_succ]; ring

/-- **Universal parity theorem for Viro's `J⁺` formula**: for every single-component oriented planar
diagram `D` (`D.toPDCode.crossingComponentCount = 1`) equipped with an integer winding numbering
`lam`, `arnoldJPlus D lam` is even (`2 ∣ arnoldJPlus D lam`). Proved unconditionally via the
permutation-sign identity on the `2n` odd-face half-edges `Fin n ⊕ Fin n`. -/
theorem even_arnoldJPlus_of_crossingComponentCount_eq_one {n : ℕ} (D : OrientedPDCode n)
    (lam : D.toPDCode.Face → ℤ) (hlam : D.IsAlexanderNumbering lam)
    (hcomp : D.toPDCode.crossingComponentCount = 1) :
    (2 : ℤ) ∣ arnoldJPlus D lam := by
  classical
  let oddSlotOut (i : Fin n) : Fin 4 :=
    if Odd (crossingAlexIndex D lam i) then D.leftInSlot i + 1 else D.leftInSlot i + 2
  let oddSlotIn (i : Fin n) : Fin 4 :=
    if Odd (crossingAlexIndex D lam i) then D.leftInSlot i + 3 else D.leftInSlot i
  let evenSlotOut (i : Fin n) : Fin 4 :=
    if Odd (crossingAlexIndex D lam i) then D.leftInSlot i + 2 else D.leftInSlot i + 1
  let evenSlotIn (i : Fin n) : Fin 4 :=
    if Odd (crossingAlexIndex D lam i) then D.leftInSlot i else D.leftInSlot i + 3
  have hodd_lam_out (i : Fin n) : Odd (lam (D.toPDCode.face (D.crossing i (oddSlotOut i)))) := by
    have hc := windingNum_crossing_corners hlam i
    by_cases h : Odd (crossingAlexIndex D lam i)
    · simp only [oddSlotOut, h, ↓reduceIte, hc.2.1]
    · simp only [oddSlotOut, h, ↓reduceIte, hc.2.2.1]; exact (Int.not_odd_iff_even.mp h).add_one
  have hodd_lam_in (i : Fin n) : Odd (lam (D.toPDCode.face (D.crossing i (oddSlotIn i)))) := by
    have hc := windingNum_crossing_corners hlam i
    by_cases h : Odd (crossingAlexIndex D lam i)
    · simp only [oddSlotIn, h, ↓reduceIte, hc.2.2.2]
    · rcases Int.not_odd_iff_even.mp h with ⟨k, hk⟩
      have hv : lam (D.toPDCode.face (D.crossing i (oddSlotIn i))) = 2 * (k - 1) + 1 := by
        simp only [oddSlotIn, h, ↓reduceIte, hc.1]; omega
      exact ⟨k - 1, hv⟩
  have heven_lam_out (i : Fin n) :
      ¬ Odd (lam (D.toPDCode.face (D.crossing i (evenSlotOut i)))) := by
    have hc := windingNum_crossing_corners hlam i
    by_cases h : Odd (crossingAlexIndex D lam i)
    · simp only [evenSlotOut, h, ↓reduceIte, hc.2.2.1]
      exact Int.not_odd_iff_even.mpr (h.add_odd odd_one)
    · simp only [evenSlotOut, h, ↓reduceIte, hc.2.1]; exact not_false
  have heven_lam_in (i : Fin n) :
      ¬ Odd (lam (D.toPDCode.face (D.crossing i (evenSlotIn i)))) := by
    have hc := windingNum_crossing_corners hlam i
    by_cases h : Odd (crossingAlexIndex D lam i)
    · obtain ⟨k, hk⟩ := h
      have hv : lam (D.toPDCode.face (D.crossing i (evenSlotIn i))) = k + k := by
        have hodd : Odd (crossingAlexIndex D lam i) := ⟨k, hk⟩
        simp only [evenSlotIn, hodd, ↓reduceIte, hc.1]; omega
      exact Int.not_odd_iff_even.mpr ⟨k, hv⟩
    · simp only [evenSlotIn, h, ↓reduceIte, hc.2.2.2]; exact not_false
  have hori_oddOut (i : Fin n) : D.orientation (D.crossing i (oddSlotOut i)) = true := by
    by_cases h : Odd (crossingAlexIndex D lam i) <;>
      simp only [oddSlotOut, h, ↓reduceIte, D.orientation_leftInSlot_add_one,
        D.orientation_leftInSlot_add_two]
  have hori_oddIn (i : Fin n) : D.orientation (D.crossing i (oddSlotIn i)) = false := by
    by_cases h : Odd (crossingAlexIndex D lam i) <;>
      simp only [oddSlotIn, h, ↓reduceIte, D.orientation_leftInSlot_add_three,
        D.orientation_leftInSlot]
  have hori_evenOut (i : Fin n) : D.orientation (D.crossing i (evenSlotOut i)) = true := by
    by_cases h : Odd (crossingAlexIndex D lam i) <;>
      simp only [evenSlotOut, h, ↓reduceIte, D.orientation_leftInSlot_add_two,
        D.orientation_leftInSlot_add_one]
  have fin4_cases : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
  let eOut : Fin n ⊕ Fin n ≃ {h : Fin (4 * n) // D.orientation h = true} :=
    Equiv.ofBijective
      (Sum.elim (fun i => ⟨D.crossing i (oddSlotOut i), hori_oddOut i⟩)
        (fun i => ⟨D.crossing i (evenSlotOut i), hori_evenOut i⟩))
      (by
        refine ⟨fun x y hxy => ?_, fun ⟨h, hh⟩ => ?_⟩
        · cases x with
          | inl i =>
            cases y with
            | inl j => exact congrArg Sum.inl (crossing_inj D (congrArg Subtype.val hxy)).1
            | inr j =>
              have hv : D.crossing i (oddSlotOut i) = D.crossing j (evenSlotOut j) :=
                congrArg Subtype.val hxy
              have hij := (crossing_inj D hv).1; subst hij
              have ho := hodd_lam_out i; rw [hv] at ho; exact absurd ho (heven_lam_out i)
          | inr i =>
            cases y with
            | inl j =>
              have hv : D.crossing i (evenSlotOut i) = D.crossing j (oddSlotOut j) :=
                congrArg Subtype.val hxy
              have hij := (crossing_inj D hv).1; subst hij
              have ho := hodd_lam_out i; rw [← hv] at ho; exact absurd ho (heven_lam_out i)
            | inr j => exact congrArg Sum.inr (crossing_inj D (congrArg Subtype.val hxy)).1
        · obtain ⟨z, rfl⟩ := D.halfEdge.surjective h
          obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective z
          have hs : s = D.leftInSlot i + 1 ∨ s = D.leftInSlot i + 2 := by
            have hk : s = D.leftInSlot i + (s - D.leftInSlot i) := by abel
            rcases fin4_cases (s - D.leftInSlot i) with h0 | h1 | h2 | h3
            · rw [← PDCode.crossing_apply, hk, h0, add_zero, D.orientation_leftInSlot] at hh
              exact absurd hh (by decide)
            · left; rw [hk, h1]
            · right; rw [hk, h2]
            · rw [← PDCode.crossing_apply, hk, h3, D.orientation_leftInSlot_add_three] at hh
              exact absurd hh (by decide)
          by_cases ho : Odd (crossingAlexIndex D lam i)
          · rcases hs with rfl | rfl
            · exact ⟨.inl i, Subtype.ext (by simp [oddSlotOut, ho, PDCode.crossing_apply])⟩
            · exact ⟨.inr i, Subtype.ext (by simp [evenSlotOut, ho, PDCode.crossing_apply])⟩
          · rcases hs with rfl | rfl
            · exact ⟨.inr i, Subtype.ext (by simp [evenSlotOut, ho, PDCode.crossing_apply])⟩
            · exact ⟨.inl i, Subtype.ext (by simp [oddSlotOut, ho, PDCode.crossing_apply])⟩)
  let Hodd := {h : Fin (4 * n) // Odd (lam (D.toPDCode.face h))}
  let eOdd : Fin n ⊕ Fin n ≃ Hodd :=
    Equiv.ofBijective
      (Sum.elim (fun i => ⟨D.crossing i (oddSlotOut i), hodd_lam_out i⟩)
        (fun i => ⟨D.crossing i (oddSlotIn i), hodd_lam_in i⟩))
      (by
        refine ⟨fun x y hxy => ?_, fun ⟨h, hh⟩ => ?_⟩
        · cases x with
          | inl i =>
            cases y with
            | inl j => exact congrArg Sum.inl (crossing_inj D (congrArg Subtype.val hxy)).1
            | inr j =>
              have hv : D.crossing i (oddSlotOut i) = D.crossing j (oddSlotIn j) :=
                congrArg Subtype.val hxy
              have hij := (crossing_inj D hv).1; subst hij
              have ho := hori_oddOut i; rw [hv, hori_oddIn] at ho; exact absurd ho (by decide)
          | inr i =>
            cases y with
            | inl j =>
              have hv : D.crossing i (oddSlotIn i) = D.crossing j (oddSlotOut j) :=
                congrArg Subtype.val hxy
              have hij := (crossing_inj D hv).1; subst hij
              have ho := hori_oddOut i; rw [← hv, hori_oddIn] at ho; exact absurd ho (by decide)
            | inr j => exact congrArg Sum.inr (crossing_inj D (congrArg Subtype.val hxy)).1
        · obtain ⟨z, rfl⟩ := D.halfEdge.surjective h
          obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective z
          have hk : s = D.leftInSlot i + (s - D.leftInSlot i) := by abel
          rcases fin4_cases (s - D.leftInSlot i) with h0 | h1 | h2 | h3
          · have hs : s = D.leftInSlot i := by rw [hk, h0, add_zero]
            subst hs
            by_cases ho : Odd (crossingAlexIndex D lam i)
            · exact absurd hh (by simpa [evenSlotIn, ho,
              PDCode.crossing_apply] using heven_lam_in i)
            · exact ⟨.inr i, Subtype.ext (by simp [oddSlotIn, ho, PDCode.crossing_apply])⟩
          · have hs : s = D.leftInSlot i + 1 := by rw [hk, h1]
            subst hs
            by_cases ho : Odd (crossingAlexIndex D lam i)
            · exact ⟨.inl i, Subtype.ext (by simp [oddSlotOut, ho, PDCode.crossing_apply])⟩
            · exact absurd hh
                (by simpa [evenSlotOut, ho, PDCode.crossing_apply] using heven_lam_out i)
          · have hs : s = D.leftInSlot i + 2 := by rw [hk, h2]
            subst hs
            by_cases ho : Odd (crossingAlexIndex D lam i)
            · exact absurd hh
                (by simpa [evenSlotOut, ho, PDCode.crossing_apply] using heven_lam_out i)
            · exact ⟨.inl i, Subtype.ext (by simp [oddSlotOut, ho, PDCode.crossing_apply])⟩
          · have hs : s = D.leftInSlot i + 3 := by rw [hk, h3]
            subst hs
            by_cases ho : Odd (crossingAlexIndex D lam i)
            · exact ⟨.inr i, Subtype.ext (by simp [oddSlotIn, ho, PDCode.crossing_apply])⟩
            · exact absurd hh (by simpa [evenSlotIn, ho,
              PDCode.crossing_apply] using heven_lam_in i))
  have hedge_oddOut (i : Fin n) :
      ∃ j : Fin n, D.edgePair.val (D.crossing i (oddSlotOut i)) = D.crossing j (evenSlotIn j) := by
    have hori : D.orientation (D.edgePair.val (D.crossing i (oddSlotOut i))) = false := by
      rw [D.orientation_edgePair, hori_oddOut]; rfl
    have hev : ¬ Odd (lam (D.toPDCode.face (D.edgePair.val (D.crossing i (oddSlotOut i))))) := by
      have hd := (OrientedPDCode.isAlexanderNumbering_iff D lam).mp hlam
        (D.crossing i (oddSlotOut i))
      rw [hori_oddOut] at hd
      rcases hodd_lam_out i with ⟨k, hk⟩
      exact Int.not_odd_iff_even.mpr ⟨k, by simp only [↓reduceIte] at hd; omega⟩
    obtain ⟨z, hz⟩ := D.halfEdge.surjective (D.edgePair.val (D.crossing i (oddSlotOut i)))
    obtain ⟨⟨j, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective z
    rw [← PDCode.crossing_apply] at hz; refine ⟨j, hz.symm.trans (congrArg (D.crossing j) ?_)⟩
    rw [← hz] at hori hev; have hk : s = D.leftInSlot j + (s - D.leftInSlot j) := by abel
    rcases fin4_cases (s - D.leftInSlot j) with h0 | h1 | h2 | h3
    · rw [hk, h0, add_zero] at hev ⊢
      by_cases ho : Odd (crossingAlexIndex D lam j)
      · simp [evenSlotIn, ho]
      · exact absurd (by simpa [oddSlotIn, ho] using hodd_lam_in j) hev
    · rw [hk, h1, D.orientation_leftInSlot_add_one] at hori; exact absurd hori (by decide)
    · rw [hk, h2, D.orientation_leftInSlot_add_two] at hori; exact absurd hori (by decide)
    · rw [hk, h3] at hev ⊢
      by_cases ho : Odd (crossingAlexIndex D lam j)
      · exact absurd (by simpa [oddSlotIn, ho] using hodd_lam_in j) hev
      · simp [evenSlotIn, ho]
  have hedge_evenOut (i : Fin n) :
      ∃ j : Fin n, D.edgePair.val (D.crossing i (evenSlotOut i)) = D.crossing j (oddSlotIn j) := by
    have hori : D.orientation (D.edgePair.val (D.crossing i (evenSlotOut i))) = false := by
      rw [D.orientation_edgePair, hori_evenOut]; rfl
    have hodd : Odd (lam (D.toPDCode.face (D.edgePair.val (D.crossing i (evenSlotOut i))))) := by
      have hd := (OrientedPDCode.isAlexanderNumbering_iff D lam).mp hlam
        (D.crossing i (evenSlotOut i))
      rw [hori_evenOut] at hd
      rcases Int.not_odd_iff_even.mp (heven_lam_out i) with ⟨k, hk⟩
      exact ⟨k - 1, by simp only [↓reduceIte] at hd; omega⟩
    obtain ⟨z, hz⟩ := D.halfEdge.surjective (D.edgePair.val (D.crossing i (evenSlotOut i)))
    obtain ⟨⟨j, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective z
    rw [← PDCode.crossing_apply] at hz; refine ⟨j, hz.symm.trans (congrArg (D.crossing j) ?_)⟩
    rw [← hz] at hori hodd; have hk : s = D.leftInSlot j + (s - D.leftInSlot j) := by abel
    rcases fin4_cases (s - D.leftInSlot j) with h0 | h1 | h2 | h3
    · rw [hk, h0, add_zero] at hodd ⊢
      by_cases ho : Odd (crossingAlexIndex D lam j)
      · exact absurd hodd (by simpa [evenSlotIn, ho] using heven_lam_in j)
      · simp [oddSlotIn, ho]
    · rw [hk, h1, D.orientation_leftInSlot_add_one] at hori; exact absurd hori (by decide)
    · rw [hk, h2, D.orientation_leftInSlot_add_two] at hori; exact absurd hori (by decide)
    · rw [hk, h3] at hodd ⊢
      by_cases ho : Odd (crossingAlexIndex D lam j)
      · simp [oddSlotIn, ho]
      · exact absurd hodd (by simpa [evenSlotIn, ho] using heven_lam_in j)
  let pFun : Fin n → Fin n := fun i => (hedge_oddOut i).choose
  have hpFun (i : Fin n) :
      D.edgePair.val (D.crossing i (oddSlotOut i)) = D.crossing (pFun i) (evenSlotIn (pFun i)) :=
    (hedge_oddOut i).choose_spec
  let qFun : Fin n → Fin n := fun i => (hedge_evenOut i).choose
  have hqFun (i : Fin n) :
      D.edgePair.val (D.crossing i (evenSlotOut i)) = D.crossing (qFun i) (oddSlotIn (qFun i)) :=
    (hedge_evenOut i).choose_spec
  let p : Equiv.Perm (Fin n) := Equiv.ofBijective pFun
    (Finite.injective_iff_bijective.mp fun i j hij =>
      (crossing_inj D (D.edgePair.val.injective (by rw [hpFun, hpFun, hij]))).1)
  let q : Equiv.Perm (Fin n) := Equiv.ofBijective qFun
    (Finite.injective_iff_bijective.mp fun i j hij =>
      (crossing_inj D (D.edgePair.val.injective (by rw [hqFun, hqFun, hij]))).1)
  have hcomp_eq : eOut.symm.permCongr D.componentPermOutgoing =
      Equiv.sumComm (Fin n) (Fin n) * Equiv.Perm.sumCongr p q := by
    apply Equiv.ext; intro x; apply eOut.injective
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    apply Subtype.ext
    have hval : (D.componentPermOutgoing (eOut x)).1 = D.toPDCode.componentPerm (eOut x).1 := by
      rw [OrientedPDCode.componentPermOutgoing_apply]
    rw [hval, PDCode.componentPerm_apply]
    cases x with
    | inl i =>
      change D.crossingTurn (D.edgePair.val (D.crossing i (oddSlotOut i))) =
        D.crossing (p i) (evenSlotOut (p i))
      rw [hpFun, PDCode.crossing_apply, PDCode.crossingTurn_crossing, PDCode.crossing_apply]
      have hp_eq : pFun i = p i := rfl
      rw [hp_eq, PDCode.oppositeCrossingSlot_apply]
      by_cases ho : Odd (crossingAlexIndex D lam (p i))
      · simp [evenSlotIn, evenSlotOut, ho]
      · simp [evenSlotIn, evenSlotOut, ho]; abel
    | inr i =>
      change D.crossingTurn (D.edgePair.val (D.crossing i (evenSlotOut i))) =
        D.crossing (q i) (oddSlotOut (q i))
      rw [hqFun, PDCode.crossing_apply, PDCode.crossingTurn_crossing, PDCode.crossing_apply]
      have hq_eq : qFun i = q i := rfl
      rw [hq_eq, PDCode.oppositeCrossingSlot_apply]
      by_cases ho : Odd (crossingAlexIndex D lam (q i))
      · simp [oddSlotIn, oddSlotOut, ho]; abel
      · simp [oddSlotIn, oddSlotOut, ho]
  let σOdd : Equiv.Perm Hodd :=
    { toFun := fun h => ⟨D.toPDCode.facePerm h.1, by rw [PDCode.face_facePerm]; exact h.2⟩
      invFun := fun h => ⟨D.toPDCode.facePerm.symm h.1, by
        have h2 := h.2
        rw [← Equiv.apply_symm_apply D.toPDCode.facePerm h.1, PDCode.face_facePerm] at h2
        exact h2⟩
      left_inv := fun h => Subtype.ext (Equiv.symm_apply_apply _ _)
      right_inv := fun h => Subtype.ext (Equiv.apply_symm_apply _ _) }
  let flipOdd : Equiv.Perm (Fin n ⊕ Fin n) :=
    (((List.finRange n).filter fun i => decide (Odd (crossingAlexIndex D lam i))).map
      fun i : Fin n => Equiv.swap (Sum.inl i) (Sum.inr i)).prod
  have hodd_eq : eOdd.symm.permCongr σOdd = Equiv.Perm.sumCongr p⁻¹ q * flipOdd := by
    apply Equiv.ext; intro x; apply eOdd.injective
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    apply Subtype.ext
    have hpinv (i : Fin n) :
        D.edgePair.val (D.crossing i (evenSlotIn i)) =
          D.crossing (p⁻¹ i) (oddSlotOut (p⁻¹ i)) := by
      have h1 : D.edgePair.val (D.crossing (p⁻¹ i) (oddSlotOut (p⁻¹ i))) =
          D.crossing (p (p⁻¹ i)) (evenSlotIn (p (p⁻¹ i))) := hpFun (p⁻¹ i)
      have hpp : p (p⁻¹ i) = i := p.apply_symm_apply i
      rw [hpp] at h1
      rw [← h1, D.edgePair.prop.apply_apply]
    let lOdd := (List.finRange n).filter fun i => decide (Odd (crossingAlexIndex D lam i))
    have hflip := list_prod_swap_inl_inr lOdd ((List.nodup_finRange n).filter _) x
    cases x with
    | inl i =>
      change D.toPDCode.facePerm (D.crossing i (oddSlotOut i)) = _
      rw [PDCode.facePerm_apply, PDCode.crossing_apply, PDCode.crossingRotation_crossing,
        Equiv.Perm.mul_apply]
      change D.edgePair.val (D.crossing i (oddSlotOut i + 1)) =
        (eOdd ((Equiv.Perm.sumCongr p⁻¹ q) (flipOdd (Sum.inl i)))).1
      rw [show flipOdd (Sum.inl i) = if i ∈ lOdd then Sum.inr i else Sum.inl i from hflip]
      by_cases ho : Odd (crossingAlexIndex D lam i)
      · have hrot : oddSlotOut i + 1 = evenSlotOut i := by simp [oddSlotOut, evenSlotOut, ho]; abel
        rw [hrot, hqFun]; simp [lOdd, ho, eOdd, q]
      · have hrot : oddSlotOut i + 1 = evenSlotIn i := by simp [oddSlotOut, evenSlotIn, ho]; abel
        rw [hrot, hpinv]; simp [lOdd, ho, eOdd]
    | inr i =>
      change D.toPDCode.facePerm (D.crossing i (oddSlotIn i)) = _
      rw [PDCode.facePerm_apply, PDCode.crossing_apply, PDCode.crossingRotation_crossing,
        Equiv.Perm.mul_apply]
      change D.edgePair.val (D.crossing i (oddSlotIn i + 1)) =
        (eOdd ((Equiv.Perm.sumCongr p⁻¹ q) (flipOdd (Sum.inr i)))).1
      rw [show flipOdd (Sum.inr i) = if i ∈ lOdd then Sum.inl i else Sum.inr i from hflip]
      by_cases ho : Odd (crossingAlexIndex D lam i)
      · have hrot : oddSlotIn i + 1 = evenSlotIn i := by simp [oddSlotIn, evenSlotIn, ho]; abel
        rw [hrot, hpinv]; simp [lOdd, ho, eOdd]
      · have hrot : oddSlotIn i + 1 = evenSlotOut i := by simp [oddSlotIn, evenSlotOut, ho]
        rw [hrot, hqFun]; simp [lOdd, ho, eOdd, q]
  have hsign_sumComm : (Equiv.Perm.sign (Equiv.sumComm (Fin n) (Fin n)) : ℤ) = (-1 : ℤ) ^ n := by
    have hprod : (Equiv.sumComm (Fin n) (Fin n) : Equiv.Perm (Fin n ⊕ Fin n)) =
        ((List.finRange n).map fun i : Fin n => Equiv.swap (Sum.inl i) (Sum.inr i)).prod := by
      apply Equiv.ext; intro x; rw [list_prod_swap_inl_inr _ (List.nodup_finRange n) x]
      cases x <;> simp
    rw [hprod, sign_list_prod_swap_inl_inr, List.length_finRange]
  have hsign_flipOdd : (Equiv.Perm.sign flipOdd : ℤ) =
      (-1 : ℤ) ^ (Finset.univ.filter fun i : Fin n => Odd (crossingAlexIndex D lam i)).card := by
    rw [sign_list_prod_swap_inl_inr,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 2; ext i; simp
  have horb_odd : TauCeti.orbitCount σOdd =
      (Finset.univ.filter fun f : D.toPDCode.Face => Odd (lam f)).card := by
    rw [TauCeti.orbitCount_def]
    have hz : ∀ (a : Hodd) (m : ℤ), ((σOdd ^ m) a).1 = (D.toPDCode.facePerm ^ m) a.1 := by
      intro a m; induction m using Int.induction_on with
      | zero => rfl
      | succ m ih =>
        rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply, zpow_one_add, Equiv.Perm.mul_apply]
        exact congrArg D.toPDCode.facePerm ih
      | pred m ih =>
        rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, zpow_add, zpow_neg_one,
          Equiv.Perm.mul_apply]
        exact congrArg D.toPDCode.facePerm.symm ih
    let Φ : Quotient (Equiv.Perm.SameCycle.setoid σOdd) →
        {f : D.toPDCode.Face // Odd (lam f)} :=
      Quotient.lift (fun h : Hodd => ⟨D.toPDCode.face h.1, h.2⟩) (by
        intro a b ⟨k, hk⟩; apply Subtype.ext; rw [PDCode.face_eq_face_iff]
        exact ⟨k, by rw [← hz a k, hk]⟩)
    have hbij : Function.Bijective Φ := by
      refine ⟨fun x y hxy => ?_, fun ⟨f, hf⟩ => ?_⟩
      · induction x using Quotient.ind with | _ a =>
        induction y using Quotient.ind with | _ b =>
        apply Quotient.sound
        obtain ⟨k, hk⟩ := (D.toPDCode.face_eq_face_iff).mp (congrArg Subtype.val hxy)
        exact ⟨k, Subtype.ext (by rw [hz a k, hk])⟩
      · obtain ⟨x, rfl⟩ := D.toPDCode.face_surjective f; exact ⟨⟦⟨x, hf⟩⟧, rfl⟩
    rw [Nat.card_congr (Equiv.ofBijective Φ hbij), Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsign1 : (Equiv.Perm.sign D.componentPermOutgoing : ℤ) =
      (-1 : ℤ) ^ n * (Equiv.Perm.sign p : ℤ) * (Equiv.Perm.sign q : ℤ) := by
    have h := congrArg (fun τ => (Equiv.Perm.sign τ : ℤ)) hcomp_eq
    rw [Equiv.Perm.sign_permCongr, map_mul, Equiv.Perm.sign_sumCongr, Units.val_mul, Units.val_mul,
      hsign_sumComm] at h
    linarith [h]
  have hsign2 : (Equiv.Perm.sign σOdd : ℤ) =
      (Equiv.Perm.sign p : ℤ) * (Equiv.Perm.sign q : ℤ) *
        (-1 : ℤ) ^ (Finset.univ.filter fun i : Fin n => Odd (crossingAlexIndex D lam i)).card := by
    have h := congrArg (fun τ => (Equiv.Perm.sign τ : ℤ)) hodd_eq
    rw [Equiv.Perm.sign_permCongr, map_mul, Equiv.Perm.sign_sumCongr, map_inv,
      Units.val_mul, Units.val_mul, Int.units_inv_eq_self, hsign_flipOdd] at h
    exact h
  have hcardOut : Fintype.card {h : Fin (4 * n) // D.orientation h = true} = 2 * n := by
    rw [← Fintype.card_congr eOut, Fintype.card_sum, Fintype.card_fin]; omega
  have hcardOdd : Fintype.card Hodd = 2 * n := by
    rw [← Fintype.card_congr eOdd, Fintype.card_sum, Fintype.card_fin]; omega
  have hs1 := sign_val_eq_neg_one_pow D.componentPermOutgoing
  rw [hcardOut, OrientedPDCode.orbitCount_componentPermOutgoing, hcomp, hsign1] at hs1
  have hs2 := sign_val_eq_neg_one_pow σOdd
  rw [hcardOdd, horb_odd, hsign2] at hs2
  have hmul : ((-1 : ℤ) ^ (2 * n - 1)) * ((-1 : ℤ) ^
      (2 * n - (Finset.univ.filter fun f : D.toPDCode.Face => Odd (lam f)).card)) =
      ((-1 : ℤ) ^ n) *
        ((-1 : ℤ) ^ (Finset.univ.filter fun i : Fin n => Odd (crossingAlexIndex D lam i)).card)
          := by
    rw [← hs1, ← hs2]
    have hp2 : ((Equiv.Perm.sign p : ℤ)) * (Equiv.Perm.sign p : ℤ) = 1 := by
      cases Int.units_eq_one_or (Equiv.Perm.sign p) with | inl h => simp [h] | inr h => simp [h]
    have hq2 : ((Equiv.Perm.sign q : ℤ)) * (Equiv.Perm.sign q : ℤ) = 1 := by
      cases Int.units_eq_one_or (Equiv.Perm.sign q) with | inl h => simp [h] | inr h => simp [h]
    calc _ = ((-1 : ℤ) ^ n * (-1 : ℤ) ^
            (Finset.univ.filter fun i : Fin n => Odd (crossingAlexIndex D lam i)).card) *
          (((Equiv.Perm.sign p : ℤ) * (Equiv.Perm.sign p : ℤ)) *
            ((Equiv.Perm.sign q : ℤ) * (Equiv.Perm.sign q : ℤ))) := by ring
      _ = _ := by rw [hp2, hq2, mul_one, mul_one]
  have hn_pos : 0 < n := by
    by_contra hn0; push Not at hn0
    have hn' : n = 0 := Nat.eq_zero_of_le_zero hn0; subst hn'
    rw [PDCode.crossingComponentCount_eq_zero] at hcomp; exact absurd hcomp (by decide)
  have hle_odd : (Finset.univ.filter fun f : D.toPDCode.Face => Odd (lam f)).card ≤ 2 * n := by
    rw [← horb_odd, ← hcardOdd]
    simpa [Nat.card_eq_fintype_card] using σOdd.orbitCount_le_card
  have hpar : Even (((2 * n - 1) +
      (2 * n - (Finset.univ.filter fun f : D.toPDCode.Face => Odd (lam f)).card)) +
      (n + (Finset.univ.filter fun i : Fin n => Odd (crossingAlexIndex D lam i)).card)) := by
    have hpow_eq : (-1 : ℤ) ^
        ((2 * n - 1) + (2 * n - (Finset.univ.filter fun f : D.toPDCode.Face => Odd (lam f)).card)) =
        (-1 : ℤ) ^ (n +
          (Finset.univ.filter fun i : Fin n => Odd (crossingAlexIndex D lam i)).card) := by
      rw [pow_add, pow_add, hmul]
    have h1 : (-1 : ℤ) ^ (((2 * n - 1) +
        (2 * n - (Finset.univ.filter fun f : D.toPDCode.Face => Odd (lam f)).card)) +
        (n + (Finset.univ.filter fun i : Fin n => Odd (crossingAlexIndex D lam i)).card)) = 1 := by
      rw [pow_add, hpow_eq, ← pow_add, ← two_mul, pow_mul]; norm_num
    by_contra hodd
    rw [(Nat.not_even_iff_odd.mp hodd).neg_one_pow] at h1; omega
  have hsum_f := sum_sq_mod_two_eq_card_odd lam
  have hsum_i := sum_sq_mod_two_eq_card_odd (crossingAlexIndex D lam)
  rw [arnoldJPlus_def, arnoldJMinus_def]
  apply Int.dvd_of_emod_eq_zero
  rcases hpar with ⟨k, hk⟩
  omega

/-! ### 3. Shumakovich's `St` Formula and Basepoint-Rotation Invariance -/

/-- A Gauss traversal `e` of a single-component `D : OrientedPDCode n` is a cyclic bijection
ordering the `2n` outgoing half-edges along `D.componentPermOutgoing`. -/
def IsGaussTraversal {n : ℕ} (D : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}) : Prop :=
  ∀ i : Fin (2 * n), e (finRotate (2 * n) i) = D.componentPermOutgoing (e i)

/-- Definitional unfolding of `IsGaussTraversal`. -/
theorem isGaussTraversal_def {n : ℕ} (D : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}) :
    IsGaussTraversal D e =
      ∀ i : Fin (2 * n), e (finRotate (2 * n) i) = D.componentPermOutgoing (e i) := by rfl

/-- Characterization of `IsGaussTraversal`. -/
theorem isGaussTraversal_iff {n : ℕ} (D : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}) :
    IsGaussTraversal D e ↔
      ∀ i : Fin (2 * n), e (finRotate (2 * n) i) = D.componentPermOutgoing (e i) := Iff.rfl

/-- Rotating a Gauss traversal by `finRotate (2 * n)` yields another Gauss traversal. -/
theorem isGaussTraversal_rotate {n : ℕ} {D : OrientedPDCode n}
    {e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}}
    (he : IsGaussTraversal D e) :
    IsGaussTraversal D ((finRotate (2 * n)).trans e) := fun i => he (finRotate (2 * n) i)

/-- The Shumakovich crossing sign `ε_e(i) ∈ {+1, -1}` relative to a Gauss traversal `e`:
`+1` if the outgoing-right branch (`D.leftInSlot i + 2`) is visited before the outgoing-left branch
(`D.leftInSlot i + 1`), and `-1` otherwise. -/
def shumakovichSign {n : ℕ} (D : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}) (i : Fin n) : ℤ :=
  if (e.symm ⟨D.crossing i (D.leftInSlot i + 2), D.orientation_leftInSlot_add_two i⟩ : ℕ) <
      (e.symm ⟨D.crossing i (D.leftInSlot i + 1), D.orientation_leftInSlot_add_one i⟩ : ℕ)
  then 1 else -1

/-- Definitional unfolding of `shumakovichSign`. -/
theorem shumakovichSign_def {n : ℕ} (D : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}) (i : Fin n) :
    shumakovichSign D e i =
      if (e.symm ⟨D.crossing i (D.leftInSlot i + 2), D.orientation_leftInSlot_add_two i⟩ : ℕ) <
          (e.symm ⟨D.crossing i (D.leftInSlot i + 1), D.orientation_leftInSlot_add_one i⟩ : ℕ)
      then 1 else -1 := by rfl

/-- Shumakovich's explicit diagram formula for Arnold's strangeness invariant `St` on a
single-component oriented planar diagram `D` with Alexander numbering `lam` and Gauss traversal `e`:
`St(D, λ, e) = ∑_i ε_e(i) · ind(i) + λ(right(b₀)) · λ(left(b₀))`, where `b₀ = crossingTurn (e 0)`
is the incoming basepoint arc immediately preceding the first outgoing visit `e 0`. -/
def arnoldSt {n : ℕ} (D : OrientedPDCode n) (lam : D.toPDCode.Face → ℤ)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}) (hn : 0 < n) : ℤ :=
  let b₀ := D.crossingTurn (e ⟨0, by omega⟩).1
  (∑ i : Fin n, shumakovichSign D e i * crossingAlexIndex D lam i) +
    lam (D.toPDCode.face b₀) * lam (D.toPDCode.face (D.edgePair.val b₀))

/-- Definitional unfolding of `arnoldSt`. -/
theorem arnoldSt_def {n : ℕ} (D : OrientedPDCode n) (lam : D.toPDCode.Face → ℤ)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}) (hn : 0 < n) :
    arnoldSt D lam e hn =
      (∑ i : Fin n, shumakovichSign D e i * crossingAlexIndex D lam i) +
        lam (D.toPDCode.face (D.crossingTurn (e ⟨0, by omega⟩).1)) *
          lam (D.toPDCode.face (D.edgePair.val (D.crossingTurn (e ⟨0, by omega⟩).1))) := by rfl

private theorem finRotate_symm_val {m : ℕ} (hm : 0 < m) (k : Fin m) :
    ((finRotate m).symm k : ℕ) = if (k : ℕ) = 0 then m - 1 else (k : ℕ) - 1 := by
  cases m with
  | zero => omega
  | succ m =>
    by_cases hk0 : (k : ℕ) = 0
    · have hsymm : (finRotate (m + 1)).symm k = ⟨m, by omega⟩ := by
        rw [Equiv.symm_apply_eq]; ext; simp [finRotate_apply, Fin.val_add, hk0]
      rw [hsymm]; simp [hk0]
    · have hsymm : (finRotate (m + 1)).symm k = ⟨(k : ℕ) - 1, by omega⟩ := by
        rw [Equiv.symm_apply_eq]; ext
        simp only [finRotate_apply, Fin.val_add]
        have hklt : (k : ℕ) < m + 1 := k.isLt
        by_cases hm0 : m = 0
        · omega
        · have h1v : ((1 : Fin (m + 1)) : ℕ) = 1 := by
            change 1 % (m + 1) = 1; exact Nat.mod_eq_of_lt (by omega)
          rw [h1v, show (k : ℕ) - 1 + 1 = (k : ℕ) by omega, Nat.mod_eq_of_lt hklt]
      rw [hsymm]; simp [hk0]

/-- **Basepoint-rotation invariance of Shumakovich's `St` formula**: advancing the basepoint of a
Gauss traversal `e` by one arc (`finRotate (2 * n)`) leaves `arnoldSt D lam e hn` invariant. -/
theorem arnoldSt_rotate_basepoint {n : ℕ} (D : OrientedPDCode n) (lam : D.toPDCode.Face → ℤ)
    (hlam : D.IsAlexanderNumbering lam)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true})
    (he : IsGaussTraversal D e) (hn : 0 < n) :
    arnoldSt D lam ((finRotate (2 * n)).trans e) hn = arnoldSt D lam e hn := by
  let h0 := e ⟨0, by omega⟩
  let e' := (finRotate (2 * n)).trans e
  have hh1 : e' ⟨0, by omega⟩ = D.componentPermOutgoing h0 := he ⟨0, by omega⟩
  obtain ⟨z, hz⟩ := D.halfEdge.surjective h0.1
  obtain ⟨⟨i₀, s₀⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective z
  rw [← PDCode.crossing_apply] at hz
  have hs₀ : s₀ = D.leftInSlot i₀ + 1 ∨ s₀ = D.leftInSlot i₀ + 2 := by
    have hori : D.orientation (D.crossing i₀ s₀) = true := hz.symm ▸ h0.2
    have hk : s₀ = D.leftInSlot i₀ + (s₀ - D.leftInSlot i₀) := by abel
    have hcases : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
    rcases hcases (s₀ - D.leftInSlot i₀) with h0' | h1 | h2 | h3
    · rw [hk, h0', add_zero, D.orientation_leftInSlot] at hori; exact absurd hori (by decide)
    · left; rw [hk, h1]
    · right; rw [hk, h2]
    · rw [hk, h3, D.orientation_leftInSlot_add_three] at hori; exact absurd hori (by decide)
  have hsign_ne (i : Fin n) (hi : i ≠ i₀) :
      shumakovichSign D e' i = shumakovichSign D e i := by
    rw [shumakovichSign_def, shumakovichSign_def]
    let u : {h : Fin (4 * n) // D.orientation h = true} :=
      ⟨D.crossing i (D.leftInSlot i + 2), D.orientation_leftInSlot_add_two i⟩
    let v : {h : Fin (4 * n) // D.orientation h = true} :=
      ⟨D.crossing i (D.leftInSlot i + 1), D.orientation_leftInSlot_add_one i⟩
    have hu0 : (e.symm u : ℕ) ≠ 0 := fun h0u => by
      have heq : u = h0 := by
        simpa [h0] using congrArg e (Fin.ext (b := (⟨0, by omega⟩ : Fin (2 * n))) h0u)
      exact hi (crossing_inj D ((congrArg Subtype.val heq).trans hz.symm)).1
    have hv0 : (e.symm v : ℕ) ≠ 0 := fun h0v => by
      have heq : v = h0 := by
        simpa [h0] using congrArg e (Fin.ext (b := (⟨0, by omega⟩ : Fin (2 * n))) h0v)
      exact hi (crossing_inj D ((congrArg Subtype.val heq).trans hz.symm)).1
    change (if ((finRotate (2 * n)).symm (e.symm u) : ℕ) <
        ((finRotate (2 * n)).symm (e.symm v) : ℕ) then (1 : ℤ) else -1) =
      if (e.symm u : ℕ) < (e.symm v : ℕ) then 1 else -1
    rw [finRotate_symm_val (by omega), finRotate_symm_val (by omega),
      ite_eq_right_iff.mpr (fun h => absurd h hu0), ite_eq_right_iff.mpr (fun h => absurd h hv0)]
    have hiff : (e.symm u : ℕ) - 1 < (e.symm v : ℕ) - 1 ↔ (e.symm u : ℕ) < (e.symm v : ℕ) := by
      omega
    simp [hiff]
  have hsum_diff :
      (∑ i : Fin n, shumakovichSign D e' i * crossingAlexIndex D lam i) -
        (∑ i : Fin n, shumakovichSign D e i * crossingAlexIndex D lam i) =
      (shumakovichSign D e' i₀ - shumakovichSign D e i₀) * crossingAlexIndex D lam i₀ := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
    · ring
    · intro i _ hi; rw [hsign_ne i hi]; ring
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hct_inv (x : Fin (4 * n)) : D.crossingTurn (D.crossingTurn x) = x := by
    obtain ⟨w, rfl⟩ := D.halfEdge.surjective x
    obtain ⟨⟨j, t⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective w
    rw [PDCode.crossingTurn_crossing, PDCode.crossing_apply, PDCode.crossingTurn_crossing,
      PDCode.oppositeCrossingSlot_apply, PDCode.oppositeCrossingSlot_apply, PDCode.crossing_apply]
    congr 2; exact Prod.ext rfl (by change t + 2 + 2 = t; fin_cases t <;> decide)
  have hb'_eq : D.crossingTurn (e' ⟨0, by omega⟩).1 = D.edgePair.val h0.1 := by
    have h1 : (e' ⟨0, by omega⟩).1 = D.toPDCode.componentPerm h0.1 := by
      rw [hh1, OrientedPDCode.componentPermOutgoing_apply]
    rw [h1, PDCode.componentPerm_apply, hct_inv]
  have hbase_faces :
      lam (D.toPDCode.face (D.crossingTurn (e' ⟨0, by omega⟩).1)) *
        lam (D.toPDCode.face (D.edgePair.val (D.crossingTurn (e' ⟨0, by omega⟩).1))) =
      lam (D.toPDCode.face (D.edgePair.val (D.crossing i₀ s₀))) *
        lam (D.toPDCode.face (D.crossing i₀ s₀)) := by
    rw [hb'_eq, D.edgePair.prop.apply_apply, ← hz]
  have hb0_eq : D.crossingTurn h0.1 = D.crossing i₀ (s₀ + 2) := by
    rw [← hz, PDCode.crossing_apply, PDCode.crossingTurn_crossing,
      PDCode.oppositeCrossingSlot_apply]
  have hc := windingNum_crossing_corners hlam i₀
  let u₀ : {h : Fin (4 * n) // D.orientation h = true} :=
    ⟨D.crossing i₀ (D.leftInSlot i₀ + 2), D.orientation_leftInSlot_add_two i₀⟩
  let v₀ : {h : Fin (4 * n) // D.orientation h = true} :=
    ⟨D.crossing i₀ (D.leftInSlot i₀ + 1), D.orientation_leftInSlot_add_one i₀⟩
  have huv_ne : u₀ ≠ v₀ := fun h =>
    absurd (add_left_cancel (crossing_inj D (congrArg Subtype.val h)).2) (by decide)
  rw [arnoldSt_def, arnoldSt_def]
  change (∑ i : Fin n, shumakovichSign D e' i * crossingAlexIndex D lam i) +
      lam (D.toPDCode.face (D.crossingTurn (e' ⟨0, by omega⟩).1)) *
        lam (D.toPDCode.face (D.edgePair.val (D.crossingTurn (e' ⟨0, by omega⟩).1))) =
    (∑ i : Fin n, shumakovichSign D e i * crossingAlexIndex D lam i) +
      lam (D.toPDCode.face (D.crossingTurn h0.1)) *
        lam (D.toPDCode.face (D.edgePair.val (D.crossingTurn h0.1)))
  rw [hbase_faces, hb0_eq]
  rcases hs₀ with rfl | rfl
  · have hv_idx : (e.symm v₀ : ℕ) = 0 := by
      have : v₀ = h0 := Subtype.ext hz
      rw [this]; simp [h0]
    have hu_pos : 0 < (e.symm u₀ : ℕ) := by
      have hne : e.symm u₀ ≠ e.symm v₀ := e.symm.injective.ne huv_ne
      have : (e.symm u₀ : ℕ) ≠ 0 := fun h0' => hne (Fin.ext (by omega))
      omega
    have hs_old : shumakovichSign D e i₀ = -1 := by
      rw [shumakovichSign_def]
      change (if (e.symm u₀ : ℕ) < (e.symm v₀ : ℕ) then 1 else -1) = -1
      rw [hv_idx]; simp
    have hs_new : shumakovichSign D e' i₀ = 1 := by
      rw [shumakovichSign_def]
      change (if ((finRotate (2 * n)).symm (e.symm u₀) : ℕ) <
          ((finRotate (2 * n)).symm (e.symm v₀) : ℕ) then 1 else -1) = 1
      have hru : ((finRotate (2 * n)).symm (e.symm u₀) : ℕ) = (e.symm u₀ : ℕ) - 1 := by
        rw [finRotate_symm_val (by omega)]; simp [show (e.symm u₀ : ℕ) ≠ 0 by omega]
      have hrv : ((finRotate (2 * n)).symm (e.symm v₀) : ℕ) = 2 * n - 1 := by
        rw [finRotate_symm_val (by omega), hv_idx]; simp
      have hlt : (e.symm u₀ : ℕ) < 2 * n := (e.symm u₀).isLt
      rw [hru, hrv]; simp [show (e.symm u₀ : ℕ) - 1 < 2 * n - 1 by omega]
    have hf1 : D.toPDCode.face (D.edgePair.val (D.crossing i₀ (D.leftInSlot i₀ + 1))) =
        D.toPDCode.face (D.crossing i₀ (D.leftInSlot i₀)) :=
      face_edgePair_crossing_add_one D i₀ (D.leftInSlot i₀)
    have hs3 : D.leftInSlot i₀ + 1 + 2 = D.leftInSlot i₀ + 3 := by abel
    have hf3 : D.toPDCode.face (D.edgePair.val (D.crossing i₀ (D.leftInSlot i₀ + 3))) =
        D.toPDCode.face (D.crossing i₀ (D.leftInSlot i₀ + 2)) := by
      have h32 : D.leftInSlot i₀ + 3 = (D.leftInSlot i₀ + 2) + 1 := by abel
      rw [h32, face_edgePair_crossing_add_one]
    rw [hs3, hf1, hf3, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
    rw [hs_new, hs_old] at hsum_diff; linarith
  · have hu_idx : (e.symm u₀ : ℕ) = 0 := by
      have : u₀ = h0 := Subtype.ext hz
      rw [this]; simp [h0]
    have hv_pos : 0 < (e.symm v₀ : ℕ) := by
      have hne : e.symm v₀ ≠ e.symm u₀ := e.symm.injective.ne huv_ne.symm
      have : (e.symm v₀ : ℕ) ≠ 0 := fun h0' => hne (Fin.ext (by omega))
      omega
    have hs_old : shumakovichSign D e i₀ = 1 := by
      rw [shumakovichSign_def]
      change (if (e.symm u₀ : ℕ) < (e.symm v₀ : ℕ) then 1 else -1) = 1
      rw [hu_idx]; simp [hv_pos]
    have hs_new : shumakovichSign D e' i₀ = -1 := by
      rw [shumakovichSign_def]
      change (if ((finRotate (2 * n)).symm (e.symm u₀) : ℕ) <
          ((finRotate (2 * n)).symm (e.symm v₀) : ℕ) then 1 else -1) = -1
      have hru : ((finRotate (2 * n)).symm (e.symm u₀) : ℕ) = 2 * n - 1 := by
        rw [finRotate_symm_val (by omega), hu_idx]; simp
      have hrv : ((finRotate (2 * n)).symm (e.symm v₀) : ℕ) = (e.symm v₀ : ℕ) - 1 := by
        rw [finRotate_symm_val (by omega)]; simp [show (e.symm v₀ : ℕ) ≠ 0 by omega]
      have hlt : (e.symm v₀ : ℕ) < 2 * n := (e.symm v₀).isLt
      rw [hru, hrv]; simp [show ¬ (2 * n - 1 < (e.symm v₀ : ℕ) - 1) by omega]
    have hf2 : D.toPDCode.face (D.edgePair.val (D.crossing i₀ (D.leftInSlot i₀ + 2))) =
        D.toPDCode.face (D.crossing i₀ (D.leftInSlot i₀ + 1)) := by
      have h21 : D.leftInSlot i₀ + 2 = (D.leftInSlot i₀ + 1) + 1 := by abel
      rw [h21, face_edgePair_crossing_add_one]
    have hs0 : D.leftInSlot i₀ + 2 + 2 = D.leftInSlot i₀ := by
      rw [add_assoc]; exact add_zero _
    have hf0 : D.toPDCode.face (D.edgePair.val (D.crossing i₀ (D.leftInSlot i₀))) =
        D.toPDCode.face (D.crossing i₀ (D.leftInSlot i₀ + 3)) := by
      have h03 : D.leftInSlot i₀ = (D.leftInSlot i₀ + 3) + 1 := by
        rw [add_assoc]; exact (add_zero _).symm
      conv_lhs => rw [h03]
      exact face_edgePair_crossing_add_one D i₀ (D.leftInSlot i₀ + 3)
    rw [hs0, hf2, hf0, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
    rw [hs_new, hs_old] at hsum_diff; linarith

/-- **Full basepoint independence of Shumakovich's `St` formula**: any two Gauss traversals
`e₁, e₂` of the same single-component oriented planar diagram `D` yield identical values of
`arnoldSt D lam _ hn`. -/
theorem arnoldSt_eq_of_isGaussTraversal {n : ℕ} (D : OrientedPDCode n)
    (lam : D.toPDCode.Face → ℤ) (hlam : D.IsAlexanderNumbering lam)
    {e₁ e₂ : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}}
    (he₁ : IsGaussTraversal D e₁) (he₂ : IsGaussTraversal D e₂) (hn : 0 < n) :
    arnoldSt D lam e₁ hn = arnoldSt D lam e₂ hn := by
  let : NeZero (2 * n) := ⟨by omega⟩
  have hpow : ∀ (m : ℕ) (e : Fin (2 * n) ≃ {h : Fin (4 * n) // D.orientation h = true}),
      IsGaussTraversal D e →
      IsGaussTraversal D (((finRotate (2 * n)) ^ m).trans e) ∧
      arnoldSt D lam (((finRotate (2 * n)) ^ m).trans e) hn = arnoldSt D lam e hn := by
    intro m
    induction m with
    | zero =>
      intro e he
      have h1 : ((finRotate (2 * n)) ^ 0).trans e = e := by ext i; simp
      rw [h1]; exact ⟨he, rfl⟩
    | succ m ih =>
      intro e he
      have hstep := ih ((finRotate (2 * n)).trans e) (isGaussTraversal_rotate he)
      have htrans : ((finRotate (2 * n)) ^ (m + 1)).trans e =
          ((finRotate (2 * n)) ^ m).trans ((finRotate (2 * n)).trans e) := by
        ext i; simp [pow_succ', Equiv.Perm.mul_apply]
      rw [htrans]
      exact ⟨hstep.1, hstep.2.trans (arnoldSt_rotate_basepoint D lam hlam e he hn)⟩
  have hrot_pow_zero : ∀ m : ℕ, (hm : m < 2 * n) →
      ((finRotate (2 * n)) ^ m) ⟨0, by omega⟩ = ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hlt : m < 2 * n := by omega
      rw [pow_succ', Equiv.Perm.mul_apply, ih hlt]
      ext
      simp only [finRotate_apply, Fin.val_add]
      have h1v : ((1 : Fin (2 * n)) : ℕ) = 1 := by
        change 1 % (2 * n) = 1; exact Nat.mod_eq_of_lt (by omega)
      rw [h1v, Nat.mod_eq_of_lt hm]
  let k : Fin (2 * n) := e₁.symm (e₂ ⟨0, by omega⟩)
  have heq : e₂ = ((finRotate (2 * n)) ^ k.val).trans e₁ := by
    have hwalk : ∀ j : ℕ, (hj : j < 2 * n) →
        e₂ ⟨j, hj⟩ = e₁ (((finRotate (2 * n)) ^ k.val) ⟨j, hj⟩) := by
      intro j
      induction j with
      | zero =>
        intro hj
        rw [hrot_pow_zero k.val k.isLt]; simp [k]
      | succ j ih =>
        intro hj
        have hj' : j < 2 * n := by omega
        have hstep : finRotate (2 * n) ⟨j, hj'⟩ = ⟨j + 1, hj⟩ := by
          ext
          simp only [finRotate_apply, Fin.val_add]
          have h1v : ((1 : Fin (2 * n)) : ℕ) = 1 := by
            change 1 % (2 * n) = 1; exact Nat.mod_eq_of_lt (by omega)
          rw [h1v, Nat.mod_eq_of_lt hj]
        rw [← hstep, he₂ ⟨j, hj'⟩, ih hj', ← he₁, ← Equiv.Perm.mul_apply, ← pow_succ',
          pow_succ, Equiv.Perm.mul_apply]
    ext ⟨j, hj⟩
    exact congrArg (fun x => (x.1 : ℕ)) (hwalk j hj)
  rw [heq, (hpow k.val e₁ he₁).2]

end
end PaperLib.KnotTheory.BKLDowkerPolyak
