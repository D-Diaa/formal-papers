/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Idempotents.CleanExchange
public import PaperLib.RingTheory.Idempotents.VonNeumannRegular.Basic
public import Mathlib.RingTheory.Artinian.Defs
public import TauCeti.RingTheory.Jacobson.Semiperfect

import Mathlib.Tactic.NoncommRing

/-!
# Clean Rings, Exchange Rings, Unit-Regularity, Matrices, and Idempotent Lifting

This module develops the theory of clean, strongly clean, and exchange rings, including the
Camillo--Khurana theorem that every unit-regular ring is clean, the Han--Nicholson theorem that
full matrix rings over clean rings are clean, the cleanliness of semisimple, semiperfect, and
Artinian rings, closure and Jacobson-radical lifting properties, and Nicholson's theorem linking
clean rings, exchange rings, and lifting of idempotents modulo two-sided ideals.

## Main definitions

- `PaperLib.RingTheory.CleanRing.IsCleanElement`,
  `PaperLib.RingTheory.CleanRing.IsStronglyCleanElement`,
  `PaperLib.RingTheory.CleanRing.IsExchangeElement`: clean, strongly clean, and exchange element
  predicates (transparent aliases of `Ring.IsCleanElem`, `Ring.IsStronglyCleanElem`, and
  `Ring.IsExchangeElem`).
- `PaperLib.RingTheory.CleanRing.IsCleanRing`,
  `PaperLib.RingTheory.CleanRing.IsStronglyCleanRing`,
  `PaperLib.RingTheory.CleanRing.IsExchangeRing`: clean, strongly clean, and exchange ring
  typeclasses (transparent aliases of `Ring.IsCleanRing`, `Ring.IsStronglyCleanRing`, and
  `Ring.IsExchangeRing`).
- `PaperLib.RingTheory.CleanRing.matrixFinOneRingEquiv`: canonical ring isomorphism
  `Matrix (Fin 1) (Fin 1) R ≃+* R`.

## Main results

- `PaperLib.RingTheory.CleanRing.stable_range_one_of_unitRegular`: left stable range one for
  unit-regular rings.
- `PaperLib.RingTheory.CleanRing.unitRegular_isCleanRing`: **Camillo--Khurana theorem** -- every
  unit-regular ring is clean.
- `PaperLib.RingTheory.CleanRing.matrix_isCleanRing`: **Han--Nicholson theorem** -- for every
  clean ring `R` and every `n : ℕ`, the full matrix ring `Matrix (Fin n) (Fin n) R` is clean.
- `PaperLib.RingTheory.CleanRing.semisimpleRing_isCleanRing`,
  `PaperLib.RingTheory.CleanRing.semiperfectRing_isCleanRing`,
  `PaperLib.RingTheory.CleanRing.artinianRing_isCleanRing`: semisimple, semiperfect, and left
  Artinian rings are clean.
- `PaperLib.RingTheory.CleanRing.nicholson_clean_implies_exchange_idempotentLift`: **Nicholson's
  theorem** connecting clean rings, exchange rings, idempotent lifting modulo every two-sided
  ideal, finite complete orthogonal idempotent lifting, and the Jacobson-radical quotient
  characterization.

## References

- W. K. Nicholson, *Lifting idempotents and exchange rings*, Trans. Amer. Math. Soc. **229**
  (1977), 269--278.
- V. P. Camillo and D. Khurana, *A characterization of unit regular rings*, Comm. Algebra **29**
  (2001), 2293--2295.
- J. Han and W. K. Nicholson, *Extensions of clean rings*, Comm. Algebra **29** (2001),
  2589--2595.
- [T. Y. Lam, *Lectures on Modules and Rings*][lam_1999] (1999), Graduate Texts in Mathematics
  189, Springer New York, NY, doi:10.1007/978-1-4612-0525-8.

## Tags

clean ring, strongly clean ring, exchange ring, unit-regular ring, idempotent lifting, matrix ring
-/

public section

namespace PaperLib.RingTheory.CleanRing

/-! ### 1. Clean, Strongly Clean, and Exchange Predicates -/

section BasicPredicates

/-- An element `x` of a semiring `R` is *clean* if `x = e + u` for an idempotent `e` and a unit
`u`. Transparent alias of `Ring.IsCleanElem`. -/
abbrev IsCleanElement {R : Type*} [Semiring R] (x : R) : Prop :=
  Ring.IsCleanElem x

/-- An element `x` of a semiring `R` is *strongly clean* if `x = e + u` for a commuting idempotent
`e` and unit `u`. Transparent alias of `Ring.IsStronglyCleanElem`. -/
abbrev IsStronglyCleanElement {R : Type*} [Semiring R] (x : R) : Prop :=
  Ring.IsStronglyCleanElem x

/-- An element `x` of a ring `R` is an *exchange element* if there exists an idempotent
`e ∈ Ideal.span {x}` with `1 - e ∈ Ideal.span {1 - x}`. Transparent alias of
`Ring.IsExchangeElem`. -/
abbrev IsExchangeElement {R : Type*} [Ring R] (x : R) : Prop :=
  Ring.IsExchangeElem x

/-- A semiring `R` is *clean* if every element is clean. Transparent alias of
`Ring.IsCleanRing`. -/
abbrev IsCleanRing := @Ring.IsCleanRing

/-- A semiring `R` is *strongly clean* if every element is strongly clean. Transparent alias of
`Ring.IsStronglyCleanRing`. -/
abbrev IsStronglyCleanRing := @Ring.IsStronglyCleanRing

/-- A ring `R` is an *exchange ring* if every element is an exchange element. Transparent alias of
`Ring.IsExchangeRing`. -/
abbrev IsExchangeRing := @Ring.IsExchangeRing

/-- Definitional equality for `PaperLib.RingTheory.CleanRing.IsCleanElement`. -/
theorem isCleanElement_def {R : Type*} [Semiring R] (x : R) :
    IsCleanElement x = (∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ x = e + u) :=
  Ring.isCleanElem_def x

/-- Unfolding equivalence for `PaperLib.RingTheory.CleanRing.IsCleanElement`. -/
theorem isCleanElement_iff {R : Type*} [Semiring R] {x : R} :
    IsCleanElement x ↔ ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ x = e + u :=
  Ring.isCleanElem_iff

/-- Definitional equality for `PaperLib.RingTheory.CleanRing.IsStronglyCleanElement`. -/
theorem isStronglyCleanElement_def {R : Type*} [Semiring R] (x : R) :
    IsStronglyCleanElement x =
      (∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ Commute e u ∧ x = e + u) :=
  Ring.isStronglyCleanElem_def x

/-- Unfolding equivalence for `PaperLib.RingTheory.CleanRing.IsStronglyCleanElement`. -/
theorem isStronglyCleanElement_iff {R : Type*} [Semiring R] {x : R} :
    IsStronglyCleanElement x ↔
      ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ Commute e u ∧ x = e + u :=
  Ring.isStronglyCleanElem_iff

/-- Definitional equality for `PaperLib.RingTheory.CleanRing.IsExchangeElement`. -/
theorem isExchangeElement_def {R : Type*} [Ring R] (x : R) :
    IsExchangeElement x = (∃ e : R, IsIdempotentElem e ∧ e ∈ (Ideal.span {x} : Ideal R) ∧
      1 - e ∈ (Ideal.span {1 - x} : Ideal R)) :=
  Ring.isExchangeElem_def x

/-- Unfolding equivalence for `PaperLib.RingTheory.CleanRing.IsExchangeElement`. -/
theorem isExchangeElement_iff {R : Type*} [Ring R] {x : R} :
    IsExchangeElement x ↔ ∃ e : R, IsIdempotentElem e ∧ e ∈ (Ideal.span {x} : Ideal R) ∧
      1 - e ∈ (Ideal.span {1 - x} : Ideal R) :=
  Ring.isExchangeElem_iff

/-- Characterization of `PaperLib.RingTheory.CleanRing.IsCleanRing` by elementwise cleanliness. -/
theorem isCleanRing_iff {R : Type*} [Semiring R] :
    IsCleanRing R ↔ ∀ x : R, IsCleanElement x :=
  Ring.isCleanRing_iff

/-- Existential unfolding of `PaperLib.RingTheory.CleanRing.IsCleanRing` into idempotent-plus-unit
decompositions. -/
theorem isCleanRing_iff_exists {R : Type*} [Semiring R] :
    IsCleanRing R ↔ ∀ x : R, ∃ e : R, IsIdempotentElem e ∧ ∃ u : R, IsUnit u ∧ x = e + u := by
  rw [isCleanRing_iff]
  simp only [isCleanElement_iff, exists_and_left]

/-- Characterization of `PaperLib.RingTheory.CleanRing.IsStronglyCleanRing` by elementwise strong
cleanliness. -/
theorem isStronglyCleanRing_iff {R : Type*} [Semiring R] :
    IsStronglyCleanRing R ↔ ∀ x : R, IsStronglyCleanElement x :=
  Ring.isStronglyCleanRing_iff

/-- Existential unfolding of `PaperLib.RingTheory.CleanRing.IsStronglyCleanRing` into commuting
idempotent-plus-unit decompositions. -/
theorem isStronglyCleanRing_iff_exists {R : Type*} [Semiring R] :
    IsStronglyCleanRing R ↔
      ∀ x : R, ∃ e : R, IsIdempotentElem e ∧ ∃ u : R, IsUnit u ∧ Commute e u ∧ x = e + u := by
  rw [isStronglyCleanRing_iff]
  simp only [isStronglyCleanElement_iff, exists_and_left]

/-- Characterization of `PaperLib.RingTheory.CleanRing.IsExchangeRing` by elementwise exchange
elements. -/
theorem isExchangeRing_iff {R : Type*} [Ring R] :
    IsExchangeRing R ↔ ∀ x : R, IsExchangeElement x :=
  Ring.isExchangeRing_iff

/-- Existential unfolding of `PaperLib.RingTheory.CleanRing.IsExchangeRing` into principal
left-ideal idempotents. -/
theorem isExchangeRing_iff_exists {R : Type*} [Ring R] :
    IsExchangeRing R ↔
      ∀ x : R, ∃ e : R, IsIdempotentElem e ∧ e ∈ (Ideal.span {x} : Ideal R) ∧
        1 - e ∈ (Ideal.span {1 - x} : Ideal R) := by
  rw [isExchangeRing_iff]
  simp only [isExchangeElement_iff]

end BasicPredicates

/-! ### 2. Hierarchy, Abelian Equivalence, Local and Boolean Rings -/

section HierarchyAndBasicClasses

/-- Every strongly clean semiring is clean. -/
theorem isStronglyCleanRing_implies_isCleanRing {R : Type*} [Semiring R]
    [Ring.IsStronglyCleanRing R] : Ring.IsCleanRing R :=
  ⟨fun x ↦
    let ⟨e, u, he, hu, _, hx⟩ := Ring.IsStronglyCleanRing.isStronglyCleanElem x
    ⟨e, u, he, hu, hx⟩⟩

/-- Every clean ring is an exchange ring (Nicholson). -/
theorem isCleanRing_implies_isExchangeRing {R : Type*} [Ring R] [Ring.IsCleanRing R] :
    Ring.IsExchangeRing R :=
  Ring.IsCleanRing.toIsExchangeRing

/-- For an abelian ring (all idempotents central), strongly clean, clean, and exchange are
equivalent. -/
theorem abelian_clean_exchange_tfae {R : Type*} [Ring R] [Ring.IsIdempotentCentral R] :
    List.TFAE [Ring.IsStronglyCleanRing R, Ring.IsCleanRing R, Ring.IsExchangeRing R] :=
  Ring.isExchangeRing_tfae

/-- Every local ring is strongly clean. -/
theorem localRing_isStronglyCleanRing {R : Type*} [Ring R] [IsLocalRing R] :
    Ring.IsStronglyCleanRing R :=
  IsLocalRing.isStronglyCleanRing

/-- Every local ring is clean. -/
theorem localRing_isCleanRing {R : Type*} [Ring R] [IsLocalRing R] : Ring.IsCleanRing R :=
  have : Ring.IsStronglyCleanRing R := localRing_isStronglyCleanRing
  isStronglyCleanRing_implies_isCleanRing

/-- A ring is local if and only if it is nontrivial, clean, and has only trivial idempotents
`0` and `1`. -/
theorem localRing_iff_clean_onlyTrivialIdempotents {R : Type*} [Ring R] :
    IsLocalRing R ↔
      Nontrivial R ∧ Ring.IsCleanRing R ∧ ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 :=
  Ring.isLocalRing_iff_isCleanRing_and_idempotent_eq_zero_or_one

/-- Every Boolean ring is strongly clean. -/
theorem booleanRing_isStronglyCleanRing {B : Type*} [BooleanRing B] :
    Ring.IsStronglyCleanRing B :=
  BooleanRing.isStronglyCleanRing

/-- Every Boolean ring is clean. -/
theorem booleanRing_isCleanRing {B : Type*} [BooleanRing B] : Ring.IsCleanRing B :=
  have : Ring.IsStronglyCleanRing B := booleanRing_isStronglyCleanRing
  isStronglyCleanRing_implies_isCleanRing

end HierarchyAndBasicClasses

/-! ### 3. Camillo--Khurana Theorem: Every Unit-Regular Ring Is Clean -/

section CamilloKhurana

variable {R : Type*} [Ring R]

private lemma isUnit_one_add_of_sq_zero {z : R} (hz : z * z = 0) : IsUnit (1 + z) := by
  refine ⟨⟨1 + z, 1 - z, ?_, ?_⟩, rfl⟩
  · calc
      (1 + z) * (1 - z) = 1 - z * z := by noncomm_ring
      _ = 1 := by rw [hz, sub_zero]
  · calc
      (1 - z) * (1 + z) = 1 - z * z := by noncomm_ring
      _ = 1 := by rw [hz, sub_zero]

/-- Left stable range one for unit-regular rings: if `X * A + Y * B = 1`, then there exists
`T : R` such that `A + T * B` is a unit. -/
theorem stable_range_one_of_unitRegular [PaperLib.Ring.IsUnitRegular R]
    {X A Y B : R} (hXY : X * A + Y * B = 1) : ∃ T : R, IsUnit (A + T * B) := by
  -- Step 1: Choose a unit inner inverse `w` for `A` so `q = w * A` satisfies `A * (1 - q) = 0`.
  obtain ⟨w, hw⟩ := PaperLib.Ring.IsUnitRegular.exists_unit_mul_self A
  set q : R := (w : R) * A
  have hq_idem : q * q = q := by
    calc
      q * q = (w : R) * (A * (w : R) * A) := by simp only [q, mul_assoc]
      _ = q := by rw [hw]
  have hA_one_sub : A * (1 - q) = 0 := by
    rw [mul_sub, mul_one]
    calc
      A - A * q = A - A * (w : R) * A := by simp only [q, mul_assoc]
      _ = 0 := by rw [hw, sub_self]
  have hYB : Y * B * (1 - q) = 1 - q := by
    calc
      Y * B * (1 - q) = (X * A + Y * B) * (1 - q) := by
        rw [add_mul, mul_assoc X A (1 - q), hA_one_sub, mul_zero, zero_add]
      _ = 1 - q := by rw [hXY, one_mul]
  -- Step 2: Regularize `B * (1 - q)` by a unit `v` to isolate `1 - q` inside `(1 - q) * v * B`.
  obtain ⟨v, hv⟩ := PaperLib.Ring.IsUnitRegular.exists_unit_mul_self (B * (1 - q))
  have h1q : (1 - q) * (v : R) * B * (1 - q) = 1 - q := by
    calc
      (1 - q) * (v : R) * B * (1 - q) =
          Y * (B * (1 - q) * (v : R) * (B * (1 - q))) := by
        nth_rw 1 [← hYB]; simp only [mul_assoc]
      _ = Y * (B * (1 - q)) := by rw [hv]
      _ = 1 - q := by rw [← mul_assoc, hYB]
  -- Step 3: Set `T = w⁻¹ * (1 - q) * v` and show `w * (A + T * B) = 1 + z` with `z^2 = 0`.
  refine ⟨↑w⁻¹ * (1 - q) * (v : R), ?_⟩
  set z : R := (1 - q) * (v : R) * B * q
  have hq_one_sub : q * (1 - q) = 0 := by
    rw [mul_sub, mul_one, hq_idem, sub_self]
  have hz_sq : z * z = 0 := by
    calc
      z * z = (1 - q) * (v : R) * B * (q * (1 - q)) * (v : R) * B * q := by
        simp only [z, mul_assoc]
      _ = 0 := by rw [hq_one_sub, mul_zero, zero_mul, zero_mul, zero_mul]
  have hw_eq : (w : R) * (A + ↑w⁻¹ * (1 - q) * (v : R) * B) = 1 + z := by
    have hstep : (w : R) * (↑w⁻¹ * (1 - q) * (v : R) * B) = (1 - q) * (v : R) * B := by
      simp only [← mul_assoc, Units.mul_inv, one_mul]
    rw [mul_add, hstep]
    change q + (1 - q) * (v : R) * B = 1 + z
    have hsplit : (1 - q) * (v : R) * B = z + (1 - q) := by
      calc
        (1 - q) * (v : R) * B = (1 - q) * (v : R) * B * (q + (1 - q)) := by
          rw [add_sub_cancel, mul_one]
        _ = z + (1 - q) * (v : R) * B * (1 - q) := by rw [mul_add]
        _ = z + (1 - q) := by rw [h1q]
    rw [hsplit]
    abel
  have hprod : IsUnit ((w : R) * (A + ↑w⁻¹ * (1 - q) * (v : R) * B)) :=
    hw_eq ▸ isUnit_one_add_of_sq_zero hz_sq
  have hfinal :
      A + ↑w⁻¹ * (1 - q) * (v : R) * B =
        ↑w⁻¹ * ((w : R) * (A + ↑w⁻¹ * (1 - q) * (v : R) * B)) := by
    rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [hfinal]
  exact w⁻¹.isUnit.mul hprod

private lemma camilloKhurana_bezout_identity {g : R} (hg : g * g = g) (u : Rˣ) :
    let X : R := g + (1 - g) * ↑u⁻¹ * (1 - g)
    let A : R := g + (1 - g) * (u : R) * (1 - g)
    let Y : R := (1 - g) * ↑u⁻¹ * g
    let B : R := g * (u : R) * (1 - g)
    X * A + Y * B = 1 ∧ A * g = g ∧ B * g = 0 ∧ (1 - g) * A = (1 - g) * (u : R) * (1 - g) := by
  have hg_one_sub : g * (1 - g) = 0 := by rw [mul_sub, mul_one, hg, sub_self]
  have hone_sub_g : (1 - g) * g = 0 := by rw [sub_mul, one_mul, hg, sub_self]
  have hone_sub_idem : (1 - g) * (1 - g) = 1 - g := by
    rw [mul_sub, mul_one, hone_sub_g, sub_zero]
  intro X A Y B
  have hXA : X * A = g + (1 - g) * ↑u⁻¹ * (1 - g) * (u : R) * (1 - g) := by
    have hg_term : g * ((1 - g) * (u : R) * (1 - g)) = 0 := by
      simp only [← mul_assoc, hg_one_sub, zero_mul]
    have h1g_term : (1 - g) * ↑u⁻¹ * (1 - g) * g = 0 := by
      rw [mul_assoc ((1 - g) * ↑u⁻¹) (1 - g) g, hone_sub_g, mul_zero]
    have hdiag_term : (1 - g) * ↑u⁻¹ * (1 - g) * ((1 - g) * (u : R) * (1 - g)) =
        (1 - g) * ↑u⁻¹ * (1 - g) * (u : R) * (1 - g) := by
      calc
        (1 - g) * ↑u⁻¹ * (1 - g) * ((1 - g) * (u : R) * (1 - g)) =
            (1 - g) * ↑u⁻¹ * ((1 - g) * (1 - g)) * (u : R) * (1 - g) := by
          simp only [mul_assoc]
        _ = (1 - g) * ↑u⁻¹ * (1 - g) * (u : R) * (1 - g) := by rw [hone_sub_idem]
    simp only [X, A, add_mul, mul_add, hg, hg_term, h1g_term, hdiag_term, add_zero, zero_add]
  have hYB : Y * B = (1 - g) * ↑u⁻¹ * g * (u : R) * (1 - g) := by
    calc
      Y * B = (1 - g) * ↑u⁻¹ * (g * g) * (u : R) * (1 - g) := by simp only [Y, B, mul_assoc]
      _ = (1 - g) * ↑u⁻¹ * g * (u : R) * (1 - g) := by rw [hg]
  have hsum :
      (1 - g) * ↑u⁻¹ * (1 - g) * (u : R) * (1 - g) +
          (1 - g) * ↑u⁻¹ * g * (u : R) * (1 - g) = 1 - g := by
    calc
      (1 - g) * ↑u⁻¹ * (1 - g) * (u : R) * (1 - g) +
          (1 - g) * ↑u⁻¹ * g * (u : R) * (1 - g) =
          (1 - g) * ↑u⁻¹ * ((1 - g) + g) * (u : R) * (1 - g) := by
        simp only [mul_add, add_mul]
      _ = (1 - g) * (↑u⁻¹ * (u : R)) * (1 - g) := by
        rw [sub_add_cancel, mul_one]; simp only [mul_assoc]
      _ = 1 - g := by rw [Units.inv_mul, mul_one, hone_sub_idem]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hXA, hYB, add_assoc, hsum, add_sub_cancel]
  · simp only [A, add_mul, hg, mul_assoc, hone_sub_g, mul_zero, add_zero]
  · simp only [B, mul_assoc, hone_sub_g, mul_zero]
  · simp only [A, mul_add, hone_sub_g, zero_add, ← mul_assoc, hone_sub_idem]

private lemma camilloKhurana_corner_inverse {g : R} (hg : g * g = g) {U : Rˣ}
    (hUg : (U : R) * g = g) :
    let D : R := (1 - g) * (U : R) * (1 - g)
    let D' : R := (1 - g) * (↑U⁻¹ : R) * (1 - g)
    D * D' = 1 - g ∧ D' * D = 1 - g ∧ g * D = 0 ∧ D * g = 0 ∧ g * D' = 0 ∧ D' * g = 0 := by
  have hg_one_sub : g * (1 - g) = 0 := by rw [mul_sub, mul_one, hg, sub_self]
  have hone_sub_g : (1 - g) * g = 0 := by rw [sub_mul, one_mul, hg, sub_self]
  have hone_sub_idem : (1 - g) * (1 - g) = 1 - g := by
    rw [mul_sub, mul_one, hone_sub_g, sub_zero]
  have h1gUg : (1 - g) * (U : R) * g = 0 := by rw [mul_assoc, hUg, hone_sub_g]
  have hUinvg : (↑U⁻¹ : R) * g = g := by
    calc
      (↑U⁻¹ : R) * g = ↑U⁻¹ * ((U : R) * g) := by rw [hUg]
      _ = g := by rw [← mul_assoc, Units.inv_mul, one_mul]
  have h1gUinvg : (1 - g) * (↑U⁻¹ : R) * g = 0 := by rw [mul_assoc, hUinvg, hone_sub_g]
  intro D D'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hsplit : (1 - g) * (U : R) * (1 - g) = (1 - g) * (U : R) := by
      rw [mul_sub, mul_one, h1gUg, sub_zero]
    calc
      D * D' = ((1 - g) * (U : R) * (1 - g)) * (↑U⁻¹ * (1 - g)) := by
        simp only [D, D', mul_assoc]; rw [← mul_assoc (1 - g) (1 - g), hone_sub_idem]
      _ = (1 - g) * (U : R) * (↑U⁻¹ * (1 - g)) := by rw [hsplit]
      _ = (1 - g) * ((U : R) * ↑U⁻¹) * (1 - g) := by simp only [mul_assoc]
      _ = 1 - g := by rw [Units.mul_inv, mul_one, hone_sub_idem]
  · have hsplit : (1 - g) * (↑U⁻¹ : R) * (1 - g) = (1 - g) * ↑U⁻¹ := by
      rw [mul_sub, mul_one, h1gUinvg, sub_zero]
    calc
      D' * D = ((1 - g) * (↑U⁻¹ : R) * (1 - g)) * ((U : R) * (1 - g)) := by
        simp only [D', D, mul_assoc]; rw [← mul_assoc (1 - g) (1 - g), hone_sub_idem]
      _ = (1 - g) * (↑U⁻¹ : R) * ((U : R) * (1 - g)) := by rw [hsplit]
      _ = (1 - g) * ((↑U⁻¹ : R) * (U : R)) * (1 - g) := by simp only [mul_assoc]
      _ = 1 - g := by rw [Units.inv_mul, mul_one, hone_sub_idem]
  · simp only [D, ← mul_assoc, hg_one_sub, zero_mul]
  · simp only [D, mul_assoc, hone_sub_g, mul_zero]
  · simp only [D', ← mul_assoc, hg_one_sub, zero_mul]
  · simp only [D', mul_assoc, hone_sub_g, mul_zero]

private lemma camilloKhurana_isUnit_peirce {g e ur D D' : R} (hg : g * g = g)
    (hge : g * e = 0) (h1ge : (1 - g) * e = e) (hDD' : D * D' = 1 - g) (hD'D : D' * D = 1 - g)
    (hgD : g * D = 0) (hDg : D * g = 0) (hgD' : g * D' = 0) (hD'g : D' * g = 0) :
    IsUnit (g - e * ur * g - D) := by
  set W : R := g - e * ur * g - D
  set W' : R := g - D' * e * ur * g - D'
  have hWW' : W * W' = 1 := by
    have hg_prod : g * (D' * e * ur * g) = 0 := by simp only [← mul_assoc, hgD', zero_mul]
    have heu_prod : e * ur * g * (D' * e * ur * g) = 0 := by
      calc
        e * ur * g * (D' * e * ur * g) = e * ur * (g * D') * e * ur * g := by simp only [mul_assoc]
        _ = 0 := by rw [hgD', mul_zero, zero_mul, zero_mul, zero_mul]
    have heu_D' : e * ur * g * D' = 0 := by rw [mul_assoc (e * ur) g D', hgD', mul_zero]
    have hD_prod : D * (D' * e * ur * g) = e * ur * g := by
      calc
        D * (D' * e * ur * g) = (D * D') * e * ur * g := by simp only [mul_assoc]
        _ = (1 - g) * e * ur * g := by rw [hDD']
        _ = e * ur * g := by rw [h1ge]
    have heug_g : e * ur * g * g = e * ur * g := by rw [mul_assoc (e * ur), hg]
    calc
      (g - e * ur * g - D) * (g - D' * e * ur * g - D') =
          g * g - g * (D' * e * ur * g) - g * D' -
            (e * ur * g * g - e * ur * g * (D' * e * ur * g) - e * ur * g * D') -
            (D * g - D * (D' * e * ur * g) - D * D') := by
        noncomm_ring
      _ = g - e * ur * g + e * ur * g + (1 - g) := by
        rw [hg, hg_prod, hgD', heug_g, heu_prod, heu_D', hDg, hD_prod, hDD']; abel
      _ = 1 := by abel
  have hW'W : W' * W = 1 := by
    have hg_eug : g * (e * ur * g) = 0 := by simp only [← mul_assoc, hge, zero_mul]
    have hD'eug_g : D' * e * ur * g * g = D' * e * ur * g := by
      rw [mul_assoc (D' * e * ur), hg]
    have hD'eug_eug : D' * e * ur * g * (e * ur * g) = 0 := by
      calc
        D' * e * ur * g * (e * ur * g) = D' * e * ur * (g * e) * ur * g := by simp only [mul_assoc]
        _ = 0 := by rw [hge, mul_zero, zero_mul, zero_mul]
    have hD'eug_D : D' * e * ur * g * D = 0 := by rw [mul_assoc (D' * e * ur) g D, hgD, mul_zero]
    have hD'_eug : D' * (e * ur * g) = D' * e * ur * g := by simp only [mul_assoc]
    calc
      (g - D' * e * ur * g - D') * (g - e * ur * g - D) =
          g * g - g * (e * ur * g) - g * D -
            (D' * e * ur * g * g - D' * e * ur * g * (e * ur * g) - D' * e * ur * g * D) -
            (D' * g - D' * (e * ur * g) - D' * D) := by
        noncomm_ring
      _ = g - D' * e * ur * g + D' * e * ur * g + (1 - g) := by
        rw [hg, hg_eug, hgD, hD'eug_g, hD'eug_eug, hD'eug_D, hD'g, hD'_eug, hD'D]; abel
      _ = 1 := by abel
  exact ⟨⟨W, W', hWW', hW'W⟩, rfl⟩

/-- **Camillo--Khurana theorem**: every unit-regular ring is clean. -/
theorem unitRegular_isCleanRing [PaperLib.Ring.IsUnitRegular R] : Ring.IsCleanRing R := by
  refine ⟨fun a ↦ ?_⟩
  -- Step 1: Choose a unit inner inverse `u` of `a`, set `g = a * u`, and build a Bézout pair.
  obtain ⟨u, hu⟩ := PaperLib.Ring.IsUnitRegular.exists_unit_mul_self a
  set g : R := a * (u : R)
  have hg_idem : g * g = g := by
    calc
      g * g = (a * (u : R) * a) * (u : R) := by simp only [g, mul_assoc]
      _ = g := by rw [hu]
  have hg_one_sub : g * (1 - g) = 0 := by rw [mul_sub, mul_one, hg_idem, sub_self]
  have hone_sub_g : (1 - g) * g = 0 := by rw [sub_mul, one_mul, hg_idem, sub_self]
  have hone_sub_idem : (1 - g) * (1 - g) = 1 - g := by
    rw [mul_sub, mul_one, hone_sub_g, sub_zero]
  set X : R := g + (1 - g) * ↑u⁻¹ * (1 - g)
  set A : R := g + (1 - g) * (u : R) * (1 - g)
  set Y : R := (1 - g) * ↑u⁻¹ * g
  set B : R := g * (u : R) * (1 - g)
  obtain ⟨hXY, hAg, hBg, h1gA⟩ := camilloKhurana_bezout_identity hg_idem u
  have hXY' : X * A + Y * B = 1 := hXY
  have hAg' : A * g = g := hAg
  have hBg' : B * g = 0 := hBg
  have h1gA' : (1 - g) * A = (1 - g) * (u : R) * (1 - g) := h1gA
  -- Step 2: Apply left stable range one to obtain `T` and a unit `U = A + T * B`.
  obtain ⟨T, U, hU⟩ := stable_range_one_of_unitRegular hXY'
  have hU' : (U : R) = A + T * B := hU
  -- Step 3: Form idempotent `e = (1 - g) + (1 - g) * T * g` and corner unit `D` with inverse `D'`.
  set e : R := (1 - g) + (1 - g) * T * g
  have hge : g * e = 0 := by
    simp only [e, mul_add, ← mul_assoc, hg_one_sub, zero_mul, add_zero]
  have h1ge : (1 - g) * e = e := by
    simp only [e, mul_add, ← mul_assoc, hone_sub_idem]
  have he_idem : IsIdempotentElem e := by
    change e * e = e
    have h_tail : (1 - g) * T * g * e = 0 := by
      rw [mul_assoc ((1 - g) * T) g e, hge, mul_zero]
    calc
      e * e = (1 - g) * e + (1 - g) * T * g * e := by simp only [e, add_mul]
      _ = e := by rw [h1ge, h_tail, add_zero]
  have hUg : (U : R) * g = g := by
    rw [hU', add_mul, hAg', mul_assoc, hBg', mul_zero, add_zero]
  set D : R := (1 - g) * (U : R) * (1 - g)
  set D' : R := (1 - g) * (↑U⁻¹ : R) * (1 - g)
  obtain ⟨hDD', hD'D, hgD, hDg, hgD', hD'g⟩ := camilloKhurana_corner_inverse hg_idem hUg
  have hD_eq : D = e * (u : R) * (1 - g) := by
    calc
      D = (1 - g) * (A + T * B) * (1 - g) := by simp only [D, hU']
      _ = (1 - g) * A * (1 - g) + (1 - g) * T * B * (1 - g) := by
        simp only [mul_add, add_mul, mul_assoc]
      _ = (1 - g) * (u : R) * (1 - g) + (1 - g) * T * g * (u : R) * (1 - g) := by
        rw [h1gA']
        have h_left : (1 - g) * (u : R) * (1 - g) * (1 - g) = (1 - g) * (u : R) * (1 - g) := by
          rw [mul_assoc ((1 - g) * (u : R)), hone_sub_idem]
        have h_right : (1 - g) * T * B * (1 - g) = (1 - g) * T * g * (u : R) * (1 - g) := by
          simp only [B, mul_assoc, hone_sub_idem]
        rw [h_left, h_right]
      _ = e * (u : R) * (1 - g) := by simp only [e, add_mul]
  -- Step 4: Verify `W = (a - e) * u` is a unit, so `a = e + (a - e)` is a clean decomposition.
  set W : R := (a - e) * (u : R)
  have hW_eq : W = g - e * (u : R) * g - D := by
    have heu : e * (u : R) = e * (u : R) * g + D := by
      calc
        e * (u : R) = e * (u : R) * (g + (1 - g)) := by rw [add_sub_cancel, mul_one]
        _ = e * (u : R) * g + e * (u : R) * (1 - g) := by rw [mul_add]
        _ = e * (u : R) * g + D := by rw [hD_eq]
    calc
      W = a * (u : R) - e * (u : R) := sub_mul a e (u : R)
      _ = g - (e * (u : R) * g + D) := by nth_rw 1 [heu]
      _ = g - e * (u : R) * g - D := by abel
  have hW_unit : IsUnit W := by
    rw [hW_eq]
    exact camilloKhurana_isUnit_peirce hg_idem hge h1ge hDD' hD'D hgD hDg hgD' hD'g
  have hae_unit : IsUnit (a - e) := by
    have hEq : a - e = W * ↑u⁻¹ := by simp only [W, mul_assoc, Units.mul_inv, mul_one]
    rw [hEq]
    exact hW_unit.mul u⁻¹.isUnit
  exact ⟨e, a - e, he_idem, hae_unit, (add_sub_cancel e a).symm⟩

end CamilloKhurana

/-! ### 4. Closure Properties, Corner Rings, and Jacobson Radical Lifting -/

section ClosureAndJacobson

/-- An arbitrary direct product of clean semirings is clean. -/
theorem pi_isCleanRing {ι : Type*} {A : ι → Type*} [∀ i, Semiring (A i)]
    [∀ i, Ring.IsCleanRing (A i)] : Ring.IsCleanRing (∀ i, A i) :=
  Ring.instIsCleanRingPi

/-- The direct product of two clean semirings is clean. -/
theorem prod_isCleanRing {A B : Type*} [Semiring A] [Semiring B]
    [Ring.IsCleanRing A] [Ring.IsCleanRing B] : Ring.IsCleanRing (A × B) :=
  Ring.instIsCleanRingProd

/-- Every surjective homomorphic image of a clean semiring is clean. -/
theorem surjective_isCleanRing {R S : Type*} [Semiring R] [Semiring S]
    [Ring.IsCleanRing R] (φ : R →+* S) (hφ : Function.Surjective φ) :
    Ring.IsCleanRing S :=
  ⟨fun y ↦ by
    obtain ⟨x, rfl⟩ := hφ y
    obtain ⟨e, u, he, hu, hxeu⟩ := Ring.IsCleanRing.isCleanElem x
    exact ⟨φ e, φ u, he.map φ, hu.map φ, by rw [hxeu, map_add]⟩⟩

/-- A binary direct product of semirings is clean if and only if both factors are clean. -/
theorem prod_isCleanRing_iff {A B : Type*} [Semiring A] [Semiring B] :
    Ring.IsCleanRing (A × B) ↔ Ring.IsCleanRing A ∧ Ring.IsCleanRing B :=
  ⟨fun h ↦ ⟨@surjective_isCleanRing (A × B) A _ _ h (RingHom.fst A B) Prod.fst_surjective,
    @surjective_isCleanRing (A × B) B _ _ h (RingHom.snd A B) Prod.snd_surjective⟩,
   fun ⟨hA, hB⟩ ↦ @prod_isCleanRing A B _ _ hA hB⟩

/-- Every quotient of a clean ring by a two-sided ideal is clean. -/
theorem quotient_isCleanRing {R : Type*} [Ring R] [Ring.IsCleanRing R]
    (I : Ideal R) [I.IsTwoSided] : Ring.IsCleanRing (R ⧸ I) :=
  surjective_isCleanRing (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

/-- Cleanliness is invariant under ring isomorphism. -/
theorem ringEquiv_isCleanRing_iff {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S) :
    Ring.IsCleanRing R ↔ Ring.IsCleanRing S :=
  ⟨fun _ ↦ surjective_isCleanRing e.toRingHom e.surjective,
   fun _ ↦ surjective_isCleanRing e.symm.toRingHom e.symm.surjective⟩

/-- A ring `R` is clean if and only if for a two-sided ideal `I ≤ Ring.jacobson R`, `R ⧸ I` is
clean and every idempotent of `R ⧸ I` lifts to an idempotent of `R`. -/
theorem jacobson_quotient_isCleanRing_iff {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) :
    Ring.IsCleanRing R ↔
      Ring.IsCleanRing (R ⧸ I) ∧
        ∀ e : R ⧸ I, IsIdempotentElem e → ∃ f : R, IsIdempotentElem f ∧ Ideal.Quotient.mk I f = e :=
  Ring.isCleanRing_iff_quotient_of_le_jacobson I hI

/-- A ring `R` is an exchange ring if and only if for a two-sided ideal `I ≤ Ring.jacobson R`,
`R ⧸ I` is an exchange ring and every idempotent of `R ⧸ I` lifts to an idempotent of `R`. -/
theorem jacobson_quotient_isExchangeRing_iff {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) :
    Ring.IsExchangeRing R ↔
      Ring.IsExchangeRing (R ⧸ I) ∧
        ∀ e : R ⧸ I, IsIdempotentElem e → ∃ f : R, IsIdempotentElem f ∧ Ideal.Quotient.mk I f = e :=
  Ring.isExchangeRing_iff_quotient_of_le_jacobson I hI

/-- Every corner ring `e R e` of an exchange ring `R` at an idempotent `e` is an exchange ring. -/
theorem corner_isExchangeRing {R : Type*} [Ring R] [Ring.IsExchangeRing R]
    {e : R} (he : IsIdempotentElem e) : Ring.IsExchangeRing he.Corner :=
  he.isExchangeRing_corner

end ClosureAndJacobson

/-! ### 5. Han--Nicholson Theorem: Matrix Rings over Clean Rings Are Clean -/

section HanNicholson

/-- Every subsingleton ring is clean. -/
private lemma isCleanRing_of_subsingleton {R : Type*} [Ring R] [Subsingleton R] :
    Ring.IsCleanRing R :=
  ⟨fun _ ↦ ⟨0, 1, by simp [IsIdempotentElem], isUnit_one, Subsingleton.elim _ _⟩⟩

/-- Canonical ring isomorphism `Matrix (Fin 1) (Fin 1) R ≃+* R`. -/
@[expose, simps apply]
def matrixFinOneRingEquiv (R : Type*) [Semiring R] :
    Matrix (Fin 1) (Fin 1) R ≃+* R where
  toFun M := M 0 0
  invFun r _ _ := r
  left_inv M := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  right_inv _ := rfl
  map_mul' M N := by
    simp [Matrix.mul_apply]
  map_add' _ _ := rfl

/-- Entrywise evaluation of `(matrixFinOneRingEquiv R).symm`. -/
@[simp]
theorem matrixFinOneRingEquiv_symm_apply_apply {R : Type*} [Semiring R] (r : R)
    (i j : Fin 1) : (matrixFinOneRingEquiv R).symm r i j = r :=
  rfl

private lemma isUnit_fromBlocks_lower_unitriangular {R : Type*} [Ring R]
    {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    (L : Matrix k m R) :
    IsUnit (Matrix.fromBlocks (1 : Matrix m m R) 0 L (1 : Matrix k k R)) := by
  refine ⟨⟨Matrix.fromBlocks 1 0 L 1, Matrix.fromBlocks 1 0 (-L) 1, ?_, ?_⟩, rfl⟩
  · simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  · simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

private lemma isUnit_fromBlocks_upper_unitriangular {R : Type*} [Ring R]
    {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    (U : Matrix m k R) :
    IsUnit (Matrix.fromBlocks (1 : Matrix m m R) U 0 (1 : Matrix k k R)) := by
  refine ⟨⟨Matrix.fromBlocks 1 U 0 1, Matrix.fromBlocks 1 (-U) 0 1, ?_, ?_⟩, rfl⟩
  · simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  · simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

/-- **Han--Nicholson 2x2 block matrix step**: if `Matrix m m R` and `Matrix k k R` are clean, then
`Matrix (m ⊕ k) (m ⊕ k) R` is clean via Schur-complement factorization. -/
private lemma matrix_sum_isCleanRing {R : Type*} [Ring R]
    {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    [Ring.IsCleanRing (Matrix m m R)] [Ring.IsCleanRing (Matrix k k R)] :
    Ring.IsCleanRing (Matrix (m ⊕ k) (m ⊕ k) R) := by
  refine ⟨fun M ↦ ?_⟩
  -- Step 1: Decompose the top-left block `a` and the Schur complement `d - c * U₁⁻¹ * b`.
  set a : Matrix m m R := M.toBlocks₁₁
  set b : Matrix m k R := M.toBlocks₁₂
  set c : Matrix k m R := M.toBlocks₂₁
  set d : Matrix k k R := M.toBlocks₂₂
  obtain ⟨e₁, u₁, he₁, ⟨U₁, rfl⟩, ha⟩ := Ring.IsCleanRing.isCleanElem a
  set U₁i : Matrix m m R := ↑U₁⁻¹
  obtain ⟨e₂, u₂, he₂, ⟨U₂, rfl⟩, hs⟩ := Ring.IsCleanRing.isCleanElem (d - c * U₁i * b)
  set U₂i : Matrix k k R := ↑U₂⁻¹
  set E : Matrix (m ⊕ k) (m ⊕ k) R := Matrix.fromBlocks e₁ 0 0 e₂
  set U : Matrix (m ⊕ k) (m ⊕ k) R := Matrix.fromBlocks (U₁ : Matrix m m R) b c (d - e₂)
  -- Step 2: Check `E` is idempotent and factor `U` into block unitriangular and diagonal units.
  have hE_idem : IsIdempotentElem E := by
    change E * E = E
    simp only [E, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [he₁.eq, he₂.eq]
  have hL_unit : IsUnit (Matrix.fromBlocks (1 : Matrix m m R) 0 (c * U₁i) (1 : Matrix k k R)) :=
    isUnit_fromBlocks_lower_unitriangular (c * U₁i)
  have hD_unit : IsUnit (Matrix.fromBlocks (U₁ : Matrix m m R) 0 0 (U₂ : Matrix k k R)) := by
    refine ⟨⟨Matrix.fromBlocks (U₁ : Matrix m m R) 0 0 (U₂ : Matrix k k R),
      Matrix.fromBlocks U₁i 0 0 U₂i, ?_, ?_⟩, rfl⟩
    · simp [U₁i, U₂i, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
    · simp [U₁i, U₂i, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hR_unit : IsUnit (Matrix.fromBlocks (1 : Matrix m m R) (U₁i * b) 0 (1 : Matrix k k R)) :=
    isUnit_fromBlocks_upper_unitriangular (U₁i * b)
  have hU_eq : U =
      Matrix.fromBlocks 1 0 (c * U₁i) 1 *
        Matrix.fromBlocks (U₁ : Matrix m m R) 0 0 (U₂ : Matrix k k R) *
        Matrix.fromBlocks 1 (U₁i * b) 0 1 := by
    have h22 : c * U₁i * b + (U₂ : Matrix k k R) = d - e₂ := by
      have hU2_eq : (U₂ : Matrix k k R) = d - c * U₁i * b - e₂ := by rw [hs]; abel
      rw [hU2_eq]; abel
    have h21 : c * U₁i * (U₁ : Matrix m m R) = c := by
      rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    have h12 : (U₁ : Matrix m m R) * (U₁i * b) = b := by
      rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
    simp only [U, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, h21, h12]
    congr 1
    rw [← Matrix.mul_assoc, h22]
  have hU_unit : IsUnit U := by
    rw [hU_eq]
    exact (hL_unit.mul hD_unit).mul hR_unit
  -- Step 3: Conclude `M = E + U` cleanly decomposes `M`.
  have hM_eq : M = E + U := by
    calc
      M = Matrix.fromBlocks a b c d := (Matrix.fromBlocks_toBlocks M).symm
      _ = Matrix.fromBlocks (e₁ + (U₁ : Matrix m m R)) (0 + b) (0 + c) (e₂ + (d - e₂)) := by
        rw [ha, zero_add, zero_add, add_sub_cancel]
      _ = E + U := (Matrix.fromBlocks_add e₁ 0 0 e₂ (U₁ : Matrix m m R) b c (d - e₂)).symm
  exact ⟨E, U, hE_idem, hU_unit, hM_eq⟩

/-- **Han--Nicholson theorem**: if `R` is a clean ring, then for every `n : ℕ`, the full matrix
ring `Matrix (Fin n) (Fin n) R` is clean. -/
theorem matrix_isCleanRing {R : Type*} [Ring R] [Ring.IsCleanRing R] (n : ℕ) :
    Ring.IsCleanRing (Matrix (Fin n) (Fin n) R) := by
  induction n with
  | zero => exact isCleanRing_of_subsingleton
  | succ n ih =>
    have h1 : Ring.IsCleanRing (Matrix (Fin 1) (Fin 1) R) :=
      (ringEquiv_isCleanRing_iff (matrixFinOneRingEquiv R)).mpr inferInstance
    have : Ring.IsCleanRing (Matrix (Fin n) (Fin n) R) := ih
    have : Ring.IsCleanRing (Matrix (Fin 1) (Fin 1) R) := h1
    have hsum : Ring.IsCleanRing (Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) R) :=
      matrix_sum_isCleanRing
    exact (ringEquiv_isCleanRing_iff (Matrix.reindexRingEquiv R finSumFinEquiv)).mp hsum

end HanNicholson

/-! ### 6. Semisimple, Semiperfect, and Artinian Rings Are Clean -/

section SemisimpleSemiperfectArtinian

/-- Every semisimple ring is clean (via unit-regularity and Camillo--Khurana). -/
theorem semisimpleRing_isCleanRing {R : Type*} [Ring R] [IsSemisimpleRing R] :
    Ring.IsCleanRing R :=
  have : PaperLib.Ring.IsUnitRegular R := PaperLib.IsSemisimpleRing.isUnitRegular R
  unitRegular_isCleanRing

/-- Every semiperfect ring is clean (Camillo--Yu): its Jacobson-radical quotient is semisimple
(hence clean) and idempotents lift modulo the Jacobson radical. -/
theorem semiperfectRing_isCleanRing {R : Type*} [Ring R] [TauCeti.IsSemiperfectRing R] :
    Ring.IsCleanRing R := by
  rw [jacobson_quotient_isCleanRing_iff (Ring.jacobson R) le_rfl]
  refine ⟨?_, TauCeti.IsSemiperfectRing.exists_isIdempotentElem_eq⟩
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) := TauCeti.IsSemiperfectRing.isSemisimpleRing
  exact semisimpleRing_isCleanRing

/-- Every left Artinian ring is clean (via semiperfectness). -/
theorem artinianRing_isCleanRing {R : Type*} [Ring R] [IsArtinianRing R] :
    Ring.IsCleanRing R :=
  have : TauCeti.IsSemiperfectRing R := TauCeti.IsSemiperfectRing.of_finite R R
  semiperfectRing_isCleanRing

end SemisimpleSemiperfectArtinian

/-! ### 7. Nicholson's Clean--Exchange--Idempotent Lifting Theorem -/

section NicholsonTheorem

/-- **Nicholson's theorem**: every clean ring `R` is an exchange ring, lifts individual idempotents
and finite nonempty complete orthogonal idempotent families modulo every two-sided ideal, and
satisfies the Jacobson-radical quotient characterization (clean quotient with idempotent lifting
modulo `Ring.jacobson R`). -/
theorem nicholson_clean_implies_exchange_idempotentLift {R : Type*} [Ring R]
    [Ring.IsCleanRing R] :
    Ring.IsExchangeRing R ∧
      (∀ (I : Ideal R) [I.IsTwoSided] (e : R ⧸ I), IsIdempotentElem e →
        ∃ f : R, IsIdempotentElem f ∧ Ideal.Quotient.mk I f = e) ∧
      (∀ (I : Ideal R) [I.IsTwoSided] (n : ℕ) (e : Fin (n + 1) → R ⧸ I),
        CompleteOrthogonalIdempotents e →
        ∃ f : Fin (n + 1) → R, CompleteOrthogonalIdempotents f ∧ Ideal.Quotient.mk I ∘ f = e) ∧
      (Ring.IsCleanRing (R ⧸ Ring.jacobson R) ∧
        ∀ e : R ⧸ Ring.jacobson R, IsIdempotentElem e →
          ∃ f : R, IsIdempotentElem f ∧ Ideal.Quotient.mk (Ring.jacobson R) f = e) := by
  have : Ring.IsExchangeRing R := isCleanRing_implies_isExchangeRing
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · intro I _ e he
    exact Ring.IsExchangeRing.exists_isIdempotentElem_mk_eq I he
  · intro I _ n e he
    exact Ring.IsExchangeRing.lift_completeOrthogonalIdempotents_quotient I he
      (Or.inl ⟨⟨0, Nat.succ_pos n⟩⟩)
  · exact (jacobson_quotient_isCleanRing_iff (Ring.jacobson R) le_rfl).mp inferInstance

end NicholsonTheorem

/-! ### 8. Concrete Clean and Non-Strongly-Clean Separations -/

section Separations

/-- Concrete separations for clean, local, Boolean, and matrix rings:
`ZMod 4` (local non-field), `ZMod 2` (Boolean field), `Matrix (Fin 2) (Fin 2) ℚ` (noncommutative
semisimple/unit-regular matrix ring), `Matrix (Fin 2) (Fin 2) (ZMod 4)` (noncommutative matrix
ring over a non-regular clean local ring), together with `¬ Ring.IsCleanRing ℤ` and an explicit
clean-but-not-strongly-clean `2 × 2` integer matrix. -/
theorem cleanRing_local_boolean_matrix_separations :
    Ring.IsCleanRing (ZMod 4) ∧
      Ring.IsCleanRing (ZMod 2) ∧
      Ring.IsCleanRing (Matrix (Fin 2) (Fin 2) ℚ) ∧
      Ring.IsCleanRing (Matrix (Fin 2) (Fin 2) (ZMod 4)) ∧
      ¬ Ring.IsCleanRing ℤ ∧
      ∃ M : Matrix (Fin 2) (Fin 2) ℤ,
        Ring.IsCleanElem M ∧ ¬ Ring.IsStronglyCleanElem M := by
  have hz4 : Ring.IsCleanRing (ZMod 4) := isStronglyCleanRing_implies_isCleanRing
  have hz2 : Ring.IsCleanRing (ZMod 2) := isStronglyCleanRing_implies_isCleanRing
  have hm2q : Ring.IsCleanRing (Matrix (Fin 2) (Fin 2) ℚ) :=
    have : PaperLib.Ring.IsUnitRegular (Matrix (Fin 2) (Fin 2) ℚ) :=
      PaperLib.Matrix.isUnitRegular_fin_two_rat
    unitRegular_isCleanRing
  have hm2z4 : Ring.IsCleanRing (Matrix (Fin 2) (Fin 2) (ZMod 4)) :=
    have : Ring.IsCleanRing (ZMod 4) := hz4
    matrix_isCleanRing 2
  exact ⟨hz4, hz2, hm2q, hm2z4, Int.not_isCleanRing,
    Matrix.exists_isCleanElem_and_not_isStronglyCleanElem_fin_two_int⟩

end Separations

end PaperLib.RingTheory.CleanRing
