/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.PDCode.Alternating
public import TauCeti.KnotTheory.PDCode.Jones.Skein

import PaperLib.KnotTheory.PDCode.Adequate
import PaperLib.KnotTheory.PDCode.RegularIsotopy
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.KnotTheory.BraidWord.PDCode
import TauCeti.KnotTheory.Markov.Closure
import TauCeti.KnotTheory.PDCode.ClaspInsertion.Basic
import TauCeti.KnotTheory.PDCode.CrossingInsertion
import TauCeti.KnotTheory.PDCode.Jones.Basic
import TauCeti.KnotTheory.PDCode.Kauffman
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Equivalence
import TauCeti.KnotTheory.PDCode.Planar
import TauCeti.KnotTheory.PDCode.Reidemeister.Circle
import TauCeti.KnotTheory.PDCode.Reidemeister.One.Basic
import TauCeti.KnotTheory.PDCode.Reidemeister.Three.Kauffman
import TauCeti.KnotTheory.PDCode.Reidemeister.Two.Basic
import TauCeti.KnotTheory.PDCode.Reidemeister.Two.Circles
import TauCeti.KnotTheory.PDCode.Trefoil
import TauCeti.KnotTheory.TemperleyLieb
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Kauffman Bracket State Sums, Jones Laurent Skein Theory, and Tait Crossing Minimality

This module develops the universal integer Kauffman bracket `⟨D⟩ ∈ ℤ[A, A⁻¹]`, the
writhe-normalized Jones Laurent polynomial `X(D) = (-A³)^{-w(D)} ⟨D⟩`, and the
Kauffman–Murasugi–Thistlethwaite span and Tait crossing-minimality theorems for planar diagram
codes in `namespace PaperLib.KnotTheory.QuandleKauffmanSurface`.

## Main definitions

* `PaperLib.KnotTheory.QuandleKauffmanSurface.kauffmanBracket`: the integer Kauffman bracket
  `⟨D⟩ ∈ ℤ[A, A⁻¹]` (with Laurent generator `T = A`) on unoriented `n`-crossing PD-codes.
* `PaperLib.KnotTheory.QuandleKauffmanSurface.normalizedJonesLaurent`: the writhe-normalized
  Kauffman bracket `X(D) = (-A³)^{-w(D)} ⟨D⟩ ∈ ℤ[A, A⁻¹]` on oriented `n`-crossing PD-codes.

## Main results

* **State sum, unoriented skein, and regular isotopy**:
  `kauffmanBracket_eq_stateSum` expresses `⟨D⟩` as the `2^n`-term sum over A/B smoothing states
  `s : Fin n → Bool` with weights `A^{#A(s) - #B(s)}` and loop factor `(-A² - A⁻²)^{|s| - 1}`;
  `kauffmanBracket_insertCrossing` proves the unoriented skein identity;
  `kauffmanBracket_reidemeisterOne_pos` and `kauffmanBracket_reidemeisterOne_neg` establish the
  writhe-twist laws `(-A³)^{±1}`; `kauffmanBracket_insertClasp`,
  `kauffmanBracket_insertCircleClasp`, `kauffmanBracket_adjoinTwoCircleClasp`,
  `kauffmanBracket_reidemeisterThree`, and `kauffmanBracket_regularEquiv` establish full regular
  isotopy invariance; and `kauffmanBracket_mirror` proves mirror duality `⟨D*⟩(A) = ⟨D⟩(A⁻¹)`.
* **Writhe-normalized Jones Laurent polynomial and `t = A^{-4}` specialization**:
  `normalizedJonesLaurent_eq_writhe_mul` and `eval₂_jonesPolynomial_eq_normalizedJonesLaurent`
  relate `X(D)` to the writhe-normalized bracket and the `t^{1/2} = A^{-2}` (`t = A^{-4}`)
  substitution of `D.jonesPolynomial`, alongside exact evaluations on the unknot, right-handed
  trefoil, and figure-eight knot.
* **Reidemeister invariance, oriented skein relation, and chirality**:
  `jonesLaurent_reidemeisterInv_skein` (and its component theorems) proves full Reidemeister I–III
  invariance of `X(D)`, the oriented skein relation
  `A⁴ X(D₊) - A⁻⁴ X(D₋) = (A⁻² - A²) X(D₀)`, mirror chirality `X(D*)(A) = X(D)(A⁻¹)`,
  non-amphicheirality of the right-handed trefoil, and amphicheirality of the figure-eight knot.
* **Kauffman–Murasugi–Thistlethwaite span and Tait's first conjecture**:
  `kauffmanMurasugi_alternatingSpan` (and its component theorems) establishes the exact span
  `4n` for connected reduced planar alternating diagrams, the adequate span formula
  `2n + 2(s_A(D) + s_B(D) - 2)`, Tait's first crossing-number conjecture (`n ≤ m` for any
  Reidemeister equivalent `D'` with at most one component), crossing minimality of the trefoil
  (`3 ≤ m`) and figure-eight knot (`4 ≤ m`), and sharpness witnesses showing failure when
  reducedness or planarity is dropped.

## References

* L. H. Kauffman, *State models and the Jones polynomial*, Topology 26 (1987), 395–407,
  doi:10.1016/0040-9383(87)90009-7.
* K. Murasugi, *Jones polynomials and classical conjectures in knot theory*, Topology 26 (1987),
  187–194, doi:10.1016/0040-9383(87)90058-9.
* M. B. Thistlethwaite, *A spanning tree expansion of the Jones polynomial*, Topology 26 (1987),
  297–309, doi:10.1016/0040-9383(87)90003-6.
* W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics 175,
  Springer-Verlag, New York (1997), ISBN 0-387-98254-X, doi:10.1007/978-1-4612-0691-0.
-/

public section

open TauCeti LaurentPolynomial
open scoped Finset LaurentPolynomial

namespace PaperLib.KnotTheory.QuandleKauffmanSurface

private noncomputable abbrev unitA : ℤ[T;T⁻¹]ˣ :=
  (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit

private theorem unitA_val : (unitA : ℤ[T;T⁻¹]) = T 1 :=
  IsUnit.unit_spec _

private theorem unitA_inv_val : ((unitA⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
  simpa [unitA] using val_isUnit_T_unit_inv_pow (R := ℤ) 1 1

private theorem unitA_inv_sq_val : ((unitA⁻¹ ^ 2 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-2) := by
  simpa [unitA] using val_isUnit_T_unit_inv_pow (R := ℤ) 1 2

private theorem jonesDelta_unitA :
    TemperleyLieb.jonesDelta unitA = -(T 2 + T (-2)) := by
  rw [TemperleyLieb.jonesDelta_def, unitA_val, unitA_inv_val, LaurentPolynomial.T_pow,
    LaurentPolynomial.T_pow]
  norm_num

private theorem stateWeight_unitA_eq {n : ℕ} (s : Fin n → Bool) :
    (PDCode.stateWeight s unitA : ℤ[T;T⁻¹]) =
      T ((#{i : Fin n | s i = true} : ℤ) - (#{i : Fin n | s i = false} : ℤ)) := by
  rw [PDCode.stateWeight_def, Units.coe_prod]
  have hterm (i : Fin n) :
      ((bif s i then unitA else unitA⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
        T (if s i = true then 1 else -1) := by
    cases s i <;> simp [unitA_inv_val]
  simp_rw [hterm, ← LaurentPolynomial.T_sum]
  congr 1
  rw [Finset.natCast_card_filter, Finset.natCast_card_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases s i <;> simp

private theorem neg_unitA_cube_zpow (k : ℤ) :
    (((-unitA ^ 3) ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      (-1 : ℤ[T;T⁻¹]) ^ k.natAbs * T (3 * k) := by
  have hbase : ((-unitA ^ 3 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = -T 3 := by
    rw [Units.val_neg, Units.val_pow_eq_pow_val, unitA_val, LaurentPolynomial.T_pow]
    norm_num
  have hbase_inv : (((-unitA ^ 3)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = -T (-3) := by
    rw [inv_neg, Units.val_neg, Units.inv_pow_eq_pow_inv, unitA_inv_val, LaurentPolynomial.T_pow]
    norm_num
  induction k using Int.induction_on with
  | zero =>
      rw [zpow_zero, Units.val_one, Int.natAbs_zero, pow_zero, one_mul, mul_zero,
        LaurentPolynomial.T_zero]
  | succ m ih =>
      rw [zpow_add_one, Units.val_mul, ih, hbase, show ((m : ℤ) + 1).natAbs = m + 1 by omega,
        Int.natAbs_natCast, pow_succ]
      have hT : (T (3 * (m : ℤ)) : ℤ[T;T⁻¹]) * T 3 = T (3 * ((m : ℤ) + 1)) := by
        rw [← LaurentPolynomial.T_add]
        exact congrArg T (by ring)
      calc
        ((-1 : ℤ[T;T⁻¹]) ^ m * T (3 * (m : ℤ))) * (-T 3)
            = ((-1 : ℤ[T;T⁻¹]) ^ m * (-1)) * (T (3 * (m : ℤ)) * T 3) := by ring
        _ = (-1 : ℤ[T;T⁻¹]) ^ m * (-1) * T (3 * ((m : ℤ) + 1)) := by rw [hT]
  | pred m ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, ih, hbase_inv, ← sub_eq_add_neg,
        show (-(m : ℤ) - 1).natAbs = m + 1 by omega, show (-(m : ℤ)).natAbs = m by omega, pow_succ]
      have hT : (T (3 * -(m : ℤ)) : ℤ[T;T⁻¹]) * T (-3) = T (3 * (-(m : ℤ) - 1)) := by
        rw [← LaurentPolynomial.T_add]
        exact congrArg T (by ring)
      calc
        ((-1 : ℤ[T;T⁻¹]) ^ m * T (3 * -(m : ℤ))) * (-T (-3))
            = ((-1 : ℤ[T;T⁻¹]) ^ m * (-1)) * (T (3 * -(m : ℤ)) * T (-3)) := by ring
        _ = (-1 : ℤ[T;T⁻¹]) ^ m * (-1) * T (3 * (-(m : ℤ) - 1)) := by rw [hT]

/-! ### 1. Kauffman Bracket State Sum, Unoriented Skein Relation, and Regular Isotopy -/

/-- The integer Kauffman bracket `⟨D⟩ ∈ ℤ[A, A⁻¹]` (with Laurent indeterminate `T = A`) of an
unoriented `n`-crossing planar-diagram code `D`. -/
noncomputable def kauffmanBracket {n : ℕ} (D : PDCode n) : ℤ[T;T⁻¹] :=
  D.intKauffmanBracket

/-- Defining equation for `PaperLib.KnotTheory.QuandleKauffmanSurface.kauffmanBracket`. -/
theorem kauffmanBracket_def {n : ℕ} (D : PDCode n) :
    kauffmanBracket D = D.intKauffmanBracket :=
  (rfl)

/-- **Explicit `2^n` state-sum formula for the Kauffman bracket**:
`⟨D⟩ = ∑_s A^{#A(s) - #B(s)} (-A² - A⁻²)^{|s| - 1}` over all `2^n` A/B smoothing states. -/
theorem kauffmanBracket_eq_stateSum {n : ℕ} (D : PDCode n) :
    kauffmanBracket D =
      ∑ s : Fin n → Bool,
        T ((#{i : Fin n | s i = true} : ℤ) - (#{i : Fin n | s i = false} : ℤ)) *
          (-(T 2 + T (-2))) ^ (D.stateLoopCount s - 1) := by
  rw [kauffmanBracket_def, PDCode.intKauffmanBracket_def, PDCode.kauffmanBracket_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [stateWeight_unitA_eq, jonesDelta_unitA]

/-- **Unoriented skein identity of the Kauffman bracket**: inserting a crossing between distinct
arcs splits into `A` times the A-smoothing reconnection plus `A⁻¹` times the B-smoothing
reconnection. -/
theorem kauffmanBracket_insertCrossing {n : ℕ} (D : PDCode n) (p q : Fin (4 * n)) (b : Bool)
    (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) :
    kauffmanBracket (D.insertCrossing p q b) =
      T 1 * kauffmanBracket (D.reconnect p (bif b then q else D.edgePair.val q)) +
        T (-1) * kauffmanBracket (D.reconnect p (bif b then D.edgePair.val q else q)) := by
  rw [kauffmanBracket_def, kauffmanBracket_def, kauffmanBracket_def,
    PDCode.intKauffmanBracket_def, PDCode.intKauffmanBracket_def, PDCode.intKauffmanBracket_def]
  simpa only [unitA_val, unitA_inv_val] using
    PDCode.kauffmanBracket_insertCrossing (D := D) (p := p) (q := q) (b := b) hqp hqe unitA

/-- Unoriented skein identity when the first strand crosses over (`b = false`). -/
theorem kauffmanBracket_insertCrossing_false {n : ℕ} (D : PDCode n) (p q : Fin (4 * n))
    (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) :
    kauffmanBracket (D.insertCrossing p q false) =
      T 1 * kauffmanBracket (D.reconnect p (D.edgePair.val q)) +
        T (-1) * kauffmanBracket (D.reconnect p q) := by
  simpa using kauffmanBracket_insertCrossing D p q false hqp hqe

/-- Unoriented skein identity when the second strand crosses over (`b = true`). -/
theorem kauffmanBracket_insertCrossing_true {n : ℕ} (D : PDCode n) (p q : Fin (4 * n))
    (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) :
    kauffmanBracket (D.insertCrossing p q true) =
      T 1 * kauffmanBracket (D.reconnect p q) +
        T (-1) * kauffmanBracket (D.reconnect p (D.edgePair.val q)) := by
  simpa using kauffmanBracket_insertCrossing D p q true hqp hqe

/-- Eliminating the alternate smoothing between the two crossing senses gives
`A ⟨D₊⟩ - A⁻¹ ⟨D₋⟩ = (A² - A⁻²) ⟨D_reconnect⟩`. -/
theorem kauffmanBracket_insertCrossing_sub {n : ℕ} (D : PDCode n) (p q : Fin (4 * n))
    (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) :
    T 1 * kauffmanBracket (D.insertCrossing p q true) -
        T (-1) * kauffmanBracket (D.insertCrossing p q false) =
      (T 2 - T (-2)) * kauffmanBracket (D.reconnect p q) := by
  rw [kauffmanBracket_insertCrossing_true D p q hqp hqe,
    kauffmanBracket_insertCrossing_false D p q hqp hqe]
  have h2 : (T 1 : ℤ[T;T⁻¹]) * T 1 = T 2 := by rw [← LaurentPolynomial.T_add]; norm_num
  have hn2 : (T (-1) : ℤ[T;T⁻¹]) * T (-1) = T (-2) := by rw [← LaurentPolynomial.T_add]; norm_num
  linear_combination
    kauffmanBracket (D.reconnect p q) * h2 - kauffmanBracket (D.reconnect p q) * hn2

/-- **First Reidemeister writhe-twist law (general)**: adding a kink with over-pair indicator `b`
multiplies `⟨D⟩` by `-A³` when `b = true` and by `-A⁻³` when `b = false`. -/
theorem kauffmanBracket_reidemeisterOne {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) (b : Bool) :
    kauffmanBracket (D.reidemeisterOne h b) =
      (bif b then -T 3 else -T (-3)) * kauffmanBracket D := by
  rw [kauffmanBracket_def, kauffmanBracket_def, PDCode.intKauffmanBracket_def,
    PDCode.intKauffmanBracket_def, PDCode.kauffmanBracket_reidemeisterOne]
  cases b <;> simp [unitA_inv_val, LaurentPolynomial.T_pow]

/-- **First Reidemeister writhe-twist law (positive kink)**:
`⟨R₁⁺ D⟩ = (-A³) ⟨D⟩`. -/
@[simp, grind =]
theorem kauffmanBracket_reidemeisterOne_pos {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) :
    kauffmanBracket (D.reidemeisterOne h true) = (-T 3) * kauffmanBracket D :=
  kauffmanBracket_reidemeisterOne D h true

/-- **First Reidemeister writhe-twist law (negative kink)**:
`⟨R₁⁻ D⟩ = (-A⁻³) ⟨D⟩`. -/
@[simp, grind =]
theorem kauffmanBracket_reidemeisterOne_neg {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) :
    kauffmanBracket (D.reidemeisterOne h false) = (-T (-3)) * kauffmanBracket D :=
  kauffmanBracket_reidemeisterOne D h false

/-- First Reidemeister writhe-twist law on an isolated circle. -/
theorem kauffmanBracket_adjoinKink {n : ℕ} (D : PDCode n) (b : Bool) :
    kauffmanBracket (D.adjoinKink b) =
      (bif b then -T 3 else -T (-3)) * kauffmanBracket D.adjoinCircle := by
  rw [kauffmanBracket_def, kauffmanBracket_def, PDCode.intKauffmanBracket_def,
    PDCode.intKauffmanBracket_def, PDCode.kauffmanBracket_adjoinKink]
  cases b <;> simp [unitA_inv_val, LaurentPolynomial.T_pow]

/-- **Second Reidemeister invariance (two-arc clasp insertion)**: inserting a Reidemeister II
clasp between two distinct arcs leaves `⟨D⟩` unchanged. -/
@[simp, grind =]
theorem kauffmanBracket_insertClasp {n : ℕ} (D : PDCode n) (p q : Fin (4 * n)) (b : Bool)
    (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) :
    kauffmanBracket (D.insertClasp p q b hqp hqe) = kauffmanBracket D := by
  rw [kauffmanBracket_def, kauffmanBracket_def, PDCode.intKauffmanBracket_def,
    PDCode.intKauffmanBracket_def, PDCode.kauffmanBracket_insertClasp]

/-- **Second Reidemeister invariance (circle-and-arc clasp)**: pushing a crossing-free circle
across an arc leaves `⟨D ⊔ ○⟩` unchanged. -/
@[simp, grind =]
theorem kauffmanBracket_insertCircleClasp {n : ℕ} (D : PDCode n) (p : Fin (4 * n)) (b : Bool) :
    kauffmanBracket (D.insertCircleClasp p b) = kauffmanBracket D.adjoinCircle := by
  rw [kauffmanBracket_def, kauffmanBracket_def, PDCode.intKauffmanBracket_def,
    PDCode.intKauffmanBracket_def, PDCode.kauffmanBracket_insertCircleClasp]

/-- **Second Reidemeister invariance (two-circle clasp)**: forming a cancelling clasp between two
crossing-free circles leaves `⟨D ⊔ ○ ⊔ ○⟩` unchanged. -/
@[simp, grind =]
theorem kauffmanBracket_adjoinTwoCircleClasp {n : ℕ} (D : PDCode n) (b : Bool) :
    kauffmanBracket (D.adjoinTwoCircleClasp b) = kauffmanBracket D.adjoinCircle.adjoinCircle := by
  rw [kauffmanBracket_def, kauffmanBracket_def, PDCode.intKauffmanBracket_def,
    PDCode.intKauffmanBracket_def, PDCode.kauffmanBracket_adjoinTwoCircleClasp]

/-- **Third Reidemeister invariance**: sliding a strand across a crossing triangle leaves `⟨D⟩`
unchanged. -/
@[simp, grind =]
theorem kauffmanBracket_reidemeisterThree {n : ℕ} (D : PDCode n) (c : Fin 3 ↪ Fin n)
    (ht : D.HasReidemeisterThreeTriangle c) :
    kauffmanBracket (D.reidemeisterThree c) = kauffmanBracket D := by
  rw [kauffmanBracket_def, kauffmanBracket_def, PDCode.intKauffmanBracket_def,
    PDCode.intKauffmanBracket_def,
    PDCode.kauffmanBracket_reidemeisterThree (D := D) (c := c) ht unitA]

/-- Relabelling half-edges and crossings preserves `kauffmanBracket`. -/
@[simp, grind =]
theorem kauffmanBracket_relabel {n m : ℕ} (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) :
    kauffmanBracket (D.relabel half cross) = kauffmanBracket D := by
  rw [kauffmanBracket_def, kauffmanBracket_def, PDCode.intKauffmanBracket_relabel]

/-- Rotating the starting slot of a crossing preserves `kauffmanBracket`. -/
@[simp, grind =]
theorem kauffmanBracket_rotateCrossing {n : ℕ} (D : PDCode n) (i : Fin n) :
    kauffmanBracket (D.rotateCrossing i) = kauffmanBracket D := by
  rw [kauffmanBracket_def, kauffmanBracket_def, PDCode.intKauffmanBracket_rotateCrossing]

/-- **Full regular-isotopy invariance of `kauffmanBracket`**: regularly isotopic unoriented
PD-codes have identical Kauffman brackets. -/
theorem kauffmanBracket_regularEquiv {n m : ℕ} {D : PDCode n} {D' : PDCode m}
    (h : PDCode.RegularEquiv D D') : kauffmanBracket D = kauffmanBracket D' := by
  rw [kauffmanBracket_def, kauffmanBracket_def, PDCode.intKauffmanBracket_def,
    PDCode.intKauffmanBracket_def, h.kauffmanBracket_eq unitA]

/-- Unoriented Reidemeister equivalence preserves `kauffmanBracket` up to a power `(-A³)^k`. -/
theorem kauffmanBracket_reidemeisterEquiv {n m : ℕ} {D : PDCode n} {D' : PDCode m}
    (h : PDCode.ReidemeisterEquiv D D') :
    ∃ k : ℤ, kauffmanBracket D' = (-1 : ℤ[T;T⁻¹]) ^ k.natAbs * T (3 * k) * kauffmanBracket D := by
  obtain ⟨k, hk⟩ := h.exists_kauffmanBracket_eq
  refine ⟨k, ?_⟩
  rw [kauffmanBracket_def, kauffmanBracket_def, PDCode.intKauffmanBracket_def,
    PDCode.intKauffmanBracket_def, hk unitA, neg_unitA_cube_zpow]

/-- **Mirror symmetry of the Kauffman bracket**: `⟨D*⟩(A) = ⟨D⟩(A⁻¹)`. -/
@[simp, grind =]
theorem kauffmanBracket_mirror {n : ℕ} (D : PDCode n) :
    kauffmanBracket D.mirror = LaurentPolynomial.invert (kauffmanBracket D) := by
  rw [kauffmanBracket_def, kauffmanBracket_def, PDCode.intKauffmanBracket_mirror]

/-- Adjoining a crossing-free circle to a nonempty diagram multiplies `⟨D⟩` by `-A² - A⁻²`. -/
@[simp, grind =]
theorem kauffmanBracket_adjoinCircle {n : ℕ} (D : PDCode n) (hc : 0 < D.componentCount) :
    kauffmanBracket D.adjoinCircle = -(T 2 + T (-2)) * kauffmanBracket D := by
  rw [kauffmanBracket_def, kauffmanBracket_def, PDCode.intKauffmanBracket_def,
    PDCode.intKauffmanBracket_def, PDCode.kauffmanBracket_adjoinCircle D hc unitA, jonesDelta_unitA]

/-- A crossing-free `c`-component unlink has Kauffman bracket `(-A² - A⁻²)^{c - 1}`. -/
theorem kauffmanBracket_eq_loop_pow (D : PDCode 0) :
    kauffmanBracket D = (-(T 2 + T (-2))) ^ (D.crossinglessComponentCount - 1) := by
  rw [kauffmanBracket_def, PDCode.intKauffmanBracket_def, PDCode.kauffmanBracket_eq_jonesDelta_pow,
    jonesDelta_unitA]

/-- The unknot has Kauffman bracket `1`. -/
@[simp, grind =]
theorem kauffmanBracket_unknot (o : Bool) :
    kauffmanBracket (OrientedPDCode.unknot o).toPDCode = 1 := by
  rw [kauffmanBracket_eq_loop_pow, ← (OrientedPDCode.unknot o).card_crossinglessComponents,
    OrientedPDCode.crossinglessComponents_unknot]
  simp

/-- The positive `1`-crossing kink has Kauffman bracket `-A³`. -/
@[simp, grind =]
theorem kauffmanBracket_kink : kauffmanBracket PDCode.kink = -T 3 := by
  rw [kauffmanBracket_def, PDCode.intKauffmanBracket_def, PDCode.kauffmanBracket_kink, unitA_val,
    LaurentPolynomial.T_pow]
  norm_num

/-- The standard `3`-crossing right-handed trefoil diagram has Kauffman bracket
`-A⁵ - A⁻³ + A⁻⁷`. -/
@[simp, grind =]
theorem kauffmanBracket_rightHandedTrefoil :
    kauffmanBracket rightHandedTrefoilPDCode.toPDCode = -T 5 - T (-3) + T (-7) := by
  rw [kauffmanBracket_def, PDCode.intKauffmanBracket_def, kauffmanBracket_rightHandedTrefoilPDCode,
    unitA_val, unitA_inv_val, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow,
    LaurentPolynomial.T_pow]
  norm_num

private def permPowList {α : Type*} (σ : Equiv.Perm α) : ℕ → α → List α
  | 0, _ => []
  | k + 1, x => x :: permPowList σ k (σ x)

private lemma mem_permPowList_iff {α : Type*} (σ : Equiv.Perm α) (k : ℕ) (x y : α) :
    y ∈ permPowList σ k x ↔ ∃ j < k, (σ ^ j) x = y := by
  induction k generalizing x with
  | zero => simp [permPowList]
  | succ k ih =>
      simp only [permPowList, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨j, hj, h⟩)
        · exact ⟨0, Nat.zero_lt_succ k, rfl⟩
        · exact ⟨j + 1, Nat.succ_lt_succ hj, by simpa [pow_succ] using h⟩
      · rintro ⟨_ | j, hj, h⟩
        · exact Or.inl h.symm
        · exact Or.inr ⟨j, Nat.lt_of_succ_lt_succ hj, by simpa [pow_succ] using h⟩

private lemma foldl_min_le_init {α : Type*} [LinearOrder α] (l : List α) (a : α) :
    l.foldl min a ≤ a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons b l ih => exact (ih (min a b)).trans (min_le_left a b)

private lemma foldl_min_le_of_mem {α : Type*} [LinearOrder α] (l : List α) (a : α) {x : α}
    (hx : x ∈ l) : l.foldl min a ≤ x := by
  induction l generalizing a with
  | nil => cases hx
  | cons b l ih =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (foldl_min_le_init l (min a x)).trans (min_le_right a x)
      · exact ih (min a b) hx

private lemma foldl_min_mem {α : Type*} [LinearOrder α] (l : List α) (a : α) :
    l.foldl min a = a ∨ l.foldl min a ∈ l := by
  induction l generalizing a with
  | nil => exact Or.inl rfl
  | cons b l ih =>
      rcases ih (min a b) with h | h
      · rcases min_choice a b with hmin | hmin
        · exact Or.inl (h.trans hmin)
        · exact Or.inr (by rw [List.foldl_cons, h, hmin]; exact List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem b h)

private def finOrbitRep {m : ℕ} (σ : Equiv.Perm (Fin m)) (x : Fin m) : Fin m :=
  (permPowList σ m x).foldl min x

private lemma sameCycle_iff_mem_permPowList {m : ℕ} (σ : Equiv.Perm (Fin m)) (x y : Fin m) :
    σ.SameCycle x y ↔ y ∈ permPowList σ m x := by
  rw [mem_permPowList_iff]
  have hp : ∃ p : ℕ, 0 < p ∧ p ≤ m ∧ (σ ^ p) x = x := by
    let f : Fin (m + 1) → Fin m := fun i ↦ (σ ^ (i : ℕ)) x
    obtain ⟨i₁, i₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine ⟨(i₂ : ℕ) - (i₁ : ℕ), Nat.sub_pos_of_lt hlt, by omega, ?_⟩
      refine (σ ^ (i₁ : ℕ)).injective ?_
      change (σ ^ (i₁ : ℕ)) ((σ ^ ((i₂ : ℕ) - (i₁ : ℕ))) x) = (σ ^ (i₁ : ℕ)) x
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      exact heq.symm
    · refine ⟨(i₁ : ℕ) - (i₂ : ℕ), Nat.sub_pos_of_lt hlt, by omega, ?_⟩
      refine (σ ^ (i₂ : ℕ)).injective ?_
      change (σ ^ (i₂ : ℕ)) ((σ ^ ((i₁ : ℕ) - (i₂ : ℕ))) x) = (σ ^ (i₂ : ℕ)) x
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      exact heq
  obtain ⟨p, hp0, hpm, hpx⟩ := hp
  have hpow_mul (q : ℕ) : (σ ^ (p * q)) x = x := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hpx, ih]
  have hmod (k : ℕ) : (σ ^ k) x = (σ ^ (k % p)) x := by
    conv_lhs => rw [← Nat.div_add_mod k p]
    rw [add_comm, pow_add, Equiv.Perm.mul_apply, hpow_mul]
  constructor
  · rintro ⟨i, rfl⟩
    have hi : ∃ k : ℕ, (σ ^ i) x = (σ ^ k) x := by
      let N := i.natAbs
      have hN : i.natAbs ≤ N * p := Nat.le_mul_of_pos_right N hp0
      have hnonneg : 0 ≤ i + ((N * p : ℕ) : ℤ) := by
        have hNi : (i.natAbs : ℤ) ≤ (N * p : ℕ) := Int.ofNat_le.mpr hN
        have hli : -(i.natAbs : ℤ) ≤ i := by rw [Int.natCast_natAbs]; exact neg_abs_le i
        omega
      refine ⟨(i + ((N * p : ℕ) : ℤ)).toNat, ?_⟩
      have hz := hpow_mul N
      rw [mul_comm p N] at hz
      calc
        (σ ^ i) x = (σ ^ i) ((σ ^ (N * p)) x) := by rw [hz]
        _ = (σ ^ (i + ((N * p : ℕ) : ℤ))) x := by
            rw [← zpow_natCast σ (N * p), ← Equiv.Perm.mul_apply, ← zpow_add]
        _ = (σ ^ (i + ((N * p : ℕ) : ℤ)).toNat) x := by
            rw [← zpow_natCast σ, Int.toNat_of_nonneg hnonneg]
    obtain ⟨k, hk⟩ := hi
    refine ⟨k % p, lt_of_lt_of_le (Nat.mod_lt k hp0) hpm, ?_⟩
    rw [← hmod, ← hk]
  · rintro ⟨j, _, rfl⟩
    exact ⟨j, by rw [zpow_natCast]⟩

private lemma finOrbitRep_sameCycle {m : ℕ} (σ : Equiv.Perm (Fin m)) (x : Fin m) :
    σ.SameCycle x (finOrbitRep σ x) := by
  rw [sameCycle_iff_mem_permPowList]
  rcases foldl_min_mem (permPowList σ m x) x with h | h
  · change (permPowList σ m x).foldl min x ∈ permPowList σ m x
    rw [h, mem_permPowList_iff]
    exact ⟨0, x.pos, rfl⟩
  · exact h

private lemma finOrbitRep_congr {m : ℕ} {σ : Equiv.Perm (Fin m)} {x y : Fin m}
    (h : σ.SameCycle x y) : finOrbitRep σ x = finOrbitRep σ y := by
  have hx : finOrbitRep σ y ≤ finOrbitRep σ x := by
    apply foldl_min_le_of_mem
    rw [← sameCycle_iff_mem_permPowList]
    exact h.symm.trans (finOrbitRep_sameCycle σ x)
  have hy : finOrbitRep σ x ≤ finOrbitRep σ y := by
    apply foldl_min_le_of_mem
    rw [← sameCycle_iff_mem_permPowList]
    exact h.trans (finOrbitRep_sameCycle σ y)
  exact le_antisymm hy hx

private lemma finOrbitRep_eq_iff {m : ℕ} (σ : Equiv.Perm (Fin m)) (x y : Fin m) :
    finOrbitRep σ x = finOrbitRep σ y ↔ σ.SameCycle x y :=
  ⟨fun h ↦ (finOrbitRep_sameCycle σ x).trans (h ▸ (finOrbitRep_sameCycle σ y).symm),
   fun h ↦ finOrbitRep_congr h⟩

private lemma orbitCount_eq_dedup_length {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    orbitCount σ = ((List.finRange m).map (finOrbitRep σ)).dedup.length := by
  classical
  let L : List (Fin m) := ((List.finRange m).map (finOrbitRep σ)).dedup
  let e : Quotient (Equiv.Perm.SameCycle.setoid σ) ≃ { r : Fin m // r ∈ L.toFinset } :=
    { toFun := Quotient.lift (fun x ↦ ⟨finOrbitRep σ x, List.mem_toFinset.mpr
        (List.mem_dedup.mpr (List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩))⟩)
        (fun x y h ↦ Subtype.ext (finOrbitRep_congr h))
      invFun := fun r ↦ Quotient.mk _ r.1
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦
        Quotient.sound (finOrbitRep_sameCycle σ x).symm
      right_inv := fun r ↦ by
        obtain ⟨x, _, hx⟩ := List.mem_map.mp (List.mem_dedup.mp (List.mem_toFinset.mp r.2))
        refine Subtype.ext ?_
        change finOrbitRep σ r.1 = r.1
        rw [← hx, finOrbitRep_congr (finOrbitRep_sameCycle σ x).symm] }
  rw [orbitCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact L.toFinset_card_of_nodup (List.nodup_dedup _)

private abbrev fig8WordWith (ε₀ ε₁ ε₂ ε₃ : ℤˣ) : BraidWord 3 :=
  [(0, ε₀), (1, ε₁), (0, ε₂), (1, ε₃)]

private abbrev fig8Word : BraidWord 3 := fig8WordWith 1 (-1) 1 (-1)

private abbrev fig8MirrorWord : BraidWord 3 := fig8WordWith (-1) 1 (-1) 1

/-- Oriented PD-code of the 4-crossing figure-eight knot `4₁`, constructed as the closure of the
3-strand braid word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`. -/
def figureEightKnotPDCode : OrientedPDCode 4 :=
  BraidWord.closure (n := 3) [(0, 1), (1, -1), (0, 1), (1, -1)]

private lemma figureEightKnotPDCode_def :
    figureEightKnotPDCode = fig8Word.closure := rfl

private lemma fig8_crossingsAt_vals (ε₀ ε₁ ε₂ ε₃ : ℤˣ) :
    (fig8WordWith ε₀ ε₁ ε₂ ε₃).crossingsAt 0 = [0, 2] ∧
      (fig8WordWith ε₀ ε₁ ε₂ ε₃).crossingsAt 1 = [0, 1, 2, 3] ∧
      (fig8WordWith ε₀ ε₁ ε₂ ε₃).crossingsAt 2 = [1, 3] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [BraidWord.crossingsAt_cons, BraidWord.crossingsAt_cons, BraidWord.crossingsAt_cons,
       BraidWord.crossingsAt_cons, BraidWord.crossingsAt_nil]; simp [Fin.ext_iff])

private lemma fig8_crossingless_with (ε₀ ε₁ ε₂ ε₃ : ℤˣ) :
    (fig8WordWith ε₀ ε₁ ε₂ ε₃).closure.crossinglessComponentCount = 0 := by
  obtain ⟨h0, h1, h2⟩ := fig8_crossingsAt_vals ε₀ ε₁ ε₂ ε₃
  rw [BraidWord.crossinglessComponentCount_closure, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro p _; fin_cases p <;> simp [h0, h1, h2]

private lemma fig8_crossingless : figureEightKnotPDCode.crossinglessComponentCount = 0 :=
  fig8_crossingless_with 1 (-1) 1 (-1)

private lemma fig8_halfEdge : figureEightKnotPDCode.halfEdge = 1 :=
  figureEightKnotPDCode_def ▸ fig8Word.halfEdge_closure

private lemma fig8_overPair (j : Fin 4) :
    figureEightKnotPDCode.overPair j = decide (j.val % 2 = 0) := by
  rw [figureEightKnotPDCode_def, BraidWord.overPair_closure]
  fin_cases j <;> decide

private def fig8MatchingMap : Fin 4 × Fin 4 → Fin 4 × Fin 4 := fun p ↦
  if p.1 = 0 then
    if p.2 = 0 then (3, 2) else if p.2 = 1 then (1, 3) else if p.2 = 2 then (2, 3) else (2, 2)
  else if p.1 = 1 then
    if p.2 = 0 then (3, 1) else if p.2 = 1 then (3, 0) else if p.2 = 2 then (2, 0) else (0, 1)
  else if p.1 = 2 then
    if p.2 = 0 then (1, 2) else if p.2 = 1 then (3, 3) else if p.2 = 2 then (0, 3) else (0, 2)
  else
    if p.2 = 0 then (1, 1) else if p.2 = 1 then (1, 0) else if p.2 = 2 then (0, 0) else (2, 1)

private def fig8MatchingPerm : Equiv.Perm (Fin 4 × Fin 4) :=
  ⟨fig8MatchingMap, fig8MatchingMap, by decide, by decide⟩

private lemma fig8_edgePair_with (ε₀ ε₁ ε₂ ε₃ : ℤˣ) :
    (fig8WordWith ε₀ ε₁ ε₂ ε₃).closure.edgePair =
      PerfectMatching.congr (PDCode.crossingSlotEquiv 4)
        (PerfectMatching.mk fig8MatchingPerm (by decide) (by decide)) := by
  let w := fig8WordWith ε₀ ε₁ ε₂ ε₃
  obtain ⟨hcr0, hcr1, hcr2⟩ := fig8_crossingsAt_vals ε₀ ε₁ ε₂ ε₃
  refine w.edgePair_closure_eq_of_outgoingSlot fun j p hj ↦ ?_
  have hlhs := w.edgePair_closure_outgoingSlot hj
  simp only [BraidWord.crossing_closure] at hlhs; rw [hlhs]
  change (PDCode.crossingSlotEquiv 4)
      ((w.nextCrossing p) j, w.incomingSlot ((w.nextCrossing p) j) p) =
    (PerfectMatching.congr (PDCode.crossingSlotEquiv 4)
      (PerfectMatching.mk fig8MatchingPerm (by decide) (by decide))).val
      ((PDCode.crossingSlotEquiv 4) (j, w.outgoingSlot j p))
  rw [PerfectMatching.congr_val_apply, Equiv.symm_apply_apply, PerfectMatching.val_mk]
  have hs0 (k : Fin 4) (hk : w[k.1].1 = 0) : BraidGroup.strand w[k.1].1 = 0 :=
    Fin.ext (by simp [hk])
  have hs1 (k : Fin 4) (hk : w[k.1].1 = 1) : BraidGroup.strand w[k.1].1 = 1 :=
    Fin.ext (by simp [hk])
  have hss0 (k : Fin 4) (hk : w[k.1].1 = 0) : BraidGroup.strandSucc w[k.1].1 = 1 :=
    Fin.ext (by simp [hk])
  have hss1 (k : Fin 4) (hk : w[k.1].1 = 1) : BraidGroup.strandSucc w[k.1].1 = 2 :=
    Fin.ext (by simp [hk])
  have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
    match j with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
    | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
    | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr rfl))
  rcases w.mem_crossingsAt.mp hj with rfl | rfl
  · rw [w.outgoingSlot_strand]
    rcases hj_cases with rfl | rfl | rfl | rfl
    · have hn : w.nextCrossing 0 0 = 2 := by
        rw [BraidWord.nextCrossing_def, hcr0]
        exact (by decide : ([0, 2] : List (Fin 4)).formPerm 0 = 2)
      rw [hs0 0 rfl, hn, ← hs0 2 rfl, w.incomingSlot_strand]; rfl
    · have hn : w.nextCrossing 1 1 = 2 := by
        rw [BraidWord.nextCrossing_def, hcr1]
        exact (by decide : ([0, 1, 2, 3] : List (Fin 4)).formPerm 1 = 2)
      rw [hs1 1 rfl, hn, ← hss0 2 rfl, w.incomingSlot_strandSucc]; rfl
    · have hn : w.nextCrossing 0 2 = 0 := by
        rw [BraidWord.nextCrossing_def, hcr0]
        exact (by decide : ([0, 2] : List (Fin 4)).formPerm 2 = 0)
      rw [hs0 2 rfl, hn, ← hs0 0 rfl, w.incomingSlot_strand]; rfl
    · have hn : w.nextCrossing 1 3 = 0 := by
        rw [BraidWord.nextCrossing_def, hcr1]
        exact (by decide : ([0, 1, 2, 3] : List (Fin 4)).formPerm 3 = 0)
      rw [hs1 3 rfl, hn, ← hss0 0 rfl, w.incomingSlot_strandSucc]; rfl
  · rw [w.outgoingSlot_strandSucc]
    rcases hj_cases with rfl | rfl | rfl | rfl
    · have hn : w.nextCrossing 1 0 = 1 := by
        rw [BraidWord.nextCrossing_def, hcr1]
        exact (by decide : ([0, 1, 2, 3] : List (Fin 4)).formPerm 0 = 1)
      rw [hss0 0 rfl, hn, ← hs1 1 rfl, w.incomingSlot_strand]; rfl
    · have hn : w.nextCrossing 2 1 = 3 := by
        rw [BraidWord.nextCrossing_def, hcr2]
        exact (by decide : ([1, 3] : List (Fin 4)).formPerm 1 = 3)
      rw [hss1 1 rfl, hn, ← hss1 3 rfl, w.incomingSlot_strandSucc]; rfl
    · have hn : w.nextCrossing 1 2 = 3 := by
        rw [BraidWord.nextCrossing_def, hcr1]
        exact (by decide : ([0, 1, 2, 3] : List (Fin 4)).formPerm 2 = 3)
      rw [hss0 2 rfl, hn, ← hs1 3 rfl, w.incomingSlot_strand]; rfl
    · have hn : w.nextCrossing 2 3 = 1 := by
        rw [BraidWord.nextCrossing_def, hcr2]
        exact (by decide : ([1, 3] : List (Fin 4)).formPerm 3 = 1)
      rw [hss1 3 rfl, hn, ← hss1 1 rfl, w.incomingSlot_strandSucc]; rfl

private lemma fig8_edgePair_apply (c s : Fin 4) :
    figureEightKnotPDCode.edgePair.val (PDCode.crossingSlotEquiv 4 (c, s)) =
      PDCode.crossingSlotEquiv 4 (fig8MatchingPerm (c, s)) := by
  rw [figureEightKnotPDCode_def, fig8_edgePair_with, PerfectMatching.congr_val_apply,
    Equiv.symm_apply_apply, PerfectMatching.val_mk]

private lemma fig8_crossing (c s : Fin 4) :
    figureEightKnotPDCode.crossing c s = PDCode.crossingSlotEquiv 4 (c, s) :=
  fig8Word.crossing_closure c s

private lemma fig8MirrorWord_closure_eq_mirror :
    fig8MirrorWord.closure = figureEightKnotPDCode.mirror := by
  refine OrientedPDCode.ext ?_ ?_ ?_
  · refine PDCode.ext ?_ ?_ ?_ ?_
    · rw [OrientedPDCode.mirror_toPDCode, PDCode.mirror_halfEdge, BraidWord.halfEdge_closure,
        figureEightKnotPDCode_def, BraidWord.halfEdge_closure]
    · rw [OrientedPDCode.mirror_toPDCode, PDCode.mirror_edgePair, fig8_edgePair_with,
        figureEightKnotPDCode_def, fig8_edgePair_with]
    · rw [OrientedPDCode.mirror_toPDCode, PDCode.mirror_crossinglessComponentCount,
        fig8_crossingless_with, fig8_crossingless]
    · funext j
      rw [OrientedPDCode.mirror_toPDCode, PDCode.mirror_overPair, BraidWord.overPair_closure,
        figureEightKnotPDCode_def, BraidWord.overPair_closure]
      fin_cases j <;> decide
  · funext h
    obtain ⟨⟨j, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 4).surjective h
    change fig8MirrorWord.closure.orientation
        (PDCode.crossingSlotEquiv fig8MirrorWord.length (j, s)) =
      figureEightKnotPDCode.mirror.orientation
        (PDCode.crossingSlotEquiv fig8Word.length (j, s))
    rw [OrientedPDCode.mirror_orientation, BraidWord.orientation_closure,
      figureEightKnotPDCode_def, BraidWord.orientation_closure]
  · rw [OrientedPDCode.mirror_crossinglessComponents, BraidWord.crossinglessComponents_closure,
      figureEightKnotPDCode_def, BraidWord.crossinglessComponents_closure]
    have h1 := fig8_crossingless_with (-1) 1 (-1) 1
    have h2 := fig8_crossingless_with 1 (-1) 1 (-1)
    rw [BraidWord.crossinglessComponentCount_closure] at h1 h2
    rw [h1, h2]

private lemma fig8_isAlternating : figureEightKnotPDCode.toPDCode.IsAlternating := by
  rw [PDCode.isAlternating_iff]; intro h
  obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 4).surjective h
  rw [fig8_edgePair_apply, ← fig8_crossing, ← fig8_crossing, PDCode.halfEdgeIsOver_crossing,
    PDCode.halfEdgeIsOver_crossing, PDCode.isOver_def, PDCode.isOver_def, fig8_overPair,
    fig8_overPair]
  fin_cases c <;> fin_cases s <;> decide

private lemma fig8_facePerm_eq :
    figureEightKnotPDCode.toPDCode.facePerm = (PDCode.crossingSlotEquiv 4).permCongr
      (fig8MatchingPerm * Equiv.prodCongrRight fun _ : Fin 4 ↦ finRotate 4) := by
  refine Equiv.ext fun h ↦ ?_
  obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 4).surjective h
  have hr : figureEightKnotPDCode.toPDCode.crossingRotation (PDCode.crossingSlotEquiv 4 (c, s)) =
      PDCode.crossingSlotEquiv 4 (c, s + 1) := by
    simpa [figureEightKnotPDCode_def, BraidWord.halfEdge_closure, fig8_crossing] using
      figureEightKnotPDCode.toPDCode.crossingRotation_crossing c s
  rw [PDCode.facePerm_apply, hr, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Equiv.Perm.mul_apply, Equiv.prodCongrRight_apply, finRotate_apply]
  exact fig8_edgePair_apply c (s + 1)

private lemma fig8_isReduced : figureEightKnotPDCode.toPDCode.IsReduced := by
  rw [PDCode.isReduced_iff]; intro c
  rw [PDCode.isNugatoryCrossing_iff, PDCode.face_eq_face_iff, PDCode.face_eq_face_iff,
    fig8_crossing, fig8_crossing, fig8_crossing, fig8_crossing, fig8_facePerm_eq,
    Equiv.Perm.sameCycle_permCongr, Equiv.Perm.sameCycle_permCongr]
  revert c; decide

private lemma orbitCount_fin4x4 (π : Equiv.Perm (Fin 4 × Fin 4)) :
    orbitCount π =
      ((List.finRange 16).map (finOrbitRep (finProdFinEquiv.permCongr π))).dedup.length := by
  rw [← Equiv.orbitCount_permCongr finProdFinEquiv π, orbitCount_eq_dedup_length]

private def oppSlotPerm : Equiv.Perm (Fin 4) :=
  ⟨fun s ↦ s + 2, fun s ↦ s + 2, by decide, by decide⟩

private lemma oppSlotPerm_eq : oppSlotPerm = PDCode.oppositeCrossingSlot := by
  refine Equiv.ext fun s ↦ ?_
  rw [PDCode.oppositeCrossingSlot_apply]; rfl

private lemma fig8_componentCount : figureEightKnotPDCode.toPDCode.componentCount = 1 := by
  have hcp : figureEightKnotPDCode.toPDCode.componentPerm =
      (PDCode.crossingSlotEquiv 4).permCongr
        (Equiv.prodCongrRight (fun _ : Fin 4 ↦ oppSlotPerm) * fig8MatchingPerm) := by
    refine Equiv.ext fun h ↦ ?_
    obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 4).surjective h
    rw [PDCode.componentPerm_apply, fig8_edgePair_apply, Equiv.permCongr_apply,
      Equiv.symm_apply_apply, Equiv.Perm.mul_apply, Equiv.prodCongrRight_apply, oppSlotPerm_eq]
    obtain ⟨c', s'⟩ := fig8MatchingPerm (c, s)
    have ht := figureEightKnotPDCode.toPDCode.crossingTurn_crossing c' s'
    rw [fig8_halfEdge, Equiv.Perm.coe_one, id_eq, fig8_crossing] at ht
    exact ht
  have horb : orbitCount figureEightKnotPDCode.toPDCode.componentPerm = 2 := by
    rw [hcp, Equiv.orbitCount_permCongr, orbitCount_fin4x4]
    decide
  rw [PDCode.componentCount_eq, PDCode.crossingComponentCount_def, horb, fig8_crossingless]

private lemma fig8_faceCount : figureEightKnotPDCode.toPDCode.faceCount = 6 := by
  rw [PDCode.faceCount_def, fig8_facePerm_eq, Equiv.orbitCount_permCongr, orbitCount_fin4x4]
  decide

private lemma fig8_isPlanar : figureEightKnotPDCode.toPDCode.IsPlanar := by
  rw [PDCode.isPlanar_iff_faceCount_eq, fig8_faceCount]
  have hle := PDCode.card_monodromyOrbit_le_crossingComponentCount figureEightKnotPDCode.toPDCode
  have hcc : figureEightKnotPDCode.toPDCode.crossingComponentCount = 1 := by
    have hc := fig8_componentCount
    rw [PDCode.componentCount_eq, fig8_crossingless] at hc
    omega
  have hpos : 0 < Nat.card figureEightKnotPDCode.toPDCode.toPermutationTriple.MonodromyOrbit := by
    have : Nonempty figureEightKnotPDCode.toPDCode.toPermutationTriple.MonodromyOrbit :=
      ⟨Quotient.mk _ 0⟩
    exact Nat.card_pos
  omega

private lemma fig8_toBraid :
    fig8Word.toBraid = BraidGroup.sigma 0 * (BraidGroup.sigma 1)⁻¹ *
      BraidGroup.sigma 0 * (BraidGroup.sigma 1)⁻¹ := by
  rw [BraidWord.toBraid_cons, BraidWord.toBraid_cons, BraidWord.toBraid_cons,
    BraidWord.toBraid_cons, BraidWord.toBraid_nil]
  simp only [Units.val_one, Units.val_neg, zpow_one, zpow_neg_one, mul_one]
  group

private lemma fig8Mirror_toBraid :
    fig8MirrorWord.toBraid = (BraidGroup.sigma 0)⁻¹ * BraidGroup.sigma 1 *
      (BraidGroup.sigma 0)⁻¹ * BraidGroup.sigma 1 := by
  rw [BraidWord.toBraid_cons, BraidWord.toBraid_cons, BraidWord.toBraid_cons,
    BraidWord.toBraid_cons, BraidWord.toBraid_nil]
  simp only [Units.val_one, Units.val_neg, zpow_one, zpow_neg_one, mul_one]
  group

private lemma fig8_writhe : figureEightKnotPDCode.writhe = 0 := by
  rw [figureEightKnotPDCode_def, BraidWord.writhe_closure, fig8_toBraid]
  simp only [map_mul, map_inv, BraidGroup.exponentSum_sigma]
  rfl

private def slotSmoothFun (b : Bool) (s : Fin 4) : Fin 4 :=
  if b then
    if s = 0 then 1 else if s = 1 then 0 else if s = 2 then 3 else 2
  else
    if s = 0 then 3 else if s = 3 then 0 else if s = 1 then 2 else 1

private def slotSmoothPerm (b : Bool) : Equiv.Perm (Fin 4) :=
  ⟨slotSmoothFun b, slotSmoothFun b, by cases b <;> decide, by cases b <;> decide⟩

private lemma slotSmoothPerm_eq (b : Bool) : slotSmoothPerm b = PDCode.slotSmoothing b := by
  cases b <;> refine Equiv.ext fun s ↦ ?_
  · rw [PDCode.slotSmoothing_false]; fin_cases s <;> decide
  · rw [PDCode.slotSmoothing_true]; fin_cases s <;> decide

private def fig8StatePermAux (s : Fin 4 → Bool) : Equiv.Perm (Fin 4 × Fin 4) :=
  Equiv.prodCongrRight (fun c : Fin 4 ↦
    slotSmoothPerm (bif s c then decide (c.val % 2 = 0) else !decide (c.val % 2 = 0))) *
    fig8MatchingPerm

private lemma fig8_stateLoopCount (s : Fin 4 → Bool) :
    figureEightKnotPDCode.toPDCode.stateLoopCount s =
      ((List.finRange 16).map
        (finOrbitRep (finProdFinEquiv.permCongr (fig8StatePermAux s)))).dedup.length / 2 := by
  have hst : figureEightKnotPDCode.toPDCode.statePerm s =
      (PDCode.crossingSlotEquiv 4).permCongr (fig8StatePermAux s) := by
    refine Equiv.ext fun h ↦ ?_
    obtain ⟨⟨c, sl⟩, rfl⟩ := (PDCode.crossingSlotEquiv 4).surjective h
    rw [PDCode.statePerm_apply, fig8_edgePair_apply, Equiv.permCongr_apply,
      Equiv.symm_apply_apply, fig8StatePermAux, Equiv.Perm.mul_apply, Equiv.prodCongrRight_apply,
      slotSmoothPerm_eq]
    obtain ⟨c', sl'⟩ := fig8MatchingPerm (c, sl)
    have ht := figureEightKnotPDCode.toPDCode.smoothingTurn_crossing
      (figureEightKnotPDCode.toPDCode.smoothingChoice s) c' sl'
    rw [fig8_halfEdge, Equiv.Perm.coe_one, id_eq, fig8_crossing] at ht
    rw [ht]
    cases hsc : s c'
    · rw [PDCode.smoothingChoice_of_false _ hsc, fig8_overPair]; rfl
    · rw [PDCode.smoothingChoice_of_true _ hsc, fig8_overPair]; rfl
  rw [PDCode.stateLoopCount_def, hst, Equiv.orbitCount_permCongr, orbitCount_fin4x4,
    fig8_crossingless, add_zero]

private def fig8LoopTable (b₀ b₁ b₂ b₃ : Bool) : ℕ :=
  ((List.finRange 16).map
    (finOrbitRep (finProdFinEquiv.permCongr (fig8StatePermAux ![b₀, b₁, b₂, b₃])))).dedup.length / 2

private lemma fig8LoopTable_eq (b₀ b₁ b₂ b₃ : Bool) :
    fig8LoopTable b₀ b₁ b₂ b₃ =
      if (b₀ = b₁ ∧ b₁ = b₂ ∧ b₂ = b₃) ∨ (b₀ = true ∧ b₁ = false ∧ b₂ = true ∧ b₃ = false) then 3
      else if (b₀ ^^ b₁ ^^ b₂ ^^ b₃) then 2 else 1 := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

private def bool4Equiv : (Bool × Bool × Bool × Bool) ≃ (Fin 4 → Bool) where
  toFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  invFun s := (s 0, s 1, s 2, s 3)
  left_inv _ := rfl
  right_inv s := by funext i; fin_cases i <;> rfl

/-- The standard `4`-crossing figure-eight knot diagram has self-dual Kauffman bracket
`A⁻⁸ - A⁻⁴ + 1 - A⁴ + A⁸`. -/
@[simp, grind =]
theorem kauffmanBracket_figureEight :
    kauffmanBracket figureEightKnotPDCode.toPDCode = T (-8) - T (-4) + 1 - T 4 + T 8 := by
  rw [kauffmanBracket_eq_stateSum, ← Equiv.sum_comp bool4Equiv]
  have hterm (p : Bool × Bool × Bool × Bool) :
      (T ((#{i : Fin 4 | bool4Equiv p i = true} : ℤ) -
          (#{i : Fin 4 | bool4Equiv p i = false} : ℤ)) : ℤ[T;T⁻¹]) *
        (-(T 2 + T (-2))) ^ (figureEightKnotPDCode.toPDCode.stateLoopCount (bool4Equiv p) - 1) =
      (T ((if p.1 then (1 : ℤ) else -1) + (if p.2.1 then 1 else -1) +
          (if p.2.2.1 then 1 else -1) + (if p.2.2.2 then 1 else -1)) : ℤ[T;T⁻¹]) *
        (-(T 2 + T (-2))) ^ (fig8LoopTable p.1 p.2.1 p.2.2.1 p.2.2.2 - 1) := by
    rcases p with ⟨b₀, b₁, b₂, b₃⟩
    rw [fig8_stateLoopCount]
    change (T ((#{i : Fin 4 | (![b₀, b₁, b₂, b₃] : Fin 4 → Bool) i = true} : ℤ) -
        (#{i : Fin 4 | (![b₀, b₁, b₂, b₃] : Fin 4 → Bool) i = false} : ℤ)) : ℤ[T;T⁻¹]) * _ = _
    congr 2
    cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> decide
  simp_rw [hterm, fig8LoopTable_eq, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Bool.xor_true, Bool.xor_false, Bool.false_eq_true, Bool.true_eq_false, and_true,
    and_false, or_true, or_false, ↓reduceIte, pow_one, show (3 - 1 : ℕ) = 2 by decide,
    show (2 - 1 : ℕ) = 1 by decide]
  norm_num
  have hsq : (-T (-2) + -T 2 : ℤ[T;T⁻¹]) ^ 2 = T 4 + 2 + T (-4) := by
    have hmul : (T 2 : ℤ[T;T⁻¹]) * T (-2) = 1 := by rw [← LaurentPolynomial.T_add]; norm_num
    have h4 : (T 2 : ℤ[T;T⁻¹]) ^ 2 = T 4 := by rw [LaurentPolynomial.T_pow]; norm_num
    have hm4 : (T (-2) : ℤ[T;T⁻¹]) ^ 2 = T (-4) := by rw [LaurentPolynomial.T_pow]; norm_num
    linear_combination h4 + 2 * hmul + hm4
  rw [hsq]
  have hT (a b : ℤ) : (T a : ℤ[T;T⁻¹]) * T b = T (a + b) := (LaurentPolynomial.T_add a b).symm
  simp only [add_mul, neg_mul, hT]; norm_num; ring

private lemma fig8_reidemeisterEquiv_mirror :
    OrientedPDCode.ReidemeisterEquiv figureEightKnotPDCode figureEightKnotPDCode.mirror := by
  let s0 : BraidGroup 3 := BraidGroup.sigma 0
  let s1 : BraidGroup 3 := BraidGroup.sigma 1
  have hbr : s0 * s1 * s0 = s1 * s0 * s1 := BraidGroup.sigma_braid (by decide)
  let Δ : BraidGroup 3 := s0 * s1 * s0
  have hΔ0 : Δ * s0 = s1 * Δ := by
    dsimp only [Δ]
    calc (s0 * s1 * s0) * s0 = (s1 * s0 * s1) * s0 := by rw [hbr]
      _ = s1 * (s0 * s1 * s0) := by group
  have hΔ1 : Δ * s1 = s0 * Δ := by
    dsimp only [Δ]
    calc (s0 * s1 * s0) * s1 = s0 * (s1 * s0 * s1) := by group
      _ = s0 * (s0 * s1 * s0) := by rw [← hbr]
  have hΔ1i : Δ * s1⁻¹ = s0⁻¹ * Δ := by
    have := congrArg (fun x ↦ s0⁻¹ * x * s1⁻¹) hΔ1.symm
    simpa [mul_assoc] using this
  let g : BraidGroup 3 := s1⁻¹ * Δ
  have hconj : g * fig8Word.toBraid * g⁻¹ = fig8MirrorWord.toBraid := by
    rw [fig8_toBraid, fig8Mirror_toBraid]
    have h1 : Δ * (s0 * s1⁻¹ * s0 * s1⁻¹) = (s1 * s0⁻¹ * s1 * s0⁻¹) * Δ := by
      calc Δ * (s0 * s1⁻¹ * s0 * s1⁻¹)
          = (Δ * s0) * s1⁻¹ * s0 * s1⁻¹ := by group
        _ = s1 * (Δ * s1⁻¹) * s0 * s1⁻¹ := by rw [hΔ0]; group
        _ = s1 * s0⁻¹ * (Δ * s0) * s1⁻¹ := by rw [hΔ1i]; group
        _ = s1 * s0⁻¹ * s1 * (Δ * s1⁻¹) := by rw [hΔ0]; group
        _ = (s1 * s0⁻¹ * s1 * s0⁻¹) * Δ := by rw [hΔ1i]; group
    have h2 : g * (s0 * s1⁻¹ * s0 * s1⁻¹) = (s0⁻¹ * s1 * s0⁻¹ * s1) * g := by
      dsimp only [g]
      calc (s1⁻¹ * Δ) * (s0 * s1⁻¹ * s0 * s1⁻¹)
          = s1⁻¹ * (Δ * (s0 * s1⁻¹ * s0 * s1⁻¹)) := by group
        _ = s1⁻¹ * ((s1 * s0⁻¹ * s1 * s0⁻¹) * Δ) := by rw [h1]
        _ = (s0⁻¹ * s1 * s0⁻¹ * s1) * (s1⁻¹ * Δ) := by group
    calc g * (s0 * s1⁻¹ * s0 * s1⁻¹) * g⁻¹
        = (s0⁻¹ * s1 * s0⁻¹ * s1) * g * g⁻¹ := by rw [h2]
      _ = s0⁻¹ * s1 * s0⁻¹ * s1 := by group
  have hM : MarkovEquiv ⟨2, fig8MirrorWord.toBraid⟩ ⟨2, fig8Word.toBraid⟩ := by
    rw [← hconj]
    exact (IsMarkovMove.conj fig8Word.toBraid g).markovEquiv
  have hcl := hM.symm.reidemeisterEquiv_closure (w := fig8Word) (w' := fig8MirrorWord) rfl rfl
  rwa [fig8MirrorWord_closure_eq_mirror] at hcl


/-! ### 2. Writhe-Normalized Jones Laurent Polynomial and `t = A^{-4}` Specialization -/

/-- The writhe-normalized Kauffman bracket (Jones Laurent polynomial in `A = T`) of an oriented
PD-code `D`, defined by `X(D) = (-A³)^{-w(D)} ⟨D⟩ ∈ ℤ[A, A⁻¹]`. -/
noncomputable def normalizedJonesLaurent {n : ℕ} (D : OrientedPDCode n) : ℤ[T;T⁻¹] :=
  D.normalizedKauffmanBracket (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit

/-- Defining equation for `PaperLib.KnotTheory.QuandleKauffmanSurface.normalizedJonesLaurent`. -/
theorem normalizedJonesLaurent_def {n : ℕ} (D : OrientedPDCode n) :
    normalizedJonesLaurent D =
      D.normalizedKauffmanBracket (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit :=
  (rfl)

/-- **Writhe-normalization formula**: `X(D) = (-A³)^{-w(D)} ⟨D⟩` expressed with the unit `-A³`. -/
theorem normalizedJonesLaurent_eq_writhe_mul {n : ℕ} (D : OrientedPDCode n) :
    normalizedJonesLaurent D =
      (((-(LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ 3) ^ (-D.writhe) :
        ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * kauffmanBracket D.toPDCode := by
  rw [normalizedJonesLaurent_def, OrientedPDCode.normalizedKauffmanBracket_def,
    kauffmanBracket_def, PDCode.intKauffmanBracket_def]

/-- **Explicit writhe-normalization formula**:
`X(D) = (-1)^{|w(D)|} A^{-3 w(D)} ⟨D⟩` in `ℤ[A, A⁻¹]`. -/
theorem normalizedJonesLaurent_eq_sign_T_mul {n : ℕ} (D : OrientedPDCode n) :
    normalizedJonesLaurent D =
      (-1 : ℤ[T;T⁻¹]) ^ D.writhe.natAbs * T (-3 * D.writhe) * kauffmanBracket D.toPDCode := by
  rw [normalizedJonesLaurent_eq_writhe_mul, show (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit =
    unitA from rfl, neg_unitA_cube_zpow, Int.natAbs_neg,
    show 3 * -D.writhe = -3 * D.writhe by ring]

/-- **Substitution relation to the Jones polynomial `V(D)`**: substituting `t^{1/2} = A^{-2}`
(so `t = A^{-4}`) into `D.jonesPolynomial` yields `normalizedJonesLaurent D`. -/
theorem eval₂_jonesPolynomial_eq_normalizedJonesLaurent {n : ℕ} (D : OrientedPDCode n) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹])
        ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit⁻¹ ^ 2) D.jonesPolynomial =
      normalizedJonesLaurent D :=
  D.eval₂_jonesPolynomial unitA

private theorem eval₂_T_two_eq_T_neg_four :
    LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹])
        ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit⁻¹ ^ 2) (T 2) =
      T (-4) := by
  rw [LaurentPolynomial.eval₂_T, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
    Units.val_pow_eq_pow_val, unitA_inv_sq_val, LaurentPolynomial.T_pow]
  norm_num

/-- If `P(t) ∈ ℤ[t, t⁻¹]` represents `D.jonesPolynomial` under `t = (t^{1/2})^2`, then
substituting `t = A^{-4}` into `P` yields `normalizedJonesLaurent D`. -/
theorem eval₂_t_eq_normalizedJonesLaurent {n : ℕ} {D : OrientedPDCode n} {P : ℤ[T;T⁻¹]}
    (hP : LaurentPolynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.genericUnit ℤ ^ 2) P =
      D.jonesPolynomial) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹])
        (LaurentPolynomial.isUnit_T (R := ℤ) (-4)).unit P =
      normalizedJonesLaurent D := by
  have hC : (Int.castRingHom ℤ[T;T⁻¹] : ℤ →+* ℤ[T;T⁻¹]) = algebraMap ℤ ℤ[T;T⁻¹] :=
    RingHom.ext LaurentPolynomial.C_eq_algebraMap
  have hC' : (LaurentPolynomial.C : ℤ →+* ℤ[T;T⁻¹]) = algebraMap ℤ ℤ[T;T⁻¹] :=
    RingHom.ext LaurentPolynomial.C_eq_algebraMap
  have heval1 :
      LaurentPolynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.genericUnit ℤ ^ 2) P =
        laurentEval (R := ℤ) (LaurentPolynomial.genericUnit ℤ ^ 2) P := by
    rw [hC', ← laurentEval_eq_eval₂]
  have heval2 :
      LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹])
          (LaurentPolynomial.isUnit_T (R := ℤ) (-4)).unit P =
        laurentEval (R := ℤ) (LaurentPolynomial.isUnit_T (R := ℤ) (-4)).unit P := by
    rw [hC, ← laurentEval_eq_eval₂]
  have heval3 :
      LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (unitA⁻¹ ^ 2) D.jonesPolynomial =
        laurentEval (R := ℤ) (unitA⁻¹ ^ 2) D.jonesPolynomial := by
    rw [hC, ← laurentEval_eq_eval₂]
  have hcomp :
      (laurentEval (R := ℤ) (unitA⁻¹ ^ 2)).comp
          (laurentEval (R := ℤ) (LaurentPolynomial.genericUnit ℤ ^ 2)) =
        laurentEval (R := ℤ) (LaurentPolynomial.isUnit_T (R := ℤ) (-4)).unit := by
    refine laurentEval_unique _ _ ?_
    change laurentEval (R := ℤ) (unitA⁻¹ ^ 2)
        (laurentEval (R := ℤ) (LaurentPolynomial.genericUnit ℤ ^ 2) (T 1)) =
      ((LaurentPolynomial.isUnit_T (R := ℤ) (-4)).unit : ℤ[T;T⁻¹])
    rw [laurentEval_T_one, Units.val_pow_eq_pow_val, LaurentPolynomial.genericUnit_val,
      IsUnit.unit_spec, map_pow, laurentEval_T_one, unitA_inv_sq_val,
      LaurentPolynomial.T_pow]
    norm_num
  rw [← eval₂_jonesPolynomial_eq_normalizedJonesLaurent, heval2,
    show (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit = unitA from rfl, heval3, ← hP, heval1,
    ← AlgHom.comp_apply, hcomp]

/-- `normalizedJonesLaurent` determines and is determined by `D.jonesPolynomial`. -/
theorem normalizedJonesLaurent_eq_jonesPolynomial_iff {n m : ℕ}
    (D : OrientedPDCode n) (D' : OrientedPDCode m) :
    normalizedJonesLaurent D = normalizedJonesLaurent D' ↔
      D.jonesPolynomial = D'.jonesPolynomial :=
  (D.jonesPolynomial_eq_jonesPolynomial_iff D').symm

/-- The unknot has writhe-normalized Jones Laurent polynomial `1`. -/
@[simp, grind =]
theorem normalizedJonesLaurent_unknot (o : Bool) :
    normalizedJonesLaurent (OrientedPDCode.unknot o) = 1 := by
  rw [← eval₂_jonesPolynomial_eq_normalizedJonesLaurent, OrientedPDCode.jonesPolynomial_unknot,
    map_one]

/-- The right-handed trefoil has writhe-normalized Jones Laurent polynomial
`A⁻⁴ + A⁻¹² - A⁻¹⁶` (corresponding to `t + t³ - t⁴` under `t = A⁻⁴`). -/
@[simp, grind =]
theorem normalizedJonesLaurent_rightHandedTrefoil :
    normalizedJonesLaurent rightHandedTrefoilPDCode = T (-4) + T (-12) - T (-16) := by
  rw [normalizedJonesLaurent_def, normalizedKauffmanBracket_rightHandedTrefoilPDCode, unitA_inv_val,
    LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow]
  norm_num

/-- The figure-eight knot has palindromic writhe-normalized Jones Laurent polynomial
`A⁻⁸ - A⁻⁴ + 1 - A⁴ + A⁸` (corresponding to `t⁻² - t⁻¹ + 1 - t + t²` under `t = A⁻⁴`). -/
@[simp, grind =]
theorem normalizedJonesLaurent_figureEight :
    normalizedJonesLaurent figureEightKnotPDCode =
      T (-8) - T (-4) + 1 - T 4 + T 8 := by
  rw [normalizedJonesLaurent_eq_sign_T_mul, fig8_writhe, kauffmanBracket_figureEight]
  simp

/-! ### 3. Reidemeister Invariance, Oriented Skein Relation, and Chirality -/

/-- **First Reidemeister invariance of `normalizedJonesLaurent`**: adding or removing a kink on an
arc leaves `X(D)` unchanged. -/
@[simp, grind =]
theorem normalizedJonesLaurent_reidemeisterOne {n : ℕ} (D : OrientedPDCode n) (h : Fin (4 * n))
    (b : Bool) :
    normalizedJonesLaurent (D.reidemeisterOne h b) = normalizedJonesLaurent D := by
  rw [normalizedJonesLaurent_def, normalizedJonesLaurent_def,
    OrientedPDCode.normalizedKauffmanBracket_reidemeisterOne]

/-- First Reidemeister invariance of `normalizedJonesLaurent` on an isolated circle. -/
@[simp, grind =]
theorem normalizedJonesLaurent_adjoinKink {n : ℕ} (D : OrientedPDCode n) (o b : Bool) :
    normalizedJonesLaurent (D.adjoinKink o b) = normalizedJonesLaurent (D.adjoinCircle o) := by
  rw [normalizedJonesLaurent_def, normalizedJonesLaurent_def,
    OrientedPDCode.normalizedKauffmanBracket_adjoinKink]

/-- **Second Reidemeister invariance of `normalizedJonesLaurent` (two-arc clasp)**: inserting a
clasp between two distinct arcs leaves `X(D)` unchanged. -/
@[simp, grind =]
theorem normalizedJonesLaurent_insertClasp {n : ℕ} (D : OrientedPDCode n) (p q : Fin (4 * n))
    (b : Bool) (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) :
    normalizedJonesLaurent (D.insertClasp p q b hqp hqe) = normalizedJonesLaurent D := by
  rw [normalizedJonesLaurent_def, normalizedJonesLaurent_def,
    OrientedPDCode.normalizedKauffmanBracket_insertClasp]

/-- Second Reidemeister invariance of `normalizedJonesLaurent` (circle-and-arc clasp). -/
@[simp, grind =]
theorem normalizedJonesLaurent_insertCircleClasp {n : ℕ} (D : OrientedPDCode n) (p : Fin (4 * n))
    (o b : Bool) :
    normalizedJonesLaurent (D.insertCircleClasp p o b) =
      normalizedJonesLaurent (D.adjoinCircle o) := by
  rw [normalizedJonesLaurent_def, normalizedJonesLaurent_def,
    OrientedPDCode.normalizedKauffmanBracket_insertCircleClasp]

/-- Second Reidemeister invariance of `normalizedJonesLaurent` (two-circle clasp). -/
@[simp, grind =]
theorem normalizedJonesLaurent_adjoinTwoCircleClasp {n : ℕ} (D : OrientedPDCode n)
    (o₁ o₂ b : Bool) :
    normalizedJonesLaurent (D.adjoinTwoCircleClasp o₁ o₂ b) =
      normalizedJonesLaurent ((D.adjoinCircle o₁).adjoinCircle o₂) := by
  rw [normalizedJonesLaurent_def, normalizedJonesLaurent_def,
    OrientedPDCode.normalizedKauffmanBracket_adjoinTwoCircleClasp]

/-- **Third Reidemeister invariance of `normalizedJonesLaurent`**: sliding a strand across a
crossing triangle leaves `X(D)` unchanged. -/
@[simp, grind =]
theorem normalizedJonesLaurent_reidemeisterThree {n : ℕ} (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n)
    (ht : D.HasReidemeisterThreeTriangle c) :
    normalizedJonesLaurent (D.reidemeisterThree c) = normalizedJonesLaurent D := by
  rw [normalizedJonesLaurent_def, normalizedJonesLaurent_def,
    OrientedPDCode.normalizedKauffmanBracket_reidemeisterThree (D := D) (c := c) ht unitA]

/-- Relabelling half-edges and crossings preserves `normalizedJonesLaurent`. -/
@[simp, grind =]
theorem normalizedJonesLaurent_relabel {n m : ℕ} (D : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    normalizedJonesLaurent (D.relabel half cross) = normalizedJonesLaurent D := by
  rw [normalizedJonesLaurent_eq_jonesPolynomial_iff, OrientedPDCode.jonesPolynomial_relabel]

/-- Rotating the starting slot of a crossing preserves `normalizedJonesLaurent`. -/
@[simp, grind =]
theorem normalizedJonesLaurent_rotateCrossing {n : ℕ} (D : OrientedPDCode n) (i : Fin n) :
    normalizedJonesLaurent (D.rotateCrossing i) = normalizedJonesLaurent D := by
  rw [normalizedJonesLaurent_eq_jonesPolynomial_iff,
    OrientedPDCode.jonesPolynomial_rotateCrossing]

/-- Reversing the orientation of every link component preserves `normalizedJonesLaurent`. -/
@[simp, grind =]
theorem normalizedJonesLaurent_reverse {n : ℕ} (D : OrientedPDCode n) :
    normalizedJonesLaurent D.reverse = normalizedJonesLaurent D := by
  rw [normalizedJonesLaurent_eq_jonesPolynomial_iff, OrientedPDCode.jonesPolynomial_reverse]

/-- Oriented regular isotopy preserves `normalizedJonesLaurent`. -/
theorem normalizedJonesLaurent_regularEquiv {n m : ℕ} {D : OrientedPDCode n}
    {D' : OrientedPDCode m} (h : OrientedPDCode.RegularEquiv D D') :
    normalizedJonesLaurent D = normalizedJonesLaurent D' := by
  rw [normalizedJonesLaurent_def, normalizedJonesLaurent_def,
    h.reidemeisterEquiv.normalizedKauffmanBracket_eq unitA]

/-- **Full Reidemeister I–III invariance of `normalizedJonesLaurent`**: oriented Reidemeister
equivalent diagrams have equal writhe-normalized Jones Laurent polynomials. -/
theorem normalizedJonesLaurent_reidemeisterEquiv {n m : ℕ} {D : OrientedPDCode n}
    {D' : OrientedPDCode m} (h : OrientedPDCode.ReidemeisterEquiv D D') :
    normalizedJonesLaurent D = normalizedJonesLaurent D' := by
  rw [normalizedJonesLaurent_def, normalizedJonesLaurent_def,
    h.normalizedKauffmanBracket_eq unitA]

/-- **Oriented skein relation of the writhe-normalized Jones Laurent polynomial**:
`A⁴ X(D₊) - A⁻⁴ X(D₋) = (A⁻² - A²) X(D₀)`. -/
theorem normalizedJonesLaurent_insertCrossing_skein {n : ℕ} (D : OrientedPDCode n)
    (p q : Fin (4 * n)) (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) :
    T 4 * normalizedJonesLaurent
        (D.insertCrossing p q (D.orientation p ^^ D.orientation q) hqp hqe) -
      T (-4) * normalizedJonesLaurent
        (D.insertCrossing p q (!(D.orientation p ^^ D.orientation q)) hqp hqe) =
    (T (-2) - T 2) * normalizedJonesLaurent (D.orientedSmoothing p q) := by
  have h := D.normalizedKauffmanBracket_insertCrossing_skein p q hqp hqe unitA
  rw [unitA_val, unitA_inv_val, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow,
    LaurentPolynomial.T_pow, LaurentPolynomial.T_pow] at h
  norm_num at h
  rw [mul_comm _ (T 4), mul_comm _ (T (-4))] at h
  exact h

private theorem invert_eval₂_unitA_inv_sq (p : ℤ[T;T⁻¹]) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (unitA⁻¹ ^ 2)
        (LaurentPolynomial.invert p) =
      LaurentPolynomial.invert
        (LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (unitA⁻¹ ^ 2) p) := by
  have hC : (Int.castRingHom ℤ[T;T⁻¹] : ℤ →+* ℤ[T;T⁻¹]) = algebraMap ℤ ℤ[T;T⁻¹] :=
    RingHom.ext LaurentPolynomial.C_eq_algebraMap
  have heval (q : ℤ[T;T⁻¹]) :
      LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (unitA⁻¹ ^ 2) q =
        laurentEval (unitA⁻¹ ^ 2) q := by
    rw [hC, ← laurentEval_eq_eval₂]
  have hinv_sq : (((unitA⁻¹ ^ 2 : ℤ[T;T⁻¹]ˣ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 2 := by
    rw [inv_pow, inv_inv, Units.val_pow_eq_pow_val, unitA_val, LaurentPolynomial.T_pow]
    norm_num
  have hcomp :
      (LaurentPolynomial.invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]).toAlgHom.comp
          (laurentEval (R := ℤ) (unitA⁻¹ ^ 2)) =
        laurentEval (R := ℤ) ((unitA⁻¹ ^ 2)⁻¹) := by
    refine laurentEval_unique _ _ ?_
    change LaurentPolynomial.invert (laurentEval (R := ℤ) (unitA⁻¹ ^ 2) (T 1)) =
      (((unitA⁻¹ ^ 2 : ℤ[T;T⁻¹]ˣ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])
    rw [laurentEval_T_one, unitA_inv_sq_val, LaurentPolynomial.invert_T, hinv_sq]
    norm_num
  rw [heval, heval, laurentEval_invert, ← DFunLike.congr_fun hcomp p]
  rfl

/-- **Mirror chirality of `normalizedJonesLaurent`**: reflecting an oriented diagram inverts the
Laurent variable, `X(D*)(A) = X(D)(A⁻¹)`. -/
@[simp, grind =]
theorem normalizedJonesLaurent_mirror {n : ℕ} (D : OrientedPDCode n) :
    normalizedJonesLaurent D.mirror = LaurentPolynomial.invert (normalizedJonesLaurent D) := by
  rw [← eval₂_jonesPolynomial_eq_normalizedJonesLaurent,
    ← eval₂_jonesPolynomial_eq_normalizedJonesLaurent, OrientedPDCode.jonesPolynomial_mirror,
    invert_eval₂_unitA_inv_sq]

/-- The left-handed trefoil `rightHandedTrefoilPDCode.mirror` has writhe-normalized Jones
Laurent polynomial `A⁴ + A¹² - A¹⁶`. -/
@[grind =]
theorem normalizedJonesLaurent_mirror_rightHandedTrefoil :
    normalizedJonesLaurent rightHandedTrefoilPDCode.mirror = T 4 + T 12 - T 16 := by
  rw [normalizedJonesLaurent_mirror, normalizedJonesLaurent_rightHandedTrefoil]
  simp only [map_sub, map_add, LaurentPolynomial.invert_T]
  norm_num

/-- **Chirality certificate for the right-handed trefoil (polynomial level)**:
`X(3₁) ≠ X(3₁*)`. -/
theorem normalizedJonesLaurent_rightHandedTrefoil_ne_mirror :
    normalizedJonesLaurent rightHandedTrefoilPDCode ≠
      normalizedJonesLaurent rightHandedTrefoilPDCode.mirror := by
  intro h
  have hc := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff 4) h
  rw [normalizedJonesLaurent_rightHandedTrefoil,
    normalizedJonesLaurent_mirror_rightHandedTrefoil] at hc
  simp [LaurentPolynomial.T_apply] at hc

/-- **Chirality certificate for the right-handed trefoil (isotopy level)**: the right-handed
trefoil is not oriented Reidemeister equivalent to its mirror image. -/
theorem not_reidemeisterEquiv_rightHandedTrefoil_mirror :
    ¬ OrientedPDCode.ReidemeisterEquiv rightHandedTrefoilPDCode rightHandedTrefoilPDCode.mirror :=
  fun h ↦ normalizedJonesLaurent_rightHandedTrefoil_ne_mirror
    (normalizedJonesLaurent_reidemeisterEquiv h)

/-- The right-handed trefoil is knotted (`3₁ ≁_R 0₁`). -/
theorem not_reidemeisterEquiv_rightHandedTrefoil_unknot (o : Bool) :
    ¬ OrientedPDCode.ReidemeisterEquiv rightHandedTrefoilPDCode (OrientedPDCode.unknot o) := by
  intro h
  have hinv := normalizedJonesLaurent_reidemeisterEquiv h
  have hc := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff 0) hinv
  rw [normalizedJonesLaurent_rightHandedTrefoil, normalizedJonesLaurent_unknot,
    LaurentPolynomial.coeff_one] at hc
  simp [LaurentPolynomial.T_apply] at hc

/-- **Palindromic mirror invariance of the figure-eight knot**: `X(4₁*) = X(4₁)`. -/
@[grind =]
theorem normalizedJonesLaurent_mirror_figureEight :
    normalizedJonesLaurent figureEightKnotPDCode.mirror =
      normalizedJonesLaurent figureEightKnotPDCode := by
  rw [normalizedJonesLaurent_mirror, normalizedJonesLaurent_figureEight]
  simp only [map_add, map_sub, map_one, LaurentPolynomial.invert_T]
  norm_num
  ring

/-- **Amphicheirality of the figure-eight knot**: `figureEightKnotPDCode` is oriented Reidemeister
equivalent to its mirror image. -/
theorem reidemeisterEquiv_figureEight_mirror :
    OrientedPDCode.ReidemeisterEquiv figureEightKnotPDCode figureEightKnotPDCode.mirror :=
  fig8_reidemeisterEquiv_mirror

/-- **Bundled Reidemeister invariance, oriented skein relation, mirror law, and chirality vs.
amphicheirality theorem** for `normalizedJonesLaurent`. -/
theorem jonesLaurent_reidemeisterInv_skein :
    (∀ {n m : ℕ} {D : OrientedPDCode n} {D' : OrientedPDCode m},
      OrientedPDCode.ReidemeisterEquiv D D' →
        normalizedJonesLaurent D = normalizedJonesLaurent D') ∧
    (∀ {n : ℕ} (D : OrientedPDCode n) (p q : Fin (4 * n))
      (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p),
      T 4 * normalizedJonesLaurent
          (D.insertCrossing p q (D.orientation p ^^ D.orientation q) hqp hqe) -
        T (-4) * normalizedJonesLaurent
          (D.insertCrossing p q (!(D.orientation p ^^ D.orientation q)) hqp hqe) =
      (T (-2) - T 2) * normalizedJonesLaurent (D.orientedSmoothing p q)) ∧
    (∀ {n : ℕ} (D : OrientedPDCode n),
      normalizedJonesLaurent D.mirror = LaurentPolynomial.invert (normalizedJonesLaurent D)) ∧
    (normalizedJonesLaurent rightHandedTrefoilPDCode ≠
        normalizedJonesLaurent rightHandedTrefoilPDCode.mirror ∧
      ¬ OrientedPDCode.ReidemeisterEquiv
          rightHandedTrefoilPDCode rightHandedTrefoilPDCode.mirror) ∧
    (normalizedJonesLaurent figureEightKnotPDCode.mirror =
        normalizedJonesLaurent figureEightKnotPDCode ∧
      OrientedPDCode.ReidemeisterEquiv figureEightKnotPDCode figureEightKnotPDCode.mirror) :=
  ⟨fun h ↦ normalizedJonesLaurent_reidemeisterEquiv h,
   fun D p q hqp hqe ↦ normalizedJonesLaurent_insertCrossing_skein D p q hqp hqe,
   fun D ↦ normalizedJonesLaurent_mirror D,
   ⟨normalizedJonesLaurent_rightHandedTrefoil_ne_mirror,
     not_reidemeisterEquiv_rightHandedTrefoil_mirror⟩,
   ⟨normalizedJonesLaurent_mirror_figureEight, reidemeisterEquiv_figureEight_mirror⟩⟩

/-! ### 4. Kauffman–Murasugi–Thistlethwaite Span Theorems and Tait's First Conjecture -/

/-- **Kauffman adequate span theorem**: for any adequate diagram `D : PDCode n` with
`0 < D.componentCount`, `expSpan ⟨D⟩ = 2n + 2(s_A(D) + s_B(D) - 2)`. -/
theorem expSpan_kauffmanBracket_eq_of_isAdequate {n : ℕ} {D : PDCode n}
    (hAdq : D.IsAdequate) (hc : 0 < D.componentCount) :
    PaperLib.LaurentPolynomial.expSpan (kauffmanBracket D) =
      2 * n + 2 * (D.allALoopCount + D.allBLoopCount - 2) := by
  rw [kauffmanBracket_def, ← PDCode.kauffmanSpread_def]
  exact hAdq.kauffmanSpread_eq hc

/-- **Kauffman–Murasugi–Thistlethwaite alternating span theorem**: for any connected reduced
planar alternating diagram `D : PDCode n` without crossing-free circles (`c₀(D) = 0`),
`expSpan ⟨D⟩ = 4n`. -/
theorem expSpan_kauffmanBracket_eq_four_mul {n : ℕ} {D : PDCode n}
    (hAlt : D.IsAlternating) (hRed : D.IsReduced) (hPlan : D.IsPlanar)
    (hc₀ : D.crossinglessComponentCount = 0)
    (hConn : Nat.card D.toPermutationTriple.MonodromyOrbit ≤ 1) :
    PaperLib.LaurentPolynomial.expSpan (kauffmanBracket D) = 4 * n := by
  rw [kauffmanBracket_def, ← PDCode.kauffmanSpread_def]
  exact hAlt.kauffmanSpread_eq_four_mul hRed hPlan hc₀ hConn

/-- Specialization of the KMT span theorem taking `n ≠ 0 → D.toPermutationTriple.IsConnected`. -/
theorem expSpan_kauffmanBracket_eq_four_mul_of_isConnected {n : ℕ} {D : PDCode n}
    (hAlt : D.IsAlternating) (hRed : D.IsReduced) (hPlan : D.IsPlanar)
    (hc₀ : D.crossinglessComponentCount = 0)
    (hConn : n ≠ 0 → D.toPermutationTriple.IsConnected) :
    PaperLib.LaurentPolynomial.expSpan (kauffmanBracket D) = 4 * n := by
  rw [kauffmanBracket_def, ← PDCode.kauffmanSpread_def]
  exact hAlt.kauffmanSpread_eq_four_mul_of_isConnected hRed hPlan hc₀ hConn

/-- Specialization of the KMT span theorem for knot diagrams (`D.componentCount ≤ 1`). -/
theorem expSpan_kauffmanBracket_eq_four_mul_of_componentCount_le_one {n : ℕ} {D : PDCode n}
    (hAlt : D.IsAlternating) (hRed : D.IsReduced) (hPlan : D.IsPlanar)
    (hc₀ : D.crossinglessComponentCount = 0) (hc : D.componentCount ≤ 1) :
    PaperLib.LaurentPolynomial.expSpan (kauffmanBracket D) = 4 * n := by
  have hConn : Nat.card D.toPermutationTriple.MonodromyOrbit ≤ 1 := by
    have hmono := PDCode.card_monodromyOrbit_le_crossingComponentCount D
    rw [PDCode.componentCount_eq] at hc
    omega
  exact expSpan_kauffmanBracket_eq_four_mul hAlt hRed hPlan hc₀ hConn

/-- Universal upper bound `expSpan ⟨D⟩ ≤ 4n` for any diagram `D` with `D.componentCount ≤ 1`. -/
theorem expSpan_kauffmanBracket_le_four_mul_of_componentCount_le_one {n : ℕ} {D : PDCode n}
    (hc : D.componentCount ≤ 1) :
    PaperLib.LaurentPolynomial.expSpan (kauffmanBracket D) ≤ 4 * n := by
  rw [kauffmanBracket_def, ← PDCode.kauffmanSpread_def]
  exact PDCode.kauffmanSpread_le_four_mul_of_componentCount_le_one hc

/-- Unoriented Reidemeister equivalence preserves `expSpan (kauffmanBracket D)`. -/
theorem expSpan_kauffmanBracket_reidemeisterEquiv {n m : ℕ} {D : PDCode n} {D' : PDCode m}
    (hEq : PDCode.ReidemeisterEquiv D D') :
    PaperLib.LaurentPolynomial.expSpan (kauffmanBracket D) =
      PaperLib.LaurentPolynomial.expSpan (kauffmanBracket D') := by
  rw [kauffmanBracket_def, kauffmanBracket_def, ← PDCode.kauffmanSpread_def,
    ← PDCode.kauffmanSpread_def]
  exact hEq.kauffmanSpread_eq

/-- **Tait's first crossing-number conjecture (unoriented)**: any reduced planar alternating knot
diagram `D : PDCode n` (`c₀(D) = 0`) has minimal crossing number (`n ≤ m`) across its entire
unoriented Reidemeister equivalence class (`D' : PDCode m` with `D'.componentCount ≤ 1`). -/
theorem taitFirstConjecture_crossing_minimality {n m : ℕ} {D : PDCode n} {D' : PDCode m}
    (hAlt : D.IsAlternating) (hRed : D.IsReduced) (hPlan : D.IsPlanar)
    (hc₀ : D.crossinglessComponentCount = 0)
    (hEq : PDCode.ReidemeisterEquiv D D') (hc' : D'.componentCount ≤ 1) :
    n ≤ m := by
  have hc : D.componentCount ≤ 1 := hEq.componentCount_eq ▸ hc'
  exact hAlt.le_crossing_of_reidemeisterEquiv_of_componentCount_le_one hRed hPlan hc₀ hc hEq

/-- **Tait's first crossing-number conjecture (oriented)**: any oriented diagram `D` whose
underlying PD-code is reduced, planar, alternating, with `c₀(D) = 0`, minimizes crossings
(`n ≤ m`) across its oriented Reidemeister equivalence class (`D'` with `D'.componentCount ≤ 1`). -/
theorem taitFirstConjecture_oriented_crossing_minimality {n m : ℕ}
    {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (hAlt : D.toPDCode.IsAlternating) (hRed : D.toPDCode.IsReduced)
    (hPlan : D.toPDCode.IsPlanar) (hc₀ : D.crossinglessComponentCount = 0)
    (hEq : OrientedPDCode.ReidemeisterEquiv D D') (hc' : D'.componentCount ≤ 1) :
    n ≤ m :=
  taitFirstConjecture_crossing_minimality hAlt hRed hPlan hc₀ hEq.toPDCode hc'

/-- The `3`-crossing right-handed trefoil diagram has Kauffman bracket span `12 = 4 * 3`. -/
theorem expSpan_kauffmanBracket_rightHandedTrefoil :
    PaperLib.LaurentPolynomial.expSpan
      (kauffmanBracket rightHandedTrefoilPDCode.toPDCode) = 12 := by
  rw [kauffmanBracket_def, ← PDCode.kauffmanSpread_def,
    PDCode.kauffmanSpread_rightHandedTrefoilPDCode]

/-- The `4`-crossing figure-eight knot diagram has Kauffman bracket span `16 = 4 * 4`. -/
theorem expSpan_kauffmanBracket_figureEight :
    PaperLib.LaurentPolynomial.expSpan (kauffmanBracket figureEightKnotPDCode.toPDCode) = 16 :=
  expSpan_kauffmanBracket_eq_four_mul_of_componentCount_le_one fig8_isAlternating
    fig8_isReduced fig8_isPlanar fig8_crossingless (by rw [fig8_componentCount])

/-- **Unconditional `3`-crossing minimality of the right-handed trefoil (unoriented)**: every
PD-code `D' : PDCode m` unoriented Reidemeister equivalent to `rightHandedTrefoilPDCode.toPDCode`
satisfies `3 ≤ m`. -/
theorem le_crossing_of_reidemeisterEquiv_rightHandedTrefoil {m : ℕ} {D' : PDCode m}
    (hEq : PDCode.ReidemeisterEquiv rightHandedTrefoilPDCode.toPDCode D') : 3 ≤ m := by
  have hc' : D'.componentCount ≤ 1 := by
    rw [← hEq.componentCount_eq, rightHandedTrefoilPDCode_componentCount]
  exact taitFirstConjecture_crossing_minimality PDCode.isAlternating_rightHandedTrefoilPDCode
    PDCode.isReduced_rightHandedTrefoilPDCode isPlanar_rightHandedTrefoilPDCode
    rightHandedTrefoilPDCode_crossinglessComponentCount hEq hc'

/-- **Unconditional `4`-crossing minimality of the figure-eight knot (unoriented)**: every
PD-code `D' : PDCode m` unoriented Reidemeister equivalent to `figureEightKnotPDCode.toPDCode`
satisfies `4 ≤ m`. -/
theorem le_crossing_of_reidemeisterEquiv_figureEight {m : ℕ} {D' : PDCode m}
    (hEq : PDCode.ReidemeisterEquiv figureEightKnotPDCode.toPDCode D') : 4 ≤ m := by
  have hc' : D'.componentCount ≤ 1 := by
    rw [← hEq.componentCount_eq, fig8_componentCount]
  exact taitFirstConjecture_crossing_minimality fig8_isAlternating fig8_isReduced fig8_isPlanar
    fig8_crossingless hEq hc'

/-- **Unconditional `3`-crossing minimality of the right-handed trefoil (oriented)**. -/
theorem le_crossing_of_oriented_reidemeisterEquiv_rightHandedTrefoil {m : ℕ}
    {D' : OrientedPDCode m} (hEq : OrientedPDCode.ReidemeisterEquiv rightHandedTrefoilPDCode D') :
    3 ≤ m :=
  le_crossing_of_reidemeisterEquiv_rightHandedTrefoil hEq.toPDCode

/-- **Unconditional `4`-crossing minimality of the figure-eight knot (oriented)**. -/
theorem le_crossing_of_oriented_reidemeisterEquiv_figureEight {m : ℕ}
    {D' : OrientedPDCode m}
    (hEq : OrientedPDCode.ReidemeisterEquiv figureEightKnotPDCode D') :
    4 ≤ m :=
  le_crossing_of_reidemeisterEquiv_figureEight hEq.toPDCode

/-- Sharpness of reducedness in KMT: `PDCode.kink` is alternating and planar (`n = 1`), fails
reducedness, and has span `0 < 4 * 1`. -/
theorem kmt_reducedness_sharpness_kink :
    PDCode.kink.IsAlternating ∧ PDCode.kink.IsPlanar ∧ ¬ PDCode.kink.IsReduced ∧
      PaperLib.LaurentPolynomial.expSpan (kauffmanBracket PDCode.kink) = 0 := by
  refine ⟨PDCode.isAlternating_kink, PDCode.isPlanar_kink, PDCode.not_isReduced_kink, ?_⟩
  rw [kauffmanBracket_def, ← PDCode.kauffmanSpread_def, PDCode.kauffmanSpread_kink]

/-- Sharpness of planarity in KMT: `toroidalGridLink.toPDCode` is alternating and reduced (`n = 4`),
fails planarity, and has span `12 < 4 * 4`. -/
theorem kmt_planarity_sharpness_toroidalGridLink :
    OrientedPDCode.toroidalGridLink.toPDCode.IsAlternating ∧
      OrientedPDCode.toroidalGridLink.toPDCode.IsReduced ∧
      ¬ OrientedPDCode.toroidalGridLink.toPDCode.IsPlanar ∧
      PaperLib.LaurentPolynomial.expSpan
        (kauffmanBracket OrientedPDCode.toroidalGridLink.toPDCode) = 12 := by
  refine ⟨OrientedPDCode.isAlternating_toroidalGridLink, OrientedPDCode.isReduced_toroidalGridLink,
    OrientedPDCode.not_isPlanar_toroidalGridLink, ?_⟩
  rw [kauffmanBracket_def, ← PDCode.kauffmanSpread_def,
    OrientedPDCode.kauffmanSpread_toroidalGridLink]

/-- **Bundled Kauffman–Murasugi–Thistlethwaite span and Tait first conjecture theorem**:
combines the alternating `4n` span theorem, the adequate `2n + 2(s_A + s_B - 2)` span theorem,
Tait's first crossing-number minimality theorem, and unconditional crossing-minimality witnesses
for the trefoil (`3 ≤ m`) and figure-eight (`4 ≤ m`) knots. -/
theorem kauffmanMurasugi_alternatingSpan :
    (∀ {n : ℕ} {D : PDCode n},
      D.IsAlternating → D.IsReduced → D.IsPlanar →
        D.crossinglessComponentCount = 0 →
        Nat.card D.toPermutationTriple.MonodromyOrbit ≤ 1 →
        PaperLib.LaurentPolynomial.expSpan (kauffmanBracket D) = 4 * n) ∧
    (∀ {n : ℕ} {D : PDCode n},
      D.IsAdequate → 0 < D.componentCount →
        PaperLib.LaurentPolynomial.expSpan (kauffmanBracket D) =
          2 * n + 2 * (D.allALoopCount + D.allBLoopCount - 2)) ∧
    (∀ {n m : ℕ} {D : PDCode n} {D' : PDCode m},
      D.IsAlternating → D.IsReduced → D.IsPlanar →
        D.crossinglessComponentCount = 0 →
        PDCode.ReidemeisterEquiv D D' → D'.componentCount ≤ 1 →
        n ≤ m) ∧
    (∀ {m : ℕ} {D' : PDCode m},
      PDCode.ReidemeisterEquiv rightHandedTrefoilPDCode.toPDCode D' → 3 ≤ m) ∧
    (∀ {m : ℕ} {D' : PDCode m},
      PDCode.ReidemeisterEquiv figureEightKnotPDCode.toPDCode D' → 4 ≤ m) :=
  ⟨fun hAlt hRed hPlan hc₀ hConn ↦
      expSpan_kauffmanBracket_eq_four_mul hAlt hRed hPlan hc₀ hConn,
   fun hAdq hc ↦ expSpan_kauffmanBracket_eq_of_isAdequate hAdq hc,
   fun hAlt hRed hPlan hc₀ hEq hc' ↦
      taitFirstConjecture_crossing_minimality hAlt hRed hPlan hc₀ hEq hc',
   fun hEq ↦ le_crossing_of_reidemeisterEquiv_rightHandedTrefoil hEq,
   fun hEq ↦ le_crossing_of_reidemeisterEquiv_figureEight hEq⟩

end PaperLib.KnotTheory.QuandleKauffmanSurface
