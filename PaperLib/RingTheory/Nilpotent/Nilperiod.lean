/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Noncommutative.Commutativity.Basic
public import PaperLib.RingTheory.Nilpotent.ReducedHierarchy
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Basic

import Mathlib.Algebra.Algebra.Unitization
import Mathlib.Tactic.Abel

/-!
# Nilperiod Rings, Non-Unital NI-Rings, and the Nilperiod-NI Conjecture

This module defines nilperiod associative non-unital rings (`PaperLib.Ring.IsNilperiod`),
non-unital NI-rings (`PaperLib.Ring.IsNonUnitalNI`), the canonical two-sided ideal of nilpotent
elements (`PaperLib.Ring.nonUnitalNilpotentIdeal`), and the open nilperiod-NI conjecture
(`PaperLib.Ring.NilperiodIsNIConjecture`), together with separating examples (`ZMod 4`,
`DualNumber ℤ`, and `Matrix (Fin 2) (Fin 2) ℚ`). The open conjecture
`PaperLib.Ring.NilperiodIsNIConjecture` is formulated as a `Prop` predicate passed explicitly as
an assumption in conditional results.

## Main definitions

- `PaperLib.Ring.IsNilperiod`: a non-unital ring in which every nonzero nilpotent element `r`
  satisfies `(x + r) ^ n = x ^ n` for some `n : ℕ+` and all `x`.
- `PaperLib.Ring.IsNonUnitalNI`: a non-unital ring whose nilpotent elements form the carrier of a
  two-sided ideal.
- `PaperLib.Ring.nonUnitalNilpotentIdeal`: the canonical two-sided ideal of nilpotent elements in a
  non-unital NI-ring.
- `PaperLib.Ring.NilperiodIsNIConjecture`: the open conjecture asserting that every nilperiod
  associative non-unital ring is a non-unital NI-ring.

## Main results

- `PaperLib.Ring.isNilperiod_def`, `PaperLib.Ring.isNilperiod_iff`,
  `PaperLib.Ring.isNilperiod_iff_forall_nilpotent`,
  `PaperLib.Ring.IsNilperiod.of_isNonUnitalReduced`: characterizations of nilperiod rings and
  vacuous validity for non-unital reduced rings.
- `PaperLib.Ring.isNonUnitalNI_def`, `PaperLib.Ring.isNonUnitalNI_iff_closure`,
  `PaperLib.Ring.isNonUnitalNI_iff_add_and_mul_mem`, `PaperLib.Ring.isNonUnitalNI_iff_isNI`,
  `PaperLib.Ring.IsNonUnitalNI.of_nonUnitalCommRing`,
  `PaperLib.Ring.coe_nonUnitalNilpotentIdeal`,
  `PaperLib.Ring.mem_nonUnitalNilpotentIdeal_iff`: ideal-closure characterizations of non-unital
  NI-rings, agreement with `Ring.IsNI` on unital rings, and validity for commutative non-unital
  rings.
- `PaperLib.Ring.nilperiodIsNIConjecture_def`, `PaperLib.Ring.nilperiodIsNIConjecture_iff`,
  `PaperLib.Ring.isNI_of_isNilperiod_of_nilperiodIsNIConjecture`: characterization of the
  conjecture and its conditional unital consequence.
- `PaperLib.Ring.isNilperiod_zmod_four`, `PaperLib.Ring.isNonUnitalNI_zmod_four`,
  `PaperLib.Ring.exists_ne_zero_nilpotent_zmod_four`,
  `PaperLib.Ring.isNonUnitalNI_dualNumber_int`, `PaperLib.Ring.not_isNilperiod_dualNumber_int`,
  `PaperLib.Ring.not_isNonUnitalNI_matrix_fin_two_rat`,
  `PaperLib.Ring.not_isNilperiod_matrix_fin_two_rat`: base-case and strict-separation witnesses.

## References

- G. Marks, *A taxonomy of 2-primal rings*, J. Algebra **266** (2003), 494–520,
  `doi:10.1016/s0021-8693(03)00301-6`.
- B. J. Gardner and R. Wiegandt, *Radical Theory of Rings*, CRC Press, 2003,
  `doi:10.1201/9780203913352`, ISBN 9781135522155.
- T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics,
  Springer-Verlag, New York, 2001, `doi:10.1007/978-1-4419-8616-0`.
- N. Jacobson, *Structure of Rings*, Amer. Math. Soc. Colloq. Publ. **37**, 1956, Zbl 0073.02002.

## Tags

nilperiod ring, NI ring, nilpotent elements, non-unital ring, two-sided ideal
-/

public section

open Semigroup

namespace PaperLib

namespace Ring

/-! ### 1. Nilperiod Non-Unital Rings -/

section Nilperiod

/-- A non-unital associative ring `R` is *nilperiod* if every nonzero nilpotent element `r ∈ R`
is a period of some positive power map `x ↦ x^n` (`(x + r)^n = x^n` for all `x ∈ R`). -/
@[expose] def IsNilperiod (R : Type*) [NonUnitalRing R] : Prop :=
  ∀ r : R, (∃ k : ℕ+, ppow r k = 0) → r ≠ 0 → ∃ n : ℕ+, ∀ x : R, ppow (x + r) n = ppow x n

/-- Definitional unfolding of `PaperLib.Ring.IsNilperiod`. -/
lemma isNilperiod_def (R : Type*) [NonUnitalRing R] :
    IsNilperiod R =
      (∀ r : R, (∃ k : ℕ+, ppow r k = 0) → r ≠ 0 → ∃ n : ℕ+, ∀ x : R, ppow (x + r) n = ppow x n) :=
  rfl

/-- Characterization of `PaperLib.Ring.IsNilperiod R`. -/
theorem isNilperiod_iff {R : Type*} [NonUnitalRing R] :
    IsNilperiod R ↔
      ∀ r : R, (∃ k : ℕ+, ppow r k = 0) → r ≠ 0 → ∃ n : ℕ+, ∀ x : R, ppow (x + r) n = ppow x n :=
  Iff.rfl

/-- Equivalent characterization of `PaperLib.Ring.IsNilperiod R` quantified over all nilpotent
elements (including `0`). -/
theorem isNilperiod_iff_forall_nilpotent {R : Type*} [NonUnitalRing R] :
    IsNilperiod R ↔
      ∀ r : R, (∃ k : ℕ+, ppow r k = 0) → ∃ n : ℕ+, ∀ x : R, ppow (x + r) n = ppow x n := by
  rw [isNilperiod_iff]
  refine ⟨fun h r hr ↦ ?_, fun h r hr _ ↦ h r hr⟩
  by_cases hr0 : r = 0
  · subst hr0
    exact ⟨1, fun x ↦ by rw [add_zero]⟩
  · exact h r hr hr0

/-- Every non-unital reduced ring is vacuously nilperiod (it has no nonzero nilpotent elements). -/
theorem IsNilperiod.of_isNonUnitalReduced (R : Type*) [NonUnitalRing R] [IsNonUnitalReduced R] :
    IsNilperiod R := fun _ ⟨_, hk⟩ hne ↦ absurd (eq_zero_of_ppow_eq_zero hk) hne

end Nilperiod

/-! ### 2. Non-Unital NI-Rings and the Nilpotent Two-Sided Ideal -/

section NonUnitalNI

private lemma ppow_zero_self {R : Type*} [SemigroupWithZero R] (n : ℕ+) :
    ppow (0 : R) n = 0 :=
  PNat.recOn n rfl fun _ ih ↦ by rw [ppow_succ, ih, zero_mul]

private lemma isNilpotent_neg_ppow {R : Type*} [NonUnitalRing R] {x : R}
    (hx : ∃ n : ℕ+, ppow x n = 0) : ∃ n : ℕ+, ppow (-x) n = 0 := by
  obtain ⟨n, hn⟩ := hx
  have heven : Even ((2 * n : ℕ+) : ℕ) := by
    rw [PNat.mul_coe]
    exact even_two_mul _
  exact ⟨2 * n, by rw [ppow_neg_of_even x heven, mul_comm 2 n, ppow_mul, hn, ppow_zero_self]⟩

private lemma unitizationInr_ppow {R : Type*} [NonUnitalRing R] (x : R) (k : ℕ+) :
    Unitization.inrNonUnitalAlgHom ℤ R (ppow x k) =
      (Unitization.inrNonUnitalAlgHom ℤ R x) ^ (k : ℕ) :=
  PNat.recOn k (by simp) fun _ ih ↦ by
    rw [ppow_succ, map_mul, ih, PNat.add_coe, PNat.one_coe, pow_succ]

private lemma isNilpotent_iff_exists_ppow_eq_zero {R : Type*} [MonoidWithZero R] {x : R} :
    IsNilpotent x ↔ ∃ n : ℕ+, ppow x n = 0 := by
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ⟨(n : ℕ), by rwa [← ppow_eq_pow]⟩⟩
  rcases n with _ | n
  · have h10 : (1 : R) = 0 := by simpa using hn
    exact ⟨1, by rw [ppow_one, ← mul_one x, h10, mul_zero]⟩
  · let np : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
    exact ⟨np, by rw [ppow_eq_pow]; exact hn⟩

/-- A non-unital associative ring `R` is a *non-unital NI-ring* if its set of nilpotent elements
`{x : R | ∃ n : ℕ+, ppow x n = 0}` is the carrier of a two-sided ideal of `R`. -/
@[expose] def IsNonUnitalNI (R : Type*) [NonUnitalRing R] : Prop :=
  ∃ I : TwoSidedIdeal R, (I : Set R) = {x : R | ∃ n : ℕ+, ppow x n = 0}

/-- Definitional unfolding of `PaperLib.Ring.IsNonUnitalNI`. -/
lemma isNonUnitalNI_def (R : Type*) [NonUnitalRing R] :
    IsNonUnitalNI R = (∃ I : TwoSidedIdeal R, (I : Set R) = {x : R | ∃ n : ℕ+, ppow x n = 0}) :=
  rfl

/-- Characterization of `PaperLib.Ring.IsNonUnitalNI R` by closure of the nilpotent set under `0`,
addition, negation, and left and right multiplication by `R`. -/
theorem isNonUnitalNI_iff_closure {R : Type*} [NonUnitalRing R] :
    IsNonUnitalNI R ↔
      (∃ n : ℕ+, ppow (0 : R) n = 0) ∧
        (∀ ⦃a b : R⦄, (∃ n : ℕ+, ppow a n = 0) → (∃ n : ℕ+, ppow b n = 0) →
          ∃ n : ℕ+, ppow (a + b) n = 0) ∧
        (∀ ⦃a : R⦄, (∃ n : ℕ+, ppow a n = 0) → ∃ n : ℕ+, ppow (-a) n = 0) ∧
        (∀ (r : R) ⦃a : R⦄, (∃ n : ℕ+, ppow a n = 0) → ∃ n : ℕ+, ppow (r * a) n = 0) ∧
        (∀ (r : R) ⦃a : R⦄, (∃ n : ℕ+, ppow a n = 0) → ∃ n : ℕ+, ppow (a * r) n = 0) := by
  refine ⟨fun ⟨I, hI⟩ ↦ ?_, fun ⟨h0, hadd, hneg, hleft, hright⟩ ↦ ?_⟩
  · have hmem : ∀ {x : R}, (∃ n : ℕ+, ppow x n = 0) ↔ x ∈ I := fun {x} ↦ by
      rw [← SetLike.mem_coe, hI]; rfl
    exact ⟨hmem.mpr (zero_mem I),
      fun {_ _} ha hb ↦ hmem.mpr (add_mem (hmem.mp ha) (hmem.mp hb)),
      fun {_} ha ↦ hmem.mpr (neg_mem (hmem.mp ha)),
      fun r {_} ha ↦ hmem.mpr (I.mul_mem_left r _ (hmem.mp ha)),
      fun r {_} ha ↦ hmem.mpr (I.mul_mem_right _ r (hmem.mp ha))⟩
  · refine ⟨TwoSidedIdeal.mk' {x : R | ∃ n : ℕ+, ppow x n = 0} h0 (fun ha hb ↦ hadd ha hb)
      (fun ha ↦ hneg ha) (fun {r _} ha ↦ hleft r ha) (fun {_ r} ha ↦ hright r ha), ?_⟩
    ext x
    exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

/-- Streamlined closure characterization of `PaperLib.Ring.IsNonUnitalNI R`: closure of the
nilpotent set under addition and left and right multiplication by `R`. -/
theorem isNonUnitalNI_iff_add_and_mul_mem {R : Type*} [NonUnitalRing R] :
    IsNonUnitalNI R ↔
      (∀ ⦃a b : R⦄, (∃ n : ℕ+, ppow a n = 0) → (∃ n : ℕ+, ppow b n = 0) →
        ∃ n : ℕ+, ppow (a + b) n = 0) ∧
        (∀ (r : R) ⦃a : R⦄, (∃ n : ℕ+, ppow a n = 0) → ∃ n : ℕ+, ppow (r * a) n = 0) ∧
        (∀ (r : R) ⦃a : R⦄, (∃ n : ℕ+, ppow a n = 0) → ∃ n : ℕ+, ppow (a * r) n = 0) := by
  rw [isNonUnitalNI_iff_closure]
  exact ⟨fun ⟨_, hadd, _, hleft, hright⟩ ↦ ⟨hadd, hleft, hright⟩,
    fun ⟨hadd, hleft, hright⟩ ↦ ⟨⟨1, rfl⟩, hadd, fun {_} ↦ isNilpotent_neg_ppow, hleft, hright⟩⟩

/-- On any unital ring `R`, `PaperLib.Ring.IsNonUnitalNI R` coincides with `Ring.IsNI R`. -/
@[simp, grind =] theorem isNonUnitalNI_iff_isNI {R : Type*} [Ring R] :
    IsNonUnitalNI R ↔ _root_.Ring.IsNI R := by
  rw [isNonUnitalNI_iff_add_and_mul_mem, _root_.Ring.isNI_iff_add_and_mul_mem]
  simp only [isNilpotent_iff_exists_ppow_eq_zero]

/-- Every commutative non-unital ring is a non-unital NI-ring. -/
theorem IsNonUnitalNI.of_nonUnitalCommRing (R : Type*) [NonUnitalCommRing R] :
    IsNonUnitalNI R := by
  have hmul : ∀ (u v : R) (k : ℕ+), ppow (u * v) k = ppow u k * ppow v k := fun u v k ↦
    PNat.recOn k rfl fun _ ih ↦ by rw [ppow_succ, ih, ppow_succ, ppow_succ]; ac_rfl
  refine isNonUnitalNI_iff_add_and_mul_mem.mpr ⟨fun {a b} ⟨m, hm⟩ ⟨n, hn⟩ ↦ ?_,
    fun r _ ⟨n, hn⟩ ↦ ⟨n, by rw [hmul, hn, mul_zero]⟩,
    fun r _ ⟨n, hn⟩ ↦ ⟨n, by rw [hmul, hn, zero_mul]⟩⟩
  let φ := Unitization.inrNonUnitalAlgHom ℤ R
  obtain ⟨k, hk⟩ := (Commute.all (φ a) (φ b)).isNilpotent_add
    ⟨(m : ℕ), by rw [← unitizationInr_ppow, hm, map_zero]⟩
    ⟨(n : ℕ), by rw [← unitizationInr_ppow, hn, map_zero]⟩
  rcases k with _ | k
  · refine ⟨1, Unitization.inr_injective (R := ℤ) ?_⟩
    have h10 : (1 : Unitization ℤ R) = 0 := by rw [pow_zero] at hk; exact hk
    change φ (ppow (a + b) 1) = φ 0
    rw [ppow_one, map_add, ← mul_one (φ a + φ b), h10, mul_zero, map_zero]
  · let kp : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    refine ⟨kp, Unitization.inr_injective (R := ℤ) ?_⟩
    change φ (ppow (a + b) kp) = φ 0
    rw [unitizationInr_ppow, map_add, map_zero]
    exact hk

/-- The canonical two-sided ideal of all nilpotent elements in a non-unital NI-ring `R`. -/
@[expose] noncomputable def nonUnitalNilpotentIdeal {R : Type*} [NonUnitalRing R]
    (h : IsNonUnitalNI R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {x : R | ∃ n : ℕ+, ppow x n = 0} ⟨1, rfl⟩
    (fun ha hb ↦ (isNonUnitalNI_iff_closure.mp h).2.1 ha hb)
    (fun ha ↦ (isNonUnitalNI_iff_closure.mp h).2.2.1 ha)
    (fun {r _} ha ↦ (isNonUnitalNI_iff_closure.mp h).2.2.2.1 r ha)
    (fun {_ r} ha ↦ (isNonUnitalNI_iff_closure.mp h).2.2.2.2 r ha)

/-- Definitional carrier equality for `PaperLib.Ring.nonUnitalNilpotentIdeal h`. -/
theorem coe_nonUnitalNilpotentIdeal {R : Type*} [NonUnitalRing R] (h : IsNonUnitalNI R) :
    (nonUnitalNilpotentIdeal h : Set R) = {x : R | ∃ n : ℕ+, ppow x n = 0} := by
  ext x
  exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

/-- Membership in `PaperLib.Ring.nonUnitalNilpotentIdeal h` is equivalent to nilpotence. -/
@[grind =] theorem mem_nonUnitalNilpotentIdeal_iff {R : Type*} [NonUnitalRing R]
    (h : IsNonUnitalNI R) {x : R} :
    x ∈ nonUnitalNilpotentIdeal h ↔ ∃ n : ℕ+, ppow x n = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

end NonUnitalNI

/-! ### 3. The Nilperiod-NI Conjecture -/

section Conjecture

universe u

/-- **Nilperiod-NI Conjecture**: every nilperiod associative non-unital ring is a non-unital
NI-ring (that is, its nilpotent elements form a two-sided ideal). -/
@[expose] def NilperiodIsNIConjecture : Prop :=
  ∀ (R : Type u) [NonUnitalRing R], IsNilperiod R → IsNonUnitalNI R

/-- Definitional unfolding of `PaperLib.Ring.NilperiodIsNIConjecture`. -/
lemma nilperiodIsNIConjecture_def :
    NilperiodIsNIConjecture.{u} =
      (∀ (R : Type u) [NonUnitalRing R], IsNilperiod R → IsNonUnitalNI R) :=
  rfl

/-- Characterization of `PaperLib.Ring.NilperiodIsNIConjecture`. -/
theorem nilperiodIsNIConjecture_iff :
    NilperiodIsNIConjecture.{u} ↔
      ∀ (R : Type u) [NonUnitalRing R], IsNilperiod R → IsNonUnitalNI R :=
  Iff.rfl

/-- Conditional unital consequence: assuming `PaperLib.Ring.NilperiodIsNIConjecture.{u}`, every
nilperiod unital ring `R : Type u` is an NI-ring (`Ring.IsNI R`). -/
theorem isNI_of_isNilperiod_of_nilperiodIsNIConjecture (hconj : NilperiodIsNIConjecture.{u})
    {R : Type u} [Ring R] (hper : IsNilperiod R) : _root_.Ring.IsNI R :=
  isNonUnitalNI_iff_isNI.mp (hconj R hper)

end Conjecture

/-! ### 4. Base-Case and Separation Witnesses -/

section Witnesses

private lemma one_add_pow_of_mul_self_eq_zero {A : Type*} [Ring A] {e : A}
    (he : e * e = 0) (m : ℕ) : (1 + e) ^ m = 1 + m • e := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, mul_add, mul_one, add_mul, one_mul, smul_mul_assoc, he, smul_zero,
      add_zero, succ_nsmul]
    abel

/-- `ZMod 4` is a nilperiod ring (`(x + 2)^2 = x^2` for all `x : ZMod 4`). -/
theorem isNilperiod_zmod_four : IsNilperiod (ZMod 4) := by
  intro r ⟨k, hk⟩ hne
  have hlt : r.val < 4 := r.val_lt
  have hcast : r = (r.val : ZMod 4) := (ZMod.natCast_zmod_val r).symm
  have hv : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 := by omega
  rcases hv with h | h | h | h <;> rw [h] at hcast <;> subst hcast
  · exact absurd rfl hne
  · exfalso
    rw [Nat.cast_one, ppow_eq_pow, one_pow] at hk
    exact absurd hk (by decide)
  · refine ⟨2, fun x ↦ ?_⟩
    change (x + (2 : ZMod 4)) * (x + (2 : ZMod 4)) = x * x
    have h4 : ((4 : ℕ) : ZMod 4) = 0 := ZMod.natCast_self 4
    calc (x + (2 : ZMod 4)) * (x + (2 : ZMod 4))
        = x * x + ((4 : ℕ) : ZMod 4) * x + ((4 : ℕ) : ZMod 4) := by push_cast; ring
      _ = x * x := by rw [h4, zero_mul, add_zero, add_zero]
  · exfalso
    have : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
    have hu3 : IsUnit ((3 : ℕ) : ZMod 4) := ⟨⟨3, 3, by decide, by decide⟩, rfl⟩
    exact hu3.not_isNilpotent ⟨(k : ℕ), by rwa [← ppow_eq_pow]⟩

/-- `ZMod 4` is a non-unital NI-ring (being commutative). -/
theorem isNonUnitalNI_zmod_four : IsNonUnitalNI (ZMod 4) :=
  IsNonUnitalNI.of_nonUnitalCommRing (ZMod 4)

/-- `ZMod 4` has a nonzero nilpotent element (`2 ≠ 0` with `2^2 = 0`). -/
theorem exists_ne_zero_nilpotent_zmod_four :
    ∃ r : ZMod 4, r ≠ 0 ∧ ∃ k : ℕ+, ppow r k = 0 :=
  ⟨2, by decide, 2, by decide⟩

/-- `DualNumber ℤ` is a non-unital NI-ring (being commutative). -/
theorem isNonUnitalNI_dualNumber_int : IsNonUnitalNI (DualNumber ℤ) :=
  IsNonUnitalNI.of_nonUnitalCommRing (DualNumber ℤ)

/-- `DualNumber ℤ` is not nilperiod: the nonzero nilpotent element `DualNumber.eps` has infinite
additive order, so `(1 + DualNumber.eps)^n = 1 + n • DualNumber.eps ≠ 1` for every `n ≥ 1`.
Hence `PaperLib.Ring.IsNonUnitalNI` does not imply `PaperLib.Ring.IsNilperiod`. -/
theorem not_isNilperiod_dualNumber_int : ¬ IsNilperiod (DualNumber ℤ) := by
  intro hper
  have heps_nil : ∃ k : ℕ+, ppow (DualNumber.eps : DualNumber ℤ) k = 0 :=
    ⟨2, by rw [ppow_eq_pow]; exact DualNumber.eps_pow_two⟩
  have heps_ne : (DualNumber.eps : DualNumber ℤ) ≠ 0 := fun h0 ↦
    one_ne_zero (show (1 : ℤ) = 0 by simpa using congr_arg TrivSqZeroExt.snd h0)
  obtain ⟨n, hn⟩ := hper DualNumber.eps heps_nil heps_ne
  have h1 := hn (1 : DualNumber ℤ)
  rw [ppow_eq_pow, ppow_eq_pow, one_pow,
    one_add_pow_of_mul_self_eq_zero DualNumber.eps_mul_eps (n : ℕ)] at h1
  have hsnd := congr_arg TrivSqZeroExt.snd h1
  change (0 : ℤ) + ((n : ℕ) • (1 : ℤ)) = 0 at hsnd
  rw [zero_add, nsmul_eq_mul, mul_one, Int.natCast_eq_zero] at hsnd
  exact n.pos.ne' hsnd

/-- `Matrix (Fin 2) (Fin 2) ℚ` is not a non-unital NI-ring (its nilpotent matrices do not close
under addition). -/
theorem not_isNonUnitalNI_matrix_fin_two_rat : ¬ IsNonUnitalNI (Matrix (Fin 2) (Fin 2) ℚ) := by
  rw [isNonUnitalNI_iff_isNI]
  exact Matrix.not_isNI_fin_two_rat

/-- `Matrix (Fin 2) (Fin 2) ℚ` is not nilperiod: the elementary nilpotent matrix `E_{01}` satisfies
`(I + E_{01})^n_{01} = n ≠ 0` in characteristic zero. -/
theorem not_isNilperiod_matrix_fin_two_rat : ¬ IsNilperiod (Matrix (Fin 2) (Fin 2) ℚ) := by
  intro hper
  let e01 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
  have he01_sq : e01 * e01 = 0 :=
    Matrix.single_mul_single_of_ne (1 : ℚ) (0 : Fin 2) 1 0 (by decide) 1
  have he01_nil : ∃ k : ℕ+, ppow e01 k = 0 := ⟨2, he01_sq⟩
  have he01_ne : e01 ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [e01] using congrFun (congrFun h0 0) 1)
  obtain ⟨n, hn⟩ := hper e01 he01_nil he01_ne
  have h1 := hn (1 : Matrix (Fin 2) (Fin 2) ℚ)
  rw [ppow_eq_pow, ppow_eq_pow, one_pow, one_add_pow_of_mul_self_eq_zero he01_sq (n : ℕ)] at h1
  have h01 := congrFun (congrFun h1 0) 1
  have h101 : (1 : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 0 := by simp
  rw [Matrix.add_apply, h101, zero_add, Matrix.smul_apply] at h01
  simp only [nsmul_eq_mul, e01, Matrix.single_apply, and_self, ↓reduceIte, mul_one] at h01
  exact (Nat.cast_ne_zero.mpr n.pos.ne') h01

end Witnesses

end Ring

end PaperLib
