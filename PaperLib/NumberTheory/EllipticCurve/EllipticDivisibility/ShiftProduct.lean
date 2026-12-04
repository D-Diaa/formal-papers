/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.EllipticDivisibilitySequence
public import Mathlib.RingTheory.Ideal.Defs
public import PaperLib.NumberTheory.EllipticCurve.EllipticDivisibilitySequence.Complement

import PaperLib.NumberTheory.EllipticCurve.EllipticDivisibilitySequence.Scaling
import TauCeti.NumberTheory.EllipticDivisibilitySequence.Six

/-!
# Modular Shift-Product Identities, Closed-Form Terms, and Constant Sequence Laws

Building on `Mathlib.NumberTheory.EllipticDivisibilitySequence`,
`PaperLib.NumberTheory.EllipticCurve.EllipticDivisibilitySequence.{Complement,Scaling}`, and
`TauCeti.NumberTheory.EllipticDivisibilitySequence.Six`, this module establishes:

- the three-term shift-product identity `W (m + n) * W (m - n) * W 1 ^ 2 = ...` for general
  elliptic sequences over an arbitrary commutative ring, together with its `W 1 = 1`
  specialisation, modular ideal-membership and zero-shift product laws, and corollaries for
  `normEDS`;
- the expanded polynomial sixth term `PaperLib.EllipticDivisibility.normEDS_six_eq` and the
  `0`-step `ℕ`-indexed complement evaluation `PaperLib.EllipticDivisibility.complEDS'_zero_left`;
- exact `c ^ 4 = 0` characterizations for constant elliptic nets, elliptic sequences, and elliptic
  divisibility sequences over arbitrary and reduced commutative rings.

All results are proved unconditionally under standard Lean axioms.

## Main results

- `PaperLib.IsEllipticSequence.mul_add_mul_sub_mul_one_sq`,
  `PaperLib.IsEllipticSequence.mul_add_mul_sub_of_one_eq_one`: three-term shift-product identity
  for elliptic sequences over any commutative ring and when `W 1 = 1`.
- `PaperLib.IsEllipticSequence.mul_add_mul_sub_mem_ideal`,
  `PaperLib.IsEllipticSequence.mul_add_mul_sub_mem_ideal_of_one_eq_one`,
  `PaperLib.IsEllipticSequence.mul_add_mul_sub_eq_of_eq_zero`,
  `PaperLib.IsEllipticSequence.mul_add_mul_sub_eq_zero_of_eq_zero`: modular ideal-membership and
  zero-shift product laws for arbitrary elliptic sequences.
- `PaperLib.EllipticDivisibility.normEDS_add_mul_sub_eq`,
  `PaperLib.EllipticDivisibility.normEDS_add_mul_sub_mem_ideal`,
  `PaperLib.EllipticDivisibility.normEDS_add_mul_sub_eq_of_eq_zero`: Ward's three-term recurrence,
  ideal-membership, and zero-shift laws for `normEDS`.
- `PaperLib.EllipticDivisibility.normEDS_six_eq`,
  `PaperLib.EllipticDivisibility.complEDS'_zero_left`: expanded polynomial sixth term of `normEDS`
  and `ℕ`-step evaluation of `complEDS'` at `k = 0`.
- `PaperLib.IsEllipticNet.rel_const`, `PaperLib.IsEllipticNet.const_iff`,
  `PaperLib.IsEllipticNet.const_iff_of_isReduced`, `PaperLib.IsEllipticSequence.const_iff`,
  `PaperLib.IsEllipticSequence.const_iff_of_isReduced`, `PaperLib.IsEllipticDvdSequence.const_iff`,
  `PaperLib.IsEllipticDvdSequence.const_iff_of_isReduced`: constant-sequence classifications.

## References

* [M. Ward, *Memoir on elliptic divisibility sequences*][ward1948] (1948), American Journal of
  Mathematics 70(1), 31--74, doi:10.2307/2371930.
* [K. E. Stange, *Elliptic nets and elliptic curves*][stange2011] (2011), Algebra & Number Theory
  5(2), 197--229, doi:10.2140/ant.2011.5.197.

## Tags

elliptic net, elliptic sequence, elliptic divisibility sequence, shift product, Ward
-/

public section

namespace PaperLib

namespace IsEllipticNet

variable {R : Type*} [CommRing R]

/-- On any constant sequence `n ↦ c`, the four-index elliptic relator evaluates to `c ^ 4`. -/
@[scoped simp]
theorem rel_const (c : R) (p q r s : ℤ) :
    _root_.IsEllipticNet.rel (fun _ : ℤ ↦ c) p q r s = c ^ 4 := by
  simp only [_root_.IsEllipticNet.rel]
  ring1

/-- A constant sequence `n ↦ c` over a commutative ring is an elliptic net if and only if
`c ^ 4 = 0`. -/
theorem const_iff {c : R} : _root_.IsEllipticNet (fun _ : ℤ ↦ c) ↔ c ^ 4 = 0 := by
  refine ⟨fun h ↦ ?_, fun hc p q r s ↦ by rw [rel_const, hc]⟩
  simpa only [rel_const] using h 0 0 0 0

/-- Over a reduced commutative ring, a constant sequence `n ↦ c` is an elliptic net if and only if
`c = 0`. -/
theorem const_iff_of_isReduced [IsReduced R] {c : R} :
    _root_.IsEllipticNet (fun _ : ℤ ↦ c) ↔ c = 0 :=
  const_iff.trans (pow_eq_zero_iff (by decide : 4 ≠ 0))

end IsEllipticNet

namespace IsEllipticSequence

variable {R : Type*} [CommRing R] {W : ℤ → R}

/-- A constant sequence `n ↦ c` over a commutative ring is an elliptic sequence if and only if
`c ^ 4 = 0`. -/
theorem const_iff {c : R} : _root_.IsEllipticSequence (fun _ : ℤ ↦ c) ↔ c ^ 4 = 0 := by
  refine ⟨fun h ↦ ?_, fun hc p q r ↦ by rw [PaperLib.IsEllipticNet.rel_const, hc]⟩
  simpa only [PaperLib.IsEllipticNet.rel_const] using h 0 0 0

/-- Over a reduced commutative ring, a constant sequence `n ↦ c` is an elliptic sequence if and
only if `c = 0`. -/
theorem const_iff_of_isReduced [IsReduced R] {c : R} :
    _root_.IsEllipticSequence (fun _ : ℤ ↦ c) ↔ c = 0 :=
  const_iff.trans (pow_eq_zero_iff (by decide : 4 ≠ 0))

/-- Three-term shift-product identity for an elliptic sequence `W : ℤ → R`:
`W (m + n) * W (m - n) * W 1 ^ 2 =
W (m + 1) * W (m - 1) * W n ^ 2 - W (n + 1) * W (n - 1) * W m ^ 2`. -/
theorem mul_add_mul_sub_mul_one_sq (h : _root_.IsEllipticSequence W) (m n : ℤ) :
    W (m + n) * W (m - n) * W 1 ^ 2 =
      W (m + 1) * W (m - 1) * W n ^ 2 - W (n + 1) * W (n - 1) * W m ^ 2 := by
  have hrel := h m n 1
  simp only [_root_.IsEllipticNet.rel, add_zero] at hrel
  calc W (m + n) * W (m - n) * W 1 ^ 2
      = (W (m + n) * W (m - n) * W 1 * W 1 - W (m + 1) * W (m - 1) * W n * W n +
          W (n + 1) * W (n - 1) * W m * W m) +
        (W (m + 1) * W (m - 1) * W n ^ 2 - W (n + 1) * W (n - 1) * W m ^ 2) := by ring1
    _ = 0 + (W (m + 1) * W (m - 1) * W n ^ 2 - W (n + 1) * W (n - 1) * W m ^ 2) := by rw [hrel]
    _ = W (m + 1) * W (m - 1) * W n ^ 2 - W (n + 1) * W (n - 1) * W m ^ 2 := zero_add _

/-- Normalised (`W 1 = 1`) three-term shift-product identity for an elliptic sequence
`W : ℤ → R`. -/
theorem mul_add_mul_sub_of_one_eq_one (h : _root_.IsEllipticSequence W) (h1 : W 1 = 1)
    (m n : ℤ) :
    W (m + n) * W (m - n) =
      W (m + 1) * W (m - 1) * W n ^ 2 - W (n + 1) * W (n - 1) * W m ^ 2 := by
  simpa only [h1, one_pow, mul_one] using mul_add_mul_sub_mul_one_sq h m n

/-- For an elliptic sequence `W : ℤ → R` and an ideal `I : Ideal R`, if `W m ∈ I` and `W n ∈ I`,
then `W (m + n) * W (m - n) * W 1 ^ 2 ∈ I`. -/
theorem mul_add_mul_sub_mem_ideal (h : _root_.IsEllipticSequence W) {I : Ideal R} {m n : ℤ}
    (hm : W m ∈ I) (hn : W n ∈ I) :
    W (m + n) * W (m - n) * W 1 ^ 2 ∈ I := by
  rw [mul_add_mul_sub_mul_one_sq h m n]
  exact I.sub_mem
    (I.mul_mem_left (W (m + 1) * W (m - 1)) (I.pow_mem_of_mem hn 2 (by decide)))
    (I.mul_mem_left (W (n + 1) * W (n - 1)) (I.pow_mem_of_mem hm 2 (by decide)))

/-- For a normalised elliptic sequence `W : ℤ → R` with `W 1 = 1` and an ideal `I : Ideal R`, if
`W m ∈ I` and `W n ∈ I`, then `W (m + n) * W (m - n) ∈ I`. -/
theorem mul_add_mul_sub_mem_ideal_of_one_eq_one (h : _root_.IsEllipticSequence W) (h1 : W 1 = 1)
    {I : Ideal R} {m n : ℤ} (hm : W m ∈ I) (hn : W n ∈ I) :
    W (m + n) * W (m - n) ∈ I := by
  simpa only [h1, one_pow, mul_one] using mul_add_mul_sub_mem_ideal h hm hn

/-- For an elliptic sequence `W : ℤ → R`, if `W r = 0`, then
`W (r + m) * W (r - m) * W 1 ^ 2 = W (r + 1) * W (r - 1) * W m ^ 2` for every `m : ℤ`. -/
theorem mul_add_mul_sub_eq_of_eq_zero (h : _root_.IsEllipticSequence W) {r : ℤ} (hr : W r = 0)
    (m : ℤ) : W (r + m) * W (r - m) * W 1 ^ 2 = W (r + 1) * W (r - 1) * W m ^ 2 := by
  rw [mul_add_mul_sub_mul_one_sq h r m, hr]
  ring1

/-- For an elliptic sequence `W : ℤ → R`, if `W m = 0` and `W n = 0`, then
`W (m + n) * W (m - n) * W 1 ^ 2 = 0`. -/
theorem mul_add_mul_sub_eq_zero_of_eq_zero (h : _root_.IsEllipticSequence W) {m n : ℤ}
    (hm : W m = 0) (hn : W n = 0) : W (m + n) * W (m - n) * W 1 ^ 2 = 0 := by
  rw [mul_add_mul_sub_mul_one_sq h m n, hm, hn]
  ring1

end IsEllipticSequence

namespace IsEllipticDvdSequence

variable {R : Type*} [CommRing R]

/-- A constant sequence `n ↦ c` over a commutative ring is an elliptic divisibility sequence if
and only if `c ^ 4 = 0`. -/
theorem const_iff {c : R} : _root_.IsEllipticDvdSequence (fun _ : ℤ ↦ c) ↔ c ^ 4 = 0 :=
  ⟨fun h ↦ PaperLib.IsEllipticSequence.const_iff.mp h.1,
    fun hc ↦ ⟨PaperLib.IsEllipticSequence.const_iff.mpr hc, IsDvdSequence.const ℤ c⟩⟩

/-- Over a reduced commutative ring, a constant sequence `n ↦ c` is an elliptic divisibility
sequence if and only if `c = 0`. -/
theorem const_iff_of_isReduced [IsReduced R] {c : R} :
    _root_.IsEllipticDvdSequence (fun _ : ℤ ↦ c) ↔ c = 0 :=
  const_iff.trans (pow_eq_zero_iff (by decide : 4 ≠ 0))

end IsEllipticDvdSequence

namespace EllipticDivisibility

open PaperLib.EllipticDivisibilitySequence

section NormEDSShiftAndTerms

variable {R : Type*} [CommRing R]

/-- Ward's three-term recurrence identity for the canonical normalised elliptic divisibility
sequence `normEDS b c d`. -/
theorem normEDS_add_mul_sub_eq (b c d : R) (m n : ℤ) :
    normEDS b c d (m + n) * normEDS b c d (m - n) =
      normEDS b c d (m + 1) * normEDS b c d (m - 1) * normEDS b c d n ^ 2 -
        normEDS b c d (n + 1) * normEDS b c d (n - 1) * normEDS b c d m ^ 2 :=
  PaperLib.IsEllipticSequence.mul_add_mul_sub_of_one_eq_one
    (_root_.IsEllipticSequence.normEDS b c d) (normEDS_one b c d) m n

/-- For an ideal `I : Ideal R`, if `normEDS b c d m ∈ I` and `normEDS b c d n ∈ I`, then
`normEDS b c d (m + n) * normEDS b c d (m - n) ∈ I`. -/
theorem normEDS_add_mul_sub_mem_ideal {b c d : R} {I : Ideal R} {m n : ℤ}
    (hm : normEDS b c d m ∈ I) (hn : normEDS b c d n ∈ I) :
    normEDS b c d (m + n) * normEDS b c d (m - n) ∈ I :=
  PaperLib.IsEllipticSequence.mul_add_mul_sub_mem_ideal_of_one_eq_one
    (_root_.IsEllipticSequence.normEDS b c d) (normEDS_one b c d) hm hn

/-- If `normEDS b c d r = 0`, then
`normEDS b c d (r + m) * normEDS b c d (r - m) =
normEDS b c d (r + 1) * normEDS b c d (r - 1) * normEDS b c d m ^ 2` for every `m : ℤ`. -/
theorem normEDS_add_mul_sub_eq_of_eq_zero {b c d : R} {r : ℤ} (hr : normEDS b c d r = 0)
    (m : ℤ) :
    normEDS b c d (r + m) * normEDS b c d (r - m) =
      normEDS b c d (r + 1) * normEDS b c d (r - 1) * normEDS b c d m ^ 2 := by
  simpa only [normEDS_one, one_pow, mul_one] using
    PaperLib.IsEllipticSequence.mul_add_mul_sub_eq_of_eq_zero
      (_root_.IsEllipticSequence.normEDS b c d) hr m

/-- Closed form for the sixth term of a normalised elliptic divisibility sequence directly in terms
of `(b, c, d)`: `W₆(b, c, d) = (d * b ^ 4 - c ^ 3 - d ^ 2) * b * c`. -/
theorem normEDS_six_eq (b c d : R) : normEDS b c d 6 = (d * b ^ 4 - c ^ 3 - d ^ 2) * b * c := by
  rw [TauCeti.normEDS_six, normEDS_five]

/-- At `k = 0`, the `ℕ`-indexed complement sequence `complEDS' b c d 0 n` evaluates to `(n : R)`. -/
@[scoped simp, scoped grind =]
theorem complEDS'_zero_left (b c d : R) (n : ℕ) : complEDS' b c d 0 n = n := by
  rw [← complEDS_ofNat, complEDS_zero_left, Int.cast_natCast]

end NormEDSShiftAndTerms

section Separation

private lemma not_isEllipticSequence_const_one :
    ¬ _root_.IsEllipticSequence (fun _ : ℤ ↦ (1 : ℤ)) :=
  fun h ↦ one_ne_zero (PaperLib.IsEllipticSequence.const_iff_of_isReduced.mp h)

private lemma normEDS_one_two_neg_one_five : normEDS (1 : ℤ) 2 (-1) 5 = -9 := by
  rw [normEDS_five]
  norm_num

private lemma normEDS_one_two_neg_one_ne_mul (a : ℤ) :
    normEDS (1 : ℤ) 2 (-1) ≠ fun n ↦ a * n := by
  intro h
  have h1 : normEDS (1 : ℤ) 2 (-1) 1 = a * 1 := congrFun h 1
  have h5 : normEDS (1 : ℤ) 2 (-1) 5 = a * 5 := congrFun h 5
  rw [normEDS_one] at h1
  rw [normEDS_one_two_neg_one_five] at h5
  omega

-- Sanity checks on `ℤ` witnesses: constant `1` separates `IsDvdSequence` from elliptic sequences
-- and elliptic nets, while `normEDS 1 2 (-1)` evaluates to `-9` at `5`.
example :
    IsDvdSequence (fun _ : ℤ ↦ (1 : ℤ)) ∧
      ¬ _root_.IsEllipticSequence (fun _ : ℤ ↦ (1 : ℤ)) ∧
      ¬ _root_.IsEllipticNet (fun _ : ℤ ↦ (1 : ℤ)) ∧
      ¬ _root_.IsEllipticDvdSequence (fun _ : ℤ ↦ (1 : ℤ)) :=
  ⟨IsDvdSequence.const ℤ 1, not_isEllipticSequence_const_one,
    fun h ↦ not_isEllipticSequence_const_one h.isEllipticSequence,
    fun h ↦ not_isEllipticSequence_const_one h.1⟩

example : normEDS (1 : ℤ) 2 (-1) 5 = -9 ∧ ∀ a : ℤ, normEDS (1 : ℤ) 2 (-1) ≠ fun n ↦ a * n :=
  ⟨normEDS_one_two_neg_one_five, normEDS_one_two_neg_one_ne_mul⟩

end Separation

end EllipticDivisibility

end PaperLib
