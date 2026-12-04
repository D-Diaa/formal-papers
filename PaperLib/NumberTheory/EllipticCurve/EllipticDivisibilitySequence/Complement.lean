/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.NumberTheory.EllipticDivisibilitySequence.Universal

import TauCeti.NumberTheory.EllipticDivisibilitySequence.NormEDS

/-!
# Complement Subsequences and Cocycle Identities

For a normalised elliptic divisibility sequence `W = normEDS b c d` over a commutative ring `R`
and an integer step `k : ℤ`, the complement sequence `complEDS b c d k : ℤ → R` satisfies
`W k * complEDS b c d k n = W (n * k)` for all `n : ℤ`. This module evaluates `complEDS` at small
indices and boundary multipliers, proves nonvanishing of the universal complement sequences over
`MvPolynomial NormEDSParam ℤ`, establishes Ward's subsequence re-normalisation identity identifying
`complEDS b c d k` with the canonical normalised elliptic divisibility sequence on re-normalised
parameters, and deduces the multiplicative cocycle and iterated complement laws.

All results are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.EllipticDivisibilitySequence.complEDS_two`: the `k`-complement at `2` agrees with
  `complEDS₂ b c d k`.
* `PaperLib.EllipticDivisibilitySequence.complEDS_three`: explicit formula for the `k`-complement
  at `3`.
* `PaperLib.EllipticDivisibilitySequence.complEDS_four`: the `k`-complement at `4` factors as
  `complEDS₂ b c d (2 * k) * complEDS₂ b c d k`.
* `PaperLib.EllipticDivisibilitySequence.complEDS_zero_left`: the `0`-complement is the integer
  cast `n ↦ (n : R)`.
* `PaperLib.EllipticDivisibilitySequence.complEDS_one_left`: the `1`-complement agrees with
  `normEDS b c d`.
* `PaperLib.EllipticDivisibilitySequence.complEDS_neg_left`: the complement sequence is even in
  the step parameter `k`.
* `PaperLib.EllipticDivisibilitySequence.universalComplEDS₂_ne_zero`: nonvanishing of the
  universal `2`-complement at every `k : ℤ`.
* `PaperLib.EllipticDivisibilitySequence.universalComplEDS_ne_zero`: nonvanishing of the universal
  `k`-complement away from `n = 0`.
* `PaperLib.EllipticDivisibilitySequence.complEDS_eq_normEDS`: Ward's subsequence
  re-normalisation identity expressing `complEDS b c d k` as
  `normEDS (complEDS₂ b c d k) (complEDS b c d k 3) (complEDS₂ b c d (2 * k))`.
* `PaperLib.EllipticDivisibilitySequence.IsEllipticNet.complEDS`: every complement sequence
  `complEDS b c d k` is an elliptic net.
* `PaperLib.EllipticDivisibilitySequence.IsEllipticSequence.complEDS`: every complement sequence
  `complEDS b c d k` is an elliptic sequence.
* `PaperLib.EllipticDivisibilitySequence.IsDvdSequence.complEDS`: every complement sequence
  `complEDS b c d k` is a divisibility sequence.
* `PaperLib.EllipticDivisibilitySequence.IsEllipticDvdSequence.complEDS`: every complement
  sequence `complEDS b c d k` is an elliptic divisibility sequence.
* `PaperLib.EllipticDivisibilitySequence.complEDS_mul`: multiplicative cocycle identity for
  `complEDS` at a product index `n * m`.
* `PaperLib.EllipticDivisibilitySequence.complEDS_complEDS`: composition law for `complEDS` on
  re-normalised complement parameters.
* `PaperLib.EllipticDivisibilitySequence.complEDS₂_complEDS`: composition law for `complEDS₂` on
  re-normalised complement parameters.

## References

* [M. Ward, *Memoir on elliptic divisibility sequences*][ward1948] (1948), American Journal of
  Mathematics 70(1), 31--74, doi:10.2307/2371930.
* [K. E. Stange, *Elliptic nets and elliptic curves*][stange2011] (2011), Algebra & Number Theory
  5(2), 197--229, doi:10.2140/ant.2011.5.197.

## Tags

elliptic divisibility sequence, complement sequence, cocycle, renormalization
-/

public section

namespace PaperLib.EllipticDivisibilitySequence

section Initial

variable {R : Type*} [CommRing R] (b c d : R)

/-- The `k`-complement of a normalised elliptic divisibility sequence at index `2` equals the
second complement `complEDS₂ b c d k`. -/
@[scoped simp, scoped grind =]
theorem complEDS_two (k : ℤ) : complEDS b c d k 2 = complEDS₂ b c d k := by
  simpa only [mul_one, complEDS_one, one_mul] using complEDS_even b c d k 1

/-- Explicit formula for the `k`-complement of a normalised elliptic divisibility sequence at
index `3` in terms of `normEDS` and `complEDS₂`. -/
theorem complEDS_three (k : ℤ) :
    complEDS b c d k 3 =
      normEDS b c d (2 * k + 1) * normEDS b c d (2 * k - 1) -
        complEDS₂ b c d k ^ 2 * normEDS b c d (k + 1) * normEDS b c d (k - 1) := by
  have h := complEDS_odd b c d k 1
  rw [show (2 : ℤ) * 1 + 1 = 3 by ring, show (1 : ℤ) + 1 = 2 by ring] at h
  simpa only [complEDS_one, one_pow, one_mul, complEDS_two] using h

/-- The `k`-complement of a normalised elliptic divisibility sequence at index `4` factors as
`complEDS₂ b c d (2 * k) * complEDS₂ b c d k`. -/
theorem complEDS_four (k : ℤ) :
    complEDS b c d k 4 = complEDS₂ b c d (2 * k) * complEDS₂ b c d k := by
  calc complEDS b c d k (2 * 2)
      = complEDS b c d k 2 * complEDS₂ b c d (2 * k) := complEDS_even b c d k 2
    _ = complEDS₂ b c d (2 * k) * complEDS₂ b c d k := by
      rw [complEDS_two, mul_comm]

/-- At step `k = 0`, the complement sequence of any normalised elliptic divisibility sequence is
the canonical integer cast `n ↦ (n : R)`. -/
@[scoped simp, scoped grind =]
theorem complEDS_zero_left (n : ℤ) : complEDS b c d 0 n = n := by
  induction n using Int.negInduction with
  | nat n =>
    induction n using complEDSRec with
    | zero => simp
    | one => simp
    | even m ih =>
      push_cast at ih ⊢
      have h := complEDS_even b c d 0 (m + 1)
      simp only [mul_zero, complEDS₂_zero] at h
      rw [h, ih]
      ring
    | odd m ih₁ ih₂ =>
      push_cast at ih₁ ih₂ ⊢
      have h := complEDS_odd b c d 0 (m + 1)
      simp only [mul_zero, zero_add, zero_sub, normEDS_one, normEDS_neg] at h
      rw [show (m : ℤ) + 1 + 1 = (m : ℤ) + 2 by ring] at h
      rw [h, ih₁, ih₂]
      ring
  | neg ih n =>
    simp only [complEDS_neg, ih, Int.cast_neg]

/-- At step `k = 1`, the complement sequence of a normalised elliptic divisibility sequence agrees
with `normEDS b c d` itself. -/
@[scoped simp, scoped grind =]
theorem complEDS_one_left (n : ℤ) : complEDS b c d 1 n = normEDS b c d n := by
  simpa only [normEDS_one, one_mul, mul_one] using normEDS_mul_complEDS b c d 1 n

/-- The complement sequence of a normalised elliptic divisibility sequence is even in the step
argument `k`. -/
@[scoped simp, scoped grind =]
theorem complEDS_neg_left (k n : ℤ) : complEDS b c d (-k) n = complEDS b c d k n := by
  induction n using Int.negInduction with
  | nat n =>
    induction n using complEDSRec with
    | zero => simp
    | one => simp
    | even m ih =>
      push_cast at ih ⊢
      rw [complEDS_even, complEDS_even, ih, mul_neg, complEDS₂_neg]
    | odd m ih₁ ih₂ =>
      push_cast at ih₁ ih₂ ⊢
      rw [complEDS_odd, complEDS_odd, ih₁]
      rw [show (m : ℤ) + 1 + 1 = (m : ℤ) + 2 by ring, ih₂]
      have hneg (a : ℤ) :
          normEDS b c d (a * -k + 1) * normEDS b c d (a * -k - 1) =
            normEDS b c d (a * k + 1) * normEDS b c d (a * k - 1) := by
        rw [show a * -k + 1 = -(a * k - 1) by ring, show a * -k - 1 = -(a * k + 1) by ring,
          normEDS_neg, normEDS_neg]
        ring
      simp only [mul_assoc, hneg]
  | neg ih n =>
    simp only [complEDS_neg, ih]

end Initial

section Universal

/-- Over the universal parameter ring `MvPolynomial NormEDSParam ℤ`, the second complement
`complEDS₂` is nonzero at every integer `k`. -/
theorem universalComplEDS₂_ne_zero (k : ℤ) :
    complEDS₂ (MvPolynomial.X NormEDSParam.B : MvPolynomial NormEDSParam ℤ)
      (MvPolynomial.X NormEDSParam.C) (MvPolynomial.X NormEDSParam.D) k ≠ 0 :=
  fun h ↦ by
    apply_fun MvPolynomial.aeval (NormEDSParam.rec (2 : ℤ) 3 2) at h
    simp at h

/-- Over the universal parameter ring `MvPolynomial NormEDSParam ℤ`, the `k`-complement
`complEDS` is nonzero at every nonzero index `n`. -/
theorem universalComplEDS_ne_zero (k : ℤ) {n : ℤ} (hn : n ≠ 0) :
    complEDS (MvPolynomial.X NormEDSParam.B : MvPolynomial NormEDSParam ℤ)
      (MvPolynomial.X NormEDSParam.C) (MvPolynomial.X NormEDSParam.D) k n ≠ 0 :=
  fun h ↦ hn <| by
    apply_fun MvPolynomial.aeval (NormEDSParam.rec (2 : ℤ) 3 2) at h
    simpa using h

private lemma isEllipticNet_universalComplEDS {k : ℤ} (hk : k ≠ 0) :
    IsEllipticNet (complEDS (MvPolynomial.X NormEDSParam.B : MvPolynomial NormEDSParam ℤ)
      (MvPolynomial.X NormEDSParam.C) (MvPolynomial.X NormEDSParam.D) k) := by
  let B' : MvPolynomial NormEDSParam ℤ := MvPolynomial.X NormEDSParam.B
  let C' : MvPolynomial NormEDSParam ℤ := MvPolynomial.X NormEDSParam.C
  let D' : MvPolynomial NormEDSParam ℤ := MvPolynomial.X NormEDSParam.D
  have hU : normEDS B' C' D' k ≠ 0 :=
    NormEDSParam.universalNormEDS_def ▸ universalNormEDS_ne_zero hk
  intro p q r s
  apply mul_left_cancel₀ (pow_ne_zero 4 hU)
  rw [mul_zero]
  calc normEDS B' C' D' k ^ 4 * IsEllipticNet.rel (complEDS B' C' D' k) p q r s
      = (normEDS B' C' D' k * complEDS B' C' D' k (p + q + s)) *
          (normEDS B' C' D' k * complEDS B' C' D' k (p - q)) *
          (normEDS B' C' D' k * complEDS B' C' D' k (r + s)) *
          (normEDS B' C' D' k * complEDS B' C' D' k r) -
        (normEDS B' C' D' k * complEDS B' C' D' k (p + r + s)) *
          (normEDS B' C' D' k * complEDS B' C' D' k (p - r)) *
          (normEDS B' C' D' k * complEDS B' C' D' k (q + s)) *
          (normEDS B' C' D' k * complEDS B' C' D' k q) +
        (normEDS B' C' D' k * complEDS B' C' D' k (q + r + s)) *
          (normEDS B' C' D' k * complEDS B' C' D' k (q - r)) *
          (normEDS B' C' D' k * complEDS B' C' D' k (p + s)) *
          (normEDS B' C' D' k * complEDS B' C' D' k p) := by
        simp only [IsEllipticNet.rel]
        ring
    _ = IsEllipticNet.rel (normEDS B' C' D') (p * k) (q * k) (r * k) (s * k) := by
        simp only [normEDS_mul_complEDS, IsEllipticNet.rel, add_mul, sub_mul]
    _ = 0 := IsEllipticNet.normEDS B' C' D' (p * k) (q * k) (r * k) (s * k)

private lemma universalComplEDS_eq_normEDS {k : ℤ} (hk : k ≠ 0) :
    complEDS (MvPolynomial.X NormEDSParam.B : MvPolynomial NormEDSParam ℤ)
        (MvPolynomial.X NormEDSParam.C) (MvPolynomial.X NormEDSParam.D) k =
      normEDS
        (complEDS₂ (MvPolynomial.X NormEDSParam.B : MvPolynomial NormEDSParam ℤ)
          (MvPolynomial.X NormEDSParam.C) (MvPolynomial.X NormEDSParam.D) k)
        (complEDS (MvPolynomial.X NormEDSParam.B : MvPolynomial NormEDSParam ℤ)
          (MvPolynomial.X NormEDSParam.C) (MvPolynomial.X NormEDSParam.D) k 3)
        (complEDS₂ (MvPolynomial.X NormEDSParam.B : MvPolynomial NormEDSParam ℤ)
          (MvPolynomial.X NormEDSParam.C) (MvPolynomial.X NormEDSParam.D) (2 * k)) := by
  apply IsEllipticSequence.ext (isEllipticNet_universalComplEDS hk).isEllipticSequence
    (IsEllipticSequence.normEDS _ _ _)
  · rw [complEDS_one]
    exact Submonoid.one_mem _
  · rw [complEDS_two]
    exact mem_nonZeroDivisors_of_ne_zero (universalComplEDS₂_ne_zero k)
  · simp
  · simp [complEDS_two]
  · simp
  · rw [complEDS_four, normEDS_four]

end Universal

section Renorm

variable {R : Type*} [CommRing R] (b c d : R)

/-- **Ward's subsequence re-normalisation theorem**: for any commutative ring `R`, parameters
`b, c, d : R`, and step `k : ℤ`, the complement sequence `complEDS b c d k` equals the canonical
normalised elliptic divisibility sequence with parameters `complEDS₂ b c d k`,
`complEDS b c d k 3`, and `complEDS₂ b c d (2 * k)`. -/
theorem complEDS_eq_normEDS (k : ℤ) :
    complEDS b c d k =
      normEDS (complEDS₂ b c d k) (complEDS b c d k 3) (complEDS₂ b c d (2 * k)) := by
  by_cases hk : k = 0
  · subst hk
    ext n
    simp [complEDS_zero_left]
  · ext n
    have huniv := congrFun (universalComplEDS_eq_normEDS hk) n
    apply_fun MvPolynomial.aeval (NormEDSParam.rec b c d) at huniv
    simpa using huniv

/-- Every complement sequence `complEDS b c d k` of a normalised elliptic divisibility sequence is
an elliptic net. -/
theorem IsEllipticNet.complEDS (k : ℤ) : IsEllipticNet (_root_.complEDS b c d k) :=
  complEDS_eq_normEDS b c d k ▸ IsEllipticNet.normEDS _ _ _

/-- Every complement sequence `complEDS b c d k` of a normalised elliptic divisibility sequence is
an elliptic sequence. -/
theorem IsEllipticSequence.complEDS (k : ℤ) : IsEllipticSequence (_root_.complEDS b c d k) :=
  (IsEllipticNet.complEDS b c d k).isEllipticSequence

/-- Every complement sequence `complEDS b c d k` of a normalised elliptic divisibility sequence is
a divisibility sequence. -/
theorem IsDvdSequence.complEDS (k : ℤ) : IsDvdSequence (_root_.complEDS b c d k) :=
  complEDS_eq_normEDS b c d k ▸ IsDvdSequence.normEDS _ _ _

/-- Every complement sequence `complEDS b c d k` of a normalised elliptic divisibility sequence is
an elliptic divisibility sequence. -/
theorem IsEllipticDvdSequence.complEDS (k : ℤ) :
    IsEllipticDvdSequence (_root_.complEDS b c d k) :=
  ⟨IsEllipticSequence.complEDS b c d k, IsDvdSequence.complEDS b c d k⟩

/-- **Multiplicative cocycle identity for `complEDS`**: at a product index `n * m`, the
`k`-complement factors as `complEDS b c d k m * complEDS b c d (m * k) n`. -/
theorem complEDS_mul (k m n : ℤ) :
    complEDS b c d k (n * m) = complEDS b c d k m * complEDS b c d (m * k) n := by
  by_cases hk : k = 0
  · subst hk
    simp [complEDS_zero_left, mul_comm]
  · let B' : MvPolynomial NormEDSParam ℤ := MvPolynomial.X NormEDSParam.B
    let C' : MvPolynomial NormEDSParam ℤ := MvPolynomial.X NormEDSParam.C
    let D' : MvPolynomial NormEDSParam ℤ := MvPolynomial.X NormEDSParam.D
    have hU : normEDS B' C' D' k ≠ 0 :=
      NormEDSParam.universalNormEDS_def ▸ universalNormEDS_ne_zero hk
    have huniv : complEDS B' C' D' k (n * m) =
        complEDS B' C' D' k m * complEDS B' C' D' (m * k) n := by
      apply mul_left_cancel₀ hU
      calc normEDS B' C' D' k * complEDS B' C' D' k (n * m)
          = normEDS B' C' D' (n * (m * k)) := by
            rw [normEDS_mul_complEDS, mul_assoc]
        _ = normEDS B' C' D' (m * k) * complEDS B' C' D' (m * k) n := by
            rw [← normEDS_mul_complEDS]
        _ = normEDS B' C' D' k * (complEDS B' C' D' k m * complEDS B' C' D' (m * k) n) := by
            rw [← normEDS_mul_complEDS B' C' D' k m, mul_assoc]
    apply_fun MvPolynomial.aeval (NormEDSParam.rec b c d) at huniv
    simpa [B', C', D'] using huniv

/-- Iterated complement identity: the `m`-complement of the re-normalised `k`-complement parameters
at index `n` equals the `(m * k)`-complement of the original parameters at index `n`. -/
theorem complEDS_complEDS (k m n : ℤ) :
    complEDS (complEDS₂ b c d k) (complEDS b c d k 3) (complEDS₂ b c d (2 * k)) m n =
      complEDS b c d (m * k) n := by
  by_cases hm : m = 0
  · subst hm
    simp [complEDS_zero_left]
  · let B' : MvPolynomial NormEDSParam ℤ := MvPolynomial.X NormEDSParam.B
    let C' : MvPolynomial NormEDSParam ℤ := MvPolynomial.X NormEDSParam.C
    let D' : MvPolynomial NormEDSParam ℤ := MvPolynomial.X NormEDSParam.D
    let b' := complEDS₂ B' C' D' k
    let c' := complEDS B' C' D' k 3
    let d' := complEDS₂ B' C' D' (2 * k)
    have hC : complEDS B' C' D' k m ≠ 0 := universalComplEDS_ne_zero k hm
    have huniv : complEDS b' c' d' m n = complEDS B' C' D' (m * k) n := by
      apply mul_left_cancel₀ hC
      calc complEDS B' C' D' k m * complEDS b' c' d' m n
          = normEDS b' c' d' m * complEDS b' c' d' m n := by
            rw [← complEDS_eq_normEDS B' C' D' k]
        _ = normEDS b' c' d' (n * m) := normEDS_mul_complEDS b' c' d' m n
        _ = complEDS B' C' D' k (n * m) := by
            rw [← complEDS_eq_normEDS B' C' D' k]
        _ = complEDS B' C' D' k m * complEDS B' C' D' (m * k) n :=
            complEDS_mul B' C' D' k m n
    apply_fun MvPolynomial.aeval (NormEDSParam.rec b c d) at huniv
    simpa [B', C', D', b', c', d'] using huniv

/-- Iterated second-complement identity: `complEDS₂` evaluated on the re-normalised `k`-complement
parameters at index `n` equals `complEDS₂ b c d (n * k)`. -/
theorem complEDS₂_complEDS (k n : ℤ) :
    complEDS₂ (complEDS₂ b c d k) (complEDS b c d k 3) (complEDS₂ b c d (2 * k)) n =
      complEDS₂ b c d (n * k) := by
  simpa only [complEDS_two] using complEDS_complEDS b c d k n 2

end Renorm

end PaperLib.EllipticDivisibilitySequence

end
