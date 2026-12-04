/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Data.Stream.RationalStreamCalculus

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Stream.Init
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rutten Coinductive Stream Calculus: Cauchy Units, Hurwitz Shuffle Rings, and Rational Streams

This module develops Rutten's coinductive stream differential calculus on `Stream' R` over a
commutative ring `R` and field `K`, building directly on the coinductive primitives, bisimulation
up to algebraic context, and rational power series framework in
`PaperLib.Data.Stream.RationalStreamCalculus` (`PaperLib.Data.Stream`),
verified under standard Lean axioms.

## Main definitions

* `PaperLib.Data.Stream.RuttenShuffle.streamConstPrefix`: the constant-head prefix stream
  `[r] = r :: 0`.
* `PaperLib.Data.Stream.RuttenShuffle.streamCauchyInv`: the recursive/coinductive Cauchy
  convolution inverse satisfying `a.head = r` and `a' = -r • (s' ×_C a)`.
* `PaperLib.Data.Stream.RuttenShuffle.streamShuffleCommRing`: explicit commutative ring structure on
  `Stream' R` with pointwise addition and Hurwitz shuffle multiplication (not registered as a
  global instance).
* `PaperLib.Data.Stream.RuttenShuffle.streamBasis`: the divided-power basis stream `X^{[n]}` taking
  value `1` at index `n` and `0` elsewhere.
* `PaperLib.Data.Stream.RuttenShuffle.streamShuffleExp`: the Hurwitz shuffle exponential satisfying
  `exp(s).head = 1` and `exp(s)' = s' ⊗ exp(s)`.
* `PaperLib.Data.Stream.RuttenShuffle.ofPolynomial`,
  `PaperLib.Data.Stream.RuttenShuffle.IsRationalCauchyStream`: polynomial coefficient embedding into
  `Stream' R` and rational Cauchy streams `s ×_C Q = P` with `IsUnit (Q.coeff 0)`.

## Main results

* `PaperLib.Data.Stream.RuttenShuffle.stream_cauchyConvolution_commRing_unit_iff`: characterization
  of units in the Cauchy convolution ring `(Stream' R, +, ×_C)` as streams with unit head
  `IsUnit s.head`.
* `PaperLib.Data.Stream.RuttenShuffle.stream_hurwitzShuffle_derivLeibniz_commRing`: head, Leibniz
  product, negation, and power-rule derivative laws in the Hurwitz shuffle commutative ring.
* `PaperLib.Data.Stream.RuttenShuffle.stream_isRational_iff_finiteDerivSpan`: equivalence over a
  field `K` between Cauchy-rational streams and finite-dimensionality of `streamDerivSpan K s`.
* Explicit sharpness and rational/irrational stream examples (`not_isUnit_streamX_cauchy`,
  `isRationalCauchyStream_geom`, `isRationalCauchyStream_fib`, and
  `not_isRationalCauchyStream_triangularIndicator`).

## References

* J. J. M. M. Rutten, *Rational streams coalgebraically*, Logical Methods in Computer Science 4
  (2008), no. 3, 9, `doi:10.2168/lmcs-4(3:9)2008`, `arXiv:0807.4073`.
* H. H. Hansen, C. Kupke, and J. Rutten, *Stream Differential Equations: Specification Formats and
  Solution Methods*, Logical Methods in Computer Science 13 (2017), no. 1, 3,
  `doi:10.23638/lmcs-13(1:3)2017`, `arXiv:1609.08367`.
* H. Basold, H. H. Hansen, J.-É. Pin, and J. Rutten, *Newton series, coinductively: a comparative
  study of composition*, Mathematical Structures in Computer Science 29 (2019), no. 1, 38–66,
  `doi:10.1017/s0960129517000159`.
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge Studies in Advanced
  Mathematics, vol. 49, Cambridge University Press, 2012, §§4.1–4.2, `ISBN 978-1-107-60262-5`.
-/

public section

namespace PaperLib.Data.Stream.RuttenShuffle

open PaperLib.Data.Stream

universe u

/-! ### Section 1: Constant prefix streams, Cauchy derivative law, and coinductive inverses -/

/-- The constant prefix stream `[r] = r :: 0` over a semiring `R`. -/
@[expose] def streamConstPrefix {R : Type u} [Semiring R] (r : R) : Stream' R :=
  Stream'.cons r streamZero

/-- Definitional expansion of `streamConstPrefix`. -/
theorem streamConstPrefix_def {R : Type u} [Semiring R] (r : R) :
    streamConstPrefix r = Stream'.cons r streamZero := rfl

/-- Coordinate evaluation of `streamConstPrefix r`. -/
@[simp] theorem streamConstPrefix_apply {R : Type u} [Semiring R] (r : R) (n : ℕ) :
    streamConstPrefix r n = if n = 0 then r else 0 := by
  cases n <;> rfl

/-- The `0`-th entry of `streamConstPrefix r` is `r`. -/
theorem streamConstPrefix_zero {R : Type u} [Semiring R] (r : R) :
    streamConstPrefix r 0 = r := rfl

/-- All positive-index entries of `streamConstPrefix r` vanish. -/
theorem streamConstPrefix_succ {R : Type u} [Semiring R] (r : R) (n : ℕ) :
    streamConstPrefix r (n + 1) = 0 := rfl

/-- The head of `streamConstPrefix r` is `r`. -/
@[simp] theorem streamConstPrefix_head {R : Type u} [Semiring R] (r : R) :
    (streamConstPrefix r).head = r := rfl

/-- The tail of `streamConstPrefix r` is `streamZero`. -/
@[simp] theorem streamConstPrefix_tail {R : Type u} [Semiring R] (r : R) :
    (streamConstPrefix r).tail = streamZero := Stream'.tail_cons r streamZero

/-- The constant prefix stream at `0` equals `streamZero`. -/
theorem streamConstPrefix_zero_eq {R : Type u} [Semiring R] :
    streamConstPrefix (0 : R) = streamZero := by
  funext n; cases n <;> simp

/-- The constant prefix stream at `1` equals `streamOne`. -/
theorem streamConstPrefix_one_eq {R : Type u} [Semiring R] :
    streamConstPrefix (1 : R) = streamOne := by
  funext n; cases n <;> simp

/-- `streamConstPrefix` preserves addition. -/
theorem streamConstPrefix_add {R : Type u} [Semiring R] (a b : R) :
    streamConstPrefix (a + b) = streamAdd (streamConstPrefix a) (streamConstPrefix b) := by
  funext n; cases n <;> simp

/-- `streamConstPrefix` preserves negation. -/
theorem streamConstPrefix_neg {R : Type u} [Ring R] (r : R) :
    streamConstPrefix (-r) = streamNeg (streamConstPrefix r) := by
  funext n; cases n <;> simp

/-- `streamConstPrefix` turns multiplication into scalar multiplication. -/
theorem streamConstPrefix_smul {R : Type u} [Semiring R] (a b : R) :
    streamConstPrefix (a * b) = streamSmul a (streamConstPrefix b) := by
  funext n; cases n <;> simp

/-- Left Cauchy convolution with `[r]` acts as scalar multiplication by `r`. -/
@[simp] theorem streamCauchyConv_constPrefix_left {R : Type u} [Semiring R]
    (r : R) (s : Stream' R) :
    streamCauchyConv (streamConstPrefix r) s = streamSmul r s := by
  funext n
  rw [streamCauchyConv_apply, streamSmul_apply, Finset.sum_range_succ']
  simp only [Nat.sub_zero, streamConstPrefix_zero, streamConstPrefix_succ, zero_mul,
    Finset.sum_const_zero, zero_add]

/-- Right Cauchy convolution with `[r]` over a commutative semiring acts as scalar
multiplication by `r`. -/
@[simp] theorem streamCauchyConv_constPrefix_right {R : Type u} [CommSemiring R]
    (s : Stream' R) (r : R) :
    streamCauchyConv s (streamConstPrefix r) = streamSmul r s := by
  funext n
  rw [streamCauchyConv_apply, streamSmul_apply, Finset.sum_range_succ, Nat.sub_self,
    streamConstPrefix_zero]
  have hzero :
      ∑ i ∈ Finset.range n, s i * streamConstPrefix r (n - i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hin : i < n := Finset.mem_range.mp hi
    have hne : n - i ≠ 0 := Nat.sub_ne_zero_of_lt hin
    simp [hne]
  rw [hzero, zero_add, mul_comm]

/-- Cauchy convolution of two constant prefix streams multiplies their constants. -/
theorem streamCauchyConv_constPrefix {R : Type u} [Semiring R] (a b : R) :
    streamCauchyConv (streamConstPrefix a) (streamConstPrefix b) =
      streamConstPrefix (a * b) := by
  rw [streamCauchyConv_constPrefix_left, ← streamConstPrefix_smul]

/-- Rutten's behavioral differential equation `(s ×_C t)' = s' ×_C t + [s.head] ×_C t'`. -/
theorem streamCauchyConv_tail_constPrefix {R : Type u} [Semiring R] (s t : Stream' R) :
    (streamCauchyConv s t).tail =
      streamAdd (streamCauchyConv s.tail t)
        (streamCauchyConv (streamConstPrefix s.head) t.tail) := by
  rw [streamCauchyConv_tail, streamCauchyConv_constPrefix_left]

/-! #### Basic Cauchy convolution algebra lemmas -/

/-- Commutativity of Cauchy convolution over a commutative semiring. -/
theorem streamCauchyConv_comm {R : Type u} [CommSemiring R] (s t : Stream' R) :
    streamCauchyConv s t = streamCauchyConv t s :=
  (streamCauchyConvCommSemiring R).mul_comm s t

/-- Associativity of Cauchy convolution over a commutative semiring. -/
theorem streamCauchyConv_assoc {R : Type u} [CommSemiring R] (s t u : Stream' R) :
    streamCauchyConv (streamCauchyConv s t) u = streamCauchyConv s (streamCauchyConv t u) :=
  (streamCauchyConvCommSemiring R).mul_assoc s t u

/-- Left identity law for `streamOne` under Cauchy convolution. -/
@[simp] theorem streamCauchyConv_one_left {R : Type u} [CommSemiring R] (s : Stream' R) :
    streamCauchyConv streamOne s = s :=
  (streamCauchyConvCommSemiring R).one_mul s

/-- Right identity law for `streamOne` under Cauchy convolution. -/
@[simp] theorem streamCauchyConv_one_right {R : Type u} [CommSemiring R] (s : Stream' R) :
    streamCauchyConv s streamOne = s :=
  (streamCauchyConvCommSemiring R).mul_one s

/-- Left absorbing law for `streamZero` under Cauchy convolution. -/
@[simp] theorem streamCauchyConv_zero_left {R : Type u} [CommSemiring R] (s : Stream' R) :
    streamCauchyConv streamZero s = streamZero :=
  (streamCauchyConvCommSemiring R).zero_mul s

/-- Right absorbing law for `streamZero` under Cauchy convolution. -/
@[simp] theorem streamCauchyConv_zero_right {R : Type u} [CommSemiring R] (s : Stream' R) :
    streamCauchyConv s streamZero = streamZero :=
  (streamCauchyConvCommSemiring R).mul_zero s

/-- Right distributivity of Cauchy convolution over pointwise addition. -/
theorem streamCauchyConv_add_left {R : Type u} [CommSemiring R] (s t u : Stream' R) :
    streamCauchyConv (streamAdd s t) u =
      streamAdd (streamCauchyConv s u) (streamCauchyConv t u) :=
  (streamCauchyConvCommSemiring R).right_distrib s t u

/-- Left distributivity of Cauchy convolution over pointwise addition. -/
theorem streamCauchyConv_add_right {R : Type u} [CommSemiring R] (s t u : Stream' R) :
    streamCauchyConv s (streamAdd t u) =
      streamAdd (streamCauchyConv s t) (streamCauchyConv s u) :=
  (streamCauchyConvCommSemiring R).left_distrib s t u

/-- Left scalar linearity of Cauchy convolution. -/
theorem streamCauchyConv_smul_left {R : Type u} [CommSemiring R] (r : R) (s t : Stream' R) :
    streamCauchyConv (streamSmul r s) t = streamSmul r (streamCauchyConv s t) := by
  rw [← streamCauchyConv_constPrefix_left r s, streamCauchyConv_assoc,
    streamCauchyConv_constPrefix_left]

/-- Right scalar linearity of Cauchy convolution. -/
theorem streamCauchyConv_smul_right {R : Type u} [CommSemiring R] (r : R) (s t : Stream' R) :
    streamCauchyConv s (streamSmul r t) = streamSmul r (streamCauchyConv s t) := by
  rw [streamCauchyConv_comm, streamCauchyConv_smul_left, streamCauchyConv_comm]

/-- Left negation compatibility of Cauchy convolution. -/
theorem streamCauchyConv_neg_left {R : Type u} [CommRing R] (s t : Stream' R) :
    streamCauchyConv (streamNeg s) t = streamNeg (streamCauchyConv s t) := by
  let _ : CommRing (Stream' R) := streamCauchyConvCommRing R
  exact neg_mul s t

/-- Right negation compatibility of Cauchy convolution. -/
theorem streamCauchyConv_neg_right {R : Type u} [CommRing R] (s t : Stream' R) :
    streamCauchyConv s (streamNeg t) = streamNeg (streamCauchyConv s t) := by
  let _ : CommRing (Stream' R) := streamCauchyConvCommRing R
  exact mul_neg s t

/-! #### Coinductive Cauchy convolution inverse and unit theorem -/

private theorem stream_eq_of_head_tail {α : Type u} {s t : Stream' α}
    (hh : s.head = t.head) (ht : s.tail = t.tail) : s = t := by
  rw [← Stream'.eta s, ← Stream'.eta t, hh, ht]

private def streamCauchyInvAux {R : Type u} [Ring R] (s : Stream' R) (r : R) : ℕ → R
  | 0 => r
  | n + 1 =>
    -r * ∑ i ∈ (Finset.range (n + 1)).attach,
      s (i.1 + 1) * streamCauchyInvAux s r (n - i.1)
termination_by n => n
decreasing_by
  have hi := Finset.mem_range.mp i.2
  omega

/-- Coinductive/recursive Cauchy convolution inverse candidate of a stream `s` with head inverse
`r`, satisfying `streamCauchyInv s r 0 = r` and
`(streamCauchyInv s r)' = -r • (s' ×_C streamCauchyInv s r)`. -/
def streamCauchyInv {R : Type u} [Ring R] (s : Stream' R) (r : R) : Stream' R :=
  streamCauchyInvAux s r

/-- The `0`-th coordinate of `streamCauchyInv s r` is `r`. -/
@[simp] theorem streamCauchyInv_zero {R : Type u} [Ring R] (s : Stream' R) (r : R) :
    streamCauchyInv s r 0 = r := by
  change streamCauchyInvAux s r 0 = r
  rw [streamCauchyInvAux]

/-- Successor recurrence for `streamCauchyInv s r`. -/
theorem streamCauchyInv_succ {R : Type u} [Ring R] (s : Stream' R) (r : R) (n : ℕ) :
    streamCauchyInv s r (n + 1) =
      -r * ∑ i ∈ Finset.range (n + 1), s (i + 1) * streamCauchyInv s r (n - i) := by
  change streamCauchyInvAux s r (n + 1) = _
  rw [streamCauchyInvAux]
  congr 1
  exact Finset.sum_attach (Finset.range (n + 1))
    (fun i ↦ s (i + 1) * streamCauchyInvAux s r (n - i))

/-- The head of `streamCauchyInv s r` is `r`. -/
@[simp] theorem streamCauchyInv_head {R : Type u} [Ring R] (s : Stream' R) (r : R) :
    (streamCauchyInv s r).head = r :=
  streamCauchyInv_zero s r

/-- Behavioral differential equation for `streamCauchyInv s r`. -/
@[simp] theorem streamCauchyInv_tail {R : Type u} [Ring R] (s : Stream' R) (r : R) :
    (streamCauchyInv s r).tail =
      streamSmul (-r) (streamCauchyConv s.tail (streamCauchyInv s r)) := by
  funext n
  change streamCauchyInv s r (n + 1) =
    -r * ∑ i ∈ Finset.range (n + 1), s.tail i * streamCauchyInv s r (n - i)
  rw [streamCauchyInv_succ]
  rfl

/-- Cons-unfolding equation for `streamCauchyInv s r`. -/
theorem streamCauchyInv_eq_cons {R : Type u} [Ring R] (s : Stream' R) (r : R) :
    streamCauchyInv s r =
      Stream'.cons r (streamSmul (-r) (streamCauchyConv s.tail (streamCauchyInv s r))) := by
  refine stream_eq_of_head_tail ?_ ?_
  · simp
  · rw [streamCauchyInv_tail, Stream'.tail_cons]

/-- Right inverse property for `streamCauchyInv`: whenever `s.head * r = 1`, we have
`s ×_C streamCauchyInv s r = streamOne`. -/
theorem streamCauchyConv_streamCauchyInv {R : Type u} [Ring R] (s : Stream' R) (r : R)
    (hr : s.head * r = 1) :
    streamCauchyConv s (streamCauchyInv s r) = streamOne := by
  have hhead : (streamCauchyConv s (streamCauchyInv s r)).head = streamOne.head := by
    simp [hr]
  have htail : (streamCauchyConv s (streamCauchyInv s r)).tail = streamOne.tail := by
    rw [streamCauchyConv_tail, streamCauchyInv_tail, streamOne_tail]
    funext n
    let x : R := streamCauchyConv s.tail (streamCauchyInv s r) n
    change x + s.head * (-r * x) = 0
    rw [neg_mul r x, mul_neg, ← mul_assoc, hr, one_mul, add_neg_cancel]
  exact stream_eq_of_head_tail hhead htail

/-- Left inverse property for `streamCauchyInv` over a commutative ring. -/
theorem streamCauchyConv_streamCauchyInv_left {R : Type u} [CommRing R] (s : Stream' R) (r : R)
    (hr : s.head * r = 1) :
    streamCauchyConv (streamCauchyInv s r) s = streamOne := by
  rw [streamCauchyConv_comm, streamCauchyConv_streamCauchyInv s r hr]

/-- Uniqueness of the Cauchy convolution inverse over a commutative ring. -/
theorem streamCauchyInv_unique {R : Type u} [CommRing R] {s a : Stream' R} {r : R}
    (hr : s.head * r = 1) (ha : streamCauchyConv s a = streamOne) :
    a = streamCauchyInv s r := by
  let _ : CommRing (Stream' R) := streamCauchyConvCommRing R
  calc
    a = 1 * a := (one_mul a).symm
    _ = streamCauchyConv (streamCauchyInv s r) s * a := by
      rw [streamCauchyConv_streamCauchyInv_left s r hr]; rfl
    _ = streamCauchyInv s r * streamCauchyConv s a :=
      streamCauchyConv_assoc (streamCauchyInv s r) s a
    _ = streamCauchyInv s r := by
      rw [ha]; exact streamCauchyConv_one_right (streamCauchyInv s r)

/-- Double Cauchy inversion returns the original stream. -/
theorem streamCauchyInv_involutive {R : Type u} [CommRing R] {s : Stream' R} {r : R}
    (hr : s.head * r = 1) :
    streamCauchyInv (streamCauchyInv s r) s.head = s := by
  symm
  refine streamCauchyInv_unique (s := streamCauchyInv s r) (a := s) (r := s.head) ?_ ?_
  · rw [streamCauchyInv_head, mul_comm]; exact hr
  · exact streamCauchyConv_streamCauchyInv_left s r hr

/-- Cauchy inversion of a constant prefix stream `[a]` with `a * r = 1` is `[r]`. -/
theorem streamCauchyInv_constPrefix {R : Type u} [CommRing R] {a r : R} (har : a * r = 1) :
    streamCauchyInv (streamConstPrefix a) r = streamConstPrefix r := by
  symm
  refine streamCauchyInv_unique (s := streamConstPrefix a) (a := streamConstPrefix r) (r := r)
    har ?_
  rw [streamCauchyConv_constPrefix, har, streamConstPrefix_one_eq]

/-- **Characterization of units in the Cauchy convolution ring**: a stream `s : Stream' R` over a
commutative ring `R` is a unit with respect to Cauchy convolution if and only if its head `s.head`
is a unit in `R`. -/
theorem stream_cauchyConvolution_commRing_unit_iff {R : Type u} [CommRing R] (s : Stream' R) :
    (let _ : CommRing (Stream' R) := PaperLib.Data.Stream.streamCauchyConvCommRing R
     IsUnit s) ↔ IsUnit s.head := by
  let _ : CommRing (Stream' R) := streamCauchyConvCommRing R
  constructor
  · rintro ⟨u, hu⟩
    have hmul : (u : Stream' R) * (↑u⁻¹ : Stream' R) = 1 := u.mul_inv
    have hmul_rev : (↑u⁻¹ : Stream' R) * (u : Stream' R) = 1 := u.inv_mul
    have hhead1 : s.head * (↑u⁻¹ : Stream' R).head = 1 := by
      have h0 := congrArg Stream'.head hmul
      change (streamCauchyConv (u : Stream' R) (↑u⁻¹ : Stream' R)).head = streamOne.head at h0
      rw [hu, streamCauchyConv_head, streamOne_head] at h0
      exact h0
    have hhead2 : (↑u⁻¹ : Stream' R).head * s.head = 1 := by
      have h0 := congrArg Stream'.head hmul_rev
      change (streamCauchyConv (↑u⁻¹ : Stream' R) (u : Stream' R)).head = streamOne.head at h0
      rw [hu, streamCauchyConv_head, streamOne_head] at h0
      exact h0
    exact ⟨⟨s.head, (↑u⁻¹ : Stream' R).head, hhead1, hhead2⟩, rfl⟩
  · rintro ⟨u, hu⟩
    refine ⟨⟨s, streamCauchyInv s (↑u⁻¹ : R), ?_, ?_⟩, rfl⟩
    · change streamCauchyConv s (streamCauchyInv s (↑u⁻¹ : R)) = streamOne
      exact streamCauchyConv_streamCauchyInv s (↑u⁻¹ : R) (by rw [← hu]; exact u.mul_inv)
    · change streamCauchyConv (streamCauchyInv s (↑u⁻¹ : R)) s = streamOne
      exact streamCauchyConv_streamCauchyInv_left s (↑u⁻¹ : R) (by rw [← hu]; exact u.mul_inv)

/-- Fundamental Cauchy rational identity `(1 - r • X) ×_C geom(r) = 1`. -/
theorem streamCauchyConv_one_sub_smul_X_geom {R : Type u} [CommRing R] (r : R) :
    let _ : CommRing (Stream' R) := streamCauchyConvCommRing R
    (1 - streamSmul r streamX) * streamGeom r = 1 := by
  intro _
  change streamCauchyConv (streamAdd streamOne (streamNeg (streamSmul r streamX)))
      (streamGeom r) = streamOne
  have hhead : (streamCauchyConv (streamAdd streamOne (streamNeg (streamSmul r streamX)))
      (streamGeom r)).head = streamOne.head := by
    rw [streamCauchyConv_head, streamOne_head]
    change (1 + -(r * 0)) * r ^ 0 = 1
    simp
  have htail : (streamCauchyConv (streamAdd streamOne (streamNeg (streamSmul r streamX)))
      (streamGeom r)).tail = streamOne.tail := by
    rw [streamCauchyConv_tail]
    have h1 : (streamAdd streamOne (streamNeg (streamSmul r streamX))).tail =
        streamNeg (streamSmul r streamOne) := by
      funext n
      simp only [streamAdd_tail, streamOne_tail, streamNeg_tail, streamSmul_tail,
        streamX_tail, streamAdd_zero_left]
    have h2 : (streamAdd streamOne (streamNeg (streamSmul r streamX))).head = 1 := by
      change (1 : R) + -(r * 0) = 1
      simp
    have h3 : (streamGeom r).tail = streamSmul r (streamGeom r) := by
      funext n
      change r ^ (n + 1) = r * r ^ n
      rw [pow_succ']
    rw [h1, h2, h3, streamCauchyConv_neg_left, streamCauchyConv_smul_left,
      streamCauchyConv_one_left]
    funext n
    simp only [streamAdd_apply, streamNeg_apply, streamSmul_apply, streamOne_tail,
      streamZero_apply, one_mul, neg_add_cancel]
  exact stream_eq_of_head_tail hhead htail

/-- The explicit Cauchy inverse of `1 - r • X` is the geometric stream `geom r`. -/
theorem streamCauchyInv_one_sub_smul_X {R : Type u} [CommRing R] (r : R) :
    streamCauchyInv (streamAdd streamOne (streamNeg (streamSmul r streamX))) 1 = streamGeom r := by
  symm
  refine streamCauchyInv_unique (r := 1) ?_ ?_
  · change ((1 : R) + -(r * 0)) * 1 = 1
    simp
  · exact streamCauchyConv_one_sub_smul_X_geom r

/-! ### Section 2: Hurwitz shuffle commutative ring, Leibniz calculus, and exponentials -/

/-- Explicit `CommRing` structure on `Stream' R` with pointwise addition and Hurwitz shuffle
multiplication (not registered as a global instance). -/
@[expose, instance_reducible]
def streamShuffleCommRing (R : Type u) [CommRing R] : CommRing (Stream' R) :=
  { streamShuffleMulCommSemiring R with
    neg := streamNeg
    sub := fun a b ↦ streamAdd a (streamNeg b)
    sub_eq_add_neg := fun _ _ ↦ rfl
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := fun s ↦ funext fun n ↦ neg_add_cancel (s n) }

/-- Left negation compatibility of Hurwitz shuffle multiplication. -/
theorem streamShuffleMul_neg_left {R : Type u} [CommRing R] (s t : Stream' R) :
    streamShuffleMul (streamNeg s) t = streamNeg (streamShuffleMul s t) := by
  let _ : CommRing (Stream' R) := streamShuffleCommRing R
  exact neg_mul s t

/-- Right negation compatibility of Hurwitz shuffle multiplication. -/
theorem streamShuffleMul_neg_right {R : Type u} [CommRing R] (s t : Stream' R) :
    streamShuffleMul s (streamNeg t) = streamNeg (streamShuffleMul s t) := by
  let _ : CommRing (Stream' R) := streamShuffleCommRing R
  exact mul_neg s t

/-- Natural-number scalar multiplication in `streamShuffleCommRing R` agrees with `streamSmul`. -/
theorem streamShuffle_nsmul_eq {R : Type u} [CommRing R] (n : ℕ) (s : Stream' R) :
    let _ : CommRing (Stream' R) := streamShuffleCommRing R
    n • s = streamSmul (n : R) s := by
  intro _
  induction n with
  | zero =>
    funext k
    simp only [zero_smul, Nat.cast_zero, streamSmul_apply, zero_mul]
    rfl
  | succ m ih =>
    rw [succ_nsmul, ih]
    funext k
    change (m : R) * s k + s k = ((m + 1 : ℕ) : R) * s k
    rw [Nat.cast_succ, add_mul, one_mul]

/-- Power-rule derivative in the Hurwitz shuffle commutative ring:
`(s ^ (n + 1))' = (n + 1) • (s' ⊗ s ^ n)`. -/
theorem streamShufflePow_tail {R : Type u} [CommRing R] (s : Stream' R) (n : ℕ) :
    let _ : CommRing (Stream' R) := streamShuffleCommRing R
    (s ^ (n + 1)).tail = streamSmul ((n + 1 : ℕ) : R) (s.tail * s ^ n) := by
  intro _
  induction n with
  | zero =>
    rw [zero_add, pow_one, pow_zero, mul_one]
    funext k
    simp only [Nat.cast_one, streamSmul_apply, one_mul]
  | succ m ih =>
    rw [pow_succ' s (m + 1)]
    change (streamShuffleMul s (s ^ (m + 1))).tail = _
    rw [streamShuffleMul_tail]
    rw [ih]
    have hmul : streamShuffleMul s (streamSmul ((m + 1 : ℕ) : R) (s.tail * s ^ m)) =
        streamSmul ((m + 1 : ℕ) : R) (s.tail * s ^ (m + 1)) := by
      rw [streamShuffleMul_smul_right]
      congr 1
      change s * (s.tail * s ^ m) = s.tail * s ^ (m + 1)
      rw [← mul_assoc, mul_comm s s.tail, mul_assoc, ← pow_succ']
    rw [hmul]
    funext k
    simp only [streamAdd_apply, streamSmul_apply]
    change (s.tail * s ^ (m + 1)) k + ((m + 1 : ℕ) : R) * (s.tail * s ^ (m + 1)) k =
      ((m + 2 : ℕ) : R) * (s.tail * s ^ (m + 1)) k
    push_cast
    ring

/-- **Hurwitz shuffle commutative ring and Leibniz differential calculus**: in
`streamShuffleCommRing R`, the shuffle product preserves heads, satisfies the exact Leibniz
derivative rule `(s * t)' = s' * t + s * t'`, commutes with stream derivative on negation, and
differentiates shuffle powers of `streamX` by the polynomial power rule. -/
theorem stream_hurwitzShuffle_derivLeibniz_commRing (R : Type u) [CommRing R] :
    let _ : CommRing (Stream' R) := streamShuffleCommRing R
    (∀ s t : Stream' R, (s * t).head = s.head * t.head) ∧
    (∀ s t : Stream' R, (s * t).tail = s.tail * t + s * t.tail) ∧
    (∀ s : Stream' R, (-s).tail = -s.tail) ∧
    (∀ n : ℕ, (PaperLib.Data.Stream.streamX ^ (n + 1) : Stream' R).tail =
      PaperLib.Data.Stream.streamSmul ((n + 1 : ℕ) : R)
        (PaperLib.Data.Stream.streamX ^ n : Stream' R)) := by
  intro _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s t
    exact streamShuffleMul_head s t
  · intro s t
    exact streamShuffleMul_tail s t
  · intro s
    exact streamNeg_tail s
  · intro n
    rw [streamShufflePow_tail (R := R) streamX n, streamX_tail]
    change streamSmul ((n + 1 : ℕ) : R) (streamShuffleMul streamOne (streamX ^ n)) = _
    rw [streamShuffleMul_one_left]

/-! #### Divided-power basis `X^{[n]}` and Hurwitz exponential -/

/-- The `n`-th divided-power basis stream `X^{[n]}`, equal to `1` at index `n` and `0`
elsewhere. -/
@[expose] def streamBasis {R : Type u} [Semiring R] (n : ℕ) : Stream' R :=
  fun k ↦ if k = n then 1 else 0

/-- Definitional expansion of `streamBasis`. -/
theorem streamBasis_def {R : Type u} [Semiring R] (n : ℕ) :
    (streamBasis n : Stream' R) = fun k ↦ if k = n then 1 else 0 := rfl

/-- Coordinate evaluation of `streamBasis n`. -/
@[simp] theorem streamBasis_apply {R : Type u} [Semiring R] (n k : ℕ) :
    (streamBasis n : Stream' R) k = if k = n then 1 else 0 := rfl

/-- The `0`-th divided-power basis stream equals `streamOne`. -/
theorem streamBasis_zero_eq {R : Type u} [Semiring R] :
    (streamBasis 0 : Stream' R) = streamOne := by
  funext k; cases k <;> simp

/-- The `1`-st divided-power basis stream equals `streamX`. -/
theorem streamBasis_one_eq {R : Type u} [Semiring R] :
    (streamBasis 1 : Stream' R) = streamX := by
  funext k
  rcases k with _ | _ | k <;> simp

/-- The head of `streamBasis 0` is `1`. -/
@[simp] theorem streamBasis_head_zero {R : Type u} [Semiring R] :
    (streamBasis 0 : Stream' R).head = 1 := rfl

/-- The head of `streamBasis (n + 1)` is `0`. -/
@[simp] theorem streamBasis_head_succ {R : Type u} [Semiring R] (n : ℕ) :
    (streamBasis (n + 1) : Stream' R).head = 0 := rfl

/-- The tail of `streamBasis 0` is `streamZero`. -/
@[simp] theorem streamBasis_tail_zero {R : Type u} [Semiring R] :
    (streamBasis 0 : Stream' R).tail = streamZero := by
  funext k
  change (streamBasis 0 : Stream' R) (k + 1) = 0
  simp

/-- The tail of `streamBasis (n + 1)` is `streamBasis n`. -/
@[simp] theorem streamBasis_tail_succ {R : Type u} [Semiring R] (n : ℕ) :
    (streamBasis (n + 1) : Stream' R).tail = streamBasis n := by
  funext k
  change (streamBasis (n + 1) : Stream' R) (k + 1) = (streamBasis n : Stream' R) k
  simp

/-- Divided-power basis elements multiply by index addition under Cauchy convolution. -/
theorem streamBasis_cauchyConv {R : Type u} [Semiring R] (m n : ℕ) :
    streamCauchyConv (streamBasis m : Stream' R) (streamBasis n) = streamBasis (m + n) := by
  funext k
  rw [streamCauchyConv_apply, streamBasis_apply]
  by_cases hk : k = m + n
  · subst hk
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single m]
    · simp
    · intro i _ him
      simp [him]
    · intro hm
      exact absurd (Finset.mem_range.mpr (by omega)) hm
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases him : i = m
    · subst him
      have hkn : k - i ≠ n := by omega
      simp [hkn]
    · simp [him]

/-- Divided-power basis elements satisfy `X^{[m]} ⊗ X^{[n]} = C(m + n, m) • X^{[m + n]}`
under Hurwitz shuffle multiplication. -/
theorem streamBasis_shuffleMul {R : Type u} [Semiring R] (m n : ℕ) :
    streamShuffleMul (streamBasis m : Stream' R) (streamBasis n) =
      streamSmul ((m + n).choose m : R) (streamBasis (m + n)) := by
  funext k
  rw [streamShuffleMul_apply, streamSmul_apply, streamBasis_apply]
  by_cases hk : k = m + n
  · subst hk
    simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single m]
    · simp
    · intro i _ him
      simp [him]
    · intro hm
      exact absurd (Finset.mem_range.mpr (by omega)) hm
  · simp only [hk, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases him : i = m
    · subst him
      have hkn : k - i ≠ n := by omega
      simp [hkn]
    · simp [him]

/-- Scalar `ℕ`-multiple form of `streamBasis_shuffleMul` inside the shuffle ring. -/
theorem streamBasis_shuffleMul_nsmul {R : Type u} [CommRing R] (m n : ℕ) :
    let _ : CommRing (Stream' R) := streamShuffleCommRing R
    (streamBasis m : Stream' R) * streamBasis n =
      (m + n).choose m • (streamBasis (m + n) : Stream' R) := by
  intro _
  change streamShuffleMul (streamBasis m) (streamBasis n) = _
  rw [streamBasis_shuffleMul, streamShuffle_nsmul_eq]

/-- Shuffle powers of `streamX` equal factorial multiples of the divided-power basis:
`X^{⊗ n} = n! • X^{[n]}`. -/
theorem streamShufflePow_X_eq_factorial_smul_basis {R : Type u} [CommRing R] (n : ℕ) :
    let _ : CommRing (Stream' R) := streamShuffleCommRing R
    (streamX : Stream' R) ^ n = streamSmul (n.factorial : R) (streamBasis n) := by
  intro _
  induction n with
  | zero =>
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, streamBasis_zero_eq]
    funext k
    change (streamOne : Stream' R) k = 1 * (streamOne : Stream' R) k
    rw [one_mul]
  | succ m ih =>
    rw [pow_succ', ih]
    change streamShuffleMul streamX (streamSmul (m.factorial : R) (streamBasis m)) = _
    rw [streamShuffleMul_smul_right, ← streamBasis_one_eq, streamBasis_shuffleMul]
    funext k
    simp only [streamSmul_apply, streamBasis_apply]
    rw [← mul_assoc, add_comm 1 m, Nat.choose_one_right, ← Nat.cast_mul,
      mul_comm (m.factorial), ← Nat.factorial_succ]

/-- Coordinate formula for shuffle powers of `streamX`. -/
theorem streamShufflePow_X_apply {R : Type u} [CommRing R] (n k : ℕ) :
    let _ : CommRing (Stream' R) := streamShuffleCommRing R
    ((streamX : Stream' R) ^ n) k = if k = n then (n.factorial : R) else 0 := by
  intro _
  rw [streamShufflePow_X_eq_factorial_smul_basis, streamSmul_apply, streamBasis_apply]
  split_ifs <;> simp

private def streamShuffleExpAux {R : Type u} [Semiring R] (s : Stream' R) : ℕ → R
  | 0 => 1
  | n + 1 =>
    ∑ k ∈ (Finset.range (n + 1)).attach,
      (Nat.choose n k.1 : R) * (s (k.1 + 1) * streamShuffleExpAux s (n - k.1))
termination_by n => n
decreasing_by
  have hk := Finset.mem_range.mp k.2
  omega

/-- The Hurwitz shuffle exponential of a stream `s`: the unique stream satisfying
`streamShuffleExp s 0 = 1` and `(streamShuffleExp s)' = s' ⊗ streamShuffleExp s`. -/
def streamShuffleExp {R : Type u} [Semiring R] (s : Stream' R) : Stream' R :=
  streamShuffleExpAux s

/-- The `0`-th coordinate of `streamShuffleExp s` is `1`. -/
@[simp] theorem streamShuffleExp_zero_idx {R : Type u} [Semiring R] (s : Stream' R) :
    streamShuffleExp s 0 = 1 := by
  change streamShuffleExpAux s 0 = 1
  rw [streamShuffleExpAux]

/-- Successor recurrence for `streamShuffleExp s`. -/
theorem streamShuffleExp_succ_idx {R : Type u} [Semiring R] (s : Stream' R) (n : ℕ) :
    streamShuffleExp s (n + 1) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * (s (k + 1) * streamShuffleExp s (n - k)) := by
  change streamShuffleExpAux s (n + 1) = _
  rw [streamShuffleExpAux]
  exact Finset.sum_attach (Finset.range (n + 1))
    (fun k ↦ (n.choose k : R) * (s (k + 1) * streamShuffleExpAux s (n - k)))

/-- The head of `streamShuffleExp s` is `1`. -/
@[simp] theorem streamShuffleExp_head {R : Type u} [Semiring R] (s : Stream' R) :
    (streamShuffleExp s).head = 1 :=
  streamShuffleExp_zero_idx s

/-- Behavioral differential equation `(streamShuffleExp s)' = s' ⊗ streamShuffleExp s`. -/
@[simp] theorem streamShuffleExp_tail {R : Type u} [Semiring R] (s : Stream' R) :
    (streamShuffleExp s).tail = streamShuffleMul s.tail (streamShuffleExp s) := by
  funext n
  change streamShuffleExp s (n + 1) =
    ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (s.tail k * streamShuffleExp s (n - k))
  rw [streamShuffleExp_succ_idx]
  rfl

/-- Cons-unfolding equation for `streamShuffleExp s`. -/
theorem streamShuffleExp_eq_cons {R : Type u} [Semiring R] (s : Stream' R) :
    streamShuffleExp s = Stream'.cons 1 (streamShuffleMul s.tail (streamShuffleExp s)) := by
  refine stream_eq_of_head_tail ?_ ?_
  · simp
  · rw [streamShuffleExp_tail, Stream'.tail_cons]

/-- The Hurwitz exponential of the zero stream is `streamOne`. -/
@[simp] theorem streamShuffleExp_zero {R : Type u} [Semiring R] :
    streamShuffleExp (streamZero : Stream' R) = streamOne := by
  refine stream_eq_of_head_tail ?_ ?_
  · simp
  · rw [streamShuffleExp_tail, streamZero_tail, streamShuffleMul_zero_left, streamOne_tail]

/-- The Hurwitz exponential of `r • X` is the geometric stream `n ↦ r ^ n`. -/
theorem streamShuffleExp_smul_X {R : Type u} [CommSemiring R] (r : R) :
    streamShuffleExp (streamSmul r streamX) = streamGeom r := by
  refine streamUpToContext_bisim_eq
    (Rel := fun a b ↦ a = streamShuffleExp (streamSmul r streamX) ∧ b = streamGeom r)
    ?_ ⟨rfl, rfl⟩
  rintro _ _ ⟨rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [streamShuffleExp_head]
    change 1 = r ^ 0
    rw [pow_zero]
  · rw [streamShuffleExp_tail, streamSmul_tail, streamX_tail, streamShuffleMul_smul_left,
      streamShuffleMul_one_left]
    have hgeom : (streamGeom r).tail = streamSmul r (streamGeom r) := by
      funext n
      change r ^ (n + 1) = r * r ^ n
      rw [pow_succ']
    rw [hgeom]
    exact .smul r (.base ⟨rfl, rfl⟩)

/-- The Hurwitz exponential of `X` is the constant all-ones stream. -/
theorem streamShuffleExp_X_eq_allOnes {R : Type u} [CommSemiring R] :
    streamShuffleExp (streamX : Stream' R) = streamAllOnes := by
  have hX : (streamX : Stream' R) = streamSmul (1 : R) streamX := by
    funext n; simp
  have h1 : streamGeom (1 : R) = streamAllOnes := by
    funext n; simp [streamGeom_apply]
  rw [hX, streamShuffleExp_smul_X, h1]

/-- Exponential homomorphism law: `exp(s + t) = exp(s) ⊗ exp(t)`. -/
theorem streamShuffleExp_add {R : Type u} [CommSemiring R] (s t : Stream' R) :
    streamShuffleExp (streamAdd s t) =
      streamShuffleMul (streamShuffleExp s) (streamShuffleExp t) := by
  refine streamUpToContext_bisim_eq
    (Rel := fun a b ↦
      ∃ x y, a = streamShuffleExp (streamAdd x y) ∧
        b = streamShuffleMul (streamShuffleExp x) (streamShuffleExp y))
    ?_ ⟨s, t, rfl, rfl⟩
  rintro _ _ ⟨x, y, rfl, rfl⟩
  refine ⟨by simp, ?_⟩
  rw [streamShuffleExp_tail, streamAdd_tail, streamShuffleMul_add_left]
  rw [streamShuffleMul_tail, streamShuffleExp_tail, streamShuffleExp_tail]
  rw [streamShuffleMul_assoc,
    ← streamShuffleMul_assoc (streamShuffleExp x) y.tail (streamShuffleExp y),
    streamShuffleMul_comm (streamShuffleExp x) y.tail, streamShuffleMul_assoc]
  exact .add (.shuffle (.refl x.tail) (.base ⟨x, y, rfl, rfl⟩))
    (.shuffle (.refl y.tail) (.base ⟨x, y, rfl, rfl⟩))

/-- Product of `exp(s)` and `exp(-s)` in the Hurwitz shuffle ring is `1`. -/
theorem streamShuffleExp_neg_mul {R : Type u} [CommRing R] (s : Stream' R) :
    streamShuffleMul (streamShuffleExp s) (streamShuffleExp (streamNeg s)) = streamOne := by
  rw [← streamShuffleExp_add]
  have hzero : streamAdd s (streamNeg s) = streamZero := by
    funext n; simp [streamAdd_apply, streamNeg_apply]
  rw [hzero, streamShuffleExp_zero]

/-- Every Hurwitz exponential `streamShuffleExp s` is a unit in `streamShuffleCommRing R`. -/
theorem isUnit_streamShuffleExp {R : Type u} [CommRing R] (s : Stream' R) :
    let _ : CommRing (Stream' R) := streamShuffleCommRing R
    IsUnit (streamShuffleExp s) := by
  let _ : CommRing (Stream' R) := streamShuffleCommRing R
  refine ⟨⟨streamShuffleExp s, streamShuffleExp (streamNeg s),
    streamShuffleExp_neg_mul s, ?_⟩, rfl⟩
  change streamShuffleMul (streamShuffleExp (streamNeg s)) (streamShuffleExp s) = streamOne
  rw [streamShuffleMul_comm, streamShuffleExp_neg_mul]

/-! ### Section 3: Polynomial embedding and rational Cauchy streams over a field -/

section RationalStreams

open scoped PaperLib.Data.Stream

/-- Embed a polynomial `P : Polynomial R` as the eventually-zero stream of its coefficients. -/
@[expose] def ofPolynomial {R : Type u} [Semiring R] (P : Polynomial R) : Stream' R :=
  fun n ↦ P.coeff n

/-- Definitional expansion of `ofPolynomial`. -/
theorem ofPolynomial_def {R : Type u} [Semiring R] (P : Polynomial R) :
    ofPolynomial P = fun n ↦ P.coeff n := rfl

/-- Coordinate evaluation of `ofPolynomial P`. -/
@[simp] theorem ofPolynomial_apply {R : Type u} [Semiring R] (P : Polynomial R) (n : ℕ) :
    ofPolynomial P n = P.coeff n := rfl

/-- The head of `ofPolynomial P` is `P.coeff 0`. -/
@[simp] theorem ofPolynomial_head {R : Type u} [Semiring R] (P : Polynomial R) :
    (ofPolynomial P).head = P.coeff 0 := rfl

/-- The polynomial embedding maps `0` to `streamZero`. -/
@[simp] theorem ofPolynomial_zero {R : Type u} [Semiring R] :
    ofPolynomial (0 : Polynomial R) = streamZero := by
  funext _; simp

/-- The polynomial embedding maps `1` to `streamOne`. -/
@[simp] theorem ofPolynomial_one {R : Type u} [Semiring R] :
    ofPolynomial (1 : Polynomial R) = streamOne := by
  funext n
  cases n with
  | zero => simp
  | succ k => simp [Polynomial.coeff_one]

/-- The polynomial embedding maps `Polynomial.C r` to `streamConstPrefix r`. -/
@[simp] theorem ofPolynomial_C {R : Type u} [Semiring R] (r : R) :
    ofPolynomial (Polynomial.C r) = streamConstPrefix r := by
  funext n
  cases n with
  | zero => simp
  | succ k => simp

/-- The polynomial embedding maps `Polynomial.X` to `streamX`. -/
@[simp] theorem ofPolynomial_X {R : Type u} [Semiring R] :
    ofPolynomial (Polynomial.X : Polynomial R) = streamX := by
  funext n
  rcases n with _ | _ | k <;> simp [Polynomial.coeff_X]

/-- The polynomial embedding preserves addition. -/
@[simp] theorem ofPolynomial_add {R : Type u} [Semiring R] (P Q : Polynomial R) :
    ofPolynomial (P + Q) = streamAdd (ofPolynomial P) (ofPolynomial Q) := by
  funext n; simp

/-- The polynomial embedding preserves negation. -/
@[simp] theorem ofPolynomial_neg {R : Type u} [Ring R] (P : Polynomial R) :
    ofPolynomial (-P) = streamNeg (ofPolynomial P) := by
  funext n; simp

/-- The polynomial embedding preserves scalar multiplication. -/
@[simp] theorem ofPolynomial_smul {R : Type u} [Semiring R] (r : R) (P : Polynomial R) :
    ofPolynomial (r • P) = streamSmul r (ofPolynomial P) := by
  funext n; simp

/-- Composing `ofPolynomial` with `streamToPowerSeries` recovers the coercion to `PowerSeries R`. -/
@[simp] theorem streamToPowerSeries_ofPolynomial {R : Type u} [Semiring R] (P : Polynomial R) :
    streamToPowerSeries (ofPolynomial P) = (P : PowerSeries R) := by
  ext n; simp

/-- The polynomial embedding sends polynomial multiplication to Cauchy convolution. -/
@[simp] theorem ofPolynomial_mul {R : Type u} [CommSemiring R] (P Q : Polynomial R) :
    ofPolynomial (P * Q) = streamCauchyConv (ofPolynomial P) (ofPolynomial Q) := by
  apply streamToPowerSeries_injective
  rw [streamToPowerSeries_ofPolynomial, Polynomial.coe_mul, streamToPowerSeries_cauchyConv,
    streamToPowerSeries_ofPolynomial, streamToPowerSeries_ofPolynomial]

/-- Injectivity of the polynomial coefficient embedding `ofPolynomial`. -/
theorem ofPolynomial_injective {R : Type u} [Semiring R] :
    Function.Injective (ofPolynomial (R := R)) := by
  intro P Q h
  ext n
  exact congrFun h n

/-- A stream `s : Stream' R` over a commutative ring `R` is Cauchy-rational if there exist
polynomials `P, Q : Polynomial R` with `IsUnit (Q.coeff 0)` such that `s ×_C Q = P`. -/
@[expose] def IsRationalCauchyStream {R : Type u} [CommRing R] (s : Stream' R) : Prop :=
  ∃ P Q : Polynomial R, IsUnit (Q.coeff 0) ∧
    streamCauchyConv s (ofPolynomial Q) = ofPolynomial P

/-- Definitional characterization of `IsRationalCauchyStream`. -/
theorem isRationalCauchyStream_iff {R : Type u} [CommRing R] (s : Stream' R) :
    IsRationalCauchyStream s ↔
      ∃ P Q : Polynomial R, IsUnit (Q.coeff 0) ∧
        streamCauchyConv s (ofPolynomial Q) = ofPolynomial P := Iff.rfl

/-- `streamDerivSpan K s` is closed under the stream derivative `Stream'.tail`. -/
theorem tail_mem_streamDerivSpan {K : Type u} [Field K] {s u : Stream' K}
    (hu : u ∈ streamDerivSpan K s) : u.tail ∈ streamDerivSpan K s := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨n, rfl⟩
    rw [Stream'.tail_drop']
    exact drop_mem_streamDerivSpan s (n + 1)
  · exact Submodule.zero_mem _
  · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; exact Submodule.smul_mem _ c hx

/-- Over any field `K`, `IsRationalCauchyStream s` agrees with
`PaperLib.Data.Stream.HasRationalGeneratingFunction s`. -/
theorem isRationalCauchyStream_iff_hasRationalGeneratingFunction {K : Type u} [Field K]
    (s : Stream' K) :
    IsRationalCauchyStream s ↔ HasRationalGeneratingFunction s := by
  constructor
  · rintro ⟨P, Q, hQunit, hPQ⟩
    have hQ0 : Q.coeff 0 ≠ 0 := hQunit.ne_zero
    let c : K := (Q.coeff 0)⁻¹
    refine ⟨Polynomial.C c * P, Polynomial.C c * Q, ?_, ?_⟩
    · rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hQ0]
    · have hps : streamToPowerSeries s * (Q : PowerSeries K) = (P : PowerSeries K) := by
        simpa [streamToPowerSeries_cauchyConv, streamToPowerSeries_ofPolynomial] using
          congrArg streamToPowerSeries hPQ
      rw [Polynomial.coe_mul, Polynomial.coe_mul]
      calc
        streamToPowerSeries s * ((Polynomial.C c : PowerSeries K) * (Q : PowerSeries K)) =
            (Polynomial.C c : PowerSeries K) * (streamToPowerSeries s * (Q : PowerSeries K)) := by
          ring
        _ = (Polynomial.C c : PowerSeries K) * (P : PowerSeries K) := by rw [hps]
  · rintro ⟨P, Q, hQ0, hPQ⟩
    refine ⟨P, Q, hQ0 ▸ isUnit_one, ?_⟩
    apply streamToPowerSeries_injective
    simpa [streamToPowerSeries_cauchyConv, streamToPowerSeries_ofPolynomial] using hPQ

/-- Over any field `K`, `IsRationalCauchyStream s` is equivalent to
`PaperLib.Data.Stream.IsRationalStream s`. -/
theorem isRationalCauchyStream_iff_isRationalStream {K : Type u} [Field K] (s : Stream' K) :
    IsRationalCauchyStream s ↔ IsRationalStream s :=
  (isRationalCauchyStream_iff_hasRationalGeneratingFunction s).trans
    (isRationalStream_iff_hasRationalGeneratingFunction s).symm

/-- **Rutten's fundamental theorem of rational streams**: a stream `s : Stream' K` over a field
`K` is Cauchy-rational if and only if its iterated derivative span `streamDerivSpan K s` is
finite-dimensional over `K`. -/
theorem stream_isRational_iff_finiteDerivSpan {K : Type u} [Field K] (s : Stream' K) :
    IsRationalCauchyStream s ↔
      Module.Finite K (PaperLib.Data.Stream.streamDerivSpan K s) :=
  (isRationalCauchyStream_iff_isRationalStream s).trans (isRationalStream_iff s)

/-- Equivalence between Cauchy-rationality and membership in a finite-dimensional
tail-invariant subspace of `Stream' K`. -/
theorem isRationalCauchyStream_iff_exists_finite_shiftInvariant {K : Type u} [Field K]
    (s : Stream' K) :
    IsRationalCauchyStream s ↔
      ∃ W : Submodule K (Stream' K), Module.Finite K W ∧ (∀ u ∈ W, u.tail ∈ W) ∧ s ∈ W := by
  constructor
  · intro hs
    rw [stream_isRational_iff_finiteDerivSpan] at hs
    exact ⟨streamDerivSpan K s, hs, fun _ hu ↦ tail_mem_streamDerivSpan hu,
      self_mem_streamDerivSpan s⟩
  · rintro ⟨W, hWfin, hWtail, hs⟩
    rw [isRationalCauchyStream_iff_isRationalStream]
    exact @isRationalStream_of_mem_finite_shiftInvariant K _ W hWfin hWtail s hs

/-! #### Closure properties of Cauchy-rational streams -/

/-- Every polynomial stream is Cauchy-rational over any commutative ring. -/
theorem isRationalCauchyStream_ofPolynomial {R : Type u} [CommRing R] (P : Polynomial R) :
    IsRationalCauchyStream (ofPolynomial P) :=
  ⟨P, 1, by simp, by simp⟩

/-- Every constant prefix stream `[r]` is Cauchy-rational over any commutative ring. -/
theorem isRationalCauchyStream_constPrefix {R : Type u} [CommRing R] (r : R) :
    IsRationalCauchyStream (streamConstPrefix r) := by
  rw [← ofPolynomial_C]
  exact isRationalCauchyStream_ofPolynomial (Polynomial.C r)

/-- Cauchy-rational streams over a field are closed under pointwise addition. -/
theorem isRationalCauchyStream_add {K : Type u} [Field K] {s t : Stream' K}
    (hs : IsRationalCauchyStream s) (ht : IsRationalCauchyStream t) :
    IsRationalCauchyStream (streamAdd s t) := by
  rw [isRationalCauchyStream_iff_isRationalStream] at hs ht ⊢
  exact isRationalStream_add hs ht

/-- Cauchy-rational streams over a field are closed under scalar multiplication. -/
theorem isRationalCauchyStream_smul {K : Type u} [Field K] (r : K) {s : Stream' K}
    (hs : IsRationalCauchyStream s) : IsRationalCauchyStream (streamSmul r s) := by
  rw [isRationalCauchyStream_iff_isRationalStream] at hs ⊢
  exact isRationalStream_smul r hs

/-- Cauchy-rational streams over a field are closed under negation. -/
theorem isRationalCauchyStream_neg {K : Type u} [Field K] {s : Stream' K}
    (hs : IsRationalCauchyStream s) : IsRationalCauchyStream (streamNeg s) := by
  rw [isRationalCauchyStream_iff_isRationalStream] at hs ⊢
  exact isRationalStream_neg hs

/-- Cauchy-rational streams over a field are closed under Cauchy convolution. -/
theorem isRationalCauchyStream_cauchyConv {K : Type u} [Field K] {s t : Stream' K}
    (hs : IsRationalCauchyStream s) (ht : IsRationalCauchyStream t) :
    IsRationalCauchyStream (streamCauchyConv s t) := by
  rw [isRationalCauchyStream_iff_isRationalStream] at hs ht ⊢
  exact isRationalStream_cauchyConv hs ht

/-- Cauchy-rational streams over a field are closed under Hurwitz shuffle multiplication. -/
theorem isRationalCauchyStream_shuffleMul {K : Type u} [Field K] {s t : Stream' K}
    (hs : IsRationalCauchyStream s) (ht : IsRationalCauchyStream t) :
    IsRationalCauchyStream (streamShuffleMul s t) := by
  rw [isRationalCauchyStream_iff_isRationalStream] at hs ht ⊢
  exact isRationalStream_shuffle_closed hs ht

/-- Cauchy-rational streams over a field are closed under Hadamard multiplication. -/
theorem isRationalCauchyStream_hadamardMul {K : Type u} [Field K] {s t : Stream' K}
    (hs : IsRationalCauchyStream s) (ht : IsRationalCauchyStream t) :
    IsRationalCauchyStream (streamHadamardMul s t) := by
  rw [isRationalCauchyStream_iff_isRationalStream] at hs ht ⊢
  exact isRationalStream_hadamard_closed hs ht

/-- Cauchy-rational streams over any commutative ring are closed under Cauchy inversion
whenever the head is invertible. -/
theorem isRationalCauchyStream_cauchyInv {R : Type u} [CommRing R] {s : Stream' R} {r : R}
    (hs : IsRationalCauchyStream s) (hr : s.head * r = 1) :
    IsRationalCauchyStream (streamCauchyInv s r) := by
  rcases hs with ⟨P, Q, hQ, hPQ⟩
  have hP0 : P.coeff 0 = s.head * Q.coeff 0 := by
    have h0 := congrArg Stream'.head hPQ
    simpa [streamCauchyConv_head, ofPolynomial_head] using h0.symm
  have hs_unit : IsUnit s.head :=
    ⟨⟨s.head, r, hr, by rw [mul_comm]; exact hr⟩, rfl⟩
  have hP_unit : IsUnit (P.coeff 0) := by
    rw [hP0]
    exact hs_unit.mul hQ
  refine ⟨Q, P, hP_unit, ?_⟩
  rw [← hPQ, ← streamCauchyConv_assoc, streamCauchyConv_streamCauchyInv_left s r hr,
    streamCauchyConv_one_left]

/-- Cauchy-rational streams over a field are closed under Cauchy inversion whenever `s.head ≠ 0`. -/
theorem isRationalCauchyStream_cauchyInv_field {K : Type u} [Field K] {s : Stream' K}
    (hs : IsRationalCauchyStream s) (hs0 : s.head ≠ 0) :
    IsRationalCauchyStream (streamCauchyInv s (s.head)⁻¹) :=
  isRationalCauchyStream_cauchyInv hs (mul_inv_cancel₀ hs0)

end RationalStreams

/-! ### Section 4: Non-vacuity and sharpness witnesses -/

/-- `streamX` is never a Cauchy convolution unit over any nontrivial commutative ring, showing
that `IsUnit s.head` is essential in `stream_cauchyConvolution_commRing_unit_iff`. -/
theorem not_isUnit_streamX_cauchy {R : Type u} [CommRing R] [Nontrivial R] :
    let _ : CommRing (Stream' R) := streamCauchyConvCommRing R
    ¬ IsUnit (streamX : Stream' R) := by
  change ¬ (let _ : CommRing (Stream' R) := streamCauchyConvCommRing R
    IsUnit (streamX : Stream' R))
  rw [stream_cauchyConvolution_commRing_unit_iff, streamX_head]
  exact not_isUnit_zero

/-- Concrete integer sharpness witness: `streamX` is not a Cauchy unit over `ℤ`. -/
theorem not_isUnit_streamX_cauchy_int :
    let _ : CommRing (Stream' ℤ) := streamCauchyConvCommRing ℤ
    ¬ IsUnit (streamX : Stream' ℤ) :=
  not_isUnit_streamX_cauchy (R := ℤ)

/-- Non-vacuity witness: `1 + X` is a unit in the Cauchy convolution ring over any commutative
ring `R`. -/
theorem isUnit_streamOne_add_streamX_cauchy {R : Type u} [CommRing R] :
    let _ : CommRing (Stream' R) := streamCauchyConvCommRing R
    IsUnit (streamAdd (streamOne : Stream' R) streamX) := by
  change (let _ : CommRing (Stream' R) := streamCauchyConvCommRing R
    IsUnit (streamAdd (streamOne : Stream' R) streamX))
  rw [stream_cauchyConvolution_commRing_unit_iff]
  change IsUnit ((1 : R) + 0)
  rw [add_zero]
  exact isUnit_one

/-- Concrete witness for `streamCauchyInv` on `1 + X`: its inverse is `(-1) ^ n`. -/
theorem streamCauchyInv_one_add_X_eq_geom_neg_one {R : Type u} [CommRing R] :
    streamCauchyInv (streamAdd (streamOne : Stream' R) streamX) 1 = streamGeom (-1 : R) := by
  have hX : streamAdd (streamOne : Stream' R) streamX =
      streamAdd streamOne (streamNeg (streamSmul (-1 : R) streamX)) := by
    funext n
    simp [streamAdd_apply, streamNeg_apply, streamSmul_apply]
  rw [hX, streamCauchyInv_one_sub_smul_X]

private theorem streamShufflePow_X_three_witness :
    let _ : CommRing (Stream' ℤ) := streamShuffleCommRing ℤ
    ((streamX : Stream' ℤ) ^ 3) 3 = 6 ∧ ((streamX : Stream' ℤ) ^ 3) 2 = 0 := by
  intro _
  rw [streamShufflePow_X_apply, streamShufflePow_X_apply]
  norm_num [Nat.factorial]

private theorem streamBasis_shuffleMul_two_three_witness :
    streamShuffleMul (streamBasis 2 : Stream' ℤ) (streamBasis 3) =
      streamSmul (10 : ℤ) (streamBasis 5) ∧
    streamShuffleMul (streamBasis 2 : Stream' ℤ) (streamBasis 3) 5 = 10 := by
  have hch : Nat.choose (2 + 3) 2 = 10 := by decide
  have hmul : streamShuffleMul (streamBasis 2 : Stream' ℤ) (streamBasis 3) =
      streamSmul (10 : ℤ) (streamBasis 5) := by
    rw [streamBasis_shuffleMul, hch]
    rfl
  refine ⟨hmul, ?_⟩
  rw [hmul, streamSmul_apply, streamBasis_apply]
  norm_num

private theorem streamShuffleExp_two_smul_X_witness :
    streamShuffleExp (streamSmul (2 : ℤ) streamX) = streamGeom (2 : ℤ) ∧
    streamShuffleExp (streamSmul (2 : ℤ) streamX) 4 = 16 := by
  refine ⟨streamShuffleExp_smul_X 2, ?_⟩
  rw [streamShuffleExp_smul_X, streamGeom_apply]
  norm_num

/-- Over every commutative ring `R`, every geometric stream `n ↦ r ^ n` is Cauchy-rational. -/
theorem isRationalCauchyStream_geom {R : Type u} [CommRing R] (r : R) :
    IsRationalCauchyStream (streamGeom r) := by
  refine ⟨1, 1 - Polynomial.C r * Polynomial.X, ?_, ?_⟩
  · simp
  · have hQ : ofPolynomial (1 - Polynomial.C r * Polynomial.X) =
        streamAdd (streamOne : Stream' R) (streamNeg (streamSmul r streamX)) := by
      funext n
      rcases n with _ | _ | k
      · simp
      · simp [Polynomial.coeff_one]
      · simp [Polynomial.coeff_one]
    rw [hQ, ofPolynomial_one, streamCauchyConv_comm]
    exact streamCauchyConv_one_sub_smul_X_geom r

/-- Over every commutative ring `R`, the Fibonacci stream `streamFib` is Cauchy-rational,
witnessed by `F ×_C (1 - X - X^2) = X`. -/
theorem isRationalCauchyStream_fib {R : Type u} [CommRing R] :
    IsRationalCauchyStream (streamFib : Stream' R) := by
  refine ⟨Polynomial.X, 1 - Polynomial.X - Polynomial.X ^ 2, ?_, ?_⟩
  · simp [Polynomial.coeff_X]
  · funext n
    rw [streamCauchyConv_apply, ofPolynomial_apply]
    have h0 : ofPolynomial (1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial R) 0 = 1 := by
      simp [Polynomial.coeff_X, Polynomial.coeff_X_pow]
    have h1 : ofPolynomial (1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial R) 1 = -1 := by
      simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    have h2 : ofPolynomial (1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial R) 2 = -1 := by
      simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    have hge3 : ∀ m : ℕ,
        ofPolynomial (1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial R) (m + 3) = 0 := by
      intro m
      simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    rcases n with _ | _ | k
    · rw [Finset.sum_range_one, streamFib_zero, zero_mul]
      simp [Polynomial.coeff_X]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      change (streamFib : Stream' R) 0 *
          ofPolynomial (1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial R) 1 +
          (streamFib : Stream' R) 1 *
          ofPolynomial (1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial R) 0 =
        (Polynomial.X : Polynomial R).coeff 1
      rw [h0, h1, streamFib_zero, streamFib_one, Polynomial.coeff_X_one]
      ring
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have htail : ∑ i ∈ Finset.range k, (streamFib : Stream' R) i *
          ofPolynomial (1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial R)
            (k + 1 + 1 - i) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hik : i < k := Finset.mem_range.mp hi
        have h3 : 3 ≤ k + 1 + 1 - i := by omega
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h3
        rw [hm, hge3 m, mul_zero]
      rw [htail, zero_add]
      have hs0 : k + 1 + 1 - k = 2 := by omega
      have hs1 : k + 1 + 1 - (k + 1) = 1 := by omega
      have hs2 : k + 1 + 1 - (k + 1 + 1) = 0 := by omega
      rw [hs0, hs1, hs2, h0, h1, h2]
      have hfib : (streamFib : Stream' R) (k + 1 + 1) =
          (streamFib : Stream' R) k + (streamFib : Stream' R) (k + 1) :=
        streamFib_add_two k
      have hcX : (Polynomial.X : Polynomial R).coeff (k + 1 + 1) = 0 := by
        simp [Polynomial.coeff_X]
      rw [hfib, hcX]
      ring

/-- Over every field `K`, the triangular-number indicator stream is not Cauchy-rational. -/
theorem not_isRationalCauchyStream_triangularIndicator (K : Type u) [Field K] :
    ¬ IsRationalCauchyStream (streamTriangularIndicator K) := by
  rw [isRationalCauchyStream_iff_isRationalStream]
  exact not_isRationalStream_triangularIndicator K

/-- Concrete positive rational-stream witnesses over `ℚ`. -/
theorem isRationalCauchyStream_geom_two_and_fib_rat :
    IsRationalCauchyStream (streamGeom (2 : ℚ)) ∧ IsRationalCauchyStream (streamFib : Stream' ℚ) :=
  ⟨isRationalCauchyStream_geom 2, isRationalCauchyStream_fib⟩

/-- Concrete negative rational-stream witness over `ℚ`. -/
theorem not_isRationalCauchyStream_triangularIndicator_rat :
    ¬ IsRationalCauchyStream (streamTriangularIndicator ℚ) :=
  not_isRationalCauchyStream_triangularIndicator ℚ

end PaperLib.Data.Stream.RuttenShuffle
