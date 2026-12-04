module

public import PaperLib.Analysis.Approximation.PronyMethod.Hankel
public import PaperLib.Data.Stream.RationalStreamCalculus

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.Stream.Init
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Lattice.Nat
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.ApplyFun
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Rutten's Stream Differential Calculus, Coinduction Up-To, and Carlyle–Paz–Fliess Rationality

This module builds on `PaperLib.Data.Stream.RationalStreamCalculus`
(`PaperLib.Data.Stream`), `PaperLib.Analysis.Approximation.PronyMethod.Hankel`, and
`Mathlib.Algebra.LinearRecurrence` to formalize Rutten's stream fundamental theorem, convolution
invertibility and quotient derivative rules, coinduction up-to linear and ring closures bridged to
`PaperLib.Data.Stream.StreamContextClosure`, and the Carlyle–Paz–Fliess theorem with exact
Hankel rank, minimal recurrence order, and `streamDerivSpan` dimension identities, verified under
standard Lean axioms.

## Main definitions

* `PaperLib.Data.Stream.RuttenHankel.streamBrzozowskiDeriv`: abbreviation for
  `PaperLib.Data.Stream.streamDeriv`.
* `PaperLib.Data.Stream.RuttenHankel.streamConst`, `PaperLib.Data.Stream.RuttenHankel.streamSub`:
  embedded constant streams and entrywise subtraction.
* `PaperLib.Data.Stream.RuttenHankel.IsStreamConvolutionUnit`,
  `PaperLib.Data.Stream.RuttenHankel.streamInv`, `PaperLib.Data.Stream.RuttenHankel.streamDiv`:
  Cauchy convolution units, explicit convolution inverse, and convolution quotient.
* `PaperLib.Data.Stream.RuttenHankel.LinearStreamRelClosure`,
  `PaperLib.Data.Stream.RuttenHankel.IsBisimulationUpToLinear`,
  `PaperLib.Data.Stream.RuttenHankel.RingStreamRelClosure`,
  `PaperLib.Data.Stream.RuttenHankel.IsBisimulationUpToRing`: linear and ring up-to bisimulation
  congruence closures.
* `PaperLib.Data.Stream.RuttenHankel.IsStreamRational`,
  `PaperLib.Data.Stream.RuttenHankel.IsStreamLinearRecurrent`,
  `PaperLib.Data.Stream.RuttenHankel.HasFiniteHankelRank`,
  `PaperLib.Data.Stream.RuttenHankel.minRecurrenceOrder`,
  `PaperLib.Data.Stream.RuttenHankel.lacunaryStream`: stream rationality over commutative rings,
  global linear recurrence, finite Hankel rank, minimal recurrence order, and a lacunary stream.

## Main results

* `PaperLib.Data.Stream.RuttenHankel.stream_fundamental_eq`,
  `PaperLib.Data.Stream.RuttenHankel.streamBrzozowskiDeriv_cauchyConv`: fundamental theorem of
  stream calculus and Cauchy convolution derivative rule.
* `PaperLib.Data.Stream.RuttenHankel.streamConvolution_inv_iff_headIsUnit`,
  `PaperLib.Data.Stream.RuttenHankel.streamBrzozowskiDeriv_streamInv`,
  `PaperLib.Data.Stream.RuttenHankel.streamBrzozowskiDeriv_streamDiv`: convolution invertibility
  criterion and inverse/quotient derivative rules.
* `PaperLib.Data.Stream.RuttenHankel.eq_of_isBisimulationUpToLinear`,
  `PaperLib.Data.Stream.RuttenHankel.eq_of_isBisimulationUpToRing`: coinduction up-to linear and
  ring congruences bridged to `PaperLib.Data.Stream.StreamContextClosure`.
* `PaperLib.Data.Stream.RuttenHankel.isStreamRational_iff_isStreamLinearRecurrent`,
  `PaperLib.Data.Stream.RuttenHankel.fliess_streamRational_iff_finiteHankelRank`,
  `PaperLib.Data.Stream.RuttenHankel.minRecurrenceOrder_eq_finrank_streamDerivSpan`,
  `PaperLib.Data.Stream.RuttenHankel.rank_hankel_eq_finrank_streamDerivSpan`,
  `PaperLib.Data.Stream.RuttenHankel.rank_hankel_eq_minRecurrenceOrder`: Carlyle–Paz–Fliess
  equivalence and exact Hankel rank, minimal recurrence order, and derivative-span dimension
  identities.

## References

* J. J. M. M. Rutten, *Rational streams coalgebraically*, Logical Methods in Computer Science 4
  (2008), no. 3, 9, `doi:10.2168/lmcs-4(3:9)2008`.
* J. Berstel and C. Reutenauer, *Noncommutative Rational Series with Applications*, Encyclopedia of
  Mathematics and its Applications, vol. 137, Cambridge University Press, 2011, Ch. 2,
  `doi:10.1017/cbo9780511760860`.
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge Studies in Advanced
  Mathematics, vol. 49, Cambridge University Press, 2012, §§4.1–4.2, `ISBN 978-1-107-60262-5`.
* F. Bonchi, D. Petrişan, D. Pous, and J. Rot, *Coinduction up-to in a fibrational setting*,
  CSL-LICS 2014, `doi:10.1145/2603088.2603149`.
* H. H. Hansen, C. Kupke, and J. Rutten, *Stream Differential Equations: Specification Formats and
  Solution Methods*, Logical Methods in Computer Science 13 (2017), no. 1, 3,
  `doi:10.23638/lmcs-13(1:3)2017`.
-/

public section

namespace PaperLib.Data.Stream.RuttenHankel

open PaperLib.Data.Stream Polynomial
open scoped PaperLib.Data.Stream PowerSeries Stream'

/-! ### 1. Brzozowski Stream Derivative and New Algebraic Stream Operations -/

section StreamOps

/-- The Brzozowski stream derivative `σ' := Stream'.tail σ`, aliasing
`PaperLib.Data.Stream.streamDeriv`. -/
abbrev streamBrzozowskiDeriv {R : Type*} (σ : Stream' R) : Stream' R :=
  PaperLib.Data.Stream.streamDeriv σ

/-- Definitional expansion of `streamBrzozowskiDeriv`. -/
theorem streamBrzozowskiDeriv_def {R : Type*} (σ : Stream' R) :
    streamBrzozowskiDeriv σ = Stream'.tail σ := by rfl

/-- Evaluating `streamBrzozowskiDeriv σ` at `n` shifts the index by `1`. -/
theorem streamBrzozowskiDeriv_apply {R : Type*} (σ : Stream' R) (n : ℕ) :
    (streamBrzozowskiDeriv σ).get n = σ.get (n + 1) := by rfl

/-- The head of `streamBrzozowskiDeriv σ` is `σ.get 1`. -/
theorem streamBrzozowskiDeriv_head {R : Type*} (σ : Stream' R) :
    Stream'.head (streamBrzozowskiDeriv σ) = σ.get 1 := by rfl

/-- Iterating `streamBrzozowskiDeriv` `k` times drops the first `k` entries of the stream. -/
theorem streamBrzozowskiDeriv_iterate {R : Type*} (k : ℕ) (σ : Stream' R) :
    streamBrzozowskiDeriv^[k] σ = Stream'.drop k σ := by
  induction k generalizing σ with
  | zero => rw [Function.iterate_zero_apply, Stream'.drop_zero]
  | succ k ih => rw [Function.iterate_succ_apply, ih, streamBrzozowskiDeriv_def, Stream'.drop_tail']

/-- Embed `r : R` as the finitely supported constant stream `(r, 0, 0, ...)`. -/
def streamConst {R : Type*} [Zero R] (r : R) : Stream' R := r :: Stream'.const 0

/-- Definitional expansion of `streamConst`. -/
theorem streamConst_def {R : Type*} [Zero R] (r : R) :
    streamConst r = (r :: Stream'.const 0) := by rfl

/-- Entrywise evaluation of `streamConst r`. -/
@[simp, grind =] theorem streamConst_apply {R : Type*} [Zero R] (r : R) (n : ℕ) :
    (streamConst r).get n = if n = 0 then r else 0 := by cases n <;> rfl

/-- The head of `streamConst r` is `r`. -/
theorem streamConst_head {R : Type*} [Zero R] (r : R) :
    Stream'.head (streamConst r) = r := by rfl

/-- Over a semiring, `streamConst 1` coincides with `streamOne`. -/
theorem streamConst_one {R : Type*} [Semiring R] :
    (streamConst (1 : R)) = streamOne := by rfl

/-- Over a semiring, `streamConst 0` coincides with `streamZero`. -/
theorem streamConst_zero {R : Type*} [Semiring R] :
    (streamConst (0 : R)) = streamZero := by ext n; cases n <;> rfl

/-- Entrywise subtraction of two streams. -/
def streamSub {R : Type*} [Sub R] (σ τ : Stream' R) : Stream' R := fun n ↦ σ.get n - τ.get n

/-- Definitional expansion of `streamSub`. -/
theorem streamSub_def {R : Type*} [Sub R] (σ τ : Stream' R) :
    streamSub σ τ = fun n ↦ σ.get n - τ.get n := by rfl

/-- Entrywise evaluation of `streamSub`. -/
@[simp, grind =] theorem streamSub_apply {R : Type*} [Sub R] (σ τ : Stream' R) (n : ℕ) :
    (streamSub σ τ).get n = σ.get n - τ.get n := by rfl

/-- The head of `streamSub σ τ` is `Stream'.head σ - Stream'.head τ`. -/
theorem streamSub_head {R : Type*} [Sub R] (σ τ : Stream' R) :
    Stream'.head (streamSub σ τ) = Stream'.head σ - Stream'.head τ := by rfl

/-- Left-multiplying `σ` by `streamX` under Cauchy convolution prepends `0` to `σ`. -/
@[scoped simp]
theorem streamCauchyConv_streamX_left {R : Type*} [Semiring R] (σ : Stream' R) :
    streamCauchyConv streamX σ = (0 :: σ) := by
  funext n; rcases n with _ | n
  · rw [streamCauchyConv_apply, Finset.range_one, Finset.sum_singleton]
    simp only [Nat.sub_self, streamX_zero, zero_mul]; rfl
  · rw [streamCauchyConv_apply, Finset.sum_eq_single 1]
    · simp only [streamX_one, one_mul, Nat.add_sub_cancel]; rfl
    · intro i _ hi
      rcases i with _ | _ | k
      · simp only [streamX_zero, zero_mul]
      · exact absurd rfl hi
      · change streamX (k + 2) * σ (n + 1 - (k + 2)) = 0
        rw [streamX_add_two, zero_mul]
    · intro hmem; exact (hmem (Finset.mem_range.mpr (Nat.succ_lt_succ (Nat.zero_lt_succ n)))).elim

end StreamOps

/-! ### 2. Additional Formal Power Series Bridge Identities -/

section PowerSeriesEquiv

/-- The constant coefficient of `streamToPowerSeries σ` is `Stream'.head σ`. -/
@[scoped simp]
theorem constantCoeff_streamToPowerSeries {R : Type*} [Semiring R] (σ : Stream' R) :
    PowerSeries.constantCoeff (streamToPowerSeries σ) = Stream'.head σ :=
  PowerSeries.constantCoeff_mk (f := (σ : ℕ → R))

/-- Two streams have equal formal power series iff they are equal. -/
@[scoped simp]
theorem streamToPowerSeries_inj {R : Type*} [Semiring R] {σ τ : Stream' R} :
    streamToPowerSeries σ = streamToPowerSeries τ ↔ σ = τ :=
  streamToPowerSeries_injective.eq_iff

/-- `streamToPowerSeries` maps `streamConst r` to `PowerSeries.C r`. -/
@[simp] theorem streamToPowerSeries_const {R : Type*} [Semiring R] (r : R) :
    streamToPowerSeries (streamConst r) = PowerSeries.C r := by
  ext n; rw [coeff_streamToPowerSeries]; change (streamConst r).get n = _
  rw [streamConst_apply, PowerSeries.coeff_C]

/-- `streamToPowerSeries` preserves `streamSub`. -/
@[simp] theorem streamToPowerSeries_sub {R : Type*} [Ring R] (σ τ : Stream' R) :
    streamToPowerSeries (streamSub σ τ) = streamToPowerSeries σ - streamToPowerSeries τ := by
  ext n
  rw [map_sub, coeff_streamToPowerSeries, coeff_streamToPowerSeries, coeff_streamToPowerSeries]
  rfl

/-- Fundamental power-series relation for the Brzozowski derivative over a semiring. -/
theorem streamToPowerSeries_eq_C_add_X_mul_deriv {R : Type*} [Semiring R] (σ : Stream' R) :
    streamToPowerSeries σ = PowerSeries.C (Stream'.head σ) +
      PowerSeries.X * streamToPowerSeries (streamBrzozowskiDeriv σ) := by
  ext n; rcases n with _ | n
  · simp only [coeff_streamToPowerSeries, PowerSeries.coeff_zero_eq_constantCoeff, map_add,
      PowerSeries.constantCoeff_C, map_mul, PowerSeries.constantCoeff_X,
      constantCoeff_streamToPowerSeries, zero_mul, add_zero]; rfl
  · simp only [coeff_streamToPowerSeries, map_add, PowerSeries.coeff_succ_C,
      PowerSeries.coeff_succ_X_mul, streamDeriv_apply, zero_add]

/-- Power-series identity `X * Φ(σ') = Φ(σ) - C (head σ)` over a ring. -/
theorem streamToPowerSeries_brzozowskiDeriv {R : Type*} [Ring R] (σ : Stream' R) :
    PowerSeries.X * streamToPowerSeries (streamBrzozowskiDeriv σ) =
      streamToPowerSeries σ - PowerSeries.C (Stream'.head σ) :=
  eq_sub_iff_add_eq'.mpr (streamToPowerSeries_eq_C_add_X_mul_deriv σ).symm

/-- `powerSeriesToStream` maps multiplication to Cauchy convolution `streamCauchyConv`. -/
theorem powerSeriesToStream_mul {R : Type*} [Semiring R] (φ ψ : PowerSeries R) :
    powerSeriesToStream (φ * ψ) =
      streamCauchyConv (powerSeriesToStream φ) (powerSeriesToStream ψ) := by
  apply streamToPowerSeries_injective
  simp only [streamToPowerSeries_powerSeriesToStream, streamToPowerSeries_cauchyConv]

end PowerSeriesEquiv

/-! ### 3. Fundamental Theorem, Derivative Rules, Invertibility, and Quotient Rule -/

section StreamCalculus

/-- **Fundamental theorem of stream calculus.** Every stream `σ` over a semiring `R` satisfies
`σ = streamAdd (streamConst (Stream'.head σ))
  (streamCauchyConv streamX (streamBrzozowskiDeriv σ))`. -/
theorem stream_fundamental_eq {R : Type*} [Semiring R] (σ : Stream' R) :
    σ = streamAdd (streamConst (Stream'.head σ))
      (streamCauchyConv streamX (streamBrzozowskiDeriv σ)) := by
  apply streamToPowerSeries_injective
  rw [streamToPowerSeries_add, streamToPowerSeries_const, streamToPowerSeries_cauchyConv,
    streamToPowerSeries_X]
  exact streamToPowerSeries_eq_C_add_X_mul_deriv σ

/-- The Brzozowski derivative of `streamConst r` is `streamZero`. -/
theorem streamBrzozowskiDeriv_const {R : Type*} [Semiring R] (r : R) :
    streamBrzozowskiDeriv (streamConst r) = streamZero := by rfl

/-- The Brzozowski derivative commutes with `streamSub`. -/
theorem streamBrzozowskiDeriv_sub {R : Type*} [Sub R] (σ τ : Stream' R) :
    streamBrzozowskiDeriv (streamSub σ τ) =
      streamSub (streamBrzozowskiDeriv σ) (streamBrzozowskiDeriv τ) := by rfl

/-- **Product rule for the Brzozowski stream derivative** (bridged from
`PaperLib.Data.Stream.streamCauchyConv_tail`). -/
theorem streamBrzozowskiDeriv_cauchyConv {R : Type*} [Semiring R] (σ τ : Stream' R) :
    streamBrzozowskiDeriv (streamCauchyConv σ τ) =
      streamAdd (streamCauchyConv (streamBrzozowskiDeriv σ) τ)
        (streamSmul (Stream'.head σ) (streamBrzozowskiDeriv τ)) :=
  streamCauchyConv_tail σ τ

/-- A stream `σ` is a convolution unit if it has a two-sided inverse under `streamCauchyConv`. -/
def IsStreamConvolutionUnit {R : Type*} [Semiring R] (σ : Stream' R) : Prop :=
  ∃ τ : Stream' R, streamCauchyConv σ τ = streamOne ∧ streamCauchyConv τ σ = streamOne

/-- Equivalence characterization of `IsStreamConvolutionUnit`. -/
theorem isStreamConvolutionUnit_iff {R : Type*} [Semiring R] (σ : Stream' R) :
    IsStreamConvolutionUnit σ ↔
      ∃ τ : Stream' R, streamCauchyConv σ τ = streamOne ∧ streamCauchyConv τ σ = streamOne :=
  Iff.rfl

/-- A stream is a convolution unit iff its formal power series is a unit in `R⟦X⟧`. -/
theorem isStreamConvolutionUnit_iff_isUnit_streamToPowerSeries {R : Type*} [Semiring R]
    (σ : Stream' R) : IsStreamConvolutionUnit σ ↔ IsUnit (streamToPowerSeries σ) := by
  constructor
  · rintro ⟨τ, hστ, hτσ⟩
    refine ⟨⟨streamToPowerSeries σ, streamToPowerSeries τ, ?_, ?_⟩, rfl⟩
    · simpa only [← streamToPowerSeries_cauchyConv, ← streamToPowerSeries_one] using
        congrArg streamToPowerSeries hστ
    · simpa only [← streamToPowerSeries_cauchyConv, ← streamToPowerSeries_one] using
        congrArg streamToPowerSeries hτσ
  · rintro ⟨⟨a, b, hab, hba⟩, ha⟩
    use powerSeriesToStream b
    exact ⟨streamToPowerSeries_injective (by simpa [← ha] using hab),
      streamToPowerSeries_injective (by simpa [← ha] using hba)⟩

/-- **Convolution invertibility criterion.** Over a commutative ring `R`, a stream `σ` is
invertible under Cauchy convolution iff `Stream'.head σ` is a unit in `R`. -/
theorem streamConvolution_inv_iff_headIsUnit {R : Type*} [CommRing R] (σ : Stream' R) :
    IsStreamConvolutionUnit σ ↔ IsUnit (Stream'.head σ) := by
  rw [isStreamConvolutionUnit_iff_isUnit_streamToPowerSeries,
    PowerSeries.isUnit_iff_constantCoeff, constantCoeff_streamToPowerSeries]

private def streamInvAux {R : Type*} [Ring R] (σ : Stream' R) (u : Rˣ) : ℕ → R
  | 0 => (↑u⁻¹ : R)
  | n + 1 => -(↑u⁻¹ : R) * ∑ i : Fin (n + 1), σ.get (i.val + 1) * streamInvAux σ u (n - i.val)

/-- Explicit convolution inverse of `σ` given a unit `u : Rˣ` witnessing `Stream'.head σ`. -/
def streamInv {R : Type*} [CommRing R] (σ : Stream' R) (u : Rˣ) : Stream' R := streamInvAux σ u

/-- The entry of `streamInv σ u` at `0` is `↑u⁻¹`. -/
@[simp] theorem streamInv_zero {R : Type*} [CommRing R] (σ : Stream' R) (u : Rˣ) :
    (streamInv σ u).get 0 = (↑u⁻¹ : R) := by
  change streamInvAux σ u 0 = (↑u⁻¹ : R); rw [streamInvAux]

/-- The entry of `streamInv σ u` at `n + 1`. -/
@[simp] theorem streamInv_succ {R : Type*} [CommRing R] (σ : Stream' R) (u : Rˣ) (n : ℕ) :
    (streamInv σ u).get (n + 1) =
      -(↑u⁻¹ : R) * ∑ i : Fin (n + 1), σ.get (i.val + 1) * (streamInv σ u).get (n - i.val) := by
  change streamInvAux σ u (n + 1) = _
  rw [streamInvAux]
  rfl

/-- The head of `streamInv σ u` is `↑u⁻¹`. -/
theorem streamInv_head {R : Type*} [CommRing R] (σ : Stream' R) (u : Rˣ) :
    Stream'.head (streamInv σ u) = (↑u⁻¹ : R) :=
  streamInv_zero σ u

/-- **Inverse derivative rule.** -/
theorem streamBrzozowskiDeriv_streamInv {R : Type*} [CommRing R] (σ : Stream' R) (u : Rˣ) :
    streamBrzozowskiDeriv (streamInv σ u) =
      streamNeg (streamSmul (↑u⁻¹ : R)
        (streamCauchyConv (streamBrzozowskiDeriv σ) (streamInv σ u))) := by
  ext n
  rw [streamBrzozowskiDeriv_apply]
  change streamInvAux σ u (n + 1) = -(↑u⁻¹ * ∑ i ∈ Finset.range (n + 1),
    (streamBrzozowskiDeriv σ).get i * streamInvAux σ u (n - i))
  rw [streamInvAux.eq_2,
    Fin.sum_univ_eq_sum_range (fun i ↦ σ.get (i + 1) * streamInvAux σ u (n - i)), neg_mul]
  rfl

/-- Right inverse property for `streamInv` when `Stream'.head σ = (u : R)`. -/
theorem streamCauchyConv_streamInv {R : Type*} [CommRing R] {σ : Stream' R} {u : Rˣ}
    (h : Stream'.head σ = (u : R)) : streamCauchyConv σ (streamInv σ u) = streamOne := by
  funext n; rcases n with _ | n
  · rw [show streamCauchyConv σ (streamInv σ u) 0 =
      Stream'.head (streamCauchyConv σ (streamInv σ u)) from rfl,
      streamCauchyConv_head, h, streamInv_head, Units.mul_inv]; rfl
  · rw [streamCauchyConv_apply, Finset.sum_range_succ', streamOne_succ]
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    have h0 : σ 0 = (u : R) := h
    have hd := congrFun (streamBrzozowskiDeriv_streamInv σ u) n
    rw [streamBrzozowskiDeriv_def] at hd
    change (streamInv σ u) (n + 1) =
      -(↑u⁻¹ * ∑ i ∈ Finset.range (n + 1), σ (i + 1) * (streamInv σ u) (n - i)) at hd
    rw [h0, hd]
    set S : R := ∑ i ∈ Finset.range (n + 1), σ (i + 1) * (streamInv σ u) (n - i)
    calc S + (u : R) * -(↑u⁻¹ * S) = (1 - (u : R) * (↑u⁻¹ : R)) * S := by ring
      _ = 0 := by rw [Units.mul_inv, sub_self, zero_mul]

/-- Left inverse property for `streamInv` when `Stream'.head σ = (u : R)`. -/
theorem streamInv_streamCauchyConv {R : Type*} [CommRing R] {σ : Stream' R} {u : Rˣ}
    (h : Stream'.head σ = (u : R)) : streamCauchyConv (streamInv σ u) σ = streamOne := by
  apply streamToPowerSeries_injective
  rw [streamToPowerSeries_cauchyConv, mul_comm, ← streamToPowerSeries_cauchyConv,
    streamCauchyConv_streamInv h]

/-- Explicit convolution quotient `σ / τ` with respect to a unit `u : Rˣ`. -/
def streamDiv {R : Type*} [CommRing R] (σ τ : Stream' R) (u : Rˣ) : Stream' R :=
  streamCauchyConv σ (streamInv τ u)

/-- Definitional expansion of `streamDiv`. -/
theorem streamDiv_def {R : Type*} [CommRing R] (σ τ : Stream' R) (u : Rˣ) :
    streamDiv σ τ u = streamCauchyConv σ (streamInv τ u) := by rfl

/-- The head of `streamDiv σ τ u` is `Stream'.head σ * ↑u⁻¹`. -/
theorem streamDiv_head {R : Type*} [CommRing R] (σ τ : Stream' R) (u : Rˣ) :
    Stream'.head (streamDiv σ τ u) = Stream'.head σ * (↑u⁻¹ : R) := by
  rw [streamDiv_def, streamCauchyConv_head, streamInv_head]

/-- Multiplying `streamDiv σ τ u` by `τ` recovers `σ` when `Stream'.head τ = (u : R)`. -/
theorem streamDiv_mul_cancel {R : Type*} [CommRing R] (σ : Stream' R) {τ : Stream' R} {u : Rˣ}
    (h : Stream'.head τ = (u : R)) : streamCauchyConv (streamDiv σ τ u) τ = σ := by
  apply streamToPowerSeries_injective
  rw [streamDiv_def, streamToPowerSeries_cauchyConv, streamToPowerSeries_cauchyConv, mul_assoc,
    ← streamToPowerSeries_cauchyConv, streamInv_streamCauchyConv h, streamToPowerSeries_one,
    mul_one]

/-- **Quotient derivative rule (Rutten form).** -/
theorem streamBrzozowskiDeriv_streamDiv {R : Type*} [CommRing R] (σ τ : Stream' R) (u : Rˣ) :
    streamBrzozowskiDeriv (streamDiv σ τ u) =
      streamDiv (streamSub (streamBrzozowskiDeriv σ)
        (streamSmul (Stream'.head σ * (↑u⁻¹ : R)) (streamBrzozowskiDeriv τ))) τ u := by
  rw [streamDiv_def, streamBrzozowskiDeriv_cauchyConv, streamBrzozowskiDeriv_streamInv]
  apply streamToPowerSeries_injective
  simp only [streamDiv_def, streamToPowerSeries_add, streamToPowerSeries_cauchyConv,
    streamToPowerSeries_smul, streamToPowerSeries_neg, streamToPowerSeries_sub, map_mul]
  ring

/-- Quotient derivative rule expressed with `Stream'.head τ` when `Stream'.head τ = (u : R)`. -/
theorem streamBrzozowskiDeriv_streamDiv_of_head_eq {R : Type*} [CommRing R]
    (σ : Stream' R) {τ : Stream' R} {u : Rˣ} (h : Stream'.head τ = (u : R)) :
    streamBrzozowskiDeriv (streamDiv σ τ u) =
      streamSmul (↑u⁻¹ : R) (streamDiv (streamSub (streamSmul (Stream'.head τ)
        (streamBrzozowskiDeriv σ)) (streamSmul (Stream'.head σ) (streamBrzozowskiDeriv τ)))
        τ u) := by
  rw [streamBrzozowskiDeriv_streamDiv]; apply streamToPowerSeries_injective
  simp only [streamDiv_def, streamToPowerSeries_smul, streamToPowerSeries_cauchyConv,
    streamToPowerSeries_sub, map_mul, h]
  have hu : (↑u⁻¹ : R) * (u : R) = 1 := Units.inv_mul u
  rw [sub_mul, sub_mul, mul_sub]; congr 1
  · rw [← mul_assoc, ← mul_assoc, ← PowerSeries.C.map_mul, hu, map_one, one_mul]
  · ring

end StreamCalculus

/-! ### 4. Bisimulation Up-To Linear and Ring Closures Bridged to Context Closure -/

section CoinductionUpTo

/-- The linear congruence closure of `Rel` on `Stream' R`. -/
inductive LinearStreamRelClosure {R : Type*} [Semiring R]
    (Rel : Stream' R → Stream' R → Prop) : Stream' R → Stream' R → Prop
  | of {σ τ} : Rel σ τ → LinearStreamRelClosure Rel σ τ
  | refl (σ) : LinearStreamRelClosure Rel σ σ
  | symm {σ τ} : LinearStreamRelClosure Rel σ τ → LinearStreamRelClosure Rel τ σ
  | trans {σ₁ σ₂ σ₃} : LinearStreamRelClosure Rel σ₁ σ₂ →
      LinearStreamRelClosure Rel σ₂ σ₃ → LinearStreamRelClosure Rel σ₁ σ₃
  | add {σ₁ σ₂ τ₁ τ₂} : LinearStreamRelClosure Rel σ₁ σ₂ →
      LinearStreamRelClosure Rel τ₁ τ₂ →
      LinearStreamRelClosure Rel (streamAdd σ₁ τ₁) (streamAdd σ₂ τ₂)
  | smul (c : R) {σ τ} : LinearStreamRelClosure Rel σ τ →
      LinearStreamRelClosure Rel (streamSmul c σ) (streamSmul c τ)

/-- Over a ring `R`, `LinearStreamRelClosure` is closed under `streamSub`. -/
theorem LinearStreamRelClosure.sub {R : Type*} [Ring R] {Rel : Stream' R → Stream' R → Prop}
    {σ₁ σ₂ τ₁ τ₂ : Stream' R} (h₁ : LinearStreamRelClosure Rel σ₁ σ₂)
    (h₂ : LinearStreamRelClosure Rel τ₁ τ₂) :
    LinearStreamRelClosure Rel (streamSub σ₁ τ₁) (streamSub σ₂ τ₂) := by
  have hsub (ρ₁ ρ₂ : Stream' R) : streamSub ρ₁ ρ₂ = streamAdd ρ₁ (streamSmul (-1 : R) ρ₂) := by
    ext n; rw [streamSub_apply]; change ρ₁ n - ρ₂ n = ρ₁ n + (-1 : R) * ρ₂ n
    rw [sub_eq_add_neg, neg_one_mul]
  rw [hsub σ₁ τ₁, hsub σ₂ τ₂]
  exact LinearStreamRelClosure.add h₁ (LinearStreamRelClosure.smul (-1) h₂)

/-- Embed `LinearStreamRelClosure Rel` into `PaperLib.Data.Stream.StreamContextClosure Rel`. -/
theorem LinearStreamRelClosure.toStreamContextClosure {R : Type*} [Semiring R]
    {Rel : Stream' R → Stream' R → Prop} {σ τ : Stream' R}
    (h : LinearStreamRelClosure Rel σ τ) : StreamContextClosure Rel σ τ := by
  induction h with
  | of hxy => exact .base hxy
  | refl ρ => exact .refl ρ
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂
  | smul c _ ih => exact .smul c ih

/-- A relation `Rel` is a bisimulation up to linear combinations if related streams have equal
heads and their derivatives lie in `LinearStreamRelClosure Rel`. -/
def IsBisimulationUpToLinear {R : Type*} [Semiring R]
    (Rel : Stream' R → Stream' R → Prop) : Prop :=
  ∀ ⦃σ τ : Stream' R⦄, Rel σ τ → Stream'.head σ = Stream'.head τ ∧
    LinearStreamRelClosure Rel (streamBrzozowskiDeriv σ) (streamBrzozowskiDeriv τ)

/-- Characterization of `IsBisimulationUpToLinear`. -/
theorem isBisimulationUpToLinear_iff {R : Type*} [Semiring R]
    (Rel : Stream' R → Stream' R → Prop) :
    IsBisimulationUpToLinear Rel ↔ ∀ ⦃σ τ : Stream' R⦄, Rel σ τ →
      Stream'.head σ = Stream'.head τ ∧
        LinearStreamRelClosure Rel (streamBrzozowskiDeriv σ) (streamBrzozowskiDeriv τ) := Iff.rfl

/-- Every `IsBisimulationUpToLinear` is a `PaperLib.Data.Stream.IsStreamBisimUpToContext`. -/
theorem IsBisimulationUpToLinear.toIsStreamBisimUpToContext {R : Type*} [Semiring R]
    {Rel : Stream' R → Stream' R → Prop} (hRel : IsBisimulationUpToLinear Rel) :
    IsStreamBisimUpToContext Rel := fun _ _ h ↦
  ⟨(hRel h).1, (hRel h).2.toStreamContextClosure⟩

/-- If `Rel` is a bisimulation up to linear combinations, `LinearStreamRelClosure Rel` is a
stream bisimulation (`PaperLib.Data.Stream.IsStreamBisim`). -/
theorem isStreamBisim_linearStreamRelClosure {R : Type*} [Semiring R]
    {Rel : Stream' R → Stream' R → Prop} (hRel : IsBisimulationUpToLinear Rel) :
    IsStreamBisim (LinearStreamRelClosure Rel) := by
  intro σ τ h; induction h with
  | of hxy => exact hRel hxy
  | refl ρ => exact ⟨rfl, LinearStreamRelClosure.refl _⟩
  | symm _ ih => exact ⟨ih.1.symm, LinearStreamRelClosure.symm ih.2⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, LinearStreamRelClosure.trans ih₁.2 ih₂.2⟩
  | add _ _ ih₁ ih₂ =>
    exact ⟨by simp only [streamAdd_head, ih₁.1, ih₂.1], LinearStreamRelClosure.add ih₁.2 ih₂.2⟩
  | smul c _ ih =>
    exact ⟨by simp only [streamSmul_head, ih.1], LinearStreamRelClosure.smul c ih.2⟩

/-- **Coinduction up to linear combinations** (proved via
`PaperLib.Data.Stream.streamUpToContext_bisim_eq`). -/
theorem eq_of_isBisimulationUpToLinear {R : Type*} [Semiring R]
    {Rel : Stream' R → Stream' R → Prop} (hRel : IsBisimulationUpToLinear Rel)
    {σ τ : Stream' R} (h : Rel σ τ) : σ = τ :=
  streamUpToContext_bisim_eq hRel.toIsStreamBisimUpToContext h

/-- The ring/convolution congruence closure of `Rel` on `Stream' R` (the linear + Cauchy
convolution fragment of `PaperLib.Data.Stream.StreamContextClosure`). -/
inductive RingStreamRelClosure {R : Type*} [Semiring R]
    (Rel : Stream' R → Stream' R → Prop) : Stream' R → Stream' R → Prop
  | of {σ τ} : Rel σ τ → RingStreamRelClosure Rel σ τ
  | refl (σ) : RingStreamRelClosure Rel σ σ
  | symm {σ τ} : RingStreamRelClosure Rel σ τ → RingStreamRelClosure Rel τ σ
  | trans {σ₁ σ₂ σ₃} : RingStreamRelClosure Rel σ₁ σ₂ →
      RingStreamRelClosure Rel σ₂ σ₃ → RingStreamRelClosure Rel σ₁ σ₃
  | add {σ₁ σ₂ τ₁ τ₂} : RingStreamRelClosure Rel σ₁ σ₂ →
      RingStreamRelClosure Rel τ₁ τ₂ →
      RingStreamRelClosure Rel (streamAdd σ₁ τ₁) (streamAdd σ₂ τ₂)
  | smul (c : R) {σ τ} : RingStreamRelClosure Rel σ τ →
      RingStreamRelClosure Rel (streamSmul c σ) (streamSmul c τ)
  | mul {σ₁ σ₂ τ₁ τ₂} : RingStreamRelClosure Rel σ₁ σ₂ →
      RingStreamRelClosure Rel τ₁ τ₂ →
      RingStreamRelClosure Rel (streamCauchyConv σ₁ τ₁) (streamCauchyConv σ₂ τ₂)

/-- `LinearStreamRelClosure Rel` embeds into `RingStreamRelClosure Rel`. -/
theorem RingStreamRelClosure.of_linear {R : Type*} [Semiring R]
    {Rel : Stream' R → Stream' R → Prop} {σ τ : Stream' R}
    (h : LinearStreamRelClosure Rel σ τ) : RingStreamRelClosure Rel σ τ := by
  induction h with
  | of hxy => exact RingStreamRelClosure.of hxy
  | refl ρ => exact RingStreamRelClosure.refl ρ
  | symm _ ih => exact RingStreamRelClosure.symm ih
  | trans _ _ ih₁ ih₂ => exact RingStreamRelClosure.trans ih₁ ih₂
  | add _ _ ih₁ ih₂ => exact RingStreamRelClosure.add ih₁ ih₂
  | smul c _ ih => exact RingStreamRelClosure.smul c ih

/-- Embed `RingStreamRelClosure Rel` into `PaperLib.Data.Stream.StreamContextClosure Rel`. -/
theorem RingStreamRelClosure.toStreamContextClosure {R : Type*} [Semiring R]
    {Rel : Stream' R → Stream' R → Prop} {σ τ : Stream' R}
    (h : RingStreamRelClosure Rel σ τ) : StreamContextClosure Rel σ τ := by
  induction h with
  | of hxy => exact .base hxy
  | refl ρ => exact .refl ρ
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂
  | smul c _ ih => exact .smul c ih
  | mul _ _ ih₁ ih₂ => exact .cauchy ih₁ ih₂

/-- A relation `Rel` is a bisimulation up to ring/convolution operations if related streams have
equal heads and their derivatives lie in `RingStreamRelClosure Rel`. -/
def IsBisimulationUpToRing {R : Type*} [Semiring R]
    (Rel : Stream' R → Stream' R → Prop) : Prop :=
  ∀ ⦃σ τ : Stream' R⦄, Rel σ τ → Stream'.head σ = Stream'.head τ ∧
    RingStreamRelClosure Rel (streamBrzozowskiDeriv σ) (streamBrzozowskiDeriv τ)

/-- Characterization of `IsBisimulationUpToRing`. -/
theorem isBisimulationUpToRing_iff {R : Type*} [Semiring R]
    (Rel : Stream' R → Stream' R → Prop) :
    IsBisimulationUpToRing Rel ↔ ∀ ⦃σ τ : Stream' R⦄, Rel σ τ →
      Stream'.head σ = Stream'.head τ ∧
        RingStreamRelClosure Rel (streamBrzozowskiDeriv σ) (streamBrzozowskiDeriv τ) := Iff.rfl

/-- Every `IsBisimulationUpToRing` is a `PaperLib.Data.Stream.IsStreamBisimUpToContext`. -/
theorem IsBisimulationUpToRing.toIsStreamBisimUpToContext {R : Type*} [Semiring R]
    {Rel : Stream' R → Stream' R → Prop} (hRel : IsBisimulationUpToRing Rel) :
    IsStreamBisimUpToContext Rel := fun _ _ h ↦
  ⟨(hRel h).1, (hRel h).2.toStreamContextClosure⟩

/-- **Coinduction up to ring/convolution operations** (bridged to
`PaperLib.Data.Stream.streamUpToContext_bisim_eq`). -/
theorem eq_of_isBisimulationUpToRing {R : Type*} [Semiring R]
    {Rel : Stream' R → Stream' R → Prop} (hRel : IsBisimulationUpToRing Rel)
    {σ τ : Stream' R} (h : Rel σ τ) : σ = τ :=
  streamUpToContext_bisim_eq hRel.toIsStreamBisimUpToContext h

private lemma deriv_streamCauchyConv_comm_rhs {R : Type*} [CommSemiring R] (x y : Stream' R) :
    streamBrzozowskiDeriv (streamCauchyConv x y) = streamAdd
      (streamAdd (streamSmul (Stream'.head y) (streamBrzozowskiDeriv x))
        (streamSmul (Stream'.head x) (streamBrzozowskiDeriv y)))
      (streamCauchyConv streamX
        (streamCauchyConv (streamBrzozowskiDeriv x) (streamBrzozowskiDeriv y))) := by
  apply streamToPowerSeries_injective
  simp only [streamBrzozowskiDeriv_cauchyConv, streamToPowerSeries_add,
    streamToPowerSeries_cauchyConv, streamToPowerSeries_smul, streamToPowerSeries_X]
  conv_lhs => rw [streamToPowerSeries_eq_C_add_X_mul_deriv y]
  ring

/-- Commutativity of Cauchy convolution proved directly via coinduction up to ring operations
(bridged into `PaperLib.Data.Stream.IsStreamBisimUpToContext`). -/
theorem streamCauchyConv_comm_via_coinduction {R : Type*} [CommSemiring R] (a b : Stream' R) :
    streamCauchyConv a b = streamCauchyConv b a := by
  let Rel : Stream' R → Stream' R → Prop :=
    fun σ τ ↦ ∃ x y : Stream' R, σ = streamCauchyConv x y ∧ τ = streamCauchyConv y x
  refine eq_of_isBisimulationUpToRing (Rel := Rel) ?_ ⟨a, b, rfl, rfl⟩
  rintro σ τ ⟨x, y, rfl, rfl⟩
  refine ⟨by simp only [streamCauchyConv_head, mul_comm], ?_⟩
  rw [deriv_streamCauchyConv_comm_rhs x y, deriv_streamCauchyConv_comm_rhs y x,
    streamAdd_comm (streamSmul (Stream'.head x) (streamBrzozowskiDeriv y))
      (streamSmul (Stream'.head y) (streamBrzozowskiDeriv x))]
  exact RingStreamRelClosure.add (RingStreamRelClosure.refl _)
    (RingStreamRelClosure.mul (RingStreamRelClosure.refl streamX)
      (RingStreamRelClosure.of ⟨streamBrzozowskiDeriv x, streamBrzozowskiDeriv y, rfl, rfl⟩))

end CoinductionUpTo

/-! ### 5. Carlyle–Paz–Fliess Theorem and Exact Hankel Rank / Minimal Order Identity -/

section FliessTheorem

/-- A stream `σ` over a commutative ring `K` is rational if there exist `P, Q : K[X]` with
`IsUnit (Q.coeff 0)` and `(Q : PowerSeries K) * streamToPowerSeries σ = (P : PowerSeries K)`.
This strictly generalizes `PaperLib.Data.Stream.HasRationalGeneratingFunction` from fields
with `Q.coeff 0 = 1` to arbitrary commutative rings. -/
def IsStreamRational {K : Type*} [CommRing K] (σ : Stream' K) : Prop :=
  ∃ P Q : K[X], IsUnit (Q.coeff 0) ∧
    (Q : PowerSeries K) * streamToPowerSeries σ = (P : PowerSeries K)

/-- Characterization of `IsStreamRational`. -/
theorem isStreamRational_iff {K : Type*} [CommRing K] (σ : Stream' K) :
    IsStreamRational σ ↔ ∃ P Q : K[X], IsUnit (Q.coeff 0) ∧
      (Q : PowerSeries K) * streamToPowerSeries σ = (P : PowerSeries K) := Iff.rfl

/-- Over any field `K`, `IsStreamRational σ` coincides with
`PaperLib.Data.Stream.HasRationalGeneratingFunction σ`. -/
theorem isStreamRational_iff_hasRationalGeneratingFunction {K : Type*} [Field K]
    (σ : Stream' K) : IsStreamRational σ ↔ HasRationalGeneratingFunction σ := by
  constructor
  · rintro ⟨P, Q, hQ0, hPQ⟩
    have hne : Q.coeff 0 ≠ 0 := hQ0.ne_zero
    refine ⟨Polynomial.C (Q.coeff 0)⁻¹ * P, Polynomial.C (Q.coeff 0)⁻¹ * Q, ?_, ?_⟩
    · simp only [Polynomial.coeff_C_mul, inv_mul_cancel₀ hne]
    · simp only [Polynomial.coe_mul, Polynomial.coe_C]
      rw [mul_comm (streamToPowerSeries σ), mul_assoc, hPQ]
  · rintro ⟨P, Q, hQ0, hPQ⟩
    refine ⟨P, Q, hQ0 ▸ isUnit_one, ?_⟩
    rwa [mul_comm]

/-- Over any field `K`, `IsStreamRational σ` is equivalent to
`PaperLib.Data.Stream.IsRationalStream σ`. -/
theorem isStreamRational_iff_isRationalStream {K : Type*} [Field K] (σ : Stream' K) :
    IsStreamRational σ ↔ IsRationalStream σ :=
  (isStreamRational_iff_hasRationalGeneratingFunction σ).trans
    (isRationalStream_iff_hasRationalGeneratingFunction σ).symm

/-- A stream `σ` over a commutative semiring `R` is linear-recurrent if it solves some
`LinearRecurrence R` globally from index `0`. -/
def IsStreamLinearRecurrent {R : Type*} [CommSemiring R] (σ : Stream' R) : Prop :=
  ∃ E : LinearRecurrence R, E.IsSolution σ.get

/-- Definitional expansion of `IsStreamLinearRecurrent`. -/
theorem isStreamLinearRecurrent_def {R : Type*} [CommSemiring R] (σ : Stream' R) :
    IsStreamLinearRecurrent σ = (∃ E : LinearRecurrence R, E.IsSolution σ.get) := by rfl

/-- Characterization of `IsStreamLinearRecurrent`. -/
theorem isStreamLinearRecurrent_iff {R : Type*} [CommSemiring R] (σ : Stream' R) :
    IsStreamLinearRecurrent σ ↔ ∃ E : LinearRecurrence R, E.IsSolution σ.get := Iff.rfl

private lemma isStreamLinearRecurrent_of_isStreamRational {K : Type*} [CommRing K] {σ : Stream' K}
    (hσ : IsStreamRational σ) : IsStreamLinearRecurrent σ := by
  rcases hσ with ⟨P, Q, hQ0, hPQ⟩
  let u : Kˣ := hQ0.unit
  let Q₁ : K[X] := Polynomial.C (↑u⁻¹ : K) * Q
  let P₁ : K[X] := Polynomial.C (↑u⁻¹ : K) * P
  have hQ₁0 : Q₁.coeff 0 = 1 := by
    simp only [Q₁, Polynomial.coeff_C_mul, show Q.coeff 0 = (u : K) from hQ0.unit_spec.symm,
      Units.inv_mul]
  have hPQ₁ : (Q₁ : PowerSeries K) * streamToPowerSeries σ = (P₁ : PowerSeries K) := by
    simp only [Q₁, P₁, Polynomial.coe_mul, Polynomial.coe_C, mul_assoc, hPQ]
  let d : ℕ := max Q₁.natDegree (P₁.natDegree + 1)
  have hQd : Q₁.natDegree ≤ d := le_max_left _ _
  have hPd : P₁.natDegree + 1 ≤ d := le_max_right _ _
  refine ⟨⟨d, fun i ↦ -Q₁.coeff (d - i.val)⟩, fun n ↦ ?_⟩
  have hcoeff := congrArg (PowerSeries.coeff (n + d)) hPQ₁
  have hPzero : (P₁ : PowerSeries K).coeff (n + d) = 0 :=
    (Polynomial.coeff_coe P₁ (n + d)).symm ▸ Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hPzero, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (Q₁ : PowerSeries K).coeff i * (streamToPowerSeries σ).coeff j)] at hcoeff
  have hsum_eq :
      (∑ k ∈ Finset.range (n + d + 1),
        (Q₁ : PowerSeries K).coeff k * (streamToPowerSeries σ).coeff (n + d - k)) =
        ∑ k ∈ Finset.range (d + 1), Q₁.coeff k * σ.get (n + d - k) := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ n + d + 1))]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.coeff_coe, coeff_streamToPowerSeries]; rfl
    · intro k hk hk'; rw [Finset.mem_range] at hk hk'
      rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  rw [hsum_eq, Finset.sum_range_succ'] at hcoeff
  simp only [Nat.sub_zero, hQ₁0, one_mul] at hcoeff
  have htail :
      (∑ i ∈ Finset.range d, Q₁.coeff (i + 1) * σ.get (n + d - (i + 1))) =
        ∑ i : Fin d, Q₁.coeff (d - i.val) * σ.get (n + i.val) := by
    rw [← Finset.sum_range_reflect (fun i ↦ Q₁.coeff (i + 1) * σ.get (n + d - (i + 1))) d,
      ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show d - 1 - i.val + 1 = d - i.val by omega,
        show n + d - (d - i.val) = n + i.val by omega]
  rw [htail] at hcoeff; rw [eq_neg_of_add_eq_zero_right hcoeff, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma isStreamRational_of_isStreamLinearRecurrent {K : Type*} [CommRing K] {σ : Stream' K}
    (hσ : IsStreamLinearRecurrent σ) : IsStreamRational σ := by
  rcases hσ with ⟨E, hE⟩
  let Q : K[X] := 1 - ∑ i : Fin E.order, Polynomial.monomial (E.order - i.val) (E.coeffs i)
  let P : K[X] := PowerSeries.trunc E.order ((Q : PowerSeries K) * streamToPowerSeries σ)
  refine ⟨P, Q, ?_, ?_⟩
  · have hQ0 : Q.coeff 0 = 1 := by
      simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_one, ↓reduceIte,
        Polynomial.finsetSum_coeff, sub_eq_self]
      exact Finset.sum_eq_zero fun i _ ↦ by
        have hi : i.val < E.order := i.isLt
        rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (by omega)]
    exact hQ0 ▸ isUnit_one
  · ext m; rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hm
    · rfl
    · obtain ⟨n, rfl⟩ : ∃ n, m = E.order + n := ⟨m - E.order, by omega⟩
      have hQcoe : (Q : PowerSeries K) =
          1 - ∑ i : Fin E.order, PowerSeries.monomial (E.order - i.val) (E.coeffs i) := by
        change Polynomial.coeToPowerSeries.ringHom Q = _
        simp only [Q, map_sub, map_one, map_sum, Polynomial.coeToPowerSeries.ringHom_apply,
          Polynomial.coe_monomial]
      rw [hQcoe, sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum, coeff_streamToPowerSeries]
      have hterm (i : Fin E.order) :
          PowerSeries.coeff (E.order + n)
            (PowerSeries.monomial (E.order - i.val) (E.coeffs i) * streamToPowerSeries σ) =
            E.coeffs i * σ.get (n + i.val) := by
        have hi : i.val < E.order := i.isLt
        rw [PowerSeries.coeff_mul, Finset.sum_eq_single (E.order - i.val, n + i.val)]
        · simp only [PowerSeries.coeff_monomial, ↓reduceIte, coeff_streamToPowerSeries]
          rfl
        · intro p hp hne
          have hsum_p := Finset.mem_antidiagonal.mp hp
          have hne1 : p.1 ≠ E.order - i.val := fun heq ↦ hne (Prod.ext heq (by omega))
          rw [PowerSeries.coeff_monomial, ite_eq_right_iff.mpr (fun heq ↦ (hne1 heq).elim),
            zero_mul]
        · intro hmem; exact (hmem (Finset.mem_antidiagonal.mpr (by omega))).elim
      simp_rw [hterm]
      have hsol := hE n; rw [Nat.add_comm n E.order] at hsol; exact sub_eq_zero.mpr hsol

/-- Over any commutative ring `K`, a stream `σ` is rational iff it is linear-recurrent. -/
theorem isStreamRational_iff_isStreamLinearRecurrent {K : Type*} [CommRing K] (σ : Stream' K) :
    IsStreamRational σ ↔ IsStreamLinearRecurrent σ :=
  ⟨isStreamLinearRecurrent_of_isStreamRational, isStreamRational_of_isStreamLinearRecurrent⟩

/-- Over any field `K`, a stream is linear-recurrent iff it satisfies
`PaperLib.Data.Stream.IsRationalStream` (i.e. `Module.Finite K (streamDerivSpan K σ)`). -/
theorem isStreamLinearRecurrent_iff_isRationalStream {K : Type*} [Field K] (σ : Stream' K) :
    IsStreamLinearRecurrent σ ↔ IsRationalStream σ :=
  (isStreamRational_iff_isStreamLinearRecurrent σ).symm.trans
    (isStreamRational_iff_isRationalStream σ)

/-- A stream `σ` has finite Hankel rank if some `r : ℕ` bounds
`(PaperLib.Matrix.hankel m n σ).rank`. -/
def HasFiniteHankelRank {K : Type*} [CommSemiring K] (σ : Stream' K) : Prop :=
  ∃ r : ℕ, ∀ m n : ℕ, (PaperLib.Matrix.hankel m n σ).rank ≤ r

/-- Characterization of `HasFiniteHankelRank`. -/
theorem hasFiniteHankelRank_iff {K : Type*} [CommSemiring K] (σ : Stream' K) :
    HasFiniteHankelRank σ ↔ ∃ r : ℕ, ∀ m n : ℕ, (PaperLib.Matrix.hankel m n σ).rank ≤ r := Iff.rfl

private def prefixProj (K : Type*) [Field K] (N : ℕ) : Stream' K →ₗ[K] (Fin N → K) where
  toFun f j := f j.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma hankel_stream_apply {K : Type*} (m n : ℕ) (σ : Stream' K) (i : Fin m)
    (j : Fin n) : PaperLib.Matrix.hankel m n σ i j = σ.get (i.val + j.val) := by rfl

private lemma hankel_stream_submatrix {r r' s s' : ℕ} (hr : r ≤ r') (hs : s ≤ s')
    {K : Type*} (σ : Stream' K) :
    (PaperLib.Matrix.hankel r' s' σ).submatrix (Fin.castLE hr) (Fin.castLE hs) =
      PaperLib.Matrix.hankel r s σ :=
  PaperLib.Matrix.hankel_submatrix_castLE hr hs (σ : ℕ → K)

private lemma row_hankel_eq_prefixProj {K : Type*} [Field K] (m n : ℕ) (σ : Stream' K)
    (i : Fin m) :
    (PaperLib.Matrix.hankel m n σ).row i = prefixProj K n (Stream'.drop i.val σ) := by
  ext j
  simp only [Matrix.row, hankel_stream_apply, prefixProj]
  change σ.get (i.val + j.val) = σ.get (j.val + i.val)
  rw [add_comm]

private lemma finset_sum_smul_drop_apply {R : Type*} [Semiring R] {m : ℕ}
    (c : Fin m → R) (σ : Stream' R) (f : Fin m → ℕ) (n : ℕ) :
    (∑ j : Fin m, c j • (Stream'.drop (f j) σ : Stream' R)) n =
      ∑ j : Fin m, c j * σ.get (n + f j) := by
  have happly : (∑ j : Fin m, c j • (Stream'.drop (f j) σ : Stream' R)) n =
      ∑ j : Fin m, (c j • (Stream'.drop (f j) σ : Stream' R)) n :=
    @Finset.sum_apply (Fin m) ℕ (fun _ ↦ R) _ n Finset.univ
      (fun j ↦ c j • (Stream'.drop (f j) σ : Stream' R))
  rw [happly]
  rfl

private lemma exists_linearRecurrence_lt_of_not_linearIndependent {K : Type*} [Field K]
    {σ : Stream' K} {m : ℕ}
    (hnd : ¬ LinearIndependent K (fun i : Fin m ↦ (Stream'.drop i.val σ : Stream' K))) :
    ∃ E : LinearRecurrence K, E.order < m ∧ E.IsSolution σ.get := by
  classical
  rw [Fintype.not_linearIndependent_iff] at hnd
  obtain ⟨c, hsum, i₀, hi₀⟩ := hnd
  let S : Finset (Fin m) := Finset.univ.filter (fun i ↦ c i ≠ 0)
  have hSne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  let k : Fin m := S.max' hSne
  have hck : c k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hc_gt : ∀ j : Fin m, k < j → c j = 0 := fun j hj ↦ by_contradiction fun hcj ↦
    not_lt_of_ge (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj⟩)) hj
  refine ⟨⟨k.val, fun i ↦ -(c k)⁻¹ * c ⟨i.val, lt_trans i.isLt k.isLt⟩⟩, k.isLt, fun n ↦ ?_⟩
  have hsum_n : (∑ j : Fin m, c j * σ.get (n + j.val)) = 0 := by
    have hfun := congrFun hsum n
    change (∑ j : Fin m, c j • (Stream'.drop j.val σ : Stream' K)) n = 0 at hfun
    rwa [finset_sum_smul_drop_apply c σ Fin.val n] at hfun
  let f : ℕ → K := fun j ↦ if h : j < m then c ⟨j, h⟩ * σ.get (n + j) else 0
  have hf_sum : (∑ j : Fin m, c j * σ.get (n + j.val)) = ∑ j ∈ Finset.range (k.val + 1), f j := by
    rw [show (∑ j : Fin m, c j * σ.get (n + j.val)) = ∑ j ∈ Finset.range m, f j by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [f, j.isLt, ↓reduceDIte]]
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt k.isLt))]
    intro j hj hk'; rw [Finset.mem_range] at hj; rw [Finset.mem_range, not_lt] at hk'
    simp only [f, hj, ↓reduceDIte]
    rw [hc_gt ⟨j, hj⟩ (Fin.lt_def.mpr (Nat.lt_of_succ_le hk')), zero_mul]
  rw [hf_sum, Finset.sum_range_succ,
    show f k.val = c k * σ.get (n + k.val) by simp only [f, k.isLt, ↓reduceDIte],
    show (∑ j ∈ Finset.range k.val, f j) =
      ∑ i : Fin k.val, c ⟨i.val, lt_trans i.isLt k.isLt⟩ * σ.get (n + i.val) by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [f, lt_trans i.isLt k.isLt, ↓reduceDIte]] at hsum_n
  have hmul := eq_neg_of_add_eq_zero_right hsum_n
  calc σ.get (n + k.val) = (c k)⁻¹ * (c k * σ.get (n + k.val)) := by rw [inv_mul_cancel_left₀ hck]
    _ = -(c k)⁻¹ * ∑ i : Fin k.val, c ⟨i.val, lt_trans i.isLt k.isLt⟩ * σ.get (n + i.val) := by
        rw [hmul]; ring
    _ = ∑ i : Fin k.val, (-(c k)⁻¹ * c ⟨i.val, lt_trans i.isLt k.isLt⟩) * σ.get (n + i.val) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma finite_and_finrank_streamDerivSpan_le_of_isSolution {K : Type*} [Field K]
    {σ : Stream' K} {E : LinearRecurrence K} (hE : E.IsSolution σ.get) :
    Module.Finite K (streamDerivSpan K σ) ∧
      Module.finrank K (streamDerivSpan K σ) ≤ E.order := by
  classical
  let g : ℕ → Stream' K := fun k ↦ Stream'.drop k σ
  let S₀ : Submodule K (Stream' K) := Submodule.span K (Set.range (fun i : Fin E.order ↦ g i.val))
  have hmem : ∀ k : ℕ, g k ∈ S₀ := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk : k < E.order
      · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
      · have hk_eq : g k = ∑ i : Fin E.order, E.coeffs i • g (k - E.order + i.val) := by
          funext n
          rw [finset_sum_smul_drop_apply E.coeffs σ (fun i ↦ k - E.order + i.val) n]
          change σ.get (n + k) = ∑ i : Fin E.order, E.coeffs i * σ.get (n + (k - E.order + i.val))
          rw [show n + k = (n + (k - E.order)) + E.order by omega, hE (n + (k - E.order))]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [show n + (k - E.order) + i.val = n + (k - E.order + i.val) by omega]
        rw [hk_eq]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (ih _ (by omega))
  have hle : streamDerivSpan K σ ≤ S₀ := by
    rw [streamDerivSpan_def, Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hmem k
  have hfinS₀ : Module.Finite K S₀ := Module.Finite.span_of_finite K (Set.finite_range _)
  have hcard := finrank_span_le_card (R := K) (Set.range (fun i : Fin E.order ↦ g i.val))
  rw [Set.toFinset_range] at hcard
  exact ⟨Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle),
    (Submodule.finrank_mono hle).trans
      (hcard.trans (Finset.card_image_le.trans (by simp only [Finset.card_univ, Fintype.card_fin,
        le_refl])))⟩

private lemma exists_linearRecurrence_le_finrank_of_finite {K : Type*} [Field K] {σ : Stream' K}
    (hfin : Module.Finite K (streamDerivSpan K σ)) :
    ∃ E : LinearRecurrence K,
      E.order ≤ Module.finrank K (streamDerivSpan K σ) ∧ E.IsSolution σ.get := by
  let d := Module.finrank K (streamDerivSpan K σ)
  let v : Fin (d + 1) → streamDerivSpan K σ := fun i ↦
    ⟨Stream'.drop i.val σ, drop_mem_streamDerivSpan σ i.val⟩
  have hnd_sub : ¬ LinearIndependent K v := fun hli ↦ by
    have hcard := hli.fintype_card_le_finrank; rw [Fintype.card_fin] at hcard; omega
  have hcomp : (streamDerivSpan K σ).subtype ∘ v =
      fun i : Fin (d + 1) ↦ (Stream'.drop i.val σ : Stream' K) := rfl
  have hnd : ¬ LinearIndependent K (fun i : Fin (d + 1) ↦ (Stream'.drop i.val σ : Stream' K)) := by
    intro hli; rw [← hcomp] at hli; exact hnd_sub (hli.of_comp (streamDerivSpan K σ).subtype)
  obtain ⟨E, hlt, hsol⟩ := exists_linearRecurrence_lt_of_not_linearIndependent hnd
  exact ⟨E, Nat.le_of_lt_succ hlt, hsol⟩

/-- When `streamDerivSpan K σ` is finite-dimensional, every finite Hankel matrix has rank
bounded above by `Module.finrank K (streamDerivSpan K σ)`. -/
theorem rank_hankel_le_finrank_streamDerivSpan {K : Type*} [Field K] (σ : Stream' K)
    [Module.Finite K (streamDerivSpan K σ)] (m n : ℕ) :
    (PaperLib.Matrix.hankel m n σ).rank ≤ Module.finrank K (streamDerivSpan K σ) := by
  rw [Matrix.rank_eq_finrank_span_row]
  have hle : Submodule.span K (Set.range (PaperLib.Matrix.hankel m n σ).row) ≤
      Submodule.map (prefixProj K n) (streamDerivSpan K σ) := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; rw [row_hankel_eq_prefixProj]
    exact Submodule.mem_map_of_mem (drop_mem_streamDerivSpan σ i.val)
  have hfin : Module.Finite K (Submodule.map (prefixProj K n) (streamDerivSpan K σ)) :=
    Module.Finite.map _ _
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)

/-- Finite-dimensionality of `streamDerivSpan K σ` implies `HasFiniteHankelRank σ`. -/
theorem hasFiniteHankelRank_of_finite_streamDerivSpan {K : Type*} [Field K] {σ : Stream' K}
    (hfin : Module.Finite K (streamDerivSpan K σ)) : HasFiniteHankelRank σ :=
  ⟨Module.finrank K (streamDerivSpan K σ),
    fun m n ↦ @rank_hankel_le_finrank_streamDerivSpan K _ σ hfin m n⟩

private lemma exists_prefixProj_ker_eq_bot {K : Type*} [Field K] (σ : Stream' K) (t : Finset ℕ) :
    let g : ℕ → Stream' K := fun k ↦ Stream'.drop k σ
    let S : Submodule K (Stream' K) := Submodule.span K (g '' (t : Set ℕ))
    ∃ N : ℕ, LinearMap.ker ((prefixProj K N).comp S.subtype) = ⊥ := by
  intro g S
  have hfinS : Module.Finite K S := Module.Finite.span_of_finite K ((t.finite_toSet).image g)
  let Ksub (N : ℕ) : Submodule K S := LinearMap.ker ((prefixProj K N).comp S.subtype)
  obtain ⟨N, hN⟩ := Nat.sInf_mem (⟨Module.finrank K (Ksub 0), 0, rfl⟩ :
    (Set.range fun N ↦ Module.finrank K (Ksub N)).Nonempty)
  dsimp only at hN; refine ⟨N, ?_⟩; by_contra hne
  obtain ⟨x, hxN, hx0⟩ := (Submodule.ne_bot_iff _).mp hne
  obtain ⟨n, hxn⟩ : ∃ n : ℕ, (x : Stream' K) n ≠ 0 := by
    by_contra hzero; push Not at hzero; exact hx0 (Subtype.ext (funext hzero))
  let M : ℕ := max N (n + 1)
  have hKle : Ksub M ≤ Ksub N := fun y hy ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype] at hy ⊢; ext j
    exact congrFun hy ⟨j.val, lt_of_lt_of_le j.isLt (le_max_left N (n + 1))⟩
  have hxnotM : x ∉ Ksub M := fun hxM ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype] at hxM
    exact hxn (congrFun hxM ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right N (n + 1))⟩)
  have hfin_lt :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hKle fun heq ↦ hxnotM (heq.symm ▸ hxN))
  have hmin : Module.finrank K (Ksub N) ≤ Module.finrank K (Ksub M) := by
    rw [hN]; exact Nat.sInf_le ⟨M, rfl⟩
  omega

private lemma finrank_span_derivOrbit_finset_le_hankel {K : Type*} [Field K] (σ : Stream' K)
    (t : Finset ℕ) :
    let g : ℕ → Stream' K := fun k ↦ Stream'.drop k σ
    let S : Submodule K (Stream' K) := Submodule.span K (g '' (t : Set ℕ))
    ∃ N : ℕ, Module.finrank K S ≤ (PaperLib.Matrix.hankel (t.sup id + 1) N σ).rank := by
  intro g S; obtain ⟨N, hker⟩ := exists_prefixProj_ker_eq_bot σ t; refine ⟨N, ?_⟩
  rw [← LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hker), LinearMap.range_comp,
    Submodule.range_subtype, Matrix.rank_eq_finrank_span_row]
  refine Submodule.finrank_mono ?_; rw [LinearMap.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  have hilt : i < t.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  exact Submodule.subset_span ⟨⟨i, hilt⟩, row_hankel_eq_prefixProj (t.sup id + 1) N σ ⟨i, hilt⟩⟩

/-- If every finite Hankel matrix of `σ` has rank at most `r`, then `streamDerivSpan K σ`
is finite-dimensional of dimension at most `r`. -/
theorem finite_and_finrank_streamDerivSpan_le_of_rank_hankel_le {K : Type*} [Field K]
    {σ : Stream' K} {r : ℕ} (hr : ∀ m n : ℕ, (PaperLib.Matrix.hankel m n σ).rank ≤ r) :
    Module.Finite K (streamDerivSpan K σ) ∧
      Module.finrank K (streamDerivSpan K σ) ≤ r := by
  -- Step 1: Bound the dimension of every finitely generated shift subspace by `r`.
  let g : ℕ → Stream' K := fun k ↦ Stream'.drop k σ
  let S (t : Finset ℕ) : Submodule K (Stream' K) := Submodule.span K (g '' (t : Set ℕ))
  have hle_r (t : Finset ℕ) : Module.finrank K (S t) ≤ r := by
    obtain ⟨N, hN⟩ :=
      finrank_span_derivOrbit_finset_le_hankel σ t; exact hN.trans (hr (t.sup id + 1) N)
  -- Step 2: Choose a finite subset `t₀` maximizing `finrank K (S t)`.
  let D : Set ℕ := Set.range fun t : Finset ℕ ↦ Module.finrank K (S t)
  have hDbdd : BddAbove D := ⟨r, by rintro _ ⟨t, rfl⟩; exact hle_r t⟩
  obtain ⟨t₀, ht₀⟩ := Nat.sSup_mem (⟨Module.finrank K (S ∅), ∅, rfl⟩ : D.Nonempty) hDbdd
  dsimp only at ht₀
  have hmax (t : Finset ℕ) : Module.finrank K (S t) ≤ Module.finrank K (S t₀) := by
    rw [ht₀]; exact le_csSup hDbdd ⟨t, rfl⟩
  -- Step 3: Show `streamDerivSpan K σ = S t₀` by inserting any shift `k`.
  have hEq : streamDerivSpan K σ = S t₀ := by
    apply le_antisymm
    · rw [streamDerivSpan_def, Submodule.span_le]; rintro _ ⟨k, rfl⟩
      let t₁ : Finset ℕ := insert k t₀
      have hfin₁ : Module.Finite K (S t₁) :=
        Module.Finite.span_of_finite K ((t₁.finite_toSet).image g)
      have hsame : S t₀ = S t₁ := Submodule.eq_of_le_of_finrank_le
        (Submodule.span_mono (Set.image_mono (Finset.subset_insert k t₀))) (hmax t₁)
      rw [hsame]; exact Submodule.subset_span ⟨k, Finset.mem_insert_self k t₀, rfl⟩
    · exact Submodule.span_mono (Set.image_subset_range g _)
  rw [hEq]; exact ⟨Module.Finite.span_of_finite K ((t₀.finite_toSet).image g), hle_r t₀⟩

/-- A stream over a field `K` has finite Hankel rank iff `streamDerivSpan K σ` is finite. -/
theorem hasFiniteHankelRank_iff_finite_streamDerivSpan {K : Type*} [Field K] (σ : Stream' K) :
    HasFiniteHankelRank σ ↔ Module.Finite K (streamDerivSpan K σ) :=
  ⟨fun ⟨_, hr⟩ ↦ (finite_and_finrank_streamDerivSpan_le_of_rank_hankel_le hr).1,
    hasFiniteHankelRank_of_finite_streamDerivSpan⟩

/-- If `∀ m n, (PaperLib.Matrix.hankel m n σ).rank ≤ r`, then
`Module.finrank K (streamDerivSpan K σ) ≤ r`. -/
theorem finrank_streamDerivSpan_le_of_rank_hankel_le {K : Type*} [Field K] {σ : Stream' K}
    {r : ℕ} (hr : ∀ m n : ℕ, (PaperLib.Matrix.hankel m n σ).rank ≤ r) :
    Module.finrank K (streamDerivSpan K σ) ≤ r :=
  (finite_and_finrank_streamDerivSpan_le_of_rank_hankel_le hr).2

/-- **Carlyle–Paz–Fliess theorem.** Over any field `K`, a stream `σ` is rational if and only if
it has finite Hankel rank, and this holds if and only if `streamDerivSpan K σ` is
finite-dimensional. -/
theorem fliess_streamRational_iff_finiteHankelRank {K : Type*} [Field K] (σ : Stream' K) :
    (IsStreamRational σ ↔ HasFiniteHankelRank σ) ∧
      (HasFiniteHankelRank σ ↔ Module.Finite K (streamDerivSpan K σ)) := by
  have h1 : IsStreamRational σ ↔ Module.Finite K (streamDerivSpan K σ) :=
    (isStreamRational_iff_isRationalStream σ).trans (isRationalStream_iff σ)
  have h2 := hasFiniteHankelRank_iff_finite_streamDerivSpan σ
  exact ⟨h1.trans h2.symm, h2⟩

/-- Minimal order among all `LinearRecurrence K` solved by `σ.get` (or `0` if none exist). -/
noncomputable def minRecurrenceOrder {K : Type*} [Field K] (σ : Stream' K) : ℕ :=
  sInf { d : ℕ | ∃ E : LinearRecurrence K, E.order = d ∧ E.IsSolution σ.get }

/-- Definitional expansion of `minRecurrenceOrder`. -/
theorem minRecurrenceOrder_def {K : Type*} [Field K] (σ : Stream' K) :
    minRecurrenceOrder σ =
      sInf { d : ℕ | ∃ E : LinearRecurrence K, E.order = d ∧ E.IsSolution σ.get } := by rfl

/-- For any rational stream `σ`, `minRecurrenceOrder σ` equals
`Module.finrank K (streamDerivSpan K σ)`. -/
theorem minRecurrenceOrder_eq_finrank_streamDerivSpan {K : Type*} [Field K] {σ : Stream' K}
    (hσ : IsStreamRational σ) :
    minRecurrenceOrder σ = Module.finrank K (streamDerivSpan K σ) := by
  have hfin : Module.Finite K (streamDerivSpan K σ) :=
    (fliess_streamRational_iff_finiteHankelRank σ).2.mp
      ((fliess_streamRational_iff_finiteHankelRank σ).1.mp hσ)
  obtain ⟨E₀, hE₀le, hE₀sol⟩ := exists_linearRecurrence_le_finrank_of_finite hfin
  refine le_antisymm ?_ ?_
  · have hle1 : minRecurrenceOrder σ ≤ E₀.order := by
      rw [minRecurrenceOrder_def]; exact Nat.sInf_le ⟨E₀, rfl, hE₀sol⟩
    exact hle1.trans hE₀le
  · rw [minRecurrenceOrder_def]
    refine le_csInf ⟨E₀.order, E₀, rfl, hE₀sol⟩ fun b ⟨E, hEord, hEsol⟩ ↦ ?_
    exact hEord ▸ (finite_and_finrank_streamDerivSpan_le_of_isSolution hEsol).2

/-- For any rational stream `σ`, `(PaperLib.Matrix.hankel m n σ).rank` equals
`d := Module.finrank K (streamDerivSpan K σ)` whenever `m ≥ d` and `n ≥ d`. -/
theorem rank_hankel_eq_finrank_streamDerivSpan {K : Type*} [Field K] {σ : Stream' K}
    (hσ : IsStreamRational σ) {m n : ℕ}
    (hm : Module.finrank K (streamDerivSpan K σ) ≤ m)
    (hn : Module.finrank K (streamDerivSpan K σ) ≤ n) :
    (PaperLib.Matrix.hankel m n σ).rank = Module.finrank K (streamDerivSpan K σ) := by
  -- Step 1: Obtain a recurrence `E` of minimal order `d := finrank K (streamDerivSpan K σ)`.
  have hfin : Module.Finite K (streamDerivSpan K σ) :=
    (fliess_streamRational_iff_finiteHankelRank σ).2.mp
      ((fliess_streamRational_iff_finiteHankelRank σ).1.mp hσ)
  refine le_antisymm (rank_hankel_le_finrank_streamDerivSpan σ m n) ?_
  set d := Module.finrank K (streamDerivSpan K σ)
  obtain ⟨E, hEle, hEsol⟩ := exists_linearRecurrence_le_finrank_of_finite hfin
  have hEord : E.order = d :=
    le_antisymm hEle (finite_and_finrank_streamDerivSpan_le_of_isSolution hEsol).2
  have hli_shifts : LinearIndependent K (fun k : Fin d ↦ (Stream'.drop k.val σ : Stream' K)) := by
    by_contra hnd
    obtain ⟨E', hlt', hsol'⟩ := exists_linearRecurrence_lt_of_not_linearIndependent hnd
    have hle' := (finite_and_finrank_streamDerivSpan_le_of_isSolution hsol').2; omega
  -- Step 2: Deduce linear independence of the rows of `PaperLib.Matrix.hankel d d σ`.
  have hrow_li : LinearIndependent K (PaperLib.Matrix.hankel d d (σ : ℕ → K)).row := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    let u : ℕ → K := fun n ↦ ∑ k : Fin d, c k * σ.get (n + k.val)
    have hu_sol : E.IsSolution u := fun p ↦ by
      simp only [u, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show p + E.order + k.val = p + k.val + E.order by omega, hEsol (p + k.val),
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [show p + k.val + j.val = p + j.val + k.val by omega]; ring
    have hu_init : Set.EqOn u 0 ↑(Finset.range E.order) := fun j hj ↦ by
      have hcj := congrFun hc ⟨j, hEord ▸ Finset.mem_range.mp (Finset.mem_coe.mp hj)⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row,
        Pi.zero_apply] at hcj
      change ∑ x : Fin d, c x * σ.get (x.val + j) = 0 at hcj
      simpa only [u, Pi.zero_apply, add_comm j] using hcj
    have hu_zero := (E.eq_iff_eqOn_range_order u 0 hu_sol E.solSpace.zero_mem).mpr hu_init
    have hsum_s : ∑ k : Fin d, c k • (Stream'.drop k.val σ : Stream' K) = 0 := by
      funext p
      rw [finset_sum_smul_drop_apply c σ Fin.val p]
      exact congrFun hu_zero p
    exact Fintype.linearIndependent_iff.mp hli_shifts c hsum_s i
  -- Step 3: Lift rank `d` from the `d × d` leading submatrix to `m × n`.
  have hdd : (PaperLib.Matrix.hankel d d σ).rank = d := by
    simpa only [Fintype.card_fin] using hrow_li.rank_matrix
  rw [← hdd, ← hankel_stream_submatrix hm hn σ]; exact Matrix.rank_submatrix_le _ _ _

/-- For any rational stream `σ`, `(PaperLib.Matrix.hankel m n σ).rank` equals `minRecurrenceOrder σ`
whenever `m, n ≥ minRecurrenceOrder σ`. -/
theorem rank_hankel_eq_minRecurrenceOrder {K : Type*} [Field K] {σ : Stream' K}
    (hσ : IsStreamRational σ) {m n : ℕ}
    (hm : minRecurrenceOrder σ ≤ m) (hn : minRecurrenceOrder σ ≤ n) :
    (PaperLib.Matrix.hankel m n σ).rank = minRecurrenceOrder σ := by
  rw [minRecurrenceOrder_eq_finrank_streamDerivSpan hσ] at hm hn ⊢
  exact rank_hankel_eq_finrank_streamDerivSpan hσ hm hn

/-- The sharp global Hankel rank bound equals `Module.finrank K (streamDerivSpan K σ)`. -/
theorem sInf_hankelRankBound_eq_finrank_streamDerivSpan {K : Type*} [Field K] {σ : Stream' K}
    (hσ : HasFiniteHankelRank σ) :
    sInf { r : ℕ | ∀ m n : ℕ, (PaperLib.Matrix.hankel m n σ).rank ≤ r } =
      Module.finrank K (streamDerivSpan K σ) := by
  have hfin : Module.Finite K (streamDerivSpan K σ) :=
    (fliess_streamRational_iff_finiteHankelRank σ).2.mp hσ
  refine le_antisymm (Nat.sInf_le fun m n ↦ rank_hankel_le_finrank_streamDerivSpan σ m n) ?_
  exact le_csInf ⟨_, fun m n ↦ rank_hankel_le_finrank_streamDerivSpan σ m n⟩
    fun _ hr ↦ finrank_streamDerivSpan_le_of_rank_hankel_le hr

/-- The sharp global Hankel rank bound equals `minRecurrenceOrder σ`. -/
theorem sInf_hankelRankBound_eq_minRecurrenceOrder {K : Type*} [Field K] {σ : Stream' K}
    (hσ : IsStreamRational σ) :
    sInf { r : ℕ | ∀ m n : ℕ, (PaperLib.Matrix.hankel m n σ).rank ≤ r } = minRecurrenceOrder σ := by
  rw [sInf_hankelRankBound_eq_finrank_streamDerivSpan
    ((fliess_streamRational_iff_finiteHankelRank σ).1.mp hσ),
    minRecurrenceOrder_eq_finrank_streamDerivSpan hσ]

end FliessTheorem

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses over `ℚ` -/

section Witnesses

private theorem fibStream_coinduction_witness :
    let fibRec : Stream' ℚ :=
      streamDiv streamX
        (streamSub streamOne (streamAdd streamX (streamCauchyConv streamX streamX))) 1
    (streamFib : Stream' ℚ) = fibRec := by
  intro fibRec
  let Rel : Stream' ℚ → Stream' ℚ → Prop := fun σ τ ↦
    (σ = (streamFib : Stream' ℚ) ∧ τ = fibRec) ∨
      (σ = streamBrzozowskiDeriv (streamFib : Stream' ℚ) ∧ τ = streamBrzozowskiDeriv fibRec)
  refine eq_of_isBisimulationUpToLinear (Rel := Rel) ?_ (Or.inl ⟨rfl, rfl⟩)
  intro σ τ h
  have hrec_ps : (1 - PowerSeries.X - PowerSeries.X ^ 2) * streamToPowerSeries fibRec =
      PowerSeries.X := by
    have hmul := congrArg streamToPowerSeries (streamDiv_mul_cancel streamX (by
      change Stream'.head
        (streamSub streamOne (streamAdd streamX (streamCauchyConv streamX streamX))) =
        ((1 : ℚˣ) : ℚ)
      simp only [streamSub_head, streamOne_head, streamAdd_head, streamX_head,
        streamCauchyConv_head, mul_zero, add_zero, sub_zero, Units.val_one]))
    simp only [streamToPowerSeries_cauchyConv, streamToPowerSeries_sub, streamToPowerSeries_one,
      streamToPowerSeries_add, streamToPowerSeries_X] at hmul
    linear_combination hmul
  have hrec0 : Stream'.head fibRec = 0 := by
    simp only [fibRec, streamDiv_head, streamX_head, zero_mul]
  have hrec1_ps : (1 - PowerSeries.X - PowerSeries.X ^ 2) *
      streamToPowerSeries (streamBrzozowskiDeriv fibRec) = 1 := by
    apply PowerSeries.X_mul_cancel
    have hfund := streamToPowerSeries_eq_C_add_X_mul_deriv fibRec
    rw [hrec0, map_zero, zero_add] at hfund
    linear_combination hrec_ps - (1 - PowerSeries.X - PowerSeries.X ^ 2) * hfund
  have hrec1 : Stream'.head (streamBrzozowskiDeriv fibRec) = 1 := by
    change fibRec 1 = 1
    simpa [PowerSeries.coeff_mul, sub_eq_add_neg] using congrArg (PowerSeries.coeff 0) hrec1_ps
  have hrec_dd : streamBrzozowskiDeriv (streamBrzozowskiDeriv fibRec) =
      streamAdd fibRec (streamBrzozowskiDeriv fibRec) := by
    apply streamToPowerSeries_injective; apply PowerSeries.X_mul_cancel
    have hfund0 := streamToPowerSeries_eq_C_add_X_mul_deriv fibRec
    have hfund1 := streamToPowerSeries_eq_C_add_X_mul_deriv (streamBrzozowskiDeriv fibRec)
    rw [hrec0, map_zero, zero_add] at hfund0; rw [hrec1, map_one] at hfund1
    rw [streamToPowerSeries_add]; linear_combination hrec1_ps - hfund1 - PowerSeries.X * hfund0
  have hfib_dd :
      streamBrzozowskiDeriv (streamBrzozowskiDeriv (streamFib : Stream' ℚ)) =
        streamAdd (streamFib : Stream' ℚ) (streamBrzozowskiDeriv (streamFib : Stream' ℚ)) := by
    funext n; exact streamFib_add_two n
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨by rw [show Stream'.head (streamFib : Stream' ℚ) = 0 from streamFib_zero, hrec0],
      LinearStreamRelClosure.of (Or.inr ⟨rfl, rfl⟩)⟩
  · refine ⟨by rw [show Stream'.head (streamBrzozowskiDeriv (streamFib : Stream' ℚ)) = 1 from
        streamFib_one, hrec1], ?_⟩
    rw [hfib_dd, hrec_dd]
    exact LinearStreamRelClosure.add (LinearStreamRelClosure.of (Or.inl ⟨rfl, rfl⟩))
      (LinearStreamRelClosure.of (Or.inr ⟨rfl, rfl⟩))

private theorem fibStream_witness :
    IsStreamRational (streamFib : Stream' ℚ) ∧
      HasFiniteHankelRank (streamFib : Stream' ℚ) ∧
      Module.Finite ℚ (streamDerivSpan ℚ (streamFib : Stream' ℚ)) ∧
      Module.finrank ℚ (streamDerivSpan ℚ (streamFib : Stream' ℚ)) = 2 ∧
      minRecurrenceOrder (streamFib : Stream' ℚ) = 2 ∧
      (∀ m n : ℕ, (PaperLib.Matrix.hankel m n (streamFib : Stream' ℚ)).rank ≤ 2) ∧
      (∀ m n : ℕ, 2 ≤ m → 2 ≤ n →
        (PaperLib.Matrix.hankel m n (streamFib : Stream' ℚ)).rank = 2) := by
  let E : LinearRecurrence ℚ := ⟨2, ![1, 1]⟩
  have hsol : E.IsSolution (streamFib : Stream' ℚ).get := fun n ↦ by
    change (streamFib : Stream' ℚ) (n + 2) =
      ∑ i : Fin 2, E.coeffs i * (streamFib : Stream' ℚ) (n + i.val)
    rw [Fin.sum_univ_two]
    simp only [E, Matrix.cons_val_zero, one_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.val_zero, add_zero, Fin.val_one]
    exact streamFib_add_two n
  have hrat := (isStreamRational_iff_isStreamLinearRecurrent (streamFib : Stream' ℚ)).mpr ⟨E, hsol⟩
  have hhk := (fliess_streamRational_iff_finiteHankelRank (streamFib : Stream' ℚ)).1.mp hrat
  have hfin : Module.Finite ℚ (streamDerivSpan ℚ (streamFib : Stream' ℚ)) := isRationalStream_fib
  have hdet2 : (PaperLib.Matrix.hankel 2 2 (streamFib : Stream' ℚ)).det ≠ 0 := by
    rw [Matrix.det_fin_two]; simp only [hankel_stream_apply]
    change (streamFib : Stream' ℚ) 0 * (streamFib : Stream' ℚ) 2 -
      (streamFib : Stream' ℚ) 1 * (streamFib : Stream' ℚ) 1 ≠ 0
    rw [streamFib_add_two 0, streamFib_zero, streamFib_one]; norm_num
  have hrk2 : (PaperLib.Matrix.hankel 2 2 (streamFib : Stream' ℚ)).rank = 2 := by
    rw [Matrix.rank_of_det_ne_zero hdet2, Fintype.card_fin]
  have hle : Module.finrank ℚ (streamDerivSpan ℚ (streamFib : Stream' ℚ)) ≤ 2 :=
    (finite_and_finrank_streamDerivSpan_le_of_isSolution hsol).2
  have hge : 2 ≤ Module.finrank ℚ (streamDerivSpan ℚ (streamFib : Stream' ℚ)) :=
    hrk2 ▸ rank_hankel_le_finrank_streamDerivSpan (streamFib : Stream' ℚ) 2 2
  have hfinrank_eq : Module.finrank ℚ (streamDerivSpan ℚ (streamFib : Stream' ℚ)) = 2 := by
    linarith
  have hord_eq : minRecurrenceOrder (streamFib : Stream' ℚ) = 2 := by
    rw [minRecurrenceOrder_eq_finrank_streamDerivSpan hrat, hfinrank_eq]
  refine ⟨hrat, hhk, hfin, hfinrank_eq, hord_eq,
    fun m n ↦ hfinrank_eq ▸ rank_hankel_le_finrank_streamDerivSpan (streamFib : Stream' ℚ) m n,
    fun m n hm hn ↦ ?_⟩
  rw [← hfinrank_eq] at hm hn ⊢
  exact rank_hankel_eq_finrank_streamDerivSpan hrat hm hn

/-- The lacunary `4^m`-indicator stream over `ℚ`: `1` at powers of `4` and `0` elsewhere. -/
noncomputable def lacunaryStream : Stream' ℚ := by
  classical exact fun n ↦ if ∃ m : ℕ, n = 4 ^ m then 1 else 0

/-- `lacunaryStream.get n = 1` when `n = 4 ^ m` for some `m`. -/
theorem lacunaryStream_eq_one_iff (n : ℕ) :
    lacunaryStream.get n = 1 ↔ ∃ m : ℕ, n = 4 ^ m := by
  classical
  change (if ∃ m : ℕ, n = 4 ^ m then (1 : ℚ) else 0) = 1 ↔ _
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

/-- `lacunaryStream.get n = 0` when `n` is not a power of `4`. -/
theorem lacunaryStream_eq_zero_iff (n : ℕ) :
    lacunaryStream.get n = 0 ↔ ¬ ∃ m : ℕ, n = 4 ^ m := by
  classical
  change (if ∃ m : ℕ, n = 4 ^ m then (1 : ℚ) else 0) = 0 ↔ _
  split_ifs with h
  · exact iff_of_false one_ne_zero (not_not.mpr h)
  · exact iff_of_true rfl h

private lemma not_exists_pow_four_two_mul_add {i j : ℕ} (hij : i < j) :
    ¬ ∃ m : ℕ, 2 * 4 ^ i + 2 * 4 ^ j = 4 ^ m := by
  rintro ⟨m, hm⟩
  have h4i : 0 < 4 ^ i := by positivity
  have h4ij : 4 ^ i < 4 ^ j := Nat.pow_lt_pow_right (by omega) hij
  rcases le_or_gt m j with hmj | hmj
  · have := Nat.pow_le_pow_right (by omega : 1 ≤ 4) hmj; omega
  · have hhi : 2 * 4 ^ i + 2 * 4 ^ j < 4 ^ (j + 1) :=
      lt_of_lt_of_eq (by omega : 2 * 4 ^ i + 2 * 4 ^ j < 2 * 4 ^ j + 2 * 4 ^ j) (by ring)
    have hlo : 4 ^ (j + 1) ≤ 4 ^ m := Nat.pow_le_pow_right (by omega : 1 ≤ 4) hmj
    exact absurd hm (ne_of_lt (lt_of_lt_of_le hhi hlo))

/-- For every `M : ℕ`, extracting rows and columns at `2 * 4 ^ i` (`i : Fin M`) from
`PaperLib.Matrix.hankel (2 * 4 ^ M + 1) (2 * 4 ^ M + 1) lacunaryStream` yields the `M × M`
identity. -/
theorem lacunaryStream_submatrix_eq_one (M : ℕ) :
    let idx : Fin M → Fin (2 * 4 ^ M + 1) := fun i ↦
      ⟨2 * 4 ^ i.val, by
        have hlt : 4 ^ i.val < 4 ^ M := Nat.pow_lt_pow_right (by omega) i.isLt
        omega⟩
    (PaperLib.Matrix.hankel (2 * 4 ^ M + 1) (2 * 4 ^ M + 1) lacunaryStream).submatrix
      idx idx = 1 := by
  intro idx; ext i j
  rw [Matrix.submatrix_apply, hankel_stream_apply, Matrix.one_apply]
  rcases lt_trichotomy i.val j.val with hij | hij | hji
  · have hne : i ≠ j := fun h ↦ hij.ne (congrArg Fin.val h)
    rw [ite_eq_right_iff.mpr (fun heq ↦ (hne heq).elim),
      (lacunaryStream_eq_zero_iff _).mpr (not_exists_pow_four_two_mul_add hij)]
  · have heq : i = j := Fin.ext hij; subst heq
    rw [ite_eq_left_iff.mpr (fun hne ↦ (hne rfl).elim),
      (lacunaryStream_eq_one_iff _).mpr ⟨i.val + 1, by ring⟩]
  · have hne : i ≠ j := fun h ↦ hji.ne' (congrArg Fin.val h)
    rw [ite_eq_right_iff.mpr (fun heq ↦ (hne heq).elim),
      add_comm (2 * 4 ^ i.val) (2 * 4 ^ j.val),
      (lacunaryStream_eq_zero_iff _).mpr (not_exists_pow_four_two_mul_add hji)]

private theorem lacunaryStream_two_by_two_witness :
    let idx : Fin 2 → Fin 33 := fun i ↦ ⟨2 * 4 ^ i.val, by fin_cases i <;> norm_num⟩
    (PaperLib.Matrix.hankel 33 33 lacunaryStream).submatrix idx idx = 1 :=
  lacunaryStream_submatrix_eq_one 2

/-- For every `M : ℕ`, the `(2 * 4^M + 1) × (2 * 4^M + 1)` Hankel matrix of `lacunaryStream`
has rank at least `M`. -/
theorem lacunaryStream_rank_ge (M : ℕ) :
    M ≤ (PaperLib.Matrix.hankel (2 * 4 ^ M + 1) (2 * 4 ^ M + 1) lacunaryStream).rank := by
  let idx : Fin M → Fin (2 * 4 ^ M + 1) := fun i ↦
    ⟨2 * 4 ^ i.val, by
      have hlt : 4 ^ i.val < 4 ^ M := Nat.pow_lt_pow_right (by omega) i.isLt
      omega⟩
  have hle := Matrix.rank_submatrix_le
    (PaperLib.Matrix.hankel (2 * 4 ^ M + 1) (2 * 4 ^ M + 1) lacunaryStream) idx idx
  rwa [lacunaryStream_submatrix_eq_one M, Matrix.rank_one, Fintype.card_fin] at hle

private theorem lacunaryStream_witness :
    ¬ HasFiniteHankelRank lacunaryStream ∧ ¬ IsStreamRational lacunaryStream ∧
      ¬ Module.Finite ℚ (streamDerivSpan ℚ lacunaryStream) ∧
      ¬ IsStreamLinearRecurrent lacunaryStream := by
  have hno_hankel : ¬ HasFiniteHankelRank lacunaryStream := by
    rintro ⟨r, hr⟩
    have := lacunaryStream_rank_ge (r + 1)
    have := hr (2 * 4 ^ (r + 1) + 1) (2 * 4 ^ (r + 1) + 1); omega
  have hno_rat := mt (fliess_streamRational_iff_finiteHankelRank lacunaryStream).1.mp hno_hankel
  exact ⟨hno_hankel, hno_rat,
    mt (fliess_streamRational_iff_finiteHankelRank lacunaryStream).2.mpr hno_hankel,
    mt (isStreamRational_iff_isStreamLinearRecurrent lacunaryStream).mpr hno_rat⟩

end Witnesses

end PaperLib.Data.Stream.RuttenHankel

end
