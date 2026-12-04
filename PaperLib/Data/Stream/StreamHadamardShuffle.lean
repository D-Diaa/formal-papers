module

public import PaperLib.Combinatorics.Words.OverlapFree
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import PaperLib.Data.Stream.RationalStreamCalculus
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Stream.Init
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.Ring

/-!
# Stream Algebras, Kronecker Matrix-Rational Preservation, and Thue–Morse Cobham Theory

Building on the canonical coinductive stream calculus operations and commutative semiring
structures of `PaperLib.Data.Stream.RationalStreamCalculus`, this module
equips `Stream' R` with commutative ring and `R`-algebra structures for the Cauchy convolution,
Hadamard, and Hurwitz shuffle products, establishes Kronecker matrix-rational preservation and
causal behavioral differential equation (BDE) synthesis, and proves the characteristic-`2`
algebraicity, overlap/cube-freeness, and Cobham base independence of the Thue–Morse stream.

Upstream Kronecker-sum, word-slice, and overlap-freeness APIs are reused directly from
`PaperLib.LinearAlgebra.Matrix.Kronecker` (`Matrix.kroneckerSum`, `Matrix.kronecker_mulVec_mul`,
`Matrix.commute_kronecker_one_one_kronecker`) and `PaperLib.Combinatorics.Words.OverlapFree` /
`Bifix` (`List.infSlice`, `List.IsOverlapFreeInf`, `List.isOverlapFreeInf_thueMorse`). Local
definitions of `powerSeriesHadamard`, `IsCFiniteStream`, `companionMatrix`, and `IsCubeFreeStream`
are retained here because `PaperLib.Combinatorics.Analytic.GeneratingSeries`,
`PaperLib.Algebra.LinearRecurrence.Basic`, `PaperLib.Algebra.LinearRecurrence.Closure`,
`PaperLib.Algebra.LinearRecurrence.Companion`, and
`PaperLib.Combinatorics.Words.WeakSquareFree` currently fail to compile in the repository.

## Main declarations

1. **Stream algebra extensions and Rutten calculus**: `streamScalar`, `powerSeriesHadamard`,
   `stream_eq_scalar_head_add_X_cauchy_deriv`, `streamDeriv_streamCauchyConv`,
   `streamCauchyConvAlgebra`, `streamHadamardMulCommRing`, `streamHadamardMulAlgebra`.
2. **Hurwitz shuffle ring, algebra, and Leibniz derivation**: `streamShuffleMulCommRing`,
   `streamShuffleMulAlgebra`, `streamDeriv_streamShuffle`, `streamDeriv_iterate_streamShuffle`,
   `streamShuffle_geom`, and `streamShuffle_leibnizDerivation_commRing`.
3. **Kronecker matrix-rational streams and causal BDE synthesis**: `IsMatrixRationalStream`,
   `IsCFiniteStream`, `Matrix.kroneckerSum`, `kroneckerVec`, `kronecker_pow`, `kroneckerSum_pow`,
   `companionMatrix`, closure under `streamHadamardMul`/`streamShuffleMul`/`streamCauchyConv`,
   equivalence with C-finite streams, rational generating functions, and field-case rational
   streams (`isMatrixRationalStream_iff_isRationalStream`,
   `streamHadamard_rationalPreservation_matrix`), `IsCausalStreamOp` (with positive and negative
   witnesses `isCausalStreamOp_smul`, `isCausalStreamOp_const_add_smul`,
   `isCausalStreamOp_cauchyConv_left`, `existsUnique_causalBDE_geom`, and
   `not_isCausalStreamOp_streamDeriv`), `existsUnique_causalBDE`, and
   `isMatrixRationalStream_of_linearBDE`.
4. **Thue–Morse stream, characteristic-2 algebraicity, and Cobham**: `thueMorseStream`,
   `thueMorseStream_algebraic_char_two`, `thueMorseStream_algebraic_zmod2`, `IsCubeFreeStream`,
   `isCubeFreeStream_of_isOverlapFreeInf`, `isOverlapFreeInf_thueMorseStream`,
   `isCubeFreeStream_thueMorseStream`, `not_isOverlapFreeInf_const_false`, and
   `thueMorseStream_overlapFree_cubeFree`.

All results are proved under standard Lean axioms.
-/

public section

namespace PaperLib.Data.Stream.HadamardShuffle

open PaperLib.Data.Stream
open scoped PaperLib.Data.Stream Matrix Polynomial PowerSeries Kronecker

universe u

private theorem stream_sum_apply {ι : Type*} {R : Type u} [AddCommMonoid R]
    (s : Finset ι) (f : ι → Stream' R) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n :=
  Finset.sum_apply n s f

private theorem stream_smul_apply {R : Type u} [Semiring R] (r : R) (σ : Stream' R) (n : ℕ) :
    (r • σ) n = r * σ n := rfl

/-! ### Part 1: Scalar Streams, Hadamard Power Series, Rutten Calculus, and Algebra Extensions -/

/-- The constant-term embedded scalar stream `(r, 0, 0, ...)`. -/
def streamScalar {R : Type u} [Zero R] (r : R) : Stream' R := Stream'.cons r (fun _ ↦ 0)

/-- Definitional equation for `streamScalar`. -/
theorem streamScalar_def {R : Type u} [Zero R] (r : R) :
    streamScalar r = Stream'.cons r (fun _ ↦ 0) := by rfl

@[simp] theorem streamScalar_zero {R : Type u} [Zero R] (r : R) :
    streamScalar r 0 = r := by rfl

@[simp] theorem streamScalar_succ {R : Type u} [Zero R] (r : R) (n : ℕ) :
    streamScalar r (n + 1) = 0 := by rfl

@[simp] theorem streamScalar_head {R : Type u} [Zero R] (r : R) :
    (streamScalar r).head = r := by rfl

/-- Embedding `1` as a scalar stream gives the multiplicative unit stream `streamOne`. -/
theorem streamScalar_one {R : Type u} [Semiring R] :
    streamScalar (1 : R) = streamOne := by rfl

/-- Iterating `streamDeriv` `k` times agrees with `streamIterDeriv k`. -/
theorem streamDeriv_iterate_eq_streamIterDeriv {α : Type u} (k : ℕ) (σ : Stream' α) :
    streamDeriv^[k] σ = streamIterDeriv k σ := by
  induction k generalizing σ with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih, streamIterDeriv_succ]

/-- The `n`-th entry of the `k`-th iterated stream derivative `streamDeriv^[k] σ` is `σ (n + k)`. -/
theorem streamDeriv_iterate_apply {α : Type u} (k : ℕ) (σ : Stream' α) (n : ℕ) :
    streamDeriv^[k] σ n = σ (n + k) := by
  rw [streamDeriv_iterate_eq_streamIterDeriv, streamIterDeriv_apply]

/-- The stream derivative of the multiplicative unit stream `streamOne` is `0`. -/
theorem streamDeriv_streamOne {R : Type u} [Semiring R] :
    streamDeriv (streamOne : Stream' R) = 0 :=
  streamOne_tail

/-- Geometric stream BDE witness: `(streamGeom r)' = r • streamGeom r`. -/
theorem streamDeriv_streamGeom {R : Type u} [Semiring R] (r : R) :
    streamDeriv (streamGeom r) = r • streamGeom r :=
  funext fun n ↦ by change r ^ (n + 1) = r * r ^ n; rw [pow_succ']

/-- The formal power series of `streamScalar r` is the constant power series `PowerSeries.C r`. -/
theorem streamToPowerSeries_streamScalar {R : Type u} [Semiring R] (r : R) :
    streamToPowerSeries (streamScalar r) = PowerSeries.C r := by
  ext n
  cases n with
  | zero => simp [coeff_streamToPowerSeries]
  | succ k => simp [coeff_streamToPowerSeries]

/-- The coefficientwise Hadamard product on formal power series `R⟦X⟧`. -/
noncomputable def powerSeriesHadamard {R : Type u} [Semiring R] (f g : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff n f * PowerSeries.coeff n g

/-- Definitional equation for `powerSeriesHadamard`. -/
theorem powerSeriesHadamard_def {R : Type u} [Semiring R] (f g : R⟦X⟧) :
    powerSeriesHadamard f g =
      PowerSeries.mk fun n ↦ PowerSeries.coeff n f * PowerSeries.coeff n g := by rfl

@[simp]
theorem coeff_powerSeriesHadamard {R : Type u} [Semiring R] (f g : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (powerSeriesHadamard f g) =
      PowerSeries.coeff n f * PowerSeries.coeff n g := by
  rw [powerSeriesHadamard_def, PowerSeries.coeff_mk]

/-- `streamToPowerSeries` intertwines `streamHadamardMul` with `powerSeriesHadamard`. -/
theorem streamToPowerSeries_hadamardMul {R : Type u} [Semiring R] (σ τ : Stream' R) :
    streamToPowerSeries (streamHadamardMul σ τ) =
      powerSeriesHadamard (streamToPowerSeries σ) (streamToPowerSeries τ) := by
  ext n
  rw [coeff_streamToPowerSeries, coeff_powerSeriesHadamard, coeff_streamToPowerSeries,
    coeff_streamToPowerSeries, streamHadamardMul_apply]

/-- Cauchy convolution with a scalar stream `[r]` is pointwise scalar multiplication `r • σ`. -/
theorem streamCauchyConv_streamScalar_left {R : Type u} [Semiring R] (r : R) (σ : Stream' R) :
    streamCauchyConv (streamScalar r) σ = r • σ :=
  funext fun _ ↦ by
    rw [streamCauchyConv_apply, Finset.sum_range_succ', stream_smul_apply]
    simp

/-- Entrywise formula for left Cauchy convolution with the shift stream `streamX`. -/
theorem streamCauchyConv_streamX_left {R : Type u} [Semiring R] (σ : Stream' R) (n : ℕ) :
    streamCauchyConv streamX σ n = if n = 0 then 0 else σ (n - 1) := by
  cases n with
  | zero => simp [streamCauchyConv_apply]
  | succ k =>
    rw [streamCauchyConv_apply, Finset.sum_range_succ', Finset.sum_range_succ']
    have hzero : ∑ i ∈ Finset.range k, (streamX : Stream' R) (i + 2) * σ (k + 1 - (i + 2)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [streamX_add_two, zero_mul]
    rw [hzero]
    simp

/-- Rutten's fundamental theorem of stream calculus: `σ = [σ₀] + X * σ'`. -/
theorem stream_eq_scalar_head_add_X_cauchy_deriv {R : Type u} [Semiring R] (σ : Stream' R) :
    σ = streamScalar σ.head + streamCauchyConv streamX (streamDeriv σ) :=
  funext fun n ↦ by
    cases n with
    | zero =>
      change σ 0 = streamScalar σ.head 0 + streamCauchyConv streamX (streamDeriv σ) 0
      rw [streamScalar_zero, streamCauchyConv_streamX_left]
      simp [Stream'.head, Stream'.get]
    | succ k =>
      change σ (k + 1) =
        streamScalar σ.head (k + 1) + streamCauchyConv streamX (streamDeriv σ) (k + 1)
      rw [streamScalar_succ, streamCauchyConv_streamX_left]
      simp [streamDeriv_apply]

/-- Rutten's Cauchy product derivative rule: `(σ * τ)' = σ' * τ + [σ₀] * τ'`. -/
theorem streamDeriv_streamCauchyConv {R : Type u} [Semiring R] (σ τ : Stream' R) :
    streamDeriv (streamCauchyConv σ τ) =
      streamCauchyConv (streamDeriv σ) τ +
        streamCauchyConv (streamScalar σ.head) (streamDeriv τ) := by
  rw [streamCauchyConv_streamScalar_left]
  exact streamCauchyConv_tail σ τ

/-- `R`-algebra structure on `Stream' R` extending `streamCauchyConvCommSemiring R`. -/
@[instance_reducible]
def streamCauchyConvAlgebra (R : Type u) [CommSemiring R] :
    @Algebra R (Stream' R) _ (streamCauchyConvCommSemiring R).toSemiring := by
  let _ : CommSemiring (Stream' R) := streamCauchyConvCommSemiring R
  refine
    { algebraMap :=
        { toFun := streamScalar
          map_one' := rfl
          map_mul' := fun r s ↦ funext fun n ↦ by
            change streamScalar (r * s) n =
              streamCauchyConv (streamScalar r) (streamScalar s) n
            rw [streamCauchyConv_streamScalar_left, stream_smul_apply]
            cases n <;> simp
          map_zero' := funext fun n ↦ by cases n <;> rfl
          map_add' := fun r s ↦ funext fun n ↦ by
            change streamScalar (r + s) n = streamAdd (streamScalar r) (streamScalar s) n
            cases n <;> simp }
      commutes' := fun r σ ↦ (streamCauchyConvCommSemiring R).mul_comm (streamScalar r) σ
      smul_def' := fun r σ ↦ (streamCauchyConv_streamScalar_left r σ).symm }

/-- Commutative ring structure on `Stream' R` extending `streamHadamardMulCommSemiring R`. -/
@[instance_reducible]
def streamHadamardMulCommRing (R : Type u) [CommRing R] : CommRing (Stream' R) :=
  { streamHadamardMulCommSemiring R with
    neg := streamNeg
    sub := fun a b ↦ streamAdd a (streamNeg b)
    sub_eq_add_neg := fun _ _ ↦ rfl
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := fun s ↦ funext fun n ↦ neg_add_cancel (s n) }

/-- `R`-algebra structure on `Stream' R` extending `streamHadamardMulCommSemiring R`. -/
@[instance_reducible]
def streamHadamardMulAlgebra (R : Type u) [CommSemiring R] :
    @Algebra R (Stream' R) _ (streamHadamardMulCommSemiring R).toSemiring := by
  let _ : CommSemiring (Stream' R) := streamHadamardMulCommSemiring R
  refine
    { algebraMap :=
        { toFun := Stream'.const
          map_one' := rfl
          map_mul' := fun _ _ ↦ funext fun _ ↦ rfl
          map_zero' := rfl
          map_add' := fun _ _ ↦ funext fun _ ↦ rfl }
      commutes' := fun _ _ ↦ funext fun _ ↦ mul_comm _ _
      smul_def' := fun _ _ ↦ funext fun _ ↦ rfl }

/-! ### Part 2: Hurwitz Shuffle Ring, Algebra, and Iterated Leibniz Derivation Law -/

private theorem streamShuffleMul_streamScalar_left {R : Type u} [Semiring R]
    (r : R) (σ : Stream' R) :
    streamShuffleMul (streamScalar r) σ = r • σ := by
  funext n
  rw [streamShuffleMul_apply, Finset.sum_range_succ', stream_smul_apply]
  simp

/-- The Leibniz derivation rule for `streamDeriv` with respect to the Hurwitz shuffle product:
`(σ ⊗ τ)' = σ' ⊗ τ + σ ⊗ τ'`. -/
theorem streamDeriv_streamShuffle {R : Type u} [Semiring R] (σ τ : Stream' R) :
    streamDeriv (streamShuffleMul σ τ) =
      streamShuffleMul (streamDeriv σ) τ + streamShuffleMul σ (streamDeriv τ) :=
  streamShuffleMul_tail σ τ

/-- The geometric stream homomorphism law: `streamGeom r ⊗ streamGeom s = streamGeom (r + s)`. -/
theorem streamShuffle_geom {R : Type u} [CommSemiring R] (r s : R) :
    streamShuffleMul (streamGeom r) (streamGeom s) = streamGeom (r + s) :=
  funext fun n ↦ by
    rw [streamShuffleMul_apply, streamGeom_apply, add_pow]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [streamGeom_apply]; ring

/-- The iterated Leibniz formula for the `n`-th stream derivative of a Hurwitz shuffle product. -/
theorem streamDeriv_iterate_streamShuffle {R : Type u} [CommSemiring R] (n : ℕ)
    (σ τ : Stream' R) :
    streamDeriv^[n] (streamShuffleMul σ τ) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) • streamShuffleMul (streamDeriv^[k] σ) (streamDeriv^[n - k] τ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    refine funext fun m ↦ ?_
    rw [streamDeriv_apply, stream_sum_apply, stream_sum_apply]
    have hterm :
        ∀ k ∈ Finset.range (n + 1),
          ((n.choose k : R) •
            streamShuffleMul (streamDeriv^[k] σ) (streamDeriv^[n - k] τ)) (m + 1) =
          (n.choose k : R) *
            streamShuffleMul (streamDeriv^[k + 1] σ) (streamDeriv^[n - k] τ) m +
          (n.choose k : R) *
            streamShuffleMul (streamDeriv^[k] σ) (streamDeriv^[n - k + 1] τ) m := by
      intro k _
      change (n.choose k : R) *
        streamDeriv (streamShuffleMul (streamDeriv^[k] σ) (streamDeriv^[n - k] τ)) m = _
      rw [streamDeriv_streamShuffle]
      change (n.choose k : R) *
        (streamShuffleMul (streamDeriv (streamDeriv^[k] σ)) (streamDeriv^[n - k] τ) m +
          streamShuffleMul (streamDeriv^[k] σ) (streamDeriv (streamDeriv^[n - k] τ)) m) = _
      rw [mul_add]
      simp only [Function.iterate_succ_apply']
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    change (∑ k ∈ Finset.range (n + 1), (n.choose k : R) *
        streamShuffleMul (streamDeriv^[k + 1] σ) (streamDeriv^[n - k] τ) m) +
      (∑ k ∈ Finset.range (n + 1), (n.choose k : R) *
        streamShuffleMul (streamDeriv^[k] σ) (streamDeriv^[n - k + 1] τ) m) =
      ∑ k ∈ Finset.range (n + 1 + 1), ((n + 1).choose k : R) *
        streamShuffleMul (streamDeriv^[k] σ) (streamDeriv^[n + 1 - k] τ) m
    rw [Finset.sum_range_succ' (fun k ↦ ((n + 1).choose k : R) *
      streamShuffleMul (streamDeriv^[k] σ) (streamDeriv^[n + 1 - k] τ) m)]
    have hsplit :
        ∑ k ∈ Finset.range (n + 1),
            (((n + 1).choose (k + 1) : ℕ) : R) *
              streamShuffleMul (streamDeriv^[k + 1] σ) (streamDeriv^[n + 1 - (k + 1)] τ) m =
          (∑ k ∈ Finset.range (n + 1), (n.choose k : R) *
            streamShuffleMul (streamDeriv^[k + 1] σ) (streamDeriv^[n - k] τ) m) +
          ∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : R) *
            streamShuffleMul (streamDeriv^[k + 1] σ) (streamDeriv^[n - k] τ) m := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, Nat.succ_sub_succ]
    rw [hsplit, add_assoc]
    congr 1
    have hdrop :
        ∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : R) *
            streamShuffleMul (streamDeriv^[k + 1] σ) (streamDeriv^[n - k] τ) m =
          ∑ k ∈ Finset.range n, (n.choose (k + 1) : R) *
            streamShuffleMul (streamDeriv^[k + 1] σ) (streamDeriv^[n - k] τ) m := by
      rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
    rw [hdrop, Finset.sum_range_succ' (fun k ↦ (n.choose k : R) *
      streamShuffleMul (streamDeriv^[k] σ) (streamDeriv^[n - k + 1] τ) m)]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [show n - (k + 1) + 1 = n - k by omega]
    · simp

/-- Commutative ring structure on `Stream' R` extending `streamShuffleMulCommSemiring R`. -/
@[instance_reducible]
def streamShuffleMulCommRing (R : Type u) [CommRing R] : CommRing (Stream' R) :=
  { streamShuffleMulCommSemiring R with
    neg := streamNeg
    sub := fun a b ↦ streamAdd a (streamNeg b)
    sub_eq_add_neg := fun _ _ ↦ rfl
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := fun s ↦ funext fun n ↦ neg_add_cancel (s n) }

/-- `R`-algebra structure on `Stream' R` extending `streamShuffleMulCommSemiring R`. -/
@[instance_reducible]
def streamShuffleMulAlgebra (R : Type u) [CommSemiring R] :
    @Algebra R (Stream' R) _ (streamShuffleMulCommSemiring R).toSemiring := by
  let _ : CommSemiring (Stream' R) := streamShuffleMulCommSemiring R
  refine
    { algebraMap :=
        { toFun := streamScalar
          map_one' := rfl
          map_mul' := fun r s ↦ funext fun n ↦ by
            change streamScalar (r * s) n =
              streamShuffleMul (streamScalar r) (streamScalar s) n
            rw [streamShuffleMul_streamScalar_left, stream_smul_apply]
            cases n <;> simp
          map_zero' := funext fun n ↦ by cases n <;> rfl
          map_add' := fun r s ↦ funext fun n ↦ by
            change streamScalar (r + s) n = streamAdd (streamScalar r) (streamScalar s) n
            cases n <;> simp }
      commutes' := fun r σ ↦ streamShuffleMul_comm (streamScalar r) σ
      smul_def' := fun r σ ↦ (streamShuffleMul_streamScalar_left r σ).symm }

/-- Bundled Hurwitz shuffle commutative ring and Leibniz derivation theorem. -/
theorem streamShuffle_leibnizDerivation_commRing {R : Type u} [CommRing R] :
    ((streamShuffleMulCommRing R).mul = streamShuffleMul) ∧
    ((streamShuffleMulCommRing R).one = streamOne) ∧
    (∀ σ τ : Stream' R,
      streamDeriv (streamShuffleMul σ τ) =
        streamShuffleMul (streamDeriv σ) τ + streamShuffleMul σ (streamDeriv τ)) ∧
    (streamDeriv (streamOne : Stream' R) = 0) ∧
    (∀ (n : ℕ) (σ τ : Stream' R),
      streamDeriv^[n] (streamShuffleMul σ τ) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) • streamShuffleMul (streamDeriv^[k] σ) (streamDeriv^[n - k] τ)) ∧
    (∀ r s : R, streamShuffleMul (streamGeom r) (streamGeom s) = streamGeom (r + s)) := by
  exact ⟨rfl, rfl, streamDeriv_streamShuffle, streamDeriv_streamOne,
    streamDeriv_iterate_streamShuffle, streamShuffle_geom⟩

/-! ### Part 3: Kronecker Matrix-Rational Streams and Behavioral Differential Equations -/

/-- A stream `σ : Stream' R` is matrix-rational if `σ_n = uᵀ Mⁿ v` for some finite-dimensional
matrix realization `(u, M, v)`. -/
def IsMatrixRationalStream {R : Type u} [Semiring R] (σ : Stream' R) : Prop :=
  ∃ (d : ℕ) (u : Fin d → R) (M : Matrix (Fin d) (Fin d) R) (v : Fin d → R),
    ∀ n : ℕ, σ n = dotProduct u ((M ^ n) *ᵥ v)

/-- Definitional equation for `IsMatrixRationalStream`. -/
theorem isMatrixRationalStream_def {R : Type u} [Semiring R] (σ : Stream' R) :
    IsMatrixRationalStream σ =
      ∃ (d : ℕ) (u : Fin d → R) (M : Matrix (Fin d) (Fin d) R) (v : Fin d → R),
        ∀ n : ℕ, σ n = dotProduct u ((M ^ n) *ᵥ v) := by rfl

/-- A stream `σ : Stream' R` is C-finite if it solves a constant-coefficient linear recurrence. -/
def IsCFiniteStream {R : Type u} [CommSemiring R] (σ : Stream' R) : Prop :=
  ∃ E : LinearRecurrence R, E.IsSolution σ

/-- Definitional equation for `IsCFiniteStream`. -/
theorem isCFiniteStream_def {R : Type u} [CommSemiring R] (σ : Stream' R) :
    IsCFiniteStream σ = ∃ E : LinearRecurrence R, E.IsSolution σ := by rfl

/-- The Kronecker (tensor) product of two vectors `u₁ ⊗ u₂`. -/
def kroneckerVec {ι₁ ι₂ : Type*} {R : Type u} [Mul R]
    (u₁ : ι₁ → R) (u₂ : ι₂ → R) : ι₁ × ι₂ → R := fun p ↦ u₁ p.1 * u₂ p.2

/-- Definitional equation for `kroneckerVec`. -/
theorem kroneckerVec_def {ι₁ ι₂ : Type*} {R : Type u} [Mul R]
    (u₁ : ι₁ → R) (u₂ : ι₂ → R) : kroneckerVec u₁ u₂ = fun p ↦ u₁ p.1 * u₂ p.2 := by rfl

@[simp] theorem kroneckerVec_apply {ι₁ ι₂ : Type*} {R : Type u} [Mul R]
    (u₁ : ι₁ → R) (u₂ : ι₂ → R) (i₁ : ι₁) (i₂ : ι₂) :
    kroneckerVec u₁ u₂ (i₁, i₂) = u₁ i₁ * u₂ i₂ := by rfl

/-- Powers of a Kronecker product factor coordinatewise: `(M₁ ⊗ₖ M₂) ^ n = M₁ ^ n ⊗ₖ M₂ ^ n`. -/
theorem kronecker_pow {ι₁ ι₂ : Type*} {R : Type u}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] [CommSemiring R]
    (M₁ : Matrix ι₁ ι₁ R) (M₂ : Matrix ι₂ ι₂ R) (n : ℕ) :
    (M₁ ⊗ₖ M₂) ^ n = (M₁ ^ n) ⊗ₖ (M₂ ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, pow_succ, ih, ← Matrix.mul_kronecker_mul]

/-- Binomial power expansion for the Kronecker sum `(M₁ ⊕ M₂)^n`. -/
theorem kroneckerSum_pow {ι₁ ι₂ : Type*} {R : Type u}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] [CommSemiring R]
    (M₁ : Matrix ι₁ ι₁ R) (M₂ : Matrix ι₂ ι₂ R) (n : ℕ) :
    (Matrix.kroneckerSum M₁ M₂) ^ n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R) • ((M₁ ^ k) ⊗ₖ (M₂ ^ (n - k))) := by
  rw [Matrix.kroneckerSum_def, (Matrix.commute_kronecker_one_one_kronecker M₁ M₂).add_pow n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [kronecker_pow, kronecker_pow, one_pow, one_pow, ← Matrix.mul_kronecker_mul, mul_one, one_mul]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.mul_apply, Matrix.natCast_apply, mul_comm]

/-- Multiplicativity of `dotProduct` on Kronecker vector products. -/
theorem dotProduct_kroneckerVec {ι₁ ι₂ : Type*} {R : Type u}
    [Fintype ι₁] [Fintype ι₂] [CommSemiring R]
    (u₁ v₁ : ι₁ → R) (u₂ v₂ : ι₂ → R) :
    dotProduct (kroneckerVec u₁ u₂) (kroneckerVec v₁ v₂) =
      dotProduct u₁ v₁ * dotProduct u₂ v₂ := by
  simp only [dotProduct, kroneckerVec_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem reindex_pow {ι : Type*} {d : ℕ} {R : Type u}
    [Fintype ι] [DecidableEq ι] [Semiring R]
    (e : ι ≃ Fin d) (M : Matrix ι ι R) (n : ℕ) :
    (Matrix.reindex e e M) ^ n = Matrix.reindex e e (M ^ n) := by
  induction n with
  | zero => ext i j; simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (Fintype.sum_equiv e _ _ fun x ↦ by simp).symm

private theorem isMatrixRationalStream_of_equiv {ι : Type*} {d : ℕ} {R : Type u}
    [Fintype ι] [DecidableEq ι] [Semiring R]
    (e : ι ≃ Fin d) (u : ι → R) (M : Matrix ι ι R) (v : ι → R) {σ : Stream' R}
    (h : ∀ n : ℕ, σ n = dotProduct u ((M ^ n) *ᵥ v)) :
    IsMatrixRationalStream σ := by
  refine ⟨d, u ∘ e.symm, Matrix.reindex e e M, v ∘ e.symm, fun n ↦ ?_⟩
  rw [h n, reindex_pow]
  simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  refine Fintype.sum_equiv e _ _ fun i ↦ ?_
  congr 1
  · simp
  · exact Fintype.sum_equiv e _ _ fun j ↦ by simp

/-- Closure of matrix-rational streams under `streamHadamardMul` via the Kronecker product. -/
theorem IsMatrixRationalStream.hadamard {R : Type u} [CommSemiring R] {σ τ : Stream' R}
    (hσ : IsMatrixRationalStream σ) (hτ : IsMatrixRationalStream τ) :
    IsMatrixRationalStream (streamHadamardMul σ τ) := by
  rcases hσ with ⟨d₁, u₁, M₁, v₁, hσ⟩
  rcases hτ with ⟨d₂, u₂, M₂, v₂, hτ⟩
  refine isMatrixRationalStream_of_equiv finProdFinEquiv
    (kroneckerVec u₁ u₂) (M₁ ⊗ₖ M₂) (kroneckerVec v₁ v₂) fun n ↦ ?_
  rw [streamHadamardMul_apply, hσ n, hτ n, kronecker_pow]
  rw [show ((M₁ ^ n) ⊗ₖ (M₂ ^ n)) *ᵥ kroneckerVec v₁ v₂ =
      kroneckerVec (M₁ ^ n *ᵥ v₁) (M₂ ^ n *ᵥ v₂) from
      Matrix.kronecker_mulVec_mul (M₁ ^ n) (M₂ ^ n) v₁ v₂]
  rw [dotProduct_kroneckerVec]

/-- Closure of matrix-rational streams under `streamShuffleMul` via the Kronecker sum. -/
theorem IsMatrixRationalStream.shuffle {R : Type u} [CommSemiring R] {σ τ : Stream' R}
    (hσ : IsMatrixRationalStream σ) (hτ : IsMatrixRationalStream τ) :
    IsMatrixRationalStream (streamShuffleMul σ τ) := by
  rcases hσ with ⟨d₁, u₁, M₁, v₁, hσ⟩
  rcases hτ with ⟨d₂, u₂, M₂, v₂, hτ⟩
  refine isMatrixRationalStream_of_equiv finProdFinEquiv
    (kroneckerVec u₁ u₂) (Matrix.kroneckerSum M₁ M₂) (kroneckerVec v₁ v₂) fun n ↦ ?_
  rw [streamShuffleMul_apply, kroneckerSum_pow, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul]
  rw [show ((M₁ ^ k) ⊗ₖ (M₂ ^ (n - k))) *ᵥ kroneckerVec v₁ v₂ =
      kroneckerVec (M₁ ^ k *ᵥ v₁) (M₂ ^ (n - k) *ᵥ v₂) from
      Matrix.kronecker_mulVec_mul (M₁ ^ k) (M₂ ^ (n - k)) v₁ v₂]
  rw [dotProduct_kroneckerVec, smul_eq_mul, ← hσ k, ← hτ (n - k)]

private theorem fromBlocks_upperTri_pow {d₁ d₂ : ℕ} {R : Type u} [Semiring R]
    (M₁ : Matrix (Fin d₁) (Fin d₁) R) (B : Matrix (Fin d₁) (Fin d₂) R)
    (M₂ : Matrix (Fin d₂) (Fin d₂) R) (n : ℕ) :
    (Matrix.fromBlocks M₁ B 0 M₂) ^ n =
      Matrix.fromBlocks (M₁ ^ n)
        (∑ k ∈ Finset.range n, M₁ ^ k * B * M₂ ^ (n - 1 - k)) 0 (M₂ ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, Finset.range_zero, Finset.sum_empty,
      Matrix.fromBlocks_one]
  | succ n ih =>
    rw [pow_succ, ih, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.mul_one,
      add_comm, Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [Matrix.mul_assoc, ← pow_succ, show n - 1 - k + 1 = n - k by omega]

private theorem vecMulVec_mulVec_eq {d₁ d₂ : ℕ} {R : Type u} [CommSemiring R]
    (v₁ : Fin d₁ → R) (u₂ : Fin d₂ → R) (w : Fin d₂ → R) :
    Matrix.vecMulVec v₁ u₂ *ᵥ w = (dotProduct u₂ w) • v₁ := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Closure of matrix-rational streams under `streamCauchyConv` via a block upper-triangular
matrix realization of dimension `d₁ + d₂`. -/
theorem IsMatrixRationalStream.cauchy {R : Type u} [CommSemiring R] {σ τ : Stream' R}
    (hσ : IsMatrixRationalStream σ) (hτ : IsMatrixRationalStream τ) :
    IsMatrixRationalStream (streamCauchyConv σ τ) := by
  rcases hσ with ⟨d₁, u₁, M₁, v₁, hσ⟩
  rcases hτ with ⟨d₂, u₂, M₂, v₂, hτ⟩
  let B : Matrix (Fin d₁) (Fin d₂) R := Matrix.vecMulVec v₁ u₂
  let M : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) R := Matrix.fromBlocks M₁ B 0 M₂
  let u : Fin d₁ ⊕ Fin d₂ → R := Sum.elim u₁ 0
  let v : Fin d₁ ⊕ Fin d₂ → R := Sum.elim ((dotProduct u₂ v₂) • v₁) (M₂ *ᵥ v₂)
  refine isMatrixRationalStream_of_equiv finSumFinEquiv u M v fun n ↦ ?_
  rw [show M ^ n = Matrix.fromBlocks (M₁ ^ n)
      (∑ k ∈ Finset.range n, M₁ ^ k * B * M₂ ^ (n - 1 - k)) 0 (M₂ ^ n) from
      fromBlocks_upperTri_pow M₁ B M₂ n]
  have hmv :
      Matrix.fromBlocks (M₁ ^ n) (∑ k ∈ Finset.range n, M₁ ^ k * B * M₂ ^ (n - 1 - k)) 0 (M₂ ^ n) *ᵥ
          v =
        Sum.elim
          ((M₁ ^ n) *ᵥ ((dotProduct u₂ v₂) • v₁) +
            (∑ k ∈ Finset.range n, M₁ ^ k * B * M₂ ^ (n - 1 - k)) *ᵥ (M₂ *ᵥ v₂))
          ((M₂ ^ n) *ᵥ (M₂ *ᵥ v₂)) := by
    rw [Matrix.fromBlocks_mulVec]; ext x; cases x <;> simp [v, Matrix.zero_mulVec]
  rw [hmv]
  have hdot :
      dotProduct u
        (Sum.elim
          ((M₁ ^ n) *ᵥ ((dotProduct u₂ v₂) • v₁) +
            (∑ k ∈ Finset.range n, M₁ ^ k * B * M₂ ^ (n - 1 - k)) *ᵥ (M₂ *ᵥ v₂))
          ((M₂ ^ n) *ᵥ (M₂ *ᵥ v₂))) =
        dotProduct u₁
          ((M₁ ^ n) *ᵥ ((dotProduct u₂ v₂) • v₁) +
            (∑ k ∈ Finset.range n, M₁ ^ k * B * M₂ ^ (n - 1 - k)) *ᵥ (M₂ *ᵥ v₂)) := by
    simp [u, dotProduct, Fintype.sum_sum_type]
  rw [hdot, dotProduct_add, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
    Matrix.sum_mulVec, dotProduct_sum, streamCauchyConv_apply, Finset.sum_range_succ, add_comm]
  congr 1
  · have hτ0 : τ 0 = dotProduct u₂ v₂ := by simpa using hτ 0
    rw [Nat.sub_self, hσ n, hτ0, mul_comm]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hsub : n - 1 - k + 1 = n - k := by omega
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (M₁ ^ k * B), ← pow_succ, hsub,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, vecMulVec_mulVec_eq v₁ u₂ _,
      Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hσ k, hτ (n - k), mul_comm]

/-! #### Equivalence with C-Finite Sequences and Rational Power Series -/

/-- The companion matrix associated to recurrence coefficients `c : Fin d → R`. -/
def companionMatrix {d : ℕ} {R : Type u} [Zero R] [One R] (c : Fin d → R) :
    Matrix (Fin d) (Fin d) R :=
  fun i j ↦ if (i : ℕ) + 1 < d then if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 else c j

/-- Definitional equation for `companionMatrix`. -/
theorem companionMatrix_def {d : ℕ} {R : Type u} [Zero R] [One R] (c : Fin d → R) :
    companionMatrix c =
      fun (i j : Fin d) ↦
        if (i : ℕ) + 1 < d then if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 else c j := by rfl

@[simp]
theorem companionMatrix_apply {d : ℕ} {R : Type u} [Zero R] [One R] (c : Fin d → R)
    (i j : Fin d) :
    companionMatrix c i j =
      if (i : ℕ) + 1 < d then if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 else c j := by rfl

private theorem companionMatrix_pow_mulVec {R : Type u} [CommSemiring R]
    (E : LinearRecurrence R) {σ : Stream' R} (hσ : E.IsSolution σ) (n : ℕ) (i : Fin E.order) :
    ((companionMatrix E.coeffs ^ n) *ᵥ (fun k : Fin E.order ↦ σ k)) i = σ (n + i) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    change ∑ j : Fin E.order, companionMatrix E.coeffs i j *
      ((companionMatrix E.coeffs ^ n) *ᵥ (fun k : Fin E.order ↦ σ k)) j = _
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [ih j]]
    by_cases hi : (i : ℕ) + 1 < E.order
    · let j₀ : Fin E.order := ⟨(i : ℕ) + 1, hi⟩
      rw [Finset.sum_eq_single j₀]
      · simp only [companionMatrix_apply, hi, ↓reduceIte, j₀, one_mul]; congr 1; omega
      · intro j _ hj
        have hne : (j : ℕ) ≠ (i : ℕ) + 1 := fun heq ↦ hj (Fin.ext heq)
        simp [companionMatrix_apply, hi, hne]
      · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
    · have _hid : (i : ℕ) + 1 = E.order := by omega
      have hsol : σ (n + E.order) = ∑ j : Fin E.order, E.coeffs j * σ (n + j) := hσ n
      have hsum :
          ∑ j : Fin E.order, companionMatrix E.coeffs i j * σ (n + j) =
            ∑ j : Fin E.order, E.coeffs j * σ (n + j) :=
        Finset.sum_congr rfl fun j _ ↦ by simp [companionMatrix_apply, hi]
      rw [hsum, ← hsol]
      congr 1; omega

/-- Every solution of a linear recurrence admits a companion-matrix rational realization. -/
theorem isMatrixRationalStream_of_linearRecurrence {R : Type u} [CommSemiring R]
    {E : LinearRecurrence R} {σ : Stream' R} (hσ : E.IsSolution σ) :
    IsMatrixRationalStream σ := by
  by_cases hd : E.order = 0
  · refine ⟨0, Fin.elim0, 0, Fin.elim0, fun n ↦ ?_⟩
    have hsol : σ (n + E.order) = ∑ i : Fin E.order, E.coeffs i * σ (n + i) := hσ n
    have hempty : IsEmpty (Fin E.order) := by rw [hd]; infer_instance
    rw [Fintype.sum_empty] at hsol
    have hzero : σ n = 0 := by simpa [hd] using hsol
    simp [hzero]
  · let i₀ : Fin E.order := ⟨0, Nat.pos_of_ne_zero hd⟩
    refine ⟨E.order, Pi.single i₀ 1, companionMatrix E.coeffs, fun k ↦ σ k, fun n ↦ ?_⟩
    simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [companionMatrix_pow_mulVec E hσ n i₀]
    simp [i₀]

/-- Over a commutative ring, a stream is matrix-rational if and only if it is C-finite. -/
theorem isMatrixRationalStream_iff_isCFiniteStream {R : Type u} [CommRing R] (σ : Stream' R) :
    IsMatrixRationalStream σ ↔ IsCFiniteStream σ := by
  constructor
  · rintro ⟨d, u, M, v, hσ⟩
    let P : R[X] := M.charpoly
    have hmonic : P.Monic := Matrix.charpoly_monic M
    let k : ℕ := P.natDegree
    refine ⟨⟨k, fun i : Fin k ↦ -P.coeff i⟩, fun n ↦ ?_⟩
    have haeval : ∑ i ∈ Finset.range (k + 1), P.coeff i • M ^ i = 0 := by
      have h0 : Polynomial.aeval M
          (∑ i ∈ Finset.range (k + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ i) = 0 := by
        rw [← P.as_sum_range_C_mul_X_pow]; exact Matrix.aeval_self_charpoly M
      simpa [map_sum, map_mul, map_pow, Algebra.algebraMap_eq_smul_one,
        Algebra.smul_mul_assoc] using h0
    rw [Finset.sum_range_succ, hmonic.coeff_natDegree, one_smul] at haeval
    have hMk : M ^ k = ∑ i ∈ Finset.range k, (-P.coeff i) • M ^ i := by
      rw [eq_neg_of_add_eq_zero_right haeval, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [neg_smul]
    have hMkn : M ^ (n + k) = ∑ i ∈ Finset.range k, (-P.coeff i) • M ^ (n + i) := by
      rw [add_comm, pow_add, hMk, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Algebra.smul_mul_assoc, ← pow_add, add_comm i n]
    have hget : σ (n + k) = dotProduct u ((M ^ (n + k)) *ᵥ v) := hσ (n + k)
    rw [hget, hMkn, Matrix.sum_mulVec, dotProduct_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hgi : σ (n + i) = dotProduct u ((M ^ (n + i)) *ᵥ v) := hσ (n + i)
    rw [← hgi]
  · rintro ⟨E, hE⟩
    exact isMatrixRationalStream_of_linearRecurrence hE

private theorem coeff_coe_poly_mul_streamToPowerSeries {R : Type u} [CommRing R] (Q : R[X])
    (σ : Stream' R) (m : ℕ) :
    PowerSeries.coeff m ((Q : R⟦X⟧) * streamToPowerSeries σ) =
      ∑ k ∈ Finset.range (m + 1), Q.coeff k * σ (m - k) := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (Q : R⟦X⟧) * PowerSeries.coeff j (streamToPowerSeries σ))]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Polynomial.coeff_coe, coeff_streamToPowerSeries]

/-- Over a commutative ring, a stream is matrix-rational if and only if its generating power series
satisfies `Q * streamToPowerSeries σ = P` for polynomials `P, Q` with `Q.coeff 0 = 1`. -/
theorem isMatrixRationalStream_iff_exists_poly_mul {R : Type u} [CommRing R] (σ : Stream' R) :
    IsMatrixRationalStream σ ↔
      ∃ P Q : R[X], Q.coeff 0 = 1 ∧ (Q : R⟦X⟧) * streamToPowerSeries σ = (P : R⟦X⟧) := by
  rw [isMatrixRationalStream_iff_isCFiniteStream]
  constructor
  · rintro ⟨E, hE⟩
    let d : ℕ := E.order
    let Q : R[X] := 1 - ∑ i : Fin d, Polynomial.C (E.coeffs i) * Polynomial.X ^ (d - (i : ℕ))
    have hQ0 : Q.coeff 0 = 1 := by
      have hsum0 : (∑ i : Fin d, Polynomial.C (E.coeffs i) * Polynomial.X ^ (d - (i : ℕ))).coeff 0 =
          0 := by
        rw [← Polynomial.lcoeff_apply, map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hne : (0 : ℕ) ≠ d - (i : ℕ) := by omega
        simp [hne]
      rw [show Q.coeff 0 = (1 : R[X]).coeff 0 -
          (∑ i : Fin d, Polynomial.C (E.coeffs i) * Polynomial.X ^ (d - (i : ℕ))).coeff 0 from
          Polynomial.coeff_sub _ _ 0, hsum0, sub_zero, Polynomial.coeff_one]
      simp
    have hvanish :
        ∀ n : ℕ, PowerSeries.coeff (n + d) ((Q : R⟦X⟧) * streamToPowerSeries σ) = 0 := by
      intro n
      have hQcoe : (Q : R⟦X⟧) =
          1 - ∑ i : Fin d, PowerSeries.C (E.coeffs i) * PowerSeries.X ^ (d - (i : ℕ)) := by
        change Polynomial.coeToPowerSeries.ringHom Q = _
        simp only [Q, map_sub, map_one, map_sum, map_mul, map_pow,
          Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
      rw [hQcoe, sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum, coeff_streamToPowerSeries]
      have hterm : ∀ i : Fin d, PowerSeries.coeff (n + d)
          (PowerSeries.C (E.coeffs i) * PowerSeries.X ^ (d - (i : ℕ)) * streamToPowerSeries σ) =
          E.coeffs i * σ (n + i) := fun i ↦ by
        rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
        have hle : d - (i : ℕ) ≤ n + d := by omega
        have hsub : n + d - (d - (i : ℕ)) = n + i := by omega
        simp [hle, hsub, coeff_streamToPowerSeries]
      have hEn : σ (n + d) = ∑ i : Fin d, E.coeffs i * σ (n + i) := hE n
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, hEn, sub_self]
    refine ⟨PowerSeries.trunc d ((Q : R⟦X⟧) * streamToPowerSeries σ), Q, hQ0, ?_⟩
    ext m
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    by_cases hm : m < d
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      rw [show m = (m - d) + d by omega, hvanish (m - d)]
  · rintro ⟨P, Q, hQ0, hQP⟩
    let d : ℕ := max Q.natDegree (P.natDegree + 1)
    refine ⟨⟨d, fun i : Fin d ↦ -Q.coeff (d - (i : ℕ))⟩, fun n ↦ ?_⟩
    have hcoeff := congrArg (PowerSeries.coeff (n + d)) hQP
    rw [coeff_coe_poly_mul_streamToPowerSeries, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n + d)] at hcoeff
    have htrunc :
        ∑ k ∈ Finset.range (n + d + 1), Q.coeff k * σ (n + d - k) =
          ∑ k ∈ Finset.range (d + 1), Q.coeff k * σ (n + d - k) := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : d + 1 ≤ n + d + 1)]
      have htail :
          ∑ k ∈ Finset.Ico (d + 1) (n + d + 1), Q.coeff k * σ (n + d - k) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [Finset.mem_Ico] at hk
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < k), zero_mul]
      rw [htail, add_zero]
    rw [htrunc, Finset.sum_range_succ' (fun k ↦ Q.coeff k * σ (n + d - k)), hQ0, one_mul,
      Nat.sub_zero] at hcoeff
    have hreindex :
        ∑ k ∈ Finset.range d, Q.coeff (k + 1) * σ (n + d - (k + 1)) =
          ∑ i : Fin d, Q.coeff (d - (i : ℕ)) * σ (n + i) := by
      rw [← Fin.sum_univ_eq_sum_range]
      let e : Fin d ≃ Fin d := Equiv.ofBijective (fun k : Fin d ↦ (⟨d - 1 - k, by omega⟩ : Fin d))
        ⟨fun a b h ↦ by ext; simp only [Fin.mk.injEq] at h; omega,
         fun b ↦ ⟨⟨d - 1 - b, by omega⟩, by ext; simp; omega⟩⟩
      refine Fintype.sum_equiv e _ _ fun k ↦ ?_
      have he : (e k : ℕ) = d - 1 - (k : ℕ) := rfl
      rw [show d - (e k : ℕ) = (k : ℕ) + 1 by omega,
        show n + d - ((k : ℕ) + 1) = n + (e k : ℕ) by omega]
    rw [hreindex] at hcoeff
    have hsol := eq_neg_of_add_eq_zero_right hcoeff
    rw [← Finset.sum_neg_distrib] at hsol
    change σ (n + d) = ∑ i : Fin d, (-Q.coeff (d - (i : ℕ))) * σ (n + i)
    rw [hsol]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [neg_mul]

/-- Over a field `K`, a stream is matrix-rational if and only if it is rational in the sense of
`PaperLib.Data.Stream.IsRationalStream` (finite-dimensional derivative span). -/
theorem isMatrixRationalStream_iff_isRationalStream {K : Type u} [Field K] (σ : Stream' K) :
    IsMatrixRationalStream σ ↔ IsRationalStream σ := by
  rw [isMatrixRationalStream_iff_isCFiniteStream,
    isRationalStream_iff_eventuallyLinearRecurrence]
  constructor
  · rintro ⟨E, hE⟩
    exact ⟨0, E, by rw [Stream'.drop_zero]; exact hE⟩
  · rintro ⟨N, E, hE⟩
    let c : Fin (N + E.order) → K := Fin.addCases (fun _ ↦ 0) E.coeffs
    refine ⟨⟨N + E.order, c⟩, fun n ↦ ?_⟩
    change σ (n + (N + E.order)) = ∑ i : Fin (N + E.order), c i * σ (n + (i : ℕ))
    rw [Fin.sum_univ_add]
    simp only [c, Fin.addCases_left, zero_mul, Finset.sum_const_zero, zero_add,
      Fin.addCases_right, Fin.val_natAdd]
    have hsol := hE n
    change σ (n + E.order + N) = ∑ i : Fin E.order, E.coeffs i * σ (n + (i : ℕ) + N) at hsol
    rw [show n + (N + E.order) = n + E.order + N by omega, hsol]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show n + (N + (i : ℕ)) = n + (i : ℕ) + N by omega]

/-! #### Stream Differential-Equation (BDE) Synthesis -/

/-- A stream operator `F : Stream' R → Stream' R` is causal if `(F σ) n` depends only on the
prefix `σ 0, ..., σ n`. -/
def IsCausalStreamOp {R : Type u} (F : Stream' R → Stream' R) : Prop :=
  ∀ (n : ℕ) (σ τ : Stream' R), (∀ k ≤ n, σ k = τ k) → F σ n = F τ n

/-- Definitional equation for `IsCausalStreamOp`. -/
theorem isCausalStreamOp_def {R : Type u} (F : Stream' R → Stream' R) :
    IsCausalStreamOp F =
      ∀ (n : ℕ) (σ τ : Stream' R), (∀ k ≤ n, σ k = τ k) → F σ n = F τ n := by
  rfl

/-- Positive witness: pointwise scalar multiplication `σ ↦ c • σ` is a causal stream operator. -/
theorem isCausalStreamOp_smul {R : Type u} [Semiring R] (c : R) :
    IsCausalStreamOp (fun σ : Stream' R ↦ c • σ) := fun n σ τ h ↦ by
  change c * σ n = c * τ n
  rw [h n (le_refl n)]

/-- Positive witness: affine stream operators `σ ↦ a + c • σ` are causal. -/
theorem isCausalStreamOp_const_add_smul {R : Type u} [Semiring R] (a : Stream' R) (c : R) :
    IsCausalStreamOp (fun σ : Stream' R ↦ a + c • σ) := fun n σ τ h ↦ by
  change a n + c * σ n = a n + c * τ n
  rw [h n (le_refl n)]

/-- Positive witness: left Cauchy convolution `streamCauchyConv a` is a causal stream operator. -/
theorem isCausalStreamOp_cauchyConv_left {R : Type u} [Semiring R] (a : Stream' R) :
    IsCausalStreamOp (streamCauchyConv a) := fun n σ τ h ↦ by
  rw [streamCauchyConv_apply, streamCauchyConv_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h (n - i) (Nat.sub_le n i)]

/-- Negative witness: over any nontrivial type `R`, the lookahead operator `streamDeriv` is not
causal. -/
theorem not_isCausalStreamOp_streamDeriv {R : Type u} [Nontrivial R] :
    ¬ IsCausalStreamOp (streamDeriv (α := R)) := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne R
  let σ : Stream' R := Stream'.cons a (Stream'.const a)
  let τ : Stream' R := Stream'.cons a (Stream'.const b)
  have h0 : ∀ k ≤ 0, σ k = τ k := fun k hk ↦ by
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    rfl
  have heq : streamDeriv σ 0 = streamDeriv τ 0 := h 0 σ τ h0
  exact hab heq

private def causalApprox {R : Type u} (r₀ : R) (F : Stream' R → Stream' R) : ℕ → Stream' R
  | 0 => Stream'.const r₀
  | m + 1 => fun k ↦ if k ≤ m then causalApprox r₀ F m k else F (causalApprox r₀ F m) m

private theorem causalApprox_stable {R : Type u} (r₀ : R) (F : Stream' R → Stream' R) :
    ∀ (m j k : ℕ), k ≤ m → causalApprox r₀ F (m + j) k = causalApprox r₀ F m k := by
  intro m j
  induction j with
  | zero => intro _ _; rfl
  | succ j ih =>
    intro k hk
    have hle : k ≤ m + j := Nat.le_trans hk (Nat.le_add_right m j)
    have hstep :
        causalApprox r₀ F (m + j + 1) k = causalApprox r₀ F (m + j) k := by
      change (if k ≤ m + j then causalApprox r₀ F (m + j) k
        else F (causalApprox r₀ F (m + j)) (m + j)) = causalApprox r₀ F (m + j) k
      simp [hle]
    rw [← Nat.add_assoc, hstep, ih k hk]

/-- Existence and uniqueness of solutions to any causal behavioral differential equation (BDE)
`σ.head = r₀` and `streamDeriv σ = F σ`. -/
theorem existsUnique_causalBDE {R : Type u} (r₀ : R) {F : Stream' R → Stream' R}
    (hF : IsCausalStreamOp F) :
    ∃! σ : Stream' R, σ.head = r₀ ∧ streamDeriv σ = F σ := by
  let σ : Stream' R := fun n ↦ causalApprox r₀ F n n
  have hagree : ∀ (n k : ℕ), k ≤ n → σ k = causalApprox r₀ F n k := fun n k hkn ↦ by
    have hst := causalApprox_stable r₀ F k (n - k) k (le_refl k)
    rw [Nat.add_sub_of_le hkn] at hst
    exact hst.symm
  have hσ_succ : ∀ n : ℕ, σ (n + 1) = F σ n := fun n ↦ by
    have hstep : σ (n + 1) = F (causalApprox r₀ F n) n := by
      change (if n + 1 ≤ n then causalApprox r₀ F n (n + 1)
        else F (causalApprox r₀ F n) n) = F (causalApprox r₀ F n) n
      simp
    rw [hstep]
    exact hF n (causalApprox r₀ F n) σ fun k hkn ↦ (hagree n k hkn).symm
  refine ⟨σ, ⟨rfl, funext fun n ↦ by rw [streamDeriv_apply, hσ_succ]⟩, ?_⟩
  intro τ ⟨hhead, hderiv⟩
  refine funext fun n ↦ ?_
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact hhead
    | succ m =>
      have hτ : τ (m + 1) = F τ m := by
        simpa [streamDeriv_apply] using congrFun hderiv m
      rw [hτ, hσ_succ m]
      exact hF m τ σ fun k hkm ↦ ih k (Nat.lt_succ_of_le hkm)

/-- Concrete causal BDE witness: `streamGeom c` is the unique solution of the causal BDE
`σ 0 = 1` and `streamDeriv σ = c • σ`. -/
theorem existsUnique_causalBDE_geom {R : Type u} [Semiring R] (c : R) :
    (streamGeom c 0 = 1 ∧ streamDeriv (streamGeom c) = c • streamGeom c) ∧
    ∀ τ : Stream' R, τ 0 = 1 → streamDeriv τ = c • τ → τ = streamGeom c := by
  have hgeom : (streamGeom c).head = 1 ∧ streamDeriv (streamGeom c) = c • streamGeom c :=
    ⟨pow_zero c, streamDeriv_streamGeom c⟩
  refine ⟨hgeom, fun τ h0 hderiv ↦ ?_⟩
  rcases existsUnique_causalBDE (1 : R) (isCausalStreamOp_smul c) with ⟨σ, _, huniq⟩
  exact (huniq τ ⟨h0, hderiv⟩).trans (huniq (streamGeom c) hgeom).symm

/-- Every solution of a homogeneous linear constant-coefficient behavioral differential equation
`σ^(d) = ∑ i : Fin d, c i • σ^(i)` is matrix-rational. -/
theorem isMatrixRationalStream_of_linearBDE {R : Type u} [CommSemiring R] {d : ℕ}
    (c : Fin d → R) {σ : Stream' R}
    (h : streamDeriv^[d] σ = ∑ i : Fin d, c i • streamDeriv^[i] σ) :
    IsMatrixRationalStream σ := by
  let E : LinearRecurrence R := ⟨d, c⟩
  have hsol : E.IsSolution σ := fun n ↦ by
    change σ (n + d) = ∑ i : Fin d, c i * σ (n + i)
    have hn := congrFun h n
    rw [streamDeriv_iterate_apply, stream_sum_apply] at hn
    simpa [streamDeriv_iterate_apply, stream_smul_apply] using hn
  exact isMatrixRationalStream_of_linearRecurrence hsol

/-- Explicit 1-dimensional matrix-rational realization of the geometric stream `streamGeom r`. -/
theorem isMatrixRationalStream_streamGeom {R : Type u} [Semiring R] (r : R) :
    IsMatrixRationalStream (streamGeom r) := by
  let M : Matrix (Fin 1) (Fin 1) R := Matrix.of fun _ _ ↦ r
  have hpow : ∀ m : ℕ, M ^ m = Matrix.of (fun _ _ : Fin 1 ↦ r ^ m) := by
    intro m
    induction m with
    | zero => ext i j; fin_cases i; fin_cases j; simp
    | succ m ih =>
      rw [pow_succ, ih]
      ext i j; fin_cases i; fin_cases j
      rw [Matrix.mul_apply]
      simp [M, pow_succ]
  refine ⟨1, fun _ ↦ 1, M, fun _ ↦ 1, fun n ↦ ?_⟩
  rw [hpow n]
  simp [dotProduct, Matrix.mulVec]

/-- Bundled Kronecker matrix-rational preservation theorem: over any commutative ring `R`,
matrix-rationality coincides with C-finiteness and with rational generating functions of constant
denominator term `1`, and is closed under Hadamard (Kronecker product), Hurwitz shuffle
(Kronecker sum), and Cauchy convolution (block upper-triangular matrix) products. -/
theorem streamHadamard_rationalPreservation_matrix {R : Type u} [CommRing R] :
    (∀ σ : Stream' R, IsMatrixRationalStream σ ↔ IsCFiniteStream σ) ∧
    (∀ σ : Stream' R,
      IsMatrixRationalStream σ ↔
        ∃ P Q : R[X], Q.coeff 0 = 1 ∧ (Q : R⟦X⟧) * streamToPowerSeries σ = (P : R⟦X⟧)) ∧
    (∀ σ τ : Stream' R,
      IsMatrixRationalStream σ → IsMatrixRationalStream τ →
        IsMatrixRationalStream (streamHadamardMul σ τ)) ∧
    (∀ σ τ : Stream' R,
      IsMatrixRationalStream σ → IsMatrixRationalStream τ →
        IsMatrixRationalStream (streamShuffleMul σ τ)) ∧
    (∀ σ τ : Stream' R,
      IsMatrixRationalStream σ → IsMatrixRationalStream τ →
        IsMatrixRationalStream (streamCauchyConv σ τ)) :=
  ⟨isMatrixRationalStream_iff_isCFiniteStream, isMatrixRationalStream_iff_exists_poly_mul,
    fun _ _ hσ hτ ↦ hσ.hadamard hτ, fun _ _ hσ hτ ↦ hσ.shuffle hτ,
    fun _ _ hσ hτ ↦ hσ.cauchy hτ⟩

/-! ### Part 4: Thue–Morse Stream, Characteristic-2 Algebraicity, Overlap/Cube-Freeness, Cobham -/

/-- The binary Thue–Morse stream `t_n = (popcount_2(n) mod 2 == 1)`, abbreviating the canonical
`TauCeti.thueMorse` sequence. -/
abbrev thueMorseStream : Stream' Bool := TauCeti.thueMorse

/-- Definitional equation for `thueMorseStream`. -/
theorem thueMorseStream_def : thueMorseStream = TauCeti.thueMorse := rfl

/-- `thueMorseStream` coincides pointwise with the canonical `TauCeti.thueMorse` sequence. -/
theorem thueMorseStream_eq_thueMorse : (thueMorseStream : ℕ → Bool) = TauCeti.thueMorse := rfl

/-- Entrywise access of `thueMorseStream` agrees with `TauCeti.thueMorse`. -/
theorem thueMorseStream_get (n : ℕ) : thueMorseStream.get n = TauCeti.thueMorse n := rfl

/-- `thueMorseStream` is the fixed point of `TauCeti.thueMorseMorphism` starting at `false`. -/
theorem thueMorseStream_eq_fixedPoint_thueMorseMorphism :
    (thueMorseStream : ℕ → Bool) = TauCeti.thueMorseMorphism.fixedPoint false := by
  rw [thueMorseStream_eq_thueMorse, TauCeti.fixedPoint_thueMorseMorphism]

/-- Even-index recurrence for the Thue–Morse stream: `t_{2n} = t_n`. -/
theorem thueMorseStream_get_two_mul (n : ℕ) :
    thueMorseStream.get (2 * n) = thueMorseStream.get n := by
  rw [thueMorseStream_get, thueMorseStream_get, TauCeti.thueMorse_two_mul]

/-- Odd-index recurrence for the Thue–Morse stream: `t_{2n+1} = !t_n`. -/
theorem thueMorseStream_get_two_mul_add_one (n : ℕ) :
    thueMorseStream.get (2 * n + 1) = !thueMorseStream.get n := by
  rw [thueMorseStream_get, thueMorseStream_get, TauCeti.thueMorse_two_mul_add_one]

/-! #### Algebraic Power-Series Equation in Characteristic 2 -/

private theorem two_mul_eq_zero_of_two_eq_zero {R : Type u} [CommRing R] (h2 : (2 : R) = 0)
    (a : R) : a + a = 0 := by
  rw [show a + a = (2 : R) * a by ring, h2, zero_mul]

private theorem coeff_zero_X_mul_ps {R : Type u} [Semiring R] (g : R⟦X⟧) :
    PowerSeries.coeff 0 (PowerSeries.X * g) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]

private theorem coeff_sq_even_of_char_two {R : Type u} [CommRing R] (h2 : (2 : R) = 0)
    (g : R⟦X⟧) (k : ℕ) : PowerSeries.coeff (2 * k) (g ^ 2) = (PowerSeries.coeff k g) ^ 2 := by
  rw [sq, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i g * PowerSeries.coeff j g),
    ← Finset.sum_range_add_sum_Ico _ (by omega : k + 1 ≤ 2 * k + 1), Finset.sum_range_succ]
  have hpair :
      ∑ i ∈ Finset.Ico (k + 1) (2 * k + 1),
          PowerSeries.coeff i g * PowerSeries.coeff (2 * k - i) g =
        ∑ i ∈ Finset.range k, PowerSeries.coeff i g * PowerSeries.coeff (2 * k - i) g := by
    refine Finset.sum_bij (fun i _ ↦ 2 * k - i)
      (fun i hi ↦ by rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega)
      (fun i₁ hi₁ i₂ hi₂ _ ↦ by rw [Finset.mem_Ico] at hi₁ hi₂; omega)
      (fun j hj ↦ by rw [Finset.mem_range] at hj
                     exact ⟨2 * k - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun i hi ↦ by rw [Finset.mem_Ico] at hi; rw [show 2 * k - (2 * k - i) =
        i by omega, mul_comm])
  rw [hpair, add_right_comm, two_mul_eq_zero_of_two_eq_zero h2, zero_add,
    show 2 * k - k = k by omega, sq]

private theorem coeff_sq_odd_of_char_two {R : Type u} [CommRing R] (h2 : (2 : R) = 0)
    (g : R⟦X⟧) (k : ℕ) : PowerSeries.coeff (2 * k + 1) (g ^ 2) = 0 := by
  rw [sq, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i g * PowerSeries.coeff j g),
    ← Finset.sum_range_add_sum_Ico _ (by omega : k + 1 ≤ 2 * k + 2)]
  have hpair :
      ∑ i ∈ Finset.Ico (k + 1) (2 * k + 2),
          PowerSeries.coeff i g * PowerSeries.coeff (2 * k + 1 - i) g =
        ∑ i ∈ Finset.range (k + 1),
          PowerSeries.coeff i g * PowerSeries.coeff (2 * k + 1 - i) g := by
    refine Finset.sum_bij (fun i _ ↦ 2 * k + 1 - i)
      (fun i hi ↦ by rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega)
      (fun i₁ hi₁ i₂ hi₂ _ ↦ by rw [Finset.mem_Ico] at hi₁ hi₂; omega)
      (fun j hj ↦ by rw [Finset.mem_range] at hj
                     exact ⟨2 * k + 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun i hi ↦ by rw [Finset.mem_Ico] at hi
                     rw [show 2 * k + 1 - (2 * k + 1 - i) = i by omega, mul_comm])
  rw [hpair, two_mul_eq_zero_of_two_eq_zero h2]

/-- In any commutative ring `R` of characteristic `2` (i.e. `(2 : R) = 0`), the Thue–Morse power
series `f = ∑ t_n X^n` satisfies `(1 + X)^3 * f^2 + (1 + X)^2 * f + X = 0`. -/
theorem thueMorseStream_algebraic_char_two {R : Type u} [CommRing R] (h2 : (2 : R) = 0) :
    let f : R⟦X⟧ := PowerSeries.mk (fun n ↦ if thueMorseStream.get n then (1 : R) else 0)
    (1 + PowerSeries.X) ^ 3 * f ^ 2 + (1 + PowerSeries.X) ^ 2 * f + PowerSeries.X = 0 := by
  intro f
  let e : R⟦X⟧ := PowerSeries.mk (fun n ↦ if n % 2 = 0 then (1 : R) else 0)
  have hX2 : (1 + PowerSeries.X : R⟦X⟧) ^ 2 = 1 + PowerSeries.X ^ 2 := by
    have h2smul : (2 : R) • (PowerSeries.X : R⟦X⟧) = PowerSeries.X + PowerSeries.X := by
      rw [← one_add_one_eq_two, add_smul, one_smul]
    have hcalc : (1 + PowerSeries.X : R⟦X⟧) ^ 2 =
        1 + (2 : R) • PowerSeries.X + PowerSeries.X ^ 2 := by
      rw [h2smul]; ring
    rw [hcalc, h2, zero_smul, add_zero]
  have he : (1 + PowerSeries.X : R⟦X⟧) ^ 2 * e = 1 := by
    rw [hX2, add_mul, one_mul]
    ext n
    rw [map_add, PowerSeries.coeff_one]
    cases n with
    | zero => simp [e, sq, mul_assoc, coeff_zero_X_mul_ps]
    | succ m =>
      cases m with
      | zero => rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, coeff_zero_X_mul_ps]; simp [e]
      | succ k =>
        rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
        simp only [e, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
        rw [show (k + 2) % 2 = k % 2 by omega]
        split_ifs
        · exact two_mul_eq_zero_of_two_eq_zero h2 1
        · exact add_zero 0
  have hstep : (1 + PowerSeries.X) * f ^ 2 + f = PowerSeries.X * e := by
    ext n
    rw [map_add, add_mul, one_mul, map_add]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · cases k with
      | zero => simp [f, coeff_zero_X_mul_ps, two_mul_eq_zero_of_two_eq_zero h2]
      | succ k =>
        rw [coeff_sq_even_of_char_two h2 f (k + 1), show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
          coeff_sq_odd_of_char_two h2 f k, add_zero]
        have hcoeff : PowerSeries.coeff (2 * k + 2) f = PowerSeries.coeff (k + 1) f := by
          simp only [f, PowerSeries.coeff_mk]
          rw [show 2 * k + 2 = 2 * (k + 1) by omega, thueMorseStream_get_two_mul]
        have hsq : (PowerSeries.coeff (k + 1) f) ^ 2 = PowerSeries.coeff (k + 1) f := by
          simp only [f, PowerSeries.coeff_mk]; cases thueMorseStream.get (k + 1) <;> simp
        rw [hcoeff, hsq, two_mul_eq_zero_of_two_eq_zero h2]; simp [e]
    · rw [coeff_sq_odd_of_char_two h2 f k, zero_add, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_succ_X_mul, coeff_sq_even_of_char_two h2 f k]
      simp only [f, e, PowerSeries.coeff_mk, thueMorseStream_get_two_mul_add_one,
        show (2 * k) % 2 = 0 by omega, ↓reduceIte]
      cases thueMorseStream.get k <;> simp
  have hmul := congrArg ((1 + PowerSeries.X) ^ 2 * ·) hstep
  have hLHS : (1 + PowerSeries.X) ^ 2 * ((1 + PowerSeries.X) * f ^ 2 + f) =
      (1 + PowerSeries.X) ^ 3 * f ^ 2 + (1 + PowerSeries.X) ^ 2 * f := by ring
  have hRHS : (1 + PowerSeries.X) ^ 2 * (PowerSeries.X * e) = PowerSeries.X := by
    calc (1 + PowerSeries.X) ^ 2 * (PowerSeries.X * e)
        = PowerSeries.X * ((1 + PowerSeries.X) ^ 2 * e) := by ring
      _ = PowerSeries.X := by rw [he, mul_one]
  rw [hLHS, hRHS] at hmul
  rw [hmul]
  ext n; rw [map_add, map_zero]; exact two_mul_eq_zero_of_two_eq_zero h2 _

/-- Concrete witness of the characteristic-`2` Thue–Morse algebraic equation over `ZMod 2`. -/
theorem thueMorseStream_algebraic_zmod2 :
    let f : (ZMod 2)⟦X⟧ :=
      PowerSeries.mk (fun n ↦ if thueMorseStream.get n then (1 : ZMod 2) else 0)
    (1 + PowerSeries.X) ^ 3 * f ^ 2 + (1 + PowerSeries.X) ^ 2 * f + PowerSeries.X = 0 :=
  thueMorseStream_algebraic_char_two (R := ZMod 2) (by decide)

/-! #### Factors, Overlap-Freeness, Cube-Freeness, and Cobham Base Independence -/

/-- A stream `σ` is cube-free if it contains no nonempty cube factor `w ++ w ++ w`. -/
def IsCubeFreeStream {α : Type u} (σ : Stream' α) : Prop :=
  ∀ (i : ℕ) (w : List α), w ≠ [] → List.infSlice σ.get i (3 * w.length) ≠ w ++ w ++ w

/-- Definitional equation for `IsCubeFreeStream`. -/
theorem isCubeFreeStream_def {α : Type u} (σ : Stream' α) :
    IsCubeFreeStream σ =
      ∀ (i : ℕ) (w : List α), w ≠ [] →
        List.infSlice σ.get i (3 * w.length) ≠ w ++ w ++ w := by rfl

/-- Every overlap-free stream is cube-free: any nonempty cube `(a :: u)^3` begins with the overlap
`a u a u a`. -/
theorem isCubeFreeStream_of_isOverlapFreeInf {α : Type u} {σ : Stream' α}
    (h : List.IsOverlapFreeInf σ) : IsCubeFreeStream σ := by
  intro i w hw heq
  rcases List.exists_cons_of_ne_nil hw with ⟨a, u, rfl⟩
  have htake := congrArg (List.take (2 * u.length + 3)) heq
  have hLHS : (List.infSlice σ.get i (3 * (a :: u).length)).take (2 * u.length + 3) =
      List.infSlice σ.get i (2 * u.length + 3) := by
    rw [List.infSlice_take]
    congr 1
    simp only [List.length_cons]
    omega
  have hdecomp : (a :: u) ++ (a :: u) ++ (a :: u) = ([a] ++ u ++ [a] ++ u ++ [a]) ++ u := by
    simp [List.append_assoc]
  have hlen : ([a] ++ u ++ [a] ++ u ++ [a]).length = 2 * u.length + 3 := by simp; omega
  have hRHS : ((a :: u) ++ (a :: u) ++ (a :: u)).take (2 * u.length + 3) =
      [a] ++ u ++ [a] ++ u ++ [a] := by
    rw [hdecomp, List.take_append_of_le_length (by omega), ← hlen, List.take_length]
  rw [hLHS, hRHS] at htake
  have hfac : List.IsFactorOfInf ([a] ++ u ++ [a] ++ u ++ [a]) σ.get :=
    List.isFactorOfInf_iff.mpr ⟨i, by rw [hlen]; exact htake⟩
  exact h _ hfac (List.isWordOverlap_iff.mpr ⟨a, u, rfl⟩)

/-- The Thue–Morse stream is overlap-free. -/
theorem isOverlapFreeInf_thueMorseStream : List.IsOverlapFreeInf thueMorseStream :=
  List.isOverlapFreeInf_thueMorse

/-- The Thue–Morse stream is cube-free. -/
theorem isCubeFreeStream_thueMorseStream : IsCubeFreeStream thueMorseStream :=
  isCubeFreeStream_of_isOverlapFreeInf isOverlapFreeInf_thueMorseStream

/-- The Thue–Morse stream is not eventually periodic. -/
theorem not_eventually_periodic_thueMorseStream :
    ¬ ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → thueMorseStream.get (n + p) = thueMorseStream.get n :=
  TauCeti.not_eventually_periodic_thueMorse

/-- The Thue–Morse stream is `2`-automatic. -/
theorem isAutomatic_two_thueMorseStream : TauCeti.IsAutomatic 2 (thueMorseStream : ℕ → Bool) :=
  TauCeti.isAutomatic_thueMorse

/-- By Cobham's theorem, the Thue–Morse stream is not `b`-automatic for any base `b ≥ 2`
multiplicatively independent of `2`. -/
theorem not_isAutomatic_thueMorseStream_of_mulIndep {b : ℕ} [NeZero b] (hb : 2 ≤ b)
    (hind : ∀ m n, 0 < m → 0 < n → 2 ^ m ≠ b ^ n) :
    ¬ TauCeti.IsAutomatic b (thueMorseStream : ℕ → Bool) :=
  TauCeti.not_isAutomatic_thueMorse_of_mulIndep hb hind

/-- The Thue–Morse stream is not `b`-automatic for any odd base `b ≥ 3`. -/
theorem not_isAutomatic_thueMorseStream_of_odd {b : ℕ} [NeZero b] (hb : 3 ≤ b) (hodd : Odd b) :
    ¬ TauCeti.IsAutomatic b (thueMorseStream : ℕ → Bool) :=
  TauCeti.not_isAutomatic_thueMorse_of_odd hb hodd

/-- Negative witness: the constant `false` stream is neither overlap-free nor cube-free. -/
theorem not_isOverlapFreeInf_const_false :
    ¬ List.IsOverlapFreeInf (Stream'.const false) ∧ ¬ IsCubeFreeStream (Stream'.const false) :=
  ⟨fun h ↦ h [false, false, false] ⟨0, rfl⟩ ⟨false, [], rfl⟩,
   fun h ↦ h 0 [false] (by simp) rfl⟩

/-- Bundled Thue–Morse theorem combining overlap-freeness, cube-freeness, non-eventual-periodicity,
`2`-automaticity, Cobham base independence for bases multiplicatively independent of `2` (and in
particular all odd bases `b ≥ 3`), the characteristic-`2` algebraic power-series equation (including
over `ZMod 2`), and the negative witness `Stream'.const false`. -/
theorem thueMorseStream_overlapFree_cubeFree :
    List.IsOverlapFreeInf thueMorseStream ∧
    IsCubeFreeStream thueMorseStream ∧
    (¬ ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → thueMorseStream.get (n + p) = thueMorseStream.get n) ∧
    TauCeti.IsAutomatic 2 (thueMorseStream : ℕ → Bool) ∧
    (∀ (b : ℕ) [NeZero b], 2 ≤ b → (∀ m n, 0 < m → 0 < n → 2 ^ m ≠ b ^ n) →
      ¬ TauCeti.IsAutomatic b (thueMorseStream : ℕ → Bool)) ∧
    (∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
      ¬ TauCeti.IsAutomatic b (thueMorseStream : ℕ → Bool)) ∧
    (∀ (R : Type u) [CommRing R], (2 : R) = 0 →
      let f : R⟦X⟧ := PowerSeries.mk (fun n ↦ if thueMorseStream.get n then (1 : R) else 0)
      (1 + PowerSeries.X) ^ 3 * f ^ 2 + (1 + PowerSeries.X) ^ 2 * f + PowerSeries.X = 0) ∧
    ¬ List.IsOverlapFreeInf (Stream'.const false) :=
  ⟨isOverlapFreeInf_thueMorseStream, isCubeFreeStream_thueMorseStream,
    not_eventually_periodic_thueMorseStream, isAutomatic_two_thueMorseStream,
    fun _ _ hb hind ↦ not_isAutomatic_thueMorseStream_of_mulIndep hb hind,
    fun _ _ hb hodd ↦ not_isAutomatic_thueMorseStream_of_odd hb hodd,
    fun _ _ h2 ↦ thueMorseStream_algebraic_char_two h2,
    not_isOverlapFreeInf_const_false.1⟩

end PaperLib.Data.Stream.HadamardShuffle
