module

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Stream.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Stream.Init
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Logic.Relation
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coinductive Stream Calculus, Shuffle Product, and Rational Power Series

This module develops Rutten's coinductive stream calculus on `Stream' α`, including stream
derivatives, coinduction up to equivalence and up to algebraic context, the Cauchy convolution,
shuffle, and Hadamard semiring structures on `Stream' R`, the ring equivalence with
`PowerSeries R`, and the theory of rational streams over a field `K`.

## Main definitions

* `PaperLib.Data.Stream.streamDeriv`, `PaperLib.Data.Stream.streamIterDeriv`,
  `PaperLib.Data.Stream.streamCons`, `PaperLib.Data.Stream.streamUnfold`: coinductive
  stream operations on `Stream' α`.
* `PaperLib.Data.Stream.IsStreamBisim`, `PaperLib.Data.Stream.IsStreamBisimUpToEqv`,
  `PaperLib.Data.Stream.StreamContextClosure`,
  `PaperLib.Data.Stream.IsStreamBisimUpToContext`: bisimulation, bisimulation up to
  equivalence, and bisimulation up to context over a semiring `R`.
* `PaperLib.Data.Stream.streamCauchyConv`, `PaperLib.Data.Stream.streamShuffleMul`,
  `PaperLib.Data.Stream.streamHadamardMul`: Cauchy convolution, shuffle product, and
  Hadamard product on `Stream' R`, with explicit `CommSemiring` / `CommRing` structures and the
  ring equivalence `PaperLib.Data.Stream.streamEquivPowerSeries`.
* `PaperLib.Data.Stream.streamDerivSpan`, `PaperLib.Data.Stream.IsRationalStream`,
  `PaperLib.Data.Stream.EventuallyLinearRecurrence`,
  `PaperLib.Data.Stream.HasRationalGeneratingFunction`: rational streams and their
  equivalent algebraic characterizations over a field `K`.

## Main results

* `PaperLib.Data.Stream.streamUpToContext_bisim_eq`: Rutten's coinduction up to context.
* `PaperLib.Data.Stream.streamShuffleMul_tail`,
  `PaperLib.Data.Stream.streamShuffleMulCommSemiring`: Leibniz derivative law and
  commutative semiring structure for the shuffle product, proved coinductively.
* `PaperLib.Data.Stream.isRationalStream_iff_eventuallyLinearRecurrence` and
  `PaperLib.Data.Stream.isRationalStream_iff_hasRationalGeneratingFunction`: equivalence of
  finite derivative span, eventual linear recurrence, and rational generating function.
* `PaperLib.Data.Stream.isRationalStream_cauchyConv`,
  `PaperLib.Data.Stream.isRationalStream_shuffle_closed`, and
  `PaperLib.Data.Stream.isRationalStream_hadamard_closed`: closure of rational streams
  under Cauchy convolution, shuffle product, and Hadamard product.
* Non-vacuity witnesses: rationality of geometric and Fibonacci streams, and irrationality of
  the triangular-number indicator stream over any field `K`.

All results are proved under standard Lean axioms.
-/

public section

namespace PaperLib.Data.Stream

universe u v

/-! ### Scoped pointwise linear structure on `Stream' R` -/

/-- Scoped pointwise `AddCommMonoid` structure on `Stream' R`, inherited from `ℕ → R`. -/
scoped instance instStreamSeqAddCommMonoid {R : Type u} [AddCommMonoid R] :
    AddCommMonoid (Stream' R) :=
  inferInstanceAs (AddCommMonoid (ℕ → R))

/-- Scoped pointwise `AddCommGroup` structure on `Stream' R`, inherited from `ℕ → R`. -/
scoped instance instStreamSeqAddCommGroup {R : Type u} [AddCommGroup R] :
    AddCommGroup (Stream' R) :=
  inferInstanceAs (AddCommGroup (ℕ → R))

/-- Scoped pointwise `Module R` structure on `Stream' R`, inherited from `ℕ → R`. -/
scoped instance instStreamSeqModule {R : Type u} [Semiring R] :
    Module R (Stream' R) :=
  inferInstanceAs (Module R (ℕ → R))

/-! ### Section 1: Coinductive stream primitives and bisimulation up to equivalence -/

/-- The stream derivative (tail) operator on `Stream' α`. -/
@[expose] def streamDeriv {α : Type u} (s : Stream' α) : Stream' α := Stream'.tail s

theorem streamDeriv_def {α : Type u} (s : Stream' α) :
    streamDeriv s = Stream'.tail s := rfl

@[simp] theorem streamDeriv_apply {α : Type u} (s : Stream' α) (n : ℕ) :
    streamDeriv s n = s (n + 1) := rfl

/-- The `n`-th iterated stream derivative (`Stream'.drop n`). -/
@[expose] def streamIterDeriv {α : Type u} (n : ℕ) (s : Stream' α) : Stream' α :=
  Stream'.drop n s

theorem streamIterDeriv_def {α : Type u} (n : ℕ) (s : Stream' α) :
    streamIterDeriv n s = Stream'.drop n s := rfl

@[simp] theorem streamIterDeriv_apply {α : Type u} (n : ℕ) (s : Stream' α) (k : ℕ) :
    streamIterDeriv n s k = s (k + n) := rfl

@[simp] theorem streamIterDeriv_zero {α : Type u} (s : Stream' α) :
    streamIterDeriv 0 s = s := Stream'.drop_zero

theorem streamIterDeriv_succ {α : Type u} (n : ℕ) (s : Stream' α) :
    streamIterDeriv (n + 1) s = streamIterDeriv n (streamDeriv s) := Stream'.drop_succ n s

theorem streamIterDeriv_add {α : Type u} (m n : ℕ) (s : Stream' α) :
    streamIterDeriv (m + n) s = streamIterDeriv n (streamIterDeriv m s) :=
  (Stream'.drop_drop n m s).symm

/-- Prepend a head element to a stream. -/
@[expose] def streamCons {α : Type u} (a : α) (s : Stream' α) : Stream' α := Stream'.cons a s

theorem streamCons_def {α : Type u} (a : α) (s : Stream' α) :
    streamCons a s = Stream'.cons a s := rfl

@[simp] theorem streamCons_zero {α : Type u} (a : α) (s : Stream' α) :
    streamCons a s 0 = a := rfl

@[simp] theorem streamCons_succ {α : Type u} (a : α) (s : Stream' α) (n : ℕ) :
    streamCons a s (n + 1) = s n := rfl

@[simp] theorem streamCons_head {α : Type u} (a : α) (s : Stream' α) :
    (streamCons a s).head = a := rfl

@[simp] theorem streamCons_tail {α : Type u} (a : α) (s : Stream' α) :
    (streamCons a s).tail = s := Stream'.tail_cons a s

theorem streamCons_head_deriv {α : Type u} (s : Stream' α) :
    streamCons s.head (streamDeriv s) = s := Stream'.eta s

/-- Coinductive stream unfold (coalgebra morphism into the final stream coalgebra). -/
@[expose] def streamUnfold {α : Type u} {β : Type v} (f : α → β) (g : α → α) : α → Stream' β :=
  Stream'.corec f g

theorem streamUnfold_def {α : Type u} {β : Type v} (f : α → β) (g : α → α) :
    streamUnfold f g = Stream'.corec f g := rfl

theorem streamUnfold_eq_cons {α : Type u} {β : Type v} (f : α → β) (g : α → α) (a : α) :
    streamUnfold f g a = streamCons (f a) (streamUnfold f g (g a)) := Stream'.corec_eq f g a

@[simp] theorem streamUnfold_head {α : Type u} {β : Type v} (f : α → β) (g : α → α) (a : α) :
    (streamUnfold f g a).head = f a := by
  rw [streamUnfold_eq_cons, streamCons_head]

@[simp] theorem streamUnfold_tail {α : Type u} {β : Type v} (f : α → β) (g : α → α) (a : α) :
    (streamUnfold f g a).tail = streamUnfold f g (g a) := by
  rw [streamUnfold_eq_cons, streamCons_tail]

/-- A relation `Rel` on `Stream' α` is a stream bisimulation if related streams have equal heads
and related tails. -/
@[expose] def IsStreamBisim {α : Type u} (Rel : Stream' α → Stream' α → Prop) : Prop :=
  ∀ s t, Rel s t → s.head = t.head ∧ Rel s.tail t.tail

theorem isStreamBisim_iff {α : Type u} (Rel : Stream' α → Stream' α → Prop) :
    IsStreamBisim Rel ↔ ∀ s t, Rel s t → s.head = t.head ∧ Rel s.tail t.tail := Iff.rfl

/-- Coinduction principle for streams: any bisimulation is contained in equality. -/
theorem streamBisim_eq {α : Type u} {Rel : Stream' α → Stream' α → Prop}
    (hRel : IsStreamBisim Rel) {s t : Stream' α} (hst : Rel s t) : s = t :=
  Stream'.eq_of_bisim Rel (fun _ _ h => hRel _ _ h) hst

/-- Uniqueness of the coalgebra morphism into the final stream coalgebra `Stream' β`. -/
theorem streamUnfold_unique {α : Type u} {β : Type v} (f : α → β) (g : α → α)
    (h : α → Stream' β) (hhead : ∀ a, (h a).head = f a)
    (htail : ∀ a, (h a).tail = h (g a)) : h = streamUnfold f g := by
  funext a
  refine streamBisim_eq (Rel := fun s t => ∃ x, s = h x ∧ t = streamUnfold f g x) ?_ ⟨a, rfl, rfl⟩
  rintro _ _ ⟨x, rfl, rfl⟩
  exact ⟨by rw [hhead, streamUnfold_head], ⟨g x, htail x, streamUnfold_tail f g x⟩⟩

/-- Bisimulation up to equivalence on `Stream' α`: related streams have equal heads and their
tails lie in the equivalence closure of `Rel`. -/
@[expose] def IsStreamBisimUpToEqv {α : Type u} (Rel : Stream' α → Stream' α → Prop) : Prop :=
  ∀ s t, Rel s t → s.head = t.head ∧ Relation.EqvGen Rel s.tail t.tail

theorem isStreamBisimUpToEqv_iff {α : Type u} (Rel : Stream' α → Stream' α → Prop) :
    IsStreamBisimUpToEqv Rel ↔
      ∀ s t, Rel s t → s.head = t.head ∧ Relation.EqvGen Rel s.tail t.tail := Iff.rfl

/-- The equivalence closure of a bisimulation up to equivalence is a genuine bisimulation. -/
theorem isStreamBisim_eqvGen_of_upToEqv {α : Type u} {Rel : Stream' α → Stream' α → Prop}
    (hRel : IsStreamBisimUpToEqv Rel) : IsStreamBisim (Relation.EqvGen Rel) := by
  intro s t h
  induction h with
  | rel x y hxy => exact hRel x y hxy
  | refl x => exact ⟨rfl, Relation.EqvGen.refl _⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, Relation.EqvGen.symm _ _ ih.2⟩
  | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, Relation.EqvGen.trans _ _ _ ih₁.2 ih₂.2⟩

/-- Coinduction up to equivalence on `Stream' α`. -/
theorem streamUpToEqv_bisim_eq {α : Type u} {Rel : Stream' α → Stream' α → Prop}
    (hRel : IsStreamBisimUpToEqv Rel) {s t : Stream' α} (hst : Rel s t) : s = t :=
  streamBisim_eq (isStreamBisim_eqvGen_of_upToEqv hRel) (Relation.EqvGen.rel s t hst)

/-! ### Section 2: Rutten's stream calculus operations and bisimulation up to context -/

/-- The constant zero stream. -/
@[expose] def streamZero {R : Type u} [Semiring R] : Stream' R := fun _ => 0

theorem streamZero_def {R : Type u} [Semiring R] : (streamZero : Stream' R) = fun _ => 0 := rfl

@[simp] theorem streamZero_apply {R : Type u} [Semiring R] (n : ℕ) :
    (streamZero : Stream' R) n = 0 := rfl

@[simp] theorem streamZero_head {R : Type u} [Semiring R] : (streamZero : Stream' R).head = 0 := rfl

@[simp] theorem streamZero_tail {R : Type u} [Semiring R] :
    (streamZero : Stream' R).tail = streamZero := rfl

/-- The multiplicative unit stream `1 :: 0 :: 0 :: ...` for Cauchy and shuffle products. -/
@[expose] def streamOne {R : Type u} [Semiring R] : Stream' R := Stream'.cons 1 streamZero

theorem streamOne_def {R : Type u} [Semiring R] :
    (streamOne : Stream' R) = Stream'.cons 1 streamZero := rfl

@[simp] theorem streamOne_zero {R : Type u} [Semiring R] : (streamOne : Stream' R) 0 = 1 := rfl

@[simp] theorem streamOne_succ {R : Type u} [Semiring R] (n : ℕ) :
    (streamOne : Stream' R) (n + 1) = 0 := rfl

@[simp] theorem streamOne_head {R : Type u} [Semiring R] : (streamOne : Stream' R).head = 1 := rfl

@[simp] theorem streamOne_tail {R : Type u} [Semiring R] :
    (streamOne : Stream' R).tail = streamZero := Stream'.tail_cons 1 streamZero

/-- The indeterminate stream `X = 0 :: 1 :: 0 :: ...`. -/
@[expose] def streamX {R : Type u} [Semiring R] : Stream' R := Stream'.cons 0 streamOne

theorem streamX_def {R : Type u} [Semiring R] :
    (streamX : Stream' R) = Stream'.cons 0 streamOne := rfl

@[simp] theorem streamX_zero {R : Type u} [Semiring R] : (streamX : Stream' R) 0 = 0 := rfl

@[simp] theorem streamX_one {R : Type u} [Semiring R] : (streamX : Stream' R) 1 = 1 := rfl

@[simp] theorem streamX_add_two {R : Type u} [Semiring R] (n : ℕ) :
    (streamX : Stream' R) (n + 2) = 0 := rfl

@[simp] theorem streamX_head {R : Type u} [Semiring R] : (streamX : Stream' R).head = 0 := rfl

@[simp] theorem streamX_tail {R : Type u} [Semiring R] :
    (streamX : Stream' R).tail = streamOne := Stream'.tail_cons 0 streamOne

/-- The constant all-ones stream `1 :: 1 :: 1 :: ...`, unit for Hadamard multiplication. -/
@[expose] def streamAllOnes {R : Type u} [Semiring R] : Stream' R := fun _ => 1

theorem streamAllOnes_def {R : Type u} [Semiring R] :
    (streamAllOnes : Stream' R) = fun _ => 1 := rfl

@[simp] theorem streamAllOnes_apply {R : Type u} [Semiring R] (n : ℕ) :
    (streamAllOnes : Stream' R) n = 1 := rfl

@[simp] theorem streamAllOnes_head {R : Type u} [Semiring R] :
    (streamAllOnes : Stream' R).head = 1 := rfl

@[simp] theorem streamAllOnes_tail {R : Type u} [Semiring R] :
    (streamAllOnes : Stream' R).tail = streamAllOnes := rfl

/-- Pointwise addition of streams over a semiring. -/
@[expose] def streamAdd {R : Type u} [Semiring R] (s t : Stream' R) : Stream' R :=
  fun n => s n + t n

theorem streamAdd_def {R : Type u} [Semiring R] (s t : Stream' R) :
    streamAdd s t = fun n => s n + t n := rfl

@[simp] theorem streamAdd_apply {R : Type u} [Semiring R] (s t : Stream' R) (n : ℕ) :
    streamAdd s t n = s n + t n := rfl

@[simp] theorem streamAdd_head {R : Type u} [Semiring R] (s t : Stream' R) :
    (streamAdd s t).head = s.head + t.head := rfl

@[simp] theorem streamAdd_tail {R : Type u} [Semiring R] (s t : Stream' R) :
    (streamAdd s t).tail = streamAdd s.tail t.tail := rfl

theorem streamAdd_comm {R : Type u} [Semiring R] (s t : Stream' R) :
    streamAdd s t = streamAdd t s := funext fun n => add_comm (s n) (t n)

theorem streamAdd_assoc {R : Type u} [Semiring R] (s t u : Stream' R) :
    streamAdd (streamAdd s t) u = streamAdd s (streamAdd t u) :=
  funext fun n => add_assoc (s n) (t n) (u n)

@[simp] theorem streamAdd_zero_left {R : Type u} [Semiring R] (s : Stream' R) :
    streamAdd streamZero s = s := funext fun n => zero_add (s n)

@[simp] theorem streamAdd_zero_right {R : Type u} [Semiring R] (s : Stream' R) :
    streamAdd s streamZero = s := funext fun n => add_zero (s n)

/-- Pointwise negation of a stream over a ring. -/
@[expose] def streamNeg {R : Type u} [Ring R] (s : Stream' R) : Stream' R := fun n => -s n

theorem streamNeg_def {R : Type u} [Ring R] (s : Stream' R) :
    streamNeg s = fun n => -s n := rfl

@[simp] theorem streamNeg_apply {R : Type u} [Ring R] (s : Stream' R) (n : ℕ) :
    streamNeg s n = -s n := rfl

@[simp] theorem streamNeg_tail {R : Type u} [Ring R] (s : Stream' R) :
    (streamNeg s).tail = streamNeg s.tail := rfl

/-- Pointwise left scalar multiplication of a stream over a semiring. -/
@[expose] def streamSmul {R : Type u} [Semiring R] (r : R) (s : Stream' R) : Stream' R :=
  fun n => r * s n

theorem streamSmul_def {R : Type u} [Semiring R] (r : R) (s : Stream' R) :
    streamSmul r s = fun n => r * s n := rfl

@[simp] theorem streamSmul_apply {R : Type u} [Semiring R] (r : R) (s : Stream' R) (n : ℕ) :
    streamSmul r s n = r * s n := rfl

@[simp] theorem streamSmul_head {R : Type u} [Semiring R] (r : R) (s : Stream' R) :
    (streamSmul r s).head = r * s.head := rfl

@[simp] theorem streamSmul_tail {R : Type u} [Semiring R] (r : R) (s : Stream' R) :
    (streamSmul r s).tail = streamSmul r s.tail := rfl

/-- Cauchy convolution product of two streams:
`(streamCauchyConv s t) n = ∑ i ∈ Finset.range (n + 1), s i * t (n - i)`. -/
@[expose] def streamCauchyConv {R : Type u} [Semiring R] (s t : Stream' R) : Stream' R :=
  fun n => ∑ i ∈ Finset.range (n + 1), s i * t (n - i)

theorem streamCauchyConv_def {R : Type u} [Semiring R] (s t : Stream' R) :
    streamCauchyConv s t = fun n => ∑ i ∈ Finset.range (n + 1), s i * t (n - i) := rfl

@[simp] theorem streamCauchyConv_apply {R : Type u} [Semiring R] (s t : Stream' R) (n : ℕ) :
    streamCauchyConv s t n = ∑ i ∈ Finset.range (n + 1), s i * t (n - i) := rfl

@[simp] theorem streamCauchyConv_head {R : Type u} [Semiring R] (s t : Stream' R) :
    (streamCauchyConv s t).head = s.head * t.head := by
  change streamCauchyConv s t 0 = s 0 * t 0
  simp [streamCauchyConv]

/-- Rutten's derivative law for Cauchy convolution. -/
theorem streamCauchyConv_tail {R : Type u} [Semiring R] (s t : Stream' R) :
    (streamCauchyConv s t).tail =
      streamAdd (streamCauchyConv s.tail t) (streamSmul s.head t.tail) := by
  funext n
  change ∑ i ∈ Finset.range (n + 2), s i * t (n + 1 - i) =
    (∑ i ∈ Finset.range (n + 1), s (i + 1) * t (n - i)) + s 0 * t (n + 1)
  rw [Finset.sum_range_succ']
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]

/-- Shuffle (Hurwitz) product of two streams:
`(streamShuffleMul s t) n = ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (s k * t (n - k))`. -/
@[expose] def streamShuffleMul {R : Type u} [Semiring R] (s t : Stream' R) : Stream' R :=
  fun n => ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * (s k * t (n - k))

theorem streamShuffleMul_def {R : Type u} [Semiring R] (s t : Stream' R) :
    streamShuffleMul s t =
      fun n => ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * (s k * t (n - k)) := rfl

@[simp] theorem streamShuffleMul_apply {R : Type u} [Semiring R] (s t : Stream' R) (n : ℕ) :
    streamShuffleMul s t n =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * (s k * t (n - k)) := rfl

@[simp] theorem streamShuffleMul_head {R : Type u} [Semiring R] (s t : Stream' R) :
    (streamShuffleMul s t).head = s.head * t.head := by
  change streamShuffleMul s t 0 = s 0 * t 0
  simp [streamShuffleMul]

/-- Leibniz derivative law for the shuffle product, proved via Pascal's identity. -/
theorem streamShuffleMul_tail {R : Type u} [Semiring R] (s t : Stream' R) :
    (streamShuffleMul s t).tail =
      streamAdd (streamShuffleMul s.tail t) (streamShuffleMul s t.tail) := by
  funext n
  change ∑ k ∈ Finset.range (n + 2), (Nat.choose (n + 1) k : R) * (s k * t (n + 1 - k)) =
    (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * (s (k + 1) * t (n - k))) +
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * (s k * t (n - k + 1))
  rw [Finset.sum_range_succ']
  have hpascal :
      ∑ k ∈ Finset.range (n + 1),
          (Nat.choose (n + 1) (k + 1) : R) * (s (k + 1) * t (n + 1 - (k + 1))) =
        (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * (s (k + 1) * t (n - k))) +
          ∑ k ∈ Finset.range (n + 1), (Nat.choose n (k + 1) : R) * (s (k + 1) * t (n - k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add, add_mul]
  rw [hpascal, add_assoc]
  congr 1
  rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
  conv_rhs => rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k < n := Finset.mem_range.mp hk
  have hsub : n - k = n - (k + 1) + 1 := by omega
  rw [hsub]

/-- Hadamard (pointwise) product of two streams. -/
@[expose] def streamHadamardMul {R : Type u} [Semiring R] (s t : Stream' R) : Stream' R :=
  fun n => s n * t n

theorem streamHadamardMul_def {R : Type u} [Semiring R] (s t : Stream' R) :
    streamHadamardMul s t = fun n => s n * t n := rfl

@[simp] theorem streamHadamardMul_apply {R : Type u} [Semiring R] (s t : Stream' R) (n : ℕ) :
    streamHadamardMul s t n = s n * t n := rfl

@[simp] theorem streamHadamardMul_head {R : Type u} [Semiring R] (s t : Stream' R) :
    (streamHadamardMul s t).head = s.head * t.head := rfl

@[simp] theorem streamHadamardMul_tail {R : Type u} [Semiring R] (s t : Stream' R) :
    (streamHadamardMul s t).tail = streamHadamardMul s.tail t.tail := rfl

/-- Algebraic context closure of a binary relation `Rel` on `Stream' R`: the least equivalence
relation containing `Rel` and closed under `streamAdd`, `streamSmul`, `streamCauchyConv`,
`streamShuffleMul`, and `streamHadamardMul`. -/
inductive StreamContextClosure {R : Type u} [Semiring R]
    (Rel : Stream' R → Stream' R → Prop) : Stream' R → Stream' R → Prop
  | base {s t} : Rel s t → StreamContextClosure Rel s t
  | refl (s) : StreamContextClosure Rel s s
  | symm {s t} : StreamContextClosure Rel s t → StreamContextClosure Rel t s
  | trans {s t u} : StreamContextClosure Rel s t → StreamContextClosure Rel t u →
      StreamContextClosure Rel s u
  | add {s₁ s₂ t₁ t₂} : StreamContextClosure Rel s₁ s₂ → StreamContextClosure Rel t₁ t₂ →
      StreamContextClosure Rel (streamAdd s₁ t₁) (streamAdd s₂ t₂)
  | smul (r : R) {s t} : StreamContextClosure Rel s t →
      StreamContextClosure Rel (streamSmul r s) (streamSmul r t)
  | cauchy {s₁ s₂ t₁ t₂} : StreamContextClosure Rel s₁ s₂ → StreamContextClosure Rel t₁ t₂ →
      StreamContextClosure Rel (streamCauchyConv s₁ t₁) (streamCauchyConv s₂ t₂)
  | shuffle {s₁ s₂ t₁ t₂} : StreamContextClosure Rel s₁ s₂ → StreamContextClosure Rel t₁ t₂ →
      StreamContextClosure Rel (streamShuffleMul s₁ t₁) (streamShuffleMul s₂ t₂)
  | hadamard {s₁ s₂ t₁ t₂} : StreamContextClosure Rel s₁ s₂ → StreamContextClosure Rel t₁ t₂ →
      StreamContextClosure Rel (streamHadamardMul s₁ t₁) (streamHadamardMul s₂ t₂)

/-- Rutten's bisimulation up to algebraic context over a semiring `R`. -/
@[expose] def IsStreamBisimUpToContext {R : Type u} [Semiring R]
    (Rel : Stream' R → Stream' R → Prop) : Prop :=
  ∀ s t, Rel s t → s.head = t.head ∧ StreamContextClosure Rel s.tail t.tail

theorem isStreamBisimUpToContext_iff {R : Type u} [Semiring R]
    (Rel : Stream' R → Stream' R → Prop) :
    IsStreamBisimUpToContext Rel ↔
      ∀ s t, Rel s t → s.head = t.head ∧ StreamContextClosure Rel s.tail t.tail := Iff.rfl

/-- The context closure of a bisimulation up to context is a genuine stream bisimulation. -/
theorem isStreamBisim_contextClosure {R : Type u} [Semiring R]
    {Rel : Stream' R → Stream' R → Prop} (hRel : IsStreamBisimUpToContext Rel) :
    IsStreamBisim (StreamContextClosure Rel) := by
  intro s t h
  induction h with
  | base hst => exact hRel _ _ hst
  | refl x => exact ⟨rfl, .refl _⟩
  | symm _ ih => exact ⟨ih.1.symm, .symm ih.2⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, .trans ih₁.2 ih₂.2⟩
  | add _ _ ih₁ ih₂ =>
    exact ⟨by simp only [streamAdd_head, ih₁.1, ih₂.1],
      by simp only [streamAdd_tail]; exact .add ih₁.2 ih₂.2⟩
  | smul r _ ih =>
    exact ⟨by simp only [streamSmul_head, ih.1],
      by simp only [streamSmul_tail]; exact .smul r ih.2⟩
  | cauchy _ h₂ ih₁ ih₂ =>
    refine ⟨by simp only [streamCauchyConv_head, ih₁.1, ih₂.1], ?_⟩
    rw [streamCauchyConv_tail, streamCauchyConv_tail, ih₁.1]
    exact .add (.cauchy ih₁.2 h₂) (.smul _ ih₂.2)
  | shuffle h₁ h₂ ih₁ ih₂ =>
    refine ⟨by simp only [streamShuffleMul_head, ih₁.1, ih₂.1], ?_⟩
    rw [streamShuffleMul_tail, streamShuffleMul_tail]
    exact .add (.shuffle ih₁.2 h₂) (.shuffle h₁ ih₂.2)
  | hadamard _ _ ih₁ ih₂ =>
    exact ⟨by simp only [streamHadamardMul_head, ih₁.1, ih₂.1],
      by simp only [streamHadamardMul_tail]; exact .hadamard ih₁.2 ih₂.2⟩

/-- Rutten's coinduction up to context: any bisimulation up to context is contained in equality. -/
theorem streamUpToContext_bisim_eq {R : Type u} [Semiring R]
    {Rel : Stream' R → Stream' R → Prop} (hRel : IsStreamBisimUpToContext Rel)
    {s t : Stream' R} (hst : Rel s t) : s = t :=
  streamBisim_eq (isStreamBisim_contextClosure hRel) (.base hst)

/-! ### Section 3: Semiring structures and isomorphism with `PowerSeries R` -/

/-- Convert a stream `s : Stream' R` into the formal power series `∑ n, s n * X ^ n`. -/
@[expose] def streamToPowerSeries {R : Type u} (s : Stream' R) : PowerSeries R :=
  PowerSeries.mk s

/-- Convert a formal power series into its stream of coefficients. -/
@[expose] noncomputable def powerSeriesToStream {R : Type u} [Semiring R]
    (f : PowerSeries R) : Stream' R :=
  fun n => PowerSeries.coeff n f

theorem streamToPowerSeries_def {R : Type u} (s : Stream' R) :
    streamToPowerSeries s = PowerSeries.mk s := rfl

theorem powerSeriesToStream_def {R : Type u} [Semiring R] (f : PowerSeries R) :
    powerSeriesToStream f = fun n => PowerSeries.coeff n f := rfl

@[simp] theorem coeff_streamToPowerSeries {R : Type u} [Semiring R] (s : Stream' R) (n : ℕ) :
    PowerSeries.coeff n (streamToPowerSeries s) = s n := PowerSeries.coeff_mk n s

@[simp] theorem powerSeriesToStream_apply {R : Type u} [Semiring R] (f : PowerSeries R) (n : ℕ) :
    powerSeriesToStream f n = PowerSeries.coeff n f := rfl

@[simp] theorem powerSeriesToStream_streamToPowerSeries {R : Type u} [Semiring R] (s : Stream' R) :
    powerSeriesToStream (streamToPowerSeries s) = s :=
  funext fun n => coeff_streamToPowerSeries s n

@[simp] theorem streamToPowerSeries_powerSeriesToStream {R : Type u} [Semiring R]
    (f : PowerSeries R) : streamToPowerSeries (powerSeriesToStream f) = f := by
  ext n; simp

theorem streamToPowerSeries_injective {R : Type u} [Semiring R] :
    Function.Injective (streamToPowerSeries (R := R)) := by
  intro s t h; simpa using congrArg powerSeriesToStream h

@[simp] theorem streamToPowerSeries_zero {R : Type u} [Semiring R] :
    streamToPowerSeries (streamZero : Stream' R) = 0 := by ext n; simp

@[simp] theorem streamToPowerSeries_one {R : Type u} [Semiring R] :
    streamToPowerSeries (streamOne : Stream' R) = 1 := by
  ext n; cases n with | zero => simp | succ k => simp [PowerSeries.coeff_one]

@[simp] theorem streamToPowerSeries_X {R : Type u} [Semiring R] :
    streamToPowerSeries (streamX : Stream' R) = PowerSeries.X := by
  ext n
  match n with
  | 0 => simp
  | 1 => simp
  | k + 2 => simp [PowerSeries.coeff_X]

@[simp] theorem streamToPowerSeries_add {R : Type u} [Semiring R] (s t : Stream' R) :
    streamToPowerSeries (streamAdd s t) = streamToPowerSeries s + streamToPowerSeries t := by
  ext n; simp

@[simp] theorem streamToPowerSeries_neg {R : Type u} [Ring R] (s : Stream' R) :
    streamToPowerSeries (streamNeg s) = -streamToPowerSeries s := by ext n; simp

@[simp] theorem streamToPowerSeries_smul {R : Type u} [Semiring R] (r : R) (s : Stream' R) :
    streamToPowerSeries (streamSmul r s) = PowerSeries.C r * streamToPowerSeries s := by
  ext n; simp

@[simp] theorem streamToPowerSeries_cauchyConv {R : Type u} [Semiring R] (s t : Stream' R) :
    streamToPowerSeries (streamCauchyConv s t) =
      streamToPowerSeries s * streamToPowerSeries t := by
  ext n
  rw [coeff_streamToPowerSeries, streamCauchyConv_apply, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i (streamToPowerSeries s) * PowerSeries.coeff j (streamToPowerSeries t))]
  simp only [coeff_streamToPowerSeries]

/-- Explicit `CommSemiring` structure on `Stream' R` with pointwise addition and Cauchy
convolution as multiplication (not registered as a global instance). -/
@[expose, instance_reducible]
def streamCauchyConvCommSemiring (R : Type u) [CommSemiring R] : CommSemiring (Stream' R) where
  add := streamAdd
  add_assoc := streamAdd_assoc
  zero := streamZero
  zero_add := streamAdd_zero_left
  add_zero := streamAdd_zero_right
  nsmul := nsmulRec
  add_comm := streamAdd_comm
  mul := streamCauchyConv
  left_distrib s t u := streamToPowerSeries_injective (by
    change streamToPowerSeries (streamCauchyConv s (streamAdd t u)) =
      streamToPowerSeries (streamAdd (streamCauchyConv s t) (streamCauchyConv s u))
    simp [mul_add])
  right_distrib s t u := streamToPowerSeries_injective (by
    change streamToPowerSeries (streamCauchyConv (streamAdd s t) u) =
      streamToPowerSeries (streamAdd (streamCauchyConv s u) (streamCauchyConv t u))
    simp [add_mul])
  zero_mul s := streamToPowerSeries_injective (by
    change streamToPowerSeries (streamCauchyConv streamZero s) = streamToPowerSeries streamZero
    simp)
  mul_zero s := streamToPowerSeries_injective (by
    change streamToPowerSeries (streamCauchyConv s streamZero) = streamToPowerSeries streamZero
    simp)
  mul_assoc s t u := streamToPowerSeries_injective (by
    change streamToPowerSeries (streamCauchyConv (streamCauchyConv s t) u) =
      streamToPowerSeries (streamCauchyConv s (streamCauchyConv t u))
    simp [mul_assoc])
  one := streamOne
  one_mul s := streamToPowerSeries_injective (by
    change streamToPowerSeries (streamCauchyConv streamOne s) = streamToPowerSeries s
    simp)
  mul_one s := streamToPowerSeries_injective (by
    change streamToPowerSeries (streamCauchyConv s streamOne) = streamToPowerSeries s
    simp)
  mul_comm s t := streamToPowerSeries_injective (by
    change streamToPowerSeries (streamCauchyConv s t) = streamToPowerSeries (streamCauchyConv t s)
    simp [mul_comm])

/-- Explicit `CommRing` structure on `Stream' R` with pointwise addition and Cauchy convolution
as multiplication (not registered as a global instance). -/
@[expose, instance_reducible]
def streamCauchyConvCommRing (R : Type u) [CommRing R] : CommRing (Stream' R) :=
  { streamCauchyConvCommSemiring R with
    neg := streamNeg
    sub := fun a b => streamAdd a (streamNeg b)
    sub_eq_add_neg := fun _ _ => rfl
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := fun s => streamToPowerSeries_injective (by
      change streamToPowerSeries (streamAdd (streamNeg s) s) = streamToPowerSeries streamZero
      simp) }

/-- Ring equivalence between `(Stream' R, streamAdd, streamCauchyConv)` and `PowerSeries R`. -/
@[expose] noncomputable def streamEquivPowerSeries (R : Type u) [CommSemiring R] :
    @RingEquiv (Stream' R) (PowerSeries R)
      (streamCauchyConvCommSemiring R).toMul _
      (streamCauchyConvCommSemiring R).toAdd _ :=
  @RingEquiv.mk (Stream' R) (PowerSeries R)
    (streamCauchyConvCommSemiring R).toMul _
    (streamCauchyConvCommSemiring R).toAdd _
    { toFun := streamToPowerSeries
      invFun := powerSeriesToStream
      left_inv := powerSeriesToStream_streamToPowerSeries
      right_inv := streamToPowerSeries_powerSeriesToStream }
    streamToPowerSeries_cauchyConv
    streamToPowerSeries_add

@[simp] theorem streamEquivPowerSeries_apply {R : Type u} [CommSemiring R] (s : Stream' R) :
    streamEquivPowerSeries R s = streamToPowerSeries s := rfl

@[simp] theorem streamEquivPowerSeries_symm_apply {R : Type u} [CommSemiring R]
    (f : PowerSeries R) :
    (@RingEquiv.symm (Stream' R) (PowerSeries R)
      (streamCauchyConvCommSemiring R).toMul _
      (streamCauchyConvCommSemiring R).toAdd _ (streamEquivPowerSeries R)) f =
    powerSeriesToStream f := rfl

/-! #### Algebraic laws and semiring structure for the shuffle product -/

@[simp] theorem streamShuffleMul_zero_left {R : Type u} [Semiring R] (s : Stream' R) :
    streamShuffleMul streamZero s = streamZero := by funext n; simp [streamShuffleMul]

@[simp] theorem streamShuffleMul_zero_right {R : Type u} [Semiring R] (s : Stream' R) :
    streamShuffleMul s streamZero = streamZero := by funext n; simp [streamShuffleMul]

theorem streamShuffleMul_add_left {R : Type u} [Semiring R] (s t u : Stream' R) :
    streamShuffleMul (streamAdd s t) u =
      streamAdd (streamShuffleMul s u) (streamShuffleMul t u) := by
  funext n
  simp only [streamShuffleMul_apply, streamAdd_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [add_mul, mul_add]

theorem streamShuffleMul_add_right {R : Type u} [Semiring R] (s t u : Stream' R) :
    streamShuffleMul s (streamAdd t u) =
      streamAdd (streamShuffleMul s t) (streamShuffleMul s u) := by
  funext n
  simp only [streamShuffleMul_apply, streamAdd_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_add, mul_add]

theorem streamShuffleMul_smul_left {R : Type u} [CommSemiring R] (r : R) (s t : Stream' R) :
    streamShuffleMul (streamSmul r s) t = streamSmul r (streamShuffleMul s t) := by
  funext n; simp only [streamShuffleMul_apply, streamSmul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem streamShuffleMul_smul_right {R : Type u} [CommSemiring R] (r : R) (s t : Stream' R) :
    streamShuffleMul s (streamSmul r t) = streamSmul r (streamShuffleMul s t) := by
  funext n; simp only [streamShuffleMul_apply, streamSmul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

@[simp] theorem streamShuffleMul_one_left {R : Type u} [Semiring R] (s : Stream' R) :
    streamShuffleMul streamOne s = s := by
  funext n; rw [streamShuffleMul_apply, Finset.sum_range_succ']; simp

/-- Commutativity of the shuffle product, proved by coinduction up to context. -/
theorem streamShuffleMul_comm {R : Type u} [CommSemiring R] (s t : Stream' R) :
    streamShuffleMul s t = streamShuffleMul t s := by
  refine streamUpToContext_bisim_eq
    (Rel := fun a b => ∃ x y, a = streamShuffleMul x y ∧ b = streamShuffleMul y x)
    ?_ ⟨s, t, rfl, rfl⟩
  rintro _ _ ⟨x, y, rfl, rfl⟩
  refine ⟨by simp [mul_comm], ?_⟩
  rw [streamShuffleMul_tail, streamShuffleMul_tail, streamAdd_comm (streamShuffleMul y.tail x)]
  exact .add (.base ⟨x.tail, y, rfl, rfl⟩) (.base ⟨x, y.tail, rfl, rfl⟩)

@[simp] theorem streamShuffleMul_one_right {R : Type u} [Semiring R] (s : Stream' R) :
    streamShuffleMul s streamOne = s := by
  funext n
  rw [streamShuffleMul_apply, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
    Nat.sub_self, streamOne_zero, mul_one]
  suffices h0 : ∑ x ∈ Finset.range n, (n.choose x : R) * (s x * streamOne (n - x)) = 0 by
    rw [h0, zero_add]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hxn : x < n := Finset.mem_range.mp hx
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hxn)
  rw [hk, streamOne_succ, mul_zero, mul_zero]

/-- Associativity of the shuffle product, proved by coinduction up to context. -/
theorem streamShuffleMul_assoc {R : Type u} [Semiring R] (s t u : Stream' R) :
    streamShuffleMul (streamShuffleMul s t) u = streamShuffleMul s (streamShuffleMul t u) := by
  refine streamUpToContext_bisim_eq
    (Rel := fun a b =>
      ∃ x y z, a = streamShuffleMul (streamShuffleMul x y) z ∧
        b = streamShuffleMul x (streamShuffleMul y z))
    ?_ ⟨s, t, u, rfl, rfl⟩
  rintro _ _ ⟨x, y, z, rfl, rfl⟩
  refine ⟨by simp [mul_assoc], ?_⟩
  rw [streamShuffleMul_tail, streamShuffleMul_tail, streamShuffleMul_tail,
    streamShuffleMul_tail, streamShuffleMul_add_left, streamShuffleMul_add_right, streamAdd_assoc]
  exact .add (.base ⟨x.tail, y, z, rfl, rfl⟩)
    (.add (.base ⟨x, y.tail, z, rfl, rfl⟩) (.base ⟨x, y, z.tail, rfl, rfl⟩))

/-- Explicit `CommSemiring` structure on `Stream' R` with pointwise addition and shuffle product
as multiplication (not registered as a global instance). -/
@[expose, instance_reducible]
def streamShuffleMulCommSemiring (R : Type u) [CommSemiring R] : CommSemiring (Stream' R) where
  add := streamAdd
  add_assoc := streamAdd_assoc
  zero := streamZero
  zero_add := streamAdd_zero_left
  add_zero := streamAdd_zero_right
  nsmul := nsmulRec
  add_comm := streamAdd_comm
  mul := streamShuffleMul
  left_distrib := streamShuffleMul_add_right
  right_distrib := streamShuffleMul_add_left
  zero_mul := streamShuffleMul_zero_left
  mul_zero := streamShuffleMul_zero_right
  mul_assoc := streamShuffleMul_assoc
  one := streamOne
  one_mul := streamShuffleMul_one_left
  mul_one := streamShuffleMul_one_right
  mul_comm := streamShuffleMul_comm

/-! #### Algebraic laws and semiring structure for the Hadamard product -/

theorem streamHadamardMul_comm {R : Type u} [CommSemiring R] (s t : Stream' R) :
    streamHadamardMul s t = streamHadamardMul t s := funext fun n => mul_comm (s n) (t n)

theorem streamHadamardMul_assoc {R : Type u} [Semiring R] (s t u : Stream' R) :
    streamHadamardMul (streamHadamardMul s t) u = streamHadamardMul s (streamHadamardMul t u) :=
  funext fun n => mul_assoc (s n) (t n) (u n)

theorem streamHadamardMul_add_left {R : Type u} [Semiring R] (s t u : Stream' R) :
    streamHadamardMul (streamAdd s t) u =
      streamAdd (streamHadamardMul s u) (streamHadamardMul t u) :=
  funext fun n => add_mul (s n) (t n) (u n)

theorem streamHadamardMul_add_right {R : Type u} [Semiring R] (s t u : Stream' R) :
    streamHadamardMul s (streamAdd t u) =
      streamAdd (streamHadamardMul s t) (streamHadamardMul s u) :=
  funext fun n => mul_add (s n) (t n) (u n)

@[simp] theorem streamHadamardMul_one_left {R : Type u} [Semiring R] (s : Stream' R) :
    streamHadamardMul streamAllOnes s = s := funext fun n => one_mul (s n)

@[simp] theorem streamHadamardMul_one_right {R : Type u} [Semiring R] (s : Stream' R) :
    streamHadamardMul s streamAllOnes = s := funext fun n => mul_one (s n)

@[simp] theorem streamHadamardMul_zero_left {R : Type u} [Semiring R] (s : Stream' R) :
    streamHadamardMul streamZero s = streamZero := funext fun n => zero_mul (s n)

@[simp] theorem streamHadamardMul_zero_right {R : Type u} [Semiring R] (s : Stream' R) :
    streamHadamardMul s streamZero = streamZero := funext fun n => mul_zero (s n)

/-- Explicit `CommSemiring` structure on `Stream' R` with pointwise addition and Hadamard
product as multiplication (not registered as a global instance). -/
@[expose, instance_reducible]
def streamHadamardMulCommSemiring (R : Type u) [CommSemiring R] : CommSemiring (Stream' R) where
  add := streamAdd
  add_assoc := streamAdd_assoc
  zero := streamZero
  zero_add := streamAdd_zero_left
  add_zero := streamAdd_zero_right
  nsmul := nsmulRec
  add_comm := streamAdd_comm
  mul := streamHadamardMul
  left_distrib := streamHadamardMul_add_right
  right_distrib := streamHadamardMul_add_left
  zero_mul := streamHadamardMul_zero_left
  mul_zero := streamHadamardMul_zero_right
  mul_assoc := streamHadamardMul_assoc
  one := streamAllOnes
  one_mul := streamHadamardMul_one_left
  mul_one := streamHadamardMul_one_right
  mul_comm := streamHadamardMul_comm

/-! ### Section 4: Rational streams over a field `K` -/

/-- The `K`-linear span of all iterated stream derivatives `{Stream'.drop n s | n : ℕ}`. -/
@[expose] def streamDerivSpan (K : Type u) [Field K] (s : Stream' K) : Submodule K (Stream' K) :=
  Submodule.span K (Set.range (fun n : ℕ => Stream'.drop n s))

theorem streamDerivSpan_def (K : Type u) [Field K] (s : Stream' K) :
    streamDerivSpan K s = Submodule.span K (Set.range (fun n : ℕ => Stream'.drop n s)) := rfl

theorem drop_mem_streamDerivSpan {K : Type u} [Field K] (s : Stream' K) (n : ℕ) :
    Stream'.drop n s ∈ streamDerivSpan K s := Submodule.subset_span ⟨n, rfl⟩

theorem self_mem_streamDerivSpan {K : Type u} [Field K] (s : Stream' K) :
    s ∈ streamDerivSpan K s := by simpa [Stream'.drop_zero] using drop_mem_streamDerivSpan s 0

/-- A stream `s : Stream' K` over a field `K` is rational if its iterated derivatives span a
finite-dimensional `K`-vector space. -/
@[expose] def IsRationalStream {K : Type u} [Field K] (s : Stream' K) : Prop :=
  Module.Finite K (streamDerivSpan K s)

theorem isRationalStream_iff {K : Type u} [Field K] (s : Stream' K) :
    IsRationalStream s ↔ Module.Finite K (streamDerivSpan K s) := Iff.rfl

/-- A stream `s : Stream' K` satisfies an eventual linear recurrence if some shifted tail
`Stream'.drop N s` is a solution of a `LinearRecurrence K`. -/
@[expose] def EventuallyLinearRecurrence {K : Type u} [Field K] (s : Stream' K) : Prop :=
  ∃ (N : ℕ) (E : LinearRecurrence K), E.IsSolution (Stream'.drop N s)

theorem eventuallyLinearRecurrence_iff {K : Type u} [Field K] (s : Stream' K) :
    EventuallyLinearRecurrence s ↔
      ∃ (N : ℕ) (E : LinearRecurrence K), E.IsSolution (Stream'.drop N s) := Iff.rfl

/-- A stream `s : Stream' K` has a rational generating function if there exist polynomials
`P Q : Polynomial K` with `Q.coeff 0 = 1` such that `streamToPowerSeries s * Q = P`. -/
@[expose] def HasRationalGeneratingFunction {K : Type u} [Field K] (s : Stream' K) : Prop :=
  ∃ (P Q : Polynomial K), Q.coeff 0 = 1 ∧
    streamToPowerSeries s * (Q : PowerSeries K) = (P : PowerSeries K)

theorem hasRationalGeneratingFunction_iff {K : Type u} [Field K] (s : Stream' K) :
    HasRationalGeneratingFunction s ↔
      ∃ (P Q : Polynomial K), Q.coeff 0 = 1 ∧
        streamToPowerSeries s * (Q : PowerSeries K) = (P : PowerSeries K) := Iff.rfl

/-- Equivalent formulation of `HasRationalGeneratingFunction` using formal power series
inversion `Q⁻¹`. -/
theorem hasRationalGeneratingFunction_iff_inv {K : Type u} [Field K] (s : Stream' K) :
    HasRationalGeneratingFunction s ↔
      ∃ (P Q : Polynomial K), Q.coeff 0 = 1 ∧
        streamToPowerSeries s = (P : PowerSeries K) * (Q : PowerSeries K)⁻¹ := by
  constructor <;> rintro ⟨P, Q, hQ0, hEq⟩
  · refine ⟨P, Q, hQ0, (PowerSeries.eq_mul_inv_iff_mul_eq ?_).mpr hEq⟩
    rw [Polynomial.constantCoeff_coe, hQ0]; exact one_ne_zero
  · refine ⟨P, Q, hQ0, (PowerSeries.eq_mul_inv_iff_mul_eq ?_).mp hEq⟩
    rw [Polynomial.constantCoeff_coe, hQ0]; exact one_ne_zero

/-! #### Shift-invariance criterion and equivalence with eventual linear recurrence -/

private theorem tail_mem_streamDerivSpan {K : Type u} [Field K] {s u : Stream' K}
    (hu : u ∈ streamDerivSpan K s) : u.tail ∈ streamDerivSpan K s := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨n, rfl⟩
    rw [Stream'.tail_drop']
    exact drop_mem_streamDerivSpan s (n + 1)
  · exact Submodule.zero_mem _
  · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; exact Submodule.smul_mem _ c hx

/-- Any stream lying in a finite-dimensional `Stream'.tail`-invariant subspace of `Stream' K`
is rational. -/
theorem isRationalStream_of_mem_finite_shiftInvariant {K : Type u} [Field K]
    (W : Submodule K (Stream' K)) [Module.Finite K W]
    (hW : ∀ u ∈ W, u.tail ∈ W) {s : Stream' K} (hs : s ∈ W) : IsRationalStream s := by
  have hle : streamDerivSpan K s ≤ W := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n, rfl⟩
    induction n with
    | zero => simpa [Stream'.drop_zero] using hs
    | succ k ih =>
      have hk : (Stream'.drop k s).tail ∈ W := hW _ ih
      simpa [Stream'.tail_drop'] using hk
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private theorem isRationalStream_to_eventuallyLinearRecurrence {K : Type u} [Field K]
    {s : Stream' K} (hs : IsRationalStream s) : EventuallyLinearRecurrence s := by
  classical
  have _ : Module.Finite K (streamDerivSpan K s) := hs
  let m := Module.finrank K (streamDerivSpan K s)
  let v : Fin (m + 1) → streamDerivSpan K s :=
    fun i => ⟨Stream'.drop (i : ℕ) s, drop_mem_streamDerivSpan s i⟩
  have hdep : ¬ LinearIndependent K v := fun hli => by
    have hcard := hli.fintype_card_le_finrank
    simp [m] at hcard
  rw [Fintype.not_linearIndependent_iff] at hdep
  rcases hdep with ⟨c, hsum, i₀, hi₀⟩
  let nz : Finset (Fin (m + 1)) := Finset.univ.filter fun i => c i ≠ 0
  have hnz : nz.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  let k : Fin (m + 1) := nz.max' hnz
  have hk_ne : c k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem nz hnz)).2
  have hk_max : ∀ i : Fin (m + 1), k < i → c i = 0 := fun i hi => by
    by_contra hci
    exact not_lt.mpr (Finset.le_max' nz i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩)) hi
  let cNat : ℕ → K := fun i => if h : i < m + 1 then c ⟨i, h⟩ else 0
  have hsum_val : ∀ n : ℕ, ∑ i ∈ Finset.range (m + 1), cNat i * s (n + i) = 0 := by
    intro n
    have hv : ((∑ i : Fin (m + 1), c i • v i : streamDerivSpan K s) : Stream' K) = 0 := by
      rw [hsum]; rfl
    have hfn : (∑ i : Fin (m + 1), c i • (v i : Stream' K)) n = 0 := by
      have h1 := congrFun hv n
      have h2 : (↑(∑ i : Fin (m + 1), c i • v i) : Stream' K) =
          ∑ i : Fin (m + 1), c i • (v i : Stream' K) := Submodule.coe_sum _ _ _
      rw [h2] at h1
      exact h1
    have hfin : ∑ i : Fin (m + 1), c i * s (n + (i : ℕ)) = 0 := by
      have happly : (∑ i : Fin (m + 1), c i • (v i : Stream' K)) n =
          ∑ i : Fin (m + 1), (c i • (v i : Stream' K)) n :=
        @Finset.sum_apply (Fin (m + 1)) ℕ (fun _ => K) _ n Finset.univ
          (fun i => c i • (v i : Stream' K))
      rw [← hfn, happly]
      refine Finset.sum_congr rfl fun i _ => ?_
      change c i * (v i : Stream' K) n = c i * s (n + (i : ℕ))
      rfl
    rw [← hfin, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i < m + 1 := Finset.mem_range.mp hi
    change cNat i * s (n + i) = (if h : i < m + 1 then c ⟨i, h⟩ * s (n + i) else 0)
    rw [dite_eq_left him, show cNat i = c ⟨i, him⟩ from dite_eq_left him]
  refine ⟨0, ⟨(k : ℕ), fun j => -(c k)⁻¹ * c ⟨(j : ℕ), lt_trans j.isLt k.isLt⟩⟩, ?_⟩
  intro n
  simp only [Stream'.drop_zero]
  have hzero := hsum_val n
  have htrunc :
      ∑ i ∈ Finset.range (m + 1), cNat i * s (n + i) =
        ∑ i ∈ Finset.range ((k : ℕ) + 1), cNat i * s (n + i) := by
    symm
    refine Finset.sum_subset (Finset.range_mono k.isLt) fun i hi hik => ?_
    have him : i < m + 1 := Finset.mem_range.mp hi
    have hki : k < ⟨i, him⟩ := by
      change (k : ℕ) < i
      have : ¬ i < (k : ℕ) + 1 := fun h => hik (Finset.mem_range.mpr h)
      omega
    simp [cNat, hk_max ⟨i, him⟩ hki]
  rw [htrunc, Finset.sum_range_succ] at hzero
  have hcNat_k : cNat (k : ℕ) = c k := dite_eq_left k.isLt
  rw [hcNat_k] at hzero
  have hck := eq_neg_of_add_eq_zero_right hzero
  calc
    s (n + (k : ℕ)) = (c k)⁻¹ * (c k * s (n + (k : ℕ))) := by
      rw [← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul]
    _ = (c k)⁻¹ * -(∑ i ∈ Finset.range (k : ℕ), cNat i * s (n + i)) := by rw [hck]
    _ = ∑ i ∈ Finset.range (k : ℕ), (-(c k)⁻¹ * cNat i) * s (n + i) := by
      rw [mul_neg, ← neg_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    _ = ∑ j : Fin (k : ℕ), (-(c k)⁻¹ * c ⟨(j : ℕ), lt_trans j.isLt k.isLt⟩) * s (n + (j : ℕ)) := by
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < (k : ℕ) := Finset.mem_range.mp hj
      have hjm : j < m + 1 := lt_trans hjk k.isLt
      rw [dite_eq_left hjk]
      congr 2
      exact dite_eq_left hjm

private theorem eventuallyLinearRecurrence_to_isRationalStream {K : Type u} [Field K]
    {s : Stream' K} (h : EventuallyLinearRecurrence s) : IsRationalStream s := by
  rcases h with ⟨N, E, hSol⟩
  let S : Set (Stream' K) := (fun k => Stream'.drop k s) '' (Finset.range (N + E.order) : Set ℕ)
  let W : Submodule K (Stream' K) := Submodule.span K S
  have hWfin : Module.Finite K W :=
    Module.Finite.span_of_finite K ((Finset.finite_toSet _).image _)
  have hdrop_mem : ∀ n : ℕ, Stream'.drop n s ∈ W := fun n => by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hlt : n < N + E.order
      · exact Submodule.subset_span ⟨n, Finset.mem_range.mpr hlt, rfl⟩
      · have _hge : N + E.order ≤ n := not_lt.mp hlt
        let m := n - (N + E.order)
        have heq : Stream'.drop n s =
            ∑ i : Fin E.order, E.coeffs i • Stream'.drop (N + m + (i : ℕ)) s := by
          funext j
          have hsol' := hSol (j + m)
          have hlhs : Stream'.drop n s j = (Stream'.drop N s) (j + m + E.order) := by
            change s (j + n) = s (j + m + E.order + N); congr 1; omega
          have happly : (∑ i : Fin E.order, E.coeffs i • Stream'.drop (N + m + (i : ℕ)) s) j =
              ∑ i : Fin E.order, (E.coeffs i • Stream'.drop (N + m + (i : ℕ)) s) j :=
            @Finset.sum_apply (Fin E.order) ℕ (fun _ => K) _ j Finset.univ
              (fun i => E.coeffs i • Stream'.drop (N + m + (i : ℕ)) s)
          rw [hlhs, hsol', happly]
          refine Finset.sum_congr rfl fun i _ => ?_
          change E.coeffs i * Stream'.drop N s (j + m + (i : ℕ)) =
            E.coeffs i * Stream'.drop (N + m + (i : ℕ)) s j
          have hidx : Stream'.drop N s (j + m + (i : ℕ)) = Stream'.drop (N + m + (i : ℕ)) s j := by
            change s (j + m + (i : ℕ) + N) = s (j + (N + m + (i : ℕ))); congr 1; omega
          rw [hidx]
        rw [heq]
        refine Submodule.sum_mem W fun i _ =>
          Submodule.smul_mem W (E.coeffs i) (ih (N + m + (i : ℕ)) (by have := i.isLt; omega))
  have hle : streamDerivSpan K s ≤ W :=
    Submodule.span_le.mpr (by rintro _ ⟨n, rfl⟩; exact hdrop_mem n)
  exact Module.Finite.of_fg ((Module.Finite.iff_fg.mp hWfin).of_le hle)

/-- A stream over a field `K` is rational if and only if it satisfies an eventual linear
recurrence. -/
theorem isRationalStream_iff_eventuallyLinearRecurrence {K : Type u} [Field K] (s : Stream' K) :
    IsRationalStream s ↔ EventuallyLinearRecurrence s :=
  ⟨isRationalStream_to_eventuallyLinearRecurrence, eventuallyLinearRecurrence_to_isRationalStream⟩

/-! #### Equivalence with rational generating functions -/

private theorem eventuallyLinearRecurrence_to_hasRationalGF {K : Type u} [Field K]
    {s : Stream' K} (h : EventuallyLinearRecurrence s) : HasRationalGeneratingFunction s := by
  rcases h with ⟨N, E, hSol⟩
  let d := E.order
  let Q : Polynomial K := 1 - ∑ i : Fin d, Polynomial.monomial (d - (i : ℕ)) (E.coeffs i)
  have hQ0 : Q.coeff 0 = 1 := by
    simp only [Q, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_one_zero,
      Polynomial.finsetSum_coeff]
    have hsum0 : ∑ i : Fin d, (Polynomial.monomial (d - (i : ℕ)) (E.coeffs i)).coeff 0 = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]
      exact fun h0 => absurd h0 (Nat.sub_ne_zero_of_lt i.isLt)
    rw [hsum0, sub_zero]
  let f : PowerSeries K := streamToPowerSeries s * (Q : PowerSeries K)
  have hf_zero : ∀ n, N + d ≤ n → PowerSeries.coeff n f = 0 := by
    intro n hn
    have hQcoe : (Q : PowerSeries K) =
        1 - ∑ i : Fin d, PowerSeries.monomial (d - (i : ℕ)) (E.coeffs i) := by
      have hmap := map_sum (Polynomial.coeToPowerSeries.ringHom (R := K))
        (fun i : Fin d => Polynomial.monomial (d - (i : ℕ)) (E.coeffs i)) Finset.univ
      simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial] at hmap
      change ((1 - ∑ i : Fin d, Polynomial.monomial (d - (i : ℕ)) (E.coeffs i) :
        Polynomial K) : PowerSeries K) = _
      rw [Polynomial.coe_sub, Polynomial.coe_one, hmap]
    have hf_eq : f = streamToPowerSeries s -
        ∑ i : Fin d, streamToPowerSeries s * PowerSeries.monomial (d - (i : ℕ)) (E.coeffs i) := by
      simp only [f, hQcoe, mul_sub, mul_one, Finset.mul_sum]
    rw [hf_eq, map_sub, map_sum, coeff_streamToPowerSeries]
    let m := n - d - N
    have hnm : n = m + d + N := by omega
    have hterm : ∀ i : Fin d, PowerSeries.coeff n
        (streamToPowerSeries s * PowerSeries.monomial (d - (i : ℕ)) (E.coeffs i)) =
        E.coeffs i * s (m + (i : ℕ) + N) := fun i => by
      have hmon : PowerSeries.monomial (d - (i : ℕ)) (E.coeffs i) =
          PowerSeries.C (E.coeffs i) * PowerSeries.X ^ (d - (i : ℕ)) := by
        ext k; rw [PowerSeries.coeff_monomial, PowerSeries.coeff_C_mul_X_pow]
      rw [hmon, mul_comm (PowerSeries.C (E.coeffs i)), ← mul_assoc, PowerSeries.coeff_mul_C,
        PowerSeries.coeff_mul_X_pow', ite_eq_left (by omega : d - (i : ℕ) ≤ n),
        coeff_streamToPowerSeries, mul_comm]
      congr 2; omega
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    have hsol_m := hSol m
    change s (m + d + N) = ∑ i : Fin d, E.coeffs i * s (m + (i : ℕ) + N) at hsol_m
    rw [hnm, hsol_m, sub_self]
  let P : Polynomial K := ∑ k ∈ Finset.range (N + d), Polynomial.monomial k (PowerSeries.coeff k f)
  refine ⟨P, Q, hQ0, ?_⟩
  ext n; rw [Polynomial.coeff_coe]; simp only [P, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hlt : n < N + d
  · rw [Finset.sum_eq_single n]
    · simp [f]
    · intro k _ hkn; exact ite_eq_right hkn
    · intro hn'; exact absurd (Finset.mem_range.mpr hlt) hn'
  · rw [hf_zero n (not_lt.mp hlt)]
    exact (Finset.sum_eq_zero fun k hk => ite_eq_right
      (ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hk) (not_lt.mp hlt)))).symm

private theorem hasRationalGF_to_eventuallyLinearRecurrence {K : Type u} [Field K]
    {s : Stream' K} (h : HasRationalGeneratingFunction s) : EventuallyLinearRecurrence s := by
  rcases h with ⟨P, Q, hQ0, hEq⟩
  let d := Q.natDegree; let N := P.natDegree + 1
  refine ⟨N, ⟨d, fun i => -Q.coeff (d - (i : ℕ))⟩, fun m => ?_⟩
  let n := m + d + N
  have hP0 : P.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hcoeff0 : PowerSeries.coeff n (streamToPowerSeries s * (Q : PowerSeries K)) = 0 := by
    rw [hEq, Polynomial.coeff_coe, hP0]
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
    PowerSeries.coeff a (streamToPowerSeries s) *
      PowerSeries.coeff b (Q : PowerSeries K))] at hcoeff0
  simp only [coeff_streamToPowerSeries, Polynomial.coeff_coe] at hcoeff0
  have hrefl : ∑ k ∈ Finset.range (n + 1), s k * Q.coeff (n - k) =
      ∑ k ∈ Finset.range (n + 1), s (n - k) * Q.coeff k := by
    rw [← Finset.sum_range_reflect (fun k => s k * Q.coeff (n - k)) (n + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self hkn]
  have htrunc : ∑ k ∈ Finset.range (n + 1), s (n - k) * Q.coeff k =
      ∑ k ∈ Finset.range (d + 1), s (n - k) * Q.coeff k := by
    symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hkd => ?_
    have hgt : Q.natDegree < k := by
      have : ¬ k < d + 1 := fun h => hkd (Finset.mem_range.mpr h); omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
  rw [hrefl, htrunc, Finset.sum_range_succ', hQ0, mul_one, Nat.sub_zero] at hcoeff0
  have hsn : s n = -(∑ k ∈ Finset.range d, s (n - (k + 1)) * Q.coeff (k + 1)) :=
    eq_neg_of_add_eq_zero_right hcoeff0
  have hsn' : s n = ∑ k ∈ Finset.range d, (-Q.coeff (k + 1)) * s (n - (k + 1)) := by
    rw [hsn, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  change s (m + d + N) = ∑ i : Fin d, (-Q.coeff (d - (i : ℕ))) * s (m + (i : ℕ) + N)
  rw [hsn', ← Finset.sum_range_reflect (fun k => (-Q.coeff (k + 1)) * s (n - (k + 1))) d,
    Fin.sum_univ_eq_sum_range (fun j => (-Q.coeff (d - j)) * s (m + j + N)) d]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjd : j < d := Finset.mem_range.mp hj
  rw [show d - 1 - j + 1 = d - j by omega, show n - (d - j) = m + j + N by omega]

/-- A stream over a field `K` is rational if and only if its generating power series is a
rational function `P / Q` with `Q(0) = 1`. -/
theorem isRationalStream_iff_hasRationalGeneratingFunction {K : Type u} [Field K] (s : Stream' K) :
    IsRationalStream s ↔ HasRationalGeneratingFunction s :=
  (isRationalStream_iff_eventuallyLinearRecurrence s).trans
    ⟨eventuallyLinearRecurrence_to_hasRationalGF, hasRationalGF_to_eventuallyLinearRecurrence⟩

/-! #### Closure properties of rational streams -/

private theorem isRationalStream_of_mem_fg_shiftInvariant {K : Type u} [Field K]
    (W : Submodule K (Stream' K)) (hWfin : Module.Finite K W)
    (hW : ∀ u ∈ W, u.tail ∈ W) {s : Stream' K} (hs : s ∈ W) : IsRationalStream s :=
  @isRationalStream_of_mem_finite_shiftInvariant K _ W hWfin hW s hs

/-- Rational streams are closed under pointwise addition. -/
theorem isRationalStream_add {K : Type u} [Field K] {s t : Stream' K}
    (hs : IsRationalStream s) (ht : IsRationalStream t) : IsRationalStream (streamAdd s t) := by
  let W : Submodule K (Stream' K) := streamDerivSpan K s ⊔ streamDerivSpan K t
  have hWfin : Module.Finite K W :=
    Module.Finite.of_fg ((Module.Finite.iff_fg.mp hs).sup (Module.Finite.iff_fg.mp ht))
  refine isRationalStream_of_mem_fg_shiftInvariant W hWfin (fun u hu => ?_) ?_
  · rcases Submodule.mem_sup.mp hu with ⟨x, hx, y, hy, rfl⟩
    exact Submodule.add_mem _ (Submodule.mem_sup_left (tail_mem_streamDerivSpan hx))
      (Submodule.mem_sup_right (tail_mem_streamDerivSpan hy))
  · exact Submodule.add_mem _ (Submodule.mem_sup_left (self_mem_streamDerivSpan s))
      (Submodule.mem_sup_right (self_mem_streamDerivSpan t))

/-- Rational streams are closed under scalar multiplication. -/
theorem isRationalStream_smul {K : Type u} [Field K] (r : K) {s : Stream' K}
    (hs : IsRationalStream s) : IsRationalStream (streamSmul r s) :=
  isRationalStream_of_mem_fg_shiftInvariant (streamDerivSpan K s) hs
    (fun _ hu => tail_mem_streamDerivSpan hu) (Submodule.smul_mem _ r (self_mem_streamDerivSpan s))

/-- Rational streams are closed under negation. -/
theorem isRationalStream_neg {K : Type u} [Field K] {s : Stream' K}
    (hs : IsRationalStream s) : IsRationalStream (streamNeg s) := by
  have heq : streamNeg s = streamSmul (-1 : K) s := funext fun n => by simp [streamNeg, streamSmul]
  rw [heq]; exact isRationalStream_smul (-1 : K) hs

private theorem bilinear_mem_span_image2 {K : Type u} [Field K]
    (op : Stream' K → Stream' K → Stream' K)
    (haddL : ∀ x y z, op (x + y) z = op x z + op y z)
    (haddR : ∀ x y z, op x (y + z) = op x y + op x z)
    (hsmulL : ∀ (c : K) x y, op (c • x) y = c • op x y)
    (hsmulR : ∀ (c : K) x y, op x (c • y) = c • op x y)
    (hzeroL : ∀ y, op 0 y = 0) (hzeroR : ∀ x, op x 0 = 0)
    {S T : Set (Stream' K)} {u v : Stream' K}
    (hu : u ∈ Submodule.span K S) (hv : v ∈ Submodule.span K T) :
    op u v ∈ Submodule.span K (Set.image2 op S T) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · intro a ha; refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · intro b hb; exact Submodule.subset_span ⟨a, ha, b, hb, rfl⟩
    · rw [hzeroR]; exact Submodule.zero_mem _
    · intro y₁ y₂ _ _ hy₁ hy₂; rw [haddR]; exact Submodule.add_mem _ hy₁ hy₂
    · intro c y _ hy; rw [hsmulR]; exact Submodule.smul_mem _ c hy
  · rw [hzeroL]; exact Submodule.zero_mem _
  · intro x₁ x₂ _ _ hx₁ hx₂; rw [haddL]; exact Submodule.add_mem _ hx₁ hx₂
  · intro c x _ hx; rw [hsmulL]; exact Submodule.smul_mem _ c hx

private theorem isRationalStream_bilinear_span {K : Type u} [Field K]
    (op : Stream' K → Stream' K → Stream' K)
    (haddL : ∀ x y z, op (x + y) z = op x z + op y z)
    (haddR : ∀ x y z, op x (y + z) = op x y + op x z)
    (hsmulL : ∀ (c : K) x y, op (c • x) y = c • op x y)
    (hsmulR : ∀ (c : K) x y, op x (c • y) = c • op x y)
    (hzeroL : ∀ y, op 0 y = 0) (hzeroR : ∀ x, op x 0 = 0)
    {s t : Stream' K} (hs : IsRationalStream s) (ht : IsRationalStream t)
    (W_extra : Submodule K (Stream' K)) (hW_extra_fin : Module.Finite K W_extra)
    (hW_extra_tail : ∀ u ∈ W_extra, u.tail ∈ W_extra)
    (htail : ∀ a ∈ streamDerivSpan K s, ∀ b ∈ streamDerivSpan K t, ∀ W : Submodule K (Stream' K),
      (∀ u ∈ streamDerivSpan K s, ∀ v ∈ streamDerivSpan K t, op u v ∈ W) →
      (∀ x ∈ W_extra, x ∈ W) → (op a b).tail ∈ W) :
    IsRationalStream (op s t) := by
  rcases Submodule.fg_def.mp (Module.Finite.iff_fg.mp hs) with ⟨S, hSfin, hS⟩
  rcases Submodule.fg_def.mp (Module.Finite.iff_fg.mp ht) with ⟨T, hTfin, hT⟩
  let B : Submodule K (Stream' K) := Submodule.span K (Set.image2 op S T)
  let W : Submodule K (Stream' K) := B ⊔ W_extra
  have hWfin : Module.Finite K W :=
    Module.Finite.of_fg ((Submodule.fg_span (hSfin.image2 op hTfin)).sup
      (Module.Finite.iff_fg.mp hW_extra_fin))
  have hbil : ∀ u ∈ streamDerivSpan K s, ∀ v ∈ streamDerivSpan K t, op u v ∈ W := by
    intro u hu v hv; rw [← hS] at hu; rw [← hT] at hv
    exact Submodule.mem_sup_left
      (bilinear_mem_span_image2 op haddL haddR hsmulL hsmulR hzeroL hzeroR hu hv)
  refine isRationalStream_of_mem_fg_shiftInvariant W hWfin (fun u hu => ?_)
    (hbil s (self_mem_streamDerivSpan s) t (self_mem_streamDerivSpan t))
  rcases Submodule.mem_sup.mp hu with ⟨b, hb, y, hy, rfl⟩
  refine Submodule.add_mem W ?_ (Submodule.mem_sup_right (hW_extra_tail y hy))
  refine Submodule.span_induction ?_ (Submodule.zero_mem W)
    (fun _ _ _ _ hx₁ hx₂ => Submodule.add_mem W hx₁ hx₂)
    (fun c _ _ hx => Submodule.smul_mem W c hx) hb
  rintro _ ⟨a, ha, b, hb', rfl⟩
  exact htail a (by rw [← hS]; exact Submodule.subset_span ha)
    b (by rw [← hT]; exact Submodule.subset_span hb') W hbil
    (fun _ hx => Submodule.mem_sup_right hx)

/-- Rational streams are closed under Cauchy convolution. -/
theorem isRationalStream_cauchyConv {K : Type u} [Field K] {s t : Stream' K}
    (hs : IsRationalStream s) (ht : IsRationalStream t) :
    IsRationalStream (streamCauchyConv s t) := by
  refine isRationalStream_bilinear_span streamCauchyConv
    (fun x y z => streamToPowerSeries_injective (by
      change streamToPowerSeries (streamCauchyConv (streamAdd x y) z) =
        streamToPowerSeries (streamAdd (streamCauchyConv x z) (streamCauchyConv y z))
      simp [add_mul]))
    (fun x y z => streamToPowerSeries_injective (by
      change streamToPowerSeries (streamCauchyConv x (streamAdd y z)) =
        streamToPowerSeries (streamAdd (streamCauchyConv x y) (streamCauchyConv x z))
      simp [mul_add]))
    (fun c x y => streamToPowerSeries_injective (by
      have h1 : streamToPowerSeries (c • x) = PowerSeries.C c * streamToPowerSeries x :=
        streamToPowerSeries_smul c x
      have h2 : streamToPowerSeries (c • streamCauchyConv x y) =
          PowerSeries.C c * streamToPowerSeries (streamCauchyConv x y) :=
            streamToPowerSeries_smul c _
      rw [streamToPowerSeries_cauchyConv, h1, h2, streamToPowerSeries_cauchyConv, mul_assoc]))
    (fun c x y => streamToPowerSeries_injective (by
      have h1 : streamToPowerSeries (c • y) = PowerSeries.C c * streamToPowerSeries y :=
        streamToPowerSeries_smul c y
      have h2 : streamToPowerSeries (c • streamCauchyConv x y) =
          PowerSeries.C c * streamToPowerSeries (streamCauchyConv x y) :=
            streamToPowerSeries_smul c _
      rw [streamToPowerSeries_cauchyConv, h1, h2, streamToPowerSeries_cauchyConv]; ring))
    (fun y => streamToPowerSeries_injective (by
      change streamToPowerSeries (streamCauchyConv streamZero y) =
        streamToPowerSeries streamZero; simp))
    (fun x => streamToPowerSeries_injective (by
      change streamToPowerSeries (streamCauchyConv x streamZero) =
        streamToPowerSeries streamZero; simp))
    hs ht (streamDerivSpan K t) ht (fun _ hy => tail_mem_streamDerivSpan hy) ?_
  intro a ha b hb W hbil hW
  rw [streamCauchyConv_tail]
  exact Submodule.add_mem W (hbil _ (tail_mem_streamDerivSpan ha) _ hb)
    (hW _ (Submodule.smul_mem _ a.head (tail_mem_streamDerivSpan hb)))

/-- Rational streams are closed under the shuffle product. -/
theorem isRationalStream_shuffle_closed {K : Type u} [Field K] {s t : Stream' K}
    (hs : IsRationalStream s) (ht : IsRationalStream t) :
    IsRationalStream (streamShuffleMul s t) := by
  refine isRationalStream_bilinear_span streamShuffleMul streamShuffleMul_add_left
    streamShuffleMul_add_right streamShuffleMul_smul_left streamShuffleMul_smul_right
    streamShuffleMul_zero_left streamShuffleMul_zero_right hs ht ⊥ inferInstance
    (fun _ hx => (Submodule.mem_bot K).mp hx ▸ Submodule.zero_mem _) ?_
  intro a ha b hb W hbil _
  rw [streamShuffleMul_tail]
  exact Submodule.add_mem W (hbil _ (tail_mem_streamDerivSpan ha) _ hb)
    (hbil _ ha _ (tail_mem_streamDerivSpan hb))

/-- Rational streams are closed under the Hadamard (pointwise) product. -/
theorem isRationalStream_hadamard_closed {K : Type u} [Field K] {s t : Stream' K}
    (hs : IsRationalStream s) (ht : IsRationalStream t) :
    IsRationalStream (streamHadamardMul s t) := by
  refine isRationalStream_bilinear_span streamHadamardMul streamHadamardMul_add_left
    streamHadamardMul_add_right
    (fun c x y => funext fun n => by change (c * x n) * y n = c * (x n * y n); rw [mul_assoc])
    (fun c x y => funext fun n => by change x n * (c * y n) = c * (x n * y n); ring)
    streamHadamardMul_zero_left streamHadamardMul_zero_right hs ht ⊥ inferInstance
    (fun _ hx => (Submodule.mem_bot K).mp hx ▸ Submodule.zero_mem _) ?_
  intro a ha b hb W hbil _
  rw [streamHadamardMul_tail]
  exact hbil _ (tail_mem_streamDerivSpan ha) _ (tail_mem_streamDerivSpan hb)

/-! ### Section 5: Concrete non-vacuity witnesses -/

/-- The geometric stream `n ↦ r ^ n`. -/
@[expose] def streamGeom {R : Type u} [Semiring R] (r : R) : Stream' R := fun n => r ^ n

theorem streamGeom_def {R : Type u} [Semiring R] (r : R) :
    streamGeom r = fun n => r ^ n := rfl

@[simp] theorem streamGeom_apply {R : Type u} [Semiring R] (r : R) (n : ℕ) :
    streamGeom r n = r ^ n := rfl

/-- Every geometric stream `n ↦ r ^ n` over a field `K` is rational. -/
theorem isRationalStream_geom {K : Type u} [Field K] (r : K) :
    IsRationalStream (streamGeom r) := by
  rw [isRationalStream_iff_eventuallyLinearRecurrence]
  exact ⟨0, ⟨1, fun _ => r⟩, fun n => by simp [Stream'.drop_zero, pow_succ']⟩

/-- The Fibonacci stream over a semiring `R`, defined coinductively via `streamUnfold`. -/
@[expose] def streamFib {R : Type u} [Semiring R] : Stream' R :=
  streamUnfold Prod.fst (fun p : R × R => (p.2, p.1 + p.2)) (0, 1)

theorem streamFib_def {R : Type u} [Semiring R] :
    (streamFib : Stream' R) =
      streamUnfold Prod.fst (fun p : R × R => (p.2, p.1 + p.2)) (0, 1) := rfl

private theorem fibPair_iterate_fst {R : Type u} [Semiring R] (n : ℕ) :
    (Stream'.iterate (fun p : R × R => (p.2, p.1 + p.2)) (0, 1) (n + 1)).1 =
      (Stream'.iterate (fun p : R × R => (p.2, p.1 + p.2)) (0, 1) n).2 := rfl

private theorem fibPair_iterate_snd {R : Type u} [Semiring R] (n : ℕ) :
    (Stream'.iterate (fun p : R × R => (p.2, p.1 + p.2)) (0, 1) (n + 1)).2 =
      (Stream'.iterate (fun p : R × R => (p.2, p.1 + p.2)) (0, 1) n).1 +
        (Stream'.iterate (fun p : R × R => (p.2, p.1 + p.2)) (0, 1) n).2 := rfl

@[simp] theorem streamFib_zero {R : Type u} [Semiring R] : (streamFib : Stream' R) 0 = 0 := rfl

@[simp] theorem streamFib_one {R : Type u} [Semiring R] : (streamFib : Stream' R) 1 = 1 := rfl

theorem streamFib_add_two {R : Type u} [Semiring R] (n : ℕ) :
    (streamFib : Stream' R) (n + 2) = streamFib n + streamFib (n + 1) := by
  change (Stream'.iterate (fun p : R × R => (p.2, p.1 + p.2)) (0, 1) (n + 2)).1 =
    (Stream'.iterate (fun p : R × R => (p.2, p.1 + p.2)) (0, 1) n).1 +
      (Stream'.iterate (fun p : R × R => (p.2, p.1 + p.2)) (0, 1) (n + 1)).1
  rw [fibPair_iterate_fst (n + 1), fibPair_iterate_snd n, fibPair_iterate_fst n]

/-- The Fibonacci stream over any field `K` is rational. -/
theorem isRationalStream_fib {K : Type u} [Field K] :
    IsRationalStream (streamFib : Stream' K) := by
  rw [isRationalStream_iff_eventuallyLinearRecurrence]
  exact ⟨0, ⟨2, fun _ => 1⟩, fun n => by simp [Stream'.drop_zero, Fin.sum_univ_two,
    streamFib_add_two]⟩

/-- Indicator stream of the triangular numbers `k * (k + 1) / 2` over a semiring `R`. -/
@[expose] noncomputable def streamTriangularIndicator (R : Type u) [Semiring R] : Stream' R :=
  fun n => by classical exact if ∃ k : ℕ, k * (k + 1) / 2 = n then 1 else 0

theorem streamTriangularIndicator_def (R : Type u) [Semiring R] :
    streamTriangularIndicator R = fun n => by
      classical exact if ∃ k : ℕ, k * (k + 1) / 2 = n then 1 else 0 := rfl

private theorem tri_succ (k : ℕ) :
    (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
  have heven : 2 ∣ k * (k + 1) := Nat.two_dvd_mul_add_one k
  rw [show (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) by ring,
    Nat.add_div_of_dvd_right heven, Nat.mul_div_right (k + 1) (by decide)]

private theorem tri_mono {a b : ℕ} (h : a ≤ b) : a * (a + 1) / 2 ≤ b * (b + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.add_le_add_right h 1))

private theorem tri_ge_self (k : ℕ) : k ≤ k * (k + 1) / 2 := by
  induction k with | zero => simp | succ m ih => rw [tri_succ]; omega

/-- Over every field `K`, the triangular-number indicator stream is not rational. -/
theorem not_isRationalStream_triangularIndicator (K : Type u) [Field K] :
    ¬ IsRationalStream (streamTriangularIndicator K) := by
  intro hrat
  rw [isRationalStream_iff_eventuallyLinearRecurrence] at hrat
  rcases hrat with ⟨N, E, hSol⟩
  let k := N + E.order + 2
  let t₁ := k * (k + 1) / 2; let t₂ := (k + 1) * (k + 2) / 2
  have ht₂ : t₂ = t₁ + (k + 1) := tri_succ k
  have ht₁_ge : k ≤ t₁ := tri_ge_self k
  let m := t₂ - E.order - N
  have hm_eq : m + E.order + N = t₂ := by omega
  have hval := hSol m
  have hlhs : (Stream'.drop N (streamTriangularIndicator K)) (m + E.order) = 1 := by
    change streamTriangularIndicator K (m + E.order + N) = 1
    rw [hm_eq]
    classical
    simp only [streamTriangularIndicator]
    exact ite_eq_left_iff.mpr fun h => absurd ⟨k + 1, rfl⟩ h
  have hrhs :
      ∑ i : Fin E.order,
        E.coeffs i * (Stream'.drop N (streamTriangularIndicator K)) (m + (i : ℕ)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hzero : (Stream'.drop N (streamTriangularIndicator K)) (m + (i : ℕ)) = 0 := by
      change streamTriangularIndicator K (m + (i : ℕ) + N) = 0
      classical
      simp only [streamTriangularIndicator]
      refine ite_eq_right_iff.mpr ?_
      rintro ⟨j, hj⟩
      have _hi := i.isLt
      rcases le_or_gt j k with hjk | hkj
      · have hle := tri_mono hjk; change j * (j + 1) / 2 ≤ t₁ at hle; omega
      · have hle := tri_mono (hkj : k + 1 ≤ j); change t₂ ≤ j * (j + 1) / 2 at hle; omega
    rw [hzero, mul_zero]
  rw [hlhs, hrhs] at hval; exact one_ne_zero hval

end PaperLib.Data.Stream
