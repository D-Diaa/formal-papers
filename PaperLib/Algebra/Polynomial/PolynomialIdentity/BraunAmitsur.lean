module

public import PaperLib.Algebra.PolynomialIdentity.Defs.Variety
public import PaperLib.Meta.Megatheorem
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Braun's Nilpotency Theorem for the Jacobson Radical of Finitely Generated PI-Algebras

This module states Braun's 1984 theorem (strengthening Amitsur's 1957 theorem that the Jacobson
radical is nil) that the Jacobson radical of every finitely generated associative unital
polynomial identity (`PI`) algebra over a field is nilpotent, deduces the elementwise nilness
corollary, and proves unconditional base cases and a hypothesis-sharpness counterexample under
standard Lean axioms:

1. **Braun's nilpotency theorem (canonical `megatheorem`)**:
   - `PaperLib.Algebra.IsPI.isNilpotent_jacobson_of_finiteType`: for any field `K` and any finitely
     generated unital `PI`-algebra `A` over `K`, `Ring.jacobson A` is nilpotent.
2. **Elementwise nilness corollary (`@[megatheorem_corollary]`)**:
   - `PaperLib.Algebra.IsPI.isNilpotent_of_mem_jacobson_of_finiteType`: every element
     `x ∈ Ring.jacobson A` of a finitely generated unital `PI`-algebra `A` over a field `K` is
     nilpotent.
3. **Unconditional base cases under standard Lean axioms**:
   - `PaperLib.Algebra.isNilpotent_jacobson_of_finiteDimensional`: every finite-dimensional
     associative unital algebra `A` over a field `K` is left Artinian and therefore has nilpotent
     Jacobson radical.
   - A private nontrivial dual-number witness shows `DualNumber ℚ` is a finitely generated
     `PI`-algebra over `ℚ` whose Jacobson radical is nonzero
     (`Ring.jacobson (DualNumber ℚ) ≠ ⊥`) and nilpotent (`(Ring.jacobson (DualNumber ℚ)) ^ 2 = ⊥`).
4. **Unconditional hypothesis-sharpness counterexample under standard Lean axioms**:
   - `PaperLib.Algebra.not_isNilpotent_jacobson_powerSeries` and
     `PaperLib.Algebra.not_isNilpotent_jacobson_powerSeries_rat`: for any field `K` (and concretely
     `K = ℚ`), the formal power series ring `PowerSeries K` is a commutative (hence `PI`)
     `K`-algebra whose Jacobson radical equals `Ideal.span {PowerSeries.X}`, contains the
     non-nilpotent element `PowerSeries.X`, and is therefore not nilpotent, showing that the
     `Algebra.FiniteType K A` hypothesis cannot be dropped.

## Main declarations

* `PaperLib.Algebra.IsPI.isNilpotent_jacobson_of_finiteType`
* `PaperLib.Algebra.IsPI.isNilpotent_of_mem_jacobson_of_finiteType`
* `PaperLib.Algebra.isNilpotent_jacobson_of_finiteDimensional`
* `PaperLib.Algebra.not_isNilpotent_jacobson_powerSeries`
* `PaperLib.Algebra.not_isNilpotent_jacobson_powerSeries_rat`
-/

public section

universe u v

namespace PaperLib.Algebra

/-! ### 1. Braun's Nilpotency Theorem and Elementwise Nilness Corollary -/

/-- **Braun's Theorem (1984)** (strengthening Amitsur's 1957 nilness theorem): the Jacobson
radical `Ring.jacobson A` of any finitely generated associative unital `PI`-algebra `A` over a
field `K` is nilpotent.

Reference: A. Braun, *The nilpotency of the radical in a finitely generated PI ring*,
J. Algebra 89 (1984), no. 2, 375–396, Theorem 1; S. A. Amitsur, *A generalization of Hilbert's
Nullstellensatz*, Proc. Amer. Math. Soc. 8 (1957), 649–656. -/
megatheorem IsPI.isNilpotent_jacobson_of_finiteType
    (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A]
    [Algebra.FiniteType K A] [Algebra.IsPI K A] :
    IsNilpotent (Ring.jacobson A)

/-- **Amitsur–Braun Nilness Corollary**: every element of the Jacobson radical of a finitely
generated associative unital `PI`-algebra `A` over a field `K` is nilpotent. -/
@[megatheorem_corollary]
theorem IsPI.isNilpotent_of_mem_jacobson_of_finiteType
    {K : Type u} {A : Type v} [Field K] [Ring A] [Algebra K A]
    [Algebra.FiniteType K A] [Algebra.IsPI K A] {x : A} (hx : x ∈ Ring.jacobson A) :
    IsNilpotent x := by
  obtain ⟨n, hn⟩ := IsPI.isNilpotent_jacobson_of_finiteType K A
  refine ⟨n, ?_⟩
  have hmem : x ^ n ∈ Ring.jacobson A ^ n := Ideal.pow_mem_pow hx n
  rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at hmem
  exact hmem

/-! ### 2. Unconditional Base Cases Under Standard Lean Axioms -/

/-- Unconditional finite-dimensional base case: every finite-dimensional associative unital algebra
`A` over a field `K` is left Artinian, so its Jacobson radical `Ring.jacobson A` is nilpotent. -/
theorem isNilpotent_jacobson_of_finiteDimensional
    (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A] [Module.Finite K A] :
    IsNilpotent (Ring.jacobson A) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  exact IsArtinianRing.isNilpotent_jacobson A

/-- Nontrivial base-case witness with nonzero radical: `DualNumber ℚ` is a finitely generated
commutative (hence `PI`) `ℚ`-algebra whose Jacobson radical is nonzero and square-zero
(`Ring.jacobson (DualNumber ℚ) ≠ ⊥` and `IsNilpotent (Ring.jacobson (DualNumber ℚ))`). -/
private theorem dualNumber_rat_braunAmitsur_witness :
    Algebra.FiniteType ℚ (DualNumber ℚ) ∧
      Algebra.IsPI ℚ (DualNumber ℚ) ∧
      Ring.jacobson (DualNumber ℚ) ≠ ⊥ ∧
      IsNilpotent (Ring.jacobson (DualNumber ℚ)) := by
  have hft : Algebra.FiniteType ℚ (DualNumber ℚ) := by
    refine ⟨⟨{DualNumber.eps}, ?_⟩⟩
    rw [Finset.coe_singleton]
    ext x
    refine iff_true_intro ?_
    have hsplit : x = algebraMap ℚ (DualNumber ℚ) x.fst +
        x.snd • (DualNumber.eps : DualNumber ℚ) := by
      ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
    rw [hsplit]
    exact add_mem (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _)
  have hpi : Algebra.IsPI ℚ (DualNumber ℚ) := inferInstance
  have hjac : Ring.jacobson (DualNumber ℚ) = Ideal.span {DualNumber.eps} := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, DualNumber.maximalIdeal_eq_span_singleton_eps]
  have hne : Ring.jacobson (DualNumber ℚ) ≠ ⊥ := by
    rw [hjac]
    intro hbot
    have hmem : (DualNumber.eps : DualNumber ℚ) ∈ (⊥ : Ideal (DualNumber ℚ)) := by
      rw [← hbot]
      exact Ideal.subset_span rfl
    rw [Ideal.mem_bot] at hmem
    have h1 : (DualNumber.eps : DualNumber ℚ).snd = 0 := congrArg TrivSqZeroExt.snd hmem
    simp at h1
  have hnil : IsNilpotent (Ring.jacobson (DualNumber ℚ)) := by
    refine ⟨2, ?_⟩
    rw [hjac, Ideal.span_singleton_pow, DualNumber.eps_pow_two, Ideal.span_singleton_zero]
    rfl
  exact ⟨hft, hpi, hne, hnil⟩

/-! ### 3. Hypothesis Sharpness Under Standard Lean Axioms -/

/-- Hypothesis-sharpness counterexample (dropping `Algebra.FiniteType`): for any field `K`, the
formal power series ring `PowerSeries K` is a commutative (hence `PI`) `K`-algebra, yet
`PowerSeries.X ∈ Ring.jacobson (PowerSeries K)` is not nilpotent and consequently
`Ring.jacobson (PowerSeries K)` is not nilpotent. -/
theorem not_isNilpotent_jacobson_powerSeries (K : Type u) [Field K] :
    Algebra.IsPI K (PowerSeries K) ∧
      (PowerSeries.X : PowerSeries K) ∈ Ring.jacobson (PowerSeries K) ∧
      ¬ IsNilpotent (PowerSeries.X : PowerSeries K) ∧
      ¬ IsNilpotent (Ring.jacobson (PowerSeries K)) := by
  have hpi : Algebra.IsPI K (PowerSeries K) := inferInstance
  have hXmem : (PowerSeries.X : PowerSeries K) ∈ Ring.jacobson (PowerSeries K) := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.subset_span rfl
  have hXnotNil : ¬ IsNilpotent (PowerSeries.X : PowerSeries K) := by
    rintro ⟨n, hn⟩
    have hcoeff := congrArg (PowerSeries.coeff n) hn
    simp at hcoeff
  have hnotNil : ¬ IsNilpotent (Ring.jacobson (PowerSeries K)) := by
    rintro ⟨n, hn⟩
    apply hXnotNil
    refine ⟨n, ?_⟩
    have hmem : (PowerSeries.X : PowerSeries K) ^ n ∈ Ring.jacobson (PowerSeries K) ^ n :=
      Ideal.pow_mem_pow hXmem n
    rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at hmem
    exact hmem
  exact ⟨hpi, hXmem, hXnotNil, hnotNil⟩

/-- Concrete rational specialization of `PaperLib.Algebra.not_isNilpotent_jacobson_powerSeries`:
`PowerSeries ℚ` is a `PI`-algebra over `ℚ` whose Jacobson radical is not nilpotent. -/
theorem not_isNilpotent_jacobson_powerSeries_rat :
    Algebra.IsPI ℚ (PowerSeries ℚ) ∧
      (PowerSeries.X : PowerSeries ℚ) ∈ Ring.jacobson (PowerSeries ℚ) ∧
      ¬ IsNilpotent (PowerSeries.X : PowerSeries ℚ) ∧
      ¬ IsNilpotent (Ring.jacobson (PowerSeries ℚ)) :=
  not_isNilpotent_jacobson_powerSeries ℚ

end PaperLib.Algebra
