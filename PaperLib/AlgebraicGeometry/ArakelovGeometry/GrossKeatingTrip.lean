module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientRing public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.NumberTheory.Padics.PadicVal.Basic public import Mathlib.RingTheory.Length

import Mathlib.Tactic

/-!
# Explicit Gross–Keating Invariants and Formal-Module Intersection Lengths

This module develops the local arithmetic combinatorics and linear algebra of the
Gross–Keating intersection multiplicity formula (Gross and Keating, *Invent. Math.* 112,
1993, Proposition 5.4) together with the horizontal induction and Artin deformation-ring
length realization of Kudla and Rapoport (*Invent. Math.* 184, 2011, Section 5).

## Main declarations

* `ValuationTriple`, `IsSortedTriple`, `detValuation`, `IsIncoherentTriple`, `sortThree`,
  `sortPermVec`: sorted ternary valuation exponents `(a₁, a₂, a₃)`, determinant valuation
  `a₁ + a₂ + a₃`, incoherent odd-parity condition, and `S₃`-symmetric sorting invariance.
* `diagBinaryGram`, `diagTernaryGram`, `EndomorphismGram`, `IsModIsotropic`,
  `IsEpsilonSign`, `binaryEpsilon`: concrete `2 × 2` and `3 × 3` integral Gram matrices,
  modular isotropy vs anisotropy of binary subforms, square criterion over `ZMod p`, and
  realization of both local signs `ε = -1` and `ε = 1`.
* `gkLowerSum`, `gkMiddleSum`, `gkEvenTopTerm`, `grossKeatingAt`, `grossKeatingPoly`:
  explicit Gross–Keating Proposition 5.4 piecewise-polynomial sums over `ℤ` and
  `Polynomial ℤ`, evaluation bridge, odd-parity independence from `ε`, Gross (1986)
  unramified specialization `a₁ = 0`, rational geometric-series evaluation over `ℚ`, and
  minimal anisotropic vs split isotropic boundary values.
* `gkHorizontalStep`, `grossKeatingAt_add_two_third_odd`,
  `grossKeatingAt_add_two_third_even`, `grossKeatingAt_horizontal_iter`: Kudla–Rapoport
  Section 5 two-step horizontal difference formula in `a₃` and multi-step iteration.
* `two_mul_grossKeatingAt_ge_third_add_one`, `one_le_grossKeatingAt_of_incoherent`,
  `natCard_quotient_span_prime_pow`, `length_quotient_span_prime_pow`,
  `exists_artin_quotient_for_incoherent`: strict positivity and linear growth in `a₃` for
  incoherent anisotropic triples, Artin quotient length and cardinality on
  `ℤ ⧸ Ideal.span {(p : ℤ) ^ n}`, and sharpness counterexamples when hypotheses are omitted.
-/

@[expose] public section

namespace AlgebraicGeometry.ArakelovGeometry.GrossKeatingTrip

open Finset Polynomial

/-! ### 1. Valuation Triples, Incoherence Parity, and Symmetric Sorting -/

/-- A triple of non-negative `p`-adic valuation exponents `(a₁, a₂, a₃)` attached to a ternary
system of formal-module endomorphisms. -/
structure ValuationTriple where
  /-- First valuation exponent `a₁`. -/
  first : ℕ
  /-- Second valuation exponent `a₂`. -/
  second : ℕ
  /-- Third valuation exponent `a₃`. -/
  third : ℕ

@[scoped ext] theorem valuationTriple_ext {s t : ValuationTriple} (h₁ : s.first = t.first)
    (h₂ : s.second = t.second) (h₃ : s.third = t.third) : s = t := by
  cases s
  cases t
  congr

/-- Default valuation triple `(0, 0, 1)` corresponding to minimal transverse intersection. -/
scoped instance instInhabitedValuationTriple : Inhabited ValuationTriple := ⟨⟨0, 0, 1⟩⟩

/-- Canonical base anisotropic valuation triple `(0, 0, 1)`. -/
def baseAnisotropicTriple : ValuationTriple := ⟨0, 0, 1⟩

/-- Canonical odd-initial-sum valuation triple `(0, 1, 2)`. -/
def ramifiedOddTriple : ValuationTriple := ⟨0, 1, 2⟩

/-- Canonical higher-conductor even-initial-sum valuation triple `(0, 2, 3)`. -/
def higherInertTriple : ValuationTriple := ⟨0, 2, 3⟩

/-- Explicit field values of `baseAnisotropicTriple`. -/
theorem baseAnisotropicTriple_fields :
    baseAnisotropicTriple.first = 0 ∧ baseAnisotropicTriple.second = 0 ∧
      baseAnisotropicTriple.third = 1 := by decide

/-- Explicit field values of `ramifiedOddTriple`. -/
theorem ramifiedOddTriple_fields : ramifiedOddTriple.first = 0 ∧ ramifiedOddTriple.second = 1 ∧
      ramifiedOddTriple.third = 2 := by decide

/-- Explicit field values of `higherInertTriple`. -/
theorem higherInertTriple_fields : higherInertTriple.first = 0 ∧ higherInertTriple.second = 2 ∧
      higherInertTriple.third = 3 := by decide

/-- Monotonicity predicate `a₁ ≤ a₂ ≤ a₃` for Gross–Keating valuation triples. -/
def IsSortedTriple (t : ValuationTriple) : Prop := t.first ≤ t.second ∧ t.second ≤ t.third

/-- Ground witness that `baseAnisotropicTriple` is sorted. -/
theorem isSortedTriple_baseAnisotropicTriple : IsSortedTriple baseAnisotropicTriple :=
  ⟨by decide, by decide⟩

/-- Sharpness witness: `(2, 1, 3)` violates `IsSortedTriple`. -/
theorem not_isSortedTriple_unsorted : ¬ IsSortedTriple ⟨2, 1, 3⟩ := by
  intro h
  have h12 : (2 : ℕ) ≤ 1 := h.1
  omega

/-- Total determinant valuation `a₁ + a₂ + a₃` of a ternary valuation triple. -/
def detValuation (t : ValuationTriple) : ℕ := t.first + t.second + t.third

@[scoped simp]
theorem detValuation_mk (a₁ a₂ a₃ : ℕ) : detValuation ⟨a₁, a₂, a₃⟩ = a₁ + a₂ + a₃ := rfl

/-- Evaluation of `detValuation` on `higherInertTriple`. -/
theorem detValuation_higherInertTriple : detValuation higherInertTriple = 5 := by decide

/-- A ternary valuation triple is incoherent when it is sorted (`a₁ ≤ a₂ ≤ a₃`) and has odd total
determinant valuation `a₁ + a₂ + a₃`. -/
def IsIncoherentTriple (t : ValuationTriple) : Prop := IsSortedTriple t ∧ Odd (detValuation t)

/-- Ground witness that `baseAnisotropicTriple` is an incoherent triple. -/
theorem isIncoherentTriple_baseAnisotropicTriple : IsIncoherentTriple baseAnisotropicTriple :=
  ⟨isSortedTriple_baseAnisotropicTriple, ⟨0, by decide⟩⟩

/-- Ground witness that `ramifiedOddTriple` is an incoherent triple. -/
theorem isIncoherentTriple_ramifiedOddTriple : IsIncoherentTriple ramifiedOddTriple :=
  ⟨⟨by decide, by decide⟩, ⟨1, by decide⟩⟩

/-- Ground witness that `higherInertTriple` is an incoherent triple. -/
theorem isIncoherentTriple_higherInertTriple : IsIncoherentTriple higherInertTriple :=
  ⟨⟨by decide, by decide⟩, ⟨2, by decide⟩⟩

/-- Sharpness witness: `(0, 1, 1)` is sorted but has even determinant valuation `2`, so it fails
`IsIncoherentTriple`. -/
theorem not_isIncoherentTriple_even_sum : ¬ IsIncoherentTriple ⟨0, 1, 1⟩ := by
  intro h
  rcases h.2 with ⟨k, hk⟩
  change 0 + 1 + 1 = 2 * k + 1 at hk
  omega

/-- Three-input sorting network mapping `(x, y, z) ∈ ℕ³` to its non-decreasing `ValuationTriple`
representative `(a₁, a₂, a₃)` with `a₁ ≤ a₂ ≤ a₃`. -/
def sortThree (x y z : ℕ) : ValuationTriple := ⟨min (min x y) (min (max x y) z),
   max (min x y) (min (max x y) z), max (max x y) z⟩

/-- The output of `sortThree x y z` always satisfies `IsSortedTriple`. -/
theorem isSortedTriple_sortThree (x y z : ℕ) : IsSortedTriple (sortThree x y z) := by
  unfold IsSortedTriple sortThree
  dsimp only
  omega

/-- Sorting three valuation exponents preserves the total determinant valuation `x + y + z`. -/
@[scoped simp]
theorem detValuation_sortThree (x y z : ℕ) : detValuation (sortThree x y z) = x + y + z := by
  unfold detValuation sortThree
  dsimp only
  omega

/-- Sorting preserves parity of the determinant valuation. -/
theorem odd_detValuation_sortThree_iff (x y z : ℕ) :
    Odd (detValuation (sortThree x y z)) ↔ Odd (x + y + z) := by rw [detValuation_sortThree]

private theorem sortThree_swap_left (x y z : ℕ) : sortThree y x z = sortThree x y z := by
  unfold sortThree
  ext
  · dsimp only
    omega
  · dsimp only
    omega
  · dsimp only
    omega

private theorem sortThree_swap_right (x y z : ℕ) : sortThree x z y = sortThree x y z := by
  unfold sortThree
  ext
  · dsimp only
    omega
  · dsimp only
    omega
  · dsimp only
    omega

/-- Sorting operator on a `Fin 3`-indexed tuple of valuation exponents. -/
def sortPermVec (v : Fin 3 → ℕ) : ValuationTriple := sortThree (v 0) (v 1) (v 2)

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

/-- Full `S₃`-permutation invariance of `sortPermVec` under `Equiv.Perm (Fin 3)`. -/
theorem sortPermVec_comp_perm (v : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) :
    sortPermVec (v ∘ σ) = sortPermVec v := by
  have hne01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have hne02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have hne12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  unfold sortPermVec
  dsimp only [Function.comp_apply]
  rcases fin3_cases (σ 0) with e0 | e0 | e0
  · rcases fin3_cases (σ 1) with e1 | e1 | e1
    · exact absurd (e0.trans e1.symm) hne01
    · rcases fin3_cases (σ 2) with e2 | e2 | e2
      · exact absurd (e0.trans e2.symm) hne02
      · exact absurd (e1.trans e2.symm) hne12
      · rw [e0, e1, e2]
    · rcases fin3_cases (σ 2) with e2 | e2 | e2
      · exact absurd (e0.trans e2.symm) hne02
      · rw [e0, e1, e2, sortThree_swap_right]
      · exact absurd (e1.trans e2.symm) hne12
  · rcases fin3_cases (σ 1) with e1 | e1 | e1
    · rcases fin3_cases (σ 2) with e2 | e2 | e2
      · exact absurd (e1.trans e2.symm) hne12
      · exact absurd (e0.trans e2.symm) hne02
      · rw [e0, e1, e2, sortThree_swap_left]
    · exact absurd (e0.trans e1.symm) hne01
    · rcases fin3_cases (σ 2) with e2 | e2 | e2
      · rw [e0, e1, e2, sortThree_swap_right, sortThree_swap_left]
      · exact absurd (e0.trans e2.symm) hne02
      · exact absurd (e1.trans e2.symm) hne12
  · rcases fin3_cases (σ 1) with e1 | e1 | e1
    · rcases fin3_cases (σ 2) with e2 | e2 | e2
      · exact absurd (e1.trans e2.symm) hne12
      · rw [e0, e1, e2, sortThree_swap_left, sortThree_swap_right]
      · exact absurd (e0.trans e2.symm) hne02
    · rcases fin3_cases (σ 2) with e2 | e2 | e2
      · rw [e0, e1, e2, sortThree_swap_left, sortThree_swap_right, sortThree_swap_left]
      · exact absurd (e1.trans e2.symm) hne12
      · exact absurd (e0.trans e2.symm) hne02
    · exact absurd (e0.trans e1.symm) hne01

/-! ### 2. Concrete Ternary & Binary Gram Matrices and the Local Splitting Sign `ε` -/
/-- Concrete `2 × 2` diagonal Gram matrix `diag(u₁ p^{a₁}, u₂ p^{a₂})` over `ℤ` for a rank-`2`
sublattice of formal-module endomorphisms. -/
def diagBinaryGram (u₁ u₂ : ℤ) (p a₁ a₂ : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.diagonal ![u₁ * (p : ℤ) ^ a₁, u₂ * (p : ℤ) ^ a₂]

/-- Symmetry of `diagBinaryGram`. -/
theorem isSymm_diagBinaryGram (u₁ u₂ : ℤ) (p a₁ a₂ : ℕ) : (diagBinaryGram u₁ u₂ p a₁ a₂).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Exact determinant formula `u₁ u₂ p^{a₁ + a₂}` for `diagBinaryGram`. -/
@[scoped simp] theorem det_diagBinaryGram (u₁ u₂ : ℤ) (p a₁ a₂ : ℕ) :
    (diagBinaryGram u₁ u₂ p a₁ a₂).det = u₁ * u₂ * (p : ℤ) ^ (a₁ + a₂) := by
  unfold diagBinaryGram
  rw [Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Concrete `3 × 3` diagonal Gram matrix `diag(u₁ p^{a₁}, u₂ p^{a₂}, u₃ p^{a₃})` over `ℤ`
representing an orthogonalized ternary endomorphism or unramified Hermitian lattice. -/
def diagTernaryGram (u : Fin 3 → ℤ) (p : ℕ) (t : ValuationTriple) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.diagonal ![u 0 * (p : ℤ) ^ t.first, u 1 * (p : ℤ) ^ t.second, u 2 * (p : ℤ) ^ t.third]

/-- Symmetry of `diagTernaryGram`. -/
theorem isSymm_diagTernaryGram (u : Fin 3 → ℤ) (p : ℕ) (t : ValuationTriple) :
    (diagTernaryGram u p t).IsSymm := Matrix.isSymm_diagonal _

/-- Exact determinant formula `u₀ u₁ u₂ p^{a₁ + a₂ + a₃}` for `diagTernaryGram`. -/
@[scoped simp] theorem det_diagTernaryGram (u : Fin 3 → ℤ) (p : ℕ) (t : ValuationTriple) :
    (diagTernaryGram u p t).det = u 0 * u 1 * u 2 * (p : ℤ) ^ detValuation t := by
  unfold diagTernaryGram detValuation
  rw [Matrix.det_diagonal, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Exact `p`-adic valuation of `(diagTernaryGram u p t).det` when `p` is prime and coprime to the
diagonal unit factors `u 0`, `u 1`, `u 2`. -/
theorem padicValInt_det_diagTernaryGram (u : Fin 3 → ℤ) (p : ℕ) [Fact (Nat.Prime p)]
    (t : ValuationTriple) (hu0 : ¬ (p : ℤ) ∣ u 0) (hu1 : ¬ (p : ℤ) ∣ u 1)
    (hu2 : ¬ (p : ℤ) ∣ u 2) : (diagTernaryGram u p t).det ≠ 0 ∧
      padicValInt p (diagTernaryGram u p t).det = detValuation t := by
  have hp : Nat.Prime p := Fact.out
  have hprod_ndvd : ¬ (p : ℤ) ∣ (u 0 * u 1 * u 2) := by
    intro hdvd
    have hnat : p ∣ (u 0 * u 1 * u 2).natAbs := Int.ofNat_dvd_left.mp hdvd
    rw [Int.natAbs_mul, Int.natAbs_mul] at hnat
    rcases hp.dvd_mul.mp hnat with h01 | h2
    · rcases hp.dvd_mul.mp h01 with h0 | h1
      · exact hu0 (Int.ofNat_dvd_left.mpr h0)
      · exact hu1 (Int.ofNat_dvd_left.mpr h1)
    · exact hu2 (Int.ofNat_dvd_left.mpr h2)
  have hu_ne : u 0 * u 1 * u 2 ≠ 0 := by
    intro h0
    apply hprod_ndvd
    rw [h0]
    exact dvd_zero (p : ℤ)
  have hp_ne : (p : ℤ) ^ detValuation t ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hdet_ne : (diagTernaryGram u p t).det ≠ 0 := by
    rw [det_diagTernaryGram]
    exact mul_ne_zero hu_ne hp_ne
  refine ⟨hdet_ne, ?_⟩
  rw [det_diagTernaryGram, padicValInt.mul hu_ne hp_ne,
    padicValInt.eq_zero_of_not_dvd hprod_ndvd, zero_add, ← Nat.cast_pow, padicValInt.of_nat]
  exact Nat.multiplicity_prime_pow (detValuation t)

/-- Pure data record for a diagonalized ternary formal-module endomorphism Gram matrix at prime
`p`, storing the prime base, unit multipliers, and valuation exponents. -/
structure EndomorphismGram where
  /-- Underlying prime `p`. -/
  primeBase : ℕ
  /-- Diagonal unit multipliers `(u₀, u₁, u₂)` in `ℤ`. -/
  unitMultipliers : Fin 3 → ℤ
  /-- Valuation exponent triple `(a₁, a₂, a₃)`. -/
  exponents : ValuationTriple

/-- Associated `3 × 3` symmetric Gram matrix of an `EndomorphismGram`. -/
def gramMatrixOf (G : EndomorphismGram) : Matrix (Fin 3) (Fin 3) ℤ :=
  diagTernaryGram G.unitMultipliers G.primeBase G.exponents

/-- First ground producer of `EndomorphismGram`: inert anisotropic configuration at `p = 3` with
unit multipliers `(1, 4, 2)` and valuation triple `(0, 0, 1)`. -/
def inertThreeBaseGram : EndomorphismGram := ⟨3, ![1, 4, 2], baseAnisotropicTriple⟩

/-- Second ground producer of `EndomorphismGram`: higher-conductor configuration at `p = 3` with
unit multipliers `(2, 5, -1)` and valuation triple `(0, 2, 3)`. -/
def inertThreeHigherGram : EndomorphismGram := ⟨3, ![2, 5, -1], higherInertTriple⟩

/-- Explicit field and determinant check for `inertThreeBaseGram`. -/
theorem inertThreeBaseGram_fields :
    inertThreeBaseGram.primeBase = 3 ∧ inertThreeBaseGram.unitMultipliers 1 = 4 ∧
      inertThreeBaseGram.exponents = baseAnisotropicTriple ∧
      (gramMatrixOf inertThreeBaseGram).det = 24 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  unfold gramMatrixOf inertThreeBaseGram
  rw [det_diagTernaryGram]
  decide

/-- Explicit field and determinant check for `inertThreeHigherGram`. -/
theorem inertThreeHigherGram_fields :
    inertThreeHigherGram.primeBase = 3 ∧ inertThreeHigherGram.unitMultipliers 1 = 5 ∧
      inertThreeHigherGram.exponents = higherInertTriple ∧
      (gramMatrixOf inertThreeHigherGram).det = -2430 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  unfold gramMatrixOf inertThreeHigherGram
  rw [det_diagTernaryGram]
  decide

/-- Modular isotropy predicate for the reduced binary quadratic form `u₁ x² + u₂ y² ≡ 0` over
`ZMod p`. -/
def IsModIsotropic (p : ℕ) (u₁ u₂ : ℤ) : Prop :=
  ∃ x y : ZMod p, (x ≠ 0 ∨ y ≠ 0) ∧ (u₁ : ZMod p) * x ^ 2 + (u₂ : ZMod p) * y ^ 2 = 0

/-- Split hyperbolic coefficients `(1, -1)` are isotropic modulo every `p ≥ 2`. -/
theorem isModIsotropic_split_one_neg_one (p : ℕ) (hp : 2 ≤ p) : IsModIsotropic p 1 (-1) := by
  refine ⟨1, 1, Or.inl ?_, by simp⟩
  intro h10
  have hdiv : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp (by simpa using h10)
  have hle : p ≤ 1 := Nat.le_of_dvd (by decide) hdiv
  omega

private theorem not_isModIsotropic_three_of_ones (u₁ u₂ : ℤ)
    (h₁ : (u₁ : ZMod 3) = 1) (h₂ : (u₂ : ZMod 3) = 1) : ¬ IsModIsotropic 3 u₁ u₂ := by
  rintro ⟨x, y, hne, heq⟩
  rw [h₁, h₂] at heq
  rcases fin3_cases x with rfl | rfl | rfl
  · rcases fin3_cases y with rfl | rfl | rfl
    · exact hne.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
    · exact absurd heq (by decide)
    · exact absurd heq (by decide)
  · rcases fin3_cases y with rfl | rfl | rfl
    · exact absurd heq (by decide)
    · exact absurd heq (by decide)
    · exact absurd heq (by decide)
  · rcases fin3_cases y with rfl | rfl | rfl
    · exact absurd heq (by decide)
    · exact absurd heq (by decide)
    · exact absurd heq (by decide)

/-- Sharpness witness: the norm form `x² + y²` (`u₁ = 1, u₂ = 1`) is anisotropic modulo `3`. -/
theorem not_isModIsotropic_three_one_one : ¬ IsModIsotropic 3 1 1 :=
  not_isModIsotropic_three_of_ones 1 1 rfl rfl

/-- Over `ZMod p` for prime `p` and nonzero leading unit `u₁ ≢ 0 (mod p)`, modular isotropy is
equivalent to `-u₁ u₂` being a square in `ZMod p`. -/
theorem isModIsotropic_iff_isSquare (p : ℕ) [Fact (Nat.Prime p)] (u₁ u₂ : ℤ)
    (hu₁ : (u₁ : ZMod p) ≠ 0) :
    IsModIsotropic p u₁ u₂ ↔ IsSquare (-(u₁ : ZMod p) * (u₂ : ZMod p)) := by
  constructor
  · rintro ⟨x, y, hne, heq⟩
    have hy : y ≠ 0 := by
      intro hy0
      rw [hy0] at hne heq
      rcases hne with hx0 | hy0'
      · simp only [zero_pow two_ne_zero, mul_zero, add_zero, mul_eq_zero,
          pow_eq_zero_iff two_ne_zero] at heq
        exact heq.elim hu₁ hx0
      · exact hy0' rfl
    refine ⟨(u₁ : ZMod p) * x * y⁻¹, ?_⟩
    have hux : (u₁ : ZMod p) * x ^ 2 = -(u₂ : ZMod p) * y ^ 2 := by linear_combination heq
    have hy2 : y ^ 2 * (y⁻¹ * y⁻¹) = 1 := by
      calc y ^ 2 * (y⁻¹ * y⁻¹) = (y * y⁻¹) * (y * y⁻¹) := by ring
        _ = 1 * 1 := by rw [mul_inv_cancel₀ hy]
        _ = 1 := one_mul 1
    calc -(u₁ : ZMod p) * (u₂ : ZMod p)
          = -(u₁ : ZMod p) * (u₂ : ZMod p) * (y ^ 2 * (y⁻¹ * y⁻¹)) := by rw [hy2, mul_one]
      _ = (u₁ : ZMod p) * (-(u₂ : ZMod p) * y ^ 2) * (y⁻¹ * y⁻¹) := by ring
      _ = (u₁ : ZMod p) * ((u₁ : ZMod p) * x ^ 2) * (y⁻¹ * y⁻¹) := by rw [← hux]
      _ = ((u₁ : ZMod p) * x * y⁻¹) * ((u₁ : ZMod p) * x * y⁻¹) := by ring
  · rintro ⟨r, hr⟩
    refine ⟨r, (u₁ : ZMod p), Or.inr hu₁, ?_⟩
    have hr2 : r ^ 2 = -(u₁ : ZMod p) * (u₂ : ZMod p) := by
      rw [sq, hr.symm]
    rw [hr2]
    ring

/-- Admissibility predicate `ε ∈ {-1, 1}` for the Gross–Keating local splitting sign. -/
def IsEpsilonSign (ε : ℤ) : Prop := ε = -1 ∨ ε = 1

/-- Positive producer: `-1` is a valid Gross–Keating local sign. -/
theorem isEpsilonSign_neg_one : IsEpsilonSign (-1) := Or.inl rfl

/-- Positive producer: `1` is a valid Gross–Keating local sign. -/
theorem isEpsilonSign_one : IsEpsilonSign 1 := Or.inr rfl

/-- Sharpness witness: `0` is not a unit Gross–Keating sign. -/
theorem not_isEpsilonSign_zero : ¬ IsEpsilonSign 0 := by
  unfold IsEpsilonSign
  omega

/-- The Gross–Keating local splitting invariant `ε(B₀) ∈ {-1, 1}` of a binary Gram subform modulo
`p`, equal to `+1` in the split isotropic case and `-1` in the inert anisotropic case. -/
noncomputable def binaryEpsilon (p : ℕ) (u₁ u₂ : ℤ) : ℤ := by
  classical
  exact if IsModIsotropic p u₁ u₂ then 1 else -1

/-- `binaryEpsilon` always takes values in `{-1, 1}`. -/
theorem isEpsilonSign_binaryEpsilon (p : ℕ) (u₁ u₂ : ℤ) :
    IsEpsilonSign (binaryEpsilon p u₁ u₂) := by
  classical
  unfold binaryEpsilon IsEpsilonSign
  split_ifs with h
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Split binary forms `(1, -1)` realize `ε = +1` for every `p ≥ 2`. -/
theorem binaryEpsilon_split (p : ℕ) (hp : 2 ≤ p) : binaryEpsilon p 1 (-1) = 1 := by
  classical
  unfold binaryEpsilon
  exact ite_eq_left (isModIsotropic_split_one_neg_one p hp)

/-- Inert binary form `x² + y²` modulo `3` realizes `ε = -1`. -/
theorem binaryEpsilon_inert_three : binaryEpsilon 3 1 1 = -1 := by
  classical
  unfold binaryEpsilon
  exact ite_eq_right not_isModIsotropic_three_one_one

/-- Local epsilon invariant attached to the leading rank-`2` subform of an `EndomorphismGram`. -/
noncomputable def localEpsilonOf (G : EndomorphismGram) : ℤ :=
  binaryEpsilon G.primeBase (G.unitMultipliers 0) (G.unitMultipliers 1)

/-- Ground evaluation showing `inertThreeBaseGram` realizes `localEpsilonOf = -1`. -/
theorem localEpsilonOf_inertThreeBaseGram : localEpsilonOf inertThreeBaseGram = -1 := by
  classical
  unfold localEpsilonOf inertThreeBaseGram binaryEpsilon
  exact ite_eq_right (not_isModIsotropic_three_of_ones 1 4 rfl (by decide))

/-! ### 3. Explicit Gross–Keating Proposition 5.4 Piecewise-Polynomial Invariant -/
/-- Lower Gross–Keating shell sum `∑_{0 ≤ i < a₁} (i + 1)(a₁ + a₂ + a₃ - 3i) q^i`. -/
def gkLowerSum (q : ℤ) (t : ValuationTriple) : ℤ := ∑ i ∈ range t.first,
    ((i : ℤ) + 1) * ((t.first : ℤ) + (t.second : ℤ) + (t.third : ℤ) - 3 * (i : ℤ)) * q ^ i

@[scoped simp]
theorem gkLowerSum_zero_first (q : ℤ) (a₂ a₃ : ℕ) : gkLowerSum q ⟨0, a₂, a₃⟩ = 0 := by
  simp [gkLowerSum]

/-- Middle Gross–Keating shell sum `∑_{a₁ ≤ i < bound} (a₁ + 1)(2a₁ + a₂ + a₃ - 4i) q^i`. -/
def gkMiddleSum (q : ℤ) (t : ValuationTriple) (bound : ℕ) : ℤ := ∑ i ∈ Ico t.first bound,
    ((t.first : ℤ) + 1) *
      (2 * (t.first : ℤ) + (t.second : ℤ) + (t.third : ℤ) - 4 * (i : ℤ)) * q ^ i

@[scoped simp]
theorem gkMiddleSum_self (q : ℤ) (t : ValuationTriple) : gkMiddleSum q t t.first = 0 := by
  simp [gkMiddleSum]

/-- Top endpoint term `((1 - ε)(a₁ + 1)(a₃ - a₂ + 1) / 4) q^m` for the even-parity branch `a₁ + a₂
= 2m` of Gross–Keating Proposition 5.4. -/
def gkEvenTopTerm (q : ℤ) (t : ValuationTriple) (m : ℕ) (ε : ℤ) : ℤ :=
  ((1 - ε) * ((t.first : ℤ) + 1) * ((t.third : ℤ) - (t.second : ℤ) + 1)) / 4 * q ^ m

@[scoped simp] theorem gkEvenTopTerm_split_one (q : ℤ) (t : ValuationTriple) (m : ℕ) :
    gkEvenTopTerm q t m 1 = 0 := by simp [gkEvenTopTerm]

/-- Exact division-free identity for `gkEvenTopTerm` in the anisotropic case `ε = -1` when `a₁ +
a₂` is even and `a₁ + a₂ + a₃` is odd: `(a₁ + 1)(a₃ - a₂ + 1)` is always even, so `2 *
gkEvenTopTerm q t m (-1) = (a₁ + 1)(a₃ - a₂ + 1) q^m` with zero remainder. -/
theorem two_mul_gkEvenTopTerm_neg_one (q : ℤ) (t : ValuationTriple) (m : ℕ)
    (heven : Even (t.first + t.second)) (hodd : Odd (detValuation t)) :
    2 * gkEvenTopTerm q t m (-1) =
      ((t.first : ℤ) + 1) * ((t.third : ℤ) - (t.second : ℤ) + 1) * q ^ m := by
  unfold gkEvenTopTerm detValuation at *
  rcases heven with ⟨r, hr⟩
  rcases hodd with ⟨s, hs⟩
  have hdiv4 : ∃ d : ℤ,
      (1 - (-1 : ℤ)) * ((t.first : ℤ) + 1) * ((t.third : ℤ) - (t.second : ℤ) + 1) = 4 * d := by
    rcases Nat.even_or_odd t.first with ⟨f, hf⟩ | ⟨f, hf⟩
    · refine ⟨(2 * (f : ℤ) + 1) * ((s : ℤ) - 2 * (r : ℤ) + (f : ℤ) + 1), ?_⟩
      have h2 : (t.second : ℤ) = 2 * (r : ℤ) - 2 * (f : ℤ) := by omega
      have h3 : (t.third : ℤ) = 2 * (s : ℤ) + 1 - 2 * (r : ℤ) := by omega
      have h1 : (t.first : ℤ) = 2 * (f : ℤ) := by omega
      rw [h1, h2, h3]
      ring
    · refine ⟨((f : ℤ) + 1) * ((t.third : ℤ) - (t.second : ℤ) + 1), ?_⟩
      have h1 : (t.first : ℤ) = 2 * (f : ℤ) + 1 := by omega
      rw [h1]
      ring
  rcases hdiv4 with ⟨d, hd⟩
  rw [hd, Int.mul_ediv_cancel_left d (by decide : (4 : ℤ) ≠ 0)]
  have htwo : 2 * (((t.first : ℤ) + 1) * ((t.third : ℤ) - (t.second : ℤ) + 1)) = 4 * d := by
    linear_combination hd
  have hd2 : 2 * d = ((t.first : ℤ) + 1) * ((t.third : ℤ) - (t.second : ℤ) + 1) := by omega
  calc 2 * (d * q ^ m) = (2 * d) * q ^ m := by ring
    _ = ((t.first : ℤ) + 1) * ((t.third : ℤ) - (t.second : ℤ) + 1) * q ^ m := by rw [hd2]

/-- The **Gross–Keating intersection multiplicity** `GK_q(a₁, a₂, a₃, ε) ∈ ℤ` of Proposition 5.4
(Gross and Keating 1993), evaluated at base `q` (where `q = p` gives the Artin deformation-ring
length over `W(𝔽̄_p)`). -/
def grossKeatingAt (q : ℤ) (t : ValuationTriple) (ε : ℤ) : ℤ :=
  if Even (t.first + t.second) then
    let m := (t.first + t.second) / 2
    gkLowerSum q t + gkMiddleSum q t m + gkEvenTopTerm q t m ε
  else
    let m := (t.first + t.second + 1) / 2
    gkLowerSum q t + gkMiddleSum q t m

/-- Polynomial generating form `grossKeatingPoly t ε ∈ ℤ[X]` of the Gross–Keating Proposition 5.4
invariant in the residue-cardinality indeterminate `X`. -/
noncomputable def grossKeatingPoly (t : ValuationTriple) (ε : ℤ) : Polynomial ℤ :=
  let lower : Polynomial ℤ := ∑ i ∈ range t.first,
      C (((i : ℤ) + 1) * ((t.first : ℤ) + (t.second : ℤ) + (t.third : ℤ) - 3 * (i : ℤ))) * X ^ i
  if Even (t.first + t.second) then
    let m := (t.first + t.second) / 2
    let mid : Polynomial ℤ :=
      ∑ i ∈ Ico t.first m, C (((t.first : ℤ) + 1) *
          (2 * (t.first : ℤ) + (t.second : ℤ) + (t.third : ℤ) - 4 * (i : ℤ))) * X ^ i
    let top : Polynomial ℤ :=
      C (((1 - ε) * ((t.first : ℤ) + 1) * ((t.third : ℤ) - (t.second : ℤ) + 1)) / 4) * X ^ m
    lower + mid + top
  else
    let m := (t.first + t.second + 1) / 2
    let mid : Polynomial ℤ :=
      ∑ i ∈ Ico t.first m, C (((t.first : ℤ) + 1) *
          (2 * (t.first : ℤ) + (t.second : ℤ) + (t.third : ℤ) - 4 * (i : ℤ))) * X ^ i
    lower + mid

private theorem eval_sum_int_poly {ι : Type*} (q : ℤ) (s : Finset ι) (f : ι → Polynomial ℤ) :
    (∑ i ∈ s, f i).eval q = ∑ i ∈ s, (f i).eval q := map_sum (evalRingHom q) f s

/-- Evaluating `grossKeatingPoly t ε` at any `q : ℤ` recovers `grossKeatingAt q t ε`. -/
@[scoped simp] theorem eval_grossKeatingPoly (q : ℤ) (t : ValuationTriple) (ε : ℤ) :
    (grossKeatingPoly t ε).eval q = grossKeatingAt q t ε := by
  unfold grossKeatingPoly grossKeatingAt gkLowerSum gkMiddleSum gkEvenTopTerm
  split_ifs with hev
  · simp [eval_sum_int_poly]
  · simp [eval_sum_int_poly]

/-- Explicit even-parity unfolding of `grossKeatingAt` when `a₁ + a₂ = 2m`. -/
theorem grossKeatingAt_of_even (q : ℤ) (t : ValuationTriple) (m : ℕ)
    (hm : t.first + t.second = 2 * m) (ε : ℤ) :
    grossKeatingAt q t ε = gkLowerSum q t + gkMiddleSum q t m + gkEvenTopTerm q t m ε := by
  unfold grossKeatingAt
  have hev : Even (t.first + t.second) := ⟨m, by omega⟩
  have hmdiv : (t.first + t.second) / 2 = m := by omega
  rw [ite_eq_left hev, hmdiv]

/-- Explicit odd-parity unfolding of `grossKeatingAt` when `a₁ + a₂ = 2m + 1`. -/
theorem grossKeatingAt_of_odd (q : ℤ) (t : ValuationTriple) (m : ℕ)
    (hm : t.first + t.second = 2 * m + 1) (ε : ℤ) :
    grossKeatingAt q t ε = gkLowerSum q t + gkMiddleSum q t (m + 1) := by
  unfold grossKeatingAt
  have hnev : ¬ Even (t.first + t.second) := by
    rintro ⟨k, hk⟩
    omega
  have hmdiv : (t.first + t.second + 1) / 2 = m + 1 := by omega
  rw [ite_eq_right hnev, hmdiv]

/-- When `a₁ + a₂` is odd, `grossKeatingAt q t ε` is completely independent of the local splitting
parameter `ε`. -/
theorem grossKeatingAt_odd_indep_eps (q : ℤ) (t : ValuationTriple)
    (hodd : Odd (t.first + t.second)) (ε₁ ε₂ : ℤ) :
    grossKeatingAt q t ε₁ = grossKeatingAt q t ε₂ := by
  rcases hodd with ⟨m, hm⟩
  rw [grossKeatingAt_of_odd q t m hm ε₁, grossKeatingAt_of_odd q t m hm ε₂]

/-- Polynomial odd-parity `ε`-independence: when `a₁ + a₂` is odd, `grossKeatingPoly t ε` does not
depend on `ε`. -/
theorem grossKeatingPoly_odd_indep_eps (t : ValuationTriple)
    (hodd : Odd (t.first + t.second)) (ε₁ ε₂ : ℤ) :
    grossKeatingPoly t ε₁ = grossKeatingPoly t ε₂ := by
  unfold grossKeatingPoly
  have hnev : ¬ Even (t.first + t.second) := Nat.not_even_iff_odd.mpr hodd
  simp [hnev]

/-! ### 4. Gross (1986) Unramified Specialization `a₁ = 0` and Closed-Form Evaluations -/
/-- Unramified unit-endomorphism specialization `a₁ = 0` in odd parity `a₂ = 2m + 1`:
`grossKeatingAt` collapses to `∑_{0 ≤ i ≤ m} (2m + 1 + a₃ - 4i) q^i`, completely independent of
`ε`. -/
theorem grossKeatingAt_zero_odd (q : ℤ) (m a₃ : ℕ) (ε : ℤ) :
    grossKeatingAt q ⟨0, 2 * m + 1, a₃⟩ ε =
      ∑ i ∈ range (m + 1), ((2 * (m : ℤ) + 1 + (a₃ : ℤ)) - 4 * (i : ℤ)) * q ^ i := by
  have hm : (⟨0, 2 * m + 1, a₃⟩ : ValuationTriple).first +
      (⟨0, 2 * m + 1, a₃⟩ : ValuationTriple).second = 2 * m + 1 := by
    dsimp only
    omega
  rw [grossKeatingAt_of_odd q ⟨0, 2 * m + 1, a₃⟩ m hm ε, gkLowerSum_zero_first, zero_add]
  unfold gkMiddleSum
  rw [Nat.Ico_zero_eq_range]
  refine sum_congr rfl fun i _ ↦ ?_
  push_cast
  ring

/-- Evaluation on `ramifiedOddTriple = (0, 1, 2)` giving `GK_q(0, 1, 2, ε) = 3` for every `q` and
`ε`. -/
@[scoped simp] theorem grossKeatingAt_ramifiedOddTriple (q ε : ℤ) :
    grossKeatingAt q ramifiedOddTriple ε = 3 := by
  simpa [ramifiedOddTriple] using grossKeatingAt_zero_odd q 0 2 ε

/-- Explicit `ε`-independence of `grossKeatingAt q ⟨0, a₂, a₃⟩ ε` whenever `a₂` is odd. -/
theorem grossKeatingAt_zero_first_odd_indep_eps (q : ℤ) (a₂ a₃ : ℕ) (ha₂ : Odd a₂) (ε₁ ε₂ : ℤ) :
    grossKeatingAt q ⟨0, a₂, a₃⟩ ε₁ = grossKeatingAt q ⟨0, a₂, a₃⟩ ε₂ :=
  grossKeatingAt_odd_indep_eps q ⟨0, a₂, a₃⟩ (by simpa using ha₂) ε₁ ε₂

/-- Unramified unit-endomorphism specialization `a₁ = 0` in even parity `a₂ = 2m` with odd `a₃ =
2k + 1` and anisotropic sign `ε = -1` (matching the quasi-canonical lifting length formula of
Gross 1986). -/
theorem grossKeatingAt_zero_even_neg_one (q : ℤ) (m k : ℕ) :
    grossKeatingAt q ⟨0, 2 * m, 2 * k + 1⟩ (-1) =
      (∑ i ∈ range m, ((2 * (m : ℤ) + 2 * (k : ℤ) + 1) - 4 * (i : ℤ)) * q ^ i) +
        ((k : ℤ) - (m : ℤ) + 1) * q ^ m := by
  have hm : (⟨0, 2 * m, 2 * k + 1⟩ : ValuationTriple).first +
      (⟨0, 2 * m, 2 * k + 1⟩ : ValuationTriple).second = 2 * m := by
    dsimp only
    omega
  rw [grossKeatingAt_of_even q ⟨0, 2 * m, 2 * k + 1⟩ m hm (-1), gkLowerSum_zero_first, zero_add]
  have hmid : gkMiddleSum q ⟨0, 2 * m, 2 * k + 1⟩ m =
      ∑ i ∈ range m, ((2 * (m : ℤ) + 2 * (k : ℤ) + 1) - 4 * (i : ℤ)) * q ^ i := by
    unfold gkMiddleSum
    rw [Nat.Ico_zero_eq_range]
    refine sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  have hev : Even ((⟨0, 2 * m, 2 * k + 1⟩ : ValuationTriple).first +
      (⟨0, 2 * m, 2 * k + 1⟩ : ValuationTriple).second) := by
    refine ⟨m, ?_⟩
    dsimp only
    omega
  have hodd : Odd (detValuation ⟨0, 2 * m, 2 * k + 1⟩) := by
    refine ⟨m + k, ?_⟩
    rw [detValuation_mk]
    omega
  have htop2 : 2 * gkEvenTopTerm q ⟨0, 2 * m, 2 * k + 1⟩ m (-1) =
      2 * (((k : ℤ) - (m : ℤ) + 1) * q ^ m) := by
    rw [two_mul_gkEvenTopTerm_neg_one q ⟨0, 2 * m, 2 * k + 1⟩ m hev hodd]
    push_cast
    ring
  have htop : gkEvenTopTerm q ⟨0, 2 * m, 2 * k + 1⟩ m (-1) = ((k : ℤ) - (m : ℤ) + 1) * q ^ m :=
    mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) htop2
  rw [hmid, htop]

/-- Canonical-lifting (`m = 0`) specialization `GK_q(0, 0, 2k + 1, -1) = k + 1`, independent of
`q`. -/
theorem grossKeatingAt_zero_zero_odd_neg_one (q : ℤ) (k : ℕ) :
    grossKeatingAt q ⟨0, 0, 2 * k + 1⟩ (-1) = (k : ℤ) + 1 := by
  simpa using grossKeatingAt_zero_even_neg_one q 0 k

/-- Minimal transverse anisotropic intersection `GK_q(0, 0, 1, -1) = 1` at the base triple
`baseAnisotropicTriple = (0, 0, 1)`. -/
@[scoped simp] theorem grossKeatingAt_baseAnisotropic_neg_one (q : ℤ) :
    grossKeatingAt q baseAnisotropicTriple (-1) = 1 := by
  simpa [baseAnisotropicTriple] using grossKeatingAt_zero_zero_odd_neg_one q 0

/-- Split isotropic vanishing `GK_q(0, 0, a₃, 1) = 0` for every `a₃ : ℕ` and base `q : ℤ`. -/
@[scoped simp] theorem grossKeatingAt_zero_zero_split_one (q : ℤ) (a₃ : ℕ) :
    grossKeatingAt q ⟨0, 0, a₃⟩ 1 = 0 := by
  rw [grossKeatingAt_of_even q ⟨0, 0, a₃⟩ 0 rfl 1]
  simp [gkMiddleSum]

/-- In particular, at the minimal odd-sum triple `(0, 0, 1)` with split sign `ε = 1`, the
Gross–Keating invariant vanishes identically: `GK_q(0, 0, 1, 1) = 0`. -/
theorem grossKeatingAt_baseAnisotropic_split_one (q : ℤ) :
    grossKeatingAt q baseAnisotropicTriple 1 = 0 := grossKeatingAt_zero_zero_split_one q 1

/-- Unscaled (`q = 1`) closed polynomial evaluation of the unramified Gross (1986) formula:
`GK₁(0, 2m, 2k + 1, -1) = (2m + 1)(k + 1)`. -/
theorem grossKeatingAt_one_zero_even_neg_one (m k : ℕ) :
    grossKeatingAt 1 ⟨0, 2 * m, 2 * k + 1⟩ (-1) = (2 * (m : ℤ) + 1) * ((k : ℤ) + 1) := by
  rw [grossKeatingAt_zero_even_neg_one 1 m k]
  induction m with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hsum_step :
        (∑ x ∈ range n, ((2 * ((n : ℤ) + 1) + 2 * (k : ℤ) + 1) - 4 * (x : ℤ)) * (1 : ℤ) ^ x) =
          (∑ x ∈ range n, ((2 * (n : ℤ) + 2 * (k : ℤ) + 1) - 4 * (x : ℤ)) * (1 : ℤ) ^ x) +
            2 * (n : ℤ) := by
      have hsplit : ∀ x : ℕ, ((2 * ((n : ℤ) + 1) + 2 * (k : ℤ) + 1) - 4 * (x : ℤ)) * (1 : ℤ) ^ x =
            ((2 * (n : ℤ) + 2 * (k : ℤ) + 1) - 4 * (x : ℤ)) * (1 : ℤ) ^ x + 2 := fun x ↦ by
        simp only [one_pow, mul_one]
        ring
      simp_rw [hsplit, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      ring
    push_cast at ih ⊢
    rw [hsum_step]
    simp only [one_pow, mul_one] at ih ⊢
    linear_combination ih

/-- Rational closed-form geometric-series formula over `ℚ` for the Gross (1986) quasi-canonical
lifting length `GK_q(0, 2m, 2k + 1, -1)` whenever `(q : ℚ) - 1 ≠ 0`. -/
theorem grossKeatingAt_zero_even_rat_closed (q : ℤ) (m k : ℕ) (hq : (q : ℚ) - 1 ≠ 0) :
    (grossKeatingAt q ⟨0, 2 * m, 2 * k + 1⟩ (-1) : ℚ) =
      (((k : ℤ) - (m : ℤ) + 1 : ℚ) * (q : ℚ) ^ (m + 2) + 3 * (q : ℚ) ^ (m + 1) -
        ((k : ℤ) - (m : ℤ) : ℚ) * (q : ℚ) ^ m - (2 * (m : ℤ) + 2 * (k : ℤ) + 5 : ℚ) * (q : ℚ) +
        (2 * (m : ℤ) + 2 * (k : ℤ) + 1 : ℚ)) / ((q : ℚ) - 1) ^ 2 := by
  have hq2 : ((q : ℚ) - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hq
  rw [eq_div_iff hq2, grossKeatingAt_zero_even_neg_one]
  push_cast
  induction m with
  | zero =>
    simp
    ring
  | succ n ih =>
    rw [sum_range_succ]
    have hshift :
        (∑ i ∈ range n, ((2 * ((n : ℚ) + 1) + 2 * (k : ℚ) + 1) - 4 * (i : ℚ)) * (q : ℚ) ^ i) =
          (∑ i ∈ range n, ((2 * (n : ℚ) + 2 * (k : ℚ) + 1) - 4 * (i : ℚ)) * (q : ℚ) ^ i) +
            2 * ∑ i ∈ range n, (q : ℚ) ^ i := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      ring
    have hgeom : (2 * ∑ i ∈ range n, (q : ℚ) ^ i) * ((q : ℚ) - 1) = 2 * ((q : ℚ) ^ n - 1) := by
      have hg := geom_sum_mul (q : ℚ) n
      linear_combination 2 * hg
    push_cast at ih ⊢
    rw [hshift]
    calc ((∑ i ∈ range n, (2 * (n : ℚ) + 2 * (k : ℚ) + 1 - 4 * (i : ℚ)) * (q : ℚ) ^ i +
          2 * ∑ i ∈ range n, (q : ℚ) ^ i +
          (2 * ((n : ℚ) + 1) + 2 * (k : ℚ) + 1 - 4 * (n : ℚ)) * (q : ℚ) ^ n) +
          ((k : ℚ) - ((n : ℚ) + 1) + 1) * (q : ℚ) ^ (n + 1)) * ((q : ℚ) - 1) ^ 2
          = ((∑ i ∈ range n, (2 * (n : ℚ) + 2 * (k : ℚ) + 1 - 4 * (i : ℚ)) * (q : ℚ) ^ i +
              ((k : ℚ) - (n : ℚ) + 1) * (q : ℚ) ^ n) * ((q : ℚ) - 1) ^ 2) +
            ((2 * ∑ i ∈ range n, (q : ℚ) ^ i) * ((q : ℚ) - 1)) * ((q : ℚ) - 1) +
            ((2 * ((n : ℚ) + 1) + 2 * (k : ℚ) + 1 - 4 * (n : ℚ) -
                ((k : ℚ) - (n : ℚ) + 1)) * (q : ℚ) ^ n +
              ((k : ℚ) - ((n : ℚ) + 1) + 1) * (q : ℚ) ^ (n + 1)) * ((q : ℚ) - 1) ^ 2 := by ring
      _ = (((k : ℚ) - ((n : ℚ) + 1) + 1) * (q : ℚ) ^ (n + 1 + 2) + 3 * (q : ℚ) ^ (n + 1 + 1) -
            ((k : ℚ) - ((n : ℚ) + 1)) * (q : ℚ) ^ (n + 1) -
            (2 * ((n : ℚ) + 1) + 2 * (k : ℚ) + 5) * (q : ℚ) +
            (2 * ((n : ℚ) + 1) + 2 * (k : ℚ) + 1)) := by
          rw [ih, hgeom]
          ring

/-! ### 5. Kudla–Rapoport Section 5 Horizontal Induction in `a₃` -/
/-- The Kudla–Rapoport two-step horizontal increment `Δ_q(a₁, a₂, ε)` describing the growth of
`grossKeatingAt q ⟨a₁, a₂, a₃⟩ ε` under `a₃ ↦ a₃ + 2`, completely independent of `a₃`. -/
def gkHorizontalStep (q : ℤ) (a₁ a₂ : ℕ) (ε : ℤ) : ℤ :=
  let s₁ := 2 * ∑ i ∈ range a₁, ((i : ℤ) + 1) * q ^ i
  if Even (a₁ + a₂) then
    let m := (a₁ + a₂) / 2
    s₁ + 2 * ((a₁ : ℤ) + 1) * (∑ i ∈ Ico a₁ m, q ^ i) + ((1 - ε) * ((a₁ : ℤ) + 1)) / 2 * q ^ m
  else
    let m := (a₁ + a₂ + 1) / 2
    s₁ + 2 * ((a₁ : ℤ) + 1) * (∑ i ∈ Ico a₁ m, q ^ i)

/-- One-step horizontal difference identity in the odd-parity case `Odd (a₁ + a₂)`: `GK_q(a₁, a₂,
a₃ + 2, ε) - GK_q(a₁, a₂, a₃, ε) = gkHorizontalStep q a₁ a₂ ε`. -/
theorem grossKeatingAt_add_two_third_odd (q : ℤ) (a₁ a₂ a₃ : ℕ) (hodd : Odd (a₁ + a₂)) (ε : ℤ) :
    grossKeatingAt q ⟨a₁, a₂, a₃ + 2⟩ ε - grossKeatingAt q ⟨a₁, a₂, a₃⟩ ε =
      gkHorizontalStep q a₁ a₂ ε := by
  rcases hodd with ⟨m, hm⟩
  rw [grossKeatingAt_of_odd q ⟨a₁, a₂, a₃ + 2⟩ m hm ε,
    grossKeatingAt_of_odd q ⟨a₁, a₂, a₃⟩ m hm ε]
  unfold gkHorizontalStep gkLowerSum gkMiddleSum
  have hnev : ¬ Even (a₁ + a₂) := by
    rintro ⟨k, hk⟩
    omega
  have hmdiv : (a₁ + a₂ + 1) / 2 = m + 1 := by omega
  rw [ite_eq_right hnev, hmdiv]
  have hlow :
      (∑ i ∈ range a₁, ((i : ℤ) + 1) * ((a₁ : ℤ) + (a₂ : ℤ) + ((a₃ + 2 : ℕ) : ℤ) - 3 * (i : ℤ)) *
          q ^ i) -
        (∑ i ∈ range a₁, ((i : ℤ) + 1) * ((a₁ : ℤ) + (a₂ : ℤ) + (a₃ : ℤ) - 3 * (i : ℤ)) *
          q ^ i) = 2 * ∑ i ∈ range a₁, ((i : ℤ) + 1) * q ^ i := by
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  have hmid : (∑ i ∈ Ico a₁ (m + 1),
          ((a₁ : ℤ) + 1) * (2 * (a₁ : ℤ) + (a₂ : ℤ) + ((a₃ + 2 : ℕ) : ℤ) - 4 * (i : ℤ)) * q ^ i) -
        (∑ i ∈ Ico a₁ (m + 1),
          ((a₁ : ℤ) + 1) * (2 * (a₁ : ℤ) + (a₂ : ℤ) + (a₃ : ℤ) - 4 * (i : ℤ)) * q ^ i) =
      2 * ((a₁ : ℤ) + 1) * ∑ i ∈ Ico a₁ (m + 1), q ^ i := by
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  linear_combination hlow + hmid

/-- One-step horizontal difference identity in the even-parity incoherent case `Even (a₁ + a₂)`,
`Odd (a₁ + a₂ + a₃)`, and `IsEpsilonSign ε`: `GK_q(a₁, a₂, a₃ + 2, ε) - GK_q(a₁, a₂, a₃, ε) =
gkHorizontalStep q a₁ a₂ ε`. -/
theorem grossKeatingAt_add_two_third_even (q : ℤ) (a₁ a₂ a₃ : ℕ)
    (heven : Even (a₁ + a₂)) (hodd : Odd (a₁ + a₂ + a₃)) (ε : ℤ) (hε : IsEpsilonSign ε) :
    grossKeatingAt q ⟨a₁, a₂, a₃ + 2⟩ ε - grossKeatingAt q ⟨a₁, a₂, a₃⟩ ε =
      gkHorizontalStep q a₁ a₂ ε := by
  obtain ⟨m, hm2⟩ : ∃ m : ℕ, a₁ + a₂ = 2 * m := by
    rcases heven with ⟨m, hm⟩
    exact ⟨m, by omega⟩
  rw [grossKeatingAt_of_even q ⟨a₁, a₂, a₃ + 2⟩ m hm2 ε,
    grossKeatingAt_of_even q ⟨a₁, a₂, a₃⟩ m hm2 ε]
  unfold gkHorizontalStep
  have hmdiv : (a₁ + a₂) / 2 = m := by omega
  rw [ite_eq_left heven, hmdiv]
  have hlow : gkLowerSum q ⟨a₁, a₂, a₃ + 2⟩ - gkLowerSum q ⟨a₁, a₂, a₃⟩ =
      2 * ∑ i ∈ range a₁, ((i : ℤ) + 1) * q ^ i := by
    unfold gkLowerSum
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  have hmid : gkMiddleSum q ⟨a₁, a₂, a₃ + 2⟩ m - gkMiddleSum q ⟨a₁, a₂, a₃⟩ m =
      2 * ((a₁ : ℤ) + 1) * ∑ i ∈ Ico a₁ m, q ^ i := by
    unfold gkMiddleSum
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  have htop : gkEvenTopTerm q ⟨a₁, a₂, a₃ + 2⟩ m ε - gkEvenTopTerm q ⟨a₁, a₂, a₃⟩ m ε =
      ((1 - ε) * ((a₁ : ℤ) + 1)) / 2 * q ^ m := by
    rcases hε with rfl | rfl
    · have hodd_shift : Odd (detValuation ⟨a₁, a₂, a₃ + 2⟩) := by
        rcases hodd with ⟨s, hs⟩
        refine ⟨s + 1, ?_⟩
        rw [detValuation_mk]
        omega
      have ht1 := two_mul_gkEvenTopTerm_neg_one q ⟨a₁, a₂, a₃ + 2⟩ m heven hodd_shift
      have ht0 := two_mul_gkEvenTopTerm_neg_one q ⟨a₁, a₂, a₃⟩ m heven
        (by simpa [detValuation] using hodd)
      have hsub2 : 2 * (gkEvenTopTerm q ⟨a₁, a₂, a₃ + 2⟩ m (-1) -
          gkEvenTopTerm q ⟨a₁, a₂, a₃⟩ m (-1)) = 2 * (((a₁ : ℤ) + 1) * q ^ m) := by
        push_cast at ht1
        linear_combination ht1 - ht0
      have hsub1 : gkEvenTopTerm q ⟨a₁, a₂, a₃ + 2⟩ m (-1) -
          gkEvenTopTerm q ⟨a₁, a₂, a₃⟩ m (-1) = ((a₁ : ℤ) + 1) * q ^ m :=
        mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hsub2
      have hrhs : ((1 - (-1 : ℤ)) * ((a₁ : ℤ) + 1)) / 2 = (a₁ : ℤ) + 1 := by
        rw [show (1 - (-1 : ℤ)) * ((a₁ : ℤ) + 1) = 2 * ((a₁ : ℤ) + 1) by ring]
        exact Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)
      rw [hsub1, hrhs]
    · simp
  linear_combination hlow + hmid + htop

/-- Unified Kudla–Rapoport horizontal induction theorem for any incoherent triple: shifting `a₃ ↦
a₃ + 2` adds `gkHorizontalStep q a₁ a₂ (-1)`. -/
theorem grossKeatingAt_add_two_third_incoherent (q : ℤ) (a₁ a₂ a₃ : ℕ)
    (hinc : IsIncoherentTriple ⟨a₁, a₂, a₃⟩) : grossKeatingAt q ⟨a₁, a₂, a₃ + 2⟩ (-1) =
      grossKeatingAt q ⟨a₁, a₂, a₃⟩ (-1) + gkHorizontalStep q a₁ a₂ (-1) := by
  have hdiff : grossKeatingAt q ⟨a₁, a₂, a₃ + 2⟩ (-1) -
      grossKeatingAt q ⟨a₁, a₂, a₃⟩ (-1) = gkHorizontalStep q a₁ a₂ (-1) := by
    rcases Nat.even_or_odd (a₁ + a₂) with hev | hodd
    · exact grossKeatingAt_add_two_third_even q a₁ a₂ a₃ hev
        (by simpa [detValuation] using hinc.2) (-1) isEpsilonSign_neg_one
    · exact grossKeatingAt_add_two_third_odd q a₁ a₂ a₃ hodd (-1)
  linear_combination hdiff

/-- Multi-step horizontal iteration `a₃ ↦ a₃ + 2 * r` on incoherent triples. -/
theorem grossKeatingAt_horizontal_iter (q : ℤ) (a₁ a₂ a₃ r : ℕ)
    (hinc : IsIncoherentTriple ⟨a₁, a₂, a₃⟩) : grossKeatingAt q ⟨a₁, a₂, a₃ + 2 * r⟩ (-1) =
      grossKeatingAt q ⟨a₁, a₂, a₃⟩ (-1) + (r : ℤ) * gkHorizontalStep q a₁ a₂ (-1) := by
  induction r with
  | zero => simp
  | succ k ih =>
    have hsort_k : IsSortedTriple ⟨a₁, a₂, a₃ + 2 * k⟩ := by
      have h12 : a₁ ≤ a₂ := hinc.1.1
      have h23 : a₂ ≤ a₃ := hinc.1.2
      change a₁ ≤ a₂ ∧ a₂ ≤ a₃ + 2 * k
      exact ⟨h12, by omega⟩
    have hodd_k : Odd (detValuation ⟨a₁, a₂, a₃ + 2 * k⟩) := by
      rcases hinc.2 with ⟨s, hs⟩
      rw [detValuation_mk] at hs ⊢
      exact ⟨s + k, by omega⟩
    have hstep := grossKeatingAt_add_two_third_incoherent q a₁ a₂ (a₃ + 2 * k) ⟨hsort_k, hodd_k⟩
    rw [show a₃ + 2 * (k + 1) = (a₃ + 2 * k) + 2 by omega, hstep, ih]
    push_cast
    ring

/-- Closed evaluation at `q = 1`: for every sorted pair `a₁ ≤ a₂` (in both parities of `a₁ + a₂`),
`gkHorizontalStep 1 a₁ a₂ (-1) = (a₁ + 1)(a₂ + 1)`. -/
theorem gkHorizontalStep_one_eq_mul (a₁ a₂ : ℕ) (hle : a₁ ≤ a₂) :
    gkHorizontalStep 1 a₁ a₂ (-1) = ((a₁ : ℤ) + 1) * ((a₂ : ℤ) + 1) := by
  have hsum_range : ∀ n : ℕ, 2 * (∑ i ∈ range n, ((i : ℤ) + 1) * (1 : ℤ) ^ i) =
      (n : ℤ) * ((n : ℤ) + 1) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, mul_add]
      push_cast at ih ⊢
      simp only [one_pow, mul_one] at ih ⊢
      linear_combination ih
  unfold gkHorizontalStep
  split_ifs with hev
  · rcases hev with ⟨m, hm⟩
    have hmdiv : (a₁ + a₂) / 2 = m := by omega
    have ha₁m : a₁ ≤ m := by omega
    rw [hmdiv, hsum_range a₁]
    simp only [one_pow, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    have hsub : ((m - a₁ : ℕ) : ℤ) = (m : ℤ) - (a₁ : ℤ) := Int.ofNat_sub ha₁m
    have htop : ((1 - (-1 : ℤ)) * ((a₁ : ℤ) + 1)) / 2 = (a₁ : ℤ) + 1 := by
      rw [show (1 - (-1 : ℤ)) * ((a₁ : ℤ) + 1) = 2 * ((a₁ : ℤ) + 1) by ring]
      exact Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)
    have hm_int : 2 * (m : ℤ) = (a₁ : ℤ) + (a₂ : ℤ) := by omega
    rw [hsub, htop]
    linear_combination ((a₁ : ℤ) + 1) * hm_int
  · have hodd : Odd (a₁ + a₂) := Nat.not_even_iff_odd.mp hev
    rcases hodd with ⟨m, hm⟩
    have hmdiv : (a₁ + a₂ + 1) / 2 = m + 1 := by omega
    rw [hmdiv, hsum_range a₁]
    simp only [one_pow, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    have hsub : ((m + 1 - a₁ : ℕ) : ℤ) = (m : ℤ) + 1 - (a₁ : ℤ) := by omega
    have hm_int : 2 * (m : ℤ) + 1 = (a₁ : ℤ) + (a₂ : ℤ) := by omega
    rw [hsub]
    linear_combination ((a₁ : ℤ) + 1) * hm_int

/-- Strict positivity and sharp lower bound `(a₁ + 1)(a₂ + 1) ≤ gkHorizontalStep q a₁ a₂ (-1)` for
every `q ≥ 1` and `a₁ ≤ a₂`. -/
theorem mul_le_gkHorizontalStep (q : ℤ) (hq : 1 ≤ q) (a₁ a₂ : ℕ) (hle : a₁ ≤ a₂) :
    ((a₁ : ℤ) + 1) * ((a₂ : ℤ) + 1) ≤ gkHorizontalStep q a₁ a₂ (-1) := by
  rw [← gkHorizontalStep_one_eq_mul a₁ a₂ hle]
  unfold gkHorizontalStep
  have hpow : ∀ i : ℕ, (1 : ℤ) ^ i ≤ q ^ i := fun i ↦ by
    rw [one_pow]
    exact one_le_pow₀ hq
  have hs1 : 2 * (∑ i ∈ range a₁, ((i : ℤ) + 1) * (1 : ℤ) ^ i) ≤
      2 * (∑ i ∈ range a₁, ((i : ℤ) + 1) * q ^ i) := mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpow i) (by positivity)) (by decide)
  split_ifs with hev
  · have hs2 : 2 * ((a₁ : ℤ) + 1) * (∑ i ∈ Ico a₁ ((a₁ + a₂) / 2), (1 : ℤ) ^ i) ≤
        2 * ((a₁ : ℤ) + 1) * (∑ i ∈ Ico a₁ ((a₁ + a₂) / 2), q ^ i) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ hpow i) (by positivity)
    have htop_nn : 0 ≤ ((1 - (-1 : ℤ)) * ((a₁ : ℤ) + 1)) / 2 := by
      rw [show (1 - (-1 : ℤ)) * ((a₁ : ℤ) + 1) = 2 * ((a₁ : ℤ) + 1) by ring,
        Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
      positivity
    have htop := mul_le_mul_of_nonneg_left (hpow ((a₁ + a₂) / 2)) htop_nn
    linarith
  · have hs2 : 2 * ((a₁ : ℤ) + 1) * (∑ i ∈ Ico a₁ ((a₁ + a₂ + 1) / 2), (1 : ℤ) ^ i) ≤
        2 * ((a₁ : ℤ) + 1) * (∑ i ∈ Ico a₁ ((a₁ + a₂ + 1) / 2), q ^ i) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ hpow i) (by positivity)
    linarith

/-! ### 6. Strict Positivity, Artin Quotient Realizations, and Sharpness -/

private theorem gkLowerSum_nonneg (q : ℤ) (hq : 0 ≤ q) (t : ValuationTriple)
    (hsort : IsSortedTriple t) : 0 ≤ gkLowerSum q t := by
  unfold gkLowerSum
  refine sum_nonneg fun i hi ↦ ?_
  have hi_lt : i < t.first := mem_range.mp hi
  have h12 := hsort.1
  have h23 := hsort.2
  have h2 : 0 ≤ (t.first : ℤ) + (t.second : ℤ) + (t.third : ℤ) - 3 * (i : ℤ) := by omega
  exact mul_nonneg (mul_nonneg (by positivity) h2) (pow_nonneg hq i)

private theorem gkLowerSum_ge_det_of_pos (q : ℤ) (hq : 1 ≤ q) (t : ValuationTriple)
    (hsort : IsSortedTriple t) (hpos : 1 ≤ t.first) : (detValuation t : ℤ) ≤ gkLowerSum q t := by
  unfold gkLowerSum detValuation
  obtain ⟨k, hk⟩ : ∃ k : ℕ, t.first = k + 1 := ⟨t.first - 1, by omega⟩
  rw [hk, sum_range_succ']
  have hrest : 0 ≤ ∑ x ∈ range k, (((x + 1 : ℕ) : ℤ) + 1) *
        (((k + 1 : ℕ) : ℤ) + (t.second : ℤ) + (t.third : ℤ) - 3 * ((x + 1 : ℕ) : ℤ)) *
        q ^ (x + 1) := by
    refine sum_nonneg fun x hx ↦ ?_
    have hx_lt : x < k := mem_range.mp hx
    have h12 := hsort.1
    have h23 := hsort.2
    have h2 : 0 ≤ ((k + 1 : ℕ) : ℤ) + (t.second : ℤ) + (t.third : ℤ) -
        3 * ((x + 1 : ℕ) : ℤ) := by omega
    exact mul_nonneg (mul_nonneg (by positivity) h2) (pow_nonneg (by linarith) _)
  simp only [Nat.cast_zero, zero_add, mul_zero, sub_zero, one_mul, pow_zero, mul_one]
  push_cast at hrest ⊢
  linarith

private theorem gkMiddleSum_zero_first_ge (q : ℤ) (hq : 0 ≤ q) (t : ValuationTriple)
    (hf0 : t.first = 0) (bound : ℕ) (hb : 1 ≤ bound)
    (hbound : 4 * (bound - 1) ≤ t.second + t.third) :
    (t.second : ℤ) + (t.third : ℤ) ≤ gkMiddleSum q t bound := by
  unfold gkMiddleSum
  rw [hf0, Nat.Ico_zero_eq_range]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, bound = k + 1 := ⟨bound - 1, by omega⟩
  rw [hk, sum_range_succ']
  have hrest : 0 ≤ ∑ x ∈ range k, ((0 : ℤ) + 1) *
        (2 * (0 : ℤ) + (t.second : ℤ) + (t.third : ℤ) - 4 * ((x + 1 : ℕ) : ℤ)) * q ^ (x + 1) := by
    refine sum_nonneg fun x hx ↦ ?_
    have hx_lt : x < k := mem_range.mp hx
    have hlin : 0 ≤ 2 * (0 : ℤ) + (t.second : ℤ) + (t.third : ℤ) -
        4 * ((x + 1 : ℕ) : ℤ) := by omega
    exact mul_nonneg (mul_nonneg (by positivity) hlin) (pow_nonneg hq _)
  simp only [Nat.cast_zero, zero_add, one_mul, mul_zero, sub_zero, pow_zero, mul_one] at hrest ⊢
  linarith

/-- Sharp linear growth lower bound in `a₃`: for every `q ≥ 1` and every incoherent triple `t =
(a₁, a₂, a₃)`, `a₃ + 1 ≤ 2 * grossKeatingAt q t (-1)` (achieved with equality at `(0, 0, 2k +
1)`). -/
theorem two_mul_grossKeatingAt_ge_third_add_one (q : ℤ) (hq : 1 ≤ q) (t : ValuationTriple)
    (hinc : IsIncoherentTriple t) : (t.third : ℤ) + 1 ≤ 2 * grossKeatingAt q t (-1) := by
  have hq0 : 0 ≤ q := by linarith
  have h12 : t.first ≤ t.second := hinc.1.1
  have h23 : t.second ≤ t.third := hinc.1.2
  have hlow_nn := gkLowerSum_nonneg q hq0 t hinc.1
  rcases Nat.even_or_odd (t.first + t.second) with hev | hodd
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, t.first + t.second = 2 * m := by
      rcases hev with ⟨m, hm⟩
      exact ⟨m, by omega⟩
    rw [grossKeatingAt_of_even q t m hm (-1)]
    have htop2 := two_mul_gkEvenTopTerm_neg_one q t m hev hinc.2
    have hcoef_nn : 0 ≤ ((t.first : ℤ) + 1) * ((t.third : ℤ) - (t.second : ℤ) + 1) :=
      mul_nonneg (by positivity) (by omega)
    have htop_ge : ((t.first : ℤ) + 1) * ((t.third : ℤ) - (t.second : ℤ) + 1) ≤
        2 * gkEvenTopTerm q t m (-1) := by
      rw [htop2]
      calc ((t.first : ℤ) + 1) * ((t.third : ℤ) - (t.second : ℤ) + 1)
            = ((t.first : ℤ) + 1) * ((t.third : ℤ) - (t.second : ℤ) + 1) * 1 := by ring
        _ ≤ ((t.first : ℤ) + 1) * ((t.third : ℤ) - (t.second : ℤ) + 1) * q ^ m :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hq) hcoef_nn
    have hmid_nn : 0 ≤ gkMiddleSum q t m := by
      unfold gkMiddleSum
      refine sum_nonneg fun i hi ↦ ?_
      have hi_lt : i < m := (mem_Ico.mp hi).2
      exact mul_nonneg (mul_nonneg (by positivity) (by omega)) (pow_nonneg hq0 i)
    by_cases hm0 : m = 0
    · have hf0 : t.first = 0 := by omega
      have hs0 : t.second = 0 := by omega
      rw [hf0, hs0] at htop_ge
      simp only [Nat.cast_zero, zero_add, sub_zero, one_mul] at htop_ge
      linarith
    · by_cases hf0 : t.first = 0
      · have hmid_ge := gkMiddleSum_zero_first_ge q hq0 t hf0 m (by omega) (by omega)
        have hs_ge2 : (2 : ℤ) ≤ (t.second : ℤ) := by omega
        linarith
      · have hlow_ge := gkLowerSum_ge_det_of_pos q hq t hinc.1 (by omega)
        have hdet_ge : (t.third : ℤ) + 1 ≤ (detValuation t : ℤ) := by
          unfold detValuation
          omega
        linarith
  · rcases hodd with ⟨m, hm⟩
    rw [grossKeatingAt_of_odd q t m hm (-1)]
    by_cases hf0 : t.first = 0
    · have hmid_ge := gkMiddleSum_zero_first_ge q hq0 t hf0 (m + 1) (by omega) (by omega)
      have hs_ge1 : (1 : ℤ) ≤ (t.second : ℤ) := by omega
      linarith
    · have hmid_nn : 0 ≤ gkMiddleSum q t (m + 1) := by
        unfold gkMiddleSum
        refine sum_nonneg fun i hi ↦ ?_
        have hi_lt : i < m + 1 := (mem_Ico.mp hi).2
        exact mul_nonneg (mul_nonneg (by positivity) (by omega)) (pow_nonneg hq0 i)
      have hlow_ge := gkLowerSum_ge_det_of_pos q hq t hinc.1 (by omega)
      have hdet_ge : (t.third : ℤ) + 1 ≤ (detValuation t : ℤ) := by
        unfold detValuation
        omega
      linarith

/-- **Strict Positivity of Incoherent Gross–Keating Invariants**: for every `q ≥ 1` and every
incoherent triple `t = (a₁, a₂, a₃)` (`a₁ ≤ a₂ ≤ a₃` and `a₁ + a₂ + a₃` odd), `1 ≤ grossKeatingAt
q t (-1)`. -/
theorem one_le_grossKeatingAt_of_incoherent (q : ℤ) (hq : 1 ≤ q) (t : ValuationTriple)
    (hinc : IsIncoherentTriple t) : 1 ≤ grossKeatingAt q t (-1) := by
  have h2 := two_mul_grossKeatingAt_ge_third_add_one q hq t hinc
  have h3_pos : 1 ≤ t.third := by
    have h12 := hinc.1.1
    have h23 := hinc.1.2
    rcases hinc.2 with ⟨k, hk⟩
    unfold detValuation at hk
    omega
  omega

/-- Finiteness instance for the Artin quotient ring `ℤ ⧸ Ideal.span {(p : ℤ) ^ n}` at a prime `p`.
-/
scoped instance instFiniteQuotientSpanPrimePow (p n : ℕ) [Fact (Nat.Prime p)] :
    Finite (ℤ ⧸ Ideal.span {(p : ℤ) ^ n}) := by
  have hp0 : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : Nat.Prime p).ne_zero⟩
  have heq : Ideal.span {(p : ℤ) ^ n} = Ideal.span {((p ^ n : ℕ) : ℤ)} := by rw [Nat.cast_pow]
  rw [heq]
  exact Finite.of_equiv (ZMod (p ^ n)) (Int.quotientSpanNatEquivZMod (p ^ n)).symm.toEquiv

/-- Exact cardinality `Nat.card (ℤ ⧸ Ideal.span {(p : ℤ) ^ n}) = p ^ n` for any prime `p` and
exponent `n : ℕ`. -/
theorem natCard_quotient_span_prime_pow (p n : ℕ) [Fact (Nat.Prime p)] :
    Nat.card (ℤ ⧸ Ideal.span {(p : ℤ) ^ n}) = p ^ n := by
  have hp0 : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : Nat.Prime p).ne_zero⟩
  have heq : Ideal.span {(p : ℤ) ^ n} = Ideal.span {((p ^ n : ℕ) : ℤ)} := by rw [Nat.cast_pow]
  rw [heq, Nat.card_congr (Int.quotientSpanNatEquivZMod (p ^ n)).toEquiv]
  exact Nat.card_zmod (p ^ n)

private theorem isSimpleModule_zmod_prime (p : ℕ) [Fact (Nat.Prime p)] :
    IsSimpleModule ℤ (ZMod p) := by
  rw [isSimpleModule_iff]
  refine { eq_bot_or_eq_top := fun N ↦ ?_ }
  by_cases hN : N = ⊥
  · exact Or.inl hN
  · right
    rw [eq_top_iff]
    obtain ⟨x, hxN, hx0⟩ : ∃ x ∈ N, x ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot hN
    intro y _
    have hmul : (((y * x⁻¹).val : ℤ) : ZMod p) * x = y := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
    have hsmul : ((y * x⁻¹).val : ℤ) • x = y := by rw [zsmul_eq_mul, hmul]
    rw [← hsmul]
    exact Submodule.smul_mem N ((y * x⁻¹).val : ℤ) hxN

/-- Exact `ℤ`-module Artin length `Module.length ℤ (ℤ ⧸ Ideal.span {(p : ℤ) ^ n}) = n` for every
prime `p` and exponent `n : ℕ`. -/
theorem length_quotient_span_prime_pow (p n : ℕ) [Fact (Nat.Prime p)] :
    Module.length ℤ (ℤ ⧸ Ideal.span {(p : ℤ) ^ n}) = (n : ℕ∞) := by
  induction n with
  | zero =>
    have htop : Ideal.span {(p : ℤ) ^ 0} = (⊤ : Ideal ℤ) := by
      simp [pow_zero, Ideal.span_singleton_one]
    rw [htop]
    have hsub : Subsingleton (ℤ ⧸ (⊤ : Ideal ℤ)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    exact @Module.length_eq_zero ℤ (ℤ ⧸ (⊤ : Ideal ℤ)) _ _ _ hsub
  | succ k ih =>
    let Ik : Ideal ℤ := Ideal.span {(p : ℤ) ^ k}
    let Ik1 : Ideal ℤ := Ideal.span {(p : ℤ) ^ (k + 1)}
    let Ip : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hle : Ik1 ≤ Ik := Ideal.span_singleton_le_span_singleton.mpr ⟨(p : ℤ), by ring⟩
    let proj : (ℤ ⧸ Ik1) →ₗ[ℤ] (ℤ ⧸ Ik) := Submodule.factor hle
    have hsurj : Function.Surjective proj := Submodule.factor_surjective hle
    let mulPk : ℤ →ₗ[ℤ] ℤ := LinearMap.mulLeft ℤ ((p : ℤ) ^ k)
    let incl : (ℤ ⧸ Ip) →ₗ[ℤ] (ℤ ⧸ Ik1) := Submodule.mapQ Ip Ik1 mulPk (by
        intro x hx
        rw [Submodule.mem_comap]
        change (p : ℤ) ^ k * x ∈ Ik1
        rcases Ideal.mem_span_singleton.mp hx with ⟨c, rfl⟩
        exact Ideal.mem_span_singleton.mpr ⟨c, by ring⟩)
    have hinj : Function.Injective incl := by
      intro a b hab
      obtain ⟨ra, rfl⟩ := Submodule.Quotient.mk_surjective Ip a
      obtain ⟨rb, rfl⟩ := Submodule.Quotient.mk_surjective Ip b
      have hdiff : incl (Submodule.Quotient.mk ra - Submodule.Quotient.mk rb) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact hab
      rw [← Submodule.Quotient.mk_sub] at hdiff
      change Submodule.Quotient.mk ((p : ℤ) ^ k * (ra - rb)) = (0 : ℤ ⧸ Ik1) at hdiff
      rw [Submodule.Quotient.mk_eq_zero] at hdiff
      rcases Ideal.mem_span_singleton.mp hdiff with ⟨c, hc⟩
      have hp0 : (p : ℤ) ^ k ≠ 0 :=
        pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero)
      have heq : ra - rb = (p : ℤ) * c := mul_left_cancel₀ hp0 (by linear_combination hc)
      exact (Submodule.Quotient.eq Ip).mpr (Ideal.mem_span_singleton.mpr ⟨c, heq⟩)
    have hexact : Function.Exact incl proj := by
      intro qz
      obtain ⟨rz, rfl⟩ := Submodule.Quotient.mk_surjective Ik1 qz
      change Submodule.Quotient.mk rz = (0 : ℤ ⧸ Ik) ↔
        (Submodule.Quotient.mk rz : ℤ ⧸ Ik1) ∈ Set.range incl
      rw [Submodule.Quotient.mk_eq_zero]
      constructor
      · intro hmem
        rcases Ideal.mem_span_singleton.mp hmem with ⟨c, rfl⟩
        exact ⟨Submodule.Quotient.mk c, rfl⟩
      · rintro ⟨w, hw⟩
        obtain ⟨rw0, rfl⟩ := Submodule.Quotient.mk_surjective Ip w
        change Submodule.Quotient.mk ((p : ℤ) ^ k * rw0) =
          (Submodule.Quotient.mk rz : ℤ ⧸ Ik1) at hw
        rw [Submodule.Quotient.eq] at hw
        rcases Ideal.mem_span_singleton.mp hw with ⟨d, hd⟩
        refine Ideal.mem_span_singleton.mpr ⟨rw0 - (p : ℤ) * d, ?_⟩
        linear_combination -hd
    have hlen1 : Module.length ℤ (ℤ ⧸ Ip) = 1 := by
      have hequiv : (ℤ ⧸ Ip) ≃ₗ[ℤ] ZMod p := (Int.quotientSpanNatEquivZMod p).toIntLinearEquiv
      rw [hequiv.length_eq]
      have hsimp : IsSimpleModule ℤ (ZMod p) := isSimpleModule_zmod_prime p
      exact @Module.length_eq_one ℤ (ZMod p) _ _ _ hsimp
    rw [Module.length_eq_add_of_exact incl proj hinj hsurj hexact, hlen1, ih]
    simp [Nat.cast_add, add_comm]

/-- **Kudla–Rapoport Artin Length Realization Bridge**: for every prime `p` and every incoherent
Gross–Keating valuation triple `t`, the positive integer `GK_p(t, -1)` is realized as the exact
`ℤ`-module Artin length of a non-trivial monogenic Artin quotient `ℤ ⧸ Ideal.span {(p : ℤ) ^ n}`
of cardinality `p ^ n`. -/
theorem exists_artin_quotient_for_incoherent (p : ℕ) [Fact (Nat.Prime p)]
    (t : ValuationTriple) (hinc : IsIncoherentTriple t) :
    ∃ n : ℕ, 1 ≤ n ∧ (n : ℤ) = grossKeatingAt (p : ℤ) t (-1) ∧
      Module.length ℤ (ℤ ⧸ Ideal.span {(p : ℤ) ^ n}) = (n : ℕ∞) ∧
      Nat.card (ℤ ⧸ Ideal.span {(p : ℤ) ^ n}) = p ^ n := by
  have hp1 : (1 : ℤ) ≤ (p : ℤ) := by
    have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    omega
  have hpos := one_le_grossKeatingAt_of_incoherent (p : ℤ) hp1 t hinc
  obtain ⟨n, hn⟩ : ∃ n : ℕ, grossKeatingAt (p : ℤ) t (-1) = (n : ℤ) :=
    Int.eq_ofNat_of_zero_le (by linarith)
  refine ⟨n, by omega, hn.symm, length_quotient_span_prime_pow p n,
    natCard_quotient_span_prime_pow p n⟩

/-- Sharpness counterexample for the odd determinant-valuation hypothesis: on the sorted even-sum
triple `(0, 0, 0)`, `grossKeatingAt (p : ℤ) ⟨0, 0, 0⟩ (-1) = 0`, violating `1 ≤ GK`. -/
theorem not_one_le_grossKeatingAt_even_zero (p : ℕ) :
    ¬ (1 ≤ grossKeatingAt (p : ℤ) ⟨0, 0, 0⟩ (-1)) := by
  rw [grossKeatingAt_of_even (p : ℤ) ⟨0, 0, 0⟩ 0 rfl (-1)]
  simp [gkLowerSum, gkMiddleSum, gkEvenTopTerm]

/-- Sharpness counterexample for the anisotropic sign `ε = -1`: on the incoherent triple `(0, 0,
1)` with split isotropic sign `ε = 1`, `grossKeatingAt (p : ℤ) ⟨0, 0, 1⟩ 1 = 0`. -/
theorem not_one_le_grossKeatingAt_split_sign (p : ℕ) :
    ¬ (1 ≤ grossKeatingAt (p : ℤ) baseAnisotropicTriple 1) := by
  rw [grossKeatingAt_baseAnisotropic_split_one]
  decide

/-- Sharpness counterexample for `1 ≤ q`: under the alternating base `q = -7` on the incoherent
triple `higherInertTriple = (0, 2, 3)`, `grossKeatingAt (-7) ⟨0, 2, 3⟩ (-1) = -2`, showing `1 ≤ q`
cannot be omitted in `one_le_grossKeatingAt_of_incoherent`. -/
theorem grossKeatingAt_alternating_sign_neg : grossKeatingAt (-7) higherInertTriple (-1) = -2 ∧
      ¬ (1 ≤ grossKeatingAt (-7) higherInertTriple (-1)) := by
  have hval : grossKeatingAt (-7) higherInertTriple (-1) = -2 := by
    simpa [higherInertTriple] using grossKeatingAt_zero_even_neg_one (-7) 1 1
  exact ⟨hval, by omega⟩

end AlgebraicGeometry.ArakelovGeometry.GrossKeatingTrip

end
