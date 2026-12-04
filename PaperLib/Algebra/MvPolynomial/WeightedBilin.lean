/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Multinomial
public import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic

/-!
# Monomial-Weighted Bilinear Forms, Shift-Adjoint Differential Operators, and Multi-Index Splittings

This module develops multiplicative monomial weights, diagonal weighted symmetric bilinear forms,
elementary variable-shift differential operators and their division-free polynomial adjoints,
iterated partial-derivative constant-term pairings on monomials, finite ordered multi-index
decompositions, and multiset multiplicity-factorial symmetry factors across `MvPolynomial`,
`Finsupp`, and `Multiset`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Multiplicative monomial weights and diagonal weighted bilinear forms**: for any index type
   `σ`, commutative semiring `R`, and per-variable weight `s : σ → R`, `monomialProdWeight s α`
   evaluates `∏ k ∈ α.support, s k ^ α k`, and `weightedBilin s` defines the symmetric `R`-bilinear
   pairing making distinct monomials orthogonal with diagonal weight `monomialProdWeight s α`,
   satisfying the monic cut-shift factorization and orthogonal monomial basis recovery over fields.
2. **Elementary variable-shift differential operators and iterated `pderiv` pairings**:
   `elementaryShift i j` applies `X j * pderiv i`, while `elementaryShiftAdjoint w i j` acts on
   monomials without division, satisfying the characteristic-free cleared-denominator adjoint
   identity `s i * weightedBilin s (elementaryShift i j p) q =
   weightedBilin s p (elementaryShiftAdjoint (s j) i j q)` and matching the differential quotient
   in characteristic zero; `foldlPderiv` computes sequential partial derivatives via
   `degreeFactorialProd` and Hasse derivatives.
3. **Finite ordered multi-index decompositions and multiset symmetry factors**:
   `Finsupp.orderedDecompositions n β` enumerates all `γ : Fin n → (σ →₀ ℕ)` summing to `β`, and
   `Multiset.countFactorialProd F` evaluates `∏ x ∈ F.toFinset, (F.count x)!`, satisfying the
   division-free tuple-counting and permutation-stabilizer cardinality identities.

## Main definitions

- `MvPolynomial.monomialProdWeight`: multiplicative monomial weight `∏ k ∈ α.support, s k ^ α k`.
- `MvPolynomial.weightedBilin`: symmetric `R`-bilinear form diagonal in the monomial basis with
  diagonal entries `monomialProdWeight s α`.
- `MvPolynomial.elementaryShift`, `MvPolynomial.elementaryShiftAdjoint`: elementary variable-shift
  derivation `X j * pderiv i` and its division-free polynomial adjoint.
- `MvPolynomial.degreeFactorialProd`, `MvPolynomial.foldlPderiv`: multi-index factorial product
  and sequential formal partial derivative operator.
- `Finsupp.orderedDecompositions`: finite set of ordered `n`-tuples summing to `β : σ →₀ ℕ`.
- `Multiset.countFactorialProd`: multiplicity-factorial symmetry factor
  `∏ x ∈ F.toFinset, (F.count x)!`.

## Main results

- `MvPolynomial.monomialProdWeight_add`, `MvPolynomial.monomialProdWeight_sum`,
  `MvPolynomial.monomialProdWeight_ne_zero`: multiplicativity and nonvanishing of monomial weights.
- `MvPolynomial.weightedBilin_comm`, `MvPolynomial.weightedBilin_monomial`,
  `MvPolynomial.weightedBilin_monomial_mul_monomial`,
  `MvPolynomial.eq_sum_weightedBilin_div_monomial`: symmetry, monomial orthogonality, cut-shift
  factorization, and orthogonal monomial basis recovery over fields.
- `MvPolynomial.mul_weightedBilin_elementaryShift`, `MvPolynomial.weightedBilin_elementaryShift_eq`,
  `MvPolynomial.elementaryShiftAdjoint_monomial_eq_div_X_mul_pderiv`: characteristic-free
  shift-adjointness and characteristic-zero differential-quotient representation.
- `MvPolynomial.foldlPderiv_eq_degreeFactorialProd_smul_hasseDeriv`,
  `MvPolynomial.constantCoeff_foldlPderiv_ofFn_monomial`,
  `MvPolynomial.weightedBilin_foldlPderiv_ofFn_monomial_one`: Hasse-derivative reduction and
  constant-term extraction for sequential partial derivatives.
- `Finsupp.mem_orderedDecompositions`, `Finsupp.sum_orderedDecompositions_two`: membership and
  antidiagonal correspondence for ordered multi-index decompositions.
- `Multiset.countFactorialProd_mul_countPerms`,
  `Multiset.card_filter_ofFn_coe_mul_countFactorialProd`,
  `Multiset.card_perm_stabilizer_eq_countFactorialProd`: multinomial orbit and permutation
  stabilizer cardinality identities.

## References

- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics **150**, Springer, New York, 1995, doi:10.1007/978-1-4612-5350-1.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 2 (with an appendix by S. Fomin), Cambridge
  University Press, 1999, doi:10.1017/CBO9780511609589.
- N. Bourbaki, *Algebra I. Chapters 1–3*, Springer-Verlag, Berlin, 1998, ISBN 3-540-64243-9.
- S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics **211**, Springer, New York, 2002,
  doi:10.1007/978-1-4613-0041-0.

## Tags

mvpolynomial, bilinear form, shift operator, partial derivative, hasse derivative, multiset,
factorial
-/

public section

namespace MvPolynomial

/-! ### 1. Multiplicative Monomial Weights and Diagonal Weighted Bilinear Form -/

section MonomialWeight

variable {σ R : Type*} [CommSemiring R]

/-- Multiplicative monomial weight `∏_{k ∈ supp(α)} (s k)^{α k}` associated to a per-variable
weight `s : σ → R` and a multi-index `α : σ →₀ ℕ`. -/
@[expose] def monomialProdWeight (s : σ → R) (α : σ →₀ ℕ) : R :=
  α.prod fun k e ↦ s k ^ e

/-- Definitional expansion of `monomialProdWeight` as `α.prod fun k e ↦ s k ^ e`. -/
theorem monomialProdWeight_def (s : σ → R) (α : σ →₀ ℕ) :
    monomialProdWeight s α = α.prod fun k e ↦ s k ^ e := rfl

@[simp, grind =]
theorem monomialProdWeight_zero (s : σ → R) : monomialProdWeight s (0 : σ →₀ ℕ) = 1 :=
  Finsupp.prod_zero_index

@[simp, grind =]
theorem monomialProdWeight_single (s : σ → R) (k : σ) (e : ℕ) :
    monomialProdWeight s (Finsupp.single k e) = s k ^ e :=
  Finsupp.prod_single_index (pow_zero _)

/-- Multiplicativity of `monomialProdWeight` with respect to multi-index addition:
`monomialProdWeight s (α + β) = monomialProdWeight s α * monomialProdWeight s β`. -/
theorem monomialProdWeight_add (s : σ → R) (α β : σ →₀ ℕ) :
    monomialProdWeight s (α + β) = monomialProdWeight s α * monomialProdWeight s β :=
  Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ ↦ pow_add _)

/-- Multiplicativity of `monomialProdWeight` across finite sums of multi-indices. -/
theorem monomialProdWeight_sum {ι : Type*} (s : σ → R) (t : Finset ι) (f : ι → σ →₀ ℕ) :
    monomialProdWeight s (∑ i ∈ t, f i) = ∏ i ∈ t, monomialProdWeight s (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, monomialProdWeight_add, Finset.prod_insert hi, ih]

@[simp, grind =]
theorem monomialProdWeight_add_single (s : σ → R) (α : σ →₀ ℕ) (k : σ) :
    monomialProdWeight s (α + Finsupp.single k 1) = monomialProdWeight s α * s k := by
  rw [monomialProdWeight_add, monomialProdWeight_single, pow_one]

/-- Over a nonzero semiring without zero divisors, `monomialProdWeight s α` is nonzero whenever
`s` is nonzero on `α.support`. -/
theorem monomialProdWeight_ne_zero [Nontrivial R] [NoZeroDivisors R] {s : σ → R} {α : σ →₀ ℕ}
    (hs : ∀ k ∈ α.support, s k ≠ 0) : monomialProdWeight s α ≠ 0 := by
  classical
  rw [monomialProdWeight_def, Finsupp.prod]
  exact Finset.prod_ne_zero_iff.mpr fun k hk ↦ pow_ne_zero _ (hs k hk)

end MonomialWeight

section WeightedBilin

variable {σ R : Type*} [CommSemiring R]

private lemma sum_monomialProdWeight_coeff_eq_of_subset (s : σ → R) {u : Finset (σ →₀ ℕ)}
    (p q : MvPolynomial σ R) (hu : p.support ⊆ u) :
    (∑ α ∈ p.support, monomialProdWeight s α * p.coeff α * q.coeff α) =
      ∑ α ∈ u, monomialProdWeight s α * p.coeff α * q.coeff α :=
  Finset.sum_subset hu fun α _ hα ↦ by rw [notMem_support_iff.mp hα, mul_zero, zero_mul]

/-- Symmetric `R`-bilinear form on `MvPolynomial σ R` making distinct monomials orthogonal with
diagonal weight `monomialProdWeight s α`:
`weightedBilin s p q = ∑ α ∈ p.support, monomialProdWeight s α * p.coeff α * q.coeff α`. -/
@[expose] noncomputable def weightedBilin (s : σ → R) :
    MvPolynomial σ R →ₗ[R] MvPolynomial σ R →ₗ[R] R :=
  LinearMap.mk₂ R (fun p q ↦ ∑ α ∈ p.support, monomialProdWeight s α * p.coeff α * q.coeff α)
    (fun p₁ p₂ q ↦ by
      classical
      have hsub : ∀ r : MvPolynomial σ R, ∀ {u : Finset (σ →₀ ℕ)}, r.support ⊆ u →
          (∑ α ∈ r.support, monomialProdWeight s α * r.coeff α * q.coeff α) =
            ∑ α ∈ u, monomialProdWeight s α * r.coeff α * q.coeff α :=
        fun r u hu ↦ Finset.sum_subset hu fun α _ hα ↦ by
          rw [notMem_support_iff.mp hα, mul_zero, zero_mul]
      rw [hsub (p₁ + p₂) support_add, hsub p₁ Finset.subset_union_left,
        hsub p₂ Finset.subset_union_right, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ ↦ by
        change monomialProdWeight s α * (p₁.coeff α + p₂.coeff α) * q.coeff α = _; ring)
    (fun r p q ↦ by
      classical
      have hsub :
          (∑ α ∈ (r • p).support, monomialProdWeight s α * (r • p).coeff α * q.coeff α) =
            ∑ α ∈ p.support, monomialProdWeight s α * (r • p).coeff α * q.coeff α :=
        Finset.sum_subset support_smul fun α _ hα ↦ by
          rw [notMem_support_iff.mp hα, mul_zero, zero_mul]
      rw [hsub, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [MvPolynomial.coeff_smul, smul_eq_mul]; ring)
    (fun p q₁ q₂ ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ ↦ by
        change monomialProdWeight s α * p.coeff α * (q₁.coeff α + q₂.coeff α) = _; ring)
    (fun r p q ↦ by
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [MvPolynomial.coeff_smul, smul_eq_mul]; ring)

/-- Definitional expansion of `weightedBilin` over `p.support`. -/
theorem weightedBilin_def (s : σ → R) (p q : MvPolynomial σ R) :
    weightedBilin s p q = ∑ α ∈ p.support, monomialProdWeight s α * p.coeff α * q.coeff α := rfl

/-- Symmetry of the diagonal weighted bilinear form `weightedBilin s`. -/
theorem weightedBilin_comm (s : σ → R) (p q : MvPolynomial σ R) :
    weightedBilin s p q = weightedBilin s q p := by
  classical
  rw [weightedBilin_def, weightedBilin_def,
    sum_monomialProdWeight_coeff_eq_of_subset s p q Finset.subset_union_left,
    sum_monomialProdWeight_coeff_eq_of_subset s q p Finset.subset_union_right]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =]
theorem weightedBilin_monomial_left (s : σ → R) (α : σ →₀ ℕ) (a : R) (q : MvPolynomial σ R) :
    weightedBilin s (monomial α a) q = monomialProdWeight s α * a * q.coeff α := by
  classical
  rw [weightedBilin_def,
    sum_monomialProdWeight_coeff_eq_of_subset s (monomial α a) q support_monomial_subset,
    Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

@[simp, grind =]
theorem weightedBilin_monomial_right (s : σ → R) (p : MvPolynomial σ R) (β : σ →₀ ℕ) (b : R) :
    weightedBilin s p (monomial β b) = monomialProdWeight s β * p.coeff β * b := by
  rw [weightedBilin_comm, weightedBilin_monomial_left]; ring

/-- Diagonal evaluation of `weightedBilin s` on a pair of basis monomials. -/
theorem weightedBilin_monomial [DecidableEq σ] (s : σ → R) (α β : σ →₀ ℕ) (a b : R) :
    weightedBilin s (monomial α a) (monomial β b) =
      if α = β then monomialProdWeight s α * a * b else 0 := by
  rw [weightedBilin_monomial_left, coeff_monomial]
  by_cases h : α = β <;> simp [h, eq_comm]

@[simp, grind =]
theorem weightedBilin_C_left (s : σ → R) (a : R) (q : MvPolynomial σ R) :
    weightedBilin s (C a) q = a * constantCoeff q := by
  rw [← monomial_zero', weightedBilin_monomial_left, monomialProdWeight_zero, one_mul,
    constantCoeff_eq]

@[simp, grind =]
theorem weightedBilin_C_right (s : σ → R) (p : MvPolynomial σ R) (b : R) :
    weightedBilin s p (C b) = constantCoeff p * b := by
  rw [weightedBilin_comm, weightedBilin_C_left, mul_comm]

@[simp, grind =]
theorem weightedBilin_one_left (s : σ → R) (q : MvPolynomial σ R) :
    weightedBilin s 1 q = constantCoeff q := by
  rw [← C_1, weightedBilin_C_left, one_mul]

@[simp, grind =]
theorem weightedBilin_one_right (s : σ → R) (p : MvPolynomial σ R) :
    weightedBilin s p 1 = constantCoeff p := by
  rw [← C_1, weightedBilin_C_right, mul_one]

/-- Coefficient shift formula for multiplication by a monic monomial `monomial γ 1` when `γ ≤ β`. -/
theorem coeff_monomial_one_mul_of_le {γ β : σ →₀ ℕ} (p : MvPolynomial σ R) (hle : γ ≤ β) :
    (monomial γ (1 : R) * p).coeff β = p.coeff (β - γ) := by
  conv_lhs => rw [← add_tsub_cancel_of_le hle, coeff_monomial_mul, one_mul]

/-- Vanishing of `(monomial γ 1 * p).coeff β` when `¬ γ ≤ β`. -/
theorem coeff_monomial_one_mul_of_not_le {γ β : σ →₀ ℕ} (p : MvPolynomial σ R) (hle : ¬γ ≤ β) :
    (monomial γ (1 : R) * p).coeff β = 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih₁, ih₂, zero_add]
  | monomial α a =>
    rw [monomial_mul_monomial, one_mul, coeff_monomial, ite_eq_right_iff]
    rintro rfl
    exact (hle le_self_add).elim

/-- Coefficient shift formula for multiplication by a monic monomial `monomial γ 1`. -/
theorem coeff_monomial_one_mul (γ : σ →₀ ℕ) (p : MvPolynomial σ R) (β : σ →₀ ℕ)
    [Decidable (γ ≤ β)] :
    (monomial γ (1 : R) * p).coeff β = if γ ≤ β then p.coeff (β - γ) else 0 := by
  by_cases hle : γ ≤ β
  · rw [ite_eq_left hle, coeff_monomial_one_mul_of_le p hle]
  · rw [ite_eq_right hle, coeff_monomial_one_mul_of_not_le p hle]

/-- **Cut-shift factorization identity** for `weightedBilin` when `γ ≤ β`. -/
theorem weightedBilin_monomial_mul_monomial_of_le (s : σ → R) {γ β : σ →₀ ℕ} (a : R)
    (p : MvPolynomial σ R) (b : R) (hle : γ ≤ β) :
    weightedBilin s (monomial γ a * p) (monomial β b) =
      a * monomialProdWeight s γ * weightedBilin s p (monomial (β - γ) b) := by
  have ha : monomial γ a * p = a • (monomial γ 1 * p) := by
    rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  rw [ha, map_smul, LinearMap.smul_apply, smul_eq_mul, weightedBilin_monomial_right,
    coeff_monomial_one_mul_of_le p hle, weightedBilin_monomial_right]
  have hβ : monomialProdWeight s β = monomialProdWeight s γ * monomialProdWeight s (β - γ) := by
    conv_lhs => rw [← add_tsub_cancel_of_le hle, monomialProdWeight_add]
  rw [hβ]; ring

/-- Vanishing in the cut-shift factorization for `weightedBilin` when `¬ γ ≤ β`. -/
theorem weightedBilin_monomial_mul_monomial_of_not_le (s : σ → R) {γ β : σ →₀ ℕ} (a : R)
    (p : MvPolynomial σ R) (b : R) (hle : ¬γ ≤ β) :
    weightedBilin s (monomial γ a * p) (monomial β b) = 0 := by
  have ha : monomial γ a * p = a • (monomial γ 1 * p) := by
    rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  rw [ha, map_smul, LinearMap.smul_apply, smul_eq_mul, weightedBilin_monomial_right,
    coeff_monomial_one_mul_of_not_le p hle, mul_zero, zero_mul, mul_zero]

/-- **Cut-shift factorization identity** for `weightedBilin`: pairing `monomial γ a * p` against
`monomial β b` factors out `monomialProdWeight s γ * a` and shifts `β` to `β - γ` when `γ ≤ β`, and
vanishes otherwise. -/
theorem weightedBilin_monomial_mul_monomial (s : σ → R) (γ : σ →₀ ℕ) (a : R)
    (p : MvPolynomial σ R) (β : σ →₀ ℕ) (b : R) [Decidable (γ ≤ β)] :
    weightedBilin s (monomial γ a * p) (monomial β b) =
      if γ ≤ β then a * monomialProdWeight s γ * weightedBilin s p (monomial (β - γ) b) else 0 := by
  by_cases hle : γ ≤ β
  · rw [ite_eq_left hle, weightedBilin_monomial_mul_monomial_of_le s a p b hle]
  · rw [ite_eq_right hle, weightedBilin_monomial_mul_monomial_of_not_le s a p b hle]

end WeightedBilin

section WeightedOrthogonalExpansion

variable {σ 𝕜 : Type*} [Field 𝕜]

/-- **Weighted orthogonal monomial basis expansion**: over a field `𝕜`, whenever
`monomialProdWeight s α ≠ 0` on `p.support`, every polynomial `p` is recovered from its pairings
against monic monomials via `weightedBilin s p (monomial α 1) / monomialProdWeight s α`. -/
theorem eq_sum_weightedBilin_div_monomial (s : σ → 𝕜) (p : MvPolynomial σ 𝕜)
    (hs : ∀ α ∈ p.support, monomialProdWeight s α ≠ 0) :
    p = ∑ α ∈ p.support,
      (weightedBilin s p (monomial α 1) / monomialProdWeight s α) • monomial α 1 := by
  conv_lhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [weightedBilin_monomial_right, mul_one, mul_comm (monomialProdWeight s α),
    mul_div_cancel_right₀ _ (hs α hα), smul_monomial, smul_eq_mul, mul_one]

end WeightedOrthogonalExpansion

/-! ### 2. Elementary Shift-Adjoint Differential Operators and Iterated `pderiv` Pairings -/

section ShiftAdjoint

variable {σ R : Type*} [CommSemiring R]

/-- Elementary variable-shift derivation `X j * pderiv i` on `MvPolynomial σ R`, replacing one
occurrence of `X i` by `X j` with multiplicity. -/
@[expose] noncomputable def elementaryShift (i j : σ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  (LinearMap.mulLeft R (X j)).comp (pderiv i).toLinearMap

/-- Definitional expansion of `elementaryShift i j`. -/
theorem elementaryShift_def (i j : σ) :
    elementaryShift (R := R) i j = (LinearMap.mulLeft R (X j)).comp (pderiv i).toLinearMap := rfl

@[simp, grind =]
theorem elementaryShift_apply (i j : σ) (p : MvPolynomial σ R) :
    elementaryShift i j p = X j * pderiv i p := rfl

/-- Action of `elementaryShift i j` on a basis monomial `monomial α a`. -/
theorem elementaryShift_monomial (i j : σ) (α : σ →₀ ℕ) (a : R) :
    elementaryShift i j (monomial α a) =
      if 0 < α i then
        monomial (α - Finsupp.single i 1 + Finsupp.single j 1) ((α i : R) * a)
      else 0 := by
  rw [elementaryShift_apply, pderiv_monomial, X, monomial_mul_monomial, one_mul,
    add_comm (Finsupp.single j 1), mul_comm a]
  by_cases h : 0 < α i
  · rw [ite_eq_left h]
  · have h0 : α i = 0 := Nat.eq_zero_of_not_pos h
    rw [ite_eq_right h, h0, Nat.cast_zero, zero_mul, monomial_zero]

/-- Division-free polynomial adjoint operator associated to `elementaryShift i j` with weight
factor `w : R`, sending `monomial β b` (when `0 < β j`) to
`monomial (β - single j 1 + single i 1) (((β - single j 1 + single i 1) i : R) * w * b)`. -/
@[expose] noncomputable def elementaryShiftAdjoint (w : R) (i j : σ) :
    MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  Finsupp.lsum R (fun β : σ →₀ ℕ ↦
    if 0 < β j then
      LinearMap.smulRight (LinearMap.id : R →ₗ[R] R)
        (monomial (β - Finsupp.single j 1 + Finsupp.single i 1)
          ((((β - Finsupp.single j 1 + Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : R) * w))
    else 0) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- Definitional expansion of `elementaryShiftAdjoint`. -/
theorem elementaryShiftAdjoint_def (w : R) (i j : σ) :
    elementaryShiftAdjoint w i j =
      Finsupp.lsum R (fun β : σ →₀ ℕ ↦
        if 0 < β j then
          LinearMap.smulRight (LinearMap.id : R →ₗ[R] R)
            (monomial (β - Finsupp.single j 1 + Finsupp.single i 1)
              ((((β - Finsupp.single j 1 + Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : R) * w))
        else 0) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap := rfl

/-- Action of `elementaryShiftAdjoint w i j` on a basis monomial `monomial β b`. -/
@[simp, grind =]
theorem elementaryShiftAdjoint_monomial (w : R) (i j : σ) (β : σ →₀ ℕ) (b : R) :
    elementaryShiftAdjoint w i j (monomial β b) =
      if 0 < β j then
        monomial (β - Finsupp.single j 1 + Finsupp.single i 1)
          ((((β - Finsupp.single j 1 + Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : R) * w * b)
      else 0 := by
  rw [elementaryShiftAdjoint_def, LinearMap.comp_apply]
  change (Finsupp.lsum R _) (Finsupp.single β b) = _
  rw [Finsupp.lsum_single]
  by_cases h : 0 < β j
  · rw [ite_eq_left h, ite_eq_left h, LinearMap.smulRight_apply, LinearMap.id_apply, smul_monomial]
    congr 1; ring
  · rw [ite_eq_right h, ite_eq_right h, LinearMap.zero_apply]

@[simp, grind =]
theorem elementaryShiftAdjoint_C (w : R) (i j : σ) (b : R) :
    elementaryShiftAdjoint w i j (C b) = 0 := by
  rw [← monomial_zero', elementaryShiftAdjoint_monomial]
  simp

private lemma shift_index_equiv {α β : σ →₀ ℕ} {i j : σ} :
    (0 < α i ∧ α - Finsupp.single i 1 + Finsupp.single j 1 = β) ↔
      (0 < β j ∧ α = β - Finsupp.single j 1 + Finsupp.single i 1) := by
  classical
  constructor
  · rintro ⟨hαi, rfl⟩
    have hle_i : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.mpr hαi
    refine ⟨by simp, ?_⟩
    rw [add_tsub_cancel_right, tsub_add_cancel_of_le hle_i]
  · rintro ⟨hβj, rfl⟩
    have hle_j : Finsupp.single j 1 ≤ β := Finsupp.single_le_iff.mpr hβj
    refine ⟨by simp, ?_⟩
    rw [add_tsub_cancel_right, tsub_add_cancel_of_le hle_j]

/-- **Characteristic-free cleared-denominator shift-adjointness**: over any commutative semiring
`R` and weight `s : σ → R`,
`s i * weightedBilin s (elementaryShift i j p) q =
  weightedBilin s p (elementaryShiftAdjoint (s j) i j q)`. -/
theorem mul_weightedBilin_elementaryShift (s : σ → R) (i j : σ) (p q : MvPolynomial σ R) :
    s i * weightedBilin s (elementaryShift i j p) q =
      weightedBilin s p (elementaryShiftAdjoint (s j) i j q) := by
  classical
  -- Step 1: Reduce by `R`-bilinearity to basis monomials `monomial α a` and `monomial β b`.
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, map_add, LinearMap.add_apply, mul_add, ih₁, ih₂, ← LinearMap.add_apply, ← map_add]
  | monomial α a =>
    induction q using MvPolynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      rw [map_add, mul_add, ih₁, ih₂, map_add, map_add]
    | monomial β b =>
      -- Step 2: Compare shifted monomial exponents and balance weights
      -- `s i * w_s(β) = s j * w_s(α)`.
      rw [elementaryShift_monomial, elementaryShiftAdjoint_monomial]
      by_cases hL : 0 < α i ∧ α - Finsupp.single i 1 + Finsupp.single j 1 = β
      · have hR := shift_index_equiv.mp hL
        rcases hL with ⟨hαi, hβeq⟩
        rcases hR with ⟨hβj, hαeq⟩
        rw [ite_eq_left hαi, ite_eq_left hβj, weightedBilin_monomial, weightedBilin_monomial,
          ite_eq_left hβeq, ite_eq_left hαeq]
        have hle_i : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.mpr hαi
        have hwt : s i * monomialProdWeight s β = s j * monomialProdWeight s α := by
          have hsum : β + Finsupp.single i 1 = α + Finsupp.single j 1 := by
            rw [← hβeq, add_right_comm, tsub_add_cancel_of_le hle_i]
          have hmw := congrArg (monomialProdWeight s) hsum
          rw [monomialProdWeight_add_single, monomialProdWeight_add_single] at hmw
          rw [mul_comm, hmw, mul_comm]
        have hcoeff : ((β - Finsupp.single j 1 + Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) = α i := by
          rw [← hαeq]
        rw [hcoeff]
        calc s i * (monomialProdWeight s (α - Finsupp.single i 1 + Finsupp.single j 1) *
              ((α i : R) * a) * b)
            = (s i * monomialProdWeight s β) * ((α i : R) * a * b) := by rw [hβeq]; ring
          _ = (s j * monomialProdWeight s α) * ((α i : R) * a * b) := by rw [hwt]
          _ = monomialProdWeight s α * a * ((α i : R) * s j * b) := by ring
      · have hR : ¬(0 < β j ∧ α = β - Finsupp.single j 1 + Finsupp.single i 1) :=
          mt shift_index_equiv.mpr hL
        have lhs0 : s i * weightedBilin s
            (if 0 < α i then
              monomial (α - Finsupp.single i 1 + Finsupp.single j 1) ((α i : R) * a)
            else 0) (monomial β b) = 0 := by
          by_cases hαi : 0 < α i
          · have hne : α - Finsupp.single i 1 + Finsupp.single j 1 ≠ β := fun h ↦ hL ⟨hαi, h⟩
            rw [ite_eq_left hαi, weightedBilin_monomial, ite_eq_right hne, mul_zero]
          · rw [ite_eq_right hαi, map_zero, LinearMap.zero_apply, mul_zero]
        have rhs0 : weightedBilin s (monomial α a)
            (if 0 < β j then
              monomial (β - Finsupp.single j 1 + Finsupp.single i 1)
                ((((β - Finsupp.single j 1 + Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : R) * s j * b)
            else 0) = 0 := by
          by_cases hβj : 0 < β j
          · have hne : α ≠ β - Finsupp.single j 1 + Finsupp.single i 1 := fun h ↦ hR ⟨hβj, h⟩
            rw [ite_eq_left hβj, weightedBilin_monomial, ite_eq_right hne]
          · rw [ite_eq_right hβj, map_zero]
        rw [lhs0, rhs0]

end ShiftAdjoint

section ShiftAdjointField

variable {σ 𝕜 : Type*} [Field 𝕜]

/-- Over a field `𝕜` with `s i ≠ 0`, `elementaryShiftAdjoint (s j / s i) i j` is the exact adjoint
of `elementaryShift i j` with respect to `weightedBilin s`. -/
theorem weightedBilin_elementaryShift_eq {s : σ → 𝕜} {i : σ} (hi : s i ≠ 0) (j : σ)
    (p q : MvPolynomial σ 𝕜) :
    weightedBilin s (elementaryShift i j p) q =
      weightedBilin s p (elementaryShiftAdjoint (s j / s i) i j q) := by
  have hscale : elementaryShiftAdjoint (s j / s i) i j q =
      (s i)⁻¹ • elementaryShiftAdjoint (s j) i j q := by
    induction q using MvPolynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ => rw [map_add, map_add, smul_add, ih₁, ih₂]
    | monomial β b =>
      rw [elementaryShiftAdjoint_monomial, elementaryShiftAdjoint_monomial]
      split_ifs with h
      · rw [smul_monomial, smul_eq_mul, div_eq_mul_inv]; ring_nf
      · rw [smul_zero]
  rw [hscale, map_smul, smul_eq_mul, ← mul_weightedBilin_elementaryShift, inv_mul_cancel_left₀ hi]

/-- Over a characteristic-zero field `𝕜`, for any monomial `monomial β b` with `0 < β j`,
`elementaryShiftAdjoint w i j (monomial β b)` agrees with the differential-quotient expression
`(((if i = j then β i else β i + 1 : ℕ) : 𝕜) * w / (β j : 𝕜)) • (X i * pderiv j (monomial β b))`. -/
theorem elementaryShiftAdjoint_monomial_eq_div_X_mul_pderiv [DecidableEq σ] [CharZero 𝕜]
    (w : 𝕜) (i j : σ) {β : σ →₀ ℕ} (hβ : 0 < β j) (b : 𝕜) :
    elementaryShiftAdjoint w i j (monomial β b) =
      (((if i = j then β i else β i + 1 : ℕ) : 𝕜) * w / (β j : 𝕜)) •
        (X i * pderiv j (monomial β b)) := by
  have hβne : (β j : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hβ.ne'
  have hidx : (β - Finsupp.single j 1 + Finsupp.single i 1 : σ →₀ ℕ) i =
      if i = j then β i else β i + 1 := by
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · rw [ite_eq_right hij, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hij, Nat.sub_zero]
  rw [elementaryShiftAdjoint_monomial, ite_eq_left hβ, hidx, pderiv_monomial, X,
    monomial_mul_monomial, one_mul, add_comm (Finsupp.single i 1), smul_monomial, smul_eq_mul,
    div_mul_eq_mul_div, mul_div_assoc]
  congr 1
  calc (((if i = j then β i else β i + 1 : ℕ) : 𝕜) * w) * b
      = (((if i = j then β i else β i + 1 : ℕ) : 𝕜) * w) * (b * ((β j : 𝕜) / (β j : 𝕜))) := by
        rw [div_self hβne, mul_one]
    _ = (((if i = j then β i else β i + 1 : ℕ) : 𝕜) * w) * ((b * (β j : 𝕜)) / (β j : 𝕜)) := by
        rw [mul_div_assoc]

end ShiftAdjointField

section IteratedPderiv

variable {σ R : Type*} [CommSemiring R]

/-- Multi-index factorial product `∏ k ∈ α.support, (α k)!` controlling iterated partial
derivatives of `monomial α 1`. -/
@[expose] def degreeFactorialProd (α : σ →₀ ℕ) : ℕ :=
  α.prod fun _ d ↦ d.factorial

/-- Definitional expansion of `degreeFactorialProd`. -/
theorem degreeFactorialProd_def (α : σ →₀ ℕ) :
    degreeFactorialProd α = α.prod fun _ d ↦ d.factorial := rfl

@[simp, grind =]
theorem degreeFactorialProd_zero : degreeFactorialProd (0 : σ →₀ ℕ) = 1 :=
  Finsupp.prod_zero_index

@[simp, grind =]
theorem degreeFactorialProd_single (i : σ) (d : ℕ) :
    degreeFactorialProd (Finsupp.single i d) = d.factorial :=
  Finsupp.prod_single_index Nat.factorial_zero

@[simp, grind =]
theorem degreeFactorialProd_add_single (α : σ →₀ ℕ) (i : σ) :
    degreeFactorialProd (α + Finsupp.single i 1) = (α i + 1) * degreeFactorialProd α := by
  classical
  have hs : (α + Finsupp.single i 1).support ⊆ insert i α.support :=
    Finsupp.support_add.trans (Finset.union_subset (Finset.subset_insert i _)
      (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr
        (Finset.mem_insert_self i _))))
  rw [degreeFactorialProd_def, degreeFactorialProd_def,
    Finsupp.prod_of_support_subset _ hs _ (fun _ _ ↦ Nat.factorial_zero),
    Finsupp.prod_of_support_subset _ (Finset.subset_insert i _) _ (fun _ _ ↦ Nat.factorial_zero)]
  by_cases hi : i ∈ α.support
  · rw [Finset.insert_eq_of_mem hi, ← Finset.mul_prod_erase _ _ hi,
      ← Finset.mul_prod_erase α.support (fun j ↦ (α j).factorial) hi]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, mul_assoc]; congr 2
    exact Finset.prod_congr rfl fun _ hj ↦ by
      rw [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]
  · rw [Finset.prod_insert hi, Finset.prod_insert hi]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hi,
      zero_add, Nat.factorial_one, Nat.factorial_zero, one_mul]
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [Finsupp.single_eq_of_ne (show j ≠ i from fun h ↦ hi (h.symm ▸ hj)), add_zero]

/-- Positivity of `degreeFactorialProd α`. -/
theorem degreeFactorialProd_pos (α : σ →₀ ℕ) : 0 < degreeFactorialProd α :=
  Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

/-- Nonvanishing of `degreeFactorialProd α`. -/
theorem degreeFactorialProd_ne_zero (α : σ →₀ ℕ) : degreeFactorialProd α ≠ 0 :=
  (degreeFactorialProd_pos α).ne'

/-- Sequential application of formal partial derivatives along a list of variables `l : List σ`. -/
@[expose] noncomputable def foldlPderiv (l : List σ) (p : MvPolynomial σ R) : MvPolynomial σ R :=
  l.foldl (fun q i ↦ pderiv i q) p

/-- Definitional expansion of `foldlPderiv`. -/
theorem foldlPderiv_def (l : List σ) (p : MvPolynomial σ R) :
    foldlPderiv l p = l.foldl (fun q i ↦ pderiv i q) p := rfl

@[simp, grind =]
theorem foldlPderiv_nil (p : MvPolynomial σ R) : foldlPderiv [] p = p := rfl

@[simp, grind =]
theorem foldlPderiv_cons (i : σ) (l : List σ) (p : MvPolynomial σ R) :
    foldlPderiv (i :: l) p = foldlPderiv l (pderiv i p) := rfl

@[simp, grind =]
theorem foldlPderiv_append (l₁ l₂ : List σ) (p : MvPolynomial σ R) :
    foldlPderiv (l₁ ++ l₂) p = foldlPderiv l₂ (foldlPderiv l₁ p) :=
  List.foldl_append

private lemma prod_choose_add_single (γ : σ →₀ ℕ) (i : σ) :
    (γ.prod fun j k ↦ (k + (Finsupp.single i 1 : σ →₀ ℕ) j).choose k) = γ i + 1 := by
  classical
  rw [Finsupp.prod_of_support_subset γ (Finset.subset_insert i _)
    (fun j k ↦ (k + (Finsupp.single i 1 : σ →₀ ℕ) j).choose k) (fun _ _ ↦ Nat.choose_zero_right _)]
  by_cases hi : i ∈ γ.support
  · rw [Finset.insert_eq_of_mem hi, ← Finset.mul_prod_erase _ _ hi]
    have herase : ∏ j ∈ γ.support.erase i,
        (γ j + (Finsupp.single i 1 : σ →₀ ℕ) j).choose (γ j) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        rw [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero, Nat.choose_self]
    rw [herase, mul_one, Finsupp.single_eq_same, Nat.choose_succ_self_right]
  · rw [Finset.prod_insert hi]
    have hrest : ∏ j ∈ γ.support, (γ j + (Finsupp.single i 1 : σ →₀ ℕ) j).choose (γ j) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
        rw [Finsupp.single_eq_of_ne hji, add_zero, Nat.choose_self]
    rw [hrest, mul_one, Finsupp.notMem_support_iff.mp hi, zero_add, Finsupp.single_eq_same,
      Nat.choose_zero_right]

/-- `foldlPderiv l` equals `(degreeFactorialProd γ) • hasseDeriv γ` where
`γ = (l.map fun i ↦ Finsupp.single i 1).sum`. -/
theorem foldlPderiv_eq_degreeFactorialProd_smul_hasseDeriv (l : List σ) (p : MvPolynomial σ R) :
    foldlPderiv l p =
      degreeFactorialProd (l.map fun i ↦ Finsupp.single i 1).sum •
        hasseDeriv (l.map fun i ↦ Finsupp.single i 1).sum p := by
  induction l generalizing p with
  | nil => simp
  | cons i l ih =>
    rw [foldlPderiv_cons, ih, List.map_cons, List.sum_cons]
    set γ := (l.map fun j ↦ Finsupp.single j 1).sum
    have hcomp := LinearMap.congr_fun (hasseDeriv_comp (R := R) γ (Finsupp.single i 1)) p
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomp
    have h1 : hasseDeriv (Finsupp.single i 1) p = pderiv i p := by
      have hfac := factorial_smul_hasseDeriv_single (R := R) i 1 p
      rwa [Nat.factorial_one, one_smul, Function.iterate_one] at hfac
    rw [← h1, hcomp, prod_choose_add_single, smul_smul, add_comm (Finsupp.single i 1) γ,
      degreeFactorialProd_add_single, mul_comm]

/-- For a tuple `k : Fin n → σ` whose single-coordinate sum equals `α`, `foldlPderiv (List.ofFn k)`
applied to `monomial α a` equals the constant polynomial `C ((degreeFactorialProd α : R) * a)`. -/
theorem foldlPderiv_ofFn_monomial_eq_C {n : ℕ} (k : Fin n → σ) {α : σ →₀ ℕ}
    (hk : (∑ m : Fin n, Finsupp.single (k m) 1) = α) (a : R) :
    foldlPderiv (List.ofFn k) (monomial α a) = C ((degreeFactorialProd α : R) * a) := by
  have hsum : ((List.ofFn k).map fun i ↦ Finsupp.single i 1).sum = α := by
    rw [List.map_ofFn, List.sum_ofFn]; exact hk
  rw [foldlPderiv_eq_degreeFactorialProd_smul_hasseDeriv, hsum, hasseDeriv_monomial, tsub_self]
  have hch : (α.prod fun j k ↦ (α j).choose k) = 1 :=
    Finset.prod_eq_one fun _ _ ↦ Nat.choose_self _
  rw [hch, Nat.cast_one, one_mul, smul_monomial, nsmul_eq_mul, monomial_zero']

/-- Constant term of `foldlPderiv (List.ofFn k) (monomial α a)`: equals
`(degreeFactorialProd α : R) * a` when `∑ m, single (k m) 1 = α` and `0` otherwise. -/
theorem constantCoeff_foldlPderiv_ofFn_monomial [DecidableEq σ] {n : ℕ} (k : Fin n → σ)
    (α : σ →₀ ℕ) (a : R) :
    constantCoeff (foldlPderiv (List.ofFn k) (monomial α a)) =
      if (∑ m : Fin n, Finsupp.single (k m) 1) = α then (degreeFactorialProd α : R) * a else 0 := by
  have hsum : ((List.ofFn k).map fun i ↦ Finsupp.single i 1).sum =
      ∑ m : Fin n, Finsupp.single (k m) 1 := by
    rw [List.map_ofFn, List.sum_ofFn]; rfl
  rw [foldlPderiv_eq_degreeFactorialProd_smul_hasseDeriv, hsum]
  set γ := ∑ m : Fin n, Finsupp.single (k m) 1
  rw [constantCoeff_eq, coeff_smul, hasseDeriv_coeff, zero_add, coeff_monomial, nsmul_eq_mul]
  by_cases h : γ = α
  · subst h
    have hch : (γ.prod fun j k ↦ ((0 : σ →₀ ℕ) j + k).choose k) = 1 :=
      Finset.prod_eq_one fun _ _ ↦ by simp
    rw [ite_eq_left rfl, ite_eq_left rfl, hch, Nat.cast_one, one_mul]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero, mul_zero]

/-- Pairing `foldlPderiv (List.ofFn k) (monomial α a)` against `1` under `weightedBilin s` extracts
`(degreeFactorialProd α : R) * a` when `∑ m, single (k m) 1 = α` and `0` otherwise. -/
theorem weightedBilin_foldlPderiv_ofFn_monomial_one [DecidableEq σ] (s : σ → R) {n : ℕ}
    (k : Fin n → σ) (α : σ →₀ ℕ) (a : R) :
    weightedBilin s (foldlPderiv (List.ofFn k) (monomial α a)) 1 =
      if (∑ m : Fin n, Finsupp.single (k m) 1) = α then (degreeFactorialProd α : R) * a else 0 := by
  rw [weightedBilin_one_right, constantCoeff_foldlPderiv_ofFn_monomial]

end IteratedPderiv

end MvPolynomial

/-! ### 3. Finite Ordered Multi-Index Decompositions and Multiset Counting Symmetry Factors -/

namespace Finsupp

section OrderedDecompositions

variable {σ : Type*} [DecidableEq σ]

/-- The finite set of all ordered `n`-tuples `γ : Fin n → (σ →₀ ℕ)` summing to `β : σ →₀ ℕ`,
constructed recursively via `Finset.antidiagonal`. -/
@[expose] noncomputable def orderedDecompositions :
    ∀ n : ℕ, (σ →₀ ℕ) → Finset (Fin n → (σ →₀ ℕ))
  | 0, β => if β = 0 then {0} else ∅
  | n + 1, β =>
    (Finset.antidiagonal β).biUnion fun p ↦
      (orderedDecompositions n p.2).image fun γ ↦ Fin.cons p.1 γ

@[simp, grind =]
theorem orderedDecompositions_zero_zero :
    orderedDecompositions 0 (0 : σ →₀ ℕ) = {0} := by
  simp [orderedDecompositions]

@[simp, grind =]
theorem orderedDecompositions_zero_of_ne {β : σ →₀ ℕ} (hβ : β ≠ 0) :
    orderedDecompositions 0 β = ∅ := by
  simp [orderedDecompositions, hβ]

/-- Membership characterization for `Finsupp.orderedDecompositions`:
`γ ∈ orderedDecompositions n β ↔ ∑ i, γ i = β`. -/
@[simp, grind =]
theorem mem_orderedDecompositions {n : ℕ} {β : σ →₀ ℕ} {γ : Fin n → (σ →₀ ℕ)} :
    γ ∈ orderedDecompositions n β ↔ ∑ i, γ i = β := by
  induction n generalizing β with
  | zero =>
    simp only [orderedDecompositions, Finset.univ_eq_empty, Finset.sum_empty]
    by_cases hβ : β = 0
    · subst hβ
      simp [Subsingleton.elim γ 0]
    · simp [hβ, Ne.symm hβ]
  | succ n ih =>
    simp only [orderedDecompositions, Finset.mem_biUnion, Finset.mem_antidiagonal,
      Finset.mem_image, Prod.exists]
    constructor
    · rintro ⟨α₀, β', rfl, δ, hδ, rfl⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [ih.mp hδ]
    · intro hsum
      refine ⟨γ 0, ∑ i : Fin n, γ i.succ, ?_, fun i ↦ γ i.succ, ih.mpr rfl, ?_⟩
      · simpa [Fin.sum_univ_succ] using hsum
      · ext i
        exact Fin.cases rfl (fun _ ↦ rfl) i

@[simp, grind =]
theorem orderedDecompositions_one (β : σ →₀ ℕ) :
    orderedDecompositions 1 β = {fun _ ↦ β} := by
  ext γ
  rw [mem_orderedDecompositions, Finset.mem_singleton, Fin.sum_univ_one]
  exact ⟨fun h ↦ funext fun i ↦ by rw [Subsingleton.elim i 0, h], fun h ↦ congrFun h 0⟩

/-- Binary decompositions `orderedDecompositions 2 β` correspond bijectively to
`Finset.antidiagonal β`. -/
theorem sum_orderedDecompositions_two {M : Type*} [AddCommMonoid M] (β : σ →₀ ℕ)
    (f : (Fin 2 → (σ →₀ ℕ)) → M) :
    ∑ γ ∈ orderedDecompositions 2 β, f γ =
      ∑ p ∈ Finset.antidiagonal β, f ![p.1, p.2] := by
  refine Finset.sum_nbij (fun γ ↦ (γ 0, γ 1)) ?_ ?_ ?_ (fun γ _ ↦ ?_)
  · intro γ hγ
    rw [Finset.mem_antidiagonal, ← Fin.sum_univ_two]
    exact mem_orderedDecompositions.mp hγ
  · intro γ₁ _ γ₂ _ h
    obtain ⟨h0, h1⟩ := Prod.mk.inj h
    funext i; fin_cases i <;> assumption
  · intro p hp
    refine ⟨![p.1, p.2], mem_orderedDecompositions.mpr ?_, by simp⟩
    rw [Fin.sum_univ_two]; exact Finset.mem_antidiagonal.mp hp
  · congr 1; funext i; fin_cases i <;> rfl

end OrderedDecompositions

end Finsupp

namespace Multiset

section CountFactorialProd

variable {α : Type*} [DecidableEq α]

/-- Multiplicity-factorial symmetry factor `∏ x ∈ F.toFinset, (F.count x)!` of a multiset `F`. -/
@[expose] def countFactorialProd (F : Multiset α) : ℕ :=
  ∏ x ∈ F.toFinset, (F.count x).factorial

/-- Definitional expansion of `countFactorialProd`. -/
theorem countFactorialProd_def (F : Multiset α) :
    countFactorialProd F = ∏ x ∈ F.toFinset, (F.count x).factorial := rfl

@[simp, grind =]
theorem countFactorialProd_zero : countFactorialProd (0 : Multiset α) = 1 := by
  simp [countFactorialProd_def]

@[simp, grind =]
theorem countFactorialProd_singleton (a : α) : countFactorialProd ({a} : Multiset α) = 1 := by
  simp [countFactorialProd_def]

/-- Positivity of `countFactorialProd F`. -/
theorem countFactorialProd_pos (F : Multiset α) : 0 < countFactorialProd F :=
  Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

/-- Nonvanishing of `countFactorialProd F`. -/
theorem countFactorialProd_ne_zero (F : Multiset α) : countFactorialProd F ≠ 0 :=
  (countFactorialProd_pos F).ne'

/-- Inserting an element `a` multiplies `countFactorialProd F` by `F.count a + 1`. -/
@[simp, grind =]
theorem countFactorialProd_cons (a : α) (F : Multiset α) :
    countFactorialProd (a ::ₘ F) = (F.count a + 1) * countFactorialProd F := by
  rw [countFactorialProd_def, countFactorialProd_def, toFinset_cons]
  by_cases ha : a ∈ F.toFinset
  · rw [Finset.insert_eq_of_mem ha, ← Finset.mul_prod_erase _ _ ha,
      ← Finset.mul_prod_erase F.toFinset (fun x ↦ (F.count x).factorial) ha, count_cons_self,
      Nat.factorial_succ, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun x hx ↦ by
      rw [count_cons_of_ne (Finset.ne_of_mem_erase hx)]
  · rw [Finset.prod_insert ha]
    have h0 : F.count a = 0 := count_eq_zero.mpr (mt mem_toFinset.mpr ha)
    rw [count_cons_self, h0, zero_add, Nat.factorial_one, one_mul, one_mul]
    exact Finset.prod_congr rfl fun x hx ↦ by
      rw [count_cons_of_ne (show x ≠ a from fun h ↦ ha (h ▸ hx))]

/-- Multiplicativity of `countFactorialProd` across disjoint multisets. -/
theorem countFactorialProd_add_of_disjoint {F G : Multiset α} (h : Disjoint F G) :
    countFactorialProd (F + G) = countFactorialProd F * countFactorialProd G := by
  have hd : Disjoint F.toFinset G.toFinset := by
    rw [Finset.disjoint_left]
    intro x hxF hxG
    exact Multiset.disjoint_left.mp h (mem_toFinset.mp hxF) (mem_toFinset.mp hxG)
  rw [countFactorialProd_def, countFactorialProd_def, countFactorialProd_def, toFinset_add,
    Finset.prod_union hd]
  congr 1
  · refine Finset.prod_congr rfl fun x hx ↦ ?_
    have h0 : G.count x = 0 :=
      count_eq_zero.mpr (mt mem_toFinset.mpr (Finset.disjoint_left.mp hd hx))
    rw [count_add, h0, add_zero]
  · refine Finset.prod_congr rfl fun x hx ↦ ?_
    have h0 : F.count x = 0 :=
      count_eq_zero.mpr (mt mem_toFinset.mpr (Finset.disjoint_right.mp hd hx))
    rw [count_add, h0, zero_add]

/-- Relation between `countFactorialProd F` and `F.countPerms`:
`F.countFactorialProd * F.countPerms = F.card.factorial`. -/
theorem countFactorialProd_mul_countPerms (F : Multiset α) :
    F.countFactorialProd * F.countPerms = F.card.factorial := by
  have hspec := Nat.multinomial_spec F.toFinset F.toFinsupp
  have hsum : ∑ x ∈ F.toFinset, F.toFinsupp x = F.card := by
    have := toFinsupp_sum_eq F
    rwa [Finsupp.sum, toFinsupp_support] at this
  have hprod : ∏ x ∈ F.toFinset, (F.toFinsupp x).factorial = F.countFactorialProd := rfl
  rw [hprod, hsum] at hspec
  exact hspec

private lemma card_filter_ofFn_coe_eq_countPerms [Fintype α] :
    ∀ {n : ℕ} (F : Multiset α), F.card = n →
      (Finset.univ.filter fun f : Fin n → α ↦ (List.ofFn f : Multiset α) = F).card = F.countPerms
  | 0, F, hF => by
    rw [card_eq_zero] at hF
    subst hF
    have huniv :
        (Finset.univ.filter fun f : Fin 0 → α ↦ (List.ofFn f : Multiset α) = 0) = Finset.univ := by
      ext f; simp
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, countPerms_zero]
  | n + 1, F, hF => by
    let S : Finset (Fin (n + 1) → α) :=
      Finset.univ.filter fun f : Fin (n + 1) → α ↦ (List.ofFn f : Multiset α) = F
    -- Step 1: Partition `S` by its first coordinate `f 0 ∈ F.toFinset`.
    have hpart : S.card = ∑ a ∈ F.toFinset, (S.filter fun f ↦ f 0 = a).card := by
      rw [← Finset.card_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun f h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      congr 1
      ext f
      simp only [Finset.mem_biUnion, mem_toFinset, Finset.mem_filter]
      constructor
      · intro hf
        refine ⟨f 0, ?_, hf, rfl⟩
        have hf' : (List.ofFn f : Multiset α) = F := (Finset.mem_filter.mp hf).2
        rw [← hf', mem_coe]
        exact List.mem_ofFn.mpr ⟨0, rfl⟩
      · rintro ⟨_, _, hf, _⟩
        exact hf
    -- Step 2: Biject each `f 0 = a` fiber onto `n`-tuples inducing `F.erase a`.
    have hfiber : ∀ a ∈ F.toFinset,
        (S.filter fun f ↦ f 0 = a).card = (F.erase a).countPerms := by
      intro a ha
      have haF : a ∈ F := mem_toFinset.mp ha
      have hcard_erase : (F.erase a).card = n := by
        rw [card_erase_of_mem haF, hF]; rfl
      rw [← card_filter_ofFn_coe_eq_countPerms (F.erase a) hcard_erase]
      refine Finset.card_nbij (fun f : Fin (n + 1) → α ↦ fun k : Fin n ↦ f k.succ) ?_ ?_ ?_
      · intro f hf
        obtain ⟨hfS, hf0⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hf)
        have hfF : (List.ofFn f : Multiset α) = F := (Finset.mem_filter.mp hfS).2
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [List.ofFn_succ, Multiset.coe_eq_coe.mpr (List.Perm.refl _)] at hfF
        change ((f 0 ::ₘ (List.ofFn fun i : Fin n ↦ f i.succ) : Multiset α) = F) at hfF
        rw [hf0] at hfF
        rw [← hfF, erase_cons_head]
      · intro f₁ hf₁ f₂ hf₂ heq
        have h0₁ : f₁ 0 = a := (Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)).2
        have h0₂ : f₂ 0 = a := (Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)).2
        funext k
        exact Fin.cases (h0₁.trans h0₂.symm) (fun j ↦ congrFun heq j) k
      · intro g hg
        have hgF : (List.ofFn g : Multiset α) = F.erase a :=
          (Finset.mem_filter.mp (Finset.mem_coe.mp hg)).2
        refine ⟨(Fin.cons a g : Fin (n + 1) → α), ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter]
          refine ⟨⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rw [List.ofFn_succ, Fin.cons_zero]
          have htail : (fun i : Fin n ↦ (Fin.cons a g : Fin (n + 1) → α) i.succ) = g :=
            funext fun i ↦ by simp
          rw [htail]
          change (a ::ₘ (List.ofFn g : Multiset α)) = F
          rw [hgF, cons_erase haF]
        · funext k; simp
    -- Step 3: Multiply by `F.countFactorialProd > 0` and apply the inductive hypothesis.
    refine Nat.eq_of_mul_eq_mul_left F.countFactorialProd_pos ?_
    rw [countFactorialProd_mul_countPerms, hF, hpart, Finset.mul_sum]
    have hterm : ∀ a ∈ F.toFinset,
        F.countFactorialProd * (S.filter fun f ↦ f 0 = a).card = F.count a * n.factorial := by
      intro a ha
      have haF : a ∈ F := mem_toFinset.mp ha
      have hcons : a ::ₘ F.erase a = F := cons_erase haF
      have hcf := countFactorialProd_cons a (F.erase a)
      rw [hcons, count_erase_self, Nat.sub_add_cancel (count_pos.mpr haF)] at hcf
      have hcard_erase : (F.erase a).card = n := by rw [card_erase_of_mem haF, hF]; rfl
      rw [hfiber a ha, hcf, mul_assoc, countFactorialProd_mul_countPerms, hcard_erase]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hsum_count : ∑ a ∈ F.toFinset, F.count a = F.card := by
      have := toFinsupp_sum_eq F
      rwa [Finsupp.sum, toFinsupp_support] at this
    rw [hsum_count, hF, Nat.factorial_succ, mul_comm]

/-- **Tuple-counting formula for `countFactorialProd`**: for any multiset `F` of cardinality `n`,
`(Finset.univ.filter fun f : Fin n → α ↦ (List.ofFn f : Multiset α) = F).card = F.countPerms`. -/
theorem card_filter_ofFn_coe_eq [Fintype α] {n : ℕ} {F : Multiset α} (hF : F.card = n) :
    (Finset.univ.filter fun f : Fin n → α ↦ (List.ofFn f : Multiset α) = F).card =
      F.countPerms :=
  card_filter_ofFn_coe_eq_countPerms F hF

/-- **Division-free multinomial orbit identity**: for any multiset `F` of cardinality `n`,
`(Finset.univ.filter fun f : Fin n → α ↦ (List.ofFn f : Multiset α) = F).card *
  F.countFactorialProd = n!`. -/
theorem card_filter_ofFn_coe_mul_countFactorialProd [Fintype α] {n : ℕ} {F : Multiset α}
    (hF : F.card = n) :
    (Finset.univ.filter fun f : Fin n → α ↦ (List.ofFn f : Multiset α) = F).card *
      F.countFactorialProd = n.factorial := by
  rw [card_filter_ofFn_coe_eq hF, mul_comm, countFactorialProd_mul_countPerms, hF]

private lemma exists_perm_of_ofFn_perm {γ : Type*} :
    ∀ {n : ℕ} (g f : Fin n → γ), List.Perm (List.ofFn g) (List.ofFn f) →
      ∃ π : Equiv.Perm (Fin n), g ∘ π = f
  | 0, g, f, _ => ⟨1, funext fun i ↦ Fin.elim0 i⟩
  | n + 1, g, f, h => by
    classical
    have hf0 : f 0 ∈ List.ofFn g := h.symm.subset (List.mem_ofFn.mpr ⟨0, rfl⟩)
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hf0
    let τ := Equiv.swap (0 : Fin (n + 1)) j
    have hτ : List.Perm (List.ofFn (g ∘ τ)) (List.ofFn f) :=
      (Equiv.Perm.ofFn_comp_perm τ g).trans h
    have hgτ0 : (g ∘ τ) 0 = f 0 := by simp [τ, hj]
    rw [List.ofFn_succ, List.ofFn_succ, hgτ0] at hτ
    have htail : List.Perm (List.ofFn fun i : Fin n ↦ (g ∘ τ) i.succ)
        (List.ofFn fun i : Fin n ↦ f i.succ) :=
      (List.perm_cons (f 0)).mp hτ
    obtain ⟨π', hπ'⟩ := exists_perm_of_ofFn_perm _ _ htail
    let π₁ : Equiv.Perm (Fin (n + 1)) :=
      { toFun := Fin.cases 0 (fun i ↦ (π' i).succ)
        invFun := Fin.cases 0 (fun i ↦ (π'.symm i).succ)
        left_inv := fun k ↦ Fin.cases rfl (fun i ↦ by simp) k
        right_inv := fun k ↦ Fin.cases rfl (fun i ↦ by simp) k }
    refine ⟨τ * π₁, funext fun k ↦ ?_⟩
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · change (g ∘ τ) (π₁ 0) = f 0
      simpa [π₁] using hgτ0
    · change (g ∘ τ) (π₁ i.succ) = f i.succ
      simpa [π₁] using congrFun hπ' i

private lemma countFactorialProd_subtype_ofFn {n : ℕ} (f : Fin n → α) :
    countFactorialProd (List.ofFn (fun i : Fin n ↦
      (⟨f i, mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩ :
        {a : α // a ∈ (List.ofFn f : Multiset α)})) :
      Multiset {a : α // a ∈ (List.ofFn f : Multiset α)}) =
      countFactorialProd (List.ofFn f : Multiset α) := by
  classical
  let β := {a : α // a ∈ (List.ofFn f : Multiset α)}
  let f₀ : Fin n → β := fun i ↦ ⟨f i, mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩
  let F₀ : Multiset β := (List.ofFn f₀ : Multiset β)
  have hinj : Function.Injective (Subtype.val : β → α) := Subtype.val_injective
  have hmap : F₀.map Subtype.val = (List.ofFn f : Multiset α) := by
    change (List.map Subtype.val (List.ofFn f₀) : Multiset α) = (List.ofFn f : Multiset α)
    rw [List.map_ofFn]
    rfl
  rw [countFactorialProd_def, countFactorialProd_def]
  conv_rhs => rw [← hmap]
  refine Finset.prod_bij (fun b _ ↦ (b : α)) (fun b hb ↦ ?_)
    (fun _ _ _ _ h ↦ hinj h) (fun a ha ↦ ?_) (fun b _ ↦ ?_)
  · rw [mem_toFinset] at hb ⊢
    exact mem_map.mpr ⟨b, hb, rfl⟩
  · rw [mem_toFinset, mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact ⟨b, mem_toFinset.mpr hb, rfl⟩
  · rw [count_map_eq_count' _ _ hinj]

/-- **Permutation stabilizer cardinality**: for any tuple `f : Fin n → α`, the number of
permutations `π : Equiv.Perm (Fin n)` satisfying `f ∘ π = f` equals
`countFactorialProd (List.ofFn f : Multiset α)`. -/
theorem card_perm_stabilizer_eq_countFactorialProd {n : ℕ} (f : Fin n → α) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ f ∘ π = f).card =
      countFactorialProd (List.ofFn f : Multiset α) := by
  classical
  -- Step 1: Restrict `f` to its finite range `β` so the multiset orbit `orbit` is a `Finset`.
  let β := {a : α // a ∈ (List.ofFn f : Multiset α)}
  let f₀ : Fin n → β := fun i ↦ ⟨f i, mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩
  let F₀ : Multiset β := (List.ofFn f₀ : Multiset β)
  have hF₀_card : F₀.card = n := by simp [F₀]
  have hcf_eq : countFactorialProd F₀ = countFactorialProd (List.ofFn f : Multiset α) :=
    countFactorialProd_subtype_ofFn f
  -- Step 2: Partition `Equiv.Perm (Fin n)` into fibers over `g ∈ orbit`, each equinumerous
  -- to `Stab(f₀)`.
  let orbit : Finset (Fin n → β) :=
    Finset.univ.filter fun g : Fin n → β ↦ (List.ofFn g : Multiset β) = F₀
  have horbit_mem : ∀ π : Equiv.Perm (Fin n), f₀ ∘ π ∈ orbit := fun π ↦ by
    simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and, F₀]
    exact Quot.sound (Equiv.Perm.ofFn_comp_perm π f₀)
  have hpart : (Finset.univ : Finset (Equiv.Perm (Fin n))) =
      orbit.biUnion fun g ↦ Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ f₀ ∘ π = g := by
    ext π
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    exact ⟨f₀ ∘ π, horbit_mem π, rfl⟩
  have hdisj : (orbit : Set (Fin n → β)).PairwiseDisjoint
      (fun g ↦ Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ f₀ ∘ π = g) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun π h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hfiber_eq : ∀ g ∈ orbit,
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ f₀ ∘ π = g).card =
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ f₀ ∘ π = f₀).card := by
    intro g hg
    have hperm : List.Perm (List.ofFn g) (List.ofFn f₀) :=
      Quotient.exact (Finset.mem_filter.mp hg).2
    obtain ⟨π₀, hπ₀⟩ := exists_perm_of_ofFn_perm g f₀ hperm
    have hg_eq : g = f₀ ∘ π₀.symm := funext fun i ↦ by
      have := congrFun hπ₀ (π₀.symm i)
      simpa using this
    refine Finset.card_nbij (fun π ↦ π * π₀) ?_ ?_ ?_
    · intro π hπ
      have hfπ : f₀ ∘ π = g := (Finset.mem_filter.mp (Finset.mem_coe.mp hπ)).2
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, funext fun i ↦ ?_⟩
      change f₀ (π (π₀ i)) = f₀ i
      have := congrFun hfπ (π₀ i)
      rw [hg_eq] at this
      simpa using this
    · intro π₁ _ π₂ _ h
      exact mul_right_cancel h
    · intro τ hτ
      have hfτ : f₀ ∘ τ = f₀ := (Finset.mem_filter.mp (Finset.mem_coe.mp hτ)).2
      refine ⟨τ * π₀.symm, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
        inv_mul_cancel_right τ π₀⟩
      funext i
      change f₀ (τ (π₀.symm i)) = g i
      rw [hg_eq]
      exact congrFun hfτ (π₀.symm i)
  -- Step 3: Equate `n! = orbit.card * |Stab(f₀)|` with `orbit.card * countFactorialProd F₀`
  -- and cancel.
  have hcard_univ :
      n.factorial =
        orbit.card * (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ f₀ ∘ π = f₀).card := by
    have h1 := congrArg Finset.card hpart
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Finset.card_biUnion hdisj,
      Finset.sum_congr rfl hfiber_eq, Finset.sum_const, smul_eq_mul] at h1
    exact h1
  have horbit_pos : 0 < orbit.card := Finset.card_pos.mpr ⟨f₀, by simp [orbit, F₀]⟩
  have hstab_eq :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ f ∘ π = f) =
        Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ f₀ ∘ π = f₀ := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, _root_.funext_iff]
    exact ⟨fun h i ↦ Subtype.ext (h i), fun h i ↦ congrArg Subtype.val (h i)⟩
  rw [hstab_eq, ← hcf_eq]
  refine Nat.eq_of_mul_eq_mul_left horbit_pos ?_
  rw [← hcard_univ, card_filter_ofFn_coe_mul_countFactorialProd hF₀_card]

end CountFactorialProd

end Multiset

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

namespace MvPolynomial

section Witnesses

/-- Distinct coordinate variables `X 0` and `X 1` in `MvPolynomial (Fin 2) R` are orthogonal under
`weightedBilin s` for every weight `s : Fin 2 → R`. -/
theorem weightedBilin_X_zero_X_one {R : Type*} [CommSemiring R] (s : Fin 2 → R) :
    weightedBilin s (X 0 : MvPolynomial (Fin 2) R) (X 1) = 0 := by
  rw [X, X, weightedBilin_monomial, ite_eq_right]
  intro h
  have h0 := congrArg (fun α : Fin 2 →₀ ℕ ↦ α 0) h
  simp at h0

/-- Positive nondegeneracy witness: over `ℤ`, for strictly positive weights `s 0 = 2`, `s 1 = 3`,
the linear form `X 0 + X 1` has strictly positive self-pairing `5 ≠ 0`. -/
theorem weightedBilin_X_add_X_self_ne_zero :
    weightedBilin ![2, 3]
      ((X 0 + X 1 : MvPolynomial (Fin 2) ℤ)) (X 0 + X 1) = 5 ∧
      weightedBilin ![2, 3]
        ((X 0 + X 1 : MvPolynomial (Fin 2) ℤ)) (X 0 + X 1) ≠ 0 := by
  have hval : weightedBilin (![2, 3] : Fin 2 → ℤ)
      ((X 0 + X 1 : MvPolynomial (Fin 2) ℤ)) (X 0 + X 1) = 5 := by
    simp only [map_add, LinearMap.add_apply, weightedBilin_X_zero_X_one]
    rw [weightedBilin_comm _ (X 1) (X 0), weightedBilin_X_zero_X_one]
    simp [X]
  refine ⟨hval, ?_⟩
  rw [hval]
  decide

/-- Non-vacuous shift-adjointness witness on `MvPolynomial (Fin 2) R` over any nontrivial
commutative semiring `R`: at `p = X 0`, `q = X 1`, both sides of
`mul_weightedBilin_elementaryShift` evaluate to `1 ≠ 0` when `s = 1`. -/
theorem mul_weightedBilin_elementaryShift_X_witness {R : Type*} [CommSemiring R] [Nontrivial R] :
    weightedBilin (fun _ : Fin 2 ↦ (1 : R))
        (elementaryShift 0 1 (X 0 : MvPolynomial (Fin 2) R)) (X 1) = 1 ∧
      weightedBilin (fun _ : Fin 2 ↦ (1 : R))
        (X 0 : MvPolynomial (Fin 2) R) (elementaryShiftAdjoint 1 0 1 (X 1)) = 1 ∧
      weightedBilin (fun _ : Fin 2 ↦ (1 : R))
        (elementaryShift 0 1 (X 0 : MvPolynomial (Fin 2) R)) (X 1) ≠ 0 := by
  have h1 : weightedBilin (fun _ : Fin 2 ↦ (1 : R))
      (elementaryShift 0 1 (X 0 : MvPolynomial (Fin 2) R)) (X 1) = 1 := by
    rw [elementaryShift_apply, pderiv_X_self, mul_one, X, weightedBilin_monomial_left,
      coeff_monomial, ite_eq_left rfl, monomialProdWeight_single]
    simp
  have h2 : weightedBilin (fun _ : Fin 2 ↦ (1 : R))
      (X 0 : MvPolynomial (Fin 2) R) (elementaryShiftAdjoint 1 0 1 (X 1)) = 1 := by
    have hadj := mul_weightedBilin_elementaryShift (fun _ : Fin 2 ↦ (1 : R)) 0 1
      (X 0 : MvPolynomial (Fin 2) R) (X 1)
    rw [one_mul] at hadj
    exact hadj.symm.trans h1
  refine ⟨h1, h2, ?_⟩
  rw [h1]
  exact one_ne_zero

/-- **Sharpness of the nonvanishing weight hypothesis**: over any nontrivial commutative semiring
`R`, if `s i = 0`, then `X i ≠ 0` lies in the radical of `weightedBilin s`
(`∀ q, weightedBilin s (X i) q = 0`), so the orthogonal basis expansion fails without nonzero
weights. -/
theorem exists_ne_zero_weightedBilin_eq_zero_of_weight_zero {σ R : Type*} [CommSemiring R]
    [Nontrivial R] {s : σ → R} {i : σ} (hi : s i = 0) :
    ∃ p : MvPolynomial σ R, p ≠ 0 ∧ ∀ q : MvPolynomial σ R, weightedBilin s p q = 0 := by
  refine ⟨X i, X_ne_zero i, fun q ↦ ?_⟩
  rw [X, weightedBilin_monomial_left, monomialProdWeight_single, pow_one, hi, zero_mul, zero_mul]

end Witnesses

end MvPolynomial
