/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import TauCeti.Algebra.Algebra.Resolvent
public import TauCeti.Algebra.Lie.Derivation.Basic

import PaperLib.Algebra.Algebra.OuterAut
import TauCeti.Algebra.Algebra.Spectrum

/-!
# Algebraic Resolvent Calculus, Neumann--Laurent Expansions, and Derivations

This module extends `TauCeti.Algebra.Algebra.Resolvent` and `TauCeti.Algebra.Algebra.Spectrum`
with unconditional commutation and equivariance properties of the algebraic resolvent, finite
Neumann--Laurent expansions and nilpotent resolvent formulas, monic polynomial quotient resolvent
identities and spectral mapping over arbitrary commutative rings, and noncommutative derivation
identities for resolvents and their powers, all proved unconditionally under standard Lean axioms:

1. **Unconditional commutation, symmetric scalar shifts, and equivariance**: `a` commutes with
   `resolvent a r` and all resolvents `resolvent a r`, `resolvent a s` pairwise commute for every
   scalar `r, s`; on `resolventSet R a`, `r • resolvent a r = 1 + resolvent a r * a` and
   `a * resolvent a r = resolvent a r * a = r • resolvent a r - 1`; unit-reflecting algebra
   homomorphisms `[IsLocalHom φ]`, algebra equivalences, and unit conjugations intertwine
   `resolvent` unconditionally across all scalars `r : R`.
2. **Finite Neumann--Laurent expansion, nilpotent resolvents, and polynomial spectral mapping**:
   the scalar-power telescoping identity `pow_smul_resolvent_eq_sum_add` over any commutative
   semiring, truncated Laurent expansion `resolvent_eq_sum_inv_pow_smul_add` and exact finite
   Laurent formula `resolvent_eq_sum_of_pow_eq_zero` (with `spectrum 𝕜 a = {0}` on nontrivial
   algebras) for nilpotent elements over a field, and the monic linear quotient factorization
   `algebraMap_eval_sub_aeval_eq_mul_divByMonic` yielding both
   `algebraMap_eval_sub_aeval_mul_resolvent` and the forward polynomial spectral mapping inclusion
   `eval_image_subset_aeval` over any commutative ring `R`.
3. **Derivations of resolvents and commuting power Leibniz formula**: `D (resolvent a r) =
   resolvent a r * D a * resolvent a r` and, when `Commute (D a) a`, `D (resolvent a r ^ m) =
   m • (D a * resolvent a r ^ (m + 1))` at full noncommutative `[CommSemiring R] [Ring A]`
   generality for Leibniz `R`-linear maps, specialized to `TauCeti.derivationLieAlgebra R A` and
   Mathlib's `Derivation R A A`, together with concrete witnesses on `Matrix (Fin 2) (Fin 2) ℚ`.

## Main results

* `spectrum.commute_resolvent`, `spectrum.resolvent_comm`: unconditional commutation of `a` with
  its resolvents and of any two resolvents of `a`.
* `spectrum.smul_resolvent_eq_one_add_resolvent_mul`,
  `spectrum.mul_resolvent_eq_smul_resolvent_sub_one`,
  `spectrum.resolvent_mul_eq_smul_resolvent_sub_one`: symmetric scalar-shift identities on the
  resolvent set.
* `spectrum.map_resolvent_of_isLocalHom`, `spectrum.algEquiv_resolvent`,
  `spectrum.units_conj_resolvent`: unconditional equivariance under unit-reflecting algebra
  homomorphisms, algebra equivalences, and unit conjugation.
* `spectrum.pow_smul_resolvent_eq_sum_add`, `spectrum.resolvent_eq_sum_inv_pow_smul_add`,
  `spectrum.mem_resolventSet_of_pow_eq_zero`, `spectrum.resolvent_eq_sum_of_pow_eq_zero`,
  `spectrum.eq_singleton_zero_of_pow_eq_zero`: finite Neumann--Laurent expansions and nilpotent
  resolvent and spectrum formulas.
* `spectrum.algebraMap_eval_sub_aeval_eq_mul_divByMonic`,
  `spectrum.algebraMap_eval_sub_aeval_eq_divByMonic_mul`,
  `spectrum.algebraMap_eval_sub_aeval_mul_resolvent`,
  `spectrum.resolvent_mul_algebraMap_eval_sub_aeval`, `spectrum.eval_mem_aeval`,
  `spectrum.eval_image_subset_aeval`: monic-quotient resolvent identity and polynomial spectral
  mapping over arbitrary commutative rings.
* `spectrum.linearMap_resolvent_of_leibniz`,
  `spectrum.linearMap_resolvent_pow_of_leibniz_of_commute`,
  `spectrum.derivationLieAlgebra_resolvent`,
  `spectrum.derivationLieAlgebra_resolvent_pow_of_commute`,
  `spectrum.derivation_resolvent`, `spectrum.derivation_resolvent_pow`: resolvent derivative and
  commuting Leibniz power formulas.
* `spectrum.resolvent_matrix_single_zero_one_rat`,
  `spectrum.innerDerivation_resolvent_matrix_single_ne_zero`: concrete nilpotent resolvent and
  nontrivial derivation examples on `Matrix (Fin 2) (Fin 2) ℚ`.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch.
  III, ISBN 3-540-64243-9, Zbl 0904.00001.
* [T. Kato, *Perturbation Theory for Linear Operators*][kato_1995] (1995), Springer, Classics in
  Mathematics, Ch. I & III, doi:10.1007/978-3-642-66282-9.

## Tags

resolvent, spectrum, Neumann series, Laurent expansion, derivation, Leibniz rule
-/

public section

open Polynomial

namespace spectrum

/-! ### Commutation, symmetric scalar shifts, and equivariance of resolvents -/

section CommShifts

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

private lemma sub_mul_resolvent {a : A} {r : R} (hr : r ∈ resolventSet R a) :
    (algebraMap R A r - a) * resolvent a r = 1 := by
  rw [resolvent, Ring.mul_inverse_cancel _ (mem_resolventSet_iff.mp hr)]

private lemma resolvent_mul_sub {a : A} {r : R} (hr : r ∈ resolventSet R a) :
    resolvent a r * (algebraMap R A r - a) = 1 := by
  rw [resolvent, Ring.inverse_mul_cancel _ (mem_resolventSet_iff.mp hr)]

/-- Every algebra element `a` commutes with every resolvent `resolvent a r` (both on the resolvent
set and on the spectrum). -/
theorem commute_resolvent (a : A) (r : R) : Commute a (resolvent a r) :=
  (Commute.refl a).resolvent_right r

/-- Any two resolvents `resolvent a r` and `resolvent a s` of the same element `a` commute. -/
theorem resolvent_comm (a : A) (r s : R) : Commute (resolvent a r) (resolvent a s) :=
  (commute_resolvent a r).symm.resolvent_right s

/-- Right-multiplied scalar-shift identity on the resolvent set:
`r • resolvent a r = 1 + resolvent a r * a`. -/
theorem smul_resolvent_eq_one_add_resolvent_mul {a : A} {r : R} (hr : r ∈ resolventSet R a) :
    r • resolvent a r = 1 + resolvent a r * a := by
  rw [(commute_resolvent a r).symm.eq, smul_resolvent_eq_one_add_mul_resolvent hr]

/-- On the resolvent set, `a * resolvent a r = r • resolvent a r - 1`. -/
theorem mul_resolvent_eq_smul_resolvent_sub_one {a : A} {r : R} (hr : r ∈ resolventSet R a) :
    a * resolvent a r = r • resolvent a r - 1 := by
  rw [smul_resolvent_eq_one_add_mul_resolvent hr, add_sub_cancel_left]

/-- On the resolvent set, `resolvent a r * a = r • resolvent a r - 1`. -/
theorem resolvent_mul_eq_smul_resolvent_sub_one {a : A} {r : R} (hr : r ∈ resolventSet R a) :
    resolvent a r * a = r • resolvent a r - 1 := by
  rw [(commute_resolvent a r).symm.eq, mul_resolvent_eq_smul_resolvent_sub_one hr]

end CommShifts

section Equivariance

variable {R A B : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- Every unit-reflecting `R`-algebra homomorphism `φ` intertwines `resolvent` unconditionally at
all scalars `r : R`. -/
@[simp, grind =]
theorem map_resolvent_of_isLocalHom {F : Type*} [FunLike F A B] [AlgHomClass F R A B]
    (φ : F) [IsLocalHom φ] (a : A) (r : R) :
    φ (resolvent a r) = resolvent (φ a) r := by
  by_cases hr : r ∈ spectrum R a
  · have hrφ : r ∈ spectrum R (φ a) := by rwa [AlgHom.spectrum_apply_eq φ a]
    rw [resolvent_zero_of_mem_spectrum hr, map_zero, resolvent_zero_of_mem_spectrum hrφ]
  · exact AlgHom.map_resolvent φ (Set.notMem_compl_iff.mp hr)

/-- Every `R`-algebra equivalence intertwines `resolvent` unconditionally at all scalars `r : R`. -/
theorem algEquiv_resolvent {E : Type*} [EquivLike E A B] [AlgEquivClass E R A B]
    (e : E) (a : A) (r : R) :
    e (resolvent a r) = resolvent (e a) r :=
  map_resolvent_of_isLocalHom e a r

end Equivariance

section UnitsConj

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

/-- Conjugation by a unit `u : Aˣ` intertwines `resolvent` unconditionally at all scalars
`r : R`. -/
@[simp, grind =]
theorem units_conj_resolvent (u : Aˣ) (a : A) (r : R) :
    (u : A) * resolvent a r * (↑u⁻¹ : A) = resolvent ((u : A) * a * (↑u⁻¹ : A)) r := by
  simpa only [Algebra.conjAlgAut_apply] using algEquiv_resolvent (Algebra.conjAlgAut R A u) a r

end UnitsConj

/-! ### Finite Neumann--Laurent expansion, nilpotent resolvents, and polynomial mapping -/

section TelescopingSemiring

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

/-- **Scalar-power telescoping identity**: on the resolvent set, multiplying `resolvent a r` by
`r ^ n` expands into the truncated geometric sum plus remainder `a ^ n * resolvent a r`. -/
theorem pow_smul_resolvent_eq_sum_add {a : A} {r : R} (hr : r ∈ resolventSet R a) (n : ℕ) :
    r ^ n • resolvent a r =
      (∑ k ∈ Finset.range n, r ^ (n - 1 - k) • a ^ k) + a ^ n * resolvent a r := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hsum :
        ∑ k ∈ Finset.range n, r • (r ^ (n - 1 - k) • a ^ k) =
          ∑ k ∈ Finset.range n, r ^ (n - k) • a ^ k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hnk : n - k = (n - 1 - k) + 1 := by
        have := Finset.mem_range.mp hk
        omega
      rw [hnk, pow_succ', mul_smul]
    calc
      r ^ (n + 1) • resolvent a r
          = r • (r ^ n • resolvent a r) := by rw [pow_succ', mul_smul]
      _ = r • (∑ k ∈ Finset.range n, r ^ (n - 1 - k) • a ^ k) +
            r • (a ^ n * resolvent a r) := by rw [ih, smul_add]
      _ = (∑ k ∈ Finset.range n, r ^ (n - k) • a ^ k) +
            a ^ n * (r • resolvent a r) := by
          rw [Finset.smul_sum, hsum, mul_smul_comm]
      _ = (∑ k ∈ Finset.range n, r ^ (n - k) • a ^ k) +
            a ^ n * (1 + a * resolvent a r) := by
          rw [smul_resolvent_eq_one_add_mul_resolvent hr]
      _ = ((∑ k ∈ Finset.range n, r ^ (n - k) • a ^ k) + a ^ n) +
            a ^ (n + 1) * resolvent a r := by
          rw [mul_add, mul_one, ← add_assoc, ← mul_assoc, ← pow_succ]
      _ = (∑ k ∈ Finset.range (n + 1), r ^ (n + 1 - 1 - k) • a ^ k) +
            a ^ (n + 1) * resolvent a r := by
          simp [Finset.sum_range_succ]

end TelescopingSemiring

section NilpotentField

variable {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]

/-- **Truncated Laurent expansion of the resolvent** over a field `𝕜` at any nonzero point of the
resolvent set. -/
theorem resolvent_eq_sum_inv_pow_smul_add {a : A} {r : 𝕜} (hr : r ∈ resolventSet 𝕜 a)
    (hr0 : r ≠ 0) (n : ℕ) :
    resolvent a r =
      (∑ k ∈ Finset.range n, (r ^ (k + 1))⁻¹ • a ^ k) +
        (r ^ n)⁻¹ • (a ^ n * resolvent a r) := by
  have h := congrArg ((r ^ n)⁻¹ • ·) (pow_smul_resolvent_eq_sum_add hr n)
  rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero n hr0), one_smul, smul_add, Finset.smul_sum] at h
  refine h.trans (congrArg (· + (r ^ n)⁻¹ • (a ^ n * resolvent a r)) ?_)
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [smul_smul]
  congr 1
  have hn : n = n - 1 - k + (k + 1) := by
    have := Finset.mem_range.mp hk
    omega
  nth_rw 1 [hn]
  rw [pow_add, mul_inv_rev, inv_mul_cancel_right₀ (pow_ne_zero _ hr0)]

/-- Auxiliary telescoping product `(r • 1 - a) * ∑_{k < n} r^{-(k+1)} • a^k = 1 - r^{-n} • a^n`. -/
private lemma sub_mul_sum_inv_pow_smul (a : A) {r : 𝕜} (hr0 : r ≠ 0) (n : ℕ) :
    (algebraMap 𝕜 A r - a) * (∑ k ∈ Finset.range n, (r ^ (k + 1))⁻¹ • a ^ k) =
      1 - (r ^ n)⁻¹ • a ^ n := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_smul, mul_smul_comm, ← pow_succ']
    have hpow : r * (r ^ (n + 1))⁻¹ = (r ^ n)⁻¹ := by
      rw [pow_succ, mul_inv_rev, mul_inv_cancel_left₀ hr0]
    rw [hpow]
    abel

/-- If `a ^ n = 0` over a field `𝕜`, then every nonzero scalar `r ≠ 0` belongs to
`resolventSet 𝕜 a`. -/
theorem mem_resolventSet_of_pow_eq_zero {a : A} {n : ℕ} (ha : a ^ n = 0) {r : 𝕜} (hr0 : r ≠ 0) :
    r ∈ resolventSet 𝕜 a := by
  let S : A := ∑ k ∈ Finset.range n, (r ^ (k + 1))⁻¹ • a ^ k
  have hleft : (algebraMap 𝕜 A r - a) * S = 1 := by
    simpa [S, ha] using sub_mul_sum_inv_pow_smul a hr0 n
  have hcomm : Commute (algebraMap 𝕜 A r - a) S :=
    (Algebra.commute_algebraMap_left r S).sub_left <|
      Commute.sum_right _ _ _ fun k _ ↦ ((Commute.refl a).pow_right k).smul_right _
  exact mem_resolventSet_of_left_right_inverse hleft (hcomm.symm.eq.trans hleft)

/-- Exact finite Laurent series of the resolvent of an element satisfying `a ^ n = 0` at every
nonzero scalar `r ≠ 0`. -/
theorem resolvent_eq_sum_of_pow_eq_zero {a : A} {n : ℕ} (ha : a ^ n = 0) {r : 𝕜} (hr0 : r ≠ 0) :
    resolvent a r = ∑ k ∈ Finset.range n, (r ^ (k + 1))⁻¹ • a ^ k := by
  rw [resolvent_eq_sum_inv_pow_smul_add (mem_resolventSet_of_pow_eq_zero ha hr0) hr0 n,
    ha, zero_mul, smul_zero, add_zero]

/-- In a nontrivial algebra over a field `𝕜`, any nilpotent element satisfying `a ^ n = 0`
(which automatically forces `0 < n`) has spectrum `{0}`. -/
theorem eq_singleton_zero_of_pow_eq_zero [Nontrivial A] {a : A} {n : ℕ} (ha : a ^ n = 0) :
    spectrum 𝕜 a = {0} := by
  ext r
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hr
    by_contra hr0
    exact hr (mem_resolventSet_of_pow_eq_zero ha hr0)
  · rintro rfl
    rw [zero_mem_iff]
    intro hu
    exact not_isUnit_zero (ha ▸ hu.pow n)

end NilpotentField

section PolynomialMapping

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private lemma C_eval_sub_eq_C_sub_X_mul_divByMonic (p : R[X]) (r : R) :
    C (p.eval r) - p = (C r - X) * (p /ₘ (X - C r)) := by
  have h := p.modByMonic_add_div (X - C r)
  rw [modByMonic_X_sub_C_eq_C_eval] at h
  calc
    C (p.eval r) - p = C (p.eval r) - (C (p.eval r) + (X - C r) * (p /ₘ (X - C r))) := by
      nth_rw 2 [← h]
    _ = (C r - X) * (p /ₘ (X - C r)) := by ring

/-- Over any commutative ring `R`, the difference `algebraMap R A (p.eval r) - aeval a p` factors
as `(algebraMap R A r - a) * aeval a (p /ₘ (X - C r))`. -/
theorem algebraMap_eval_sub_aeval_eq_mul_divByMonic (p : R[X]) (a : A) (r : R) :
    algebraMap R A (p.eval r) - aeval a p =
      (algebraMap R A r - a) * aeval a (p /ₘ (X - C r)) := by
  simpa only [map_sub, map_mul, aeval_C, aeval_X] using
    congrArg (aeval a) (C_eval_sub_eq_C_sub_X_mul_divByMonic p r)

/-- Commuting right-factored companion of `algebraMap_eval_sub_aeval_eq_mul_divByMonic`. -/
theorem algebraMap_eval_sub_aeval_eq_divByMonic_mul (p : R[X]) (a : A) (r : R) :
    algebraMap R A (p.eval r) - aeval a p =
      aeval a (p /ₘ (X - C r)) * (algebraMap R A r - a) := by
  have hpoly : C (p.eval r) - p = (p /ₘ (X - C r)) * (C r - X) :=
    (C_eval_sub_eq_C_sub_X_mul_divByMonic p r).trans (mul_comm _ _)
  simpa only [map_sub, map_mul, aeval_C, aeval_X] using congrArg (aeval a) hpoly

/-- **Polynomial monic-quotient resolvent identity** (right multiplication by `resolvent a r`):
on the resolvent set, `(algebraMap R A (p.eval r) - aeval a p) * resolvent a r` equals
`aeval a (p /ₘ (X - C r))`. -/
theorem algebraMap_eval_sub_aeval_mul_resolvent {a : A} {r : R} (hr : r ∈ resolventSet R a)
    (p : R[X]) :
    (algebraMap R A (p.eval r) - aeval a p) * resolvent a r = aeval a (p /ₘ (X - C r)) := by
  rw [algebraMap_eval_sub_aeval_eq_divByMonic_mul, mul_assoc, sub_mul_resolvent hr, mul_one]

/-- **Polynomial monic-quotient resolvent identity** (left multiplication by `resolvent a r`):
on the resolvent set, `resolvent a r * (algebraMap R A (p.eval r) - aeval a p)` equals
`aeval a (p /ₘ (X - C r))`. -/
theorem resolvent_mul_algebraMap_eval_sub_aeval {a : A} {r : R} (hr : r ∈ resolventSet R a)
    (p : R[X]) :
    resolvent a r * (algebraMap R A (p.eval r) - aeval a p) = aeval a (p /ₘ (X - C r)) := by
  rw [algebraMap_eval_sub_aeval_eq_mul_divByMonic, ← mul_assoc, resolvent_mul_sub hr, one_mul]

/-- Over any commutative ring `R`, if `r ∈ spectrum R a` then `p.eval r ∈ spectrum R (aeval a p)`.
-/
theorem eval_mem_aeval {a : A} {r : R} (hr : r ∈ spectrum R a) (p : R[X]) :
    p.eval r ∈ spectrum R (aeval a p) := by
  rw [mem_iff] at hr ⊢
  intro hu
  obtain ⟨u, hu⟩ := hu
  apply hr
  have hleft : (algebraMap R A r - a) * (aeval a (p /ₘ (X - C r)) * ↑u⁻¹) = 1 := by
    rw [← mul_assoc, ← algebraMap_eval_sub_aeval_eq_mul_divByMonic, ← hu, u.mul_inv]
  have hright : (↑u⁻¹ * aeval a (p /ₘ (X - C r))) * (algebraMap R A r - a) = 1 := by
    rw [mul_assoc, ← algebraMap_eval_sub_aeval_eq_divByMonic_mul, ← hu, u.inv_mul]
  exact mem_resolventSet_of_left_right_inverse hleft hright

/-- **Forward polynomial spectral mapping over arbitrary commutative rings**: polynomial evaluation
maps `spectrum R a` into `spectrum R (aeval a p)`, generalizing `spectrum.subset_polynomial_aeval`
from fields to arbitrary commutative rings `R`. -/
theorem eval_image_subset_aeval (a : A) (p : R[X]) :
    (fun r ↦ p.eval r) '' spectrum R a ⊆ spectrum R (aeval a p) := by
  rintro _ ⟨r, hr, rfl⟩
  exact eval_mem_aeval hr p

end PolynomialMapping

/-! ### Derivations of resolvents and commuting Leibniz power formula -/

section DerivationsGeneral

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

private lemma linearMap_one_of_leibniz (D : A →ₗ[R] A)
    (hD : ∀ x y : A, D (x * y) = x * D y + D x * y) : D 1 = 0 := by
  simpa using hD 1 1

/-- **Derivative of the resolvent** under any `R`-linear endomorphism `D : A →ₗ[R] A` satisfying
the Leibniz rule `∀ x y, D (x * y) = x * D y + D x * y`: for `r ∈ resolventSet R a`,
`D (resolvent a r) = resolvent a r * D a * resolvent a r`. -/
theorem linearMap_resolvent_of_leibniz (D : A →ₗ[R] A)
    (hD : ∀ x y : A, D (x * y) = x * D y + D x * y) {a : A} {r : R}
    (hr : r ∈ resolventSet R a) :
    D (resolvent a r) = resolvent a r * D a * resolvent a r := by
  have hD1 : D 1 = 0 := linearMap_one_of_leibniz D hD
  have hDr : D (algebraMap R A r) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hD1, smul_zero]
  have hcancel : (algebraMap R A r - a) * D (resolvent a r) = D a * resolvent a r := by
    have h0 : D ((algebraMap R A r - a) * resolvent a r) = 0 := by
      rw [sub_mul_resolvent hr, hD1]
    rw [hD, map_sub, hDr, zero_sub, neg_mul, ← sub_eq_add_neg, sub_eq_zero] at h0
    exact h0
  calc
    D (resolvent a r)
        = 1 * D (resolvent a r) := (one_mul _).symm
    _ = (resolvent a r * (algebraMap R A r - a)) * D (resolvent a r) := by
        rw [resolvent_mul_sub hr]
    _ = resolvent a r * ((algebraMap R A r - a) * D (resolvent a r)) := mul_assoc _ _ _
    _ = resolvent a r * (D a * resolvent a r) := by rw [hcancel]
    _ = resolvent a r * D a * resolvent a r := (mul_assoc _ _ _).symm

/-- **Commuting Leibniz power formula for resolvents**: if `D : A →ₗ[R] A` satisfies the Leibniz
rule and `Commute (D a) a`, then for every `r ∈ resolventSet R a` and `m : ℕ`,
`D (resolvent a r ^ m) = m • (D a * resolvent a r ^ (m + 1))`. -/
theorem linearMap_resolvent_pow_of_leibniz_of_commute (D : A →ₗ[R] A)
    (hD : ∀ x y : A, D (x * y) = x * D y + D x * y) {a : A} (hcomm : Commute (D a) a)
    {r : R} (hr : r ∈ resolventSet R a) (m : ℕ) :
    D (resolvent a r ^ m) = m • (D a * resolvent a r ^ (m + 1)) := by
  have hc : Commute (D a) (resolvent a r) := hcomm.resolvent_right r
  have h1 : D (resolvent a r) = D a * resolvent a r ^ 2 := by
    rw [linearMap_resolvent_of_leibniz D hD hr, hc.symm.eq, mul_assoc, ← sq]
  induction m with
  | zero =>
    simp [linearMap_one_of_leibniz D hD]
  | succ m ih =>
    rw [pow_succ, hD, ih, h1]
    have hleft : resolvent a r ^ m * (D a * resolvent a r ^ 2) =
        D a * resolvent a r ^ (m + 2) := by
      rw [← mul_assoc, (hc.symm.pow_left m).eq, mul_assoc, ← pow_add]
    have hright : (m • (D a * resolvent a r ^ (m + 1))) * resolvent a r =
        m • (D a * resolvent a r ^ (m + 2)) := by
      rw [smul_mul_assoc, mul_assoc, ← pow_succ]
    rw [hleft, hright, add_comm, ← succ_nsmul]

end DerivationsGeneral

section DerivationLieAlgebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Derivative of `resolvent a r` under a bundled noncommutative derivation
`D : TauCeti.derivationLieAlgebra R A`. -/
theorem derivationLieAlgebra_resolvent (D : TauCeti.derivationLieAlgebra R A) {a : A} {r : R}
    (hr : r ∈ resolventSet R a) :
    (D : Module.End R A) (resolvent a r) =
      resolvent a r * (D : Module.End R A) a * resolvent a r :=
  linearMap_resolvent_of_leibniz (D : Module.End R A)
    (fun x y ↦ (TauCeti.derivationLieAlgebra.leibniz D x y).trans (add_comm _ _)) hr

/-- Commuting Leibniz power formula for `resolvent a r ^ m` under a bundled noncommutative
derivation `D : TauCeti.derivationLieAlgebra R A`. -/
theorem derivationLieAlgebra_resolvent_pow_of_commute (D : TauCeti.derivationLieAlgebra R A)
    {a : A} (hcomm : Commute ((D : Module.End R A) a) a) {r : R} (hr : r ∈ resolventSet R a)
    (m : ℕ) :
    (D : Module.End R A) (resolvent a r ^ m) =
      m • ((D : Module.End R A) a * resolvent a r ^ (m + 1)) :=
  linearMap_resolvent_pow_of_leibniz_of_commute (D : Module.End R A)
    (fun x y ↦ (TauCeti.derivationLieAlgebra.leibniz D x y).trans (add_comm _ _)) hcomm hr m

end DerivationLieAlgebra

section CommutativeDerivation

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]

/-- Derivative of `resolvent a r` under Mathlib's commutative `Derivation R A A`. -/
theorem derivation_resolvent (D : Derivation R A A) {a : A} {r : R}
    (hr : r ∈ resolventSet R a) :
    D (resolvent a r) = resolvent a r * D a * resolvent a r :=
  linearMap_resolvent_of_leibniz (D : A →ₗ[R] A)
    (fun x y ↦ by
      simp only [Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
      ring) hr

/-- Leibniz power formula for `resolvent a r ^ m` under Mathlib's commutative `Derivation R A A`.
-/
theorem derivation_resolvent_pow (D : Derivation R A A) {a : A} {r : R}
    (hr : r ∈ resolventSet R a) (m : ℕ) :
    D (resolvent a r ^ m) = m • (D a * resolvent a r ^ (m + 1)) :=
  linearMap_resolvent_pow_of_leibniz_of_commute (D : A →ₗ[R] A)
    (fun x y ↦ by
      simp only [Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
      ring) (Commute.all (D a) a) hr m

end CommutativeDerivation

/-! ### Concrete nilpotent and derivation examples on `Matrix (Fin 2) (Fin 2) ℚ` -/

section MatrixWitness

/-- On `Matrix (Fin 2) (Fin 2) ℚ`, the strictly upper-triangular matrix `a = E_{01}(1)` satisfies
`a ^ 2 = 0`, `1 ∈ resolventSet ℚ a`, `0 ∈ spectrum ℚ a`, and `resolvent a 1 = 1 + a`. -/
theorem resolvent_matrix_single_zero_one_rat :
    (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) ^ 2 = 0 ∧
      (1 : ℚ) ∈ resolventSet ℚ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) ∧
      (0 : ℚ) ∈ spectrum ℚ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) ∧
      resolvent (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) (1 : ℚ) =
        1 + Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) := by
  have ha2 : (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) ^ 2 = 0 := by simp [sq]
  have hr1 : (1 : ℚ) ∈ resolventSet ℚ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) :=
    mem_resolventSet_of_pow_eq_zero ha2 one_ne_zero
  have hspec0 : (0 : ℚ) ∈ spectrum ℚ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) := by
    rw [eq_singleton_zero_of_pow_eq_zero ha2]
    exact Set.mem_singleton 0
  have hres :
      resolvent (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) (1 : ℚ) =
        1 + Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) := by
    rw [resolvent_eq_sum_of_pow_eq_zero ha2 one_ne_zero, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp
  exact ⟨ha2, hr1, hspec0, hres⟩

/-- On `Matrix (Fin 2) (Fin 2) ℚ`, the inner derivation `ad(E_{00}(1))` acts nontrivially on the
resolvent `resolvent (E_{01}(1)) 1`. -/
theorem innerDerivation_resolvent_matrix_single_ne_zero :
    ((TauCeti.innerDerivation ℚ (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ)) :
        Module.End ℚ (Matrix (Fin 2) (Fin 2) ℚ))
      (resolvent (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) (1 : ℚ))) ≠ 0 := by
  set a : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single (0 : Fin 2) (1 : Fin 2) 1
  set z : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single (0 : Fin 2) (0 : Fin 2) 1
  set D : TauCeti.derivationLieAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
    TauCeti.innerDerivation ℚ z
  obtain ⟨ha2, hr1, -, hres⟩ := resolvent_matrix_single_zero_one_rat
  have hDa : (D : Module.End ℚ (Matrix (Fin 2) (Fin 2) ℚ)) a = a := by
    rw [TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def]
    simp [z, a]
  have hDres : (D : Module.End ℚ (Matrix (Fin 2) (Fin 2) ℚ)) (resolvent a (1 : ℚ)) = a := by
    rw [derivationLieAlgebra_resolvent D hr1, hDa, hres]
    calc
      (1 + a) * a * (1 + a) = a + 2 * a ^ 2 + a ^ 2 * a := by noncomm_ring
      _ = a := by rw [ha2]; simp
  rw [hDres]
  intro h0
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 1) h0
  simp [a] at h01

end MatrixWitness

end spectrum
