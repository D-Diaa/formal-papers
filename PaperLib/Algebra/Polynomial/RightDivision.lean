/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Polynomial.Opposites

import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Monic Remainder Rigidity and Noncommutative Right Polynomial Division

This module develops two foundational polynomial division structures over general (possibly
noncommutative or zero-divisor) rings, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Monic Remainder Rigidity and Truncated Polynomials**:
   low-degree remainder uniqueness and quotient–remainder rigidity modulo an arbitrary monic
   polynomial `E : R[X]`, order-`d` truncated polynomials `PaperLib.Polynomial.truncRemainder`,
   order-`d` monic polynomials with prescribed lower coefficients
   `PaperLib.Polynomial.monicOfLowerCoeff`, and their Euclidean modular reductions.
2. **Opposite Polynomial Ring Isomorphism, Noncommutative Evaluation, and Right Monic Division**:
   degree and monicity transport across the canonical opposite-ring isomorphism
   `Polynomial.opRingEquiv` (`R[X]ᵐᵒᵖ ≃+* Rᵐᵒᵖ[X]`), noncommutative product evaluation rules for
   commuting/central right factors (`eval_mul_of_commute`, `eval_mul_map_algebraMap`) and unique
   linear roots, right Euclidean division `PaperLib.Polynomial.divByMonicRight` and
   `PaperLib.Polynomial.modByMonicRight`, and the noncommutative right Bézout remainder and right
   root-factor theorems modulo `X - C a`.

## Main definitions

* `PaperLib.Polynomial.truncRemainder`, `PaperLib.Polynomial.monicOfLowerCoeff`: order-`d`
  truncated polynomials and monic degree-`d` polynomials with prescribed lower-order coefficients.
* `PaperLib.Polynomial.divByMonicRight`, `PaperLib.Polynomial.modByMonicRight`: right Euclidean
  quotient and remainder by a monic polynomial over an arbitrary associative ring.

## Main results

* `PaperLib.Polynomial.Monic.eq_zero_of_mul_left_degree_lt`,
  `PaperLib.Polynomial.Monic.eq_zero_of_mul_right_degree_lt`,
  `PaperLib.Polynomial.Monic.eq_zero_of_sub_eq_mul_of_degree_lt`,
  `PaperLib.Polynomial.Monic.eq_of_sub_eq_mul_of_degree_lt`,
  `PaperLib.Polynomial.Monic.eq_zero_of_sub_eq_mul_right_of_degree_lt`,
  `PaperLib.Polynomial.Monic.eq_of_sub_eq_mul_right_of_degree_lt`,
  `PaperLib.Polynomial.Monic.eq_zero_of_sub_eq_mul_of_natDegree_lt`,
  `PaperLib.Polynomial.Monic.eq_of_sub_eq_mul_of_natDegree_lt`,
  `PaperLib.Polynomial.Monic.eq_left_of_mul_add_eq_of_degree_lt`,
  `PaperLib.Polynomial.Monic.eq_right_of_mul_add_eq_of_degree_lt`,
  `PaperLib.Polynomial.Monic.eq_left_of_mul_right_add_eq_of_degree_lt`,
  `PaperLib.Polynomial.Monic.eq_right_of_mul_right_add_eq_of_degree_lt`: low-degree vanishing and
  quotient–remainder uniqueness modulo a monic polynomial.
* `PaperLib.Polynomial.truncRemainder_eq_modByMonic_X_pow`,
  `PaperLib.Polynomial.X_pow_modByMonic_monicOfLowerCoeff`,
  `PaperLib.Polynomial.truncRemainder_modByMonic_monicOfLowerCoeff`: modular reduction identities
  for truncated remainders and `monicOfLowerCoeff`.
* `PaperLib.Polynomial.coeff_opRingEquiv_symm`, `PaperLib.Polynomial.degree_opRingEquiv`,
  `PaperLib.Polynomial.monic_opRingEquiv_iff`: inverse coefficient, degree, and monicity lemmas
  for `Polynomial.opRingEquiv` (`R[X]ᵐᵒᵖ ≃+* Rᵐᵒᵖ[X]`).
* `PaperLib.Polynomial.eval_linear_unit_eq_zero_iff`,
  `PaperLib.Polynomial.existsUnique_eval_linear_eq_zero`,
  `PaperLib.Polynomial.eval_mul_of_commute`, `PaperLib.Polynomial.eval_mul_map_algebraMap`:
  noncommutative linear root uniqueness and product rules for `Polynomial.eval` with commuting
  or central right factors.
* `PaperLib.Polynomial.divByMonicRight_mul_add_modByMonicRight`,
  `PaperLib.Polynomial.modByMonicRight_eq_zero_iff_exists_mul`,
  `PaperLib.Polynomial.modByMonicRight_X_sub_C`,
  `PaperLib.Polynomial.existsUnique_mul_X_sub_C_add_C`,
  `PaperLib.Polynomial.exists_mul_X_sub_C_iff_eval_eq_zero`: right monic Euclidean division, the
  right Bézout remainder theorem, unique linear right division, and the noncommutative right
  factor theorem.

## References

* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics, vol. 189, Springer,
  1999, `doi:10.1007/978-1-4612-0525-8`.
* P. M. Cohn, *Basic Algebra: Groups, Rings and Fields*, Springer, 2003,
  `doi:10.1007/978-0-85729-428-9`.
* S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics, vol. 211, Springer, 2002,
  `doi:10.1007/978-1-4613-0041-0`.
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

section MonicLowDegreeRemainderUniqueness

variable {R : Type*} [Ring R]

/-- Over a ring `R`, if `E : R[X]` is monic and `(M * E).degree < E.degree`, then `M = 0`. -/
theorem Monic.eq_zero_of_mul_left_degree_lt {E M : R[X]} (hE : E.Monic)
    (hdeg : (M * E).degree < E.degree) : M = 0 := by
  nontriviality R
  by_contra hM
  rw [hE.degree_mul, degree_eq_natDegree hM, degree_eq_natDegree hE.ne_zero, ← Nat.cast_add,
    Nat.cast_lt] at hdeg
  omega

/-- Over a ring `R`, if `E : R[X]` is monic and `(E * M).degree < E.degree`, then `M = 0`. -/
theorem Monic.eq_zero_of_mul_right_degree_lt {E M : R[X]} (hE : E.Monic)
    (hdeg : (E * M).degree < E.degree) : M = 0 :=
  Monic.eq_zero_of_mul_left_degree_lt hE (by rwa [← hE.degree_mul_comm M])

/-- Over a ring `R`, if `E : R[X]` is monic, `R₁.degree < E.degree`, `R₂.degree < E.degree`,
and `R₁ - R₂ = M * E`, then `M = 0`. -/
theorem Monic.eq_zero_of_sub_eq_mul_of_degree_lt {E R₁ R₂ M : R[X]}
    (hE : E.Monic) (h₁ : R₁.degree < E.degree) (h₂ : R₂.degree < E.degree)
    (h : R₁ - R₂ = M * E) : M = 0 :=
  Monic.eq_zero_of_mul_left_degree_lt hE
    (lt_of_le_of_lt (h ▸ degree_sub_le R₁ R₂) (max_lt h₁ h₂))

/-- Over a ring `R`, if `E : R[X]` is monic, `R₁.degree < E.degree`, `R₂.degree < E.degree`,
and `R₁ - R₂ = M * E`, then `R₁ = R₂`. -/
theorem Monic.eq_of_sub_eq_mul_of_degree_lt {E R₁ R₂ M : R[X]} (hE : E.Monic)
    (h₁ : R₁.degree < E.degree) (h₂ : R₂.degree < E.degree) (h : R₁ - R₂ = M * E) : R₁ = R₂ := by
  rw [Monic.eq_zero_of_sub_eq_mul_of_degree_lt hE h₁ h₂ h, zero_mul] at h
  exact sub_eq_zero.mp h

/-- Over a ring `R`, if `E : R[X]` is monic, `R₁.degree < E.degree`, `R₂.degree < E.degree`,
and `R₁ - R₂ = E * M`, then `M = 0`. -/
theorem Monic.eq_zero_of_sub_eq_mul_right_of_degree_lt {E R₁ R₂ M : R[X]}
    (hE : E.Monic) (h₁ : R₁.degree < E.degree) (h₂ : R₂.degree < E.degree)
    (h : R₁ - R₂ = E * M) : M = 0 :=
  Monic.eq_zero_of_mul_right_degree_lt hE
    (lt_of_le_of_lt (h ▸ degree_sub_le R₁ R₂) (max_lt h₁ h₂))

/-- Over a ring `R`, if `E : R[X]` is monic, `R₁.degree < E.degree`, `R₂.degree < E.degree`,
and `R₁ - R₂ = E * M`, then `R₁ = R₂`. -/
theorem Monic.eq_of_sub_eq_mul_right_of_degree_lt {E R₁ R₂ M : R[X]}
    (hE : E.Monic) (h₁ : R₁.degree < E.degree) (h₂ : R₂.degree < E.degree)
    (h : R₁ - R₂ = E * M) : R₁ = R₂ := by
  rw [Monic.eq_zero_of_sub_eq_mul_right_of_degree_lt hE h₁ h₂ h, mul_zero] at h
  exact sub_eq_zero.mp h

/-- Over a ring `R`, if `E : R[X]` is monic and `P.natDegree < E.natDegree`, then
`P.degree < E.degree`. -/
theorem Monic.degree_lt_of_natDegree_lt {E P : R[X]} (hE : E.Monic)
    (hP : P.natDegree < E.natDegree) : P.degree < E.degree := by
  rcases subsingleton_or_nontrivial R with _ | _
  · simp [Subsingleton.elim P 0, Subsingleton.elim E 0] at hP
  · rw [degree_eq_natDegree hE.ne_zero]
    rcases eq_or_ne P 0 with rfl | hP0
    · simp
    · exact (natDegree_lt_iff_degree_lt hP0).mp hP

/-- Over a ring `R`, if `E : R[X]` is monic, `R₁.natDegree < E.natDegree`,
`R₂.natDegree < E.natDegree`, and `R₁ - R₂ = M * E`, then `M = 0`. -/
theorem Monic.eq_zero_of_sub_eq_mul_of_natDegree_lt {E R₁ R₂ M : R[X]}
    (hE : E.Monic) (h₁ : R₁.natDegree < E.natDegree) (h₂ : R₂.natDegree < E.natDegree)
    (h : R₁ - R₂ = M * E) : M = 0 :=
  Monic.eq_zero_of_sub_eq_mul_of_degree_lt hE (Monic.degree_lt_of_natDegree_lt hE h₁)
    (Monic.degree_lt_of_natDegree_lt hE h₂) h

/-- Over a ring `R`, if `E : R[X]` is monic, `R₁.natDegree < E.natDegree`,
`R₂.natDegree < E.natDegree`, and `R₁ - R₂ = M * E`, then `R₁ = R₂`. -/
theorem Monic.eq_of_sub_eq_mul_of_natDegree_lt {E R₁ R₂ M : R[X]}
    (hE : E.Monic) (h₁ : R₁.natDegree < E.natDegree) (h₂ : R₂.natDegree < E.natDegree)
    (h : R₁ - R₂ = M * E) : R₁ = R₂ :=
  Monic.eq_of_sub_eq_mul_of_degree_lt hE (Monic.degree_lt_of_natDegree_lt hE h₁)
    (Monic.degree_lt_of_natDegree_lt hE h₂) h

/-- Over a ring `R`, if `E : R[X]` is monic, `R₁.degree < E.degree`, `R₂.degree < E.degree`,
and `Q₁ * E + R₁ = Q₂ * E + R₂`, then `Q₁ = Q₂`. -/
theorem Monic.eq_left_of_mul_add_eq_of_degree_lt {E Q₁ Q₂ R₁ R₂ : R[X]}
    (hE : E.Monic) (h₁ : R₁.degree < E.degree) (h₂ : R₂.degree < E.degree)
    (h : Q₁ * E + R₁ = Q₂ * E + R₂) : Q₁ = Q₂ := by
  have hsub : R₁ - R₂ = (Q₂ - Q₁) * E := by
    rw [sub_mul, sub_eq_sub_iff_add_eq_add, add_comm R₁, h, add_comm]
  exact (sub_eq_zero.mp (Monic.eq_zero_of_sub_eq_mul_of_degree_lt hE h₁ h₂ hsub)).symm

/-- Over a ring `R`, if `E : R[X]` is monic, `R₁.degree < E.degree`, `R₂.degree < E.degree`,
and `Q₁ * E + R₁ = Q₂ * E + R₂`, then `R₁ = R₂`. -/
theorem Monic.eq_right_of_mul_add_eq_of_degree_lt {E Q₁ Q₂ R₁ R₂ : R[X]}
    (hE : E.Monic) (h₁ : R₁.degree < E.degree) (h₂ : R₂.degree < E.degree)
    (h : Q₁ * E + R₁ = Q₂ * E + R₂) : R₁ = R₂ := by
  rw [Monic.eq_left_of_mul_add_eq_of_degree_lt hE h₁ h₂ h] at h
  exact add_left_cancel h

/-- Over a ring `R`, if `E : R[X]` is monic, `R₁.degree < E.degree`, `R₂.degree < E.degree`,
and `E * Q₁ + R₁ = E * Q₂ + R₂`, then `Q₁ = Q₂`. -/
theorem Monic.eq_left_of_mul_right_add_eq_of_degree_lt {E Q₁ Q₂ R₁ R₂ : R[X]}
    (hE : E.Monic) (h₁ : R₁.degree < E.degree) (h₂ : R₂.degree < E.degree)
    (h : E * Q₁ + R₁ = E * Q₂ + R₂) : Q₁ = Q₂ := by
  have hsub : R₁ - R₂ = E * (Q₂ - Q₁) := by
    rw [mul_sub, sub_eq_sub_iff_add_eq_add, add_comm R₁, h, add_comm]
  exact (sub_eq_zero.mp (Monic.eq_zero_of_sub_eq_mul_right_of_degree_lt hE h₁ h₂ hsub)).symm

/-- Over a ring `R`, if `E : R[X]` is monic, `R₁.degree < E.degree`, `R₂.degree < E.degree`,
and `E * Q₁ + R₁ = E * Q₂ + R₂`, then `R₁ = R₂`. -/
theorem Monic.eq_right_of_mul_right_add_eq_of_degree_lt {E Q₁ Q₂ R₁ R₂ : R[X]}
    (hE : E.Monic) (h₁ : R₁.degree < E.degree) (h₂ : R₂.degree < E.degree)
    (h : E * Q₁ + R₁ = E * Q₂ + R₂) : R₁ = R₂ := by
  rw [Monic.eq_left_of_mul_right_add_eq_of_degree_lt hE h₁ h₂ h] at h
  exact add_left_cancel h

end MonicLowDegreeRemainderUniqueness

section TruncatedRemainderSemiring

variable {R : Type*} [Semiring R]

/-- Over a semiring `R`, `PaperLib.Polynomial.truncRemainder` maps `(d, c)` to the order-`d`
truncated polynomial `∑ k ∈ Finset.range d, C (c k) * X ^ k` in `R[X]`. -/
@[expose]
noncomputable def truncRemainder (d : ℕ) (c : ℕ → R) : R[X] :=
  ∑ k ∈ Finset.range d, C (c k) * X ^ k

/-- Unapplied unfolding equation for `PaperLib.Polynomial.truncRemainder`. -/
theorem truncRemainder_def :
    (truncRemainder : ℕ → (ℕ → R) → R[X]) =
      fun d c ↦ ∑ k ∈ Finset.range d, C (c k) * X ^ k :=
  rfl

/-- Evaluates `PaperLib.Polynomial.truncRemainder d c` as `∑ k ∈ Finset.range d, C (c k) * X ^ k`.
-/
@[grind =]
theorem truncRemainder_apply (d : ℕ) (c : ℕ → R) :
    truncRemainder d c = ∑ k ∈ Finset.range d, C (c k) * X ^ k :=
  rfl

/-- The order-`0` truncated remainder `PaperLib.Polynomial.truncRemainder 0 c` is `0`. -/
@[simp, grind =]
theorem truncRemainder_zero (c : ℕ → R) : truncRemainder 0 c = 0 := by
  simp [truncRemainder]

/-- At order `d + 1`, `PaperLib.Polynomial.truncRemainder` splits off `C (c d) * X ^ d`. -/
theorem truncRemainder_succ (d : ℕ) (c : ℕ → R) :
    truncRemainder (d + 1) c = truncRemainder d c + C (c d) * X ^ d := by
  rw [truncRemainder, truncRemainder, Finset.sum_range_succ]

/-- For `k < d`, the `k`-th coefficient of `PaperLib.Polynomial.truncRemainder d c` is `c k`. -/
@[simp, grind =]
theorem coeff_truncRemainder_of_lt {d k : ℕ} (hk : k < d) (c : ℕ → R) :
    (truncRemainder d c).coeff k = c k := by
  rw [truncRemainder, finsetSum_coeff]
  simp [Finset.mem_range.mpr hk]

/-- For `d ≤ k`, the `k`-th coefficient of `PaperLib.Polynomial.truncRemainder d c` vanishes. -/
@[simp, grind =]
theorem coeff_truncRemainder_of_le {d k : ℕ} (hk : d ≤ k) (c : ℕ → R) :
    (truncRemainder d c).coeff k = 0 := by
  rw [truncRemainder, finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hne : k ≠ j := (Nat.ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)).symm
  simp [hne]

/-- Over any semiring `R`, `truncRemainder d c` has degree strictly less than `d`. -/
theorem degree_truncRemainder_lt (d : ℕ) (c : ℕ → R) : (truncRemainder d c).degree < d :=
  (degree_lt_iff_coeff_zero _ d).mpr fun _ hm ↦ coeff_truncRemainder_of_le hm c

/-- For `0 < d`, `truncRemainder d c` has natural degree strictly less than `d`. -/
theorem natDegree_truncRemainder_lt {d : ℕ} (hd : 0 < d) (c : ℕ → R) :
    (truncRemainder d c).natDegree < d := by
  by_cases h0 : truncRemainder d c = 0
  · simpa [h0] using hd
  · exact (natDegree_lt_iff_degree_lt h0).mpr (degree_truncRemainder_lt d c)

end TruncatedRemainderSemiring

section MonicOfLowerCoeffRing

variable {R : Type*} [Ring R]

/-- Over a ring `R`, `PaperLib.Polynomial.monicOfLowerCoeff` maps `(d, a)` to the monic
degree-`d` polynomial `X ^ d + truncRemainder d a` with lower-order coefficient sequence `a`. -/
@[expose]
noncomputable def monicOfLowerCoeff (d : ℕ) (a : ℕ → R) : R[X] :=
  X ^ d + truncRemainder d a

/-- Unapplied unfolding equation for `PaperLib.Polynomial.monicOfLowerCoeff`. -/
theorem monicOfLowerCoeff_def :
    (monicOfLowerCoeff : ℕ → (ℕ → R) → R[X]) = fun d a ↦ X ^ d + truncRemainder d a :=
  rfl

/-- Evaluates `PaperLib.Polynomial.monicOfLowerCoeff d a` as `X ^ d + truncRemainder d a`. -/
@[grind =]
theorem monicOfLowerCoeff_apply (d : ℕ) (a : ℕ → R) :
    monicOfLowerCoeff d a = X ^ d + truncRemainder d a :=
  rfl

/-- For `k < d`, the `k`-th coefficient of `PaperLib.Polynomial.monicOfLowerCoeff d a` is `a k`.
-/
@[simp, grind =]
theorem coeff_monicOfLowerCoeff_of_lt {d k : ℕ} (hk : k < d) (a : ℕ → R) :
    (monicOfLowerCoeff d a).coeff k = a k := by
  rw [monicOfLowerCoeff, coeff_add, coeff_X_pow,
    ite_eq_right_iff.mpr fun h ↦ absurd h hk.ne, zero_add, coeff_truncRemainder_of_lt hk]

/-- The degree-`d` coefficient of `PaperLib.Polynomial.monicOfLowerCoeff d a` is `1`. -/
@[simp, grind =]
theorem coeff_monicOfLowerCoeff_self (d : ℕ) (a : ℕ → R) :
    (monicOfLowerCoeff d a).coeff d = 1 := by
  rw [monicOfLowerCoeff, coeff_add, coeff_X_pow_self, coeff_truncRemainder_of_le le_rfl, add_zero]

/-- For `d < k`, the `k`-th coefficient of `PaperLib.Polynomial.monicOfLowerCoeff d a` vanishes. -/
@[simp, grind =]
theorem coeff_monicOfLowerCoeff_of_lt_self {d k : ℕ} (hk : d < k) (a : ℕ → R) :
    (monicOfLowerCoeff d a).coeff k = 0 := by
  rw [monicOfLowerCoeff, coeff_add, coeff_X_pow,
    ite_eq_right_iff.mpr fun h ↦ absurd h hk.ne', zero_add, coeff_truncRemainder_of_le hk.le]

/-- Over a nontrivial ring `R`, `PaperLib.Polynomial.monicOfLowerCoeff d a` has degree `d`. -/
@[simp, grind =]
theorem degree_monicOfLowerCoeff [Nontrivial R] (d : ℕ) (a : ℕ → R) :
    (monicOfLowerCoeff d a).degree = d := by
  rw [monicOfLowerCoeff, degree_add_eq_left_of_degree_lt]
  · exact degree_X_pow d
  · rw [degree_X_pow d]
    exact degree_truncRemainder_lt d a

/-- Over a nontrivial ring `R`, `PaperLib.Polynomial.monicOfLowerCoeff d a` has natural degree
`d`. -/
@[simp, grind =]
theorem natDegree_monicOfLowerCoeff [Nontrivial R] (d : ℕ) (a : ℕ → R) :
    (monicOfLowerCoeff d a).natDegree = d :=
  natDegree_eq_of_degree_eq_some (degree_monicOfLowerCoeff d a)

/-- Over any ring `R`, `monicOfLowerCoeff d a` is monic. -/
theorem monic_monicOfLowerCoeff (d : ℕ) (a : ℕ → R) : (monicOfLowerCoeff d a).Monic := by
  nontriviality R
  rw [Monic.def, leadingCoeff, natDegree_monicOfLowerCoeff, coeff_monicOfLowerCoeff_self]

/-- Over a ring `R`, if `E : R[X]` is monic of natural degree `d` and
`truncRemainder d c - truncRemainder d c' = M * E`, then `M = 0`. -/
theorem eq_zero_of_truncRemainder_sub_eq_mul {d : ℕ} {E M : R[X]}
    {c c' : ℕ → R} (hE : E.Monic) (hd : E.natDegree = d)
    (h : truncRemainder d c - truncRemainder d c' = M * E) : M = 0 := by
  nontriviality R
  have hdegE : E.degree = d := by rw [degree_eq_natDegree hE.ne_zero, hd]
  exact Monic.eq_zero_of_sub_eq_mul_of_degree_lt hE (hdegE ▸ degree_truncRemainder_lt d c)
    (hdegE ▸ degree_truncRemainder_lt d c') h

/-- Over a ring `R`, if `E : R[X]` is monic of natural degree `d` and
`truncRemainder d c - truncRemainder d c' = M * E`, then
`truncRemainder d c = truncRemainder d c'`. -/
theorem truncRemainder_eq_of_sub_eq_mul {d : ℕ} {E M : R[X]}
    {c c' : ℕ → R} (hE : E.Monic) (hd : E.natDegree = d)
    (h : truncRemainder d c - truncRemainder d c' = M * E) :
    truncRemainder d c = truncRemainder d c' := by
  rw [eq_zero_of_truncRemainder_sub_eq_mul hE hd h, zero_mul] at h
  exact sub_eq_zero.mp h

/-- Over a ring `R`, if `E : R[X]` is monic of natural degree `d` and
`truncRemainder d c - truncRemainder d c' = M * E`, then `c k = c' k` for every `k < d`. -/
theorem coeff_eq_of_truncRemainder_sub_eq_mul {d k : ℕ} {E M : R[X]}
    {c c' : ℕ → R} (hE : E.Monic) (hd : E.natDegree = d)
    (h : truncRemainder d c - truncRemainder d c' = M * E) (hk : k < d) : c k = c' k := by
  have heq := congr_arg (fun p : R[X] ↦ p.coeff k) (truncRemainder_eq_of_sub_eq_mul hE hd h)
  simpa [coeff_truncRemainder_of_lt hk] using heq

/-- Over a ring `R`, if `truncRemainder d c - truncRemainder d c' = M * monicOfLowerCoeff d a`,
then `c k = c' k` for every `k < d`. -/
theorem coeff_eq_of_truncRemainder_sub_eq_mul_monicOfLowerCoeff {d k : ℕ}
    {M : R[X]} {a c c' : ℕ → R}
    (h : truncRemainder d c - truncRemainder d c' = M * monicOfLowerCoeff d a) (hk : k < d) :
    c k = c' k := by
  nontriviality R
  exact coeff_eq_of_truncRemainder_sub_eq_mul (monic_monicOfLowerCoeff d a)
    (natDegree_monicOfLowerCoeff d a) h hk

/-- The monic Euclidean remainder of `X ^ d` modulo `PaperLib.Polynomial.monicOfLowerCoeff d a`
is `-truncRemainder d a`. -/
@[simp, grind =]
theorem X_pow_modByMonic_monicOfLowerCoeff (d : ℕ) (a : ℕ → R) :
    X ^ d %ₘ monicOfLowerCoeff d a = -truncRemainder d a := by
  nontriviality R
  refine ((div_modByMonic_unique 1 (-truncRemainder d a) (monic_monicOfLowerCoeff d a))
    ⟨?_, ?_⟩).2
  · rw [monicOfLowerCoeff, mul_one, neg_add_cancel_comm_assoc]
  · rw [degree_neg, degree_monicOfLowerCoeff]
    exact degree_truncRemainder_lt d a

/-- Any order-`d` truncated remainder is already reduced modulo
`PaperLib.Polynomial.monicOfLowerCoeff d a`. -/
@[simp, grind =]
theorem truncRemainder_modByMonic_monicOfLowerCoeff (d : ℕ) (a c : ℕ → R) :
    truncRemainder d c %ₘ monicOfLowerCoeff d a = truncRemainder d c := by
  nontriviality R
  refine ((div_modByMonic_unique 0 (truncRemainder d c) (monic_monicOfLowerCoeff d a))
    ⟨by simp, ?_⟩).2
  rw [degree_monicOfLowerCoeff]
  exact degree_truncRemainder_lt d c

/-- Over any ring `R`, `truncRemainder d P.coeff` coincides with the monic Euclidean remainder
`P %ₘ X ^ d`. -/
theorem truncRemainder_eq_modByMonic_X_pow (d : ℕ) (P : R[X]) :
    truncRemainder d P.coeff = P %ₘ X ^ d := by
  nontriviality R
  let Q : R[X] :=
    ∑ k ∈ Finset.range (P.natDegree + 1 - d), C (P.coeff (d + k)) * X ^ k
  refine ((div_modByMonic_unique Q (truncRemainder d P.coeff) (monic_X_pow d))
    ⟨?_, ?_⟩).2.symm
  · ext m
    rw [coeff_add, coeff_X_pow_mul']
    by_cases hm : m < d
    · simp [coeff_truncRemainder_of_lt hm, not_le.mpr hm]
    · have hdm : d ≤ m := le_of_not_gt hm
      rw [coeff_truncRemainder_of_le hdm, zero_add]
      by_cases hdeg : m ≤ P.natDegree
      · have hlt : m - d < P.natDegree + 1 - d := by omega
        simp [hdm, Q, hlt, Nat.add_sub_cancel' hdm]
      · have hnlt : ¬ m - d < P.natDegree + 1 - d := by omega
        simp [hdm, Q, hnlt, coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hdeg)]
  · rw [degree_X_pow]
    exact degree_truncRemainder_lt d P.coeff

end MonicOfLowerCoeffRing

section OppositeRingEquiv

open MulOpposite

/-- Coefficients of `(Polynomial.opRingEquiv R).symm q` are obtained by applying `MulOpposite.unop`
coefficientwise. -/
@[scoped simp, scoped grind =]
theorem coeff_opRingEquiv_symm {R : Type*} [Semiring R] (q : Rᵐᵒᵖ[X]) (n : ℕ) :
    (unop ((opRingEquiv R).symm q)).coeff n = unop (q.coeff n) := by
  apply op_injective
  rw [← coeff_opRingEquiv, RingEquiv.apply_symm_apply, op_unop]

/-- `Polynomial.opRingEquiv R` preserves polynomial degree. -/
@[scoped simp, scoped grind =]
theorem degree_opRingEquiv {R : Type*} [Semiring R] (p : R[X]ᵐᵒᵖ) :
    (opRingEquiv R p).degree = (unop p).degree := by
  have hsupp : (opRingEquiv R p).support = (unop p).support := by ext n; simp [mem_support_iff]
  simp only [degree, hsupp]

/-- `Polynomial.opRingEquiv R` preserves and reflects monicity. -/
@[scoped simp, scoped grind =]
theorem monic_opRingEquiv_iff {R : Type*} [Semiring R] {p : R[X]ᵐᵒᵖ} :
    (opRingEquiv R p).Monic ↔ (unop p).Monic := by
  simp [Monic.def, op_eq_one_iff]

end OppositeRingEquiv

section RightEvalAndDivision

open MulOpposite

/-- When the leading coefficient of `C u * X + C c₀` is a unit `u : Rˣ`, the polynomial has the
unique right root `-(u⁻¹ : R) * c₀`. -/
theorem eval_linear_unit_eq_zero_iff {R : Type*} [Ring R] (u : Rˣ) (c₀ a : R) :
    (C (u : R) * X + C c₀).eval a = 0 ↔ a = -(↑u⁻¹ : R) * c₀ := by
  rw [eval_add, eval_C_mul, eval_X, eval_C, add_eq_zero_iff_eq_neg]
  refine ⟨fun h ↦ by rw [← Units.inv_mul_cancel_left u a, h, mul_neg, neg_mul], ?_⟩
  rintro rfl
  simp [neg_mul, Units.mul_inv_cancel_left]

/-- Existence and uniqueness of the right root of `C c₁ * X + C c₀` when `IsUnit c₁`. -/
theorem existsUnique_eval_linear_eq_zero {R : Type*} [Ring R] {c₁ : R} (hc₁ : IsUnit c₁)
    (c₀ : R) : ∃! a : R, (C c₁ * X + C c₀).eval a = 0 := by
  obtain ⟨u, rfl⟩ := hc₁
  refine ⟨-(↑u⁻¹ : R) * c₀, (eval_linear_unit_eq_zero_iff u c₀ _).mpr rfl, fun a ha ↦ ?_⟩
  exact (eval_linear_unit_eq_zero_iff u c₀ a).mp ha

/-- Over a noncommutative semiring `R`, evaluation `Polynomial.eval` is multiplicative on `P * Q`
whenever every coefficient of the right factor `Q` commutes with the evaluation point `a`. -/
theorem eval_mul_of_commute {R : Type*} [Semiring R] (P Q : R[X]) (a : R)
    (hQ : ∀ i, Commute (Q.coeff i) a) :
    (P * Q).eval a = P.eval a * Q.eval a :=
  eval₂_mul_noncomm (RingHom.id R) a hQ

/-- Right-multiplying by a central polynomial `M.map (algebraMap S R)` factors out under
`Polynomial.eval` at any point `a : R`. -/
theorem eval_mul_map_algebraMap {S R : Type*} [CommSemiring S] [Semiring R] [Algebra S R]
    (P : R[X]) (M : S[X]) (a : R) :
    (P * M.map (algebraMap S R)).eval a =
      P.eval a * (M.map (algebraMap S R)).eval a := by
  refine eval_mul_of_commute P (M.map (algebraMap S R)) a fun i ↦ ?_
  rw [coeff_map]
  exact Algebra.commutes (M.coeff i) a

/-- Right Euclidean quotient of `P : R[X]` by a monic polynomial `Q : R[X]` over a general ring
`R`, characterized by `P = divByMonicRight P Q * Q + modByMonicRight P Q`, constructed by
transporting left monic division in `Rᵐᵒᵖ[X]` along `Polynomial.opRingEquiv`. -/
@[expose]
noncomputable def divByMonicRight {R : Type*} [Ring R] (P Q : R[X]) : R[X] :=
  unop ((opRingEquiv R).symm (opRingEquiv R (op P) /ₘ opRingEquiv R (op Q)))

/-- Right Euclidean remainder of `P : R[X]` modulo a monic polynomial `Q : R[X]` over a general
ring `R`, satisfying `P = divByMonicRight P Q * Q + modByMonicRight P Q` and
`(modByMonicRight P Q).degree < Q.degree` when `[Nontrivial R]`. -/
@[expose]
noncomputable def modByMonicRight {R : Type*} [Ring R] (P Q : R[X]) : R[X] :=
  unop ((opRingEquiv R).symm (opRingEquiv R (op P) %ₘ opRingEquiv R (op Q)))

/-- Unfolding equation for `PaperLib.Polynomial.divByMonicRight`. -/
theorem divByMonicRight_def {R : Type*} [Ring R] (P Q : R[X]) :
    divByMonicRight P Q =
      unop ((opRingEquiv R).symm (opRingEquiv R (op P) /ₘ opRingEquiv R (op Q))) :=
  rfl

/-- Unfolding equation for `PaperLib.Polynomial.modByMonicRight`. -/
theorem modByMonicRight_def {R : Type*} [Ring R] (P Q : R[X]) :
    modByMonicRight P Q =
      unop ((opRingEquiv R).symm (opRingEquiv R (op P) %ₘ opRingEquiv R (op Q))) :=
  rfl

/-- Right monic division identity `divByMonicRight P Q * Q + modByMonicRight P Q = P`. -/
theorem divByMonicRight_mul_add_modByMonicRight {R : Type*} [Ring R] (P Q : R[X]) :
    divByMonicRight P Q * Q + modByMonicRight P Q = P := by
  apply op_injective
  apply (opRingEquiv R).injective
  rw [op_add, map_add, op_mul, map_mul, divByMonicRight_def, modByMonicRight_def]
  simp only [op_unop, RingEquiv.apply_symm_apply]
  rw [add_comm, modByMonic_add_div]

/-- Remainder identity `modByMonicRight P Q = P - divByMonicRight P Q * Q`. -/
theorem modByMonicRight_eq_sub_divByMonicRight_mul {R : Type*} [Ring R] (P Q : R[X]) :
    modByMonicRight P Q = P - divByMonicRight P Q * Q :=
  eq_sub_of_add_eq' (divByMonicRight_mul_add_modByMonicRight P Q)

/-- Degree bound `(modByMonicRight P Q).degree < Q.degree` for monic `Q` over a nontrivial ring.
-/
theorem degree_modByMonicRight_lt {R : Type*} [Ring R] [Nontrivial R] (P : R[X]) {Q : R[X]}
    (hQ : Q.Monic) : (modByMonicRight P Q).degree < Q.degree := by
  have hQ_op : (opRingEquiv R (op Q)).Monic := monic_opRingEquiv_iff.mpr hQ
  have hlt := degree_modByMonic_lt (opRingEquiv R (op P)) hQ_op
  rw [modByMonicRight_def, ← degree_opRingEquiv, RingEquiv.apply_symm_apply]
  rwa [degree_opRingEquiv, unop_op] at hlt

/-- Natural degree bound `(modByMonicRight P Q).natDegree < Q.natDegree` when `Q` is monic and
`Q ≠ 1`. -/
theorem natDegree_modByMonicRight_lt {R : Type*} [Ring R] (P : R[X]) {Q : R[X]}
    (hQ : Q.Monic) (hQ1 : Q ≠ 1) : (modByMonicRight P Q).natDegree < Q.natDegree := by
  have hQ_op : (opRingEquiv R (op Q)).Monic := monic_opRingEquiv_iff.mpr hQ
  have hQ1_op : opRingEquiv R (op Q) ≠ 1 := fun h ↦
    hQ1 (op_injective ((opRingEquiv R).injective (h.trans (map_one (opRingEquiv R)).symm)))
  have hlt := natDegree_modByMonic_lt (opRingEquiv R (op P)) hQ_op hQ1_op
  rw [modByMonicRight_def, ← natDegree_opRingEquiv, RingEquiv.apply_symm_apply]
  rwa [natDegree_opRingEquiv, unop_op] at hlt

/-- Quotient uniqueness for right monic division over a nontrivial ring. -/
theorem divByMonicRight_eq_of_mul_add_eq {R : Type*} [Ring R] [Nontrivial R] {P E : R[X]}
    (Q R₀ : R[X]) (hE : E.Monic) (h : Q * E + R₀ = P) (hdeg : R₀.degree < E.degree) :
    divByMonicRight P E = Q :=
  Monic.eq_left_of_mul_add_eq_of_degree_lt hE (degree_modByMonicRight_lt P hE) hdeg
    ((divByMonicRight_mul_add_modByMonicRight P E).trans h.symm)

/-- Remainder uniqueness for right monic division over a nontrivial ring. -/
theorem modByMonicRight_eq_of_mul_add_eq {R : Type*} [Ring R] [Nontrivial R] {P E : R[X]}
    (Q R₀ : R[X]) (hE : E.Monic) (h : Q * E + R₀ = P) (hdeg : R₀.degree < E.degree) :
    modByMonicRight P E = R₀ :=
  Monic.eq_right_of_mul_add_eq_of_degree_lt hE (degree_modByMonicRight_lt P hE) hdeg
    ((divByMonicRight_mul_add_modByMonicRight P E).trans h.symm)

/-- Over any ring `R`, right remainder modulo a monic polynomial `Q` vanishes iff `Q` is a right
divisor of `P`. -/
theorem modByMonicRight_eq_zero_iff_exists_mul {R : Type*} [Ring R] (P : R[X]) {Q : R[X]}
    (hQ : Q.Monic) : modByMonicRight P Q = 0 ↔ ∃ D : R[X], P = D * Q := by
  nontriviality R
  constructor
  · intro h0
    refine ⟨divByMonicRight P Q, ?_⟩
    have h := divByMonicRight_mul_add_modByMonicRight P Q
    rwa [h0, add_zero, eq_comm] at h
  · rintro ⟨D, rfl⟩
    exact modByMonicRight_eq_of_mul_add_eq D 0 hQ (add_zero _)
      (by simp [degree_eq_natDegree hQ.ne_zero])

/-- When `Q` commutes with `divByMonicRight P Q`, right quotient `divByMonicRight P Q` coincides
with `P /ₘ Q`. -/
theorem divByMonicRight_eq_divByMonic_of_commute {R : Type*} [Ring R] (P : R[X])
    {Q : R[X]} (hQ : Q.Monic) (hcomm : Commute (divByMonicRight P Q) Q) :
    divByMonicRight P Q = P /ₘ Q := by
  nontriviality R
  have h1 : Q * (P /ₘ Q) + P %ₘ Q = P := by rw [add_comm, modByMonic_add_div]
  have h2 : Q * divByMonicRight P Q + modByMonicRight P Q = P := by
    rw [← hcomm.eq, divByMonicRight_mul_add_modByMonicRight]
  exact Monic.eq_left_of_mul_right_add_eq_of_degree_lt hQ
    (degree_modByMonicRight_lt P hQ) (degree_modByMonic_lt P hQ) (h2.trans h1.symm)

/-- When `Q` commutes with `divByMonicRight P Q`, right remainder `modByMonicRight P Q` coincides
with `P %ₘ Q`. -/
theorem modByMonicRight_eq_modByMonic_of_commute {R : Type*} [Ring R] (P : R[X])
    {Q : R[X]} (hQ : Q.Monic) (hcomm : Commute (divByMonicRight P Q) Q) :
    modByMonicRight P Q = P %ₘ Q := by
  nontriviality R
  have h1 : Q * (P /ₘ Q) + P %ₘ Q = P := by rw [add_comm, modByMonic_add_div]
  have h2 : Q * divByMonicRight P Q + modByMonicRight P Q = P := by
    rw [← hcomm.eq, divByMonicRight_mul_add_modByMonicRight]
  exact Monic.eq_right_of_mul_right_add_eq_of_degree_lt hQ
    (degree_modByMonicRight_lt P hQ) (degree_modByMonic_lt P hQ) (h2.trans h1.symm)

/-- Scalar polynomials `M.map (algebraMap S R)` over a commutative base `S` commute with all
polynomials in `R[X]`. -/
theorem commute_map_algebraMap {S R : Type*} [CommSemiring S] [Semiring R] [Algebra S R]
    (P : R[X]) (M : S[X]) : Commute P (M.map (algebraMap S R)) := by
  rw [Commute, SemiconjBy]
  induction M using _root_.Polynomial.induction_on' with
  | add M₁ M₂ ih₁ ih₂ => rw [_root_.Polynomial.map_add, mul_add, add_mul, ih₁, ih₂]
  | monomial k s =>
    rw [map_monomial, ← C_mul_X_pow_eq_monomial, ← mul_assoc, mul_assoc (C _), X_pow_mul,
      ← mul_assoc]
    congr 1; ext n; simp [Algebra.commutes]

/-- Over an `S`-algebra `R` with commutative `S`, right monic quotient by `M.map (algebraMap S R)`
agrees with `divByMonic`. -/
theorem divByMonicRight_map_algebraMap {S R : Type*} [CommSemiring S] [Ring R] [Algebra S R]
    (P : R[X]) {M : S[X]} (hM : M.Monic) :
    divByMonicRight P (M.map (algebraMap S R)) = P /ₘ M.map (algebraMap S R) :=
  divByMonicRight_eq_divByMonic_of_commute P (hM.map (algebraMap S R))
    (commute_map_algebraMap _ M)

/-- Over an `S`-algebra `R` with commutative `S`, right monic remainder by `M.map (algebraMap S R)`
agrees with `modByMonic`. -/
theorem modByMonicRight_map_algebraMap {S R : Type*} [CommSemiring S] [Ring R] [Algebra S R]
    (P : R[X]) {M : S[X]} (hM : M.Monic) :
    modByMonicRight P (M.map (algebraMap S R)) = P %ₘ M.map (algebraMap S R) :=
  modByMonicRight_eq_modByMonic_of_commute P (hM.map (algebraMap S R))
    (commute_map_algebraMap _ M)

/-- Right Euclidean quotient by `1` is the identity. -/
@[simp, grind =]
theorem divByMonicRight_one {R : Type*} [Ring R] (P : R[X]) :
    divByMonicRight P 1 = P := by
  simp [divByMonicRight_def]

/-- Right Euclidean remainder by `1` is `0`. -/
@[simp, grind =]
theorem modByMonicRight_one {R : Type*} [Ring R] (P : R[X]) :
    modByMonicRight P 1 = 0 := by
  simp [modByMonicRight_def]

/-- Right Euclidean quotient of `0` by any polynomial `Q` is `0`. -/
@[simp, grind =]
theorem zero_divByMonicRight {R : Type*} [Ring R] (Q : R[X]) :
    divByMonicRight (0 : R[X]) Q = 0 := by
  simp [divByMonicRight_def]

/-- Right Euclidean remainder of `0` by any polynomial `Q` is `0`. -/
@[simp, grind =]
theorem zero_modByMonicRight {R : Type*} [Ring R] (Q : R[X]) :
    modByMonicRight (0 : R[X]) Q = 0 := by
  simp [modByMonicRight_def]

/-- Over any ring `R`, the right Euclidean remainder of `P` modulo `X - C a` is `C (P.eval a)`. -/
@[simp, grind =]
theorem modByMonicRight_X_sub_C {R : Type*} [Ring R] (P : R[X]) (a : R) :
    modByMonicRight P (X - C a) = C (P.eval a) := by
  nontriviality R
  have hdeg_lt : (modByMonicRight P (X - C a)).degree < 1 := by
    simpa [degree_X_sub_C] using degree_modByMonicRight_lt P (monic_X_sub_C a)
  have hdeg_le : (modByMonicRight P (X - C a)).degree ≤ 0 :=
    Nat.WithBot.lt_one_iff_le_zero.mp hdeg_lt
  have hC := eq_C_of_degree_le_zero hdeg_le
  have heval : (modByMonicRight P (X - C a)).eval a = P.eval a := by
    rw [modByMonicRight_eq_sub_divByMonicRight_mul, eval_sub, eval_mul_X_sub_C, sub_zero]
  rw [hC, eval_C] at heval
  rw [hC, ← heval]

/-- Explicit decomposition `P = divByMonicRight P (X - C a) * (X - C a) + C (P.eval a)`
over any ring `R`. -/
theorem eq_divByMonicRight_mul_X_sub_C_add_C_eval {R : Type*} [Ring R] (P : R[X]) (a : R) :
    P = divByMonicRight P (X - C a) * (X - C a) + C (P.eval a) := by
  rw [← modByMonicRight_X_sub_C, divByMonicRight_mul_add_modByMonicRight]

/-- Natural degree formula `(divByMonicRight P (X - C a)).natDegree + 1 = P.natDegree` whenever
`0 < P.natDegree`. -/
theorem natDegree_divByMonicRight_X_sub_C_add_one {R : Type*} [Ring R] {P : R[X]}
    (hP : 0 < P.natDegree) (a : R) :
    (divByMonicRight P (X - C a)).natDegree + 1 = P.natDegree := by
  have : Nontrivial R := Nontrivial.of_polynomial_ne (ne_zero_of_natDegree_gt hP)
  have hmon : (opRingEquiv R (op (X - C a))).Monic := monic_opRingEquiv_iff.mpr (monic_X_sub_C a)
  have hnd : (divByMonicRight P (X - C a)).natDegree = P.natDegree - 1 := by
    rw [divByMonicRight_def, ← natDegree_opRingEquiv, RingEquiv.apply_symm_apply,
      natDegree_divByMonic _ hmon]
    simp
  omega

/-- **Monic Linear Right Division Theorem**: over any ring `R`, for every `P : R[X]` and `a : R`,
there exists a unique pair `(Q, r) : R[X] × R` such that `P = Q * (X - C a) + C r`; moreover
`Q = divByMonicRight P (X - C a)` and `r = P.eval a`. -/
theorem existsUnique_mul_X_sub_C_add_C {R : Type*} [Ring R] (P : R[X]) (a : R) :
    ∃! qr : R[X] × R, P = qr.1 * (X - C a) + C qr.2 := by
  refine ⟨(divByMonicRight P (X - C a), P.eval a),
    eq_divByMonicRight_mul_X_sub_C_add_C_eval P a, ?_⟩
  rintro ⟨Q, r⟩ hQr
  nontriviality R
  have hr : r = P.eval a := by
    have h1 := congrArg (fun S ↦ S.eval a) hQr
    simpa [eval_mul_X_sub_C] using h1.symm
  subst hr
  have huniq := divByMonicRight_eq_of_mul_add_eq Q (C (P.eval a)) (monic_X_sub_C a) hQr.symm
    (lt_of_le_of_lt degree_C_le (by simp [degree_X_sub_C]))
  exact Prod.ext huniq.symm rfl

/-- **Noncommutative Right Factor Theorem**: over any ring `R`, `X - C a` is a right factor of
`P : R[X]` if and only if `P.eval a = 0`. -/
theorem exists_mul_X_sub_C_iff_eval_eq_zero {R : Type*} [Ring R] (P : R[X]) (a : R) :
    (∃ Q : R[X], P = Q * (X - C a)) ↔ P.eval a = 0 := by
  constructor
  · rintro ⟨Q, rfl⟩
    exact eval_mul_X_sub_C a
  · intro ha
    refine ⟨divByMonicRight P (X - C a), ?_⟩
    simpa [ha] using eq_divByMonicRight_mul_X_sub_C_add_C_eval P a

end RightEvalAndDivision

end PaperLib.Polynomial
