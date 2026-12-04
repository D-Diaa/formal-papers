/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization

/-!
# Smooth Affine Charts of Short Weierstrass Elliptic Curves

Over an arbitrary commutative ring `K` and parameter `a : K`, this module sets up the two affine
coordinate rings
`WeierstrassChartRing0 K a = K[x, y] / (y² - x³ + a x)` and
`WeierstrassChartRing1 K a = K[w, u] / (u³ - w - a u w²)`
of the short Weierstrass curve `y² = x³ - a x`. When `K` is a field, both rings are integral
domains; when `(2 : K) ≠ 0`, `(3 : K) ≠ 0`, and `a ≠ 0`, both rings are smooth over `K`, equipped
with the injective transition homomorphism `embedWeierstrassChart0ToLocW1` into
`Localization.Away (weierstrassChart1W K a)` and the unit `weierstrassChart1Unit K a = 1 + a u₁ w₁`.

The final section specializes to `K = ℂ` and the square period lattice `Λ = ℤ i + ℤ` with
`a = g₂(Λ) / 4 ≠ 0` (`g₃(Λ) = 0`).

## Main declarations

* `PaperLib.AlgebraicGeometry.HodgeStructure.WeierstrassChartRing0`,
  `PaperLib.AlgebraicGeometry.HodgeStructure.WeierstrassChartRing1`: the two affine coordinate
  rings of `y² = x³ - a x`, with `IsDomain` instances over fields and smoothness theorems
  `smooth_weierstrassChartRing0`, `smooth_weierstrassChartRing1` when `2, 3, a ≠ 0`.
* `PaperLib.AlgebraicGeometry.HodgeStructure.weierstrassChart1Unit`,
  `PaperLib.AlgebraicGeometry.HodgeStructure.isUnit_weierstrassChart1Unit`,
  `PaperLib.AlgebraicGeometry.HodgeStructure.embedWeierstrassChart0ToLocW1`,
  `PaperLib.AlgebraicGeometry.HodgeStructure.embedWeierstrassChart0ToLocW1_injective`: algebraic
  gluing data and universal lifting homomorphisms `liftWeierstrassChart0AlgHom` and
  `liftWeierstrassChart1AlgHom`.
* `PaperLib.HeisenbergRealization.squarePeriodPair`,
  `PaperLib.HeisenbergRealization.squareCoeff`,
  `PaperLib.HeisenbergRealization.squarePeriodPair_g₃_eq_zero`,
  `PaperLib.HeisenbergRealization.squareCoeff_ne_zero`, and `CurveRing0` / `CurveRing1`:
  specialization to the square complex elliptic curve
  (`\label{subsec:ag-hodge-heisenberg-elliptic-charts}`,
  `\label{prop:ag-hodge-heisenberg-elliptic-charts}`).

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics 106,
  Springer, New York, 2009, §III.1 and §VI.3. DOI: `10.1007/978-0-387-09494-6`.
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, New York, 1977,
  Chapter III, §10. DOI: `10.1007/978-1-4757-3849-0`.
-/

public section

open Polynomial
open scoped Polynomial

universe u

namespace PaperLib.AlgebraicGeometry.HodgeStructure

/-! ### 1. General affine coordinate rings `WeierstrassChartRing0` and `WeierstrassChartRing1` -/

section GeneralCurveRings

variable (K : Type u) [CommRing K] (a : K)

/-- Defining polynomial `Y² - (X³ - a X)` over `K[X]` for the affine chart `E \ {O}`. -/
noncomputable def weierstrassChartPoly0 : (Polynomial K)[X] :=
  X ^ 2 - C (X ^ 3 - C a * X)

/-- First affine coordinate ring `K[x, y] / (y² - x³ + a x)` of `y² = x³ - a x`. -/
abbrev WeierstrassChartRing0 : Type u := AdjoinRoot (weierstrassChartPoly0 K a)

/-- Coordinate `x` in `WeierstrassChartRing0 K a`. -/
noncomputable def weierstrassChart0X : WeierstrassChartRing0 K a :=
  algebraMap (Polynomial K) (WeierstrassChartRing0 K a) Polynomial.X

/-- Coordinate `y` in `WeierstrassChartRing0 K a`. -/
noncomputable def weierstrassChart0Y : WeierstrassChartRing0 K a :=
  AdjoinRoot.root (weierstrassChartPoly0 K a)

/-- The defining equation `y₀² = x₀³ - a x₀` in `WeierstrassChartRing0 K a`. -/
theorem weierstrassChart0Y_sq :
    weierstrassChart0Y K a ^ 2 =
      weierstrassChart0X K a ^ 3 -
        algebraMap K (WeierstrassChartRing0 K a) a * weierstrassChart0X K a := by
  have h0 : aeval (weierstrassChart0Y K a) (weierstrassChartPoly0 K a) = 0 := by
    rw [weierstrassChart0Y, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simp only [weierstrassChartPoly0, map_sub, map_pow, aeval_X, aeval_C, map_mul] at h0
  have halg : algebraMap (Polynomial K) (WeierstrassChartRing0 K a) (C a) =
      algebraMap K (WeierstrassChartRing0 K a) a := rfl
  rw [halg] at h0
  exact sub_eq_zero.mp h0

/-- Defining polynomial `U³ - a W² U - W` over `K[W]` for the affine chart `E \ {y = 0}`. -/
noncomputable def weierstrassChartPoly1 : (Polynomial K)[X] :=
  X ^ 3 - C (C a * X ^ 2) * X - C X

/-- Second affine coordinate ring `K[w, u] / (u³ - w - a u w²)` of `y² = x³ - a x`. -/
abbrev WeierstrassChartRing1 : Type u := AdjoinRoot (weierstrassChartPoly1 K a)

/-- Coordinate `w = 1 / y` in `WeierstrassChartRing1 K a`. -/
noncomputable def weierstrassChart1W : WeierstrassChartRing1 K a :=
  algebraMap (Polynomial K) (WeierstrassChartRing1 K a) Polynomial.X

/-- Coordinate `u = x / y` in `WeierstrassChartRing1 K a`. -/
noncomputable def weierstrassChart1U : WeierstrassChartRing1 K a :=
  AdjoinRoot.root (weierstrassChartPoly1 K a)

/-- The defining equation `u₁³ = w₁ + a u₁ w₁²` in `WeierstrassChartRing1 K a`. -/
theorem weierstrassChart1U_cube :
    weierstrassChart1U K a ^ 3 =
      weierstrassChart1W K a +
        algebraMap K (WeierstrassChartRing1 K a) a *
          weierstrassChart1U K a * weierstrassChart1W K a ^ 2 := by
  have h0 : aeval (weierstrassChart1U K a) (weierstrassChartPoly1 K a) = 0 := by
    rw [weierstrassChart1U, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simp only [weierstrassChartPoly1, map_sub, map_pow, map_mul, aeval_X, aeval_C] at h0
  have halg : algebraMap (Polynomial K) (WeierstrassChartRing1 K a) (C a) =
      algebraMap K (WeierstrassChartRing1 K a) a := rfl
  rw [halg] at h0
  dsimp only [weierstrassChart1W]
  linear_combination h0

private lemma weierstrassChartPoly0_monic [Nontrivial K] :
    (weierstrassChartPoly0 K a).Monic := by
  have hlt : (C (X ^ 3 - C a * X : Polynomial K)).degree <
      ((X : (Polynomial K)[X]) ^ 2).degree := by
    rw [degree_X_pow]
    exact lt_of_le_of_lt degree_C_le (by decide)
  exact (monic_X_pow 2).sub_of_left hlt

private lemma weierstrassChartPoly0_natDegree [Nontrivial K] :
    (weierstrassChartPoly0 K a).natDegree = 2 := by
  have hlt : (C (X ^ 3 - C a * X : Polynomial K)).natDegree <
      ((X : (Polynomial K)[X]) ^ 2).natDegree := by
    rw [natDegree_C, natDegree_X_pow]; decide
  rw [weierstrassChartPoly0, natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

private lemma weierstrassChartPoly1_monic [Nontrivial K] :
    (weierstrassChartPoly1 K a).Monic := by
  have h1 : (C (C a * X ^ 2) * X : (Polynomial K)[X]).degree <
      ((X : (Polynomial K)[X]) ^ 3).degree := by
    rw [degree_X_pow]
    calc
      (C (C a * X ^ 2) * X).degree
          ≤ (C (C a * X ^ 2)).degree + (X : (Polynomial K)[X]).degree := degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add degree_C_le (by rw [degree_X])
      _ < 3 := by decide
  have hm1 : (X ^ 3 - C (C a * X ^ 2) * X : (Polynomial K)[X]).Monic :=
    (monic_X_pow 3).sub_of_left h1
  have hdeg1 : (X ^ 3 - C (C a * X ^ 2) * X : (Polynomial K)[X]).degree = 3 := by
    rw [degree_sub_eq_left_of_degree_lt h1, degree_X_pow]; rfl
  have h2 : (C (X : Polynomial K) : (Polynomial K)[X]).degree <
      (X ^ 3 - C (C a * X ^ 2) * X : (Polynomial K)[X]).degree := by
    rw [hdeg1]
    exact lt_of_le_of_lt degree_C_le (by decide)
  exact hm1.sub_of_left h2

private lemma weierstrassChartPoly1_natDegree [Nontrivial K] :
    (weierstrassChartPoly1 K a).natDegree = 3 := by
  have h1 : (C (C a * X ^ 2) * X : (Polynomial K)[X]).natDegree <
      ((X : (Polynomial K)[X]) ^ 3).natDegree := by
    rw [natDegree_X_pow]
    calc
      (C (C a * X ^ 2) * X : (Polynomial K)[X]).natDegree
          ≤ (C (C a * X ^ 2) : (Polynomial K)[X]).natDegree +
              (X : (Polynomial K)[X]).natDegree := natDegree_mul_le
      _ = 1 := by rw [natDegree_C, natDegree_X]
      _ < 3 := by decide
  have hd1 : (X ^ 3 - C (C a * X ^ 2) * X : (Polynomial K)[X]).natDegree = 3 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt h1, natDegree_X_pow]
  have h2 : (C (X : Polynomial K) : (Polynomial K)[X]).natDegree <
      (X ^ 3 - C (C a * X ^ 2) * X : (Polynomial K)[X]).natDegree := by
    rw [natDegree_C, hd1]; decide
  rw [weierstrassChartPoly1, natDegree_sub_eq_left_of_natDegree_lt h2, hd1]

end GeneralCurveRings

section GeneralCurveDomains

variable (K : Type u) [Field K] (a : K)

private lemma weierstrassChartPoly0_irreducible : Irreducible (weierstrassChartPoly0 K a) := by
  have hdeg : (weierstrassChartPoly0 K a).natDegree = 2 := weierstrassChartPoly0_natDegree K a
  have hmon : (weierstrassChartPoly0 K a).Monic := weierstrassChartPoly0_monic K a
  refine ⟨fun hu ↦ ?_, fun p q hpq ↦ ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu
    omega
  · by_cases hp : p.natDegree = 0
    · left
      have hp0 : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hp
      have hlc : p.leadingCoeff * q.leadingCoeff = 1 := by
        rw [← leadingCoeff_mul, ← hpq, hmon.leadingCoeff]
      have hup : IsUnit p.leadingCoeff := IsUnit.of_mul_eq_one _ hlc
      rw [hp0, leadingCoeff_C] at hup
      rw [hp0]
      exact hup.map C
    · by_cases hq : q.natDegree = 0
      · right
        have hq0 : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hq
        have hlc : p.leadingCoeff * q.leadingCoeff = 1 := by
          rw [← leadingCoeff_mul, ← hpq, hmon.leadingCoeff]
        have huq : IsUnit q.leadingCoeff := IsUnit.of_mul_eq_one_right _ hlc
        rw [hq0, leadingCoeff_C] at huq
        rw [hq0]
        exact huq.map C
      · exfalso
        have hpne : p ≠ 0 := by intro h; rw [h, zero_mul] at hpq; exact hmon.ne_zero hpq
        have hqne : q ≠ 0 := by intro h; rw [h, mul_zero] at hpq; exact hmon.ne_zero hpq
        have hsum : p.natDegree + q.natDegree = 2 := by
          rw [← natDegree_mul hpne hqne, ← hpq, hdeg]
        have hp1 : p.natDegree = 1 := by omega
        have hlc : p.leadingCoeff * q.leadingCoeff = 1 := by
          rw [← leadingCoeff_mul, ← hpq, hmon.leadingCoeff]
        obtain ⟨u, huEq⟩ := IsUnit.of_mul_eq_one _ hlc
        let r : Polynomial K := -((u⁻¹ : (Polynomial K)ˣ) : Polynomial K) * p.coeff 0
        have hpr : p.eval r = 0 := by
          rw [eq_X_add_C_of_natDegree_le_one hp1.le]
          simp only [eval_add, eval_mul, eval_C, eval_X, coeff_natDegree, ← hp1]
          rw [← huEq]
          simp [r]
        have hcr : (weierstrassChartPoly0 K a).eval r = 0 := by rw [hpq, eval_mul, hpr, zero_mul]
        simp only [weierstrassChartPoly0, eval_sub, eval_pow, eval_X, eval_C] at hcr
        have hr2 : r ^ 2 = X ^ 3 - C a * X := sub_eq_zero.mp hcr
        have hdegRhs : (X ^ 3 - C a * X : Polynomial K).natDegree = 3 := by
          have hlt : (C a * X : Polynomial K).natDegree < (X ^ 3 : Polynomial K).natDegree := by
            rw [natDegree_X_pow]
            calc
              (C a * X : Polynomial K).natDegree
                  ≤ (C a : Polynomial K).natDegree + (X : Polynomial K).natDegree :=
                    natDegree_mul_le
              _ = 1 := by rw [natDegree_C, natDegree_X]
              _ < 3 := by decide
          rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
        have hr0 : r ≠ 0 := by
          intro h; rw [h, zero_pow (by decide)] at hr2
          have := congrArg natDegree hr2
          rw [natDegree_zero, hdegRhs] at this
          omega
        have hdegLhs : (r ^ 2).natDegree = 2 * r.natDegree := by
          rw [sq, natDegree_mul hr0 hr0]; omega
        have := congrArg natDegree hr2
        rw [hdegLhs, hdegRhs] at this
        omega

/-- `WeierstrassChartRing0 K a` is an integral domain over any field `K`. -/
scoped instance instIsDomainWeierstrassChartRing0 : IsDomain (WeierstrassChartRing0 K a) :=
  AdjoinRoot.isDomain_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (weierstrassChartPoly0_irreducible K a))

private lemma weierstrassChartPoly1_irreducible : Irreducible (weierstrassChartPoly1 K a) := by
  let P : Ideal (Polynomial K) := Ideal.span {(X : Polynomial K)}
  have hP : P.IsPrime := (Ideal.span_singleton_prime X_ne_zero).mpr prime_X
  apply Polynomial.irreducible_of_eisenstein_criterion (P := P) hP
  · rw [(weierstrassChartPoly1_monic K a).leadingCoeff]
    intro hmem
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨q, hq⟩ := hmem
    have := congrArg (eval 0) hq
    simp at this
  · intro n hn
    have hlt : n < 3 := by
      have : ((weierstrassChartPoly1 K a).degree : WithBot ℕ) = 3 := by
        rw [degree_eq_natDegree (weierstrassChartPoly1_monic K a).ne_zero,
          weierstrassChartPoly1_natDegree K a]
        rfl
      rw [this] at hn
      exact_mod_cast hn
    interval_cases n
    · simp only [weierstrassChartPoly1, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C_zero]
      simp [P]
    · simp only [weierstrassChartPoly1, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C]
      simp only [show (1 : ℕ) ≠ 3 by decide, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
        zero_sub, sub_zero, neg_mem_iff]
      rw [Ideal.mem_span_singleton]
      exact ⟨C a * X, by ring⟩
    · simp only [weierstrassChartPoly1, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C]
      simp [P]
  · rw [degree_eq_natDegree (weierstrassChartPoly1_monic K a).ne_zero,
      weierstrassChartPoly1_natDegree K a]
    decide
  · have hc0 : (weierstrassChartPoly1 K a).coeff 0 = -X := by simp [weierstrassChartPoly1]
    rw [hc0, neg_mem_iff]
    intro hmem
    have hP2 : P ^ 2 = Ideal.span {(X : Polynomial K) ^ 2} := by
      simp [P, sq, Ideal.span_singleton_mul_span_singleton]
    rw [hP2, Ideal.mem_span_singleton] at hmem
    obtain ⟨q, hq⟩ := hmem
    have hq0 : q ≠ 0 := by intro h; simp [h] at hq
    have := congrArg natDegree hq
    rw [natDegree_X, natDegree_mul (pow_ne_zero 2 X_ne_zero) hq0, natDegree_X_pow] at this
    omega
  · exact (weierstrassChartPoly1_monic K a).isPrimitive

/-- `WeierstrassChartRing1 K a` is an integral domain over any field `K`. -/
scoped instance instIsDomainWeierstrassChartRing1 : IsDomain (WeierstrassChartRing1 K a) :=
  AdjoinRoot.isDomain_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (weierstrassChartPoly1_irreducible K a))

/-- `weierstrassChart0Y K a` is nonzero when `K` is a field. -/
theorem weierstrassChart0Y_ne_zero : weierstrassChart0Y K a ≠ 0 := by
  intro h
  have h1 := weierstrassChart0Y_sq K a
  rw [h, zero_pow (by decide)] at h1
  have h0 : weierstrassChart0X K a ^ 3 -
      algebraMap K (WeierstrassChartRing0 K a) a * weierstrassChart0X K a = 0 := h1.symm
  have hmem : (X ^ 3 - C a * X : Polynomial K) = 0 := by
    have hinj : Function.Injective (algebraMap (Polynomial K) (WeierstrassChartRing0 K a)) := by
      have hdiv : ∀ p : Polynomial K,
          algebraMap (Polynomial K) (WeierstrassChartRing0 K a) p = 0 → p = 0 := by
        intro p hp
        change AdjoinRoot.mk (weierstrassChartPoly0 K a) (C p) = 0 at hp
        rw [AdjoinRoot.mk_eq_zero] at hp
        obtain ⟨r, hr⟩ := hp
        by_contra hp0
        have hr0 : r ≠ 0 := by
          intro hr'; rw [hr', mul_zero] at hr; exact hp0 (C_eq_zero.mp hr)
        have hdeg := congrArg natDegree hr
        rw [natDegree_C, natDegree_mul (weierstrassChartPoly0_monic K a).ne_zero hr0,
          weierstrassChartPoly0_natDegree K a] at hdeg
        omega
      exact (injective_iff_map_eq_zero _).mpr hdiv
    apply hinj
    rw [map_sub, map_pow, map_mul, map_zero]
    exact h0
  have hdeg := congrArg natDegree hmem
  have hlt : (C a * X : Polynomial K).natDegree < (X ^ 3 : Polynomial K).natDegree := by
    rw [natDegree_X_pow]
    calc
      (C a * X : Polynomial K).natDegree
          ≤ (C a : Polynomial K).natDegree + (X : Polynomial K).natDegree := natDegree_mul_le
      _ = 1 := by rw [natDegree_C, natDegree_X]
      _ < 3 := by decide
  rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow, natDegree_zero] at hdeg
  omega

/-- `weierstrassChart1W K a` is nonzero when `K` is a field. -/
theorem weierstrassChart1W_ne_zero : weierstrassChart1W K a ≠ 0 := by
  intro h
  have hdiv : ∀ p : Polynomial K,
      algebraMap (Polynomial K) (WeierstrassChartRing1 K a) p = 0 → p = 0 := by
    intro p hp
    change AdjoinRoot.mk (weierstrassChartPoly1 K a) (C p) = 0 at hp
    rw [AdjoinRoot.mk_eq_zero] at hp
    obtain ⟨r, hr⟩ := hp
    by_contra hp0
    have hr0 : r ≠ 0 := by intro hr'; rw [hr', mul_zero] at hr; exact hp0 (C_eq_zero.mp hr)
    have hdeg := congrArg natDegree hr
    rw [natDegree_C, natDegree_mul (weierstrassChartPoly1_monic K a).ne_zero hr0,
      weierstrassChartPoly1_natDegree K a] at hdeg
    omega
  exact X_ne_zero (hdiv X h)

end GeneralCurveDomains

/-! ### 2. Smoothness of `WeierstrassChartRing0 K a` and `WeierstrassChartRing1 K a` -/

section GeneralSmoothness

private lemma algebra_smooth_of_standardEtalePair_poly {K : Type u} [CommRing K]
    (P : StandardEtalePair (Polynomial K)) :
    Algebra.Smooth K (Localization.Away (AdjoinRoot.mk P.f P.g)) := by
  have : Algebra.Smooth (Polynomial K) P.Ring := inferInstance
  have : Algebra.Smooth (Polynomial K) (Localization.Away (AdjoinRoot.mk P.f P.g)) :=
    Algebra.Smooth.of_equiv P.equivAwayAdjoinRoot
  have : Algebra.Smooth K (Polynomial K) := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.comp K (Polynomial K) (Localization.Away (AdjoinRoot.mk P.f P.g))

private noncomputable def localizationAwayMulUnitEquiv {K : Type u} [CommRing K]
    {R : Type*} [CommRing R] [Algebra K R] {u r : R} (hu : IsUnit u) :
    Localization.Away (u * r) ≃ₐ[K] Localization.Away r := by
  have h1 : IsUnit (algebraMap R (Localization.Away r) (u * r)) := by
    rw [map_mul]
    exact (hu.map _).mul (IsLocalization.Away.algebraMap_isUnit r)
  have h2 : IsUnit (algebraMap R (Localization.Away (u * r)) r) := by
    obtain ⟨v, hv⟩ := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (u * r)) (u * r)
    let vInv : Localization.Away (u * r) := ↑v⁻¹
    refine IsUnit.of_mul_eq_one (algebraMap R (Localization.Away (u * r)) u * vInv) ?_
    calc
      algebraMap R (Localization.Away (u * r)) r *
          (algebraMap R (Localization.Away (u * r)) u * vInv)
          = (algebraMap R (Localization.Away (u * r)) (u * r)) * vInv := by rw [map_mul]; ring
      _ = (v : Localization.Away (u * r)) * vInv := by rw [hv]
      _ = 1 := Units.mul_inv v
  let fwd : Localization.Away (u * r) →ₐ[K] Localization.Away r :=
    (IsLocalization.Away.liftAlgHom (S := Localization.Away (u * r)) (u * r)
      (f := Algebra.ofId R (Localization.Away r)) h1).restrictScalars K
  let bwd : Localization.Away r →ₐ[K] Localization.Away (u * r) :=
    (IsLocalization.Away.liftAlgHom (S := Localization.Away r) r
      (f := Algebra.ofId R (Localization.Away (u * r))) h2).restrictScalars K
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers r)
    ext x
    simp [fwd, bwd]
  · apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (u * r))
    ext x
    simp [fwd, bwd]

private noncomputable def localizationAwayAlgEquivOfAlgEquiv {K : Type u} [CommRing K]
    {R S : Type*} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (e : R ≃ₐ[K] S) {r : R} {s : S} (hrs : e r = s) :
    Localization.Away r ≃ₐ[K] Localization.Away s := by
  let f1 : R →ₐ[K] Localization.Away s :=
    ((Algebra.ofId S (Localization.Away s)).restrictScalars K).comp e.toAlgHom
  let f2 : S →ₐ[K] Localization.Away r :=
    ((Algebra.ofId R (Localization.Away r)).restrictScalars K).comp e.symm.toAlgHom
  have h1 : IsUnit (f1 r) := by
    simpa [f1, hrs] using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s
  have h2 : IsUnit (f2 s) := by
    have hs : e.symm s = r := e.symm_apply_eq.mpr hrs.symm
    simpa [f2, hs] using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away r) r
  let fwd : Localization.Away r →ₐ[K] Localization.Away s :=
    (IsLocalization.Away.liftAlgHom (S := Localization.Away r) r (f := f1) h1).restrictScalars K
  let bwd : Localization.Away s →ₐ[K] Localization.Away r :=
    (IsLocalization.Away.liftAlgHom (S := Localization.Away s) s (f := f2) h2).restrictScalars K
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    ext x
    change fwd (bwd (algebraMap S _ x)) = algebraMap S _ x
    have hb : bwd (algebraMap S _ x) = algebraMap R _ (e.symm x) := by
      change (IsLocalization.Away.lift s h2) (algebraMap S _ x) = _
      rw [IsLocalization.Away.lift_eq]; rfl
    rw [hb]
    change (IsLocalization.Away.lift r h1) (algebraMap R _ (e.symm x)) = _
    rw [IsLocalization.Away.lift_eq]
    simp [f1]
  · apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers r)
    ext x
    change bwd (fwd (algebraMap R _ x)) = algebraMap R _ x
    have hf : fwd (algebraMap R _ x) = algebraMap S _ (e x) := by
      change (IsLocalization.Away.lift r h1) (algebraMap R _ x) = _
      rw [IsLocalization.Away.lift_eq]; rfl
    rw [hf]
    change (IsLocalization.Away.lift s h2) (algebraMap S _ (e x)) = _
    rw [IsLocalization.Away.lift_eq]
    simp [f2]

/-- `WeierstrassChartRing0 K a` is smooth over `K` whenever `(2 : K) ≠ 0` and `a ≠ 0`. -/
theorem smooth_weierstrassChartRing0 {K : Type u} [Field K] (h2 : (2 : K) ≠ 0)
    {a : K} (ha : a ≠ 0) :
    Algebra.Smooth K (WeierstrassChartRing0 K a) := by
  rw [← RingHom.smooth_algebraMap]
  let x0 := weierstrassChart0X K a
  let y0 := weierstrassChart0Y K a
  let r₁ : WeierstrassChartRing0 K a := 2 * y0
  let r₂ : WeierstrassChartRing0 K a := 3 * x0 ^ 2 - algebraMap K _ a
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  have hspan : Ideal.span ({r₁, r₂} : Set (WeierstrassChartRing0 K a)) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    let c₁ : WeierstrassChartRing0 K a :=
      algebraMap K _ (-(9 : K) / (4 * a ^ 2)) * x0 * y0
    let c₂ : WeierstrassChartRing0 K a :=
      algebraMap K _ (1 / (2 * a ^ 2)) * (3 * x0 ^ 2 - algebraMap K _ (2 * a))
    have hbez : c₁ * r₁ + c₂ * r₂ = 1 := by
      have ha4 : algebraMap K (WeierstrassChartRing0 K a) (4 * a ^ 2) ≠ 0 := by
        intro h
        have h0 : (4 * a ^ 2 : K) = 0 :=
          (algebraMap K (WeierstrassChartRing0 K a)).injective (by rwa [map_zero])
        exact mul_ne_zero h4 (pow_ne_zero 2 ha) h0
      apply mul_left_cancel₀ ha4
      have h1 : algebraMap K (WeierstrassChartRing0 K a) (4 * a ^ 2) *
          algebraMap K _ (-(9 : K) / (4 * a ^ 2)) = -9 := by
        rw [← map_mul, show (4 * a ^ 2) * (-(9 : K) / (4 * a ^ 2)) = -9 by
          field_simp [h4, ha], map_neg, map_ofNat]
      have h2m : algebraMap K (WeierstrassChartRing0 K a) (4 * a ^ 2) *
          algebraMap K _ (1 / (2 * a ^ 2)) = 2 := by
        rw [← map_mul, show (4 * a ^ 2) * (1 / (2 * a ^ 2)) = 2 by
          field_simp [h2, ha]; ring, map_ofNat]
      have h4a2 : algebraMap K (WeierstrassChartRing0 K a) (4 * a ^ 2) =
          4 * (algebraMap K (WeierstrassChartRing0 K a) a) ^ 2 := by
        simp [map_mul, map_pow, map_ofNat]
      have h2a : algebraMap K (WeierstrassChartRing0 K a) (2 * a) =
          2 * algebraMap K (WeierstrassChartRing0 K a) a := by
        simp [map_mul, map_ofNat]
      dsimp only [c₁, c₂, r₁, r₂]
      linear_combination
        (2 * x0 * y0 ^ 2) * h1 +
        ((3 * x0 ^ 2 - algebraMap K (WeierstrassChartRing0 K a) (2 * a)) *
          (3 * x0 ^ 2 - algebraMap K (WeierstrassChartRing0 K a) a)) * h2m +
        (-2 * (3 * x0 ^ 2 - algebraMap K (WeierstrassChartRing0 K a) a)) * h2a +
        (-1) * h4a2 +
        (-18 * x0) * weierstrassChart0Y_sq K a
    rw [← hbez]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ c₁ (Ideal.subset_span (Set.mem_insert r₁ _)))
      (Ideal.mul_mem_left _ c₂ (Ideal.subset_span (Set.mem_insert_of_mem r₁ rfl)))
  refine RingHom.Smooth.ofLocalizationSpanTarget
    (algebraMap K (WeierstrassChartRing0 K a)) {r₁, r₂} hspan ?_
  rintro ⟨r, rfl | rfl⟩
  · let P₁ : StandardEtalePair (Polynomial K) :=
      ⟨weierstrassChartPoly0 K a, weierstrassChartPoly0_monic K a, 2 * X, 1, 0, 1, by
        simp [weierstrassChartPoly0, derivative_sub, derivative_pow, derivative_C, derivative_X,
          map_ofNat]⟩
    have hmk : AdjoinRoot.mk P₁.f P₁.g = r₁ := by
      simp [P₁, r₁, y0, weierstrassChart0Y, map_mul, map_ofNat, AdjoinRoot.mk_X]
    have hsmP : Algebra.Smooth K (Localization.Away (AdjoinRoot.mk P₁.f P₁.g)) :=
      algebra_smooth_of_standardEtalePair_poly P₁
    have hsmLoc : Algebra.Smooth K (Localization.Away r₁) := hmk ▸ hsmP
    rw [← IsScalarTower.algebraMap_eq K (WeierstrassChartRing0 K a) (Localization.Away r₁),
      RingHom.smooth_algebraMap]
    exact hsmLoc
  · let q : (Polynomial K)[X] := X ^ 3 - C (C a) * X - C (X ^ 2)
    have hq_monic : q.Monic := by
      have h1 : (C (C a : Polynomial K) * X : (Polynomial K)[X]).degree <
          ((X : (Polynomial K)[X]) ^ 3).degree := by
        rw [degree_X_pow]
        calc
          (C (C a : Polynomial K) * X).degree
              ≤ (C (C a : Polynomial K)).degree + (X : (Polynomial K)[X]).degree :=
                degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add degree_C_le (by rw [degree_X])
          _ < 3 := by decide
      have hm1 : (X ^ 3 - C (C a : Polynomial K) * X : (Polynomial K)[X]).Monic :=
        (monic_X_pow 3).sub_of_left h1
      have hdeg1 : (X ^ 3 - C (C a : Polynomial K) * X : (Polynomial K)[X]).degree = 3 := by
        rw [degree_sub_eq_left_of_degree_lt h1, degree_X_pow]; rfl
      have h2 : (C (X ^ 2 : Polynomial K) : (Polynomial K)[X]).degree <
          (X ^ 3 - C (C a : Polynomial K) * X : (Polynomial K)[X]).degree := by
        rw [hdeg1]
        exact lt_of_le_of_lt degree_C_le (by decide)
      exact hm1.sub_of_left h2
    let P₂ : StandardEtalePair (Polynomial K) :=
      ⟨q, hq_monic, 3 * X ^ 2 - C (C a), 1, 0, 1, by
        simp [q, derivative_sub, derivative_pow, derivative_mul, derivative_C, derivative_X,
          map_ofNat]⟩
    let toC0_base : Polynomial K →ₐ[K] WeierstrassChartRing0 K a := Polynomial.aeval y0
    have htoC0_root : eval₂ toC0_base.toRingHom x0 q = 0 := by
      simp only [q, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, toC0_base]
      change x0 ^ 3 - aeval y0 (C a : Polynomial K) * x0 -
        aeval y0 (X ^ 2 : Polynomial K) = 0
      simp only [map_pow, aeval_C, aeval_X]
      linear_combination -(weierstrassChart0Y_sq K a)
    let fwd : AdjoinRoot q →ₐ[K] WeierstrassChartRing0 K a :=
      AdjoinRoot.liftAlgHom q toC0_base x0 htoC0_root
    let toQ_base : Polynomial K →ₐ[K] AdjoinRoot q := Polynomial.aeval (AdjoinRoot.root q)
    have hq_rel : (AdjoinRoot.root q) ^ 3 - algebraMap K (AdjoinRoot q) a *
        AdjoinRoot.root q - (algebraMap (Polynomial K) (AdjoinRoot q) Polynomial.X) ^ 2 = 0 := by
      have h0 : aeval (AdjoinRoot.root q) q = 0 := by
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      simp only [q, map_sub, map_pow, map_mul, aeval_X, aeval_C] at h0
      exact h0
    let bwd : WeierstrassChartRing0 K a →ₐ[K] AdjoinRoot q :=
      AdjoinRoot.liftAlgHom (weierstrassChartPoly0 K a) toQ_base
        (algebraMap (Polynomial K) (AdjoinRoot q) X) (by
          simp only [weierstrassChartPoly0, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, toQ_base]
          change (algebraMap (Polynomial K) (AdjoinRoot q) X) ^ 2 -
            aeval (AdjoinRoot.root q) (X ^ 3 - C a * X : Polynomial K) = 0
          simp only [map_sub, map_pow, map_mul, aeval_X, aeval_C]
          linear_combination -hq_rel)
    have hfb : fwd.comp bwd = AlgHom.id K (WeierstrassChartRing0 K a) := by
      apply AlgHom.toRingHom_injective
      apply AdjoinRoot.ringHom_ext
      · apply Polynomial.ringHom_ext'
        · ext z
          change fwd (bwd (algebraMap K (WeierstrassChartRing0 K a) z)) =
            algebraMap K (WeierstrassChartRing0 K a) z
          simp
        · change fwd (bwd x0) = x0
          simp [fwd, bwd, toQ_base, toC0_base, x0, weierstrassChart0X, AdjoinRoot.liftAlgHom_of,
            AdjoinRoot.liftAlgHom_root]
      · change fwd (bwd y0) = y0
        simp [fwd, bwd, toQ_base, toC0_base, y0, weierstrassChart0Y, AdjoinRoot.liftAlgHom_of,
          AdjoinRoot.liftAlgHom_root]
    have hbf : bwd.comp fwd = AlgHom.id K (AdjoinRoot q) := by
      apply AlgHom.toRingHom_injective
      apply AdjoinRoot.ringHom_ext
      · apply Polynomial.ringHom_ext'
        · ext z
          change bwd (fwd (algebraMap K (AdjoinRoot q) z)) = algebraMap K (AdjoinRoot q) z
          simp
        · change bwd (fwd (algebraMap (Polynomial K) (AdjoinRoot q) X)) =
            algebraMap (Polynomial K) (AdjoinRoot q) X
          simp [fwd, bwd, toQ_base, toC0_base, y0, weierstrassChart0Y, AdjoinRoot.liftAlgHom_of,
            AdjoinRoot.liftAlgHom_root]
      · change bwd (fwd (AdjoinRoot.root q)) = AdjoinRoot.root q
        simp [fwd, bwd, toQ_base, toC0_base, x0, weierstrassChart0X, AdjoinRoot.liftAlgHom_of,
          AdjoinRoot.liftAlgHom_root]
    let eCurve : AdjoinRoot q ≃ₐ[K] WeierstrassChartRing0 K a := AlgEquiv.ofAlgHom fwd bwd hfb hbf
    have heCurve_g : eCurve (AdjoinRoot.mk P₂.f P₂.g) = r₂ := by
      change fwd (AdjoinRoot.mk q (3 * X ^ 2 - C (C a))) = r₂
      simp only [map_sub, map_mul, map_ofNat, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
      have hr : fwd (AdjoinRoot.root q) = x0 := AdjoinRoot.liftAlgHom_root _ _ _ _
      have hof : fwd (AdjoinRoot.of q (C a)) = toC0_base (C a) :=
        AdjoinRoot.liftAlgHom_of _ _ _ _ _
      rw [hr, hof]
      simp [toC0_base, r₂]
    let eLoc : Localization.Away (AdjoinRoot.mk P₂.f P₂.g) ≃ₐ[K] Localization.Away r₂ :=
      localizationAwayAlgEquivOfAlgEquiv eCurve heCurve_g
    have hsmP : Algebra.Smooth K (Localization.Away (AdjoinRoot.mk P₂.f P₂.g)) :=
      algebra_smooth_of_standardEtalePair_poly P₂
    have hsmLoc : Algebra.Smooth K (Localization.Away r₂) := Algebra.Smooth.of_equiv eLoc
    rw [← IsScalarTower.algebraMap_eq K (WeierstrassChartRing0 K a) (Localization.Away r₂),
      RingHom.smooth_algebraMap]
    exact hsmLoc

/-- `WeierstrassChartRing1 K a` is smooth over `K` whenever `(2 : K) ≠ 0`, `(3 : K) ≠ 0`, and
`a ≠ 0`. -/
theorem smooth_weierstrassChartRing1 {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {a : K} (_ha : a ≠ 0) :
    Algebra.Smooth K (WeierstrassChartRing1 K a) := by
  classical
  rw [← RingHom.smooth_algebraMap]
  let c : K := if a = 1 then 2 else 1
  have hc : c ^ 3 - a * c ≠ 0 := by
    by_cases h1 : a = 1
    · simp only [c, h1, ↓reduceIte]
      have h6 : (2 : K) ^ 3 - 1 * 2 = 2 * 3 := by ring
      rw [h6]
      exact mul_ne_zero h2 h3
    · simp only [c, h1, ↓reduceIte, one_pow, mul_one]
      exact sub_ne_zero.mpr (Ne.symm h1)
  let κ : K := (c ^ 3 - a * c)⁻¹
  have hκ_mul : κ * (c ^ 3 - a * c) = 1 := inv_mul_cancel₀ hc
  have hκ_ne : κ ≠ 0 := inv_ne_zero hc
  let u1 := weierstrassChart1U K a
  let w1 := weierstrassChart1W K a
  let a1 : WeierstrassChartRing1 K a := algebraMap K _ a
  let c1 : WeierstrassChartRing1 K a := algebraMap K _ c
  let h₁ : WeierstrassChartRing1 K a := 3 * u1 ^ 2 - a1 * w1 ^ 2
  let h₂ : WeierstrassChartRing1 K a := c1 * h₁ - (1 + 2 * a1 * u1 * w1)
  have hspan : Ideal.span ({h₁, h₂} : Set (WeierstrassChartRing1 K a)) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have hbez : (c1 * (1 + a1 * u1 * w1) - a1 * u1 ^ 2) * h₁ +
        (-(1 + a1 * u1 * w1)) * h₂ = 1 := by
      dsimp only [h₁, h₂, a1]
      linear_combination (-3 * a1 * u1) * weierstrassChart1U_cube K a
    rw [← hbez]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert h₁ _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem h₁ rfl)))
  refine RingHom.Smooth.ofLocalizationSpanTarget
    (algebraMap K (WeierstrassChartRing1 K a)) {h₁, h₂} hspan ?_
  rintro ⟨r, rfl | rfl⟩
  · let P₁ : StandardEtalePair (Polynomial K) :=
      ⟨weierstrassChartPoly1 K a, weierstrassChartPoly1_monic K a,
        3 * X ^ 2 - C (C a * X ^ 2), 1, 0, 1, by
        simp [weierstrassChartPoly1, derivative_sub, derivative_pow, derivative_mul, derivative_C,
          derivative_X, map_ofNat]⟩
    have hmk : AdjoinRoot.mk P₁.f P₁.g = h₁ := by
      simp only [P₁, map_sub, map_mul, map_ofNat, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
        h₁, u1, w1, weierstrassChart1U, weierstrassChart1W, a1]
      rfl
    have hsmP : Algebra.Smooth K (Localization.Away (AdjoinRoot.mk P₁.f P₁.g)) :=
      algebra_smooth_of_standardEtalePair_poly P₁
    have hsmLoc : Algebra.Smooth K (Localization.Away h₁) := hmk ▸ hsmP
    rw [← IsScalarTower.algebraMap_eq K (WeierstrassChartRing1 K a) (Localization.Away h₁),
      RingHom.smooth_algebraMap]
    exact hsmLoc
  · let q : (Polynomial K)[X] :=
      X ^ 3 + C (C (κ * (3 * c ^ 2 - a)) * X) * X ^ 2 +
        C (C (κ * (3 * c)) * X ^ 2 - C κ) * X + C (C κ * X ^ 3)
    have hq_monic : q.Monic := by
      have hdeg2 : (C (C (κ * (3 * c ^ 2 - a)) * X : Polynomial K) * X ^ 2 +
          C (C (κ * (3 * c)) * X ^ 2 - C κ) * X + C (C κ * X ^ 3) : (Polynomial K)[X]).degree <
          ((X : (Polynomial K)[X]) ^ 3).degree := by
        rw [degree_X_pow]
        have hd_a : (C (C (κ * (3 * c ^ 2 - a)) * X : Polynomial K) * X ^ 2).degree ≤ 2 := by
          calc _ ≤ (C _).degree + ((X : (Polynomial K)[X]) ^ 2).degree := degree_mul_le _ _
            _ ≤ 0 + 2 := add_le_add degree_C_le (by rw [degree_X_pow]; rfl)
            _ = 2 := by norm_num
        have hd_b : (C (C (κ * (3 * c)) * X ^ 2 - C κ : Polynomial K) * X).degree ≤ 1 := by
          calc _ ≤ (C _).degree + (X : (Polynomial K)[X]).degree := degree_mul_le _ _
            _ ≤ 0 + 1 := add_le_add degree_C_le (by rw [degree_X])
            _ = 1 := by norm_num
        have hd_c : (C (C κ * X ^ 3 : Polynomial K) : (Polynomial K)[X]).degree ≤ 0 :=
          degree_C_le
        calc _ ≤ max (C (C (κ * (3 * c ^ 2 - a)) * X : Polynomial K) * X ^ 2 +
                C (C (κ * (3 * c)) * X ^ 2 - C κ) * X).degree
                (C (C κ * X ^ 3 : Polynomial K) : (Polynomial K)[X]).degree := degree_add_le _ _
          _ ≤ max (max 2 1) 0 :=
            max_le_max ((degree_add_le _ _).trans (max_le_max hd_a hd_b)) hd_c
          _ < 3 := by decide
      have hqeq : q = X ^ 3 + (C (C (κ * (3 * c ^ 2 - a)) * X) * X ^ 2 +
          C (C (κ * (3 * c)) * X ^ 2 - C κ) * X + C (C κ * X ^ 3)) := by
        dsimp only [q]; ring
      rw [hqeq]
      exact (monic_X_pow 3).add_of_left hdeg2
    let dq : (Polynomial K)[X] :=
      3 * X ^ 2 + C (C (2 * κ * (3 * c ^ 2 - a)) * X) * X +
        C (C (κ * (3 * c)) * X ^ 2 - C κ)
    have hdq : q.derivative = dq := by
      simp only [q, dq, derivative_add, derivative_pow, derivative_mul, derivative_C, derivative_X,
        zero_mul, zero_add, add_zero, mul_one, Nat.cast_ofNat, map_ofNat]
      have hC2 : C (C (2 * κ * (3 * c ^ 2 - a)) * X : Polynomial K) =
          2 * C (C (κ * (3 * c ^ 2 - a)) * X : Polynomial K) := by
        simp [map_mul, map_ofNat]; ring
      rw [hC2]; ring
    let P₂ : StandardEtalePair (Polynomial K) :=
      ⟨q, hq_monic, dq, 1, 0, 1, by rw [hdq]; simp⟩
    let toC1_base : Polynomial K →ₐ[K] WeierstrassChartRing1 K a := Polynomial.aeval (u1 - c1 * w1)
    have htoC1_root : q.eval₂ toC1_base w1 = 0 := by
      simp only [q, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, toC1_base]
      change w1 ^ 3 +
          aeval (u1 - c1 * w1) (C (κ * (3 * c ^ 2 - a)) * X : Polynomial K) * w1 ^ 2 +
          aeval (u1 - c1 * w1) (C (κ * (3 * c)) * X ^ 2 - C κ : Polynomial K) * w1 +
          aeval (u1 - c1 * w1) (C κ * X ^ 3 : Polynomial K) = 0
      simp only [map_sub, map_mul, map_pow, map_ofNat, aeval_C, aeval_X]
      have hκ1 : algebraMap K (WeierstrassChartRing1 K a) κ * (c1 ^ 3 - a1 * c1) = 1 := by
        have := congrArg (algebraMap K (WeierstrassChartRing1 K a)) hκ_mul
        simpa [map_mul, map_sub, map_pow, a1, c1] using this
      dsimp only [a1, c1] at hκ1 ⊢
      linear_combination w1 ^ 3 * (-hκ1) +
        algebraMap K (WeierstrassChartRing1 K a) κ * weierstrassChart1U_cube K a
    let fwd : AdjoinRoot q →ₐ[K] WeierstrassChartRing1 K a :=
      AdjoinRoot.liftAlgHom q toC1_base w1 htoC1_root
    let tQ : AdjoinRoot q := algebraMap (Polynomial K) (AdjoinRoot q) Polynomial.X
    let wQ : AdjoinRoot q := AdjoinRoot.root q
    let aQ : AdjoinRoot q := algebraMap K (AdjoinRoot q) a
    let cQ : AdjoinRoot q := algebraMap K (AdjoinRoot q) c
    let κQ : AdjoinRoot q := algebraMap K (AdjoinRoot q) κ
    have hq_rel : (tQ + cQ * wQ) ^ 3 - aQ * wQ ^ 2 * (tQ + cQ * wQ) - wQ = 0 := by
      have h0 : aeval wQ q = 0 := by
        dsimp only [wQ]
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      simp only [q, map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, map_ofNat] at h0
      have h0' : wQ ^ 3 + κQ * (3 * cQ ^ 2 - aQ) * tQ * wQ ^ 2 +
          (κQ * (3 * cQ) * tQ ^ 2 - κQ) * wQ + κQ * tQ ^ 3 = 0 := h0
      have hκQ_mul : κQ * (cQ ^ 3 - aQ * cQ) = 1 := by
        have := congrArg (algebraMap K (AdjoinRoot q)) hκ_mul
        simpa [map_mul, map_sub, map_pow, κQ, cQ, aQ] using this
      have hκ_prod : κQ * ((tQ + cQ * wQ) ^ 3 - aQ * wQ ^ 2 * (tQ + cQ * wQ) - wQ) = 0 := by
        linear_combination h0' + wQ ^ 3 * hκQ_mul
      have hκinv : algebraMap K (AdjoinRoot q) (c ^ 3 - a * c) * κQ = 1 := by
        rw [mul_comm, ← map_mul, hκ_mul, map_one]
      linear_combination
        algebraMap K (AdjoinRoot q) (c ^ 3 - a * c) * hκ_prod -
        ((tQ + cQ * wQ) ^ 3 - aQ * wQ ^ 2 * (tQ + cQ * wQ) - wQ) * hκinv
    let toQ_base : Polynomial K →ₐ[K] AdjoinRoot q := Polynomial.aeval wQ
    let bwd : WeierstrassChartRing1 K a →ₐ[K] AdjoinRoot q :=
      AdjoinRoot.liftAlgHom (weierstrassChartPoly1 K a) toQ_base (tQ + cQ * wQ) (by
        simp only [weierstrassChartPoly1, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow,
          toQ_base]
        change (tQ + cQ * wQ) ^ 3 -
          aeval wQ (C a * X ^ 2 : Polynomial K) * (tQ + cQ * wQ) -
          aeval wQ (X : Polynomial K) = 0
        simp only [map_mul, map_pow, aeval_C, aeval_X]
        exact hq_rel)
    have hfb : fwd.comp bwd = AlgHom.id K (WeierstrassChartRing1 K a) := by
      apply AlgHom.toRingHom_injective
      apply AdjoinRoot.ringHom_ext
      · apply Polynomial.ringHom_ext'
        · ext z
          change fwd (bwd (algebraMap K (WeierstrassChartRing1 K a) z)) =
            algebraMap K (WeierstrassChartRing1 K a) z
          simp
        · change fwd (bwd w1) = w1
          simp [fwd, bwd, toQ_base, toC1_base, wQ, w1, weierstrassChart1W,
            AdjoinRoot.liftAlgHom_of, AdjoinRoot.liftAlgHom_root]
      · change fwd (bwd u1) = u1
        have hu : bwd u1 = tQ + cQ * wQ := AdjoinRoot.liftAlgHom_root _ _ _ _
        rw [hu, map_add, map_mul]
        have ht : fwd tQ = u1 - c1 * w1 := by
          change fwd (AdjoinRoot.of q X) = u1 - c1 * w1
          dsimp only [fwd]
          rw [AdjoinRoot.liftAlgHom_of]
          simp [toC1_base]
        have hcQ : fwd cQ = c1 := fwd.commutes c
        have hwQ : fwd wQ = w1 := AdjoinRoot.liftAlgHom_root _ _ _ _
        rw [ht, hcQ, hwQ]; ring
    have hbf : bwd.comp fwd = AlgHom.id K (AdjoinRoot q) := by
      apply AlgHom.toRingHom_injective
      apply AdjoinRoot.ringHom_ext
      · apply Polynomial.ringHom_ext'
        · ext z
          change bwd (fwd (algebraMap K (AdjoinRoot q) z)) = algebraMap K (AdjoinRoot q) z
          simp
        · change bwd (fwd tQ) = tQ
          have ht : fwd tQ = u1 - c1 * w1 := by
            change fwd (AdjoinRoot.of q X) = u1 - c1 * w1
            dsimp only [fwd]
            rw [AdjoinRoot.liftAlgHom_of]
            simp [toC1_base]
          rw [ht, map_sub, map_mul]
          have hu : bwd u1 = tQ + cQ * wQ := AdjoinRoot.liftAlgHom_root _ _ _ _
          have hc1 : bwd c1 = cQ := bwd.commutes c
          have hw1 : bwd w1 = wQ := by
            change bwd (AdjoinRoot.of (weierstrassChartPoly1 K a) X) = wQ
            simp [bwd, toQ_base, AdjoinRoot.liftAlgHom_of]
          rw [hu, hc1, hw1]; ring
      · change bwd (fwd wQ) = wQ
        simp [fwd, bwd, toQ_base, toC1_base, wQ, w1, weierstrassChart1W,
          AdjoinRoot.liftAlgHom_of, AdjoinRoot.liftAlgHom_root]
    let eCurve : AdjoinRoot q ≃ₐ[K] WeierstrassChartRing1 K a := AlgEquiv.ofAlgHom fwd bwd hfb hbf
    have heCurve_g : eCurve (AdjoinRoot.mk P₂.f P₂.g) = algebraMap K _ κ * h₂ := by
      change fwd (AdjoinRoot.mk q dq) = algebraMap K _ κ * h₂
      simp only [dq, map_add, map_sub, map_mul, map_ofNat, map_pow, AdjoinRoot.mk_X,
        AdjoinRoot.mk_C]
      have hr : fwd (AdjoinRoot.root q) = w1 := AdjoinRoot.liftAlgHom_root _ _ _ _
      have hof : ∀ p : Polynomial K, fwd (AdjoinRoot.of q p) = toC1_base p :=
        AdjoinRoot.liftAlgHom_of _ _ _ _
      simp only [hr, hof, toC1_base, aeval_C, aeval_X]
      have hκ1 : algebraMap K (WeierstrassChartRing1 K a) κ * (c1 ^ 3 - a1 * c1) = 1 := by
        have := congrArg (algebraMap K (WeierstrassChartRing1 K a)) hκ_mul
        simpa [map_mul, map_sub, map_pow, a1, c1] using this
      dsimp only [h₂, h₁, a1, c1]
      linear_combination (-3 * w1 ^ 2) * hκ1
    let eLoc1 : Localization.Away (AdjoinRoot.mk P₂.f P₂.g) ≃ₐ[K]
        Localization.Away (algebraMap K (WeierstrassChartRing1 K a) κ * h₂) :=
      localizationAwayAlgEquivOfAlgEquiv eCurve heCurve_g
    let eLoc2 : Localization.Away (algebraMap K (WeierstrassChartRing1 K a) κ * h₂) ≃ₐ[K]
        Localization.Away h₂ :=
      localizationAwayMulUnitEquiv
        ((Ne.isUnit hκ_ne).map (algebraMap K (WeierstrassChartRing1 K a)))
    have hsmP : Algebra.Smooth K (Localization.Away (AdjoinRoot.mk P₂.f P₂.g)) :=
      algebra_smooth_of_standardEtalePair_poly P₂
    have hsmLoc : Algebra.Smooth K (Localization.Away h₂) :=
      Algebra.Smooth.of_equiv (eLoc1.trans eLoc2)
    rw [← IsScalarTower.algebraMap_eq K (WeierstrassChartRing1 K a) (Localization.Away h₂),
      RingHom.smooth_algebraMap]
    exact hsmLoc

end GeneralSmoothness

/-! ### 3. Algebraic transition data and universal lifting homomorphisms -/

section GeneralGluingData

/-- Helper unit `s₁ = 1 + a u₁ w₁` in `WeierstrassChartRing1 K a`. -/
noncomputable def weierstrassChart1Unit (K : Type u) [CommRing K] (a : K) :
    WeierstrassChartRing1 K a :=
  1 + algebraMap K _ a * weierstrassChart1U K a * weierstrassChart1W K a

/-- Defining equation of `weierstrassChart1Unit K a = 1 + a u₁ w₁`. -/
theorem weierstrassChart1Unit_eq (K : Type u) [CommRing K] (a : K) :
    weierstrassChart1Unit K a =
      1 + algebraMap K (WeierstrassChartRing1 K a) a *
        weierstrassChart1U K a * weierstrassChart1W K a := by
  unfold weierstrassChart1Unit
  rfl

/-- Explicit inverse identity for `weierstrassChart1Unit K a = 1 + a u₁ w₁` in
`WeierstrassChartRing1 K a`: `(1 + a u₁ w₁) * (1 - a u₁ w₁ + a² u₁² w₁² - a³ w₁⁴) = 1`. -/
theorem weierstrassChart1Unit_mul_inv (K : Type u) [CommRing K] (a : K) :
    weierstrassChart1Unit K a *
      (1 - algebraMap K _ a * weierstrassChart1U K a * weierstrassChart1W K a +
        algebraMap K _ a ^ 2 * weierstrassChart1U K a ^ 2 * weierstrassChart1W K a ^ 2 -
        algebraMap K _ a ^ 3 * weierstrassChart1W K a ^ 4) = 1 := by
  dsimp only [weierstrassChart1Unit]
  linear_combination (algebraMap K (WeierstrassChartRing1 K a) a ^ 3 *
    weierstrassChart1W K a ^ 3) * weierstrassChart1U_cube K a

/-- `weierstrassChart1Unit K a = 1 + a u₁ w₁` is a unit in `WeierstrassChartRing1 K a`. -/
theorem isUnit_weierstrassChart1Unit (K : Type u) [CommRing K] (a : K) :
    IsUnit (weierstrassChart1Unit K a) :=
  IsUnit.of_mul_eq_one _ (weierstrassChart1Unit_mul_inv K a)

/-- Canonical homomorphism `B₀ → (B₁)_{w₁}` sending `x₀ ↦ u₁ / w₁`, `y₀ ↦ 1 / w₁`. -/
noncomputable def embedWeierstrassChart0ToLocW1 (K : Type u) [CommRing K] (a : K) :
    WeierstrassChartRing0 K a →ₐ[K] Localization.Away (weierstrassChart1W K a) := by
  let w1 := weierstrassChart1W K a
  let u1 := weierstrassChart1U K a
  let uw : (Localization.Away w1)ˣ :=
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away w1) w1).unit
  let uwInv : Localization.Away w1 := ↑uw⁻¹
  have huw : (uw : Localization.Away w1) = algebraMap (WeierstrassChartRing1 K a) _ w1 :=
    (IsLocalization.Away.algebraMap_isUnit w1).unit_spec
  let xL : Localization.Away w1 := algebraMap (WeierstrassChartRing1 K a) _ u1 * uwInv
  let yL : Localization.Away w1 := uwInv
  have hrel : yL ^ 2 = xL ^ 3 - algebraMap K _ a * xL := by
    have hcube := congrArg (algebraMap (WeierstrassChartRing1 K a) (Localization.Away w1))
      (weierstrassChart1U_cube K a)
    simp only [map_add, map_pow, map_mul] at hcube
    have halg : algebraMap (WeierstrassChartRing1 K a) (Localization.Away w1)
        (algebraMap K (WeierstrassChartRing1 K a) a) =
        algebraMap K (Localization.Away w1) a := rfl
    rw [halg] at hcube
    have hinv : uwInv * algebraMap (WeierstrassChartRing1 K a) _ w1 = 1 := by
      rw [← huw]; exact Units.inv_mul uw
    dsimp only [xL, yL]
    linear_combination (-uwInv ^ 3) * hcube +
      (-uwInv ^ 2 -
        algebraMap K (Localization.Away w1) a * algebraMap (WeierstrassChartRing1 K a) _ u1 *
          uwInv * (uwInv * algebraMap (WeierstrassChartRing1 K a) _ w1 + 1)) * hinv
  exact AdjoinRoot.liftAlgHom (weierstrassChartPoly0 K a) (Polynomial.aeval xL) yL (by
    simp only [weierstrassChartPoly0, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    change yL ^ 2 - aeval xL (X ^ 3 - C a * X : Polynomial K) = 0
    simp only [map_sub, map_pow, map_mul, aeval_X, aeval_C]
    exact sub_eq_zero.mpr hrel)

theorem embedWeierstrassChart0ToLocW1_x0 (K : Type u) [CommRing K] (a : K) :
    embedWeierstrassChart0ToLocW1 K a (weierstrassChart0X K a) =
      algebraMap (WeierstrassChartRing1 K a) _ (weierstrassChart1U K a) *
        ↑((IsLocalization.Away.algebraMap_isUnit
          (S := Localization.Away (weierstrassChart1W K a)) (weierstrassChart1W K a)).unit⁻¹) := by
  simp [embedWeierstrassChart0ToLocW1, weierstrassChart0X, AdjoinRoot.liftAlgHom_of]

theorem embedWeierstrassChart0ToLocW1_y0 (K : Type u) [CommRing K] (a : K) :
    embedWeierstrassChart0ToLocW1 K a (weierstrassChart0Y K a) =
      ↑((IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (weierstrassChart1W K a)) (weierstrassChart1W K a)).unit⁻¹) := by
  simp [embedWeierstrassChart0ToLocW1, weierstrassChart0Y, AdjoinRoot.liftAlgHom_root]

/-- `embedWeierstrassChart0ToLocW1 K a` is injective whenever `K` is a field. -/
theorem embedWeierstrassChart0ToLocW1_injective (K : Type u) [Field K] (a : K) :
    Function.Injective (embedWeierstrassChart0ToLocW1 K a) := by
  let x0 := weierstrassChart0X K a
  let y0 := weierstrassChart0Y K a
  let w1 := weierstrassChart1W K a
  let u1 := weierstrassChart1U K a
  let uy : (Localization.Away y0)ˣ :=
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away y0) y0).unit
  let uyInv : Localization.Away y0 := ↑uy⁻¹
  have huy : (uy : Localization.Away y0) = algebraMap (WeierstrassChartRing0 K a) _ y0 :=
    (IsLocalization.Away.algebraMap_isUnit y0).unit_spec
  let wL : Localization.Away y0 := uyInv
  let uL : Localization.Away y0 := algebraMap (WeierstrassChartRing0 K a) _ x0 * uyInv
  have hrel1 : uL ^ 3 - algebraMap K _ a * wL ^ 2 * uL - wL = 0 := by
    have hsq := congrArg (algebraMap (WeierstrassChartRing0 K a) (Localization.Away y0))
      (weierstrassChart0Y_sq K a)
    simp only [map_sub, map_pow, map_mul] at hsq
    have halg : algebraMap (WeierstrassChartRing0 K a) (Localization.Away y0)
        (algebraMap K (WeierstrassChartRing0 K a) a) =
        algebraMap K (Localization.Away y0) a := rfl
    rw [halg] at hsq
    have hinv : uyInv * algebraMap (WeierstrassChartRing0 K a) _ y0 = 1 := by
      rw [← huy]; exact Units.inv_mul uy
    dsimp only [wL, uL]
    linear_combination (-uyInv ^ 3) * hsq +
      (uyInv * (uyInv * algebraMap (WeierstrassChartRing0 K a) _ y0 + 1)) * hinv
  let emb1 : WeierstrassChartRing1 K a →ₐ[K] Localization.Away y0 :=
    AdjoinRoot.liftAlgHom (weierstrassChartPoly1 K a) (Polynomial.aeval wL) uL (by
      simp only [weierstrassChartPoly1, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow]
      change uL ^ 3 - aeval wL (C a * X ^ 2 : Polynomial K) * uL -
        aeval wL (X : Polynomial K) = 0
      simp only [map_mul, map_pow, aeval_C, aeval_X]
      exact hrel1)
  have hw1_unit : IsUnit (emb1 w1) := by
    have : emb1 w1 = uyInv := by simp [emb1, w1, weierstrassChart1W, wL, AdjoinRoot.liftAlgHom_of]
    rw [this]; exact uy⁻¹.isUnit
  let emb1Loc : Localization.Away w1 →ₐ[K] Localization.Away y0 :=
    (IsLocalization.Away.liftAlgHom (S := Localization.Away w1) w1
      (f := emb1) hw1_unit).restrictScalars K
  have hcomp : emb1Loc.comp (embedWeierstrassChart0ToLocW1 K a) =
      (Algebra.ofId (WeierstrassChartRing0 K a) (Localization.Away y0)).restrictScalars K := by
    have hw_inv : emb1Loc ↑((IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away w1) w1).unit⁻¹) =
        algebraMap (WeierstrassChartRing0 K a) _ y0 := by
      let uw := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away w1) w1).unit
      have hw : emb1Loc (uw : Localization.Away w1) = uyInv := by
        rw [(IsLocalization.Away.algebraMap_isUnit (S := Localization.Away w1) w1).unit_spec]
        change (IsLocalization.Away.lift w1 hw1_unit)
          (algebraMap (WeierstrassChartRing1 K a) _ w1) = uyInv
        rw [IsLocalization.Away.lift_eq]
        simp [emb1, w1, weierstrassChart1W, wL]
      calc
        emb1Loc ↑uw⁻¹
            = (algebraMap (WeierstrassChartRing0 K a) _ y0 * uyInv) * emb1Loc ↑uw⁻¹ := by
              rw [mul_comm (algebraMap (WeierstrassChartRing0 K a) _ y0), ← huy,
                Units.inv_mul, one_mul]
        _ = algebraMap (WeierstrassChartRing0 K a) _ y0 * (emb1Loc ↑uw * emb1Loc ↑uw⁻¹) := by
              rw [hw, mul_assoc]
        _ = algebraMap (WeierstrassChartRing0 K a) _ y0 := by
              rw [← map_mul, Units.mul_inv, map_one, mul_one]
    apply AlgHom.toRingHom_injective
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext'
      · ext z
        change emb1Loc (embedWeierstrassChart0ToLocW1 K a
          (algebraMap K (WeierstrassChartRing0 K a) z)) =
          algebraMap K (Localization.Away y0) z
        rw [AlgHom.commutes]
        exact emb1Loc.commutes z
      · change emb1Loc (embedWeierstrassChart0ToLocW1 K a x0) =
          algebraMap (WeierstrassChartRing0 K a) _ x0
        rw [embedWeierstrassChart0ToLocW1_x0, map_mul, hw_inv]
        have hu : emb1Loc (algebraMap (WeierstrassChartRing1 K a) _ u1) =
            algebraMap (WeierstrassChartRing0 K a) _ x0 * uyInv := by
          change (IsLocalization.Away.lift w1 hw1_unit)
            (algebraMap (WeierstrassChartRing1 K a) _ u1) =
            algebraMap (WeierstrassChartRing0 K a) _ x0 * uyInv
          rw [IsLocalization.Away.lift_eq]
          simp [emb1, u1, weierstrassChart1U, uL]
        rw [hu, mul_assoc, ← huy, Units.inv_mul, mul_one]
    · change emb1Loc (embedWeierstrassChart0ToLocW1 K a y0) =
        algebraMap (WeierstrassChartRing0 K a) _ y0
      rw [embedWeierstrassChart0ToLocW1_y0, hw_inv]
  have halg_inj :
      Function.Injective (algebraMap (WeierstrassChartRing0 K a) (Localization.Away y0)) :=
    IsLocalization.injective (Localization.Away y0)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (weierstrassChart0Y_ne_zero K a)))
  intro p q hpq
  apply halg_inj
  have hp := AlgHom.congr_fun hcomp p
  have hq := AlgHom.congr_fun hcomp q
  simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', Algebra.ofId_apply] at hp hq
  rw [← hp, ← hq, hpq]

/-- Universal property of `WeierstrassChartRing0 K a` as a `K`-algebra. -/
noncomputable def liftWeierstrassChart0AlgHom {K : Type u} [CommRing K] (a : K)
    {S : Type*} [CommRing S] [Algebra K S]
    (x y : S) (hxy : y ^ 2 = x ^ 3 - algebraMap K S a * x) :
    WeierstrassChartRing0 K a →ₐ[K] S :=
  AdjoinRoot.liftAlgHom (weierstrassChartPoly0 K a) (Polynomial.aeval x) y (by
    simp only [weierstrassChartPoly0, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    change y ^ 2 - aeval x (X ^ 3 - C a * X : Polynomial K) = 0
    simp only [map_sub, map_pow, map_mul, aeval_X, aeval_C]
    exact sub_eq_zero.mpr hxy)

@[simp] theorem liftWeierstrassChart0AlgHom_x0 {K : Type u} [CommRing K] (a : K)
    {S : Type*} [CommRing S] [Algebra K S]
    (x y : S) (hxy : y ^ 2 = x ^ 3 - algebraMap K S a * x) :
    liftWeierstrassChart0AlgHom a x y hxy (weierstrassChart0X K a) = x := by
  change AdjoinRoot.liftAlgHom (weierstrassChartPoly0 K a) (Polynomial.aeval x) y _
    (AdjoinRoot.of (weierstrassChartPoly0 K a) X) = x
  rw [AdjoinRoot.liftAlgHom_of, aeval_X]

@[simp] theorem liftWeierstrassChart0AlgHom_y0 {K : Type u} [CommRing K] (a : K)
    {S : Type*} [CommRing S] [Algebra K S]
    (x y : S) (hxy : y ^ 2 = x ^ 3 - algebraMap K S a * x) :
    liftWeierstrassChart0AlgHom a x y hxy (weierstrassChart0Y K a) = y :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- Extensionality for `K`-algebra homomorphisms out of `WeierstrassChartRing0 K a`. -/
theorem weierstrassChart0AlgHom_ext {K : Type u} [CommRing K] {a : K}
    {S : Type*} [CommRing S] [Algebra K S]
    {f g : WeierstrassChartRing0 K a →ₐ[K] S}
    (hx : f (weierstrassChart0X K a) = g (weierstrassChart0X K a))
    (hy : f (weierstrassChart0Y K a) = g (weierstrassChart0Y K a)) : f = g := by
  apply AlgHom.toRingHom_injective
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext'
    · ext z
      change f (algebraMap K (WeierstrassChartRing0 K a) z) =
        g (algebraMap K (WeierstrassChartRing0 K a) z)
      rw [f.commutes, g.commutes]
    · exact hx
  · exact hy

/-- Universal property of `WeierstrassChartRing1 K a` as a `K`-algebra. -/
noncomputable def liftWeierstrassChart1AlgHom {K : Type u} [CommRing K] (a : K)
    {S : Type*} [CommRing S] [Algebra K S]
    (u w : S) (huw : u ^ 3 = w + algebraMap K S a * u * w ^ 2) :
    WeierstrassChartRing1 K a →ₐ[K] S :=
  AdjoinRoot.liftAlgHom (weierstrassChartPoly1 K a) (Polynomial.aeval w) u (by
    simp only [weierstrassChartPoly1, eval₂_sub, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C]
    change u ^ 3 - aeval w (C a * X ^ 2 : Polynomial K) * u -
      aeval w (X : Polynomial K) = 0
    simp only [map_mul, map_pow, aeval_C, aeval_X]
    linear_combination huw)

@[simp] theorem liftWeierstrassChart1AlgHom_u1 {K : Type u} [CommRing K] (a : K)
    {S : Type*} [CommRing S] [Algebra K S]
    (u w : S) (huw : u ^ 3 = w + algebraMap K S a * u * w ^ 2) :
    liftWeierstrassChart1AlgHom a u w huw (weierstrassChart1U K a) = u :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

@[simp] theorem liftWeierstrassChart1AlgHom_w1 {K : Type u} [CommRing K] (a : K)
    {S : Type*} [CommRing S] [Algebra K S]
    (u w : S) (huw : u ^ 3 = w + algebraMap K S a * u * w ^ 2) :
    liftWeierstrassChart1AlgHom a u w huw (weierstrassChart1W K a) = w := by
  change AdjoinRoot.liftAlgHom (weierstrassChartPoly1 K a) (Polynomial.aeval w) u _
    (AdjoinRoot.of (weierstrassChartPoly1 K a) X) = w
  rw [AdjoinRoot.liftAlgHom_of, aeval_X]

/-- Extensionality for `K`-algebra homomorphisms out of `WeierstrassChartRing1 K a`. -/
theorem weierstrassChart1AlgHom_ext {K : Type u} [CommRing K] {a : K}
    {S : Type*} [CommRing S] [Algebra K S]
    {f g : WeierstrassChartRing1 K a →ₐ[K] S}
    (hu : f (weierstrassChart1U K a) = g (weierstrassChart1U K a))
    (hw : f (weierstrassChart1W K a) = g (weierstrassChart1W K a)) : f = g := by
  apply AlgHom.toRingHom_injective
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext'
    · ext z
      change f (algebraMap K (WeierstrassChartRing1 K a) z) =
        g (algebraMap K (WeierstrassChartRing1 K a) z)
      rw [f.commutes, g.commutes]
    · exact hw
  · exact hu

end GeneralGluingData

end PaperLib.AlgebraicGeometry.HodgeStructure

/-! ### 4. Specialization to the square period lattice `Λ = ℤ i + ℤ` -/

namespace PaperLib.HeisenbergRealization

open PaperLib.AlgebraicGeometry.HodgeStructure

section SquareLattice

/-- The square period pair `Λ = ℤ i + ℤ`. -/
noncomputable def squarePeriodPair : PeriodPair :=
  UpperHalfPlane.I.periodPair

/-- The first period of the square lattice is `i`. -/
@[simp] theorem squarePeriodPair_ω₁ : squarePeriodPair.ω₁ = Complex.I := by
  rw [squarePeriodPair, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.coe_I]

/-- The second period of the square lattice is `1`. -/
@[simp] theorem squarePeriodPair_ω₂ : squarePeriodPair.ω₂ = 1 := by
  rw [squarePeriodPair, UpperHalfPlane.periodPair_ω₂]

/-- The invariant `g₃` of the square period lattice vanishes because `j(i) = 1728`. -/
theorem squarePeriodPair_g₃_eq_zero : squarePeriodPair.g₃ = 0 :=
  PeriodPair.weierstrassCurve_j_eq_1728_iff.mp
    ((UpperHalfPlane.weierstrassCurve_j_periodPair UpperHalfPlane.I).trans TauCeti.ModularForm.j_I)

/-- The Weierstrass coefficient `a = g₂(ℤ i + ℤ) / 4` of the square elliptic curve
`y² = x³ - a x`. -/
noncomputable def squareCoeff : ℂ :=
  squarePeriodPair.g₂ / 4

/-- Definitional formula for `squareCoeff`. -/
theorem squareCoeff_eq : squareCoeff = squarePeriodPair.g₂ / 4 := by
  rfl

/-- The Weierstrass coefficient `a = g₂(ℤ i + ℤ) / 4` is nonzero. -/
theorem squareCoeff_ne_zero : squareCoeff ≠ 0 := by
  have hΔ : squarePeriodPair.weierstrassCurve.Δ ≠ 0 := squarePeriodPair.weierstrassCurve_Δ_ne_zero
  rw [PeriodPair.weierstrassCurve_Δ, squarePeriodPair_g₃_eq_zero] at hΔ
  intro h0
  apply hΔ
  have hg2 : squarePeriodPair.g₂ = 0 := by
    have : squarePeriodPair.g₂ / 4 = 0 := h0
    linear_combination 4 * this
  simp [hg2]

end SquareLattice

section SquareCharts

/-- Defining polynomial `Y² - (X³ - a X)` over `ℂ[X]` for the square elliptic curve. -/
noncomputable abbrev curvePoly0 : (Polynomial ℂ)[X] :=
  weierstrassChartPoly0 ℂ squareCoeff

/-- First affine coordinate ring `B₀ = ℂ[x, y] / (y² - x³ + a x)` of the square elliptic curve. -/
abbrev CurveRing0 : Type := WeierstrassChartRing0 ℂ squareCoeff

/-- Coordinate `x` in `CurveRing0`. -/
noncomputable abbrev x0 : CurveRing0 := weierstrassChart0X ℂ squareCoeff

/-- Coordinate `y` in `CurveRing0`. -/
noncomputable abbrev y0 : CurveRing0 := weierstrassChart0Y ℂ squareCoeff

/-- The defining equation `y₀² = x₀³ - a x₀` in `CurveRing0`. -/
theorem y0_sq : y0 ^ 2 = x0 ^ 3 - algebraMap ℂ CurveRing0 squareCoeff * x0 :=
  weierstrassChart0Y_sq ℂ squareCoeff

/-- Defining polynomial `U³ - a W² U - W` over `ℂ[W]` for the square elliptic curve. -/
noncomputable abbrev curvePoly1 : (Polynomial ℂ)[X] :=
  weierstrassChartPoly1 ℂ squareCoeff

/-- Second affine coordinate ring `B₁ = ℂ[w, u] / (u³ - w - a u w²)` of the square elliptic
curve. -/
abbrev CurveRing1 : Type := WeierstrassChartRing1 ℂ squareCoeff

/-- Coordinate `w = 1 / y` in `CurveRing1`. -/
noncomputable abbrev w1 : CurveRing1 := weierstrassChart1W ℂ squareCoeff

/-- Coordinate `u = x / y` in `CurveRing1`. -/
noncomputable abbrev u1 : CurveRing1 := weierstrassChart1U ℂ squareCoeff

/-- The defining equation `u₁³ = w₁ + a u₁ w₁²` in `CurveRing1`. -/
theorem u1_cube :
    u1 ^ 3 = w1 + algebraMap ℂ CurveRing1 squareCoeff * u1 * w1 ^ 2 :=
  weierstrassChart1U_cube ℂ squareCoeff

/-- `CurveRing0` is an integral domain. -/
theorem isDomain_curveRing0 : IsDomain CurveRing0 :=
  instIsDomainWeierstrassChartRing0 ℂ squareCoeff

/-- `CurveRing1` is an integral domain. -/
theorem isDomain_curveRing1 : IsDomain CurveRing1 :=
  instIsDomainWeierstrassChartRing1 ℂ squareCoeff

theorem y0_ne_zero : y0 ≠ 0 := weierstrassChart0Y_ne_zero ℂ squareCoeff

theorem w1_ne_zero : w1 ≠ 0 := weierstrassChart1W_ne_zero ℂ squareCoeff

/-- `CurveRing0` is smooth over `ℂ`. -/
scoped instance instSmoothCurveRing0 : Algebra.Smooth ℂ CurveRing0 :=
  smooth_weierstrassChartRing0 (by norm_num) squareCoeff_ne_zero

/-- `CurveRing1` is smooth over `ℂ`. -/
scoped instance instSmoothCurveRing1 : Algebra.Smooth ℂ CurveRing1 :=
  smooth_weierstrassChartRing1 (by norm_num) (by norm_num) squareCoeff_ne_zero

/-- Helper unit `s₁ = 1 + a u₁ w₁` in `CurveRing1`. -/
noncomputable abbrev s1 : CurveRing1 := weierstrassChart1Unit ℂ squareCoeff

/-- `s₁ = 1 + a u₁ w₁` is a unit in `CurveRing1`. -/
theorem isUnit_s1 : IsUnit s1 := isUnit_weierstrassChart1Unit ℂ squareCoeff

/-- Defining equation of the chart-1 unit `s1 = 1 + a u₁ w₁`. -/
theorem s1_eq : s1 = 1 + algebraMap ℂ CurveRing1 squareCoeff * u1 * w1 :=
  weierstrassChart1Unit_eq ℂ squareCoeff

/-- The canonical embedding `B₀ ↪ (B₁)_{w₁}` sending `x₀ ↦ u₁ / w₁`, `y₀ ↦ 1 / w₁`. -/
noncomputable abbrev embedCurve0ToLocW1 : CurveRing0 →ₐ[ℂ] Localization.Away w1 :=
  embedWeierstrassChart0ToLocW1 ℂ squareCoeff

theorem embedCurve0ToLocW1_x0 :
    embedCurve0ToLocW1 x0 = algebraMap CurveRing1 _ u1 *
      ↑((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away w1) w1).unit⁻¹) :=
  embedWeierstrassChart0ToLocW1_x0 ℂ squareCoeff

theorem embedCurve0ToLocW1_y0 :
    embedCurve0ToLocW1 y0 =
      ↑((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away w1) w1).unit⁻¹) :=
  embedWeierstrassChart0ToLocW1_y0 ℂ squareCoeff

/-- `embedCurve0ToLocW1 : CurveRing0 →ₐ[ℂ] Localization.Away w1` is injective. -/
theorem embedCurve0ToLocW1_injective : Function.Injective embedCurve0ToLocW1 :=
  embedWeierstrassChart0ToLocW1_injective ℂ squareCoeff

/-- Universal property of `CurveRing0 = ℂ[x, y] / (y² - x³ + a x)` as a `ℂ`-algebra. -/
noncomputable abbrev liftCurve0AlgHom {S : Type*} [CommRing S] [Algebra ℂ S]
    (x y : S) (hxy : y ^ 2 = x ^ 3 - algebraMap ℂ S squareCoeff * x) :
    CurveRing0 →ₐ[ℂ] S :=
  liftWeierstrassChart0AlgHom squareCoeff x y hxy

theorem liftCurve0AlgHom_x0 {S : Type*} [CommRing S] [Algebra ℂ S]
    (x y : S) (hxy : y ^ 2 = x ^ 3 - algebraMap ℂ S squareCoeff * x) :
    liftCurve0AlgHom x y hxy x0 = x :=
  liftWeierstrassChart0AlgHom_x0 squareCoeff x y hxy

theorem liftCurve0AlgHom_y0 {S : Type*} [CommRing S] [Algebra ℂ S]
    (x y : S) (hxy : y ^ 2 = x ^ 3 - algebraMap ℂ S squareCoeff * x) :
    liftCurve0AlgHom x y hxy y0 = y :=
  liftWeierstrassChart0AlgHom_y0 squareCoeff x y hxy

/-- Extensionality for `ℂ`-algebra homomorphisms out of `CurveRing0`. -/
theorem curve0AlgHom_ext {S : Type*} [CommRing S] [Algebra ℂ S]
    {f g : CurveRing0 →ₐ[ℂ] S} (hx : f x0 = g x0) (hy : f y0 = g y0) : f = g :=
  weierstrassChart0AlgHom_ext hx hy

/-- Universal property of `CurveRing1 = ℂ[w, u] / (u³ - a w² u - w)` as a `ℂ`-algebra. -/
noncomputable abbrev liftCurve1AlgHom {S : Type*} [CommRing S] [Algebra ℂ S]
    (u w : S) (huw : u ^ 3 = w + algebraMap ℂ S squareCoeff * u * w ^ 2) :
    CurveRing1 →ₐ[ℂ] S :=
  liftWeierstrassChart1AlgHom squareCoeff u w huw

theorem liftCurve1AlgHom_u1 {S : Type*} [CommRing S] [Algebra ℂ S]
    (u w : S) (huw : u ^ 3 = w + algebraMap ℂ S squareCoeff * u * w ^ 2) :
    liftCurve1AlgHom u w huw u1 = u :=
  liftWeierstrassChart1AlgHom_u1 squareCoeff u w huw

theorem liftCurve1AlgHom_w1 {S : Type*} [CommRing S] [Algebra ℂ S]
    (u w : S) (huw : u ^ 3 = w + algebraMap ℂ S squareCoeff * u * w ^ 2) :
    liftCurve1AlgHom u w huw w1 = w :=
  liftWeierstrassChart1AlgHom_w1 squareCoeff u w huw

/-- Extensionality for `ℂ`-algebra homomorphisms out of `CurveRing1`. -/
theorem curve1AlgHom_ext {S : Type*} [CommRing S] [Algebra ℂ S]
    {f g : CurveRing1 →ₐ[ℂ] S} (hu : f u1 = g u1) (hw : f w1 = g w1) : f = g :=
  weierstrassChart1AlgHom_ext hu hw

end SquareCharts

end PaperLib.HeisenbergRealization
