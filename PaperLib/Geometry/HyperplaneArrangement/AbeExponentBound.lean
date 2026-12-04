/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.UnbalancedMulti
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Abe's Exponent-Difference Bound and Open Conjectures

Develops Abe's characteristic-zero upper bound on exponent differences for balanced
two-dimensional central multiarrangements alongside its positive-characteristic counterexample and
the canonical open conjecture predicates in arrangement theory:

1. **Abe's upper bound in characteristic zero**: `multiExponentDiff A k ≤ A.card - 2` for balanced
   multiarrangements with `2 ≤ A.card` over a characteristic-zero field
   (`multiExponentDiff_le_card_sub_two`), together with the characteristic-`3` counterexample
   `not_multiExponentDiff_le_card_sub_two_zmod3` demonstrating essentiality of `[CharZero K]`.
2. **Canonical open conjectures**: `TeraoConjectureOn`, `TeraoConjecture`,
   `teraoConjectureOn_of_finrank_eq_two`, and `CoxeterB2Conjecture`.

## Main declarations

* `multiExponentDiff_le_card_sub_two`, `not_multiExponentDiff_le_card_sub_two_zmod3`.
* `TeraoConjectureOn`, `teraoConjectureOn_iff`, `TeraoConjecture`, `teraoConjecture_iff`,
  `teraoConjectureOn_of_finrank_eq_two`, `CoxeterB2Conjecture`, `coxeterB2Conjecture_iff`.
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open MvPolynomial (C X)
open Module (Dual finrank)
open PaperLib.Projectivization (hyperplane_mk hyperplane_injective)

section AbeHelpers

private lemma fin2_monomial_prod {K : Type*} [CommSemiring K] (n : Fin 2 →₀ ℕ) :
    (n.prod fun i e ↦ (X i : MvPolynomial (Fin 2) K) ^ e) = X 0 ^ n 0 * X 1 ^ n 1 := by
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
    Fin.prod_univ_two]

private lemma linearPoly_fin2_eq {K : Type*} [CommSemiring K] (α : Dual K (Fin 2 → K)) :
    linearPoly α = C (α (Pi.single 0 1)) * X 0 + C (α (Pi.single 1 1)) * X 1 := by
  rw [linearPoly_def, Fin.sum_univ_two]

private lemma fin2_homog_deg {K : Type*} [CommSemiring K] {p : MvPolynomial (Fin 2) K} {d : ℕ}
    (hp : p.IsHomogeneous d) {m : Fin 2 →₀ ℕ} (hm : m ∈ p.support) : m 0 + m 1 = d := by
  have h1 := hp (MvPolynomial.mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
  simpa using h1

private lemma prime_dvd_finset_prod' {R ι : Type*} [CommSemiring R] {p : R} (hp : Prime p)
    (s : Finset ι) (f : ι → R) : p ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    exact fun h ↦ hp.not_isUnit (isUnit_of_dvd_one h)
  | insert a s ha ih => rw [Finset.prod_insert ha, hp.dvd_mul, ih]; simp

private lemma prime_pow_dvd_of_dvd_mul_not_dvd' {R : Type*} [CommRing R] [IsDomain R]
    {p a b : R} (hp : Prime p) (hnb : ¬ p ∣ b) : ∀ {m : ℕ}, p ^ m ∣ a * b → p ^ m ∣ a
  | 0, _ => by simp
  | m + 1, hdvd => by
    obtain ⟨a', rfl⟩ := (hp.dvd_or_dvd (dvd_trans ⟨p ^ m, pow_succ' p m⟩ hdvd)).resolve_right hnb
    obtain ⟨c, hc⟩ := hdvd
    obtain ⟨d, rfl⟩ := prime_pow_dvd_of_dvd_mul_not_dvd' hp hnb (m := m)
      ⟨c, mul_left_cancel₀ hp.ne_zero (by rw [← mul_assoc, hc, pow_succ']; ring)⟩
    exact ⟨d, by rw [pow_succ']; ring⟩

private lemma prod_pow_dvd_of_forall_pow_dvd' {R ι : Type*} [CommRing R] [IsDomain R]
    {s : Finset ι} {f : ι → R} {k : ι → ℕ} {q : R}
    (hp : ∀ i ∈ s, Prime (f i)) (hnd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ f i ∣ f j)
    (hdvd : ∀ i ∈ s, f i ^ k i ∣ q) : (∏ i ∈ s, f i ^ k i) ∣ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨r, rfl⟩ := ih (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij ↦ hnd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
      (fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi))
    have hap := hp a (Finset.mem_insert_self a s)
    have hna : ¬ f a ∣ ∏ i ∈ s, f i ^ k i := by
      rw [prime_dvd_finset_prod' hap]; rintro ⟨j, hj, hdiv⟩
      exact hnd a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
        (fun h ↦ ha (h ▸ hj)) (hap.dvd_of_dvd_pow hdiv)
    obtain ⟨t, rfl⟩ := prime_pow_dvd_of_dvd_mul_not_dvd' hap hna
      (mul_comm (∏ i ∈ s, f i ^ k i) r ▸ hdvd a (Finset.mem_insert_self a s))
    exact ⟨t, by ring⟩

private noncomputable def dehomogFin2 {K : Type*} [Field K] :
    MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then Polynomial.X else 1)

@[simp]
private lemma dehomogFin2_X0 {K : Type*} [Field K] :
    dehomogFin2 (K := K) (X 0) = Polynomial.X := by
  simp [dehomogFin2]

@[simp]
private lemma dehomogFin2_X1 {K : Type*} [Field K] :
    dehomogFin2 (K := K) (X 1) = 1 := by
  simp [dehomogFin2]

private lemma dehomogFin2_C {K : Type*} [Field K] (c : K) :
    dehomogFin2 (K := K) (C c) = Polynomial.C c := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Polynomial.algebraMap_eq]

private lemma dehomogFin2_eq_zero_of_isHomogeneous {K : Type*} [Field K]
    {p : MvPolynomial (Fin 2) K} {d : ℕ} (hp : p.IsHomogeneous d)
    (h : dehomogFin2 p = 0) : p = 0 := by
  classical
  ext m
  by_cases hm : m 0 + m 1 = d
  · have hcoef : (dehomogFin2 p).coeff (m 0) = p.coeff m := by
      have hterm : ∀ n ∈ p.support,
          (dehomogFin2 (MvPolynomial.monomial n (p.coeff n))).coeff (m 0) =
            if n = m then p.coeff n else 0 := by
        intro n hn
        have hnd : n 0 + n 1 = d := fin2_homog_deg hp hn
        rw [MvPolynomial.monomial_eq, fin2_monomial_prod, map_mul, map_mul, map_pow, map_pow,
          dehomogFin2_C, dehomogFin2_X0, dehomogFin2_X1, one_pow, mul_one,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs with h1 h2 h2
        · subst h2; simp
        · exfalso; apply h2
          exact Finsupp.ext fun i ↦ by
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · exact h1.symm
            · rw [Fin.eq_zero j]; change n 1 = m 1; omega
        · exfalso; apply h1; subst h2; rfl
        · rw [mul_zero]
      rw [MvPolynomial.as_sum p, map_sum, Polynomial.finsetSum_coeff, Finset.sum_congr rfl hterm]
      by_cases hmem : m ∈ p.support
      · simp [hmem]
      · simp [hmem, MvPolynomial.notMem_support_iff.mp hmem]
    rw [h, Polynomial.coeff_zero] at hcoef
    simpa using hcoef.symm
  · rw [AddMonoidAlgebra.coeff_zero]
    by_contra hc
    exact hm (fin2_homog_deg hp (MvPolynomial.mem_support_iff.mpr hc))

private lemma dehomogFin2_natDegree_le {K : Type*} [Field K]
    {p : MvPolynomial (Fin 2) K} {d : ℕ}
    (hp : p.IsHomogeneous d) : (dehomogFin2 p).natDegree ≤ d := by
  classical
  rw [MvPolynomial.as_sum p, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  have hmdeg : m 0 + m 1 = d := fin2_homog_deg hp hm
  rw [MvPolynomial.monomial_eq, fin2_monomial_prod, map_mul, map_mul, map_pow, map_pow,
    dehomogFin2_C, dehomogFin2_X0, dehomogFin2_X1, one_pow, mul_one]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]
  omega

private lemma linearPoly_X1_ne_zero {K : Type*} [Field K] :
    (LinearMap.proj (R := K) (1 : Fin 2) : Dual K (Fin 2 → K)) ≠ 0 := fun h ↦ by
  have := LinearMap.congr_fun h (Pi.single 1 (1 : K)); simp at this

private lemma not_X1_dvd_linearPoly_of_ne {K : Type*} [Field K]
    {H : ℙ K (Dual K (Fin 2 → K))}
    (hH : H ≠ Projectivization.mk K (LinearMap.proj (R := K) (1 : Fin 2)) linearPoly_X1_ne_zero) :
    ¬ ((X 1 : MvPolynomial (Fin 2) K) ∣ linearPoly H.rep) := by
  rintro ⟨q, hq⟩
  have hirr : Irreducible (X 1 : MvPolynomial (Fin 2) K) := by
    simpa [linearPoly_proj] using irreducible_linearPoly (K := K) (σ := Fin 2) linearPoly_X1_ne_zero
  have hassoc : Associated (linearPoly (LinearMap.proj (R := K) (1 : Fin 2)))
      (linearPoly H.rep) := by
    rw [linearPoly_proj]
    exact hirr.associated_of_dvd (irreducible_linearPoly H.rep_ne_zero) ⟨q, hq⟩
  rw [associated_linearPoly_iff linearPoly_X1_ne_zero H.rep_ne_zero, H.mk_rep] at hassoc
  exact hH hassoc.symm

private lemma dehomogFin2_linearPoly_natDegree_eq_one {K : Type*} [Field K]
    {H : ℙ K (Dual K (Fin 2 → K))}
    (hH : H ≠ Projectivization.mk K (LinearMap.proj (R := K) (1 : Fin 2)) linearPoly_X1_ne_zero) :
    (dehomogFin2 (linearPoly H.rep)).natDegree = 1 := by
  have hlin : dehomogFin2 (linearPoly H.rep) =
      Polynomial.C (H.rep (Pi.single 0 1)) * Polynomial.X +
        Polynomial.C (H.rep (Pi.single 1 1)) := by
    rw [linearPoly_fin2_eq, map_add, map_mul, map_mul, dehomogFin2_C, dehomogFin2_C,
      dehomogFin2_X0, dehomogFin2_X1, mul_one]
  rw [hlin]
  have ha0 : H.rep (Pi.single 0 1) ≠ 0 := by
    intro h0
    apply not_X1_dvd_linearPoly_of_ne hH
    rw [linearPoly_fin2_eq, h0, map_zero, zero_mul, zero_add]
    exact dvd_mul_left _ _
  have hcdeg : (Polynomial.C (H.rep (Pi.single 1 1))).natDegree <
      (Polynomial.C (H.rep (Pi.single 0 1)) * Polynomial.X).natDegree := by
    rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X _ ha0]
    exact one_pos
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hcdeg, Polynomial.natDegree_C_mul_X _ ha0]

private lemma dehomogFin2_linearPoly_dvd_imp_eq {K : Type*} [Field K]
    {H₁ H₂ : ℙ K (Dual K (Fin 2 → K))}
    (h1 : H₁ ≠ Projectivization.mk K (LinearMap.proj (R := K) (1 : Fin 2)) linearPoly_X1_ne_zero)
    (h2 : H₂ ≠ Projectivization.mk K (LinearMap.proj (R := K) (1 : Fin 2)) linearPoly_X1_ne_zero)
    (hdvd : dehomogFin2 (linearPoly H₁.rep) ∣ dehomogFin2 (linearPoly H₂.rep)) :
    H₁ = H₂ := by
  obtain ⟨q, hq⟩ := hdvd
  have ha1 : dehomogFin2 (linearPoly H₁.rep) ≠ 0 := fun h0 ↦ by
    have hd := dehomogFin2_linearPoly_natDegree_eq_one h1
    rw [h0, Polynomial.natDegree_zero] at hd; exact one_ne_zero hd.symm
  have hq0 : q ≠ 0 := fun h0 ↦ by
    have hd := dehomogFin2_linearPoly_natDegree_eq_one h2
    rw [hq, h0, mul_zero, Polynomial.natDegree_zero] at hd; exact one_ne_zero hd.symm
  have hdeg := congrArg Polynomial.natDegree hq
  rw [dehomogFin2_linearPoly_natDegree_eq_one h2, Polynomial.natDegree_mul ha1 hq0,
    dehomogFin2_linearPoly_natDegree_eq_one h1] at hdeg
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp (by omega : q.natDegree = 0)
  have hc0 : c ≠ 0 := fun h0 ↦ hq0 (by rw [← hc, h0, map_zero])
  have hmv : linearPoly H₂.rep - C c * linearPoly H₁.rep = 0 := by
    refine dehomogFin2_eq_zero_of_isHomogeneous
      ((isHomogeneous_linearPoly H₂.rep).sub
        (by simpa [zero_add] using
          (MvPolynomial.isHomogeneous_C (Fin 2) c).mul (isHomogeneous_linearPoly H₁.rep))) ?_
    rw [map_sub, map_mul, dehomogFin2_C, hq, ← hc, mul_comm, sub_self]
  have hassoc : Associated (linearPoly H₁.rep) (linearPoly H₂.rep) :=
    ⟨(Units.mk0 c hc0).map (C : K →+* MvPolynomial (Fin 2) K).toMonoidHom, by
      change linearPoly H₁.rep * C c = linearPoly H₂.rep
      rw [mul_comm, ← sub_eq_zero.mp hmv]⟩
  rwa [associated_linearPoly_iff H₁.rep_ne_zero H₂.rep_ne_zero, H₁.mk_rep, H₂.mk_rep] at hassoc

private lemma natDegree_prod_linearPoly_pow {K : Type*} [Field K]
    (s : Finset (ℙ K (Dual K (Fin 2 → K)))) (e : ℙ K (Dual K (Fin 2 → K)) → ℕ)
    (hnot : ∀ H ∈ s,
      H ≠ Projectivization.mk K (LinearMap.proj (R := K) (1 : Fin 2)) linearPoly_X1_ne_zero) :
    (∏ H ∈ s, dehomogFin2 (linearPoly H.rep) ^ e H).natDegree = ∑ H ∈ s, e H := by
  have hne : ∀ H ∈ s, dehomogFin2 (linearPoly H.rep) ^ e H ≠ 0 := fun H hH hpow ↦ by
    have hdeg := dehomogFin2_linearPoly_natDegree_eq_one (hnot H hH)
    rw [eq_zero_of_pow_eq_zero hpow, Polynomial.natDegree_zero] at hdeg
    exact one_ne_zero hdeg.symm
  rw [Polynomial.natDegree_prod s _ hne]
  refine Finset.sum_congr rfl fun H hH ↦ ?_
  rw [Polynomial.natDegree_pow, dehomogFin2_linearPoly_natDegree_eq_one (hnot H hH), mul_one]

end AbeHelpers

/-! ### 1. Abe's Upper Bound in Characteristic Zero and Characteristic-3 Counterexample -/

section AbeUpperBound

variable {K V : Type*} [Field K]

private lemma derivative_ne_zero_of_natDegree_pos [CharZero K]
    {p : Polynomial K} (hp : 0 < p.natDegree) : Polynomial.derivative p ≠ 0 := by
  intro h0
  have hc := congrArg (fun f : Polynomial K ↦ f.coeff (p.natDegree - 1)) h0
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hp, Polynomial.coeff_zero,
    ← Polynomial.leadingCoeff] at hc
  have hcast : ((p.natDegree - 1 : ℕ) : K) + 1 = (p.natDegree : K) := by
    exact_mod_cast Nat.sub_add_cancel hp
  rw [hcast] at hc
  have hp0 : p ≠ 0 := fun h ↦ by
    rw [h, Polynomial.natDegree_zero] at hp; exact Nat.lt_irrefl 0 hp
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0) (Nat.cast_ne_zero.mpr hp.ne') hc

private lemma leadingCoeff_derivative_eq [CharZero K]
    {p : Polynomial K} (hp : 0 < p.natDegree) :
    (Polynomial.derivative p).leadingCoeff = p.leadingCoeff * (p.natDegree : K) := by
  have hcast : ((p.natDegree - 1 : ℕ) : K) + 1 = (p.natDegree : K) := by
    exact_mod_cast Nat.sub_add_cancel hp
  have hnd : (Polynomial.derivative p).natDegree = p.natDegree - 1 := by
    refine le_antisymm (Polynomial.natDegree_derivative_le p)
      (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hp, ← Polynomial.leadingCoeff, hcast]
    have hp0 : p ≠ 0 := fun h ↦ by
      rw [h, Polynomial.natDegree_zero] at hp; exact Nat.lt_irrefl 0 hp
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0) (Nat.cast_ne_zero.mpr hp.ne')
  rw [Polynomial.leadingCoeff, hnd, Polynomial.coeff_derivative, Nat.sub_add_cancel hp,
    ← Polynomial.leadingCoeff, hcast]

private lemma natDegree_eq_of_derivative_mul_eq [CharZero K]
    {p q : Polynomial K} (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (hmul : Polynomial.derivative p * q = p * Polynomial.derivative q) :
    p.natDegree = q.natDegree := by
  by_cases hp : p.natDegree = 0
  · by_cases hq : q.natDegree = 0
    · rw [hp, hq]
    · have hdp : Polynomial.derivative p = 0 := Polynomial.derivative_of_natDegree_zero hp
      rw [hdp, zero_mul] at hmul
      have hdq0 : Polynomial.derivative q = 0 :=
        (mul_eq_zero.mp hmul.symm).resolve_left hp0
      exact False.elim (derivative_ne_zero_of_natDegree_pos (Nat.pos_of_ne_zero hq) hdq0)
  · by_cases hq : q.natDegree = 0
    · have hdq : Polynomial.derivative q = 0 := Polynomial.derivative_of_natDegree_zero hq
      rw [hdq, mul_zero] at hmul
      have hdp0 : Polynomial.derivative p = 0 :=
        (mul_eq_zero.mp hmul).resolve_right hq0
      exact False.elim (derivative_ne_zero_of_natDegree_pos (Nat.pos_of_ne_zero hp) hdp0)
    · have hlc := congrArg Polynomial.leadingCoeff hmul
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
        leadingCoeff_derivative_eq (Nat.pos_of_ne_zero hp),
        leadingCoeff_derivative_eq (Nat.pos_of_ne_zero hq)] at hlc
      have hcast : (p.natDegree : K) = (q.natDegree : K) := by
        have h1 : p.leadingCoeff * q.leadingCoeff ≠ 0 :=
          mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0)
            (Polynomial.leadingCoeff_ne_zero.mpr hq0)
        refine mul_left_cancel₀ h1 ?_
        calc p.leadingCoeff * q.leadingCoeff * (p.natDegree : K)
            = p.leadingCoeff * (p.natDegree : K) * q.leadingCoeff := by ring
          _ = p.leadingCoeff * (q.leadingCoeff * (q.natDegree : K)) := hlc
          _ = p.leadingCoeff * q.leadingCoeff * (q.natDegree : K) := by ring
      exact Nat.cast_injective hcast

private lemma poly_wronskian_charZero_const [CharZero K] {p q : Polynomial K}
    (hw : Polynomial.derivative p * q - p * Polynomial.derivative q = 0) :
    ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ Polynomial.C a * p + Polynomial.C b * q = 0 := by
  have hmul : Polynomial.derivative p * q = p * Polynomial.derivative q := sub_eq_zero.mp hw
  by_cases hp0 : p = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hp0]⟩
  by_cases hq0 : q = 0
  · exact ⟨0, 1, Or.inr one_ne_zero, by simp [hq0]⟩
  have hdeg : p.natDegree = q.natDegree := natDegree_eq_of_derivative_mul_eq hp0 hq0 hmul
  let r : Polynomial K := Polynomial.C q.leadingCoeff * p - Polynomial.C p.leadingCoeff * q
  have hrmul : Polynomial.derivative r * q = r * Polynomial.derivative q := by
    simp only [r, map_sub, Polynomial.derivative_C_mul]
    rw [sub_mul, sub_mul, mul_assoc, mul_assoc, hmul]
    ring
  have hr0 : r = 0 := by
    by_contra hrne
    have hcoeff_ge : ∀ n : ℕ, q.natDegree ≤ n → r.coeff n = 0 := by
      intro n hn
      simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le hn with rfl | hgt
      · rw [← Polynomial.leadingCoeff, ← hdeg, ← Polynomial.leadingCoeff, mul_comm, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero, mul_zero, sub_zero]
    have hr_lt : r.natDegree < q.natDegree := by
      by_contra hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hrne (hcoeff_ge r.natDegree (by omega))
    have hreq := natDegree_eq_of_derivative_mul_eq hrne hq0 hrmul
    omega
  refine ⟨q.leadingCoeff, -p.leadingCoeff, Or.inl (Polynomial.leadingCoeff_ne_zero.mpr hq0), ?_⟩
  simpa [r, sub_eq_add_neg, map_neg, neg_mul] using hr0

private lemma wronskian_poly_natDegree_le {f g : Polynomial K} {d : ℕ}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) (hd : 1 ≤ d) :
    (Polynomial.derivative f * g - f * Polynomial.derivative g).natDegree ≤ 2 * d - 2 := by
  let af : K := f.coeff d
  let ag : K := g.coeff d
  let f₀ : Polynomial K := f - Polynomial.C af * Polynomial.X ^ d
  let g₀ : Polynomial K := g - Polynomial.C ag * Polynomial.X ^ d
  have hf_eq : f = Polynomial.C af * Polynomial.X ^ d + f₀ := by simp [f₀]
  have hg_eq : g = Polynomial.C ag * Polynomial.X ^ d + g₀ := by simp [g₀]
  have hf₀_deg : f₀.natDegree ≤ d - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    have hdn : d ≤ n := by omega
    simp only [f₀, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow]
    rcases eq_or_lt_of_le hdn with rfl | hgt
    · simp [af]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf hgt),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.ne'), sub_zero]
  have hg₀_deg : g₀.natDegree ≤ d - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    have hdn : d ≤ n := by omega
    simp only [g₀, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow]
    rcases eq_or_lt_of_le hdn with rfl | hgt
    · simp [ag]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg hgt),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.ne'), sub_zero]
  have hcancel :
      Polynomial.C (af * (d : K)) * Polynomial.X ^ (d - 1) * (Polynomial.C ag * Polynomial.X ^ d) =
      (Polynomial.C af * Polynomial.X ^ d) *
        (Polynomial.C (ag * (d : K)) * Polynomial.X ^ (d - 1)) := by
    have hC : Polynomial.C (af * (d : K)) * Polynomial.C ag =
        Polynomial.C af * Polynomial.C (ag * (d : K)) := by
      simp only [← map_mul]; congr 1; ring
    calc Polynomial.C (af * (d : K)) * Polynomial.X ^ (d - 1) * (Polynomial.C ag * Polynomial.X ^ d)
        = (Polynomial.C (af * (d : K)) * Polynomial.C ag) *
            (Polynomial.X ^ (d - 1) * Polynomial.X ^ d) := by ring
      _ = (Polynomial.C af * Polynomial.C (ag * (d : K))) *
            (Polynomial.X ^ (d - 1) * Polynomial.X ^ d) := by rw [hC]
      _ = (Polynomial.C af * Polynomial.X ^ d) *
            (Polynomial.C (ag * (d : K)) * Polynomial.X ^ (d - 1)) := by ring
  have hsplit : Polynomial.derivative f * g - f * Polynomial.derivative g =
      (Polynomial.C (af * (d : K)) * Polynomial.X ^ (d - 1) * g₀ +
        Polynomial.derivative f₀ * g) -
      (Polynomial.C af * Polynomial.X ^ d * Polynomial.derivative g₀ +
        f₀ * Polynomial.derivative g) := by
    have hdf : Polynomial.derivative f =
        Polynomial.C (af * (d : K)) * Polynomial.X ^ (d - 1) + Polynomial.derivative f₀ := by
      conv_lhs => rw [hf_eq]
      rw [map_add, Polynomial.derivative_C_mul_X_pow]
    have hdg : Polynomial.derivative g =
        Polynomial.C (ag * (d : K)) * Polynomial.X ^ (d - 1) + Polynomial.derivative g₀ := by
      conv_lhs => rw [hg_eq]
      rw [map_add, Polynomial.derivative_C_mul_X_pow]
    calc Polynomial.derivative f * g - f * Polynomial.derivative g
        = (Polynomial.C (af * (d : K)) * Polynomial.X ^ (d - 1) + Polynomial.derivative f₀) *
            (Polynomial.C ag * Polynomial.X ^ d + g₀) -
          (Polynomial.C af * Polynomial.X ^ d + f₀) *
            (Polynomial.C (ag * (d : K)) * Polynomial.X ^ (d - 1) + Polynomial.derivative g₀) := by
          rw [hdf, hdg]
          conv_lhs => lhs; rhs; rw [hg_eq]
          conv_lhs => rhs; lhs; rw [hf_eq]
      _ = (Polynomial.C (af * (d : K)) * Polynomial.X ^ (d - 1) *
              (Polynomial.C ag * Polynomial.X ^ d) -
            (Polynomial.C af * Polynomial.X ^ d) *
              (Polynomial.C (ag * (d : K)) * Polynomial.X ^ (d - 1))) +
          ((Polynomial.C (af * (d : K)) * Polynomial.X ^ (d - 1) * g₀ +
            Polynomial.derivative f₀ * (Polynomial.C ag * Polynomial.X ^ d + g₀)) -
          (Polynomial.C af * Polynomial.X ^ d * Polynomial.derivative g₀ +
            f₀ * (Polynomial.C (ag * (d : K)) * Polynomial.X ^ (d - 1) +
              Polynomial.derivative g₀))) := by ring
      _ = (Polynomial.C (af * (d : K)) * Polynomial.X ^ (d - 1) * g₀ +
            Polynomial.derivative f₀ * g) -
          (Polynomial.C af * Polynomial.X ^ d * Polynomial.derivative g₀ +
            f₀ * Polynomial.derivative g) := by
          rw [hcancel, sub_self, zero_add, ← hg_eq, ← hdg]
  rw [hsplit]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le
    ((Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_))
    ((Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)))
  · refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 : (Polynomial.C (af * (d : K)) * Polynomial.X ^ (d - 1)).natDegree ≤ d - 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow])
    omega
  · rcases lt_or_ge d 2 with hd2 | hd2
    · have hd1 : d = 1 := by omega
      subst hd1
      have hf₀_0 : f₀.natDegree = 0 := by omega
      simp [Polynomial.derivative_of_natDegree_zero hf₀_0]
    · refine (Polynomial.natDegree_mul_le).trans ?_
      have hdf₀ := (Polynomial.natDegree_derivative_le f₀).trans
        (by omega : f₀.natDegree - 1 ≤ d - 2)
      omega
  · rcases lt_or_ge d 2 with hd2 | hd2
    · have hd1 : d = 1 := by omega
      subst hd1
      have hg₀_0 : g₀.natDegree = 0 := by omega
      simp [Polynomial.derivative_of_natDegree_zero hg₀_0]
    · refine (Polynomial.natDegree_mul_le).trans ?_
      have h1 : (Polynomial.C af * Polynomial.X ^ d).natDegree ≤ d :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow])
      have hdg₀ := (Polynomial.natDegree_derivative_le g₀).trans
        (by omega : g₀.natDegree - 1 ≤ d - 2)
      omega
  · refine (Polynomial.natDegree_mul_le).trans ?_
    have hdg := (Polynomial.natDegree_derivative_le g).trans (by omega : g.natDegree - 1 ≤ d - 1)
    omega

/-- **Abe's upper bound on exponent differences**: over a field `K` of characteristic zero, every
balanced `2`-dimensional central multiarrangement `(A, k)` with `2 ≤ A.card` satisfies
`Δ(A, k) ≤ A.card - 2`. -/
theorem multiExponentDiff_le_card_sub_two [CharZero K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (hdim : finrank K V = 2) {A : Finset (ℙ K (Dual K V))} {k : ℙ K (Dual K V) → ℕ}
    (hcard : 2 ≤ A.card) (hbal : IsBalancedMultiCentral A k) :
    multiExponentDiff A k ≤ A.card - 2 := by
  classical
  let e₀ : V ≃ₗ[K] (Fin 2 → K) := (Module.finBasisOfFinrankEq K V hdim).equivFun
  let B₀ := mapCentral e₀ A
  let L : K → ℙ K (Dual K (Fin 2 → K)) := fun c ↦
    Projectivization.mk K
      (LinearMap.proj (R := K) (1 : Fin 2) - c • LinearMap.proj (R := K) (0 : Fin 2))
      (fun h ↦ by
        have := LinearMap.congr_fun h (Pi.single 1 (1 : K))
        simp at this)
  have hL_inj : Function.Injective L := by
    intro c₁ c₂ heq
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp heq
    have h1 := LinearMap.congr_fun hu (Pi.single 1 (1 : K))
    have h0 := LinearMap.congr_fun hu (Pi.single 0 (1 : K))
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.proj_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      smul_eq_mul, mul_zero, mul_one, sub_zero, zero_sub] at h1 h0
    rw [h1, one_mul, neg_inj] at h0
    exact h0.symm
  have hinf : (Set.range L).Infinite := Set.infinite_range_of_injective hL_inj
  obtain ⟨_, ⟨c, rfl⟩, hc_not⟩ := hinf.exists_notMem_finset B₀
  let α : Dual K (Fin 2 → K) :=
    LinearMap.proj (R := K) (1 : Fin 2) - c • LinearMap.proj (R := K) (0 : Fin 2)
  have hα1 : α (Pi.single (1 : Fin 2) 1) ≠ 0 := by simp [α]
  let e₁ := shearToCoordEquiv α 1 hα1
  let e : V ≃ₗ[K] (Fin 2 → K) := e₀.trans e₁
  let B := mapCentral e A
  let m := k ∘ mapDual e.symm
  let H₁ : ℙ K (Dual K (Fin 2 → K)) :=
    Projectivization.mk K (LinearMap.proj (R := K) (1 : Fin 2)) linearPoly_X1_ne_zero
  have hH₁_eq : mapDual e₁ (L c) = H₁ := by
    apply hyperplane_injective; ext w
    rw [hyperplane_mapDual, Submodule.mem_map_equiv, hyperplane_mk,
      hyperplane_mk, LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.proj_apply]
    have hd := LinearMap.congr_fun (shearToCoordEquiv_dual α 1 hα1) w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.proj_apply] at hd
    change α (e₁.symm w) = 0 ↔ w 1 = 0
    rw [show α (e₁.symm w) = w 1 from hd]
  have hnot_H₁ : H₁ ∉ B := by
    intro hmem
    have hB : B = mapCentral e₁ B₀ := by simp [B, B₀, e, mapCentral_trans]
    rw [hB, ← hH₁_eq, mem_mapCentral_iff, ← mapDual_symm, Equiv.symm_apply_apply] at hmem
    exact hc_not hmem
  have hBcard : B.card = A.card := card_mapCentral e A
  have hm_sum : ∑ H ∈ B, m H = ∑ H ∈ A, k H := by
    dsimp only [B, m]
    rw [mapCentral_def, Finset.sum_map]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    change k (mapDual e.symm (mapDual e H)) = k H
    rw [← mapDual_symm, Equiv.symm_apply_apply]
  have hm_bal : IsBalancedMultiCentral B m := by
    rw [isBalancedMultiCentral_iff]
    intro H hH
    obtain ⟨J, hJ, rfl⟩ := (mem_mapCentral_iff_exists e).mp hH
    have hmJ : m (mapDual e J) = k J := by
      change k (mapDual e.symm (mapDual e J)) = k J
      rw [← mapDual_symm, Equiv.symm_apply_apply]
    rw [hmJ, hm_sum]
    exact (isBalancedMultiCentral_iff A k).mp hbal J hJ
  have hsum_pos : 0 < ∑ H ∈ B, m H := by
    obtain ⟨H, hHB⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    have hb := (isBalancedMultiCentral_iff B m).mp hm_bal H hHB
    omega
  by_contra hlt
  obtain ⟨η, d, hηd, hdet, hsum_d⟩ := exists_homogeneous_basis_fin2 B m
  have hexp_A : multiExponents A k = Finset.univ.val.map d :=
    multiExponents_eq_of_saitoBasis e hηd hdet
  have hdiff_eq : multiExponentDiff A k = if d 0 ≤ d 1 then d 1 - d 0 else d 0 - d 1 :=
    multiExponentDiff_eq_of_degrees hexp_A
  let j₀ : Fin 2 := if d 0 ≤ d 1 then 0 else 1
  let d₀ : ℕ := d j₀
  let η₀ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) := η j₀
  have hη₀_mem : η₀ ∈ logDerMultiSubmodule B m := (hηd j₀).1
  have hη₀_hom : IsHomogeneousDeriv η₀ d₀ := (hηd j₀).2
  have hη₀_ne : η₀ ≠ 0 :=
    (linearIndependent_of_det_saitoMatrix_ne_zero fun hd0 ↦
      multiDefiningPoly_ne_zero B m (by
        obtain ⟨u, hu⟩ := hdet; rw [hd0, zero_mul] at hu; exact hu.symm)).ne_zero j₀
  have hd₀_ineq : 2 * d₀ + (B.card - 1) ≤ ∑ H ∈ B, m H := by
    dsimp only [d₀, j₀]
    split_ifs at hdiff_eq ⊢ <;> omega
  let f : Polynomial K := dehomogFin2 (η₀ (X 0))
  let g : Polynomial K := dehomogFin2 (η₀ (X 1))
  have hf_deg : f.natDegree ≤ d₀ := dehomogFin2_natDegree_le ((isHomogeneousDeriv_iff.mp hη₀_hom) 0)
  have hg_deg : g.natDegree ≤ d₀ := dehomogFin2_natDegree_le ((isHomogeneousDeriv_iff.mp hη₀_hom) 1)
  let W : Polynomial K := Polynomial.derivative f * g - f * Polynomial.derivative g
  have hW_zero : W = 0 := by
    by_cases hd0 : d₀ = 0
    · have hf0 : f.natDegree = 0 := by omega
      have hg0 : g.natDegree = 0 := by omega
      simp [W, Polynomial.derivative_of_natDegree_zero hf0,
        Polynomial.derivative_of_natDegree_zero hg0]
    · have hd0_pos : 1 ≤ d₀ := Nat.pos_of_ne_zero hd0
      have hW_deg : W.natDegree ≤ 2 * d₀ - 2 := wronskian_poly_natDegree_le hf_deg hg_deg hd0_pos
      have hB_ne1 : ∀ H ∈ B, H ≠ H₁ := fun H hH heq ↦ hnot_H₁ (heq ▸ hH)
      have hdvd_each : ∀ H ∈ B, dehomogFin2 (linearPoly H.rep) ^ (m H - 1) ∣ W := by
        intro H hH
        rcases Nat.eq_zero_or_pos (m H) with hm0 | hmpos
        · simp [hm0]
        · set αH : Polynomial K := dehomogFin2 (linearPoly H.rep)
          set aH : K := H.rep (Pi.single 0 1)
          set bH : K := H.rep (Pi.single 1 1)
          have haH : aH ≠ 0 := by
            intro h0
            apply not_X1_dvd_linearPoly_of_ne (hB_ne1 H hH)
            rw [linearPoly_fin2_eq, show H.rep (Pi.single 0 1) = 0 from h0,
              map_zero, zero_mul, zero_add]
            exact dvd_mul_left _ _
          set pH : Polynomial K := dehomogFin2 (η₀ (linearPoly H.rep))
          have hpH_eq : pH = Polynomial.C aH * f + Polynomial.C bH * g := by
            simp only [pH, deriv_apply_linearPoly, Fin.sum_univ_two, map_add, map_mul,
              dehomogFin2_C, aH, bH, f, g]
          have hpH_dvd : αH ^ m H ∣ pH := by
            simpa [αH, pH] using map_dvd dehomogFin2
              ((mem_logDerMultiSubmodule_iff.mp hη₀_mem) H hH)
          have hpow_dvd_deriv : ∀ n : ℕ, αH ^ n ∣ Polynomial.derivative (αH ^ (n + 1)) := by
            intro n
            induction n with
            | zero => simp
            | succ n ih =>
              rw [pow_succ αH (n + 1), Polynomial.derivative_mul]
              exact dvd_add (mul_dvd_mul_right ih αH) (dvd_mul_right _ _)
          obtain ⟨qH, hqH⟩ := hpH_dvd
          have hpH_sub : αH ^ (m H - 1) ∣ pH :=
            (pow_dvd_pow _ (Nat.sub_le _ _)).trans ⟨qH, hqH⟩
          have hdpH_sub : αH ^ (m H - 1) ∣ Polynomial.derivative pH := by
            rw [hqH, Polynomial.derivative_mul, ← Nat.sub_add_cancel hmpos]
            exact dvd_add
              (dvd_mul_of_dvd_left (hpow_dvd_deriv (m H - 1)) _)
              (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
          have hid : Polynomial.C aH * W =
              Polynomial.derivative pH * g - pH * Polynomial.derivative g := by
            simp only [W, hpH_eq, map_add, Polynomial.derivative_C_mul]
            ring
          have hdvd_cW : αH ^ (m H - 1) ∣ Polynomial.C aH * W :=
            hid ▸ dvd_sub (dvd_mul_of_dvd_left hdpH_sub _) (dvd_mul_of_dvd_left hpH_sub _)
          have hcu : IsUnit (Polynomial.C aH) :=
            Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr haH)
          exact hcu.dvd_mul_left.mp hdvd_cW
      have hprod_dvd : (∏ H ∈ B, dehomogFin2 (linearPoly H.rep) ^ (m H - 1)) ∣ W := by
        refine prod_pow_dvd_of_forall_pow_dvd' (s := B)
          (f := fun H ↦ dehomogFin2 (linearPoly H.rep)) (k := fun H ↦ m H - 1)
          (fun H hH ↦ Polynomial.prime_of_degree_eq_one
            (Polynomial.degree_eq_iff_natDegree_eq_of_pos one_pos |>.mpr
              (dehomogFin2_linearPoly_natDegree_eq_one (hB_ne1 H hH))))
          (fun H₁ h1 H₂ h2 hne hdvd ↦
            hne (dehomogFin2_linearPoly_dvd_imp_eq (hB_ne1 H₁ h1) (hB_ne1 H₂ h2) hdvd))
          hdvd_each
      by_contra hWne
      have hdeg_prod : (∏ H ∈ B, dehomogFin2 (linearPoly H.rep) ^ (m H - 1)).natDegree =
          ∑ H ∈ B, (m H - 1) :=
        natDegree_prod_linearPoly_pow B (fun H ↦ m H - 1) hB_ne1
      have hdeg_le := Polynomial.natDegree_le_of_dvd hprod_dvd hWne
      have hsum_ge : ∑ H ∈ B, m H ≤ (∑ H ∈ B, (m H - 1)) + B.card := by
        calc ∑ H ∈ B, m H ≤ ∑ H ∈ B, ((m H - 1) + 1) :=
              Finset.sum_le_sum fun H _ ↦ by omega
          _ = (∑ H ∈ B, (m H - 1)) + ∑ _H ∈ B, 1 := Finset.sum_add_distrib
          _ = (∑ H ∈ B, (m H - 1)) + B.card := by simp
      omega
  obtain ⟨u₀, v₀, huv_ne, huv_eq⟩ := poly_wronskian_charZero_const hW_zero
  let β : Dual K (Fin 2 → K) :=
    u₀ • LinearMap.proj (R := K) (0 : Fin 2) + v₀ • LinearMap.proj (R := K) (1 : Fin 2)
  have hβ_ne : β ≠ 0 := by
    intro h0
    rcases huv_ne with hu | hv
    · exact hu (by simpa [β] using LinearMap.congr_fun h0 (Pi.single 0 (1 : K)))
    · exact hv (by simpa [β] using LinearMap.congr_fun h0 (Pi.single 1 (1 : K)))
  let H_sp : ℙ K (Dual K (Fin 2 → K)) := Projectivization.mk K β hβ_ne
  have hηβ_hom : (η₀ (linearPoly β)).IsHomogeneous d₀ := by
    rw [deriv_apply_linearPoly, Fin.sum_univ_two]
    have h1 : (C (β (Pi.single 0 1)) * η₀ (X 0)).IsHomogeneous d₀ := by
      simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 2) (β (Pi.single 0 1))).mul
        ((isHomogeneousDeriv_iff.mp hη₀_hom) 0)
    have h2 : (C (β (Pi.single 1 1)) * η₀ (X 1)).IsHomogeneous d₀ := by
      simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 2) (β (Pi.single 1 1))).mul
        ((isHomogeneousDeriv_iff.mp hη₀_hom) 1)
    exact h1.add h2
  have hηβ_dehom : dehomogFin2 (η₀ (linearPoly β)) = 0 := by
    rw [deriv_apply_linearPoly, Fin.sum_univ_two, map_add, map_mul, map_mul,
      dehomogFin2_C, dehomogFin2_C]
    have hb0 : β (Pi.single 0 1) = u₀ := by simp [β]
    have hb1 : β (Pi.single 1 1) = v₀ := by simp [β]
    rw [hb0, hb1]
    exact huv_eq
  have hηβ_zero : η₀ (linearPoly β) = 0 :=
    dehomogFin2_eq_zero_of_isHomogeneous hηβ_hom hηβ_dehom
  have hdvd_erase : ∀ i : Fin 2,
      (∏ H ∈ B.erase H_sp, linearPoly H.rep ^ m H) ∣ η₀ (X i) := by
    intro i
    refine prod_pow_dvd_of_forall_pow_dvd' (s := B.erase H_sp)
      (f := fun H ↦ linearPoly H.rep) (k := m)
      (fun H _ ↦ prime_linearPoly H.rep_ne_zero)
      (fun H₁ _ H₂ _ hne hdvd ↦ hne (by
        have ha := (irreducible_linearPoly H₁.rep_ne_zero).associated_of_dvd
          (irreducible_linearPoly H₂.rep_ne_zero) hdvd
        rwa [associated_linearPoly_iff H₁.rep_ne_zero H₂.rep_ne_zero,
          H₁.mk_rep, H₂.mk_rep] at ha))
      fun H hH ↦ ?_
    have hH_ne : H ≠ H_sp := Finset.ne_of_mem_erase hH
    have hH_B : H ∈ B := Finset.mem_of_mem_erase hH
    let aH := H.rep (Pi.single 0 1)
    let bH := H.rep (Pi.single 1 1)
    let δ := aH * v₀ - bH * u₀
    have hδ_ne : δ ≠ 0 := by
      intro hδ0
      have hdet0 : aH * v₀ = bH * u₀ := sub_eq_zero.mp hδ0
      have hrep_eq : ∀ x : Fin 2 → K, H.rep x = aH * x 0 + bH * x 1 := fun x ↦ by
        have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 := by
          ext k; fin_cases k <;> simp
        conv_lhs => rw [hx, map_add, map_smul, map_smul]
        simp [aH, bH, mul_comm]
      have hab_ne : aH ≠ 0 ∨ bH ≠ 0 := by
        by_contra hall; push Not at hall
        exact H.rep_ne_zero (LinearMap.ext fun x ↦ by simp [hrep_eq x, hall.1, hall.2])
      apply hH_ne
      rw [← H.mk_rep]
      refine (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ?_
      rcases huv_ne with hu | hv
      · have ha0 : aH ≠ 0 := fun ha ↦ by
          rcases hab_ne with ha' | hb'
          · exact ha' ha
          · exact hb' ((mul_eq_zero.mp (by rw [← hdet0, ha, zero_mul])).resolve_right hu)
        refine ⟨aH * u₀⁻¹, LinearMap.ext fun x ↦ ?_⟩
        rw [hrep_eq x]
        simp only [β, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.proj_apply,
          smul_eq_mul]
        calc (aH * u₀⁻¹) * (u₀ * x 0 + v₀ * x 1)
            = aH * (u₀⁻¹ * u₀) * x 0 + (aH * v₀) * u₀⁻¹ * x 1 := by ring
          _ = aH * 1 * x 0 + (bH * u₀) * u₀⁻¹ * x 1 := by rw [inv_mul_cancel₀ hu, hdet0]
          _ = aH * x 0 + bH * (u₀ * u₀⁻¹) * x 1 := by ring
          _ = aH * x 0 + bH * x 1 := by rw [mul_inv_cancel₀ hu, mul_one]
      · have hb0 : bH ≠ 0 := fun hb ↦ by
          rcases hab_ne with ha' | hb'
          · exact ha' ((mul_eq_zero.mp (by rw [hdet0, hb, zero_mul])).resolve_right hv)
          · exact hb' hb
        refine ⟨bH * v₀⁻¹, LinearMap.ext fun x ↦ ?_⟩
        rw [hrep_eq x]
        simp only [β, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.proj_apply,
          smul_eq_mul]
        calc (bH * v₀⁻¹) * (u₀ * x 0 + v₀ * x 1)
            = (bH * u₀) * v₀⁻¹ * x 0 + bH * (v₀⁻¹ * v₀) * x 1 := by ring
          _ = (aH * v₀) * v₀⁻¹ * x 0 + bH * 1 * x 1 := by rw [← hdet0, inv_mul_cancel₀ hv]
          _ = aH * (v₀ * v₀⁻¹) * x 0 + bH * x 1 := by ring
          _ = aH * x 0 + bH * x 1 := by rw [mul_inv_cancel₀ hv, mul_one]
    have hsys1 : C aH * η₀ (X 0) + C bH * η₀ (X 1) = η₀ (linearPoly H.rep) := by
      rw [deriv_apply_linearPoly, Fin.sum_univ_two]
    have hsys2 : C u₀ * η₀ (X 0) + C v₀ * η₀ (X 1) = 0 := by
      rw [← hηβ_zero, deriv_apply_linearPoly, Fin.sum_univ_two]
      simp [β]
    have hH_dvd : linearPoly H.rep ^ m H ∣ η₀ (linearPoly H.rep) :=
      (mem_logDerMultiSubmodule_iff.mp hη₀_mem) H hH_B
    have hcu : IsUnit (C δ : MvPolynomial (Fin 2) K) :=
      (isUnit_iff_ne_zero.mpr hδ_ne).map (C : K →+* MvPolynomial (Fin 2) K)
    have hCδ : (C δ : MvPolynomial (Fin 2) K) = C aH * C v₀ - C bH * C u₀ := by
      simp [δ]
    fin_cases i
    · have hid0 : C δ * η₀ (X 0) = C v₀ * η₀ (linearPoly H.rep) := by
        calc C δ * η₀ (X 0)
            = (C aH * C v₀ - C bH * C u₀) * η₀ (X 0) := by rw [hCδ]
          _ = C v₀ * (C aH * η₀ (X 0) + C bH * η₀ (X 1)) -
                C bH * (C u₀ * η₀ (X 0) + C v₀ * η₀ (X 1)) := by ring
          _ = C v₀ * η₀ (linearPoly H.rep) := by rw [hsys1, hsys2, mul_zero, sub_zero]
      exact hcu.dvd_mul_left.mp (hid0 ▸ dvd_mul_of_dvd_right hH_dvd _)
    · have hid1 : C δ * η₀ (X 1) = -(C u₀ * η₀ (linearPoly H.rep)) := by
        calc C δ * η₀ (X 1)
            = (C aH * C v₀ - C bH * C u₀) * η₀ (X 1) := by rw [hCδ]
          _ = -(C u₀ * (C aH * η₀ (X 0) + C bH * η₀ (X 1))) +
                C aH * (C u₀ * η₀ (X 0) + C v₀ * η₀ (X 1)) := by ring
          _ = -(C u₀ * η₀ (linearPoly H.rep)) := by rw [hsys1, hsys2, mul_zero, add_zero]
      exact hcu.dvd_mul_left.mp (hid1 ▸ dvd_neg.mpr (dvd_mul_of_dvd_right hH_dvd _))
  have hex_i : ∃ i : Fin 2, η₀ (X i) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hη₀_ne (deriv_ext_X hall)
  obtain ⟨i, hi_ne⟩ := hex_i
  obtain ⟨q, hq⟩ := hdvd_erase i
  have hprod_ne : (∏ H ∈ B.erase H_sp, linearPoly H.rep ^ m H) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun H _ ↦
      pow_ne_zero _ (mt linearPoly_eq_zero_iff.mp H.rep_ne_zero)
  have hq0 : q ≠ 0 := fun h0 ↦ hi_ne (by simp [hq, h0])
  have hprod_hom : (∏ H ∈ B.erase H_sp, linearPoly H.rep ^ m H).IsHomogeneous
      (∑ H ∈ B.erase H_sp, m H) :=
    MvPolynomial.IsHomogeneous.prod (B.erase H_sp) (fun H ↦ linearPoly H.rep ^ m H) m
      fun H _ ↦ by simpa [one_mul] using (isHomogeneous_linearPoly H.rep).pow (m H)
  have htd := congrArg MvPolynomial.totalDegree hq
  rw [((isHomogeneousDeriv_iff.mp hη₀_hom) i).totalDegree hi_ne,
    MvPolynomial.totalDegree_mul_of_isDomain hprod_ne hq0,
    hprod_hom.totalDegree hprod_ne] at htd
  have hsum_erase_le : ∑ H ∈ B.erase H_sp, m H ≤ d₀ := by omega
  by_cases hHsp_mem : H_sp ∈ B
  · have hsplit_sum := Finset.add_sum_erase B m hHsp_mem
    have hbal_sp := (isBalancedMultiCentral_iff B m).mp hm_bal H_sp hHsp_mem
    omega
  · have herase_eq : B.erase H_sp = B := Finset.erase_eq_of_notMem hHsp_mem
    rw [herase_eq] at hsum_erase_le
    omega

private lemma zmod3_line_ne {α₁ α₂ : Dual (ZMod 3) (Fin 2 → ZMod 3)}
    (h1 : α₁ ≠ 0) (h2 : α₂ ≠ 0)
    (hne : ∀ c : ZMod 3, c • α₂ ≠ α₁) :
    Projectivization.mk (ZMod 3) α₁ h1 ≠ Projectivization.mk (ZMod 3) α₂ h2 := by
  intro heq
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' (ZMod 3) _ _ _ _).mp heq
  exact hne c hc

/-- The characteristic-zero hypothesis in `multiExponentDiff_le_card_sub_two` is essential: over
`ZMod 3`, the balanced arrangement defined by `x₀^3 x₁^3 (x₀ - x₁)^3 (x₀ + x₁)^3` satisfies
`A.card = 4` and `IsBalancedMultiCentral A k`, yet `multiExponentDiff A k = 6 > 2`. -/
theorem not_multiExponentDiff_le_card_sub_two_zmod3 :
    ∃ (A : Finset (ℙ (ZMod 3) (Dual (ZMod 3) (Fin 2 → ZMod 3))))
      (k : ℙ (ZMod 3) (Dual (ZMod 3) (Fin 2 → ZMod 3)) → ℕ),
      A.card = 4 ∧ IsBalancedMultiCentral A k ∧ ¬ multiExponentDiff A k ≤ A.card - 2 := by
  classical
  let f₀ : Dual (ZMod 3) (Fin 2 → ZMod 3) := LinearMap.proj (R := ZMod 3) (0 : Fin 2)
  let f₁ : Dual (ZMod 3) (Fin 2 → ZMod 3) := LinearMap.proj (R := ZMod 3) (1 : Fin 2)
  let f₂ : Dual (ZMod 3) (Fin 2 → ZMod 3) := f₀ - f₁
  let f₃ : Dual (ZMod 3) (Fin 2 → ZMod 3) := f₀ + f₁
  have hf₀ : f₀ ≠ 0 := fun h ↦ by
    have := LinearMap.congr_fun h (Pi.single 0 (1 : ZMod 3)); simp [f₀] at this
  have hf₁ : f₁ ≠ 0 := fun h ↦ by
    have := LinearMap.congr_fun h (Pi.single 1 (1 : ZMod 3)); simp [f₁] at this
  have hf₂ : f₂ ≠ 0 := fun h ↦ by
    have := LinearMap.congr_fun h (Pi.single 0 (1 : ZMod 3)); simp [f₂, f₀, f₁] at this
  have hf₃ : f₃ ≠ 0 := fun h ↦ by
    have := LinearMap.congr_fun h (Pi.single 0 (1 : ZMod 3)); simp [f₃, f₀, f₁] at this
  let H₀ := Projectivization.mk (ZMod 3) f₀ hf₀
  let H₁ := Projectivization.mk (ZMod 3) f₁ hf₁
  let H₂ := Projectivization.mk (ZMod 3) f₂ hf₂
  let H₃ := Projectivization.mk (ZMod 3) f₃ hf₃
  have h01 : H₀ ≠ H₁ := zmod3_line_ne hf₀ hf₁ fun c hc ↦ by
    have h := LinearMap.congr_fun hc (Pi.single 0 (1 : ZMod 3))
    simp [f₀, f₁] at h
  have h02 : H₀ ≠ H₂ := zmod3_line_ne hf₀ hf₂ fun c hc ↦ by
    have ha : c = 1 := by simpa [f₂, f₀, f₁] using LinearMap.congr_fun hc (Pi.single 0 1)
    have hb : c = 0 := by simpa [f₂, f₀, f₁] using LinearMap.congr_fun hc (Pi.single 1 1)
    exact one_ne_zero (ha.symm.trans hb)
  have h03 : H₀ ≠ H₃ := zmod3_line_ne hf₀ hf₃ fun c hc ↦ by
    have ha : c = 1 := by simpa [f₃, f₀, f₁] using LinearMap.congr_fun hc (Pi.single 0 1)
    have hb : c = 0 := by simpa [f₃, f₀, f₁] using LinearMap.congr_fun hc (Pi.single 1 1)
    exact one_ne_zero (ha.symm.trans hb)
  have h12 : H₁ ≠ H₂ := zmod3_line_ne hf₁ hf₂ fun c hc ↦ by
    have ha : c = 0 := by simpa [f₂, f₀, f₁] using LinearMap.congr_fun hc (Pi.single 0 1)
    have hb : -c = 1 := by simpa [f₂, f₀, f₁] using LinearMap.congr_fun hc (Pi.single 1 1)
    rw [ha, neg_zero] at hb; exact one_ne_zero hb.symm
  have h13 : H₁ ≠ H₃ := zmod3_line_ne hf₁ hf₃ fun c hc ↦ by
    have ha : c = 0 := by simpa [f₃, f₀, f₁] using LinearMap.congr_fun hc (Pi.single 0 1)
    have hb : c = 1 := by simpa [f₃, f₀, f₁] using LinearMap.congr_fun hc (Pi.single 1 1)
    exact one_ne_zero (hb.symm.trans ha)
  have h23 : H₂ ≠ H₃ := zmod3_line_ne hf₂ hf₃ fun c hc ↦ by
    have ha : c = 1 := by simpa [f₂, f₃, f₀, f₁] using LinearMap.congr_fun hc (Pi.single 0 1)
    have hb : c = -1 := by simpa [f₂, f₃, f₀, f₁] using LinearMap.congr_fun hc (Pi.single 1 1)
    have h1 : (1 : ZMod 3) = -1 := ha.symm.trans hb
    exact absurd h1 (by decide)
  let A : Finset (ℙ (ZMod 3) (Dual (ZMod 3) (Fin 2 → ZMod 3))) := {H₀, H₁, H₂, H₃}
  let k : ℙ (ZMod 3) (Dual (ZMod 3) (Fin 2 → ZMod 3)) → ℕ := fun _ ↦ 3
  have hcard : A.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23]
    · simp [h12, h13]
    · simp [h01, h02, h03]
  have hsum : ∑ J ∈ A, k J = 12 := by simp [k, hcard]
  have hbal : IsBalancedMultiCentral A k := by
    rw [isBalancedMultiCentral_iff]
    intro H _
    rw [hsum]
    simp [k]
  have h3_zero : (3 : MvPolynomial (Fin 2) (ZMod 3)) = 0 := by
    have h3z : ((3 : ℕ) : ZMod 3) = 0 := by decide
    calc (3 : MvPolynomial (Fin 2) (ZMod 3))
        = ((3 : ℕ) : MvPolynomial (Fin 2) (ZMod 3)) := by norm_num
      _ = C ((3 : ℕ) : ZMod 3) := (map_natCast C 3).symm
      _ = 0 := by rw [h3z, map_zero]
  have hsub3 : (X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 3)) ^ 3 = X 0 ^ 3 - X 1 ^ 3 := by
    calc (X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 3)) ^ 3
        = X 0 ^ 3 - X 1 ^ 3 + 3 * (-X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2) := by ring
      _ = X 0 ^ 3 - X 1 ^ 3 := by rw [h3_zero, zero_mul, add_zero]
  have hadd3 : (X 0 + X 1 : MvPolynomial (Fin 2) (ZMod 3)) ^ 3 = X 0 ^ 3 + X 1 ^ 3 := by
    calc (X 0 + X 1 : MvPolynomial (Fin 2) (ZMod 3)) ^ 3
        = X 0 ^ 3 + X 1 ^ 3 + 3 * (X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2) := by ring
      _ = X 0 ^ 3 + X 1 ^ 3 := by rw [h3_zero, zero_mul, add_zero]
  let θ₀ : Derivation (ZMod 3) (MvPolynomial (Fin 2) (ZMod 3)) (MvPolynomial (Fin 2) (ZMod 3)) :=
    (X 0 ^ 3 : MvPolynomial (Fin 2) (ZMod 3)) • MvPolynomial.pderiv 0 +
      (X 1 ^ 3 : MvPolynomial (Fin 2) (ZMod 3)) • MvPolynomial.pderiv 1
  let Q₁ : MvPolynomial (Fin 2) (ZMod 3) := X 1 ^ 3 * (X 0 - X 1) ^ 3 * (X 0 + X 1) ^ 3
  let θ₁ : Derivation (ZMod 3) (MvPolynomial (Fin 2) (ZMod 3)) (MvPolynomial (Fin 2) (ZMod 3)) :=
    Q₁ • MvPolynomial.pderiv 1
  let θ : Fin 2 →
      Derivation (ZMod 3) (MvPolynomial (Fin 2) (ZMod 3)) (MvPolynomial (Fin 2) (ZMod 3)) :=
    ![θ₀, θ₁]
  let d : Fin 2 → ℕ := ![3, 9]
  have hθd : ∀ j, θ j ∈ logDerMultiSubmodule A k ∧ IsHomogeneousDeriv (θ j) (d j) := by
    have hθ₀_mem : θ₀ ∈ logDerMultiSubmodule A k := by
      rw [mem_logDerMultiSubmodule_iff]; intro H hH
      have hp0 : linearPoly f₀ = X 0 := by simp [f₀, linearPoly_proj]
      have hp1 : linearPoly f₁ = X 1 := by simp [f₁, linearPoly_proj]
      have hp2 : linearPoly f₂ = X 0 - X 1 := by
        simp [f₂, f₀, f₁, linearPoly_sub, linearPoly_proj]
      have hp3 : linearPoly f₃ = X 0 + X 1 := by
        simp [f₃, f₀, f₁, linearPoly_add, linearPoly_proj]
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hH
      rcases hH with rfl | rfl | rfl | rfl
      · rw [← dvd_deriv_linearPoly_pow_iff_of_mk_eq hf₀ rfl, hp0]
        simp [θ₀, k]
      · rw [← dvd_deriv_linearPoly_pow_iff_of_mk_eq hf₁ rfl, hp1]
        simp [θ₀, k]
      · rw [← dvd_deriv_linearPoly_pow_iff_of_mk_eq hf₂ rfl, hp2]
        have heq : θ₀ (X 0 - X 1) = X 0 ^ 3 - X 1 ^ 3 := by
          simp [θ₀, map_sub]
        rw [heq, ← hsub3]
      · rw [← dvd_deriv_linearPoly_pow_iff_of_mk_eq hf₃ rfl, hp3]
        have heq : θ₀ (X 0 + X 1) = X 0 ^ 3 + X 1 ^ 3 := by
          simp [θ₀, map_add]
        rw [heq, ← hadd3]
    have hθ₁_mem : θ₁ ∈ logDerMultiSubmodule A k := by
      rw [mem_logDerMultiSubmodule_iff]; intro H hH
      have hp0 : linearPoly f₀ = X 0 := by simp [f₀, linearPoly_proj]
      have hp1 : linearPoly f₁ = X 1 := by simp [f₁, linearPoly_proj]
      have hp2 : linearPoly f₂ = X 0 - X 1 := by
        simp [f₂, f₀, f₁, linearPoly_sub, linearPoly_proj]
      have hp3 : linearPoly f₃ = X 0 + X 1 := by
        simp [f₃, f₀, f₁, linearPoly_add, linearPoly_proj]
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hH
      rcases hH with rfl | rfl | rfl | rfl
      · rw [← dvd_deriv_linearPoly_pow_iff_of_mk_eq hf₀ rfl, hp0]
        simp [θ₁]
      · rw [← dvd_deriv_linearPoly_pow_iff_of_mk_eq hf₁ rfl, hp1]
        simp only [θ₁, Q₁, k, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          MvPolynomial.pderiv_X, Pi.single_eq_same, mul_one]
        exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      · rw [← dvd_deriv_linearPoly_pow_iff_of_mk_eq hf₂ rfl, hp2]
        simp only [θ₁, Q₁, k, map_sub, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          MvPolynomial.pderiv_X, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Pi.single_eq_same, mul_zero, mul_one, zero_sub]
        exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      · rw [← dvd_deriv_linearPoly_pow_iff_of_mk_eq hf₃ rfl, hp3]
        simp only [θ₁, Q₁, k, map_add, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          MvPolynomial.pderiv_X, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Pi.single_eq_same, mul_zero, mul_one, zero_add]
        exact dvd_mul_left _ _
    have hθ₀_hom : IsHomogeneousDeriv θ₀ 3 := by
      rw [isHomogeneousDeriv_iff]; intro i
      fin_cases i
      · simpa [θ₀] using (MvPolynomial.isHomogeneous_X (ZMod 3) (0 : Fin 2)).pow 3
      · simpa [θ₀] using (MvPolynomial.isHomogeneous_X (ZMod 3) (1 : Fin 2)).pow 3
    have hθ₁_hom : IsHomogeneousDeriv θ₁ 9 := by
      rw [isHomogeneousDeriv_iff]; intro i
      fin_cases i
      · simpa [θ₁] using MvPolynomial.isHomogeneous_zero (Fin 2) (ZMod 3) 9
      · have hQ1_hom : Q₁.IsHomogeneous 9 := by
          have h1 : (X 1 ^ 3 : MvPolynomial (Fin 2) (ZMod 3)).IsHomogeneous 3 := by
            simpa using (MvPolynomial.isHomogeneous_X (ZMod 3) (1 : Fin 2)).pow 3
          have h2 : ((X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 3)) ^ 3).IsHomogeneous 3 := by
            have hx := (MvPolynomial.isHomogeneous_X (ZMod 3) (0 : Fin 2)).sub
              (MvPolynomial.isHomogeneous_X (ZMod 3) (1 : Fin 2))
            simpa using hx.pow 3
          have h3 : ((X 0 + X 1 : MvPolynomial (Fin 2) (ZMod 3)) ^ 3).IsHomogeneous 3 := by
            have hx := (MvPolynomial.isHomogeneous_X (ZMod 3) (0 : Fin 2)).add
              (MvPolynomial.isHomogeneous_X (ZMod 3) (1 : Fin 2))
            simpa using hx.pow 3
          exact (h1.mul h2).mul h3
        simpa [θ₁] using hQ1_hom
    intro j
    fin_cases j
    · exact ⟨hθ₀_mem, hθ₀_hom⟩
    · exact ⟨hθ₁_mem, hθ₁_hom⟩
  have hdet_ne : (saitoMatrix θ).det ≠ 0 := by
    have hdet_eq : (saitoMatrix θ).det = X 0 ^ 3 * Q₁ := by
      rw [Matrix.det_fin_two, saitoMatrix_apply, saitoMatrix_apply, saitoMatrix_apply,
        saitoMatrix_apply]
      have h00 : θ 0 (X 0) = X 0 ^ 3 := by simp [θ, θ₀]
      have h01 : θ 1 (X 0) = 0 := by simp [θ, θ₁]
      have h11 : θ 1 (X 1) = Q₁ := by simp [θ, θ₁]
      rw [h00, h01, h11]
      ring
    rw [hdet_eq]
    have hne0 : (X 0 : MvPolynomial (Fin 2) (ZMod 3)) ≠ 0 := MvPolynomial.X_ne_zero 0
    have hne1 : (X 1 : MvPolynomial (Fin 2) (ZMod 3)) ≠ 0 := MvPolynomial.X_ne_zero 1
    have hne2 : (X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 3)) ≠ 0 := by
      rw [← show linearPoly f₂ = X 0 - X 1 by simp [f₂, f₀, f₁, linearPoly_sub, linearPoly_proj]]
      exact mt linearPoly_eq_zero_iff.mp hf₂
    have hne3 : (X 0 + X 1 : MvPolynomial (Fin 2) (ZMod 3)) ≠ 0 := by
      rw [← show linearPoly f₃ = X 0 + X 1 by simp [f₃, f₀, f₁, linearPoly_add, linearPoly_proj]]
      exact mt linearPoly_eq_zero_iff.mp hf₃
    exact mul_ne_zero (pow_ne_zero 3 hne0)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hne1) (pow_ne_zero 3 hne2)) (pow_ne_zero 3 hne3))
  have hsum_d : ∑ j : Fin 2, d j = ∑ H ∈ A, k H := by
    rw [hsum, Fin.sum_univ_two]
    simp [d]
  have hdet : Associated (saitoMatrix θ).det (multiDefiningPoly A k) :=
    (associated_det_saitoMatrix_iff_of_homogeneous_multi
      (fun j ↦ (hθd j).1) (fun j ↦ (hθd j).2)).mpr ⟨hdet_ne, hsum_d⟩
  have hexp : multiExponents A k = Finset.univ.val.map d :=
    multiExponents_eq_of_saitoBasis (LinearEquiv.refl (ZMod 3) (Fin 2 → ZMod 3))
      (fun j ↦ by simp only [mapCentral_refl, LinearEquiv.refl_symm, mapDual_refl]; exact hθd j)
      (by simp only [mapCentral_refl, LinearEquiv.refl_symm, mapDual_refl]; exact hdet)
  have hdiff : multiExponentDiff A k = 6 := by
    rw [multiExponentDiff_eq_of_degrees hexp]
    simp [d]
  refine ⟨A, k, hcard, hbal, ?_⟩
  omega

end AbeUpperBound

/-! ### 2. Canonical Open Conjectures -/

section OpenConjectures

/-- **Terao's freeness conjecture on a fixed ambient space `V`**: for any two central hyperplane
arrangements `A₁, A₂` in `V` with order-isomorphic intersection lattices `Flat A₁ ≃o Flat A₂`,
`A₁` is free if and only if `A₂` is free (Hiroaki Terao, *Arrangements of hyperplanes and their
freeness I*, J. Fac. Sci. Univ. Tokyo Sect. IA Math. 27 (1980), 293–312). -/
def TeraoConjectureOn (K V : Type*) [Field K] [AddCommGroup V] [Module K V] : Prop :=
  ∀ (A₁ A₂ : Finset (ℙ K (Dual K V))),
    Nonempty (Flat A₁ ≃o Flat A₂) → (IsFreeCentral A₁ ↔ IsFreeCentral A₂)

@[simp, grind =]
theorem teraoConjectureOn_iff (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    TeraoConjectureOn K V ↔
      ∀ (A₁ A₂ : Finset (ℙ K (Dual K V))),
        Nonempty (Flat A₁ ≃o Flat A₂) → (IsFreeCentral A₁ ↔ IsFreeCentral A₂) :=
  Iff.rfl

/-- **Terao's freeness conjecture over `K`**: for every finite-dimensional `K`-vector space
`K^d` (`Fin d → K`) and any two central hyperplane arrangements `A₁, A₂` in `Fin d → K` with
order-isomorphic intersection lattices `Flat A₁ ≃o Flat A₂`, `A₁` is free if and only if `A₂` is
free (Hiroaki Terao, *Arrangements of hyperplanes and their freeness I*, J. Fac. Sci. Univ. Tokyo
Sect. IA Math. 27 (1980), 293–312). -/
def TeraoConjecture (K : Type*) [Field K] : Prop :=
  ∀ d : ℕ, TeraoConjectureOn K (Fin d → K)

@[simp, grind =]
theorem teraoConjecture_iff (K : Type*) [Field K] :
    TeraoConjecture K ↔ ∀ d : ℕ, TeraoConjectureOn K (Fin d → K) :=
  Iff.rfl

/-- Terao's conjecture holds unconditionally over every field `K` on any `2`-dimensional ambient
space `V`. -/
theorem teraoConjectureOn_of_finrank_eq_two {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (hdim : Module.finrank K V = 2) : TeraoConjectureOn K V := by
  intro A₁ A₂ _
  simp [isFreeCentral_of_finrank_eq_two hdim]

/-- **Coxeter `B₂` asymptotic exponent conjecture**: over a field `K` of characteristic zero,
there exists `N : ℕ` such that for every balanced multiarrangement `(A, k)` supported on the four
reflection lines `{Ker(x₀), Ker(x₁), Ker(x₀ - x₁), Ker(x₀ + x₁)}` in `Fin 2 → K` with
multiplicities `m₁, m₂, m₃, m₄ ≥ 3`, `N ≤ min |m₂ - m₁| |m₄ - m₃|` implies
`multiExponentDiff A k ≤ 1` (cf. Takuro Abe, *The stability of the family of `B₂`-type
arrangements*, Comm. Algebra 37 (2009), 1193–1215). -/
@[expose] def CoxeterB2Conjecture (K : Type*) [Field K] [CharZero K] : Prop :=
  ∃ N : ℕ, ∀ (m₁ m₂ m₃ m₄ : ℕ)
    (A : Finset (ℙ K (Dual K (Fin 2 → K)))) (k : ℙ K (Dual K (Fin 2 → K)) → ℕ),
    let p₀ : Dual K (Fin 2 → K) := LinearMap.proj (R := K) (0 : Fin 2)
    let p₁ : Dual K (Fin 2 → K) := LinearMap.proj (R := K) (1 : Fin 2)
    let H₁ := Projectivization.mk K p₀ (fun h ↦ by
      have := LinearMap.congr_fun h (Pi.single 0 (1 : K)); simp [p₀] at this)
    let H₂ := Projectivization.mk K p₁ (fun h ↦ by
      have := LinearMap.congr_fun h (Pi.single 1 (1 : K)); simp [p₁] at this)
    let H₃ := Projectivization.mk K (p₀ - p₁) (fun h ↦ by
      have h0 := LinearMap.congr_fun h (Pi.single 0 (1 : K))
      simp [p₀, p₁] at h0)
    let H₄ := Projectivization.mk K (p₀ + p₁) (fun h ↦ by
      have h0 := LinearMap.congr_fun h (Pi.single 0 (1 : K))
      simp [p₀, p₁] at h0)
    (∀ H, H ∈ A ↔ H = H₁ ∨ H = H₂ ∨ H = H₃ ∨ H = H₄) →
    k H₁ = m₁ → k H₂ = m₂ → k H₃ = m₃ → k H₄ = m₄ →
    3 ≤ m₁ → 3 ≤ m₂ → 3 ≤ m₃ → 3 ≤ m₄ →
    IsBalancedMultiCentral A k →
    N ≤ min (Int.natAbs ((m₂ : ℤ) - m₁)) (Int.natAbs ((m₄ : ℤ) - m₃)) →
    multiExponentDiff A k ≤ 1

theorem coxeterB2Conjecture_iff (K : Type*) [Field K] [CharZero K] :
    CoxeterB2Conjecture K ↔
      ∃ N : ℕ, ∀ (m₁ m₂ m₃ m₄ : ℕ)
        (A : Finset (ℙ K (Dual K (Fin 2 → K)))) (k : ℙ K (Dual K (Fin 2 → K)) → ℕ),
        let p₀ : Dual K (Fin 2 → K) := LinearMap.proj (R := K) (0 : Fin 2)
        let p₁ : Dual K (Fin 2 → K) := LinearMap.proj (R := K) (1 : Fin 2)
        let H₁ := Projectivization.mk K p₀ (fun h ↦ by
          have := LinearMap.congr_fun h (Pi.single 0 (1 : K)); simp [p₀] at this)
        let H₂ := Projectivization.mk K p₁ (fun h ↦ by
          have := LinearMap.congr_fun h (Pi.single 1 (1 : K)); simp [p₁] at this)
        let H₃ := Projectivization.mk K (p₀ - p₁) (fun h ↦ by
          have h0 := LinearMap.congr_fun h (Pi.single 0 (1 : K))
          simp [p₀, p₁] at h0)
        let H₄ := Projectivization.mk K (p₀ + p₁) (fun h ↦ by
          have h0 := LinearMap.congr_fun h (Pi.single 0 (1 : K))
          simp [p₀, p₁] at h0)
        (∀ H, H ∈ A ↔ H = H₁ ∨ H = H₂ ∨ H = H₃ ∨ H = H₄) →
        k H₁ = m₁ → k H₂ = m₂ → k H₃ = m₃ → k H₄ = m₄ →
        3 ≤ m₁ → 3 ≤ m₂ → 3 ≤ m₃ → 3 ≤ m₄ →
        IsBalancedMultiCentral A k →
        N ≤ min (Int.natAbs ((m₂ : ℤ) - m₁)) (Int.natAbs ((m₄ : ℤ) - m₃)) →
        multiExponentDiff A k ≤ 1 :=
  Iff.rfl

end OpenConjectures

end HyperplaneArrangement

