/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Polynomial.Disintegrated
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Fin.VecNotation

import PaperLib.Dynamics.Polynomial.BottcherSeries
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Böttcher GCD Reduction and Rational Parametrization Inverses

This module develops the Laurent-series common right compositional factor reduction for commuting
polynomials over algebraically closed fields of characteristic zero:
1. Multiplicative-independence growth
   (`PaperLib.Polynomial.exists_large_coprime_quotients_of_pow_ne`): if $d, e \ge 2$ satisfy
   $d^u \ne e^v$ for all $u, v > 0$, then there exist arbitrarily large coprime quotients
   $m = d^u / \gcd(d^u, e^v)$ and $n = e^v / \gcd(d^u, e^v)$.
2. Two-stage Böttcher GCD reduction and rational inverse
   (`PaperLib.Polynomial.exists_coprime_intertwiner_with_rat_inv`): factoring out the greatest
   common right compositional divisors $R$ and $R_2$ of $(F^{[u]}, Q^{[v]})$ and
   $(R \circ A_1, R \circ B_1)$ via roots-of-unity splittings in `LaurentSeries K` yields
   coprime-degree polynomials $A_1, B_1, A_2, B_2 \in K[X]$ satisfying
   $A_1 \circ B_2 = B_1 \circ A_2$ such that $X$ lies in the rational function field
   $K(B_2(X), A_2(X))$.

## Main declarations
- `PaperLib.Polynomial.exists_large_coprime_quotients_of_pow_ne`: simultaneously large coprime
  quotients $d^u / \gcd(d^u, e^v)$ and $e^v / \gcd(d^u, e^v)$ from multiplicative independence.
- `PaperLib.Polynomial.exists_coprime_intertwiner_with_rat_inv`: two-stage Böttcher right-factor
  elimination producing $A_1 \circ B_2 = B_1 \circ A_2$ together with a bivariate rational inverse
  for $(B_2, A_2)$.
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

section CoprimeQuotients

private lemma two_pow_le_div_gcd {A B p k : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) (hp : p.Prime)
    (hk : k + B.factorization p ≤ A.factorization p) :
    2 ^ k ≤ A / Nat.gcd A B := by
  set g := Nat.gcd A B
  have hg_dvd : g ∣ A := Nat.gcd_dvd_left A B
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left B (Nat.pos_of_ne_zero hA)
  have hq_pos : 0 < A / g := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hA) hg_dvd) hg_pos
  have hf_eq : (A / g).factorization p = A.factorization p - B.factorization p := by
    rw [Nat.factorization_div hg_dvd, Finsupp.tsub_apply, Nat.factorization_gcd hA hB,
      Finsupp.inf_apply, min_eq_right (by omega)]
  have hk_le : k ≤ (A / g).factorization p := by omega
  have hdvd : p ^ ((A / g).factorization p) ∣ A / g := Nat.ordProj_dvd (A / g) p
  calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
    _ ≤ p ^ ((A / g).factorization p) := Nat.pow_le_pow_right (by have := hp.two_le; omega) hk_le
    _ ≤ A / g := Nat.le_of_dvd hq_pos hdvd

/-- If $d, e \ge 2$ are multiplicatively independent ($\forall u, v > 0,\, d^u \ne e^v$), then for
any $v_0 \ge 1$ and $B_0 \in \mathbb{N}$ there exist $u \ge 1$ and $v \ge v_0$ such that both
coprime quotients $d^u / \gcd(d^u, e^v)$ and $e^v / \gcd(d^u, e^v)$ exceed $B_0$. -/
theorem exists_large_coprime_quotients_of_pow_ne {d e : ℕ} (hd : 2 ≤ d) (he : 2 ≤ e)
    (hpow : ∀ u v : ℕ, 0 < u → 0 < v → d ^ u ≠ e ^ v) (v₀ B₀ : ℕ) (hv₀ : 1 ≤ v₀) :
    ∃ u v : ℕ, 1 ≤ u ∧ v₀ ≤ v ∧
      B₀ < d ^ u / Nat.gcd (d ^ u) (e ^ v) ∧ B₀ < e ^ v / Nat.gcd (d ^ u) (e ^ v) := by
  let k : ℕ := B₀ + 1
  have hk_gt : B₀ < 2 ^ k := calc
    B₀ < k := by omega
    _ < 2 ^ k := Nat.lt_pow_self (by decide)
  by_cases h1 : ∃ p : ℕ, p.Prime ∧ d.factorization p ≠ 0 ∧ e.factorization p = 0
  · obtain ⟨p, hp, hap, hbp⟩ := h1
    obtain ⟨q, hq, hqe⟩ := Nat.exists_prime_and_dvd (show e ≠ 1 by omega)
    have hbq : 1 ≤ e.factorization q :=
      Nat.pos_of_ne_zero fun h0 ↦ by
        rcases (Nat.factorization_eq_zero_iff e q).mp h0 with hnp | hnd | he0
        · exact hnp hq
        · exact hnd hqe
        · omega
    let u : ℕ := k * e.factorization q
    let v : ℕ := k * (d.factorization q + 1) + v₀
    refine ⟨u, v, Nat.mul_pos (by omega) (by omega), by omega,
      hk_gt.trans_le ?_, hk_gt.trans_le ?_⟩
    · refine two_pow_le_div_gcd (pow_ne_zero u (by omega)) (pow_ne_zero v (by omega)) hp ?_
      rw [Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul, hbp, mul_zero, add_zero]
      have hp1 : 1 ≤ d.factorization p := Nat.pos_of_ne_zero hap
      have hqp : 1 ≤ e.factorization q * d.factorization p := Nat.mul_pos hbq hp1
      dsimp [u]
      calc k = k * 1 := (mul_one k).symm
        _ ≤ k * (e.factorization q * d.factorization p) := Nat.mul_le_mul_left k hqp
        _ = k * e.factorization q * d.factorization p := by ring
    · rw [Nat.gcd_comm]
      refine two_pow_le_div_gcd (pow_ne_zero v (by omega)) (pow_ne_zero u (by omega)) hq ?_
      rw [Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul]
      dsimp [u, v]; nlinarith
  by_cases h2 : ∃ q : ℕ, q.Prime ∧ e.factorization q ≠ 0 ∧ d.factorization q = 0
  · obtain ⟨q, hq, hbq0, haq0⟩ := h2
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    have hap : 1 ≤ d.factorization p :=
      Nat.pos_of_ne_zero fun h0 ↦ by
        rcases (Nat.factorization_eq_zero_iff d p).mp h0 with hnp | hnd | hd0
        · exact hnp hp
        · exact hnd hpd
        · omega
    let M : ℕ := k + v₀
    let u : ℕ := M * (e.factorization p + 1)
    let v : ℕ := M * d.factorization p
    refine ⟨u, v, Nat.mul_pos (by omega) (by omega), by dsimp [v, M]; nlinarith,
      hk_gt.trans_le ?_, hk_gt.trans_le ?_⟩
    · refine two_pow_le_div_gcd (pow_ne_zero u (by omega)) (pow_ne_zero v (by omega)) hp ?_
      rw [Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul]
      dsimp [u, v, M]; nlinarith
    · rw [Nat.gcd_comm]
      refine two_pow_le_div_gcd (pow_ne_zero v (by omega)) (pow_ne_zero u (by omega)) hq ?_
      rw [Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul, haq0, mul_zero, add_zero]
      have hq1 : 1 ≤ e.factorization q := Nat.pos_of_ne_zero hbq0
      have hpq : 1 ≤ d.factorization p * e.factorization q := Nat.mul_pos hap hq1
      dsimp [v, M]
      calc k ≤ k + v₀ := Nat.le_add_right k v₀
        _ = (k + v₀) * 1 := (mul_one _).symm
        _ ≤ (k + v₀) * (d.factorization p * e.factorization q) := Nat.mul_le_mul_left _ hpq
        _ = (k + v₀) * d.factorization p * e.factorization q := by ring
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
  have hap0 : d.factorization p ≠ 0 := fun h0 ↦ by
    rcases (Nat.factorization_eq_zero_iff d p).mp h0 with hnp | hnd | hd0
    · exact hnp hp
    · exact hnd hpd
    · omega
  have hbp0 : e.factorization p ≠ 0 := fun h0 ↦ h1 ⟨p, hp, hap0, h0⟩
  have hex_q : ∃ q : ℕ, e.factorization p * d.factorization q ≠
      d.factorization p * e.factorization q := by
    by_contra! hall
    have heq : d ^ (e.factorization p) = e ^ (d.factorization p) := by
      refine Nat.eq_of_factorization_eq (pow_ne_zero _ (by omega)) (pow_ne_zero _ (by omega))
        fun q ↦ ?_
      rw [Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul]
      exact hall q
    exact hpow (e.factorization p) (d.factorization p) (Nat.pos_of_ne_zero hbp0)
      (Nat.pos_of_ne_zero hap0) heq
  obtain ⟨q, hq_ne⟩ := hex_q
  have hq_prime : q.Prime := by
    by_contra hnp
    rw [Nat.factorization_eq_zero_of_not_prime d hnp,
      Nat.factorization_eq_zero_of_not_prime e hnp, mul_zero, mul_zero] at hq_ne
    exact hq_ne rfl
  have haq0 : d.factorization q ≠ 0 := fun h0 ↦ by
    have hb0 : e.factorization q = 0 := by by_contra hbn0; exact h2 ⟨q, hq_prime, hbn0, h0⟩
    rw [h0, hb0, mul_zero, mul_zero] at hq_ne; exact hq_ne rfl
  have hbq0 : e.factorization q ≠ 0 := fun h0 ↦ h1 ⟨q, hq_prime, haq0, h0⟩
  let M : ℕ := k + v₀
  let u : ℕ := M * (e.factorization p + e.factorization q)
  let v : ℕ := M * (d.factorization p + d.factorization q)
  have hap1 : 1 ≤ d.factorization p := Nat.pos_of_ne_zero hap0
  have hbp1 : 1 ≤ e.factorization p := Nat.pos_of_ne_zero hbp0
  have haq1 : 1 ≤ d.factorization q := Nat.pos_of_ne_zero haq0
  have hbq1 : 1 ≤ e.factorization q := Nat.pos_of_ne_zero hbq0
  refine ⟨u, v, by dsimp [u, M]; nlinarith, by dsimp [v, M]; nlinarith, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hq_ne with hlt | hgt
    · refine hk_gt.trans_le (two_pow_le_div_gcd (pow_ne_zero u (by omega))
        (pow_ne_zero v (by omega)) hp ?_)
      rw [Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul]
      dsimp [u, v, M]; nlinarith
    · refine hk_gt.trans_le (two_pow_le_div_gcd (pow_ne_zero u (by omega))
        (pow_ne_zero v (by omega)) hq_prime ?_)
      rw [Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul]
      dsimp [u, v, M]; nlinarith
  · rw [Nat.gcd_comm]
    rcases lt_or_gt_of_ne hq_ne with hlt | hgt
    · refine hk_gt.trans_le (two_pow_le_div_gcd (pow_ne_zero v (by omega))
        (pow_ne_zero u (by omega)) hq_prime ?_)
      rw [Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul]
      dsimp [u, v, M]; nlinarith
    · refine hk_gt.trans_le (two_pow_le_div_gcd (pow_ne_zero v (by omega))
        (pow_ne_zero u (by omega)) hp ?_)
      rw [Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul]
      dsimp [u, v, M]; nlinarith

end CoprimeQuotients

section LaurentCommonFactorAndRatInv

private noncomputable def rootsUnityFinset (K : Type*) [Field K] [DecidableEq K] (N : ℕ) :
    Finset K :=
  (X ^ N - 1 : K[X]).roots.toFinset

private lemma X_pow_sub_one_ne_zero {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N) :
    (X ^ N - 1 : K[X]) ≠ 0 := by
  intro h0
  have := congr_arg (eval 0) h0
  rw [eval_sub, eval_pow, eval_X, eval_one, zero_pow (by omega), zero_sub, eval_zero] at this
  exact one_ne_zero (neg_eq_zero.mp this)

private lemma mem_rootsUnityFinset {K : Type*} [Field K] [DecidableEq K] {N : ℕ} (hN : 1 ≤ N)
    {ζ : K} : ζ ∈ rootsUnityFinset K N ↔ ζ ^ N = 1 := by
  rw [rootsUnityFinset, Multiset.mem_toFinset, mem_roots (X_pow_sub_one_ne_zero hN),
    IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero]

private lemma ne_zero_of_mem_rootsUnityFinset {K : Type*} [Field K] [DecidableEq K] {N : ℕ}
    (hN : 1 ≤ N) {ζ : K} (hζ : ζ ∈ rootsUnityFinset K N) : ζ ≠ 0 := by
  have h1 := (mem_rootsUnityFinset hN).mp hζ
  rintro rfl; rw [zero_pow (by omega)] at h1; exact zero_ne_one h1

private lemma card_rootsUnityFinset {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [DecidableEq K] {N : ℕ} (hN : 1 ≤ N) : (rootsUnityFinset K N).card = N := by
  let P : K[X] := X ^ N - 1
  have hP_deg : P.natDegree = N := by
    dsimp [P]; rw [show (1 : K[X]) = C 1 by simp, natDegree_sub_C, natDegree_X_pow]
  have hsep : IsCoprime P P.derivative := by
    have hd : P.derivative = C (N : K) * X ^ (N - 1) := by
      dsimp [P]; rw [derivative_sub, derivative_one, sub_zero, derivative_X_pow]
    have hN0 : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨-1, C (N : K)⁻¹ * X, ?_⟩
    rw [hd]
    calc (-1 : K[X]) * (X ^ N - 1) + C (N : K)⁻¹ * X * (C (N : K) * X ^ (N - 1))
        = -(X ^ N) + 1 + (C (N : K)⁻¹ * C (N : K)) * (X * X ^ (N - 1)) := by ring
      _ = 1 := by
        rw [← C_mul, inv_mul_cancel₀ hN0, C_1, one_mul, ← pow_succ',
          Nat.sub_add_cancel hN]; ring
  rw [rootsUnityFinset, Multiset.toFinset_card_of_nodup (nodup_roots hsep),
    (IsAlgClosed.splits P).natDegree_eq_card_roots.symm, hP_deg]

private lemma dvd_of_forall_rootsUnity_pow_eq_one {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [DecidableEq K] {g m : ℕ} (hg : 1 ≤ g)
    (h : ∀ ξ ∈ rootsUnityFinset K g, ξ ^ m = 1) : g ∣ m := by
  by_contra hndvd
  let r : ℕ := m % g
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hr_lt : r < g := Nat.mod_lt m (by omega)
  have hsub : rootsUnityFinset K g ⊆ rootsUnityFinset K r := fun ξ hξ ↦ by
    have hξg : ξ ^ g = 1 := (mem_rootsUnityFinset hg).mp hξ
    have hξm : ξ ^ m = 1 := h ξ hξ
    rw [← Nat.div_add_mod m g, pow_add, pow_mul, hξg, one_pow, one_mul] at hξm
    exact (mem_rootsUnityFinset hr_pos).mpr hξm
  have hle := Finset.card_le_card hsub
  rw [card_rootsUnityFinset hg, card_rootsUnityFinset hr_pos] at hle
  omega

private lemma pow_eq_one_iff_of_gcd {K : Type*} [Field K] {a b : ℕ} {ζ : K}
    (ha : ζ ^ a = 1) (hb : ζ ^ b = 1) : ζ ^ Nat.gcd a b = 1 := by
  rcases eq_or_ne ζ 0 with rfl | hζ0
  · rcases eq_or_ne a 0 with rfl | ha0
    · simpa using hb
    · rw [zero_pow ha0] at ha; exact absurd ha zero_ne_one
  · let u : Kˣ := Units.mk0 ζ hζ0
    have hu_a : u ^ a = 1 := Units.ext (by simpa [u] using ha)
    have hu_b : u ^ b = 1 := Units.ext (by simpa [u] using hb)
    have hdvd : orderOf u ∣ Nat.gcd a b :=
      Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hu_a) (orderOf_dvd_iff_pow_eq_one.mpr hu_b)
    have hu_g : u ^ Nat.gcd a b = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
    simpa [u] using congr_arg Units.val hu_g

private noncomputable def monicGcd {F : Type*} [Field F] [DecidableEq F] (p q : F[X]) : F[X] :=
  C (EuclideanDomain.gcd p q).leadingCoeff⁻¹ * EuclideanDomain.gcd p q

private lemma monicGcd_spec {F : Type*} [Field F] [DecidableEq F] {p q : F[X]} (hp : p ≠ 0) :
    (monicGcd p q).Monic ∧ monicGcd p q ∣ p ∧ monicGcd p q ∣ q ∧
      ∃ u v : F[X], monicGcd p q = p * u + q * v := by
  set d := EuclideanDomain.gcd p q
  have hd0 : d ≠ 0 := fun h0 ↦ hp ((EuclideanDomain.gcd_eq_zero_iff.mp h0).1)
  have hlc0 : d.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hd0
  have hmon : (monicGcd p q).Monic := by
    rw [Monic, monicGcd, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc0]
  have hunit : IsUnit (C d.leadingCoeff⁻¹ : F[X]) := (inv_ne_zero hlc0).isUnit.map C
  refine ⟨hmon, (hunit.mul_left_dvd).mpr (EuclideanDomain.gcd_dvd_left p q),
    (hunit.mul_left_dvd).mpr (EuclideanDomain.gcd_dvd_right p q),
    C d.leadingCoeff⁻¹ * EuclideanDomain.gcdA p q,
    C d.leadingCoeff⁻¹ * EuclideanDomain.gcdB p q, ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab p q
  change d = _ at hbez
  rw [monicGcd, show EuclideanDomain.gcd p q = d from rfl, hbez]
  ring

private lemma eq_of_monic_dvd_dvd {F : Type*} [Field F] {p q : F[X]} (hp : p.Monic) (hq : q.Monic)
    (h1 : p ∣ q) (h2 : q ∣ p) : p = q := by
  rcases h1 with ⟨c, hqc⟩
  have hc0 : c ≠ 0 := right_ne_zero_of_mul (hqc ▸ hq.ne_zero)
  have hdeg_eq : p.natDegree = q.natDegree :=
    le_antisymm (natDegree_le_of_dvd ⟨c, hqc⟩ hq.ne_zero) (natDegree_le_of_dvd h2 hp.ne_zero)
  have hc_deg : c.natDegree = 0 := by
    have := natDegree_mul hp.ne_zero hc0; rw [← hqc, hdeg_eq] at this; omega
  rw [eq_C_of_natDegree_eq_zero hc_deg] at hqc
  have hlc := congr_arg leadingCoeff hqc
  rw [hq.leadingCoeff, leadingCoeff_mul, hp.leadingCoeff, one_mul, leadingCoeff_C] at hlc
  rw [hqc, ← hlc, map_one, mul_one]

private lemma monicGcd_map {F₁ F₂ : Type*} [Field F₁] [Field F₂] [DecidableEq F₁] [DecidableEq F₂]
    (ι : F₁ →+* F₂) {p q : F₁[X]} (hp : p ≠ 0) :
    (monicGcd p q).map ι = monicGcd (p.map ι) (q.map ι) := by
  have hp' : p.map ι ≠ 0 := fun h0 ↦ hp ((Polynomial.map_eq_zero_iff ι.injective).mp h0)
  obtain ⟨hm1, hd1p, hd1q, u1, v1, hbez1⟩ := monicGcd_spec hp
  obtain ⟨hm2, hd2p, hd2q, u2, v2, hbez2⟩ := monicGcd_spec hp'
  refine eq_of_monic_dvd_dvd (hm1.map ι) hm2 ?_ ?_
  · rw [hbez2]
    exact dvd_add ((Polynomial.map_dvd ι hd1p).mul_right u2)
      ((Polynomial.map_dvd ι hd1q).mul_right v2)
  · have hmap := congr_arg (Polynomial.map ι) hbez1
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul] at hmap
    rw [hmap]; exact dvd_add (hd2p.mul_right _) (hd2q.mul_right _)

private lemma natDegree_prod_X_sub_C {R : Type*} [CommRing R] [Nontrivial R] (S : Finset R) :
    (∏ a ∈ S, (X - C a : R[X])).natDegree = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      (monic_X_sub_C a).natDegree_mul' (monic_prod_of_monic _ _ fun b _ ↦ monic_X_sub_C b).ne_zero,
      natDegree_X_sub_C, ih, add_comm]

private lemma prod_X_sub_C_dvd_of_forall_isRoot {F : Type*} [Field F]
    (S : Finset F) {P : F[X]} (hroot : ∀ a ∈ S, P.IsRoot a) :
    (∏ a ∈ S, (X - C a)) ∣ P := by
  classical
  induction S using Finset.induction_on generalizing P with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    rcases dvd_iff_isRoot.mpr (hroot a (Finset.mem_insert_self a S)) with ⟨Q, hPQ⟩
    rw [hPQ]
    refine mul_dvd_mul_left (X - C a) (ih fun b hb ↦ ?_)
    have hb_root := hroot b (Finset.mem_insert_of_mem hb)
    rw [hPQ, IsRoot.def, eval_mul, eval_sub, eval_X, eval_C] at hb_root
    exact (mul_eq_zero.mp hb_root).resolve_left (sub_ne_zero.mpr fun h ↦ ha (h ▸ hb))

private lemma eq_prod_X_sub_C_of_monic {F : Type*} [Field F]
    (S : Finset F) {P : F[X]} (hmon : P.Monic) (hdeg : P.natDegree = S.card)
    (hroot : ∀ a ∈ S, P.IsRoot a) : P = ∏ a ∈ S, (X - C a) := by
  have hdvd := prod_X_sub_C_dvd_of_forall_isRoot S hroot
  have hprod_mon : (∏ a ∈ S, (X - C a : F[X])).Monic :=
    monic_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a
  have hprod_deg : (∏ a ∈ S, (X - C a : F[X])).natDegree = S.card := natDegree_prod_X_sub_C S
  rcases hdvd with ⟨c, hPc⟩
  have hc0 : c ≠ 0 := right_ne_zero_of_mul (hPc ▸ hmon.ne_zero)
  have hc_deg : c.natDegree = 0 := by
    have := natDegree_mul hprod_mon.ne_zero hc0
    rw [← hPc, hdeg, hprod_deg] at this; omega
  rw [eq_C_of_natDegree_eq_zero hc_deg] at hPc
  have hlc := congr_arg leadingCoeff hPc
  rw [hmon.leadingCoeff, leadingCoeff_mul, hprod_mon.leadingCoeff, one_mul, leadingCoeff_C] at hlc
  rw [hPc, ← hlc, map_one, mul_one]

private lemma monicGcd_prod_X_sub_C {F : Type*} [Field F] [DecidableEq F] (S₁ S₂ : Finset F) :
    monicGcd (∏ a ∈ S₁, (X - C a : F[X])) (∏ a ∈ S₂, (X - C a : F[X])) =
      ∏ a ∈ S₁ ∩ S₂, (X - C a : F[X]) := by
  set p := ∏ a ∈ S₁, (X - C a : F[X])
  set q := ∏ a ∈ S₂, (X - C a : F[X])
  have hp_mon : p.Monic := monic_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a
  obtain ⟨hG_mon, hGp, hGq, u, v, hbez⟩ := monicGcd_spec hp_mon.ne_zero (q := q)
  set H := ∏ a ∈ S₁ ∩ S₂, (X - C a : F[X])
  have hH_mon : H.Monic := monic_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a
  have hHG : H ∣ monicGcd p q := by
    rw [hbez]
    exact dvd_add
      ((Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_left).mul_right u)
      ((Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right).mul_right v)
  refine eq_of_monic_dvd_dvd hG_mon hH_mon ?_ hHG
  suffices haux : ∀ (A : Finset F) (G : F[X]), G.Monic → G ∣ ∏ a ∈ A, (X - C a) →
      (∀ a ∈ A, G.IsRoot a → a ∈ S₂) → G ∣ ∏ a ∈ A ∩ S₂, (X - C a) by
    refine haux S₁ (monicGcd p q) hG_mon hGp fun a _ ha_root ↦ ?_
    have hq_root : q.IsRoot a := by
      rcases hGq with ⟨r, hqr⟩; rw [IsRoot.def, hqr, eval_mul, ha_root.eq_zero, zero_mul]
    by_contra ha2
    have hne : q.eval a ≠ 0 := by
      rw [eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun b hb ↦ by
        rw [eval_sub, eval_X, eval_C]; exact sub_ne_zero.mpr fun h ↦ ha2 (h ▸ hb)
    exact hne hq_root
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro G _ hGdvd _; simpa using hGdvd
  | insert a A ha ih =>
    intro G hGm hGdvd hroots
    rw [Finset.prod_insert ha] at hGdvd
    by_cases hGa : G.IsRoot a
    · have ha2 : a ∈ S₂ := hroots a (Finset.mem_insert_self a A) hGa
      rcases dvd_iff_isRoot.mpr hGa with ⟨G', rfl⟩
      have hG'm : G'.Monic := (monic_X_sub_C a).of_mul_monic_left hGm
      have hG'dvd : G' ∣ ∏ b ∈ A, (X - C b) :=
        (mul_dvd_mul_iff_left (X_sub_C_ne_zero a)).mp hGdvd
      have hinter : insert a A ∩ S₂ = insert a (A ∩ S₂) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl fun hA ↦ Or.inr ⟨hA, h2⟩,
          fun h ↦ h.elim (fun hxa ↦ ⟨Or.inl hxa, hxa ▸ ha2⟩) fun ⟨hA, h2⟩ ↦ ⟨Or.inr hA, h2⟩⟩
      rw [hinter, Finset.prod_insert (fun h ↦ ha (Finset.mem_inter.mp h).1)]
      refine mul_dvd_mul_left (X - C a) (ih G' hG'm hG'dvd fun b hb hb_root ↦ ?_)
      exact hroots b (Finset.mem_insert_of_mem hb)
        (by rw [IsRoot.def, eval_mul, hb_root.eq_zero, mul_zero])
    · have hcop : IsCoprime G (X - C a) := by
        rcases dvd_iff_isRoot.mpr (show (G - C (G.eval a)).IsRoot a by simp) with ⟨Q, hGQ⟩
        refine ⟨C (G.eval a)⁻¹, -(C (G.eval a)⁻¹ * Q), ?_⟩
        have hG_eq : G - (X - C a) * Q = C (G.eval a) := by linear_combination hGQ
        calc C (G.eval a)⁻¹ * G + -(C (G.eval a)⁻¹ * Q) * (X - C a)
            = C (G.eval a)⁻¹ * (G - (X - C a) * Q) := by ring
          _ = 1 := by rw [hG_eq, ← C_mul, inv_mul_cancel₀ hGa, C_1]
      rw [mul_comm] at hGdvd
      exact (ih G hGm (hcop.dvd_of_dvd_mul_right hGdvd) fun b hb ↦
        hroots b (Finset.mem_insert_of_mem hb)).trans
        (Finset.prod_dvd_prod_of_subset _ _ _
          (Finset.inter_subset_inter_right (Finset.subset_insert a A)))

private def vanishesAbove {K : Type*} [Field K] (B : ℤ) (L : LaurentSeries K) : Prop :=
  ∀ n : ℤ, B < n → Bottcher.coeffAtInf L n = 0

private lemma vanishesAbove_zero {K : Type*} [Field K] (B : ℤ) :
    vanishesAbove (K := K) B 0 := fun n _ ↦ by
  rw [Bottcher.coeffAtInf_def, HahnSeries.coeff_zero]

private lemma vanishesAbove_one {K : Type*} [Field K] {B : ℤ} (hB : 0 ≤ B) :
    vanishesAbove (K := K) B 1 := fun n hn ↦ by
  rw [Bottcher.coeffAtInf_def]
  have : -n ≠ 0 := by lia
  classical simp [HahnSeries.coeff_one, this]

private lemma vanishesAbove_sub {K : Type*} [Field K] {B : ℤ} {L₁ L₂ : LaurentSeries K}
    (h₁ : vanishesAbove B L₁) (h₂ : vanishesAbove B L₂) : vanishesAbove B (L₁ - L₂) :=
  fun n hn ↦ by rw [Bottcher.coeffAtInf_sub, h₁ n hn, h₂ n hn, sub_zero]

private lemma vanishesAbove_mul {K : Type*} [Field K] {B₁ B₂ : ℤ} {L₁ L₂ : LaurentSeries K}
    (h₁ : vanishesAbove B₁ L₁) (h₂ : vanishesAbove B₂ L₂) :
    vanishesAbove (B₁ + B₂) (L₁ * L₂) := fun n hn ↦ by
  rw [Bottcher.coeffAtInf_def, HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  have hsum : ab.1 + ab.2 = -n := (Finset.mem_antidiagonal.mp hab).2.2
  rcases (by lia : B₁ < -ab.1 ∨ B₂ < -ab.2) with ha | hb
  · have h0 : L₁.coeff ab.1 = 0 := by simpa [Bottcher.coeffAtInf_def] using h₁ (-ab.1) ha
    rw [h0, zero_mul]
  · have h0 : L₂.coeff ab.2 = 0 := by simpa [Bottcher.coeffAtInf_def] using h₂ (-ab.2) hb
    rw [h0, mul_zero]

private lemma vanishesAbove_coeff_prod_X_sub_C {K : Type*} [Field K]
    (T : Finset (LaurentSeries K)) {k₀ : ℤ}
    (hT : ∀ L ∈ T, vanishesAbove k₀ L) :
    ∀ i : ℕ, i ≤ T.card →
      vanishesAbove (((T.card - i : ℕ) : ℤ) * k₀)
        ((∏ L ∈ T, (X - C L : (LaurentSeries K)[X])).coeff i) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro i hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0; simp [vanishesAbove_one le_rfl]
  | insert L₀ T hL₀ ih =>
    intro i hi
    rw [Finset.card_insert_of_notMem hL₀] at hi ⊢
    set Q := ∏ L ∈ T, (X - C L : (LaurentSeries K)[X])
    have hQ_deg : Q.natDegree = T.card := natDegree_prod_X_sub_C T
    have hL₀_v : vanishesAbove k₀ L₀ := hT L₀ (Finset.mem_insert_self L₀ T)
    have ihT : ∀ j ≤ T.card, vanishesAbove (((T.card - j : ℕ) : ℤ) * k₀) (Q.coeff j) :=
      ih fun L hL ↦ hT L (Finset.mem_insert_of_mem hL)
    rw [Finset.prod_insert hL₀, sub_mul, coeff_sub, coeff_C_mul]
    cases i with
    | zero =>
      rw [coeff_X_mul_zero, Nat.sub_zero]
      have hmul := vanishesAbove_mul hL₀_v (ihT 0 (Nat.zero_le _))
      rw [Nat.sub_zero, show k₀ + (T.card : ℤ) * k₀ = ((T.card + 1 : ℕ) : ℤ) * k₀ by
        push_cast; ring] at hmul
      exact vanishesAbove_sub (vanishesAbove_zero _) hmul
    | succ j =>
      rw [coeff_X_mul, show T.card + 1 - (j + 1) = T.card - j by omega]
      have hleft := ihT j (by omega)
      rcases eq_or_lt_of_le hi with heq | hlt
      · have hj : j = T.card := by omega
        subst hj
        rw [show (∏ x ∈ T, (X - C x : (LaurentSeries K)[X])) = Q from rfl,
          coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hQ_deg.le), mul_zero, sub_zero]
        exact hleft
      · have hmul := vanishesAbove_mul hL₀_v (ihT (j + 1) (by omega))
        rw [show k₀ + ((T.card - (j + 1) : ℕ) : ℤ) * k₀ = ((T.card - j : ℕ) : ℤ) * k₀ by
          have : T.card - j = T.card - (j + 1) + 1 := by omega
          rw [this]; push_cast; ring] at hmul
        exact vanishesAbove_sub hleft hmul

private lemma aeval_laurent_injective {K : Type*} [Field K] {χ : LaurentSeries K}
    (hχ : 0 < Bottcher.degAtInf χ) :
    Function.Injective (Polynomial.aeval (R := K) χ).toRingHom :=
  fun _ _ hpq ↦ Bottcher.evalAtInf_injective hχ
    (by dsimp only; rw [Bottcher.evalAtInf_def, Bottcher.evalAtInf_def]; exact hpq)

private noncomputable def ratToLaurent {K : Type*} [Field K] {χ : LaurentSeries K}
    (hχ : 0 < Bottcher.degAtInf χ) : RatFunc K →+* LaurentSeries K :=
  RatFunc.liftRingHom (Polynomial.aeval (R := K) χ).toRingHom <|
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (aeval_laurent_injective hχ)

private lemma ratToLaurent_algebraMap {K : Type*} [Field K] {χ : LaurentSeries K}
    (hχ : 0 < Bottcher.degAtInf χ) (p : K[X]) :
    ratToLaurent hχ (algebraMap K[X] (RatFunc K) p) = Bottcher.evalAtInf p χ := by
  simp [ratToLaurent, Bottcher.evalAtInf_def]

private noncomputable def diffBivar {K : Type*} [Field K] (P : K[X]) : (K[X])[X] :=
  P.map Polynomial.C - Polynomial.C P

private lemma diffBivar_monic {K : Type*} [Field K] {P : K[X]} (hm : P.Monic)
    (hd : 1 ≤ P.natDegree) : (diffBivar P).Monic ∧ (diffBivar P).natDegree = P.natDegree := by
  have hm1 : (P.map (Polynomial.C : K →+* K[X])).Monic := hm.map Polynomial.C
  have hd1 : (P.map (Polynomial.C : K →+* K[X])).natDegree = P.natDegree :=
    hm.natDegree_map Polynomial.C
  refine ⟨?_, ?_⟩
  · rw [diffBivar, sub_eq_add_neg, ← C_neg]
    exact hm1.add_of_left (degree_lt_degree (by rw [natDegree_C, hd1]; omega))
  · rw [diffBivar, sub_eq_add_neg, ← C_neg, natDegree_add_C, hd1]

private lemma map_aeval_diffBivar {K : Type*} [Field K] (P : K[X]) (χ : LaurentSeries K) :
    (diffBivar P).map (Polynomial.aeval (R := K) χ).toRingHom =
      P.map (HahnSeries.C : K →+* LaurentSeries K) - Polynomial.C (Bottcher.evalAtInf P χ) := by
  rw [diffBivar, Polynomial.map_sub, Polynomial.map_map, Polynomial.map_C]
  have hcomp : (Polynomial.aeval (R := K) χ).toRingHom.comp Polynomial.C =
      (HahnSeries.C : K →+* LaurentSeries K) := by
    refine RingHom.ext fun c ↦ ?_
    have hc := Bottcher.evalAtInf_C c χ
    rw [Bottcher.evalAtInf_def] at hc
    simpa using hc
  rw [hcomp, Bottcher.evalAtInf_def]; rfl

private lemma eval_map_HahnSeries_C {K : Type*} [Field K] (P : K[X]) (W : LaurentSeries K) :
    (P.map (HahnSeries.C : K →+* LaurentSeries K)).eval W = Bottcher.evalAtInf P W := by
  rw [eval_map, Bottcher.evalAtInf_def, Polynomial.aeval_def]
  congr 1
  refine RingHom.ext fun c ↦ ?_
  have := Bottcher.evalAtInf_C c (0 : LaurentSeries K)
  rw [Bottcher.evalAtInf_def, Polynomial.aeval_C] at this
  exact this.symm

private lemma exists_common_right_comp_of_laurent_inter {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [DecidableEq K] [DecidableEq (LaurentSeries K)] {k₀ g m n : ℕ}
    (hk₀ : 1 ≤ k₀) (hg : 1 ≤ g) (hm : 1 ≤ m) (hn : 1 ≤ n) {χ : LaurentSeries K}
    (hχ_deg : Bottcher.degAtInf χ = k₀) (hχ_top : Bottcher.coeffAtInf χ k₀ = 1)
    {P Q_m : K[X]} (hP_mon : P.Monic) (hQ_mon : Q_m.Monic)
    (hP_deg : P.natDegree = g * m) (hQ_deg : Q_m.natDegree = g * n)
    {S₁ S₂ : Finset (LaurentSeries K)} (hS₁_card : S₁.card = g * m) (hS₂_card : S₂.card = g * n)
    (hS₁_ev : ∀ L ∈ S₁, Bottcher.evalAtInf P L = Bottcher.evalAtInf P χ)
    (hS₂_ev : ∀ L ∈ S₂, Bottcher.evalAtInf Q_m L = Bottcher.evalAtInf Q_m χ)
    (hχ_mem : χ ∈ S₁ ∩ S₂) (hinter_card : (S₁ ∩ S₂).card = g)
    (hinter_deg : ∀ L ∈ S₁ ∩ S₂, Bottcher.degAtInf L ≤ k₀)
    (hsym : ∀ ξ ∈ rootsUnityFinset K g, ∃ ρ : K, ρ ≠ 0 ∧
      Bottcher.coeffAtInf (Bottcher.rescaleAtInf ρ χ) k₀ = ξ ∧
      ∀ L ∈ S₁ ∩ S₂, Bottcher.rescaleAtInf ρ L ∈ S₁ ∩ S₂) :
    ∃ R P₁ Q₁ : K[X], R.Monic ∧ R.natDegree = g ∧ P₁.Monic ∧ P₁.natDegree = m ∧
      Q₁.Monic ∧ Q₁.natDegree = n ∧ P = P₁.comp R ∧ Q_m = Q₁.comp R ∧
      ∀ W : LaurentSeries K, Bottcher.evalAtInf R W = Bottcher.evalAtInf R χ ↔ W ∈ S₁ ∩ S₂ := by
  let _ : DecidableEq (RatFunc K) := Classical.decEq _
  have hχ_pos : 0 < Bottcher.degAtInf χ := by rw [hχ_deg]; positivity
  set ι_rat : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
  set ι_L : RatFunc K →+* LaurentSeries K := ratToLaurent hχ_pos
  have hcomp_ι : ι_L.comp ι_rat = (Polynomial.aeval (R := K) χ).toRingHom :=
    RingHom.ext fun p ↦ (ratToLaurent_algebraMap hχ_pos p).trans (Bottcher.evalAtInf_def p χ)
  obtain ⟨hDP_mon, _⟩ := diffBivar_monic hP_mon (by rw [hP_deg]; exact Nat.mul_pos hg hm)
  obtain ⟨hDQ_mon, _⟩ := diffBivar_monic hQ_mon (by rw [hQ_deg]; exact Nat.mul_pos hg hn)
  set p_rat : (RatFunc K)[X] := (diffBivar P).map ι_rat
  set q_rat : (RatFunc K)[X] := (diffBivar Q_m).map ι_rat
  have hp_rat_mon : p_rat.Monic := hDP_mon.map ι_rat
  obtain ⟨hGrat_mon, hGrat_p, hGrat_q, _⟩ := monicGcd_spec hp_rat_mon.ne_zero (q := q_rat)
  obtain ⟨D, hD_eq⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (RatFunc K) hDP_mon hGrat_p
  rw [hGrat_mon.leadingCoeff, map_one, mul_one] at hD_eq
  have hD_mon : D.Monic := by
    rw [Monic, ← (IsFractionRing.injective K[X] (RatFunc K)).eq_iff]
    have hlc := congr_arg leadingCoeff hD_eq
    rw [hGrat_mon.leadingCoeff, leadingCoeff_map_of_injective
      (IsFractionRing.injective K[X] (RatFunc K))] at hlc
    rwa [map_one]
  have hD_dvd_P : D ∣ diffBivar P :=
    hDP_mon.dvd_of_fraction_map_dvd_fraction_map hD_mon (hD_eq ▸ hGrat_p)
  have hD_dvd_Q : D ∣ diffBivar Q_m :=
    hDQ_mon.dvd_of_fraction_map_dvd_fraction_map hD_mon (hD_eq ▸ hGrat_q)
  set C_L : K →+* LaurentSeries K := HahnSeries.C
  have hp_L : p_rat.map ι_L = ∏ L ∈ S₁, (X - C L) := by
    rw [Polynomial.map_map, hcomp_ι, map_aeval_diffBivar]
    refine eq_prod_X_sub_C_of_monic S₁ ?_ ?_ fun L hL ↦ ?_
    · rw [sub_eq_add_neg, ← C_neg]
      exact (hP_mon.map C_L).add_of_left
        (degree_lt_degree (by rw [natDegree_C, hP_mon.natDegree_map C_L, hP_deg]; positivity))
    · rw [sub_eq_add_neg, ← C_neg, natDegree_add_C, hP_mon.natDegree_map C_L, hP_deg, hS₁_card]
    · rw [IsRoot.def, eval_sub, eval_map_HahnSeries_C, eval_C, hS₁_ev L hL, sub_self]
  have hq_L : q_rat.map ι_L = ∏ L ∈ S₂, (X - C L) := by
    rw [Polynomial.map_map, hcomp_ι, map_aeval_diffBivar]
    refine eq_prod_X_sub_C_of_monic S₂ ?_ ?_ fun L hL ↦ ?_
    · rw [sub_eq_add_neg, ← C_neg]
      exact (hQ_mon.map C_L).add_of_left
        (degree_lt_degree (by rw [natDegree_C, hQ_mon.natDegree_map C_L, hQ_deg]; positivity))
    · rw [sub_eq_add_neg, ← C_neg, natDegree_add_C, hQ_mon.natDegree_map C_L, hQ_deg, hS₂_card]
    · rw [IsRoot.def, eval_sub, eval_map_HahnSeries_C, eval_C, hS₂_ev L hL, sub_self]
  set T := S₁ ∩ S₂
  have hD_L : D.map (Polynomial.aeval (R := K) χ).toRingHom = ∏ L ∈ T, (X - C L) := by
    calc D.map (Polynomial.aeval (R := K) χ).toRingHom
        = (D.map ι_rat).map ι_L := by rw [Polynomial.map_map, hcomp_ι]
      _ = (monicGcd p_rat q_rat).map ι_L := by rw [hD_eq]
      _ = monicGcd (p_rat.map ι_L) (q_rat.map ι_L) := monicGcd_map ι_L hp_rat_mon.ne_zero
      _ = ∏ L ∈ T, (X - C L) := by rw [hp_L, hq_L, monicGcd_prod_X_sub_C]
  have hD_deg : D.natDegree = g := by
    have hd := congr_arg natDegree hD_L
    rw [hD_mon.natDegree_map (Polynomial.aeval (R := K) χ).toRingHom,
      natDegree_prod_X_sub_C, hinter_card] at hd
    exact hd
  have hcoeff_const : ∀ i : ℕ, 1 ≤ i → i < g → (D.coeff i).natDegree = 0 := by
    intro i hi1 hig
    have hv : vanishesAbove (((g - i : ℕ) : ℤ) * k₀) (Bottcher.evalAtInf (D.coeff i) χ) := by
      have hc := congr_arg (fun M : (LaurentSeries K)[X] ↦ M.coeff i) hD_L
      rw [coeff_map] at hc
      change (Polynomial.aeval (R := K) χ) (D.coeff i) = _ at hc
      rw [Bottcher.evalAtInf_def, hc, ← hinter_card]
      refine vanishesAbove_coeff_prod_X_sub_C T (fun L hL n hn ↦ ?_) i (by omega)
      exact Bottcher.coeffAtInf_eq_zero_of_degAtInf_lt ((hinter_deg L hL).trans_lt hn)
    have hdeg_lt : (D.coeff i).natDegree < g := by
      by_cases h0 : D.coeff i = 0
      · rw [h0, natDegree_zero]; omega
      · by_contra! hge
        have htop_ne : Bottcher.coeffAtInf (Bottcher.evalAtInf (D.coeff i) χ)
            ((D.coeff i).natDegree * Bottcher.degAtInf χ) ≠ 0 := by
          rw [Bottcher.coeffAtInf_evalAtInf_top _ hχ_pos, hχ_deg, hχ_top, one_pow, mul_one]
          exact leadingCoeff_ne_zero.mpr h0
        have hgt : ((g - i : ℕ) : ℤ) * k₀ < (D.coeff i).natDegree * Bottcher.degAtInf χ := by
          rw [hχ_deg]; exact mul_lt_mul_of_pos_right (by omega) (by positivity)
        exact htop_ne (hv _ hgt)
    by_contra hd_ne
    have hd_pos : 1 ≤ (D.coeff i).natDegree := Nat.pos_of_ne_zero hd_ne
    have hc_ne : D.coeff i ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
    have hall : ∀ ξ ∈ rootsUnityFinset K g, ξ ^ (D.coeff i).natDegree = 1 := by
      intro ξ hξ
      obtain ⟨ρ, hρ0, hρ_top, hρ_map⟩ := hsym ξ hξ
      set φ_ρ : LaurentSeries K →+* LaurentSeries K := (Bottcher.rescaleAtInfAlgHom hρ0).toRingHom
      have hρ_inj : Function.Injective (Bottcher.rescaleAtInf ρ) := fun L₁ L₂ h ↦ by
        have := congr_arg (Bottcher.rescaleAtInf ρ⁻¹) h
        simpa [Bottcher.rescaleAtInf_comp, mul_inv_cancel₀ hρ0] using this
      have hsurj : ∀ L ∈ T, ∃ L', ∃ (_ : L' ∈ T), Bottcher.rescaleAtInf ρ L' = L := by
        have hcard_img : (T.image (Bottcher.rescaleAtInf ρ)).card = T.card :=
          Finset.card_image_of_injective T hρ_inj
        have hsub_img : T.image (Bottcher.rescaleAtInf ρ) ⊆ T := by
          intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hρ_map x hx
        have heq_img := Finset.eq_of_subset_of_card_le hsub_img hcard_img.ge
        intro L hL; rw [← heq_img] at hL
        obtain ⟨L', hL', rfl⟩ := Finset.mem_image.mp hL; exact ⟨L', hL', rfl⟩
      have hprod_inv : (∏ L ∈ T, (X - C L : (LaurentSeries K)[X])).map φ_ρ =
          ∏ L ∈ T, (X - C L) := by
        rw [Polynomial.map_prod]
        refine Finset.prod_bij (fun L _ ↦ Bottcher.rescaleAtInf ρ L) hρ_map
          (fun _ _ _ _ h ↦ hρ_inj h) hsurj fun L _ ↦ ?_
        rw [Polynomial.map_sub, map_X, Polynomial.map_C]
        change X - C (Bottcher.rescaleAtInfAlgHom hρ0 L) = X - C (Bottcher.rescaleAtInf ρ L)
        rw [Bottcher.rescaleAtInfAlgHom_apply]
      have hmap_D : (D.map (Polynomial.aeval (R := K) χ).toRingHom).map φ_ρ =
          D.map (Polynomial.aeval (R := K) (Bottcher.rescaleAtInf ρ χ)).toRingHom := by
        rw [Polynomial.map_map]; congr 1
        refine RingHom.ext fun s ↦ ?_
        change Bottcher.rescaleAtInfAlgHom hρ0 (Polynomial.aeval χ s) =
          Polynomial.aeval (Bottcher.rescaleAtInf ρ χ) s
        rw [Bottcher.rescaleAtInfAlgHom_apply, ← Bottcher.evalAtInf_def, ← Bottcher.evalAtInf_def]
        exact Bottcher.rescaleAtInf_evalAtInf hρ0 s χ
      have hcoeff_eq : Bottcher.evalAtInf (D.coeff i) (Bottcher.rescaleAtInf ρ χ) =
          Bottcher.evalAtInf (D.coeff i) χ := by
        have h1 : (D.map (Polynomial.aeval (R := K) (Bottcher.rescaleAtInf ρ χ)).toRingHom) =
            D.map (Polynomial.aeval (R := K) χ).toRingHom := by
          rw [← hmap_D, hD_L, hprod_inv]
        have hc := congr_arg (fun M : (LaurentSeries K)[X] ↦ M.coeff i) h1
        rw [coeff_map, coeff_map] at hc
        simpa [Bottcher.evalAtInf_def] using hc
      have hdeg_ρχ : Bottcher.degAtInf (Bottcher.rescaleAtInf ρ χ) = k₀ := by
        rw [Bottcher.degAtInf_rescaleAtInf hρ0, hχ_deg]
      have hpos_ρχ : 0 < Bottcher.degAtInf (Bottcher.rescaleAtInf ρ χ) := by
        rw [hdeg_ρχ]; positivity
      have htop_eq := congr_arg (fun M ↦ Bottcher.coeffAtInf M ((D.coeff i).natDegree * k₀))
        hcoeff_eq
      have h1 := Bottcher.coeffAtInf_evalAtInf_top (D.coeff i) hpos_ρχ
      have h2 := Bottcher.coeffAtInf_evalAtInf_top (D.coeff i) hχ_pos
      rw [hdeg_ρχ, hρ_top] at h1
      rw [hχ_deg, hχ_top, one_pow, mul_one] at h2
      rw [h1, h2] at htop_eq
      exact mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hc_ne)
        (by simpa using htop_eq)
    have := Nat.le_of_dvd hd_pos (dvd_of_forall_rootsUnity_pow_eq_one hg hall)
    omega
  let R : K[X] := X ^ g + ∑ i ∈ Finset.Ico 1 g, Polynomial.C ((D.coeff i).coeff 0) * X ^ i
  have hR_deg : R.natDegree = g := by
    dsimp [R]
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · refine (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_sum_le_of_forall_le _ _
        fun i hi ↦ ?_))
      have := (Finset.mem_Ico.mp hi).2
      exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    · rw [coeff_add, coeff_X_pow_self, finsetSum_coeff, Finset.sum_eq_zero fun i hi ↦ ?_, add_zero]
      · exact one_ne_zero
      · have := (Finset.mem_Ico.mp hi).2
        rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ by omega]
  have hR_mon : R.Monic := by
    rw [Monic, leadingCoeff, hR_deg]
    dsimp only [R]
    rw [coeff_add, coeff_X_pow_self, finsetSum_coeff, Finset.sum_eq_zero fun i hi ↦ ?_, add_zero]
    have := (Finset.mem_Ico.mp hi).2
    rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ by omega]
  have hD_form : D = R.map Polynomial.C + Polynomial.C (D.coeff 0) := by
    refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun i ↦ ?_)
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [coeff_add, coeff_map, coeff_C_zero]
      have hR0 : R.coeff 0 = 0 := by
        dsimp only [R]
        rw [coeff_add, coeff_X_pow, ite_eq_right_iff.mpr (by omega), zero_add, finsetSum_coeff]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have := (Finset.mem_Ico.mp hj).1
        rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr (by omega)]
      rw [hR0, C_0, zero_add]
    · rw [coeff_add, coeff_C_of_ne_zero hi0, add_zero, coeff_map]
      rcases lt_trichotomy i g with hlt | heq | hgt
      · have hc0 := eq_C_of_natDegree_eq_zero (hcoeff_const i (by omega) hlt)
        have hRi : R.coeff i = (D.coeff i).coeff 0 := by
          dsimp only [R]
          rw [coeff_add, coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne, zero_add,
            finsetSum_coeff, Finset.sum_eq_single i]
          · simp
          · intro j _ hji; rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hji.symm]
          · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨by omega, hlt⟩) hnot
        rw [hRi, ← hc0]
      · subst i
        have hDg : D.coeff g = 1 := by rw [← hD_deg, ← leadingCoeff, hD_mon.leadingCoeff]
        have hRg : R.coeff g = 1 := by rw [← hR_deg, ← leadingCoeff, hR_mon.leadingCoeff]
        rw [hDg, hRg, C_1]
      · rw [coeff_eq_zero_of_natDegree_lt (hD_deg ▸ hgt),
          coeff_eq_zero_of_natDegree_lt (hR_deg ▸ hgt), C_0]
  have hD_eval_X : D.eval X = 0 := by
    apply Bottcher.evalAtInf_injective hχ_pos
    dsimp only
    rw [Bottcher.evalAtInf_def, Bottcher.evalAtInf_def, map_zero]
    have hev := congr_arg (fun M : (LaurentSeries K)[X] ↦ M.eval χ) hD_L
    have hlhs : (D.map (Polynomial.aeval (R := K) χ).toRingHom).eval χ =
        Polynomial.aeval χ (D.eval X) := by
      rw [eval_map, eval_eq_sum_range, eval₂_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow, aeval_X]
      rfl
    have hrhs : (∏ L ∈ T, (X - C L : (LaurentSeries K)[X])).eval χ = 0 := by
      rw [eval_prod]
      exact Finset.prod_eq_zero hχ_mem (by simp)
    exact hlhs.symm.trans (hev.trans hrhs)
  have hD_eq_diffR : D = diffBivar R := by
    have hevR : (R.map Polynomial.C : (K[X])[X]).eval X = R := by
      rw [eval_map]; exact eval₂_C_X
    rw [hD_form, eval_add, hevR, eval_C] at hD_eval_X
    have hc0 : D.coeff 0 = -R := eq_neg_of_add_eq_zero_right hD_eval_X
    rw [hD_form, hc0, map_neg, ← sub_eq_add_neg, diffBivar]
  have hR_ev_iff : ∀ W : LaurentSeries K,
      Bottcher.evalAtInf R W = Bottcher.evalAtInf R χ ↔ W ∈ T := by
    intro W
    have hev := congr_arg (fun M : (LaurentSeries K)[X] ↦ M.eval W) hD_L
    rw [hD_eq_diffR, map_aeval_diffBivar, eval_sub, eval_map_HahnSeries_C, eval_C,
      eval_prod] at hev
    rw [← sub_eq_zero, hev, Finset.prod_eq_zero_iff]
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero]
    exact ⟨fun ⟨L, hL, hWL⟩ ↦ hWL ▸ hL, fun hW ↦ ⟨W, hW, rfl⟩⟩
  have hdecomp : ∀ (B_deg : ℕ) (S : K[X]), S.natDegree ≤ B_deg → diffBivar R ∣ diffBivar S →
      ∃ S₁ : K[X], S = S₁.comp R := by
    intro B_deg
    induction B_deg using Nat.strong_induction_on with
    | ind B_deg ih =>
      intro S hS_le hdvdS
      rcases eq_or_ne S 0 with rfl | hS0
      · exact ⟨0, by simp⟩
      rcases eq_or_ne S.natDegree 0 with hdeg0 | hdeg_pos
      · refine ⟨C (S.coeff 0), ?_⟩
        conv_lhs => rw [eq_C_of_natDegree_eq_zero hdeg0]
        rw [C_comp]
      have hdvd_deg : g ∣ S.natDegree := by
        refine dvd_of_forall_rootsUnity_pow_eq_one (K := K) hg fun ξ hξ ↦ ?_
        obtain ⟨ρ, hρ0, hρ_top, hρ_map⟩ := hsym ξ hξ
        have hmem_ρχ : Bottcher.rescaleAtInf ρ χ ∈ T := hρ_map χ hχ_mem
        rcases hdvdS with ⟨U, hSU⟩
        have hmapU := congr_arg
          (fun M : (K[X])[X] ↦ (M.map (Polynomial.aeval (R := K) χ).toRingHom).eval
            (Bottcher.rescaleAtInf ρ χ)) hSU
        rw [Polynomial.map_mul, eval_mul, ← hD_eq_diffR, hD_L, eval_prod,
          Finset.prod_eq_zero hmem_ρχ (by simp), zero_mul, map_aeval_diffBivar, eval_sub,
          eval_map_HahnSeries_C, eval_C, sub_eq_zero] at hmapU
        have hdeg_ρχ : Bottcher.degAtInf (Bottcher.rescaleAtInf ρ χ) = k₀ := by
          rw [Bottcher.degAtInf_rescaleAtInf hρ0, hχ_deg]
        have hpos_ρχ : 0 < Bottcher.degAtInf (Bottcher.rescaleAtInf ρ χ) := by
          rw [hdeg_ρχ]; positivity
        have htop_eq := congr_arg (fun M ↦ Bottcher.coeffAtInf M (S.natDegree * k₀)) hmapU
        have h1 := Bottcher.coeffAtInf_evalAtInf_top S hpos_ρχ
        have h2 := Bottcher.coeffAtInf_evalAtInf_top S hχ_pos
        rw [hdeg_ρχ, hρ_top] at h1
        rw [hχ_deg, hχ_top, one_pow, mul_one] at h2
        rw [h1, h2] at htop_eq
        exact mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hS0) (by simpa using htop_eq)
      rcases hdvd_deg with ⟨r, hr_eq⟩
      have hr_pos : 1 ≤ r := by
        rcases eq_or_ne r 0 with rfl | hr0
        · rw [mul_zero] at hr_eq; exact absurd hr_eq hdeg_pos
        · omega
      let S' : K[X] := S - C S.leadingCoeff * R ^ r
      have hRr_deg : (R ^ r).natDegree = S.natDegree := by
        rw [natDegree_pow, hR_deg, hr_eq, mul_comm]
      have hRr_mon : (R ^ r).Monic := hR_mon.pow r
      have hS'_lt : S'.natDegree < B_deg := by
        have hle_max : S'.natDegree ≤ S.natDegree := by
          dsimp [S']
          exact (natDegree_sub_le _ _).trans (max_le le_rfl
            ((natDegree_C_mul_le _ _).trans hRr_deg.le))
        rcases eq_or_ne S' 0 with hS'0 | hS'0
        · rw [hS'0, natDegree_zero]; omega
        · refine lt_of_lt_of_le (lt_of_le_of_ne hle_max fun heq ↦ ?_) hS_le
          have hlc0 : S'.coeff S.natDegree ≠ 0 := by
            rw [← heq]; exact leadingCoeff_ne_zero.mpr hS'0
          dsimp only [S'] at hlc0
          rw [coeff_sub, coeff_natDegree, coeff_C_mul, ← hRr_deg, coeff_natDegree,
            hRr_mon.leadingCoeff, mul_one, sub_self] at hlc0
          exact hlc0 rfl
      have hdvd_Rr : diffBivar R ∣ diffBivar (C S.leadingCoeff * R ^ r) := by
        have hlin : diffBivar (C S.leadingCoeff * R ^ r) =
            Polynomial.C (C S.leadingCoeff) *
              ((R.map Polynomial.C) ^ r - (Polynomial.C R) ^ r) := by
          simp only [diffBivar, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
            map_mul, map_pow]
          ring
        rw [hlin, diffBivar]
        exact (sub_dvd_pow_sub_pow (R.map Polynomial.C) (Polynomial.C R) r).mul_left _
      have hdvd_S' : diffBivar R ∣ diffBivar S' := by
        have hsub : diffBivar S' = diffBivar S - diffBivar (C S.leadingCoeff * R ^ r) := by
          simp only [S', diffBivar, Polynomial.map_sub, map_sub]; ring
        rw [hsub]
        exact dvd_sub hdvdS hdvd_Rr
      obtain ⟨S₁', hS₁'⟩ := ih S'.natDegree hS'_lt S' le_rfl hdvd_S'
      refine ⟨C S.leadingCoeff * X ^ r + S₁', ?_⟩
      rw [add_comp, mul_comp, C_comp, pow_comp, X_comp, ← hS₁']
      dsimp [S']; ring
  obtain ⟨P₁, hP₁_eq⟩ := hdecomp P.natDegree P le_rfl (hD_eq_diffR ▸ hD_dvd_P)
  obtain ⟨Q₁, hQ₁_eq⟩ := hdecomp Q_m.natDegree Q_m le_rfl (hD_eq_diffR ▸ hD_dvd_Q)
  have hP₁_deg : P₁.natDegree = m := by
    have := congr_arg natDegree hP₁_eq
    rw [hP_deg, natDegree_comp, hR_deg] at this
    exact Nat.eq_of_mul_eq_mul_left hg (by linarith)
  have hQ₁_deg : Q₁.natDegree = n := by
    have := congr_arg natDegree hQ₁_eq
    rw [hQ_deg, natDegree_comp, hR_deg] at this
    exact Nat.eq_of_mul_eq_mul_left hg (by linarith)
  have hP₁_mon : P₁.Monic := by
    have hlc := congr_arg leadingCoeff hP₁_eq
    rwa [hP_mon.leadingCoeff, leadingCoeff_comp (by rw [hR_deg]; omega), hR_mon.leadingCoeff,
      one_pow, mul_one, eq_comm] at hlc
  have hQ₁_mon : Q₁.Monic := by
    have hlc := congr_arg leadingCoeff hQ₁_eq
    rwa [hQ_mon.leadingCoeff, leadingCoeff_comp (by rw [hR_deg]; omega), hR_mon.leadingCoeff,
      one_pow, mul_one, eq_comm] at hlc
  exact ⟨R, P₁, Q₁, hR_mon, hR_deg, hP₁_mon, hP₁_deg, hQ₁_mon, hQ₁_deg, hP₁_eq, hQ₁_eq,
    hR_ev_iff⟩

/-- **Two-Stage Böttcher GCD Reduction and Rational Inverse**: if $F \in K[X]$ is monic of degree
$d \ge 2$ and $Q \in K[X]$ of degree $e \ge 2$ commutes with $F$, then for any $u, v \ge 1$,
setting $g := \gcd(d^u, e^v)$, $m := d^u / g$, and $n := e^v / g$, there exist polynomials
$R, R_2, A_1, B_1, A_2, B_2 \in K[X]$ and $P_1, P_2 \in \mathrm{MvPolynomial}\,(\mathrm{Fin}\,2)\,K$
such that $R, R_2$ are monic of degree $g$, $\deg A_1 = \deg A_2 = m$, $\deg B_1 = \deg B_2 = n$,
$F^{[u]} = A_1 \circ R$, $Q^{[v]} = B_1 \circ R$, $R \circ B_1 = B_2 \circ R_2$,
$A_1 \circ B_2 = B_1 \circ A_2$, $P_2(B_2, A_2) \ne 0$, and $X \cdot P_2(B_2, A_2) = P_1(B_2, A_2)$.
-/
theorem exists_coprime_intertwiner_with_rat_inv {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {F Q : K[X]} (hF : 2 ≤ F.natDegree) (hF_mon : F.Monic) (hQ : 2 ≤ Q.natDegree)
    (hcomm : F.comp Q = Q.comp F) {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    let g := Nat.gcd (F.natDegree ^ u) (Q.natDegree ^ v)
    let m := F.natDegree ^ u / g
    let n := Q.natDegree ^ v / g
    ∃ (R R₂ A₁ B₁ A₂ B₂ : K[X]) (P₁ P₂ : MvPolynomial (Fin 2) K),
      R.Monic ∧ R.natDegree = g ∧ R₂.Monic ∧ R₂.natDegree = g ∧
      A₁.natDegree = m ∧ B₁.natDegree = n ∧ A₂.natDegree = m ∧ B₂.natDegree = n ∧
      F.polyIterate u = A₁.comp R ∧ Q.polyIterate v = B₁.comp R ∧
      R.comp B₁ = B₂.comp R₂ ∧ A₁.comp B₂ = B₁.comp A₂ ∧
      MvPolynomial.aeval ![B₂, A₂] P₂ ≠ 0 ∧
      X * MvPolynomial.aeval ![B₂, A₂] P₂ = MvPolynomial.aeval ![B₂, A₂] P₁ := by
  classical
  set d := F.natDegree
  set e := Q.natDegree
  set M := d ^ u
  set N := e ^ v
  set g := Nat.gcd M N
  set m := M / g
  set n := N / g
  have hM2 : 2 ≤ M := le_trans hF (Nat.le_self_pow (by omega) _)
  have hN2 : 2 ≤ N := le_trans hQ (Nat.le_self_pow (by omega) _)
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left N (by omega)
  have hgm : g * m = M := Nat.mul_div_cancel' (Nat.gcd_dvd_left M N)
  have hgn : g * n = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right M N)
  have hm_pos : 1 ≤ m := by nlinarith
  have hn_pos : 1 ≤ n := by nlinarith
  have hcop_mn : Nat.Coprime m n := Nat.coprime_div_gcd_div_gcd hg_pos
  set ψ := Bottcher.monicConj F hF
  have hψF : Bottcher.IsLocalConj F ψ := Bottcher.isLocalConj_monicConj hF hF_mon
  have hψ_deg : Bottcher.degAtInf ψ = 1 := hψF.degAtInf_eq_one
  have hψ_top : Bottcher.coeffAtInf ψ 1 = 1 := Bottcher.coeffAtInf_monicConj_one hF
  set A : K[X] := F.polyIterate u
  set B : K[X] := Q.polyIterate v
  have hA_deg : A.natDegree = M := natDegree_polyIterate F u
  have hB_deg : B.natDegree = N := natDegree_polyIterate Q v
  have hA_mon : A.Monic := by
    rw [Monic, leadingCoeff_polyIterate, hF_mon.leadingCoeff]; simp
  have hAB_comm : A.comp B = B.comp A :=
    polyIterate_comp_comm (polyIterate_comp_comm hcomm.symm v).symm u
  have hψA : Bottcher.IsLocalConj A ψ := hψF.polyIterate hu
  have hA_ev : Bottcher.evalAtInf A ψ = Bottcher.substPow 1 M ψ := by
    rw [Bottcher.substPow_one_left, ← hA_deg, hψA.expandAtInf_eq]
  have hB_comm1 : (F.polyIterate 1).comp B = B.comp (F.polyIterate 1) := by
    rw [polyIterate_one]; exact (polyIterate_comp_comm hcomm.symm v).symm
  obtain ⟨hζ_pow, hB_ev⟩ := Bottcher.evalAtInf_eq_substPow_of_comm hF hF_mon
    (by rw [hB_deg]; omega) le_rfl hB_comm1
  set ζ := B.leadingCoeff
  have hB0 : B ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hB_deg]; omega)
  have hζ0 : ζ ≠ 0 := leadingCoeff_ne_zero.mpr hB0
  rw [hB_deg] at hB_ev
  set B_mon : K[X] := C ζ⁻¹ * B
  have hB_mon_mon : B_mon.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hζ0]
  have hB_mon_deg : B_mon.natDegree = N := by
    rw [natDegree_C_mul (inv_ne_zero hζ0), hB_deg]
  -- Pass 1: factor out R of degree g from (A, B_mon)
  let S₁ : Finset (LaurentSeries K) :=
    (rootsUnityFinset K M).image fun ω ↦ Bottcher.rescaleAtInf ω ψ
  let S₂ : Finset (LaurentSeries K) :=
    (rootsUnityFinset K N).image fun η ↦ Bottcher.rescaleAtInf η ψ
  have hinj_ψ : Function.Injective fun c : K ↦ Bottcher.rescaleAtInf c ψ := fun c₁ c₂ h ↦ by
    have hc := congr_arg (fun L ↦ Bottcher.coeffAtInf L 1) h
    simpa [hψ_top] using hc
  have hS₁_card : S₁.card = g * m := by
    rw [Finset.card_image_of_injective _ hinj_ψ, card_rootsUnityFinset (by omega), hgm]
  have hS₂_card : S₂.card = g * n := by
    rw [Finset.card_image_of_injective _ hinj_ψ, card_rootsUnityFinset (by omega), hgn]
  have hrescale_substPow : ∀ (η c : K) (k : ℕ) (L : LaurentSeries K),
      Bottcher.rescaleAtInf η (Bottcher.substPow c k L) =
        Bottcher.substPow (c * η ^ k) k L := fun η c k L ↦ by
    have := Bottcher.substPow_comp c η k 1 L
    simpa [Bottcher.substPow_def] using this
  have hsubstPow_rescale_pow : ∀ (c τ : K) (k : ℕ) (L : LaurentSeries K),
      Bottcher.substPow c k (Bottcher.rescaleAtInf (τ ^ k) L) =
        Bottcher.rescaleAtInf τ (Bottcher.substPow c k L) := fun c τ k L ↦ by
    have h1 := Bottcher.substPow_comp (τ ^ k) c 1 k L
    have h2 := Bottcher.substPow_comp c τ k 1 L
    simp only [Bottcher.substPow_def, Bottcher.expandAtInf_one, pow_one, mul_one,
      one_mul] at h1 h2
    rw [mul_comm] at h1
    rw [Bottcher.substPow_def, Bottcher.substPow_def]
    exact h1.trans h2.symm
  have hS₁_ev : ∀ L ∈ S₁, Bottcher.evalAtInf A L = Bottcher.evalAtInf A ψ := by
    intro L hL; obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hL
    have hω0 := ne_zero_of_mem_rootsUnityFinset (by omega) hω
    have hωM := (mem_rootsUnityFinset (by omega)).mp hω
    rw [← Bottcher.rescaleAtInf_evalAtInf hω0, hA_ev, hrescale_substPow, hωM, mul_one]
  have hS₂_ev : ∀ L ∈ S₂, Bottcher.evalAtInf B_mon L = Bottcher.evalAtInf B_mon ψ := by
    intro L hL; obtain ⟨η, hη, rfl⟩ := Finset.mem_image.mp hL
    have hη0 := ne_zero_of_mem_rootsUnityFinset (by omega) hη
    have hηN := (mem_rootsUnityFinset (by omega)).mp hη
    have hBev_η : Bottcher.evalAtInf B (Bottcher.rescaleAtInf η ψ) = Bottcher.evalAtInf B ψ := by
      rw [← Bottcher.rescaleAtInf_evalAtInf hη0, hB_ev, hrescale_substPow, hηN, mul_one]
    simp only [B_mon, Bottcher.evalAtInf_mul, Bottcher.evalAtInf_C, hBev_η]
  have hinter_eq1 : S₁ ∩ S₂ =
      (rootsUnityFinset K g).image fun ξ ↦ Bottcher.rescaleAtInf ξ ψ := by
    ext L; simp only [S₁, S₂, Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨⟨ω, hω, rfl⟩, ⟨η, hη, hη_eq⟩⟩
      have hωη : ω = η := hinj_ψ hη_eq.symm
      subst hωη
      refine ⟨ω, (mem_rootsUnityFinset hg_pos).mpr
        (pow_eq_one_iff_of_gcd ((mem_rootsUnityFinset (by omega)).mp hω)
          ((mem_rootsUnityFinset (by omega)).mp hη)), rfl⟩
    · rintro ⟨ξ, hξ, rfl⟩
      have hξg := (mem_rootsUnityFinset hg_pos).mp hξ
      exact ⟨⟨ξ, (mem_rootsUnityFinset (by omega)).mpr (by rw [← hgm, pow_mul, hξg, one_pow]), rfl⟩,
        ⟨ξ, (mem_rootsUnityFinset (by omega)).mpr (by rw [← hgn, pow_mul, hξg, one_pow]), rfl⟩⟩
  have hψ_mem1 : ψ ∈ S₁ ∩ S₂ := by
    rw [hinter_eq1, Finset.mem_image]
    exact ⟨1, (mem_rootsUnityFinset hg_pos).mpr (one_pow g), Bottcher.rescaleAtInf_one ψ⟩
  have hinter_card1 : (S₁ ∩ S₂).card = g := by
    rw [hinter_eq1, Finset.card_image_of_injective _ hinj_ψ, card_rootsUnityFinset hg_pos]
  have hinter_deg1 : ∀ L ∈ S₁ ∩ S₂, Bottcher.degAtInf L ≤ (1 : ℕ) := by
    intro L hL; rw [hinter_eq1] at hL; obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_image.mp hL
    rw [Bottcher.degAtInf_rescaleAtInf (ne_zero_of_mem_rootsUnityFinset hg_pos hξ), hψ_deg]
    norm_num
  have hsym1 : ∀ ξ ∈ rootsUnityFinset K g, ∃ ρ : K, ρ ≠ 0 ∧
      Bottcher.coeffAtInf (Bottcher.rescaleAtInf ρ ψ) (1 : ℕ) = ξ ∧
      ∀ L ∈ S₁ ∩ S₂, Bottcher.rescaleAtInf ρ L ∈ S₁ ∩ S₂ := fun ξ hξ ↦ by
    have hξ0 := ne_zero_of_mem_rootsUnityFinset hg_pos hξ
    have hξg := (mem_rootsUnityFinset hg_pos).mp hξ
    refine ⟨ξ, hξ0, by simp [hψ_top], fun L hL ↦ ?_⟩
    rw [hinter_eq1] at hL ⊢
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hL
    have hωg := (mem_rootsUnityFinset hg_pos).mp hω
    exact Finset.mem_image.mpr ⟨ω * ξ,
      (mem_rootsUnityFinset hg_pos).mpr (by rw [mul_pow, hωg, hξg, one_mul]),
      (Bottcher.rescaleAtInf_comp ω ξ ψ).symm⟩
  obtain ⟨R, A₁, B₁_mon, hR_mon, hR_deg, hA₁_mon, hA₁_deg, hB₁m_mon, hB₁m_deg,
    hA_comp, hBm_comp, hR_ev_iff⟩ :=
    exists_common_right_comp_of_laurent_inter le_rfl hg_pos hm_pos hn_pos hψ_deg hψ_top
      hA_mon hB_mon_mon (hA_deg.trans hgm.symm) (hB_mon_deg.trans hgn.symm)
      hS₁_card hS₂_card hS₁_ev hS₂_ev hψ_mem1 hinter_card1 hinter_deg1 hsym1
  set B₁ : K[X] := C ζ * B₁_mon
  have hB₁_deg : B₁.natDegree = n := by rw [natDegree_C_mul hζ0, hB₁m_deg]
  have hB_comp : B = B₁.comp R := by
    have := congr_arg (C ζ * ·) hBm_comp
    dsimp [B_mon, B₁] at this ⊢
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hζ0, C_1, one_mul] at this
    rw [this, mul_comp, C_comp]
  have hR_resc_iff : ∀ {σ τ : K}, σ ≠ 0 → τ ≠ 0 →
      (Bottcher.evalAtInf R (Bottcher.rescaleAtInf σ ψ) =
        Bottcher.evalAtInf R (Bottcher.rescaleAtInf τ ψ) ↔ σ ^ g = τ ^ g) := by
    intro σ τ hσ0 hτ0
    have h1 : Bottcher.evalAtInf R (Bottcher.rescaleAtInf σ ψ) =
        Bottcher.evalAtInf R (Bottcher.rescaleAtInf τ ψ) ↔
        Bottcher.evalAtInf R (Bottcher.rescaleAtInf (σ * τ⁻¹) ψ) = Bottcher.evalAtInf R ψ := by
      constructor
      · intro h
        have hc := congr_arg (Bottcher.rescaleAtInf τ⁻¹) h
        rwa [Bottcher.rescaleAtInf_evalAtInf (inv_ne_zero hτ0),
          Bottcher.rescaleAtInf_evalAtInf (inv_ne_zero hτ0),
          Bottcher.rescaleAtInf_comp, Bottcher.rescaleAtInf_comp,
          mul_inv_cancel₀ hτ0, Bottcher.rescaleAtInf_one] at hc
      · intro h
        have hc := congr_arg (Bottcher.rescaleAtInf τ) h
        rwa [Bottcher.rescaleAtInf_evalAtInf hτ0, Bottcher.rescaleAtInf_evalAtInf hτ0,
          Bottcher.rescaleAtInf_comp, inv_mul_cancel_right₀ hτ0] at hc
    rw [h1, hR_ev_iff, hinter_eq1, Finset.mem_image]
    constructor
    · rintro ⟨ξ, hξ, heq⟩
      have hστ : σ * τ⁻¹ = ξ := hinj_ψ heq.symm
      have hξg := (mem_rootsUnityFinset hg_pos).mp hξ
      rw [← hστ, mul_pow, inv_pow, mul_inv_eq_one₀ (pow_ne_zero g hτ0)] at hξg
      exact hξg
    · intro hpow
      refine ⟨σ * τ⁻¹, (mem_rootsUnityFinset hg_pos).mpr ?_, rfl⟩
      rw [mul_pow, inv_pow, hpow, mul_inv_cancel₀ (pow_ne_zero g hτ0)]
  -- Pass 2: factor out R₂ of degree g from (R ∘ A₁, C (ζ^g)⁻¹ * (R ∘ B₁))
  set χ₂ : LaurentSeries K := Bottcher.evalAtInf R ψ
  have hψ_pos : 0 < Bottcher.degAtInf ψ := by rw [hψ_deg]; exact zero_lt_one
  have hχ₂_deg : Bottcher.degAtInf χ₂ = g := by
    rw [Bottcher.degAtInf_evalAtInf R hψ_pos, hψ_deg, mul_one, hR_deg]
  have hχ₂_top : Bottcher.coeffAtInf χ₂ g = 1 := by
    have h := Bottcher.coeffAtInf_evalAtInf_top R hψ_pos
    rwa [hψ_deg, mul_one, hR_deg, hR_mon.leadingCoeff, hψ_top, one_pow, mul_one] at h
  set A₁_t : K[X] := R.comp A₁
  set B₁_t : K[X] := R.comp B₁
  set B₁_tm : K[X] := C (ζ ^ g)⁻¹ * B₁_t
  have hA₁t_mon : A₁_t.Monic := hR_mon.comp hA₁_mon (by rw [hA₁_deg]; omega)
  have hA₁t_deg : A₁_t.natDegree = g * m := by rw [natDegree_comp, hR_deg, hA₁_deg]
  have hB₁t_lc : B₁_t.leadingCoeff = ζ ^ g := by
    dsimp [B₁_t, B₁]
    rw [leadingCoeff_comp (by rw [natDegree_C_mul hζ0, hB₁m_deg]; omega), hR_mon.leadingCoeff,
      one_mul, hR_deg, leadingCoeff_mul, leadingCoeff_C, hB₁m_mon.leadingCoeff, mul_one]
  have hB₁tm_mon : B₁_tm.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, hB₁t_lc, inv_mul_cancel₀ (pow_ne_zero g hζ0)]
  have hB₁tm_deg : B₁_tm.natDegree = g * n := by
    rw [natDegree_C_mul (inv_ne_zero (pow_ne_zero g hζ0)), natDegree_comp, hR_deg, hB₁_deg]
  let rootG (c : K) : K := Classical.choose (IsAlgClosed.exists_pow_nat_eq c hg_pos)
  have hrootG_pow : ∀ c : K, (rootG c) ^ g = c := fun c ↦
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq c hg_pos)
  have hrootG_ne : ∀ {c : K}, c ≠ 0 → rootG c ≠ 0 := fun {c} hc h0 ↦ by
    have := hrootG_pow c; rw [h0, zero_pow (by omega)] at this; exact hc this.symm
  have hinj_χ₂ : Set.InjOn (fun c : K ↦ Bottcher.evalAtInf R (Bottcher.rescaleAtInf (rootG c) ψ))
      {c : K | c ≠ 0} := fun c₁ hc₁ c₂ hc₂ heq ↦ by
    have := (hR_resc_iff (hrootG_ne hc₁) (hrootG_ne hc₂)).mp heq
    rwa [hrootG_pow, hrootG_pow] at this
  let S₁' : Finset (LaurentSeries K) :=
    (rootsUnityFinset K (g * g * m)).image fun σ ↦
      Bottcher.evalAtInf R (Bottcher.rescaleAtInf σ ψ)
  let S₂' : Finset (LaurentSeries K) :=
    (rootsUnityFinset K (g * g * n)).image fun τ ↦
      Bottcher.evalAtInf R (Bottcher.rescaleAtInf τ ψ)
  have himg_eq_rep : ∀ k : ℕ, 1 ≤ k →
      ((rootsUnityFinset K (g * k)).image fun σ ↦
        Bottcher.evalAtInf R (Bottcher.rescaleAtInf σ ψ)) =
      (rootsUnityFinset K k).image fun c ↦
        Bottcher.evalAtInf R (Bottcher.rescaleAtInf (rootG c) ψ) := fun k hk ↦ by
    ext L; simp only [Finset.mem_image]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      have hσ0 := ne_zero_of_mem_rootsUnityFinset (Nat.mul_pos hg_pos hk) hσ
      have hσgk := (mem_rootsUnityFinset (Nat.mul_pos hg_pos hk)).mp hσ
      have hc_mem : σ ^ g ∈ rootsUnityFinset K k :=
        (mem_rootsUnityFinset hk).mpr (by rwa [← pow_mul])
      refine ⟨σ ^ g, hc_mem, (hR_resc_iff (hrootG_ne (pow_ne_zero g hσ0)) hσ0).mpr ?_⟩
      rw [hrootG_pow]
    · rintro ⟨c, hc, rfl⟩
      have hc0 := ne_zero_of_mem_rootsUnityFinset hk hc
      have hck := (mem_rootsUnityFinset hk).mp hc
      refine ⟨rootG c, (mem_rootsUnityFinset (Nat.mul_pos hg_pos hk)).mpr ?_, rfl⟩
      rw [pow_mul, hrootG_pow, hck]
  have hS₁'_card : S₁'.card = g * m := by
    dsimp [S₁']
    rw [show g * g * m = g * (g * m) by ring, himg_eq_rep (g * m) (Nat.mul_pos hg_pos hm_pos),
      Finset.card_image_of_injOn (hinj_χ₂.mono fun c hc ↦
        ne_zero_of_mem_rootsUnityFinset (Nat.mul_pos hg_pos hm_pos) hc),
      card_rootsUnityFinset (Nat.mul_pos hg_pos hm_pos)]
  have hS₂'_card : S₂'.card = g * n := by
    dsimp [S₂']
    rw [show g * g * n = g * (g * n) by ring, himg_eq_rep (g * n) (Nat.mul_pos hg_pos hn_pos),
      Finset.card_image_of_injOn (hinj_χ₂.mono fun c hc ↦
        ne_zero_of_mem_rootsUnityFinset (Nat.mul_pos hg_pos hn_pos) hc),
      card_rootsUnityFinset (Nat.mul_pos hg_pos hn_pos)]
  have hgg_pos : 1 ≤ g * g := Nat.mul_pos hg_pos hg_pos
  have hggm_pos : 1 ≤ g * g * m := Nat.mul_pos hgg_pos hm_pos
  have hggn_pos : 1 ≤ g * g * n := Nat.mul_pos hgg_pos hn_pos
  have hS₁'_ev : ∀ L ∈ S₁', Bottcher.evalAtInf A₁_t L = Bottcher.evalAtInf A₁_t χ₂ := by
    intro L hL; obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hL
    have hσ0 := ne_zero_of_mem_rootsUnityFinset hggm_pos hσ
    have hσ_pow := (mem_rootsUnityFinset hggm_pos).mp hσ
    have hξ_mem : σ ^ M ∈ rootsUnityFinset K g := by
      rw [mem_rootsUnityFinset hg_pos, ← pow_mul, ← hgm]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hσ_pow
    have hR_ξ : Bottcher.evalAtInf R (Bottcher.rescaleAtInf (σ ^ M) ψ) = χ₂ := by
      rw [hR_ev_iff, hinter_eq1, Finset.mem_image]
      exact ⟨σ ^ M, hξ_mem, rfl⟩
    have hsub := congr_arg (Bottcher.substPow 1 M) hR_ξ
    rw [Bottcher.substPow_evalAtInf one_ne_zero (by omega),
      Bottcher.substPow_evalAtInf one_ne_zero (by omega), hsubstPow_rescale_pow] at hsub
    calc Bottcher.evalAtInf A₁_t (Bottcher.evalAtInf R (Bottcher.rescaleAtInf σ ψ))
        = Bottcher.evalAtInf R (Bottcher.evalAtInf A (Bottcher.rescaleAtInf σ ψ)) := by
          dsimp [A₁_t]; rw [← Bottcher.evalAtInf_comp, comp_assoc, ← hA_comp,
            Bottcher.evalAtInf_comp]
      _ = Bottcher.evalAtInf R (Bottcher.rescaleAtInf σ (Bottcher.substPow 1 M ψ)) := by
          rw [← Bottcher.rescaleAtInf_evalAtInf hσ0, hA_ev]
      _ = Bottcher.evalAtInf R (Bottcher.substPow 1 M ψ) := hsub
      _ = Bottcher.evalAtInf A₁_t χ₂ := by
          dsimp [A₁_t, χ₂]; rw [← hA_ev, ← Bottcher.evalAtInf_comp, hA_comp, ← comp_assoc,
            Bottcher.evalAtInf_comp]
  have hS₂'_ev : ∀ L ∈ S₂', Bottcher.evalAtInf B₁_tm L = Bottcher.evalAtInf B₁_tm χ₂ := by
    intro L hL; obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hL
    have hτ0 := ne_zero_of_mem_rootsUnityFinset hggn_pos hτ
    have hτ_pow := (mem_rootsUnityFinset hggn_pos).mp hτ
    have hξ_mem : τ ^ N ∈ rootsUnityFinset K g := by
      rw [mem_rootsUnityFinset hg_pos, ← pow_mul, ← hgn]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hτ_pow
    have hR_ξ : Bottcher.evalAtInf R (Bottcher.rescaleAtInf (τ ^ N) ψ) = χ₂ := by
      rw [hR_ev_iff, hinter_eq1, Finset.mem_image]
      exact ⟨τ ^ N, hξ_mem, rfl⟩
    have hsub := congr_arg (Bottcher.substPow ζ N) hR_ξ
    rw [Bottcher.substPow_evalAtInf hζ0 (by omega),
      Bottcher.substPow_evalAtInf hζ0 (by omega), hsubstPow_rescale_pow] at hsub
    have hB₁t_ev : Bottcher.evalAtInf B₁_t (Bottcher.evalAtInf R (Bottcher.rescaleAtInf τ ψ)) =
        Bottcher.evalAtInf B₁_t χ₂ := by
      calc Bottcher.evalAtInf B₁_t (Bottcher.evalAtInf R (Bottcher.rescaleAtInf τ ψ))
          = Bottcher.evalAtInf R (Bottcher.evalAtInf B (Bottcher.rescaleAtInf τ ψ)) := by
            dsimp [B₁_t]; rw [← Bottcher.evalAtInf_comp, comp_assoc, ← hB_comp,
              Bottcher.evalAtInf_comp]
        _ = Bottcher.evalAtInf R (Bottcher.rescaleAtInf τ (Bottcher.substPow ζ N ψ)) := by
            rw [← Bottcher.rescaleAtInf_evalAtInf hτ0, hB_ev]
        _ = Bottcher.evalAtInf R (Bottcher.substPow ζ N ψ) := hsub
        _ = Bottcher.evalAtInf B₁_t χ₂ := by
            dsimp [B₁_t, χ₂]; rw [← hB_ev, ← Bottcher.evalAtInf_comp, hB_comp, ← comp_assoc,
              Bottcher.evalAtInf_comp]
    simp only [B₁_tm, Bottcher.evalAtInf_mul, Bottcher.evalAtInf_C, hB₁t_ev]
  have hinter_eq2 : S₁' ∩ S₂' =
      (rootsUnityFinset K (g * g)).image fun σ ↦
        Bottcher.evalAtInf R (Bottcher.rescaleAtInf σ ψ) := by
    ext L; simp only [S₁', S₂', Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨⟨σ, hσ, rfl⟩, ⟨τ, hτ, hτ_eq⟩⟩
      have hσ0 := ne_zero_of_mem_rootsUnityFinset hggm_pos hσ
      have hτ0 := ne_zero_of_mem_rootsUnityFinset hggn_pos hτ
      have hστg : σ ^ g = τ ^ g := (hR_resc_iff hσ0 hτ0).mp hτ_eq.symm
      have h1 : (σ ^ g) ^ (g * m) = 1 := by
        rw [← pow_mul, ← mul_assoc]; exact (mem_rootsUnityFinset hggm_pos).mp hσ
      have h2 : (σ ^ g) ^ (g * n) = 1 := by
        rw [hστg, ← pow_mul, ← mul_assoc]; exact (mem_rootsUnityFinset hggn_pos).mp hτ
      have h3 := pow_eq_one_iff_of_gcd h1 h2
      rw [hgm, hgn, show Nat.gcd M N = g from rfl, ← pow_mul] at h3
      exact ⟨σ, (mem_rootsUnityFinset hgg_pos).mpr h3, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      have hσ_gg := (mem_rootsUnityFinset hgg_pos).mp hσ
      exact ⟨⟨σ, (mem_rootsUnityFinset hggm_pos).mpr
          (by rw [pow_mul, hσ_gg, one_pow]), rfl⟩,
        ⟨σ, (mem_rootsUnityFinset hggn_pos).mpr
          (by rw [pow_mul, hσ_gg, one_pow]), rfl⟩⟩
  have hχ₂_mem2 : χ₂ ∈ S₁' ∩ S₂' := by
    rw [hinter_eq2, Finset.mem_image]
    exact ⟨1, (mem_rootsUnityFinset hgg_pos).mpr (one_pow _), by simp [χ₂]⟩
  have hinter_card2 : (S₁' ∩ S₂').card = g := by
    rw [hinter_eq2, himg_eq_rep g hg_pos,
      Finset.card_image_of_injOn (hinj_χ₂.mono fun c hc ↦
        ne_zero_of_mem_rootsUnityFinset hg_pos hc),
      card_rootsUnityFinset hg_pos]
  have hinter_deg2 : ∀ L ∈ S₁' ∩ S₂', Bottcher.degAtInf L ≤ (g : ℕ) := by
    intro L hL; rw [hinter_eq2] at hL; obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hL
    have hσ0 := ne_zero_of_mem_rootsUnityFinset hgg_pos hσ
    rw [← Bottcher.rescaleAtInf_evalAtInf hσ0, Bottcher.degAtInf_rescaleAtInf hσ0, hχ₂_deg]
  have hsym2 : ∀ ξ ∈ rootsUnityFinset K g, ∃ ρ : K, ρ ≠ 0 ∧
      Bottcher.coeffAtInf (Bottcher.rescaleAtInf ρ χ₂) (g : ℕ) = ξ ∧
      ∀ L ∈ S₁' ∩ S₂', Bottcher.rescaleAtInf ρ L ∈ S₁' ∩ S₂' := fun ξ hξ ↦ by
    have hξ0 := ne_zero_of_mem_rootsUnityFinset hg_pos hξ
    have hξg := (mem_rootsUnityFinset hg_pos).mp hξ
    let ρ := rootG ξ
    have hρ0 : ρ ≠ 0 := hrootG_ne hξ0
    have hρg : ρ ^ g = ξ := hrootG_pow ξ
    refine ⟨ρ, hρ0, ?_, fun L hL ↦ ?_⟩
    · rw [Bottcher.coeffAtInf_rescaleAtInf, zpow_natCast, hρg, hχ₂_top, mul_one]
    · rw [hinter_eq2] at hL ⊢
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hL
      have hσ_gg := (mem_rootsUnityFinset hgg_pos).mp hσ
      rw [Bottcher.rescaleAtInf_evalAtInf hρ0, Bottcher.rescaleAtInf_comp]
      refine Finset.mem_image.mpr ⟨σ * ρ, (mem_rootsUnityFinset hgg_pos).mpr ?_, rfl⟩
      rw [mul_pow, hσ_gg, one_mul, pow_mul, hρg, hξg]
  obtain ⟨R₂, A₂, B₂_mon, hR₂_mon, hR₂_deg, hA₂_mon, hA₂_deg, hB₂m_mon, hB₂m_deg,
    hA₁t_comp, hB₁tm_comp, hR₂_ev_iff⟩ :=
    exists_common_right_comp_of_laurent_inter hg_pos hg_pos hm_pos hn_pos hχ₂_deg hχ₂_top
      hA₁t_mon hB₁tm_mon hA₁t_deg hB₁tm_deg hS₁'_card hS₂'_card hS₁'_ev hS₂'_ev
      hχ₂_mem2 hinter_card2 hinter_deg2 hsym2
  set B₂ : K[X] := C (ζ ^ g) * B₂_mon
  have hB₂_deg : B₂.natDegree = n := by rw [natDegree_C_mul (pow_ne_zero g hζ0), hB₂m_deg]
  have hB₁t_comp : B₁_t = B₂.comp R₂ := by
    have := congr_arg (C (ζ ^ g) * ·) hB₁tm_comp
    dsimp [B₁_tm, B₂] at this ⊢
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (pow_ne_zero g hζ0), C_1, one_mul] at this
    rw [this, mul_comp, C_comp]
  have hcancel_right : ∀ {U V W_p : K[X]}, 1 ≤ W_p.natDegree →
      U.comp W_p = V.comp W_p → U = V := fun {U V W_p} hW heq ↦ by
    have hWL : 0 < Bottcher.degAtInf (Bottcher.evalAtInf W_p ψ) := by
      rw [Bottcher.degAtInf_evalAtInf W_p hψ_pos, hψ_deg, mul_one]; positivity
    apply Bottcher.evalAtInf_injective hWL
    dsimp only; rw [← Bottcher.evalAtInf_comp, heq, Bottcher.evalAtInf_comp]
  have hA₁B₂_comm : A₁.comp B₂ = B₁.comp A₂ := by
    have h1 : (A₁.comp B₁_t).comp R = (B₁.comp A₁_t).comp R := by
      dsimp [A₁_t, B₁_t]
      calc (A₁.comp (R.comp B₁)).comp R = (A₁.comp R).comp (B₁.comp R) := by simp [comp_assoc]
        _ = A.comp B := by rw [← hA_comp, ← hB_comp]
        _ = B.comp A := hAB_comm
        _ = (B₁.comp R).comp (A₁.comp R) := by rw [← hA_comp, ← hB_comp]
        _ = (B₁.comp (R.comp A₁)).comp R := by simp [comp_assoc]
    have h2 : A₁.comp B₁_t = B₁.comp A₁_t := hcancel_right (by rw [hR_deg]; omega) h1
    rw [hB₁t_comp, hA₁t_comp, ← comp_assoc, ← comp_assoc] at h2
    exact hcancel_right (by rw [hR₂_deg]; omega) h2
  -- Pass 3: monicGcd of (diffBivar A₂, diffBivar B₂_mon) has degree 1, yielding rational inverse
  set χ₃ : LaurentSeries K := Bottcher.evalAtInf (R₂.comp R) ψ
  have hχ₃_pos : 0 < Bottcher.degAtInf χ₃ := by
    dsimp [χ₃]; rw [Bottcher.degAtInf_evalAtInf _ hψ_pos, natDegree_comp, hR₂_deg, hR_deg,
      hψ_deg, mul_one]; positivity
  let rootGG (c : K) : K :=
    Classical.choose (IsAlgClosed.exists_pow_nat_eq c hgg_pos)
  have hrootGG_pow : ∀ c : K, (rootGG c) ^ (g * g) = c := fun c ↦
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq c hgg_pos)
  have hrootGG_ne : ∀ {c : K}, c ≠ 0 → rootGG c ≠ 0 := fun {c} hc h0 ↦ by
    have := hrootGG_pow c; rw [h0, zero_pow (by omega)] at this; exact hc this.symm
  have hχ₃_resc_iff : ∀ {σ τ : K}, σ ≠ 0 → τ ≠ 0 →
      (Bottcher.evalAtInf (R₂.comp R) (Bottcher.rescaleAtInf σ ψ) =
        Bottcher.evalAtInf (R₂.comp R) (Bottcher.rescaleAtInf τ ψ) ↔
        σ ^ (g * g) = τ ^ (g * g)) := by
    intro σ τ hσ0 hτ0
    have h1 : Bottcher.evalAtInf (R₂.comp R) (Bottcher.rescaleAtInf σ ψ) =
        Bottcher.evalAtInf (R₂.comp R) (Bottcher.rescaleAtInf τ ψ) ↔
        Bottcher.evalAtInf R₂ (Bottcher.evalAtInf R (Bottcher.rescaleAtInf (σ * τ⁻¹) ψ)) =
          Bottcher.evalAtInf R₂ χ₂ := by
      rw [Bottcher.evalAtInf_comp, Bottcher.evalAtInf_comp]
      constructor
      · intro h
        have hc := congr_arg (Bottcher.rescaleAtInf τ⁻¹) h
        dsimp [χ₂]
        rwa [Bottcher.rescaleAtInf_evalAtInf (inv_ne_zero hτ0),
          Bottcher.rescaleAtInf_evalAtInf (inv_ne_zero hτ0),
          Bottcher.rescaleAtInf_evalAtInf (inv_ne_zero hτ0),
          Bottcher.rescaleAtInf_evalAtInf (inv_ne_zero hτ0),
          Bottcher.rescaleAtInf_comp, Bottcher.rescaleAtInf_comp,
          mul_inv_cancel₀ hτ0, Bottcher.rescaleAtInf_one] at hc
      · intro h
        have hc := congr_arg (Bottcher.rescaleAtInf τ) h
        dsimp [χ₂] at hc
        rwa [Bottcher.rescaleAtInf_evalAtInf hτ0, Bottcher.rescaleAtInf_evalAtInf hτ0,
          Bottcher.rescaleAtInf_evalAtInf hτ0, Bottcher.rescaleAtInf_evalAtInf hτ0,
          Bottcher.rescaleAtInf_comp, inv_mul_cancel_right₀ hτ0] at hc
    rw [h1, hR₂_ev_iff, hinter_eq2, Finset.mem_image]
    constructor
    · rintro ⟨ρ, hρ, heq⟩
      have hρ0 := ne_zero_of_mem_rootsUnityFinset hgg_pos hρ
      have hg_eq := (hR_resc_iff hρ0 (mul_ne_zero hσ0 (inv_ne_zero hτ0))).mp heq
      have hgg : (σ * τ⁻¹) ^ (g * g) = 1 := by
        rw [pow_mul, ← hg_eq, ← pow_mul]
        exact (mem_rootsUnityFinset hgg_pos).mp hρ
      rwa [mul_pow, inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ hτ0)] at hgg
    · intro hpow
      refine ⟨σ * τ⁻¹, (mem_rootsUnityFinset hgg_pos).mpr ?_, rfl⟩
      rw [mul_pow, inv_pow, hpow, mul_inv_cancel₀ (pow_ne_zero _ hτ0)]
  have hinj_χ₃ : Set.InjOn
      (fun c : K ↦ Bottcher.evalAtInf (R₂.comp R) (Bottcher.rescaleAtInf (rootGG c) ψ))
      {c : K | c ≠ 0} := fun c₁ hc₁ c₂ hc₂ heq ↦ by
    have := (hχ₃_resc_iff (hrootGG_ne hc₁) (hrootGG_ne hc₂)).mp heq
    rwa [hrootGG_pow, hrootGG_pow] at this
  let S₁'' : Finset (LaurentSeries K) :=
    (rootsUnityFinset K m).image fun α ↦
      Bottcher.evalAtInf (R₂.comp R) (Bottcher.rescaleAtInf (rootGG α) ψ)
  let S₂'' : Finset (LaurentSeries K) :=
    (rootsUnityFinset K n).image fun β ↦
      Bottcher.evalAtInf (R₂.comp R) (Bottcher.rescaleAtInf (rootGG β) ψ)
  have hS₁''_card : S₁''.card = m := by
    rw [Finset.card_image_of_injOn (hinj_χ₃.mono fun c hc ↦
      ne_zero_of_mem_rootsUnityFinset hm_pos hc), card_rootsUnityFinset hm_pos]
  have hS₂''_card : S₂''.card = n := by
    rw [Finset.card_image_of_injOn (hinj_χ₃.mono fun c hc ↦
      ne_zero_of_mem_rootsUnityFinset hn_pos hc), card_rootsUnityFinset hn_pos]
  have hS₁''_ev : ∀ L ∈ S₁'', Bottcher.evalAtInf A₂ L = Bottcher.evalAtInf A₂ χ₃ := by
    intro L hL; obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hL
    have hα0 := ne_zero_of_mem_rootsUnityFinset hm_pos hα
    have hαm := (mem_rootsUnityFinset hm_pos).mp hα
    have hσ_mem : rootGG α ∈ rootsUnityFinset K (g * g * m) := by
      rw [mem_rootsUnityFinset hggm_pos, pow_mul, hrootGG_pow, hαm]
    have hmem' : Bottcher.evalAtInf R (Bottcher.rescaleAtInf (rootGG α) ψ) ∈ S₁' :=
      Finset.mem_image.mpr ⟨rootGG α, hσ_mem, rfl⟩
    have hev := hS₁'_ev _ hmem'
    rwa [hA₁t_comp, Bottcher.evalAtInf_comp, Bottcher.evalAtInf_comp,
      ← Bottcher.evalAtInf_comp R₂ R, ← Bottcher.evalAtInf_comp R₂ R] at hev
  have hS₂''_ev : ∀ L ∈ S₂'', Bottcher.evalAtInf B₂_mon L = Bottcher.evalAtInf B₂_mon χ₃ := by
    intro L hL; obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hL
    have hβ0 := ne_zero_of_mem_rootsUnityFinset hn_pos hβ
    have hβn := (mem_rootsUnityFinset hn_pos).mp hβ
    have hτ_mem : rootGG β ∈ rootsUnityFinset K (g * g * n) := by
      rw [mem_rootsUnityFinset hggn_pos, pow_mul, hrootGG_pow, hβn]
    have hmem' : Bottcher.evalAtInf R (Bottcher.rescaleAtInf (rootGG β) ψ) ∈ S₂' :=
      Finset.mem_image.mpr ⟨rootGG β, hτ_mem, rfl⟩
    have hev := hS₂'_ev _ hmem'
    rwa [hB₁tm_comp, Bottcher.evalAtInf_comp, Bottcher.evalAtInf_comp,
      ← Bottcher.evalAtInf_comp R₂ R, ← Bottcher.evalAtInf_comp R₂ R] at hev
  have hinter_eq3 : S₁'' ∩ S₂'' = {χ₃} := by
    ext L; simp only [S₁'', S₂'', Finset.mem_inter, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨α, hα, rfl⟩, ⟨β, hβ, hβ_eq⟩⟩
      have hα0 := ne_zero_of_mem_rootsUnityFinset hm_pos hα
      have hβ0 := ne_zero_of_mem_rootsUnityFinset hn_pos hβ
      have hαβ : α = β := hinj_χ₃ hβ0 hα0 hβ_eq |>.symm
      subst hαβ
      have h1 := pow_eq_one_iff_of_gcd ((mem_rootsUnityFinset hm_pos).mp hα)
        ((mem_rootsUnityFinset hn_pos).mp hβ)
      rw [hcop_mn.gcd_eq_one, pow_one] at h1
      subst h1
      exact (hχ₃_resc_iff (hrootGG_ne one_ne_zero) one_ne_zero).mpr
        (by rw [hrootGG_pow, one_pow]) |>.trans (by simp [χ₃])
    · rintro rfl
      have h1_eq : Bottcher.evalAtInf (R₂.comp R) (Bottcher.rescaleAtInf (rootGG 1) ψ) = χ₃ :=
        ((hχ₃_resc_iff (hrootGG_ne one_ne_zero) one_ne_zero).mpr
          (by rw [hrootGG_pow, one_pow])).trans (by simp [χ₃])
      exact ⟨⟨1, (mem_rootsUnityFinset hm_pos).mpr (one_pow m), h1_eq⟩,
        ⟨1, (mem_rootsUnityFinset hn_pos).mpr (one_pow n), h1_eq⟩⟩
  -- Deduce monicGcd in (RatFunc K)[X] equals X - C (algebraMap X)
  set ι_rat : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
  set ι_L3 : RatFunc K →+* LaurentSeries K := ratToLaurent hχ₃_pos
  have hcomp_ι3 : ι_L3.comp ι_rat = (Polynomial.aeval (R := K) χ₃).toRingHom :=
    RingHom.ext fun p ↦ (ratToLaurent_algebraMap hχ₃_pos p).trans (Bottcher.evalAtInf_def p χ₃)
  obtain ⟨hDA₂_mon, _⟩ := diffBivar_monic hA₂_mon (hA₂_deg ▸ hm_pos)
  set p₃_rat : (RatFunc K)[X] := (diffBivar A₂).map ι_rat
  set q₃_rat : (RatFunc K)[X] := (diffBivar B₂_mon).map ι_rat
  have hp₃_mon : p₃_rat.Monic := hDA₂_mon.map ι_rat
  set C_L : K →+* LaurentSeries K := HahnSeries.C
  have hp₃_L : p₃_rat.map ι_L3 = ∏ L ∈ S₁'', (X - C L) := by
    rw [Polynomial.map_map, hcomp_ι3, map_aeval_diffBivar]
    refine eq_prod_X_sub_C_of_monic S₁'' ?_ ?_ fun L hL ↦ ?_
    · rw [sub_eq_add_neg, ← C_neg]
      exact (hA₂_mon.map C_L).add_of_left
        (degree_lt_degree (by rw [natDegree_C, hA₂_mon.natDegree_map C_L, hA₂_deg]; omega))
    · rw [sub_eq_add_neg, ← C_neg, natDegree_add_C, hA₂_mon.natDegree_map C_L, hA₂_deg,
        hS₁''_card]
    · rw [IsRoot.def, eval_sub, eval_map_HahnSeries_C, eval_C, hS₁''_ev L hL, sub_self]
  have hq₃_L : q₃_rat.map ι_L3 = ∏ L ∈ S₂'', (X - C L) := by
    rw [Polynomial.map_map, hcomp_ι3, map_aeval_diffBivar]
    refine eq_prod_X_sub_C_of_monic S₂'' ?_ ?_ fun L hL ↦ ?_
    · rw [sub_eq_add_neg, ← C_neg]
      exact (hB₂m_mon.map C_L).add_of_left
        (degree_lt_degree (by rw [natDegree_C, hB₂m_mon.natDegree_map C_L, hB₂m_deg]; omega))
    · rw [sub_eq_add_neg, ← C_neg, natDegree_add_C, hB₂m_mon.natDegree_map C_L, hB₂m_deg,
        hS₂''_card]
    · rw [IsRoot.def, eval_sub, eval_map_HahnSeries_C, eval_C, hS₂''_ev L hL, sub_self]
  have hgcd_rat : monicGcd p₃_rat q₃_rat = X - C (ι_rat X) := by
    apply Polynomial.map_injective ι_L3 ι_L3.injective
    rw [monicGcd_map ι_L3 hp₃_mon.ne_zero, hp₃_L, hq₃_L, monicGcd_prod_X_sub_C, hinter_eq3,
      Finset.prod_singleton, Polynomial.map_sub, map_X, Polynomial.map_C]
    have hX : ι_L3 (ι_rat X) = χ₃ := by
      change (ι_L3.comp ι_rat) X = χ₃; rw [hcomp_ι3]; simp
    rw [hX]
  -- Construct subfield E = K(B₂, A₂) ⊆ RatFunc K to extract P₁, P₂
  set φ_mv : MvPolynomial (Fin 2) K →+* K[X] := (MvPolynomial.aeval ![B₂, A₂]).toRingHom
  have hι_ne : ∀ {p : K[X]}, p ≠ 0 → ι_rat p ≠ 0 := fun {p} hp h0 ↦
    hp (IsFractionRing.injective K[X] (RatFunc K) (h0.trans (map_zero ι_rat).symm))
  let E_sub : Subfield (RatFunc K) :=
    { carrier := { r : RatFunc K | ∃ P₁ P₂ : MvPolynomial (Fin 2) K,
        φ_mv P₂ ≠ 0 ∧ r * ι_rat (φ_mv P₂) = ι_rat (φ_mv P₁) }
      mul_mem' := by
        rintro r s ⟨P₁, P₂, hP₂, hr⟩ ⟨Q₁, Q₂, hQ₂, hs⟩
        refine ⟨P₁ * Q₁, P₂ * Q₂, by rw [map_mul]; exact mul_ne_zero hP₂ hQ₂, ?_⟩
        rw [map_mul, map_mul, map_mul, map_mul]
        calc (r * s) * (ι_rat (φ_mv P₂) * ι_rat (φ_mv Q₂))
            = (r * ι_rat (φ_mv P₂)) * (s * ι_rat (φ_mv Q₂)) := by ring
          _ = ι_rat (φ_mv P₁) * ι_rat (φ_mv Q₁) := by rw [hr, hs]
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro r s ⟨P₁, P₂, hP₂, hr⟩ ⟨Q₁, Q₂, hQ₂, hs⟩
        refine ⟨P₁ * Q₂ + Q₁ * P₂, P₂ * Q₂, by rw [map_mul]; exact mul_ne_zero hP₂ hQ₂, ?_⟩
        rw [map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
        calc (r + s) * (ι_rat (φ_mv P₂) * ι_rat (φ_mv Q₂))
            = (r * ι_rat (φ_mv P₂)) * ι_rat (φ_mv Q₂) +
              (s * ι_rat (φ_mv Q₂)) * ι_rat (φ_mv P₂) := by ring
          _ = ι_rat (φ_mv P₁) * ι_rat (φ_mv Q₂) + ι_rat (φ_mv Q₁) * ι_rat (φ_mv P₂) := by
            rw [hr, hs]
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      neg_mem' := by
        rintro r ⟨P₁, P₂, hP₂, hr⟩
        exact ⟨-P₁, P₂, hP₂, by rw [map_neg, map_neg, neg_mul, hr]⟩
      inv_mem' := by
        rintro r ⟨P₁, P₂, hP₂, hr⟩
        rcases eq_or_ne r 0 with rfl | hr0
        · exact ⟨0, 1, by simp, by simp⟩
        · have hP₁ : φ_mv P₁ ≠ 0 := fun h0 ↦ by
            rw [h0, map_zero] at hr
            exact mul_ne_zero hr0 (hι_ne hP₂) hr
          refine ⟨P₂, P₁, hP₁, ?_⟩
          rw [← hr, ← mul_assoc, inv_mul_cancel₀ hr0, one_mul] }
  have hconst_mem : ∀ c : K, ι_rat (C c) ∈ E_sub := fun c ↦
    ⟨MvPolynomial.C c, 1, by simp, by simp [φ_mv]⟩
  have hA₂_mem : ι_rat A₂ ∈ E_sub :=
    ⟨MvPolynomial.X 1, 1, by simp, by simp [φ_mv]⟩
  have hB₂m_mem : ι_rat B₂_mon ∈ E_sub := by
    have hB₂_mem : ι_rat B₂ ∈ E_sub := ⟨MvPolynomial.X 0, 1, by simp, by simp [φ_mv]⟩
    have hbm_eq : B₂_mon = C (ζ ^ g)⁻¹ * B₂ := by
      dsimp [B₂]; rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ (pow_ne_zero g hζ0), C_1, one_mul]
    rw [hbm_eq, map_mul]
    exact E_sub.mul_mem (hconst_mem _) hB₂_mem
  let kToE : K →+* E_sub :=
    { toFun := fun c ↦ ⟨ι_rat (C c), hconst_mem c⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b ↦ Subtype.ext (by simp) }
  let p₃_E : E_sub[X] := A₂.map kToE - C ⟨ι_rat A₂, hA₂_mem⟩
  let q₃_E : E_sub[X] := B₂_mon.map kToE - C ⟨ι_rat B₂_mon, hB₂m_mem⟩
  have hk_comp : E_sub.subtype.comp kToE = ι_rat.comp Polynomial.C := RingHom.ext fun _ ↦ rfl
  have hp₃_E_map : p₃_E.map E_sub.subtype = p₃_rat := by
    dsimp [p₃_E, p₃_rat, diffBivar]
    rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_map, Polynomial.map_map,
      hk_comp, Polynomial.map_C, Polynomial.map_C]; rfl
  have hq₃_E_map : q₃_E.map E_sub.subtype = q₃_rat := by
    dsimp [q₃_E, q₃_rat, diffBivar]
    rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_map, Polynomial.map_map,
      hk_comp, Polynomial.map_C, Polynomial.map_C]; rfl
  have hp₃_E_ne : p₃_E ≠ 0 :=
    fun h0 ↦ hp₃_mon.ne_zero (by rw [← hp₃_E_map, h0, Polynomial.map_zero])
  have hgcd_E_map : (monicGcd p₃_E q₃_E).map E_sub.subtype = X - C (ι_rat X) := by
    rw [monicGcd_map E_sub.subtype hp₃_E_ne, hp₃_E_map, hq₃_E_map, hgcd_rat]
  have hX_mem : ι_rat X ∈ E_sub := by
    have hc0 := congr_arg (fun M : (RatFunc K)[X] ↦ M.coeff 0) hgcd_E_map
    rw [coeff_map, coeff_sub, coeff_X_zero, zero_sub, coeff_C_zero] at hc0
    have hneg : -ι_rat X ∈ E_sub := hc0 ▸ ((monicGcd p₃_E q₃_E).coeff 0).2
    simpa using E_sub.neg_mem hneg
  obtain ⟨P₁, P₂, hP₂_ne, hrat_eq⟩ := hX_mem
  have hpoly_eq : X * φ_mv P₂ = φ_mv P₁ :=
    IsFractionRing.injective K[X] (RatFunc K) (by rw [map_mul, hrat_eq])
  exact ⟨R, R₂, A₁, B₁, A₂, B₂, P₁, P₂, hR_mon, hR_deg, hR₂_mon, hR₂_deg,
    hA₁_deg, hB₁_deg, hA₂_deg, hB₂_deg, hA_comp, hB_comp, hB₁t_comp, hA₁B₂_comm,
    hP₂_ne, hpoly_eq⟩

end LaurentCommonFactorAndRatInv

end PaperLib.Polynomial

