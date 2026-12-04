/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Vieta
public import PaperLib.Computability.Circuit.SigmaPiCombinators
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Andrews--Wigderson Symmetric Polynomials of Rational Root Evaluations

This module formalizes the constant-depth algebraic construction of Andrews and Wigderson inside
`namespace PaperLib.Computability.Circuit`: given polynomials $f, g, h$ with $\deg(f) = m$ and
$\deg(g), \deg(h) \le d$, constant-depth polynomial-size formulas and circuits compute a
numerator-denominator pair $(N_r, D_0)$ over the base field $\mathbb{F}$ (without taking the roots
$\alpha_i \in \overline{\mathbb{F}}$ as inputs) such that
$D_0 = f_m^{m d} \prod_{i=1}^m h(\alpha_i)$ and
$N_r = D_0 \cdot \mathrm{esymm}_r(g(\alpha_1)/h(\alpha_1), \dots, g(\alpha_m)/h(\alpha_m))$
whenever $(m! : \mathbb{F}) \neq 0$.

## Main definitions

* `PaperLib.Computability.Circuit.monicEsymmToPsumPoly`,
  `PaperLib.Computability.Circuit.esymmToPsumPoly`,
  `PaperLib.Computability.Circuit.psumToEsymmPoly`,
  `PaperLib.Computability.Circuit.awPhiPoly`: generating-function polynomials for power-sum and
  elementary symmetric conversions.
* `PaperLib.Computability.Circuit.awInputs`,
  `PaperLib.Computability.Circuit.awUniversalCost`,
  `PaperLib.Computability.Circuit.awUniversalFormula`,
  `PaperLib.Computability.Circuit.awGeneralFormula`,
  `PaperLib.Computability.Circuit.awGeneralCircuit`: universal and composed constant-depth
  realizations of Andrews--Wigderson rational root symmetric polynomials.

## Main results

* `PaperLib.Computability.Circuit.coeff_monicEsymmToPsumPoly`,
  `PaperLib.Computability.Circuit.coeff_esymmToPsumPoly`,
  `PaperLib.Computability.Circuit.coeff_psumToEsymmPoly`,
  `PaperLib.Computability.Circuit.coeff_awPhiPoly_map`: exact algebraic identities for power sums,
  elementary symmetric polynomials, and rational root evaluations.
* `PaperLib.Computability.Circuit.polynomial_awGeneralFormula`,
  `PaperLib.Computability.Circuit.polynomial_awGeneralCircuit`,
  `PaperLib.Computability.Circuit.productDepth_awGeneralFormula_le`,
  `PaperLib.Computability.Circuit.nodeCount_awGeneralFormula_le`,
  `PaperLib.Computability.Circuit.productDepth_awGeneralCircuit_le`,
  `PaperLib.Computability.Circuit.depth_awGeneralCircuit_le`,
  `PaperLib.Computability.Circuit.wireSize_awGeneralCircuit_le`: correctness and complexity bounds.

## References

* R. Andrews and A. Wigderson, *Constant-depth arithmetic circuits for linear algebra problems*,
  Proceedings of the 56th Annual ACM Symposium on Theory of Computing (STOC 2024), pp. 1164--1175,
  2024. DOI: `10.1145/3618260.3649657`.
-/

public section

namespace PaperLib.Computability.Circuit

open Finset MvPolynomial Cslib.Circuits Cslib.Circuits.Arithmetic

/-! ### Andrews--Wigderson symmetric polynomials of rational root evaluations -/

section AndrewsWigderson

private theorem coeff_prod_one_add_C_mul_X {R : Type*} [CommSemiring R] {m : ℕ}
    (γ : Fin m → R) (r : ℕ) :
    (∏ i : Fin m, (1 + Polynomial.C (γ i) * Polynomial.X)).coeff r =
      (univ.val.map γ).esymm r := by
  classical
  have hexp : ∏ i : Fin m, (1 + Polynomial.C (γ i) * Polynomial.X) =
      ∑ t ∈ (univ : Finset (Fin m)).powerset,
        Polynomial.C (∏ i ∈ t, γ i) * Polynomial.X ^ #t := by
    simp_rw [add_comm (1 : Polynomial R)]
    rw [prod_add]
    refine sum_congr rfl fun t _ => ?_
    simp only [prod_const_one, mul_one, prod_mul_distrib, map_prod, prod_const]
  rw [hexp, Polynomial.finsetSum_coeff, Finset.esymm_map_val]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext t
  simp [mem_powersetCard, eq_comm]

private theorem newton_esymm_psum {R : Type*} [CommRing R] {m : ℕ} (β : Fin m → R) (n : ℕ) :
    ∑ ab ∈ antidiagonal n with ab.1 < n,
      (-1) ^ ab.1 * (univ.val.map β).esymm ab.1 * (∑ i : Fin m, β i ^ ab.2) =
      (-1) ^ (n + 1) * (n : R) * (univ.val.map β).esymm n := by
  have hid := congrArg (aeval β) (MvPolynomial.mul_esymm_eq_sum (Fin m) R n)
  have he (j : ℕ) : aeval β (MvPolynomial.esymm (Fin m) R j) = (univ.val.map β).esymm j := by
    rw [MvPolynomial.esymm_eq_sum_monomial, map_sum, Finset.esymm_map_val]
    refine sum_congr rfl fun t _ => ?_
    rw [aeval_monomial, map_one, one_mul, Finsupp.prod]
    have hval_gen (s : Finset (Fin m)) (i : Fin m) :
        (∑ k ∈ s, Finsupp.single k (1 : ℕ)) i = if i ∈ s then 1 else 0 := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
        rcases eq_or_ne i a with rfl | hia
        · simp [ha]
        · simp [hia, hia.symm]
    have hsupp : (∑ i ∈ t, Finsupp.single i 1).support = t := by ext i; simp [hval_gen t]
    rw [hsupp]; refine prod_congr rfl fun i hi => ?_; rw [hval_gen t i, ite_eq_left hi, pow_one]
  have hp (k : ℕ) : aeval β (MvPolynomial.psum (Fin m) R k) = ∑ i : Fin m, β i ^ k := by
    simp [MvPolynomial.psum]
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, he, hp] at hid
  calc ∑ ab ∈ antidiagonal n with ab.1 < n,
        (-1) ^ ab.1 * (univ.val.map β).esymm ab.1 * (∑ i : Fin m, β i ^ ab.2)
      = (-1) ^ (n + 1) * ((-1) ^ (n + 1) * ∑ ab ∈ antidiagonal n with ab.1 < n,
          (-1) ^ ab.1 * (univ.val.map β).esymm ab.1 * (∑ i : Fin m, β i ^ ab.2)) := by
          rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    _ = (-1) ^ (n + 1) * ((n : R) * (univ.val.map β).esymm n) := by rw [← hid]
    _ = (-1) ^ (n + 1) * (n : R) * (univ.val.map β).esymm n := by ring

private theorem coeff_pow_eq_zero_of_coeff_zero {R : Type*} [Semiring R] {E : Polynomial R}
    (hE0 : E.coeff 0 = 0) : ∀ (k r : ℕ), r < k → (E ^ k).coeff r = 0
  | 0, _, hr => absurd hr (Nat.not_lt_zero _)
  | k + 1, r, hr => by
      rw [pow_succ, Polynomial.coeff_mul]
      refine sum_eq_zero fun uv huv => ?_
      have huv_eq := mem_antidiagonal.1 huv
      rcases eq_or_ne uv.2 0 with hv0 | hv0
      · rw [hv0, hE0, mul_zero]
      · rw [coeff_pow_eq_zero_of_coeff_zero hE0 k uv.1 (by omega), zero_mul]

/-- Generating polynomial `-A'(t) * ∑_{ℓ < k} E(t)^ℓ` converting monic elementary symmetric values
`e_1, …, e_m` into the `k`-th power sum at coefficient `k - 1`. -/
noncomputable def monicEsymmToPsumPoly {R : Type*} [CommRing R] (m : ℕ) (e : ℕ → R) (k : ℕ) :
    Polynomial R :=
  let E : Polynomial R := ∑ j ∈ Icc 1 m, Polynomial.C ((-1) ^ (j - 1) * e j) * Polynomial.X ^ j
  let A : Polynomial R := 1 - E
  (-A.derivative) * ∑ ℓ ∈ range k, E ^ ℓ

/-- Cleared-denominator generating polynomial converting general degree-`m` coefficients
`a_0, …, a_m` (`a(z) = a_m ∏ (z - α_i)`) into `a_m ^ k * ∑ α_i ^ k` at coefficient `k - 1`. -/
noncomputable def esymmToPsumPoly {R : Type*} [CommRing R] (m : ℕ) (a : ℕ → R) (k : ℕ) :
    Polynomial R :=
  monicEsymmToPsumPoly m (fun j => if j = 0 then 1 else (-1) ^ j * a m ^ (j - 1) * a (m - j)) k

theorem coeff_monicEsymmToPsumPoly {R : Type*} [CommRing R] {m : ℕ} (β : Fin m → R)
    {e : ℕ → R} (he : ∀ j, 1 ≤ j → j ≤ m → e j = (univ.val.map β).esymm j)
    {k : ℕ} (hk : 1 ≤ k) :
    (monicEsymmToPsumPoly m e k).coeff (k - 1) = ∑ i : Fin m, β i ^ k := by
  set E : Polynomial R := ∑ j ∈ Icc 1 m, Polynomial.C ((-1) ^ (j - 1) * e j) * Polynomial.X ^ j
  set A : Polynomial R := 1 - E
  set G : Polynomial R := ∑ ℓ ∈ range k, E ^ ℓ
  set P : Polynomial R :=
    ∑ b ∈ Icc 1 k, Polynomial.C (∑ i : Fin m, β i ^ b) * Polynomial.X ^ (b - 1)
  have hE0 : E.coeff 0 = 0 := by
    simp only [E, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    exact sum_eq_zero fun j hj => ite_eq_right (by have := (mem_Icc.1 hj).1; omega)
  have hAcoeff (j : ℕ) : A.coeff j = (-1) ^ j * (univ.val.map β).esymm j := by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [A, hE0]
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      rw [show A = 1 - E from rfl, Polynomial.coeff_sub, Polynomial.coeff_one,
        ite_eq_right hj0, zero_sub]
      simp only [E, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      by_cases hjm : j ≤ m
      · rw [sum_eq_single j]
        · rw [ite_eq_left rfl, he j hj1 hjm]
          cases j with
          | zero => omega
          | succ j' => simp [pow_succ]
        · intro b _ hbj
          exact ite_eq_right hbj.symm
        · intro hnot
          exact False.elim (hnot (mem_Icc.2 ⟨hj1, hjm⟩))
      · rw [sum_eq_zero fun b hb => ite_eq_right (by have := (mem_Icc.1 hb).2; omega), neg_zero,
          Multiset.esymm_of_card_lt (by simp; omega), mul_zero]
  have hPcoeff (d : ℕ) (hd : d < k) : P.coeff d = ∑ i : Fin m, β i ^ (d + 1) := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [sum_eq_single (d + 1)]
    · simp
    · intro b hb hbd
      have hb1 : 1 ≤ b := (mem_Icc.1 hb).1
      exact ite_eq_right (by omega)
    · intro hnot
      exact False.elim (hnot (mem_Icc.2 ⟨by omega, by omega⟩))
  have hAP_add_deriv (d : ℕ) (hd : d < k) : (A * P + A.derivative).coeff d = 0 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_derivative, hAcoeff (d + 1)]
    have hsum : ∑ uv ∈ antidiagonal d, A.coeff uv.1 * P.coeff uv.2 =
        ∑ ab ∈ antidiagonal (d + 1) with ab.1 < d + 1,
          (-1) ^ ab.1 * (univ.val.map β).esymm ab.1 * (∑ i : Fin m, β i ^ ab.2) := by
      refine sum_bij (fun uv _ => (uv.1, uv.2 + 1)) ?_ ?_ ?_ ?_
      · intro uv huv
        have huv_eq := mem_antidiagonal.1 huv
        exact mem_filter.2 ⟨mem_antidiagonal.2 (by omega), by omega⟩
      · intro u _ v _ h
        ext <;> [exact (Prod.mk.inj h).1; exact Nat.succ.inj (Prod.mk.inj h).2]
      · intro ab hab
        obtain ⟨hab_eq, hab_lt⟩ := mem_filter.1 hab
        rw [mem_antidiagonal] at hab_eq
        exact ⟨(ab.1, ab.2 - 1), mem_antidiagonal.2 (by omega), Prod.ext rfl (by omega)⟩
      · intro uv huv
        have huv_eq := mem_antidiagonal.1 huv
        rw [hAcoeff uv.1, hPcoeff uv.2 (by omega)]
    rw [hsum, newton_esymm_psum β (d + 1)]
    push_cast
    have hpow : (-1 : R) ^ (d + 2) + (-1 : R) ^ (d + 1) = 0 := by
      rw [show d + 2 = d + 1 + 1 by omega, pow_succ]
      ring
    calc (-1 : R) ^ (d + 1 + 1) * ((d : R) + 1) * (univ.val.map β).esymm (d + 1) +
          (-1 : R) ^ (d + 1) * (univ.val.map β).esymm (d + 1) * ((d : R) + 1)
        = ((-1 : R) ^ (d + 2) + (-1 : R) ^ (d + 1)) *
            (((d : R) + 1) * (univ.val.map β).esymm (d + 1)) := by ring
      _ = 0 := by rw [hpow, zero_mul]
  have hzero : ((A * P + A.derivative) * G).coeff (k - 1) = 0 := by
    rw [Polynomial.coeff_mul]
    refine sum_eq_zero fun uv huv => ?_
    have huv_eq := mem_antidiagonal.1 huv
    rw [hAP_add_deriv uv.1 (by omega), zero_mul]
  have hAG : A * G = 1 - E ^ k := by
    simpa [A, G, mul_comm] using mul_neg_geom_sum E k
  have hEkP : (E ^ k * P).coeff (k - 1) = 0 := by
    rw [Polynomial.coeff_mul]
    refine sum_eq_zero fun uv huv => ?_
    have huv_eq := mem_antidiagonal.1 huv
    rw [coeff_pow_eq_zero_of_coeff_zero hE0 k uv.1 (by omega), zero_mul]
  have hmain : (-A.derivative * G).coeff (k - 1) = (A * G * P).coeff (k - 1) := by
    have h1 : A * G * P - (-A.derivative * G) = (A * P + A.derivative) * G := by ring
    have h2 := congrArg (fun q : Polynomial R => q.coeff (k - 1)) h1
    rw [Polynomial.coeff_sub, hzero, sub_eq_zero] at h2
    exact h2.symm
  change (-A.derivative * G).coeff (k - 1) = _
  rw [hmain, hAG, sub_mul, one_mul, Polynomial.coeff_sub, hEkP, sub_zero,
    hPcoeff (k - 1) (by omega), Nat.sub_add_cancel hk]

theorem coeff_esymmToPsumPoly {R : Type*} [CommRing R] {m : ℕ} (α : Fin m → R)
    {a : ℕ → R}
    (ha : ∀ r ≤ m, a r = (Polynomial.C (a m) *
      ∏ i : Fin m, (Polynomial.X - Polynomial.C (α i))).coeff r)
    {k : ℕ} (hk : 1 ≤ k) :
    (esymmToPsumPoly m a k).coeff (k - 1) = a m ^ k * ∑ i : Fin m, α i ^ k := by
  let β : Fin m → R := fun i => a m * α i
  have he : ∀ j, 1 ≤ j → j ≤ m →
      (if j = 0 then 1 else (-1) ^ j * a m ^ (j - 1) * a (m - j)) =
        (univ.val.map β).esymm j := by
    intro j hj1 hjm
    rw [ite_eq_right (by omega)]
    have hprod : (∏ i : Fin m, (Polynomial.X - Polynomial.C (α i))).coeff (m - j) =
        (-1) ^ j * (univ.val.map α).esymm j := by
      have hm_sub : m - (m - j) = j := by omega
      have hcard : Multiset.card (univ.val.map α) = m := by simp
      have hv := Multiset.prod_X_sub_C_coeff (univ.val.map α) (k := m - j) (by omega)
      rw [hcard, hm_sub] at hv
      simpa [Finset.prod, Function.comp_def] using hv
    have hamj : a (m - j) = a m * ((-1) ^ j * (univ.val.map α).esymm j) := by
      rw [ha (m - j) (by omega), Polynomial.coeff_C_mul, hprod]
    have hβe : (univ.val.map β).esymm j = a m ^ j * (univ.val.map α).esymm j := by
      rw [Finset.esymm_map_val, Finset.esymm_map_val, mul_sum]
      refine sum_congr rfl fun t ht => ?_
      have htc : #t = j := (mem_powersetCard.1 ht).2
      simp only [β, prod_mul_distrib, prod_const, htc]
    rw [hamj, hβe]
    have hj_eq : j - 1 + 1 = j := Nat.sub_add_cancel hj1
    calc (-1 : R) ^ j * a m ^ (j - 1) * (a m * ((-1 : R) ^ j * (univ.val.map α).esymm j))
        = ((-1 : R) ^ j * (-1 : R) ^ j) * (a m ^ (j - 1) * a m) * (univ.val.map α).esymm j := by
            ring
      _ = a m ^ j * (univ.val.map α).esymm j := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, ← pow_succ, hj_eq]
  rw [esymmToPsumPoly, coeff_monicEsymmToPsumPoly β he hk, mul_sum]
  exact sum_congr rfl fun i _ => mul_pow (a m) (α i) k

/-- Truncated exponential generating polynomial `∑_{ℓ=0}^m (1 / ℓ!) L(u)^ℓ` converting power sums
`p_1, …, p_m` into elementary symmetric polynomials `e_0, …, e_m` when `(m! : F) ≠ 0`. -/
noncomputable def psumToEsymmPoly (F : Type*) [Field F] {R : Type*} [CommRing R] [Algebra F R]
    (m : ℕ) (p : ℕ → R) : Polynomial R :=
  let L : Polynomial R :=
    ∑ k ∈ Icc 1 m,
      Polynomial.C (algebraMap F R ((-1 : F) ^ (k - 1) * (k : F)⁻¹) * p k) * Polynomial.X ^ k
  ∑ ℓ ∈ range (m + 1), Polynomial.C (algebraMap F R (ℓ.factorial : F)⁻¹) * L ^ ℓ

theorem coeff_psumToEsymmPoly (F : Type*) [Field F] {R : Type*} [CommRing R] [Algebra F R]
    {m : ℕ} (hm : (m.factorial : F) ≠ 0) (β : Fin m → R)
    {p : ℕ → R} (hp : ∀ k, 1 ≤ k → k ≤ m → p k = ∑ i : Fin m, β i ^ k)
    {r : ℕ} (hr : r ≤ m) :
    (psumToEsymmPoly F m p).coeff r = (univ.val.map β).esymm r := by
  have hk_ne : ∀ k, 1 ≤ k → k ≤ m → (k : F) ≠ 0 := by
    intro k hk1 hkm hk0
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hk1 hkm
    apply hm
    rw [hc, Nat.cast_mul, hk0, zero_mul]
  set L : Polynomial R :=
    ∑ k ∈ Icc 1 m,
      Polynomial.C (algebraMap F R ((-1 : F) ^ (k - 1) * (k : F)⁻¹) * p k) * Polynomial.X ^ k
  set S : Polynomial R :=
    ∑ ℓ ∈ range (m + 1), Polynomial.C (algebraMap F R (ℓ.factorial : F)⁻¹) * L ^ ℓ
  set A : Polynomial R :=
    ∑ j ∈ range (m + 1), Polynomial.C ((univ.val.map β).esymm j) * Polynomial.X ^ j
  have hL0 : L.coeff 0 = 0 := by
    simp only [L, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    exact sum_eq_zero fun k hk => ite_eq_right (by have := (mem_Icc.1 hk).1; omega)
  have hAcoeff (j : ℕ) (hj : j ≤ m) : A.coeff j = (univ.val.map β).esymm j := by
    simp only [A, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
    exact ite_eq_left (Nat.lt_succ_of_le hj)
  have hLderiv : L.derivative =
      ∑ k ∈ Icc 1 m, Polynomial.C ((-1 : R) ^ (k - 1) * p k) * Polynomial.X ^ (k - 1) := by
    rw [show L = _ from rfl, map_sum]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨hk1, hkm⟩ := mem_Icc.1 hk
    rw [Polynomial.derivative_C_mul_X_pow]
    congr 2
    have hkne := hk_ne k hk1 hkm
    rw [mul_right_comm, ← map_natCast (algebraMap F R), ← map_mul, mul_assoc,
      inv_mul_cancel₀ hkne, mul_one, map_pow, map_neg, map_one]
  have hLderiv_coeff (b : ℕ) (hb : b < m) :
      L.derivative.coeff b = (-1 : R) ^ b * ∑ i : Fin m, β i ^ (b + 1) := by
    rw [hLderiv, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [sum_eq_single (b + 1)]
    · rw [Nat.add_sub_cancel, ite_eq_left rfl, hp (b + 1) (by omega) (by omega)]
    · intro k hk hkb
      have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
      exact ite_eq_right (by omega)
    · intro hnot
      exact False.elim (hnot (mem_Icc.2 ⟨by omega, by omega⟩))
  have hSderiv_eq : S.derivative =
      (∑ r ∈ range m,
        Polynomial.C (algebraMap F R (r.factorial : F)⁻¹) * L ^ r) * L.derivative := by
    rw [show S = _ from rfl, map_sum, sum_range_succ', Nat.factorial_zero, Nat.cast_one,
      inv_one, map_one, Polynomial.C_1, pow_zero, one_mul, Polynomial.derivative_one, add_zero,
      sum_mul]
    refine sum_congr rfl fun r hr => ?_
    have hrm : r + 1 ≤ m := mem_range.1 hr
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow]
    have hfac_cancel : algebraMap F R ((r + 1).factorial : F)⁻¹ * ((r + 1 : ℕ) : R) =
        algebraMap F R (r.factorial : F)⁻¹ := by
      have hr1_ne : ((r + 1 : ℕ) : F) ≠ 0 := hk_ne (r + 1) (by omega) hrm
      rw [← map_natCast (algebraMap F R), ← map_mul]
      congr 1
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ hr1_ne,
        one_mul]
    calc Polynomial.C (algebraMap F R ((r + 1).factorial : F)⁻¹) *
          (((r + 1 : ℕ) : Polynomial R) * L ^ r * L.derivative)
        = (Polynomial.C (algebraMap F R ((r + 1).factorial : F)⁻¹) *
            Polynomial.C ((r + 1 : ℕ) : R)) * L ^ r * L.derivative := by
            rw [Polynomial.C_eq_natCast]
            ring
      _ = Polynomial.C (algebraMap F R (r.factorial : F)⁻¹) * L ^ r * L.derivative := by
            rw [← Polynomial.C_mul, hfac_cancel]
  have hS_recur (d : ℕ) (hd : d < m) :
      ((d + 1 : ℕ) : R) * S.coeff (d + 1) = (S * L.derivative).coeff d := by
    have hdiff : S - ∑ r ∈ range m, Polynomial.C (algebraMap F R (r.factorial : F)⁻¹) * L ^ r =
        Polynomial.C (algebraMap F R (m.factorial : F)⁻¹) * L ^ m := by
      simp [S, sum_range_succ]
    have hrem : (Polynomial.C (algebraMap F R (m.factorial : F)⁻¹) * L ^ m *
        L.derivative).coeff d = 0 := by
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul]
      rw [sum_eq_zero fun uv huv => ?_, mul_zero]
      have huv_eq := mem_antidiagonal.1 huv
      rw [coeff_pow_eq_zero_of_coeff_zero hL0 m uv.1 (by omega), zero_mul]
    have hcoeff_der : S.derivative.coeff d = (S * L.derivative).coeff d := by
      have h1 : S * L.derivative - S.derivative =
          Polynomial.C (algebraMap F R (m.factorial : F)⁻¹) * L ^ m * L.derivative := by
        rw [hSderiv_eq, ← sub_mul, hdiff]
      have h2 := congrArg (fun q : Polynomial R => q.coeff d) h1
      rw [Polynomial.coeff_sub, hrem, sub_eq_zero] at h2
      exact h2.symm
    rw [← hcoeff_der, Polynomial.coeff_derivative]
    push_cast
    ring
  have hA_recur (d : ℕ) (hd : d < m) :
      ((d + 1 : ℕ) : R) * A.coeff (d + 1) = (A * L.derivative).coeff d := by
    rw [Polynomial.coeff_mul, hAcoeff (d + 1) (by omega)]
    have hsum : ∑ uv ∈ antidiagonal d, A.coeff uv.1 * L.derivative.coeff uv.2 =
        (-1 : R) ^ (d + 2) * ∑ ab ∈ antidiagonal (d + 1) with ab.1 < d + 1,
          (-1) ^ ab.1 * (univ.val.map β).esymm ab.1 * (∑ i : Fin m, β i ^ ab.2) := by
      rw [mul_sum]
      refine sum_bij (fun uv _ => (uv.1, uv.2 + 1)) ?_ ?_ ?_ ?_
      · intro uv huv
        have huv_eq := mem_antidiagonal.1 huv
        exact mem_filter.2 ⟨mem_antidiagonal.2 (by omega), by omega⟩
      · intro u _ v _ h
        ext <;> [exact (Prod.mk.inj h).1; exact Nat.succ.inj (Prod.mk.inj h).2]
      · intro ab hab
        obtain ⟨hab_eq, hab_lt⟩ := mem_filter.1 hab
        rw [mem_antidiagonal] at hab_eq
        exact ⟨(ab.1, ab.2 - 1), mem_antidiagonal.2 (by omega), Prod.ext rfl (by omega)⟩
      · intro uv huv
        have huv_eq := mem_antidiagonal.1 huv
        rw [hAcoeff uv.1 (by omega), hLderiv_coeff uv.2 (by omega)]
        have hsign : (-1 : R) ^ uv.2 = (-1 : R) ^ (d + 2) * (-1 : R) ^ uv.1 := by
          have hexp : d + 2 + uv.1 = 2 * (uv.1 + 1) + uv.2 := by omega
          calc (-1 : R) ^ uv.2
              = ((-1 : R) ^ 2) ^ (uv.1 + 1) * (-1 : R) ^ uv.2 := by simp
            _ = (-1 : R) ^ (d + 2 + uv.1) := by rw [← pow_mul, ← pow_add, hexp]
            _ = (-1 : R) ^ (d + 2) * (-1 : R) ^ uv.1 := pow_add _ _ _
        rw [hsign]
        ring
    rw [hsum, newton_esymm_psum β (d + 1)]
    have hsq : (-1 : R) ^ (d + 2) * (-1 : R) ^ (d + 1 + 1) = 1 := by
      rw [show d + 1 + 1 = d + 2 by omega, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc ((d + 1 : ℕ) : R) * (univ.val.map β).esymm (d + 1)
        = ((-1 : R) ^ (d + 2) * (-1 : R) ^ (d + 1 + 1)) * ((d + 1 : ℕ) : R) *
            (univ.val.map β).esymm (d + 1) := by rw [hsq, one_mul]
      _ = (-1 : R) ^ (d + 2) * ((-1 : R) ^ (d + 1 + 1) * ((d + 1 : ℕ) : R) *
            (univ.val.map β).esymm (d + 1)) := by ring
  suffices hall : ∀ j ≤ m, S.coeff j = A.coeff j by
    rw [show psumToEsymmPoly F m p = S from rfl, hall r hr, hAcoeff r hr]
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hjm
    cases j with
    | zero =>
      rw [hAcoeff 0 (Nat.zero_le m)]
      simp only [S, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
      rw [sum_eq_single 0]
      · simp
      · intro ℓ _ hℓ0
        rw [coeff_pow_eq_zero_of_coeff_zero hL0 ℓ 0 (Nat.pos_of_ne_zero hℓ0), mul_zero]
      · intro hnot
        exact False.elim (hnot (mem_range.2 (Nat.succ_pos m)))
    | succ d =>
      have hd : d < m := Nat.lt_of_succ_le hjm
      have hmul_eq : (S * L.derivative).coeff d = (A * L.derivative).coeff d := by
        rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
        refine sum_congr rfl fun uv huv => ?_
        have huv_eq := mem_antidiagonal.1 huv
        rw [ih uv.1 (by omega) (by omega)]
      have hd_eq : ((d + 1 : ℕ) : R) * S.coeff (d + 1) = ((d + 1 : ℕ) : R) * A.coeff (d + 1) := by
        rw [hS_recur d hd, hmul_eq, ← hA_recur d hd]
      have hinv : algebraMap F R ((d + 1 : ℕ) : F)⁻¹ * ((d + 1 : ℕ) : R) = 1 := by
        rw [← map_natCast (algebraMap F R), ← map_mul,
          inv_mul_cancel₀ (hk_ne (d + 1) (by omega) hjm), map_one]
      calc S.coeff (d + 1)
          = (algebraMap F R ((d + 1 : ℕ) : F)⁻¹ * ((d + 1 : ℕ) : R)) * S.coeff (d + 1) := by
              rw [hinv, one_mul]
        _ = algebraMap F R ((d + 1 : ℕ) : F)⁻¹ * (((d + 1 : ℕ) : R) * S.coeff (d + 1)) := by ring
        _ = algebraMap F R ((d + 1 : ℕ) : F)⁻¹ * (((d + 1 : ℕ) : R) * A.coeff (d + 1)) := by
              rw [hd_eq]
        _ = (algebraMap F R ((d + 1 : ℕ) : F)⁻¹ * ((d + 1 : ℕ) : R)) * A.coeff (d + 1) := by ring
        _ = A.coeff (d + 1) := by rw [hinv, one_mul]

/-- The Andrews--Wigderson generating polynomial `Φ(w) ∈ R[w]` whose coefficients recover
`Φ(0) = a_m ^ (m * d) * ∏ h(α_i)` and `[w ^ r] Φ(w) = Φ(0) * esymm_r(g(α_i) / h(α_i))`. -/
noncomputable def awPhiPoly (F : Type*) [Field F] {R : Type*} [CommRing R] [Algebra F R]
    (m d : ℕ) (a g h : ℕ → R) : Polynomial R :=
  let rootPsum (j : ℕ) : R :=
    if j = 0 then (m : R) else (esymmToPsumPoly m a j).coeff (j - 1)
  let qPoly : Polynomial (Polynomial R) :=
    ∑ i ∈ range (d + 1),
      Polynomial.C (Polynomial.C (h i) + Polynomial.C (g i) * Polynomial.X) * Polynomial.X ^ i
  let Q (k : ℕ) : Polynomial R :=
    ∑ j ∈ range (k * d + 1),
      (qPoly ^ k).coeff j * Polynomial.C (a m ^ (k * d - j) * rootPsum j)
  (psumToEsymmPoly F (R := Polynomial R) m Q).coeff m

private theorem map_awPhiPoly_algHom (F : Type*) [Field F] {R S : Type*} [CommRing R]
    [Algebra F R] [CommRing S] [Algebra F S] (ψ : R →ₐ[F] S) (m d : ℕ) (a g h : ℕ → R) :
    (awPhiPoly F m d a g h).map ψ.toRingHom =
      awPhiPoly F m d (fun j => ψ (a j)) (fun i => ψ (g i)) (fun i => ψ (h i)) := by
  let ψP : Polynomial R →ₐ[F] Polynomial S := Polynomial.mapAlgHom ψ
  have hroot (j : ℕ) :
      ψ (if j = 0 then (m : R) else (esymmToPsumPoly m a j).coeff (j - 1)) =
        if j = 0 then (m : S) else (esymmToPsumPoly m (fun r => ψ (a r)) j).coeff (j - 1) := by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · simp only [ite_eq_right hj0]
      have hm1 : Polynomial.map ψ.toRingHom (esymmToPsumPoly m a j) =
          esymmToPsumPoly m (fun r => ψ (a r)) j := by
        have hE_map :
            (∑ b ∈ Icc 1 m,
              Polynomial.C ((-1) ^ (b - 1) *
                (if b = 0 then 1 else (-1) ^ b * a m ^ (b - 1) * a (m - b))) *
                Polynomial.X ^ b).map ψ.toRingHom =
              ∑ b ∈ Icc 1 m,
                Polynomial.C ((-1) ^ (b - 1) *
                  (if b = 0 then 1 else (-1) ^ b * ψ (a m) ^ (b - 1) * ψ (a (m - b)))) *
                  Polynomial.X ^ b := by
          rw [Polynomial.map_sum]
          refine sum_congr rfl fun b hb => ?_
          have hb0 : b ≠ (0 : ℕ) := by have := (mem_Icc.1 hb).1; omega
          simp [hb0]
        unfold esymmToPsumPoly monicEsymmToPsumPoly
        dsimp only
        rw [Polynomial.map_mul, Polynomial.map_neg, ← Polynomial.derivative_map,
          Polynomial.map_sub, Polynomial.map_one, hE_map, Polynomial.map_sum]
        congr 1
        exact sum_congr rfl fun ℓ _ => by rw [Polynomial.map_pow, hE_map]
      rw [show ψ ((esymmToPsumPoly m a j).coeff (j - 1)) =
        ψ.toRingHom ((esymmToPsumPoly m a j).coeff (j - 1)) from rfl, ← Polynomial.coeff_map, hm1]
  unfold awPhiPoly
  dsimp only
  set qR : Polynomial (Polynomial R) :=
    ∑ i ∈ range (d + 1),
      Polynomial.C (Polynomial.C (h i) + Polynomial.C (g i) * Polynomial.X) * Polynomial.X ^ i
  set qS : Polynomial (Polynomial S) :=
    ∑ i ∈ range (d + 1),
      Polynomial.C (Polynomial.C (ψ (h i)) + Polynomial.C (ψ (g i)) * Polynomial.X) *
        Polynomial.X ^ i
  have hq : qR.map ψP.toRingHom = qS := by
    simp only [qR, qS, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X]
    refine sum_congr rfl fun i _ => ?_
    congr 2
    change Polynomial.map ψ.toRingHom _ = _
    simp
  set QR : ℕ → Polynomial R := fun k =>
    ∑ j ∈ range (k * d + 1),
      (qR ^ k).coeff j *
        Polynomial.C (a m ^ (k * d - j) *
          if j = 0 then (m : R) else (esymmToPsumPoly m a j).coeff (j - 1))
  set QS : ℕ → Polynomial S := fun k =>
    ∑ j ∈ range (k * d + 1),
      (qS ^ k).coeff j *
        Polynomial.C (ψ (a m) ^ (k * d - j) *
          if j = 0 then (m : S) else (esymmToPsumPoly m (fun r => ψ (a r)) j).coeff (j - 1))
  have hQ (k : ℕ) : ψP (QR k) = QS k := by
    simp only [QR, QS, map_sum, map_mul]
    refine sum_congr rfl fun j _ => ?_
    congr 1
    · rw [← hq, ← Polynomial.map_pow, Polynomial.coeff_map]; rfl
    · have hψC (x : R) : ψP (Polynomial.C x) = Polynomial.C (ψ x) := Polynomial.map_C ψ.toRingHom
      rw [hψC, hψC, map_pow, hroot j]
  have hm_poly : (psumToEsymmPoly F (R := Polynomial R) m QR).map ψP.toRingHom =
      psumToEsymmPoly F (R := Polynomial S) m QS := by
    simp only [psumToEsymmPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X]
    refine sum_congr rfl fun ℓ _ => ?_
    congr 1
    · change Polynomial.C (ψP (algebraMap F (Polynomial R) _)) = _
      rw [ψP.commutes]
    · congr 1
      refine sum_congr rfl fun k _ => ?_
      congr 1
      change Polynomial.C (ψP (_ * QR k)) = _
      rw [map_mul, ψP.commutes, hQ k]
  change ψP.toRingHom ((psumToEsymmPoly F (R := Polynomial R) m QR).coeff m) = _
  rw [← Polynomial.coeff_map, hm_poly]

theorem coeff_awPhiPoly_map (F : Type*) [Field F] {R A : Type*} [CommRing R] [Algebra F R]
    [CommRing A] [Algebra F A] (φ : R →ₐ[F] A)
    {m d : ℕ} (hm : (m.factorial : F) ≠ 0)
    {a g h : ℕ → R} (α u : Fin m → A)
    (ha : ∀ r ≤ m, φ (a r) = (Polynomial.C (φ (a m)) *
      ∏ i : Fin m, (Polynomial.X - Polynomial.C (α i))).coeff r)
    (hu : ∀ i : Fin m, (∑ s ∈ range (d + 1), φ (h s) * α i ^ s) * u i = 1) :
    let den0 : A := φ (a m) ^ (m * d) * ∏ i : Fin m, ∑ s ∈ range (d + 1), φ (h s) * α i ^ s
    let val (i : Fin m) : A := (∑ s ∈ range (d + 1), φ (g s) * α i ^ s) * u i
    φ ((awPhiPoly F m d a g h).coeff 0) = den0 ∧
      ∀ r : ℕ, φ ((awPhiPoly F m d a g h).coeff r) = den0 * (univ.val.map val).esymm r := by
  set aA : ℕ → A := fun j => φ (a j)
  set gA : ℕ → A := fun i => φ (g i)
  set hA : ℕ → A := fun i => φ (h i)
  set hval : Fin m → A := fun i => ∑ s ∈ range (d + 1), hA s * α i ^ s
  set gval : Fin m → A := fun i => ∑ s ∈ range (d + 1), gA s * α i ^ s
  set β : Fin m → Polynomial A := fun i =>
    Polynomial.C (aA m ^ d) * (Polynomial.C (hval i) + Polynomial.C (gval i) * Polynomial.X)
  set rootPsumA : ℕ → A := fun j =>
    if j = 0 then (m : A) else (esymmToPsumPoly m aA j).coeff (j - 1)
  have hrootPsum (j : ℕ) : rootPsumA j = aA m ^ j * ∑ i : Fin m, α i ^ j := by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [rootPsumA]
    · simp only [rootPsumA, ite_eq_right hj0]
      exact coeff_esymmToPsumPoly α ha (Nat.pos_of_ne_zero hj0)
  let qPolyA : Polynomial (Polynomial A) :=
    ∑ s ∈ range (d + 1),
      Polynomial.C (Polynomial.C (hA s) + Polynomial.C (gA s) * Polynomial.X) * Polynomial.X ^ s
  have hq_eval (i : Fin m) :
      qPolyA.eval (Polynomial.C (α i)) =
        Polynomial.C (hval i) + Polynomial.C (gval i) * Polynomial.X := by
    simp only [qPolyA, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, hval, gval, map_sum, Polynomial.C_mul,
      Polynomial.C_pow]
    simp_rw [add_mul, mul_right_comm _ Polynomial.X _, sum_add_distrib, ← sum_mul]
  have hq_deg (k : ℕ) : (qPolyA ^ k).natDegree ≤ k * d := by
    refine (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left k ?_)
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (mem_range_succ_iff.1 hs)
  let QA : ℕ → Polynomial A := fun k =>
    ∑ j ∈ range (k * d + 1),
      (qPolyA ^ k).coeff j * Polynomial.C (aA m ^ (k * d - j) * rootPsumA j)
  have hQ_eq (k : ℕ) (_hk1 : 1 ≤ k) (_hkm : k ≤ m) : QA k = ∑ i : Fin m, β i ^ k := by
    have h1 : QA k = ∑ j ∈ range (k * d + 1),
        (qPolyA ^ k).coeff j * Polynomial.C (aA m ^ (k * d) * ∑ i : Fin m, α i ^ j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [hrootPsum j, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (mem_range_succ_iff.1 hj)]
    rw [h1]
    calc ∑ j ∈ range (k * d + 1),
          (qPolyA ^ k).coeff j * Polynomial.C (aA m ^ (k * d) * ∑ i : Fin m, α i ^ j)
        = ∑ i : Fin m, Polynomial.C (aA m ^ (k * d)) *
            ∑ j ∈ range (k * d + 1), (qPolyA ^ k).coeff j * Polynomial.C (α i) ^ j := by
            simp_rw [Polynomial.C_mul, map_sum, mul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun i _ => ?_
            exact sum_congr rfl fun j _ => by simp only [Polynomial.C_pow]; ring
      _ = ∑ i : Fin m, β i ^ k := by
            refine sum_congr rfl fun i _ => ?_
            dsimp only [β]
            rw [← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hq_deg k)) (Polynomial.C (α i)),
              Polynomial.eval_pow, hq_eval, mul_pow, ← Polynomial.C_pow, ← pow_mul,
              mul_comm d k]
  have hPhiA : awPhiPoly F m d aA gA hA = ∏ i : Fin m, β i := by
    change (psumToEsymmPoly F (R := Polynomial A) m QA).coeff m = _
    rw [coeff_psumToEsymmPoly F hm β hQ_eq le_rfl, Finset.esymm_map_val]
    have hcard : powersetCard m (univ : Finset (Fin m)) = {univ} := by
      convert powersetCard_self (univ : Finset (Fin m)); simp
    rw [hcard, sum_singleton]
  have hprod_eq : ∏ i : Fin m, β i =
      Polynomial.C (aA m ^ (m * d) * ∏ i : Fin m, hval i) *
        ∏ i : Fin m, (1 + Polynomial.C (gval i * u i) * Polynomial.X) := by
    have hfactor (i : Fin m) : β i =
        Polynomial.C (aA m ^ d * hval i) *
          (1 + Polynomial.C (gval i * u i) * Polynomial.X) := by
      have hui : Polynomial.C (hval i) * Polynomial.C (u i) = 1 := by
        rw [← Polynomial.C_mul, hu i, Polynomial.C_1]
      simp only [β, Polynomial.C_mul]
      calc Polynomial.C (aA m ^ d) * (Polynomial.C (hval i) + Polynomial.C (gval i) * Polynomial.X)
          = Polynomial.C (aA m ^ d) * (Polynomial.C (hval i) +
              (Polynomial.C (hval i) * Polynomial.C (u i)) *
                Polynomial.C (gval i) * Polynomial.X) := by rw [hui, one_mul]
        _ = Polynomial.C (aA m ^ d) * Polynomial.C (hval i) *
              (1 + Polynomial.C (gval i) * Polynomial.C (u i) * Polynomial.X) := by ring
    simp_rw [hfactor]
    rw [prod_mul_distrib, ← map_prod, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      ← pow_mul, mul_comm d m]
  have hcoeff_all (r : ℕ) :
      φ ((awPhiPoly F m d a g h).coeff r) =
        (aA m ^ (m * d) * ∏ i : Fin m, hval i) *
          (univ.val.map (fun i => gval i * u i)).esymm r := by
    have hc : φ ((awPhiPoly F m d a g h).coeff r) =
        ((awPhiPoly F m d a g h).map φ.toRingHom).coeff r := (Polynomial.coeff_map _ _).symm
    rw [hc, map_awPhiPoly_algHom F φ, hPhiA, hprod_eq, Polynomial.coeff_C_mul,
      coeff_prod_one_add_C_mul_X]
  exact ⟨by simpa using hcoeff_all 0, hcoeff_all⟩

/-! #### Universal constant-depth Andrews--Wigderson gadget and composed realizations -/

/-- Pack coefficient vectors `(a, g, h)` into `Fin ((m + 1) + (d + 1) + (d + 1))`. -/
@[expose]
def awInputs {α : Type*} {m d : ℕ} (a : Fin (m + 1) → α) (g h : Fin (d + 1) → α) :
    Fin ((m + 1) + (d + 1) + (d + 1)) → α :=
  Fin.append (Fin.append a g) h

@[simp] theorem awInputs_left_left {α : Type*} {m d : ℕ} (a : Fin (m + 1) → α)
    (g h : Fin (d + 1) → α) (j : Fin (m + 1)) :
    awInputs a g h ((Fin.castAdd (d + 1) j).castAdd (d + 1)) = a j := by
  simp [awInputs]

@[simp] theorem awInputs_left_right {α : Type*} {m d : ℕ} (a : Fin (m + 1) → α)
    (g h : Fin (d + 1) → α) (s : Fin (d + 1)) :
    awInputs a g h ((Fin.natAdd (m + 1) s).castAdd (d + 1)) = g s := by
  simp [awInputs]

@[simp] theorem awInputs_right {α : Type*} {m d : ℕ} (a : Fin (m + 1) → α)
    (g h : Fin (d + 1) → α) (s : Fin (d + 1)) :
    awInputs a g h (Fin.natAdd ((m + 1) + (d + 1)) s) = h s := by
  simp [awInputs]

/-- Node-count upper bound for the universal Andrews--Wigderson formula. -/
@[expose] def awUniversalCost (m d : ℕ) : ℕ :=
  4 * (m + d + 3) ^ 18

theorem awUniversalCost_le_mul_pow {m d M : ℕ} (h : m + d + 3 ≤ M) :
    awUniversalCost m d ≤ 4 * M ^ 18 :=
  Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h 18)

private theorem natDegree_monicEsymmToPsumPoly_le {R : Type*} [CommRing R] (m : ℕ)
    (e : ℕ → R) (k : ℕ) :
    (monicEsymmToPsumPoly m e k).natDegree ≤ m * k + m := by
  unfold monicEsymmToPsumPoly
  set E : Polynomial R := ∑ j ∈ Icc 1 m, Polynomial.C ((-1) ^ (j - 1) * e j) * Polynomial.X ^ j
  have hEdeg : E.natDegree ≤ m :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (mem_Icc.1 hj).2
  have hAdeg : (-(1 - E).derivative).natDegree ≤ m := by
    rw [Polynomial.natDegree_neg]
    refine (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans ?_)
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) hEdeg)
  have hGdeg : (∑ ℓ ∈ range k, E ^ ℓ).natDegree ≤ m * k := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun ℓ hℓ => ?_
    exact (Polynomial.natDegree_pow_le).trans (by have := mem_range.1 hℓ; nlinarith)
  exact (Polynomial.natDegree_mul_le).trans ((Nat.add_le_add hAdeg hGdeg).trans (by omega))

private theorem natDegree_awPhiPoly_le (F : Type*) [Field F] {R : Type*} [CommRing R]
    [Algebra F R] (m d : ℕ) (a g h : ℕ → R) :
    (awPhiPoly F m d a g h).natDegree ≤ m := by
  unfold awPhiPoly psumToEsymmPoly
  dsimp only
  set qPoly : Polynomial (Polynomial R) :=
    ∑ i ∈ range (d + 1), Polynomial.C (Polynomial.C (h i) + Polynomial.C (g i) * Polynomial.X) *
      Polynomial.X ^ i
  set rootPsum : ℕ → R := fun j =>
    if j = 0 then (m : R) else (esymmToPsumPoly m a j).coeff (j - 1)
  set Q : ℕ → Polynomial R := fun k =>
    ∑ j ∈ range (k * d + 1),
      (qPoly ^ k).coeff j * Polynomial.C (a m ^ (k * d - j) * rootPsum j)
  have hqX_deg (k j : ℕ) : ((qPoly ^ k).coeff j).natDegree ≤ k := by
    induction k generalizing j with
    | zero =>
      rw [pow_zero, Polynomial.coeff_one]
      split_ifs <;> simp
    | succ k ih =>
      rw [pow_succ, Polynomial.coeff_mul]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun uv huv => ?_
      have huv_eq := mem_antidiagonal.1 huv
      have h1 : (qPoly.coeff uv.2).natDegree ≤ 1 := by
        simp only [qPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s _ => ?_
        split_ifs
        · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
          simpa using Polynomial.natDegree_C_mul_X_pow_le (g s) 1
        · simp
      exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add (ih uv.1) h1)
  have hQdeg (k : ℕ) : (Q k).natDegree ≤ k :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (Polynomial.natDegree_mul_le).trans (by
        rw [Polynomial.natDegree_C, add_zero]
        exact hqX_deg k j)
  set L : Polynomial (Polynomial R) :=
    ∑ k ∈ Icc 1 m,
      Polynomial.C (algebraMap F (Polynomial R) ((-1 : F) ^ (k - 1) * (k : F)⁻¹) * Q k) *
        Polynomial.X ^ k
  have hLpow : ∀ (ℓ u : ℕ), ((L ^ ℓ).coeff u).natDegree ≤ u := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro u
      rw [pow_zero, Polynomial.coeff_one]
      split_ifs <;> simp
    | succ ℓ ih =>
      intro u
      rw [pow_succ, Polynomial.coeff_mul]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun uv huv => ?_
      have huv_eq := mem_antidiagonal.1 huv
      have hLc : (L.coeff uv.2).natDegree ≤ uv.2 := by
        simp only [L, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero]
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
        split_ifs with hkuv
        · have halg :
              (algebraMap F (Polynomial R) ((-1 : F) ^ (k - 1) * (k : F)⁻¹)).natDegree = 0 := by
            rw [IsScalarTower.algebraMap_apply F R (Polynomial R), Polynomial.algebraMap_eq,
              Polynomial.natDegree_C]
          exact (Polynomial.natDegree_mul_le).trans (by
            rw [halg, zero_add, hkuv]
            exact hQdeg k)
        · simp
      exact (Polynomial.natDegree_mul_le).trans (by have := ih uv.1; omega)
  rw [Polynomial.finsetSum_coeff]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun ℓ _ => ?_
  rw [Polynomial.coeff_C_mul]
  have halg : (algebraMap F (Polynomial R) (ℓ.factorial : F)⁻¹).natDegree = 0 := by
    rw [IsScalarTower.algebraMap_apply F R (Polynomial R), Polynomial.algebraMap_eq,
      Polynomial.natDegree_C]
  exact (Polynomial.natDegree_mul_le).trans (by rw [halg, zero_add]; exact hLpow ℓ m)

private noncomputable def awInA {F : Type*} (m d j : ℕ) :
    SPFormula F ((m + 1) + (d + 1) + (d + 1)) :=
  if hj : j < m + 1 then .input ((Fin.castAdd (d + 1) ⟨j, hj⟩).castAdd (d + 1)) else SPFormula.zero

private noncomputable def awInG {F : Type*} (m d s : ℕ) :
    SPFormula F ((m + 1) + (d + 1) + (d + 1)) :=
  if hs : s < d + 1 then .input ((Fin.natAdd (m + 1) ⟨s, hs⟩).castAdd (d + 1)) else SPFormula.zero

private noncomputable def awInH {F : Type*} (m d s : ℕ) :
    SPFormula F ((m + 1) + (d + 1) + (d + 1)) :=
  if hs : s < d + 1 then .input (Fin.natAdd ((m + 1) + (d + 1)) ⟨s, hs⟩) else SPFormula.zero

private noncomputable def awETilde {F : Type*} [Field F] (m d j : ℕ) :
    SPFormula F ((m + 1) + (d + 1) + (d + 1)) :=
  if j = 0 then SPFormula.const 1
  else if j ≤ m then
    SPFormula.add ![(-1 : F) ^ j] ![SPFormula.prodOn (range (j - 1 + 1)) fun s =>
      if s = 0 then awInA m d (m - j) else awInA m d m]
  else SPFormula.zero

private noncomputable def awRootPsumF {F : Type*} [Field F] (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1)) (j : ℕ) :
    SPFormula F ((m + 1) + (d + 1) + (d + 1)) :=
  if j = 0 then SPFormula.const (m : F)
  else if hj : j ≤ m * d then
    interpScalarFormula (hchar.natNodes (r := m * j + m) (by nlinarith)) (j - 1) fun τ =>
      SPFormula.mul ![SPFormula.sumOn (Icc 1 m)
          (fun b => (-1 : F) ^ (b - 1) * (b : F) * τ ^ (b - 1)) (awETilde m d),
        SPFormula.sumOn (range j) (fun _ => 1) fun ℓ =>
          SPFormula.prodOn (range ℓ) fun _ =>
            SPFormula.sumOn (Icc 1 m) (fun b => (-1 : F) ^ (b - 1) * τ ^ b) (awETilde m d)]
  else SPFormula.zero

/-- Universal `SPFormula` over the `(m + 1) + 2(d + 1)` formal coefficient variables computing
`[w ^ r] awPhiPoly` in product-depth at most `5`, depth at most `15`, and polynomial node count. -/
noncomputable def awUniversalFormula {F : Type*} [Field F] (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1)) (r : ℕ) :
    SPFormula F ((m + 1) + (d + 1) + (d + 1)) :=
  let K_in := (m + 1) + (d + 1) + (d + 1)
  interpScalarFormula (hchar.natNodes (r := m) (by omega)) r fun w =>
    let QkAt (k : ℕ) : SPFormula F K_in :=
      if hk : k ≤ m then
        let qkCoeff (j : ℕ) : SPFormula F K_in :=
          interpScalarFormula (hchar.natNodes (r := k * d) (by nlinarith)) j fun ζ =>
            SPFormula.prodOn (range k) fun _ => SPFormula.add ![1, w]
              ![SPFormula.sumOn (range (d + 1)) (fun s => ζ ^ s) (awInH m d),
                SPFormula.sumOn (range (d + 1)) (fun s => ζ ^ s) (awInG m d)]
        SPFormula.sumOn (range (k * d + 1)) (fun _ => 1) fun j =>
          SPFormula.prodOn (range (k * d - j + 2)) fun idx =>
            if idx = 0 then qkCoeff j else if idx = 1 then awRootPsumF m d hchar j else awInA m d m
      else SPFormula.zero
    interpScalarFormula (hchar.natNodes (r := m ^ 2) (by nlinarith)) m fun γ =>
      let LAt : SPFormula F K_in :=
        SPFormula.sumOn (Icc 1 m) (fun k => (-1 : F) ^ (k - 1) * (k : F)⁻¹ * γ ^ k) QkAt
      SPFormula.sumOn (range (m + 1)) (fun ℓ => (ℓ.factorial : F)⁻¹) fun ℓ =>
        SPFormula.prodOn (range ℓ) fun _ => LAt

theorem polynomial_awUniversalFormula {F : Type*} [Field F] (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1)) (r : ℕ) :
    (awUniversalFormula m d hchar r).polynomial =
      (awPhiPoly F m d
        (fun j => if hj : j < m + 1 then X ((Fin.castAdd (d + 1) ⟨j, hj⟩).castAdd (d + 1)) else 0)
        (fun s => if hs : s < d + 1 then X ((Fin.natAdd (m + 1) ⟨s, hs⟩).castAdd (d + 1)) else 0)
        (fun s => if hs : s < d + 1 then X (Fin.natAdd ((m + 1) + (d +
          1)) ⟨s, hs⟩) else 0)).coeff r := by
  let K_in := (m + 1) + (d + 1) + (d + 1)
  set aP : ℕ → MvPolynomial (Fin K_in) F := fun j =>
    if hj : j < m + 1 then X ((Fin.castAdd (d + 1) ⟨j, hj⟩).castAdd (d + 1)) else 0
  set gP : ℕ → MvPolynomial (Fin K_in) F := fun s =>
    if hs : s < d + 1 then X ((Fin.natAdd (m + 1) ⟨s, hs⟩).castAdd (d + 1)) else 0
  set hP : ℕ → MvPolynomial (Fin K_in) F := fun s =>
    if hs : s < d + 1 then X (Fin.natAdd ((m + 1) + (d + 1)) ⟨s, hs⟩) else 0
  have hinA (j : ℕ) : (awInA m d j : SPFormula F K_in).polynomial = aP j := by
    dsimp only [awInA, aP]; split_ifs <;> simp
  have hinG (s : ℕ) : (awInG m d s : SPFormula F K_in).polynomial = gP s := by
    dsimp only [awInG, gP]; split_ifs <;> simp
  have hinH (s : ℕ) : (awInH m d s : SPFormula F K_in).polynomial = hP s := by
    dsimp only [awInH, hP]; split_ifs <;> simp
  let eVal (j : ℕ) : MvPolynomial (Fin K_in) F :=
    if j = 0 then 1 else (-1) ^ j * aP m ^ (j - 1) * aP (m - j)
  have heTilde (j : ℕ) (hj : j ≤ m) : (awETilde m d j : SPFormula F K_in).polynomial = eVal j := by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [awETilde, eVal]
    · simp only [awETilde, eVal, ite_eq_right hj0, ite_eq_left hj, SPFormula.polynomial_add,
        Fin.sum_univ_one, Matrix.cons_val_zero, SPFormula.polynomial_prodOn]
      have hprod : ∏ s ∈ range (j - 1 + 1),
          (if s = 0 then awInA m d (m - j) else awInA (F := F) m d m).polynomial =
          aP m ^ (j - 1) * aP (m - j) := by
        rw [prod_range_succ']; simp only [↓reduceIte, Nat.succ_ne_zero, hinA, prod_const,
          card_range]
      rw [hprod, map_pow, map_neg, map_one]; ring
  let rootPsumP (j : ℕ) : MvPolynomial (Fin K_in) F :=
    if j = 0 then (m : MvPolynomial (Fin K_in) F) else (esymmToPsumPoly m aP j).coeff (j - 1)
  have hrootPsumF (j : ℕ) (hj : j ≤ m * d) :
      (awRootPsumF m d hchar j).polynomial = rootPsumP j := by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [awRootPsumF, rootPsumP]
    · simp only [awRootPsumF, rootPsumP, ite_eq_right hj0, dite_eq_left hj]
      refine polynomial_interpScalarFormula _ (j - 1)
        (natDegree_monicEsymmToPsumPoly_le m eVal j) fun τ => ?_
      unfold esymmToPsumPoly monicEsymmToPsumPoly
      dsimp only
      simp only [SPFormula.polynomial_mul, Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, SPFormula.polynomial_sumOn,
        SPFormula.polynomial_prodOn, prod_const, card_range, Polynomial.eval_mul,
        Polynomial.eval_neg, Polynomial.eval_finsetSum, Polynomial.eval_pow, map_one, one_mul]
      congr 1
      · have hder : (1 - ∑ b ∈ Icc 1 m,
            Polynomial.C ((-1) ^ (b - 1) * eVal b) * Polynomial.X ^ b).derivative =
            -∑ b ∈ Icc 1 m,
              Polynomial.C ((-1) ^ (b - 1) * (b : MvPolynomial (Fin K_in) F) * eVal b) *
                Polynomial.X ^ (b - 1) := by
          rw [Polynomial.derivative_sub, Polynomial.derivative_one, zero_sub, map_sum]
          congr 1; refine sum_congr rfl fun b _ => ?_
          rw [Polynomial.derivative_C_mul_X_pow]; congr 2; ring
        dsimp only [eVal] at hder
        rw [hder, Polynomial.eval_neg, neg_neg, Polynomial.eval_finsetSum]
        refine sum_congr rfl fun b hb => ?_
        rw [heTilde b (mem_Icc.1 hb).2]; dsimp only [eVal]
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        simp only [map_mul, map_pow, map_neg, map_one, map_natCast]; ring
      · refine sum_congr rfl fun ℓ _ => ?_
        congr 1; refine sum_congr rfl fun b hb => ?_
        rw [heTilde b (mem_Icc.1 hb).2]; dsimp only [eVal]
        rw [Polynomial.eval_C, Polynomial.eval_X]
        simp only [map_mul, map_pow, map_neg, map_one]; ring
  unfold awUniversalFormula
  refine polynomial_interpScalarFormula _ r (natDegree_awPhiPoly_le F m d aP gP hP) fun w => ?_
  let evW : Polynomial (MvPolynomial (Fin K_in) F) →ₐ[F] MvPolynomial (Fin K_in) F :=
    (Polynomial.aeval (C w : MvPolynomial (Fin K_in) F)).restrictScalars F
  have hevWC (x : MvPolynomial (Fin K_in) F) : evW (Polynomial.C x) = x :=
    Polynomial.aeval_C _ _
  let qPolyR : Polynomial (Polynomial (MvPolynomial (Fin K_in) F)) :=
    ∑ s ∈ range (d + 1),
      Polynomial.C (Polynomial.C (hP s) + Polynomial.C (gP s) * Polynomial.X) * Polynomial.X ^ s
  let qAtW : Polynomial (MvPolynomial (Fin K_in) F) :=
    ∑ s ∈ range (d + 1), Polynomial.C (hP s + C w * gP s) * Polynomial.X ^ s
  have hqW : qPolyR.map evW.toRingHom = qAtW := by
    simp only [qPolyR, qAtW, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X]
    refine sum_congr rfl fun s _ => ?_
    congr 2
    simp [evW, mul_comm (C w)]
  have hqW_deg (k : ℕ) : (qAtW ^ k).natDegree ≤ k * d := by
    refine (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left k ?_)
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (mem_range_succ_iff.1 hs)
  let Q : ℕ → Polynomial (MvPolynomial (Fin K_in) F) := fun k =>
    ∑ j ∈ range (k * d + 1),
      (qPolyR ^ k).coeff j * Polynomial.C (aP m ^ (k * d - j) * rootPsumP j)
  let Qw (k : ℕ) : MvPolynomial (Fin K_in) F := evW (Q k)
  have hPhi_ev : (awPhiPoly F m d aP gP hP).eval (C w) =
      (psumToEsymmPoly F m Qw).coeff m := by
    change evW.toRingHom
      ((psumToEsymmPoly F (R := Polynomial (MvPolynomial (Fin K_in) F)) m Q).coeff m) = _
    have hm_poly :
        (psumToEsymmPoly F (R := Polynomial (MvPolynomial (Fin K_in) F)) m Q).map evW.toRingHom =
          psumToEsymmPoly F m Qw := by
      simp only [psumToEsymmPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X]
      refine sum_congr rfl fun ℓ _ => ?_
      congr 1
      · congr 1
        exact evW.commutes _
      · congr 1
        refine sum_congr rfl fun k _ => ?_
        congr 2
        change evW (_ * Q k) = _ * Qw k
        rw [map_mul, evW.commutes]
    rw [← Polynomial.coeff_map, hm_poly]
  have hpsum_deg : (psumToEsymmPoly F m Qw).natDegree ≤ m ^ 2 := by
    unfold psumToEsymmPoly
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun ℓ hℓ => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_pow_le).trans ?_
    have hLdeg : (∑ k ∈ Icc 1 m,
        Polynomial.C (algebraMap F (MvPolynomial (Fin K_in) F)
          ((-1 : F) ^ (k - 1) * (k : F)⁻¹) * Qw k) * Polynomial.X ^ k).natDegree ≤ m :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (mem_Icc.1 hk).2
    have hℓm : ℓ ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hℓ)
    nlinarith
  rw [hPhi_ev]
  refine polynomial_interpScalarFormula _ m hpsum_deg fun γ => ?_
  simp only [psumToEsymmPoly, SPFormula.polynomial_sumOn, SPFormula.polynomial_prodOn,
    prod_const, card_range, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, algebraMap_eq]
  refine sum_congr rfl fun ℓ _ => ?_
  congr 2
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨hk1, hkm⟩ := mem_Icc.1 hk
  simp only [dite_eq_left hkm, SPFormula.polynomial_sumOn, SPFormula.polynomial_prodOn]
  have hQk_eq :
      (∑ j ∈ range (k * d + 1),
        C 1 * ∏ idx ∈ range (k * d - j + 2),
          (if idx = 0 then
            interpScalarFormula (hchar.natNodes (r := k * d) (by nlinarith)) j fun ζ =>
              SPFormula.prodOn (range k) fun _ =>
                SPFormula.add ![1, w]
                  ![SPFormula.sumOn (range (d + 1)) (fun s => ζ ^ s) (awInH m d),
                    SPFormula.sumOn (range (d + 1)) (fun s => ζ ^ s) (awInG m d)]
           else if idx = 1 then awRootPsumF m d hchar j else awInA m d m).polynomial) = Qw k := by
    simp only [Qw, Q, map_sum, map_mul, hevWC, map_one, one_mul]
    refine sum_congr rfl fun j hj => ?_
    have hjd : j ≤ k * d := mem_range_succ_iff.1 hj
    have hcoeff_j :
        (interpScalarFormula (hchar.natNodes (r := k * d) (by nlinarith)) j fun ζ =>
          SPFormula.prodOn (range k) fun _ =>
            SPFormula.add ![1, w]
              ![SPFormula.sumOn (range (d + 1)) (fun s => ζ ^ s) (awInH m d),
                SPFormula.sumOn (range (d + 1)) (fun s => ζ ^ s) (awInG m d)]).polynomial =
          evW ((qPolyR ^ k).coeff j) := by
      have hmap_j : evW ((qPolyR ^ k).coeff j) = (qAtW ^ k).coeff j := by
        change evW.toRingHom ((qPolyR ^ k).coeff j) = _
        rw [← hqW, ← Polynomial.map_pow, Polynomial.coeff_map]
      rw [hmap_j]
      refine polynomial_interpScalarFormula _ j (hqW_deg k) fun ζ => ?_
      dsimp only [qAtW]
      rw [Polynomial.eval_pow, Polynomial.eval_finsetSum]
      simp only [SPFormula.polynomial_prodOn, prod_const, card_range, SPFormula.polynomial_add,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, SPFormula.polynomial_sumOn,
        hinH, hinG, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, map_one, one_mul, mul_sum]
      congr 1
      rw [← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      rw [map_pow]
      ring
    have hprod_idx :
        ∏ idx ∈ range (k * d - j + 2),
          (if idx = 0 then
            interpScalarFormula (hchar.natNodes (r := k * d) (by nlinarith)) j fun ζ =>
              SPFormula.prodOn (range k) fun _ =>
                SPFormula.add ![1, w]
                  ![SPFormula.sumOn (range (d + 1)) (fun s => ζ ^ s) (awInH m d),
                    SPFormula.sumOn (range (d + 1)) (fun s => ζ ^ s) (awInG m d)]
           else if idx = 1 then awRootPsumF m d hchar j else awInA m d m).polynomial =
          evW ((qPolyR ^ k).coeff j) * (aP m ^ (k * d - j) * rootPsumP j) := by
      rw [show k * d - j + 2 = (k * d - j + 1) + 1 by omega, prod_range_succ',
        show k * d - j + 1 = (k * d - j) + 1 by omega, prod_range_succ']
      have htail : ∏ x ∈ range (k * d - j),
          (if x + 1 + 1 = 0 then
            interpScalarFormula (hchar.natNodes (r := k * d) (by nlinarith)) j fun ζ =>
              SPFormula.prodOn (range k) fun _ =>
                SPFormula.add ![1, w]
                  ![SPFormula.sumOn (range (d + 1)) (fun s => ζ ^ s) (awInH m d),
                    SPFormula.sumOn (range (d + 1)) (fun s => ζ ^ s) (awInG m d)]
           else if x + 1 + 1 = 1 then awRootPsumF m d hchar j else awInA m d m).polynomial =
          aP m ^ (k * d - j) := by
        calc _ = ∏ _x ∈ range (k * d - j), aP m :=
              prod_congr rfl fun x _ => by
                rw [ite_eq_right (by omega), ite_eq_right (by omega), hinA]
          _ = aP m ^ (k * d - j) := by rw [prod_const, card_range]
      rw [htail]
      simp only [Nat.reduceAdd, one_ne_zero, ↓reduceIte, hcoeff_j,
        hrootPsumF j (hjd.trans (Nat.mul_le_mul_right d hkm))]
      ring
    exact hprod_idx
  rw [hQk_eq, map_mul, map_pow]; ring

theorem productDepth_awUniversalFormula_le {F : Type*} [Field F] (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1)) (r : ℕ) :
    (awUniversalFormula m d hchar r).productDepth ≤ 5 := by
  have hinA (j : ℕ) : (awInA m d j : SPFormula F _).productDepth = 0 := by
    by_cases hj : j < m + 1 <;> simp [awInA, hj]
  have hinG (s : ℕ) : (awInG m d s : SPFormula F _).productDepth = 0 := by
    by_cases hs : s < d + 1 <;> simp [awInG, hs]
  have hinH (s : ℕ) : (awInH m d s : SPFormula F _).productDepth = 0 := by
    by_cases hs : s < d + 1 <;> simp [awInH, hs]
  have heTilde (j : ℕ) : (awETilde m d j : SPFormula F _).productDepth ≤ 1 := by
    unfold awETilde
    split_ifs
    · simp
    · simp only [SPFormula.productDepth_add, Fin.forall_fin_one, Finset.sup_le_iff, mem_univ,
        forall_true_left, Matrix.cons_val_zero]
      exact SPFormula.productDepth_prodOn_le fun s _ => by split_ifs <;> simp [hinA]
    · simp
  unfold awUniversalFormula
  refine productDepth_interpScalarFormula_le _ r fun w => ?_
  refine productDepth_interpScalarFormula_le _ m fun γ => ?_
  refine SPFormula.productDepth_sumOn_le _ fun ℓ _ => ?_
  refine SPFormula.productDepth_prodOn_le fun _ _ => ?_
  refine SPFormula.productDepth_sumOn_le _ fun k _ => ?_
  split_ifs with hk
  · refine SPFormula.productDepth_sumOn_le _ fun j _ => ?_
    refine SPFormula.productDepth_prodOn_le fun idx _ => ?_
    split_ifs with h0 h1
    · refine (productDepth_interpScalarFormula_le _ j (Δ := 1) fun ζ => ?_).trans (by omega)
      refine SPFormula.productDepth_prodOn_le fun _ _ => ?_
      simp only [SPFormula.productDepth_add, Finset.sup_le_iff, mem_univ, forall_true_left,
        Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨SPFormula.productDepth_sumOn_le _ fun s _ => (hinH s).le,
        SPFormula.productDepth_sumOn_le _ fun s _ => (hinG s).le⟩
    · unfold awRootPsumF
      split_ifs
      · simp
      · refine productDepth_interpScalarFormula_le _ (j - 1) fun τ => ?_
        rw [SPFormula.productDepth_mul]
        refine Nat.add_le_add_right ?_ 1
        simp only [Finset.sup_le_iff, mem_univ, forall_true_left, Fin.forall_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        refine ⟨(SPFormula.productDepth_sumOn_le _ fun b _ => heTilde b).trans (by omega), ?_⟩
        refine SPFormula.productDepth_sumOn_le _ fun ℓ' _ => ?_
        refine SPFormula.productDepth_prodOn_le fun _ _ => ?_
        exact SPFormula.productDepth_sumOn_le _ fun b _ => heTilde b
      · simp
    · simp [hinA]
  · simp

theorem depth_awUniversalFormula_le {F : Type*} [Field F] (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1)) (r : ℕ) :
    (awUniversalFormula m d hchar r).depth ≤ 15 := by
  have hinA (j : ℕ) : (awInA m d j : SPFormula F _).depth ≤ 1 := by
    by_cases hj : j < m + 1 <;> simp [awInA, hj, SPFormula.zero, Formula.depth_gate]
  have hinG (s : ℕ) : (awInG m d s : SPFormula F _).depth ≤ 1 := by
    by_cases hs : s < d + 1 <;> simp [awInG, hs, SPFormula.zero, Formula.depth_gate]
  have hinH (s : ℕ) : (awInH m d s : SPFormula F _).depth ≤ 1 := by
    by_cases hs : s < d + 1 <;> simp [awInH, hs, SPFormula.zero, Formula.depth_gate]
  have heTilde (j : ℕ) : (awETilde m d j : SPFormula F _).depth ≤ 3 := by
    unfold awETilde
    split_ifs
    · simp [SPFormula.const, Formula.depth_gate]
    · rw [SPFormula.add, Formula.depth_gate]
      refine Nat.add_le_add_right ?_ 1
      simp only [Finset.sup_le_iff, mem_univ, forall_true_left, Fin.forall_fin_one,
        Matrix.cons_val_zero]
      refine depth_prodOnFormula_le (D := 1) fun s _ => ?_
      split_ifs <;> exact hinA _
    · simp [SPFormula.zero, Formula.depth_gate]
  unfold awUniversalFormula
  refine depth_interpScalarFormula_le _ r (B := 14) fun w => ?_
  refine depth_interpScalarFormula_le _ m (B := 13) fun γ => ?_
  refine depth_sumOnFormula_le _ (D := 12) fun ℓ _ => ?_
  refine depth_prodOnFormula_le (D := 11) fun _ _ => ?_
  refine depth_sumOnFormula_le _ (D := 10) fun k _ => ?_
  split_ifs with hk
  · refine depth_sumOnFormula_le _ (D := 9) fun j _ => ?_
    refine depth_prodOnFormula_le (D := 8) fun idx _ => ?_
    split_ifs with h0 h1
    · refine (depth_interpScalarFormula_le _ j (B := 4) fun ζ => ?_).trans (by omega)
      refine depth_prodOnFormula_le (D := 3) fun _ _ => ?_
      rw [SPFormula.add, Formula.depth_gate]
      refine Nat.add_le_add_right ?_ 1
      simp only [Finset.sup_le_iff, mem_univ, forall_true_left, Fin.forall_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨depth_sumOnFormula_le _ (D := 1) fun s _ => hinH s,
        depth_sumOnFormula_le _ (D := 1) fun s _ => hinG s⟩
    · unfold awRootPsumF
      split_ifs
      · simp [SPFormula.const, Formula.depth_gate]
      · refine depth_interpScalarFormula_le _ (j - 1) (B := 7) fun τ => ?_
        rw [SPFormula.mul, Formula.depth_gate]
        refine Nat.add_le_add_right ?_ 1
        simp only [Finset.sup_le_iff, mem_univ, forall_true_left, Fin.forall_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        refine ⟨(depth_sumOnFormula_le _ (D := 3) fun b _ => heTilde b).trans (by omega), ?_⟩
        refine depth_sumOnFormula_le _ (D := 5) fun ℓ' _ => ?_
        refine depth_prodOnFormula_le (D := 4) fun _ _ => ?_
        exact depth_sumOnFormula_le _ (D := 3) fun b _ => heTilde b
      · simp [SPFormula.zero, Formula.depth_gate]
    · exact (hinA m).trans (by omega)
  · simp [SPFormula.zero, Formula.depth_gate]

theorem nodeCount_awUniversalFormula_le {F : Type*} [Field F] (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1)) (r : ℕ) :
    (awUniversalFormula m d hchar r).nodeCount ≤ awUniversalCost m d := by
  set M := m + d + 3
  have hM3 : 3 ≤ M := by omega
  have hMpos : 0 < M := by omega
  have hmM : m + 1 ≤ M := by omega
  have hdM : d + 1 ≤ M := by omega
  let K_in := (m + 1) + (d + 1) + (d + 1)
  have hinA (j : ℕ) : (awInA m d j : SPFormula F K_in).nodeCount = 1 := by
    by_cases hj : j < m + 1 <;> simp [awInA, hj]
  have hinG (s : ℕ) : (awInG m d s : SPFormula F K_in).nodeCount = 1 := by
    by_cases hs : s < d + 1 <;> simp [awInG, hs]
  have hinH (s : ℕ) : (awInH m d s : SPFormula F K_in).nodeCount = 1 := by
    by_cases hs : s < d + 1 <;> simp [awInH, hs]
  have heTilde (j : ℕ) : (awETilde m d j : SPFormula F K_in).nodeCount ≤ M := by
    unfold awETilde; split_ifs with h0 hjm
    · simp; omega
    · rw [SPFormula.add, Formula.nodeCount_gate, Fin.sum_univ_one, Matrix.cons_val_zero,
        SPFormula.nodeCount_prodOn]
      have hs : ∑ s ∈ range (j - 1 + 1),
          (if s = 0 then awInA m d (m - j) else awInA (F := F) m d m).nodeCount = j - 1 + 1 := by
        calc _ = ∑ _s ∈ range (j - 1 + 1), 1 :=
              sum_congr rfl fun s _ => by split_ifs <;> simp [hinA]
          _ = j - 1 + 1 := by rw [sum_const, card_range, smul_eq_mul, mul_one]
      rw [hs]; omega
    · simp; omega
  have hM2 : m * m + 1 ≤ M ^ 2 := by nlinarith
  have hmdM2 : m * d + 1 ≤ M ^ 2 := by nlinarith
  have hrootPsumF (j : ℕ) : (awRootPsumF m d hchar j).nodeCount ≤ M ^ 10 := by
    unfold awRootPsumF; split_ifs with h0 hj
    · simp only [SPFormula.const, Formula.nodeCount_gate, univ_eq_empty, sum_empty, zero_add]
      exact Nat.one_le_pow 10 M hMpos
    · have hlin (c : ℕ → F) :
          (SPFormula.sumOn (Icc 1 m) c (awETilde m d)).nodeCount ≤ M ^ 2 := by
        rw [SPFormula.nodeCount_sumOn]
        have hs : ∑ b ∈ Icc 1 m, (awETilde m d b : SPFormula F K_in).nodeCount ≤ m * M := by
          calc _ ≤ ∑ _b ∈ Icc 1 m, M := sum_le_sum fun b _ => heTilde b
            _ = #(Icc 1 m) * M := by rw [sum_const, smul_eq_mul]
            _ ≤ m * M := Nat.mul_le_mul_right M (by simp)
        nlinarith
      have hbody : ∀ τ : F,
          (SPFormula.mul ![SPFormula.sumOn (Icc 1 m)
                (fun b => (-1 : F) ^ (b - 1) * (b : F) * τ ^ (b - 1)) (awETilde m d),
              SPFormula.sumOn (range j) (fun _ => 1) fun ℓ =>
                SPFormula.prodOn (range ℓ) fun _ =>
                  SPFormula.sumOn (Icc 1 m) (fun b => (-1 : F) ^ (b - 1) * τ ^ b)
                    (awETilde m d)]).nodeCount ≤ 2 * M ^ 6 := by
        intro τ; rw [SPFormula.mul, Formula.nodeCount_gate, Fin.sum_univ_two]
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have h1 := hlin (fun b => (-1 : F) ^ (b - 1) * (b : F) * τ ^ (b - 1))
        have h2 := hlin (fun b => (-1 : F) ^ (b - 1) * τ ^ b)
        have hgeom : (SPFormula.sumOn (range j) (fun _ => (1 : F)) fun ℓ =>
              SPFormula.prodOn (range ℓ) fun _ => SPFormula.sumOn (Icc 1 m)
                (fun b => (-1 : F) ^ (b - 1) * τ ^ b) (awETilde m d)).nodeCount ≤
              M ^ 6 + M ^ 4 := by
          rw [SPFormula.nodeCount_sumOn]
          have hjM2 : j ≤ M ^ 2 := hj.trans (by nlinarith)
          have hterm : ∀ ℓ ∈ range j, (SPFormula.prodOn (range ℓ) fun _ =>
                SPFormula.sumOn (Icc 1 m) (fun b => (-1 : F) ^ (b - 1) * τ ^ b)
                  (awETilde m d)).nodeCount ≤ M ^ 4 + 1 := by
            intro ℓ hℓ; rw [SPFormula.nodeCount_prodOn, sum_const, card_range, smul_eq_mul]
            have hℓM2 : ℓ ≤ M ^ 2 := (Nat.le_of_lt (mem_range.1 hℓ)).trans hjM2
            have := Nat.mul_le_mul hℓM2 h2; nlinarith
          have hsum_j : ∑ ℓ ∈ range j, (SPFormula.prodOn (range ℓ) fun _ =>
                SPFormula.sumOn (Icc 1 m) (fun b => (-1 : F) ^ (b - 1) * τ ^ b)
                  (awETilde m d)).nodeCount ≤ M ^ 2 * (M ^ 4 + 1) := by
            calc _ ≤ ∑ _ℓ ∈ range j, (M ^ 4 + 1) := sum_le_sum hterm
              _ = j * (M ^ 4 + 1) := by rw [sum_const, card_range, smul_eq_mul]
              _ ≤ M ^ 2 * (M ^ 4 + 1) := Nat.mul_le_mul_right _ hjM2
          nlinarith [Nat.one_le_pow 4 M hMpos]
        have hM2_le : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right hMpos (by omega)
        have hM4_le : 3 * M ^ 4 ≤ M ^ 6 := by
          calc 3 * M ^ 4 ≤ M ^ 2 * M ^ 4 := Nat.mul_le_mul_right _ (by nlinarith)
            _ = M ^ 6 := by rw [← pow_add]
        have := Nat.one_le_pow 4 M hMpos; linarith
      have hnodesT : m * j + m + 1 ≤ M ^ 3 :=
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left m hj) m) 1).trans
          (by nlinarith)
      calc (interpScalarFormula _ (j - 1) _).nodeCount
          ≤ (m * j + m + 1) * (2 * M ^ 6) + 1 := nodeCount_interpScalarFormula_le _ _ hbody
        _ ≤ M ^ 3 * (2 * M ^ 6) + 1 := by gcongr
        _ = 2 * M ^ 9 + 1 := by rw [mul_left_comm, ← pow_add]
        _ ≤ M * M ^ 9 := by nlinarith [Nat.one_le_pow 9 M hMpos]
        _ = M ^ 10 := by rw [← pow_succ']
    · simp only [SPFormula.zero, Formula.nodeCount_gate, univ_eq_empty,
        sum_empty, zero_add]
      exact Nat.one_le_pow 10 M hMpos
  unfold awUniversalFormula
  refine (nodeCount_interpScalarFormula_le _ r (S := 4 * M ^ 17) fun w => ?_).trans ?_
  · let QkAt (k : ℕ) : SPFormula F K_in :=
      if hk : k ≤ m then
        let qkCoeff (j : ℕ) : SPFormula F K_in :=
          interpScalarFormula (hchar.natNodes (r := k * d) (by nlinarith)) j fun ζ =>
            SPFormula.prodOn (range k) fun _ =>
              SPFormula.add ![1, w] ![SPFormula.sumOn (range (d + 1)) (fun s => ζ ^ s) (awInH m d),
                SPFormula.sumOn (range (d + 1)) (fun s => ζ ^ s) (awInG m d)]
        SPFormula.sumOn (range (k * d + 1)) (fun _ => 1) fun j =>
          SPFormula.prodOn (range (k * d - j + 2)) fun idx =>
            if idx = 0 then qkCoeff j else if idx = 1 then awRootPsumF m d hchar j else awInA m d m
      else SPFormula.zero
    have hQk (k : ℕ) : (QkAt k).nodeCount ≤ 2 * M ^ 12 := by
      dsimp only [QkAt]; split_ifs with hk
      · have hkdM2 : k * d + 1 ≤ M ^ 2 := by nlinarith
        have hqkCoeff (j : ℕ) :
            (interpScalarFormula (hchar.natNodes (r := k * d) (by nlinarith)) j fun ζ =>
              SPFormula.prodOn (range k) fun _ => SPFormula.add ![1, w]
                ![SPFormula.sumOn (range (d + 1)) (fun s => ζ ^ s) (awInH m d),
                  SPFormula.sumOn (range (d + 1)) (fun s => ζ ^ s) (awInG m d)]).nodeCount ≤
              3 * M ^ 4 := by
          have hqpow : ∀ ζ : F, (SPFormula.prodOn (range k) fun _ => SPFormula.add ![1, w]
                ![SPFormula.sumOn (range (d + 1)) (fun s => ζ ^ s) (awInH m d),
                  SPFormula.sumOn (range (d + 1)) (fun s => ζ ^ s) (awInG m d)]).nodeCount ≤
                2 * M ^ 2 + 1 := by
            intro ζ; rw [SPFormula.nodeCount_prodOn, sum_const, card_range, smul_eq_mul]
            have hqAt : (SPFormula.add ![1, w]
                ![SPFormula.sumOn (range (d + 1)) (fun s => ζ ^ s) (awInH m d),
                  SPFormula.sumOn (range (d + 1)) (fun s => ζ ^ s) (awInG m d)]).nodeCount ≤
                2 * M := by
              rw [SPFormula.add, Formula.nodeCount_gate, Fin.sum_univ_two]
              dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
              rw [SPFormula.nodeCount_sumOn, SPFormula.nodeCount_sumOn]
              have hsH : ∑ s ∈ range (d + 1), (awInH m d s : SPFormula F K_in).nodeCount = d + 1 :=
                by simp [hinH]
              have hsG : ∑ s ∈ range (d + 1), (awInG m d s : SPFormula F K_in).nodeCount = d + 1 :=
                by simp [hinG]
              rw [hsH, hsG]; omega
            have := Nat.mul_le_mul (by omega : k ≤ M) hqAt; nlinarith
          calc _ ≤ (k * d + 1) * (2 * M ^ 2 + 1) + 1 := nodeCount_interpScalarFormula_le _ _ hqpow
            _ ≤ M ^ 2 * (2 * M ^ 2 + 1) + 1 := by gcongr
            _ ≤ 3 * M ^ 4 := by nlinarith [Nat.one_le_pow 2 M hMpos]
        rw [SPFormula.nodeCount_sumOn]
        have hprod_j : ∀ j ∈ range (k * d + 1),
            (SPFormula.prodOn (range (k * d - j + 2)) fun idx =>
              if idx = 0 then
                interpScalarFormula (hchar.natNodes (r := k * d) (by nlinarith)) j fun ζ =>
                  SPFormula.prodOn (range k) fun _ => SPFormula.add ![1, w]
                    ![SPFormula.sumOn (range (d + 1)) (fun s => ζ ^ s) (awInH m d),
                      SPFormula.sumOn (range (d + 1)) (fun s => ζ ^ s) (awInG m d)]
              else if idx = 1 then awRootPsumF m d hchar j else awInA m d m).nodeCount ≤
              M ^ 10 + 4 * M ^ 4 := by
          intro j hj; have hjd : j ≤ k * d := mem_range_succ_iff.1 hj
          rw [SPFormula.nodeCount_prodOn,
            show k * d - j + 2 = (k * d - j + 1) + 1 by omega, sum_range_succ',
            show k * d - j + 1 = (k * d - j) + 1 by omega, sum_range_succ']
          simp only [↓reduceIte, Nat.succ_ne_zero]
          have htail : ∑ x ∈ range (k * d - j),
              (if x + 1 + 1 = 1 then awRootPsumF m d hchar j else awInA m d m).nodeCount =
              k * d - j := by
            calc _ = ∑ _x ∈ range (k * d - j), 1 :=
                  sum_congr rfl fun x _ => by rw [ite_eq_right (by omega), hinA]
              _ = k * d - j := by rw [sum_const, card_range, smul_eq_mul, mul_one]
          rw [htail]
          have := hqkCoeff j; have := hrootPsumF j
          have : k * d - j ≤ M ^ 2 := by omega
          have : M ^ 2 + 1 ≤ M ^ 4 := by nlinarith
          linarith
        have hsum_j : ∑ j ∈ range (k * d + 1),
            (SPFormula.prodOn (range (k * d - j + 2)) fun idx =>
              if idx = 0 then
                interpScalarFormula (hchar.natNodes (r := k * d) (by nlinarith)) j fun ζ =>
                  SPFormula.prodOn (range k) fun _ =>
                    SPFormula.add ![1, w]
                      ![SPFormula.sumOn (range (d + 1)) (fun s => ζ ^ s) (awInH m d),
                        SPFormula.sumOn (range (d + 1)) (fun s => ζ ^ s) (awInG m d)]
              else if idx = 1 then awRootPsumF m d hchar j else awInA m d m).nodeCount ≤
            M ^ 2 * (M ^ 10 + 4 * M ^ 4) := by
          calc _ ≤ ∑ _j ∈ range (k * d + 1), (M ^ 10 + 4 * M ^ 4) := sum_le_sum hprod_j
            _ = (k * d + 1) * (M ^ 10 + 4 * M ^ 4) := by rw [sum_const, card_range, smul_eq_mul]
            _ ≤ M ^ 2 * (M ^ 10 + 4 * M ^ 4) := Nat.mul_le_mul_right _ hkdM2
        have hM6_le12 : 4 * M ^ 6 + 1 ≤ M ^ 12 := by
          have : M ^ 6 * 9 ≤ M ^ 6 * M ^ 6 :=
            Nat.mul_le_mul_left (M ^ 6) (by nlinarith [Nat.one_le_pow 4 M hMpos])
          have h1 : 1 ≤ M ^ 6 := Nat.one_le_pow 6 M hMpos
          linarith [show M ^ 6 * M ^ 6 = M ^ 12 by rw [← pow_add]]
        linarith [show M ^ 2 * (M ^ 10 + 4 * M ^ 4) = M ^ 12 + 4 * M ^ 6 by
          rw [mul_add, ← pow_add, mul_left_comm, ← pow_add]]
      · simp; nlinarith [Nat.one_le_pow 12 M hMpos]
    refine (nodeCount_interpScalarFormula_le _ m (S := 3 * M ^ 15) fun γ => ?_).trans ?_
    · let LAt : SPFormula F K_in :=
        SPFormula.sumOn (Icc 1 m) (fun k => (-1 : F) ^ (k - 1) * (k : F)⁻¹ * γ ^ k) QkAt
      have hLAt : LAt.nodeCount ≤ 2 * M ^ 13 := by
        rw [show LAt = _ from rfl, SPFormula.nodeCount_sumOn]
        have hs : ∑ k ∈ Icc 1 m, (QkAt k).nodeCount ≤ m * (2 * M ^ 12) := by
          calc _ ≤ ∑ _k ∈ Icc 1 m, 2 * M ^ 12 := sum_le_sum fun k _ => hQk k
            _ = #(Icc 1 m) * (2 * M ^ 12) := by rw [sum_const, smul_eq_mul]
            _ ≤ m * (2 * M ^ 12) := Nat.mul_le_mul_right _ (by simp)
        have hm2 : m * (2 * M ^ 12) + 1 ≤ 2 * M ^ 13 := by
          calc m * (2 * M ^ 12) + 1 ≤ (M - 1) * (2 * M ^ 12) + 2 * M ^ 12 :=
                Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
                  (by linarith [Nat.one_le_pow 12 M hMpos])
            _ = (M - 1 + 1) * (2 * M ^ 12) := (Nat.succ_mul _ _).symm
            _ = 2 * M ^ 13 := by rw [Nat.sub_add_cancel (by omega), mul_left_comm, ← pow_succ']
        linarith
      change (SPFormula.sumOn (range (m + 1)) (fun ℓ => (ℓ.factorial : F)⁻¹) fun ℓ =>
        SPFormula.prodOn (range ℓ) fun _ => LAt).nodeCount ≤ 3 * M ^ 15
      rw [SPFormula.nodeCount_sumOn]
      have hterm : ∀ ℓ ∈ range (m + 1),
          (SPFormula.prodOn (range ℓ) fun _ => LAt).nodeCount ≤ 2 * M ^ 14 := by
        intro ℓ hℓ
        rw [SPFormula.nodeCount_prodOn, sum_const, card_range, smul_eq_mul]
        have hℓM : ℓ + 1 ≤ M := (mem_range.1 hℓ).trans_le hmM
        have hmul := Nat.mul_le_mul (by omega : ℓ ≤ M - 1) hLAt
        have hsub : (M - 1) * (2 * M ^ 13) + 1 ≤ 2 * M ^ 14 := by
          calc (M - 1) * (2 * M ^ 13) + 1 ≤ (M - 1) * (2 * M ^ 13) + 2 * M ^ 13 :=
                Nat.add_le_add_left (by linarith [Nat.one_le_pow 13 M hMpos]) _
            _ = (M - 1 + 1) * (2 * M ^ 13) := (Nat.succ_mul _ _).symm
            _ = 2 * M ^ 14 := by rw [Nat.sub_add_cancel (by omega), mul_left_comm, ← pow_succ']
        linarith
      have hsum_ℓ : ∑ ℓ ∈ range (m + 1),
          (SPFormula.prodOn (range ℓ) fun _ => LAt).nodeCount ≤ M * (2 * M ^ 14) := by
        calc _ ≤ ∑ _ℓ ∈ range (m + 1), 2 * M ^ 14 := sum_le_sum hterm
          _ = (m + 1) * (2 * M ^ 14) := by rw [sum_const, card_range, smul_eq_mul]
          _ ≤ M * (2 * M ^ 14) := Nat.mul_le_mul_right _ hmM
      have hM15 : M * (2 * M ^ 14) + 1 ≤ 3 * M ^ 15 := by
        rw [mul_left_comm, ← pow_succ']
        change 2 * M ^ 15 + 1 ≤ 3 * M ^ 15
        linarith [Nat.one_le_pow 15 M hMpos]
      linarith
    · calc (m ^ 2 + 1) * (3 * M ^ 15) + 1
          ≤ M ^ 2 * (3 * M ^ 15) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ (by nlinarith)) 1
        _ = 3 * (M ^ 2 * M ^ 15) + 1 := by rw [mul_left_comm]
        _ = 3 * M ^ 17 + 1 := by rw [← pow_add]
        _ ≤ 4 * M ^ 17 := by linarith [Nat.one_le_pow 17 M hMpos]
  · calc (m + 1) * (4 * M ^ 17) + 1
        ≤ (m + 1) * (4 * M ^ 17) + 4 * M ^ 17 := by linarith [Nat.one_le_pow 17 M hMpos]
      _ = (m + 2) * (4 * M ^ 17) := (Nat.succ_mul _ _).symm
      _ ≤ M * (4 * M ^ 17) := Nat.mul_le_mul_right _ (by omega)
      _ = 4 * (M * M ^ 17) := Nat.mul_left_comm M 4 (M ^ 17)
      _ = awUniversalCost m d := by rw [← pow_succ']; rfl

/-- `SPFormula` computing `[w ^ r] awPhiPoly` by substituting `(aF, gF, hF)` into
`awUniversalFormula`. -/
noncomputable def awGeneralFormula {F : Type*} [Field F] {N : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1))
    (aF : Fin (m + 1) → SPFormula F N)
    (gF hF : Fin (d + 1) → SPFormula F N) (r : ℕ) : SPFormula F N :=
  SPFormula.substFormula (awInputs aF gF hF) (awUniversalFormula m d hchar r)

/-- `SPCircuit` computing `[w ^ r] awPhiPoly` by DAG-composing `(aC, gC, hC)` into
`(awUniversalFormula ...).toCircuit` without unfolding `(aC, gC, hC)`. -/
noncomputable def awGeneralCircuit {F : Type*} [Field F] {N : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1))
    (aC : Fin (m + 1) → SPCircuit F N)
    (gC hC : Fin (d + 1) → SPCircuit F N) (r : ℕ) : SPCircuit F N :=
  substCircuit (awInputs aC gC hC) (awUniversalFormula m d hchar r).toCircuit

private theorem aeval_awInputs_awUniversal {F : Type*} [Field F] {N : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1))
    (aP : Fin (m + 1) → MvPolynomial (Fin N) F) (gP hP : Fin (d + 1) → MvPolynomial (Fin N) F)
    (r : ℕ) :
    aeval (awInputs aP gP hP) (awUniversalFormula m d hchar r).polynomial =
      (awPhiPoly F m d
        (fun j => if hj : j < m + 1 then aP ⟨j, hj⟩ else 0)
        (fun s => if hs : s < d + 1 then gP ⟨s, hs⟩ else 0)
        (fun s => if hs : s < d + 1 then hP ⟨s, hs⟩ else 0)).coeff r := by
  let ψ : MvPolynomial (Fin ((m + 1) + (d + 1) + (d + 1))) F →ₐ[F] MvPolynomial (Fin N) F :=
    aeval (awInputs aP gP hP)
  rw [polynomial_awUniversalFormula]
  change ψ.toRingHom ((awPhiPoly F m d _ _ _).coeff r) = _
  rw [← Polynomial.coeff_map, map_awPhiPoly_algHom F ψ]
  refine congrArg (fun p : Polynomial _ => p.coeff r)
    (congr (congr (congrArg (awPhiPoly F m d)
      (funext fun j => by split_ifs <;> simp only [ψ, aeval_X, awInputs_left_left, map_zero]))
      (funext fun s => by split_ifs <;> simp only [ψ, aeval_X, awInputs_left_right, map_zero]))
      (funext fun s => by split_ifs <;> simp only [ψ, aeval_X, awInputs_right, map_zero]))

theorem polynomial_awGeneralFormula {F : Type*} [Field F] {N : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1))
    (aF : Fin (m + 1) → SPFormula F N) (gF hF : Fin (d + 1) → SPFormula F N) (r : ℕ) :
    (awGeneralFormula m d hchar aF gF hF r).polynomial =
      (awPhiPoly F m d (fun j => if hj : j < m + 1 then (aF ⟨j, hj⟩).polynomial else 0)
        (fun s => if hs : s < d + 1 then (gF ⟨s, hs⟩).polynomial else 0)
        (fun s => if hs : s < d + 1 then (hF ⟨s, hs⟩).polynomial else 0)).coeff r := by
  rw [awGeneralFormula, SPFormula.polynomial_substFormula,
    show (fun i => (awInputs aF gF hF i).polynomial) = awInputs (fun j => (aF j).polynomial)
      (fun s => (gF s).polynomial) (fun s => (hF s).polynomial) from
      funext (Fin.addCases (Fin.addCases (fun _ => by simp) (fun _ => by simp)) fun _ => by simp)]
  exact aeval_awInputs_awUniversal m d hchar _ _ _ r

theorem polynomial_awGeneralCircuit {F : Type*} [Field F] {N : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1))
    (aC : Fin (m + 1) → SPCircuit F N) (gC hC : Fin (d + 1) → SPCircuit F N) (r : ℕ) :
    (awGeneralCircuit m d hchar aC gC hC r).polynomial =
      (awPhiPoly F m d (fun j => if hj : j < m + 1 then (aC ⟨j, hj⟩).polynomial else 0)
        (fun s => if hs : s < d + 1 then (gC ⟨s, hs⟩).polynomial else 0)
        (fun s => if hs : s < d + 1 then (hC ⟨s, hs⟩).polynomial else 0)).coeff r := by
  rw [awGeneralCircuit, polynomial_substCircuit, SPCircuit.polynomial_toCircuit,
    show (fun i => (awInputs aC gC hC i).polynomial) = awInputs (fun j => (aC j).polynomial)
      (fun s => (gC s).polynomial) (fun s => (hC s).polynomial) from
      funext (Fin.addCases (Fin.addCases (fun _ => by simp) (fun _ => by simp)) fun _ => by simp)]
  exact aeval_awInputs_awUniversal m d hchar _ _ _ r

private theorem awInputs_forall_bound {α : Type*} {m d B : ℕ} (cost : α → ℕ)
    {a : Fin (m + 1) → α} {g h : Fin (d + 1) → α}
    (ha : ∀ j, cost (a j) ≤ B) (hg : ∀ s, cost (g s) ≤ B) (hh : ∀ s, cost (h s) ≤ B) :
    ∀ i, cost (awInputs a g h i) ≤ B :=
  Fin.addCases (Fin.addCases (fun j => by simpa using ha j) (fun s => by simpa using hg s))
    (fun s => by simpa using hh s)

theorem productDepth_awGeneralFormula_le {F : Type*} [Field F] {N Δ : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1))
    {aF : Fin (m + 1) → SPFormula F N} {gF hF : Fin (d + 1) → SPFormula F N}
    (ha : ∀ j, (aF j).productDepth ≤ Δ) (hg : ∀ s, (gF s).productDepth ≤ Δ)
    (hh : ∀ s, (hF s).productDepth ≤ Δ) (r : ℕ) :
    (awGeneralFormula m d hchar aF gF hF r).productDepth ≤ Δ + 5 := by
  refine (SPFormula.productDepth_substFormula_le
    (awInputs_forall_bound SPFormula.productDepth ha hg hh) _).trans ?_
  have := productDepth_awUniversalFormula_le m d hchar r; omega

theorem nodeCount_awGeneralFormula_le {F : Type*} [Field F] {N S : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1))
    {aF : Fin (m + 1) → SPFormula F N} {gF hF : Fin (d + 1) → SPFormula F N} (hS1 : 1 ≤ S)
    (ha : ∀ j, (aF j).nodeCount ≤ S) (hg : ∀ s, (gF s).nodeCount ≤ S)
    (hh : ∀ s, (hF s).nodeCount ≤ S) (r : ℕ) :
    (awGeneralFormula m d hchar aF gF hF r).nodeCount ≤ awUniversalCost m d * S :=
  (SPFormula.nodeCount_substFormula_le (awInputs_forall_bound Formula.nodeCount ha hg hh) hS1
      _).trans
    (Nat.mul_le_mul_right S (nodeCount_awUniversalFormula_le m d hchar r))

theorem productDepth_awGeneralCircuit_le {F : Type*} [Field F] {N Δ : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1))
    {aC : Fin (m + 1) → SPCircuit F N} {gC hC : Fin (d + 1) → SPCircuit F N}
    (ha : ∀ j, (aC j).productDepth ≤ Δ) (hg : ∀ s, (gC s).productDepth ≤ Δ)
    (hh : ∀ s, (hC s).productDepth ≤ Δ) (r : ℕ) :
    (awGeneralCircuit m d hchar aC gC hC r).productDepth ≤ Δ + 5 := by
  refine (productDepth_substCircuit_le
    (awInputs_forall_bound SPCircuit.productDepth ha hg hh) _).trans ?_
  have := (SPCircuit.productDepth_toCircuit_le _).trans
    (productDepth_awUniversalFormula_le m d hchar r); omega

theorem depth_awGeneralCircuit_le {F : Type*} [Field F] {N D : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1))
    {aC : Fin (m + 1) → SPCircuit F N} {gC hC : Fin (d + 1) → SPCircuit F N}
    (ha : ∀ j, (aC j).depth ≤ D) (hg : ∀ s, (gC s).depth ≤ D)
    (hh : ∀ s, (hC s).depth ≤ D) (r : ℕ) :
    (awGeneralCircuit m d hchar aC gC hC r).depth ≤ D + 15 := by
  refine (depth_substCircuit_le (awInputs_forall_bound Circuit.depth ha hg hh) _).trans ?_
  have := (Formula.depth_toCircuit_le _).trans (depth_awUniversalFormula_le m d hchar r); omega

theorem wireSize_awGeneralCircuit_le {F : Type*} [Field F] {N S : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (m ^ 2 * (d + 1) + m * d + m + d + 1))
    {aC : Fin (m + 1) → SPCircuit F N} {gC hC : Fin (d + 1) → SPCircuit F N}
    (ha : ∀ j, wireSize (aC j) ≤ S) (hg : ∀ s, wireSize (gC s) ≤ S)
    (hh : ∀ s, wireSize (hC s) ≤ S) (r : ℕ) :
    wireSize (awGeneralCircuit m d hchar aC gC hC r) ≤
      ((m + 1) + 2 * (d + 1)) * S + 3 * awUniversalCost m d + N := by
  have hsub := awInputs_forall_bound wireSize ha hg hh
  refine (wireSize_substCircuit_le _ _).trans ?_
  have hsum : ∑ i : Fin ((m + 1) + (d + 1) + (d + 1)), wireSize (awInputs aC gC hC i) ≤
      ((m + 1) + 2 * (d + 1)) * S := by
    calc _ ≤ ∑ _i : Fin ((m + 1) + (d + 1) + (d + 1)), S := sum_le_sum fun i _ => hsub i
      _ = ((m + 1) + (d + 1) + (d + 1)) * S := by rw [sum_const, card_fin, smul_eq_mul]
      _ = ((m + 1) + 2 * (d + 1)) * S := by ring
  have hU : wireSize (awUniversalFormula m d hchar r).toCircuit ≤ 3 * awUniversalCost m d := by
    refine (wireSize_toCircuit_le _).trans ?_
    have hn := nodeCount_awUniversalFormula_le m d hchar r
    have hK : (m + 1) + (d + 1) + (d + 1) ≤ awUniversalCost m d := by
      unfold awUniversalCost
      have hpos : 1 ≤ (m + d + 3) ^ 17 := Nat.one_le_pow 17 (m + d + 3) (by omega)
      calc (m + 1) + (d + 1) + (d + 1) ≤ 2 * ((m + d + 3) * 1) := by omega
        _ ≤ 2 * ((m + d + 3) * (m + d + 3) ^ 17) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hpos)
        _ = 2 * (m + d + 3) ^ 18 := by rw [← pow_succ']
        _ ≤ 4 * (m + d + 3) ^ 18 := Nat.mul_le_mul_right _ (by omega)
    omega
  omega

end AndrewsWigderson
end PaperLib.Computability.Circuit
