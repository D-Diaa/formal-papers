/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BorcherdsSingularLift
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.LocalWhittakerInversion
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.SpecialCycleDegree
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spherical Hecke Operators on Unitary Special Divisors and Multiplicity Recursions

Develops the algebra of spherical Hecke operators `T_p` and `T_n` acting on special divisors
`Z(m)` of signature `(d, 1)` unitary Shimura varieties, their exact geometric correspondence action
`T_p(Z(m)) = Z(p m) + 1_{p ∣ m} χ(p) p^r Z(m / p)`, commutativity and coprime multiplicativity,
prime-power Hecke recursions `T_{p^{e+1}} = T_p ∘ T_{p^e} - χ(p) p^r T_{p^{e-1}}`, exact Hecke
eigenrelations on twisted Siegel–Eisenstein degrees and divisor-convolved cycle families, and exact
adjointness on weakly holomorphic Borcherds principal-part inputs, following Goro Shimura
(*Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton Univ. Press, 1971),
Jan Hendrik Bruinier (*Borcherds Products on `O(2, l)` and Chern Classes of Heegner Divisors*,
LNM **1780**, Springer, 2002), Stephen S. Kudla (*Central derivatives of Eisenstein series and
height pairings*, *Ann. of Math.* **146**, 1997, 545–646), and Jan Hendrik Bruinier, Benjamin
Howard, Stephen S. Kudla, Michael Rapoport, and Tonghai Yang (*Astérisque* **421**, 2020):

1. **Spherical Hecke Operators `T_p` and `T_n` on Sequences and Formal Special Divisors**:
   Defines `heckeSeqOp χ r p a m = a (p * m) + if p ∣ m then (χ p * p^r) • a (m / p) else 0`,
   the general `n`-th Hecke operator
   `heckeSeqOpN χ r n a m = ∑_{d ∣ gcd(n, m)} (χ(d) * d^r) • a (n * m / d^2)`, the formal
   special-divisor basis `specialDiv R m`, the geometric Hecke correspondence `heckeDivisorOp`,
   and the canonical pairing `divEval`. Proves `R`-linearity, exact adjointness
   `divEval (heckeDivisorOp χ r p D) a = divEval D (heckeSeqOp χ r p a)`, commutativity of
   distinct primes `T_p ∘ T_q = T_q ∘ T_p` on both sequences and formal divisors, prime
   specialization `heckeSeqOpN χ r p = heckeSeqOp χ r p`, the exact prime-power recursion
   `T_{p^{e+1}} = T_p ∘ T_{p^e} - χ(p) p^r T_{p^{e-1}}`, and coprime multiplicativity
   `T_{n₁ n₂} = T_{n₁} ∘ T_{n₂}`.
2. **Hecke-Divisor Multiplicity Recursions and Eisenstein Eigenrelations**:
   Proves that `SpecialCycleDegree.siegelEisensteinCoeff χ r` is a simultaneous eigenfunction of
   `heckeSeqOp χ r p` with eigenvalue `χ(p) + p^r` and of `heckeSeqOpN χ r n` with eigenvalue
   `siegelEisensteinCoeff χ r n` (`heckeSeqOp_siegelEisensteinCoeff`,
   `heckeSeqOpN_siegelEisensteinCoeff`), transfers proportional degree formulas across
   `heckeDivisorOp` (`divEval_heckeDivisorOp_eigen`), and proves the exact Hecke-deconvolution
   commutation identity linking `heckeSeqOp` with `LocalWhittakerInversion.weightedDivisorConv`.
3. **Hecke Action on Borcherds Principal-Part Inputs & Constant-Term Adjointness**:
   Defines the principal-part Hecke operator `heckePolarOp χ r p f` on weakly holomorphic inputs
   `f : ℤ →₀ R`, proves exact adjointness
   `borcherdsConstTerm (heckePolarOp χ r p f) (natExt g) =`
   `borcherdsConstTerm (polarPart f) (natExt (heckeSeqOp χ r p g))`,
   commutativity on principal parts, and exact Hecke eigen-scaling of Borcherds constant-term
   pairings against Siegel–Eisenstein series.

## Main definitions

* `heckeSeqOp`, `heckeSeqOpN`: spherical Hecke operators `T_p` and `T_n` of weight exponent `r`
  and nebentypus `χ` on module-valued arithmetic sequences.
* `specialDiv`, `divEval`, `heckeDivisorOp`: formal special-divisor generators `Z(m)`,
  evaluation pairing, and geometric Hecke correspondence `T_p(Z(m))`.
* `heckePolarOp`: spherical Hecke operator on weakly holomorphic Borcherds principal-part inputs.

## Main results

* `heckeSeqOp_comm`, `heckeDivisorOp_comm`, `divEval_heckeDivisorOp`,
  `heckeSeqOpN_prime`, `heckeSeqOpN_prime_pow_succ`, `heckeSeqOpN_mul_coprime`.
* `heckeSeqOp_siegelEisensteinCoeff`, `heckeSeqOpN_siegelEisensteinCoeff`,
  `divEval_heckeDivisorOp_eigen`, `heckeSeqOp_weightedDivisorConv_prime_pow`.
* `borcherdsConstTerm_heckePolarOp`, `borcherdsConstTerm_heckePolarOp_siegel`,
  `heckePolarOp_comm`.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Publications of
  the Mathematical Society of Japan **11**, Princeton University Press (1971), Chapter 3.
* J. H. Bruinier, *Borcherds Products on `O(2, l)` and Chern Classes of Heegner Divisors*,
  Lecture Notes in Mathematics **1780**, Springer, Berlin (2002), doi:10.1007/b83278.
* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646, doi:10.2307/2952456.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125,
  doi:10.24033/ast.1126.
-/

public noncomputable section

open Finset
open PaperLib.BorcherdsSingularLift
open PaperLib.LocalWhittakerInversion
open PaperLib.SpecialCycleDegree
open scoped BigOperators

namespace PaperLib.HeckeSpecialDivisor

/-! ### Section 1: Spherical Hecke Operators `T_p` and `T_n` on Special Divisors -/

section HeckeAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Spherical prime Hecke operator `T_p` of weight exponent `r` (`k = r + 1`) and nebentypus `χ`
acting on an `M`-valued sequence `a : ℕ → M`:
`(T_p a)(m) = a(p m) + 1_{p ∣ m} (χ(p) p^r) • a(m / p)`. -/
@[expose]
def heckeSeqOp (χ : ℕ →* R) (r p : ℕ) (a : ℕ → M) (m : ℕ) : M :=
  a (p * m) + if p ∣ m then (χ p * (p : R) ^ r) • a (m / p) else 0

theorem heckeSeqOp_apply (χ : ℕ →* R) (r p : ℕ) (a : ℕ → M) (m : ℕ) :
    heckeSeqOp χ r p a m =
      a (p * m) + if p ∣ m then (χ p * (p : R) ^ r) • a (m / p) else 0 :=
  rfl

theorem heckeSeqOp_of_not_dvd (χ : ℕ →* R) (r : ℕ) {p m : ℕ} (hnd : ¬ p ∣ m) (a : ℕ → M) :
    heckeSeqOp χ r p a m = a (p * m) := by
  simp [heckeSeqOp, hnd]

theorem heckeSeqOp_of_dvd (χ : ℕ →* R) (r : ℕ) {p m : ℕ} (hdvd : p ∣ m) (a : ℕ → M) :
    heckeSeqOp χ r p a m = a (p * m) + (χ p * (p : R) ^ r) • a (m / p) := by
  simp [heckeSeqOp, hdvd]

@[simp]
theorem heckeSeqOp_zero (χ : ℕ →* R) (r p : ℕ) (m : ℕ) :
    heckeSeqOp χ r p (0 : ℕ → M) m = 0 := by
  simp [heckeSeqOp]

theorem heckeSeqOp_add (χ : ℕ →* R) (r p : ℕ) (a b : ℕ → M) (m : ℕ) :
    heckeSeqOp χ r p (a + b) m = heckeSeqOp χ r p a m + heckeSeqOp χ r p b m := by
  rw [heckeSeqOp, heckeSeqOp, heckeSeqOp]
  by_cases h : p ∣ m
  · simp only [h, ↓reduceIte, Pi.add_apply, smul_add]
    abel
  · simp [h]

theorem heckeSeqOp_smul (χ : ℕ →* R) (r p : ℕ) (c : R) (a : ℕ → M) (m : ℕ) :
    heckeSeqOp χ r p (c • a) m = c • heckeSeqOp χ r p a m := by
  rw [heckeSeqOp, heckeSeqOp]
  by_cases h : p ∣ m
  · simp only [h, ↓reduceIte, Pi.smul_apply, smul_add]
    rw [smul_comm]
  · simp [h]

/-- **Commutativity of Prime Spherical Hecke Operators (`T_p ∘ T_q = T_q ∘ T_p`)**: for all primes
`p, q` and every `m : ℕ`, `heckeSeqOp χ r p (heckeSeqOp χ r q a) m` equals
`heckeSeqOp χ r q (heckeSeqOp χ r p a) m`. -/
theorem heckeSeqOp_comm (χ : ℕ →* R) (r : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (a : ℕ → M) (m : ℕ) :
    heckeSeqOp χ r p (heckeSeqOp χ r q a) m = heckeSeqOp χ r q (heckeSeqOp χ r p a) m := by
  rcases eq_or_ne p q with rfl | hpq
  · rfl
  · have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    have hq_pm : q ∣ p * m ↔ q ∣ m := hcop.symm.dvd_mul_left
    have hp_qm : p ∣ q * m ↔ p ∣ m := hcop.dvd_mul_left
    have hpm_div_q : q ∣ m → p * m / q = p * (m / q) := fun h ↦ Nat.mul_div_assoc p h
    have hqm_div_p : p ∣ m → q * m / p = q * (m / p) := fun h ↦ Nat.mul_div_assoc q h
    have hp_div_q : q ∣ m → (p ∣ m / q ↔ p ∣ m) := fun hqm ↦ by
      constructor
      · intro h; exact dvd_trans h (Nat.div_dvd_of_dvd hqm)
      · intro hpm
        have hpq_m : p * q ∣ m := hcop.mul_dvd_of_dvd_of_dvd hpm hqm
        rcases hpq_m with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        rw [ht, mul_assoc, mul_comm q t, ← mul_assoc, Nat.mul_div_cancel _ hq.pos]
    have hq_div_p : p ∣ m → (q ∣ m / p ↔ q ∣ m) := fun hpm ↦ by
      constructor
      · intro h; exact dvd_trans h (Nat.div_dvd_of_dvd hpm)
      · intro hqm
        have hqp_m : q * p ∣ m := hcop.symm.mul_dvd_of_dvd_of_dvd hqm hpm
        rcases hqp_m with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        rw [ht, mul_assoc, mul_comm p t, ← mul_assoc, Nat.mul_div_cancel _ hp.pos]
    have hdiv_comm : m / p / q = m / q / p := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
    have hmul_comm : q * (p * m) = p * (q * m) := by ring
    by_cases hpm : p ∣ m <;> by_cases hqm : q ∣ m
    · simp only [heckeSeqOp, hpm, hqm, hq_pm, hp_qm, hq_div_p hpm, hp_div_q hqm, ↓reduceIte,
        hpm_div_q hqm, hqm_div_p hpm, hdiv_comm, hmul_comm, smul_add]
      rw [smul_comm (χ p * (p : R) ^ r) (χ q * (q : R) ^ r)]
      abel
    · simp only [heckeSeqOp, hpm, hqm, hq_pm, hp_qm, hq_div_p hpm, ↓reduceIte,
        hqm_div_p hpm, hmul_comm, add_zero]
    · simp only [heckeSeqOp, hpm, hqm, hq_pm, hp_qm, hp_div_q hqm, ↓reduceIte,
        hpm_div_q hqm, hmul_comm, add_zero]
    · simp only [heckeSeqOp, hpm, hqm, hq_pm, hp_qm, ↓reduceIte, hmul_comm, add_zero]

/-- General `n`-th spherical Hecke operator `T_n` of weight exponent `r` and character `χ`:
`(T_n a)(m) = ∑_{d ∣ gcd(n, m)} (χ(d) d^r) • a(n * m / d^2)`. -/
@[expose]
def heckeSeqOpN (χ : ℕ →* R) (r n : ℕ) (a : ℕ → M) (m : ℕ) : M :=
  ∑ d ∈ (Nat.gcd n m).divisors, (χ d * (d : R) ^ r) • a (n * m / d ^ 2)

theorem heckeSeqOpN_eq_sum (χ : ℕ →* R) (r n : ℕ) (a : ℕ → M) (m : ℕ) :
    heckeSeqOpN χ r n a m =
      ∑ d ∈ (Nat.gcd n m).divisors, (χ d * (d : R) ^ r) • a (n * m / d ^ 2) :=
  rfl

@[simp]
theorem heckeSeqOpN_one (χ : ℕ →* R) (r : ℕ) (a : ℕ → M) (m : ℕ) :
    heckeSeqOpN χ r 1 a m = a m := by
  simp [heckeSeqOpN]

/-- For every prime `p`, `heckeSeqOpN χ r p` coincides identically with `heckeSeqOp χ r p`. -/
theorem heckeSeqOpN_prime (χ : ℕ →* R) (r : ℕ) {p : ℕ} (hp : p.Prime) (a : ℕ → M) (m : ℕ) :
    heckeSeqOpN χ r p a m = heckeSeqOp χ r p a m := by
  rw [heckeSeqOpN, heckeSeqOp]
  by_cases hpm : p ∣ m
  · have hgcd : Nat.gcd p m = p := Nat.gcd_eq_left hpm
    rw [hgcd, hp.divisors, Finset.sum_pair hp.ne_one.symm]
    simp only [hpm, ↓reduceIte, map_one, Nat.cast_one, one_pow, mul_one, one_smul, Nat.div_one]
    congr 2
    rw [sq, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left m hp.pos]
  · have hgcd : Nat.gcd p m = 1 := hp.coprime_iff_not_dvd.mpr hpm
    simp [hgcd, hpm]

/-- **Prime-Power Hecke Recursion (`T_{p^{e+1}} = T_p ∘ T_{p^e} - χ(p) p^r T_{p^{e-1}}`)**:
for every prime `p`, `e ≥ 1`, and `m ≥ 1`,
`T_{p^{e+1}} a m + (χ p * p^r) • T_{p^{e-1}} a m = T_p (T_{p^e} a) m`. -/
theorem heckeSeqOpN_prime_pow_succ (χ : ℕ →* R) (r : ℕ) {p e m : ℕ} (hp : p.Prime)
    (he : 1 ≤ e) (hm : m ≠ 0) (a : ℕ → M) :
    heckeSeqOpN χ r (p ^ (e + 1)) a m + (χ p * (p : R) ^ r) • heckeSeqOpN χ r (p ^ (e - 1)) a m =
      heckeSeqOp χ r p (heckeSeqOpN χ r (p ^ e) a) m := by
  have hgcd_pow : ∀ t n : ℕ, n ≠ 0 → Nat.gcd (p ^ t) n = p ^ min t (n.factorization p) := by
    intro t n hn
    apply Nat.dvd_antisymm
    · have hd1 : Nat.gcd (p ^ t) n ∣ p ^ t := Nat.gcd_dvd_left _ _
      obtain ⟨j, hjt, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp hd1
      rw [hj_eq]
      have hjn : j ≤ n.factorization p :=
        (hp.pow_dvd_iff_le_factorization hn).mp (hj_eq ▸ Nat.gcd_dvd_right _ _)
      exact Nat.pow_dvd_pow p (le_min hjt hjn)
    · refine Nat.dvd_gcd ?_ ?_
      · exact Nat.pow_dvd_pow p (min_le_left t _)
      · exact (hp.pow_dvd_iff_le_factorization hn).mpr (min_le_right t _)
  have hsum_pow : ∀ t n : ℕ, n ≠ 0 →
      heckeSeqOpN χ r (p ^ t) a n =
        ∑ j ∈ Finset.range (min t (n.factorization p) + 1),
          (χ p * (p : R) ^ r) ^ j • a (p ^ t * n / p ^ (2 * j)) := by
    intro t n hn
    rw [heckeSeqOpN, hgcd_pow t n hn, Nat.divisors_prime_pow hp, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [Function.Embedding.coeFn_mk]
    rw [map_pow, Nat.cast_pow, ← pow_mul, mul_comm j r, pow_mul, ← mul_pow, ← pow_mul,
      mul_comm j 2]
  have hpm_ne : p * m ≠ 0 := mul_ne_zero hp.ne_zero hm
  have hfac_pm : (p * m).factorization p = m.factorization p + 1 := by
    rw [Nat.factorization_mul hp.ne_zero hm, Finsupp.add_apply, hp.factorization_self, add_comm]
  rw [hsum_pow (e + 1) m hm, hsum_pow (e - 1) m hm, heckeSeqOp, hsum_pow e (p * m) hpm_ne, hfac_pm]
  have hterm_eq : ∀ j : ℕ, p ^ (e + 1) * m / p ^ (2 * j) = p ^ e * (p * m) / p ^ (2 * j) := by
    intro j
    congr 1
    rw [pow_succ]
    ring
  by_cases hpm : p ∣ m
  · have hdiv_ne : m / p ≠ 0 := by
      rcases hpm with ⟨t, rfl⟩
      rw [Nat.mul_div_cancel_left t hp.pos]
      exact fun ht ↦ hm (by simp [ht])
    have hfac_m_pos : 1 ≤ m.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
        rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hp, hpm, hm⟩))
    have hfac_div : (m / p).factorization p = m.factorization p - 1 := by
      have hm_eq : p * (m / p) = m := Nat.mul_div_cancel' hpm
      have h1 : m.factorization p = (p * (m / p)).factorization p := by rw [hm_eq]
      rw [Nat.factorization_mul hp.ne_zero hdiv_ne, Finsupp.add_apply, hp.factorization_self] at h1
      omega
    simp only [hpm, ↓reduceIte]
    rw [hsum_pow e (m / p) hdiv_ne, hfac_div]
    have hshift :
        (χ p * (p : R) ^ r) •
          ∑ j ∈ Finset.range (min e (m.factorization p - 1) + 1),
            (χ p * (p : R) ^ r) ^ j • a (p ^ e * (m / p) / p ^ (2 * j)) =
        ∑ j ∈ Finset.range (min e (m.factorization p - 1) + 1),
          (χ p * (p : R) ^ r) ^ (j + 1) • a (p ^ (e + 1) * m / p ^ (2 * (j + 1))) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, ← pow_succ']
      congr 2
      have hp2 : p ^ (2 * (j + 1)) = p ^ 2 * p ^ (2 * j) := by
        rw [show 2 * (j + 1) = 2 + 2 * j by omega, pow_add]
      have hnum : p ^ (e + 1) * m = p ^ 2 * (p ^ e * (m / p)) := by
        have hm_eq : p * (m / p) = m := Nat.mul_div_cancel' hpm
        calc p ^ (e + 1) * m = p ^ e * p * (p * (m / p)) := by rw [pow_succ, hm_eq]
          _ = p ^ 2 * (p ^ e * (m / p)) := by ring
      rw [hnum, hp2, Nat.mul_div_mul_left _ _ (pow_pos hp.pos 2)]
    have hshift_lhs :
        (χ p * (p : R) ^ r) •
          ∑ j ∈ Finset.range (min (e - 1) (m.factorization p) + 1),
            (χ p * (p : R) ^ r) ^ j • a (p ^ (e - 1) * m / p ^ (2 * j)) =
        ∑ j ∈ Finset.range (min (e - 1) (m.factorization p) + 1),
          (χ p * (p : R) ^ r) ^ (j + 1) • a (p ^ (e + 1) * m / p ^ (2 * (j + 1))) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, ← pow_succ']
      congr 2
      have hp2 : p ^ (2 * (j + 1)) = p ^ 2 * p ^ (2 * j) := by
        rw [show 2 * (j + 1) = 2 + 2 * j by omega, pow_add]
      have hnum : p ^ (e + 1) * m = p ^ 2 * (p ^ (e - 1) * m) := by
        have heq : e + 1 = 2 + (e - 1) := by omega
        rw [heq, pow_add, mul_assoc]
      rw [hnum, hp2, Nat.mul_div_mul_left _ _ (pow_pos hp.pos 2)]
    rw [hshift, hshift_lhs]
    have hrhs_rew :
        ∑ j ∈ Finset.range (min e (m.factorization p + 1) + 1),
          (χ p * (p : R) ^ r) ^ j • a (p ^ e * (p * m) / p ^ (2 * j)) =
        ∑ j ∈ Finset.range (min e (m.factorization p + 1) + 1),
          (χ p * (p : R) ^ r) ^ j • a (p ^ (e + 1) * m / p ^ (2 * j)) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hterm_eq]
    rw [hrhs_rew]
    set f : ℕ → M := fun j ↦ (χ p * (p : R) ^ r) ^ j • a (p ^ (e + 1) * m / p ^ (2 * j))
    have hlhs_f :
        ∑ j ∈ Finset.range (min (e + 1) (m.factorization p) + 1),
            (χ p * (p : R) ^ r) ^ j • a (p ^ (e + 1) * m / p ^ (2 * j)) +
          ∑ j ∈ Finset.range (min (e - 1) (m.factorization p) + 1),
            (χ p * (p : R) ^ r) ^ (j + 1) • a (p ^ (e + 1) * m / p ^ (2 * (j + 1))) =
          ∑ j ∈ Finset.range (min (e + 1) (m.factorization p) + 1), f j +
            ∑ j ∈ Finset.range (min (e - 1) (m.factorization p) + 1), f (j + 1) := rfl
    have hrhs_f :
        ∑ j ∈ Finset.range (min e (m.factorization p + 1) + 1),
            (χ p * (p : R) ^ r) ^ j • a (p ^ (e + 1) * m / p ^ (2 * j)) +
          ∑ j ∈ Finset.range (min e (m.factorization p - 1) + 1),
            (χ p * (p : R) ^ r) ^ (j + 1) • a (p ^ (e + 1) * m / p ^ (2 * (j + 1))) =
          ∑ j ∈ Finset.range (min e (m.factorization p + 1) + 1), f j +
            ∑ j ∈ Finset.range (min e (m.factorization p - 1) + 1), f (j + 1) := rfl
    rw [hlhs_f, hrhs_f]
    rcases le_or_gt (m.factorization p) e with hle | hgt
    · have h4 : min e (m.factorization p - 1) = m.factorization p - 1 := by omega
      rcases eq_or_lt_of_le hle with rfl | hlt
      · have hmin1 : min (m.factorization p + 1) (m.factorization p) = m.factorization p := by
          omega
        have hmin2 : min (m.factorization p - 1) (m.factorization p) = m.factorization p - 1 := by
          omega
        have hmin3 : min (m.factorization p) (m.factorization p + 1) = m.factorization p := by
          omega
        rw [hmin1, hmin2, hmin3, h4]
      · have hmin1 : min (e + 1) (m.factorization p) = m.factorization p := by omega
        have hmin2 : min (e - 1) (m.factorization p) = m.factorization p := by omega
        have hmin3 : min e (m.factorization p + 1) = m.factorization p + 1 := by omega
        have hv : m.factorization p - 1 + 1 = m.factorization p := by omega
        rw [hmin1, hmin2, hmin3, h4, hv,
          Finset.sum_range_succ (fun j ↦ f (j + 1)) (m.factorization p),
          Finset.sum_range_succ f (m.factorization p + 1)]
        abel
    · have hmin1 : min (e + 1) (m.factorization p) = e + 1 := by omega
      have hmin2 : min (e - 1) (m.factorization p) = e - 1 := by omega
      have hmin3 : min e (m.factorization p + 1) = e := by omega
      have hmin4 : min e (m.factorization p - 1) = e := by omega
      have hev : e - 1 + 1 = e := by omega
      rw [hmin1, hmin2, hmin3, hmin4, hev,
        Finset.sum_range_succ f (e + 1),
        Finset.sum_range_succ (fun j ↦ f (j + 1)) e]
      abel
  · have hfac0 : m.factorization p = 0 := by
      by_contra hne
      have hmem : p ∈ m.primeFactors := by
        rw [← Nat.support_factorization]
        exact Finsupp.mem_support_iff.mpr hne
      exact hpm (Nat.dvd_of_mem_primeFactors hmem)
    simp only [hpm, ↓reduceIte, add_zero]
    rw [hfac0]
    simp only [Nat.min_zero, zero_add, Finset.sum_range_one, pow_zero, one_smul, mul_zero,
      Nat.div_one, min_eq_right he]
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_smul, mul_zero, pow_zero,
      Nat.div_one, pow_one, mul_one]
    have hnum : p ^ e * (p * m) = p ^ (e + 1) * m := by rw [pow_succ]; ring
    have heq : e + 1 = 2 + (e - 1) := by omega
    have hp2 : p ^ (e + 1) * m = p ^ 2 * (p ^ (e - 1) * m) := by rw [heq, pow_add, mul_assoc]
    rw [hnum, hp2, Nat.mul_div_cancel_left _ (pow_pos hp.pos 2)]

/-- **Coprime Multiplicativity of Spherical Hecke Operators (`T_{n₁ n₂} = T_{n₁} ∘ T_{n₂}`)**:
for coprime positive integers `n₁, n₂` and `m ≠ 0`,
`heckeSeqOpN χ r (n₁ * n₂) a m = heckeSeqOpN χ r n₁ (heckeSeqOpN χ r n₂ a) m`. -/
theorem heckeSeqOpN_mul_coprime (χ : ℕ →* R) (r : ℕ) {n₁ n₂ m : ℕ}
    (hcop : Nat.Coprime n₁ n₂) (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) (hm : m ≠ 0) (a : ℕ → M) :
    heckeSeqOpN χ r (n₁ * n₂) a m = heckeSeqOpN χ r n₁ (heckeSeqOpN χ r n₂ a) m := by
  have hdvd_split : ∀ {a b d : ℕ}, Nat.Coprime a b → d ∣ a * b → Nat.gcd d a * Nat.gcd d b = d := by
    intro a b d hab hd
    apply Nat.dvd_antisymm
    · have hcop_dab : Nat.Coprime (Nat.gcd d a) (Nat.gcd d b) :=
        (hab.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)
      exact hcop_dab.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
    · have h1 : d ∣ a * Nat.gcd d b := by
        rw [← Nat.gcd_mul_left]
        exact Nat.dvd_gcd (dvd_mul_left d a) hd
      rw [← Nat.gcd_mul_right]
      exact Nat.dvd_gcd (dvd_mul_right d _) h1
  have hcop_g : Nat.Coprime (Nat.gcd n₁ m) (Nat.gcd n₂ m) :=
    (hcop.coprime_dvd_left (Nat.gcd_dvd_left n₁ m)).coprime_dvd_right (Nat.gcd_dvd_left n₂ m)
  have hgcd_mul : Nat.gcd (n₁ * n₂) m = Nat.gcd n₁ m * Nat.gcd n₂ m := by
    apply Nat.dvd_antisymm
    · set g := Nat.gcd (n₁ * n₂) m
      have hg_split : Nat.gcd g n₁ * Nat.gcd g n₂ = g :=
        hdvd_split hcop (Nat.gcd_dvd_left (n₁ * n₂) m)
      rw [← hg_split]
      exact mul_dvd_mul
        (Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
          (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)))
        (Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
          (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)))
    · exact Nat.dvd_gcd
        (mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        (hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  rw [heckeSeqOpN, heckeSeqOpN]
  have hinner :
      ∑ d₁ ∈ (Nat.gcd n₁ m).divisors,
          (χ d₁ * (d₁ : R) ^ r) • heckeSeqOpN χ r n₂ a (n₁ * m / d₁ ^ 2) =
      ∑ d₁ ∈ (Nat.gcd n₁ m).divisors, ∑ d₂ ∈ (Nat.gcd n₂ m).divisors,
          (χ (d₁ * d₂) * ((d₁ * d₂ : ℕ) : R) ^ r) • a (n₁ * n₂ * m / (d₁ * d₂) ^ 2) := by
    refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
    have hd₁_dvd_n₁ : d₁ ∣ n₁ := dvd_trans (Nat.dvd_of_mem_divisors hd₁) (Nat.gcd_dvd_left n₁ m)
    have hd₁_dvd_m : d₁ ∣ m := dvd_trans (Nat.dvd_of_mem_divisors hd₁) (Nat.gcd_dvd_right n₁ m)
    have hd₁_pos : 0 < d₁ := Nat.pos_of_mem_divisors hd₁
    have hcop_d₁_n₂ : Nat.Coprime d₁ n₂ := hcop.coprime_dvd_left hd₁_dvd_n₁
    have hgcd_eq : Nat.gcd n₂ (n₁ * m / d₁ ^ 2) = Nat.gcd n₂ m := by
      have hmul_eq : d₁ ^ 2 * (n₁ * m / d₁ ^ 2) = n₁ * m :=
        Nat.mul_div_cancel' (by rw [sq]; exact mul_dvd_mul hd₁_dvd_n₁ hd₁_dvd_m)
      have hcop_sq : Nat.Coprime (d₁ ^ 2) n₂ := hcop_d₁_n₂.pow_left 2
      have h1 : Nat.gcd n₂ (n₁ * m) = Nat.gcd n₂ m := by
        rw [Nat.gcd_comm n₂ (n₁ * m), hcop.gcd_mul_left_cancel m, Nat.gcd_comm m n₂]
      rw [← hmul_eq, Nat.gcd_comm n₂, hcop_sq.gcd_mul_left_cancel, Nat.gcd_comm _ n₂] at h1
      exact h1
    rw [heckeSeqOpN, hgcd_eq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
    have hd₂_dvd_n₂ : d₂ ∣ n₂ := dvd_trans (Nat.dvd_of_mem_divisors hd₂) (Nat.gcd_dvd_left n₂ m)
    have hd₂_dvd_m : d₂ ∣ m := dvd_trans (Nat.dvd_of_mem_divisors hd₂) (Nat.gcd_dvd_right n₂ m)
    have hd₂_pos : 0 < d₂ := Nat.pos_of_mem_divisors hd₂
    rw [smul_smul, map_mul, Nat.cast_mul, mul_pow]
    have hcoef :
        (χ d₁ * (d₁ : R) ^ r) * (χ d₂ * (d₂ : R) ^ r) =
          χ d₁ * χ d₂ * ((d₁ : R) ^ r * (d₂ : R) ^ r) := by ring
    rw [hcoef]
    congr 2
    have hdiv1 : d₁ ^ 2 ∣ n₁ * m := by rw [sq]; exact mul_dvd_mul hd₁_dvd_n₁ hd₁_dvd_m
    have hdiv12 : (d₁ * d₂) ^ 2 ∣ n₁ * n₂ * m := by
      have hcop_d : Nat.Coprime d₁ d₂ := hcop_d₁_n₂.coprime_dvd_right hd₂_dvd_n₂
      have hd₁₂_m : d₁ * d₂ ∣ m := hcop_d.mul_dvd_of_dvd_of_dvd hd₁_dvd_m hd₂_dvd_m
      rw [sq]
      exact mul_dvd_mul (mul_dvd_mul hd₁_dvd_n₁ hd₂_dvd_n₂) hd₁₂_m
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (mul_pos hd₁_pos hd₂_pos) 2)
    rw [Nat.mul_div_cancel' hdiv12]
    have hdiv2 : d₂ ^ 2 ∣ n₂ * (n₁ * m / d₁ ^ 2) := by
      have h1 : d₁ ^ 2 * (d₂ ^ 2) ∣ d₁ ^ 2 * (n₂ * (n₁ * m / d₁ ^ 2)) := by
        rw [← mul_assoc, mul_comm (d₁ ^ 2) n₂, mul_assoc, Nat.mul_div_cancel' hdiv1, ← mul_assoc,
          mul_comm n₂ n₁, ← mul_pow]
        exact hdiv12
      exact (mul_dvd_mul_iff_left (pow_pos hd₁_pos 2).ne').mp h1
    calc
      (d₁ * d₂) ^ 2 * (n₂ * (n₁ * m / d₁ ^ 2) / d₂ ^ 2)
          = d₁ ^ 2 * (d₂ ^ 2 * (n₂ * (n₁ * m / d₁ ^ 2) / d₂ ^ 2)) := by rw [mul_pow]; ring
      _ = d₁ ^ 2 * (n₂ * (n₁ * m / d₁ ^ 2)) := by rw [Nat.mul_div_cancel' hdiv2]
      _ = n₂ * (d₁ ^ 2 * (n₁ * m / d₁ ^ 2)) := by ring
      _ = n₂ * (n₁ * m) := by rw [Nat.mul_div_cancel' hdiv1]
      _ = n₁ * n₂ * m := by ring
  rw [hinner, ← Finset.sum_product']
  have hg1_ne : Nat.gcd n₁ m ≠ 0 := (Nat.gcd_pos_of_pos_left m (Nat.pos_of_ne_zero hn₁)).ne'
  have hg2_ne : Nat.gcd n₂ m ≠ 0 := (Nat.gcd_pos_of_pos_left m (Nat.pos_of_ne_zero hn₂)).ne'
  refine Finset.sum_nbij'
    (fun d : ℕ ↦ (Nat.gcd d (Nat.gcd n₁ m), Nat.gcd d (Nat.gcd n₂ m)))
    (fun p : ℕ × ℕ ↦ p.1 * p.2) ?_ ?_ ?_ ?_ ?_
  · intro d _
    exact Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hg1_ne⟩,
       Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hg2_ne⟩⟩
  · rintro ⟨d₁, d₂⟩ hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    refine Nat.mem_divisors.mpr ⟨?_, (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hm)).ne'⟩
    rw [hgcd_mul]
    exact mul_dvd_mul (Nat.dvd_of_mem_divisors h1) (Nat.dvd_of_mem_divisors h2)
  · intro d hd
    have hdm : d ∣ Nat.gcd n₁ m * Nat.gcd n₂ m := hgcd_mul ▸ Nat.dvd_of_mem_divisors hd
    exact hdvd_split hcop_g hdm
  · rintro ⟨d₁, d₂⟩ hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    have hd1 : d₁ ∣ Nat.gcd n₁ m := Nat.dvd_of_mem_divisors h1
    have hd2 : d₂ ∣ Nat.gcd n₂ m := Nat.dvd_of_mem_divisors h2
    have hc1 : Nat.Coprime d₂ (Nat.gcd n₁ m) := (hcop_g.coprime_dvd_right hd2).symm
    have hc2 : Nat.Coprime d₁ (Nat.gcd n₂ m) := hcop_g.coprime_dvd_left hd1
    ext <;> dsimp only
    · rw [mul_comm, hc1.gcd_mul_left_cancel, Nat.gcd_eq_left hd1]
    · rw [hc2.gcd_mul_left_cancel, Nat.gcd_eq_left hd2]
  · intro d hd
    have hdm : d ∣ Nat.gcd n₁ m * Nat.gcd n₂ m := hgcd_mul ▸ Nat.dvd_of_mem_divisors hd
    rw [hdvd_split hcop_g hdm]

end HeckeAlgebra

/-- Formal special-divisor basis element `Z(m) = single m 1` in `ℕ →₀ R`. -/
@[expose]
def specialDiv (R : Type*) [Semiring R] (m : ℕ) : ℕ →₀ R :=
  Finsupp.single m 1

section FormalDivisors

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Canonical pairing `⟨D, a⟩ = ∑_m D(m) • a(m)` evaluating a sequence `a : ℕ → M` on a formal
special divisor `D : ℕ →₀ R`. -/
@[expose]
def divEval (D : ℕ →₀ R) (a : ℕ → M) : M :=
  D.sum fun m c ↦ c • a m

@[simp]
theorem divEval_zero (a : ℕ → M) : divEval (0 : ℕ →₀ R) a = 0 := by
  simp [divEval]

@[simp]
theorem divEval_single (m : ℕ) (c : R) (a : ℕ → M) :
    divEval (Finsupp.single m c) a = c • a m := by
  simp [divEval]

@[simp]
theorem divEval_specialDiv (m : ℕ) (a : ℕ → M) :
    divEval (specialDiv R m) a = a m := by
  simp [specialDiv]

theorem divEval_add (D₁ D₂ : ℕ →₀ R) (a : ℕ → M) :
    divEval (D₁ + D₂) a = divEval D₁ a + divEval D₂ a := by
  rw [divEval, divEval, divEval]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul R _) (fun _ _ _ ↦ add_smul _ _ _)

theorem divEval_smul (c : R) (D : ℕ →₀ R) (a : ℕ → M) :
    divEval (c • D) a = c • divEval D a := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D₁ D₂ ih₁ ih₂ =>
    rw [smul_add, divEval_add, divEval_add, smul_add, ih₁, ih₂]
  | single m d =>
    rw [Finsupp.smul_single, divEval_single, divEval_single, smul_eq_mul, mul_smul]

/-- Geometric spherical Hecke correspondence `T_p` on formal special divisors `D : ℕ →₀ R`,
acting on basis divisors by `T_p(Z(m)) = Z(p m) + 1_{p ∣ m} (χ(p) p^r) • Z(m / p)`. -/
@[expose]
def heckeDivisorOp (χ : ℕ →* R) (r p : ℕ) (D : ℕ →₀ R) : ℕ →₀ R :=
  D.sum fun m c ↦
    Finsupp.single (p * m) c +
      if p ∣ m then Finsupp.single (m / p) ((χ p * (p : R) ^ r) * c) else 0

@[simp]
theorem heckeDivisorOp_zero (χ : ℕ →* R) (r p : ℕ) :
    heckeDivisorOp χ r p (0 : ℕ →₀ R) = 0 := by
  simp [heckeDivisorOp]

theorem heckeDivisorOp_specialDiv (χ : ℕ →* R) (r p m : ℕ) :
    heckeDivisorOp χ r p (specialDiv R m) =
      specialDiv R (p * m) + if p ∣ m then (χ p * (p : R) ^ r) • specialDiv R (m / p) else 0 := by
  rw [heckeDivisorOp, specialDiv, Finsupp.sum_single_index (by simp)]
  by_cases h : p ∣ m
  · simp [h, specialDiv, Finsupp.smul_single]
  · simp [h, specialDiv]

/-- **Exact Adjointness of `heckeDivisorOp` and `heckeSeqOp`**:
`divEval (heckeDivisorOp χ r p D) a = divEval D (heckeSeqOp χ r p a)`. -/
theorem divEval_heckeDivisorOp (χ : ℕ →* R) (r p : ℕ) (D : ℕ →₀ R) (a : ℕ → M) :
    divEval (heckeDivisorOp χ r p D) a = divEval D (heckeSeqOp χ r p a) := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D₁ D₂ ih₁ ih₂ =>
    have hadd : heckeDivisorOp χ r p (D₁ + D₂) =
        heckeDivisorOp χ r p D₁ + heckeDivisorOp χ r p D₂ := by
      rw [heckeDivisorOp, heckeDivisorOp, heckeDivisorOp]
      refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun m c₁ c₂ ↦ ?_)
      by_cases h : p ∣ m
      · simp only [h, ↓reduceIte, mul_add, Finsupp.single_add]
        abel
      · simp [h, Finsupp.single_add]
    rw [hadd, divEval_add, divEval_add, ih₁, ih₂]
  | single m c =>
    have hs : heckeDivisorOp χ r p (Finsupp.single m c) =
        Finsupp.single (p * m) c +
          if p ∣ m then Finsupp.single (m / p) ((χ p * (p : R) ^ r) * c) else 0 := by
      rw [heckeDivisorOp, Finsupp.sum_single_index (by simp)]
    rw [hs, divEval_add, divEval_single, divEval_single, heckeSeqOp]
    by_cases h : p ∣ m
    · simp only [h, ↓reduceIte, divEval_single, smul_add]
      rw [mul_comm (χ p * (p : R) ^ r) c, mul_smul]
    · simp [h]

/-- **Commutativity of Geometric Hecke Correspondences on Formal Special Divisors**:
for all primes `p, q` and every `D : ℕ →₀ R`,
`heckeDivisorOp χ r p (heckeDivisorOp χ r q D) = heckeDivisorOp χ r q (heckeDivisorOp χ r p D)`. -/
theorem heckeDivisorOp_comm (χ : ℕ →* R) (r : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (D : ℕ →₀ R) :
    heckeDivisorOp χ r p (heckeDivisorOp χ r q D) =
      heckeDivisorOp χ r q (heckeDivisorOp χ r p D) := by
  ext m
  have heval_coeff : ∀ E : ℕ →₀ R, divEval E (fun k : ℕ ↦ if k = m then (1 : R) else 0) = E m := by
    intro E
    rw [divEval, Finsupp.sum]
    by_cases hm : m ∈ E.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm; simp [hkm]
      · intro hnot; exact (hnot hm).elim
    · rw [Finset.sum_eq_zero (fun k hk ↦ by
        have hne : k ≠ m := fun h ↦ hm (h ▸ hk)
        simp [hne])]
      exact (Finsupp.notMem_support_iff.mp hm).symm
  rw [← heval_coeff (heckeDivisorOp χ r p (heckeDivisorOp χ r q D)),
    ← heval_coeff (heckeDivisorOp χ r q (heckeDivisorOp χ r p D)),
    divEval_heckeDivisorOp, divEval_heckeDivisorOp,
    divEval_heckeDivisorOp, divEval_heckeDivisorOp]
  have hcomm : heckeSeqOp χ r q (heckeSeqOp χ r p (fun k : ℕ ↦ if k = m then (1 : R) else 0)) =
      heckeSeqOp χ r p (heckeSeqOp χ r q (fun k : ℕ ↦ if k = m then (1 : R) else 0)) :=
    funext fun k ↦ heckeSeqOp_comm χ r hq hp _ k
  rw [hcomm]

end FormalDivisors

/-! ### Section 2: Hecke-Divisor Multiplicity Recursions & Eisenstein Eigenrelations -/

section MultiplicityRecursions

/-- **Siegel–Eisenstein Prime Hecke Eigenrelation**: for every prime `p`, completely
multiplicative `χ : ℕ →* ℤ`, weight exponent `r`, and `m ≠ 0`,
`heckeSeqOp χ r p (siegelEisensteinCoeff χ r) m = (χ p + p^r) * siegelEisensteinCoeff χ r m`. -/
theorem heckeSeqOp_siegelEisensteinCoeff (χ : ℕ →* ℤ) (r : ℕ) {p m : ℕ} (hp : p.Prime)
    (hm : m ≠ 0) :
    heckeSeqOp χ r p (siegelEisensteinCoeff χ r) m =
      (χ p + (p : ℤ) ^ r) * siegelEisensteinCoeff χ r m := by
  by_cases hpm : p ∣ m
  · rw [heckeSeqOp_of_dvd χ r hpm]
    simpa [smul_eq_mul, add_comm] using siegelEisensteinCoeff_hecke_of_dvd χ r hp hm hpm
  · rw [heckeSeqOp_of_not_dvd χ r hpm]
    simpa [add_comm] using siegelEisensteinCoeff_hecke_of_not_dvd χ r hp hpm

/-- **Siegel–Eisenstein General `T_n` Eigenrelation**: for all positive integers `n, m ≥ 1`,
`heckeSeqOpN χ r n (siegelEisensteinCoeff χ r) m = a_E(n) * a_E(m)`. -/
theorem heckeSeqOpN_siegelEisensteinCoeff (χ : ℕ →* ℤ) (r : ℕ) :
    ∀ {n m : ℕ}, n ≠ 0 → m ≠ 0 →
      heckeSeqOpN χ r n (siegelEisensteinCoeff χ r) m =
        siegelEisensteinCoeff χ r n * siegelEisensteinCoeff χ r m := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m hn hm
    rcases eq_or_ne n 1 with rfl | hn1
    · simp
    · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
      set e : ℕ := n.factorization p
      have he_pos : 1 ≤ e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
        rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩))
      set q : ℕ := n / p ^ e
      have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      have hn_eq : p ^ e * q = n := Nat.mul_div_cancel' hpe_dvd
      have hq_ne : q ≠ 0 := by
        intro hq0
        rw [hq0, mul_zero] at hn_eq
        exact hn hn_eq.symm
      have hp_ndvd_q : ¬ p ∣ q := by
        intro hpq
        have hsucc : p ^ (e + 1) ∣ n := by
          rcases hpq with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          calc n = p ^ e * q := hn_eq.symm
            _ = p ^ e * (p * t) := by rw [ht]
            _ = p ^ (e + 1) * t := by rw [pow_succ]; ring
        have hle := (hp.pow_dvd_iff_le_factorization hn).mp hsucc
        omega
      have hcop : Nat.Coprime (p ^ e) q := (hp.coprime_iff_not_dvd.mpr hp_ndvd_q).pow_left e
      by_cases hq1 : q = 1
      · rw [hq1, mul_one] at hn_eq
        rw [← hn_eq]
        clear hn_eq hpe_dvd hp_ndvd_q hcop hn hn1 hpn ih hq1 hq_ne q
        revert m
        induction e using Nat.strong_induction_on with
        | ind e ihe =>
          intro m hm
          match e with
          | 0 => simp
          | 1 =>
            rw [pow_one, heckeSeqOpN_prime χ r hp, heckeSeqOp_siegelEisensteinCoeff χ r hp hm,
              siegelEisensteinCoeff_prime χ r hp]
          | k + 2 =>
            have hrec := heckeSeqOpN_prime_pow_succ χ r hp (e := k + 1) (by omega) hm
              (siegelEisensteinCoeff χ r)
            have h1 : ∀ {t : ℕ}, t ≠ 0 →
                heckeSeqOpN χ r (p ^ (k + 1)) (siegelEisensteinCoeff χ r) t =
                  siegelEisensteinCoeff χ r (p ^ (k + 1)) * siegelEisensteinCoeff χ r t :=
              fun ht ↦ ihe (k + 1) (by omega) ht
            have h0 := ihe k (by omega) hm
            have hstep :
                heckeSeqOp χ r p (heckeSeqOpN χ r (p ^ (k + 1)) (siegelEisensteinCoeff χ r)) m =
                  siegelEisensteinCoeff χ r (p ^ (k + 1)) *
                    heckeSeqOp χ r p (siegelEisensteinCoeff χ r) m := by
              rw [heckeSeqOp, heckeSeqOp]
              have hpm_ne : p * m ≠ 0 := mul_ne_zero hp.ne_zero hm
              rw [h1 hpm_ne]
              by_cases hpm : p ∣ m
              · have hdiv_ne : m / p ≠ 0 := by
                  rcases hpm with ⟨t, rfl⟩
                  rw [Nat.mul_div_cancel_left t hp.pos]
                  exact fun ht ↦ hm (by simp [ht])
                simp only [hpm, ↓reduceIte]
                rw [h1 hdiv_ne]
                simp only [smul_eq_mul]
                ring
              · simp [hpm]
            rw [hstep, heckeSeqOp_siegelEisensteinCoeff χ r hp hm] at hrec
            have hprime := siegelEisensteinCoeff_hecke_prime_pow χ r hp k
            simp only [smul_eq_mul, show k + 1 - 1 = k by omega, h0] at hrec
            have hgoal :
                heckeSeqOpN χ r (p ^ (k + 2)) (siegelEisensteinCoeff χ r) m =
                  (((p : ℤ) ^ r + χ p) * siegelEisensteinCoeff χ r (p ^ (k + 1)) -
                    χ p * (p : ℤ) ^ r * siegelEisensteinCoeff χ r (p ^ k)) *
                      siegelEisensteinCoeff χ r m := by
              linarith
            rw [hgoal, hprime]
      · have hpe_lt : p ^ e < n := by
          have hq_gt : 1 < q := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hq_ne, hq1⟩
          have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
          nlinarith
        have hq_lt : q < n := by
          have hpe_gt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
          rw [← hn_eq]
          exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hq_ne) hpe_gt
        rw [← hn_eq, heckeSeqOpN_mul_coprime χ r hcop (pow_ne_zero e hp.ne_zero) hq_ne hm,
          siegelEisensteinCoeff_mul_coprime χ r hcop]
        have hinner :
            heckeSeqOpN χ r (p ^ e) (heckeSeqOpN χ r q (siegelEisensteinCoeff χ r)) m =
              siegelEisensteinCoeff χ r q *
                heckeSeqOpN χ r (p ^ e) (siegelEisensteinCoeff χ r) m := by
          rw [heckeSeqOpN, heckeSeqOpN, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hd_dvd_pe : d ∣ p ^ e :=
            dvd_trans (Nat.dvd_of_mem_divisors hd) (Nat.gcd_dvd_left _ _)
          have hd_dvd_m : d ∣ m := dvd_trans (Nat.dvd_of_mem_divisors hd) (Nat.gcd_dvd_right _ _)
          have hdiv_ne : p ^ e * m / d ^ 2 ≠ 0 := by
            have hd2 : d ^ 2 ∣ p ^ e * m := by rw [sq]; exact mul_dvd_mul hd_dvd_pe hd_dvd_m
            intro h0
            have hmul := Nat.mul_div_cancel' hd2
            rw [h0, mul_zero] at hmul
            exact mul_ne_zero (pow_ne_zero e hp.ne_zero) hm hmul.symm
          rw [ih q hq_lt hq_ne hdiv_ne]
          simp only [smul_eq_mul]
          ring
        rw [hinner, ih (p ^ e) hpe_lt (pow_ne_zero e hp.ne_zero) hm]
        ring

/-- **Geometric Special-Divisor Degree Hecke Eigenrelation**: whenever a degree functional `deg`
is proportional to `siegelEisensteinCoeff χ r` on positive indices (`deg m = c * a_E(m)`), every
formal special divisor `D` supported on positive indices satisfies
`divEval (heckeDivisorOp χ r p D) deg = (χ p + p^r) * divEval D deg`. -/
theorem divEval_heckeDivisorOp_eigen {R : Type*} [CommRing R] (χ : ℕ →* ℤ) (r : ℕ) {p : ℕ}
    (hp : p.Prime) (D : ℕ →₀ R) (hD0 : D 0 = 0) {c : R} {deg : ℕ → R}
    (hdeg : ∀ m : ℕ, m ≠ 0 → deg m = c * (siegelEisensteinCoeff χ r m : R)) :
    divEval (heckeDivisorOp (Int.castRingHom R |>.toMonoidHom.comp χ) r p D) deg =
      ((χ p : R) + (p : R) ^ r) * divEval D deg := by
  rw [divEval_heckeDivisorOp, divEval, divEval, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hm
    exact Finsupp.mem_support_iff.mp hm hD0
  have hpm_ne : p * m ≠ 0 := mul_ne_zero hp.ne_zero hm0
  have heig :
      heckeSeqOp (Int.castRingHom R |>.toMonoidHom.comp χ) r p deg m =
        ((χ p : R) + (p : R) ^ r) * deg m := by
    have hz := heckeSeqOp_siegelEisensteinCoeff χ r hp hm0
    have hcast :
        ((heckeSeqOp χ r p (siegelEisensteinCoeff χ r) m : ℤ) : R) =
          (((χ p + (p : ℤ) ^ r) * siegelEisensteinCoeff χ r m : ℤ) : R) := by
      rw [hz]
    by_cases hpm : p ∣ m
    · have hdiv_ne : m / p ≠ 0 := by
        rcases hpm with ⟨t, rfl⟩
        rw [Nat.mul_div_cancel_left t hp.pos]
        exact fun ht ↦ hm0 (by simp [ht])
      rw [heckeSeqOp_of_dvd _ r hpm, hdeg (p * m) hpm_ne, hdeg (m / p) hdiv_ne, hdeg m hm0]
      rw [heckeSeqOp_of_dvd χ r hpm] at hcast
      simp only [smul_eq_mul, MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe,
        Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at hcast ⊢
      calc c * (siegelEisensteinCoeff χ r (p * m) : R) +
            (χ p : R) * (p : R) ^ r * (c * (siegelEisensteinCoeff χ r (m / p) : R))
          = c * ((siegelEisensteinCoeff χ r (p * m) : R) +
              (χ p : R) * (p : R) ^ r * (siegelEisensteinCoeff χ r (m / p) : R)) := by ring
        _ = c * (((χ p : R) + (p : R) ^ r) * (siegelEisensteinCoeff χ r m : R)) := by rw [hcast]
        _ = ((χ p : R) + (p : R) ^ r) * (c * (siegelEisensteinCoeff χ r m : R)) := by ring
    · rw [heckeSeqOp_of_not_dvd _ r hpm, hdeg (p * m) hpm_ne, hdeg m hm0]
      rw [heckeSeqOp_of_not_dvd χ r hpm] at hcast
      simp only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_natCast] at hcast
      rw [hcast]
      ring
  rw [heig]
  simp only [smul_eq_mul]
  ring

/-- **Prime-Power Hecke Recursion for Divisor-Convolved Families**: for every prime `p`, `k : ℕ`,
and `a : ℕ → M`, applying `heckeSeqOp χ r p` to `weightedDivisorConv χ r a` at `p^(k + 1)`
equals `a(p^(k + 2)) + (χ(p) p^r) • (weightedDivisorConv χ r a (p^(k + 1)) +
weightedDivisorConv χ r a (p^k))`. -/
theorem heckeSeqOp_weightedDivisorConv_prime_pow {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (χ : ℕ →* R) (r : ℕ) {p : ℕ} (hp : p.Prime) (a : ℕ → M) (k : ℕ) :
    heckeSeqOp χ r p (weightedDivisorConv χ r a) (p ^ (k + 1)) =
      a (p ^ (k + 2)) +
        (χ p * (p : R) ^ r) •
          (weightedDivisorConv χ r a (p ^ (k + 1)) + weightedDivisorConv χ r a (p ^ k)) := by
  have hdvd : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero k)
  rw [heckeSeqOp_of_dvd χ r hdvd]
  have hmul : p * p ^ (k + 1) = p ^ (k + 2) := (pow_succ' p (k + 1)).symm
  have hdiv : p ^ (k + 1) / p = p ^ k := by rw [pow_succ', Nat.mul_div_cancel_left _ hp.pos]
  rw [hmul, hdiv, weightedDivisorConv_prime_pow_succ χ r a hp (k + 1), smul_add]
  abel

end MultiplicityRecursions

/-! ### Section 3: Hecke Action on Borcherds Principal Parts & Constant-Term Adjointness -/

section BorcherdsHeckeAdjointness

variable {R : Type*} [CommRing R]

/-- Spherical prime Hecke operator `heckePolarOp χ r p` acting on weakly holomorphic Borcherds
principal-part inputs `f : ℤ →₀ R`, sending each polar mode `c · q^{-m}` (`m ≥ 1`) to
`c · q^{-p m} + 1_{p ∣ m} (χ(p) p^r c) · q^{-m / p}`. -/
@[expose]
def heckePolarOp (χ : ℕ →* R) (r p : ℕ) (f : ℤ →₀ R) : ℤ →₀ R :=
  (polarPart f).sum fun n c ↦
    Finsupp.single (-((p * (-n).toNat : ℕ) : ℤ)) c +
      if p ∣ (-n).toNat then
        Finsupp.single (-(((-n).toNat / p : ℕ) : ℤ)) ((χ p * (p : R) ^ r) * c)
      else 0

@[simp]
theorem heckePolarOp_zero (χ : ℕ →* R) (r p : ℕ) :
    heckePolarOp χ r p (0 : ℤ →₀ R) = 0 := by
  have hp0 : polarPart (0 : ℤ →₀ R) = 0 := by
    ext n
    by_cases hn : n < 0
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, 0 < k ∧ n = -(k : ℤ) := ⟨(-n).toNat, by omega, by omega⟩
      rw [hk.2]
      exact polarPart_apply_of_neg _ hk.1
    · rw [polarPart_apply_of_nonneg _ (not_lt.mp hn)]
      simp
  rw [heckePolarOp, hp0, Finsupp.sum_zero_index]

/-- Evaluation of `heckePolarOp` on a single negative-index polar mode `single (-(m : ℤ)) c`
(`m > 0`). -/
theorem heckePolarOp_single_neg (χ : ℕ →* R) (r p : ℕ) {m : ℕ} (hm : 0 < m) (c : R) :
    heckePolarOp χ r p (Finsupp.single (-(m : ℤ)) c) =
      Finsupp.single (-((p * m : ℕ) : ℤ)) c +
        if p ∣ m then Finsupp.single (-((m / p : ℕ) : ℤ)) ((χ p * (p : R) ^ r) * c) else 0 := by
  have hpol : polarPart (Finsupp.single (-(m : ℤ)) c) = Finsupp.single (-(m : ℤ)) c := by
    ext n
    by_cases hn : n < 0
    · obtain ⟨k, hk0, rfl⟩ : ∃ k : ℕ, 0 < k ∧ n = -(k : ℤ) := ⟨(-n).toNat, by omega, by omega⟩
      rw [polarPart_apply_of_neg _ hk0]
    · rw [polarPart_apply_of_nonneg _ (not_lt.mp hn)]
      have hne : n ≠ -(m : ℤ) := by omega
      exact (Finsupp.single_eq_of_ne (b := c) hne).symm
  rw [heckePolarOp, hpol]
  rw [Finsupp.sum_single_index]
  · simp only [neg_neg, Int.toNat_natCast]
  · simp

/-- **Exact Borcherds Constant-Term Hecke Adjointness**: for every weakly holomorphic input
`f : ℤ →₀ R`, integer `p : ℕ`, and arithmetic sequence `g : ℕ → R`,
`CT⟨T_p^{pol} f, natExt g⟩ = CT⟨polarPart f, natExt (T_p g)⟩`. -/
theorem borcherdsConstTerm_heckePolarOp (χ : ℕ →* R) (r p : ℕ) (f : ℤ →₀ R) (g : ℕ → R) :
    borcherdsConstTerm (heckePolarOp χ r p f) (natExt g) =
      borcherdsConstTerm (polarPart f) (natExt (heckeSeqOp χ r p g)) := by
  rw [heckePolarOp, borcherdsConstTerm_eq_sum]
  have hlin : ∀ (S : Finset ℤ) (F : ℤ → ℤ →₀ R),
      borcherdsConstTerm (∑ n ∈ S, F n) (natExt g) =
        ∑ n ∈ S, borcherdsConstTerm (F n) (natExt g) := by
    intro S F
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.sum_insert hat, borcherdsConstTerm_add_left, ih, Finset.sum_insert hat]
  rw [← borcherdsConstTerm_eq_sum, Finsupp.sum, hlin, borcherdsConstTerm_eq_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_neg : n < 0 := by
    by_contra hge
    have h0 := polarPart_apply_of_nonneg f (not_lt.mp hge)
    exact Finsupp.mem_support_iff.mp hn h0
  set m : ℕ := (-n).toNat
  have hm_eq : -n = (m : ℤ) := by omega
  rw [borcherdsConstTerm_add_left, borcherdsConstTerm_single, neg_neg, natExt_natCast, hm_eq,
    natExt_natCast, heckeSeqOp]
  by_cases hpm : p ∣ m
  · simp only [hpm, ↓reduceIte]
    rw [borcherdsConstTerm_single, neg_neg, natExt_natCast]
    simp only [smul_eq_mul]
    ring
  · simp [hpm]

/-- **Hecke Eigen-Scaling of Borcherds Siegel–Eisenstein Pairings**: for every weakly holomorphic
`f : ℤ →₀ R` and prime `p`,
`CT⟨T_p^{pol} f, a_E⟩ = (χ(p) + p^r) * CT⟨polarPart f, a_E⟩`. -/
theorem borcherdsConstTerm_heckePolarOp_siegel (χ : ℕ →* ℤ) (r : ℕ) {p : ℕ} (hp : p.Prime)
    (f : ℤ →₀ R) :
    borcherdsConstTerm (heckePolarOp (Int.castRingHom R |>.toMonoidHom.comp χ) r p f)
        (natExt fun m ↦ (siegelEisensteinCoeff χ r m : R)) =
      ((χ p : R) + (p : R) ^ r) *
        borcherdsConstTerm (polarPart f)
          (natExt fun m ↦ (siegelEisensteinCoeff χ r m : R)) := by
  rw [borcherdsConstTerm_heckePolarOp, borcherdsConstTerm_eq_sum,
    borcherdsConstTerm_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_neg : n < 0 := by
    by_contra hge
    exact Finsupp.mem_support_iff.mp hn (polarPart_apply_of_nonneg f (not_lt.mp hge))
  set m : ℕ := (-n).toNat
  have hm_eq : -n = (m : ℤ) := by omega
  have hm_ne : m ≠ 0 := by omega
  rw [hm_eq, natExt_natCast, natExt_natCast]
  have hz := heckeSeqOp_siegelEisensteinCoeff χ r hp hm_ne
  have hcast :
      ((heckeSeqOp χ r p (siegelEisensteinCoeff χ r) m : ℤ) : R) =
        (((χ p + (p : ℤ) ^ r) * siegelEisensteinCoeff χ r m : ℤ) : R) := by
    rw [hz]
  have heig :
      heckeSeqOp (Int.castRingHom R |>.toMonoidHom.comp χ) r p
          (fun k ↦ (siegelEisensteinCoeff χ r k : R)) m =
        ((χ p : R) + (p : R) ^ r) * (siegelEisensteinCoeff χ r m : R) := by
    by_cases hpm : p ∣ m
    · rw [heckeSeqOp_of_dvd _ r hpm]
      rw [heckeSeqOp_of_dvd χ r hpm] at hcast
      simpa [smul_eq_mul] using hcast
    · rw [heckeSeqOp_of_not_dvd _ r hpm]
      rw [heckeSeqOp_of_not_dvd χ r hpm] at hcast
      simpa using hcast
  rw [heig]
  ring

/-- Every coefficient of `heckePolarOp χ r p f` at a non-negative index `n ≥ 0` vanishes
(when `p > 0`), so `heckePolarOp` preserves strictly polar inputs. -/
theorem heckePolarOp_apply_of_nonneg (χ : ℕ →* R) (r : ℕ) {p : ℕ} (hp : p.Prime)
    (f : ℤ →₀ R) {n : ℤ} (hn : 0 ≤ n) :
    heckePolarOp χ r p f n = 0 := by
  rw [heckePolarOp, Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk_neg : k < 0 := by
    by_contra hge
    exact Finsupp.mem_support_iff.mp hk (polarPart_apply_of_nonneg f (not_lt.mp hge))
  set m : ℕ := (-k).toNat
  have hm_pos : 0 < m := by omega
  have h1 : n ≠ (-((p * m : ℕ) : ℤ)) := by
    have : 0 < p * m := mul_pos hp.pos hm_pos
    omega
  change (Finsupp.single (-((p * m : ℕ) : ℤ)) (polarPart f k) +
    if p ∣ m then Finsupp.single (-((m / p : ℕ) : ℤ)) ((χ p * (p : R) ^ r) * polarPart f k)
    else 0) n = 0
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne h1, zero_add]
  by_cases hpk : p ∣ m
  · have hdiv_pos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm_pos hpk) hp.pos
    have h2 : n ≠ (-((m / p : ℕ) : ℤ)) := by omega
    simp only [hpk, ↓reduceIte]
    exact Finsupp.single_eq_of_ne h2
  · simp [hpk]

/-- **Commutativity of Principal-Part Hecke Operators**: for all primes `p, q` and every
`f : ℤ →₀ R`, `heckePolarOp χ r p (heckePolarOp χ r q f)` equals
`heckePolarOp χ r q (heckePolarOp χ r p f)`. -/
theorem heckePolarOp_comm (χ : ℕ →* R) (r : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (f : ℤ →₀ R) :
    heckePolarOp χ r p (heckePolarOp χ r q f) = heckePolarOp χ r q (heckePolarOp χ r p f) := by
  ext n
  by_cases hn : 0 ≤ n
  · rw [heckePolarOp_apply_of_nonneg χ r hp _ hn, heckePolarOp_apply_of_nonneg χ r hq _ hn]
  · set m : ℕ := (-n).toNat
    have hm_eq : n = -(m : ℤ) := by omega
    let δ : ℕ → R := fun k ↦ if k = m then 1 else 0
    have heval : ∀ g : ℤ →₀ R, (∀ k : ℤ, 0 ≤ k → g k = 0) →
        borcherdsConstTerm g (natExt δ) = g n := by
      intro g hg0
      rw [borcherdsConstTerm_eq_sum]
      by_cases hmem : n ∈ g.support
      · rw [Finset.sum_eq_single n]
        · rw [hm_eq, neg_neg, natExt_natCast]
          simp [δ]
        · intro k hk hkn
          have hk_neg : k < 0 := by
            by_contra hge
            exact Finsupp.mem_support_iff.mp hk (hg0 k (not_lt.mp hge))
          have hk_eq : -k = ((-k).toNat : ℤ) := by omega
          have hne : (-k).toNat ≠ m := by omega
          rw [hk_eq, natExt_natCast]
          simp [δ, hne]
        · intro hnot; exact (hnot hmem).elim
      · rw [Finset.sum_eq_zero]
        · exact (Finsupp.notMem_support_iff.mp hmem).symm
        · intro k hk
          have hk_neg : k < 0 := by
            by_contra hge
            exact Finsupp.mem_support_iff.mp hk (hg0 k (not_lt.mp hge))
          have hk_eq : -k = ((-k).toNat : ℤ) := by omega
          have hne : (-k).toNat ≠ m := by
            intro h
            have : k = n := by omega
            exact hmem (this ▸ hk)
          rw [hk_eq, natExt_natCast]
          simp [δ, hne]
    have hpol_eq : ∀ g : ℤ →₀ R, (∀ k : ℤ, 0 ≤ k → g k = 0) → polarPart g = g := by
      intro g hg0
      ext k
      by_cases hk : k < 0
      · obtain ⟨t, ht0, rfl⟩ : ∃ t : ℕ, 0 < t ∧ k = -(t : ℤ) := ⟨(-k).toNat, by omega, by omega⟩
        rw [polarPart_apply_of_neg _ ht0]
      · rw [polarPart_apply_of_nonneg _ (not_lt.mp hk), hg0 k (not_lt.mp hk)]
    have h1 := borcherdsConstTerm_heckePolarOp χ r p (heckePolarOp χ r q f) δ
    have h2 := borcherdsConstTerm_heckePolarOp χ r q (heckePolarOp χ r p f) δ
    rw [heval _ (fun _ h ↦ heckePolarOp_apply_of_nonneg χ r hp _ h),
      hpol_eq _ (fun _ h ↦ heckePolarOp_apply_of_nonneg χ r hq _ h),
      borcherdsConstTerm_heckePolarOp χ r q f] at h1
    rw [heval _ (fun _ h ↦ heckePolarOp_apply_of_nonneg χ r hq _ h),
      hpol_eq _ (fun _ h ↦ heckePolarOp_apply_of_nonneg χ r hp _ h),
      borcherdsConstTerm_heckePolarOp χ r p f] at h2
    have hcomm : heckeSeqOp χ r q (heckeSeqOp χ r p δ) = heckeSeqOp χ r p (heckeSeqOp χ r q δ) :=
      funext fun k ↦ heckeSeqOp_comm χ r hq hp δ k
    rw [h1, h2, hcomm]

end BorcherdsHeckeAdjointness

end PaperLib.HeckeSpecialDivisor
