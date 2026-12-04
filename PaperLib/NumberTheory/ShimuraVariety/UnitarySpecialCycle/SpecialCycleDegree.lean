/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight.ArchimedeanGreenDecay
public import PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight.KudlaRapoportDegree
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.KudlaMillsonTheta

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Special-Cycle Degree Formula, Twisted Siegel–Eisenstein Coefficients, and Convergence

This module develops the arithmetic and geometric degree theory of Kudla–Millson special divisors
`Z(m)` on unitary Shimura varieties of signature `(d, 1)` (`n = d + 1`, `r = n - 1`), proving
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Dirichlet Divisor Convolution & Twisted Siegel–Eisenstein Coefficients**: Defines `divConv`,
   `divUnit`, `IsCoprimeMultiplicative`, and `siegelEisensteinCoeff χ r m = ∑_{d ∣ m} χ(m/d) d^r`,
   proving commutativity, associativity, coprime multiplicativity, Euler factorization over prime
   powers, exact Hecke eigenrelations, exact links to `BhkryGreenHeight.KudlaRapoportDegree`
   (`krInertAlternatingDim`, `krSplitMult`, `localSiegelDensityPoly`), polynomial growth bounds
   `|a_E(m)| ≤ m^(r + 1)`, and universal positivity `0 < a_E(m)` for quadratic characters (`r ≥ 1`).
2. **Divisor-Convolution Compatibility & Primitive Cycle Decomposition**: Transfers proportional
   degree identities `deg m = c * a_E(m)` across Dirichlet convolutions `divConv w` and
   square-divisor imprimitive sums `sqDivConv f m = ∑_{c^2 ∣ m} f(m / c^2)`, proving exact
   prime-power and squarefree identities.
3. **Geometric Degree Formula, Kudla–Millson Generating Series & Archimedean Convergence**: Defines
   `siegelEisensteinPartialSum` and `kmCycleGeneratingSeries`, connects `KudlaMillsonTheta` Thom
   pairings to `c * siegelEisensteinPartialSum`, proves absolute summability of the full generating
   series for all `y > 0`, and establishes `O(exp(-4π y) / y)` convergence of the archimedean Kudla
   Green tail via `BhkryGreenHeight.ArchimedeanGreenDecay`.
4. **Concrete Character `χ₄` (`ℚ(i)`, Signature `(2, 1)`)**: Constructs `chiFour : ℕ →* ℤ` and
   gives closed `0`-binder witnesses verifying exact values, Hecke relations, positivity, generating
   series summability, and joint compatibility with `KudlaMillsonTheta.kmForm_witness_sig21`.

## References

* S. S. Kudla and J. J. Millson, *Intersection numbers of cycles on locally symmetric spaces and
  Fourier coefficients of holomorphic modular forms in several complex variables*, Publ. Math.
  IHÉS **71** (1990), 121–172.
* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646.
* S. S. Kudla and M. Rapoport, *Special cycles on unitary Shimura varieties I. Unramified local
  theory*, Invent. Math. **184** (2011), no. 3, 629–682.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.
-/

public noncomputable section

open Asymptotics Complex Filter Finset Polynomial
open PaperLib.KudlaMillsonTheta
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open scoped BigOperators Real Topology

namespace PaperLib.SpecialCycleDegree

/-! ### Section 1: Dirichlet Divisor Convolution and Twisted Siegel–Eisenstein Coefficients -/

/-- Dirichlet divisor convolution `(f *ᵈ g)(m) = ∑_{d ∣ m} f(d) g(m / d)`. -/
@[expose] def divConv {R : Type*} [CommSemiring R] (f g : ℕ → R) (m : ℕ) : R :=
  ∑ d ∈ m.divisors, f d * g (m / d)

/-- Dirichlet convolution identity `δ₁(m) = 1` if `m = 1` else `0`. -/
@[expose] def divUnit (R : Type*) [CommSemiring R] (m : ℕ) : R :=
  if m = 1 then 1 else 0

/-- Coprime multiplicativity of an arithmetic function `f : ℕ → R`. -/
@[expose] def IsCoprimeMultiplicative {R : Type*} [CommSemiring R] (f : ℕ → R) : Prop :=
  f 1 = 1 ∧ ∀ ⦃m n : ℕ⦄, Nat.Coprime m n → f (m * n) = f m * f n

/-- Twisted Siegel–Eisenstein Fourier coefficient `a_E(m) = ∑_{d ∣ m} χ(m / d) d^r`. -/
@[expose] def siegelEisensteinCoeff (χ : ℕ →* ℤ) (r m : ℕ) : ℤ :=
  ∑ d ∈ m.divisors, χ (m / d) * (d : ℤ) ^ r

/-- Vanishing of `divConv` at `m = 0`. -/
@[simp] theorem divConv_zero {R : Type*} [CommSemiring R] (f g : ℕ → R) :
    divConv f g 0 = 0 := by simp [divConv]

/-- Evaluation of `divConv` at `m = 1`. -/
@[simp] theorem divConv_one {R : Type*} [CommSemiring R] (f g : ℕ → R) :
    divConv f g 1 = f 1 * g 1 := by simp [divConv]

/-- Commutativity of Dirichlet divisor convolution `divConv f g = divConv g f`. -/
theorem divConv_comm {R : Type*} [CommSemiring R] (f g : ℕ → R) (m : ℕ) :
    divConv f g m = divConv g f m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · unfold divConv
    refine Finset.sum_nbij' (fun d ↦ m / d) (fun d ↦ m / d) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hm⟩
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hm⟩
    · intro d hd; exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hm
    · intro d hd; exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hm
    · intro d hd; rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hm, mul_comm]

/-- Left identity law `divConv (divUnit R) f m = f m` for `m ≠ 0`. -/
theorem divConv_unit_left {R : Type*} [CommSemiring R] (f : ℕ → R) {m : ℕ} (hm : m ≠ 0) :
    divConv (divUnit R) f m = f m := by
  unfold divConv
  rw [Finset.sum_eq_single 1 (fun d _ hd ↦ by simp [divUnit, hd])
    (fun h ↦ absurd (Nat.one_mem_divisors.mpr hm) h)]
  simp [divUnit]

/-- Right identity law `divConv f (divUnit R) m = f m` for `m ≠ 0`. -/
theorem divConv_unit_right {R : Type*} [CommSemiring R] (f : ℕ → R) {m : ℕ} (hm : m ≠ 0) :
    divConv f (divUnit R) m = f m := by
  rw [divConv_comm, divConv_unit_left f hm]

/-- Left scalar linearity of `divConv`. -/
theorem divConv_smul_left {R : Type*} [CommSemiring R] (c : R) (f g : ℕ → R) (m : ℕ) :
    divConv (fun k ↦ c * f k) g m = c * divConv f g m := by
  unfold divConv; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right scalar linearity of `divConv`. -/
theorem divConv_smul_right {R : Type*} [CommSemiring R] (c : R) (f g : ℕ → R) (m : ℕ) :
    divConv f (fun k ↦ c * g k) m = c * divConv f g m := by
  rw [divConv_comm, divConv_smul_left, divConv_comm]

/-- Associativity of Dirichlet divisor convolution. -/
theorem divConv_assoc {R : Type*} [CommSemiring R] (f g h : ℕ → R) (m : ℕ) :
    divConv (divConv f g) h m = divConv f (divConv g h) m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · unfold divConv
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_sigma' m.divisors (fun d ↦ d.divisors)
        (fun d a ↦ f a * g (d / a) * h (m / d)),
      Finset.sum_sigma' m.divisors (fun a ↦ (m / a).divisors)
        (fun a b ↦ f a * (g b * h (m / a / b)))]
    refine Finset.sum_nbij'
      (fun x : (_ : ℕ) × ℕ ↦ (⟨x.2, x.1 / x.2⟩ : (_ : ℕ) × ℕ))
      (fun y : (_ : ℕ) × ℕ ↦ (⟨y.1 * y.2, y.1⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨d, a⟩ hx
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hx ⊢
      rcases hx with ⟨⟨hd, _⟩, ⟨ha, hd0⟩⟩
      have ha0 : a ≠ 0 := by rintro rfl; exact hd0 (zero_dvd_iff.mp ha)
      refine ⟨⟨dvd_trans ha hd, hm⟩, ⟨?_, Nat.div_ne_zero_iff.mpr ⟨ha0, Nat.le_of_dvd
        (Nat.pos_of_ne_zero hm) (dvd_trans ha hd)⟩⟩⟩
      rcases ha with ⟨b, rfl⟩; rcases hd with ⟨c, rfl⟩
      rw [Nat.mul_div_cancel_left b (Nat.pos_of_ne_zero ha0),
        mul_assoc, Nat.mul_div_cancel_left (b * c) (Nat.pos_of_ne_zero ha0)]
      exact dvd_mul_right b c
    · rintro ⟨a, b⟩ hy
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hy ⊢
      rcases hy with ⟨⟨ha, _⟩, ⟨hb, _⟩⟩
      have hab : a * b ∣ m := by
        rcases hb with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        calc m = a * (m / a) := (Nat.mul_div_cancel' ha).symm
          _ = a * (b * c) := by rw [hc]
          _ = a * b * c := by ring
      have hab0 : a * b ≠ 0 := by rintro h0; exact hm (zero_dvd_iff.mp (h0 ▸ hab))
      exact ⟨⟨hab, hm⟩, ⟨dvd_mul_right a b, hab0⟩⟩
    · rintro ⟨d, a⟩ hx
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hx
      exact Sigma.ext (Nat.mul_div_cancel' hx.2.1) HEq.rfl
    · rintro ⟨a, b⟩ hy
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hy
      have ha0 : a ≠ 0 := by rintro rfl; exact hm (zero_dvd_iff.mp hy.1.1)
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left b (Nat.pos_of_ne_zero ha0)))
    · rintro ⟨d, a⟩ hx
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hx
      rcases hx with ⟨⟨hd, _⟩, ⟨ha, hd0⟩⟩
      rcases ha with ⟨b, rfl⟩; rcases hd with ⟨c, rfl⟩
      have ha0 : a ≠ 0 := left_ne_zero_of_mul hd0
      have hb0 : b ≠ 0 := right_ne_zero_of_mul hd0
      dsimp only
      rw [Nat.mul_div_cancel_left b (Nat.pos_of_ne_zero ha0),
        Nat.mul_div_cancel_left c (Nat.pos_of_ne_zero hd0),
        mul_assoc a b c, Nat.mul_div_cancel_left (b * c) (Nat.pos_of_ne_zero ha0),
        Nat.mul_div_cancel_left c (Nat.pos_of_ne_zero hb0), mul_assoc]

/-- Evaluation of `divConv f g` at a prime power `p^k`. -/
theorem divConv_prime_pow {R : Type*} [CommSemiring R] (f g : ℕ → R) {p : ℕ} (hp : p.Prime)
    (k : ℕ) :
    divConv f g (p ^ k) = ∑ j ∈ Finset.range (k + 1), f (p ^ j) * g (p ^ (k - j)) := by
  unfold divConv; rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  dsimp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div hjk hp.pos]

/-- Euler factorization: every coprime-multiplicative function is the product over prime powers. -/
theorem isCoprimeMultiplicative_eq_prod_primeFactors {R : Type*} [CommSemiring R] {f : ℕ → R}
    (hf : IsCoprimeMultiplicative f) {m : ℕ} (hm : m ≠ 0) :
    f m = ∏ p ∈ m.primeFactors, f (p ^ (m.factorization p)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_ne m 1 with rfl | hm1
    · simp [hf.1]
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      have hfac_pos : 0 < m.factorization p := by
        have hmem : p ∈ m.factorization.support := by
          rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hp, hpm, hm⟩
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
      set k : ℕ := m.factorization p
      set q : ℕ := m / p ^ k
      have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
      have hm_eq : p ^ k * q = m := Nat.mul_div_cancel' hpk_dvd
      have hq_ne : q ≠ 0 := by rintro hq0; rw [hq0, mul_zero] at hm_eq; exact hm hm_eq.symm
      have hp_ndvd_q : ¬ p ∣ q := by
        intro hpq
        have hsucc : p ^ (k + 1) ∣ m := by
          rcases hpq with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          calc m = p ^ k * q := hm_eq.symm
            _ = p ^ k * (p * t) := by rw [ht]
            _ = p ^ (k + 1) * t := by rw [pow_succ]; ring
        have hle := (hp.pow_dvd_iff_le_factorization hm).mp hsucc
        omega
      have hcop : Nat.Coprime (p ^ k) q :=
        (hp.coprime_iff_not_dvd.mpr hp_ndvd_q).pow_left k
      have hq_lt : q < m := by
        have hpk_gt : 1 < p ^ k := one_lt_pow₀ hp.one_lt hfac_pos.ne'
        have hq_pos : 0 < q := Nat.pos_of_ne_zero hq_ne
        nlinarith
      have hpf : m.primeFactors = insert p q.primeFactors := by
        rw [← hm_eq, Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) hq_ne,
          Nat.primeFactors_pow p hfac_pos.ne', hp.primeFactors, Finset.singleton_union]
      have hp_not_q : p ∉ q.primeFactors := fun h ↦ hp_ndvd_q (Nat.dvd_of_mem_primeFactors h)
      rw [← hm_eq, hf.2 hcop, ih q hq_lt hq_ne, hm_eq, hpf, Finset.prod_insert hp_not_q]
      congr 1
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hrp : r ≠ p := fun h ↦ hp_not_q (h ▸ hr)
      have hrf : m.factorization r = q.factorization r := by
        rw [← hm_eq, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hq_ne, Finsupp.add_apply,
          hp.factorization_pow, Finsupp.single_eq_of_ne hrp, zero_add]
      rw [hrf]

private lemma coprime_gcd_mul_gcd_eq {d m n : ℕ} (hcop : Nat.Coprime m n) (hdm : d ∣ m * n) :
    Nat.gcd d m * Nat.gcd d n = d := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simpa using (zero_dvd_iff.mp hdm)
  · have hcop_g : Nat.Coprime (Nat.gcd d m) (Nat.gcd d n) :=
      (hcop.coprime_dvd_left (Nat.gcd_dvd_right d m)).coprime_dvd_right (Nat.gcd_dvd_right d n)
    refine Nat.dvd_antisymm
      (hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d m) (Nat.gcd_dvd_left d n)) ?_
    set a := Nat.gcd d m
    have ha_pos : 0 < a := Nat.gcd_pos_of_pos_left m (Nat.pos_of_ne_zero hd0)
    have hcop_q : Nat.Coprime (d / a) (m / a) := Nat.coprime_div_gcd_div_gcd ha_pos
    have hda_dvd_mn : d / a ∣ (m / a) * n := by
      rcases hdm with ⟨t, ht⟩
      refine ⟨t, Nat.eq_of_mul_eq_mul_left ha_pos ?_⟩
      calc a * ((m / a) * n) = (a * (m / a)) * n := by ring
        _ = m * n := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right d m)]
        _ = d * t := ht
        _ = (a * (d / a)) * t := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d m)]
        _ = a * ((d / a) * t) := by ring
    have hda_dvd_n : d / a ∣ n := hcop_q.dvd_of_dvd_mul_left hda_dvd_mn
    have hda_dvd_g : d / a ∣ Nat.gcd d n :=
      Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d m)) hda_dvd_n
    conv_lhs => rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left d m)]
    exact mul_dvd_mul_left a hda_dvd_g

/-- Coprime multiplicativity of `divConv f g` when both `f` and `g` are coprime-multiplicative. -/
theorem divConv_mul_coprime {R : Type*} [CommSemiring R] {f g : ℕ → R}
    (hf : IsCoprimeMultiplicative f) (hg : IsCoprimeMultiplicative g)
    {m n : ℕ} (hcop : Nat.Coprime m n) :
    divConv f g (m * n) = divConv f g m * divConv f g n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  unfold divConv; rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij'
    (fun d : ℕ ↦ (Nat.gcd d m, Nat.gcd d n))
    (fun p : ℕ × ℕ ↦ p.1 * p.2) ?_ ?_ ?_ ?_ ?_
  · intro d _
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d m, hm⟩,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d n, hn⟩⟩
  · rintro ⟨a, b⟩ hp
    rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors ha)
      (Nat.dvd_of_mem_divisors hb), mul_ne_zero hm hn⟩
  · intro d hd
    exact coprime_gcd_mul_gcd_eq hcop (Nat.dvd_of_mem_divisors hd)
  · rintro ⟨a, b⟩ hp
    rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
    have ham : a ∣ m := Nat.dvd_of_mem_divisors ha
    have hbn : b ∣ n := Nat.dvd_of_mem_divisors hb
    have hbm : Nat.Coprime b m := (hcop.coprime_dvd_right hbn).symm
    have han : Nat.Coprime a n := hcop.coprime_dvd_left ham
    ext <;> dsimp only
    · rw [mul_comm, hbm.gcd_mul_left_cancel, Nat.gcd_eq_left ham]
    · rw [han.gcd_mul_left_cancel, Nat.gcd_eq_left hbn]
  · intro d hd
    have hdm : d ∣ m * n := Nat.dvd_of_mem_divisors hd
    set a := Nat.gcd d m; set b := Nat.gcd d n
    have ham : a ∣ m := Nat.gcd_dvd_right d m
    have hbn : b ∣ n := Nat.gcd_dvd_right d n
    have hab : a * b = d := coprime_gcd_mul_gcd_eq hcop hdm
    have hcop_ab : Nat.Coprime a b := hcop.coprime_dvd_left ham |>.coprime_dvd_right hbn
    have hcop_q : Nat.Coprime (m / a) (n / b) :=
      hcop.coprime_dvd_left (Nat.div_dvd_of_dvd ham) |>.coprime_dvd_right (Nat.div_dvd_of_dvd hbn)
    have hq : m * n / d = (m / a) * (n / b) := by
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0)
      calc d * (m * n / d) = m * n := Nat.mul_div_cancel' hdm
        _ = (a * (m / a)) * (b * (n / b)) := by
              rw [Nat.mul_div_cancel' ham, Nat.mul_div_cancel' hbn]
        _ = (a * b) * ((m / a) * (n / b)) := by ring
        _ = d * ((m / a) * (n / b)) := by rw [hab]
    dsimp only
    rw [hq, ← hab, hf.2 hcop_ab, hg.2 hcop_q]; ring

/-- Dirichlet convolution preserves coprime multiplicativity. -/
theorem isCoprimeMultiplicative_divConv {R : Type*} [CommSemiring R] {f g : ℕ → R}
    (hf : IsCoprimeMultiplicative f) (hg : IsCoprimeMultiplicative g) :
    IsCoprimeMultiplicative (divConv f g) :=
  ⟨by rw [divConv_one, hf.1, hg.1, mul_one], fun _ _ hcop ↦ divConv_mul_coprime hf hg hcop⟩

/-- `siegelEisensteinCoeff χ r` is the Dirichlet convolution `(d ↦ d^r) *ᵈ χ`. -/
theorem siegelEisensteinCoeff_eq_divConv (χ : ℕ →* ℤ) (r m : ℕ) :
    siegelEisensteinCoeff χ r m = divConv (fun d ↦ (d : ℤ) ^ r) (fun d ↦ χ d) m := by
  unfold siegelEisensteinCoeff divConv
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Vanishing of `siegelEisensteinCoeff` at `m = 0`. -/
@[simp] theorem siegelEisensteinCoeff_zero (χ : ℕ →* ℤ) (r : ℕ) :
    siegelEisensteinCoeff χ r 0 = 0 := by simp [siegelEisensteinCoeff]

/-- Normalization `siegelEisensteinCoeff χ r 1 = 1`. -/
@[simp] theorem siegelEisensteinCoeff_one (χ : ℕ →* ℤ) (r : ℕ) :
    siegelEisensteinCoeff χ r 1 = 1 := by simp [siegelEisensteinCoeff]

/-- Exact prime-power expansion `a_E(p^k) = ∑_{j=0}^k χ(p)^(k - j) (p^r)^j`. -/
theorem siegelEisensteinCoeff_prime_pow (χ : ℕ →* ℤ) (r : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    siegelEisensteinCoeff χ r (p ^ k) =
      ∑ j ∈ Finset.range (k + 1), χ p ^ (k - j) * ((p : ℤ) ^ r) ^ j := by
  rw [siegelEisensteinCoeff_eq_divConv, divConv_prime_pow _ _ hp k]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_pow, Nat.cast_pow, ← pow_mul, mul_comm j r, pow_mul, mul_comm]

/-- Evaluation at a prime `p`: `a_E(p) = χ(p) + p^r`. -/
theorem siegelEisensteinCoeff_prime (χ : ℕ →* ℤ) (r : ℕ) {p : ℕ} (hp : p.Prime) :
    siegelEisensteinCoeff χ r p = χ p + (p : ℤ) ^ r := by
  simpa [Finset.sum_range_succ] using siegelEisensteinCoeff_prime_pow χ r hp 1

/-- Coprime multiplicativity of `siegelEisensteinCoeff χ r`. -/
theorem isCoprimeMultiplicative_siegelEisensteinCoeff (χ : ℕ →* ℤ) (r : ℕ) :
    IsCoprimeMultiplicative (siegelEisensteinCoeff χ r) := by
  have hpow : IsCoprimeMultiplicative (fun d : ℕ ↦ (d : ℤ) ^ r) :=
    ⟨by simp, fun m n _ ↦ by dsimp only; rw [Nat.cast_mul, mul_pow]⟩
  have hchi : IsCoprimeMultiplicative (fun d : ℕ ↦ χ d) :=
    ⟨map_one χ, fun m n _ ↦ map_mul χ m n⟩
  have hconv := isCoprimeMultiplicative_divConv hpow hchi
  have heq : siegelEisensteinCoeff χ r = divConv (fun d ↦ (d : ℤ) ^ r) (fun d ↦ χ d) :=
    funext (siegelEisensteinCoeff_eq_divConv χ r)
  rwa [heq]

/-- Multiplicativity across coprime arguments `a_E(m * n) = a_E(m) * a_E(n)`. -/
theorem siegelEisensteinCoeff_mul_coprime (χ : ℕ →* ℤ) (r : ℕ) {m n : ℕ} (hcop : Nat.Coprime m n) :
    siegelEisensteinCoeff χ r (m * n) =
      siegelEisensteinCoeff χ r m * siegelEisensteinCoeff χ r n :=
  (isCoprimeMultiplicative_siegelEisensteinCoeff χ r).2 hcop

/-- Global Euler factorization of `siegelEisensteinCoeff χ r m` over prime powers. -/
theorem siegelEisensteinCoeff_eq_prod_primeFactors (χ : ℕ →* ℤ) (r : ℕ) {m : ℕ} (hm : m ≠ 0) :
    siegelEisensteinCoeff χ r m =
      ∏ p ∈ m.primeFactors, siegelEisensteinCoeff χ r (p ^ (m.factorization p)) :=
  isCoprimeMultiplicative_eq_prod_primeFactors
    (isCoprimeMultiplicative_siegelEisensteinCoeff χ r) hm

/-- One-step prime-power recursion `a_E(p^(k+1)) = χ(p) * a_E(p^k) + (p^r)^(k+1)`. -/
theorem siegelEisensteinCoeff_prime_pow_succ (χ : ℕ →* ℤ) (r : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    siegelEisensteinCoeff χ r (p ^ (k + 1)) =
      χ p * siegelEisensteinCoeff χ r (p ^ k) + ((p : ℤ) ^ r) ^ (k + 1) := by
  rw [siegelEisensteinCoeff_prime_pow χ r hp (k + 1), siegelEisensteinCoeff_prime_pow χ r hp k,
    Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.succ_sub hjk, pow_succ]; ring

/-- **Hecke Eigenrelation (Prime Powers)**:
`a_E(p^(k+2)) = (p^r + χ(p)) * a_E(p^(k+1)) - χ(p) * p^r * a_E(p^k)`. -/
theorem siegelEisensteinCoeff_hecke_prime_pow (χ : ℕ →* ℤ) (r : ℕ) {p : ℕ} (hp : p.Prime)
    (k : ℕ) :
    siegelEisensteinCoeff χ r (p ^ (k + 2)) =
      ((p : ℤ) ^ r + χ p) * siegelEisensteinCoeff χ r (p ^ (k + 1)) -
        χ p * (p : ℤ) ^ r * siegelEisensteinCoeff χ r (p ^ k) := by
  have h1 := siegelEisensteinCoeff_prime_pow_succ χ r hp k
  have h2 := siegelEisensteinCoeff_prime_pow_succ χ r hp (k + 1)
  rw [show k + 1 + 1 = k + 2 by omega] at h2
  rw [h2, pow_succ ((p : ℤ) ^ r) (k + 1)]
  linear_combination -((p : ℤ) ^ r) * h1

/-- **Global Hecke Eigenrelation (`p ∤ m`)**: `a_E(p * m) = (p^r + χ(p)) * a_E(m)`. -/
theorem siegelEisensteinCoeff_hecke_of_not_dvd (χ : ℕ →* ℤ) (r : ℕ) {p m : ℕ}
    (hp : p.Prime) (hnd : ¬ p ∣ m) :
    siegelEisensteinCoeff χ r (p * m) =
      ((p : ℤ) ^ r + χ p) * siegelEisensteinCoeff χ r m := by
  rw [siegelEisensteinCoeff_mul_coprime χ r (hp.coprime_iff_not_dvd.mpr hnd),
    siegelEisensteinCoeff_prime χ r hp]; ring

/-- **Global Hecke Eigenrelation (`p ∣ m`)**:
`a_E(p * m) + χ(p) * p^r * a_E(m / p) = (p^r + χ(p)) * a_E(m)`. -/
theorem siegelEisensteinCoeff_hecke_of_dvd (χ : ℕ →* ℤ) (r : ℕ) {p m : ℕ}
    (hp : p.Prime) (hm : m ≠ 0) (hdvd : p ∣ m) :
    siegelEisensteinCoeff χ r (p * m) + χ p * (p : ℤ) ^ r * siegelEisensteinCoeff χ r (m / p) =
      ((p : ℤ) ^ r + χ p) * siegelEisensteinCoeff χ r m := by
  set k : ℕ := m.factorization p
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
    rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hp, hdvd, hm⟩))
  set q : ℕ := m / p ^ k
  have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
  have hm_eq : p ^ k * q = m := Nat.mul_div_cancel' hpk_dvd
  have hp_ndvd_q : ¬ p ∣ q := by
    intro hpq
    have hsucc : p ^ (k + 1) ∣ m := by
      rcases hpq with ⟨t, ht⟩; refine ⟨t, ?_⟩
      calc m = p ^ k * q := hm_eq.symm
        _ = p ^ k * (p * t) := by rw [ht]
        _ = p ^ (k + 1) * t := by rw [pow_succ]; ring
    have hle := (hp.pow_dvd_iff_le_factorization hm).mp hsucc
    omega
  have hcop : ∀ j : ℕ, Nat.Coprime (p ^ j) q :=
    fun j ↦ (hp.coprime_iff_not_dvd.mpr hp_ndvd_q).pow_left j
  obtain ⟨t, ht⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  have hpm : p * m = p ^ (t + 2) * q := by rw [← hm_eq, ht, pow_succ, pow_succ]; ring
  have hdiv : m / p = p ^ t * q := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [Nat.mul_div_cancel' hdvd, ← hm_eq, ht, pow_succ]; ring
  rw [hpm, hdiv, ← hm_eq, ht, siegelEisensteinCoeff_mul_coprime χ r (hcop (t + 2)),
    siegelEisensteinCoeff_mul_coprime χ r (hcop t),
    siegelEisensteinCoeff_mul_coprime χ r (hcop (t + 1)),
    siegelEisensteinCoeff_hecke_prime_pow χ r hp t]
  ring

/-- Exact bridge to `KudlaRapoportDegree.krInertAlternatingDim` at inert primes (`χ p = -1`). -/
theorem siegelEisensteinCoeff_inert_eq_krInertAlternatingDim (χ : ℕ →* ℤ) (r : ℕ) {p : ℕ}
    (hp : p.Prime) (hinert : χ p = -1) (k : ℕ) :
    siegelEisensteinCoeff χ r (p ^ k) = krInertAlternatingDim r p k := by
  rw [siegelEisensteinCoeff_prime_pow χ r hp k, hinert]; rfl

/-- Exact bridge to `KudlaRapoportDegree.krInertAlternating` at `r = 1` and inert primes. -/
theorem siegelEisensteinCoeff_inert_one_eq_krInertAlternating (χ : ℕ →* ℤ) {p : ℕ}
    (hp : p.Prime) (hinert : χ p = -1) (k : ℕ) :
    siegelEisensteinCoeff χ 1 (p ^ k) = krInertAlternating p k := by
  rw [siegelEisensteinCoeff_inert_eq_krInertAlternatingDim χ 1 hp hinert k,
    krInertAlternatingDim_one]

/-- Exact bridge to `KudlaRapoportDegree.krSplitMult` at `r = 0` and split primes (`χ p = 1`). -/
theorem siegelEisensteinCoeff_split_zero_eq_krSplitMult (χ : ℕ →* ℤ) {p : ℕ}
    (hp : p.Prime) (hsplit : χ p = 1) (k : ℕ) :
    siegelEisensteinCoeff χ 0 (p ^ k) = (krSplitMult k : ℤ) := by
  rw [siegelEisensteinCoeff_prime_pow χ 0 hp k, hsplit]; simp [krSplitMult]

/-- Exact bridge to `KudlaRapoportDegree.localSiegelDensityPoly` at `r = 1` and split primes. -/
theorem siegelEisensteinCoeff_split_one_eq_eval_localSiegelDensityPoly (χ : ℕ →* ℤ) {p : ℕ}
    (hp : p.Prime) (hsplit : χ p = 1) (k : ℕ) :
    (siegelEisensteinCoeff χ 1 (p ^ k) : ℝ) = Polynomial.eval 1 (localSiegelDensityPoly p k) := by
  rw [eval_one_localSiegelDensityPoly, siegelEisensteinCoeff_prime_pow χ 1 hp k, hsplit]
  simp

/-- Exact evaluation at ramified primes (`χ p = 0`): `a_E(p^k) = p^(r * k)`. -/
theorem siegelEisensteinCoeff_ramified (χ : ℕ →* ℤ) (r : ℕ) {p : ℕ}
    (hp : p.Prime) (hram : χ p = 0) (k : ℕ) :
    siegelEisensteinCoeff χ r (p ^ k) = (p : ℤ) ^ (r * k) := by
  rw [siegelEisensteinCoeff_prime_pow χ r hp k, hram,
    Finset.sum_eq_single k (fun j hj hjk ↦ by
      have hlt : j < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjk
      rw [zero_pow (Nat.sub_ne_zero_of_lt hlt), zero_mul])
    (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h)]
  simp [pow_mul]

/-- Polynomial growth bound `|a_E(m)| ≤ m^(r + 1)` whenever `|χ n| ≤ 1` for all `n`. -/
theorem abs_siegelEisensteinCoeff_le (χ : ℕ →* ℤ) (hχ : ∀ n : ℕ, |χ n| ≤ 1) (r m : ℕ) :
    |siegelEisensteinCoeff χ r m| ≤ (m : ℤ) ^ (r + 1) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · unfold siegelEisensteinCoeff
    have h1 : |∑ d ∈ m.divisors, χ (m / d) * (d : ℤ) ^ r| ≤
        ∑ d ∈ m.divisors, |χ (m / d) * (d : ℤ) ^ r| := Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ d ∈ m.divisors, |χ (m / d) * (d : ℤ) ^ r| ≤ ∑ _d ∈ m.divisors, (m : ℤ) ^ r := by
      refine Finset.sum_le_sum fun d hd ↦ ?_
      rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ (d : ℤ) ^ r from pow_nonneg (Nat.cast_nonneg d) r)]
      have hdm : (d : ℤ) ≤ (m : ℤ) :=
        Int.ofNat_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.dvd_of_mem_divisors hd))
      have hpow : (d : ℤ) ^ r ≤ (m : ℤ) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg d) hdm r
      calc |χ (m / d)| * (d : ℤ) ^ r ≤ 1 * (d : ℤ) ^ r :=
            mul_le_mul_of_nonneg_right (hχ (m / d)) (pow_nonneg (Nat.cast_nonneg d) r)
        _ = (d : ℤ) ^ r := one_mul _
        _ ≤ (m : ℤ) ^ r := hpow
    have hcard : m.divisors.card ≤ m := by
      have hsub : m.divisors ⊆ Finset.Icc 1 m := fun d hd ↦
        Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
          Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.dvd_of_mem_divisors hd)⟩
      simpa using Finset.card_le_card hsub
    have h3 : (m.divisors.card : ℤ) * (m : ℤ) ^ r ≤ (m : ℤ) ^ (r + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hcard) (pow_nonneg (Nat.cast_nonneg m) r)
    exact le_trans (le_trans h1 h2) (by simpa [Finset.sum_const, nsmul_eq_mul] using h3)

/-- Real-valued polynomial growth bound `|(a_E(m) : ℝ)| ≤ (m : ℝ)^(r + 1)`. -/
theorem abs_siegelEisensteinCoeff_real_le (χ : ℕ →* ℤ) (hχ : ∀ n : ℕ, |χ n| ≤ 1) (r m : ℕ) :
    |(siegelEisensteinCoeff χ r m : ℝ)| ≤ (m : ℝ) ^ (r + 1) := by
  have h := abs_siegelEisensteinCoeff_le χ hχ r m
  exact_mod_cast h

/-- Universal strict positivity `0 < a_E(m)` for every quadratic character `χ` (`χ p ∈ {1, -1, 0}`),
every exponent `r ≥ 1`, and every `m ≥ 1`. -/
theorem siegelEisensteinCoeff_pos_of_quadChar (χ : ℕ →* ℤ)
    (hquad : ∀ p : ℕ, p.Prime → χ p = 1 ∨ χ p = -1 ∨ χ p = 0)
    {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    0 < siegelEisensteinCoeff χ r m := by
  rw [siegelEisensteinCoeff_eq_prod_primeFactors χ r (by omega)]
  refine Finset.prod_pos fun p hp ↦ ?_
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  rcases hquad p hpr with hsplit | hinert | hram
  · rw [siegelEisensteinCoeff_prime_pow χ r hpr, hsplit]
    have hmem : 0 ∈ Finset.range (m.factorization p + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    have hle : (1 : ℤ) ^ (m.factorization p - 0) * ((p : ℤ) ^ r) ^ 0 ≤
        ∑ j ∈ Finset.range (m.factorization p + 1),
          (1 : ℤ) ^ (m.factorization p - j) * ((p : ℤ) ^ r) ^ j :=
      Finset.single_le_sum (f := fun j ↦ (1 : ℤ) ^ (m.factorization p - j) * ((p : ℤ) ^ r) ^ j)
        (fun j _ ↦ by positivity) hmem
    simp only [one_pow, pow_zero, one_mul] at hle ⊢; linarith
  · rw [siegelEisensteinCoeff_inert_eq_krInertAlternatingDim χ r hpr hinert]
    have hmul := mul_krInertAlternatingDim r p (m.factorization p)
    have hpr2 : (2 : ℤ) ≤ (p : ℤ) ^ r := by
      have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hpr.two_le
      calc (2 : ℤ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ (p : ℤ) ^ 1 := pow_le_pow_left₀ (by norm_num) hp2 1
        _ ≤ (p : ℤ) ^ r := pow_le_pow_right₀ (by linarith) hr
    have hpow2 : (2 : ℤ) ≤ ((p : ℤ) ^ r) ^ (m.factorization p + 1) :=
      le_trans hpr2 (le_self_pow₀ (by linarith) (Nat.succ_ne_zero _))
    have hneg : (-1 : ℤ) ≤ (-1 : ℤ) ^ (m.factorization p) := by
      rcases Nat.even_or_odd (m.factorization p) with he | ho
      · rw [he.neg_one_pow]; norm_num
      · rw [ho.neg_one_pow]
    have hrhs : (0 : ℤ) < ((p : ℤ) ^ r + 1) * krInertAlternatingDim r p (m.factorization p) := by
      rw [hmul]; linarith
    exact pos_of_mul_pos_right hrhs (by linarith)
  · rw [siegelEisensteinCoeff_ramified χ r hpr hram]
    exact pow_pos (by exact_mod_cast hpr.pos) _

/-! ### Section 2: Divisor-Convolution Compatibility and Primitive Cycle Decomposition -/

/-- Prime-power determination: any coprime-multiplicative real sequence `f` agreeing with
`siegelEisensteinCoeff χ r` on all prime powers satisfies `c * f m = c * a_E(m)` for all `m ≥ 1`. -/
theorem degree_eq_mul_siegelEisensteinCoeff_of_prime_pow {f : ℕ → ℝ} (c : ℝ) (χ : ℕ →* ℤ) (r : ℕ)
    (hf : IsCoprimeMultiplicative f)
    (hprime : ∀ p : ℕ, p.Prime → ∀ k : ℕ, f (p ^ k) = (siegelEisensteinCoeff χ r (p ^ k) : ℝ))
    {m : ℕ} (hm : 1 ≤ m) :
    c * f m = c * (siegelEisensteinCoeff χ r m : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  rw [isCoprimeMultiplicative_eq_prod_primeFactors hf hm0,
    siegelEisensteinCoeff_eq_prod_primeFactors χ r hm0, Int.cast_prod]
  congr 1; refine Finset.prod_congr rfl fun p hp ↦ hprime p (Nat.prime_of_mem_primeFactors hp) _

/-- Divisor-convolution compatibility: a proportional degree identity `deg = c * a_E` transfers
identically across Dirichlet convolution with any weight `w : ℕ → ℝ`. -/
theorem divConv_degree_match {deg w : ℕ → ℝ} {c : ℝ} {χ : ℕ →* ℤ} {r : ℕ}
    (hmatch : ∀ m : ℕ, 1 ≤ m → deg m = c * (siegelEisensteinCoeff χ r m : ℝ)) (m : ℕ) :
    divConv w deg m = c * divConv w (fun k ↦ (siegelEisensteinCoeff χ r k : ℝ)) m := by
  rw [← divConv_smul_right]; unfold divConv
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hm0 : m ≠ 0 := (Nat.mem_divisors.mp hd).2
  have hq : 1 ≤ m / d :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.dvd_of_mem_divisors hd))
      (Nat.pos_of_mem_divisors hd)
  rw [hmatch (m / d) hq]

/-- Square-divisor imprimitive decomposition `sqDivConv f m = ∑_{c^2 ∣ m} f(m / c^2)`, expressing
the total special cycle `Z(m)` in terms of primitive cycles `Z^{prim}(m / c^2)`. -/
@[expose] def sqDivConv {R : Type*} [CommSemiring R] (f : ℕ → R) (m : ℕ) : R :=
  ∑ c ∈ m.divisors.filter (fun c ↦ c ^ 2 ∣ m), f (m / c ^ 2)

/-- Vanishing of `sqDivConv` at `m = 0`. -/
@[simp] theorem sqDivConv_zero {R : Type*} [CommSemiring R] (f : ℕ → R) :
    sqDivConv f 0 = 0 := by simp [sqDivConv]

/-- Evaluation of `sqDivConv` at `m = 1`: `sqDivConv f 1 = f 1`. -/
@[simp] theorem sqDivConv_one {R : Type*} [CommSemiring R] (f : ℕ → R) :
    sqDivConv f 1 = f 1 := by
  unfold sqDivConv; rw [Nat.divisors_one, Finset.filter_singleton]; simp

/-- Scalar linearity of `sqDivConv`. -/
theorem sqDivConv_smul {R : Type*} [CommSemiring R] (a : R) (f : ℕ → R) (m : ℕ) :
    sqDivConv (fun k ↦ a * f k) m = a * sqDivConv f m := by
  unfold sqDivConv; rw [Finset.mul_sum]

/-- At a squarefree positive integer `m`, `sqDivConv f m = f m` (total cycle = primitive cycle). -/
theorem sqDivConv_eq_self_of_squarefree {R : Type*} [CommSemiring R] (f : ℕ → R) {m : ℕ}
    (hm : m ≠ 0) (hsf : Squarefree m) : sqDivConv f m = f m := by
  unfold sqDivConv
  have h1 : 1 ∈ m.divisors.filter (fun c ↦ c ^ 2 ∣ m) :=
    Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hm, by simp⟩
  rw [Finset.sum_eq_single 1 (fun c hc hc1 ↦ ?_) (fun h ↦ absurd h1 h)]
  · simp
  · exfalso
    have hsq : c * c ∣ m := by simpa [sq] using (Finset.mem_filter.mp hc).2
    exact hc1 (Nat.isUnit_iff.mp (hsf c hsq))

/-- At a prime `p`, `sqDivConv f p = f p`. -/
theorem sqDivConv_prime {R : Type*} [CommSemiring R] (f : ℕ → R) {p : ℕ} (hp : p.Prime) :
    sqDivConv f p = f p :=
  sqDivConv_eq_self_of_squarefree f hp.ne_zero hp.squarefree

/-- At `p^2` (`p` prime), `sqDivConv f (p^2) = f (p^2) + f 1`. -/
theorem sqDivConv_prime_sq {R : Type*} [CommSemiring R] (f : ℕ → R) {p : ℕ} (hp : p.Prime) :
    sqDivConv f (p ^ 2) = f (p ^ 2) + f 1 := by
  unfold sqDivConv
  have hset : (p ^ 2).divisors.filter (fun c ↦ c ^ 2 ∣ p ^ 2) = {1, p} := by
    ext c
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, _⟩, hc2⟩
      have hcp : c ∣ p := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hc2
      exact (Nat.dvd_prime hp).mp hcp
    · rintro (hc | hc) <;> rw [hc]
      · exact ⟨⟨one_dvd _, pow_ne_zero 2 hp.ne_zero⟩, by simp⟩
      · exact ⟨⟨dvd_pow_self p (by norm_num), pow_ne_zero 2 hp.ne_zero⟩, dvd_rfl⟩
  rw [hset, Finset.sum_pair hp.ne_one.symm, one_pow, Nat.div_one,
    Nat.div_self (pow_pos hp.pos 2)]

/-- Square-divisor compatibility: a proportional degree identity `deg = c * a_E` transfers across
`sqDivConv`. -/
theorem sqDivConv_degree_match {deg : ℕ → ℝ} {c : ℝ} {χ : ℕ →* ℤ} {r : ℕ}
    (hmatch : ∀ m : ℕ, 1 ≤ m → deg m = c * (siegelEisensteinCoeff χ r m : ℝ)) (m : ℕ) :
    sqDivConv deg m = c * sqDivConv (fun k ↦ (siegelEisensteinCoeff χ r k : ℝ)) m := by
  rw [← sqDivConv_smul]; unfold sqDivConv
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hm0 : m ≠ 0 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hk).1).2
  have hk2 : k ^ 2 ∣ m := (Finset.mem_filter.mp hk).2
  have hk_pos : 0 < k := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hk).1
  have hq : 1 ≤ m / k ^ 2 :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hk2) (pow_pos hk_pos 2)
  rw [hmatch (m / k ^ 2) hq]

/-! ### Section 3: Geometric Degree Formula, Generating Series, and Archimedean Convergence -/

/-- Partial Siegel–Eisenstein `q`-expansion `a_0 + ∑_{m=1}^{N} a_E(m) exp(π i m (u + i y))`. -/
@[expose] def siegelEisensteinPartialSum (a0 : ℝ) (χ : ℕ →* ℤ) (r N : ℕ) (u y : ℝ) : ℂ :=
  (a0 : ℂ) + ∑ m ∈ Finset.Icc 1 N,
    ((siegelEisensteinCoeff χ r m : ℝ) : ℂ) *
      Complex.exp ((Real.pi : ℂ) * Complex.I * ((u : ℂ) + Complex.I * (y : ℂ)) * (m : ℂ))

/-- Infinite Kudla–Millson generating series
`-vol + ∑'_{m ≥ 1} cycleVol(m) exp(π i m (u + i y))` (indexed over `m : ℕ` as `m + 1`). -/
@[expose] def kmCycleGeneratingSeries (vol : ℝ) (cycleVol : ℕ → ℝ) (u y : ℝ) : ℂ :=
  -(vol : ℂ) + ∑' m : ℕ,
    (cycleVol (m + 1) : ℂ) *
      Complex.exp ((Real.pi : ℂ) * Complex.I * ((u : ℂ) + Complex.I * (y : ℂ)) *
        ((m + 1 : ℕ) : ℂ))

/-- Norm of the upper-half-plane character `exp(π i m (u + i y))` equals `exp(-π y m)`. -/
theorem norm_cexp_pi_I_upperHalf (u y m : ℝ) :
    ‖Complex.exp ((Real.pi : ℂ) * Complex.I * ((u : ℂ) + Complex.I * (y : ℂ)) * (m : ℂ))‖ =
      Real.exp (-Real.pi * y * m) := by
  rw [Complex.norm_exp]; congr 1
  simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]

/-- Absolute summability of `kmCycleGeneratingSeries` for every `y > 0` whenever `cycleVol` has
polynomial growth `|cycleVol m| ≤ C * m ^ r` (`m ≥ 1`). -/
theorem summable_kmCycleGeneratingSeries {cycleVol : ℕ → ℝ} {C : ℝ} {r : ℕ}
    (hbound : ∀ m : ℕ, 1 ≤ m → |cycleVol m| ≤ C * (m : ℝ) ^ r)
    (u : ℝ) {y : ℝ} (hy : 0 < y) :
    Summable (fun m : ℕ ↦
      (cycleVol (m + 1) : ℂ) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * ((u : ℂ) + Complex.I * (y : ℂ)) *
          ((m + 1 : ℕ) : ℂ))) := by
  set q : ℝ := Real.exp (-Real.pi * y)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hshift : Summable (fun n : ℕ ↦ (n : ℝ) ^ r * q ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one r (by rw [Real.norm_of_nonneg hq_pos.le]; exact hq_lt)
  have hdom : Summable (fun m : ℕ ↦ C * (((m + 1 : ℕ) : ℝ) ^ r * q ^ (m + 1))) :=
    ((summable_nat_add_iff 1).mpr hshift).mul_left C
  refine Summable.of_norm_bounded hdom fun m ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast,
    norm_cexp_pi_I_upperHalf]
  have hexp : Real.exp (-Real.pi * y * ((m + 1 : ℕ) : ℝ)) = q ^ (m + 1) := by
    dsimp [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp]
  have hb := hbound (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
  calc |cycleVol (m + 1)| * q ^ (m + 1)
      ≤ (C * ((m + 1 : ℕ) : ℝ) ^ r) * q ^ (m + 1) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = C * (((m + 1 : ℕ) : ℝ) ^ r * q ^ (m + 1)) := by ring

/-- **Geometric Degree Matching Theorem**: whenever `-vol = c * a_0` and `deg m = c * a_E(m)` for
all `m ≥ 1`, the Kudla–Millson partial Poincaré pairing equals `c * siegelEisensteinPartialSum`. -/
theorem kmCyclePairing_degree_match {vol a0 c : ℝ} {deg : ℕ → ℝ} {χ : ℕ →* ℤ} {r : ℕ}
    (hconst : -vol = c * a0)
    (hmatch : ∀ m : ℕ, 1 ≤ m → deg m = c * (siegelEisensteinCoeff χ r m : ℝ))
    (N : ℕ) (u y : ℝ) :
    kmCyclePairing vol deg N u y = (c : ℂ) * siegelEisensteinPartialSum a0 χ r N u y := by
  change -(vol : ℂ) + ∑ m ∈ Finset.Icc 1 N, (deg m : ℂ) *
      Complex.exp ((Real.pi : ℂ) * Complex.I * ((u : ℂ) + Complex.I * (y : ℂ)) * (m : ℂ)) = _
  unfold siegelEisensteinPartialSum
  rw [mul_add (c : ℂ), ← Complex.ofReal_mul c a0, ← hconst, Complex.ofReal_neg, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [hmatch m (Finset.mem_Icc.mp hm).1, Complex.ofReal_mul, mul_assoc]

/-- **Combined Thom–Poincaré and Siegel–Eisenstein Matching Theorem**: combines the Kudla–Millson
normal-fiber Thom integral formula with the special-cycle degree formula `deg m = c * a_E(m)`. -/
theorem kmCyclePairing_thom_degree_match {vol a0 c : ℝ} {deg negVol : ℕ → ℝ} {χ : ℕ →* ℤ} {r : ℕ}
    (hconst : -vol = c * a0)
    (hmatch : ∀ m : ℕ, 1 ≤ m → deg m = c * (siegelEisensteinCoeff χ r m : ℝ))
    (N : ℕ) {u y : ℝ} (hy : 0 < y) :
    -(vol : ℂ) +
      ∑ m ∈ Finset.Icc 1 N, (deg m : ℂ) *
        (∫ s in Set.Ioi (0 : ℝ),
          Complex.exp ((Real.pi : ℂ) * Complex.I * (u : ℂ) * (m : ℂ)) *
            (kmNormalDensity (y * (m : ℝ)) s : ℂ)) +
      ∑ m ∈ Finset.Icc 1 N, (negVol m : ℂ) *
        (∫ s in Set.Ioi (0 : ℝ),
          Complex.exp (-(Real.pi : ℂ) * Complex.I * (u : ℂ) * (m : ℂ)) *
            (kmNegDensity (y * (m : ℝ)) s : ℂ)) =
      (c : ℂ) * siegelEisensteinPartialSum a0 χ r N u y := by
  rw [kmCyclePairing_eq_thom_integral vol deg negVol N hy,
    kmCyclePairing_degree_match hconst hmatch]

/-- Volume-normalized special-cycle degree ratio: `deg m / (-vol) = a_E(m) / a_0`, eliminating
the proportionality constant `c`. -/
theorem degree_div_neg_vol_eq_ratio {vol a0 c : ℝ} {deg : ℕ → ℝ} {χ : ℕ →* ℤ} {r : ℕ}
    (hvol : vol ≠ 0) (hconst : -vol = c * a0)
    (hmatch : ∀ m : ℕ, 1 ≤ m → deg m = c * (siegelEisensteinCoeff χ r m : ℝ))
    {m : ℕ} (hm : 1 ≤ m) :
    deg m / (-vol) = (siegelEisensteinCoeff χ r m : ℝ) / a0 := by
  have hc : c ≠ 0 := by rintro rfl; rw [zero_mul] at hconst; exact hvol (by linarith)
  rw [hmatch m hm, hconst, mul_div_mul_left _ _ hc]

/-- Absolute summability of the full special-cycle generating series under `deg m = c * a_E(m)`
whenever `|χ n| ≤ 1`. -/
theorem summable_kmCycleGeneratingSeries_of_degree_match {c : ℝ} {deg : ℕ → ℝ}
    {χ : ℕ →* ℤ} (hχ : ∀ n : ℕ, |χ n| ≤ 1) {r : ℕ}
    (hmatch : ∀ m : ℕ, 1 ≤ m → deg m = c * (siegelEisensteinCoeff χ r m : ℝ))
    (u : ℝ) {y : ℝ} (hy : 0 < y) :
    Summable (fun m : ℕ ↦
      (deg (m + 1) : ℂ) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * ((u : ℂ) + Complex.I * (y : ℂ)) *
          ((m + 1 : ℕ) : ℂ))) := by
  refine summable_kmCycleGeneratingSeries (C := |c|) (r := r + 1) (fun m hm ↦ ?_) u hy
  rw [hmatch m hm, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_siegelEisensteinCoeff_real_le χ hχ r m) (abs_nonneg c)

/-- Exact infinite generating-series identity factoring out the proportionality constant `c`. -/
theorem kmCycleGeneratingSeries_eq_mul_siegelEisenstein {vol a0 c : ℝ} {deg : ℕ → ℝ}
    {χ : ℕ →* ℤ} {r : ℕ} (hconst : -vol = c * a0)
    (hmatch : ∀ m : ℕ, 1 ≤ m → deg m = c * (siegelEisensteinCoeff χ r m : ℝ)) (u y : ℝ) :
    kmCycleGeneratingSeries vol deg u y =
      (c : ℂ) * ((a0 : ℂ) + ∑' m : ℕ,
        ((siegelEisensteinCoeff χ r (m + 1) : ℝ) : ℂ) *
          Complex.exp ((Real.pi : ℂ) * Complex.I * ((u : ℂ) + Complex.I * (y : ℂ)) *
            ((m + 1 : ℕ) : ℂ))) := by
  unfold kmCycleGeneratingSeries
  rw [mul_add (c : ℂ), ← Complex.ofReal_mul c a0, ← hconst, Complex.ofReal_neg, ← tsum_mul_left]
  congr 1; refine tsum_congr fun m ↦ ?_
  rw [hmatch (m + 1) (Nat.succ_le_succ (Nat.zero_le m)), Complex.ofReal_mul, mul_assoc]

/-- Absolute summability of the archimedean Kudla Green tail weighted by `c * a_E(m)` for every
`y > 0` (bridging to `BhkryGreenHeight.ArchimedeanGreenDecay`). -/
theorem summable_archimedeanGreenTail_siegelEisenstein (c : ℝ) (χ : ℕ →* ℤ)
    (hχ : ∀ n : ℕ, |χ n| ≤ 1) (r : ℕ) {y : ℝ} (hy : 0 < y) :
    Summable (fun m : ℕ ↦
      (c * (siegelEisensteinCoeff χ r (m + 1) : ℝ)) *
        expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * y)) := by
  refine summable_archimedeanGreenTail (a := fun m ↦ c * (siegelEisensteinCoeff χ r m : ℝ))
    (C := |c|) (r := r + 1) (fun m _ ↦ ?_) hy
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_siegelEisensteinCoeff_real_le χ hχ r m) (abs_nonneg c)

/-- Exact `O(exp(-4π y) / y)` decay of the Siegel–Eisenstein archimedean Kudla Green tail as
`y → ∞`. -/
theorem isBigO_archimedeanGreenTail_siegelEisenstein (c : ℝ) (χ : ℕ →* ℤ)
    (hχ : ∀ n : ℕ, |χ n| ≤ 1) (r : ℕ) :
    (fun y : ℝ ↦ archimedeanGreenTail (fun m ↦ c * (siegelEisensteinCoeff χ r m : ℝ)) y)
      =O[atTop] (fun y : ℝ ↦ Real.exp (-(4 * Real.pi * y)) / y) := by
  change (fun y : ℝ ↦ ∑' m : ℕ, (c * (siegelEisensteinCoeff χ r (m + 1) : ℝ)) *
      expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * y)) =O[atTop] _
  refine isBigO_archimedeanGreenTail (a := fun m ↦ c * (siegelEisensteinCoeff χ r m : ℝ))
    (C := |c|) (r := r + 1) fun m _ ↦ ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_siegelEisensteinCoeff_real_le χ hχ r m) (abs_nonneg c)

/-- Vanishing of the Siegel–Eisenstein archimedean Kudla Green tail as `y → ∞`. -/
theorem tendsto_archimedeanGreenTail_siegelEisenstein_zero (c : ℝ) (χ : ℕ →* ℤ)
    (hχ : ∀ n : ℕ, |χ n| ≤ 1) (r : ℕ) :
    Tendsto (archimedeanGreenTail (fun m ↦ c * (siegelEisensteinCoeff χ r m : ℝ))) atTop (𝓝 0) := by
  refine tendsto_archimedeanGreenTail_zero (C := |c|) (r := r + 1) fun m _ ↦ ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_siegelEisensteinCoeff_real_le χ hχ r m) (abs_nonneg c)

/-! ### Section 4: Concrete Character `χ₄` (`ℚ(i)`, Signature `(2, 1)`) and Closed Witnesses -/

/-- Underlying value function of the primitive quadratic character `χ₄` modulo `4` for `ℚ(i)`. -/
@[expose] def chiFourVal (n : ℕ) : ℤ :=
  if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1

/-- Primitive Dirichlet character `χ₄ : ℕ →* ℤ` modulo `4` attached to `ℚ(i)`. -/
@[expose] def chiFour : ℕ →* ℤ where
  toFun := chiFourVal
  map_one' := by decide
  map_mul' m n := by
    unfold chiFourVal
    have hm : m % 4 < 4 := Nat.mod_lt m (by norm_num)
    have hn : n % 4 < 4 := Nat.mod_lt n (by norm_num)
    have hmn : (m * n) % 4 = ((m % 4) * (n % 4)) % 4 := Nat.mul_mod m n 4
    have hm2 : m % 2 = (m % 4) % 2 := by omega
    have hn2 : n % 2 = (n % 4) % 2 := by omega
    have hmn2 : (m * n) % 2 = ((m * n) % 4) % 2 := by omega
    rw [hm2, hn2, hmn2, hmn]
    generalize m % 4 = a at hm ⊢
    generalize n % 4 = b at hn ⊢
    interval_cases a <;> interval_cases b <;> decide

/-- Explicit evaluation formula for `chiFour`. -/
theorem chiFour_apply (n : ℕ) :
    chiFour n = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := rfl

/-- Unit bound `|chiFour n| ≤ 1` for every `n : ℕ`. -/
theorem abs_chiFour_le_one (n : ℕ) : |chiFour n| ≤ 1 := by
  rw [chiFour_apply]; split_ifs <;> norm_num

/-- Quadratic-character trichotomy `chiFour p ∈ {1, -1, 0}` for every `p : ℕ`. -/
theorem chiFour_trichotomy (p : ℕ) : chiFour p = 1 ∨ chiFour p = -1 ∨ chiFour p = 0 := by
  rw [chiFour_apply]; split_ifs <;> simp

/-- Universal positivity `0 < siegelEisensteinCoeff chiFour 2 m` for all `m ≥ 1` (signature
`(2, 1)`, weight `3`). -/
theorem siegelEisensteinCoeff_chiFour_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < siegelEisensteinCoeff chiFour 2 m :=
  siegelEisensteinCoeff_pos_of_quadChar chiFour (fun p _ ↦ chiFour_trichotomy p) (by norm_num) hm

/-- Closed `0`-binder evaluations of `siegelEisensteinCoeff chiFour 2 m` (signature `(2, 1)`) at
`m = 1, 2, 3, 5, 6, 9, 15`. -/
theorem siegelEisensteinCoeff_chiFour_eval :
    siegelEisensteinCoeff chiFour 2 1 = 1 ∧
      siegelEisensteinCoeff chiFour 2 2 = 4 ∧
      siegelEisensteinCoeff chiFour 2 3 = 8 ∧
      siegelEisensteinCoeff chiFour 2 5 = 26 ∧
      siegelEisensteinCoeff chiFour 2 6 = 32 ∧
      siegelEisensteinCoeff chiFour 2 9 = 73 ∧
      siegelEisensteinCoeff chiFour 2 15 = 208 := by
  have h2 : siegelEisensteinCoeff chiFour 2 2 = 4 := by
    rw [siegelEisensteinCoeff_prime chiFour 2 Nat.prime_two]; decide
  have h3 : siegelEisensteinCoeff chiFour 2 3 = 8 := by
    rw [siegelEisensteinCoeff_prime chiFour 2 Nat.prime_three]; decide
  have h5 : siegelEisensteinCoeff chiFour 2 5 = 26 := by
    rw [siegelEisensteinCoeff_prime chiFour 2 Nat.prime_five]; decide
  have h6 : siegelEisensteinCoeff chiFour 2 6 = 32 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num,
      siegelEisensteinCoeff_mul_coprime chiFour 2 (by decide), h2, h3]; norm_num
  have h9 : siegelEisensteinCoeff chiFour 2 9 = 73 := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num,
      siegelEisensteinCoeff_prime_pow chiFour 2 Nat.prime_three 2]
    simp [Finset.sum_range_succ, chiFour_apply]
  have h15 : siegelEisensteinCoeff chiFour 2 15 = 208 := by
    rw [show (15 : ℕ) = 3 * 5 by norm_num,
      siegelEisensteinCoeff_mul_coprime chiFour 2 (by decide), h3, h5]; norm_num
  exact ⟨siegelEisensteinCoeff_one chiFour 2, h2, h3, h5, h6, h9, h15⟩

/-- Closed `0`-binder joint non-vacuity witness on signature `(2, 1)` (`n = 3`, `r = 2`, `ℚ(i)`):
verifies inert Kudla–Rapoport matching at `p = 3`, Hecke eigenrelation at `p = 3`, square-divisor
primitive decomposition at `m = 9`, exact Kudla–Millson pairing matching, absolute summability of
both the generating series and archimedean Green tail at `y = 1`, and joint compatibility with
`KudlaMillsonTheta.kmForm_witness_sig21`. -/
theorem specialCycleDegree_witness_sig21 :
    siegelEisensteinCoeff chiFour 2 3 = krInertAlternatingDim 2 3 1 ∧
      siegelEisensteinCoeff chiFour 2 9 =
        ((3 : ℤ) ^ 2 + chiFour 3) * siegelEisensteinCoeff chiFour 2 3 -
          chiFour 3 * (3 : ℤ) ^ 2 * siegelEisensteinCoeff chiFour 2 1 ∧
      sqDivConv (siegelEisensteinCoeff chiFour 2) 9 = 74 ∧
      kmCyclePairing (1 / 2 : ℝ) (fun m ↦ 2 * (siegelEisensteinCoeff chiFour 2 m : ℝ)) 3 0 1 =
        (2 : ℂ) * siegelEisensteinPartialSum (-1 / 4 : ℝ) chiFour 2 3 0 1 ∧
      Summable (fun m : ℕ ↦
        ((2 * (siegelEisensteinCoeff chiFour 2 (m + 1) : ℝ) : ℝ) : ℂ) *
          Complex.exp ((Real.pi : ℂ) * Complex.I * ((0 : ℂ) + Complex.I * (1 : ℂ)) *
            ((m + 1 : ℕ) : ℂ))) ∧
      Summable (fun m : ℕ ↦
        (2 * (siegelEisensteinCoeff chiFour 2 (m + 1) : ℝ)) *
          expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * 1)) ∧
      kmForm (0 : Fin 3 → ℂ) (baseNegVec 2) (stdTangentVec 0) (stdTangentVec 0) = -1 := by
  have heval := siegelEisensteinCoeff_chiFour_eval
  have hkr : siegelEisensteinCoeff chiFour 2 3 = krInertAlternatingDim 2 3 1 := by
    simpa using siegelEisensteinCoeff_inert_eq_krInertAlternatingDim chiFour 2 Nat.prime_three
      (by decide) 1
  have hhecke : siegelEisensteinCoeff chiFour 2 9 =
      ((3 : ℤ) ^ 2 + chiFour 3) * siegelEisensteinCoeff chiFour 2 3 -
        chiFour 3 * (3 : ℤ) ^ 2 * siegelEisensteinCoeff chiFour 2 1 := by
    simpa using siegelEisensteinCoeff_hecke_prime_pow chiFour 2 Nat.prime_three 0
  have hsq : sqDivConv (siegelEisensteinCoeff chiFour 2) 9 = 74 := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, sqDivConv_prime_sq _ Nat.prime_three,
      show (3 ^ 2 : ℕ) = 9 by norm_num, heval.2.2.2.2.2.1, heval.1]; norm_num
  have hpair :
      kmCyclePairing (1 / 2 : ℝ) (fun m ↦ 2 * (siegelEisensteinCoeff chiFour 2 m : ℝ)) 3 0 1 =
        (2 : ℂ) * siegelEisensteinPartialSum (-1 / 4 : ℝ) chiFour 2 3 0 1 := by
    simpa using kmCyclePairing_degree_match (vol := 1 / 2) (a0 := -1 / 4) (c := 2)
      (deg := fun m ↦ 2 * (siegelEisensteinCoeff chiFour 2 m : ℝ)) (χ := chiFour) (r := 2)
      (by norm_num) (fun _ _ ↦ rfl) 3 0 1
  have hsum1 := summable_kmCycleGeneratingSeries_of_degree_match (c := 2)
    (deg := fun m ↦ 2 * (siegelEisensteinCoeff chiFour 2 m : ℝ)) abs_chiFour_le_one (r := 2)
    (fun _ _ ↦ rfl) 0 one_pos
  have hsum2 := summable_archimedeanGreenTail_siegelEisenstein 2 chiFour abs_chiFour_le_one 2
    one_pos
  exact ⟨hkr, hhecke, hsq, hpair, hsum1, hsum2, kmForm_witness_sig21.1⟩

end PaperLib.SpecialCycleDegree
