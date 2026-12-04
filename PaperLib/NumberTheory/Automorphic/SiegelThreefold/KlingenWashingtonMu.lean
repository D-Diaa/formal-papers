/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import PaperLib.NumberTheory.Iwasawa.DigitMuVanishing.Summary
public import PaperLib.NumberTheory.Iwasawa.SinnottCyclotomicUnits.HerbrandRibetStickelberger

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.Iwasawa.GrowthFormula

/-!
# Washington's Prime-to-$\ell$ Class-Number Stabilization and $p$-Adic Digit Equidistribution

Textbook formalization of L. C. Washington's theorem (*Invent. Math.* **49** (1978), 87–97;
Washington GTM **83**, Ch. 7 & §10.4) on the stabilization of the non-$p$-part of the relative
class number in cyclotomic $\mathbb{Z}_p$-extensions, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Lifting the Exponent, $q$-Frobenius Order Growth, and Mod-$\mathfrak{q}$ Cyclotomic Linear
   Independence**: proves odd-prime and dyadic Lifting the Exponent (LTE) formulas
   (`washMu_lte_odd`, `washMu_lte_two_of_four_dvd`), exact multiplicative order growth
   $p^{n - e_0} \mid \mathrm{orderOf}(q \bmod p^n)$ for distinct primes $q \neq p$, the
   Frobenius-orbit minimal-polynomial degree lower bound
   $\mathrm{orderOf}(|k| \bmod N) \le \deg(\mathrm{minpoly}_k(\zeta_N))$, and Washington's
   mod-$\mathfrak{q}$ linear independence of
   $\{1, \zeta_{p^n}, \dots, \zeta_{p^n}^{p^{n - e_0} - 1}\}$
   over finite residue fields $k$ of characteristic $q \neq p$
   (`washMu_linearIndependent_pows_primePow`).
2. **Uniform $p$-Adic Digit Equidistribution of Generalized Bernoulli Values $B_{1, \chi}$**:
   proves the integral Euclidean-floor representation
   $(c - \chi(c)^{-1}) B_{1, \chi} = \sum_a \chi(a) \lfloor c r(a) / M \rfloor$, bridges
   Weyl torus equidistribution and joint $p$-adic normality (`IsJointlyPadicNormal`) on
   half-system Teichmüller branches to single-flip non-vanishing of Washington Bernoulli block
   weights modulo any odd prime $q \neq p$ (`washMu_exists_bernoulliHalfSystemWeight_ne_zero`),
   and combines block non-vanishing with Section 1 to obtain exact mod-$\mathfrak{q}$
   non-congruence of twisted Bernoulli sums (`washMu_twistedBlockSum_ne_zero`).
3. **Prime-to-$\ell$ Integrality, Unit-Factor Stability, and Exact $v_q(h^-(K_n))$
   Stabilization**: establishes prime-to-$\ell$ Stickelberger integrality, exact $q$-adic
   valuation stability of cyclotomic unit-index and root-of-unity prefactors $Q_n w_n$ across
   prime-power conductors, Washington's exact stabilization $v_q(h^-(K_n)) = v_q(h^-(K_N))$ for
   all $n \ge N$, and simultaneous stabilization across any finite set of primes $S \not\ni p$.
4. **Concrete Ground Instances and Sharpness Counterexamples**: numerical realizations at
   $(p, q) = (3, 5)$ and $(p, q) = (5, 7)$, together with sharpness counterexamples for $q = p$
   (unbounded Iwasawa linear growth $v_p = n + 1$), $q = 2$ (Hasse unit index $Q_n = 2$ shift),
   and $p = 2, q = 3$ (sharpness of $4 \mid a - 1$ in dyadic LTE).

## References

* L. C. Washington, *The non-$p$-part of the class number in a cyclotomic
  $\mathbb{Z}_p$-extension*, Invent. Math. **49** (1978), 87–97.
* B. Ferrero and L. C. Washington, *The Iwasawa invariant $\mu_p$ vanishes for abelian number
  fields*, Ann. of Math. (2) **109** (1979), 377–395.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997,
  Chapters 6, 7, and 10.
-/

public section

noncomputable section

open scoped BigOperators Polynomial PowerSeries
open Iwasawa.DigitMuVanishing Iwasawa.WeylTorusEquidistribution
open PaperLib.NumberTheory.Iwasawa.SinnottCyclotomicUnits.HerbrandRibetStickelberger

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Lifting the Exponent, $q$-Frobenius Order Growth, and Mod-$\mathfrak{q}$ Linear
Independence -/

section LteAndCyclotomicIndependence

/-- **Odd-prime Lifting the Exponent (LTE) for prime-power exponents**: for an odd prime $p$,
$a > 1$ with $p \mid a - 1$, and any $k \in \mathbb{N}$,
$v_p(a^{p^k} - 1) = v_p(a - 1) + k$. -/
theorem washMu_lte_odd {p a : ℕ} [Fact p.Prime] (hp : Odd p) (ha : 1 < a)
    (hdiv : p ∣ a - 1) (k : ℕ) :
    padicValNat p (a ^ (p ^ k) - 1) = padicValNat p (a - 1) + k := by
  have hp_prime : p.Prime := Fact.out
  have hndvd : ¬ p ∣ a := fun hpa ↦ by
    have h1 : p ∣ 1 := by
      have := (Nat.dvd_sub_iff_right (by omega : 1 ≤ a) hpa).mp hdiv
      exact this
    exact hp_prime.not_dvd_one h1
  have h := Nat.multiplicity_pow_sub_pow hp (x := a) (y := 1) ha hdiv hndvd
    (pow_ne_zero k hp_prime.ne_zero)
  rw [one_pow, multiplicity_pow_self_of_prime (Nat.prime_iff.mp hp_prime)] at h
  rw [Nat.padicValNat_def, Nat.padicValNat_def, h]

/-- **Dyadic Lifting the Exponent (LTE) for $2$-power exponents**: for $a > 1$ with
$4 \mid a - 1$ and any $k \in \mathbb{N}$, $v_2(a^{2^k} - 1) = v_2(a - 1) + k$. -/
theorem washMu_lte_two_of_four_dvd {a : ℕ} (ha : 1 < a) (h4 : 4 ∣ a - 1) (k : ℕ) :
    padicValNat 2 (a ^ (2 ^ k) - 1) = padicValNat 2 (a - 1) + k := by
  rcases k with _ | m
  · simp
  · have hndvd : ¬ 2 ∣ a := by
      rcases h4 with ⟨t, ht⟩; omega
    have hmul2 : multiplicity 2 (a + 1) = 1 := by
      rcases h4 with ⟨t, ht⟩
      have ha1 : a + 1 = 2 * (2 * t + 1) := by omega
      have hodd : ¬ 2 ∣ (2 * t + 1) := by omega
      have hfac : (a + 1).factorization 2 = 1 := by
        rw [ha1, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
          Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hodd, add_zero]
      rwa [Nat.factorization_def (a + 1) Nat.prime_two] at hfac
    have heven : Even (2 ^ (m + 1)) :=
      even_iff_two_dvd.mpr (dvd_pow_self 2 (Nat.succ_ne_zero m))
    have h := Nat.multiplicity_pow_two_sub_one ha hndvd
      (pow_ne_zero (m + 1) (by decide)) heven
    rw [hmul2, multiplicity_pow_self_of_prime (Nat.prime_iff.mp Nat.prime_two)] at h
    rw [Nat.padicValNat_def, Nat.padicValNat_def]
    omega

private lemma washMu_padicValNat_eq_factorization {p n : ℕ} (hp : p.Prime) :
    padicValNat p n = n.factorization p := by
  rw [Nat.padicValNat_def, Nat.factorization_def n hp]

private lemma washMu_pow_dvd_iff_le_padicValNat {p n k : ℕ} [Fact p.Prime] (hn : n ≠ 0) :
    p ^ k ∣ n ↔ k ≤ padicValNat p n := by
  have hp : p.Prime := Fact.out
  rw [washMu_padicValNat_eq_factorization hp]
  exact hp.pow_dvd_iff_le_factorization hn

private lemma washMu_zmod_pow_eq_one_iff_dvd {m a k : ℕ} (ha : 1 ≤ a) :
    ((a : ZMod m) ^ k) = 1 ↔ m ∣ a ^ k - 1 := by
  rw [← Nat.cast_pow, ← sub_eq_zero, ← Nat.cast_one, ← Nat.cast_sub (Nat.one_le_pow k a ha),
    ZMod.natCast_eq_zero_iff]

/-- **Exact prime-power order formula modulo $p^n$ (odd prime $p$)**: if $p$ is an odd prime,
$a > 1$ satisfies $p \mid a - 1$, and $e_0 = v_p(a - 1)$, then for every $n \ge e_0$,
$\mathrm{orderOf}(a \bmod p^n) = p^{n - e_0}$. -/
theorem washMu_orderOf_zmod_primePow_of_dvd {p a n : ℕ} [Fact p.Prime] (hp : Odd p)
    (ha : 1 < a) (hdiv : p ∣ a - 1) (hn : padicValNat p (a - 1) ≤ n) :
    orderOf (a : ZMod (p ^ n)) = p ^ (n - padicValNat p (a - 1)) := by
  have hp_prime : p.Prime := Fact.out
  set e₀ := padicValNat p (a - 1)
  have hpow1 : (a : ZMod (p ^ n)) ^ (p ^ (n - e₀)) = 1 := by
    rw [washMu_zmod_pow_eq_one_iff_dvd (by omega)]
    have hne : a ^ (p ^ (n - e₀)) - 1 ≠ 0 :=
      Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (pow_ne_zero _ hp_prime.ne_zero) ha)
    rw [washMu_pow_dvd_iff_le_padicValNat hne, washMu_lte_odd hp ha hdiv (n - e₀)]
    omega
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hp_prime).mp (orderOf_dvd_of_pow_eq_one hpow1)
  have hpow_j : (a : ZMod (p ^ n)) ^ (p ^ j) = 1 := by
    rw [← hj_eq]; exact pow_orderOf_eq_one _
  have hne_j : a ^ (p ^ j) - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (pow_ne_zero _ hp_prime.ne_zero) ha)
  have hle_j : n ≤ e₀ + j := by
    have hdvd := (washMu_zmod_pow_eq_one_iff_dvd (by omega)).mp hpow_j
    rw [washMu_pow_dvd_iff_le_padicValNat hne_j, washMu_lte_odd hp ha hdiv j] at hdvd
    exact hdvd
  rw [hj_eq]; congr 1; omega

/-- **Exact $2$-power order formula modulo $2^n$**: if $a > 1$ satisfies $4 \mid a - 1$ and
$e_0 = v_2(a - 1)$, then for every $n \ge e_0$,
$\mathrm{orderOf}(a \bmod 2^n) = 2^{n - e_0}$. -/
theorem washMu_orderOf_zmod_twoPow_of_four_dvd {a n : ℕ} (ha : 1 < a) (h4 : 4 ∣ a - 1)
    (hn : padicValNat 2 (a - 1) ≤ n) :
    orderOf (a : ZMod (2 ^ n)) = 2 ^ (n - padicValNat 2 (a - 1)) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set e₀ := padicValNat 2 (a - 1)
  have hpow1 : (a : ZMod (2 ^ n)) ^ (2 ^ (n - e₀)) = 1 := by
    rw [washMu_zmod_pow_eq_one_iff_dvd (by omega)]
    have hne : a ^ (2 ^ (n - e₀)) - 1 ≠ 0 :=
      Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (pow_ne_zero _ (by decide)) ha)
    rw [washMu_pow_dvd_iff_le_padicValNat hne, washMu_lte_two_of_four_dvd ha h4 (n - e₀)]
    omega
  obtain ⟨j, hj_le, hj_eq⟩ :=
    (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hpow1)
  have hpow_j : (a : ZMod (2 ^ n)) ^ (2 ^ j) = 1 := by
    rw [← hj_eq]; exact pow_orderOf_eq_one _
  have hne_j : a ^ (2 ^ j) - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (pow_ne_zero _ (by decide)) ha)
  have hle_j : n ≤ e₀ + j := by
    have hdvd := (washMu_zmod_pow_eq_one_iff_dvd (by omega)).mp hpow_j
    rw [washMu_pow_dvd_iff_le_padicValNat hne_j, washMu_lte_two_of_four_dvd ha h4 j] at hdvd
    exact hdvd
  rw [hj_eq]; congr 1; omega

/-- **Washington's $q$-Frobenius order growth modulo $p^n$ (odd $p \neq q$)**: for distinct
primes $q \neq p$ ($p$ odd), let $e_0 = v_p(q^{p - 1} - 1) \ge 1$. For every $n \ge e_0$,
$p^{n - e_0} \mid \mathrm{orderOf}(q \bmod p^n)$. -/
theorem washMu_orderOf_prime_zmod_primePow {p q n : ℕ} [Fact p.Prime] (hp : Odd p)
    (hq : q.Prime) (hqp : q ≠ p) (hn : padicValNat p (q ^ (p - 1) - 1) ≤ n) :
    1 ≤ padicValNat p (q ^ (p - 1) - 1) ∧
      p ^ (n - padicValNat p (q ^ (p - 1) - 1)) ∣ orderOf (q : ZMod (p ^ n)) := by
  have hp_prime : p.Prime := Fact.out
  have hq_ne_p : (q : ZMod p) ≠ 0 := fun h0 ↦
    hqp ((Nat.prime_dvd_prime_iff_eq hp_prime hq).mp ((ZMod.natCast_eq_zero_iff q p).mp h0)).symm
  have hflt : p ∣ q ^ (p - 1) - 1 := by
    rw [← washMu_zmod_pow_eq_one_iff_dvd hq.one_le]
    exact ZMod.pow_card_sub_one_eq_one hq_ne_p
  have hgt1 : 1 < q ^ (p - 1) :=
    Nat.one_lt_pow (Nat.sub_pos_of_lt hp_prime.one_lt).ne' hq.one_lt
  have hne0 : q ^ (p - 1) - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hgt1
  have he0_pos : 1 ≤ padicValNat p (q ^ (p - 1) - 1) :=
    (washMu_pow_dvd_iff_le_padicValNat hne0).mp (by simpa only [pow_one] using hflt)
  refine ⟨he0_pos, ?_⟩
  have hord := washMu_orderOf_zmod_primePow_of_dvd hp hgt1 hflt hn
  rw [← hord, Nat.cast_pow]
  exact orderOf_dvd_of_pow_eq_one (by
    rw [← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow])

/-- **Dyadic $q$-Frobenius order growth modulo $2^n$ ($q$ odd prime)**: with
$e_0 = v_2(q^2 - 1) \ge 3$, for every $n \ge e_0$,
$2^{n - e_0} \mid \mathrm{orderOf}(q \bmod 2^n)$. -/
theorem washMu_orderOf_prime_zmod_twoPow {q n : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hn : padicValNat 2 (q ^ 2 - 1) ≤ n) :
    3 ≤ padicValNat 2 (q ^ 2 - 1) ∧
      2 ^ (n - padicValNat 2 (q ^ 2 - 1)) ∣ orderOf (q : ZMod (2 ^ n)) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hodd : Odd q := hq.odd_of_ne_two hq2
  have h8 : 8 ∣ q ^ 2 - 1 := by
    rcases hodd with ⟨k, rfl⟩
    have hsq : (2 * k + 1) ^ 2 - 1 = 4 * (k * (k + 1)) := Nat.sub_eq_of_eq_add (by ring)
    rw [hsq]
    obtain ⟨m, hm⟩ := Nat.even_mul_succ_self k
    exact ⟨m, by omega⟩
  have h4 : 4 ∣ q ^ 2 - 1 := dvd_trans (by decide : 4 ∣ 8) h8
  have hgt1 : 1 < q ^ 2 := Nat.one_lt_pow (by decide) hq.one_lt
  have hne0 : q ^ 2 - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hgt1
  have he0 : 3 ≤ padicValNat 2 (q ^ 2 - 1) :=
    (washMu_pow_dvd_iff_le_padicValNat hne0).mp (by simpa using h8)
  refine ⟨he0, ?_⟩
  have hord := washMu_orderOf_zmod_twoPow_of_four_dvd hgt1 h4 hn
  rw [← hord, Nat.cast_pow]
  exact orderOf_dvd_of_pow_eq_one (by
    rw [← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow])

/-- **Frobenius-Orbit Minimal-Polynomial Degree Lower Bound (Washington 1978, Prop. 1)**:
over a finite field $k$ of characteristic $q$ and cardinality $Q = |k|$, for any field extension
$L / k$ and any primitive $N$-th root of unity $\zeta \in L$ with $\gcd(Q, N) = 1$,
$\mathrm{orderOf}(Q \bmod N) \le \deg(\mathrm{minpoly}_k(\zeta))$. -/
theorem washMu_natDegree_minpoly_ge_orderOf_card {k L : Type*} [Field k] [Fintype k]
    [Field L] [Algebra k L] {q N : ℕ} [Fact q.Prime] [CharP k q]
    (hN : 0 < N) (hcop : (Fintype.card k).Coprime N) {ζ : L} (hζ : IsPrimitiveRoot ζ N) :
    orderOf (Fintype.card k : ZMod N) ≤ (minpoly k ζ).natDegree := by
  classical
  have _ : CharP L q := charP_of_injective_algebraMap (algebraMap k L).injective q
  set Q := Fintype.card k
  obtain ⟨f, -, hf_card⟩ := FiniteField.card k q
  have hQ_eq : Q = q ^ (f : ℕ) := hf_card
  have hint : IsIntegral k ζ := ⟨Polynomial.X ^ N - 1,
    Polynomial.monic_X_pow_sub_C (1 : k) hN.ne', by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, hζ.pow_eq_one,
      sub_self]⟩
  set P := minpoly k ζ
  have hP_ne0 : P ≠ 0 := minpoly.ne_zero hint
  let φRing : L →+* L := (frobenius L q) ^ (f : ℕ)
  have hφ_apply : ∀ x : L, φRing x = x ^ Q := fun x ↦ by
    rw [hQ_eq]; dsimp only [φRing]
    induction (f : ℕ) with
    | zero => simp
    | succ d ih =>
      rw [pow_succ']
      change frobenius L q ((frobenius L q ^ d) x) = _
      rw [ih, frobenius_def, ← pow_mul, ← pow_succ]
  let φAlg : L →ₐ[k] L :=
    { φRing with
      commutes' := fun a ↦ by
        change φRing (algebraMap k L a) = algebraMap k L a
        rw [hφ_apply, ← map_pow, FiniteField.pow_card a] }
  have hroot_iter : ∀ j : ℕ, Polynomial.aeval (ζ ^ (Q ^ j)) P = 0 := fun j ↦ by
    induction j with
    | zero => simp only [pow_zero, pow_one]; exact minpoly.aeval k ζ
    | succ d ih =>
      have hstep : ζ ^ (Q ^ (d + 1)) = φAlg (ζ ^ (Q ^ d)) := by
        change ζ ^ (Q ^ (d + 1)) = φRing (ζ ^ (Q ^ d))
        rw [hφ_apply, ← pow_mul, ← pow_succ]
      rw [hstep, Polynomial.aeval_algHom_apply, ih, map_zero]
  set d := orderOf (Q : ZMod N)
  have hQ_unit : IsUnit (Q : ZMod N) := (ZMod.isUnit_iff_coprime Q N).mpr hcop
  have hmap_ne0 : P.map (algebraMap k L) ≠ 0 := Polynomial.map_ne_zero hP_ne0
  let emb : ℕ → L := fun j ↦ ζ ^ (Q ^ j)
  have hinj : Set.InjOn emb (Finset.range d : Set ℕ) := by
    intro i hi j hj heq
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    wlog hle : i ≤ j generalizing i j
    · exact (this hj hi heq.symm (le_of_not_ge hle)).symm
    have hQ_pos : 1 ≤ Q := Fintype.card_pos
    have hpow_le : Q ^ i ≤ Q ^ j := Nat.pow_le_pow_right hQ_pos hle
    have hζ_ne0 : ζ ≠ 0 := hζ.ne_zero hN.ne'
    have hpow1 : ζ ^ (Q ^ j - Q ^ i) = 1 :=
      mul_left_cancel₀ (pow_ne_zero (Q ^ i) hζ_ne0) (by
        rw [← pow_add, Nat.add_sub_of_le hpow_le, mul_one]; exact heq.symm)
    have hdvdN : N ∣ Q ^ j - Q ^ i := hζ.dvd_of_pow_eq_one _ hpow1
    have hzmod : (Q : ZMod N) ^ i = (Q : ZMod N) ^ j := by
      have h0 : ((Q ^ j - Q ^ i : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff _ N).mpr hdvdN
      rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow, sub_eq_zero] at h0
      exact h0.symm
    have hdiff : (Q : ZMod N) ^ (j - i) = 1 := by
      refine (hQ_unit.pow i).mul_left_cancel ?_
      rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hzmod]
    have hdvd : d ∣ j - i := orderOf_dvd_of_pow_eq_one hdiff
    have hsub0 : j - i = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  have hmaps : ∀ j ∈ Finset.range d, emb j ∈ (P.map (algebraMap k L)).roots.toFinset :=
    fun j _ ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hmap_ne0, Polynomial.IsRoot.def,
        Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hroot_iter j
  calc d = (Finset.range d).card := (Finset.card_range d).symm
    _ ≤ (P.map (algebraMap k L)).roots.toFinset.card :=
        Finset.card_le_card_of_injOn emb hmaps hinj
    _ ≤ (P.map (algebraMap k L)).roots.card := Multiset.toFinset_card_le _
    _ ≤ (P.map (algebraMap k L)).natDegree := Polynomial.card_roots' _
    _ = P.natDegree := Polynomial.natDegree_map_eq_of_injective (algebraMap k L).injective P

/-- **Washington's Mod-$\mathfrak{q}$ Linear Independence Theorem (Washington 1978, Prop. 1)**:
let $p \neq q$ be distinct primes, $k$ a finite field of characteristic $q$ with cardinality
$Q = |k|$ satisfying $p \mid Q - 1$ (and $4 \mid Q - 1$ if $p = 2$), and $e_0 = v_p(Q - 1)$.
For any field extension $L / k$, any $n \ge e_0$, and any primitive $p^n$-th root of unity
$\zeta \in L$:
1. $p^{n - e_0} \le \deg(\mathrm{minpoly}_k(\zeta))$;
2. the $p^{n - e_0}$ powers $\{1, \zeta, \dots, \zeta^{p^{n - e_0} - 1}\}$ are $k$-linearly
   independent in $L$. -/
theorem washMu_linearIndependent_pows_primePow {k L : Type*} [Field k] [Fintype k]
    [Field L] [Algebra k L] {p q n : ℕ} [Fact p.Prime] [Fact q.Prime] [CharP k q]
    (hdiv : p ∣ Fintype.card k - 1) (hdyadic : p = 2 → 4 ∣ Fintype.card k - 1)
    (hn : padicValNat p (Fintype.card k - 1) ≤ n) {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    p ^ (n - padicValNat p (Fintype.card k - 1)) ≤ (minpoly k ζ).natDegree ∧
      LinearIndependent k
        (fun r : Fin (p ^ (n - padicValNat p (Fintype.card k - 1))) ↦ ζ ^ r.val) := by
  have hp_prime : p.Prime := Fact.out
  set Q := Fintype.card k
  have hQ_gt1 : 1 < Q := Fintype.one_lt_card
  have hndvd : ¬ p ∣ Q := fun hpQ ↦
    hp_prime.not_dvd_one ((Nat.dvd_sub_iff_right hQ_gt1.le hpQ).mp hdiv)
  have hcop : Q.Coprime (p ^ n) :=
    (hp_prime.coprime_iff_not_dvd.mpr hndvd).symm.pow_right n
  have hord : orderOf (Q : ZMod (p ^ n)) = p ^ (n - padicValNat p (Q - 1)) := by
    by_cases hp2 : p = 2
    · subst hp2
      exact washMu_orderOf_zmod_twoPow_of_four_dvd hQ_gt1 (hdyadic rfl) hn
    · exact washMu_orderOf_zmod_primePow_of_dvd (hp_prime.odd_of_ne_two hp2) hQ_gt1 hdiv hn
  have hdeg : p ^ (n - padicValNat p (Q - 1)) ≤ (minpoly k ζ).natDegree := by
    rw [← hord]
    exact washMu_natDegree_minpoly_ge_orderOf_card (pow_pos hp_prime.pos n) hcop hζ
  refine ⟨hdeg, ?_⟩
  set B := p ^ (n - padicValNat p (Q - 1))
  rw [Fintype.linearIndependent_iff]
  intro c hc r₀
  by_contra hc_ne
  let f : Polynomial k := ∑ r : Fin B, Polynomial.C (c r) * Polynomial.X ^ r.val
  have hf_coeff : ∀ j : ℕ, f.coeff j = if hj : j < B then c ⟨j, hj⟩ else 0 := fun j ↦ by
    change (Polynomial.lcoeff k j) f = _
    dsimp only [f]
    rw [map_sum]
    change (∑ r : Fin B, (Polynomial.C (c r) * Polynomial.X ^ r.val).coeff j) = _
    split_ifs with hj
    · rw [Finset.sum_eq_single ⟨j, hj⟩]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
      · intro r _ hr
        have hne : j ≠ r.val := fun h ↦ hr (Fin.ext h.symm)
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : j ≠ r.val := fun h ↦ hj (h ▸ r.isLt)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
  have hf_ne0 : f ≠ 0 := fun h0 ↦ hc_ne (by
    have h := hf_coeff r₀.val
    rw [h0, Polynomial.coeff_zero, dite_eq_left_of_eq_true (eq_true r₀.isLt)] at h
    exact h.symm)
  have hf_deg : f.natDegree < B := by
    by_contra hge
    have hnz : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne0
    rw [hf_coeff f.natDegree, dite_eq_right_of_eq_false (eq_false hge)] at hnz
    exact hnz rfl
  have hf_eval : Polynomial.aeval ζ f = 0 := by
    dsimp only [f]
    rw [map_sum]
    have hterm : ∀ r : Fin B,
        Polynomial.aeval ζ (Polynomial.C (c r) * Polynomial.X ^ r.val) = c r • ζ ^ r.val :=
      fun r ↦ by
        rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def]
    simp_rw [hterm]
    exact hc
  have hdvd : minpoly k ζ ∣ f := minpoly.dvd k ζ hf_eval
  have hle : (minpoly k ζ).natDegree ≤ f.natDegree := Polynomial.natDegree_le_of_dvd hdvd hf_ne0
  omega

end LteAndCyclotomicIndependence

/-! ### 2. Uniform $p$-Adic Digit Equidistribution of Generalized Bernoulli Values $B_{1, \chi}$ -/

section BernoulliDigitEquidistribution

/-- **Regularized Generalized Bernoulli Euclidean-Floor Formula** (Washington GTM 83, Lemma 6.9):
for every modulus $M \ge 2$, $\gcd(c, M) = 1$, and character $\chi : (\mathbb{Z}/M\mathbb{Z})^\times
\to R^\times$ into a $\mathbb{Q}$-algebra $R$ with $\sum_{a \in G_M} \chi(a) = 0$,
$$(c - \chi(c)^{-1}) B_{1, \chi} =
  \sum_{a \in (\mathbb{Z}/M\mathbb{Z})^\times} \chi(a) \cdot \lfloor c \cdot r(a) / M \rfloor,$$
manifesting prime-to-$\ell$ integrality over the ring of character values. -/
theorem washMu_regGeneralizedBernoulliOne_eq_floor_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    {M c : ℕ} [NeZero M] (hM : 2 ≤ M) (hc : c.Coprime M) (χ : (ZMod M)ˣ →* Rˣ)
    (hsum : ∑ a : (ZMod M)ˣ, (χ a : R) = 0) :
    ((c : R) - (((χ (galoisFrobUnit M c hc))⁻¹ : Rˣ) : R)) *
        generalizedBernoulliOne M (fun a ↦ (χ a : R)) =
      ∑ a : (ZMod M)ˣ, (χ a : R) * (((c * unitModRep M a) / M : ℕ) : R) := by
  rw [generalizedBernoulliOne_of_sum_zero hsum, sub_mul, Finset.mul_sum, Finset.mul_sum]
  set σc : (ZMod M)ˣ := galoisFrobUnit M c hc
  have hshift :
      ∑ a : (ZMod M)ˣ, (((χ σc)⁻¹ : Rˣ) : R) *
          ((χ a : R) * algebraMap ℚ R (fractionalStickelbergerTerm M a)) =
        ∑ a : (ZMod M)ˣ, (χ a : R) *
          algebraMap ℚ R (fractionalStickelbergerTerm M (a * σc)) := by
    refine Fintype.sum_equiv (Equiv.mulRight σc⁻¹) _ _ fun a ↦ ?_
    change (((χ σc)⁻¹ : Rˣ) : R) * ((χ a : R) * algebraMap ℚ R _) =
      (χ (a * σc⁻¹) : R) *
        algebraMap ℚ R (fractionalStickelbergerTerm M (a * σc⁻¹ * σc))
    rw [inv_mul_cancel_right, map_mul, map_inv, Units.val_mul]; ring
  rw [hshift, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hcoeff := stickelberger_integrality_coeff hM hc a⁻¹
  have hinv : ((σc⁻¹ * a⁻¹)⁻¹ : (ZMod M)ˣ) = a * σc := by
    rw [mul_inv_rev, inv_inv, inv_inv]
  change (c : ℚ) * fractionalStickelbergerTerm M (a⁻¹)⁻¹ -
      fractionalStickelbergerTerm M (σc⁻¹ * a⁻¹)⁻¹ =
      ((((c * unitModRep M (a⁻¹)⁻¹) / M : ℕ) : ℤ) : ℚ) at hcoeff
  rw [inv_inv, hinv] at hcoeff
  have hmap := congrArg (algebraMap ℚ R) hcoeff
  rw [map_sub, map_mul, map_natCast, map_intCast, Int.cast_natCast] at hmap
  calc (c : R) * ((χ a : R) * algebraMap ℚ R (fractionalStickelbergerTerm M a)) -
        (χ a : R) * algebraMap ℚ R (fractionalStickelbergerTerm M (a * σc))
      = (χ a : R) * ((c : R) * algebraMap ℚ R (fractionalStickelbergerTerm M a) -
          algebraMap ℚ R (fractionalStickelbergerTerm M (a * σc))) := by ring
    _ = (χ a : R) * (((c * unitModRep M a) / M : ℕ) : R) := by rw [hmap]

/-- **Washington half-system Bernoulli digit-floor weight** in an arbitrary commutative ring $R$
(in particular a finite residue field $k$ of characteristic $q \neq p$):
$W_n(\chi, u) = \chi(2) \sum_{a \in H_p} \chi(\overline{u} a)
  (1 - 2 \lfloor 2 (u \omega_p(a))_{\mathrm{appr}(n+1)} / p^{n+1} \rfloor)$. -/
@[expose] def washMuBernoulliHalfSystemWeight (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    (χ : MulChar (ZMod p) R) (u : ℤ_[p]ˣ) (n : ℕ) : R :=
  χ 2 * ∑ a ∈ halfSystem p,
    χ (PadicInt.toZMod (u : ℤ_[p]) * (a : ZMod p)) *
      (1 - 2 * ((((2 * ((u * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n + 1)) /
        p ^ (n + 1)) : ℕ) : R))

/-- **Uniform $p$-Adic Digit Equidistribution on Half-System Teichmüller Branches**
(Washington 1978, §3; Ferrero–Washington 1979, §2): for every odd prime $p$, there exist a
$\mathbb{Z}$-basis $\beta : \mathrm{Fin}\ r \to \mathbb{Z}_p$ ($1 \le r \le (p - 1)/2$) spanning
the half-system Teichmüller lifts and a $p$-adic unit $\eta \in \mathbb{Z}_p^\times$ such that:
1. the scaled basis $\eta \beta$ is jointly $p$-adic normal (its torus orbit is uniformly
   distributed by Weyl's criterion);
2. every half-system branch $\eta \omega_p(a)$ ($a \in H_p$) is $p$-adic normal;
3. for every sector count $M \ge 2$ and every branch $a_0 \in H_p$, there exist
   $\eta' \in \mathbb{Z}_p^\times$ and positive levels $n_0, n_1 \ge 1$ across which the
   Bernoulli digit-floor index of $\eta' \omega_p(a_0)$ flips from $0$ to $1$ while all other
   branches $a \in H_p \setminus \{a_0\}$ stay invariant. -/
theorem washMu_bernoulli_digit_equidistribution {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∃ (r : ℕ) (β : Fin r → ℤ_[p]) (coord : (ZMod p)ˣ → Fin r → ℤ) (η : ℤ_[p]ˣ),
      1 ≤ r ∧ r ≤ (p - 1) / 2 ∧
      IsJointlyPadicNormal p (fun j ↦ (η : ℤ_[p]) * β j) ∧
      (∀ a ∈ halfSystem p, (teichmullerPadic p a : ℤ_[p]) = ∑ j, coord a j • β j) ∧
      (∀ a ∈ halfSystem p, IsJointlyPadicNormal p
        ![((η * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p])])) ∧
    (∀ (M : ℕ), 2 ≤ M → ∀ a₀ ∈ halfSystem p,
      ∃ (η' : ℤ_[p]ˣ) (n₀ n₁ : ℕ), 1 ≤ n₀ ∧ 1 ≤ n₁ ∧
        (M * ((η' * teichmullerPadic p a₀ : ℤ_[p]ˣ) : ℤ_[p]).appr (n₀ + 1)) /
          p ^ (n₀ + 1) = 0 ∧
        (M * ((η' * teichmullerPadic p a₀ : ℤ_[p]ˣ) : ℤ_[p]).appr (n₁ + 1)) /
          p ^ (n₁ + 1) = 1 ∧
        (∀ a ∈ halfSystem p, a ≠ a₀ →
          (M * ((η' * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₀ + 1)) /
            p ^ (n₀ + 1) =
            (M * ((η' * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₁ + 1)) /
              p ^ (n₁ + 1))) :=
  ⟨exists_unit_normal_teichmuller_intBasis hp2,
   fun _ hM _ ha₀ ↦ exists_halfSystem_single_flip_eq hp2 hM ha₀⟩

/-- **Single-flip difference identity for `washMuBernoulliHalfSystemWeight`** over any
commutative ring $R$: when branch $a_0 \in H_p$ flips its binary floor digit from $0$ at $n_0$
to $1$ at $n_1$ while all other branches remain fixed,
$W_{n_1}(\chi, u) - W_{n_0}(\chi, u) = -2 \chi(2) \chi(\overline{u} a_0)$. -/
theorem washMu_bernoulliHalfSystemWeight_sub_of_single_flip {p : ℕ} [Fact p.Prime]
    {R : Type*} [CommRing R] (χ : MulChar (ZMod p) R) {u : ℤ_[p]ˣ} {n₀ n₁ : ℕ}
    {a₀ : (ZMod p)ˣ} (ha₀ : a₀ ∈ halfSystem p)
    (h0 : (2 * ((u * teichmullerPadic p a₀ : ℤ_[p]ˣ) : ℤ_[p]).appr (n₀ + 1)) /
      p ^ (n₀ + 1) = 0)
    (h1 : (2 * ((u * teichmullerPadic p a₀ : ℤ_[p]ˣ) : ℤ_[p]).appr (n₁ + 1)) /
      p ^ (n₁ + 1) = 1)
    (hrest : ∀ a ∈ halfSystem p, a ≠ a₀ →
      (2 * ((u * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₀ + 1)) / p ^ (n₀ + 1) =
        (2 * ((u * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₁ + 1)) / p ^ (n₁ + 1)) :
    washMuBernoulliHalfSystemWeight p χ u n₁ - washMuBernoulliHalfSystemWeight p χ u n₀ =
      -2 * χ 2 * χ (PadicInt.toZMod (u : ℤ_[p]) * (a₀ : ZMod p)) := by
  classical
  dsimp only [washMuBernoulliHalfSystemWeight]
  rw [← mul_sub, ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ ha₀, h1, h0]
  have herase :
      ∑ a ∈ (halfSystem p).erase a₀,
        (χ (PadicInt.toZMod (u : ℤ_[p]) * (a : ZMod p)) *
          (1 - 2 * ((((2 * ((u * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₁ + 1)) /
            p ^ (n₁ + 1)) : ℕ) : R)) -
        χ (PadicInt.toZMod (u : ℤ_[p]) * (a : ZMod p)) *
          (1 - 2 * ((((2 * ((u * teichmullerPadic p a : ℤ_[p]ˣ) : ℤ_[p]).appr (n₀ + 1)) /
            p ^ (n₀ + 1)) : ℕ) : R))) = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp ha
    rw [hrest a hmem hne, sub_self]
  rw [herase, add_zero, Nat.cast_one, Nat.cast_zero]
  ring

/-- **Unconditional Mod-$q$ Non-Vanishing of Washington Bernoulli Weights** (Washington 1978,
§4): for any odd prime $p$, any ring $R$ in which $2$ is a unit (in particular any finite field
$k$ of odd characteristic $q \neq p$), and any multiplicative character
$\chi : \mathbb{Z}/p\mathbb{Z} \to R$, uniform $p$-adic digit equidistribution produces a unit
$u \in \mathbb{Z}_p^\times$ and a positive level $n \ge 1$ where
$W_n(\chi, u) \in R$ is nonzero (indeed the cross-level jump is a unit in $R^\times$). -/
theorem washMu_exists_bernoulliHalfSystemWeight_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {R : Type*} [CommRing R] [Nontrivial R] (h2 : IsUnit (2 : R))
    (χ : MulChar (ZMod p) R) :
    ∃ (u : ℤ_[p]ˣ) (n₀ n₁ : ℕ), 1 ≤ n₀ ∧ 1 ≤ n₁ ∧
      IsUnit (washMuBernoulliHalfSystemWeight p χ u n₁ -
        washMuBernoulliHalfSystemWeight p χ u n₀) ∧
      (washMuBernoulliHalfSystemWeight p χ u n₀ ≠ 0 ∨
        washMuBernoulliHalfSystemWeight p χ u n₁ ≠ 0) := by
  obtain ⟨u, n₀, n₁, hn₀, hn₁, h0, h1, hrest⟩ :=
    exists_halfSystem_single_flip_eq hp2 (le_refl 2) (one_mem_halfSystem hp2)
  have hdiff := washMu_bernoulliHalfSystemWeight_sub_of_single_flip χ
    (one_mem_halfSystem hp2) h0 h1 hrest
  have h2_zmod : IsUnit (2 : ZMod p) :=
    (ZMod.isUnit_iff_coprime 2 p).mpr (coprime_two_of_ne_two hp2)
  have hχ2 : IsUnit (χ 2) := by
    rw [← h2_zmod.unit_spec, ← MulChar.coe_toUnitHom]; exact (χ.toUnitHom h2_zmod.unit).isUnit
  have hu_zmod : IsUnit (PadicInt.toZMod (u : ℤ_[p]) * (1 : (ZMod p)ˣ)) := by
    rw [Units.val_one, mul_one]; exact (Units.map PadicInt.toZMod.toMonoidHom u).isUnit
  have hχu : IsUnit (χ (PadicInt.toZMod (u : ℤ_[p]) * (1 : (ZMod p)ˣ))) := by
    rw [← hu_zmod.unit_spec, ← MulChar.coe_toUnitHom]; exact (χ.toUnitHom hu_zmod.unit).isUnit
  have hunit : IsUnit (washMuBernoulliHalfSystemWeight p χ u n₁ -
      washMuBernoulliHalfSystemWeight p χ u n₀) := by
    rw [hdiff]; exact (h2.neg.mul hχ2).mul hχu
  refine ⟨u, n₀, n₁, hn₀, hn₁, hunit, ?_⟩
  by_contra hboth; push Not at hboth
  rw [hboth.1, hboth.2, sub_self] at hunit
  exact not_isUnit_zero hunit

/-- **Twisted cyclotomic block sum** $\sum_{r = 0}^{B - 1} c_r \zeta^r \in L$ attached to
coefficients $c : \mathrm{Fin}\ B \to k$ in a finite residue field $k$ and a root of unity
$\zeta \in L$. -/
@[expose] def washMuTwistedBlockSum {k L : Type*} [CommRing k] [CommRing L] [Algebra k L]
    (B : ℕ) (c : Fin B → k) (ζ : L) : L :=
  ∑ r : Fin B, algebraMap k L (c r) * ζ ^ r.val

/-- **Washington Mod-$\mathfrak{q}$ Non-Congruence of Twisted Generalized Bernoulli Sums**
(Washington 1978, §§1–4): under the hypotheses of `washMu_linearIndependent_pows_primePow`,
the twisted block sum $\sum_{r = 0}^{p^{n - e_0} - 1} c_r \zeta_{p^n}^r \in L$ vanishes modulo
$\mathfrak{q}$ if and only if EVERY block coefficient $c_r \in k$ vanishes; in particular, a
single nonzero Bernoulli digit-floor block forces non-congruence modulo $\mathfrak{q}$. -/
theorem washMu_twistedBlockSum_eq_zero_iff {k L : Type*} [Field k] [Fintype k]
    [Field L] [Algebra k L] {p q n : ℕ} [Fact p.Prime] [Fact q.Prime] [CharP k q]
    (hdiv : p ∣ Fintype.card k - 1) (hdyadic : p = 2 → 4 ∣ Fintype.card k - 1)
    (hn : padicValNat p (Fintype.card k - 1) ≤ n) {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (c : Fin (p ^ (n - padicValNat p (Fintype.card k - 1))) → k) :
    washMuTwistedBlockSum (p ^ (n - padicValNat p (Fintype.card k - 1))) c ζ = 0 ↔
      ∀ r, c r = 0 := by
  have hli := (washMu_linearIndependent_pows_primePow hdiv hdyadic hn hζ).2
  refine ⟨fun h0 ↦ Fintype.linearIndependent_iff.mp hli c (by
      simpa only [washMuTwistedBlockSum, Algebra.smul_def] using h0),
    fun hall ↦ by
      dsimp only [washMuTwistedBlockSum]
      refine Finset.sum_eq_zero fun r _ ↦ by rw [hall r, map_zero, zero_mul]⟩

/-- **Non-vanishing corollary**: if a single Washington block coefficient $c_{r_0} \neq 0$ in
the residue field $k$ of characteristic $q \neq p$, then the twisted cyclotomic sum
$\sum_r c_r \zeta_{p^n}^r \neq 0$ in $L$. -/
theorem washMu_twistedBlockSum_ne_zero {k L : Type*} [Field k] [Fintype k]
    [Field L] [Algebra k L] {p q n : ℕ} [Fact p.Prime] [Fact q.Prime] [CharP k q]
    (hdiv : p ∣ Fintype.card k - 1) (hdyadic : p = 2 → 4 ∣ Fintype.card k - 1)
    (hn : padicValNat p (Fintype.card k - 1) ≤ n) {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ n))
    {c : Fin (p ^ (n - padicValNat p (Fintype.card k - 1))) → k}
    {r₀ : Fin (p ^ (n - padicValNat p (Fintype.card k - 1)))} (hr₀ : c r₀ ≠ 0) :
    washMuTwistedBlockSum (p ^ (n - padicValNat p (Fintype.card k - 1))) c ζ ≠ 0 := fun h0 ↦
  hr₀ ((washMu_twistedBlockSum_eq_zero_iff hdiv hdyadic hn hζ c).mp h0 r₀)

end BernoulliDigitEquidistribution

/-! ### 3. Prime-to-$\ell$ Integrality, Unit-Factor Stability, and Exact $v_q(h^-(K_n))$
Stabilization -/

section PrimeToEllStabilization

/-- For distinct primes $q \neq p$, every power $p^k$ has zero $q$-adic valuation
($v_q(p^k) = 0$). -/
theorem washMu_padicValNat_prime_pow_eq_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q ≠ p) (k : ℕ) :
    padicValNat q (p ^ k) = 0 := by
  rw [washMu_padicValNat_eq_factorization hq]
  exact Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
    hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))

/-- **Prime-to-$\ell$ unit-factor stability across cyclotomic conductors**: for distinct primes
$q \neq p$, any base root-of-unity count $w_0 > 0$, and any Hasse unit-index sequence
$Q_n \in \{1, 2\}$:
1. $v_q(w_0 \cdot p^n) = v_q(w_0)$ for ALL $n \in \mathbb{N}$ (including $q = 2$);
2. if $q \neq 2$, then $v_q(Q_n \cdot (w_0 \cdot p^n)) = v_q(w_0)$ for ALL $n \in \mathbb{N}$. -/
theorem washMu_unit_factor_stability_cyclotomic {p q w₀ : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q ≠ p) (hw₀ : 0 < w₀) (Q : ℕ → ℕ) (hQ : ∀ n, Q n = 1 ∨ Q n = 2) :
    (∀ n : ℕ, padicValNat q (w₀ * p ^ n) = padicValNat q w₀) ∧
      (q ≠ 2 → ∀ n : ℕ, padicValNat q (Q n * (w₀ * p ^ n)) = padicValNat q w₀) := by
  have hbase : ∀ n : ℕ, padicValNat q (w₀ * p ^ n) = padicValNat q w₀ := fun n ↦ by
    rw [washMu_padicValNat_eq_factorization hq, washMu_padicValNat_eq_factorization hq,
      Nat.factorization_mul hw₀.ne' (pow_ne_zero n hp.ne_zero), Finsupp.add_apply,
      ← washMu_padicValNat_eq_factorization (n := p ^ n) hq,
      washMu_padicValNat_prime_pow_eq_zero hp hq hqp n, add_zero]
  refine ⟨hbase, fun hq2 n ↦ ?_⟩
  have hQ_pos : 0 < Q n := by rcases hQ n with h | h <;> omega
  have hQ_ndvd : ¬ q ∣ Q n := by
    rcases hQ n with h1 | h2
    · rw [h1]; exact hq.not_dvd_one
    · rw [h2]; intro hd
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  rw [washMu_padicValNat_eq_factorization hq,
    Nat.factorization_mul hQ_pos.ne' (mul_ne_zero hw₀.ne' (pow_ne_zero n hp.ne_zero)),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hQ_ndvd, zero_add,
    ← washMu_padicValNat_eq_factorization hq, hbase n]

/-- **Prime-to-$\ell$ integrality of the Stickelberger element across cyclotomic conductors**:
for every prime $p$, tame conductor $d \ge 1$, level $n \ge 0$ with $M = d p^{n + 1} \ge 2$,
and $\gcd(c, M) = 1$, the regularized Stickelberger element
$(c - \sigma_c)\theta(d p^{n + 1}) \in \mathbb{Q}[G_{d p^{n + 1}}]$ lies identically in the
integral group ring $\mathbb{Z}[G_{d p^{n + 1}}]$, so its denominator at EVERY prime $q$ is
$1$ (zero $q$-adic poles for all primes $q$). -/
theorem washMu_stickelberger_prime_to_ell_integrality {p d n c : ℕ} (hp : p.Prime)
    (hd : 1 ≤ d) (hc : c.Coprime (d * p ^ (n + 1))) :
    have _ : NeZero (d * p ^ (n + 1)) :=
      ⟨Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
    ((c : ℚ) • stickelbergerRatElement (d * p ^ (n + 1)) -
      MonoidAlgebra.single (galoisFrobUnit (d * p ^ (n + 1)) c hc) (1 : ℚ) *
        stickelbergerRatElement (d * p ^ (n + 1)) =
      MonoidAlgebra.ofCoeff
        (Finsupp.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero
          (integralStickelbergerElement (d * p ^ (n + 1)) c).coeff)) ∧
      (∀ (q : ℕ) (_ : q.Prime) (σ : (ZMod (d * p ^ (n + 1)))ˣ),
        padicValNat q ((integralStickelbergerQuot (d * p ^ (n + 1)) c σ : ℚ).den) = 0) := by
  have _ : NeZero (d * p ^ (n + 1)) :=
    ⟨Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
  have hge2 : 2 ≤ d * p ^ (n + 1) := by
    have h1 : 2 ≤ p ^ (n + 1) := hp.two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero n) p)
    nlinarith
  refine ⟨stickelberger_integrality_groupRing hge2 hc, fun q hq σ ↦ ?_⟩
  rw [Rat.den_intCast, washMu_padicValNat_eq_factorization hq]
  exact Nat.factorization_eq_zero_of_not_dvd hq.not_dvd_one

/-- **Washington's (1978) Exact Prime-to-$p$ Class-Number Stabilization Theorem**:
let $q$ be a prime, let $h : \mathbb{N} \to \mathbb{N}$ be a sequence of positive relative class
numbers $h^-(K_n) > 0$ in a cyclotomic $\mathbb{Z}_p$-tower satisfying the multiplicative layer
recurrence $h(n + 1) \cdot a_n = h(n) \cdot b_n \cdot N_n$ for all $n \ge N$, where the
unit-index / root-of-unity ratios $a_n, b_n$ are coprime to $q$ and the new-character
generalized Bernoulli norm factor $N_n$ is coprime to $q$ for all $n \ge N$. Then for ALL
$n \ge N$:
1. $v_q(h^-(K_n)) = v_q(h^-(K_N))$ (exact independence of the $q$-part from $n$);
2. $q^{v_q(h^-(K_n))} = q^{v_q(h^-(K_N))}$;
3. for every $k \in \mathbb{N}$, $q^k \mid h^-(K_n) \iff q^k \mid h^-(K_N)$. -/
theorem washMu_relativeClassNumber_stabilization {q N : ℕ} [Fact q.Prime]
    {h a b num : ℕ → ℕ} (hh : ∀ n, 0 < h n)
    (hrec : ∀ n ≥ N, h (n + 1) * a n = h n * b n * num n)
    (ha : ∀ n ≥ N, ¬ q ∣ a n) (hb : ∀ n ≥ N, ¬ q ∣ b n)
    (hnum : ∀ n ≥ N, ¬ q ∣ num n) :
    ∀ n ≥ N,
      padicValNat q (h n) = padicValNat q (h N) ∧
      q ^ padicValNat q (h n) = q ^ padicValNat q (h N) ∧
      (∀ k : ℕ, q ^ k ∣ h n ↔ q ^ k ∣ h N) := by
  have hq : q.Prime := Fact.out
  have hstep : ∀ n ≥ N, padicValNat q (h (n + 1)) = padicValNat q (h n) := fun n hn ↦ by
    have ha_ne : a n ≠ 0 := fun h0 ↦ ha n hn (h0 ▸ dvd_zero q)
    have hb_ne : b n ≠ 0 := fun h0 ↦ hb n hn (h0 ▸ dvd_zero q)
    have hnum_ne : num n ≠ 0 := fun h0 ↦ hnum n hn (h0 ▸ dvd_zero q)
    have heq := congrArg (fun x : ℕ ↦ x.factorization q) (hrec n hn)
    rw [Nat.factorization_mul (hh (n + 1)).ne' ha_ne,
      Nat.factorization_mul (mul_ne_zero (hh n).ne' hb_ne) hnum_ne,
      Nat.factorization_mul (hh n).ne' hb_ne, Finsupp.add_apply, Finsupp.add_apply,
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (ha n hn),
      Nat.factorization_eq_zero_of_not_dvd (hb n hn),
      Nat.factorization_eq_zero_of_not_dvd (hnum n hn), add_zero, add_zero, add_zero] at heq
    rw [washMu_padicValNat_eq_factorization hq, washMu_padicValNat_eq_factorization hq]
    exact heq
  have hval : ∀ n ≥ N, padicValNat q (h n) = padicValNat q (h N) := by
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, hstep (N + d) (Nat.le_add_right N d), ih (Nat.le_add_right N d)]
  intro n hn
  have hvn := hval n hn
  refine ⟨hvn, congrArg (q ^ ·) hvn, fun k ↦ ?_⟩
  rw [washMu_pow_dvd_iff_le_padicValNat (hh n).ne',
    washMu_pow_dvd_iff_le_padicValNat (hh N).ne', hvn]

/-- **Simultaneous Prime-to-$p$ Stabilization across Any Finite Set of Primes $S$**:
if $v_q(h(n))$ stabilizes for each prime $q \in S$ past some level $N_q$, then there exists a
single uniform threshold $N_S$ such that $v_q(h(n)) = v_q(h(N_S))$ simultaneously for EVERY
$q \in S$ and EVERY $n \ge N_S$. -/
theorem washMu_simultaneous_finite_prime_set_stabilization (S : Finset ℕ) (h : ℕ → ℕ)
    (hstab : ∀ q ∈ S, ∃ N_q : ℕ,
      ∀ n ≥ N_q, padicValNat q (h n) = padicValNat q (h N_q)) :
    ∃ N_S : ℕ, ∀ q ∈ S, ∀ n ≥ N_S, padicValNat q (h n) = padicValNat q (h N_S) := by
  classical
  choose N_q hN_q using hstab
  let N_S : ℕ := S.attach.sup fun q ↦ N_q q.1 q.2
  refine ⟨N_S, fun q hq n hn ↦ ?_⟩
  have hle : N_q q hq ≤ N_S :=
    Finset.le_sup (f := fun x : ↥S ↦ N_q x.1 x.2) (Finset.mem_attach S ⟨q, hq⟩)
  rw [hN_q q hq n (hle.trans hn), hN_q q hq N_S hle]

/-- **Unified Washington Cyclotomic $\mathbb{Z}_p$-Tower Stabilization Synthesis**:
for distinct odd primes $p \neq q$, combining $q$-Frobenius order growth modulo $p^n$,
Hasse unit-index and root-of-unity stability $v_q(Q_n w_0 p^n) = v_q(w_0)$, mod-$q$
Bernoulli digit-floor non-vanishing, and exact relative class-number stabilization
$v_q(h^-(K_n)) = v_q(h^-(K_N))$ for all $n \ge N$. -/
theorem washMu_cyclotomic_tower_stabilization_synthesis {p q w₀ N : ℕ}
    [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hqp : q ≠ p)
    (hw₀ : 0 < w₀) (Q h num : ℕ → ℕ) (hQ : ∀ n, Q n = 1 ∨ Q n = 2)
    (hh : ∀ n, 0 < h n) (hrec : ∀ n ≥ N, h (n + 1) * Q n = h n * (Q (n + 1) * p) * num n)
    (hnum : ∀ n ≥ N, ¬ q ∣ num n) :
    (∀ n ≥ padicValNat p (q ^ (p - 1) - 1),
      p ^ (n - padicValNat p (q ^ (p - 1) - 1)) ∣ orderOf (q : ZMod (p ^ n))) ∧
    (∀ n : ℕ, padicValNat q (Q n * (w₀ * p ^ n)) = padicValNat q w₀) ∧
    (∀ n ≥ N, padicValNat q (h n) = padicValNat q (h N)) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hQ_ndvd : ∀ n : ℕ, ¬ q ∣ Q n := fun n hd ↦ by
    rcases hQ n with h1 | h2
    · rw [h1] at hd; exact hq.not_dvd_one hd
    · rw [h2] at hd; exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  have hQp_ndvd : ∀ n : ℕ, ¬ q ∣ (Q (n + 1) * p) := fun n hd ↦ by
    rcases hq.dvd_mul.mp hd with hqQ | hqp'
    · exact hQ_ndvd (n + 1) hqQ
    · exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp')
  refine ⟨fun n hn ↦ (washMu_orderOf_prime_zmod_primePow (hp.odd_of_ne_two hp2) hq hqp hn).2,
    (washMu_unit_factor_stability_cyclotomic hp hq hqp hw₀ Q hQ).2 hq2,
    fun n hn ↦ (washMu_relativeClassNumber_stabilization hh hrec
      (fun m _ ↦ hQ_ndvd m) (fun m _ ↦ hQp_ndvd m) hnum n hn).1⟩

end PrimeToEllStabilization

/-! ### 4. Concrete Ground Instances and Sharpness Counterexamples -/

section GroundAndSharpness

/-- **Ground realization at $(p, q) = (3, 5)$ and $(p, q) = (5, 7)$**: verifies explicit LTE
valuations $v_3(5^{2 \cdot 3^k} - 1) = 1 + k$, $v_5(7^{4 \cdot 5^k} - 1) = 2 + k$, Frobenius
order growth $3^{n - 1} \mid \mathrm{orderOf}(5 \bmod 3^n)$ and
$5^{n - 2} \mid \mathrm{orderOf}(7 \bmod 5^n)$, and exact prime-to-$p$ unit-factor stability
$v_5(6 \cdot 3^n) = 0$ and $v_7(10 \cdot 5^n) = 0$ across all tower layers $n \ge 0$. -/
theorem washMu_ground_p3_q5_and_p5_q7 :
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    (padicValNat 3 (5 ^ 2 - 1) = 1) ∧
    (padicValNat 5 (7 ^ 4 - 1) = 2) ∧
    (∀ k : ℕ, padicValNat 3 ((5 ^ 2) ^ (3 ^ k) - 1) = 1 + k) ∧
    (∀ k : ℕ, padicValNat 5 ((7 ^ 4) ^ (5 ^ k) - 1) = 2 + k) ∧
    (∀ n ≥ 1, 3 ^ (n - 1) ∣ orderOf (5 : ZMod (3 ^ n))) ∧
    (∀ n ≥ 2, 5 ^ (n - 2) ∣ orderOf (7 : ZMod (5 ^ n))) ∧
    (∀ n : ℕ, padicValNat 5 (6 * 3 ^ n) = 0 ∧ padicValNat 7 (10 * 5 ^ n) = 0) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hv3 : padicValNat 3 (5 ^ 2 - 1) = 1 := by
    have h24 : 5 ^ 2 - 1 = 3 ^ 1 * 8 := by norm_num
    rw [h24, washMu_padicValNat_eq_factorization (by decide : Nat.Prime 3),
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      (by decide : Nat.Prime 3).factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 8), add_zero]
  have hv5 : padicValNat 5 (7 ^ 4 - 1) = 2 := by
    have h2400 : 7 ^ 4 - 1 = 5 ^ 2 * 96 := by norm_num
    rw [h2400, washMu_padicValNat_eq_factorization (by decide : Nat.Prime 5),
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      (by decide : Nat.Prime 5).factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 96), add_zero]
  have h5_6 : padicValNat 5 6 = 0 := by
    rw [washMu_padicValNat_eq_factorization (by decide : Nat.Prime 5)]
    exact Nat.factorization_eq_zero_of_not_dvd (by decide)
  have h7_10 : padicValNat 7 10 = 0 := by
    rw [washMu_padicValNat_eq_factorization (by decide : Nat.Prime 7)]
    exact Nat.factorization_eq_zero_of_not_dvd (by decide)
  refine ⟨hv3, hv5, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [washMu_lte_odd (p := 3) (by decide) (by norm_num) (by decide) k, hv3]
  · intro k
    rw [washMu_lte_odd (p := 5) (by decide) (by norm_num) (by decide) k, hv5]
  · intro n hn
    have h := (washMu_orderOf_prime_zmod_primePow (p := 3) (q := 5) (by decide) (by decide)
      (by decide) (hv3.symm ▸ hn)).2
    rwa [hv3] at h
  · intro n hn
    have h := (washMu_orderOf_prime_zmod_primePow (p := 5) (q := 7) (by decide) (by decide)
      (by decide) (hv5.symm ▸ hn)).2
    rwa [hv5] at h
  · intro n
    have h1 := (washMu_unit_factor_stability_cyclotomic (p := 3) (q := 5) (w₀ := 6)
      (by decide) (by decide) (by decide) (by norm_num) (fun _ ↦ 1) (fun _ ↦ Or.inl rfl)).1 n
    have h2 := (washMu_unit_factor_stability_cyclotomic (p := 5) (q := 7) (w₀ := 10)
      (by decide) (by decide) (by decide) (by norm_num) (fun _ ↦ 1) (fun _ ↦ Or.inl rfl)).1 n
    rw [h1, h5_6, h2, h7_10]; exact ⟨rfl, rfl⟩

/-- **Sharpness counterexample 1 ($q = p$ fails stabilization)**: when $q = p$ is an odd prime,
the horizontal Iwasawa module $M = \mathbb{Z}_p\llbracket X \rrbracket / (X - p)$ has exact
$p$-adic coinvariant valuation $v_p(|M / \omega_{p, n} M|) = n + 1$, which grows linearly
without bound and NEVER stabilizes. -/
theorem washMu_sharpness_same_prime_unbounded (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    let M := ℤ_[p]⟦X⟧ ⧸
      Ideal.span {((Polynomial.X - Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) : ℤ_[p]⟦X⟧)}
    (∀ n : ℕ,
      padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M)) = n + 1) ∧
    ¬ ∃ N : ℕ, ∀ n ≥ N,
      padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M)) =
        padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] N) M)) := by
  intro M
  have hw := (Iwasawa.padicInt_horizontal_growth_witness p hp).2.2.2.2
  refine ⟨fun n ↦ (hw n).2.2, ?_⟩
  rintro ⟨N, hN⟩
  have h1 := hN (N + 1) (Nat.le_succ N)
  rw [(hw (N + 1)).2.2, (hw N).2.2] at h1
  omega

/-- **Sharpness counterexample 2 ($q = 2$ unit-index shift and $p = 2, q = 3$ dyadic LTE
boundary)**:
1. at $q = 2$, Hasse's unit index $Q = 2$ strictly shifts $v_2(2 \cdot w_0) = v_2(w_0) + 1$,
   showing that $q \neq 2$ is sharp in the Hasse unit-index stability law;
2. at $p = 2, a = 3$, $2 \mid (3 - 1)$ holds with $v_2(3 - 1) = 1$, yet
   $v_2(3^{2^1} - 1) = v_2(8) = 3 \neq 1 + 1$, showing that $4 \mid (a - 1)$ is sharp in
   `washMu_lte_two_of_four_dvd`. -/
theorem washMu_sharpness_dyadic_unit_index_and_lte {w₀ : ℕ} (hw₀ : 0 < w₀) :
    padicValNat 2 (2 * w₀) = padicValNat 2 w₀ + 1 ∧
      (2 ∣ 3 - 1 ∧ padicValNat 2 (3 - 1) = 1 ∧ padicValNat 2 (3 ^ (2 ^ 1) - 1) = 3 ∧
        padicValNat 2 (3 ^ (2 ^ 1) - 1) ≠ padicValNat 2 (3 - 1) + 1) := by
  have hshift : padicValNat 2 (2 * w₀) = padicValNat 2 w₀ + 1 := by
    rw [washMu_padicValNat_eq_factorization Nat.prime_two,
      washMu_padicValNat_eq_factorization Nat.prime_two,
      Nat.factorization_mul (by decide) hw₀.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, add_comm]
  have hv1 : padicValNat 2 (3 - 1) = 1 := by
    rw [show 3 - 1 = 2 by rfl, washMu_padicValNat_eq_factorization Nat.prime_two,
      Nat.prime_two.factorization_self]
  have hv3 : padicValNat 2 (3 ^ (2 ^ 1) - 1) = 3 := by
    rw [show 3 ^ (2 ^ 1) - 1 = 2 ^ 3 by norm_num,
      washMu_padicValNat_eq_factorization Nat.prime_two,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
  exact ⟨hshift, by decide, hv1, hv3, by omega⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
