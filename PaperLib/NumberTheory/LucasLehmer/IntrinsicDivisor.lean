/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LucasLehmer.CyclotomicSymmetry
public import PaperLib.NumberTheory.LehmerSequence.PrimitiveDivisor

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.Int.Basic

/-!
# Intrinsic Prime Divisors and Cyclotomic Bounds for Lucas and Lehmer Sequences

This module develops the intrinsic-versus-primitive prime divisor theory for the integer and complex
cyclotomic evaluations $\phi_n(\alpha, \beta)$ attached to Lucas pairs (`IsLucasPair`) and Lehmer
pairs (`IsLehmerPair`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Intrinsic vs. primitive prime divisors and coprime factorization**:
   defines `IsIntrinsicDivisor`, `cyclotomicIntrinsicFactor` ($\Phi_n^{\mathrm{intr}}$), and
   `cyclotomicPrimitiveFactor` ($\Phi_n^{\mathrm{prim}}$), proves
   $|\phi_n| = \Phi_n^{\mathrm{intr}} \cdot \Phi_n^{\mathrm{prim}}$ with
   $\gcd(\Phi_n^{\mathrm{intr}}, \Phi_n^{\mathrm{prim}}) = 1$, and establishes the exact
   equivalence ($n \ge 3$) between primitive prime divisors of $\widetilde{u}_n$ and prime divisors
   of $\phi_n$ not dividing $n$.
2. **Carmichael–Ward exact $p$-adic valuations of intrinsic prime divisors**:
   proves $\kappa(p) = \nu_p(\phi_{\varrho(p)}) = 1$ for every prime $p \ge 5$ dividing
   $c_1 (c_1 - 4 c_2)$ with $\gcd(p, |c_2|) = 1$, $\nu_p(\phi_n) \le 1$ for every $n \ge 5$,
   $n \ne 6$, and prime $p \mid n$, uniqueness $p = P^+(n / \gcd(n, 3))$ and $\nu_p(\phi_n) = 1$
   for every intrinsic prime divisor when $n \ge 5$, $n \notin \{6, 12\}$ (in particular $n > 12$),
   and $\Phi_{12}^{\mathrm{intr}} \mid 6$.
3. **Primitive-divisor inequality for Lehmer and Lucas pairs**:
   proves $|\phi_n| \mid P^+(n / \gcd(n, 3))$ ($n \ge 5$, $n \notin \{6, 12\}$) and
   $\|\phi_n(\alpha, \beta)\| = |\phi_n| \le n$ ($n \ge 5$, $n \ne 6$) whenever
   $\widetilde{u}_n(c_1, c_2)$ or $L_n(P, Q)$ admits no primitive prime divisor, together with
   contrapositive existence criteria and sharpness witnesses.

## Main definitions

* `PaperLib.NumberTheory.LucasLehmer.IsIntrinsicDivisor`: predicate asserting that $p$ is prime,
  $(p : \mathbb{Z}) \mid \phi_n(c_1, c_2)$, and $p \mid n$.
* `PaperLib.NumberTheory.LucasLehmer.cyclotomicIntrinsicFactor`: intrinsic prime-power part
  $\Phi_n^{\mathrm{intr}} = \prod_{p \mid |\phi_n|,\, p \mid n} p^{\nu_p(\phi_n)}$.
* `PaperLib.NumberTheory.LucasLehmer.cyclotomicPrimitiveFactor`: primitive prime-power part
  $\Phi_n^{\mathrm{prim}} = \prod_{p \mid |\phi_n|,\, p \nmid n} p^{\nu_p(\phi_n)}$.

## Main results

* `isPrimitiveDivisor_iff_dvd_cyclotomic_not_dvd`,
  `natAbs_lehmerCyclotomicInt_eq_mul_cyclotomicPrimitiveFactor`,
  `one_lt_cyclotomicPrimitiveFactor_iff_exists_primitiveDivisor`.
* `lehmerEntryVal_eq_one_of_dvd_disc`, `lehmerEntryVal_eq_one_of_dvd_c1`,
  `padicValInt_lehmerCyclotomicInt_le_one_of_dvd`,
  `eq_maxPrimeFac_and_padicValInt_eq_one_of_isIntrinsicDivisor`,
  `cyclotomicIntrinsicFactor_dvd_maxPrimeFac`, `cyclotomicIntrinsicFactor_twelve_dvd_six`.
* `natAbs_lehmerCyclotomicInt_dvd_maxPrimeFac_of_no_primitiveDivisor`,
  `natAbs_lehmerCyclotomicInt_le_of_no_primitiveDivisor`,
  `norm_lehmerCyclotomicComplex_le_of_no_primitiveDivisor`,
  `norm_lehmerCyclotomicComplex_le_of_no_lucasPrimitiveDivisor`.

## References

* R. D. Carmichael, *On the numerical factors of the arithmetic forms $\alpha^n \pm \beta^n$*,
  Ann. of Math. (2) **15** (1913), 30–70. DOI: `10.2307/1967797`.
* M. Ward, *The intrinsic divisors of Lehmer numbers*, Ann. of Math. (2) **62** (1955), 230–236.
  DOI: `10.2307/1969677`.
* C. L. Stewart, *On divisors of Fermat, Fibonacci, Lucas, and Lehmer numbers*, Proc. London Math.
  Soc. (3) **35** (1977), 425–447. DOI: `10.1112/plms/s3-35.3.425`.
* Y. Bilu, G. Hanrot, and P. M. Voutier, *Existence of primitive divisors of Lucas and Lehmer
  numbers*, J. Reine Angew. Math. **539** (2001), 75–122, Section 2.
  DOI: `10.1515/crll.2001.080`.
-/

public section

namespace PaperLib.NumberTheory.LucasLehmer

open Finset

section IntrinsicFactorization

/-- Predicate asserting that $p$ is an intrinsic prime divisor of the integer cyclotomic Lehmer
number $\phi_n(c_1, c_2)$: $p$ is prime, $(p : \mathbb{Z}) \mid \phi_n(c_1, c_2)$, and $p \mid n$.
-/
def IsIntrinsicDivisor (c₁ c₂ : ℤ) (n p : ℕ) : Prop :=
  p.Prime ∧ (p : ℤ) ∣ lehmerCyclotomicInt c₁ c₂ n ∧ p ∣ n

/-- Definitional unfolding of `IsIntrinsicDivisor`. -/
lemma isIntrinsicDivisor_def (c₁ c₂ : ℤ) (n p : ℕ) :
    IsIntrinsicDivisor c₁ c₂ n p =
      (p.Prime ∧ (p : ℤ) ∣ lehmerCyclotomicInt c₁ c₂ n ∧ p ∣ n) := by
  unfold IsIntrinsicDivisor; rfl

/-- Logical characterization of `IsIntrinsicDivisor`. -/
@[grind =]
theorem isIntrinsicDivisor_iff {c₁ c₂ : ℤ} {n p : ℕ} :
    IsIntrinsicDivisor c₁ c₂ n p ↔
      p.Prime ∧ (p : ℤ) ∣ lehmerCyclotomicInt c₁ c₂ n ∧ p ∣ n := by
  unfold IsIntrinsicDivisor; rfl

/-- Sign-flip invariance of `IsIntrinsicDivisor` for any Lehmer pair. -/
theorem isIntrinsicDivisor_neg_neg_iff (ζ η : ℂ) {c₁ c₂ : ℤ} [IsLehmerPair ζ η c₁ c₂]
    {n p : ℕ} :
    IsIntrinsicDivisor (-c₁) (-c₂) n p ↔ IsIntrinsicDivisor c₁ c₂ n p := by
  simp only [isIntrinsicDivisor_iff]
  have hdvd : (p : ℤ) ∣ lehmerCyclotomicInt (-c₁) (-c₂) n ↔
      (p : ℤ) ∣ lehmerCyclotomicInt c₁ c₂ n := by
    rw [← Int.dvd_natAbs, natAbs_lehmerCyclotomicInt_neg_neg ζ η n, Int.dvd_natAbs]
  rw [hdvd]

/-- The intrinsic prime-power factor
$\Phi_n^{\mathrm{intr}}(c_1, c_2) = \prod_{p \mid |\phi_n|,\, p \mid n} p^{\nu_p(\phi_n)}$ of the
integer cyclotomic Lehmer number $\phi_n(c_1, c_2)$. -/
noncomputable def cyclotomicIntrinsicFactor (c₁ c₂ : ℤ) (n : ℕ) : ℕ :=
  ∏ p ∈ (lehmerCyclotomicInt c₁ c₂ n).natAbs.primeFactors.filter (fun p ↦ p ∣ n),
    p ^ padicValInt p (lehmerCyclotomicInt c₁ c₂ n)

/-- Definitional unfolding of `cyclotomicIntrinsicFactor`. -/
lemma cyclotomicIntrinsicFactor_def (c₁ c₂ : ℤ) (n : ℕ) :
    cyclotomicIntrinsicFactor c₁ c₂ n =
      ∏ p ∈ (lehmerCyclotomicInt c₁ c₂ n).natAbs.primeFactors.filter (fun p ↦ p ∣ n),
        p ^ padicValInt p (lehmerCyclotomicInt c₁ c₂ n) := by
  unfold cyclotomicIntrinsicFactor; rfl

/-- At $n = 0$, $\Phi_0^{\mathrm{intr}} = 1$. -/
@[simp, grind =]
theorem cyclotomicIntrinsicFactor_zero (c₁ c₂ : ℤ) :
    cyclotomicIntrinsicFactor c₁ c₂ 0 = 1 := by simp [cyclotomicIntrinsicFactor_def]

/-- At $n = 1$, $\Phi_1^{\mathrm{intr}} = 1$. -/
@[simp, grind =]
theorem cyclotomicIntrinsicFactor_one (c₁ c₂ : ℤ) :
    cyclotomicIntrinsicFactor c₁ c₂ 1 = 1 := by simp [cyclotomicIntrinsicFactor_def]

/-- At $n = 2$, $\Phi_2^{\mathrm{intr}} = 1$. -/
@[simp, grind =]
theorem cyclotomicIntrinsicFactor_two (c₁ c₂ : ℤ) :
    cyclotomicIntrinsicFactor c₁ c₂ 2 = 1 := by simp [cyclotomicIntrinsicFactor_def]

/-- Positivity $\Phi_n^{\mathrm{intr}} \ge 1$ for all $c_1, c_2 \in \mathbb{Z}$ and
$n \in \mathbb{N}$. -/
theorem cyclotomicIntrinsicFactor_pos (c₁ c₂ : ℤ) (n : ℕ) :
    1 ≤ cyclotomicIntrinsicFactor c₁ c₂ n := by
  rw [cyclotomicIntrinsicFactor_def]
  exact Finset.one_le_prod fun _ hp ↦
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos

/-- The primitive prime-power factor
$\Phi_n^{\mathrm{prim}}(c_1, c_2) = \prod_{p \mid |\phi_n|,\, p \nmid n} p^{\nu_p(\phi_n)}$ of the
integer cyclotomic Lehmer number $\phi_n(c_1, c_2)$. -/
noncomputable def cyclotomicPrimitiveFactor (c₁ c₂ : ℤ) (n : ℕ) : ℕ :=
  ∏ p ∈ (lehmerCyclotomicInt c₁ c₂ n).natAbs.primeFactors.filter (fun p ↦ ¬ p ∣ n),
    p ^ padicValInt p (lehmerCyclotomicInt c₁ c₂ n)

/-- Definitional unfolding of `cyclotomicPrimitiveFactor`. -/
lemma cyclotomicPrimitiveFactor_def (c₁ c₂ : ℤ) (n : ℕ) :
    cyclotomicPrimitiveFactor c₁ c₂ n =
      ∏ p ∈ (lehmerCyclotomicInt c₁ c₂ n).natAbs.primeFactors.filter (fun p ↦ ¬ p ∣ n),
        p ^ padicValInt p (lehmerCyclotomicInt c₁ c₂ n) := by
  unfold cyclotomicPrimitiveFactor; rfl

/-- At $n = 0$, $\Phi_0^{\mathrm{prim}} = 1$. -/
@[simp, grind =]
theorem cyclotomicPrimitiveFactor_zero (c₁ c₂ : ℤ) :
    cyclotomicPrimitiveFactor c₁ c₂ 0 = 1 := by simp [cyclotomicPrimitiveFactor_def]

/-- At $n = 1$, $\Phi_1^{\mathrm{prim}} = 1$. -/
@[simp, grind =]
theorem cyclotomicPrimitiveFactor_one (c₁ c₂ : ℤ) :
    cyclotomicPrimitiveFactor c₁ c₂ 1 = 1 := by simp [cyclotomicPrimitiveFactor_def]

/-- At $n = 2$, $\Phi_2^{\mathrm{prim}} = 1$. -/
@[simp, grind =]
theorem cyclotomicPrimitiveFactor_two (c₁ c₂ : ℤ) :
    cyclotomicPrimitiveFactor c₁ c₂ 2 = 1 := by simp [cyclotomicPrimitiveFactor_def]

/-- Positivity $\Phi_n^{\mathrm{prim}} \ge 1$ for all $c_1, c_2 \in \mathbb{Z}$ and
$n \in \mathbb{N}$. -/
theorem cyclotomicPrimitiveFactor_pos (c₁ c₂ : ℤ) (n : ℕ) :
    1 ≤ cyclotomicPrimitiveFactor c₁ c₂ n := by
  rw [cyclotomicPrimitiveFactor_def]
  exact Finset.one_le_prod fun _ hp ↦
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos

private lemma factorization_prod_prime_pow {s : Finset ℕ} {f : ℕ → ℕ}
    (hs : ∀ q ∈ s, q.Prime) {p : ℕ} (hp : p.Prime) :
    (∏ q ∈ s, q ^ f q).factorization p = if p ∈ s then f p else 0 := by
  have hne : ∀ q ∈ s, q ^ f q ≠ 0 := fun q hq ↦ pow_ne_zero _ (hs q hq).ne_zero
  rw [Nat.factorization_prod_apply hne]
  change (∑ q ∈ s, (q ^ f q).factorization p) = _
  have hterm : ∀ q ∈ s, (q ^ f q).factorization p = if q = p then f q else 0 := by
    intro q hq
    by_cases hqp : q = p
    · subst hqp; simp [hp.factorization_self]
    · have h0 : q.factorization p = 0 := by
        by_contra hne0; exact hqp ((hs q hq).eq_of_factorization_pos hne0)
      simp [Nat.factorization_pow, h0, hqp]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

private lemma padicValInt_eq_natAbs_factorization {p : ℕ} (hp : p.Prime) (z : ℤ) :
    padicValInt p z = z.natAbs.factorization p := by
  rw [Nat.factorization_def z.natAbs hp]; rfl

private lemma one_le_padicValInt_of_dvd {p : ℕ} (hp : p.Prime) {z : ℤ}
    (hz : z ≠ 0) (hdvd : (p : ℤ) ∣ z) : 1 ≤ padicValInt p z := by
  have : Fact p.Prime := ⟨hp⟩
  exact ((padicValInt_dvd_iff 1 z).mp (by simpa using hdvd)).resolve_left hz

private lemma dvd_of_one_le_padicValInt {p : ℕ} (hp : p.Prime) {z : ℤ}
    (hval : 1 ≤ padicValInt p z) : (p : ℤ) ∣ z := by
  have : Fact p.Prime := ⟨hp⟩
  simpa using (padicValInt_dvd_iff 1 z).mpr (Or.inr hval)

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

private lemma factorization_filtered_cyclotomic [IsLehmerPair ζ η c₁ c₂]
    (n : ℕ) (P : ℕ → Prop) [DecidablePred P] {p : ℕ} (hp : p.Prime) :
    (∏ q ∈ (lehmerCyclotomicInt c₁ c₂ n).natAbs.primeFactors.filter P,
        q ^ padicValInt q (lehmerCyclotomicInt c₁ c₂ n)).factorization p =
      if P p then padicValInt p (lehmerCyclotomicInt c₁ c₂ n) else 0 := by
  rw [factorization_prod_prime_pow
    (fun q hq ↦ Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1) hp]
  by_cases hP : P p
  · simp only [hP, ↓reduceIte, mem_filter, Nat.mem_primeFactors, and_true]
    by_cases hdvd : p ∣ (lehmerCyclotomicInt c₁ c₂ n).natAbs
    · have hne := Int.natAbs_ne_zero.mpr
        (IsLehmerPair.lehmerCyclotomicInt_ne_zero (c₁ := c₁) (c₂ := c₂) ζ η n)
      simp [hp, hdvd, hne]
    · have h0 : padicValInt p (lehmerCyclotomicInt c₁ c₂ n) = 0 := by
        rw [padicValInt_eq_natAbs_factorization hp]; exact Nat.factorization_eq_zero_of_not_dvd hdvd
      simp [hdvd, h0]
  · simp [hP]

variable (ζ η) in
/-- Prime factorization of `cyclotomicIntrinsicFactor` for any Lehmer pair and $n \in \mathbb{N}$:
the exponent of a prime $p$ equals $\nu_p(\phi_n)$ when $p \mid n$ and $0$ otherwise. -/
theorem factorization_cyclotomicIntrinsicFactor [IsLehmerPair ζ η c₁ c₂]
    (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (cyclotomicIntrinsicFactor c₁ c₂ n).factorization p =
      if p ∣ n then padicValInt p (lehmerCyclotomicInt c₁ c₂ n) else 0 := by
  rw [cyclotomicIntrinsicFactor_def]
  exact factorization_filtered_cyclotomic (ζ := ζ) (η := η) n (fun q ↦ q ∣ n) hp

variable (ζ η) in
/-- Prime factorization of `cyclotomicPrimitiveFactor` for any Lehmer pair and $n \in \mathbb{N}$:
the exponent of a prime $p$ equals $\nu_p(\phi_n)$ when $p \nmid n$ and $0$ otherwise. -/
theorem factorization_cyclotomicPrimitiveFactor [IsLehmerPair ζ η c₁ c₂]
    (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (cyclotomicPrimitiveFactor c₁ c₂ n).factorization p =
      if ¬ p ∣ n then padicValInt p (lehmerCyclotomicInt c₁ c₂ n) else 0 := by
  rw [cyclotomicPrimitiveFactor_def]
  exact factorization_filtered_cyclotomic (ζ := ζ) (η := η) n (fun q ↦ ¬ q ∣ n) hp

variable (ζ η) in
/-- Multiplicative factorization $|\phi_n| = \Phi_n^{\mathrm{intr}} \cdot \Phi_n^{\mathrm{prim}}$
for any Lehmer pair and every $n \in \mathbb{N}$. -/
theorem natAbs_lehmerCyclotomicInt_eq_mul_cyclotomicPrimitiveFactor [IsLehmerPair ζ η c₁ c₂]
    (n : ℕ) :
    (lehmerCyclotomicInt c₁ c₂ n).natAbs =
      cyclotomicIntrinsicFactor c₁ c₂ n * cyclotomicPrimitiveFactor c₁ c₂ n := by
  have hne_lhs : (lehmerCyclotomicInt c₁ c₂ n).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (IsLehmerPair.lehmerCyclotomicInt_ne_zero ζ η n)
  have hne_i : cyclotomicIntrinsicFactor c₁ c₂ n ≠ 0 :=
    Nat.ne_of_gt (cyclotomicIntrinsicFactor_pos c₁ c₂ n)
  have hne_p : cyclotomicPrimitiveFactor c₁ c₂ n ≠ 0 :=
    Nat.ne_of_gt (cyclotomicPrimitiveFactor_pos c₁ c₂ n)
  refine Nat.eq_of_factorization_eq hne_lhs (mul_ne_zero hne_i hne_p) fun p ↦ ?_
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul hne_i hne_p, Finsupp.add_apply,
      factorization_cyclotomicIntrinsicFactor ζ η n hp,
      factorization_cyclotomicPrimitiveFactor ζ η n hp,
      ← padicValInt_eq_natAbs_factorization hp]
    by_cases hpn : p ∣ n <;> simp [hpn]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

variable (ζ η) in
/-- Coprimality $\gcd(\Phi_n^{\mathrm{intr}}, \Phi_n^{\mathrm{prim}}) = 1$ for any Lehmer pair
and every $n \in \mathbb{N}$. -/
theorem coprime_cyclotomicIntrinsicFactor_cyclotomicPrimitiveFactor [IsLehmerPair ζ η c₁ c₂]
    (n : ℕ) :
    Nat.Coprime (cyclotomicIntrinsicFactor c₁ c₂ n) (cyclotomicPrimitiveFactor c₁ c₂ n) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hfi : 0 < (cyclotomicIntrinsicFactor c₁ c₂ n).factorization p :=
    hp.factorization_pos_of_dvd (Nat.ne_of_gt (cyclotomicIntrinsicFactor_pos c₁ c₂ n))
      (dvd_trans hpd (Nat.gcd_dvd_left _ _))
  have hfp : 0 < (cyclotomicPrimitiveFactor c₁ c₂ n).factorization p :=
    hp.factorization_pos_of_dvd (Nat.ne_of_gt (cyclotomicPrimitiveFactor_pos c₁ c₂ n))
      (dvd_trans hpd (Nat.gcd_dvd_right _ _))
  rw [factorization_cyclotomicIntrinsicFactor ζ η n hp] at hfi
  rw [factorization_cyclotomicPrimitiveFactor ζ η n hp] at hfp
  by_cases hpn : p ∣ n <;> simp [hpn] at hfi hfp

variable (ζ η) in
/-- Exact characterization of primitive prime divisors via `lehmerCyclotomicInt` (Bilu–Hanrot–
Voutier 2001, Lemma 2.1): for any Lehmer pair $(\zeta, \eta, c_1, c_2)$ and $n \ge 3$, a natural
number $p$ is a primitive prime divisor of $\widetilde{u}_n(c_1, c_2)$ if and only if $p$ is prime,
$(p : \mathbb{Z}) \mid \phi_n(c_1, c_2)$, and $p \nmid n$. -/
theorem isPrimitiveDivisor_iff_dvd_cyclotomic_not_dvd [IsLehmerPair ζ η c₁ c₂]
    {n p : ℕ} (hn : 3 ≤ n) :
    (p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ n ∧ ¬ (p : ℤ) ∣ c₁ * (c₁ - 4 * c₂) ∧
        ∀ j : ℕ, 1 ≤ j → j < n → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ j) ↔
      p.Prime ∧ (p : ℤ) ∣ lehmerCyclotomicInt c₁ c₂ n ∧ ¬ p ∣ n := by
  constructor
  · rintro ⟨hp, hdvd_un, hndvd_prod, hmin⟩
    have hcop : Nat.Coprime p c₂.natAbs :=
      (IsLehmerPair.coprime_lehmerSeqInt_c2 ζ η (c₁ := c₁) (c₂ := c₂) (by omega : 1 ≤ n)
        ).coprime_dvd_left (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd_un))
    have hrank : lehmerRank c₁ c₂ p = n := by
      have hle := lehmerRank_le_of_dvd hp.one_lt.le hcop (by omega : 1 ≤ n) hdvd_un
      have hpos := lehmerRank_pos c₁ hp.one_lt.le hcop
      by_contra hne
      exact hmin (lehmerRank c₁ c₂ p) hpos (lt_of_le_of_ne hle hne)
        (dvd_lehmerSeqInt_lehmerRank c₁ hp.one_lt.le hcop)
    have hval_pos : 1 ≤ padicValInt p (lehmerCyclotomicInt c₁ c₂ n) := by
      rw [← hrank, IsLehmerPair.padicValInt_lehmerCyclotomicInt_lehmerRank ζ η hp hcop,
        lehmerEntryVal_def, hrank]
      exact one_le_padicValInt_of_dvd hp (IsLehmerPair.lehmerSeqInt_ne_zero ζ η (by omega)) hdvd_un
    refine ⟨hp, dvd_of_one_le_padicValInt hp hval_pos, fun hpn ↦ ?_⟩
    by_cases hp2 : p = 2
    · subst hp2
      have hnc1 : ¬ (2 : ℤ) ∣ c₁ := fun h ↦ hndvd_prod (dvd_mul_of_dvd_left h _)
      have hr2 := (IsLehmerPair.lehmerRank_two_and_four_of_not_two_dvd_c1 ζ η hcop hnc1).1
      rw [hr2] at hrank; subst hrank; exact absurd hpn (by decide)
    · have hnc1 : ¬ (p : ℤ) ∣ c₁ := fun h ↦ hndvd_prod (dvd_mul_of_dvd_left h _)
      have hndisc : ¬ (p : ℤ) ∣ c₁ - 4 * c₂ := fun h ↦ hndvd_prod (dvd_mul_of_dvd_right h _)
      have hferm := IsLehmerPair.lehmerRank_dvd_sub_one_or_add_one ζ η hp hp2 hcop hndisc hnc1
      rw [hrank] at hferm
      rcases hferm with hsub | hadd
      · have h1 : p ∣ 1 := by
          have := Nat.dvd_sub (dvd_refl p) (dvd_trans hpn hsub)
          rwa [Nat.sub_sub_self hp.one_lt.le] at this
        exact hp.not_dvd_one h1
      · exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp (dvd_trans hpn hadd))
  · rintro ⟨hp, hdvd_phi, hnpn⟩
    obtain ⟨hcop, hrdvd⟩ :=
      IsLehmerPair.coprime_and_lehmerRank_dvd_of_prime_dvd_lehmerCyclotomicInt ζ η hp hdvd_phi
    have hval_pos : 1 ≤ padicValInt p (lehmerCyclotomicInt c₁ c₂ n) :=
      one_le_padicValInt_of_dvd hp (IsLehmerPair.lehmerCyclotomicInt_ne_zero ζ η n) hdvd_phi
    obtain ⟨t, ht_eq⟩ := hrdvd
    have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at ht_eq; omega
    have ht_one : t = 1 := by
      by_contra ht_ne
      by_cases hp2 : p = 2
      · subst hp2
        rcases IsLehmerPair.lehmerRank_four_eq_or_eq_two_mul (c₁ := c₁) ζ η hcop with hr4 | hr4
        · have hv := IsLehmerPair.padicValInt_two_lehmerCyclotomicInt_lehmerRank_two_mul_of_eq
            (c₁ := c₁) ζ η hcop hr4 ht_pos
          rw [← ht_eq] at hv; simp only [ht_ne, ↓reduceIte] at hv
          by_cases hpow : ∃ e : ℕ, 1 ≤ e ∧ t = 2 ^ e
          · obtain ⟨e, he, rfl⟩ := hpow
            exact hnpn (dvd_trans (dvd_pow_self 2 (n := e) (by omega))
              ⟨lehmerRank c₁ c₂ 2, by rw [ht_eq, mul_comm]⟩)
          · simp only [hpow, ↓reduceIte] at hv; omega
        · have hv :=
            IsLehmerPair.padicValInt_two_lehmerCyclotomicInt_lehmerRank_two_mul_of_eq_two_mul
              (c₁ := c₁) ζ η hcop hr4 ht_pos
          rw [← ht_eq] at hv; simp only [ht_ne, ↓reduceIte] at hv
          by_cases ht2 : t = 2
          · subst ht2; exact hnpn ⟨lehmerRank c₁ c₂ 2, by rw [ht_eq, mul_comm]⟩
          · simp only [ht2, ↓reduceIte] at hv
            by_cases hpow : ∃ e : ℕ, 2 ≤ e ∧ t = 2 ^ e
            · obtain ⟨e, he, rfl⟩ := hpow
              exact hnpn (dvd_trans (dvd_pow_self 2 (n := e) (by omega))
                ⟨lehmerRank c₁ c₂ 2, by rw [ht_eq, mul_comm]⟩)
            · simp only [hpow, ↓reduceIte] at hv; omega
      · have hv := IsLehmerPair.padicValInt_lehmerCyclotomicInt_lehmerRank_mul
          (c₁ := c₁) ζ η hp hp2 hcop ht_pos
        rw [← ht_eq] at hv; simp only [ht_ne, ↓reduceIte] at hv
        by_cases hpow : ∃ e : ℕ, 1 ≤ e ∧ t = p ^ e
        · obtain ⟨e, he, rfl⟩ := hpow
          exact hnpn (dvd_trans (dvd_pow_self p (n := e) (by omega))
            ⟨lehmerRank c₁ c₂ p, by rw [ht_eq, mul_comm]⟩)
        · simp only [hpow, ↓reduceIte] at hv; omega
    have hrank : lehmerRank c₁ c₂ p = n := by rw [ht_eq, ht_one, mul_one]
    have hdvd_un : (p : ℤ) ∣ lehmerSeqInt c₁ c₂ n := by
      have hd := dvd_lehmerSeqInt_lehmerRank c₁ hp.one_lt.le hcop
      rwa [hrank] at hd
    have hndvd_prod : ¬ (p : ℤ) ∣ c₁ * (c₁ - 4 * c₂) := by
      intro hprod
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hprod with hc1 | hdisc
      · by_cases hp2 : p = 2
        · subst hp2
          have hr2 := (IsLehmerPair.lehmerRank_two_and_four_of_two_dvd_c1 ζ η hcop hc1).1
          rw [hr2] at hrank; subst hrank; exact hnpn (by decide)
        · by_cases hdisc : (p : ℤ) ∣ c₁ - 4 * c₂
          · have hrp := IsLehmerPair.lehmerRank_eq_self_of_dvd_disc ζ η hp hp2 hcop hdisc
            rw [hrp] at hrank; subst hrank; exact hnpn dvd_rfl
          · have hr2p := IsLehmerPair.lehmerRank_eq_two_mul_of_not_dvd_disc_of_dvd_c1
              ζ η hp hp2 hcop hdisc hc1
            rw [hr2p] at hrank; subst hrank; exact hnpn (dvd_mul_left p 2)
      · by_cases hp2 : p = 2
        · subst hp2
          have hc1 : (2 : ℤ) ∣ c₁ := by
            have h4 : (2 : ℤ) ∣ 4 * c₂ := ⟨2 * c₂, by ring⟩
            simpa using dvd_add hdisc h4
          have hr2 := (IsLehmerPair.lehmerRank_two_and_four_of_two_dvd_c1 ζ η hcop hc1).1
          rw [hr2] at hrank; subst hrank; exact hnpn (by decide)
        · have hrp := IsLehmerPair.lehmerRank_eq_self_of_dvd_disc ζ η hp hp2 hcop hdisc
          rw [hrp] at hrank; subst hrank; exact hnpn dvd_rfl
    refine ⟨hp, hdvd_un, hndvd_prod, fun j hj1 hjn hdj ↦ ?_⟩
    have hle := lehmerRank_le_of_dvd hp.one_lt.le hcop hj1 hdj
    omega

variable (ζ η) in
/-- Equivalence between intrinsic prime divisors and non-primitive prime divisors of $\phi_n$
for any Lehmer pair and $n \ge 3$. -/
theorem isIntrinsicDivisor_iff_not_primitiveDivisor [IsLehmerPair ζ η c₁ c₂]
    {n p : ℕ} (hn : 3 ≤ n) :
    IsIntrinsicDivisor c₁ c₂ n p ↔
      p.Prime ∧ (p : ℤ) ∣ lehmerCyclotomicInt c₁ c₂ n ∧
        ¬ (p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ n ∧ ¬ (p : ℤ) ∣ c₁ * (c₁ - 4 * c₂) ∧
          ∀ j : ℕ, 1 ≤ j → j < n → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ j) := by
  rw [isIntrinsicDivisor_iff, isPrimitiveDivisor_iff_dvd_cyclotomic_not_dvd ζ η hn]
  tauto

variable (ζ η) in
/-- Congruence law for primitive prime divisors: for any Lehmer pair and $n \ge 5$, every
primitive prime divisor $p$ of $\widetilde{u}_n(c_1, c_2)$ is odd and satisfies
$n \mid p - 1$ or $n \mid p + 1$. -/
theorem dvd_sub_one_or_add_one_of_primitiveDivisor [IsLehmerPair ζ η c₁ c₂]
    {n p : ℕ} (hn : 5 ≤ n)
    (hp : p.Prime) (hdvd : (p : ℤ) ∣ lehmerSeqInt c₁ c₂ n)
    (hndvd_prod : ¬ (p : ℤ) ∣ c₁ * (c₁ - 4 * c₂))
    (hmin : ∀ j : ℕ, 1 ≤ j → j < n → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ j) :
    p ≠ 2 ∧ (n ∣ p - 1 ∨ n ∣ p + 1) := by
  have hcop : Nat.Coprime p c₂.natAbs :=
    (IsLehmerPair.coprime_lehmerSeqInt_c2 ζ η (c₁ := c₁) (c₂ := c₂)
      (by omega : 1 ≤ n)).coprime_dvd_left
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd))
  have hrank : lehmerRank c₁ c₂ p = n := by
    have hle := lehmerRank_le_of_dvd hp.one_lt.le hcop (by omega : 1 ≤ n) hdvd
    have hpos := lehmerRank_pos c₁ hp.one_lt.le hcop
    by_contra hne
    exact hmin (lehmerRank c₁ c₂ p) hpos (lt_of_le_of_ne hle hne)
      (dvd_lehmerSeqInt_lehmerRank c₁ hp.one_lt.le hcop)
  have hp_odd : p ≠ 2 := by
    rintro rfl
    have h2le4 := IsLehmerPair.lehmerRank_two_le_four ζ η (c₁ := c₁) hcop
    omega
  refine ⟨hp_odd, ?_⟩
  have hnc1 : ¬ (p : ℤ) ∣ c₁ := fun h ↦ hndvd_prod (dvd_mul_of_dvd_left h _)
  have hndisc : ¬ (p : ℤ) ∣ c₁ - 4 * c₂ := fun h ↦ hndvd_prod (dvd_mul_of_dvd_right h _)
  rw [← hrank]
  exact IsLehmerPair.lehmerRank_dvd_sub_one_or_add_one ζ η hp hp_odd hcop hndisc hnc1

variable (ζ η) in
/-- Non-triviality characterization of `cyclotomicPrimitiveFactor`: for any Lehmer pair and
$n \ge 3$, $1 < \Phi_n^{\mathrm{prim}}$ if and only if $\widetilde{u}_n(c_1, c_2)$ admits a
primitive prime divisor. -/
theorem one_lt_cyclotomicPrimitiveFactor_iff_exists_primitiveDivisor [IsLehmerPair ζ η c₁ c₂]
    {n : ℕ} (hn : 3 ≤ n) :
    1 < cyclotomicPrimitiveFactor c₁ c₂ n ↔
      ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ n ∧ ¬ (p : ℤ) ∣ c₁ * (c₁ - 4 * c₂) ∧
        ∀ j : ℕ, 1 ≤ j → j < n → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ j := by
  constructor
  · intro hgt
    obtain ⟨p, hp, hpd⟩ :=
      Nat.exists_prime_and_dvd (by omega : cyclotomicPrimitiveFactor c₁ c₂ n ≠ 1)
    have hfp : 0 < (cyclotomicPrimitiveFactor c₁ c₂ n).factorization p :=
      hp.factorization_pos_of_dvd (Nat.ne_of_gt (cyclotomicPrimitiveFactor_pos c₁ c₂ n)) hpd
    rw [factorization_cyclotomicPrimitiveFactor ζ η n hp] at hfp
    have hnpn : ¬ p ∣ n := fun hpn ↦ by simp [hpn] at hfp
    simp only [hnpn, not_false_eq_true, ↓reduceIte] at hfp
    exact ⟨p, (isPrimitiveDivisor_iff_dvd_cyclotomic_not_dvd ζ η hn).mpr
      ⟨hp, dvd_of_one_le_padicValInt hp hfp, hnpn⟩⟩
  · rintro ⟨p, hprim⟩
    obtain ⟨hp, hdvd_phi, hnpn⟩ :=
      (isPrimitiveDivisor_iff_dvd_cyclotomic_not_dvd ζ η hn).mp hprim
    have hval_pos : 0 < padicValInt p (lehmerCyclotomicInt c₁ c₂ n) :=
      one_le_padicValInt_of_dvd hp (IsLehmerPair.lehmerCyclotomicInt_ne_zero ζ η n) hdvd_phi
    have hfp : 0 < (cyclotomicPrimitiveFactor c₁ c₂ n).factorization p := by
      rw [factorization_cyclotomicPrimitiveFactor ζ η n hp]
      simpa [hnpn] using hval_pos
    have hne1 : cyclotomicPrimitiveFactor c₁ c₂ n ≠ 1 := fun h1 ↦ by
      rw [h1, Nat.factorization_one, Finsupp.zero_apply] at hfp; omega
    have hpos := cyclotomicPrimitiveFactor_pos c₁ c₂ n
    omega

variable (ζ η) in
/-- Collapse characterization when $\widetilde{u}_n(c_1, c_2)$ has no primitive prime divisor:
for any Lehmer pair and $n \ge 3$, $|\phi_n| = \Phi_n^{\mathrm{intr}}$ if and only if
$\widetilde{u}_n(c_1, c_2)$ admits no primitive prime divisor. -/
theorem natAbs_lehmerCyclotomicInt_eq_cyclotomicIntrinsicFactor_iff_no_primitiveDivisor
    [IsLehmerPair ζ η c₁ c₂] {n : ℕ} (hn : 3 ≤ n) :
    (lehmerCyclotomicInt c₁ c₂ n).natAbs = cyclotomicIntrinsicFactor c₁ c₂ n ↔
      ¬ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ n ∧ ¬ (p : ℤ) ∣ c₁ * (c₁ - 4 * c₂) ∧
        ∀ j : ℕ, 1 ≤ j → j < n → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ j := by
  rw [← one_lt_cyclotomicPrimitiveFactor_iff_exists_primitiveDivisor ζ η hn,
    natAbs_lehmerCyclotomicInt_eq_mul_cyclotomicPrimitiveFactor ζ η n]
  have hi : 0 < cyclotomicIntrinsicFactor c₁ c₂ n := cyclotomicIntrinsicFactor_pos c₁ c₂ n
  have hp : 1 ≤ cyclotomicPrimitiveFactor c₁ c₂ n := cyclotomicPrimitiveFactor_pos c₁ c₂ n
  constructor
  · intro heq
    have h1 : cyclotomicPrimitiveFactor c₁ c₂ n = 1 :=
      Nat.eq_of_mul_eq_mul_left hi (by simpa using heq)
    omega
  · intro hnot
    have h1 : cyclotomicPrimitiveFactor c₁ c₂ n = 1 := by omega
    rw [h1, mul_one]

end IntrinsicFactorization

section CarmichaelWardValuations

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

private lemma int_prime_dvd_of_dvd_pow {p : ℕ} (hp : p.Prime) {a : ℤ} {n : ℕ}
    (h : (p : ℤ) ∣ a ^ n) : (p : ℤ) ∣ a :=
  (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h

private lemma eq_maxPrimeFac_of_dvd_of_forall_le {m p : ℕ} (hm : 1 < m) (hp : p.Prime)
    (hdvd : p ∣ m) (hle : ∀ q : ℕ, q.Prime → q ∣ m → q ≤ p) :
    p = m.maxPrimeFac :=
  le_antisymm (Nat.le_maxPrimeFac (by omega) hp hdvd) ((Nat.maxPrimeFac_le_iff hm).mpr hle)

private lemma maxPrimeFac_two_pow_eq_two {k : ℕ} (hk : 1 ≤ k) : (2 ^ k).maxPrimeFac = 2 := by
  symm
  have hlt : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  refine eq_maxPrimeFac_of_dvd_of_forall_le hlt Nat.prime_two (dvd_pow_self 2 (by omega)) ?_
  exact fun q hq hq2 ↦ Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow hq2)

private lemma maxPrimeFac_three_eq_three : (3 : ℕ).maxPrimeFac = 3 := by
  symm
  exact eq_maxPrimeFac_of_dvd_of_forall_le (by decide) Nat.prime_three dvd_rfl fun _ _ h ↦
    Nat.le_of_dvd (by decide) h

private lemma not_dvd_both_c1_and_disc {p : ℕ} {c₁ c₂ : ℤ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hcop : Nat.Coprime p c₂.natAbs) (hc₁ : (p : ℤ) ∣ c₁) (hdisc : (p : ℤ) ∣ c₁ - 4 * c₂) :
    False := by
  have hpc₂ : ¬ (p : ℤ) ∣ c₂ := fun h ↦
    hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)))
  have h4c₂ : (p : ℤ) ∣ 4 * c₂ := by have h := dvd_sub hc₁ hdisc; rwa [sub_sub_cancel] at h
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h4c₂ with hp4 | hpc₂'
  · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (n := 2)
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hp4))
    exact hp_odd (((Nat.dvd_prime Nat.prime_two).mp hp2).resolve_left hp.ne_one)
  · exact hpc₂ hpc₂'

variable (ζ η) in
/-- Ward's entry valuation theorem for discriminant primes $p \ge 5$: for any Lehmer pair
$(\zeta, \eta, c_1, c_2)$ and prime $p \ge 5$ with $\gcd(p, |c_2|) = 1$ and
$(p : \mathbb{Z}) \mid c_1 - 4 c_2$, we have $\varrho(p) = p$ and
$\kappa(p) = \nu_p(\phi_p) = 1$. -/
theorem lehmerEntryVal_eq_one_of_dvd_disc [IsLehmerPair ζ η c₁ c₂]
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hcop : Nat.Coprime p c₂.natAbs)
    (hdisc : (p : ℤ) ∣ c₁ - 4 * c₂) :
    lehmerRank c₁ c₂ p = p ∧ lehmerEntryVal c₁ c₂ p = 1 ∧
      padicValInt p (lehmerCyclotomicInt c₁ c₂ p) = 1 := by
  have hp_odd : p ≠ 2 := by omega
  have hp_int_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hnc₁ : ¬ (p : ℤ) ∣ c₁ := fun hc₁ ↦ not_dvd_both_c1_and_disc hp hp_odd hcop hc₁ hdisc
  have hrank : lehmerRank c₁ c₂ p = p :=
    IsLehmerPair.lehmerRank_eq_self_of_dvd_disc ζ η hp hp_odd hcop hdisc
  have hκ : lehmerEntryVal c₁ c₂ p = 1 := by
    have : Fact p.Prime := ⟨hp⟩
    rw [lehmerEntryVal_def, hrank]
    have hp_dvd_up : (p : ℤ) ∣ lehmerSeqInt c₁ c₂ p := by
      have hd := dvd_lehmerSeqInt_lehmerRank c₁ hp.one_lt.le hcop; rwa [hrank] at hd
    have hge1 := one_le_padicValInt_of_dvd hp
      (IsLehmerPair.lehmerSeqInt_ne_zero ζ η hp.one_lt.le) hp_dvd_up
    have hndvd_sq : ¬ (p : ℤ) ^ 2 ∣ lehmerSeqInt c₁ c₂ p := by
      intro hpsq
      set s : ℕ := (p - 1) / 2
      have hp_eq : 2 * s + 1 = p := by obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp_odd; omega
      have hs_ge2 : 2 ≤ s := by omega
      have hbin := IsLehmerPair.two_pow_mul_lehmerSeqInt_mul_odd_of_odd ζ η
        (c₁ := c₁) (c₂ := c₂) (d := 1) odd_one s
      rw [one_mul, lehmerCompanionInt_one, lehmerSeqInt_one] at hbin
      simp only [one_pow, mul_one] at hbin
      have hpsq_lhs : (p : ℤ) ^ 2 ∣ ∑ j ∈ Finset.range (s + 1),
          ((2 * s + 1).choose (2 * j + 1) : ℤ) * c₁ ^ (s - j) * (c₁ - 4 * c₂) ^ j := by
        rw [← hbin]; exact dvd_mul_of_dvd_right (hp_eq ▸ hpsq) _
      rw [Finset.sum_range_succ'] at hpsq_lhs
      have hpsq_tail : (p : ℤ) ^ 2 ∣ ∑ i ∈ Finset.range s,
          ((2 * s + 1).choose (2 * (i + 1) + 1) : ℤ) * c₁ ^ (s - (i + 1)) *
            (c₁ - 4 * c₂) ^ (i + 1) := by
        refine Finset.dvd_sum fun i hi ↦ ?_
        have hlt : i < s := Finset.mem_range.mp hi
        by_cases his : i + 1 = s
        · exact dvd_mul_of_dvd_right (his ▸ dvd_trans (pow_dvd_pow_of_dvd hdisc 2)
            (pow_dvd_pow _ hs_ge2)) _
        · have h1 : (p : ℤ) ∣ ((2 * s + 1).choose (2 * (i + 1) + 1) : ℤ) :=
            Int.natCast_dvd_natCast.mpr (hp_eq ▸ hp.dvd_choose_self (by omega) (by omega))
          rw [sq]
          exact mul_dvd_mul (dvd_mul_of_dvd_left h1 _) (dvd_pow hdisc (by omega))
      have hpsq_first : (p : ℤ) ^ 2 ∣
          ((2 * s + 1).choose (2 * 0 + 1) : ℤ) * c₁ ^ (s - 0) * (c₁ - 4 * c₂) ^ 0 :=
        (dvd_add_right hpsq_tail).mp hpsq_lhs
      rw [mul_zero, zero_add, Nat.choose_one_right, Nat.sub_zero, pow_zero, mul_one,
        hp_eq, sq (p : ℤ)] at hpsq_first
      exact hnc₁ (int_prime_dvd_of_dvd_pow hp ((mul_dvd_mul_iff_left hp_int_ne).mp hpsq_first))
    have hlt2 : ¬ 2 ≤ padicValInt p (lehmerSeqInt c₁ c₂ p) := fun h ↦
      hndvd_sq (by simpa using (padicValInt_dvd_iff 2 _).mpr (Or.inr h))
    omega
  have hval_phi : padicValInt p (lehmerCyclotomicInt c₁ c₂ p) = 1 := by
    have hv := IsLehmerPair.padicValInt_lehmerCyclotomicInt_lehmerRank (c₁ := c₁) ζ η hp hcop
    rwa [hrank, hκ] at hv
  exact ⟨hrank, hκ, hval_phi⟩

variable (ζ η) in
/-- Ward's entry valuation theorem for $c_1$-primes $p \ge 5$: for any Lehmer pair
$(\zeta, \eta, c_1, c_2)$ and prime $p \ge 5$ with $\gcd(p, |c_2|) = 1$ and $(p : \mathbb{Z}) \mid
c_1$, we have $\varrho(p) = 2 p$ and $\kappa(p) = \nu_p(\phi_{2 p}) = 1$. -/
theorem lehmerEntryVal_eq_one_of_dvd_c1 [IsLehmerPair ζ η c₁ c₂]
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hcop : Nat.Coprime p c₂.natAbs)
    (hc₁ : (p : ℤ) ∣ c₁) :
    lehmerRank c₁ c₂ p = 2 * p ∧ lehmerEntryVal c₁ c₂ p = 1 ∧
      padicValInt p (lehmerCyclotomicInt c₁ c₂ (2 * p)) = 1 := by
  have hp_odd : p ≠ 2 := by omega
  have hp_int_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hndisc : ¬ (p : ℤ) ∣ c₁ - 4 * c₂ := fun hdisc ↦
    not_dvd_both_c1_and_disc hp hp_odd hcop hc₁ hdisc
  have hrank : lehmerRank c₁ c₂ p = 2 * p :=
    IsLehmerPair.lehmerRank_eq_two_mul_of_not_dvd_disc_of_dvd_c1 ζ η hp hp_odd hcop hndisc hc₁
  have hκ : lehmerEntryVal c₁ c₂ p = 1 := by
    have : Fact p.Prime := ⟨hp⟩
    rw [lehmerEntryVal_def, hrank]
    have hp_dvd_u2p : (p : ℤ) ∣ lehmerSeqInt c₁ c₂ (2 * p) := by
      have hd := dvd_lehmerSeqInt_lehmerRank c₁ hp.one_lt.le hcop; rwa [hrank] at hd
    have hge1 := one_le_padicValInt_of_dvd hp
      (IsLehmerPair.lehmerSeqInt_ne_zero ζ η (by omega)) hp_dvd_u2p
    have hndvd_sq : ¬ (p : ℤ) ^ 2 ∣ lehmerSeqInt c₁ c₂ (2 * p) := by
      intro hpsq
      rw [IsLehmerPair.lehmerSeqInt_two_mul ζ η p] at hpsq
      have hndvd_up : ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ p := fun hup ↦ by
        have hle := lehmerRank_le_of_dvd hp.one_lt.le hcop hp.one_lt.le hup; omega
      have hcop_up : Nat.Coprime (p ^ 2) (lehmerSeqInt c₁ c₂ p).natAbs :=
        (hp.coprime_iff_not_dvd.mpr fun h ↦
          hndvd_up (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))).pow_left 2
      have hpsq_nat : p ^ 2 ∣ (lehmerSeqInt c₁ c₂ p).natAbs *
          (lehmerCompanionInt c₁ c₂ p).natAbs := by
        rw [← Int.natAbs_mul]
        simpa [Int.natAbs_pow] using Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpsq)
      have hpsq_vp : (p : ℤ) ^ 2 ∣ lehmerCompanionInt c₁ c₂ p := by
        simpa using Int.dvd_natAbs.mp
          (Int.natCast_dvd_natCast.mpr (hcop_up.dvd_of_dvd_mul_left hpsq_nat))
      set s : ℕ := (p - 1) / 2
      have hp_eq : 2 * s + 1 = p := by obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp_odd; omega
      have hs_ge2 : 2 ≤ s := by omega
      have hbin := IsLehmerPair.two_pow_mul_lehmerCompanionInt_odd ζ η (c₁ := c₁) (c₂ := c₂) s
      have hpsq_lhs : (p : ℤ) ^ 2 ∣ ∑ j ∈ Finset.range (s + 1),
          ((2 * s + 1).choose (2 * j) : ℤ) * c₁ ^ (s - j) * (c₁ - 4 * c₂) ^ j := by
        rw [← hbin]; exact dvd_mul_of_dvd_right (hp_eq ▸ hpsq_vp) _
      rw [Finset.sum_range_succ] at hpsq_lhs
      have hpsq_init : (p : ℤ) ^ 2 ∣ ∑ j ∈ Finset.range s,
          ((2 * s + 1).choose (2 * j) : ℤ) * c₁ ^ (s - j) * (c₁ - 4 * c₂) ^ j := by
        refine Finset.dvd_sum fun j hj ↦ ?_
        have hlt : j < s := Finset.mem_range.mp hj
        rcases Nat.eq_zero_or_pos j with rfl | hj_pos
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
            (dvd_trans (pow_dvd_pow_of_dvd hc₁ 2) (pow_dvd_pow c₁ (by omega : 2 ≤ s - 0))) _) _
        · have h1 : (p : ℤ) ∣ ((2 * s + 1).choose (2 * j) : ℤ) :=
            Int.natCast_dvd_natCast.mpr (hp_eq ▸ hp.dvd_choose_self (by omega) (by omega))
          rw [sq]
          exact dvd_mul_of_dvd_left (mul_dvd_mul h1 (dvd_pow hc₁ (by omega))) _
      have hpsq_last : (p : ℤ) ^ 2 ∣
          ((2 * s + 1).choose (2 * s) : ℤ) * c₁ ^ (s - s) * (c₁ - 4 * c₂) ^ s :=
        (dvd_add_right hpsq_init).mp hpsq_lhs
      have hchoose : (2 * s + 1).choose (2 * s) = p := by
        rw [← Nat.choose_symm (by omega : 2 * s ≤ 2 * s + 1),
          show 2 * s + 1 - 2 * s = 1 by omega, Nat.choose_one_right, hp_eq]
      rw [hchoose, Nat.sub_self, pow_zero, mul_one, sq] at hpsq_last
      exact hndisc (int_prime_dvd_of_dvd_pow hp ((mul_dvd_mul_iff_left hp_int_ne).mp hpsq_last))
    have hlt2 : ¬ 2 ≤ padicValInt p (lehmerSeqInt c₁ c₂ (2 * p)) := fun h ↦
      hndvd_sq (by simpa using (padicValInt_dvd_iff 2 _).mpr (Or.inr h))
    omega
  have hval_phi : padicValInt p (lehmerCyclotomicInt c₁ c₂ (2 * p)) = 1 := by
    have hv := IsLehmerPair.padicValInt_lehmerCyclotomicInt_lehmerRank (c₁ := c₁) ζ η hp hcop
    rwa [hrank, hκ] at hv
  exact ⟨hrank, hκ, hval_phi⟩

variable (ζ η) in
/-- Exact intrinsic $p$-adic valuation for primes $p \ge 5$: for any Lehmer pair and $n \ge 1$
with $p \mid n$, $\nu_p(\phi_n) \le 1$; moreover, if $(p : \mathbb{Z}) \mid \phi_n$, then
$\nu_p(\phi_n) = 1$, $p = P^+(n)$, and $p = P^+(n / \gcd(n, 3))$. -/
theorem padicValInt_lehmerCyclotomicInt_le_one_of_prime_ge_five_dvd [IsLehmerPair ζ η c₁ c₂]
    {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hp5 : 5 ≤ p) (hpn : p ∣ n) :
    padicValInt p (lehmerCyclotomicInt c₁ c₂ n) ≤ 1 ∧
      ((p : ℤ) ∣ lehmerCyclotomicInt c₁ c₂ n →
        padicValInt p (lehmerCyclotomicInt c₁ c₂ n) = 1 ∧
          p = n.maxPrimeFac ∧ p = (n / Nat.gcd n 3).maxPrimeFac) := by
  have hmain : (p : ℤ) ∣ lehmerCyclotomicInt c₁ c₂ n →
      padicValInt p (lehmerCyclotomicInt c₁ c₂ n) = 1 ∧
        p = n.maxPrimeFac ∧ p = (n / Nat.gcd n 3).maxPrimeFac := by
    intro hdvd_phi
    have hp_odd : p ≠ 2 := by omega
    obtain ⟨hcop, hrdvd⟩ :=
      IsLehmerPair.coprime_and_lehmerRank_dvd_of_prime_dvd_lehmerCyclotomicInt ζ η hp hdvd_phi
    have hval_and_bound : padicValInt p (lehmerCyclotomicInt c₁ c₂ n) = 1 ∧
        ∀ q : ℕ, q.Prime → q ∣ n → q ≤ p := by
      by_cases hreq : lehmerRank c₁ c₂ p = n
      · by_cases hdisc : (p : ℤ) ∣ c₁ - 4 * c₂
        · obtain ⟨hrp, _, hval⟩ := lehmerEntryVal_eq_one_of_dvd_disc ζ η hp hp5 hcop hdisc
          have hn_eq : n = p := by omega
          subst hn_eq
          exact ⟨hval, fun _ _ hqp ↦ Nat.le_of_dvd hp.pos hqp⟩
        · by_cases hc₁ : (p : ℤ) ∣ c₁
          · obtain ⟨hr2p, _, hval⟩ := lehmerEntryVal_eq_one_of_dvd_c1 ζ η hp hp5 hcop hc₁
            have hn_eq : n = 2 * p := by omega
            subst hn_eq
            refine ⟨hval, fun q hq hq2p ↦ ?_⟩
            rcases hq.dvd_mul.mp hq2p with hq2 | hqp
            · exact (Nat.le_of_dvd (by decide) hq2).trans (by omega)
            · exact Nat.le_of_dvd hp.pos hqp
          · exfalso
            have hferm :=
              IsLehmerPair.lehmerRank_dvd_sub_one_or_add_one ζ η hp hp_odd hcop hdisc hc₁
            rw [hreq] at hferm
            rcases hferm with hsub | hadd
            · have hp1 : p ∣ 1 := by
                have := Nat.dvd_sub (dvd_refl p) (dvd_trans hpn hsub)
                rwa [Nat.sub_sub_self hp.one_lt.le] at this
              exact hp.not_dvd_one hp1
            · exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp (dvd_trans hpn hadd))
      · obtain ⟨t, ht_eq⟩ := hrdvd
        have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at ht_eq; omega
        have ht_ne1 : t ≠ 1 := fun h1 ↦ by subst h1; omega
        have hval_pos := one_le_padicValInt_of_dvd hp
          (IsLehmerPair.lehmerCyclotomicInt_ne_zero ζ η n) hdvd_phi
        have hv := IsLehmerPair.padicValInt_lehmerCyclotomicInt_lehmerRank_mul
          (c₁ := c₁) ζ η hp hp_odd hcop ht_pos
        rw [← ht_eq] at hv; simp only [ht_ne1, ↓reduceIte] at hv
        by_cases hpow : ∃ e : ℕ, 1 ≤ e ∧ t = p ^ e
        · simp only [hpow, ↓reduceIte] at hv
          obtain ⟨e, he, rfl⟩ := hpow
          refine ⟨hv, fun q hq hqn ↦ ?_⟩
          rw [ht_eq] at hqn
          rcases hq.dvd_mul.mp hqn with hqr | hqp
          · exact IsLehmerPair.prime_le_of_dvd_lehmerRank ζ η hp hp_odd hcop hq hqr
          · exact Nat.le_of_dvd hp.pos (hq.dvd_of_dvd_pow hqp)
        · simp only [hpow, ↓reduceIte] at hv; omega
    obtain ⟨hval, hbound⟩ := hval_and_bound
    have hcop_pgcd : Nat.Coprime p (Nat.gcd n 3) :=
      (hp.coprime_iff_not_dvd.mpr fun h3 ↦ by
        have := Nat.le_of_dvd (by decide) h3; omega).coprime_dvd_right (Nat.gcd_dvd_right n 3)
    have hp_dvd_div : p ∣ n / Nat.gcd n 3 :=
      hcop_pgcd.dvd_of_dvd_mul_right ((Nat.div_mul_cancel (Nat.gcd_dvd_left n 3)).symm ▸ hpn)
    have hdiv_gt1 : 1 < n / Nat.gcd n 3 := by
      have hpos : 0 < n / Nat.gcd n 3 := Nat.div_pos
        (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left n 3)) (Nat.gcd_pos_of_pos_right n (by decide))
      have hle := Nat.le_of_dvd hpos hp_dvd_div; omega
    refine ⟨hval, eq_maxPrimeFac_of_dvd_of_forall_le
      (lt_of_lt_of_le (by omega : 1 < p) (Nat.le_of_dvd (by omega) hpn)) hp hpn hbound,
      eq_maxPrimeFac_of_dvd_of_forall_le hdiv_gt1 hp hp_dvd_div fun q hq hqd ↦
        hbound q hq (dvd_trans hqd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n 3)))⟩
  refine ⟨?_, hmain⟩
  by_cases hdvd : (p : ℤ) ∣ lehmerCyclotomicInt c₁ c₂ n
  · exact le_of_eq (hmain hdvd).1
  · rw [padicValInt.eq_zero_of_not_dvd (by simpa using hdvd)]; exact Nat.zero_le 1

variable (ζ η) in
/-- Exact intrinsic $3$-adic valuation for $n \ge 5$, $n \ne 6$, $3 \mid n$: $\nu_3(\phi_n) \le 1$,
and if $(3 : \mathbb{Z}) \mid \phi_n$ then $\nu_3(\phi_n) = 1$, $n = \varrho(3) \cdot 3^e$ for some
$e \ge 1$, and (when $n \ne 12$) $3 = P^+(n / \gcd(n, 3))$. -/
theorem padicValInt_three_lehmerCyclotomicInt_le_one [IsLehmerPair ζ η c₁ c₂]
    {n : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≠ 6) (h3n : 3 ∣ n) :
    padicValInt 3 (lehmerCyclotomicInt c₁ c₂ n) ≤ 1 ∧
      ((3 : ℤ) ∣ lehmerCyclotomicInt c₁ c₂ n →
        padicValInt 3 (lehmerCyclotomicInt c₁ c₂ n) = 1 ∧
          (∃ e : ℕ, 1 ≤ e ∧ n = lehmerRank c₁ c₂ 3 * 3 ^ e) ∧
          (n ≠ 12 → 3 = (n / Nat.gcd n 3).maxPrimeFac)) := by
  have hn9 : 9 ≤ n := by obtain ⟨k, rfl⟩ := h3n; omega
  have hmain : (3 : ℤ) ∣ lehmerCyclotomicInt c₁ c₂ n →
      padicValInt 3 (lehmerCyclotomicInt c₁ c₂ n) = 1 ∧
        (∃ e : ℕ, 1 ≤ e ∧ n = lehmerRank c₁ c₂ 3 * 3 ^ e) ∧
        (n ≠ 12 → 3 = (n / Nat.gcd n 3).maxPrimeFac) := by
    intro hdvd3
    obtain ⟨hcop, hrdvd⟩ :=
      IsLehmerPair.coprime_and_lehmerRank_dvd_of_prime_dvd_lehmerCyclotomicInt
        ζ η Nat.prime_three hdvd3
    have hr3_le6 : lehmerRank c₁ c₂ 3 ≤ 6 := by
      rcases IsLehmerPair.lehmerRank_odd_prime_cases (c₁ := c₁) ζ η Nat.prime_three (by decide)
        hcop with h | h | h | h
      · omega
      · omega
      · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
      · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
    have hr3_ne : lehmerRank c₁ c₂ 3 ≠ n := by omega
    obtain ⟨t, ht_eq⟩ := hrdvd
    have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at ht_eq; omega
    have ht_ne1 : t ≠ 1 := fun h1 ↦ by subst h1; omega
    have hval_pos := one_le_padicValInt_of_dvd Nat.prime_three
      (IsLehmerPair.lehmerCyclotomicInt_ne_zero ζ η n) hdvd3
    have hv := IsLehmerPair.padicValInt_lehmerCyclotomicInt_lehmerRank_mul
      (c₁ := c₁) ζ η Nat.prime_three (by decide) hcop ht_pos
    rw [← ht_eq] at hv; simp only [ht_ne1, ↓reduceIte] at hv
    by_cases hpow : ∃ e : ℕ, 1 ≤ e ∧ t = 3 ^ e
    · simp only [hpow, ↓reduceIte] at hv
      obtain ⟨e, he, rfl⟩ := hpow
      refine ⟨hv, ⟨e, he, ht_eq⟩, fun hn12 ↦ ?_⟩
      by_cases hn13 : 13 ≤ n
      · exact (IsLehmerPair.prime_eq_maxPrimeFac_and_padicValInt_eq_one_of_dvd_lehmerCyclotomicInt
          ζ η hn13 Nat.prime_three hdvd3 hr3_ne).1
      · have hn9_eq : n = 9 := by obtain ⟨k, rfl⟩ := h3n; omega
        subst hn9_eq
        rw [show 9 / Nat.gcd 9 3 = 3 by decide, maxPrimeFac_three_eq_three]
    · simp only [hpow, ↓reduceIte] at hv; omega
  refine ⟨?_, hmain⟩
  by_cases hdvd : (3 : ℤ) ∣ lehmerCyclotomicInt c₁ c₂ n
  · exact le_of_eq (hmain hdvd).1
  · rw [padicValInt.eq_zero_of_not_dvd (by simpa using hdvd)]; exact Nat.zero_le 1

variable (ζ η) in
/-- Exact intrinsic $2$-adic valuation for $n \ge 5$, $n \ne 6$, $2 \mid n$: $\nu_2(\phi_n) \le 1$,
and if $(2 : \mathbb{Z}) \mid \phi_n$ then $\nu_2(\phi_n) = 1$ and $2 = P^+(n / \gcd(n, 3))$. -/
theorem padicValInt_two_lehmerCyclotomicInt_le_one [IsLehmerPair ζ η c₁ c₂]
    {n : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≠ 6) (h2n : 2 ∣ n) :
    padicValInt 2 (lehmerCyclotomicInt c₁ c₂ n) ≤ 1 ∧
      ((2 : ℤ) ∣ lehmerCyclotomicInt c₁ c₂ n →
        padicValInt 2 (lehmerCyclotomicInt c₁ c₂ n) = 1 ∧ 2 = (n / Nat.gcd n 3).maxPrimeFac) := by
  have hmain : (2 : ℤ) ∣ lehmerCyclotomicInt c₁ c₂ n →
      padicValInt 2 (lehmerCyclotomicInt c₁ c₂ n) = 1 ∧ 2 = (n / Nat.gcd n 3).maxPrimeFac := by
    intro hdvd2
    obtain ⟨hcop, hrdvd⟩ :=
      IsLehmerPair.coprime_and_lehmerRank_dvd_of_prime_dvd_lehmerCyclotomicInt
        ζ η Nat.prime_two hdvd2
    have hr2_le4 := IsLehmerPair.lehmerRank_two_le_four ζ η (c₁ := c₁) hcop
    by_cases hn13 : 13 ≤ n
    · obtain ⟨hmax, hval⟩ :=
        IsLehmerPair.prime_eq_maxPrimeFac_and_padicValInt_eq_one_of_dvd_lehmerCyclotomicInt
          ζ η hn13 Nat.prime_two hdvd2 (by omega)
      exact ⟨hval, hmax⟩
    · have hcases : n = 8 ∨ n = 10 ∨ n = 12 := by obtain ⟨k, rfl⟩ := h2n; omega
      rcases hcases with rfl | rfl | rfl
      · have h2c₁ : (2 : ℤ) ∣ c₁ := by
          by_contra hnc1
          have hr2 := (IsLehmerPair.lehmerRank_two_and_four_of_not_two_dvd_c1 ζ η hcop hnc1).1
          rw [hr2] at hrdvd; exact absurd hrdvd (by decide)
        have h2nc₂ : ¬ (2 : ℤ) ∣ c₂ := fun h ↦
          Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl
            (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)))
        have hndvd4 : ¬ (4 : ℤ) ∣ lehmerCyclotomicInt c₁ c₂ 8 := by
          rw [lehmerCyclotomicInt_eight ζ η]
          obtain ⟨k, hk⟩ := h2c₁
          have hc2_odd : c₂ % 2 = 1 :=
            (Int.emod_two_eq_zero_or_one c₂).resolve_left fun h0 ↦
              h2nc₂ (Int.dvd_of_emod_eq_zero h0)
          intro ⟨m, hm⟩
          have hmod : ((c₁ - 2 * c₂) ^ 2 - 2 * c₂ ^ 2) % 4 = 0 := by omega
          have hrew : (c₁ - 2 * c₂) ^ 2 - 2 * c₂ ^ 2 = 4 * (k - c₂) ^ 2 - 2 * c₂ ^ 2 := by
            rw [hk]; ring
          have hc2_sq : c₂ ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hc2_odd]; decide
          omega
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have hge1 := one_le_padicValInt_of_dvd Nat.prime_two
          (IsLehmerPair.lehmerCyclotomicInt_ne_zero ζ η 8) hdvd2
        have hlt2 : ¬ 2 ≤ padicValInt 2 (lehmerCyclotomicInt c₁ c₂ 8) := fun h ↦
          hndvd4 (by simpa using (padicValInt_dvd_iff 2 _).mpr (Or.inr h))
        refine ⟨by omega, ?_⟩
        rw [show 8 / Nat.gcd 8 3 = 2 ^ 3 by decide, maxPrimeFac_two_pow_eq_two (by decide)]
      · exfalso
        rcases IsLehmerPair.lehmerRank_two_eq_three_or_four ζ η (c₁ := c₁) hcop with hr | hr <;>
          rw [hr] at hrdvd <;> exact absurd hrdvd (by decide)
      · have hr2_eq3 : lehmerRank c₁ c₂ 2 = 3 := by
          rcases IsLehmerPair.lehmerRank_two_eq_three_or_four ζ η (c₁ := c₁) hcop with hr | hr
          · exact hr
          · exfalso
            have hge1 := one_le_padicValInt_of_dvd Nat.prime_two
              (IsLehmerPair.lehmerCyclotomicInt_ne_zero ζ η 12) hdvd2
            have h3_not_pow : ¬ ∃ e : ℕ, 1 ≤ e ∧ 3 = 2 ^ e := by
              rintro ⟨e, he, h3e⟩
              exact absurd (h3e ▸ dvd_pow_self 2 (by omega) : 2 ∣ 3) (by decide)
            have h3_not_pow2 : ¬ ∃ e : ℕ, 2 ≤ e ∧ 3 = 2 ^ e := fun ⟨e, he, h⟩ ↦
              h3_not_pow ⟨e, by omega, h⟩
            rcases IsLehmerPair.lehmerRank_four_eq_or_eq_two_mul (c₁ := c₁) ζ η hcop with hr4 | hr4
            · have hv := IsLehmerPair.padicValInt_two_lehmerCyclotomicInt_lehmerRank_two_mul_of_eq
                (c₁ := c₁) ζ η hcop hr4 (t := 3) (by decide)
              rw [hr, show 4 * 3 = 12 by decide] at hv
              simp only [show (3 : ℕ) ≠ 1 by decide, h3_not_pow, ↓reduceIte] at hv; omega
            · have hv :=
                IsLehmerPair.padicValInt_two_lehmerCyclotomicInt_lehmerRank_two_mul_of_eq_two_mul
                  (c₁ := c₁) ζ η hcop hr4 (t := 3) (by decide)
              rw [hr, show 4 * 3 = 12 by decide] at hv
              simp only [show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, h3_not_pow2,
                ↓reduceIte] at hv; omega
        have hval1 : padicValInt 2 (lehmerCyclotomicInt c₁ c₂ 12) = 1 := by
          have hpow1 : ∃ e : ℕ, 1 ≤ e ∧ 4 = 2 ^ e := ⟨2, by decide, by decide⟩
          have hpow2 : ∃ e : ℕ, 2 ≤ e ∧ 4 = 2 ^ e := ⟨2, by decide, by decide⟩
          rcases IsLehmerPair.lehmerRank_four_eq_or_eq_two_mul (c₁ := c₁) ζ η hcop with hr4 | hr4
          · have hv := IsLehmerPair.padicValInt_two_lehmerCyclotomicInt_lehmerRank_two_mul_of_eq
              (c₁ := c₁) ζ η hcop hr4 (t := 4) (by decide)
            rw [hr2_eq3, show 3 * 4 = 12 by decide] at hv; simpa [hpow1] using hv
          · have hv :=
              IsLehmerPair.padicValInt_two_lehmerCyclotomicInt_lehmerRank_two_mul_of_eq_two_mul
                (c₁ := c₁) ζ η hcop hr4 (t := 4) (by decide)
            rw [hr2_eq3, show 3 * 4 = 12 by decide] at hv; simpa [hpow2] using hv
        refine ⟨hval1, ?_⟩
        rw [show 12 / Nat.gcd 12 3 = 2 ^ 2 by decide, maxPrimeFac_two_pow_eq_two (by decide)]
  refine ⟨?_, hmain⟩
  by_cases hdvd : (2 : ℤ) ∣ lehmerCyclotomicInt c₁ c₂ n
  · exact le_of_eq (hmain hdvd).1
  · rw [padicValInt.eq_zero_of_not_dvd (by simpa using hdvd)]; exact Nat.zero_le 1

variable (ζ η) in
/-- Uniform intrinsic valuation bound: for any Lehmer pair, every $n \ge 5$ with $n \ne 6$, and
every prime $p \mid n$, $\nu_p(\phi_n) \le 1$. -/
theorem padicValInt_lehmerCyclotomicInt_le_one_of_dvd [IsLehmerPair ζ η c₁ c₂]
    {n p : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≠ 6) (hp : p.Prime) (hpn : p ∣ n) :
    padicValInt p (lehmerCyclotomicInt c₁ c₂ n) ≤ 1 := by
  by_cases hp5 : 5 ≤ p
  · exact (padicValInt_lehmerCyclotomicInt_le_one_of_prime_ge_five_dvd
      ζ η (by omega) hp hp5 hpn).1
  · have hp23 : p = 2 ∨ p = 3 := by
      have := hp.two_le
      have hne4 : p ≠ 4 := fun h ↦ by subst h; exact absurd hp (by decide)
      omega
    rcases hp23 with rfl | rfl
    · exact (padicValInt_two_lehmerCyclotomicInt_le_one ζ η hn5 hn6 hpn).1
    · exact (padicValInt_three_lehmerCyclotomicInt_le_one ζ η hn5 hn6 hpn).1

variable (ζ η) in
/-- Carmichael–Ward–Stewart–BHV unique intrinsic prime theorem: for any Lehmer pair, every
$n \ge 5$ with $n \ne 6$ and $n \ne 12$ (in particular every $n > 12$), and every intrinsic prime
divisor $p$ of $\phi_n$, we have $p = P^+(n / \gcd(n, 3))$ and $\nu_p(\phi_n) = 1$. -/
theorem eq_maxPrimeFac_and_padicValInt_eq_one_of_isIntrinsicDivisor [IsLehmerPair ζ η c₁ c₂]
    {n p : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≠ 6) (hn12 : n ≠ 12)
    (hintr : IsIntrinsicDivisor c₁ c₂ n p) :
    p = (n / Nat.gcd n 3).maxPrimeFac ∧ padicValInt p (lehmerCyclotomicInt c₁ c₂ n) = 1 := by
  obtain ⟨hp, hdvd_phi, hpn⟩ := (isIntrinsicDivisor_iff).mp hintr
  by_cases hp5 : 5 ≤ p
  · obtain ⟨hval, _, hmax⟩ :=
      (padicValInt_lehmerCyclotomicInt_le_one_of_prime_ge_five_dvd ζ η (by omega) hp hp5 hpn).2
        hdvd_phi
    exact ⟨hmax, hval⟩
  · have hp23 : p = 2 ∨ p = 3 := by
      have := hp.two_le
      have hne4 : p ≠ 4 := fun h ↦ by subst h; exact absurd hp (by decide)
      omega
    rcases hp23 with rfl | rfl
    · obtain ⟨hval, hmax⟩ :=
        (padicValInt_two_lehmerCyclotomicInt_le_one ζ η hn5 hn6 hpn).2 hdvd_phi
      exact ⟨hmax, hval⟩
    · obtain ⟨hval, _, hmax⟩ :=
        (padicValInt_three_lehmerCyclotomicInt_le_one ζ η hn5 hn6 hpn).2 hdvd_phi
      exact ⟨hmax hn12, hval⟩

private lemma two_le_div_gcd_three {n : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≠ 6) :
    2 ≤ n / Nat.gcd n 3 := by
  rcases (Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_right n 3) with h1 | h3
  · rw [h1, Nat.div_one]; omega
  · have h3n : 3 ∣ n := h3 ▸ Nat.gcd_dvd_left n 3
    rw [h3]; obtain ⟨k, rfl⟩ := h3n; omega

variable (ζ η) in
/-- Divisibility bound on `cyclotomicIntrinsicFactor`: for any Lehmer pair and every $n \ge 5$
with $n \ne 6$ and $n \ne 12$ (in particular every $n > 12$),
$\Phi_n^{\mathrm{intr}} \mid P^+(n / \gcd(n, 3))$. -/
theorem cyclotomicIntrinsicFactor_dvd_maxPrimeFac [IsLehmerPair ζ η c₁ c₂]
    {n : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≠ 6) (hn12 : n ≠ 12) :
    cyclotomicIntrinsicFactor c₁ c₂ n ∣ (n / Nat.gcd n 3).maxPrimeFac := by
  have hdiv_ge2 : 2 ≤ n / Nat.gcd n 3 := two_le_div_gcd_three hn5 hn6
  have hq_prime : (n / Nat.gcd n 3).maxPrimeFac.Prime :=
    Nat.prime_maxPrimeFac_of_one_lt (by omega)
  have hne_i : cyclotomicIntrinsicFactor c₁ c₂ n ≠ 0 :=
    Nat.ne_of_gt (cyclotomicIntrinsicFactor_pos c₁ c₂ n)
  rw [← Nat.factorization_prime_le_iff_dvd hne_i hq_prime.ne_zero]
  intro p hp
  rw [factorization_cyclotomicIntrinsicFactor ζ η n hp]
  by_cases hpn : p ∣ n
  · simp only [hpn, ↓reduceIte]
    by_cases hdvd : (p : ℤ) ∣ lehmerCyclotomicInt c₁ c₂ n
    · obtain ⟨hmax, hval⟩ := eq_maxPrimeFac_and_padicValInt_eq_one_of_isIntrinsicDivisor
        ζ η hn5 hn6 hn12 ⟨hp, hdvd, hpn⟩
      rw [hval, ← hmax, hp.factorization_self]
    · rw [padicValInt.eq_zero_of_not_dvd (by simpa using hdvd)]; exact Nat.zero_le _
  · simp [hpn]

variable (ζ η) in
/-- Dichotomy for `cyclotomicIntrinsicFactor`: for any Lehmer pair and every $n \ge 5$ with
$n \ne 6$ and $n \ne 12$, either $\Phi_n^{\mathrm{intr}} = 1$ or
$\Phi_n^{\mathrm{intr}} = P^+(n / \gcd(n, 3))$. -/
theorem cyclotomicIntrinsicFactor_eq_one_or_maxPrimeFac [IsLehmerPair ζ η c₁ c₂]
    {n : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≠ 6) (hn12 : n ≠ 12) :
    cyclotomicIntrinsicFactor c₁ c₂ n = 1 ∨
      cyclotomicIntrinsicFactor c₁ c₂ n = (n / Nat.gcd n 3).maxPrimeFac :=
  (Nat.dvd_prime (Nat.prime_maxPrimeFac_of_one_lt (by have := two_le_div_gcd_three hn5 hn6; omega))
    ).mp (cyclotomicIntrinsicFactor_dvd_maxPrimeFac ζ η hn5 hn6 hn12)

variable (ζ η) in
/-- At $n = 12$, $\Phi_{12}^{\mathrm{intr}} \mid 6$ for any Lehmer pair. -/
theorem cyclotomicIntrinsicFactor_twelve_dvd_six [IsLehmerPair ζ η c₁ c₂] :
    cyclotomicIntrinsicFactor c₁ c₂ 12 ∣ 6 := by
  have hne_i : cyclotomicIntrinsicFactor c₁ c₂ 12 ≠ 0 :=
    Nat.ne_of_gt (cyclotomicIntrinsicFactor_pos c₁ c₂ 12)
  rw [← Nat.factorization_prime_le_iff_dvd hne_i (by decide)]
  intro p hp
  rw [factorization_cyclotomicIntrinsicFactor ζ η 12 hp]
  by_cases hp12 : p ∣ 12
  · simp only [hp12, ↓reduceIte]
    have hle1 : padicValInt p (lehmerCyclotomicInt c₁ c₂ 12) ≤ 1 :=
      padicValInt_lehmerCyclotomicInt_le_one_of_dvd ζ η (by decide) (by decide) hp hp12
    have hp6 : p ∣ 6 := by
      have hle12 : p ≤ 12 := Nat.le_of_dvd (by decide) hp12
      interval_cases p <;>
        first | decide | exact absurd hp (by decide) | exact absurd hp12 (by decide)
    exact hle1.trans (hp.factorization_pos_of_dvd (by decide) hp6)
  · simp [hp12]

variable (ζ η) in
/-- Uniform divisibility $\Phi_n^{\mathrm{intr}} \mid n$ for any Lehmer pair and all $n \ge 5$
with $n \ne 6$. -/
theorem cyclotomicIntrinsicFactor_dvd_self [IsLehmerPair ζ η c₁ c₂]
    {n : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≠ 6) :
    cyclotomicIntrinsicFactor c₁ c₂ n ∣ n := by
  by_cases hn12 : n = 12
  · subst hn12; exact dvd_trans (cyclotomicIntrinsicFactor_twelve_dvd_six ζ η) (by decide)
  · exact dvd_trans (cyclotomicIntrinsicFactor_dvd_maxPrimeFac ζ η hn5 hn6 hn12)
      (dvd_trans (Nat.maxPrimeFac_dvd) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n 3)))

variable (ζ η) in
/-- Uniform upper bound $\Phi_n^{\mathrm{intr}} \le n$ for any Lehmer pair and all $n \ge 5$
with $n \ne 6$. -/
theorem cyclotomicIntrinsicFactor_le [IsLehmerPair ζ η c₁ c₂]
    {n : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≠ 6) :
    cyclotomicIntrinsicFactor c₁ c₂ n ≤ n :=
  Nat.le_of_dvd (by omega) (cyclotomicIntrinsicFactor_dvd_self ζ η hn5 hn6)

end CarmichaelWardValuations

section PrimitiveDivisorInequality

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

variable (ζ η) in
/-- Sharp primitive-divisor divisibility (Bilu–Hanrot–Voutier 2001, Section 2): for any Lehmer
pair and $n \ge 5$ with $n \ne 6$ and $n \ne 12$ (in particular $n > 12$), if
$\widetilde{u}_n(c_1, c_2)$ admits no primitive prime divisor, then
$|\phi_n| \mid P^+(n / \gcd(n, 3))$. -/
theorem natAbs_lehmerCyclotomicInt_dvd_maxPrimeFac_of_no_primitiveDivisor
    [IsLehmerPair ζ η c₁ c₂] {n : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≠ 6) (hn12 : n ≠ 12)
    (hno : ¬ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ n ∧
      ¬ (p : ℤ) ∣ c₁ * (c₁ - 4 * c₂) ∧
      ∀ j : ℕ, 1 ≤ j → j < n → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ j) :
    (lehmerCyclotomicInt c₁ c₂ n).natAbs ∣ (n / Nat.gcd n 3).maxPrimeFac := by
  rw [(natAbs_lehmerCyclotomicInt_eq_cyclotomicIntrinsicFactor_iff_no_primitiveDivisor
    ζ η (by omega)).mpr hno]
  exact cyclotomicIntrinsicFactor_dvd_maxPrimeFac ζ η hn5 hn6 hn12

variable (ζ η) in
/-- Dichotomy for $|\phi_n|$ when $\widetilde{u}_n(c_1, c_2)$ has no primitive prime divisor:
for any Lehmer pair and $n \ge 5$ with $n \ne 6$ and $n \ne 12$, $|\phi_n| = 1$ or
$|\phi_n| = P^+(n / \gcd(n, 3))$. -/
theorem natAbs_lehmerCyclotomicInt_eq_one_or_maxPrimeFac_of_no_primitiveDivisor
    [IsLehmerPair ζ η c₁ c₂] {n : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≠ 6) (hn12 : n ≠ 12)
    (hno : ¬ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ n ∧
      ¬ (p : ℤ) ∣ c₁ * (c₁ - 4 * c₂) ∧
      ∀ j : ℕ, 1 ≤ j → j < n → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ j) :
    (lehmerCyclotomicInt c₁ c₂ n).natAbs = 1 ∨
      (lehmerCyclotomicInt c₁ c₂ n).natAbs = (n / Nat.gcd n 3).maxPrimeFac := by
  rw [(natAbs_lehmerCyclotomicInt_eq_cyclotomicIntrinsicFactor_iff_no_primitiveDivisor
    ζ η (by omega)).mpr hno]
  exact cyclotomicIntrinsicFactor_eq_one_or_maxPrimeFac ζ η hn5 hn6 hn12

variable (ζ η) in
/-- At $n = 12$, if $\widetilde{u}_{12}(c_1, c_2)$ admits no primitive prime divisor, then
$|\phi_{12}| \mid 6$. -/
theorem natAbs_lehmerCyclotomicInt_twelve_dvd_six_of_no_primitiveDivisor
    [IsLehmerPair ζ η c₁ c₂]
    (hno : ¬ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ 12 ∧
      ¬ (p : ℤ) ∣ c₁ * (c₁ - 4 * c₂) ∧
      ∀ j : ℕ, 1 ≤ j → j < 12 → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ j) :
    (lehmerCyclotomicInt c₁ c₂ 12).natAbs ∣ 6 := by
  rw [(natAbs_lehmerCyclotomicInt_eq_cyclotomicIntrinsicFactor_iff_no_primitiveDivisor
    ζ η (by decide)).mpr hno]
  exact cyclotomicIntrinsicFactor_twelve_dvd_six ζ η

variable (ζ η) in
/-- Uniform divisibility $|\phi_n| \mid n$ when $\widetilde{u}_n(c_1, c_2)$ has no primitive prime
divisor, for any Lehmer pair and all $n \ge 5$ with $n \ne 6$. -/
theorem natAbs_lehmerCyclotomicInt_dvd_of_no_primitiveDivisor
    [IsLehmerPair ζ η c₁ c₂] {n : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≠ 6)
    (hno : ¬ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ n ∧
      ¬ (p : ℤ) ∣ c₁ * (c₁ - 4 * c₂) ∧
      ∀ j : ℕ, 1 ≤ j → j < n → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ j) :
    (lehmerCyclotomicInt c₁ c₂ n).natAbs ∣ n := by
  rw [(natAbs_lehmerCyclotomicInt_eq_cyclotomicIntrinsicFactor_iff_no_primitiveDivisor
    ζ η (by omega)).mpr hno]
  exact cyclotomicIntrinsicFactor_dvd_self ζ η hn5 hn6

variable (ζ η) in
/-- Primitive-divisor inequality $|\phi_n| \le n$ in integer form: for any Lehmer pair and all
$n \ge 5$ with $n \ne 6$, if $\widetilde{u}_n(c_1, c_2)$ has no primitive prime divisor, then
$|\phi_n| \le n$. -/
theorem natAbs_lehmerCyclotomicInt_le_of_no_primitiveDivisor
    [IsLehmerPair ζ η c₁ c₂] {n : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≠ 6)
    (hno : ¬ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ n ∧
      ¬ (p : ℤ) ∣ c₁ * (c₁ - 4 * c₂) ∧
      ∀ j : ℕ, 1 ≤ j → j < n → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ j) :
    (lehmerCyclotomicInt c₁ c₂ n).natAbs ≤ n :=
  Nat.le_of_dvd (by omega)
    (natAbs_lehmerCyclotomicInt_dvd_of_no_primitiveDivisor ζ η hn5 hn6 hno)

/-- Sharp complex-norm primitive-divisor inequality (Bilu–Hanrot–Voutier 2001, Section 2):
for any Lehmer pair and $n \ge 5$ with $n \ne 6$ and $n \ne 12$, if $\widetilde{u}_n(c_1, c_2)$
admits no primitive prime divisor, then
$\|\phi_n(\zeta, \eta)\| \le P^+(n / \gcd(n, 3))$. -/
theorem norm_lehmerCyclotomicComplex_le_maxPrimeFac_of_no_primitiveDivisor
    [IsLehmerPair ζ η c₁ c₂] {n : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≠ 6) (hn12 : n ≠ 12)
    (hno : ¬ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ n ∧
      ¬ (p : ℤ) ∣ c₁ * (c₁ - 4 * c₂) ∧
      ∀ j : ℕ, 1 ≤ j → j < n → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ j) :
    ‖lehmerCyclotomicComplex ζ η n‖ ≤ ((n / Nat.gcd n 3).maxPrimeFac : ℝ) := by
  rw [← IsLehmerPair.cast_lehmerCyclotomicInt ζ η c₁ c₂ (by omega),
    Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact_mod_cast Nat.le_of_dvd
    (Nat.prime_maxPrimeFac_of_one_lt (by have := two_le_div_gcd_three hn5 hn6; omega)).pos
    (natAbs_lehmerCyclotomicInt_dvd_maxPrimeFac_of_no_primitiveDivisor ζ η hn5 hn6 hn12 hno)

/-- Complex-norm primitive-divisor inequality (Bilu–Hanrot–Voutier 2001, Corollary 2.2):
for any Lehmer pair and all $n \ge 5$ with $n \ne 6$, if $\widetilde{u}_n(c_1, c_2)$ admits no
primitive prime divisor, then $\|\phi_n(\zeta, \eta)\| \le n$. -/
theorem norm_lehmerCyclotomicComplex_le_of_no_primitiveDivisor
    [IsLehmerPair ζ η c₁ c₂] {n : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≠ 6)
    (hno : ¬ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ n ∧
      ¬ (p : ℤ) ∣ c₁ * (c₁ - 4 * c₂) ∧
      ∀ j : ℕ, 1 ≤ j → j < n → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ j) :
    ‖lehmerCyclotomicComplex ζ η n‖ ≤ (n : ℝ) := by
  rw [← IsLehmerPair.cast_lehmerCyclotomicInt ζ η c₁ c₂ (by omega),
    Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact_mod_cast natAbs_lehmerCyclotomicInt_le_of_no_primitiveDivisor ζ η hn5 hn6 hno

variable (ζ η) in
/-- Contrapositive primitive-divisor criterion (sharp form): for any Lehmer pair and $n \ge 5$
with $n \ne 6$ and $n \ne 12$, if $P^+(n / \gcd(n, 3)) < |\phi_n|$, then
$\widetilde{u}_n(c_1, c_2)$ admits a primitive prime divisor. -/
theorem exists_primitiveDivisor_of_lt_maxPrimeFac_natAbs
    [IsLehmerPair ζ η c₁ c₂] {n : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≠ 6) (hn12 : n ≠ 12)
    (hlt : (n / Nat.gcd n 3).maxPrimeFac < (lehmerCyclotomicInt c₁ c₂ n).natAbs) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ n ∧ ¬ (p : ℤ) ∣ c₁ * (c₁ - 4 * c₂) ∧
      ∀ j : ℕ, 1 ≤ j → j < n → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ j := by
  by_contra hno
  have hle := Nat.le_of_dvd
    (Nat.prime_maxPrimeFac_of_one_lt (by have := two_le_div_gcd_three hn5 hn6; omega)).pos
    (natAbs_lehmerCyclotomicInt_dvd_maxPrimeFac_of_no_primitiveDivisor ζ η hn5 hn6 hn12 hno)
  omega

variable (ζ η) in
/-- Contrapositive primitive-divisor criterion in integer form: for any Lehmer pair and all
$n \ge 5$ with $n \ne 6$, if $n < |\phi_n|$, then $\widetilde{u}_n(c_1, c_2)$ admits a primitive
prime divisor. -/
theorem exists_primitiveDivisor_of_lt_natAbs_lehmerCyclotomicInt
    [IsLehmerPair ζ η c₁ c₂] {n : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≠ 6)
    (hlt : n < (lehmerCyclotomicInt c₁ c₂ n).natAbs) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ n ∧ ¬ (p : ℤ) ∣ c₁ * (c₁ - 4 * c₂) ∧
      ∀ j : ℕ, 1 ≤ j → j < n → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ j := by
  by_contra hno
  have hle := natAbs_lehmerCyclotomicInt_le_of_no_primitiveDivisor ζ η hn5 hn6 hno
  omega

/-- Contrapositive primitive-divisor criterion in complex-norm form: for any Lehmer pair and all
$n \ge 5$ with $n \ne 6$, if $n < \|\phi_n(\zeta, \eta)\|$, then $\widetilde{u}_n(c_1, c_2)$
admits a primitive prime divisor. -/
theorem exists_primitiveDivisor_of_lt_norm_lehmerCyclotomicComplex
    [IsLehmerPair ζ η c₁ c₂] {n : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≠ 6)
    (hlt : (n : ℝ) < ‖lehmerCyclotomicComplex ζ η n‖) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ n ∧ ¬ (p : ℤ) ∣ c₁ * (c₁ - 4 * c₂) ∧
      ∀ j : ℕ, 1 ≤ j → j < n → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ j := by
  by_contra hno
  exact not_le_of_gt hlt
    (norm_lehmerCyclotomicComplex_le_of_no_primitiveDivisor hn5 hn6 hno)

section LucasPairCorollaries

variable {γ δ : ℂ} {P Q : ℤ}

private lemma isLucasPrimitiveDivisor_iff_lehmer_raw {m ℓ : ℕ} (hm : 3 ≤ m) :
    IsLucasPrimitiveDivisor P Q m ℓ ↔
      ℓ.Prime ∧ (ℓ : ℤ) ∣ lehmerSeqInt (P ^ 2) Q m ∧ ¬ (ℓ : ℤ) ∣ P ^ 2 * (P ^ 2 - 4 * Q) ∧
        ∀ j : ℕ, 1 ≤ j → j < m → ¬ (ℓ : ℤ) ∣ lehmerSeqInt (P ^ 2) Q j := by
  rw [isLucasPrimitiveDivisor_iff]
  constructor
  · rintro ⟨hℓ, hdvd_m, hndisc, hmin⟩
    have hnP : ¬ (ℓ : ℤ) ∣ P := by simpa [lucasSeqInt_two] using hmin 2 (by decide) (by omega)
    have hndvd_prod : ¬ (ℓ : ℤ) ∣ P ^ 2 * (P ^ 2 - 4 * Q) := fun h ↦
      ((Nat.prime_iff_prime_int.mp hℓ).dvd_or_dvd h).elim
        (fun hP2 ↦ hnP (int_prime_dvd_of_dvd_pow hℓ hP2)) hndisc
    have hdvd_um : (ℓ : ℤ) ∣ lehmerSeqInt (P ^ 2) Q m := by
      rcases Nat.even_or_odd m with hev | hodd
      · rw [lucasSeqInt_of_even P Q hev] at hdvd_m
        exact ((Nat.prime_iff_prime_int.mp hℓ).dvd_or_dvd hdvd_m).resolve_left hnP
      · rwa [lucasSeqInt_of_odd P Q hodd] at hdvd_m
    refine ⟨hℓ, hdvd_um, hndvd_prod, fun j hj1 hjm hdj ↦ hmin j hj1 hjm ?_⟩
    rcases Nat.even_or_odd j with hev | hodd
    · rw [lucasSeqInt_of_even P Q hev]; exact dvd_mul_of_dvd_right hdj P
    · rwa [lucasSeqInt_of_odd P Q hodd]
  · rintro ⟨hℓ, hdvd_um, hndvd_prod, hmin⟩
    have hnP : ¬ (ℓ : ℤ) ∣ P := fun h ↦
      hndvd_prod (dvd_mul_of_dvd_left (dvd_pow h two_ne_zero) _)
    have hndisc : ¬ (ℓ : ℤ) ∣ P ^ 2 - 4 * Q := fun h ↦ hndvd_prod (dvd_mul_of_dvd_right h _)
    have hdvd_Lm : (ℓ : ℤ) ∣ lucasSeqInt P Q m := by
      rcases Nat.even_or_odd m with hev | hodd
      · rw [lucasSeqInt_of_even P Q hev]; exact dvd_mul_of_dvd_right hdvd_um P
      · rwa [lucasSeqInt_of_odd P Q hodd]
    refine ⟨hℓ, hdvd_Lm, hndisc, fun j hj1 hjm hdLj ↦ hmin j hj1 hjm ?_⟩
    rcases Nat.even_or_odd j with hev | hodd
    · rw [lucasSeqInt_of_even P Q hev] at hdLj
      exact ((Nat.prime_iff_prime_int.mp hℓ).dvd_or_dvd hdLj).resolve_left hnP
    · rwa [lucasSeqInt_of_odd P Q hodd] at hdLj

variable (γ δ) in
/-- Exact cyclotomic characterization of Lucas primitive prime divisors: for any Lucas pair
$(\gamma, \delta, P, Q)$ and $n \ge 3$, `IsLucasPrimitiveDivisor P Q n ℓ` holds if and only if
$\ell$ is prime, $(\ell : \mathbb{Z}) \mid \phi_n(P^2, Q)$, and $\ell \nmid n$. -/
theorem isLucasPrimitiveDivisor_iff_dvd_cyclotomic_not_dvd [IsLucasPair γ δ P Q]
    {n ℓ : ℕ} (hn : 3 ≤ n) :
    IsLucasPrimitiveDivisor P Q n ℓ ↔
      ℓ.Prime ∧ (ℓ : ℤ) ∣ lehmerCyclotomicInt (P ^ 2) Q n ∧ ¬ ℓ ∣ n := by
  obtain ⟨ζ, η, _, hLP⟩ := IsLucasPair.exists_isLehmerPair (γ := γ) (δ := δ) (P := P) (Q := Q)
  rw [isLucasPrimitiveDivisor_iff_lehmer_raw hn]
  exact @isPrimitiveDivisor_iff_dvd_cyclotomic_not_dvd ζ η (P ^ 2) Q hLP n ℓ hn

variable (γ δ) in
/-- Sharp primitive-divisor divisibility for Lucas pairs: for any Lucas pair
$(\gamma, \delta, P, Q)$ and $n \ge 5$ with $n \ne 6$ and $n \ne 12$, if $L_n(P, Q)$ admits no
Lucas primitive prime divisor, then $|\phi_n(P^2, Q)| \mid P^+(n / \gcd(n, 3))$. -/
theorem natAbs_lehmerCyclotomicInt_dvd_maxPrimeFac_of_no_lucasPrimitiveDivisor
    [IsLucasPair γ δ P Q] {n : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≠ 6) (hn12 : n ≠ 12)
    (hno : ¬ ∃ ℓ : ℕ, IsLucasPrimitiveDivisor P Q n ℓ) :
    (lehmerCyclotomicInt (P ^ 2) Q n).natAbs ∣ (n / Nat.gcd n 3).maxPrimeFac := by
  obtain ⟨ζ, η, _, hLP⟩ := IsLucasPair.exists_isLehmerPair (γ := γ) (δ := δ) (P := P) (Q := Q)
  refine @natAbs_lehmerCyclotomicInt_dvd_maxPrimeFac_of_no_primitiveDivisor
    ζ η (P ^ 2) Q hLP n hn5 hn6 hn12 ?_
  rintro ⟨ℓ, hℓ⟩
  exact hno ⟨ℓ, (isLucasPrimitiveDivisor_iff_lehmer_raw (by omega)).mpr hℓ⟩

variable (γ δ) in
/-- Integer primitive-divisor inequality for Lucas pairs: for any Lucas pair
$(\gamma, \delta, P, Q)$ and all $n \ge 5$ with $n \ne 6$, if $L_n(P, Q)$ admits no Lucas
primitive prime divisor, then $|\phi_n(P^2, Q)| \le n$. -/
theorem natAbs_lehmerCyclotomicInt_le_of_no_lucasPrimitiveDivisor
    [IsLucasPair γ δ P Q] {n : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≠ 6)
    (hno : ¬ ∃ ℓ : ℕ, IsLucasPrimitiveDivisor P Q n ℓ) :
    (lehmerCyclotomicInt (P ^ 2) Q n).natAbs ≤ n := by
  obtain ⟨ζ, η, _, hLP⟩ := IsLucasPair.exists_isLehmerPair (γ := γ) (δ := δ) (P := P) (Q := Q)
  refine @natAbs_lehmerCyclotomicInt_le_of_no_primitiveDivisor ζ η (P ^ 2) Q hLP n hn5 hn6 ?_
  rintro ⟨ℓ, hℓ⟩
  exact hno ⟨ℓ, (isLucasPrimitiveDivisor_iff_lehmer_raw (by omega)).mpr hℓ⟩

/-- Sharp complex-norm primitive-divisor inequality for Lucas pairs: for any Lucas pair
$(\gamma, \delta, P, Q)$ and $n \ge 5$ with $n \ne 6$ and $n \ne 12$, if $L_n(P, Q)$ admits no
Lucas primitive prime divisor, then $\|\phi_n(\gamma, \delta)\| \le P^+(n / \gcd(n, 3))$. -/
theorem norm_lehmerCyclotomicComplex_le_maxPrimeFac_of_no_lucasPrimitiveDivisor
    [IsLucasPair γ δ P Q] {n : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≠ 6) (hn12 : n ≠ 12)
    (hno : ¬ ∃ ℓ : ℕ, IsLucasPrimitiveDivisor P Q n ℓ) :
    ‖lehmerCyclotomicComplex γ δ n‖ ≤ ((n / Nat.gcd n 3).maxPrimeFac : ℝ) := by
  rw [← cast_lehmerCyclotomicInt_of_isLucasPair (γ := γ) (δ := δ) (P := P) (Q := Q) (by omega),
    Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact_mod_cast Nat.le_of_dvd
    (Nat.prime_maxPrimeFac_of_one_lt (by have := two_le_div_gcd_three hn5 hn6; omega)).pos
    (natAbs_lehmerCyclotomicInt_dvd_maxPrimeFac_of_no_lucasPrimitiveDivisor γ δ hn5 hn6 hn12 hno)

/-- Complex-norm primitive-divisor inequality for Lucas pairs: for any Lucas pair
$(\gamma, \delta, P, Q)$ and all $n \ge 5$ with $n \ne 6$, if $L_n(P, Q)$ admits no Lucas
primitive prime divisor, then $\|\phi_n(\gamma, \delta)\| \le n$. -/
theorem norm_lehmerCyclotomicComplex_le_of_no_lucasPrimitiveDivisor
    [IsLucasPair γ δ P Q] {n : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≠ 6)
    (hno : ¬ ∃ ℓ : ℕ, IsLucasPrimitiveDivisor P Q n ℓ) :
    ‖lehmerCyclotomicComplex γ δ n‖ ≤ (n : ℝ) := by
  rw [← cast_lehmerCyclotomicInt_of_isLucasPair (γ := γ) (δ := δ) (P := P) (Q := Q) (by omega),
    Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact_mod_cast natAbs_lehmerCyclotomicInt_le_of_no_lucasPrimitiveDivisor γ δ hn5 hn6 hno

/-- Contrapositive existence criterion for Lucas pairs: for any Lucas pair
$(\gamma, \delta, P, Q)$ and all $n \ge 5$ with $n \ne 6$, if $n < \|\phi_n(\gamma, \delta)\|$,
then $L_n(P, Q)$ admits a Lucas primitive prime divisor. -/
theorem exists_isLucasPrimitiveDivisor_of_lt_norm
    [IsLucasPair γ δ P Q] {n : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≠ 6)
    (hlt : (n : ℝ) < ‖lehmerCyclotomicComplex γ δ n‖) :
    ∃ ℓ : ℕ, IsLucasPrimitiveDivisor P Q n ℓ := by
  by_contra hno
  exact not_le_of_gt hlt
    (norm_lehmerCyclotomicComplex_le_of_no_lucasPrimitiveDivisor hn5 hn6 hno)

end LucasPairCorollaries

end PrimitiveDivisorInequality

section NonVacuityAndSharpness

-- Witness 1 (Fibonacci at n = 5): 5 is an intrinsic prime divisor with multiplicity 1,
-- no primitive prime divisor exists, and |Φ_5| = 5 achieves equality in |Φ_n| ≤ n.
example :
    lehmerCyclotomicInt 1 (-1) 5 = 5 ∧
      IsIntrinsicDivisor 1 (-1) 5 5 ∧
      padicValInt 5 (lehmerCyclotomicInt 1 (-1) 5) = 1 ∧
      ¬ (∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt 1 (-1) 5 ∧
          ¬ (p : ℤ) ∣ (1 : ℤ) * (1 - 4 * (-1)) ∧
          ∀ j : ℕ, 1 ≤ j → j < 5 → ¬ (p : ℤ) ∣ lehmerSeqInt 1 (-1) j) := by
  have hphi5 : lehmerCyclotomicInt 1 (-1) 5 = 5 := by
    rw [lehmerCyclotomicInt_five fibLehmerZeta fibLehmerEta]; norm_num
  have hintr : IsIntrinsicDivisor 1 (-1) 5 5 := ⟨by decide, hphi5 ▸ dvd_rfl, dvd_rfl⟩
  have hval : padicValInt 5 (lehmerCyclotomicInt 1 (-1) 5) = 1 :=
    (eq_maxPrimeFac_and_padicValInt_eq_one_of_isIntrinsicDivisor
      fibLehmerZeta fibLehmerEta (by decide) (by decide) (by decide) hintr).2
  have hno : ¬ (∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt 1 (-1) 5 ∧
      ¬ (p : ℤ) ∣ (1 : ℤ) * (1 - 4 * (-1)) ∧
      ∀ j : ℕ, 1 ≤ j → j < 5 → ¬ (p : ℤ) ∣ lehmerSeqInt 1 (-1) j) := by
    rintro ⟨p, hp⟩
    obtain ⟨_, hdvd, hnp5⟩ :=
      (isPrimitiveDivisor_iff_dvd_cyclotomic_not_dvd fibLehmerZeta fibLehmerEta (by decide)).mp hp
    rw [hphi5] at hdvd
    exact hnp5 (Int.natCast_dvd_natCast.mp (by simpa using hdvd))
  exact ⟨hphi5, hintr, hval, hno⟩

-- Witness 2 (Fibonacci at n = 12, sharpness of n ≠ 12): Φ_12 = 6 = 2 * 3 has two distinct
-- intrinsic prime divisors (2 and 3), each of multiplicity 1, while P^+(12 / gcd(12, 3)) = 2 < 6.
example :
    lehmerCyclotomicInt 1 (-1) 12 = 6 ∧ IsIntrinsicDivisor 1 (-1) 12 2 ∧
      IsIntrinsicDivisor 1 (-1) 12 3 ∧ cyclotomicIntrinsicFactor 1 (-1) 12 = 6 ∧
      (12 / Nat.gcd 12 3).maxPrimeFac = 2 := by
  have hphi12 : lehmerCyclotomicInt 1 (-1) 12 = 6 := by
    rw [lehmerCyclotomicInt_twelve fibLehmerZeta fibLehmerEta]; norm_num
  have hno : ¬ (∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt 1 (-1) 12 ∧
      ¬ (p : ℤ) ∣ (1 : ℤ) * (1 - 4 * (-1)) ∧
      ∀ j : ℕ, 1 ≤ j → j < 12 → ¬ (p : ℤ) ∣ lehmerSeqInt 1 (-1) j) := by
    rintro ⟨p, hp⟩
    obtain ⟨_, hdvd, hnp12⟩ :=
      (isPrimitiveDivisor_iff_dvd_cyclotomic_not_dvd fibLehmerZeta fibLehmerEta (by decide)).mp hp
    rw [hphi12] at hdvd
    exact hnp12 (dvd_trans (Int.natCast_dvd_natCast.mp (show (p : ℤ) ∣ (6 : ℕ) from hdvd))
      (by decide))
  have hfac :=
    (natAbs_lehmerCyclotomicInt_eq_cyclotomicIntrinsicFactor_iff_no_primitiveDivisor
      fibLehmerZeta fibLehmerEta (by decide)).mpr hno
  rw [hphi12] at hfac
  refine ⟨hphi12, ⟨by decide, hphi12 ▸ by decide, by decide⟩,
    ⟨by decide, hphi12 ▸ by decide, by decide⟩, hfac.symm, ?_⟩
  rw [show 12 / Nat.gcd 12 3 = 2 ^ 2 by decide, maxPrimeFac_two_pow_eq_two (by decide)]

private lemma isLehmerPair_real_unit {c₁ : ℤ} (hc₁ : 5 ≤ c₁) :
    IsLehmerPair ((((Real.sqrt c₁ + Real.sqrt (c₁ - 4)) / 2 : ℝ) : ℂ))
      ((((Real.sqrt c₁ - Real.sqrt (c₁ - 4)) / 2 : ℝ) : ℂ)) c₁ 1 := by
  set a : ℝ := Real.sqrt (c₁ : ℝ); set b : ℝ := Real.sqrt ((c₁ : ℝ) - 4)
  have hc₁_gt4 : (4 : ℝ) < (c₁ : ℝ) := by exact_mod_cast (by omega : (4 : ℤ) < c₁)
  have ha2 : a ^ 2 = (c₁ : ℝ) := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = (c₁ : ℝ) - 4 := Real.sq_sqrt (by linarith)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hba : b < a := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hz : ‖(((a + b) / 2 : ℝ) : ℂ)‖ = (a + b) / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have he : ‖(((a - b) / 2 : ℝ) : ℂ)‖ = (a - b) / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  refine ⟨?_, ?_, by omega, by decide, by simp, by linarith, fun {m} hm hpow ↦ ?_⟩
  · exact_mod_cast (by nlinarith [ha2] : ((a + b) / 2 + (a - b) / 2) ^ 2 = (c₁ : ℝ))
  · exact_mod_cast (by nlinarith [ha2, hb2] : (a + b) / 2 * ((a - b) / 2) = 1)
  · have hdiv : 1 < ‖(((a + b) / 2 : ℝ) : ℂ) / (((a - b) / 2 : ℝ) : ℂ)‖ := by
      rw [norm_div, hz, he, one_lt_div (by linarith)]; linarith
    have hgt : 1 < ‖((((a + b) / 2 : ℝ) : ℂ) / (((a - b) / 2 : ℝ) : ℂ)) ^ m‖ := by
      rw [norm_pow]; exact one_lt_pow₀ hdiv (by omega)
    rw [hpow, norm_one] at hgt; exact lt_irrefl 1 hgt

-- Witness 3 (Real Lehmer pair (12, 1) at n = 6, sharpness of n ≠ 6):
-- Φ_6 = 9 = 3^2 > 6 has no primitive divisor and ν_3(Φ_6) = 2 > 1.
example :
    (∃ ζ η : ℂ, IsLehmerPair ζ η 12 1) ∧ lehmerCyclotomicInt 12 1 6 = 9 ∧
      padicValInt 3 (lehmerCyclotomicInt 12 1 6) = 2 ∧
      ¬ (∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt 12 1 6 ∧
          ¬ (p : ℤ) ∣ (12 : ℤ) * (12 - 4 * 1) ∧
          ∀ j : ℕ, 1 ≤ j → j < 6 → ¬ (p : ℤ) ∣ lehmerSeqInt 12 1 j) := by
  have hLP := isLehmerPair_real_unit (c₁ := 12) (by decide)
  have hphi6 : lehmerCyclotomicInt 12 1 6 = 9 := by
    rw [@lehmerCyclotomicInt_six _ _ 12 1 hLP]; norm_num
  have hval : padicValInt 3 (lehmerCyclotomicInt 12 1 6) = 2 := by
    rw [hphi6, padicValInt_eq_natAbs_factorization Nat.prime_three,
      show (9 : ℤ).natAbs = 3 ^ 2 by decide, Nat.factorization_pow_self Nat.prime_three]
  refine ⟨⟨_, _, hLP⟩, hphi6, hval, ?_⟩
  rintro ⟨p, hp⟩
  obtain ⟨hp', hdvd, hnp6⟩ :=
    (@isPrimitiveDivisor_iff_dvd_cyclotomic_not_dvd _ _ 12 1 hLP 6 p (by decide)).mp hp
  rw [hphi6] at hdvd
  exact hnp6 (dvd_trans (hp'.dvd_of_dvd_pow
    (Int.natCast_dvd_natCast.mp (show (p : ℤ) ∣ ((3 ^ 2 : ℕ) : ℤ) from hdvd))) (by decide))

-- Witness 4 (Real Lehmer pair (5, 1) at n = 10, witnessing the p ∣ c₁, n = 2 p intrinsic case):
-- 5 ∣ c₁ gives ϱ(5) = 10, κ(5) = ν_5(Φ_10) = 1, and Φ_10 = 5 with no primitive divisor.
example :
    (∃ ζ η : ℂ, IsLehmerPair ζ η 5 1) ∧ lehmerRank 5 1 5 = 10 ∧
      lehmerEntryVal 5 1 5 = 1 ∧ lehmerCyclotomicInt 5 1 10 = 5 := by
  have hLP := isLehmerPair_real_unit (c₁ := 5) (by decide)
  obtain ⟨hr, hκ, _⟩ :=
    @lehmerEntryVal_eq_one_of_dvd_c1 _ _ 5 1 hLP 5 (by decide) (by decide) (by decide) (by decide)
  exact ⟨⟨_, _, hLP⟩, hr, hκ, by rw [@lehmerCyclotomicInt_ten _ _ 5 1 hLP]; norm_num⟩

end NonVacuityAndSharpness

end PaperLib.NumberTheory.LucasLehmer
