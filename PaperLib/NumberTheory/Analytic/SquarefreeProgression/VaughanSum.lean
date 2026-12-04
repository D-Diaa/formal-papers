/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.Analytic.SquarefreeProgression.Basic

import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Vaughan's Exponential-Sum Identity for Squarefree Progression Densities

This module establishes Vaughan's additive-character density identity relating the local
squarefree progression density `ArithmeticFunction.sqfreeDensity` and Vaughan's multiplicative
weight `ArithmeticFunction.vaughanSqfreeG`, together with concrete prime-power and small-modulus
evaluations, all proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- For every modulus `q : ℕ` with `1 ≤ q`,
  `∑ r ∈ Finset.Icc 1 q, CircleMethod.stdExp ((r : ℝ) / q) * (sqfreeDensity q r : ℂ)`
  equals `((Real.pi ^ 2 / 6 : ℝ)⁻¹ : ℂ) * (vaughanSqfreeG q : ℂ)`.
- Concrete prime-power and special-value witnesses: `vaughanSqfreeG_two`, `vaughanSqfreeG_four`,
  `vaughanSqfreeG_eight`, `sqfreeCountMod_ten_two_one`, `sqfreeCountMod_ten_four_zero`,
  `sqfreeDensity_one_one`, and `sum_stdExp_mul_sqfreeDensity_two`.

## Main results

- `ArithmeticFunction.sum_stdExp_mul_sqfreeDensity`: Vaughan's additive-character density identity.
- `ArithmeticFunction.vaughanSqfreeG_two`, `ArithmeticFunction.vaughanSqfreeG_four`,
  `ArithmeticFunction.vaughanSqfreeG_eight`, `ArithmeticFunction.sqfreeCountMod_ten_two_one`,
  `ArithmeticFunction.sqfreeCountMod_ten_four_zero`, `ArithmeticFunction.sqfreeDensity_one_one`,
  `ArithmeticFunction.sum_stdExp_mul_sqfreeDensity_two`: concrete numerical and modulus witnesses.

## References

- R. C. Vaughan, "An elementary method in prime number theory", *Acta Arithmetica* **37**
  (1980), 111–115, doi:10.4064/aa-37-1-111-115.
- R. C. Vaughan, *The Hardy–Littlewood Method*, 2nd ed., Cambridge Tracts in Mathematics,
  Vol. 125, Cambridge University Press, 1997, doi:10.1017/cbo9780511470929.

## Tags

squarefree numbers, arithmetic progressions, exponential sums, Ramanujan sums, Vaughan identity
-/

public section

namespace ArithmeticFunction

open Finset Nat
open scoped Moebius LSeries.notation

/-! ### Vaughan's Exponential-Sum Identity -/

section ExponentialSum

private lemma sum_coprime_stdExp {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ (Finset.Icc 1 m).filter (Nat.Coprime · m), CircleMethod.stdExp ((k : ℝ) / m) =
      (moebius m : ℂ) := by
  -- Step 1: Apply Möbius inversion to `f n = ∑_{(k,n)=1} e(k/n)` via `∑_{d ∣ n} f d = 1_{n=1}`.
  let f : ℕ → ℂ := fun n ↦
    if n = 0 then 0
    else ∑ k ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), CircleMethod.stdExp ((k : ℝ) / n)
  let g : ℕ → ℂ := fun n ↦ if n = 1 then 1 else 0
  have hfg : ∀ n > 0, ∑ d ∈ n.divisors, f d = g n := fun n hn ↦ by
    have : NeZero n := ⟨hn.ne'⟩
    have hsum1 : ∑ d ∈ n.divisors, f d =
        ∑ p ∈ n.divisors.sigma (fun d ↦ (Finset.Icc 1 d).filter (Nat.Coprime · d)),
          CircleMethod.stdExp ((p.2 : ℝ) / p.1) := by
      symm; rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun d hd ↦ ?_
      simp [f, (Nat.pos_of_mem_divisors hd).ne']
    have hsum2 : ∑ p ∈ n.divisors.sigma (fun d ↦ (Finset.Icc 1 d).filter (Nat.Coprime · d)),
          CircleMethod.stdExp ((p.2 : ℝ) / p.1) =
        ∑ r ∈ Finset.Icc 1 n, CircleMethod.stdExp ((r : ℝ) / n) := by
      refine Finset.sum_nbij' (fun p ↦ (n / p.1) * p.2)
        (fun r ↦ ⟨n / Nat.gcd r n, r / Nat.gcd r n⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨d, k⟩ hp
        simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        have hd_pos := Nat.pos_of_dvd_of_pos hp.1.1 hn
        exact ⟨Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hn hp.1.1) hd_pos) hp.2.1.1,
          (Nat.mul_le_mul_left _ hp.2.1.2).trans (Nat.div_mul_cancel hp.1.1).le⟩
      · intro r hr
        rw [Finset.mem_Icc] at hr
        have hg0 := Nat.gcd_pos_of_pos_right r hn
        simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right r n), hn.ne'⟩,
          ⟨Nat.div_pos (Nat.le_of_dvd hr.1 (Nat.gcd_dvd_left r n)) hg0,
            Nat.div_le_div_right hr.2⟩, Nat.coprime_div_gcd_div_gcd hg0⟩
      · rintro ⟨d, k⟩ hp
        simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter] at hp
        have hdn := hp.1.1
        have hnd_pos := Nat.div_pos (Nat.le_of_dvd hn hdn) (Nat.pos_of_dvd_of_pos hdn hn)
        have hgcd : Nat.gcd ((n / d) * k) n = n / d := by
          calc Nat.gcd ((n / d) * k) n = Nat.gcd ((n / d) * k) ((n / d) * d) := by
                  rw [Nat.div_mul_cancel hdn]
            _ = n / d := by rw [Nat.gcd_mul_left, hp.2.2.gcd_eq_one, mul_one]
        rw [Sigma.ext_iff, hgcd]
        exact ⟨Nat.div_div_self hdn hn.ne',
          heq_of_eq (by dsimp only; rw [Nat.mul_div_cancel_left k hnd_pos])⟩
      · intro r _
        rw [Nat.div_div_self (Nat.gcd_dvd_right r n) hn.ne',
          Nat.mul_div_cancel' (Nat.gcd_dvd_left r n)]
      · rintro ⟨d, k⟩ hp
        simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
        have hdn := hp.1.1
        have hd0 : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hdn hn)).ne'
        have hnd0 : ((n / d : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr
          (Nat.div_pos (Nat.le_of_dvd hn hdn) (Nat.pos_of_dvd_of_pos hdn hn))).ne'
        have hn_eq : (n : ℝ) = ((n / d : ℕ) : ℝ) * (d : ℝ) := by
          exact_mod_cast (Nat.div_mul_cancel hdn).symm
        push_cast; rw [hn_eq]; congr 1; field_simp [hd0, hnd0]
    have hsum3 : ∑ r ∈ Finset.Icc 1 n, CircleMethod.stdExp ((r : ℝ) / n) =
        ∑ r ∈ Finset.range n, CircleMethod.stdExp ((r : ℝ) / n) := by
      have h1 : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [h1, h2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        div_self (Nat.cast_pos.mpr hn).ne', CircleMethod.stdExp_one, Nat.cast_zero, zero_div,
        CircleMethod.stdExp_zero]
    have hsum4 : ∑ r ∈ Finset.range n, CircleMethod.stdExp ((r : ℝ) / n) = g n := by
      have hcast : ∑ r ∈ Finset.range n, CircleMethod.stdExp ((r : ℝ) / n) =
          ∑ x : ZMod n, ZMod.stdAddChar (x * (1 : ZMod n)) := by
        refine Finset.sum_nbij (fun r : ℕ ↦ (r : ZMod n)) (fun _ _ ↦ Finset.mem_univ _)
          (fun a ha b hb heq ↦ ?_) (fun x _ ↦ ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x),
            ZMod.natCast_zmod_val x⟩) (fun r _ ↦ ?_)
        · rw [Finset.mem_coe, Finset.mem_range] at ha hb
          have := congrArg ZMod.val heq
          rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
        · rw [mul_one]; simpa using CircleMethod.stdExp_div_eq_stdAddChar (q := n) (r : ℤ)
      rw [hcast, AddChar.sum_mulShift (1 : ZMod n) (ZMod.isPrimitive_stdAddChar n), ZMod.card]
      by_cases hn1 : n = 1
      · subst hn1; simp [g, Subsingleton.elim (1 : ZMod 1) 0]
      · have h1ne : (1 : ZMod n) ≠ 0 := fun h0 ↦
          hn1 (Nat.dvd_one.mp ((ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h0)))
        simp [g, h1ne, hn1]
    exact (hsum1.trans hsum2).trans (hsum3.trans hsum4)
  -- Step 2: Conclude by evaluating the inverted divisor-antidiagonal sum at `m`.
  have hm0 : m ≠ 0 := by omega
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hfg) m hm
  have hfm : f m =
      ∑ k ∈ (Finset.Icc 1 m).filter (Nat.Coprime · m), CircleMethod.stdExp ((k : ℝ) / m) :=
    ite_eq_right hm0
  rw [← hfm, ← hinv, Finset.sum_eq_single (m, 1)]
  · simp [g]
  · rintro ⟨a, b⟩ hab hne
    have hb1 : b ≠ 1 := by
      rintro rfl; rw [Nat.mem_divisorsAntidiagonal, mul_one] at hab; exact hne (Prod.ext hab.1 rfl)
    simp [g, hb1]
  · intro hmem; exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one m, hm0⟩) hmem

private lemma sum_Icc_filter_gcd_stdExp {q d : ℕ} (hq : 1 ≤ q) (hd : d ∣ q) :
    ∑ r ∈ (Finset.Icc 1 q).filter (fun r ↦ Nat.gcd q r = d), CircleMethod.stdExp ((r : ℝ) / q) =
      (moebius (q / d) : ℂ) := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hq
  rw [← sum_coprime_stdExp (Nat.div_pos (Nat.le_of_dvd hq hd) hd_pos)]
  symm
  refine Finset.sum_nbij (fun k ↦ d * k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    refine ⟨⟨Nat.mul_pos hd_pos hk.1.1, (Nat.mul_le_mul_left d hk.1.2).trans
      (Nat.mul_div_cancel' hd).le⟩, ?_⟩
    calc Nat.gcd q (d * k) = Nat.gcd (d * (q / d)) (d * k) := by rw [Nat.mul_div_cancel' hd]
      _ = d := by rw [Nat.gcd_mul_left, hk.2.symm.gcd_eq_one, mul_one]
  · intro _ _ _ _ heq; exact Nat.eq_of_mul_eq_mul_left hd_pos heq
  · intro r hr
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hr
    have hdr : d ∣ r := hr.2 ▸ Nat.gcd_dvd_right q r
    have hcop := Nat.coprime_div_gcd_div_gcd (hr.2.symm ▸ hd_pos)
    rw [hr.2, Nat.coprime_comm] at hcop
    exact ⟨r / d, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hr.1.1 hdr) hd_pos, Nat.div_le_div_right hr.1.2⟩, hcop⟩),
      Nat.mul_div_cancel' hdr⟩
  · intro k _
    have hdR : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd_pos).ne'
    have hq_eq : (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hd).symm
    push_cast; rw [hq_eq]; congr 1; field_simp [hdR]

private lemma moebius_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    moebius (∏ p ∈ S, p) = ∏ _p ∈ S, (-1 : ℤ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have ha_prime := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
    have hcop : a.Coprime (∏ p ∈ S, p) := Nat.Coprime.prod_right fun p hp ↦
      (Nat.coprime_primes ha_prime (hS' p hp)).mpr (fun heq ↦ ha (heq ▸ hp))
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      isMultiplicative_moebius.map_mul_of_coprime hcop, moebius_apply_prime ha_prime, ih hS']

private lemma cubefree_factorization_split {q : ℕ} (hq : 1 ≤ q)
    (hq_cf : ∀ p ∈ q.primeFactors, q.factorization p ≤ 2) :
    ∃ q₁ q₂ : ℕ, q = q₁ * q₂ ^ 2 ∧ Squarefree q₁ ∧ Squarefree q₂ ∧ q₁.Coprime q₂ ∧
      q₁.primeFactors ∪ q₂.primeFactors = q.primeFactors ∧
      Disjoint q₁.primeFactors q₂.primeFactors := by
  set S₁ := q.primeFactors.filter (fun p ↦ q.factorization p = 1)
  set S₂ := q.primeFactors.filter (fun p ↦ q.factorization p = 2)
  set q₁ := ∏ p ∈ S₁, p
  set q₂ := ∏ p ∈ S₂, p
  have hS₁ : ∀ p ∈ S₁, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hS₂ : ∀ p ∈ S₂, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hunion : S₁ ∪ S₂ = q.primeFactors := by
    ext p; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hp ↦ ?_⟩
    have h1 := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd (by omega)
      (Nat.dvd_of_mem_primeFactors hp)
    have h2 := hq_cf p hp
    rcases (by omega : q.factorization p = 1 ∨ q.factorization p = 2) with h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  have hq₁_pf : q₁.primeFactors = S₁ := Nat.primeFactors_prod hS₁
  have hq₂_pf : q₂.primeFactors = S₂ := Nat.primeFactors_prod hS₂
  have hq₁_ne : q₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hS₁ p hp).ne_zero
  have hq₂_ne : q₂ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hS₂ p hp).ne_zero
  have hq₁_sq : Squarefree q₁ := squarefree_prod_of_pairwise_isCoprime
    (fun p hp p' hp' hne ↦ Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hS₁ p hp) (hS₁ p' hp')).mpr hne)) fun p hp ↦ (hS₁ p hp).squarefree
  have hq₂_sq : Squarefree q₂ := squarefree_prod_of_pairwise_isCoprime
    (fun p hp p' hp' hne ↦ Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hS₂ p hp) (hS₂ p' hp')).mpr hne)) fun p hp ↦ (hS₂ p hp).squarefree
  have hq_eq : q = q₁ * q₂ ^ 2 := by
    refine Nat.eq_of_factorization_eq (by omega) (mul_ne_zero hq₁_ne (pow_ne_zero 2 hq₂_ne))
      fun p ↦ ?_
    rw [Nat.factorization_mul hq₁_ne (pow_ne_zero 2 hq₂_ne), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hp1 : p ∈ S₁
    · have hp_ndvd₂ : ¬ p ∣ q₂ := fun hd ↦ Finset.disjoint_left.mp hdisj hp1
        (hq₂_pf ▸ Nat.mem_primeFactors.mpr ⟨hS₁ p hp1, hd, hq₂_ne⟩)
      rw [Nat.factorization_eq_one_of_squarefree hq₁_sq (hS₁ p hp1) (Finset.dvd_prod_of_mem _ hp1),
        Nat.factorization_eq_zero_of_not_dvd hp_ndvd₂, mul_zero, add_zero,
        (Finset.mem_filter.mp hp1).2]
    · by_cases hp2 : p ∈ S₂
      · have hp_ndvd₁ : ¬ p ∣ q₁ := fun hd ↦ Finset.disjoint_right.mp hdisj hp2
          (hq₁_pf ▸ Nat.mem_primeFactors.mpr ⟨hS₂ p hp2, hd, hq₁_ne⟩)
        rw [Nat.factorization_eq_zero_of_not_dvd hp_ndvd₁,
          Nat.factorization_eq_one_of_squarefree hq₂_sq (hS₂ p hp2) (Finset.dvd_prod_of_mem _ hp2),
          mul_one, zero_add, (Finset.mem_filter.mp hp2).2]
      · have hp_not : p ∉ q.primeFactors := by rw [← hunion, Finset.mem_union]; tauto
        by_cases hpp : p.Prime
        · rw [Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hp_not (Nat.mem_primeFactors.mpr
              ⟨hpp, hd, by omega⟩),
            Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hp1 (hq₁_pf ▸ Nat.mem_primeFactors.mpr
              ⟨hpp, hd, hq₁_ne⟩),
            Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hp2 (hq₂_pf ▸ Nat.mem_primeFactors.mpr
              ⟨hpp, hd, hq₂_ne⟩), mul_zero, add_zero]
        · simp [Nat.factorization_eq_zero_of_not_prime _ hpp]
  exact ⟨q₁, q₂, hq_eq, hq₁_sq, hq₂_sq,
    (Nat.disjoint_primeFactors hq₁_ne hq₂_ne).mp (hq₁_pf ▸ hq₂_pf ▸ hdisj),
    hq₁_pf ▸ hq₂_pf ▸ hunion, hq₁_pf ▸ hq₂_pf ▸ hdisj⟩

private lemma cubefree_div_mul_split {q q₁ q₂ d₁ : ℕ} (hq_eq : q = q₁ * q₂ ^ 2)
    (hq₁_pos : 1 ≤ q₁) (hq₂_pos : 1 ≤ q₂) (hd₁ : d₁ ∣ q₁) :
    q / (q₂ * d₁) = q₂ * (q₁ / d₁) := by
  refine Nat.div_eq_of_eq_mul_left
    (Nat.mul_pos hq₂_pos (Nat.pos_of_dvd_of_pos hd₁ hq₁_pos)) ?_
  calc q = q₁ * q₂ ^ 2 := hq_eq
    _ = (q₁ / d₁ * d₁) * (q₂ * q₂) := by rw [Nat.div_mul_cancel hd₁, sq]
    _ = q₂ * (q₁ / d₁) * (q₂ * d₁) := by ring

private lemma inner_sum_cubefree_eval {q q₁ q₂ n : ℕ} (hq : 1 ≤ q)
    (hq_eq : q = q₁ * q₂ ^ 2) (hq₁_sq : Squarefree q₁) (hq₂_sq : Squarefree q₂)
    (hcop₁₂ : q₁.Coprime q₂) (hpf_disj : Disjoint q₁.primeFactors q₂.primeFactors) :
    (∑ d ∈ q.divisors,
        if Squarefree d ∧ Nat.gcd (n ^ 2) q ∣ d then
          (moebius (q / d) : ℂ) * (Nat.gcd (n ^ 2) q : ℂ)
        else 0) =
      if q₁ ∣ n ∧ n.Coprime q₂ then (moebius q₂ : ℂ) * (q₁ : ℂ) else 0 := by
  -- Step 1: Restrict to divisors `d` where both `d` and `q / d` are squarefree (`d = q₂ * d₁`).
  have hq₁_pos : 1 ≤ q₁ := Nat.pos_of_ne_zero hq₁_sq.ne_zero
  have hq₂_pos : 1 ≤ q₂ := Nat.pos_of_ne_zero hq₂_sq.ne_zero
  let T : Finset ℕ := q.divisors.filter (fun d ↦ Squarefree d ∧ Squarefree (q / d))
  have hq₂_dvd_of : ∀ x : ℕ, Squarefree x →
      (∀ p ∈ q₂.primeFactors, x.factorization p = 1) → q₂ ∣ x := fun x hx hfac ↦ by
    have hsub : q₂.primeFactors ⊆ x.primeFactors := fun p hp ↦
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        ((Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization hx.ne_zero).mpr
          (by rw [hfac p hp]), hx.ne_zero⟩
    simpa [Nat.prod_primeFactors_of_squarefree hq₂_sq] using
      (Nat.prod_primeFactors_dvd_iff hx.ne_zero).mpr hsub
  have hT_eq :
      (∑ d ∈ q.divisors, if Squarefree d ∧ Nat.gcd (n ^ 2) q ∣ d then
          (moebius (q / d) : ℂ) * (Nat.gcd (n ^ 2) q : ℂ) else 0) =
        ∑ d ∈ T, if Nat.gcd (n ^ 2) q ∣ d then
          (moebius (q / d) : ℂ) * (Nat.gcd (n ^ 2) q : ℂ) else 0 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hsd : Squarefree d <;> by_cases hsqd : Squarefree (q / d) <;>
      simp [hsd, hsqd, moebius_eq_zero_of_not_squarefree]
  have hbij :
      (∑ d ∈ T, if Nat.gcd (n ^ 2) q ∣ d then
          (moebius (q / d) : ℂ) * (Nat.gcd (n ^ 2) q : ℂ) else 0) =
        ∑ d₁ ∈ q₁.divisors, if Nat.gcd (n ^ 2) q ∣ q₂ * d₁ then
          (moebius q₂ : ℂ) * (moebius (q₁ / d₁) : ℂ) * (Nat.gcd (n ^ 2) q : ℂ) else 0 := by
    symm
    refine Finset.sum_nbij (fun d₁ ↦ q₂ * d₁) ?_ ?_ ?_ ?_
    · intro d₁ hd₁
      have hd₁_dvd := (Nat.mem_divisors.mp hd₁).1
      have hdiv_dvd := Nat.div_dvd_of_dvd hd₁_dvd
      have hq_div := cubefree_div_mul_split hq_eq hq₁_pos hq₂_pos hd₁_dvd
      have hd_dvd : q₂ * d₁ ∣ q := by
        rw [hq_eq]
        exact (mul_dvd_mul_left q₂ hd₁_dvd).trans
          (by rw [mul_comm q₂ q₁, sq, ← mul_assoc]; exact dvd_mul_right _ q₂)
      have hsq1 : Squarefree (q₂ * d₁) :=
        (Nat.squarefree_mul (hcop₁₂.symm.coprime_dvd_right hd₁_dvd)).mpr
          ⟨hq₂_sq, hq₁_sq.squarefree_of_dvd hd₁_dvd⟩
      have hsq2 : Squarefree (q / (q₂ * d₁)) := by
        rw [hq_div]
        exact (Nat.squarefree_mul (hcop₁₂.symm.coprime_dvd_right hdiv_dvd)).mpr
          ⟨hq₂_sq, hq₁_sq.squarefree_of_dvd hdiv_dvd⟩
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hd_dvd, by omega⟩, hsq1, hsq2⟩)
    · intro _ _ _ _ heq; exact Nat.eq_of_mul_eq_mul_left hq₂_pos heq
    · intro d hd
      rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
      rcases hd with ⟨⟨hdq, _⟩, hsq_d, hsq_qd⟩
      have hmul_q : d * (q / d) = q := Nat.mul_div_cancel' hdq
      have hfac2 : ∀ p ∈ q₂.primeFactors,
          d.factorization p = 1 ∧ (q / d).factorization p = 1 := fun p hp ↦ by
        have hqfac2 : q.factorization p = 2 := by
          have hp_ndvd₁ : ¬ p ∣ q₁ := fun hd1 ↦ Finset.disjoint_right.mp hpf_disj hp
            (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd1, hq₁_sq.ne_zero⟩)
          rw [hq_eq, Nat.factorization_mul hq₁_sq.ne_zero (pow_ne_zero 2 hq₂_sq.ne_zero),
            Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            Nat.factorization_eq_zero_of_not_dvd hp_ndvd₁,
            Nat.factorization_eq_one_of_squarefree hq₂_sq (Nat.prime_of_mem_primeFactors hp)
              (Nat.dvd_of_mem_primeFactors hp)]
        have hadd : d.factorization p + (q / d).factorization p = 2 := by
          rw [← Finsupp.add_apply, ← Nat.factorization_mul hsq_d.ne_zero hsq_qd.ne_zero,
            hmul_q, hqfac2]
        have := hsq_d.natFactorization_le_one p
        have := hsq_qd.natFactorization_le_one p
        exact ⟨by omega, by omega⟩
      have hq₂_d := hq₂_dvd_of d hsq_d (fun p hp ↦ (hfac2 p hp).1)
      have hq₂_qd := hq₂_dvd_of (q / d) hsq_qd (fun p hp ↦ (hfac2 p hp).2)
      refine ⟨d / q₂, Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨⟨(q / d) / q₂, ?_⟩,
        hq₁_sq.ne_zero⟩), Nat.mul_div_cancel' hq₂_d⟩
      refine Nat.eq_of_mul_eq_mul_left (pow_pos hq₂_pos 2) ?_
      calc q₂ ^ 2 * q₁ = d * (q / d) := by rw [hmul_q, hq_eq, mul_comm]
        _ = (q₂ * (d / q₂)) * (q₂ * ((q / d) / q₂)) := by
            rw [Nat.mul_div_cancel' hq₂_d, Nat.mul_div_cancel' hq₂_qd]
        _ = q₂ ^ 2 * ((d / q₂) * ((q / d) / q₂)) := by ring
    · intro d₁ hd₁
      have hd₁_dvd := (Nat.mem_divisors.mp hd₁).1
      have hq_div := cubefree_div_mul_split hq_eq hq₁_pos hq₂_pos hd₁_dvd
      rw [hq_div, isMultiplicative_moebius.map_mul_of_coprime
        (hcop₁₂.symm.coprime_dvd_right (Nat.div_dvd_of_dvd hd₁_dvd)), Int.cast_mul]
  rw [hT_eq, hbij]
  -- Step 2: Evaluate by Möbius orthogonality when `n.Coprime q₂`; otherwise no `q₂ * d₁` qualifies.
  by_cases hcop_nq₂ : n.Coprime q₂
  · have hgcd_eq : Nat.gcd (n ^ 2) q = Nat.gcd n q₁ := by
      have hcop2 : (n ^ 2).Coprime (q₂ ^ 2) := hcop_nq₂.pow 2 2
      have h1 : Nat.gcd (n ^ 2) q = Nat.gcd (n ^ 2) q₁ := by
        rw [hq_eq]
        refine Nat.dvd_antisymm
          (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
            ((hcop2.coprime_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_right
              (Nat.gcd_dvd_right _ _)))
          (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans
            (dvd_mul_right _ _)))
      rw [h1]
      refine (Nat.Squarefree.ext_iff (hq₁_sq.squarefree_of_dvd (Nat.gcd_dvd_right _ _))
        (hq₁_sq.squarefree_of_dvd (Nat.gcd_dvd_right _ _))).mpr fun p hp ↦ ?_
      simp only [Nat.dvd_gcd_iff, sq, hp.dvd_mul, or_self]
    set g := Nat.gcd n q₁
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n hq₁_pos
    have hg_dvd_q₁ := Nat.gcd_dvd_right n q₁
    have hdvd_iff : ∀ d₁ : ℕ, g ∣ q₂ * d₁ ↔ g ∣ d₁ := fun d₁ ↦
      (hcop₁₂.coprime_dvd_left hg_dvd_q₁).dvd_mul_left
    simp_rw [hgcd_eq, hdvd_iff]
    have hsum_q₁ :
        (∑ d₁ ∈ q₁.divisors, if g ∣ d₁ then (moebius q₂ : ℂ) * (moebius (q₁ / d₁) : ℂ) * (g : ℂ)
          else 0) = (moebius q₂ : ℂ) * (g : ℂ) *
          ∑ k ∈ (q₁ / g).divisors, (moebius ((q₁ / g) / k) : ℂ) := by
      rw [← Finset.sum_filter, Finset.mul_sum]; symm
      refine Finset.sum_nbij (fun k ↦ g * k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨(mul_dvd_mul_left g (Nat.mem_divisors.mp hk).1).trans
          (Nat.mul_div_cancel' hg_dvd_q₁).dvd, hq₁_sq.ne_zero⟩, dvd_mul_right g k⟩
      · intro _ _ _ _ heq; exact Nat.eq_of_mul_eq_mul_left hg_pos heq
      · intro d₁ hd₁
        rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd₁
        obtain ⟨k, rfl⟩ := hd₁.2
        have hk_dvd : k ∣ q₁ / g := (Nat.mul_dvd_mul_iff_left hg_pos).mp
          (hd₁.1.1.trans (Nat.mul_div_cancel' hg_dvd_q₁).symm.dvd)
        exact ⟨k, Finset.mem_coe.mpr (Nat.mem_divisors.mpr
          ⟨hk_dvd, (Nat.div_pos (Nat.le_of_dvd hq₁_pos hg_dvd_q₁) hg_pos).ne'⟩), rfl⟩
      · intro k _; rw [Nat.div_div_eq_div_mul]; ring
    have hdiv_moebius :
        (∑ k ∈ (q₁ / g).divisors, (moebius ((q₁ / g) / k) : ℂ)) =
          if q₁ / g = 1 then 1 else 0 := by
      rw [Nat.sum_div_divisors (q₁ / g) (fun k ↦ (moebius k : ℂ))]
      have hmZ := congrArg (fun f : ArithmeticFunction ℤ ↦ f (q₁ / g)) moebius_mul_coe_zeta
      rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hmZ
      exact_mod_cast hmZ
    have hq₁_div_iff : q₁ / g = 1 ↔ q₁ ∣ n := by
      refine ⟨fun h1 ↦ ?_, fun hq₁_n ↦ ?_⟩
      · have hmul1 : q₁ / g * g = 1 * g := congrArg (· * g) h1
        rw [one_mul, Nat.div_mul_cancel hg_dvd_q₁] at hmul1
        exact hmul1.symm ▸ Nat.gcd_dvd_left n q₁
      · have hgeq : g = q₁ := Nat.dvd_antisymm hg_dvd_q₁ (Nat.dvd_gcd hq₁_n dvd_rfl)
        rw [hgeq, Nat.div_self hq₁_pos]
    rw [hsum_q₁, hdiv_moebius]
    by_cases hq₁_n : q₁ ∣ n
    · have hgeq : g = q₁ := Nat.dvd_antisymm hg_dvd_q₁ (Nat.dvd_gcd hq₁_n dvd_rfl)
      rw [ite_eq_left (hq₁_div_iff.mpr hq₁_n), ite_eq_left ⟨hq₁_n, hcop_nq₂⟩, hgeq, mul_one]
    · rw [ite_eq_right (mt hq₁_div_iff.mp hq₁_n), ite_eq_right (fun h ↦ hq₁_n h.1), mul_zero]
  · rw [ite_eq_right (fun h ↦ hcop_nq₂ h.2)]
    refine Finset.sum_eq_zero fun d₁ hd₁ ↦ ?_
    have hd₁_dvd := (Nat.mem_divisors.mp hd₁).1
    have hsq_d := (Nat.squarefree_mul (hcop₁₂.symm.coprime_dvd_right hd₁_dvd)).mpr
      ⟨hq₂_sq, hq₁_sq.squarefree_of_dvd hd₁_dvd⟩
    rw [ite_eq_right]
    intro hdvd
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hcop_nq₂
    have hp2_gcd : p ^ 2 ∣ Nat.gcd (n ^ 2) q := Nat.dvd_gcd
      (pow_dvd_pow_of_dvd (hpg.trans (Nat.gcd_dvd_left n q₂)) 2)
      ((pow_dvd_pow_of_dvd (hpg.trans (Nat.gcd_dvd_right n q₂)) 2).trans
        (hq_eq ▸ dvd_mul_left _ _))
    exact hp.not_isUnit (hsq_d p (by simpa [pow_two] using hp2_gcd.trans hdvd))

private lemma sum_stdExp_mul_sqfreeDensity_cubefree {q : ℕ} (hq : 1 ≤ q)
    (hcf : ∀ p ∈ q.primeFactors, q.factorization p ≤ 2) :
    (∑' n : ℕ, if 1 ≤ n then
        ((moebius n : ℂ) / ((n : ℂ) ^ 2 * (q : ℂ))) *
          (∑ d ∈ q.divisors, if Squarefree d ∧ Nat.gcd (n ^ 2) q ∣ d then
              (moebius (q / d) : ℂ) * (Nat.gcd (n ^ 2) q : ℂ) else 0)
      else 0) = ((Real.pi ^ 2 / 6 : ℝ)⁻¹ : ℂ) * (vaughanSqfreeG q : ℂ) := by
  -- Step 1: Split `q = q₁ * q₂^2` and substitute the evaluated inner finite sum.
  obtain ⟨q₁, q₂, hq_eq, hq₁_sq, hq₂_sq, hcop₁₂, hpf_union, hpf_disj⟩ :=
    cubefree_factorization_split hq hcf
  have hq₁_pos : 1 ≤ q₁ := Nat.pos_of_ne_zero hq₁_sq.ne_zero
  have hinner :
      (∑' n : ℕ, if 1 ≤ n then ((moebius n : ℂ) / ((n : ℂ) ^ 2 * (q : ℂ))) *
          (∑ d ∈ q.divisors, if Squarefree d ∧ Nat.gcd (n ^ 2) q ∣ d then
              (moebius (q / d) : ℂ) * (Nat.gcd (n ^ 2) q : ℂ) else 0) else 0) =
      ∑' n : ℕ, if 1 ≤ n ∧ q₁ ∣ n ∧ n.Coprime q₂ then
        ((moebius n : ℂ) / ((n : ℂ) ^ 2 * (q : ℂ))) * ((moebius q₂ : ℂ) * (q₁ : ℂ)) else 0 := by
    refine tsum_congr fun n ↦ ?_
    by_cases hn1 : 1 ≤ n
    · rw [ite_eq_left hn1, inner_sum_cubefree_eval hq hq_eq hq₁_sq hq₂_sq hcop₁₂ hpf_disj]
      by_cases h1 : q₁ ∣ n ∧ n.Coprime q₂ <;> simp [hn1, h1]
    · simp [hn1]
  -- Step 2: Reindex `n = q₁ * m` with `m.Coprime q` and pull out the `q`-factor.
  have hinj : Function.Injective (fun m : ℕ ↦ q₁ * m) := fun _ _ h ↦
    Nat.eq_of_mul_eq_mul_left hq₁_pos h
  have hsupp : Function.support (fun n : ℕ ↦
      if 1 ≤ n ∧ q₁ ∣ n ∧ n.Coprime q₂ then
        ((moebius n : ℂ) / ((n : ℂ) ^ 2 * (q : ℂ))) * ((moebius q₂ : ℂ) * (q₁ : ℂ))
      else 0) ⊆ Set.range (fun m : ℕ ↦ q₁ * m) := by
    intro n hn; rw [Function.mem_support] at hn
    split_ifs at hn with hcond
    · obtain ⟨m, rfl⟩ := hcond.2.1; exact ⟨m, rfl⟩
    · exact False.elim (hn rfl)
  have hreindex :
      (∑' n : ℕ, if 1 ≤ n ∧ q₁ ∣ n ∧ n.Coprime q₂ then
          ((moebius n : ℂ) / ((n : ℂ) ^ 2 * (q : ℂ))) * ((moebius q₂ : ℂ) * (q₁ : ℂ)) else 0) =
        ((moebius q₁ : ℂ) * (moebius q₂ : ℂ) / ((q₁ : ℂ) ^ 2 * (q₂ : ℂ) ^ 2)) *
          ∑' m : ℕ, if 1 ≤ m ∧ m.Coprime q then (moebius m : ℂ) / (m : ℂ) ^ 2 else 0 := by
    rw [← hinj.tsum_eq hsupp, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hcop_q_iff : m.Coprime q ↔ m.Coprime q₁ ∧ m.Coprime q₂ := by
      rw [hq_eq, Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff (by decide : 0 < 2)]
    by_cases hm1 : 1 ≤ m
    · have hcop_q₂_iff : (q₁ * m).Coprime q₂ ↔ m.Coprime q₂ := by
        rw [Nat.coprime_mul_iff_left]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hcop₁₂, h⟩⟩
      by_cases hmq : m.Coprime q
      · have hq₁_ne : (q₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq₁_sq.ne_zero
        rw [ite_eq_left ⟨Nat.mul_pos hq₁_pos hm1, dvd_mul_right q₁ m,
            hcop_q₂_iff.mpr (hcop_q_iff.mp hmq).2⟩, ite_eq_left ⟨hm1, hmq⟩,
          isMultiplicative_moebius.map_mul_of_coprime (hcop_q_iff.mp hmq).1.symm, hq_eq]
        push_cast; field_simp [hq₁_ne]
      · by_cases hmq₂ : m.Coprime q₂
        · have hnot₁ : ¬ m.Coprime q₁ := fun h ↦ hmq (hcop_q_iff.mpr ⟨h, hmq₂⟩)
          have hnsq : ¬ Squarefree (q₁ * m) := fun hsq ↦
            hnot₁ (Nat.coprime_of_squarefree_mul hsq).symm
          rw [ite_eq_left ⟨Nat.mul_pos hq₁_pos hm1, dvd_mul_right q₁ m, hcop_q₂_iff.mpr hmq₂⟩,
            ite_eq_right (fun h ↦ hmq h.2), moebius_eq_zero_of_not_squarefree hnsq]
          simp
        · rw [ite_eq_right (fun h ↦ hmq₂ (hcop_q₂_iff.mp h.2.2)),
            ite_eq_right (fun h ↦ hmq h.2), mul_zero]
    · have hm0 : m = 0 := by omega
      subst hm0; simp
  -- Step 3: Evaluate `∑_{(m,q)=1} μ(m) / m^2` via `DirichletCharacter.LSeries.mul_mu_eq_one`.
  have : NeZero q := ⟨by omega⟩
  have hL_eq :
      (∑' m : ℕ, if 1 ≤ m ∧ m.Coprime q then (moebius m : ℂ) / (m : ℂ) ^ 2 else 0) =
        LSeries (↗(1 : DirichletCharacter ℂ q) * ↗moebius) 2 := by
    rw [LSeries]; refine tsum_congr fun m ↦ ?_
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · rw [LSeries.term_of_ne_zero hm0, Pi.mul_apply, Complex.cpow_two]
      by_cases hmq : m.Coprime q
      · simp [hm0, hmq, MulChar.one_apply ((ZMod.isUnit_iff_coprime m q).mpr hmq)]
      · simp [hmq, MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime m q).mp hmq)]
  have hL_val : LSeries (↗(1 : DirichletCharacter ℂ q) * ↗moebius) 2 =
      ((Real.pi ^ 2 / 6 : ℝ)⁻¹ : ℂ) * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-2 : ℂ))⁻¹ := by
    have hmul := DirichletCharacter.LSeries.mul_mu_eq_one (1 : DirichletCharacter ℂ q)
      (s := 2) (by norm_num)
    have hL1 : LSeries ↗(1 : DirichletCharacter ℂ q) 2 =
        (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-2 : ℂ))) * ((Real.pi : ℂ) ^ 2 / 6) := by
      have htriv := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := q) (s := 2)
        (by norm_num)
      change DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) 2 = _ at htriv
      rw [← DirichletCharacter.LFunction_eq_LSeries (1 : DirichletCharacter ℂ q) (by norm_num),
        htriv, riemannZeta_two]
    have hpi_ne : (Real.pi : ℂ) ^ 2 / 6 ≠ 0 :=
      div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)
    have hprod_ne : ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-2 : ℂ)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro p hp
      rw [Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
        sub_ne_zero, ne_comm]
      intro heq
      have hp2_nat : p ^ 2 = 1 := by
        exact_mod_cast (by simpa using congrArg Inv.inv heq : (p : ℂ) ^ 2 = 1)
      have := (Nat.prime_of_mem_primeFactors hp).two_le; nlinarith
    rw [hL1, mul_assoc, ← eq_inv_mul_iff_mul_eq₀ hprod_ne,
      ← eq_inv_mul_iff_mul_eq₀ hpi_ne] at hmul
    rw [hmul, mul_one, Finset.prod_inv_distrib]
    push_cast
    ring
  -- Step 4: Match the prime-factor prefactors with `vaughanSqfreeG q`.
  have hpref : ((moebius q₁ : ℂ) * (moebius q₂ : ℂ) / ((q₁ : ℂ) ^ 2 * (q₂ : ℂ) ^ 2)) =
      ∏ p ∈ q.primeFactors, (-(1 : ℂ) / (p : ℂ) ^ 2) := by
    have hq₁_prod := (Nat.prod_primeFactors_of_squarefree hq₁_sq).symm
    have hq₂_prod := (Nat.prod_primeFactors_of_squarefree hq₂_sq).symm
    have hmu₁ : (moebius q₁ : ℂ) = ∏ _p ∈ q₁.primeFactors, (-1 : ℂ) := by
      nth_rw 1 [hq₁_prod]
      rw [moebius_prod_primes (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp), Int.cast_prod]
      simp
    have hmu₂ : (moebius q₂ : ℂ) = ∏ _p ∈ q₂.primeFactors, (-1 : ℂ) := by
      nth_rw 1 [hq₂_prod]
      rw [moebius_prod_primes (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp), Int.cast_prod]
      simp
    have hq₁_sqC : (q₁ : ℂ) ^ 2 = ∏ p ∈ q₁.primeFactors, (p : ℂ) ^ 2 := by
      nth_rw 1 [hq₁_prod]
      rw [Nat.cast_prod, ← Finset.prod_pow]
    have hq₂_sqC : (q₂ : ℂ) ^ 2 = ∏ p ∈ q₂.primeFactors, (p : ℂ) ^ 2 := by
      nth_rw 1 [hq₂_prod]
      rw [Nat.cast_prod, ← Finset.prod_pow]
    rw [hmu₁, hmu₂, hq₁_sqC, hq₂_sqC, ← hpf_union, Finset.prod_union hpf_disj,
      ← _root_.div_mul_div_comm, ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
  have hG_eq : (vaughanSqfreeG q : ℂ) =
      (∏ p ∈ q.primeFactors, (-(1 : ℂ) / (p : ℂ) ^ 2)) *
        ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-2 : ℂ))⁻¹ := by
    rw [vaughanSqfreeG_def, ite_eq_right (by omega), Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [ite_eq_left (hcf p hp), Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
      Complex.cpow_natCast]
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hp2_sub0 : (p : ℂ) ^ 2 - 1 ≠ 0 := by
      exact_mod_cast (show (p : ℝ) ^ 2 - 1 ≠ 0 by nlinarith)
    push_cast; field_simp [hp0, hp2_sub0]
  rw [hinner, hreindex, hL_eq, hL_val, hpref, hG_eq]; ring

/-- **Vaughan's exponential-sum identity**: for every modulus `q ≥ 1`,
`∑ r ∈ Finset.Icc 1 q, CircleMethod.stdExp (r / q) * sqfreeDensity q r = (π ^ 2 / 6)⁻¹ * G(q)`.
-/
theorem sum_stdExp_mul_sqfreeDensity {q : ℕ} (hq : 1 ≤ q) :
    ∑ r ∈ Finset.Icc 1 q, CircleMethod.stdExp ((r : ℝ) / q) * (sqfreeDensity q r : ℂ) =
      ((Real.pi ^ 2 / 6 : ℝ)⁻¹ : ℂ) * (vaughanSqfreeG q : ℂ) := by
  -- Step 1: Group residues `r ∈ [1, q]` by `d = Nat.gcd q r` and evaluate Ramanujan sums.
  have hmaps : ∀ r ∈ Finset.Icc 1 q, Nat.gcd q r ∈ q.divisors := fun r _ ↦
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q r, by omega⟩
  have hgroup :
      ∑ r ∈ Finset.Icc 1 q, CircleMethod.stdExp ((r : ℝ) / q) * (sqfreeDensity q r : ℂ) =
        ∑ d ∈ q.divisors, (moebius (q / d) : ℂ) * (sqfreeDensity q d : ℂ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hcongr : ∑ r ∈ (Finset.Icc 1 q).filter (fun r ↦ Nat.gcd q r = d),
          CircleMethod.stdExp ((r : ℝ) / q) * (sqfreeDensity q r : ℂ) =
        (∑ r ∈ (Finset.Icc 1 q).filter (fun r ↦ Nat.gcd q r = d),
          CircleMethod.stdExp ((r : ℝ) / q)) * (sqfreeDensity q d : ℂ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r hr ↦ by rw [← (Finset.mem_filter.mp hr).2, sqfreeDensity_gcd]
    rw [hcongr, sum_Icc_filter_gcd_stdExp hq (Nat.dvd_of_mem_divisors hd)]
  -- Step 2: Expand `sqfreeDensity q d` as a series and justify Fubini interchange over `d ∣ q`.
  let termDN : ℕ → ℕ → ℂ := fun d n ↦
    if 1 ≤ n ∧ Squarefree d ∧ Nat.gcd (n ^ 2) q ∣ d then
      (moebius (q / d) : ℂ) *
        ((moebius n : ℂ) * (Nat.gcd (n ^ 2) q : ℂ) / ((n : ℂ) ^ 2 * (q : ℂ)))
    else 0
  have htermDN_summable : ∀ d ∈ q.divisors, Summable (termDN d) := fun d _ ↦ by
    have hsum1 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := by simp
    refine Summable.of_norm_bounded hsum1 fun n ↦ ?_
    dsimp [termDN]; split_ifs with hn
    · have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
      have hn0 : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hn.1)
      have h1 : ‖(moebius (q / d) : ℂ)‖ ≤ 1 := by
        simpa using (show |(moebius (q / d) : ℝ)| ≤ 1 from by exact_mod_cast abs_moebius_le_one)
      have h2 : ‖(moebius n : ℂ)‖ ≤ 1 := by
        simpa using (show |(moebius n : ℝ)| ≤ 1 from by exact_mod_cast abs_moebius_le_one)
      have h3 : ‖(Nat.gcd (n ^ 2) q : ℂ)‖ ≤ q := by
        simpa using (show (Nat.gcd (n ^ 2) q : ℝ) ≤ q from by
          exact_mod_cast Nat.gcd_le_right (n ^ 2) hq)
      have hden : ‖(n : ℂ) ^ 2 * (q : ℂ)‖ = (n : ℝ) ^ 2 * (q : ℝ) := by norm_cast
      rw [norm_mul, norm_div, norm_mul, hden]
      calc ‖(moebius (q / d) : ℂ)‖ *
              (‖(moebius n : ℂ)‖ * ‖(Nat.gcd (n ^ 2) q : ℂ)‖ / ((n : ℝ) ^ 2 * (q : ℝ)))
          ≤ 1 * (1 * (q : ℝ) / ((n : ℝ) ^ 2 * (q : ℝ))) := by gcongr
        _ = (1 : ℝ) / (n : ℝ) ^ 2 := by field_simp [hq0.ne', hn0.ne']
    · rw [norm_zero]; positivity
  have hd_expand : ∀ d ∈ q.divisors,
      (moebius (q / d) : ℂ) * (sqfreeDensity q d : ℂ) = ∑' n : ℕ, termDN d n := fun d hd ↦ by
    rw [sqfreeDensity_def, Nat.gcd_eq_right (Nat.dvd_of_mem_divisors hd)]
    by_cases hsd : Squarefree d
    · rw [ite_eq_left ⟨hq, hsd⟩, Complex.ofReal_tsum, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_; dsimp [termDN]
      by_cases h1 : 1 ≤ n ∧ Nat.gcd (n ^ 2) q ∣ d
      · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, hsd, h1.2⟩]; push_cast; rfl
      · rw [ite_eq_right h1, Complex.ofReal_zero, mul_zero,
          ite_eq_right (fun h ↦ h1 ⟨h.1, h.2.2⟩)]
    · simp [termDN, hsd]
  have hswap :
      (∑ d ∈ q.divisors, (moebius (q / d) : ℂ) * (sqfreeDensity q d : ℂ)) =
        ∑' n : ℕ, if 1 ≤ n then ((moebius n : ℂ) / ((n : ℂ) ^ 2 * (q : ℂ))) *
          (∑ d ∈ q.divisors, if Squarefree d ∧ Nat.gcd (n ^ 2) q ∣ d then
            (moebius (q / d) : ℂ) * (Nat.gcd (n ^ 2) q : ℂ) else 0) else 0 := by
    rw [Finset.sum_congr rfl hd_expand, ← Summable.tsum_finsetSum htermDN_summable]
    refine tsum_congr fun n ↦ ?_
    by_cases hn1 : 1 ≤ n
    · rw [ite_eq_left hn1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_; dsimp [termDN]
      by_cases h2 : Squarefree d ∧ Nat.gcd (n ^ 2) q ∣ d
      · rw [ite_eq_left ⟨hn1, h2⟩, ite_eq_left h2]; ring
      · rw [ite_eq_right (fun h ↦ h2 h.2), ite_eq_right h2, mul_zero]
    · rw [ite_eq_right hn1]
      exact Finset.sum_eq_zero fun d _ ↦ by dsimp [termDN]; simp [hn1]
  -- Step 3: Split into cubefree `q` vs. non-cubefree `q` (`p₀ ^ 3 ∣ q`), where both sides vanish.
  rw [hgroup, hswap]
  by_cases hcf : ∀ p ∈ q.primeFactors, q.factorization p ≤ 2
  · exact sum_stdExp_mul_sqfreeDensity_cubefree hq hcf
  · push Not at hcf
    obtain ⟨p₀, hp₀, hp₀_ge⟩ := hcf
    have hzero : (∑' n : ℕ, if 1 ≤ n then ((moebius n : ℂ) / ((n : ℂ) ^ 2 * (q : ℂ))) *
        (∑ d ∈ q.divisors, if Squarefree d ∧ Nat.gcd (n ^ 2) q ∣ d then
          (moebius (q / d) : ℂ) * (Nat.gcd (n ^ 2) q : ℂ) else 0) else 0) = 0 := by
      have hfun0 : (fun n : ℕ ↦ if 1 ≤ n then ((moebius n : ℂ) / ((n : ℂ) ^ 2 * (q : ℂ))) *
            (∑ d ∈ q.divisors, if Squarefree d ∧ Nat.gcd (n ^ 2) q ∣ d then
              (moebius (q / d) : ℂ) * (Nat.gcd (n ^ 2) q : ℂ) else 0) else 0) =
          fun _ ↦ 0 := funext fun n ↦ by
        split_ifs with hn1
        · suffices hsum0 : (∑ d ∈ q.divisors, if Squarefree d ∧ Nat.gcd (n ^ 2) q ∣ d then
              (moebius (q / d) : ℂ) * (Nat.gcd (n ^ 2) q : ℂ) else 0) = 0 by rw [hsum0, mul_zero]
          refine Finset.sum_eq_zero fun d hd ↦ ?_
          split_ifs with hsd
          · have hd_dvd := Nat.dvd_of_mem_divisors hd
            have hnsq_qd : ¬ Squarefree (q / d) := fun hsq_qd ↦ by
              have h1 := hsd.1.natFactorization_le_one p₀
              have h2 := hsq_qd.natFactorization_le_one p₀
              have hqd0 : q / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hq hd_dvd)
                (Nat.pos_of_ne_zero hsd.1.ne_zero)).ne'
              have hadd : q.factorization p₀ = d.factorization p₀ + (q / d).factorization p₀ := by
                rw [← Finsupp.add_apply, ← Nat.factorization_mul hsd.1.ne_zero hqd0,
                  Nat.mul_div_cancel' hd_dvd]
              omega
            simp [moebius_eq_zero_of_not_squarefree hnsq_qd]
          · rfl
        · rfl
      rw [hfun0, tsum_zero]
    have hG0 : vaughanSqfreeG q = 0 := by
      rw [vaughanSqfreeG_def, ite_eq_right (by omega)]
      exact Finset.prod_eq_zero hp₀ (ite_eq_right (by omega))
    rw [hzero, hG0, Complex.ofReal_zero, mul_zero]

end ExponentialSum

/-! ### Concrete Witnesses -/

section Witnesses

/-- Concrete witness: `vaughanSqfreeG 2 = -1 / 3`. -/
theorem vaughanSqfreeG_two : vaughanSqfreeG 2 = -1 / 3 := by
  rw [vaughanSqfreeG_prime Nat.prime_two]; norm_num

/-- Concrete witness: `vaughanSqfreeG 4 = -1 / 3`. -/
theorem vaughanSqfreeG_four : vaughanSqfreeG 4 = -1 / 3 := by
  rw [show (4 : ℕ) = 2 ^ 2 by decide, vaughanSqfreeG_prime_sq Nat.prime_two]; norm_num

/-- Concrete witness: `vaughanSqfreeG 8 = 0`. -/
theorem vaughanSqfreeG_eight : vaughanSqfreeG 8 = 0 := by
  rw [show (8 : ℕ) = 2 ^ 3 by decide]
  exact vaughanSqfreeG_prime_pow_ge_three Nat.prime_two (by decide)

/-- Concrete witness: there are `4` odd squarefree integers in `[1, 10]` (`1, 3, 5, 7`). -/
theorem sqfreeCountMod_ten_two_one : sqfreeCountMod 10 2 1 = 4 := by
  rw [sqfreeCountMod_eq_sum_sqfree, Nat.floor_ofNat,
    show (Finset.Icc 1 10).filter (fun n ↦ n ≡ 1 [MOD 2]) = {1, 3, 5, 7, 9} by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  have h1 : sqfree 1 = 1 := isMultiplicative_sqfree.map_one
  have h3 : sqfree 3 = 1 := sqfree_apply_prime Nat.prime_three
  have h5 : sqfree 5 = 1 := sqfree_apply_prime (by decide)
  have h7 : sqfree 7 = 1 := sqfree_apply_prime (by decide)
  have h9 : sqfree 9 = 0 := by
    rw [show (9 : ℕ) = 3 ^ 2 by decide, sqfree_apply_prime_pow Nat.prime_three (by decide)]; simp
  rw [h1, h3, h5, h7, h9]; norm_num

/-- Degenerate modulus/residue witness: `sqfreeCountMod 10 4 0 = 0` since `4` is not squarefree. -/
theorem sqfreeCountMod_ten_four_zero : sqfreeCountMod 10 4 0 = 0 :=
  sqfreeCountMod_eq_zero_of_not_squarefree_gcd 10 (by decide)

/-- Special-value witness at `q = 1`: the overall density of squarefree integers is `6 / π^2`. -/
theorem sqfreeDensity_one_one : sqfreeDensity 1 1 = 6 / Real.pi ^ 2 := by
  have h := sum_stdExp_mul_sqfreeDensity (q := 1) le_rfl
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one, CircleMethod.stdExp_one,
    one_mul, vaughanSqfreeG_one, Complex.ofReal_one, mul_one] at h
  have hR : sqfreeDensity 1 1 = (Real.pi ^ 2 / 6 : ℝ)⁻¹ :=
    Complex.ofReal_injective (by simpa using h)
  rw [hR, inv_div]

/-- Concrete witness for Vaughan's exponential-sum identity at `q = 2`. -/
theorem sum_stdExp_mul_sqfreeDensity_two :
    (sqfreeDensity 2 2 : ℂ) - (sqfreeDensity 2 1 : ℂ) = -((Real.pi ^ 2 / 6 : ℝ)⁻¹ : ℂ) / 3 := by
  have h := sum_stdExp_mul_sqfreeDensity (q := 2) (by decide)
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide), vaughanSqfreeG_two] at h
  have h1 : CircleMethod.stdExp ((1 : ℕ) / (2 : ℕ) : ℝ) = -1 := by
    rw [show ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, CircleMethod.stdExp_def]
    push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  have h2 : CircleMethod.stdExp ((2 : ℕ) / (2 : ℕ) : ℝ) = 1 := by
    rw [show ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 1 by norm_num, CircleMethod.stdExp_one]
  rw [h1, h2] at h
  push_cast at h ⊢
  linear_combination h

end Witnesses

end ArithmeticFunction

