/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.NumberTheory.EulerProduct.HarmonicInterval
import PaperLib.NumberTheory.Sieve.IntervalDivisorFree
import PaperLib.NumberTheory.Sieve.MultiplicativeUpperBound

/-!
# Restricted Prime-Factor Counting with Multiplicity and Poisson Upper Bounds

Defines the restricted prime-factor counting function with multiplicity
`PaperLib.ArithmeticFunction.cardFactorsIn` (`Ω(n; S)`) and the restricted prime reciprocal sum
`PaperLib.ArithmeticFunction.primeRecipSumIn` (`S(x) = ∑_{p ≤ x, p ∈ S} 1 / p`), establishes their
algebraic, monotonicity, and Mertens interval approximation properties, and proves the uniform
Halász–Rankin Poisson upper tail bound for `Ω(n; (U, V])` on `e < U < V ≤ x` and `B ∈ [0, 1)`,
all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.ArithmeticFunction.cardFactorsIn`: restricted prime-factor counting function with
  multiplicity `Ω(n; S)`.
* `PaperLib.ArithmeticFunction.primeRecipSumIn`: truncated restricted prime reciprocal sum
  `∑_{p ≤ x, p ∈ S} 1 / p`.

## Main results

* `PaperLib.ArithmeticFunction.isCompletelyAdditive_cardFactorsIn`: complete additivity of
  `cardFactorsIn S`, together with prime-power evaluation (`cardFactorsIn_apply_prime_pow`) and
  additivity over disjoint prime sets (`cardFactorsIn_union_of_disjoint`).
* `PaperLib.ArithmeticFunction.abs_primeRecipSumIn_Ioc_sub_log_div_le`: Mertens interval
  approximation for `primeRecipSumIn {p : ℕ | U < (p : ℝ) ∧ (p : ℝ) ≤ V} x` on `2 ≤ U ≤ V ≤ x`.
* `PaperLib.ArithmeticFunction.exists_card_filter_cardFactorsIn_Ioc_le`: uniform Halász–Rankin
  Poisson-type upper tail bound for `#{1 ≤ n ≤ x : Ω(n; (U, V]) ≤ B * log (log V / log U)}`.

## References

* K. Alladi, *The Turán–Kubilius inequality for integers without large prime factors*, J. Reine
  Angew. Math. 335 (1982), 180–196, doi:10.1515/crll.1982.335.180.
* G. Halász, *Über die Mittelwerte multiplikativer zahlentheoretischer Funktionen*, Acta Math.
  Acad. Sci. Hungar. 19 (1968), 365–403, doi:10.1007/bf01894515.
* R. R. Hall and G. Tenenbaum, *Divisors*, Cambridge University Press, 1988,
  doi:10.1017/cbo9780511566004.
* A. Hildebrand and G. Tenenbaum, *Integers without large prime factors*, J. Théor. Nombres
  Bordeaux 5 (1993), 411–484, doi:10.5802/jtnb.101.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed., American
  Mathematical Society, 2015, doi:10.1090/gsm/163.

## Tags

arithmetic function, prime factors, restricted prime reciprocal sum, Halász–Rankin bound,
Mertens estimate
-/

public section

open Filter Finset
open scoped BigOperators ArithmeticFunction.Omega

namespace PaperLib.ArithmeticFunction

section CardFactorsIn

/-- Number of prime factors of `n` belonging to `S : Set ℕ`, counted with multiplicity
(`0 ↦ 0`). -/
@[expose] noncomputable def cardFactorsIn (S : Set ℕ) : ArithmeticFunction ℕ where
  toFun n := ∑ p ∈ n.primeFactors, S.indicator (fun q ↦ n.factorization q) p
  map_zero' := by simp

/-- Unfolding formula for `cardFactorsIn S`. -/
lemma cardFactorsIn_def (S : Set ℕ) :
    cardFactorsIn S =
      ⟨fun n ↦ ∑ p ∈ n.primeFactors, S.indicator (fun q ↦ n.factorization q) p, by simp⟩ :=
  rfl

/-- Evaluation formula for `cardFactorsIn S n`. -/
lemma cardFactorsIn_apply (S : Set ℕ) (n : ℕ) :
    cardFactorsIn S n = ∑ p ∈ n.primeFactors, S.indicator (fun q ↦ n.factorization q) p :=
  rfl

/-- Evaluating `cardFactorsIn S` at `0` gives `0`. -/
lemma cardFactorsIn_apply_zero (S : Set ℕ) : cardFactorsIn S 0 = 0 := by simp

/-- Evaluating `cardFactorsIn S` at `1` gives `0`. -/
@[simp]
lemma cardFactorsIn_apply_one (S : Set ℕ) : cardFactorsIn S 1 = 0 := by
  simp [cardFactorsIn_apply]

/-- Express `cardFactorsIn S n` as a filtered sum of `n.factorization p` over `n.primeFactors`. -/
theorem cardFactorsIn_eq_sum_filter (S : Set ℕ) [DecidablePred (· ∈ S)] (n : ℕ) :
    cardFactorsIn S n = ∑ p ∈ n.primeFactors.filter (· ∈ S), n.factorization p := by
  rw [cardFactorsIn_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ ↦ by
    by_cases hp : p ∈ S <;> simp [Set.indicator, hp]

/-- Evaluation of `cardFactorsIn S` at a prime `p`. -/
@[simp]
theorem cardFactorsIn_apply_prime {S : Set ℕ} {p : ℕ} (hp : p.Prime) :
    cardFactorsIn S p = S.indicator (1 : ℕ → ℕ) p := by
  by_cases hpS : p ∈ S <;> simp [cardFactorsIn_apply, hp.primeFactors, hp.factorization_self, hpS]

/-- Evaluation of `cardFactorsIn S` at a prime power `p ^ k`. -/
@[simp]
theorem cardFactorsIn_apply_prime_pow {S : Set ℕ} {p k : ℕ} (hp : p.Prime) :
    cardFactorsIn S (p ^ k) = k * S.indicator (1 : ℕ → ℕ) p := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [cardFactorsIn_apply, Nat.primeFactors_pow p hk, hp.primeFactors, Finset.sum_singleton]
    by_cases hS : p ∈ S
    · simp [Set.indicator, hS, Nat.factorization_pow, hp.factorization_self]
    · simp [Set.indicator, hS]

/-- Restricting `cardFactorsIn` to `Set.univ` recovers `Ω`. -/
@[simp, grind =]
theorem cardFactorsIn_univ_eq_cardFactors : cardFactorsIn Set.univ = Ω := by
  ext n
  rcases eq_or_ne n 0 with rfl | _
  · simp
  · rw [cardFactorsIn_apply, ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
      Nat.support_factorization]
    simp only [Set.indicator_univ]

/-- Restricting `cardFactorsIn` to the empty set yields `0`. -/
@[simp, grind =]
theorem cardFactorsIn_empty : cardFactorsIn ∅ = 0 := by
  ext n; simp [cardFactorsIn_apply]

/-- Monotonicity of `cardFactorsIn` in the subset `S : Set ℕ`. -/
theorem cardFactorsIn_mono {S T : Set ℕ} (hST : S ⊆ T) (n : ℕ) :
    cardFactorsIn S n ≤ cardFactorsIn T n := by
  rw [cardFactorsIn_apply, cardFactorsIn_apply]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  by_cases hp : p ∈ S <;> simp [Set.indicator, hp, fun h ↦ hST h]

/-- Upper bound `cardFactorsIn S n ≤ Ω n`. -/
theorem cardFactorsIn_le_cardFactors (S : Set ℕ) (n : ℕ) :
    cardFactorsIn S n ≤ Ω n := by
  simpa using cardFactorsIn_mono (Set.subset_univ S) n

private lemma sum_indicator_factorization_eq {S : Set ℕ} {m k : ℕ}
    (hsub : m.primeFactors ⊆ k.primeFactors) :
    ∑ p ∈ k.primeFactors, S.indicator (fun q ↦ m.factorization q) p = cardFactorsIn S m := by
  rw [cardFactorsIn_apply]
  refine (Finset.sum_subset hsub fun p _ hp ↦ ?_).symm
  rw [← Nat.support_factorization] at hp
  simp [Finsupp.notMem_support_iff.mp hp]

/-- Complete additivity of `cardFactorsIn S` on nonzero naturals. -/
theorem cardFactorsIn_mul (S : Set ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    cardFactorsIn S (m * n) = cardFactorsIn S m + cardFactorsIn S n := by
  rw [cardFactorsIn_apply]
  have hsplit :
      ∑ p ∈ (m * n).primeFactors, S.indicator (fun q ↦ (m * n).factorization q) p =
        ∑ p ∈ (m * n).primeFactors,
          (S.indicator (fun q ↦ m.factorization q) p +
            S.indicator (fun q ↦ n.factorization q) p) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp_rw [Nat.factorization_mul hm hn, Finsupp.coe_add, Pi.add_apply]
    by_cases hp : p ∈ S <;> simp [Set.indicator, hp]
  rw [hsplit, Finset.sum_add_distrib,
    sum_indicator_factorization_eq (Nat.primeFactors_mul hm hn ▸ Finset.subset_union_left),
    sum_indicator_factorization_eq (Nat.primeFactors_mul hm hn ▸ Finset.subset_union_right)]

/-- `cardFactorsIn S` is a completely additive arithmetic function. -/
theorem isCompletelyAdditive_cardFactorsIn (S : Set ℕ) :
    (cardFactorsIn S).IsCompletelyAdditive :=
  ArithmeticFunction.isCompletelyAdditive_iff.mpr ⟨cardFactorsIn_apply_one S, fun hm hn ↦
    cardFactorsIn_mul S hm hn⟩

/-- Power evaluation of `cardFactorsIn S`. -/
theorem cardFactorsIn_pow (S : Set ℕ) (m k : ℕ) :
    cardFactorsIn S (m ^ k) = k * cardFactorsIn S m := by
  rcases eq_or_ne m 0 with rfl | hm
  · rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [zero_pow hk]
  · exact (isCompletelyAdditive_cardFactorsIn S).map_pow hm k

/-- Additivity of `cardFactorsIn` over disjoint prime sets. -/
theorem cardFactorsIn_union_of_disjoint {S T : Set ℕ} (hST : Disjoint S T) (n : ℕ) :
    cardFactorsIn (S ∪ T) n = cardFactorsIn S n + cardFactorsIn T n := by
  simp only [cardFactorsIn_apply, Set.indicator_union_of_disjoint hST, Finset.sum_add_distrib]

/-- Divisibility monotonicity: if `d ∣ n` and `n ≠ 0`, then `cardFactorsIn S d ≤ cardFactorsIn S n`.
-/
theorem cardFactorsIn_le_of_dvd {S : Set ℕ} {d n : ℕ} (hd : d ∣ n) (hn : n ≠ 0) :
    cardFactorsIn S d ≤ cardFactorsIn S n := by
  obtain ⟨k, rfl⟩ := hd
  rw [cardFactorsIn_mul S (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  exact Nat.le_add_right _ _

end CardFactorsIn

section PrimeRecipSumIn

/-- Truncated sum of reciprocals of primes up to `x` lying in `S : Set ℕ`:
`S(x) = ∑_{p ≤ x, p ∈ S} 1 / p`. -/
@[expose] noncomputable def primeRecipSumIn (S : Set ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, S.indicator (fun q ↦ (1 : ℝ) / (q : ℝ)) p

/-- Unfolding formula for `primeRecipSumIn S x`. -/
lemma primeRecipSumIn_def (S : Set ℕ) (x : ℝ) :
    primeRecipSumIn S x =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, S.indicator (fun q ↦ (1 : ℝ) / (q : ℝ)) p :=
  rfl

/-- Filtered finset expression for `primeRecipSumIn`. -/
theorem primeRecipSumIn_eq_sum_filter (S : Set ℕ) [DecidablePred (· ∈ S)] (x : ℝ) :
    primeRecipSumIn S x = ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (· ∈ S), (1 : ℝ) / (p : ℝ) := by
  rw [primeRecipSumIn_def, Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ ↦ by
    by_cases hp : p ∈ S <;> simp [Set.indicator, hp]

/-- `primeRecipSumIn S x = 0` when `x < 2`. -/
theorem primeRecipSumIn_of_lt_two (S : Set ℕ) {x : ℝ} (hx : x < 2) :
    primeRecipSumIn S x = 0 := by
  rw [primeRecipSumIn_def]
  have hfloor : ⌊x⌋₊ < 2 := (Nat.floor_lt' (by norm_num)).mpr hx
  have hempty : Nat.primesLE ⌊x⌋₊ = ∅ := by
    ext p
    simp only [Nat.mem_primesLE, Finset.notMem_empty, iff_false, not_and]
    intro hle hp
    have := hp.two_le
    omega
  simp [hempty]

/-- Nonnegativity of `primeRecipSumIn S x`. -/
theorem primeRecipSumIn_nonneg (S : Set ℕ) (x : ℝ) : 0 ≤ primeRecipSumIn S x := by
  rw [primeRecipSumIn_def]
  exact Finset.sum_nonneg fun p _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) p

/-- Monotonicity of `primeRecipSumIn S x` in `x`. -/
@[gcongr]
theorem primeRecipSumIn_mono_right (S : Set ℕ) {x y : ℝ} (hxy : x ≤ y) :
    primeRecipSumIn S x ≤ primeRecipSumIn S y := by
  rw [primeRecipSumIn_def, primeRecipSumIn_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono (Nat.floor_mono hxy)) ?_
  intro p _ _
  exact Set.indicator_nonneg (fun _ _ ↦ by positivity) p

/-- Monotonicity of `primeRecipSumIn S x` in `S`. -/
@[gcongr]
theorem primeRecipSumIn_mono_left {S T : Set ℕ} (hST : S ⊆ T) (x : ℝ) :
    primeRecipSumIn S x ≤ primeRecipSumIn T x := by
  rw [primeRecipSumIn_def, primeRecipSumIn_def]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  by_cases hpS : p ∈ S
  · simp [Set.indicator, hpS, hST hpS]
  · by_cases hpT : p ∈ T <;> simp [Set.indicator, hpS, hpT]

/-- Additivity of `primeRecipSumIn` over disjoint sets `S, T`. -/
theorem primeRecipSumIn_union_of_disjoint {S T : Set ℕ} (hST : Disjoint S T) (x : ℝ) :
    primeRecipSumIn (S ∪ T) x = primeRecipSumIn S x + primeRecipSumIn T x := by
  simp only [primeRecipSumIn_def, Set.indicator_union_of_disjoint hST, Finset.sum_add_distrib]

/-- Mertens interval approximation for `primeRecipSumIn {p | U < p ∧ p ≤ V} x` when
`2 ≤ U ≤ V ≤ x`. -/
theorem abs_primeRecipSumIn_Ioc_sub_log_div_le {U V x : ℝ} (hU : 2 ≤ U) (hUV : U ≤ V)
    (hVx : V ≤ x) :
    |primeRecipSumIn {p : ℕ | U < (p : ℝ) ∧ (p : ℝ) ≤ V} x - Real.log (Real.log V / Real.log U)| ≤
      30 / Real.log U := by
  classical
  have hS_eq :
      primeRecipSumIn {p : ℕ | U < (p : ℝ) ∧ (p : ℝ) ≤ V} x =
        ∑ p ∈ (Finset.Icc 1 ⌊V⌋₊).filter Nat.Prime \ (Finset.Icc 1 ⌊U⌋₊).filter Nat.Prime,
          (1 / (p : ℝ)) := by
    rw [primeRecipSumIn_eq_sum_filter]
    refine Finset.sum_congr ?_ fun p _ ↦ rfl
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_sdiff, Finset.mem_Icc,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_, hpr⟩, hUp, hpV⟩
      have hUp_not : ¬ p ≤ ⌊U⌋₊ := by
        intro hle
        exact not_le_of_gt hUp ((Nat.cast_le.mpr hle).trans (Nat.floor_le (by linarith)))
      exact ⟨⟨⟨hpr.pos, Nat.le_floor hpV⟩, hpr⟩, fun h ↦ hUp_not h.1.2⟩
    · rintro ⟨⟨⟨_, hpV⟩, hpr⟩, hnot⟩
      have hUp : U < (p : ℝ) := by
        by_contra hle
        push Not at hle
        exact hnot ⟨⟨hpr.pos, Nat.le_floor hle⟩, hpr⟩
      have hpV_real : (p : ℝ) ≤ V := (Nat.cast_le.mpr hpV).trans (Nat.floor_le (by linarith))
      exact ⟨⟨Nat.le_floor (hpV_real.trans hVx), hpr⟩, hUp, hpV_real⟩
  rw [hS_eq]
  exact EulerProduct.abs_sum_sdiff_prime_one_div_sub_log_div_le hU hUV

end PrimeRecipSumIn

section PoissonUpperBound

private lemma sum_Icc_two_one_div_sub_eq {N : ℕ} (hN : 2 ≤ N) :
    ∑ k ∈ Finset.Icc 2 N, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 - 1 / (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [show Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) from by
      ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega]
    rw [Finset.sum_insert (by simp), ih]
    push_cast
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast by omega
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    field_simp [hm_pos.ne', hm1.ne']
    ring

private lemma sum_primesLE_one_div_sq_le_one (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
  have hsub : Nat.primesLE N ⊆ Finset.Icc 2 N := fun p hp ↦
    Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).two_le, (Nat.mem_primesLE.mp hp).1⟩
  have hprime_le :
      ∑ p ∈ Nat.primesLE N, (1 : ℝ) / (p : ℝ) ^ 2 ≤
        ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / (k : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hsq_le_tel :
      ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤
        ∑ k ∈ Finset.Icc 2 N, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hmul : (k : ℝ) * ((k : ℝ) - 1) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hdiff : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
      field_simp [show (k : ℝ) ≠ 0 by linarith, show (k : ℝ) - 1 ≠ 0 by linarith]
      ring
    rw [hdiff]
    exact one_div_le_one_div_of_le (by nlinarith) hmul
  have htel : ∑ k ∈ Finset.Icc 2 N, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) ≤ 1 := by
    by_cases hN : N < 2
    · have : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
      simp [this]
    · push Not at hN
      rw [sum_Icc_two_one_div_sub_eq hN]
      linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
  exact hprime_le.trans (hsq_le_tel.trans htel)

private lemma neg_log_one_sub_le_add_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    -Real.log (1 - t) ≤ t + t ^ 2 := by
  let g : ℝ → ℝ := fun u ↦ u + u ^ 2 + Real.log (1 - u)
  have hderiv : ∀ u ∈ interior (Set.Icc (0 : ℝ) (1 / 2)),
      HasDerivWithinAt g (1 + 2 * u - 1 / (1 - u))
        (interior (Set.Icc (0 : ℝ) (1 / 2))) u := by
    intro u hu
    have hu' := interior_subset hu
    have hu1 : 1 - u ≠ 0 := by linarith [hu'.2]
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - u)) u := by
      have hc : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
      convert hc.log hu1 using 1
    have hpoly : HasDerivAt (fun x : ℝ ↦ x + x ^ 2) (1 + 2 * u) u := by
      simpa using (hasDerivAt_id u).fun_add (hasDerivAt_pow 2 u)
    have hg : HasDerivAt g (1 + 2 * u - 1 / (1 - u)) u := by
      convert hpoly.fun_add hlog using 1
      ring
    exact hg.hasDerivWithinAt
  have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2)) ?_ hderiv ?_
    · refine (continuousOn_id.add (continuousOn_pow 2)).add ?_
      exact ContinuousOn.log (continuousOn_const.sub continuousOn_id)
        fun u hu ↦ by linarith [hu.2]
    · intro u hu
      have hu' := interior_subset hu
      have h1u : 0 < 1 - u := by linarith [hu'.2]
      have hval : 1 + 2 * u - 1 / (1 - u) = u * (1 - 2 * u) / (1 - u) := by
        field_simp [h1u.ne']
        ring
      rw [hval]
      exact div_nonneg (mul_nonneg hu'.1 (by linarith [hu'.2])) h1u.le
  have hg0 : g 0 ≤ g t := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  have : g 0 = 0 := by simp [g]
  dsimp [g] at hg0
  linarith

private lemma prod_one_sub_weight_split (P : Finset ℕ) (pred : ℕ → Prop)
    [DecidablePred pred] (B : ℝ)
    (hprime : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, (1 - (if pred p then B else 1) / (p : ℝ))⁻¹) =
      (∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) *
        ∏ p ∈ P.filter pred, ((1 - 1 / (p : ℝ)) / (1 - B / (p : ℝ))) := by
  let S : Finset ℕ := P.filter pred
  have hprod_S :
      ∏ p ∈ P, (1 - (if pred p then B else 1) / (p : ℝ))⁻¹ =
        (∏ p ∈ S, (1 - B / (p : ℝ))⁻¹) * ∏ p ∈ P \ S, (1 - 1 / (p : ℝ))⁻¹ := by
    rw [← Finset.prod_sdiff (Finset.filter_subset pred P), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      split_ifs with h
      · rfl
      · exact False.elim (h (Finset.mem_filter.mp hp).2)
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      split_ifs with h
      · exact False.elim ((Finset.mem_sdiff.mp hp).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, h⟩))
      · rfl
  have hprod_one :
      ∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹ =
        (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) * ∏ p ∈ P \ S, (1 - 1 / (p : ℝ))⁻¹ := by
    rw [← Finset.prod_sdiff (Finset.filter_subset pred P), mul_comm]
  rw [hprod_S, hprod_one]
  have hcongr :
      (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) * (∏ p ∈ S, ((1 - 1 / (p : ℝ)) / (1 - B / (p : ℝ)))) =
        ∏ p ∈ S, (1 - B / (p : ℝ))⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hprime p (Finset.mem_filter.mp hp).1).two_le
    have h1p : 1 - 1 / (p : ℝ) ≠ 0 := by linarith [one_div_le_one_div_of_le two_pos hp2]
    calc
      (1 - 1 / (p : ℝ))⁻¹ * ((1 - 1 / (p : ℝ)) / (1 - B / (p : ℝ)))
          = ((1 - 1 / (p : ℝ))⁻¹ * (1 - 1 / (p : ℝ))) / (1 - B / (p : ℝ)) := by rw [mul_div_assoc]
      _ = 1 / (1 - B / (p : ℝ)) := by rw [inv_mul_cancel₀ h1p]
      _ = (1 - B / (p : ℝ))⁻¹ := one_div _
  rw [← hcongr]
  ring

private lemma one_sub_div_one_sub_mul_le_exp {p : ℕ} (hp2 : (2 : ℝ) ≤ p) {B : ℝ}
    (hB0 : 0 ≤ B) (hB1 : B < 1) :
    (1 - 1 / (p : ℝ)) / (1 - B / (p : ℝ)) ≤
      Real.exp (-(1 - B) * (1 / (p : ℝ)) + 1 / (p : ℝ) ^ 2) := by
  have h1p_pos : 0 < 1 - 1 / (p : ℝ) := by linarith [one_div_le_one_div_of_le two_pos hp2]
  have hBp_le : B / (p : ℝ) ≤ 1 / 2 := div_le_div₀ zero_le_one hB1.le two_pos hp2
  have hBp_pos : 0 < 1 - B / (p : ℝ) := by linarith
  rw [← Real.exp_log (div_pos h1p_pos hBp_pos)]
  apply Real.exp_le_exp.mpr
  rw [Real.log_div h1p_pos.ne' hBp_pos.ne']
  have hlog1 : Real.log (1 - 1 / (p : ℝ)) ≤ -1 / (p : ℝ) := by
    rw [neg_div]
    linarith [Real.log_le_sub_one_of_pos h1p_pos]
  have hlog2 : -Real.log (1 - B / (p : ℝ)) ≤ B / (p : ℝ) + (B / (p : ℝ)) ^ 2 :=
    neg_log_one_sub_le_add_sq (by positivity) hBp_le
  have hBsq : (B / (p : ℝ)) ^ 2 ≤ 1 / (p : ℝ) ^ 2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  linarith [show -(1 - B) * (1 / (p : ℝ)) = -1 / (p : ℝ) + B / (p : ℝ) by ring]

private lemma prod_one_sub_div_one_sub_mul_le {U V x B : ℝ}
    (hU : Real.exp 1 < U) (hUV : U < V) (hVx : V ≤ x) (hB0 : 0 ≤ B) (hB1 : B < 1) :
    (∏ p ∈ Nat.primesLE ⌊x⌋₊,
        (1 - (if U < (p : ℝ) ∧ (p : ℝ) ≤ V then B else 1) / (p : ℝ))⁻¹) ≤
      Real.exp 38 * Real.log x * (Real.log V / Real.log U) ^ (-(1 - B)) := by
  classical
  let P : Finset ℕ := Nat.primesLE ⌊x⌋₊
  let pred : ℕ → Prop := fun p ↦ U < (p : ℝ) ∧ (p : ℝ) ≤ V
  let S : Finset ℕ := P.filter pred
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hU2 : 2 ≤ U := (he_gt2.trans hU).le
  have hx2 : 2 ≤ x := hU2.trans (hUV.le.trans hVx)
  have hlogU_gt1 : 1 < Real.log U := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hU
  have hratio_gt1 : 1 < Real.log V / Real.log U :=
    (one_lt_div (by positivity)).mpr (Real.log_lt_log (by linarith) hUV)
  -- Step 1: factor the Euler product into the full Mertens product and the `(U, V]` ratio.
  have hfac_split :
      (∏ p ∈ P, (1 - (if U < (p : ℝ) ∧ (p : ℝ) ≤ V then B else 1) / (p : ℝ))⁻¹) =
        (∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) *
          ∏ p ∈ S, ((1 - 1 / (p : ℝ)) / (1 - B / (p : ℝ))) :=
    prod_one_sub_weight_split P pred B fun p hp ↦ Nat.prime_of_mem_primesLE hp
  -- Step 2: apply Mertens's product bound on `p ≤ x`.
  have hmertens : ∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹ ≤ Real.exp 7 * Real.log x := by
    rw [Finset.prod_inv_distrib]
    exact Nat.inv_prod_primesLE_floor_one_sub_inv_le hx2
  -- Step 3: bound the `(U, V]` product using Mertens's interval sum and `∑ 1 / p^2 ≤ 1`.
  have hS_bound :
      ∏ p ∈ S, ((1 - 1 / (p : ℝ)) / (1 - B / (p : ℝ))) ≤
        Real.exp 31 * (Real.log V / Real.log U) ^ (-(1 - B)) := by
    have hprod_le :
        ∏ p ∈ S, ((1 - 1 / (p : ℝ)) / (1 - B / (p : ℝ))) ≤
          Real.exp (∑ p ∈ S, (-(1 - B) * (1 / (p : ℝ)) + 1 / (p : ℝ) ^ 2)) := by
      rw [Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
      · have hp2 : (2 : ℝ) ≤ p := by
          exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).two_le
        have h1p_pos : 0 < 1 - 1 / (p : ℝ) := by linarith [one_div_le_one_div_of_le two_pos hp2]
        have hBp_pos : 0 < 1 - B / (p : ℝ) := by
          have : B / (p : ℝ) ≤ 1 / 2 := div_le_div₀ zero_le_one hB1.le two_pos hp2
          linarith
        exact (div_pos h1p_pos hBp_pos).le
      · have hp2 : (2 : ℝ) ≤ p := by
          exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).two_le
        exact one_sub_div_one_sub_mul_le_exp hp2 hB0 hB1
    have hsum_S_eq :
        ∑ p ∈ S, (1 / (p : ℝ)) =
          primeRecipSumIn {p : ℕ | U < (p : ℝ) ∧ (p : ℝ) ≤ V} x := by
      rw [primeRecipSumIn_eq_sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext p
      simp [S, P, pred, Set.mem_ofPred_eq]
    have hS_lower : Real.log (Real.log V / Real.log U) - 30 ≤ ∑ p ∈ S, (1 / (p : ℝ)) := by
      rw [hsum_S_eq]
      have hM := abs_primeRecipSumIn_Ioc_sub_log_div_le hU2 hUV.le hVx
      have h30 : 30 / Real.log U ≤ 30 := div_le_self (by norm_num) hlogU_gt1.le
      linarith [(abs_le.mp hM).1]
    have hsq_bound : ∑ p ∈ S, (1 / (p : ℝ) ^ 2) ≤ 1 := by
      calc
        ∑ p ∈ S, (1 / (p : ℝ) ^ 2)
            ≤ ∑ p ∈ P, (1 / (p : ℝ) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset pred P) fun _ _ _ ↦ by
                positivity
        _ ≤ 1 := sum_primesLE_one_div_sq_le_one ⌊x⌋₊
    have hexp_bound :
        ∑ p ∈ S, (-(1 - B) * (1 / (p : ℝ)) + 1 / (p : ℝ) ^ 2) ≤
          31 - (1 - B) * Real.log (Real.log V / Real.log U) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1B : 0 ≤ 1 - B := by linarith
      have h1B_le : 1 - B ≤ 1 := by linarith
      nlinarith [h1B, h1B_le]
    calc
      ∏ p ∈ S, ((1 - 1 / (p : ℝ)) / (1 - B / (p : ℝ)))
          ≤ Real.exp (∑ p ∈ S, (-(1 - B) * (1 / (p : ℝ)) + 1 / (p : ℝ) ^ 2)) := hprod_le
      _ ≤ Real.exp (31 - (1 - B) * Real.log (Real.log V / Real.log U)) :=
          Real.exp_le_exp.mpr hexp_bound
      _ = Real.exp 31 * (Real.log V / Real.log U) ^ (-(1 - B)) := by
          rw [sub_eq_add_neg, Real.exp_add,
            Real.rpow_def_of_pos (zero_lt_one.trans hratio_gt1)]
          congr 2
          ring
  -- Step 4: combine both Euler-product factors.
  calc
    (∏ p ∈ P, (1 - (if U < (p : ℝ) ∧ (p : ℝ) ≤ V then B else 1) / (p : ℝ))⁻¹)
        = (∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) *
            ∏ p ∈ S, ((1 - 1 / (p : ℝ)) / (1 - B / (p : ℝ))) := hfac_split
    _ ≤ (Real.exp 7 * Real.log x) *
          (Real.exp 31 * (Real.log V / Real.log U) ^ (-(1 - B))) :=
        mul_le_mul hmertens hS_bound
          (Finset.prod_nonneg fun p hp ↦ by
            have hp2 : (2 : ℝ) ≤ p := by
              exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).two_le
            have h1p : 0 ≤ 1 - 1 / (p : ℝ) := by linarith [one_div_le_one_div_of_le two_pos hp2]
            have hBp : 0 < 1 - B / (p : ℝ) := by
              have : B / (p : ℝ) ≤ 1 / 2 := div_le_div₀ zero_le_one hB1.le two_pos hp2
              linarith
            exact div_nonneg h1p hBp.le)
          (mul_nonneg (Real.exp_pos 7).le (Real.log_nonneg (by linarith)))
    _ = Real.exp 38 * Real.log x * (Real.log V / Real.log U) ^ (-(1 - B)) := by
        rw [show (38 : ℝ) = 7 + 31 by norm_num, Real.exp_add]; ring

private lemma log_le_two_sqrt {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hx_pos : 0 < x := by linarith
  have hsqrt : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx_pos)
  have hlog : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx_pos.le]; ring
  linarith

private lemma phi_pos_and_le_one {B : ℝ} (hB0 : 0 ≤ B) (hB1 : B < 1) :
    0 < B * Real.log B - B + 1 ∧ B * Real.log B - B + 1 ≤ 1 := by
  rcases eq_or_lt_of_le hB0 with rfl | hB_pos
  · norm_num
  · constructor
    · have hlt : Real.log B⁻¹ < B⁻¹ - 1 :=
        Real.log_lt_sub_one_of_pos (inv_pos.mpr hB_pos) (inv_ne_one.mpr hB1.ne)
      rw [Real.log_inv] at hlt
      have hmul : B * (-Real.log B) < B * (B⁻¹ - 1) := mul_lt_mul_of_pos_left hlt hB_pos
      have hinv : B * (B⁻¹ - 1) = 1 - B := by field_simp [hB_pos.ne']
      linarith
    · have hlogB_neg : Real.log B < 0 := Real.log_neg hB_pos hB1
      have hmul : B * Real.log B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB0 hlogB_neg.le
      linarith

private lemma exists_card_filter_cardFactorsIn_Ioc_le_of_lt_three {U V x B : ℝ}
    (hU : Real.exp 1 < U) (hUV : U < V) (hVx : V ≤ x) (hx3 : x < 3)
    (hB0 : 0 ≤ B) (hB1 : B < 1) :
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦
      (cardFactorsIn {p : ℕ | U < (p : ℝ) ∧ (p : ℝ) ≤ V} n : ℝ) ≤
        B * Real.log (Real.log V / Real.log U))).card : ℝ) / x ≤
      3 * (Real.log V / Real.log U) ^ (-(B * Real.log B - B + 1)) := by
  let S : Set ℕ := {p : ℕ | U < (p : ℝ) ∧ (p : ℝ) ≤ V}
  let L : ℝ := Real.log (Real.log V / Real.log U)
  let phiB : ℝ := B * Real.log B - B + 1
  have hU_pos : 0 < U := (Real.exp_pos 1).trans hU
  have hx_pos : 0 < x := hU_pos.trans (hUV.trans_le hVx)
  have hlogU_gt1 : 1 < Real.log U := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hU
  have hratio_gt1 : 1 < Real.log V / Real.log U :=
    (one_lt_div (by positivity)).mpr (Real.log_lt_log hU_pos hUV)
  have hlogV_pos : 0 < Real.log V :=
    (zero_lt_one.trans hlogU_gt1).trans (Real.log_lt_log hU_pos hUV)
  have hratio_le_logx : Real.log V / Real.log U ≤ Real.log x :=
    (div_le_self hlogV_pos.le hlogU_gt1.le).trans (Real.log_le_log (hU_pos.trans hUV) hVx)
  have hlhs_le1 :
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦
        (cardFactorsIn S n : ℝ) ≤ B * L)).card : ℝ) / x ≤ 1 := by
    rw [div_le_one hx_pos]
    have hcard : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦
        (cardFactorsIn S n : ℝ) ≤ B * L)).card ≤ ⌊x⌋₊ := by
      calc
        _ ≤ (Finset.Icc 1 ⌊x⌋₊).card := Finset.card_filter_le _ _
        _ = ⌊x⌋₊ := by simp
    exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hx_pos.le)
  have hlog3 : Real.log x < 2 := by
    have h3e : (3 : ℝ) < Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_one_gt_d9]
    exact (Real.log_lt_log hx_pos hx3).trans
      (by rw [← Real.log_exp 2]; exact Real.log_lt_log (by norm_num) h3e)
  have hrhs_ge : (1 / 2 : ℝ) ≤ (Real.log V / Real.log U) ^ (-phiB) := by
    have hpow : (Real.log V / Real.log U) ^ phiB ≤ 2 := by
      calc
        (Real.log V / Real.log U) ^ phiB
            ≤ (Real.log V / Real.log U) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hratio_gt1.le (phi_pos_and_le_one hB0 hB1).2
        _ = Real.log V / Real.log U := Real.rpow_one _
        _ ≤ Real.log x := hratio_le_logx
        _ ≤ 2 := hlog3.le
    rw [Real.rpow_neg (by positivity)]
    exact (le_inv_comm₀ (by norm_num) (by positivity)).mpr (by norm_num; exact hpow)
  calc
    _ ≤ 1 := hlhs_le1
    _ ≤ 3 * (1 / 2 : ℝ) := by norm_num
    _ ≤ 3 * (Real.log V / Real.log U) ^ (-phiB) := by gcongr

private noncomputable def halaszRankinWeight (S : Set ℕ) (B : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else if B = 0 then (if cardFactorsIn S n = 0 then 1 else 0)
  else B ^ cardFactorsIn S n

private lemma halaszRankinWeight_one (S : Set ℕ) (B : ℝ) : halaszRankinWeight S B 1 = 1 := by
  simp [halaszRankinWeight]

private lemma halaszRankinWeight_nonneg (S : Set ℕ) {B : ℝ} (hB0 : 0 ≤ B) (n : ℕ) :
    0 ≤ halaszRankinWeight S B n := by
  dsimp [halaszRankinWeight]
  split_ifs <;> positivity

private lemma halaszRankinWeight_le_one (S : Set ℕ) {B : ℝ} (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (n : ℕ) :
    halaszRankinWeight S B n ≤ 1 := by
  dsimp [halaszRankinWeight]
  split_ifs with h0 hB _
  · norm_num
  · norm_num
  · norm_num
  · exact pow_le_one₀ hB0 hB1

private lemma halaszRankinWeight_mul_le (S : Set ℕ) (B : ℝ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    halaszRankinWeight S B (m * n) ≤
      halaszRankinWeight S B m * halaszRankinWeight S B n := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
  dsimp [halaszRankinWeight]
  by_cases hB : B = 0
  · split_ifs <;> simp_all [cardFactorsIn_mul S hm0 hn0, Nat.add_eq_zero_iff]
  · split_ifs <;> simp_all [cardFactorsIn_mul S hm0 hn0, pow_add]

/-- **Halász–Rankin Poisson upper tail bound** for restricted prime-factor counts with multiplicity:
there exists an absolute constant `C > 0` such that uniformly for `e < U < V ≤ x` and `B ∈ [0, 1)`,
the proportion of `1 ≤ n ≤ x` having `Ω(n; (U, V]) ≤ B * log (log V / log U)` is at most
`C * (log V / log U) ^ (-(B * log B - B + 1))`. -/
theorem exists_card_filter_cardFactorsIn_Ioc_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {U V x B : ℝ}, Real.exp 1 < U → U < V → V ≤ x → 0 ≤ B → B < 1 →
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦
        (cardFactorsIn {p : ℕ | U < (p : ℝ) ∧ (p : ℝ) ≤ V} n : ℝ) ≤
          B * Real.log (Real.log V / Real.log U))).card : ℝ) / x ≤
        C * (Real.log V / Real.log U) ^ (-(B * Real.log B - B + 1)) := by
  classical
  let C : ℝ := max 3 (2 + 2 * (Real.log 4 + 4) * Real.exp 38)
  have hlog4_pos : 0 < Real.log 4 + 4 := by
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun {U V x B} hU hUV hVx hB0 hB1 ↦ ?_⟩
  have hU_pos : 0 < U := (Real.exp_pos 1).trans hU
  have hlogU_gt1 : 1 < Real.log U := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hU
  have hratio_gt1 : 1 < Real.log V / Real.log U :=
    (one_lt_div (by positivity)).mpr (Real.log_lt_log hU_pos hUV)
  by_cases hx3 : x < 3
  · exact (exists_card_filter_cardFactorsIn_Ioc_le_of_lt_three hU hUV hVx hx3 hB0 hB1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (zero_le_one.trans hratio_gt1.le) _))
  push Not at hx3
  let S : Set ℕ := {p : ℕ | U < (p : ℝ) ∧ (p : ℝ) ≤ V}
  let L : ℝ := Real.log (Real.log V / Real.log U)
  let phiB : ℝ := B * Real.log B - B + 1
  have hx_pos : 0 < x := hU_pos.trans (hUV.trans_le hVx)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogV_pos : 0 < Real.log V :=
    (zero_lt_one.trans hlogU_gt1).trans (Real.log_lt_log hU_pos hUV)
  have hratio_le_logx : Real.log V / Real.log U ≤ Real.log x :=
    (div_le_self hlogV_pos.le hlogU_gt1.le).trans (Real.log_le_log (hU_pos.trans hUV) hVx)
  -- Step 1: apply the multiplicative upper bound to `f := halaszRankinWeight S B`.
  let f : ℕ → ℝ := halaszRankinWeight S B
  have hsum_bound := Nat.sum_Icc_le_sqrt_add_mul_prod_inv_sub (halaszRankinWeight_one S B)
    (halaszRankinWeight_nonneg S hB0) (halaszRankinWeight_le_one S hB0 hB1.le)
    (fun _ _ hm hn ↦ halaszRankinWeight_mul_le S B hm hn) hx3
  have hfp_eq : ∀ p ∈ Nat.primesLE ⌊x⌋₊,
      f p = if U < (p : ℝ) ∧ (p : ℝ) ≤ V then B else 1 := fun p hp ↦ by
    have hpr := Nat.prime_of_mem_primesLE hp
    have hp0 : p ≠ 0 := hpr.ne_zero
    dsimp [f, halaszRankinWeight]
    rw [cardFactorsIn_apply_prime hpr]
    by_cases hpS : p ∈ S
    · have hpUV : U < (p : ℝ) ∧ (p : ℝ) ≤ V := hpS
      rw [Set.indicator_of_mem hpS, Pi.one_apply]
      by_cases hB : B = 0 <;> split_ifs <;> simp_all
    · have hpUV : ¬ (U < (p : ℝ) ∧ (p : ℝ) ≤ V) := hpS
      rw [Set.indicator_of_notMem hpS]
      by_cases hB : B = 0 <;> split_ifs <;> simp_all
  have hprod_eq :
      ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - f p / (p : ℝ))⁻¹ =
        ∏ p ∈ Nat.primesLE ⌊x⌋₊,
          (1 - (if U < (p : ℝ) ∧ (p : ℝ) ≤ V then B else 1) / (p : ℝ))⁻¹ :=
    Finset.prod_congr rfl fun p hp ↦ by rw [hfp_eq p hp]
  rw [hprod_eq] at hsum_bound
  have hprod_le := prod_one_sub_div_one_sub_mul_le hU hUV hVx hB0 hB1
  -- Step 2: lower-bound `∑ n ≤ x, f n` by `(log V / log U) ^ (B * log B)` times the count.
  have hcard_le_sum :
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ (cardFactorsIn S n : ℝ) ≤ B * L)).card : ℝ) *
          (Real.log V / Real.log U) ^ (B * Real.log B) ≤
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n := by
    have hterm : ∀ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ (cardFactorsIn S n : ℝ) ≤ B * L),
        (Real.log V / Real.log U) ^ (B * Real.log B) ≤ f n := fun n hn ↦ by
      have hnI := (Finset.mem_filter.mp hn).1
      have hle := (Finset.mem_filter.mp hn).2
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hnI).1; omega
      rcases eq_or_lt_of_le hB0 with rfl | hB_pos
      · have hzero : cardFactorsIn S n = 0 := by
          have : (cardFactorsIn S n : ℝ) ≤ 0 := by linarith [hle]
          exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
        dsimp [f, halaszRankinWeight]
        split_ifs <;> simp_all
      · have hBL : (Real.log V / Real.log U) ^ (B * Real.log B) = B ^ (B * L) := by
          dsimp [L]
          rw [Real.rpow_def_of_pos (zero_lt_one.trans hratio_gt1), Real.rpow_def_of_pos hB_pos]
          congr 1; ring
        rw [hBL]
        have hpow_le : B ^ (B * L) ≤ B ^ (cardFactorsIn S n : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hB_pos hB1.le hle
        rw [Real.rpow_natCast] at hpow_le
        simpa [f, halaszRankinWeight, hn0, hB_pos.ne'] using hpow_le
    calc
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ (cardFactorsIn S n : ℝ) ≤ B * L)).card : ℝ) *
          (Real.log V / Real.log U) ^ (B * Real.log B)
          = ∑ _n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ (cardFactorsIn S n : ℝ) ≤ B * L),
              (Real.log V / Real.log U) ^ (B * Real.log B) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ (cardFactorsIn S n : ℝ) ≤ B * L),
            f n := Finset.sum_le_sum hterm
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ ↦
            halaszRankinWeight_nonneg S hB0 n
  -- Step 3: divide by `x * (log V / log U) ^ (B * log B)` and bound the `sqrt x` error term.
  have hweight_pos : 0 < (Real.log V / Real.log U) ^ (B * Real.log B) :=
    Real.rpow_pos_of_pos (zero_lt_one.trans hratio_gt1) _
  have hweight_inv :
      ((Real.log V / Real.log U) ^ (B * Real.log B))⁻¹ =
        (Real.log V / Real.log U) ^ (-(B * Real.log B)) := by
    rw [Real.rpow_neg (by positivity)]
  have hdiv_sum :
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ (cardFactorsIn S n : ℝ) ≤ B * L)).card : ℝ) / x ≤
        (Real.log V / Real.log U) ^ (-(B * Real.log B)) *
          (Real.sqrt x / x + (2 * (Real.log 4 + 4) / Real.log x) *
            (Real.exp 38 * Real.log x * (Real.log V / Real.log U) ^ (-(1 - B)))) := by
    have hcount_le :
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ (cardFactorsIn S n : ℝ) ≤ B * L)).card : ℝ) ≤
          (Real.log V / Real.log U) ^ (-(B * Real.log B)) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n := by
      rw [← hweight_inv, ← div_eq_inv_mul]
      exact (le_div_iff₀ hweight_pos).mpr hcard_le_sum
    have hcoeff_nn : 0 ≤ 2 * (Real.log 4 + 4) * x / Real.log x :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlog4_pos.le) hx_pos.le) hlogx_pos.le
    have hsum_le_prod :
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n ≤
          Real.sqrt x + (2 * (Real.log 4 + 4) * x / Real.log x) *
            (Real.exp 38 * Real.log x * (Real.log V / Real.log U) ^ (-(1 - B))) :=
      hsum_bound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hprod_le hcoeff_nn))
    calc
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ (cardFactorsIn S n : ℝ) ≤ B * L)).card : ℝ) / x
          ≤ ((Real.log V / Real.log U) ^ (-(B * Real.log B)) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) /
              x :=
            div_le_div_of_nonneg_right hcount_le hx_pos.le
      _ ≤ ((Real.log V / Real.log U) ^ (-(B * Real.log B)) *
            (Real.sqrt x + (2 * (Real.log 4 + 4) * x / Real.log x) *
              (Real.exp 38 * Real.log x * (Real.log V / Real.log U) ^ (-(1 - B))))) / x := by
            gcongr
      _ = (Real.log V / Real.log U) ^ (-(B * Real.log B)) *
            (Real.sqrt x / x + (2 * (Real.log 4 + 4) / Real.log x) *
              (Real.exp 38 * Real.log x * (Real.log V / Real.log U) ^ (-(1 - B)))) := by
            field_simp [hx_pos.ne']
  have hlog_cancel :
      (2 * (Real.log 4 + 4) / Real.log x) *
          (Real.exp 38 * Real.log x * (Real.log V / Real.log U) ^ (-(1 - B))) =
        (2 * (Real.log 4 + 4) * Real.exp 38) * (Real.log V / Real.log U) ^ (-(1 - B)) := by
    field_simp [hlogx_pos.ne']
  have hsqrt_term :
      (Real.log V / Real.log U) ^ (-(B * Real.log B)) * (Real.sqrt x / x) ≤
        2 * (Real.log V / Real.log U) ^ (-phiB) := by
    have hpow_split :
        (Real.log V / Real.log U) ^ (-(B * Real.log B)) =
          (Real.log V / Real.log U) ^ (-phiB) * (Real.log V / Real.log U) ^ (1 - B) := by
      symm
      rw [← Real.rpow_add (zero_lt_one.trans hratio_gt1)]
      congr 1
      dsimp [phiB]; ring
    rw [hpow_split, mul_assoc, mul_comm (2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (zero_lt_one.trans hratio_gt1).le _)
    have hpow_le_log : (Real.log V / Real.log U) ^ (1 - B) ≤ Real.log x :=
      calc
        (Real.log V / Real.log U) ^ (1 - B)
            ≤ (Real.log V / Real.log U) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hratio_gt1.le (by linarith)
        _ = Real.log V / Real.log U := Real.rpow_one _
        _ ≤ Real.log x := hratio_le_logx
    have hlog_div : Real.log x * (Real.sqrt x / x) ≤ 2 := by
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      calc
        Real.log x * (Real.sqrt x / x)
            ≤ (2 * Real.sqrt x) * (Real.sqrt x / x) :=
              mul_le_mul_of_nonneg_right (log_le_two_sqrt (by linarith)) (by positivity)
        _ = 2 := by
            rw [mul_assoc, mul_div_assoc', hsq, div_self hx_pos.ne', mul_one]
    exact (mul_le_mul_of_nonneg_right hpow_le_log (by positivity)).trans hlog_div
  have hmain_term :
      (Real.log V / Real.log U) ^ (-(B * Real.log B)) *
          ((2 * (Real.log 4 + 4) * Real.exp 38) * (Real.log V / Real.log U) ^ (-(1 - B))) =
        (2 * (Real.log 4 + 4) * Real.exp 38) * (Real.log V / Real.log U) ^ (-phiB) := by
    have hpow_add :
        (Real.log V / Real.log U) ^ (-(B * Real.log B)) *
            (Real.log V / Real.log U) ^ (-(1 - B)) =
          (Real.log V / Real.log U) ^ (-phiB) := by
      rw [← Real.rpow_add (zero_lt_one.trans hratio_gt1)]
      congr 1
      dsimp [phiB]; ring
    calc
      _ = (2 * (Real.log 4 + 4) * Real.exp 38) *
            ((Real.log V / Real.log U) ^ (-(B * Real.log B)) *
              (Real.log V / Real.log U) ^ (-(1 - B))) := by ring
      _ = (2 * (Real.log 4 + 4) * Real.exp 38) * (Real.log V / Real.log U) ^ (-phiB) := by
          rw [hpow_add]
  -- Step 4: assemble the final constant `C`.
  calc
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ (cardFactorsIn S n : ℝ) ≤ B * L)).card : ℝ) / x
        ≤ (Real.log V / Real.log U) ^ (-(B * Real.log B)) *
            (Real.sqrt x / x + (2 * (Real.log 4 + 4) / Real.log x) *
              (Real.exp 38 * Real.log x * (Real.log V / Real.log U) ^ (-(1 - B)))) := hdiv_sum
    _ = (Real.log V / Real.log U) ^ (-(B * Real.log B)) * (Real.sqrt x / x) +
          (Real.log V / Real.log U) ^ (-(B * Real.log B)) *
            ((2 * (Real.log 4 + 4) * Real.exp 38) * (Real.log V / Real.log U) ^ (-(1 - B))) := by
        rw [hlog_cancel, mul_add]
    _ ≤ 2 * (Real.log V / Real.log U) ^ (-phiB) +
          (2 * (Real.log 4 + 4) * Real.exp 38) * (Real.log V / Real.log U) ^ (-phiB) :=
        add_le_add hsqrt_term hmain_term.le
    _ = (2 + 2 * (Real.log 4 + 4) * Real.exp 38) * (Real.log V / Real.log U) ^ (-phiB) := by ring
    _ ≤ C * (Real.log V / Real.log U) ^ (-phiB) := by
        gcongr
        exact le_max_right _ _

end PoissonUpperBound

end PaperLib.ArithmeticFunction
