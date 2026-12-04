/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Foundations.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.NumberTheory.SelbergSieve

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Selberg Weight Bounds and Elementary Mertens Estimates

This module establishes the uniform `|λ_d| ≤ 1` bound for normalized Selberg sieve weights on any
Mathlib `BoundingSieve`, together with elementary harmonic, divisor-sum, Chebyshev–Legendre, and
Mertens third-theorem lower bounds needed in sieve applications.

## Main results

* `PaperLib.NumberTheory.abs_selbergWeights_le_one`: for any Mathlib `BoundingSieve` and cutoff
  `z ≥ 1`, every normalized Selberg weight satisfies `|s.selbergWeights z d| ≤ 1`.
* `PaperLib.NumberTheory.log_le_sum_inv_Icc`, `PaperLib.NumberTheory.sum_inv_Icc_le_one_add_log`:
  two-sided logarithmic comparison for harmonic sums.
* `PaperLib.NumberTheory.sum_card_divisors_Icc_le`: average-order upper bound
  `∑ d ∈ Icc 1 D, d.divisors.card ≤ D * (1 + log D)`.
* `PaperLib.NumberTheory.prod_primesLE_one_sub_inv_le_of_card_le`: among prime sets of a given
  cardinality, the smallest primes minimize `∏ (1 - p⁻¹)`.
* `PaperLib.NumberTheory.sum_primesLE_log_div_le`: elementary Chebyshev–Legendre upper bound
  `∑_{p ≤ M} log p / p ≤ log M + 2`.
* `PaperLib.NumberTheory.exp_neg_eight_div_log_le_prod_primesLE`: elementary Mertens third-theorem
  lower bound `exp (-8) / log M ≤ ∏_{p ≤ M} (1 - p⁻¹)` for `M ≥ 2`.

## References

* H. Halberstam and H.-E. Richert (1974), *Sieve Methods*, London Mathematical Society Monographs
  no. 4, Academic Press, Chapter 3 (`ISBN:0-12-318250-6`).
* H. Iwaniec and E. Kowalski (2004), *Analytic Number Theory*, Colloquium Publications, vol. 53,
  American Mathematical Society, Chapters 2 and 7 (`doi:10.1090/coll/053`).
-/

public section

namespace PaperLib.NumberTheory

open Finset ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius

private lemma squarefree_coprime_of_mul {a b : ℕ} (h : Squarefree (a * b)) : Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  exact Nat.isUnit_iff.mp (h (a.gcd b) (mul_dvd_mul (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)))

private lemma sum_le_sum_of_injOn {α β : Type*} {s : Finset α} {t : Finset β}
    {f : α → ℝ} {g : β → ℝ} (φ : α → β)
    (hmaps : ∀ a ∈ s, φ a ∈ t) (hinj : Set.InjOn φ s)
    (hg : ∀ b ∈ t, 0 ≤ g b) (hle : ∀ a ∈ s, f a ≤ g (φ a)) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  classical
  exact calc ∑ a ∈ s, f a
      ≤ ∑ a ∈ s, g (φ a) := Finset.sum_le_sum hle
    _ = ∑ b ∈ s.image φ, g b := (Finset.sum_image (fun _ ha _ hb h ↦ hinj ha hb h)).symm
    _ ≤ ∑ b ∈ t, g b :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          (fun b hb _ ↦ hg b hb)

private lemma nat_prod_dvd_of_coprime {ι : Type*} {s : Finset ι} {f : ι → ℕ} {n : ℕ}
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ n) : (∏ i ∈ s, f i) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_at : Nat.Coprime (f a) (∏ i ∈ t, f i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hcop a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    exact hcop_at.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self _ _))
      (ih (fun i hi j hj ↦ hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
        (fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi)))

private lemma sum_Ico_sub_succ (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (f (n + 1) - f n) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring

private lemma factorial_eq_prod_Icc (n : ℕ) : n.factorial = ∏ k ∈ Finset.Icc 1 n, k := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.factorial_succ, Finset.prod_Icc_succ_top (Nat.succ_pos k), ih, mul_comm]

/-! ### Uniform Bound `|λ_d| ≤ 1` for Normalized Selberg Weights -/

/-- For any Mathlib `BoundingSieve` and cutoff `z ≥ 1`, every normalized Selberg weight satisfies
`|s.selbergWeights z d| ≤ 1`. -/
theorem abs_selbergWeights_le_one (s : BoundingSieve) {z : ℝ} (hz : 1 ≤ z) (d : ℕ) :
    |s.selbergWeights z d| ≤ 1 := by
  by_cases hd : d ∣ s.prodPrimes
  · have hGpos : 0 < s.truncatedSelbergSum z := s.truncatedSelbergSum_pos hz
    have hνpos : 0 < s.nu d := s.nu_pos_of_dvd_prodPrimes hd
    have hsq_d : Squarefree d := s.squarefree_of_dvd_prodPrimes hd
    have hd_pos : 0 < d := hsq_d.ne_zero.bot_lt
    have hmu_abs : |(μ d : ℝ)| = 1 := by
      have hsq : (μ d : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq_d
      nlinarith [sq_abs (μ d : ℝ), abs_nonneg (μ d : ℝ)]
    rw [s.selbergWeights_def, ite_eq_left hd]
    set S_d := ∑ l ∈ s.prodPrimes.divisors,
      if d ∣ l ∧ (l : ℝ) ≤ z then s.selbergTerms l else 0
    have hSd_nonneg : 0 ≤ S_d := Finset.sum_nonneg fun l hl ↦ by
      split_ifs
      · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hl)).le
      · exact le_rfl
    have habs :
        |(s.nu d)⁻¹ * (μ d : ℝ) * (s.truncatedSelbergSum z)⁻¹ * S_d| =
          (s.nu d)⁻¹ * S_d / s.truncatedSelbergSum z := by
      rw [abs_mul, abs_mul, abs_mul, hmu_abs, abs_of_pos (inv_pos.mpr hνpos),
        abs_of_pos (inv_pos.mpr hGpos), abs_of_nonneg hSd_nonneg]
      ring
    rw [habs, div_le_one hGpos]
    set Kset := s.prodPrimes.divisors.filter fun k ↦ Nat.Coprime k d ∧ ((d * k : ℕ) : ℝ) ≤ z
    have hSd_eq : S_d = s.selbergTerms d * ∑ k ∈ Kset, s.selbergTerms k := by
      rw [Finset.mul_sum]
      have hSd_filt : S_d = ∑ l ∈ s.prodPrimes.divisors.filter (fun l ↦ d ∣ l ∧ (l : ℝ) ≤ z),
          s.selbergTerms l := by
        simp [S_d, Finset.sum_filter]
      rw [hSd_filt]
      refine Finset.sum_bij (fun l _ ↦ l / d) ?_ ?_ ?_ ?_
      · intro l hl
        simp only [Finset.mem_filter, Nat.mem_divisors] at hl
        obtain ⟨⟨hlP, hP0⟩, hdl, hlz⟩ := hl
        have hmul : d * (l / d) = l := Nat.mul_div_cancel' hdl
        have hkP : l / d ∣ s.prodPrimes := (Nat.div_dvd_of_dvd hdl).trans hlP
        have hsq_l : Squarefree (d * (l / d)) := by
          rw [hmul]; exact s.squarefree_of_dvd_prodPrimes hlP
        have hcop : Nat.Coprime (l / d) d := (squarefree_coprime_of_mul hsq_l).symm
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hkP, hP0⟩, hcop, by rwa [hmul]⟩
      · intro l₁ hl₁ l₂ hl₂ heq
        simp only [Finset.mem_filter] at hl₁ hl₂
        rw [← Nat.mul_div_cancel' hl₁.2.1, ← Nat.mul_div_cancel' hl₂.2.1, heq]
      · intro k hk
        simp only [Kset, Finset.mem_filter, Nat.mem_divisors] at hk
        obtain ⟨⟨hkP, hP0⟩, hcop, hdkz⟩ := hk
        have hdkP : d * k ∣ s.prodPrimes := hcop.symm.mul_dvd_of_dvd_of_dvd hd hkP
        exact ⟨d * k, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdkP, hP0⟩,
          dvd_mul_right d k, hdkz⟩, Nat.mul_div_cancel_left k hd_pos⟩
      · intro l hl
        simp only [Finset.mem_filter, Nat.mem_divisors] at hl
        have hmul : d * (l / d) = l := Nat.mul_div_cancel' hl.2.1
        have hsq_l : Squarefree (d * (l / d)) := by
          rw [hmul]; exact s.squarefree_of_dvd_prodPrimes hl.1.1
        rw [← s.selbergTerms_isMultiplicative.map_mul_of_coprime (squarefree_coprime_of_mul hsq_l),
          hmul]
    have hprod_eq : (s.nu d)⁻¹ * S_d =
        ∑ p ∈ (s.prodPrimes.divisors.filter (· ∣ d)) ×ˢ Kset, s.selbergTerms (p.1 * p.2) := by
      rw [hSd_eq, ← mul_assoc, mul_comm (s.nu d)⁻¹,
        ← s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd, ← Finset.sum_filter,
        Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun e he ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      have hed : e ∣ d := (Finset.mem_filter.mp he).2
      have hcop_kd : Nat.Coprime k d := (Finset.mem_filter.mp hk).2.1
      exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime
        (hcop_kd.coprime_dvd_right hed).symm).symm
    rw [hprod_eq, s.truncatedSelbergSum_def, ← Finset.sum_filter]
    refine sum_le_sum_of_injOn (fun p ↦ p.1 * p.2) ?_ ?_ ?_ (fun _ _ ↦ le_rfl)
    · intro p hp
      simp only [Finset.mem_product, Kset, Finset.mem_filter, Nat.mem_divisors] at hp
      obtain ⟨⟨⟨heP, hP0⟩, hed⟩, ⟨hkP, _⟩, hcop_kd, hdkz⟩ := hp
      have hcop_ek : Nat.Coprime p.1 p.2 := (hcop_kd.coprime_dvd_right hed).symm
      have hekP : p.1 * p.2 ∣ s.prodPrimes := hcop_ek.mul_dvd_of_dvd_of_dvd heP hkP
      have hnat : p.1 * p.2 ≤ d * p.2 := Nat.mul_le_mul_right p.2 (Nat.le_of_dvd hd_pos hed)
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hekP, hP0⟩,
        (Nat.cast_le.mpr hnat).trans hdkz⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_product, Kset, Finset.mem_filter] at hp₁ hp₂
      dsimp only at heq
      have hg1 : Nat.gcd (p₁.1 * p₁.2) d = p₁.1 := by
        rw [Nat.Coprime.gcd_mul_right_cancel p₁.1 hp₁.2.2.1, Nat.gcd_eq_left hp₁.1.2]
      have hg2 : Nat.gcd (p₂.1 * p₂.2) d = p₂.1 := by
        rw [Nat.Coprime.gcd_mul_right_cancel p₂.1 hp₂.2.2.1, Nat.gcd_eq_left hp₂.1.2]
      have h1 : p₁.1 = p₂.1 := by rw [← hg1, heq, hg2]
      have h2 : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left
        (Nat.pos_of_dvd_of_pos hp₁.1.2 hd_pos) (by simpa [h1] using heq)
      exact Prod.ext h1 h2
    · intro m hm
      exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1)).le
  · rw [s.selbergWeights_eq_zero_of_not_dvd z hd, abs_zero]
    exact zero_le_one

/-! ### Elementary Harmonic, Divisor, and Euler-Product Bounds -/

/-- Lower bound on the harmonic sum: `Real.log L ≤ ∑ m ∈ Icc 1 L, (m : ℝ)⁻¹` for `1 ≤ L`. -/
theorem log_le_sum_inv_Icc {L : ℕ} (hL : 1 ≤ L) :
    Real.log L ≤ ∑ m ∈ Finset.Icc 1 L, (m : ℝ)⁻¹ := by
  have hstrong : ∀ n : ℕ, 1 ≤ n → Real.log n ≤ ∑ m ∈ Finset.Ico 1 n, (m : ℝ)⁻¹ := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ j hj ihj =>
      have hj_pos : (0 : ℝ) < j := by positivity
      have hj1_pos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
      have hstep : Real.log (j + 1 : ℕ) - Real.log j ≤ (j : ℝ)⁻¹ := by
        rw [← Real.log_div hj1_pos.ne' hj_pos.ne']
        calc Real.log (((j + 1 : ℕ) : ℝ) / j)
            ≤ ((j + 1 : ℕ) : ℝ) / j - 1 :=
              Real.log_le_sub_one_of_pos (div_pos hj1_pos hj_pos)
          _ = (j : ℝ)⁻¹ := by push_cast; field_simp; ring
      rw [Finset.sum_Ico_succ_top hj]
      linarith
  exact (hstrong L hL).trans
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self fun _ _ _ ↦ by positivity)

/-- Upper bound on the harmonic sum: `∑ m ∈ Icc 1 D, (m : ℝ)⁻¹ ≤ 1 + Real.log D` for `1 ≤ D`. -/
theorem sum_inv_Icc_le_one_add_log {D : ℕ} (hD : 1 ≤ D) :
    ∑ m ∈ Finset.Icc 1 D, (m : ℝ)⁻¹ ≤ 1 + Real.log D := by
  induction D, hD using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hstep : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log (k + 1 : ℕ) - Real.log k := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((k + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast; field_simp; ring
      linarith
    rw [Finset.sum_Icc_succ_top (by omega)]
    linarith

/-- Average-order upper bound for the divisor function:
`∑ d ∈ Icc 1 D, (d.divisors.card : ℝ) ≤ D * (1 + Real.log D)` for `1 ≤ D`. -/
theorem sum_card_divisors_Icc_le {D : ℕ} (hD : 1 ≤ D) :
    ∑ d ∈ Finset.Icc 1 D, (d.divisors.card : ℝ) ≤ (D : ℝ) * (1 + Real.log D) := by
  have hnat : ∑ d ∈ Finset.Icc 1 D, d.divisors.card =
      ∑ a ∈ Finset.Icc 1 D, ((Finset.Icc 1 D).filter (a ∣ ·)).card := by
    trans ∑ d ∈ Finset.Icc 1 D, ∑ a ∈ Finset.Icc 1 D, if a ∣ d then 1 else 0
    · refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [← Finset.card_filter]
      congr 1; ext a
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
      exact ⟨fun ⟨had, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos had (by omega),
          (Nat.le_of_dvd (by omega) had).trans hd.2⟩, had⟩, fun ⟨_, had⟩ ↦ ⟨had, by omega⟩⟩
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ (Finset.card_filter _ _).symm
  have hcast : ∑ d ∈ Finset.Icc 1 D, (d.divisors.card : ℝ) =
      ∑ a ∈ Finset.Icc 1 D, (((Finset.Icc 1 D).filter (a ∣ ·)).card : ℝ) := by
    exact_mod_cast hnat
  rw [hcast]
  have hmult_le : ∀ a ∈ Finset.Icc 1 D, (((Finset.Icc 1 D).filter (a ∣ ·)).card : ℝ) ≤
      (D : ℝ) * (a : ℝ)⁻¹ := by
    intro a ha
    have ha_pos : 0 < a := (Finset.mem_Icc.mp ha).1
    have hcard_le : ((Finset.Icc 1 D).filter (a ∣ ·)).card ≤ D / a := by
      have hcard := Finset.card_le_card_of_injOn (s := (Finset.Icc 1 D).filter (a ∣ ·))
        (t := Finset.Icc 1 (D / a)) (· / a)
        (fun m hm ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
          exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
            ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hm.2) ha_pos, Nat.div_le_div_right hm.1.2⟩))
        (fun m₁ hm₁ m₂ hm₂ heq ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
          dsimp only at heq
          rw [← Nat.mul_div_cancel' hm₁.2, ← Nat.mul_div_cancel' hm₂.2, heq])
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hcard
    have hdiv_le : ((D / a : ℕ) : ℝ) ≤ (D : ℝ) * (a : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < a)]
      exact_mod_cast Nat.div_mul_le_self D a
    exact (Nat.cast_le.mpr hcard_le).trans hdiv_le
  calc ∑ a ∈ Finset.Icc 1 D, (((Finset.Icc 1 D).filter (a ∣ ·)).card : ℝ)
      ≤ ∑ a ∈ Finset.Icc 1 D, (D : ℝ) * (a : ℝ)⁻¹ := Finset.sum_le_sum hmult_le
    _ = (D : ℝ) * ∑ a ∈ Finset.Icc 1 D, (a : ℝ)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ (D : ℝ) * (1 + Real.log D) :=
        mul_le_mul_of_nonneg_left (sum_inv_Icc_le_one_add_log hD) (by positivity)

/-- Every finite set `H` of primes of cardinality at most `#(Nat.primesLE M)` satisfies
`∏_{p ∈ primesLE M} (1 - p⁻¹) ≤ ∏_{p ∈ H} (1 - p⁻¹)`. -/
theorem prod_primesLE_one_sub_inv_le_of_card_le {H : Finset ℕ} {M : ℕ}
    (hH_prime : ∀ p ∈ H, p.Prime) (hM : 2 ≤ M)
    (hcard : H.card ≤ (Nat.primesLE M).card) :
    ∏ p ∈ Nat.primesLE M, (1 - (p : ℝ)⁻¹) ≤ ∏ p ∈ H, (1 - (p : ℝ)⁻¹) := by
  set P := Nat.primesLE M
  set I := H ∩ P
  have hH_split : ∏ p ∈ H, (1 - (p : ℝ)⁻¹) =
      (∏ p ∈ I, (1 - (p : ℝ)⁻¹)) * (∏ p ∈ H \ P, (1 - (p : ℝ)⁻¹)) := by
    rw [mul_comm, ← Finset.prod_union (disjoint_sdiff_inter (s := H) (t := P)),
      Finset.sdiff_union_inter]
  have hP_split : ∏ p ∈ P, (1 - (p : ℝ)⁻¹) =
      (∏ p ∈ I, (1 - (p : ℝ)⁻¹)) * (∏ p ∈ P \ H, (1 - (p : ℝ)⁻¹)) := by
    have hcomm : I = P ∩ H := Finset.inter_comm H P
    rw [hcomm, mul_comm, ← Finset.prod_union (disjoint_sdiff_inter (s := P) (t := H)),
      Finset.sdiff_union_inter]
  rw [hH_split, hP_split]
  have hI_nonneg : 0 ≤ ∏ p ∈ I, (1 - (p : ℝ)⁻¹) := Finset.prod_nonneg fun p hp ↦
    sub_nonneg.mpr (inv_le_one_of_one_le₀
      (by exact_mod_cast (hH_prime p (Finset.mem_inter.mp hp).1).pos))
  refine mul_le_mul_of_nonneg_left ?_ hI_nonneg
  have hcard_sdiff : (H \ P).card ≤ (P \ H).card := by
    have h1 := Finset.card_sdiff_add_card_inter H P
    have h2 := Finset.card_sdiff_add_card_inter P H
    rw [Finset.inter_comm P H] at h2
    omega
  have hM_pos : (0 : ℝ) < M := by positivity
  have h1M_pos : (0 : ℝ) < 1 - (M : ℝ)⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < M)))
  have hleft : ∏ p ∈ P \ H, (1 - (p : ℝ)⁻¹) ≤ (1 - (M : ℝ)⁻¹) ^ (P \ H).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun p hp ↦ sub_nonneg.mpr (inv_le_one_of_one_le₀
      (by exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1).pos)))
      (fun p hp ↦ ?_)
    have hpP := (Finset.mem_sdiff.mp hp).1
    exact sub_le_sub_left (inv_anti₀ (by exact_mod_cast (Nat.prime_of_mem_primesLE hpP).pos)
      (by exact_mod_cast (Nat.mem_primesLE.mp hpP).1)) 1
  have hmid : (1 - (M : ℝ)⁻¹) ^ (P \ H).card ≤ (1 - (M : ℝ)⁻¹) ^ (H \ P).card :=
    pow_le_pow_of_le_one h1M_pos.le (sub_le_self 1 (by positivity)) hcard_sdiff
  have hright : (1 - (M : ℝ)⁻¹) ^ (H \ P).card ≤ ∏ p ∈ H \ P, (1 - (p : ℝ)⁻¹) := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ h1M_pos.le) (fun p hp ↦ ?_)
    have hpH := (Finset.mem_sdiff.mp hp).1
    have hpnotP := (Finset.mem_sdiff.mp hp).2
    have hp_gt : M < p := by
      by_contra hle
      exact hpnotP (Nat.mem_primesLE.mpr ⟨by omega, hH_prime p hpH⟩)
    exact sub_le_sub_left (inv_anti₀ hM_pos (by exact_mod_cast hp_gt.le)) 1
  exact hleft.trans (hmid.trans hright)

/-! ### Elementary Mertens Third-Theorem Lower Bound -/

/-- Elementary Chebyshev–Legendre bound: `∑_{p ≤ M} log p / p ≤ log M + 2` for `M ≥ 1`. -/
theorem sum_primesLE_log_div_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ p ∈ Nat.primesLE M, Real.log p / (p : ℝ) ≤ Real.log M + 2 := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hdvd_fact : ∏ p ∈ Nat.primesLE M, p ^ (M / p) ∣ M.factorial := by
    refine nat_prod_dvd_of_coprime (fun p hp q hq hne ↦
      ((Nat.coprime_primes (Nat.prime_of_mem_primesLE hp)
        (Nat.prime_of_mem_primesLE hq)).mpr hne).pow _ _) (fun p hp ↦ ?_)
    have hp_pr := Nat.prime_of_mem_primesLE hp
    rw [factorial_eq_prod_Icc M]
    have hsub : (Finset.Icc 1 (M / p)).image (· * p) ⊆ Finset.Icc 1 M := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hj1 hp_pr.pos,
        (Nat.mul_le_mul_right p hj2).trans (Nat.div_mul_le_self M p)⟩
    have h1 : p ^ (M / p) ∣ ∏ j ∈ Finset.Icc 1 (M / p), (j * p) := by
      have hconst : p ^ (M / p) = ∏ _j ∈ Finset.Icc 1 (M / p), p := by
        rw [Finset.prod_const, Nat.card_Icc]; simp
      rw [hconst]; exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ ↦ dvd_mul_left p j
    have h2 : ∏ j ∈ Finset.Icc 1 (M / p), (j * p) =
        ∏ k ∈ (Finset.Icc 1 (M / p)).image (· * p), k :=
      (Finset.prod_image (f := _root_.id) fun a _ b _ h ↦
        Nat.eq_of_mul_eq_mul_right hp_pr.pos h).symm
    exact h1.trans (h2 ▸ Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  have hprod_le : (∏ p ∈ Nat.primesLE M, (p : ℝ) ^ (M / p)) ≤ (M : ℝ) ^ M := by
    have hnat : ∏ p ∈ Nat.primesLE M, p ^ (M / p) ≤ M ^ M :=
      (Nat.le_of_dvd (Nat.factorial_pos M) hdvd_fact).trans (Nat.factorial_le_pow M)
    exact_mod_cast hnat
  have hlog_prod : ∑ p ∈ Nat.primesLE M, ((M / p : ℕ) : ℝ) * Real.log p ≤
      (M : ℝ) * Real.log M := by
    have hpos : 0 < ∏ p ∈ Nat.primesLE M, (p : ℝ) ^ (M / p) :=
      Finset.prod_pos fun p hp ↦ pow_pos (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos) _
    have hlog := Real.log_le_log hpos hprod_le
    rw [Real.log_prod (fun p hp ↦
      (pow_pos (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos) _).ne'), Real.log_pow] at hlog
    simpa only [Real.log_pow] using hlog
  have htheta : ∑ p ∈ Nat.primesLE M, Real.log p ≤ 2 * (M : ℝ) := by
    have hprod_le_lcm : ∏ p ∈ Nat.primesLE M, p ≤ Nat.lcmUpto M := by
      rw [Nat.lcmUpto_eq_prod_pow_log M]
      refine Finset.prod_le_prod fun p hp ↦ ?_
      have hp_pr := Nat.prime_of_mem_primesLE hp
      have hlog1 : 1 ≤ p.log M := Nat.le_log_of_pow_le hp_pr.one_lt
        (by simpa using (Nat.mem_primesLE.mp hp).1)
      simpa using Nat.pow_le_pow_right hp_pr.pos hlog1
    have hnat : ∏ p ∈ Nat.primesLE M, p ≤ 4 ^ M :=
      hprod_le_lcm.trans (Nat.lcmUpto_lt_four_pow M hM).le
    have hreal : (∏ p ∈ Nat.primesLE M, (p : ℝ)) ≤ (4 : ℝ) ^ M := by
      rw [← Nat.cast_prod]; exact_mod_cast hnat
    have hpos : 0 < ∏ p ∈ Nat.primesLE M, (p : ℝ) :=
      Finset.prod_pos fun p hp ↦ by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
    have hlog := Real.log_le_log hpos hreal
    rw [Real.log_prod (fun p hp ↦ by exact_mod_cast (Nat.prime_of_mem_primesLE hp).ne_zero),
      Real.log_pow] at hlog
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [h4, Real.log_pow]
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      push_cast; linarith
    exact hlog.trans (by nlinarith)
  have hmul : (M : ℝ) * ∑ p ∈ Nat.primesLE M, Real.log p / (p : ℝ) ≤
      (M : ℝ) * (Real.log M + 2) := by
    have hstep : (M : ℝ) * ∑ p ∈ Nat.primesLE M, Real.log p / (p : ℝ) -
        ∑ p ∈ Nat.primesLE M, Real.log p ≤
        ∑ p ∈ Nat.primesLE M, ((M / p : ℕ) : ℝ) * Real.log p := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp_pr := Nat.prime_of_mem_primesLE hp
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_pr.pos
      have hfloor : (M : ℝ) / (p : ℝ) - 1 ≤ ((M / p : ℕ) : ℝ) := by
        have hlt : M < (M / p + 1) * p := by
          have := Nat.div_add_mod M p; have := Nat.mod_lt M hp_pr.pos; nlinarith
        have hltR : (M : ℝ) ≤ ((M / p + 1 : ℕ) : ℝ) * (p : ℝ) := by exact_mod_cast hlt.le
        rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]; push_cast at hltR; linarith
      have h1 : (M : ℝ) * (Real.log p / (p : ℝ)) - Real.log p =
          ((M : ℝ) / (p : ℝ) - 1) * Real.log p := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right hfloor (Real.log_nonneg (by exact_mod_cast hp_pr.pos))
    linarith
  exact le_of_mul_le_mul_left hmul hM_pos

/-- Elementary Mertens third-theorem lower bound: for every `M ≥ 2`,
`Real.exp (-8) / Real.log M ≤ ∏ p ∈ Nat.primesLE M, (1 - (p : ℝ)⁻¹)`. -/
theorem exp_neg_eight_div_log_le_prod_primesLE {M : ℕ} (hM : 2 ≤ M) :
    Real.exp (-8) / Real.log M ≤ ∏ p ∈ Nat.primesLE M, (1 - (p : ℝ)⁻¹) := by
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at h1; linarith
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  let S : ℕ → ℝ := fun k ↦ ∑ p ∈ Nat.primesLE k, Real.log p / (p : ℝ)
  have hprimes_succ (k : ℕ) : Nat.primesLE (k + 1) =
      if (k + 1).Prime then insert (k + 1) (Nat.primesLE k) else Nat.primesLE k := by
    ext p; split_ifs with hkp
    · simp only [Nat.mem_primesLE, Finset.mem_insert]
      exact ⟨fun ⟨hle, hp⟩ ↦ (eq_or_lt_of_le hle).elim Or.inl (fun h ↦ Or.inr ⟨by omega, hp⟩),
        fun h ↦ h.elim (fun h ↦ ⟨h ▸ le_rfl, h ▸ hkp⟩) (fun ⟨hle, hp⟩ ↦ ⟨by omega, hp⟩)⟩
    · simp only [Nat.mem_primesLE]
      exact ⟨fun ⟨hle, hp⟩ ↦ ⟨by have : p ≠ k + 1 := fun heq ↦ hkp (heq ▸ hp); omega, hp⟩,
        fun ⟨hle, hp⟩ ↦ ⟨by omega, hp⟩⟩
  have hsum_inv_eq : ∀ n : ℕ, 2 ≤ n → ∑ p ∈ Nat.primesLE n, (p : ℝ)⁻¹ =
      S n / Real.log n +
        ∑ j ∈ Finset.Ico 2 n, S j * ((Real.log j)⁻¹ - (Real.log (j + 1 : ℕ))⁻¹) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have h2 : Nat.primesLE 2 = {2} := by
        ext p; simp only [Nat.mem_primesLE, Finset.mem_singleton]
        exact ⟨fun ⟨hle, hp⟩ ↦ by have := hp.two_le; omega, fun h ↦ ⟨h ▸ le_rfl, h ▸ Nat.prime_two⟩⟩
      simp only [S, h2, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero,
        Nat.cast_ofNat]
      field_simp [(by linarith : (0 : ℝ) < Real.log 2).ne']
    | succ k hk ih =>
      have hlogk1_pos : 0 < Real.log (k + 1 : ℕ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
      have hnot : k + 1 ∉ Nat.primesLE k := by simp [Nat.mem_primesLE]
      have hS_step : S (k + 1) - S k =
          if (k + 1).Prime then Real.log (k + 1 : ℕ) / ((k + 1 : ℕ) : ℝ) else 0 := by
        dsimp only [S]; rw [hprimes_succ k]; split_ifs
        · rw [Finset.sum_insert hnot]; ring
        · ring
      have hprime_split : ∑ p ∈ Nat.primesLE (k + 1), (p : ℝ)⁻¹ =
          (∑ p ∈ Nat.primesLE k, (p : ℝ)⁻¹) +
            (if (k + 1).Prime then ((k + 1 : ℕ) : ℝ)⁻¹ else 0) := by
        rw [hprimes_succ k]; split_ifs
        · rw [Finset.sum_insert hnot, add_comm]
        · ring
      rw [hprime_split, ih, Finset.sum_Ico_succ_top hk]
      have hterm : (if (k + 1).Prime then ((k + 1 : ℕ) : ℝ)⁻¹ else 0) =
          (S (k + 1) - S k) / Real.log (k + 1 : ℕ) := by
        rw [hS_step]; split_ifs
        · field_simp [hlogk1_pos.ne']
        · simp
      rw [hterm]; simp only [div_eq_mul_inv]; ring
  have hsum_inv_le : ∑ p ∈ Nat.primesLE M, (p : ℝ)⁻¹ ≤ Real.log (Real.log M) + 6 := by
    rw [hsum_inv_eq M hM]
    have hSM : S M / Real.log M ≤ 1 + 2 / Real.log M := by
      have hle := sum_primesLE_log_div_le (by omega : 1 ≤ M)
      rw [div_le_iff₀ hlogM_pos]
      have h1 : (1 + 2 / Real.log M) * Real.log M = Real.log M + 2 := by
        field_simp [hlogM_pos.ne']
      linarith
    have habel : ∑ n ∈ Finset.Ico 2 M,
          S n * ((Real.log n)⁻¹ - (Real.log (n + 1 : ℕ))⁻¹) ≤
        2 * ((Real.log 2)⁻¹ - (Real.log M)⁻¹) +
          (Real.log (Real.log M) - Real.log (Real.log 2)) := by
      have hterm_le : ∀ n ∈ Finset.Ico 2 M,
          S n * ((Real.log n)⁻¹ - (Real.log (n + 1 : ℕ))⁻¹) ≤
          2 * ((Real.log n)⁻¹ - (Real.log (n + 1 : ℕ))⁻¹) +
            (Real.log (Real.log (n + 1 : ℕ)) - Real.log (Real.log n)) := by
        intro n hn
        have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
        have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hlogn1_pos : 0 < Real.log (n + 1 : ℕ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
        have hdiff_nonneg : 0 ≤ (Real.log n)⁻¹ - (Real.log (n + 1 : ℕ))⁻¹ :=
          sub_nonneg.mpr (inv_anti₀ hlogn_pos (Real.log_le_log (by positivity)
            (by exact_mod_cast Nat.le_succ n)))
        have hstep1 := mul_le_mul_of_nonneg_right (sum_primesLE_log_div_le (by omega : 1 ≤ n))
          hdiff_nonneg
        have hloglog : Real.log n * ((Real.log n)⁻¹ - (Real.log (n + 1 : ℕ))⁻¹) ≤
            Real.log (Real.log (n + 1 : ℕ)) - Real.log (Real.log n) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hlogn_pos hlogn1_pos)
          rw [Real.log_div hlogn_pos.ne' hlogn1_pos.ne'] at h1
          have h2 : Real.log n * ((Real.log n)⁻¹ - (Real.log (n + 1 : ℕ))⁻¹) =
              1 - Real.log n / Real.log (n + 1 : ℕ) := by
            field_simp [hlogn_pos.ne', hlogn1_pos.ne']
          linarith
        linarith
      calc ∑ n ∈ Finset.Ico 2 M, S n * ((Real.log n)⁻¹ - (Real.log (n + 1 : ℕ))⁻¹)
          ≤ ∑ n ∈ Finset.Ico 2 M,
              (2 * ((Real.log n)⁻¹ - (Real.log (n + 1 : ℕ))⁻¹) +
                (Real.log (Real.log (n + 1 : ℕ)) - Real.log (Real.log n))) :=
            Finset.sum_le_sum hterm_le
        _ = 2 * (∑ n ∈ Finset.Ico 2 M, ((Real.log n)⁻¹ - (Real.log (n + 1 : ℕ))⁻¹)) +
              ∑ n ∈ Finset.Ico 2 M, (Real.log (Real.log (n + 1 : ℕ)) - Real.log (Real.log n)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 2 * ((Real.log 2)⁻¹ - (Real.log M)⁻¹) +
              (Real.log (Real.log M) - Real.log (Real.log 2)) := by
            congr 1
            · congr 1
              have htel := sum_Ico_sub_succ (fun n : ℕ ↦ -(Real.log n)⁻¹) hM
              have hcongr : ∑ n ∈ Finset.Ico 2 M, ((Real.log n)⁻¹ - (Real.log (n + 1 : ℕ))⁻¹) =
                  ∑ n ∈ Finset.Ico 2 M, (-(Real.log (n + 1 : ℕ))⁻¹ - -(Real.log n)⁻¹) :=
                Finset.sum_congr rfl fun _ _ ↦ by ring
              rw [hcongr, htel]; simp only [Nat.cast_ofNat]; ring
            · simpa only [Nat.cast_ofNat] using
                sum_Ico_sub_succ (fun n : ℕ ↦ Real.log (Real.log n)) hM
    have hinv2 : (Real.log 2)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hneg_loglog2 : -Real.log (Real.log 2) ≤ 1 := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : (0 : ℝ) < Real.log 2))
      rw [Real.log_inv] at h1; linarith
    have hdivM : 2 / Real.log M = 2 * (Real.log M)⁻¹ := div_eq_mul_inv 2 _
    linarith
  have hsq_sum : ∑ p ∈ Nat.primesLE M, (2 : ℝ) * ((p : ℝ) ^ 2)⁻¹ ≤ 2 := by
    have hsub : Nat.primesLE M ⊆ Finset.Icc 2 M := fun p hp ↦
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).two_le, (Nat.mem_primesLE.mp hp).1⟩
    calc ∑ p ∈ Nat.primesLE M, (2 : ℝ) * ((p : ℝ) ^ 2)⁻¹
        ≤ ∑ n ∈ Finset.Icc 2 M, (2 : ℝ) * ((n : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ ∑ n ∈ Finset.Icc 2 M, (2 : ℝ) * (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
          have hsub_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          have hn1 : (n : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
            linarith
          have hdiff : ((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹ =
              1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
            rw [hsub_eq]; field_simp [hn0, hn1]; ring
          rw [hdiff]
          refine mul_le_mul_of_nonneg_left ?_ zero_le_two
          have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
          rw [one_div, inv_le_inv₀ (by nlinarith) (by rw [hsub_eq]; nlinarith)]
          rw [hsub_eq]; nlinarith
      _ = 2 * ∑ n ∈ Finset.Ico 1 M, ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
          rw [← Finset.mul_sum]; congr 1
          refine Finset.sum_bij (fun n _ ↦ n - 1) ?_ ?_ ?_ (fun n hn ↦ by
            rw [Nat.sub_add_cancel (by have := (Finset.mem_Icc.mp hn).1; omega)])
          · intro n hn; simp only [Finset.mem_Icc, Finset.mem_Ico] at hn ⊢; omega
          · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
          · intro k hk; simp only [Finset.mem_Ico] at hk
            exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      _ = 2 * ((1 : ℝ) - (M : ℝ)⁻¹) := by
          congr 1
          have htel := sum_Ico_sub_succ (fun n : ℕ ↦ -(n : ℝ)⁻¹) (by omega : 1 ≤ M)
          have hcongr : ∑ n ∈ Finset.Ico 1 M, ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) =
              ∑ n ∈ Finset.Ico 1 M, (-((n + 1 : ℕ) : ℝ)⁻¹ - -(n : ℝ)⁻¹) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hcongr, htel]; simp; ring
      _ ≤ 2 := by linarith [show (0 : ℝ) ≤ (M : ℝ)⁻¹ by positivity]
  have hlog_sum : ∑ p ∈ Nat.primesLE M, -Real.log (1 - (p : ℝ)⁻¹) ≤
      Real.log (Real.log M) + 8 := by
    have hpt : ∀ p ∈ Nat.primesLE M,
        -Real.log (1 - (p : ℝ)⁻¹) ≤ (p : ℝ)⁻¹ + 2 * ((p : ℝ) ^ 2)⁻¹ := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
      have h1sub : (1 : ℝ) / 2 ≤ 1 - (p : ℝ)⁻¹ := by
        have : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ zero_lt_two hp2
        linarith
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 - (p : ℝ)⁻¹))
      rw [Real.log_inv] at h1
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (1 - (p : ℝ)⁻¹)⁻¹ - 1 = (p : ℝ)⁻¹ + ((p : ℝ) ^ 2)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹ := by
        have h1eq : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / (p : ℝ) := by field_simp [hp0]
        rw [h1eq]; field_simp [hp0, hp1]; ring
      have h3 : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) zero_lt_two]; linarith
      have h4 : ((p : ℝ) ^ 2)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹ ≤ 2 * ((p : ℝ) ^ 2)⁻¹ := by
        nlinarith [inv_nonneg.mpr (sq_nonneg (p : ℝ))]
      linarith
    calc ∑ p ∈ Nat.primesLE M, -Real.log (1 - (p : ℝ)⁻¹)
        ≤ ∑ p ∈ Nat.primesLE M, ((p : ℝ)⁻¹ + 2 * ((p : ℝ) ^ 2)⁻¹) := Finset.sum_le_sum hpt
      _ = (∑ p ∈ Nat.primesLE M, (p : ℝ)⁻¹) +
            ∑ p ∈ Nat.primesLE M, 2 * ((p : ℝ) ^ 2)⁻¹ := Finset.sum_add_distrib
      _ ≤ Real.log (Real.log M) + 8 := by linarith
  have hprod_eq : ∏ p ∈ Nat.primesLE M, (1 - (p : ℝ)⁻¹) =
      Real.exp (-∑ p ∈ Nat.primesLE M, -Real.log (1 - (p : ℝ)⁻¹)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
    rw [neg_neg, Real.exp_log (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1))]
  rw [hprod_eq, div_eq_mul_inv, ← Real.exp_log hlogM_pos, ← Real.exp_neg, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

end PaperLib.NumberTheory
