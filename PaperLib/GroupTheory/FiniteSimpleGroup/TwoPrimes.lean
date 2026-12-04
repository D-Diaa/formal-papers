module

public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Data.Nat.Choose.Central
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.NormNum.Prime

/-!
# Elementary Two-Primes Gap Bounds

This module proves (under standard Lean axioms) the existence of two distinct primes in
`(m, 2 * m - 6]` for `m ≥ 12`, together with the corollaries giving two distinct primes in
`(n / 2, n - 6]` for `n ≥ 24` and in `(n / 2, n - 3]` for `n ≥ 17`. The proof adapts Erdős's
central-binomial proof of Bertrand's postulate (`Mathlib.NumberTheory.Bertrand`) for `m ≥ 2048`
and covers `12 ≤ m < 2048` via an explicit 12-pair prime ladder.

## Main declarations

- `PaperLib.exists_two_primes_lt_and_le_two_mul_sub_six`: for `12 ≤ m`, two distinct primes in
  `(m, 2 * m - 6]`.
- `PaperLib.exists_two_primes_half_lt_and_le_sub_six`: for `24 ≤ n`, two distinct primes in
  `(n / 2, n - 6]`.
- `PaperLib.exists_two_primes_half_lt_and_le_sub_three`: for `17 ≤ n`, two distinct primes in
  `(n / 2, n - 3]`.
- `Equiv.Perm.exists_two_primes_gt_half_le_sub_six`, `Equiv.Perm.exists_two_primes_lps`:
  compatibility wrappers in `Equiv.Perm` derived from the `PaperLib` theorems above.
-/

public section

namespace PaperLib

/-- Real analytic inequality for proving two distinct primes exist in `(n, 2 * n - 6]` for
`2048 ≤ n`. -/
private lemma real_two_primes_inequality {x : ℝ} (x_large : (2048 : ℝ) ≤ x) :
    x * (2 * x) ^ (7 : ℝ) * (2 * x) ^ Real.sqrt (2 * x) * 4 ^ (2 * x / 3) ≤ 4 ^ x := by
  let f : ℝ → ℝ := fun x ↦
    Real.log x + 7 * Real.log (2 * x) + Real.sqrt (2 * x) * Real.log (2 * x) -
      Real.log 4 / 3 * x
  have hf' : ∀ x : ℝ, 0 < x →
      0 < x * (2 * x) ^ (7 : ℝ) * (2 * x) ^ Real.sqrt (2 * x) / 4 ^ (x / 3) := fun x h ↦
    div_pos (mul_pos (mul_pos h (Real.rpow_pos_of_pos (mul_pos two_pos h) _))
      (Real.rpow_pos_of_pos (mul_pos two_pos h) _))
      (Real.rpow_pos_of_pos four_pos _)
  have hf : ∀ x : ℝ, 0 < x →
      f x = Real.log (x * (2 * x) ^ (7 : ℝ) * (2 * x) ^ Real.sqrt (2 * x) / 4 ^ (x / 3)) := by
    intro x h5
    have h6 := mul_pos (zero_lt_two' ℝ) h5
    have h7 := Real.rpow_pos_of_pos h6 (7 : ℝ)
    have h8 := Real.rpow_pos_of_pos h6 (Real.sqrt (2 * x))
    rw [Real.log_div (mul_pos (mul_pos h5 h7) h8).ne' (Real.rpow_pos_of_pos four_pos _).ne',
      Real.log_mul (mul_pos h5 h7).ne' h8.ne', Real.log_mul h5.ne' h7.ne',
      Real.log_rpow h6, Real.log_rpow h6, Real.log_rpow zero_lt_four,
      ← mul_div_right_comm, ← mul_div, mul_comm x]
  have h5 : 0 < x := lt_of_lt_of_le (by norm_num1) x_large
  rw [← div_le_one (Real.rpow_pos_of_pos four_pos x), ← div_div_eq_mul_div,
    ← Real.rpow_sub four_pos, ← mul_div 2 x, mul_div_left_comm, ← mul_one_sub,
    (by norm_num1 : (1 : ℝ) - 2 / 3 = 1 / 3),
    mul_one_div, ← Real.log_nonpos_iff (hf' x h5).le, ← hf x h5]
  have hconc : ConcaveOn ℝ (Set.Ioi (0.5 : ℝ)) f := by
    apply ConcaveOn.sub
    · apply ConcaveOn.add
      · apply ConcaveOn.add
        · exact strictConcaveOn_log_Ioi.concaveOn.subset
            (Set.Ioi_subset_Ioi (by norm_num)) (convex_Ioi 0.5)
        · have hlog2 : ConcaveOn ℝ (Set.Ioi (0.5 : ℝ)) (fun x : ℝ ↦ Real.log (2 * x)) := by
            have hcomp := strictConcaveOn_log_Ioi.concaveOn.comp_linearMap
              ((2 : ℝ) • LinearMap.id)
            exact hcomp.subset (fun t ht ↦ by
              simp only [Set.mem_Ioi, Set.mem_preimage, LinearMap.smul_apply,
                LinearMap.id_coe, id_eq, smul_eq_mul] at ht ⊢
              linarith) (convex_Ioi 0.5)
          exact hlog2.smul (by norm_num1 : (0 : ℝ) ≤ 7)
      · convert! (strictConcaveOn_sqrt_mul_log_Ioi.concaveOn.comp_linearMap
          ((2 : ℝ) • LinearMap.id)) using 1
        ext t
        simp only [Set.mem_Ioi, Set.mem_preimage, LinearMap.smul_apply,
          LinearMap.id_coe, id_eq, smul_eq_mul]
        rw [← mul_lt_mul_iff_right₀ two_pos]
        norm_num1
        rfl
    · apply ConvexOn.smul
      · exact div_nonneg (Real.log_nonneg (by norm_num1)) (by norm_num1)
      · exact convexOn_id (convex_Ioi (0.5 : ℝ))
  suffices ∃ x1 x2 : ℝ, 0.5 < x1 ∧ x1 < x2 ∧ x2 ≤ x ∧ 0 ≤ f x1 ∧ f x2 ≤ 0 by
    obtain ⟨x1, x2, h1, h2, h0, h3, h4⟩ := this
    exact (hconc.right_le_of_le_left'' h1 ((h1.trans h2).trans_le h0) h2 h0 (h4.trans h3)).trans h4
  refine ⟨18, 2048, by norm_num1, by norm_num1, x_large, ?_, ?_⟩
  · have hsq : Real.sqrt (2 * 18 : ℝ) = 6 :=
      (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    rw [hf _ (by norm_num1), Real.log_nonneg_iff (by positivity), hsq, one_le_div (by norm_num1)]
    norm_num1
  · have hsq : Real.sqrt (2 * 2048 : ℝ) = 64 :=
      (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    rw [hf _ (by norm_num1), Real.log_nonpos_iff (hf' _ (by norm_num1)).le, hsq,
      div_le_one (by positivity)]
    have h4096 : (2 * 2048 : ℝ) = 2 ^ (12 : ℝ) := by norm_num1
    have h2048 : (2048 : ℝ) = 2 ^ (11 : ℝ) := by norm_num1
    have h4 : (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num1
    rw [h4096, h2048, h4, ← Real.rpow_mul (by norm_num1), ← Real.rpow_mul (by norm_num1),
      ← Real.rpow_mul (by norm_num1), ← Real.rpow_add (by norm_num1),
      ← Real.rpow_add (by norm_num1)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num1)
    norm_num1

private lemma nat_two_primes_inequality {n : ℕ} (n_large : 2048 ≤ n) :
    n * (2 * n) ^ 7 * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) ≤ 4 ^ n := by
  rw [← @Nat.cast_le ℝ]
  simp only [Nat.cast_mul, Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_ofNat]
  refine _root_.trans ?_ (real_two_primes_inequality (mod_cast n_large))
  gcongr
  · have : 0 < 2 * n := by omega
    exact mod_cast this
  · exact mod_cast Real.nat_sqrt_le_real_sqrt
  · norm_num1
  · exact Nat.cast_div_le.trans (by norm_cast)

/-- For `2048 ≤ n`, there exist two distinct primes `p₁ < p₂` in `(n, 2 * n - 6]`. -/
private lemma exists_two_primes_lt_and_le_two_mul_sub_six_large {n : ℕ} (hn : 2048 ≤ n) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ n < p₁ ∧ p₁ < p₂ ∧ p₂ ≤ 2 * n - 6 := by
  have hlow : 4 ^ n < n * n.centralBinom :=
    Nat.four_pow_lt_mul_centralBinom n (by omega)
  by_contra hno
  push Not at hno
  let f : ℕ → ℕ := fun p ↦ p ^ n.centralBinom.factorization p
  let P_lo : Finset ℕ := (Finset.range (2 * n / 3 + 1)).filter Nat.Prime
  let P_hi : Finset ℕ := (Finset.Ioc n (2 * n)).filter Nat.Prime
  have hcb_eq : n.centralBinom = (∏ p ∈ P_lo, f p) * ∏ p ∈ P_hi, f p := by
    have hdisj : _root_.Disjoint P_lo P_hi := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_filter, Finset.mem_range] at hp1
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp2
      omega
    rw [← Finset.prod_union hdisj]
    refine (n.prod_pow_factorization_centralBinom).symm.trans ?_
    symm
    apply Finset.prod_subset
    · intro p hp
      rw [Finset.mem_range]
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · rw [Finset.mem_filter, Finset.mem_range] at hp1; omega
      · rw [Finset.mem_filter, Finset.mem_Ioc] at hp2; omega
    · intro p hp hnot
      rw [Finset.mem_range] at hp
      by_cases hpr : p.Prime
      · have hgt : 2 * n / 3 < p := by
          by_contra hle; exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), hpr⟩))
        have hle_n : p ≤ n := by
          by_contra hgt_n; exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hpr⟩))
        have h23 : 2 * n < 3 * p := by omega
        dsimp only [f]
        rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) hle_n h23,
          pow_zero]
      · dsimp only [f]
        rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hpr, pow_zero]
  have hPhi_card : P_hi.card ≤ 7 := by
    let A := (Finset.Ioc n (2 * n - 6)).filter Nat.Prime
    let B := Finset.Ioc (2 * n - 6) (2 * n)
    have hsub : P_hi ⊆ A ∪ B := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp
      by_cases hle : p ≤ 2 * n - 6
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp.1.1, hle⟩, hp.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨by omega, hp.1.2⟩)
    have hA_card : A.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p₁ hp₁ p₂ hp₂
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp₁ hp₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd (hno p₁ p₂ hp₁.2 hp₂.2 hp₁.1.1 hlt) (by omega)
      · exact absurd (hno p₂ p₁ hp₂.2 hp₁.2 hp₂.1.1 hgt) (by omega)
    have hB_card : B.card = 6 := by
      rw [Nat.card_Ioc]; omega
    calc P_hi.card ≤ (A ∪ B).card := Finset.card_le_card hsub
      _ ≤ A.card + B.card := Finset.card_union_le A B
      _ ≤ 1 + 6 := by omega
  have hprod_hi : ∏ p ∈ P_hi, f p ≤ (2 * n) ^ 7 := by
    refine (Finset.prod_le_prod fun p _ ↦
      Nat.pow_factorization_choose_le (by omega : 0 < 2 * n)).trans ?_
    rw [Finset.prod_const]
    exact Nat.pow_le_pow_right (by omega) hPhi_card
  have hprod_lo : ∏ p ∈ P_lo, f p ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not P_lo (· ≤ Nat.sqrt (2 * n))]
    apply Nat.mul_le_mul
    · refine (Finset.prod_le_prod fun p _ ↦
        Nat.pow_factorization_choose_le (by omega : 0 < 2 * n)).trans ?_
      rw [Finset.prod_const]
      have hIcc : (Finset.Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      refine Nat.pow_le_pow_right (by omega)
        ((Finset.card_le_card fun x hx ↦ ?_).trans hIcc.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod fun p hp ↦ (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
        refine (Nat.pow_le_pow_right (Finset.mem_filter.mp h1).2.one_lt.le ?_).trans
          (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp h2))
      · refine Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) ?_
        exact fun p hp _ ↦ (Finset.mem_filter.mp hp).2.one_lt.le
  have hcb_le : n.centralBinom ≤ (2 * n) ^ 7 * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
    rw [hcb_eq]
    calc (∏ p ∈ P_lo, f p) * (∏ p ∈ P_hi, f p)
        ≤ ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)) * (2 * n) ^ 7 :=
          Nat.mul_le_mul hprod_lo hprod_hi
      _ = (2 * n) ^ 7 * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by ring
  have hcontra : n * n.centralBinom ≤ 4 ^ n := by
    calc n * n.centralBinom
        ≤ n * ((2 * n) ^ 7 * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)) :=
          Nat.mul_le_mul_left n hcb_le
      _ = n * (2 * n) ^ 7 * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by ring
      _ ≤ 4 ^ n := nat_two_primes_inequality hn
  omega

/-- For every `m ≥ 12`, there exist two distinct primes `p₁ < p₂` in `(m, 2 * m - 6]`. -/
theorem exists_two_primes_lt_and_le_two_mul_sub_six {m : ℕ} (hm : 12 ≤ m) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ m < p₁ ∧ p₁ < p₂ ∧ p₂ ≤ 2 * m - 6 := by
  by_cases h2048 : 2048 ≤ m
  · exact exists_two_primes_lt_and_le_two_mul_sub_six_large h2048
  · by_cases h1 : 1035 ≤ m
    · exact ⟨2053, 2063, by norm_num, by norm_num, by omega, by omega, by omega⟩
    · by_cases h2 : 528 ≤ m
      · exact ⟨1039, 1049, by norm_num, by norm_num, by omega, by omega, by omega⟩
      · by_cases h3 : 277 ≤ m
        · exact ⟨541, 547, by norm_num, by norm_num, by omega, by omega, by omega⟩
        · by_cases h4 : 144 ≤ m
          · exact ⟨277, 281, by norm_num, by norm_num, by omega, by omega, by omega⟩
          · by_cases h5 : 79 ≤ m
            · exact ⟨149, 151, by norm_num, by norm_num, by omega, by omega, by omega⟩
            · by_cases h6 : 45 ≤ m
              · exact ⟨79, 83, by norm_num, by norm_num, by omega, by omega, by omega⟩
              · by_cases h7 : 30 ≤ m
                · exact ⟨47, 53, by norm_num, by norm_num, by omega, by omega, by omega⟩
                · by_cases h8 : 22 ≤ m
                  · exact ⟨31, 37, by norm_num, by norm_num, by omega, by omega, by omega⟩
                  · by_cases h9 : 18 ≤ m
                    · exact ⟨23, 29, by norm_num, by norm_num, by omega, by omega, by omega⟩
                    · by_cases h10 : 15 ≤ m
                      · exact ⟨19, 23, by norm_num, by norm_num, by omega, by omega, by omega⟩
                      · by_cases h11 : 13 ≤ m
                        · exact ⟨17, 19, by norm_num, by norm_num, by omega, by omega, by omega⟩
                        · exact ⟨13, 17, by norm_num, by norm_num, by omega, by omega, by omega⟩

/-- For every `n ≥ 24`, there exist two distinct primes `p₁ < p₂` in `(n / 2, n - 6]`. -/
theorem exists_two_primes_half_lt_and_le_sub_six {n : ℕ} (hn : 24 ≤ n) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ n < 2 * p₁ ∧ p₁ < p₂ ∧ p₂ + 6 ≤ n := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hgt, hlt, hle⟩ :=
    exists_two_primes_lt_and_le_two_mul_sub_six (m := n / 2) (by omega)
  exact ⟨p₁, p₂, hp₁, hp₂, by omega, hlt, by omega⟩

/-- For every `n ≥ 17`, there exist two distinct primes `p₁ < p₂` in `(n / 2, n - 3]`. -/
theorem exists_two_primes_half_lt_and_le_sub_three {n : ℕ} (hn : 17 ≤ n) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ n < 2 * p₁ ∧ p₁ < p₂ ∧ p₂ + 3 ≤ n := by
  by_cases h24 : 24 ≤ n
  · obtain ⟨p₁, p₂, hp₁, hp₂, hgt, hlt, hle⟩ :=
      exists_two_primes_half_lt_and_le_sub_six h24
    exact ⟨p₁, p₂, hp₁, hp₂, hgt, hlt, by omega⟩
  · by_cases h21 : n ≤ 21
    · exact ⟨11, 13, by norm_num, by norm_num, by omega, by omega, by omega⟩
    · exact ⟨13, 17, by norm_num, by norm_num, by omega, by omega, by omega⟩

end PaperLib

namespace Equiv.Perm

/-- Compatibility alias for `PaperLib.exists_two_primes_lt_and_le_two_mul_sub_six`: for every
`m ≥ 12`, there exist two distinct primes `p₁ < p₂` in `(m, 2 * m - 6]`. -/
theorem exists_two_primes_gt_half_le_sub_six {m : ℕ} (hm : 12 ≤ m) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ m < p₁ ∧ p₁ < p₂ ∧ p₂ ≤ 2 * m - 6 :=
  PaperLib.exists_two_primes_lt_and_le_two_mul_sub_six hm

/-- For every `n ≥ 17`, there exist two distinct primes `p₁ < p₂` with `n / 2 < p₁ < p₂ ≤ n - 3`,
satisfying `p₁ + 4 ≤ n`, `p₁ + 5 ≤ n` whenever `n` is a prime power (in fact unconditionally),
and `p₁ + 6 ≤ n` whenever `n = 2 ^ m` with `m ≥ 3` and `m ≠ 4` (in fact whenever `24 ≤ n`). -/
theorem exists_two_primes_lps {n : ℕ} (hn : 17 ≤ n) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ n < 2 * p₁ ∧ p₁ < p₂ ∧ p₂ + 3 ≤ n ∧
      p₁ + 4 ≤ n ∧
      ((∃ q m : ℕ, q.Prime ∧ 1 ≤ m ∧ n = q ^ m) → p₁ + 5 ≤ n) ∧
      ((∃ m : ℕ, 3 ≤ m ∧ m ≠ 4 ∧ n = 2 ^ m) → p₁ + 6 ≤ n) := by
  by_cases h24 : 24 ≤ n
  · obtain ⟨p₁, p₂, hp₁, hp₂, hgt, hlt, hle⟩ :=
      PaperLib.exists_two_primes_half_lt_and_le_sub_six h24
    exact ⟨p₁, p₂, hp₁, hp₂, hgt, hlt, by omega, by omega, fun _ ↦ by omega, fun _ ↦ by omega⟩
  · obtain ⟨p₁, p₂, hp₁, hp₂, hgt, hlt, hle⟩ :=
      PaperLib.exists_two_primes_half_lt_and_le_sub_three hn
    have hodd : ∀ p : ℕ, p.Prime → 2 < p → p % 2 = 1 := fun p hp h2 ↦ by
      by_contra h
      rcases hp.eq_one_or_self_of_dvd 2 ⟨p / 2, by omega⟩ with h1 | h1 <;> omega
    have h1 : p₁ % 2 = 1 := hodd p₁ hp₁ (by omega)
    have h2 : p₂ % 2 = 1 := hodd p₂ hp₂ (by omega)
    have hno_pow2 : ¬ ∃ m : ℕ, 3 ≤ m ∧ m ≠ 4 ∧ n = 2 ^ m := by
      rintro ⟨m, hm3, hm4, hnm⟩
      have : m ≤ 4 := by
        by_contra h5
        have : 32 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ m)
        omega
      interval_cases m
      · omega
      · exact hm4 rfl
    exact ⟨p₁, p₂, hp₁, hp₂, hgt, hlt, hle, by omega, fun _ ↦ by omega,
      fun h ↦ (hno_pow2 h).elim⟩

end Equiv.Perm
