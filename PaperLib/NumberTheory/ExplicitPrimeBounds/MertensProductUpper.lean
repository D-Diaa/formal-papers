/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import TauCeti.NumberTheory.ArithmeticFunction.VonMangoldt
import TauCeti.NumberTheory.Chebyshev.Mertens
import TauCeti.NumberTheory.Chebyshev.PrimeTail

/-!
# Explicit Upper Bound for Mertens' Product

This module establishes an explicit upper bound for Mertens' product
$\prod_{p \le N} (1 - 1/p)$ for all integers $N \ge 2$, proved under standard Lean axioms using
Chebyshev's factorial identity, discrete Abel summation for $N \ge 59$, and finite interval
verification for $2 \le N < 59$.

## Main declarations

- `PaperLib.NumberTheory.ExplicitPrimeBounds.mertensProd_le_66_div_100`: explicit Mertens product
  upper bound $\prod_{p \le N} (1 - 1/p) \le \frac{66}{100 \log N}$ for all integers $N \ge 2$.

## References

- F. Mertens, *Ein Beitrag zur analytischen Zahlentheorie*, J. Reine Angew. Math. **78** (1874),
  46–62 (`doi:10.1515/crll.1874.78.46`).
- J. B. Rosser and L. Schoenfeld, *Approximate formulas for some functions of prime numbers*,
  Illinois J. Math. **6** (1962), 64–94 (`doi:10.1215/ijm/1255631807`).
- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford
  University Press, 2008 (`doi:10.1093/oso/9780199219858.001.0001`).
- G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed., American
  Mathematical Society, 2015 (`doi:10.1090/gsm/163`).
-/

public section

namespace PaperLib.NumberTheory.ExplicitPrimeBounds

private def primesLe59List : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]

private def primesLe59Triples : List (ℕ × ℕ × ℕ × ℕ) :=
  [(2, 2, 0, 0), (3, 0, 2, 0), (5, 0, 0, 2), (7, 1, 0, 2), (11, 0, 0, 3),
   (13, 2, 2, 1), (17, 2, 1, 2), (19, 0, 1, 3), (23, 2, 3, 1), (29, 5, 3, 0),
   (31, 2, 5, 0), (37, 5, 2, 1), (41, 6, 3, 0), (43, 0, 1, 4), (47, 1, 2, 3),
   (53, 6, 2, 1), (59, 4, 2, 2)]

private lemma filter_prime_Icc_59_eq :
    (Finset.Icc 1 59).filter Nat.Prime = primesLe59List.toFinset := by
  decide

private lemma primesLe59List_nodup : primesLe59List.Nodup := by
  decide

private lemma filter_prime_Icc_eq_primesLE (N : ℕ) :
    (Finset.Icc 1 N).filter Nat.Prime = Nat.primesLE N := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
  exact ⟨fun ⟨⟨_, hN⟩, hp⟩ ↦ ⟨hN, hp⟩, fun ⟨hN, hp⟩ ↦ ⟨⟨hp.one_le, hN⟩, hp⟩⟩

private lemma mertensProd_59_lt :
    ∏ p ∈ (Finset.Icc 1 59).filter Nat.Prime, (1 - 1 / (p : ℝ)) < (1338 / 10000 : ℝ) := by
  have hQ : (∏ p ∈ primesLe59List.toFinset, (1 - 1 / (p : ℚ))) < 1338 / 10000 := by
    rw [List.prod_toFinset _ (by decide : primesLe59List.Nodup)]
    norm_num [primesLe59List]
  have hR : ∏ p ∈ (Finset.Icc 1 59).filter Nat.Prime, (1 - 1 / (p : ℝ)) =
      ((∏ p ∈ primesLe59List.toFinset, (1 - 1 / (p : ℚ)) : ℚ) : ℝ) := by
    rw [filter_prime_Icc_59_eq, Rat.cast_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    push_cast
    rfl
  rw [hR]
  simpa using Rat.cast_lt (K := ℝ).mpr hQ

private lemma prime_Icc_split_59 {N : ℕ} (hN : 60 ≤ N) :
    (Finset.Icc 1 N).filter Nat.Prime =
      (Finset.Icc 1 59).filter Nat.Prime ∪ (Finset.Icc 60 N).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩
    by_cases h59 : p ≤ 59
    · exact Or.inl ⟨⟨h1, h59⟩, hp⟩
    · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
  · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩

private lemma prime_Icc_disjoint_59 {N : ℕ} :
    Disjoint ((Finset.Icc 1 59).filter Nat.Prime) ((Finset.Icc 60 N).filter Nat.Prime) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
  omega

private lemma log_le_of_sq_le_pow235 {p a b c : ℕ} (hp : 2 ≤ p)
    (hle : p ^ 2 ≤ 2 ^ a * 3 ^ b * 5 ^ c) :
    Real.log (p : ℝ) ≤
      ((a : ℝ) / 2) * Real.log 2 + ((b : ℝ) / 2) * Real.log 3 +
        ((c : ℝ) / 2) * Real.log 5 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hleR : (p : ℝ) ^ 2 ≤ (2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c := by exact_mod_cast hle
  have hlog : Real.log ((p : ℝ) ^ 2) ≤ Real.log ((2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c) :=
    Real.log_le_log (by positivity) hleR
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma sum_log_mul_le_of_triples (w : ℕ → ℚ) :
    ∀ L : List (ℕ × ℕ × ℕ × ℕ),
      (∀ t ∈ L, 2 ≤ t.1 ∧ t.1 ^ 2 ≤ 2 ^ t.2.1 * 3 ^ t.2.2.1 * 5 ^ t.2.2.2 ∧ 0 ≤ w t.1) →
      (L.map (fun t ↦ Real.log (t.1 : ℝ) * (w t.1 : ℝ))).sum ≤
        ((L.map (fun t ↦ ((t.2.1 : ℚ) / 2) * w t.1)).sum : ℝ) * Real.log 2 +
          ((L.map (fun t ↦ ((t.2.2.1 : ℚ) / 2) * w t.1)).sum : ℝ) * Real.log 3 +
          ((L.map (fun t ↦ ((t.2.2.2 : ℚ) / 2) * w t.1)).sum : ℝ) * Real.log 5
  | [], _ => by simp
  | t :: ts, h => by
    have ht := h t List.mem_cons_self
    have hts := sum_log_mul_le_of_triples w ts fun s hs ↦ h s (List.mem_cons_of_mem t hs)
    have hlog := log_le_of_sq_le_pow235 ht.1 ht.2.1
    have hw_nn : (0 : ℝ) ≤ (w t.1 : ℝ) := Rat.cast_nonneg.mpr ht.2.2
    have hmul : Real.log (t.1 : ℝ) * (w t.1 : ℝ) ≤
        ((((t.2.1 : ℚ) / 2) * w t.1 : ℚ) : ℝ) * Real.log 2 +
          ((((t.2.2.1 : ℚ) / 2) * w t.1 : ℚ) : ℝ) * Real.log 3 +
          ((((t.2.2.2 : ℚ) / 2) * w t.1 : ℚ) : ℝ) * Real.log 5 := by
      have h1 := mul_le_mul_of_nonneg_right hlog hw_nn
      push_cast
      linarith
    simp only [List.map_cons, List.sum_cons, Rat.cast_add]
    linarith

private lemma primesLe59Triples_spec :
    ∀ t ∈ primesLe59Triples,
      2 ≤ t.1 ∧ t.1 ^ 2 ≤ 2 ^ t.2.1 * 3 ^ t.2.2.1 * 5 ^ t.2.2.2 := by
  have hall :
      primesLe59Triples.all (fun t ↦
        decide (2 ≤ t.1 ∧ t.1 ^ 2 ≤ 2 ^ t.2.1 * 3 ^ t.2.2.1 * 5 ^ t.2.2.2)) = true := by
    decide
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp hall t ht)

private lemma sum_primesLE_59_eq_triples (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE 59, f p = (primesLe59Triples.map (fun t ↦ f t.1)).sum := by
  have hsub : Nat.primesLE 59 = primesLe59List.toFinset := by
    rw [← filter_prime_Icc_eq_primesLE, filter_prime_Icc_59_eq]
  have hmap : primesLe59Triples.map (·.1) = primesLe59List := rfl
  rw [hsub, List.sum_toFinset _ (by decide : primesLe59List.Nodup), ← hmap, List.map_map]
  rfl

private lemma sum_primesLE_59_log_div_le :
    ∑ p ∈ Nat.primesLE 59, Real.log (p : ℝ) / (p : ℝ) ≤ (292481 / 100000 : ℝ) := by
  let w : ℕ → ℚ := fun p ↦ 1 / (p : ℚ)
  have htri := sum_log_mul_le_of_triples w primesLe59Triples fun t ht ↦ by
    have hsp := primesLe59Triples_spec t ht
    refine ⟨hsp.1, hsp.2, by positivity⟩
  have hsum_eq : ∑ p ∈ Nat.primesLE 59, Real.log (p : ℝ) / (p : ℝ) =
      (primesLe59Triples.map (fun t ↦ Real.log (t.1 : ℝ) * (w t.1 : ℝ))).sum := by
    rw [sum_primesLE_59_eq_triples]
    congr 1
    refine List.map_congr_left fun t _ ↦ ?_
    simp [w, div_eq_mul_inv]
  have hq2 : (primesLe59Triples.map (fun t ↦ ((t.2.1 : ℚ) / 2) * w t.1)).sum ≤
      555499 / 500000 := by
    norm_num [primesLe59Triples, w]
  have hq3 : (primesLe59Triples.map (fun t ↦ ((t.2.2.1 : ℚ) / 2) * w t.1)).sum ≤
      159181 / 200000 := by
    norm_num [primesLe59Triples, w]
  have hq5 : (primesLe59Triples.map (fun t ↦ ((t.2.2.2 : ℚ) / 2) * w t.1)).sum ≤
      198879 / 250000 := by
    norm_num [primesLe59Triples, w]
  have hq2R : ((primesLe59Triples.map (fun t ↦ ((t.2.1 : ℚ) / 2) * w t.1)).sum : ℝ) ≤
      555499 / 500000 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using Rat.cast_le (K := ℝ).mpr hq2
  have hq3R : ((primesLe59Triples.map (fun t ↦ ((t.2.2.1 : ℚ) / 2) * w t.1)).sum : ℝ) ≤
      159181 / 200000 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using Rat.cast_le (K := ℝ).mpr hq3
  have hq5R : ((primesLe59Triples.map (fun t ↦ ((t.2.2.2 : ℚ) / 2) * w t.1)).sum : ℝ) ≤
      198879 / 250000 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using Rat.cast_le (K := ℝ).mpr hq5
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog5_nn : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hcomb :
      ((primesLe59Triples.map (fun t ↦ ((t.2.1 : ℚ) / 2) * w t.1)).sum : ℝ) * Real.log 2 +
        ((primesLe59Triples.map (fun t ↦ ((t.2.2.1 : ℚ) / 2) * w t.1)).sum : ℝ) * Real.log 3 +
        ((primesLe59Triples.map (fun t ↦ ((t.2.2.2 : ℚ) / 2) * w t.1)).sum : ℝ) * Real.log 5 ≤
      (555499 / 500000 : ℝ) * Real.log 2 + (159181 / 200000 : ℝ) * Real.log 3 +
        (198879 / 250000 : ℝ) * Real.log 5 := by
    gcongr
  rw [hsum_eq]
  linarith [htri, hcomb, Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]

private lemma sum_primesLE_59_log_div_mul_sub_one_le :
    ∑ p ∈ Nat.primesLE 59, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      (74006 / 100000 : ℝ) := by
  let w : ℕ → ℚ := fun p ↦ 1 / ((p : ℚ) * ((p : ℚ) - 1))
  have htri := sum_log_mul_le_of_triples w primesLe59Triples fun t ht ↦ by
    have hsp := primesLe59Triples_spec t ht
    refine ⟨hsp.1, hsp.2, ?_⟩
    have ht1 : (1 : ℚ) ≤ t.1 := by exact_mod_cast (by omega : 1 ≤ t.1)
    dsimp only [w]
    have : (0 : ℚ) ≤ (t.1 : ℚ) * ((t.1 : ℚ) - 1) := mul_nonneg (by linarith) (by linarith)
    exact div_nonneg zero_le_one this
  have hsum_eq : ∑ p ∈ Nat.primesLE 59, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) =
      (primesLe59Triples.map (fun t ↦ Real.log (t.1 : ℝ) * (w t.1 : ℝ))).sum := by
    rw [sum_primesLE_59_eq_triples]
    congr 1
    refine List.map_congr_left fun t _ ↦ ?_
    simp [w, div_eq_mul_inv]
  have hq2 : (primesLe59Triples.map (fun t ↦ ((t.2.1 : ℚ) / 2) * w t.1)).sum ≤
      533733 / 1000000 := by
    norm_num [primesLe59Triples, w]
  have hq3 : (primesLe59Triples.map (fun t ↦ ((t.2.2.1 : ℚ) / 2) * w t.1)).sum ≤
      186937 / 1000000 := by
    norm_num [primesLe59Triples, w]
  have hq5 : (primesLe59Triples.map (fun t ↦ ((t.2.2.2 : ℚ) / 2) * w t.1)).sum ≤
      6397 / 62500 := by
    norm_num [primesLe59Triples, w]
  have hq2R : ((primesLe59Triples.map (fun t ↦ ((t.2.1 : ℚ) / 2) * w t.1)).sum : ℝ) ≤
      533733 / 1000000 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using Rat.cast_le (K := ℝ).mpr hq2
  have hq3R : ((primesLe59Triples.map (fun t ↦ ((t.2.2.1 : ℚ) / 2) * w t.1)).sum : ℝ) ≤
      186937 / 1000000 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using Rat.cast_le (K := ℝ).mpr hq3
  have hq5R : ((primesLe59Triples.map (fun t ↦ ((t.2.2.2 : ℚ) / 2) * w t.1)).sum : ℝ) ≤
      6397 / 62500 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using Rat.cast_le (K := ℝ).mpr hq5
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog5_nn : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hcomb :
      ((primesLe59Triples.map (fun t ↦ ((t.2.1 : ℚ) / 2) * w t.1)).sum : ℝ) * Real.log 2 +
        ((primesLe59Triples.map (fun t ↦ ((t.2.2.1 : ℚ) / 2) * w t.1)).sum : ℝ) * Real.log 3 +
        ((primesLe59Triples.map (fun t ↦ ((t.2.2.2 : ℚ) / 2) * w t.1)).sum : ℝ) * Real.log 5 ≤
      (533733 / 1000000 : ℝ) * Real.log 2 + (186937 / 1000000 : ℝ) * Real.log 3 +
        (6397 / 62500 : ℝ) * Real.log 5 := by
    gcongr
  rw [hsum_eq]
  linarith [htri, hcomb, Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]

private lemma log_sixty_bounds :
    (409434456 / 100000000 : ℝ) ≤ Real.log (60 : ℝ) ∧
      Real.log (60 : ℝ) ≤ (409434457 / 100000000 : ℝ) := by
  have h60 : (60 : ℝ) = 2 ^ 2 * 3 * 5 := by norm_num
  have hlog60 : Real.log (60 : ℝ) = 2 * Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [h60, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [hlog60]
  constructor <;>
    linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9,
      Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma log_fifty_nine_ge : (407739 / 100000 : ℝ) ≤ Real.log (59 : ℝ) := by
  have hstep : 1 - ((59 : ℝ) / 60)⁻¹ ≤ Real.log ((59 : ℝ) / 60) :=
    Real.one_sub_inv_le_log_of_pos (by norm_num)
  rw [inv_div, Real.log_div (by norm_num) (by norm_num)] at hstep
  linarith [log_sixty_bounds.1]

private lemma sum_nonprime_vonMangoldt_div_le (k : ℕ) :
    ∑ n ∈ Finset.Ioc 0 k, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / (n : ℝ) ≤
      (78785 / 100000 : ℝ) := by
  have hnonp := ArithmeticFunction.vonMangoldt.sum_Icc_nonprime_div_le k
  have hIcc : Finset.Icc 1 k = Finset.Ioc 0 k := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hIcc] at hnonp
  have hsub : Nat.primesLE k ⊆
      Nat.primesLE 59 ∪ (Nat.primesLE k).filter (fun p : ℕ ↦ (59 : ℝ) < p) := by
    intro p hp
    obtain ⟨hpk, hpr⟩ := Nat.mem_primesLE.mp hp
    by_cases h59 : p ≤ 59
    · exact Finset.mem_union_left _ (Nat.mem_primesLE.mpr ⟨h59, hpr⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, ?_⟩)
      exact_mod_cast (by omega : 59 < p)
  have hdisj : Disjoint (Nat.primesLE 59)
      ((Nat.primesLE k).filter (fun p : ℕ ↦ (59 : ℝ) < p)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Nat.mem_primesLE.mp hp1).1
    have h2 : (59 : ℝ) < (p : ℝ) := (Finset.mem_filter.mp hp2).2
    have h2' : 59 < p := by exact_mod_cast h2
    omega
  have hterm_nn : ∀ p ∈ Nat.primesLE 59 ∪ (Nat.primesLE k).filter (fun p : ℕ ↦ (59 : ℝ) < p),
      0 ≤ Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p hp
    have hpr : p.Prime := by
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact (Nat.mem_primesLE.mp h1).2
      · exact (Nat.mem_primesLE.mp (Finset.mem_filter.mp h2).1).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    exact div_nonneg hlog (mul_nonneg (by linarith) (by linarith))
  have hsplit : ∑ p ∈ Nat.primesLE k, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      (∑ p ∈ Nat.primesLE 59, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) +
        ∑ p ∈ (Nat.primesLE k).filter (fun p : ℕ ↦ (59 : ℝ) < p),
          Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    calc ∑ p ∈ Nat.primesLE k, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ ∑ p ∈ Nat.primesLE 59 ∪ (Nat.primesLE k).filter (fun p : ℕ ↦ (59 : ℝ) < p),
            Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ hterm_nn p hp
      _ = _ := Finset.sum_union hdisj
  have htail_le :
      ∑ p ∈ (Nat.primesLE k).filter (fun p : ℕ ↦ (59 : ℝ) < p),
          Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        (60 / 59 : ℝ) * ∑ p ∈ (Nat.primesLE k).filter (fun p : ℕ ↦ (59 : ℝ) < p),
          Real.log (p : ℝ) / (p : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp59R : (59 : ℝ) < (p : ℝ) := (Finset.mem_filter.mp hp).2
    have hp60 : (60 : ℝ) ≤ (p : ℝ) := by
      have : 59 < p := by exact_mod_cast hp59R
      exact_mod_cast (by omega : 60 ≤ p)
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    have hden1 : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
    have hmul : (60 / 59 : ℝ) * (Real.log (p : ℝ) / (p : ℝ) ^ 2) =
        (60 * Real.log (p : ℝ)) / (59 * (p : ℝ) ^ 2) := by ring
    rw [hmul, div_le_div_iff₀ hden1 (by positivity)]
    have hlin : (59 : ℝ) * (p : ℝ) ≤ 60 * ((p : ℝ) - 1) := by linarith
    have hquad : Real.log (p : ℝ) * (59 * (p : ℝ) ^ 2) ≤
        60 * Real.log (p : ℝ) * ((p : ℝ) * ((p : ℝ) - 1)) := by
      have h1 : Real.log (p : ℝ) * (59 * (p : ℝ)) ≤
          Real.log (p : ℝ) * (60 * ((p : ℝ) - 1)) := mul_le_mul_of_nonneg_left hlin hlog_nn
      nlinarith
    linarith
  have hsq_tail := TauCeti.sum_primesLE_log_div_sq_le (a := (59 : ℝ)) (b := (k : ℝ)) (by norm_num)
  rw [Nat.floor_natCast] at hsq_tail
  have hlog4_lt : Real.log (4 : ℝ) < 2 * (6931471808 / 10000000000 : ℝ) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have htail_num :
      (60 / 59 : ℝ) * ∑ p ∈ (Nat.primesLE k).filter (fun p : ℕ ↦ (59 : ℝ) < p),
          Real.log (p : ℝ) / (p : ℝ) ^ 2 ≤
        (4779 / 100000 : ℝ) := by
    have h1 : (60 / 59 : ℝ) * ∑ p ∈ (Nat.primesLE k).filter (fun p : ℕ ↦ (59 : ℝ) < p),
          Real.log (p : ℝ) / (p : ℝ) ^ 2 ≤
        (60 / 59 : ℝ) * (2 * Real.log (4 : ℝ) / 59) :=
      mul_le_mul_of_nonneg_left hsq_tail (by norm_num)
    linarith
  linarith [hnonp, hsplit, htail_le, htail_num, sum_primesLE_59_log_div_mul_sub_one_le]

private lemma sum_primesLE_log_div_ge {k : ℕ} (hk : 59 ≤ k) :
    Real.log (k : ℝ) - (18403 / 10000 : ℝ) ≤ ∑ p ∈ Nat.primesLE k, Real.log (p : ℝ) / (p : ℝ) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hk59 : (59 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hle_sum := Real.le_sum_log hk1
  rw [Nat.floor_natCast, Real.sum_log_eq_log_factorial] at hle_sum
  have hfact_le := Chebyshev.log_floor_factorial_le_mul_sum_vonMangoldt_div (k : ℝ)
  rw [Nat.floor_natCast] at hfact_le
  have hlogk_ub : Real.log (k : ℝ) ≤ Real.log (59 : ℝ) + (k : ℝ) / 59 - 1 := by
    have hdiv := Real.log_le_sub_one_of_pos (_root_.div_pos hk_pos (by norm_num : (0 : ℝ) < 59))
    rw [Real.log_div hk_pos.ne' (by norm_num)] at hdiv
    linarith
  have hlog59_le_60 : Real.log (59 : ℝ) ≤ Real.log (60 : ℝ) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hlog59_ge2 : (2 : ℝ) ≤ Real.log (59 : ℝ) := by linarith [log_fifty_nine_ge]
  have herr_k : (Real.log (k : ℝ) - 1) / (k : ℝ) ≤ (5245 / 100000 : ℝ) := by
    have h1 : (Real.log (k : ℝ) - 1) / (k : ℝ) ≤ (Real.log (59 : ℝ) - 2 + (k : ℝ) / 59) / (k : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hk_pos.le
    have h2 : (Real.log (59 : ℝ) - 2 + (k : ℝ) / 59) / (k : ℝ) =
        (Real.log (59 : ℝ) - 2) / (k : ℝ) + 1 / 59 := by
      field_simp [hk_pos.ne']
    have h3 : (Real.log (59 : ℝ) - 2) / (k : ℝ) ≤ (Real.log (59 : ℝ) - 2) / 59 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) hk59
    linarith [log_sixty_bounds.2]
  have hvm_lb : Real.log (k : ℝ) - 1 - (5245 / 100000 : ℝ) ≤
      ∑ n ∈ Finset.Ioc 0 k, ArithmeticFunction.vonMangoldt n / (n : ℝ) := by
    have hmul : (k : ℝ) * (Real.log (k : ℝ) - 1 - (Real.log (k : ℝ) - 1) / (k : ℝ)) =
        (k : ℝ) * Real.log (k : ℝ) - (k : ℝ) - Real.log (k : ℝ) + 1 := by
      field_simp [hk_pos.ne']
      ring
    have hprod : (k : ℝ) * (Real.log (k : ℝ) - 1 - (Real.log (k : ℝ) - 1) / (k : ℝ)) ≤
        (k : ℝ) * ∑ n ∈ Finset.Ioc 0 k, ArithmeticFunction.vonMangoldt n / (n : ℝ) := by
      linarith [hle_sum, hfact_le, hmul]
    have hdiv := le_of_mul_le_mul_left hprod hk_pos
    linarith
  have hsplit := Chebyshev.sum_Ioc_vonMangoldt_div_eq_sum_primesLE_add k
  have htail := sum_nonprime_vonMangoldt_div_le k
  linarith

private lemma sum_inv_prime_abel_log {N : ℕ} (hN : 59 ≤ N) :
    ∑ p ∈ (Finset.Icc 60 N).filter Nat.Prime, (1 / (p : ℝ)) =
      (∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / (p : ℝ)) / Real.log (N : ℝ) -
        (∑ p ∈ Nat.primesLE 59, Real.log (p : ℝ) / (p : ℝ)) / Real.log (59 : ℝ) +
        ∑ k ∈ Finset.Ico 59 N,
          (∑ p ∈ Nat.primesLE k, Real.log (p : ℝ) / (p : ℝ)) *
            (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Finset.Icc_eq_empty (by omega), Finset.filter_empty, Finset.sum_empty,
      Finset.Ico_self, Finset.sum_empty, Nat.cast_ofNat]
    ring
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hlogm1_pos : 0 < Real.log ((m : ℝ) + 1) := Real.log_pos (by linarith)
    have hsplit : (Finset.Icc 60 (m + 1)).filter Nat.Prime =
        (Finset.Icc 60 m).filter Nat.Prime ∪
          (if (m + 1).Prime then {m + 1} else ∅) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
      split_ifs with hp
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h1, h2⟩, hpr⟩
          by_cases hpm : p = m + 1
          · exact Or.inr hpm
          · exact Or.inl ⟨⟨h1, by omega⟩, hpr⟩
        · rintro (⟨⟨h1, h2⟩, hpr⟩ | rfl)
          · exact ⟨⟨h1, by omega⟩, hpr⟩
          · exact ⟨⟨by omega, le_rfl⟩, hp⟩
      · simp only [Finset.notMem_empty, or_false]
        exact ⟨fun ⟨⟨h1, h2⟩, hpr⟩ ↦
          ⟨⟨h1, by by_contra hgt; exact hp ((by omega : p = m + 1) ▸ hpr)⟩, hpr⟩,
          fun ⟨⟨h1, h2⟩, hpr⟩ ↦ ⟨⟨h1, by omega⟩, hpr⟩⟩
    have hdisj : Disjoint ((Finset.Icc 60 m).filter Nat.Prime)
        (if (m + 1).Prime then ({m + 1} : Finset ℕ) else ∅) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp1
      split_ifs at hp2
      · simp only [Finset.mem_singleton] at hp2
        omega
      · simp at hp2
    have hS_step : ∑ p ∈ Nat.primesLE (m + 1), Real.log (p : ℝ) / (p : ℝ) =
        (∑ p ∈ Nat.primesLE m, Real.log (p : ℝ) / (p : ℝ)) +
          (if (m + 1).Prime then Real.log ((m : ℝ) + 1) / ((m : ℝ) + 1) else 0) := by
      rw [Nat.primesLE_succ]
      split_ifs with hp
      · rw [Finset.sum_insert (Nat.notMem_primesLE m), Nat.cast_add, Nat.cast_one]
        ring
      · simp
    have hsum_step : ∑ p ∈ (if (m + 1).Prime then ({m + 1} : Finset ℕ) else ∅),
        (1 / (p : ℝ)) = (if (m + 1).Prime then (1 : ℝ) else 0) / ((m : ℝ) + 1) := by
      split_ifs with hp
      · simp [Nat.cast_add, Nat.cast_one]
      · simp
    rw [hsplit, Finset.sum_union hdisj, ih, hsum_step, hS_step, Finset.sum_Ico_succ_top hm,
      Nat.cast_add, Nat.cast_one]
    split_ifs <;> field_simp [hm_pos.ne', hm1_pos.ne', hlogm_pos.ne', hlogm1_pos.ne'] <;> ring

private lemma mvt_log_log_step {k : ℕ} (hk : 59 ≤ k) :
    Real.log (Real.log ((k : ℝ) + 2)) - Real.log (Real.log ((k : ℝ) + 1)) ≤
      1 / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 1)) := by
  have hk1_ge : (60 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : 60 ≤ k + 1)
  have hlog_pos : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith)
  have hlt : (k : ℝ) + 1 < (k : ℝ) + 2 := by linarith
  have hderiv : ∀ x ∈ Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2),
      HasDerivAt (fun t ↦ Real.log (Real.log t)) (1 / (x * Real.log x)) x := by
    intro x hx
    have hx_ge : (60 : ℝ) ≤ x := le_trans hk1_ge hx.1
    have hx_pos : x ≠ 0 := by linarith
    have hlogx_pos : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx_pos
    have h2 : HasDerivAt (fun t ↦ Real.log (Real.log t)) (x⁻¹ / Real.log x) x :=
      HasDerivAt.log h1 hlogx_pos
    convert h2 using 1
    field_simp
  have hcont : ContinuousOn (fun t ↦ Real.log (Real.log t))
      (Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2)) :=
    fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope
    (fun t ↦ Real.log (Real.log t)) (fun t ↦ 1 / (t * Real.log t)) hlt hcont
    (fun x hx ↦ hderiv x ⟨hx.1.le, hx.2.le⟩)
  have hdiff_one : ((k : ℝ) + 2) - ((k : ℝ) + 1) = 1 := by ring
  rw [hdiff_one, div_one] at hc_eq
  rw [← hc_eq]
  have hc_ge : (k : ℝ) + 1 ≤ c := hc_mem.1.le
  have hlogc_ge : Real.log ((k : ℝ) + 1) ≤ Real.log c :=
    Real.log_le_log (by linarith) hc_ge
  exact one_div_le_one_div_of_le (mul_pos (by linarith) hlog_pos)
    (mul_le_mul hc_ge hlogc_ge hlog_pos.le (by linarith))

private lemma mertensProd_le_66_div_100_of_ge_59 {N : ℕ} (hN : 59 ≤ N) :
    ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ)) ≤
      66 / (100 * Real.log (N : ℝ)) := by
  by_cases h59 : N = 59
  · subst h59
    have hlog59_pos : 0 < Real.log (59 : ℝ) := Real.log_pos (by norm_num)
    have hlog59_lt : Real.log (59 : ℝ) < 416 / 100 := by
      have hle : Real.log (59 : ℝ) ≤ 6 * Real.log 2 := by
        simpa [Real.log_pow] using Real.log_le_log (by norm_num) (by norm_num : (59 : ℝ) ≤ 2 ^ 6)
      linarith [Real.log_two_lt_d9]
    have h1 : (1338 / 10000 : ℝ) ≤ 66 / (100 * Real.log (59 : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    exact mertensProd_59_lt.le.trans h1
  · have hN60 : 60 ≤ N := by omega
    have hsplit : ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ)) =
        (∏ p ∈ (Finset.Icc 1 59).filter Nat.Prime, (1 - 1 / (p : ℝ))) *
          ∏ p ∈ (Finset.Icc 60 N).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
      rw [prime_Icc_split_59 hN60, Finset.prod_union prime_Icc_disjoint_59]
    have htail_pos : 0 < ∏ p ∈ (Finset.Icc 60 N).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
      refine Finset.prod_pos fun p hp ↦ ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    have hlog_tail : Real.log (∏ p ∈ (Finset.Icc 60 N).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤
        - ∑ p ∈ (Finset.Icc 60 N).filter Nat.Prime, (1 / (p : ℝ)) := by
      rw [Real.log_prod fun p hp ↦ by
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
          have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
          linarith]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have hpos : 0 < 1 - 1 / (p : ℝ) := by
        have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
        linarith
      linarith [Real.log_le_sub_one_of_pos hpos]
    set C : ℝ := 18403 / 10000
    have hlog59_pos : 0 < Real.log (59 : ℝ) := Real.log_pos (by norm_num)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hsum_lb :
        ∑ p ∈ (Finset.Icc 60 N).filter Nat.Prime, (1 / (p : ℝ)) ≥
          Real.log (Real.log (N : ℝ)) - Real.log (Real.log (60 : ℝ)) + 1 -
            ((∑ p ∈ Nat.primesLE 59, Real.log (p : ℝ) / (p : ℝ)) + C) / Real.log (59 : ℝ) := by
      rw [sum_inv_prime_abel_log hN]
      have hSN_lb : 1 - C / Real.log (N : ℝ) ≤
          (∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / (p : ℝ)) / Real.log (N : ℝ) := by
        have h1 := sum_primesLE_log_div_ge hN
        have h2 := div_le_div_of_nonneg_right h1 hlogN_pos.le
        have heq : (Real.log (N : ℝ) - C) / Real.log (N : ℝ) = 1 - C / Real.log (N : ℝ) := by
          field_simp [hlogN_pos.ne']
        rwa [heq] at h2
      have hico_lb :
          ∑ k ∈ Finset.Ico 59 N,
              (Real.log (k : ℝ) - C) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1)) ≤
            ∑ k ∈ Finset.Ico 59 N,
              (∑ p ∈ Nat.primesLE k, Real.log (p : ℝ) / (p : ℝ)) *
                (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk59 : 59 ≤ k := (Finset.mem_Ico.mp hk).1
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hlogk_pos : 0 < Real.log (k : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < k))
        have hlog_mono : Real.log (k : ℝ) ≤ Real.log ((k : ℝ) + 1) :=
          Real.log_le_log hk_pos (by linarith)
        have hdiff_nn : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1) :=
          sub_nonneg.mpr (one_div_le_one_div_of_le hlogk_pos hlog_mono)
        exact mul_le_mul_of_nonneg_right (sum_primesLE_log_div_ge hk59) hdiff_nn
      have hico_split :
          ∑ k ∈ Finset.Ico 59 N,
              (Real.log (k : ℝ) - C) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1)) =
            (∑ k ∈ Finset.Ico 59 N, (1 - Real.log (k : ℝ) / Real.log ((k : ℝ) + 1))) -
              C * ∑ k ∈ Finset.Ico 59 N, (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk59 : 59 ≤ k := (Finset.mem_Ico.mp hk).1
        have hlogk_pos : 0 < Real.log (k : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < k))
        have hlogk1_pos : 0 < Real.log ((k : ℝ) + 1) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
        field_simp [hlogk_pos.ne', hlogk1_pos.ne']
      have hC_tel :
          ∑ k ∈ Finset.Ico 59 N, (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1)) =
            1 / Real.log (59 : ℝ) - 1 / Real.log (N : ℝ) := by
        have hsum_eq : ∑ k ∈ Finset.Ico 59 N,
            (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1)) =
            ∑ i ∈ Finset.range (N - 59),
              (1 / Real.log ((59 + i : ℕ) : ℝ) - 1 / Real.log ((59 + (i + 1) : ℕ) : ℝ)) := by
          rw [Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
          ring_nf
        rw [hsum_eq, Finset.sum_range_sub' (fun i ↦ 1 / Real.log ((59 + i : ℕ) : ℝ)) (N - 59),
          show 59 + (N - 59) = N by omega, add_zero]
        norm_num
      have hlog_tel :
          Real.log (Real.log ((N : ℝ) + 1)) - Real.log (Real.log (60 : ℝ)) ≤
            ∑ k ∈ Finset.Ico 59 N, (1 - Real.log (k : ℝ) / Real.log ((k : ℝ) + 1)) := by
        let F : ℕ → ℝ := fun k ↦ Real.log (Real.log ((k : ℝ) + 1))
        have hsum_eq : ∑ k ∈ Finset.Ico 59 N, (F (k + 1) - F k) = F N - F 59 := by
          rw [Finset.sum_Ico_eq_sum_range, Finset.sum_congr rfl (fun i _ ↦ by
            rw [show 59 + i + 1 = 59 + (i + 1) by omega])]
          rw [Finset.sum_range_sub (fun i ↦ F (59 + i)) (N - 59),
            show 59 + (N - 59) = N by omega, add_zero]
        have h59_val : F 59 = Real.log (Real.log (60 : ℝ)) := by
          simp only [F]
          norm_num
        have hN_val : F N = Real.log (Real.log ((N : ℝ) + 1)) := rfl
        rw [← h59_val, ← hN_val, ← hsum_eq]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk59 : 59 ≤ k := (Finset.mem_Ico.mp hk).1
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hlogk1_pos : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith)
        have hmvt := mvt_log_log_step hk59
        have hlog_step : 1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
          have h1 := Real.one_sub_inv_le_log_of_pos
            (_root_.div_pos (show (0 : ℝ) < (k : ℝ) + 1 by linarith) hk_pos)
          rw [inv_div, Real.log_div (by linarith) hk_pos.ne'] at h1
          have h2 : 1 - (k : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by
            field_simp [show (k : ℝ) + 1 ≠ 0 by linarith]
            ring
          linarith
        have hdiv : 1 / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 1)) ≤
            1 - Real.log (k : ℝ) / Real.log ((k : ℝ) + 1) := by
          have heq1 : 1 / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 1)) =
              (1 / ((k : ℝ) + 1)) / Real.log ((k : ℝ) + 1) := by
            rw [div_div]
          have heq2 : 1 - Real.log (k : ℝ) / Real.log ((k : ℝ) + 1) =
              (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) / Real.log ((k : ℝ) + 1) := by
            field_simp [hlogk1_pos.ne']
          rw [heq1, heq2]
          exact div_le_div_of_nonneg_right hlog_step hlogk1_pos.le
        have hk_eq : F (k + 1) - F k =
            Real.log (Real.log ((k : ℝ) + 2)) - Real.log (Real.log ((k : ℝ) + 1)) := by
          simp only [F, Nat.cast_add, Nat.cast_one]
          ring_nf
        rw [hk_eq]
        exact hmvt.trans hdiv
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hloglog_N1 : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log ((N : ℝ) + 1)) :=
        Real.log_le_log hlogN_pos (Real.log_le_log hN_pos (by linarith))
      have hC_comb : C * (1 / Real.log (59 : ℝ) - 1 / Real.log (N : ℝ)) =
          C / Real.log (59 : ℝ) - C / Real.log (N : ℝ) := by ring
      have hdiv_comb :
          ((∑ p ∈ Nat.primesLE 59, Real.log (p : ℝ) / (p : ℝ)) + C) / Real.log (59 : ℝ) =
            (∑ p ∈ Nat.primesLE 59, Real.log (p : ℝ) / (p : ℝ)) / Real.log (59 : ℝ) +
              C / Real.log (59 : ℝ) := by ring
      linarith
    have hlog60 := log_sixty_bounds
    set c : ℝ :=
      ((∑ p ∈ Nat.primesLE 59, Real.log (p : ℝ) / (p : ℝ)) + C) / Real.log (59 : ℝ) - 1
    have hexp_tail : ∏ p ∈ (Finset.Icc 60 N).filter Nat.Prime, (1 - 1 / (p : ℝ)) ≤
        Real.exp (Real.log (Real.log (60 : ℝ)) - Real.log (Real.log (N : ℝ)) + c) := by
      have hle : Real.log (∏ p ∈ (Finset.Icc 60 N).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤
          Real.log (Real.log (60 : ℝ)) - Real.log (Real.log (N : ℝ)) + c := by
        dsimp only [c]
        linarith
      have h := Real.exp_le_exp.mpr hle
      rwa [Real.exp_log htail_pos] at h
    have hexp_eq :
        Real.exp (Real.log (Real.log (60 : ℝ)) - Real.log (Real.log (N : ℝ)) + c) =
          Real.log (60 : ℝ) / Real.log (N : ℝ) * Real.exp c := by
      rw [Real.exp_add, Real.exp_sub, Real.exp_log (by linarith), Real.exp_log hlogN_pos]
    have hc_le : c ≤ (16867 / 100000 : ℝ) := by
      have hnum : (∑ p ∈ Nat.primesLE 59, Real.log (p : ℝ) / (p : ℝ)) + C ≤
          (476511 / 100000 : ℝ) := by
        dsimp only [C]
        linarith [sum_primesLE_59_log_div_le]
      have hdiv : ((∑ p ∈ Nat.primesLE 59, Real.log (p : ℝ) / (p : ℝ)) + C) / Real.log (59 : ℝ) ≤
          (476511 / 100000 : ℝ) / (407739 / 100000 : ℝ) :=
        div_le_div₀ (by positivity) hnum (by norm_num) log_fifty_nine_ge
      dsimp only [c]
      linarith
    have hexp_c_le : Real.exp c ≤ (1 - 16867 / 100000 : ℝ)⁻¹ := by
      have hc1 : Real.exp c ≤ Real.exp (16867 / 100000 : ℝ) := Real.exp_le_exp.mpr hc_le
      have hsub : (1 - 16867 / 100000 : ℝ) ≤ Real.exp (-(16867 / 100000 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(16867 / 100000 : ℝ))]
      have hinv : Real.exp (16867 / 100000 : ℝ) ≤ (1 - 16867 / 100000 : ℝ)⁻¹ := by
        have : Real.exp (16867 / 100000 : ℝ) = (Real.exp (-(16867 / 100000 : ℝ)))⁻¹ := by
          rw [Real.exp_neg, inv_inv]
        rw [this]
        exact inv_anti₀ (by norm_num) hsub
      exact hc1.trans hinv
    have hcoeff_lt :
        (1338 / 10000 : ℝ) * Real.log (60 : ℝ) * Real.exp c ≤ 66 / 100 := by
      have h1 : (1338 / 10000 : ℝ) * Real.log (60 : ℝ) ≤
          (1338 / 10000 : ℝ) * (409434457 / 100000000 : ℝ) := by
        gcongr
        exact hlog60.2
      have h2 : (1338 / 10000 : ℝ) * Real.log (60 : ℝ) * Real.exp c ≤
          ((1338 / 10000 : ℝ) * (409434457 / 100000000 : ℝ)) *
            (1 - 16867 / 100000 : ℝ)⁻¹ :=
        mul_le_mul h1 hexp_c_le (Real.exp_pos _).le (by positivity)
      norm_num at h2
      linarith
    calc ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ))
        = (∏ p ∈ (Finset.Icc 1 59).filter Nat.Prime, (1 - 1 / (p : ℝ))) *
            ∏ p ∈ (Finset.Icc 60 N).filter Nat.Prime, (1 - 1 / (p : ℝ)) := hsplit
      _ ≤ (1338 / 10000 : ℝ) * (Real.log (60 : ℝ) / Real.log (N : ℝ) * Real.exp c) :=
          mul_le_mul mertensProd_59_lt.le (hexp_tail.trans_eq hexp_eq)
            htail_pos.le (by norm_num)
      _ = ((1338 / 10000 : ℝ) * Real.log (60 : ℝ) * Real.exp c) / Real.log (N : ℝ) := by ring
      _ ≤ (66 / 100 : ℝ) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right hcoeff_lt hlogN_pos.le
      _ = 66 / (100 * Real.log (N : ℝ)) := by ring

private lemma filter_prime_Icc_le_59 {a : ℕ} (ha : a ≤ 59) :
    (Finset.Icc 1 a).filter Nat.Prime = (primesLe59List.filter (· ≤ a)).toFinset := by
  ext p
  have hmem : p ∈ (Finset.Icc 1 59).filter Nat.Prime ↔ p ∈ primesLe59List.toFinset := by
    rw [filter_prime_Icc_59_eq]
  simp only [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset, List.mem_filter,
    decide_eq_true_eq] at hmem ⊢
  constructor
  · rintro ⟨⟨h1, hpa⟩, hp⟩
    exact ⟨hmem.mp ⟨⟨h1, hpa.trans ha⟩, hp⟩, hpa⟩
  · rintro ⟨hpL, hpa⟩
    exact ⟨⟨(hmem.mpr hpL).1.1, hpa⟩, (hmem.mpr hpL).2⟩

private lemma mertensProd_antitone {m n : ℕ} (h : m ≤ n) :
    ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (1 - 1 / (p : ℝ)) ≤
      ∏ p ∈ (Finset.Icc 1 m).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
  refine Finset.prod_mono_of_subset_of_le_one₀ ?_ ?_ (fun _ _ ↦ le_rfl) ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans h⟩, hp.2⟩
  · intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  · intro p _ _
    have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    linarith

private lemma mertensProd_le_66_div_100_of_block {a b N : ℕ}
    (ha2 : 2 ≤ a) (haN : a ≤ N) (hNb : N ≤ b) (hb59 : b ≤ 59)
    {pBound logBound : ℝ}
    (hp : ((∏ p ∈ (primesLe59List.filter (· ≤ a)).toFinset, (1 - 1 / (p : ℚ)) : ℚ) : ℝ) ≤
      pBound)
    (hlog : Real.log (b : ℝ) ≤ logBound)
    (hprod : pBound * logBound ≤ 66 / 100)
    (hp_nn : 0 ≤ pBound) :
    ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ)) ≤
      66 / (100 * Real.log (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogN_le : Real.log (N : ℝ) ≤ logBound :=
    (Real.log_le_log hN_pos (by exact_mod_cast hNb)).trans hlog
  have hP_le : ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ)) ≤ pBound := by
    calc ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ))
        ≤ ∏ p ∈ (Finset.Icc 1 a).filter Nat.Prime, (1 - 1 / (p : ℝ)) :=
          mertensProd_antitone haN
      _ = ((∏ p ∈ (primesLe59List.filter (· ≤ a)).toFinset, (1 - 1 / (p : ℚ)) : ℚ) : ℝ) := by
          rw [filter_prime_Icc_le_59 (haN.trans (hNb.trans hb59)), Rat.cast_prod]
          refine Finset.prod_congr rfl fun p _ ↦ ?_
          push_cast
          rfl
      _ ≤ pBound := hp
  rw [le_div_iff₀ (by positivity)]
  have hP_nn : 0 ≤ ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
    refine Finset.prod_nonneg fun p hp_mem ↦ ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp_mem).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hmul : (∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ))) *
      (100 * Real.log (N : ℝ)) ≤ pBound * (100 * logBound) :=
    mul_le_mul hP_le (by linarith) (by positivity) hp_nn
  linarith

/-- Explicit upper bound on Mertens' product: for all integers $N \ge 2$,
$\prod_{p \le N} (1 - 1/p) \le \frac{66}{100 \log N}$. -/
theorem mertensProd_le_66_div_100 {N : ℕ} (hN : 2 ≤ N) :
    ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ)) ≤
      66 / (100 * Real.log (N : ℝ)) := by
  by_cases h59 : 59 ≤ N
  · exact mertensProd_le_66_div_100_of_ge_59 h59
  · have hlog2_lt : Real.log (2 : ℝ) ≤ 6931471808 / 10000000000 := by
      linarith [Real.log_two_lt_d9]
    have hlog3_lt : Real.log (3 : ℝ) ≤ 1098612289 / 1000000000 := by
      linarith [Real.log_three_lt_d9]
    by_cases h3 : N ≤ 3
    · refine mertensProd_le_66_div_100_of_block (a := 2) (b := 3) (by omega) hN h3 (by omega)
        (pBound := 1 / 2) (logBound := 11 / 10) ?_ ?_ (by norm_num) (by norm_num)
      · rw [List.prod_toFinset _ (primesLe59List_nodup.filter _)]
        norm_num [primesLe59List]
      · push_cast
        linarith
    · by_cases h6 : N ≤ 6
      · refine mertensProd_le_66_div_100_of_block (a := 4) (b := 6) (by omega) (by omega) h6
          (by omega) (pBound := 1 / 3) (logBound := 18 / 10) ?_ ?_ (by norm_num) (by norm_num)
        · rw [List.prod_toFinset _ (primesLe59List_nodup.filter _)]
          norm_num [primesLe59List]
        · have h6eq : (6 : ℝ) = 2 * 3 := by norm_num
          push_cast
          rw [h6eq, Real.log_mul (by norm_num) (by norm_num)]
          linarith
      · by_cases h16 : N ≤ 16
        · refine mertensProd_le_66_div_100_of_block (a := 7) (b := 16) (by omega) (by omega) h16
            (by omega) (pBound := 8 / 35) (logBound := 28 / 10) ?_ ?_ (by norm_num) (by norm_num)
          · rw [List.prod_toFinset _ (primesLe59List_nodup.filter _)]
            norm_num [primesLe59List]
          · have h16eq : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
            push_cast
            rw [h16eq, Real.log_pow]
            norm_num
            linarith
        · by_cases h32 : N ≤ 32
          · refine mertensProd_le_66_div_100_of_block (a := 17) (b := 32) (by omega) (by omega) h32
              (by omega) (pBound := 181 / 1000) (logBound := 35 / 10) ?_ ?_ (by norm_num)
              (by norm_num)
            · rw [List.prod_toFinset _ (primesLe59List_nodup.filter _)]
              norm_num [primesLe59List]
            · have h32eq : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
              push_cast
              rw [h32eq, Real.log_pow]
              norm_num
              linarith
          · refine mertensProd_le_66_div_100_of_block (a := 33) (b := 58) (by omega) (by omega)
              (by omega) (by omega) (pBound := 153 / 1000) (logBound := 41 / 10) ?_ ?_ (by norm_num)
              (by norm_num)
            · rw [List.prod_toFinset _ (primesLe59List_nodup.filter _)]
              norm_num [primesLe59List]
            · exact (Real.log_le_log (by norm_num) (by norm_num : ((58 : ℕ) : ℝ) ≤ 60)).trans
                (by linarith [log_sixty_bounds.2])

end PaperLib.NumberTheory.ExplicitPrimeBounds
