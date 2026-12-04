module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Basic

import PaperLib.NumberTheory.ExplicitPrimeBounds.GreedyPrimeSieve
import PaperLib.NumberTheory.ExplicitPrimeBounds.MertensProductUpper
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.NormNum.Prime

/-!
# Existence of Prime-Free Dyadic Blocks Below $\exp(2^r)$

This module establishes the unconditional existence of prime-free dyadic blocks
$[2^r n + 1, 2^r(n + 1)]$ below $\exp(2^r)$ for all integers $r \ge 3$ under standard Lean
axioms, combining the greedy residue-class sieve construction from `GreedyPrimeSieve`, the
explicit Mertens product upper bound from `MertensProductUpper`, and Chebyshev's bounds in
`Mathlib.NumberTheory.Chebyshev`.

## Main declarations

- `Nat.exists_primeFree_dyadic_block_of_exp_lt`: unconditional existence of a prime-free dyadic
  block $[2^r n + 1, 2^r(n + 1)]$ with $2^r(n + 1) < \exp(2^r)$ for every $r \ge 3$.
-/

public section

namespace Nat

private lemma primeFree_of_dvdList {lo hi : ℕ} (ds : List ℕ)
    (hds : ds.all (fun d ↦ decide (1 < d && d < lo)) = true)
    (hchk : (List.range' lo (hi + 1 - lo)).all (fun x ↦ ds.any (fun d ↦ x % d == 0)) = true) :
    ∀ x ∈ Finset.Icc lo hi, ¬ x.Prime := by
  intro x hx
  obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx
  have hx_mem : x ∈ List.range' lo (hi + 1 - lo) :=
    List.mem_range'.mpr ⟨x - lo, by omega, by omega⟩
  have hany := List.all_eq_true.mp hchk x hx_mem
  obtain ⟨d, hd_mem, hd_mod⟩ := List.any_eq_true.mp hany
  have hd_ok := List.all_eq_true.mp hds d hd_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd_ok
  have hd_dvd : d ∣ x := Nat.dvd_of_mod_eq_zero (by simpa using hd_mod)
  exact Nat.not_prime_of_dvd_of_lt hd_dvd (by omega) (by omega)

private lemma dyadic_small_witness {r n : ℕ} (ds : List ℕ)
    (hds : ds.all (fun d ↦ decide (1 < d && d < 2 ^ r * n + 1)) = true)
    (hchk : (List.range' (2 ^ r * n + 1) (2 ^ r * (n + 1) + 1 - (2 ^ r * n + 1))).all
      (fun x ↦ ds.any (fun d ↦ x % d == 0)) = true)
    (hlt : 2 ^ r * (n + 1) < 2 ^ (2 ^ r)) :
    ∃ n : ℕ, (2 ^ r : ℝ) * ((n : ℝ) + 1) < Real.exp ((2 ^ r : ℕ) : ℝ) ∧
      ∀ p ∈ Finset.Icc (2 ^ r * n + 1) (2 ^ r * (n + 1)), ¬ p.Prime := by
  refine ⟨n, ?_, primeFree_of_dvdList ds hds hchk⟩
  have hltR : ((2 ^ r * (n + 1) : ℕ) : ℝ) < (2 : ℝ) ^ (2 ^ r) := by exact_mod_cast hlt
  have hexp : (2 : ℝ) ^ (2 ^ r) < Real.exp ((2 ^ r : ℕ) : ℝ) := by
    rw [← mul_one ((2 ^ r : ℕ) : ℝ), Real.exp_nat_mul]
    exact pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by positivity)
  have hcast : (2 : ℝ) ^ r * ((n : ℝ) + 1) = ((2 ^ r * (n + 1) : ℕ) : ℝ) := by
    push_cast; ring
  rw [hcast]
  exact hltR.trans hexp

private def primesLe1021List : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
   59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
   137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
   227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
   313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
   419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
   509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
   617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719,
   727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
   829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
   947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021]

private def listStrictlyLt (prev : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => decide (prev < x) && listStrictlyLt x xs

private lemma nodup_of_listStrictlyLt :
    ∀ (l : List ℕ) (a : ℕ), listStrictlyLt a l = true → l.Nodup ∧ ∀ x ∈ l, a < x
  | [], _, _ => ⟨List.nodup_nil, fun _ h ↦ by cases h⟩
  | x :: xs, a, h => by
    simp only [listStrictlyLt, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := nodup_of_listStrictlyLt xs x h.2
    refine ⟨List.nodup_cons.mpr ⟨fun hx ↦ by have := ih.2 x hx; omega, ih.1⟩, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact h.1.trans (ih.2 y hy)

private lemma primesLe1021List_sorted_chk :
    listStrictlyLt 0 primesLe1021List = true := by decide +kernel

private lemma primesLe1021List_nodup : primesLe1021List.Nodup :=
  (nodup_of_listStrictlyLt primesLe1021List 0 primesLe1021List_sorted_chk).1

private lemma prime_of_no_small_dvd {p : ℕ} (hp2 : 2 ≤ p) (hp_le : p ≤ 1021)
    (hchk : (List.range' 2 30).all (fun d ↦ decide (p < d * d || p % d ≠ 0)) = true) :
    p.Prime := by
  by_contra hnp
  have hd_pr : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hd_sq : p.minFac * p.minFac ≤ p := by
    simpa [Nat.pow_two] using Nat.minFac_sq_le_self (by omega) hnp
  have hd_le31 : p.minFac ≤ 31 := by
    by_contra hgt
    have : 32 ≤ p.minFac := by omega
    have : p.minFac * p.minFac ≤ 1021 := hd_sq.trans hp_le
    nlinarith
  have hd_mem : p.minFac ∈ List.range' 2 30 :=
    List.mem_range'.mpr ⟨p.minFac - 2, by omega, by have := hd_pr.two_le; omega⟩
  have h1 := List.all_eq_true.mp hchk p.minFac hd_mem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
  have hd_mod : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
  rcases h1 with hlt | hne <;> omega

private lemma primesLe1021List_prime_chk :
    primesLe1021List.all (fun p ↦
      decide (2 ≤ p && p ≤ 1021) &&
      (List.range' 2 30).all (fun d ↦ decide (p < d * d || p % d ≠ 0))) = true := by decide +kernel

private lemma primesLe1021List_prime :
    ∀ p ∈ primesLe1021List, 2 ≤ p ∧ p ≤ 1021 ∧ p.Prime := by
  intro p hp
  have h1 := List.all_eq_true.mp primesLe1021List_prime_chk p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1.1, h1.1.2, prime_of_no_small_dvd h1.1.1 h1.1.2 h1.2⟩

private lemma primesLe1021List_complete_chk :
    (List.range 11).all (fun k ↦
      (List.range' (2 + 100 * k) 100).all (fun n ↦
        decide (1021 < n) || primesLe1021List.contains n ||
        [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31].any
          (fun d ↦ decide (1 < d && d < n && n % d == 0)))) = true := by decide +kernel

private lemma filter_prime_Icc_one_eq_of_le_1021 {N : ℕ} (hN : N ≤ 1021) :
    (Finset.Icc 1 N).filter Nat.Prime = (primesLe1021List.filter (· ≤ N)).toFinset := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨_, hpN⟩, hp⟩
    have hp2 : 2 ≤ p := hp.two_le
    have hk : (p - 2) / 100 ∈ List.range 11 := List.mem_range.mpr (by omega)
    have hchunk := List.all_eq_true.mp primesLe1021List_complete_chk ((p - 2) / 100) hk
    have hmem : p ∈ List.range' (2 + 100 * ((p - 2) / 100)) 100 :=
      List.mem_range'.mpr ⟨(p - 2) % 100, by omega, by omega⟩
    have hchk := List.all_eq_true.mp hchunk p hmem
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with (hgt | hcontains) | hany
    · omega
    · exact ⟨by simpa [List.contains_eq_mem] using hcontains, hpN⟩
    · obtain ⟨d, _, hd_chk⟩ := List.any_eq_true.mp hany
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd_chk
      exact absurd (Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hd_chk.2)
        hd_chk.1.1 hd_chk.1.2) (not_not.mpr hp)
  · rintro ⟨hp_mem, hpN⟩
    obtain ⟨hp2, _, hp_pr⟩ := primesLe1021List_prime p hp_mem
    exact ⟨⟨by omega, hpN⟩, hp_pr⟩

private lemma primeCounting_eq_of_le_1021 {N : ℕ} (hN : N ≤ 1021) :
    N.primeCounting = (primesLe1021List.filter (· ≤ N)).length := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one,
    filter_prime_Icc_one_eq_of_le_1021 hN,
    List.toFinset_card_of_nodup (primesLe1021List_nodup.filter _)]

private lemma filter_prime_Icc_three_eq_of_le_1021 {N : ℕ} (hN : N ≤ 1021) :
    (Finset.Icc 3 N).filter Nat.Prime =
      (primesLe1021List.filter (fun p ↦ 3 ≤ p && p ≤ N)).toFinset := by
  ext p
  have hmem := congrArg (p ∈ ·) (filter_prime_Icc_one_eq_of_le_1021 hN)
  simp only [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq] at hmem ⊢
  constructor
  · rintro ⟨⟨hp3, hpN⟩, hp⟩
    exact ⟨(hmem.mp ⟨⟨by omega, hpN⟩, hp⟩).1, hp3, hpN⟩
  · rintro ⟨hp_mem, hp3, hpN⟩
    exact ⟨⟨hp3, hpN⟩, (hmem.mpr ⟨hp_mem, hpN⟩).2⟩

private def bitLenAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else bitLenAux fuel (n / 2) + 1

private lemma lt_two_pow_bitLenAux :
    ∀ (fuel n : ℕ), n < 2 ^ fuel → n < 2 ^ bitLenAux fuel n
  | 0, n, hn => by simp only [pow_zero] at hn; simp [bitLenAux]; omega
  | fuel + 1, 0, _ => by simp [bitLenAux]
  | fuel + 1, n + 1, hn => by
    simp only [bitLenAux, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pow_add,
      pow_one]
    have hhalf : (n + 1) / 2 < 2 ^ fuel := by
      rw [pow_succ] at hn
      omega
    have ih := lt_two_pow_bitLenAux fuel ((n + 1) / 2) hhalf
    omega

private lemma pow_eight_list_prod_le : ∀ ps : List ℕ, (∀ p ∈ ps, p ≤ 1021) →
    ps.prod ^ 8 ≤ 2 ^ (ps.map (fun p ↦ bitLenAux 80 (p ^ 8))).sum
  | [], _ => by simp
  | p :: ps, hp => by
    simp only [List.prod_cons, List.map_cons, List.sum_cons, mul_pow, pow_add]
    have hp_le : p ≤ 1021 := hp p List.mem_cons_self
    have hlt80 : p ^ 8 < 2 ^ 80 := by
      have h1 : p ^ 8 ≤ 1021 ^ 8 := Nat.pow_le_pow_left hp_le 8
      have h2 : 1021 ^ 8 < 2 ^ 80 := by norm_num
      exact lt_of_le_of_lt h1 h2
    have h1 : p ^ 8 ≤ 2 ^ bitLenAux 80 (p ^ 8) := (lt_two_pow_bitLenAux 80 (p ^ 8) hlt80).le
    exact Nat.mul_le_mul h1 (pow_eight_list_prod_le ps fun q hq ↦ hp q (List.mem_cons_of_mem p hq))

private lemma log_prod_primes_three_le_bitSum {N : ℕ} (hN : N ≤ 1021) :
    Real.log ((∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime, p : ℕ) : ℝ) ≤
      (((primesLe1021List.filter (fun p ↦ 3 ≤ p && p ≤ N)).map
        (fun p ↦ bitLenAux 80 (p ^ 8))).sum : ℝ) * Real.log 2 / 8 := by
  set ps := primesLe1021List.filter (fun p ↦ 3 ≤ p && p ≤ N)
  have hnd : ps.Nodup := primesLe1021List_nodup.filter _
  have hprod_eq : ∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime, p = ps.prod := by
    rw [filter_prime_Icc_three_eq_of_le_1021 hN, List.prod_toFinset _ hnd]
    simp
  have hps_le : ∀ p ∈ ps, p ≤ 1021 := by
    intro p hp
    rw [List.mem_filter] at hp
    exact (primesLe1021List_prime p hp.1).2.1
  have hpow_nat : ((∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime, p : ℕ) : ℝ) ^ 8 ≤
      (2 : ℝ) ^ ((ps.map (fun p ↦ bitLenAux 80 (p ^ 8))).sum) := by
    rw [hprod_eq]
    exact_mod_cast pow_eight_list_prod_le ps hps_le
  have hpos : (0 : ℝ) < ((∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime, p : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun p hp ↦ Nat.Prime.pos (Finset.mem_filter.mp hp).2
  have hlog := Real.log_le_log (pow_pos hpos 8) hpow_nat
  rw [Real.log_pow, Real.log_pow] at hlog
  simp only [Nat.cast_ofNat] at hlog
  linarith

private lemma nth_prime_sub_one_le_of_take {m q : ℕ} (hm1 : 1 ≤ m)
    (hm_len : m ≤ primesLe1021List.length)
    (hq : (primesLe1021List.take m).all (· ≤ q) = true) :
    Nat.nth Nat.Prime (m - 1) ≤ q := by
  set ps := primesLe1021List.take m
  have hnd : ps.Nodup := primesLe1021List_nodup.take
  have hlen : ps.length = m := List.length_take_of_le hm_len
  have hsub : ps.toFinset ⊆ (Finset.range (q + 1)).filter Nat.Prime := by
    intro p hp
    rw [List.mem_toFinset] at hp
    have hp_orig := List.mem_of_mem_take hp
    have hpr := (primesLe1021List_prime p hp_orig).2.2
    have hle := List.all_eq_true.mp hq p hp
    simp only [decide_eq_true_eq] at hle
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩
  have hcard : m ≤ Nat.count Nat.Prime (q + 1) := by
    rw [Nat.count_eq_card_filter_range, ← hlen, ← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card hsub
  have hlt : Nat.nth Nat.Prime (m - 1) < q + 1 := by
    rw [← Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime]
    exact Nat.lt_of_lt_of_le (by omega) hcard
  omega

private def upperProdList : ℕ → List ℕ → ℕ
  | acc, [] => acc
  | acc, p :: ps => upperProdList ((acc * (p - 1) + p - 1) / p) ps

private lemma mul_prod_le_upperProdList :
    ∀ (ps : List ℕ) (acc : ℕ), ps.Nodup → (∀ p ∈ ps, 1 ≤ p) →
      (acc : ℝ) * ∏ p ∈ ps.toFinset, (1 - 1 / (p : ℝ)) ≤ (upperProdList acc ps : ℝ)
  | [], acc, _, _ => by simp [upperProdList]
  | p :: ps', acc, hnd, hpos => by
    rw [List.nodup_cons] at hnd
    have hp1 : 1 ≤ p := hpos p List.mem_cons_self
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp1
    have hp_mem_n : p ∉ ps'.toFinset := by simpa [List.mem_toFinset] using hnd.1
    have hprod_nonneg : 0 ≤ ∏ q ∈ ps'.toFinset, (1 - 1 / (q : ℝ)) := by
      refine Finset.prod_nonneg fun q hq ↦ ?_
      have hq1 : (1 : ℝ) ≤ q := by
        exact_mod_cast hpos q (List.mem_cons_of_mem p (List.mem_toFinset.mp hq))
      have : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ hq1 (by linarith)
      linarith
    have hstep : (acc : ℝ) * (1 - 1 / (p : ℝ)) ≤
        (((acc * (p - 1) + p - 1) / p : ℕ) : ℝ) := by
      have heq : (acc : ℝ) * (1 - 1 / (p : ℝ)) = ((acc * (p - 1) : ℕ) : ℝ) / (p : ℝ) := by
        have : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp1, Nat.cast_one]
        rw [Nat.cast_mul, this]
        field_simp [hp_pos.ne']
      rw [heq, div_le_iff₀ hp_pos]
      have hdiv : acc * (p - 1) ≤ ((acc * (p - 1) + p - 1) / p) * p := by
        have h1 := Nat.div_add_mod (acc * (p - 1) + p - 1) p
        have h2 := Nat.mod_lt (acc * (p - 1) + p - 1) hp1
        rw [mul_comm] at h1
        omega
      exact_mod_cast hdiv
    rw [List.toFinset_cons, Finset.prod_insert hp_mem_n, ← mul_assoc]
    calc ((acc : ℝ) * (1 - 1 / (p : ℝ))) * ∏ q ∈ ps'.toFinset, (1 - 1 / (q : ℝ))
        ≤ (((acc * (p - 1) + p - 1) / p : ℕ) : ℝ) * ∏ q ∈ ps'.toFinset, (1 - 1 / (q : ℝ)) :=
          mul_le_mul_of_nonneg_right hstep hprod_nonneg
      _ ≤ (upperProdList ((acc * (p - 1) + p - 1) / p) ps' : ℝ) :=
          mul_prod_le_upperProdList ps' _ hnd.2 fun q hq ↦ hpos q (List.mem_cons_of_mem p hq)

private lemma mertensProd_le_upperProd {N : ℕ} :
    ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ)) ≤
      (upperProdList 1000000000 (primesLe1021List.filter (· ≤ N)) : ℝ) / 1000000000 := by
  set ps := primesLe1021List.filter (· ≤ N)
  have hnd : ps.Nodup := primesLe1021List_nodup.filter _
  have hps_sub : ps.toFinset ⊆ (Finset.Icc 1 N).filter Nat.Prime := by
    intro p hp
    rw [List.mem_toFinset, List.mem_filter] at hp
    obtain ⟨hp2, _, hp_pr⟩ := primesLe1021List_prime p hp.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by simpa using hp.2⟩, hp_pr⟩
  have hle_one : ∀ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
      p ∉ ps.toFinset → 1 - 1 / (p : ℝ) ≤ 1 := by
    intro p _ _
    have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    linarith
  have hprod_le : ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ)) ≤
      ∏ p ∈ ps.toFinset, (1 - 1 / (p : ℝ)) :=
    Finset.prod_le_prod_of_subset_of_le_one₀ hps_sub
      (fun p hp ↦ sub_nonneg.mpr
        (div_le_one_of_le₀ (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le) (by positivity)))
      hle_one
  have hpos : ∀ p ∈ ps, 1 ≤ p := fun p hp ↦ by
    rw [List.mem_filter] at hp
    have hp2 := (primesLe1021List_prime p hp.1).1
    omega
  have hmul := mul_prod_le_upperProdList ps 1000000000 hnd hpos
  rw [le_div_iff₀ (by norm_num), mul_comm]
  exact (mul_le_mul_of_nonneg_left hprod_le (by norm_num)).trans hmul

private lemma log_le_div_two_pow_sub_one_add {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.log x ≤ x / (2 : ℝ) ^ k - 1 + (k : ℝ) * Real.log 2 := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h1 : Real.log (x / (2 : ℝ) ^ k) ≤ x / (2 : ℝ) ^ k - 1 :=
    Real.log_le_sub_one_of_pos (_root_.div_pos hx h2k)
  rw [Real.log_div hx.ne' h2k.ne', Real.log_pow] at h1
  linarith

private lemma log_prod_primes_three_le_theta {N : ℕ} :
    Real.log ((∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime, p : ℕ) : ℝ) ≤
      Real.log 4 * (N : ℝ) := by
  have hpos : (0 : ℝ) < ((∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime, p : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun p hp ↦ Nat.Prime.pos (Finset.mem_filter.mp hp).2
  have hsub : (Finset.Icc 3 N).filter Nat.Prime ⊆ (Finset.Icc 0 N).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
  have hle : ((∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime, p : ℕ) : ℝ) ≤
      ((∏ p ∈ (Finset.Icc 0 N).filter Nat.Prime, p : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ ↦
      Nat.Prime.one_le (Finset.mem_filter.mp hp).2
  have hlog_eq : Real.log ((∏ p ∈ (Finset.Icc 0 N).filter Nat.Prime, p : ℕ) : ℝ) =
      Chebyshev.theta (N : ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, Nat.cast_prod,
      Real.log_prod fun p hp ↦ (Nat.cast_pos.mpr (Nat.Prime.pos (Finset.mem_filter.mp hp).2)).ne']
  calc Real.log ((∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime, p : ℕ) : ℝ)
      ≤ Real.log ((∏ p ∈ (Finset.Icc 0 N).filter Nat.Prime, p : ℕ) : ℝ) :=
        Real.log_le_log hpos hle
    _ = Chebyshev.theta (N : ℝ) := hlog_eq
    _ ≤ Real.log 4 * (N : ℝ) := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)

private lemma nth_prime_sub_one_le_mul_log_aux {m : ℕ} (hm : 4 ≤ m) {c : ℝ} (hc : 0 < c)
    (hslope : 1 / (c * Real.log (m : ℝ)) < Real.log 2)
    (hcontra : Real.log c + Real.log (m : ℝ) + Real.log (Real.log (m : ℝ)) ≤
      c * Real.log (m : ℝ) * Real.log 2) :
    (Nat.nth Nat.Prime (m - 1) : ℝ) ≤ c * (m : ℝ) * Real.log (m : ℝ) := by
  by_contra hlt
  push Not at hlt
  set p := Nat.nth Nat.Prime (m - 1)
  have hp_ge : 4 ≤ p := by
    have h1 := Nat.add_two_le_nth_prime (m - 1)
    omega
  have hpi_eq : p.primeCounting = m := by
    rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting',
      Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]
    omega
  have hpi_ge := Chebyshev.pi_ge_of_four_le hp_ge
  rw [hpi_eq] at hpi_ge
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hkey : (p : ℝ) * Real.log 2 ≤ (m : ℝ) * Real.log (p : ℝ) :=
    (div_le_iff₀ hlogp_pos).mp hpi_ge
  set X : ℝ := c * (m : ℝ) * Real.log (m : ℝ)
  have hX_pos : 0 < X := mul_pos (mul_pos hc hm_pos) hlogm_pos
  have hp_pos : 0 < (p : ℝ) := by positivity
  have hlog_tan : Real.log (p : ℝ) - Real.log X ≤ (p : ℝ) / X - 1 := by
    have h1 := Real.log_le_sub_one_of_pos (_root_.div_pos hp_pos hX_pos)
    rwa [Real.log_div hp_pos.ne' hX_pos.ne'] at h1
  have hmul_log : (m : ℝ) * Real.log (p : ℝ) ≤
      (m : ℝ) * (Real.log X - 1) + (p : ℝ) / (c * Real.log (m : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_tan hm_pos.le
    have heq : (m : ℝ) * ((p : ℝ) / X - 1) =
        (p : ℝ) / (c * Real.log (m : ℝ)) - (m : ℝ) := by
      dsimp only [X]
      field_simp [hm_pos.ne', hc.ne', hlogm_pos.ne']
    linarith
  have hslope_pos : 0 < Real.log 2 - 1 / (c * Real.log (m : ℝ)) := sub_pos.mpr hslope
  have hcomb : (p : ℝ) * (Real.log 2 - 1 / (c * Real.log (m : ℝ))) ≤
      (m : ℝ) * (Real.log X - 1) := by
    have h1 : (p : ℝ) * Real.log 2 ≤
        (m : ℝ) * (Real.log X - 1) + (p : ℝ) / (c * Real.log (m : ℝ)) :=
      hkey.trans hmul_log
    linarith [show (p : ℝ) * (Real.log 2 - 1 / (c * Real.log (m : ℝ))) =
      (p : ℝ) * Real.log 2 - (p : ℝ) / (c * Real.log (m : ℝ)) by ring]
  have hlt_X : X * (Real.log 2 - 1 / (c * Real.log (m : ℝ))) <
      (p : ℝ) * (Real.log 2 - 1 / (c * Real.log (m : ℝ))) :=
    mul_lt_mul_of_pos_right hlt hslope_pos
  have hX_simp : X * (Real.log 2 - 1 / (c * Real.log (m : ℝ))) =
      (m : ℝ) * (c * Real.log (m : ℝ) * Real.log 2 - 1) := by
    dsimp only [X]
    field_simp [hc.ne', hlogm_pos.ne']
  have hfinal_m : (m : ℝ) * (c * Real.log (m : ℝ) * Real.log 2 - 1) <
      (m : ℝ) * (Real.log X - 1) := hX_simp ▸ hlt_X.trans_le hcomb
  have hfinal_log : c * Real.log (m : ℝ) * Real.log 2 < Real.log X := by
    have h1 := lt_of_mul_lt_mul_left hfinal_m hm_pos.le
    linarith
  have hlogX_eq : Real.log X = Real.log c + Real.log (m : ℝ) + Real.log (Real.log (m : ℝ)) := by
    dsimp only [X]
    rw [Real.log_mul (mul_pos hc hm_pos).ne' hlogm_pos.ne', Real.log_mul hc.ne' hm_pos.ne']
  linarith

private lemma nth_prime_sub_one_le_five_halves_mul_log {m : ℕ} (hm : 20 ≤ m) :
    (Nat.nth Nat.Prime (m - 1) : ℝ) ≤ (5 / 2 : ℝ) * (m : ℝ) * Real.log (m : ℝ) := by
  have hlog20 : 2 * Real.log 2 + Real.log 5 ≤ Real.log (m : ℝ) := by
    have h20 : Real.log (20 : ℝ) = 2 * Real.log 2 + Real.log 5 := by
      rw [show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]
      norm_num
    rw [← h20]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hm)
  have hlogm_ge : (299 / 100 : ℝ) ≤ Real.log (m : ℝ) := by
    linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hlogm_pos : 0 < Real.log (m : ℝ) := by linarith
  have hslope : 1 / ((5 / 2 : ℝ) * Real.log (m : ℝ)) < Real.log 2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.log_two_gt_d9]
  have hlog52 : Real.log (5 / 2 : ℝ) = Real.log 5 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hloglogm : Real.log (Real.log (m : ℝ)) ≤ Real.log 3 + Real.log (m : ℝ) / 3 - 1 := by
    have h1 := Real.log_le_sub_one_of_pos (_root_.div_pos hlogm_pos (by norm_num : (0 : ℝ) < 3))
    rw [Real.log_div hlogm_pos.ne' (by norm_num)] at h1
    linarith
  have hcontra :
      Real.log (5 / 2 : ℝ) + Real.log (m : ℝ) + Real.log (Real.log (m : ℝ)) ≤
        (5 / 2 : ℝ) * Real.log (m : ℝ) * Real.log 2 := by
    have hcoeff : (5 / 2 : ℝ) * Real.log 2 - 4 / 3 ≥ 399 / 1000 := by
      linarith [Real.log_two_gt_d9]
    have hrhs : Real.log 5 - Real.log 2 + Real.log 3 - 1 ≤
        (5 / 2 : ℝ) * Real.log (m : ℝ) * Real.log 2 - 4 / 3 * Real.log (m : ℝ) := by
      have h1 : Real.log 5 - Real.log 2 + Real.log 3 - 1 ≤ (399 / 1000 : ℝ) * (299 / 100) := by
        linarith [Real.log_two_gt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
      nlinarith
    linarith
  exact nth_prime_sub_one_le_mul_log_aux (by omega) (by norm_num) hslope hcontra

private lemma nth_prime_sub_one_le_41_20_mul_log {m : ℕ} (hm : 600 ≤ m) :
    (Nat.nth Nat.Prime (m - 1) : ℝ) ≤ (41 / 20 : ℝ) * (m : ℝ) * Real.log (m : ℝ) := by
  have hlog512 : 9 * Real.log 2 ≤ Real.log (m : ℝ) := by
    have h512 : Real.log ((2 : ℝ) ^ 9) = 9 * Real.log 2 := by rw [Real.log_pow]; norm_num
    rw [← h512]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 512 ≤ m))
  have hlogm_ge : (6238 / 1000 : ℝ) ≤ Real.log (m : ℝ) := by
    linarith [Real.log_two_gt_d9]
  have hlogm_pos : 0 < Real.log (m : ℝ) := by linarith
  have hslope : 1 / ((41 / 20 : ℝ) * Real.log (m : ℝ)) < Real.log 2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.log_two_gt_d9]
  have hlog4120 : Real.log (41 / 20 : ℝ) ≤ Real.log 2 + 1 / 40 := by
    have heq : (41 / 20 : ℝ) = 2 * (41 / 40) := by norm_num
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 41 / 40)
    rw [heq, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hloglogm :
      Real.log (Real.log (m : ℝ)) ≤ Real.log 2 + Real.log 3 + Real.log (m : ℝ) / 6 - 1 := by
    have h6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have h1 := Real.log_le_sub_one_of_pos (_root_.div_pos hlogm_pos (by norm_num : (0 : ℝ) < 6))
    rw [Real.log_div hlogm_pos.ne' (by norm_num), h6] at h1
    linarith
  have hcontra :
      Real.log (41 / 20 : ℝ) + Real.log (m : ℝ) + Real.log (Real.log (m : ℝ)) ≤
        (41 / 20 : ℝ) * Real.log (m : ℝ) * Real.log 2 := by
    have hcoeff : (41 / 20 : ℝ) * Real.log 2 - 7 / 6 ≥ 254 / 1000 := by
      linarith [Real.log_two_gt_d9]
    have hrhs : 2 * Real.log 2 + Real.log 3 + 1 / 40 - 1 ≤
        (41 / 20 : ℝ) * Real.log (m : ℝ) * Real.log 2 - 7 / 6 * Real.log (m : ℝ) := by
      have h1 : 2 * Real.log 2 + Real.log 3 + 1 / 40 - 1 ≤
          (254 / 1000 : ℝ) * (6238 / 1000) := by
        linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
      nlinarith
    linarith
  exact nth_prime_sub_one_le_mul_log_aux (by omega) (by norm_num) hslope hcontra

private lemma dyadic_sieve_apply {r N K : ℕ} (hr : 1 ≤ r) (hN2 : 2 ≤ N)
    (hK : Nat.floor ((2 ^ r : ℝ) *
      ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤ K)
    (hlog : ((r : ℝ) + 1) * Real.log 2 +
      Real.log ((∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime, p : ℕ) : ℝ) +
      (K : ℝ) * Real.log (Nat.nth Nat.Prime (N.primeCounting + K - 1) : ℝ) <
      ((2 ^ r : ℕ) : ℝ)) :
    ∃ n : ℕ, (2 ^ r : ℝ) * ((n : ℝ) + 1) < Real.exp ((2 ^ r : ℕ) : ℝ) ∧
      ∀ p ∈ Finset.Icc (2 ^ r * n + 1) (2 ^ r * (n + 1)), ¬ p.Prime := by
  have hL_even : Even (2 ^ r) := Nat.even_pow.mpr ⟨even_two, by omega⟩
  have hL2 : 2 ≤ 2 ^ r := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    simpa using this
  obtain ⟨n, Q, _, hQ_card_le, hQ_le_nth, _, hn_lt, _, hn_free⟩ :=
    exists_primeFree_block_of_greedy_sieve hL_even hL2 hN2
  have hQ_card_K : Q.card ≤ K := hQ_card_le.trans (by simpa using hK)
  have hdiv_le : ∀ p : ℕ, p.Prime → p ∣ 2 ^ r → p ≤ N := by
    intro p hp hdvd
    have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow hdvd
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp2
    omega
  set q_max := Nat.nth Nat.Prime (N.primeCounting + K - 1)
  have hq_max_pr : q_max.Prime := Nat.prime_nth_prime _
  have hq_max_pos : (1 : ℝ) ≤ (q_max : ℝ) := by exact_mod_cast hq_max_pr.one_le
  have hQ_prod_le : (∏ q ∈ Q, (q : ℝ)) ≤ (q_max : ℝ) ^ K := by
    have h1 : (∏ q ∈ Q, (q : ℝ)) ≤ ∏ _q ∈ Q, (q_max : ℝ) := by
      refine Finset.prod_le_prod₀ (fun q _ ↦ Nat.cast_nonneg q) fun q hq ↦ ?_
      have hq1 := hQ_le_nth hdiv_le q hq
      have hq2 : Nat.nth Nat.Prime (N.primeCounting + Q.card - 1) ≤ q_max :=
        Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
      exact_mod_cast hq1.trans hq2
    rw [Finset.prod_const] at h1
    exact h1.trans (pow_le_pow_right₀ hq_max_pos hQ_card_K)
  have hP3_prod_pos : (0 : ℝ) < ((∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime, p : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun p hp ↦ Nat.Prime.pos (Finset.mem_filter.mp hp).2
  set M := (∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime, p) * ∏ q ∈ Q, q
  have hbound_nat : 2 ^ r * (n + 1) ≤ 2 ^ (r + 1) * M := by
    calc 2 ^ r * (n + 1) ≤ 2 ^ r * (2 * M) := Nat.mul_le_mul_left _ hn_lt
      _ = 2 ^ (r + 1) * M := by ring
  have hbound_R : ((2 ^ r * (n + 1) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (r + 1) * ((∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime, p : ℕ) : ℝ) *
        (q_max : ℝ) ^ K := by
    have h1 : ((2 ^ r * (n + 1) : ℕ) : ℝ) ≤ ((2 ^ (r + 1) * M : ℕ) : ℝ) := by
      exact_mod_cast hbound_nat
    have h2 : ((2 ^ (r + 1) * M : ℕ) : ℝ) =
        (2 : ℝ) ^ (r + 1) * ((∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime, p : ℕ) : ℝ) *
          (∏ q ∈ Q, (q : ℝ)) := by
      simp only [M, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod]; ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hQ_prod_le (by positivity))
  have hpos_lhs : (0 : ℝ) < ((2 ^ r * (n + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by positivity) (Nat.succ_pos n)
  have hlog_lhs : Real.log ((2 ^ r * (n + 1) : ℕ) : ℝ) ≤
      ((r : ℝ) + 1) * Real.log 2 +
        Real.log ((∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime, p : ℕ) : ℝ) +
        (K : ℝ) * Real.log (q_max : ℝ) := by
    have h1 := Real.log_le_log hpos_lhs hbound_R
    have hq_pow_ne : (q_max : ℝ) ^ K ≠ 0 := by positivity
    rw [Real.log_mul (by positivity) hq_pow_ne,
      Real.log_mul (by positivity) hP3_prod_pos.ne',
      Real.log_pow, Real.log_pow] at h1
    have hcast_r : (((r + 1 : ℕ) : ℝ)) = (r : ℝ) + 1 := by push_cast; ring
    rw [hcast_r] at h1
    linarith
  have hlt_exp : ((2 ^ r * (n + 1) : ℕ) : ℝ) < Real.exp ((2 ^ r : ℕ) : ℝ) := by
    have := Real.exp_lt_exp.mpr (hlog_lhs.trans_lt hlog)
    rwa [Real.exp_log hpos_lhs] at this
  refine ⟨n, ?_, hn_free⟩
  simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hlt_exp

private lemma floor_mertens_le_of_cert {r N K : ℕ}
    (hK_cert : 2 ^ r * upperProdList 1000000000 (primesLe1021List.filter (· ≤ N)) <
      (K + 1) * 1000000000) :
    Nat.floor ((2 ^ r : ℝ) *
      ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤ K := by
  have hlt_K : (2 ^ r : ℝ) *
      ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ)) < (K : ℝ) + 1 := by
    have hprod := mertensProd_le_upperProd (N := N)
    have hcertR : ((2 ^ r : ℝ) *
        (upperProdList 1000000000 (primesLe1021List.filter (· ≤ N)) : ℝ)) / 1000000000 <
        (K : ℝ) + 1 := by
      rw [div_lt_iff₀ (by norm_num)]
      exact_mod_cast hK_cert
    calc (2 ^ r : ℝ) * ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ))
        ≤ (2 ^ r : ℝ) *
          ((upperProdList 1000000000 (primesLe1021List.filter (· ≤ N)) : ℝ) / 1000000000) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = ((2 ^ r : ℝ) *
          (upperProdList 1000000000 (primesLe1021List.filter (· ≤ N)) : ℝ)) / 1000000000 := by
          ring
      _ < (K : ℝ) + 1 := hcertR
  rw [← Nat.cast_succ] at hlt_K
  exact Nat.lt_succ_iff.mp (Nat.floor_lt (mul_nonneg (by positivity)
    (Finset.prod_nonneg fun p hp ↦ by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith)) |>.mpr hlt_K)

private lemma dyadic_small_mid_case (r N K m q B kp : ℕ)
    (hr : 1 ≤ r) (hN2 : 2 ≤ N) (hN1021 : N ≤ 1021)
    (hm1 : 1 ≤ m) (hm_len : m ≤ primesLe1021List.length)
    (hK_cert : 2 ^ r * upperProdList 1000000000 (primesLe1021List.filter (· ≤ N)) <
      (K + 1) * 1000000000)
    (hm_cert : (primesLe1021List.filter (· ≤ N)).length + K ≤ m)
    (hq_cert : (primesLe1021List.take m).all (· ≤ q) = true)
    (hB_cert : ((primesLe1021List.filter (fun p ↦ 3 ≤ p && p ≤ N)).map
      (fun p ↦ bitLenAux 80 (p ^ 8))).sum ≤ B)
    (hfinal : ((r : ℝ) + 1 + (B : ℝ) / 8) * (6931471808 / 10000000000) +
      (K : ℝ) * ((q : ℝ) / (2 : ℝ) ^ kp - 1 + (kp : ℝ) * (6931471808 / 10000000000)) <
      ((2 ^ r : ℕ) : ℝ)) :
    ∃ n : ℕ, (2 ^ r : ℝ) * ((n : ℝ) + 1) < Real.exp ((2 ^ r : ℕ) : ℝ) ∧
      ∀ p ∈ Finset.Icc (2 ^ r * n + 1) (2 ^ r * (n + 1)), ¬ p.Prime := by
  have hlog2_lt : Real.log 2 ≤ 6931471808 / 10000000000 := by linarith [Real.log_two_lt_d9]
  have hK := floor_mertens_le_of_cert hK_cert
  have hm_ge : N.primeCounting + K ≤ m := by
    rwa [primeCounting_eq_of_le_1021 hN1021]
  have hqmax_le : (Nat.nth Nat.Prime (N.primeCounting + K - 1) : ℝ) ≤ (q : ℝ) := by
    have h1 := Nat.nth_monotone Nat.infinite_setOfPred_prime
      (by omega : N.primeCounting + K - 1 ≤ m - 1)
    have h2 := nth_prime_sub_one_le_of_take hm1 hm_len hq_cert
    exact_mod_cast h1.trans h2
  have hq_pos : (0 : ℝ) < (Nat.nth Nat.Prime (N.primeCounting + K - 1) : ℝ) := by
    exact_mod_cast (Nat.prime_nth_prime _).pos
  have hq_ub_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le hq_pos hqmax_le
  have hlog_qmax : Real.log (Nat.nth Nat.Prime (N.primeCounting + K - 1) : ℝ) ≤
      (q : ℝ) / (2 : ℝ) ^ kp - 1 + (kp : ℝ) * (6931471808 / 10000000000) := by
    have h1 := Real.log_le_log hq_pos hqmax_le
    have h2 := log_le_div_two_pow_sub_one_add hq_ub_pos kp
    have h3 := mul_le_mul_of_nonneg_left hlog2_lt (Nat.cast_nonneg kp)
    linarith
  have hP3_log : Real.log ((∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime, p : ℕ) : ℝ) ≤
      ((B : ℝ) / 8) * (6931471808 / 10000000000) := by
    have h1 := log_prod_primes_three_le_bitSum hN1021
    have hB_R : (((primesLe1021List.filter (fun p ↦ 3 ≤ p && p ≤ N)).map
        (fun p ↦ bitLenAux 80 (p ^ 8))).sum : ℝ) ≤ (B : ℝ) := by
      exact_mod_cast hB_cert
    have h2 : (((primesLe1021List.filter (fun p ↦ 3 ≤ p && p ≤ N)).map
        (fun p ↦ bitLenAux 80 (p ^ 8))).sum : ℝ) * Real.log 2 / 8 ≤
        ((B : ℝ) / 8) * (6931471808 / 10000000000) := by
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have ha : (((primesLe1021List.filter (fun p ↦ 3 ≤ p && p ≤ N)).map
          (fun p ↦ bitLenAux 80 (p ^ 8))).sum : ℝ) * Real.log 2 / 8 ≤
          (B : ℝ) * Real.log 2 / 8 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB_R hlog2_nn) (by norm_num)
      have hb : (B : ℝ) * Real.log 2 / 8 ≤ ((B : ℝ) / 8) * (6931471808 / 10000000000) := by
        have := mul_le_mul_of_nonneg_left hlog2_lt (Nat.cast_nonneg B)
        linarith
      exact ha.trans hb
    exact h1.trans h2
  refine dyadic_sieve_apply hr hN2 hK ?_
  have hterm1 : ((r : ℝ) + 1) * Real.log 2 ≤ ((r : ℝ) + 1) * (6931471808 / 10000000000) :=
    mul_le_mul_of_nonneg_left hlog2_lt (by positivity)
  have hterm3 : (K : ℝ) * Real.log (Nat.nth Nat.Prime (N.primeCounting + K - 1) : ℝ) ≤
      (K : ℝ) * ((q : ℝ) / (2 : ℝ) ^ kp - 1 + (kp : ℝ) * (6931471808 / 10000000000)) :=
    mul_le_mul_of_nonneg_left hlog_qmax (Nat.cast_nonneg K)
  linarith

private lemma dyadic_mid_case (r N K m km kp : ℕ)
    (hr : 1 ≤ r) (hN2 : 2 ≤ N) (hN1021 : N ≤ 1021) (hm20 : 20 ≤ m)
    (hK_cert : 2 ^ r * upperProdList 1000000000 (primesLe1021List.filter (· ≤ N)) <
      (K + 1) * 1000000000)
    (hm_cert : (primesLe1021List.filter (· ≤ N)).length + K ≤ m)
    (hfinal : ((r : ℝ) + 1 + 2 * (N : ℝ)) * (6931471808 / 10000000000) +
      (K : ℝ) * (((5 / 2 : ℝ) * (m : ℝ) *
        ((m : ℝ) / (2 : ℝ) ^ km - 1 + (km : ℝ) * (6931471808 / 10000000000))) / (2 : ℝ) ^ kp -
          1 + (kp : ℝ) * (6931471808 / 10000000000)) < ((2 ^ r : ℕ) : ℝ)) :
    ∃ n : ℕ, (2 ^ r : ℝ) * ((n : ℝ) + 1) < Real.exp ((2 ^ r : ℕ) : ℝ) ∧
      ∀ p ∈ Finset.Icc (2 ^ r * n + 1) (2 ^ r * (n + 1)), ¬ p.Prime := by
  have hlog2_lt : Real.log 2 ≤ 6931471808 / 10000000000 := by linarith [Real.log_two_lt_d9]
  have hK := floor_mertens_le_of_cert hK_cert
  have hm_ge : N.primeCounting + K ≤ m := by
    rwa [primeCounting_eq_of_le_1021 hN1021]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlogm_le : Real.log (m : ℝ) ≤
      (m : ℝ) / (2 : ℝ) ^ km - 1 + (km : ℝ) * (6931471808 / 10000000000) := by
    have h1 := log_le_div_two_pow_sub_one_add hm_pos km
    have h2 := mul_le_mul_of_nonneg_left hlog2_lt (Nat.cast_nonneg km)
    linarith
  have hqmax_le : (Nat.nth Nat.Prime (N.primeCounting + K - 1) : ℝ) ≤
      (5 / 2 : ℝ) * (m : ℝ) *
        ((m : ℝ) / (2 : ℝ) ^ km - 1 + (km : ℝ) * (6931471808 / 10000000000)) := by
    have h1 : (Nat.nth Nat.Prime (N.primeCounting + K - 1) : ℝ) ≤
        (Nat.nth Nat.Prime (m - 1) : ℝ) := by
      exact_mod_cast Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
    have h2 := nth_prime_sub_one_le_five_halves_mul_log hm20
    have h3 : (5 / 2 : ℝ) * (m : ℝ) * Real.log (m : ℝ) ≤ (5 / 2 : ℝ) * (m : ℝ) *
        ((m : ℝ) / (2 : ℝ) ^ km - 1 + (km : ℝ) * (6931471808 / 10000000000)) :=
      mul_le_mul_of_nonneg_left hlogm_le (by positivity)
    exact h1.trans (h2.trans h3)
  have hq_pos : (0 : ℝ) < (Nat.nth Nat.Prime (N.primeCounting + K - 1) : ℝ) := by
    exact_mod_cast (Nat.prime_nth_prime _).pos
  have hlog_qmax : Real.log (Nat.nth Nat.Prime (N.primeCounting + K - 1) : ℝ) ≤
      ((5 / 2 : ℝ) * (m : ℝ) *
        ((m : ℝ) / (2 : ℝ) ^ km - 1 + (km : ℝ) * (6931471808 / 10000000000))) / (2 : ℝ) ^ kp -
          1 + (kp : ℝ) * (6931471808 / 10000000000) := by
    have h1 := Real.log_le_log hq_pos hqmax_le
    have hpos_rhs : 0 < (5 / 2 : ℝ) * (m : ℝ) *
        ((m : ℝ) / (2 : ℝ) ^ km - 1 + (km : ℝ) * (6931471808 / 10000000000)) :=
      lt_of_lt_of_le hq_pos hqmax_le
    have h2 := log_le_div_two_pow_sub_one_add hpos_rhs kp
    have h3 := mul_le_mul_of_nonneg_left hlog2_lt (Nat.cast_nonneg kp)
    linarith
  have hP3_log : Real.log ((∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime, p : ℕ) : ℝ) ≤
      2 * (N : ℝ) * (6931471808 / 10000000000) := by
    have h1 := log_prod_primes_three_le_theta (N := N)
    rw [Real.log_four_eq] at h1
    have h2 : 2 * Real.log 2 * (N : ℝ) ≤ 2 * (N : ℝ) * (6931471808 / 10000000000) := by
      have := mul_le_mul_of_nonneg_left hlog2_lt (by positivity : 0 ≤ 2 * (N : ℝ))
      linarith
    linarith
  refine dyadic_sieve_apply hr hN2 hK ?_
  have hterm1 : ((r : ℝ) + 1) * Real.log 2 ≤ ((r : ℝ) + 1) * (6931471808 / 10000000000) :=
    mul_le_mul_of_nonneg_left hlog2_lt (by positivity)
  have hterm3 : (K : ℝ) * Real.log (Nat.nth Nat.Prime (N.primeCounting + K - 1) : ℝ) ≤
      (K : ℝ) * (((5 / 2 : ℝ) * (m : ℝ) *
        ((m : ℝ) / (2 : ℝ) ^ km - 1 + (km : ℝ) * (6931471808 / 10000000000))) / (2 : ℝ) ^ kp -
          1 + (kp : ℝ) * (6931471808 / 10000000000)) :=
    mul_le_mul_of_nonneg_left hlog_qmax (Nat.cast_nonneg K)
  linarith

private lemma nat_mul_add_one_le_two_pow_17 {r : ℕ} (hr : 17 ≤ r) :
    131072 * (r + 1) ≤ 18 * 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

private lemma nat_4805_sq_le_100_two_pow {k : ℕ} (hk : 13 ≤ k) :
    4805 * k ^ 2 ≤ 100 * 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hsq : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    nlinarith

private lemma nat_630_mul_le_two_pow {k : ℕ} (hk : 13 ≤ k) :
    630 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega

private lemma dyadic_large_case {r : ℕ} (hr : 17 ≤ r) :
    ∃ n : ℕ, (2 ^ r : ℝ) * ((n : ℝ) + 1) < Real.exp ((2 ^ r : ℕ) : ℝ) ∧
      ∀ p ∈ Finset.Icc (2 ^ r * n + 1) (2 ^ r * (n + 1)), ¬ p.Prime := by
  have hlog2_gt : (6931471803 / 10000000000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 ≤ 6931471808 / 10000000000 := by linarith [Real.log_two_lt_d9]
  set L : ℕ := 2 ^ r
  set k : ℕ := r - 4
  have hk13 : 13 ≤ k := by omega
  set N : ℕ := 2 ^ k
  have hL_eq : L = 16 * N := by
    have : r = k + 4 := by omega
    conv_lhs => simp only [L]; rw [this, pow_add]
    norm_num [N]; ring
  have hN59 : 59 ≤ N := by
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk13
    have : 8192 ≤ N := by simpa [N] using this
    omega
  have hN2 : 2 ≤ N := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNL : (N : ℝ) = (L : ℝ) / 16 := by
    have : (L : ℝ) = 16 * (N : ℝ) := by exact_mod_cast hL_eq
    linarith
  set K : ℕ := Nat.floor ((L : ℝ) *
    ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ)))
  have hlogN_eq : Real.log (N : ℝ) = (k : ℝ) * Real.log 2 := by
    simp only [N, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlogL_eq : Real.log (L : ℝ) = (r : ℝ) * Real.log 2 := by
    simp only [L, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlogN_ge : (90109 / 10000 : ℝ) ≤ Real.log (N : ℝ) := by
    have h1 : (13 : ℝ) * Real.log 2 ≤ (k : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk13) (Real.log_nonneg (by norm_num))
    rw [← hlogN_eq] at h1
    linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hK_le : (K : ℝ) ≤ (66 / 100 : ℝ) * (L : ℝ) / Real.log (N : ℝ) := by
    have hfl : (K : ℝ) ≤ (L : ℝ) *
        ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ)) :=
      Nat.floor_le (mul_nonneg hL_pos.le (Finset.prod_nonneg fun p hp ↦ by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
        have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
        linarith))
    have hm := PaperLib.NumberTheory.ExplicitPrimeBounds.mertensProd_le_66_div_100 hN2
    have hmul := mul_le_mul_of_nonneg_left hm hL_pos.le
    calc (K : ℝ) ≤ (L : ℝ) * (66 / (100 * Real.log (N : ℝ))) := hfl.trans hmul
      _ = (66 / 100 : ℝ) * (L : ℝ) / Real.log (N : ℝ) := by ring
  have hsqrtN_le : √(N : ℝ) ≤ (1 / 10 : ℝ) * (N : ℝ) / Real.log (N : ℝ) := by
    have hsq_log2 : 100 * (Real.log 2) ^ 2 ≤ (4805 / 100 : ℝ) := by nlinarith
    have hk_pow : (4805 / 100 : ℝ) * (k : ℝ) ^ 2 ≤ (N : ℝ) := by
      have hnat : (4805 : ℝ) * (k : ℝ) ^ 2 ≤ 100 * (N : ℝ) := by
        exact_mod_cast nat_4805_sq_le_100_two_pow hk13
      linarith
    have h100 : (10 * Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) := by
      rw [hlogN_eq]
      calc (10 * ((k : ℝ) * Real.log 2)) ^ 2
          = (100 * (Real.log 2) ^ 2) * (k : ℝ) ^ 2 := by ring
        _ ≤ (4805 / 100 : ℝ) * (k : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hsq_log2 (sq_nonneg _)
        _ ≤ (N : ℝ) := hk_pow
    have hsqrt_le : 10 * Real.log (N : ℝ) ≤ √(N : ℝ) := by
      have h1 := Real.sqrt_le_sqrt h100
      rwa [Real.sqrt_sq (by linarith)] at h1
    have hmul : 10 * √(N : ℝ) * Real.log (N : ℝ) ≤ √(N : ℝ) * √(N : ℝ) := by
      nlinarith [Real.sqrt_nonneg (N : ℝ)]
    rw [Real.mul_self_sqrt hN_pos.le] at hmul
    rw [le_div_iff₀ hlogN_pos]
    linarith
  have hpiN_ub : (N.primeCounting : ℝ) ≤ (18 / 100 : ℝ) * (L : ℝ) / Real.log (N : ℝ) := by
    have h1 := Chebyshev.pi_le_log4_mul_div (by exact_mod_cast (by omega : 1 < N) : (1 : ℝ) < N)
    rw [Nat.floor_natCast, Real.log_four_eq, Real.log_sqrt hN_pos.le] at h1
    have hdiv_eq : 2 * Real.log 2 * (N : ℝ) / (Real.log (N : ℝ) / 2) =
        4 * Real.log 2 * (N : ℝ) / Real.log (N : ℝ) := by ring
    rw [hdiv_eq] at h1
    have h2 : (N.primeCounting : ℝ) ≤
        (4 * Real.log 2 + 1 / 10) * (N : ℝ) / Real.log (N : ℝ) := by
      have hadd : 4 * Real.log 2 * (N : ℝ) / Real.log (N : ℝ) +
          (1 / 10 : ℝ) * (N : ℝ) / Real.log (N : ℝ) =
          (4 * Real.log 2 + 1 / 10) * (N : ℝ) / Real.log (N : ℝ) := by ring
      linarith
    have hcoeff : 4 * Real.log 2 + 1 / 10 ≤ 16 * (18 / 100 : ℝ) := by linarith
    have h3 : (4 * Real.log 2 + 1 / 10) * (N : ℝ) / Real.log (N : ℝ) ≤
        (18 / 100 : ℝ) * (L : ℝ) / Real.log (N : ℝ) := by
      have ha : (4 * Real.log 2 + 1 / 10) * (N : ℝ) ≤ (18 / 100 : ℝ) * (L : ℝ) := by
        rw [hNL]
        nlinarith
      exact div_le_div_of_nonneg_right ha hlogN_pos.le
    exact h2.trans h3
  have hpiN_ge : 630 ≤ N.primeCounting := by
    have h1 := Chebyshev.pi_ge_of_four_le (by omega : 4 ≤ N)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have h630 : (630 : ℝ) * (k : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast nat_630_mul_le_two_pow hk13
    have hdiv_ge : (630 : ℝ) ≤ (N : ℝ) * Real.log 2 / Real.log (N : ℝ) := by
      rw [hlogN_eq, mul_div_mul_right _ _ hlog2_pos.ne', le_div_iff₀ hk_pos]
      exact h630
    exact_mod_cast hdiv_ge.trans h1
  set m := N.primeCounting + K
  have hm600 : 600 ≤ m := by omega
  have hm_ub : (m : ℝ) ≤ (84 / 100 : ℝ) * (L : ℝ) / Real.log (N : ℝ) := by
    have hcast : (m : ℝ) = (N.primeCounting : ℝ) + (K : ℝ) := Nat.cast_add _ _
    rw [hcast]
    linarith [show (18 / 100 : ℝ) * (L : ℝ) / Real.log (N : ℝ) +
      (66 / 100 : ℝ) * (L : ℝ) / Real.log (N : ℝ) =
      (84 / 100 : ℝ) * (L : ℝ) / Real.log (N : ℝ) by ring]
  have hm_le_div10 : (m : ℝ) ≤ (L : ℝ) / 10 := by
    have h1 : (84 / 100 : ℝ) * (L : ℝ) / Real.log (N : ℝ) ≤ (L : ℝ) / 10 := by
      rw [div_le_div_iff₀ hlogN_pos (by norm_num)]
      nlinarith
    exact hm_ub.trans h1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlogm_le : Real.log (m : ℝ) ≤ Real.log (L : ℝ) - Real.log 10 := by
    have h1 := Real.log_le_log hm_pos hm_le_div10
    rwa [Real.log_div hL_pos.ne' (by norm_num)] at h1
  have hlogm_ratio : (Real.log (L : ℝ) - Real.log 10) / Real.log (N : ℝ) ≤ 10522 / 10000 := by
    have hdiff : Real.log (L : ℝ) - Real.log 10 =
        Real.log (N : ℝ) + (3 * Real.log 2 - Real.log 5) := by
      rw [hlogL_eq, hlogN_eq, Real.log_ten_eq]
      have : (r : ℝ) = (k : ℝ) + 4 := by exact_mod_cast (by omega : r = k + 4)
      rw [this]
      ring
    rw [hdiff, add_div, div_self hlogN_pos.ne']
    have hnum : 3 * Real.log 2 - Real.log 5 ≤ (4701 / 10000 : ℝ) := by
      linarith [Real.log_two_lt_d9, Real.log_five_gt_d9]
    have hdiv : (3 * Real.log 2 - Real.log 5) / Real.log (N : ℝ) ≤
        (4701 / 10000 : ℝ) / (90109 / 10000) :=
      div_le_div₀ (by linarith [Real.log_two_gt_d9, Real.log_five_lt_d9]) hnum
        (by norm_num) hlogN_ge
    linarith
  have hpmax_le : (Nat.nth Nat.Prime (N.primeCounting + K - 1) : ℝ) ≤
      (182 / 100 : ℝ) * (L : ℝ) := by
    have hnth_le : (Nat.nth Nat.Prime (N.primeCounting + K - 1) : ℝ) ≤
        (Nat.nth Nat.Prime (m - 1) : ℝ) := by
      exact_mod_cast Nat.nth_monotone Nat.infinite_setOfPred_prime le_rfl
    have hrs := nth_prime_sub_one_le_41_20_mul_log hm600
    have hlogm_nn : 0 ≤ Real.log (L : ℝ) - Real.log 10 := by
      have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
      linarith
    have h1 : (41 / 20 : ℝ) * (m : ℝ) * Real.log (m : ℝ) ≤
        (41 / 20 : ℝ) * ((84 / 100 : ℝ) * (L : ℝ) / Real.log (N : ℝ)) *
          (Real.log (L : ℝ) - Real.log 10) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm_ub (by norm_num)) hlogm_le
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))) (by positivity)
    have h2 : (41 / 20 : ℝ) * ((84 / 100 : ℝ) * (L : ℝ) / Real.log (N : ℝ)) *
          (Real.log (L : ℝ) - Real.log 10) =
        (41 / 20 : ℝ) * (84 / 100 : ℝ) * ((Real.log (L : ℝ) - Real.log 10) / Real.log (N : ℝ)) *
          (L : ℝ) := by ring
    rw [h2] at h1
    have hbr : (41 / 20 : ℝ) * (84 / 100 : ℝ) *
        ((Real.log (L : ℝ) - Real.log 10) / Real.log (N : ℝ)) ≤ 182 / 100 := by
      nlinarith
    have h3 : (41 / 20 : ℝ) * (84 / 100 : ℝ) *
        ((Real.log (L : ℝ) - Real.log 10) / Real.log (N : ℝ)) * (L : ℝ) ≤
        (182 / 100 : ℝ) * (L : ℝ) :=
      mul_le_mul_of_nonneg_right hbr hL_pos.le
    exact hnth_le.trans (hrs.trans (h1.trans h3))
  have hqmax_pos : (0 : ℝ) < (Nat.nth Nat.Prime (N.primeCounting + K - 1) : ℝ) := by
    exact_mod_cast (Nat.prime_nth_prime _).pos
  have hlog_qmax : Real.log (Nat.nth Nat.Prime (N.primeCounting + K - 1) : ℝ) ≤
      Real.log (L : ℝ) + 61 / 100 := by
    have h1 := Real.log_le_log hqmax_pos hpmax_le
    rw [Real.log_mul (by norm_num) hL_pos.ne'] at h1
    have h182 : Real.log (182 / 100 : ℝ) ≤ 61 / 100 := by
      have heq : (182 / 100 : ℝ) = 2 * (91 / 100) := by norm_num
      have hsub := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 91 / 100)
      rw [heq, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    linarith
  have hratio_le : Real.log (L : ℝ) / Real.log (N : ℝ) ≤ 17 / 13 := by
    rw [hlogL_eq, hlogN_eq]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [mul_div_mul_right _ _ hlog2_pos.ne', div_le_iff₀ hk_pos]
    have hle : 13 * (r : ℝ) ≤ 17 * (k : ℝ) := by exact_mod_cast (by omega : 13 * r ≤ 17 * k)
    linarith
  refine dyadic_sieve_apply (by omega) hN2 le_rfl ?_
  have hr1_L : ((r : ℝ) + 1) ≤ (18 / 131072 : ℝ) * (L : ℝ) := by
    have hnat : (131072 : ℝ) * ((r : ℝ) + 1) ≤ 18 * (L : ℝ) := by
      exact_mod_cast nat_mul_add_one_le_two_pow_17 hr
    linarith
  have hterm1 : ((r : ℝ) + 1) * Real.log 2 ≤
      (18 / 131072 : ℝ) * (6931471808 / 10000000000) * (L : ℝ) :=
    calc ((r : ℝ) + 1) * Real.log 2
        ≤ ((18 / 131072 : ℝ) * (L : ℝ)) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hr1_L (Real.log_nonneg (by norm_num))
      _ ≤ ((18 / 131072 : ℝ) * (L : ℝ)) * (6931471808 / 10000000000) :=
          mul_le_mul_of_nonneg_left hlog2_lt (by positivity)
      _ = (18 / 131072 : ℝ) * (6931471808 / 10000000000) * (L : ℝ) := by ring
  have hterm2 : Real.log ((∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime, p : ℕ) : ℝ) ≤
      (6931471808 / 80000000000 : ℝ) * (L : ℝ) := by
    have h1 := log_prod_primes_three_le_theta (N := N)
    rw [Real.log_four_eq, hNL] at h1
    have h2 : 2 * Real.log 2 * ((L : ℝ) / 16) ≤ (6931471808 / 80000000000 : ℝ) * (L : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog2_lt (by positivity : 0 ≤ (L : ℝ) / 8)
      linarith
    linarith
  have hterm3 : (K : ℝ) * Real.log (Nat.nth Nat.Prime (N.primeCounting + K - 1) : ℝ) ≤
      (66 / 100 : ℝ) * (17 / 13 + (61 / 100 : ℝ) / (90109 / 10000)) * (L : ℝ) := by
    have hlogq_nn : 0 ≤ Real.log (Nat.nth Nat.Prime (N.primeCounting + K - 1) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Nat.prime_nth_prime _).one_le)
    have h1 := mul_le_mul hK_le hlog_qmax hlogq_nn (by positivity)
    have h2 : (66 / 100 : ℝ) * (L : ℝ) / Real.log (N : ℝ) * (Real.log (L : ℝ) + 61 / 100) =
        (66 / 100 : ℝ) * (Real.log (L : ℝ) / Real.log (N : ℝ) +
          (61 / 100 : ℝ) / Real.log (N : ℝ)) * (L : ℝ) := by ring
    rw [h2] at h1
    have h3 : (61 / 100 : ℝ) / Real.log (N : ℝ) ≤ (61 / 100 : ℝ) / (90109 / 10000) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogN_ge
    have h4 : (66 / 100 : ℝ) * (Real.log (L : ℝ) / Real.log (N : ℝ) +
        (61 / 100 : ℝ) / Real.log (N : ℝ)) ≤
        (66 / 100 : ℝ) * (17 / 13 + (61 / 100 : ℝ) / (90109 / 10000)) := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h4 hL_pos.le)
  have hsum_coeff :
      (18 / 131072 : ℝ) * (6931471808 / 10000000000) + (6931471808 / 80000000000 : ℝ) +
        (66 / 100 : ℝ) * (17 / 13 + (61 / 100 : ℝ) / (90109 / 10000)) < 1 := by norm_num
  have hlt_L : ((18 / 131072 : ℝ) * (6931471808 / 10000000000) +
      (6931471808 / 80000000000 : ℝ) +
      (66 / 100 : ℝ) * (17 / 13 + (61 / 100 : ℝ) / (90109 / 10000))) * (L : ℝ) < (L : ℝ) := by
    nlinarith
  simpa [L, N, K] using (show ((r : ℝ) + 1) * Real.log 2 +
      Real.log ((∏ p ∈ (Finset.Icc 3 N).filter Nat.Prime, p : ℕ) : ℝ) +
      (K : ℝ) * Real.log (Nat.nth Nat.Prime (N.primeCounting + K - 1) : ℝ) < (L : ℝ) by linarith)

/-- **Unconditional existence of prime-free dyadic blocks below $\exp(2^r)$**: for every integer
$r \ge 3$, there exists $n \in \mathbb{N}$ such that $2^r(n + 1) < \exp(2^r)$ and every integer in
$[2^r n + 1, 2^r(n + 1)]$ is composite. -/
theorem exists_primeFree_dyadic_block_of_exp_lt {r : ℕ} (hr : 3 ≤ r) :
    ∃ n : ℕ, (2 ^ r : ℝ) * ((n : ℝ) + 1) < Real.exp ((2 ^ r : ℕ) : ℝ) ∧
      ∀ p ∈ Finset.Icc (2 ^ r * n + 1) (2 ^ r * (n + 1)), ¬ p.Prime := by
  by_cases hr8 : r < 8
  · interval_cases r
    · exact dyadic_small_witness (r := 3) (n := 25) [2, 3, 5, 7] (by decide) (by decide) (by decide)
    · exact dyadic_small_witness (r := 4) (n := 83) [2, 3, 7, 11, 13, 17, 31]
        (by decide) (by decide) (by decide)
    · exact dyadic_small_witness (r := 5) (n := 613) [2, 3, 5, 7, 13, 19, 23, 29, 41, 67, 73]
        (by decide) (by decide) (by decide)
    · exact dyadic_small_witness (r := 6) (n := 2938)
        [2, 3, 5, 7, 11, 13, 19, 31, 43, 47, 59, 61, 89, 127, 173, 181, 239, 383]
        (by decide) (by decide) (by decide)
    · exact dyadic_small_witness (r := 7) (n := 15709)
        [2, 3, 5, 7, 11, 13, 23, 29, 37, 41, 43, 59, 67, 71, 79, 107, 167, 251, 293, 367, 419,
         487, 593, 617, 641, 887, 1103, 1151, 1367]
        (by decide) (by decide) (by decide)
  · by_cases hr17 : r < 17
    · interval_cases r
      · exact dyadic_small_mid_case 8 43 36 50 229 425 8 (by decide) (by decide) (by decide)
          (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel) (by norm_num)
      · exact dyadic_small_mid_case 9 83 62 85 439 864 9 (by decide) (by decide) (by decide)
          (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel) (by norm_num)
      · exact dyadic_small_mid_case 10 127 116 147 853 1297 10 (by decide) (by decide) (by decide)
          (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel) (by norm_num)
      · exact dyadic_mid_case 11 251 205 259 8 12 (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) (by norm_num)
      · exact dyadic_mid_case 12 353 388 459 9 13 (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) (by norm_num)
      · exact dyadic_mid_case 13 509 731 828 10 14 (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) (by norm_num)
      · exact dyadic_mid_case 14 751 1380 1513 11 15 (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) (by norm_num)
      · exact dyadic_mid_case 15 751 2761 2894 12 16 (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) (by norm_num)
      · exact dyadic_mid_case 16 1021 5285 5457 12 17 (by decide) (by decide) (by decide)
          (by decide) (by decide +kernel) (by decide +kernel) (by norm_num)
    · exact dyadic_large_case (by omega)

end Nat
