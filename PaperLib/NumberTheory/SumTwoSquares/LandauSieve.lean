module

public import PaperLib.NumberTheory.Sieve.BetaSieveLemma
public import PaperLib.NumberTheory.SumTwoSquares.RepresentationCount

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.Sieve.ProgressionReciprocal
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Landau Counting Bounds and Mod-4 Sieve Dimension for Sums of Two Squares

Mertens estimates for primes in the residue classes $1, 3 \pmod 4$, uniform one-sided sieve
dimension bounds, elementary two-sided Landau counting bounds
$c x / \sqrt{\log x} \le B(x) \le C x / \sqrt{\log x}$ for `Nat.sumTwoSqCount`, and
relative-density bridges into `Nat.sumTwoSqSet` in `namespace Nat`:

1. **Mertens estimates mod $4$ and sieve dimension**: reciprocal sums, Euler products
   $\prod_{p \equiv 3 \pmod 4} (1 - 1/p)$, $\prod_{7 \le p \equiv 3 \pmod 4} (1 - 2/p)$,
   $\prod_{p \equiv 1 \pmod 4} (1 + 1/p)$, and uniform `Nat.IsOneSidedSieveDimension` bounds
   for $\kappa = 1/2$ and $\kappa = 1$.
2. **Landau's two-sided counting bounds**: upper bound via the $\kappa = 1/2$ beta-sieve and
   $n = m u^2$ factorization; lower bound via Siegel--Walfisz for $p \equiv 1 \pmod 4$ and
   Rankin's trick on $\sum_{k \in S_2,\, k \le y} 1/k$; relative-density bridges.

## Main declarations

- `Nat.exists_abs_sum_inv_primes_mod4_sub_half_log_log_le`,
  `Nat.exists_prod_primes_mod4_three_one_sub_inv_le`,
  `Nat.exists_prod_primes_mod4_three_one_sub_two_div_le`,
  `Nat.exists_prod_primes_mod4_one_one_add_inv_ge`,
  `Nat.exists_isOneSidedSieveDimension_inv_mod4_three`,
  `Nat.exists_isOneSidedSieveDimension_two_div_mod4_three`.
- `Nat.exists_sumTwoSqCount_le`, `Nat.exists_sumTwoSqCount_ge`,
  `Nat.hasZeroDensityIn_sumTwoSqSet_of_tendsto_div_landau`,
  `Nat.hasZeroDensityIn_sumTwoSqSet_of_dyadic`.
-/

public section

open Filter Finset
open scoped Topology

namespace Nat

/-! ### Private Elementary Helpers -/

private lemma one_sub_inv_pos {p : ℕ} (hp : 2 ≤ p) : 0 < 1 - 1 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  linarith [one_div_le_one_div_of_le two_pos hp2]

private lemma one_sub_two_div_pos {p : ℕ} (hp : 7 ≤ p) : 0 < 1 - 2 / (p : ℝ) := by
  have hp7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hp7]

private lemma sum_Ioc_inv_mul_pred_le {U M : ℕ} (hU : 1 ≤ U) :
    ∑ k ∈ Ioc U M, 1 / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 / (U : ℝ) := by
  have htel : ∀ N, U ≤ N →
      ∑ k ∈ Ioc U N, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 / (U : ℝ) - 1 / (N : ℝ) := by
    intro N hUN; induction N, hUN using Nat.le_induction with
    | base => simp
    | succ m hm ih => rw [sum_Ioc_succ_top hm, ih, Nat.cast_add, Nat.cast_one]; ring
  rcases le_or_gt U M with hUM | hMU
  · have hstep : ∑ k ∈ Ioc U M, 1 / ((k : ℝ) * ((k : ℝ) - 1)) =
        ∑ k ∈ Ioc U M, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := sum_congr rfl fun k hk ↦ by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
        have := (mem_Ioc.mp hk).1; exact_mod_cast (by omega : 2 ≤ k)
      field_simp [show (k : ℝ) ≠ 0 by linarith, show (k : ℝ) - 1 ≠ 0 by linarith]; ring
    rw [hstep, htel M hUM]; linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
  · rw [Ioc_eq_empty (by omega), sum_empty]; positivity

private lemma sum_Ioc_inv_sq_le {U M : ℕ} (hU : 1 ≤ U) :
    ∑ k ∈ Ioc U M, 1 / (k : ℝ) ^ 2 ≤ 1 / (U : ℝ) := by
  refine (sum_le_sum fun k hk ↦ ?_).trans (sum_Ioc_inv_mul_pred_le hU)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
    have := (mem_Ioc.mp hk).1; exact_mod_cast (by omega : 2 ≤ k)
  rw [sq]; exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)

private lemma prod_primes_squarefree {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons p s hps ih =>
    rw [prod_cons]
    have hp := hS p (mem_cons_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (mem_cons_of_mem hq)
    exact Nat.squarefree_mul_iff.mpr ⟨Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hp (hs q hq)).mpr fun h ↦ hps (h ▸ hq), hp.squarefree, ih hs⟩

private lemma prod_one_add_eq_sum_divisors {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (f : ℕ → ℝ) :
    ∏ p ∈ S, (1 + f p) = ∑ d ∈ (∏ p ∈ S, p).divisors, ∏ p ∈ d.primeFactors, f p := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons p s hps ih =>
    have hp := hS p (mem_cons_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (mem_cons_of_mem hq)
    set Q := ∏ q ∈ s, q
    have hQsq : Squarefree Q := prod_primes_squarefree hs
    have hcop : Nat.Coprime p Q := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hp (hs q hq)).mpr fun h ↦ hps (h ▸ hq)
    have hdiv : (p * Q).divisors = Q.divisors ∪ Q.divisors.image (p * ·) := by
      ext d; simp only [Nat.mem_divisors, mem_union, mem_image]; constructor
      · rintro ⟨hd, _⟩; by_cases hpd : p ∣ d
        · rcases hpd with ⟨q, rfl⟩
          exact Or.inr ⟨q, ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp hd, hQsq.ne_zero⟩, rfl⟩
        · exact Or.inl ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd, hQsq.ne_zero⟩
      · rintro (⟨hd, _⟩ | ⟨q, ⟨hq, _⟩, rfl⟩)
        · exact ⟨hd.trans (dvd_mul_left Q p), mul_ne_zero hp.ne_zero hQsq.ne_zero⟩
        · exact ⟨mul_dvd_mul_left p hq, mul_ne_zero hp.ne_zero hQsq.ne_zero⟩
    have hdisj : Disjoint Q.divisors (Q.divisors.image (p * ·)) :=
      disjoint_left.mpr fun d h1 h2 ↦ by
        rcases mem_image.mp h2 with ⟨q, _, rfl⟩
        exact hp.ne_one (Nat.eq_one_of_dvd_one
          (hcop ▸ Nat.dvd_gcd dvd_rfl ((dvd_mul_right p q).trans (Nat.dvd_of_mem_divisors h1))))
    rw [prod_cons, prod_cons, ih hs, hdiv, sum_union hdisj,
      sum_image (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h)]
    have hmul : ∑ d ∈ Q.divisors, ∏ q ∈ (p * d).primeFactors, f q =
        f p * ∑ d ∈ Q.divisors, ∏ q ∈ d.primeFactors, f q := by
      rw [mul_sum]; refine sum_congr rfl fun d hd ↦ ?_
      have hcd : Nat.Coprime p d := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)
      have hp_not : p ∉ d.primeFactors := fun hm ↦ hp.ne_one (Nat.eq_one_of_dvd_one
        (hcd ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hm)))
      rw [hcd.primeFactors_mul, hp.primeFactors, singleton_union, prod_insert hp_not]
    rw [hmul]; ring

private lemma card_Icc_dvd (N d : ℕ) (hd : 1 ≤ d) :
    ((Icc 1 N).filter (d ∣ ·)).card = N / d := by
  rw [show N / d = (Icc 1 (N / d)).card by simp [Nat.card_Icc]]
  refine Finset.card_bij (fun n _ ↦ n / d) (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ h ↦ ?_) fun k hk ↦ ?_
  · rcases mem_filter.mp hn with ⟨hI, hdvd⟩; rcases mem_Icc.mp hI with ⟨hn1, hnN⟩
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hd, Nat.div_le_div_right hnN⟩
  · rw [← Nat.mul_div_cancel' (mem_filter.mp hn₁).2, ← Nat.mul_div_cancel' (mem_filter.mp hn₂).2, h]
  · rcases mem_Icc.mp hk with ⟨hk1, hkN⟩
    exact ⟨d * k, mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hk1,
      (Nat.mul_le_mul_left d hkN).trans (Nat.mul_div_le N d)⟩, dvd_mul_right d k⟩,
      Nat.mul_div_cancel_left k hd⟩

/-! ### Section 1: Mertens Estimates on Primes Mod 4 and Sieve Dimension Bounds -/

section MertensMod4

private lemma mod4_iff_zmodEq {p a : ℕ} (ha : a < 4) :
    (p : ℤ) ≡ (a : ℤ) [ZMOD (4 : ℤ)] ↔ p % 4 = a := by
  rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, Int.natCast_modEq_iff, Nat.ModEq, Nat.mod_eq_of_lt ha]

/-- Mertens reciprocal estimate for primes congruent to `1` or `3` modulo `4`:
`|(∑_{p ≤ x, p ≡ a (4)} 1/p) - (1/2) log(log x)| ≤ C` uniformly for `x ≥ exp(exp 1)`. -/
theorem exists_abs_sum_inv_primes_mod4_sub_half_log_log_le (a : ℕ) (ha : a = 1 ∨ a = 3) :
    ∃ C > 0, ∀ x : ℝ, Real.exp (Real.exp 1) ≤ x →
      |(∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p % 4 = a), (1 / (p : ℝ))) -
        (1 / 2) * Real.log (Real.log x)| ≤ C := by
  obtain ⟨C₁, hC₁, hmain⟩ := Nat.exists_abs_sum_inv_primesMod_gt_sub_le 2 zero_lt_two
  have hcop : IsCoprime (a : ℤ) (4 : ℤ) := by
    rcases ha with rfl | rfl; · exact isCoprime_one_left
    · exact ⟨-1, 1, by norm_num⟩
  refine ⟨C₁ * (1 + Real.log 4) / 2 + 1 / 3, by positivity, fun x hx ↦ ?_⟩
  have h2_le_log : (2 : ℝ) ≤ Real.log x :=
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
      (by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx)
  have h4_le : ((4 : ℕ) : ℝ) ≤ (Real.log x) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; push_cast; nlinarith
  have hsw := hmain 4 (by omega) (a : ℤ) hcop x hx h4_le
  rw [show (4 : ℕ).totient = 2 by decide, Nat.cast_ofNat,
    show Real.log (Real.log x) / 2 = (1 / 2) * Real.log (Real.log x) by ring] at hsw
  have hmod_eq : (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p % 4 = a) = Nat.primesMod 4 (a : ℤ) x := by
    rw [Nat.primesMod_def]; exact filter_congr fun p _ ↦ (mod4_iff_zmodEq (by omega)).symm
  rw [hmod_eq, ← sum_filter_add_sum_filter_not (Nat.primesMod 4 (a : ℤ) x) (fun p ↦ 4 < p)]
  have hsmall : ∑ p ∈ (Nat.primesMod 4 (a : ℤ) x).filter (fun p ↦ ¬ 4 < p), (1 / (p : ℝ)) ≤ 1 / 3 :=
    (sum_le_sum_of_subset_of_nonneg (t := {3}) (fun p hp ↦ by
      rcases mem_filter.mp hp with ⟨hpM, hle4⟩
      rcases Nat.mem_primesMod_iff.mp hpM with ⟨hpr, _, hm⟩
      have := (mod4_iff_zmodEq (by omega)).mp hm; have := hpr.two_le; simp [show p = 3 by omega])
      fun _ _ _ ↦ by positivity).trans_eq (by simp)
  have hnn : 0 ≤ ∑ p ∈ (Nat.primesMod 4 (a : ℤ) x).filter (fun p ↦ ¬ 4 < p), (1 / (p : ℝ)) :=
    sum_nonneg fun _ _ ↦ by positivity
  rw [abs_le] at hsw ⊢; constructor <;> linarith

/-- Mertens product upper bound for primes `p ≡ 3 (mod 4)`:
`∏_{p ≤ z, p ≡ 3 (4)} (1 - 1/p) ≤ C / √(log z)` for all `z ≥ 2`. -/
theorem exists_prod_primes_mod4_three_one_sub_inv_le :
    ∃ C > 0, ∀ z : ℝ, 2 ≤ z →
      (∏ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p ↦ p % 4 = 3), (1 - 1 / (p : ℝ))) ≤
        C / Real.sqrt (Real.log z) := by
  obtain ⟨C₁, hC₁, hsum⟩ := exists_abs_sum_inv_primes_mod4_sub_half_log_log_le 3 (Or.inr rfl)
  refine ⟨max (Real.exp C₁) (Real.sqrt (Real.exp 1)), by positivity, fun z hz ↦ ?_⟩
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hsqz : 0 < Real.sqrt (Real.log z) := Real.sqrt_pos.mpr hlogz
  set S := (Nat.primesLE ⌊z⌋₊).filter (fun p ↦ p % 4 = 3)
  by_cases hbig : Real.exp (Real.exp 1) ≤ z
  · have hprod_exp : ∏ p ∈ S, (1 - 1 / (p : ℝ)) ≤ Real.exp (-∑ p ∈ S, (1 / (p : ℝ))) := by
      rw [← sum_neg_distrib, Real.exp_sum]
      exact Finset.prod_le_prod₀
        (fun p hp ↦ (one_sub_inv_pos (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).two_le).le)
        fun p _ ↦ by linarith [Real.add_one_le_exp (-(1 / (p : ℝ)))]
    have hsqrt_eq : Real.exp (-((1 / 2) * Real.log (Real.log z))) = 1 / Real.sqrt (Real.log z) := by
      rw [Real.sqrt_eq_rpow, one_div (Real.log z ^ _), ← Real.rpow_neg hlogz.le,
        Real.rpow_def_of_pos hlogz]; congr 1; ring
    calc _ ≤ Real.exp (C₁ - (1 / 2) * Real.log (Real.log z)) :=
          hprod_exp.trans (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hsum z hbig)).1]))
      _ = Real.exp C₁ / Real.sqrt (Real.log z) := by
          rw [sub_eq_add_neg, Real.exp_add, hsqrt_eq]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_left _ _) hsqz.le
  · have hle1 : ∏ p ∈ S, (1 - 1 / (p : ℝ)) ≤ 1 := Finset.prod_le_one₀
      (fun p hp ↦ (one_sub_inv_pos (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).two_le).le)
      fun p _ ↦ by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
    have hsq_le : Real.sqrt (Real.log z) ≤ Real.sqrt (Real.exp 1) := Real.sqrt_le_sqrt <| by
      simpa [Real.log_exp] using Real.log_le_log (by linarith) (not_le.mp hbig).le
    exact (hle1.trans ((one_le_div hsqz).mpr hsq_le)).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) hsqz.le)

/-- Mertens product upper bound for primes `7 ≤ p ≡ 3 (mod 4)` with weight `2/p`:
`∏_{7 ≤ p ≤ z, p ≡ 3 (4)} (1 - 2/p) ≤ C / log z` for all `z ≥ 2`. -/
theorem exists_prod_primes_mod4_three_one_sub_two_div_le :
    ∃ C > 0, ∀ z : ℝ, 2 ≤ z →
      (∏ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p ↦ 7 ≤ p ∧ p % 4 = 3), (1 - 2 / (p : ℝ))) ≤
        C / Real.log z := by
  obtain ⟨C₁, hC₁, hsum⟩ := exists_abs_sum_inv_primes_mod4_sub_half_log_log_le 3 (Or.inr rfl)
  refine ⟨max (Real.exp (2 * C₁ + 2 / 3)) (Real.exp 1), by positivity, fun z hz ↦ ?_⟩
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  set S := (Nat.primesLE ⌊z⌋₊).filter (fun p ↦ 7 ≤ p ∧ p % 4 = 3)
  by_cases hbig : Real.exp (Real.exp 1) ≤ z
  · have hprod_exp : ∏ p ∈ S, (1 - 2 / (p : ℝ)) ≤ Real.exp (-2 * ∑ p ∈ S, (1 / (p : ℝ))) := by
      rw [mul_sum, Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun p hp ↦ (one_sub_two_div_pos (mem_filter.mp hp).2.1).le)
        fun p _ ↦ by
          rw [show -2 * (1 / (p : ℝ)) = -(2 / (p : ℝ)) by ring]
          linarith [Real.add_one_le_exp (-(2 / (p : ℝ)))]
    have hdiff : ∑ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p ↦ p % 4 = 3), (1 / (p : ℝ)) -
        ∑ p ∈ S, (1 / (p : ℝ)) ≤ 1 / 3 := by
      have hpart := (sum_filter_add_sum_filter_not
        ((Nat.primesLE ⌊z⌋₊).filter (fun p ↦ p % 4 = 3)) (fun p ↦ 7 ≤ p) (fun p ↦ 1 / (p : ℝ))).symm
      have hSeq : ((Nat.primesLE ⌊z⌋₊).filter (fun p ↦ p % 4 = 3)).filter (fun p ↦ 7 ≤ p) = S := by
        ext p; simp only [S, mem_filter]; tauto
      have hsmall : ∑ p ∈ ((Nat.primesLE ⌊z⌋₊).filter (fun p ↦ p % 4 = 3)).filter (fun p ↦ ¬ 7 ≤ p),
          (1 / (p : ℝ)) ≤ 1 / 3 := (sum_le_sum_of_subset_of_nonneg (t := {3}) (fun p hp ↦ by
        rcases mem_filter.mp hp with ⟨hp3, hlt7⟩; rcases mem_filter.mp hp3 with ⟨hpL, hm3⟩
        have := (Nat.prime_of_mem_primesLE hpL).two_le; simp [show p = 3 by omega])
        fun _ _ _ ↦ by positivity).trans_eq (by simp)
      rw [hSeq] at hpart; linarith
    calc _ ≤ Real.exp (2 * C₁ + 2 / 3 - Real.log (Real.log z)) :=
          hprod_exp.trans (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hsum z hbig)).1, hdiff]))
      _ = Real.exp (2 * C₁ + 2 / 3) / Real.log z := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log hlogz, ← div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_left _ _) hlogz.le
  · have hle1 : ∏ p ∈ S, (1 - 2 / (p : ℝ)) ≤ 1 := Finset.prod_le_one₀
      (fun p hp ↦ (one_sub_two_div_pos (mem_filter.mp hp).2.1).le)
      fun p _ ↦ by linarith [show (0 : ℝ) ≤ 2 / (p : ℝ) by positivity]
    have hlog_le : Real.log z ≤ Real.exp 1 := by
      simpa [Real.log_exp] using Real.log_le_log (by linarith) (not_le.mp hbig).le
    exact (hle1.trans ((one_le_div hlogz).mpr hlog_le)).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) hlogz.le)

/-- Mertens product lower bound for primes `p ≡ 1 (mod 4)`:
`c √(log z) ≤ ∏_{p ≤ z, p ≡ 1 (4)} (1 + 1/p)` for all `z ≥ 2`. -/
theorem exists_prod_primes_mod4_one_one_add_inv_ge :
    ∃ c > 0, ∀ z : ℝ, 2 ≤ z →
      c * Real.sqrt (Real.log z) ≤
        ∏ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p ↦ p % 4 = 1), (1 + 1 / (p : ℝ)) := by
  obtain ⟨C₁, hC₁, hsum⟩ := exists_abs_sum_inv_primes_mod4_sub_half_log_log_le 1 (Or.inl rfl)
  refine ⟨min (Real.exp (-C₁ - 1)) (1 / Real.sqrt (Real.exp 1)), by positivity, fun z hz ↦ ?_⟩
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  set S := (Nat.primesLE ⌊z⌋₊).filter (fun p ↦ p % 4 = 1)
  by_cases hbig : Real.exp (Real.exp 1) ≤ z
  · have hexp_le : Real.exp (∑ p ∈ S, (1 / (p : ℝ) - 1 / (p : ℝ) ^ 2)) ≤
        ∏ p ∈ S, (1 + 1 / (p : ℝ)) := by
      rw [Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun p _ ↦ ?_
      set t : ℝ := 1 / (p : ℝ)
      have ht : 0 ≤ t := by positivity
      have h1t : 0 < 1 + t := by linarith
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t); rw [Real.log_inv] at hlog
      have hq : 1 - (1 + t)⁻¹ - (t - t ^ 2) = t ^ 3 / (1 + t) := by field_simp [h1t.ne']; ring
      have hexp := Real.exp_le_exp.mpr
        (by linarith [show 0 ≤ t ^ 3 / (1 + t) by positivity] : t - t ^ 2 ≤ Real.log (1 + t))
      rw [Real.exp_log h1t] at hexp; simpa only [t, one_div_pow] using hexp
    have hsq_sum : ∑ p ∈ S, (1 / (p : ℝ) ^ 2) ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (fun p hp ↦ mem_Ioc.mpr
        ⟨(Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).one_lt,
          Nat.le_of_mem_primesLE (mem_filter.mp hp).1⟩)
        fun _ _ _ ↦ by positivity).trans ((sum_Ioc_inv_sq_le le_rfl).trans (by norm_num))
    have hsqrt_eq : Real.exp ((1 / 2) * Real.log (Real.log z)) = Real.sqrt (Real.log z) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hlogz]; congr 1; ring
    calc _ ≤ Real.exp (-C₁ - 1) * Real.sqrt (Real.log z) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)
      _ = Real.exp (-C₁ - 1 + (1 / 2) * Real.log (Real.log z)) := by rw [Real.exp_add, hsqrt_eq]
      _ ≤ Real.exp (∑ p ∈ S, (1 / (p : ℝ) - 1 / (p : ℝ) ^ 2)) := by
          rw [sum_sub_distrib]
          exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hsum z hbig)).1, hsq_sum])
      _ ≤ _ := hexp_le
  · have hsq_le : Real.sqrt (Real.log z) ≤ Real.sqrt (Real.exp 1) := Real.sqrt_le_sqrt <| by
      simpa [Real.log_exp] using Real.log_le_log (by linarith) (not_le.mp hbig).le
    calc _ ≤ (1 / Real.sqrt (Real.exp 1)) * Real.sqrt (Real.log z) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
      _ ≤ (1 / Real.sqrt (Real.exp 1)) * Real.sqrt (Real.exp 1) :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = 1 := by field_simp [(Real.sqrt_pos.mpr (Real.exp_pos 1)).ne']
      _ ≤ _ := Finset.one_le_prod₀ fun p _ ↦ by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]

private lemma exists_sum_inv_primes_mod4_three_Ico_le :
    ∃ C > 0, ∀ ⦃w z : ℝ⦄, 2 ≤ w → w ≤ z →
      ∑ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ p % 4 = 3 ∧ w ≤ (p : ℝ)), (1 / (p : ℝ)) ≤
        (1 / 2) * Real.log (Real.log z / Real.log w) + C := by
  obtain ⟨C₁, hC₁, hsum⟩ := exists_abs_sum_inv_primes_mod4_sub_half_log_log_le 3 (Or.inr rfl)
  set E₀ : ℝ := Real.exp (Real.exp 1)
  refine ⟨2 * C₁ + 1 / 2, by positivity, fun w z hw hwz ↦ ?_⟩
  have hlogw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hrat : 1 ≤ Real.log z / Real.log w :=
    (one_le_div hlogw).mpr (Real.log_le_log (by linarith) hwz)
  by_cases hEw : E₀ ≤ w
  · have hfl_sub : (Nat.primesLE ⌊w⌋₊).filter (fun p : ℕ ↦ p % 4 = 3) ⊆
        (Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ p % 4 = 3) :=
      filter_subset_filter _ (Nat.primesLE_mono (Nat.floor_mono hwz))
    have hsub : (Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ p % 4 = 3 ∧ w ≤ (p : ℝ)) ⊆
        insert ⌊w⌋₊ (((Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ p % 4 = 3)) \
          ((Nat.primesLE ⌊w⌋₊).filter (fun p : ℕ ↦ p % 4 = 3))) := fun p hp ↦ by
      rcases mem_filter.mp hp with ⟨hpz, hp3, hwp⟩
      rw [mem_insert, Finset.mem_sdiff, mem_filter, mem_filter]
      by_cases hpw : p ≤ ⌊w⌋₊
      · left; have := Nat.floor_le_of_le hwp; omega
      · exact Or.inr ⟨⟨hpz, hp3⟩, fun h ↦ hpw (Nat.le_of_mem_primesLE h.1)⟩
    have hnot : ⌊w⌋₊ ∉ ((Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ p % 4 = 3)) \
        ((Nat.primesLE ⌊w⌋₊).filter (fun p : ℕ ↦ p % 4 = 3)) := fun hm ↦ by
      rcases Finset.mem_sdiff.mp hm with ⟨hL, hR⟩; rcases mem_filter.mp hL with ⟨hpz, hp3⟩
      exact hR (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨le_rfl, Nat.prime_of_mem_primesLE hpz⟩, hp3⟩)
    have hle := (sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ ↦ 1 / (p : ℝ)) hsub
      fun _ _ _ ↦ by positivity).trans_eq (by rw [sum_insert hnot, sum_sdiff_eq_sub hfl_sub])
    have hinv : 1 / (⌊w⌋₊ : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by exact_mod_cast Nat.le_floor hw)
    rw [Real.log_div hlogz.ne' hlogw.ne']
    linarith [(abs_le.mp (hsum z (hEw.trans hwz))).2, (abs_le.mp (hsum w hEw)).1]
  · by_cases hEz : E₀ ≤ z
    · have h1 : ∑ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ p % 4 = 3 ∧ w ≤ (p : ℝ)),
          (1 / (p : ℝ)) ≤
          ∑ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ p % 4 = 3), (1 / (p : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg
          (fun p hp ↦ by rcases mem_filter.mp hp with ⟨a, b, _⟩; exact mem_filter.mpr ⟨a, b⟩)
          (fun _ _ _ ↦ by positivity)
      have hllw : Real.log (Real.log w) ≤ 1 := by
        have h1w : Real.log w ≤ Real.exp 1 := by
          simpa [E₀, Real.log_exp] using Real.log_le_log (by linarith) (not_le.mp hEw).le
        have h2w := Real.log_le_log hlogw h1w
        rwa [Real.log_exp] at h2w
      rw [Real.log_div hlogz.ne' hlogw.ne']; linarith [(abs_le.mp (hsum z hEz)).2]
    · have h1 : ∑ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ p % 4 = 3 ∧ w ≤ (p : ℝ)),
          (1 / (p : ℝ)) ≤
          ∑ p ∈ (Nat.primesLE ⌊E₀⌋₊).filter (fun p : ℕ ↦ p % 4 = 3), (1 / (p : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg (fun p hp ↦ by
          rcases mem_filter.mp hp with ⟨hpz, hp3, _⟩
          exact mem_filter.mpr ⟨Nat.primesLE_mono (Nat.floor_mono (not_le.mp hEz).le) hpz, hp3⟩)
          (fun _ _ _ ↦ by positivity)
      have hE := (abs_le.mp (hsum E₀ le_rfl)).2; simp only [E₀, Real.log_exp] at hE
      linarith [Real.log_nonneg hrat]

private lemma sum_filter_primeFactors_mod4_three {P : ℕ} {C₀ w z : ℝ}
    (hP : ∀ p ∈ P.primeFactors, p % 4 = 3)
    (hsum : ∑ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ p % 4 = 3 ∧ w ≤ (p : ℝ)), (1 / (p : ℝ)) ≤
      (1 / 2) * Real.log (Real.log z / Real.log w) + C₀) :
    let S := P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z)
    (∑ p ∈ S, (1 / (p : ℝ)) ≤ (1 / 2) * Real.log (Real.log z / Real.log w) + C₀) ∧
    (∑ p ∈ S, (1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 1) := by
  intro S; constructor
  · refine (sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun _ _ _ ↦ by positivity).trans hsum
    rcases mem_filter.mp hp with ⟨hpP, hwp, hpz⟩
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨Nat.le_floor hpz.le, Nat.prime_of_mem_primeFactors hpP⟩, hP p hpP, hwp⟩
  · refine (sum_le_sum_of_subset_of_nonneg (t := Ioc 1 ⌊z⌋₊) (fun p hp ↦ ?_)
      fun k hk _ ↦ ?_).trans ((sum_Ioc_inv_mul_pred_le (M := ⌊z⌋₊) le_rfl).trans (by norm_num))
    · rcases mem_filter.mp hp with ⟨hpP, _, hpz⟩
      exact mem_Ioc.mpr ⟨(Nat.prime_of_mem_primeFactors hpP).one_lt, Nat.le_floor hpz.le⟩
    · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
        have := (mem_Ioc.mp hk).1; exact_mod_cast (by omega : 2 ≤ k)
      have : 0 ≤ (k : ℝ) - 1 := by linarith
      positivity

/-- Uniform one-sided sieve dimension `κ = 1/2` for `g(d) = 1 / d` on any modulus `P` supported
solely on primes `p ≡ 3 (mod 4)`. -/
theorem exists_isOneSidedSieveDimension_inv_mod4_three :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ P : ℕ, (∀ p ∈ P.primeFactors, p % 4 = 3) →
      IsOneSidedSieveDimension P (fun d ↦ 1 / (d : ℝ)) (1 / 2) K := by
  obtain ⟨C₀, hC₀, hsum⟩ := exists_sum_inv_primes_mod4_three_Ico_le
  refine ⟨Real.exp (C₀ + 1), Real.one_le_exp (by linarith), fun P hP ↦ ?_⟩
  refine ⟨by norm_num, Real.one_le_exp (by linarith),
    ⟨by simp, fun _ _ _ _ _ ↦ by push_cast; ring⟩, fun p hp ↦ ?_, fun w z hw hwz ↦ ?_⟩
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩
  · set S := P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z)
    obtain ⟨hsum1, hsum2⟩ := sum_filter_primeFactors_mod4_three hP (hsum hw hwz)
    have hprod_exp : ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≤
        Real.exp (∑ p ∈ S, (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))) := by
      rw [Real.exp_sum]
      refine Finset.prod_le_prod₀
        (fun p hp ↦ inv_nonneg.mpr (one_sub_inv_pos
          (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le).le) fun p hp ↦ ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
        by exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
      have hEq : (1 - 1 / (p : ℝ))⁻¹ = 1 + (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]; ring
      rw [hEq]; linarith [Real.add_one_le_exp (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))]
    have hrat_pos : 0 < Real.log z / Real.log w :=
      _root_.div_pos (Real.log_pos (by linarith)) (Real.log_pos (by linarith))
    calc _ ≤ Real.exp ((C₀ + 1) + (1 / 2) * Real.log (Real.log z / Real.log w)) :=
          hprod_exp.trans (by rw [sum_add_distrib]; exact Real.exp_le_exp.mpr (by linarith))
      _ = Real.exp (C₀ + 1) * (Real.log z / Real.log w) ^ (1 / 2 : ℝ) := by
          rw [Real.exp_add, Real.rpow_def_of_pos hrat_pos, mul_comm (1 / 2 : ℝ)]

/-- Uniform one-sided sieve dimension `κ = 1` for any divisor-multiplicative density
`0 ≤ g(p) ≤ 2/p` on any modulus `P` supported solely on primes `7 ≤ p ≡ 3 (mod 4)`. -/
theorem exists_isOneSidedSieveDimension_two_div_mod4_three :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (P : ℕ) (g : ℕ → ℝ),
      (∀ p ∈ P.primeFactors, 7 ≤ p ∧ p % 4 = 3) →
      IsMultiplicativeOnDivisors P g →
      (∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p ≤ 2 / (p : ℝ)) →
      IsOneSidedSieveDimension P g 1 K := by
  obtain ⟨C₀, hC₀, hsum⟩ := exists_sum_inv_primes_mod4_three_Ico_le
  refine ⟨Real.exp (2 * C₀ + 8), Real.one_le_exp (by linarith), fun P g hP hmult hg ↦ ?_⟩
  refine ⟨zero_lt_one, Real.one_le_exp (by linarith), hmult, fun p hp ↦ ?_, fun w z hw hwz ↦ ?_⟩
  · exact ⟨(hg p hp).1, by linarith [(hg p hp).2, one_sub_two_div_pos (hP p hp).1]⟩
  · set S := P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z)
    obtain ⟨hsum1, hsum2⟩ := sum_filter_primeFactors_mod4_three
      (fun p hp ↦ (hP p hp).2) (hsum hw hwz)
    have hprod_exp : ∏ p ∈ S, (1 - g p)⁻¹ ≤
        Real.exp (∑ p ∈ S, (2 * (1 / (p : ℝ)) + 8 * (1 / ((p : ℝ) * ((p : ℝ) - 1))))) := by
      rw [Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun p hp ↦ inv_nonneg.mpr
        (by linarith [(hg p (mem_filter.mp hp).1).2,
          one_sub_two_div_pos (hP p (mem_filter.mp hp).1).1]))
        fun p hp ↦ ?_
      have hpP := (mem_filter.mp hp).1
      have hp7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hpP).1
      have hmono : (1 - g p)⁻¹ ≤ (1 - 2 / (p : ℝ))⁻¹ :=
        inv_anti₀ (one_sub_two_div_pos (hP p hpP).1) (by linarith [(hg p hpP).2])
      have hinv : (1 - 2 / (p : ℝ))⁻¹ = 1 + 2 / ((p : ℝ) - 2) := by
        field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]; ring
      have hdecomp : 2 / ((p : ℝ) - 2) ≤
          2 * (1 / (p : ℝ)) + 8 * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        have hsub : 2 / ((p : ℝ) - 2) - 2 * (1 / (p : ℝ)) = 4 / ((p : ℝ) * ((p : ℝ) - 2)) := by
          field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]; ring
        have h48 : 4 / ((p : ℝ) * ((p : ℝ) - 2)) ≤ 8 * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
          rw [mul_one_div, div_le_div_iff₀ (by nlinarith) (by nlinarith)]; nlinarith
        linarith
      have hstep : (1 - 2 / (p : ℝ))⁻¹ ≤ Real.exp (2 / ((p : ℝ) - 2)) := by
        rw [hinv]; linarith [Real.add_one_le_exp (2 / ((p : ℝ) - 2))]
      exact hmono.trans (hstep.trans (Real.exp_le_exp.mpr hdecomp))
    have hrat_pos : 0 < Real.log z / Real.log w :=
      _root_.div_pos (Real.log_pos (by linarith)) (Real.log_pos (by linarith))
    calc _ ≤ Real.exp ((2 * C₀ + 8) + Real.log (Real.log z / Real.log w)) :=
          hprod_exp.trans (by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]; exact Real.exp_le_exp.mpr (by linarith))
      _ = Real.exp (2 * C₀ + 8) * (Real.log z / Real.log w) ^ (1 : ℝ) := by
          rw [Real.exp_add, Real.exp_log hrat_pos, Real.rpow_one]

end MertensMod4

/-! ### Section 2: Landau Two-Sided Counting Bounds and Relative Density Bridges -/

section LandauBounds

private lemma exists_mul_sq_of_isSumTwoSq {n : ℕ} (hn : 1 ≤ n) (h : IsSumTwoSq n) :
    ∃ m u : ℕ, 1 ≤ m ∧ 1 ≤ u ∧ n = m * u ^ 2 ∧
      (∀ p ∈ m.primeFactors, p % 4 ≠ 3) ∧ (∀ p ∈ u.primeFactors, p % 4 = 3) := by
  set m := ∏ p ∈ n.primeFactors with p % 4 ≠ 3, p ^ n.factorization p
  set u := ∏ p ∈ n.primeFactors with p % 4 = 3, p ^ (n.factorization p / 2)
  have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun p hp ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero
  have hu_pos : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun p hp ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero
  have hu_sq : u ^ 2 = ∏ p ∈ n.primeFactors with p % 4 = 3, p ^ n.factorization p := by
    rw [← Finset.prod_pow]; refine prod_congr rfl fun p hp ↦ ?_
    rw [← pow_mul]
    rcases isSumTwoSq_iff_factorization.mp h p (mem_filter.mp hp).1 (mem_filter.mp hp).2 with
      ⟨k, hk⟩
    congr 1; omega
  have hmul : m * u ^ 2 = n := by
    rw [hu_sq, mul_comm, prod_filter_mul_prod_filter_not n.primeFactors (fun p ↦ p % 4 = 3),
      ← Nat.support_factorization n]; exact Nat.prod_factorization_pow_eq_self (by omega)
  have hpdvd_prod : ∀ {p : ℕ} {S : Finset ℕ} {f : ℕ → ℕ}, p.Prime → p ∣ ∏ q ∈ S, f q →
      ∃ q ∈ S, p ∣ f q := by
    intro p S f hp hdiv
    induction S using Finset.cons_induction with
    | empty => exact absurd (Nat.eq_one_of_dvd_one (by simpa using hdiv)) hp.ne_one
    | cons a s has ih =>
      rw [prod_cons] at hdiv
      rcases hp.dvd_mul.mp hdiv with ha | hs
      · exact ⟨a, mem_cons_self a s, ha⟩
      · rcases ih hs with ⟨q, hq, hqdiv⟩; exact ⟨q, mem_cons_of_mem hq, hqdiv⟩
  refine ⟨m, u, hm_pos, hu_pos, hmul.symm, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hpr := Nat.prime_of_mem_primeFactors hp
    obtain ⟨q, hq, hpd⟩ := hpdvd_prod hpr (Nat.dvd_of_mem_primeFactors hp)
    exact ((Nat.prime_dvd_prime_iff_eq hpr
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)).mp (hpr.dvd_of_dvd_pow hpd)) ▸
      (mem_filter.mp hq).2
  · have hpr := Nat.prime_of_mem_primeFactors hp
    obtain ⟨q, hq, hpd⟩ := hpdvd_prod hpr (Nat.dvd_of_mem_primeFactors hp)
    exact ((Nat.prime_dvd_prime_iff_eq hpr
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)).mp (hpr.dvd_of_dvd_pow hpd)) ▸
      (mem_filter.mp hq).2

private lemma exists_card_no_prime_mod4_three_le :
    ∃ C > 0, ∀ Y : ℝ, 2 ≤ Y →
      (((Icc 1 ⌊Y⌋₊).filter (fun a ↦ ∀ p ∈ a.primeFactors, p % 4 ≠ 3)).card : ℝ) ≤
        C * Y / Real.sqrt (Real.log Y) := by
  obtain ⟨K, hK1, hdimK⟩ := exists_isOneSidedSieveDimension_inv_mod4_three
  obtain ⟨Cp, hCp, hprod⟩ := exists_prod_primes_mod4_three_one_sub_inv_le
  set M₀ : ℝ := (1 + Real.exp (-3 / 2) * K ^ 10) * Cp * Real.sqrt 24 + 1
  set C : ℝ := max M₀ (Real.sqrt (Real.log ((4 : ℝ) ^ 12)))
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun Y hY ↦ ?_⟩
  have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hsqlogY : 0 < Real.sqrt (Real.log Y) := Real.sqrt_pos.mpr hlogY
  by_cases hbig : (4 : ℝ) ^ 12 ≤ Y
  · set z : ℝ := Y ^ (1 / 12 : ℝ); set D : ℝ := z ^ (6 : ℝ)
    have hz4 : 4 ≤ z := by
      have := Real.rpow_le_rpow (by positivity) hbig (by norm_num : (0 : ℝ) ≤ 1 / 12)
      rwa [← Real.rpow_natCast (4 : ℝ) 12, ← Real.rpow_mul (by norm_num),
        show ((12 : ℕ) : ℝ) * (1 / 12) = 1 by norm_num, Real.rpow_one] at this
    have hD_eq : D = Real.sqrt Y := by
      simp only [D, z, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ Y)]
      congr 1; norm_num
    set S := (Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ p % 4 = 3 ∧ (p : ℝ) < z)
    have hSpr : ∀ p ∈ S, p.Prime := fun p hp ↦ Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
    set P : ℕ := ∏ p ∈ S, p
    have hPsq : Squarefree P := prod_primes_squarefree hSpr
    have hPpf : P.primeFactors = S := Nat.primeFactors_prod hSpr
    have hP3 : ∀ p ∈ P.primeFactors, p % 4 = 3 := fun p hp ↦ (mem_filter.mp (hPpf ▸ hp)).2.1
    have hsieve := Finset.siftedSum_Icc_le_betaSieve_upper (a := fun _ ↦ (1 : ℝ))
      (g := fun d ↦ 1 / (d : ℝ)) (N := ⌊Y⌋₊) (X := Y) (κ := 1 / 2) (K := K) (z := z) (s := 6)
      (D := D) hPsq (fun _ _ ↦ zero_le_one) (by linarith) (hdimK P hP3) (by linarith)
      (fun p hp ↦ (mem_filter.mp (hPpf ▸ hp)).2.2) (by norm_num) rfl
    have hcard_le : (((Icc 1 ⌊Y⌋₊).filter (fun a ↦ ∀ p ∈ a.primeFactors, p % 4 ≠ 3)).card : ℝ) ≤
        (Icc 1 ⌊Y⌋₊).siftedSum (fun _ ↦ (1 : ℝ)) (Nat.gcd · P) := by
      rw [Finset.siftedSum_one]; exact_mod_cast card_le_card fun a ha ↦ by
        rcases mem_filter.mp ha with ⟨hI, hno3⟩
        exact mem_filter.mpr ⟨hI, Nat.coprime_of_dvd fun p hp hpa hpP ↦
          hno3 p (Nat.mem_primeFactors.mpr ⟨hp, hpa, by have := (mem_Icc.mp hI).1; omega⟩)
            (hP3 p (Nat.mem_primeFactors.mpr ⟨hp, hpP, hPsq.ne_zero⟩))⟩
    have hrem_le : ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D),
        |(∑ n ∈ Icc 1 ⌊Y⌋₊ with d ∣ n, (1 : ℝ)) - 1 / (d : ℝ) * Y| ≤ Real.sqrt Y := by
      have hterm : ∀ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D),
          |(∑ n ∈ Icc 1 ⌊Y⌋₊ with d ∣ n, (1 : ℝ)) - 1 / (d : ℝ) * Y| ≤ 1 := fun d hd ↦ by
        have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
        have hdp : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        rw [sum_const, nsmul_eq_mul, mul_one, card_Icc_dvd ⌊Y⌋₊ d hd1, one_div_mul_eq_div]
        have hlo : ((⌊Y⌋₊ / d : ℕ) : ℝ) ≤ Y / (d : ℝ) := (le_div_iff₀ hdp).mpr <|
          (by exact_mod_cast Nat.div_mul_le_self ⌊Y⌋₊ d :
            ((⌊Y⌋₊ / d : ℕ) : ℝ) * (d : ℝ) ≤ (⌊Y⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
        have hhi : Y / (d : ℝ) ≤ ((⌊Y⌋₊ / d : ℕ) : ℝ) + 1 := (div_le_iff₀ hdp).mpr <| by
          have h1 : (⌊Y⌋₊ : ℝ) + 1 ≤ (((⌊Y⌋₊ / d + 1) * d : ℕ) : ℝ) := by
            exact_mod_cast (by rw [add_mul, one_mul, mul_comm]; exact Nat.lt_mul_div_succ ⌊Y⌋₊ hd1)
          push_cast at h1; linarith [Nat.lt_floor_add_one Y]
        rw [abs_le]; constructor <;> linarith
      calc _ ≤ ∑ _d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D), (1 : ℝ) := sum_le_sum hterm
        _ ≤ ((Icc 1 ⌊D⌋₊).card : ℝ) := by
            rw [sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast card_le_card fun d hd ↦ mem_Icc.mpr
              ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1, Nat.le_floor (mem_filter.mp hd).2⟩
        _ ≤ D := by rw [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.floor_le (by positivity)
        _ = Real.sqrt Y := hD_eq
    have hsq_le : Real.sqrt Y ≤ Y / Real.sqrt (Real.log Y) := (le_div_iff₀ hsqlogY).mpr <| by
      have h1 : Real.sqrt (Real.log Y) ≤ Real.sqrt Y :=
        Real.sqrt_le_sqrt (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Y)])
      exact (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg Y)).trans_eq
        (Real.mul_self_sqrt (by linarith))
    have hQsub : (Nat.primesLE ⌊z / 2⌋₊).filter (fun p : ℕ ↦ p % 4 = 3) ⊆ P.primeFactors := by
      rw [hPpf]; intro p hp; rcases mem_filter.mp hp with ⟨hpL, hp3⟩
      have hpz2 : (p : ℝ) ≤ z / 2 := (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hpL)).trans
        (Nat.floor_le (by linarith))
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
        ⟨Nat.le_floor (by linarith), Nat.prime_of_mem_primesLE hpL⟩, hp3, by linarith⟩
    have hprod_le : ∏ p ∈ P.primeFactors, (1 - 1 / (p : ℝ)) ≤
        Cp * Real.sqrt 24 / Real.sqrt (Real.log Y) := by
      have hdrop : ∏ p ∈ P.primeFactors, (1 - 1 / (p : ℝ)) ≤
          ∏ p ∈ (Nat.primesLE ⌊z / 2⌋₊).filter (fun p : ℕ ↦ p % 4 = 3), (1 - 1 / (p : ℝ)) := by
        rw [← prod_sdiff hQsub]
        exact mul_le_of_le_one_left
          (prod_nonneg fun p hp ↦ (one_sub_inv_pos
            (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).two_le).le)
          (Finset.prod_le_one₀
            (fun p hp ↦ (one_sub_inv_pos
              (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).two_le).le)
            fun p _ ↦ by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity])
      have hlog_z2 : Real.log Y / 24 ≤ Real.log (z / 2) := by
        have h1 := Real.log_le_log (Real.sqrt_pos.mpr (by linarith))
          (by rw [Real.sqrt_le_left (by linarith)]; nlinarith : Real.sqrt z ≤ z / 2)
        rw [Real.log_sqrt (by linarith), show Real.log z = Real.log Y / 12 by
          simp only [z, Real.log_rpow (by linarith : 0 < Y)]; ring] at h1; linarith
      calc _ ≤ Cp / Real.sqrt (Real.log (z / 2)) := hdrop.trans (hprod (z / 2) (by linarith))
        _ ≤ Cp / (Real.sqrt (Real.log Y) / Real.sqrt 24) := div_le_div_of_nonneg_left hCp.le
              (by positivity) (by rw [← Real.sqrt_div hlogY.le]; exact Real.sqrt_le_sqrt hlog_z2)
        _ = Cp * Real.sqrt 24 / Real.sqrt (Real.log Y) := by rw [div_div_eq_mul_div]
    have hmain : Y * (1 + Real.exp (9 * (1 / 2) - 6) * K ^ 10) *
        (∏ p ∈ P.primeFactors, (1 - 1 / (p : ℝ))) ≤
        (1 + Real.exp (-3 / 2) * K ^ 10) * Cp * Real.sqrt 24 * Y / Real.sqrt (Real.log Y) := by
      rw [show (9 : ℝ) * (1 / 2) - 6 = -3 / 2 by norm_num]
      exact (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans_eq (by ring)
    have hM₀ : M₀ * Y / Real.sqrt (Real.log Y) =
        (1 + Real.exp (-3 / 2) * K ^ 10) * Cp * Real.sqrt 24 * Y / Real.sqrt (Real.log Y) +
          Y / Real.sqrt (Real.log Y) := by simp only [M₀]; ring
    exact (by linarith [hcard_le, hsieve, hrem_le, hsq_le, hmain] :
      _ ≤ M₀ * Y / Real.sqrt (Real.log Y)).trans (by gcongr; exact le_max_left _ _)
  · have hcard : (((Icc 1 ⌊Y⌋₊).filter (fun a ↦ ∀ p ∈ a.primeFactors, p % 4 ≠ 3)).card : ℝ) ≤ Y :=
      ((Nat.cast_le.mpr (card_filter_le _ _)).trans_eq (by simp [Nat.card_Icc])).trans
        (Nat.floor_le (by linarith))
    have hsq_le : Real.sqrt (Real.log Y) ≤ Real.sqrt (Real.log ((4 : ℝ) ^ 12)) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by linarith) (not_le.mp hbig).le)
    calc _ ≤ Y := hcard
      _ = Real.sqrt (Real.log Y) * Y / Real.sqrt (Real.log Y) := by field_simp [hsqlogY.ne']
      _ ≤ Real.sqrt (Real.log ((4 : ℝ) ^ 12)) * Y / Real.sqrt (Real.log Y) := by gcongr
      _ ≤ C * Y / Real.sqrt (Real.log Y) := by gcongr; exact le_max_right _ _

/-- **Landau upper bound** for sums of two squares:
there exists `C > 0` such that `B(x) ≤ C x / √(log x)` for all `x ≥ 2`. -/
theorem exists_sumTwoSqCount_le :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x → (sumTwoSqCount x : ℝ) ≤ C * x / Real.sqrt (Real.log x) := by
  obtain ⟨C₀, hC₀, hsift⟩ := exists_card_no_prime_mod4_three_le
  set C : ℝ := max (2 * Real.sqrt 2 * C₀ + 2 * Real.sqrt 2) (Real.sqrt (Real.log 4))
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun x hx ↦ ?_⟩
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hsqx : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr hlogx
  by_cases hx4 : 4 ≤ x
  · set N := ⌊x⌋₊; set M := Nat.sqrt N; set U := ⌊x ^ (1 / 4 : ℝ)⌋₊
    have hcov : (Icc 1 N).filter IsSumTwoSq ⊆
        (Icc 1 M).biUnion fun u ↦ ((Icc 1 ⌊x / (u : ℝ) ^ 2⌋₊).filter
          (fun m ↦ ∀ p ∈ m.primeFactors, p % 4 ≠ 3)).image (fun m ↦ m * u ^ 2) := fun n hn ↦ by
      rcases mem_filter.mp hn with ⟨hI, hsq⟩; rcases mem_Icc.mp hI with ⟨hn1, hnN⟩
      obtain ⟨m, u, hm1, hu1, rfl, hm3, _⟩ := exists_mul_sq_of_isSumTwoSq hn1 hsq
      have huM : u ≤ M := Nat.le_sqrt.mpr <|
        (by rw [sq]; exact Nat.le_mul_of_pos_left _ hm1 : u * u ≤ m * u ^ 2).trans hnN
      have hm_fl : m ≤ ⌊x / (u : ℝ) ^ 2⌋₊ := Nat.le_floor <|
        (le_div_iff₀ (by positivity : (0 : ℝ) < (u : ℝ) ^ 2)).mpr <|
          (by exact_mod_cast hnN : (m : ℝ) * (u : ℝ) ^ 2 ≤ (N : ℝ)).trans
            (Nat.floor_le (by linarith))
      exact mem_biUnion.mpr ⟨u, mem_Icc.mpr ⟨hu1, huM⟩,
        mem_image.mpr ⟨m, mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, hm_fl⟩, hm3⟩, rfl⟩⟩
    have hsum_bd : (sumTwoSqCount x : ℝ) ≤ ∑ u ∈ Icc 1 M,
        (((Icc 1 ⌊x / (u : ℝ) ^ 2⌋₊).filter
          (fun m ↦ ∀ p ∈ m.primeFactors, p % 4 ≠ 3)).card : ℝ) := by
      rw [sumTwoSqCount_def, ← Nat.cast_sum]
      exact Nat.cast_le.mpr ((card_le_card hcov).trans
        (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ Finset.card_image_le)))
    have hU1 : 1 ≤ U := Nat.le_floor <| by
      rw [Nat.cast_one]; exact Real.one_le_rpow (by linarith) (by norm_num)
    have hsplit : Icc 1 M = Icc 1 (min U M) ∪ Ioc U M := by
      ext u; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    rw [hsplit, sum_union (disjoint_left.mpr fun u h1 h2 ↦ by
      rw [mem_Icc] at h1; rw [mem_Ioc] at h2; omega)] at hsum_bd
    have hpart1 : ∑ u ∈ Icc 1 (min U M),
        (((Icc 1 ⌊x / (u : ℝ) ^ 2⌋₊).filter
          (fun m ↦ ∀ p ∈ m.primeFactors, p % 4 ≠ 3)).card : ℝ) ≤
        2 * Real.sqrt 2 * C₀ * x / Real.sqrt (Real.log x) := by
      have hterm : ∀ u ∈ Icc 1 (min U M),
          (((Icc 1 ⌊x / (u : ℝ) ^ 2⌋₊).filter
            (fun m ↦ ∀ p ∈ m.primeFactors, p % 4 ≠ 3)).card : ℝ) ≤
            (Real.sqrt 2 * C₀ * x / Real.sqrt (Real.log x)) * (1 / (u : ℝ) ^ 2) := fun u hu ↦ by
        rcases mem_Icc.mp hu with ⟨hu1, huUM⟩
        have hu_sq : (u : ℝ) ^ 2 ≤ Real.sqrt x := by
          have hle_u : (u : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
            (Nat.cast_le.mpr (huUM.trans (min_le_left _ _))).trans (Nat.floor_le (by positivity))
          have := pow_le_pow_left₀ (Nat.cast_nonneg u) hle_u 2
          rwa [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (by linarith),
            show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at this
        have hY_ge : Real.sqrt x ≤ x / (u : ℝ) ^ 2 := (le_div_iff₀ (by positivity)).mpr <|
          (mul_le_mul_of_nonneg_left hu_sq (Real.sqrt_nonneg x)).trans_eq
            (Real.mul_self_sqrt (by linarith))
        have hY2 : 2 ≤ x / (u : ℝ) ^ 2 :=
          (by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith : (2 : ℝ) ≤ Real.sqrt x).trans
            hY_ge
        have hsq_ge : Real.sqrt (Real.log x) / Real.sqrt 2 ≤
            Real.sqrt (Real.log (x / (u : ℝ) ^ 2)) := by
          have h1 := Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) hY_ge
          rw [Real.log_sqrt (by linarith)] at h1
          rw [← Real.sqrt_div hlogx.le]; exact Real.sqrt_le_sqrt h1
        calc _ ≤ C₀ * (x / (u : ℝ) ^ 2) / Real.sqrt (Real.log (x / (u : ℝ) ^ 2)) := hsift _ hY2
          _ ≤ C₀ * (x / (u : ℝ) ^ 2) / (Real.sqrt (Real.log x) / Real.sqrt 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_ge
          _ = (Real.sqrt 2 * C₀ * x / Real.sqrt (Real.log x)) * (1 / (u : ℝ) ^ 2) := by
              rw [div_div_eq_mul_div]; ring
      have hinv2 : ∑ u ∈ Icc 1 (min U M), (1 / (u : ℝ) ^ 2) ≤ 2 := by
        have h1 : ∑ u ∈ Icc 1 (min U M), (1 / (u : ℝ) ^ 2) ≤
            ∑ u ∈ insert 1 (Ioc 1 (min U M)), (1 / (u : ℝ) ^ 2) :=
          sum_le_sum_of_subset_of_nonneg
            (fun u hu ↦ by rw [mem_Icc] at hu; rw [mem_insert, mem_Ioc]; omega)
            (fun _ _ _ ↦ by positivity)
        rw [sum_insert (by simp), Nat.cast_one, one_pow, div_one] at h1
        have h2 := sum_Ioc_inv_sq_le (U := 1) (M := min U M) le_rfl
        rw [Nat.cast_one, div_one] at h2
        linarith
      exact ((sum_le_sum hterm).trans_eq (mul_sum ..).symm).trans <|
        (mul_le_mul_of_nonneg_left hinv2 (by positivity)).trans_eq (by ring)
    have hpart2 : ∑ u ∈ Ioc U M,
        (((Icc 1 ⌊x / (u : ℝ) ^ 2⌋₊).filter
          (fun m ↦ ∀ p ∈ m.primeFactors, p % 4 ≠ 3)).card : ℝ) ≤
        2 * Real.sqrt 2 * x / Real.sqrt (Real.log x) := by
      have htriv : ∑ u ∈ Ioc U M,
          (((Icc 1 ⌊x / (u : ℝ) ^ 2⌋₊).filter
            (fun m ↦ ∀ p ∈ m.primeFactors, p % 4 ≠ 3)).card : ℝ) ≤ x * (1 / (U : ℝ)) := by
        calc _ ≤ ∑ u ∈ Ioc U M, (x / (u : ℝ) ^ 2) := sum_le_sum fun u _ ↦
              ((Nat.cast_le.mpr (card_filter_le _ _)).trans_eq (by simp [Nat.card_Icc])).trans
                (Nat.floor_le (by positivity))
          _ = x * ∑ u ∈ Ioc U M, (1 / (u : ℝ) ^ 2) := by
              rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
          _ ≤ x * (1 / (U : ℝ)) := mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le hU1) (by linarith)
      have hU_ge : x ^ (1 / 4 : ℝ) / 2 ≤ (U : ℝ) := by
        have : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU1
        linarith [Nat.lt_floor_add_one (x ^ (1 / 4 : ℝ))]
      have hlog_sq : Real.sqrt (Real.log x) ≤ Real.sqrt 2 * x ^ (1 / 4 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < x))
        rw [Real.log_sqrt (by linarith)] at h1
        calc Real.sqrt (Real.log x) ≤ Real.sqrt (2 * Real.sqrt x) := Real.sqrt_le_sqrt (by linarith)
          _ = Real.sqrt 2 * x ^ (1 / 4 : ℝ) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (Real.sqrt x), Real.sqrt_eq_rpow x,
                ← Real.rpow_mul (by linarith)]; norm_num
      have hinvU : 1 / (U : ℝ) ≤ 2 * Real.sqrt 2 / Real.sqrt (Real.log x) :=
        (one_div_le_one_div_of_le (by positivity) hU_ge).trans <| by
          rw [one_div_div, div_le_div_iff₀ (by positivity) hsqx]; nlinarith [hlog_sq]
      exact (htriv.trans (mul_le_mul_of_nonneg_left hinvU (by linarith))).trans_eq (by ring)
    have hadd : (2 * Real.sqrt 2 * C₀ + 2 * Real.sqrt 2) * x / Real.sqrt (Real.log x) =
        2 * Real.sqrt 2 * C₀ * x / Real.sqrt (Real.log x) +
          2 * Real.sqrt 2 * x / Real.sqrt (Real.log x) := by ring
    exact (by linarith : (sumTwoSqCount x : ℝ) ≤ _).trans (by gcongr; exact le_max_left _ _)
  · have htriv : (sumTwoSqCount x : ℝ) ≤ x := by
      rw [sumTwoSqCount_def]
      exact ((Nat.cast_le.mpr (card_filter_le _ _)).trans_eq (by simp [Nat.card_Icc])).trans
        (Nat.floor_le (by linarith))
    have hsq_le : Real.sqrt (Real.log x) ≤ Real.sqrt (Real.log 4) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by linarith) (not_le.mp hx4).le)
    calc _ ≤ x := htriv
      _ = Real.sqrt (Real.log x) * x / Real.sqrt (Real.log x) := by field_simp [hsqx.ne']
      _ ≤ Real.sqrt (Real.log 4) * x / Real.sqrt (Real.log x) := by gcongr
      _ ≤ C * x / Real.sqrt (Real.log x) := by gcongr; exact le_max_right _ _

private lemma exists_sum_inv_sumTwoSq_ge :
    ∃ c > 0, ∀ y : ℝ, 2 ≤ y →
      c * Real.sqrt (Real.log y) ≤ ∑ k ∈ (Icc 1 ⌊y⌋₊).filter IsSumTwoSq, (1 / (k : ℝ)) := by
  obtain ⟨c₁, hc₁, hprod⟩ := exists_prod_primes_mod4_one_one_add_inv_ge
  refine ⟨min (c₁ / (2 * Real.sqrt 10)) (1 / Real.sqrt 70), by positivity, fun y hy ↦ ?_⟩
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  by_cases hbig : Real.exp 70 ≤ y
  · set z : ℝ := y ^ (1 / 10 : ℝ); set α : ℝ := 1 / Real.log z
    have hlogz_eq : Real.log z = Real.log y / 10 := by
      simp only [z, Real.log_rpow (by linarith : 0 < y)]; ring
    have hlogy70 : 70 ≤ Real.log y := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 70) hbig
    have hlogz7 : 7 ≤ Real.log z := by linarith
    have hz2 : 2 ≤ z := by
      have : Real.exp 7 ≤ z := by
        rw [← Real.exp_log (by positivity : 0 < z)]; exact Real.exp_le_exp.mpr hlogz7
      linarith [Real.add_one_le_exp (7 : ℝ)]
    have hα_pos : 0 < α := by positivity
    set P₁ := (Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ p % 4 = 1)
    have hP₁pr : ∀ p ∈ P₁, p.Prime := fun p hp ↦ Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
    set M : ℕ := ∏ p ∈ P₁, p
    have hMsq : Squarefree M := prod_primes_squarefree hP₁pr
    have hMpf : M.primeFactors = P₁ := Nat.primeFactors_prod hP₁pr
    have hexp1 : ∏ p ∈ P₁, (1 + 1 / (p : ℝ)) = ∑ d ∈ M.divisors, (1 / (d : ℝ)) := by
      rw [prod_one_add_eq_sum_divisors hP₁pr]; refine sum_congr rfl fun d hd ↦ ?_
      rw [Finset.prod_div_distrib, prod_const_one, ← Nat.cast_prod,
        Nat.prod_primeFactors_of_squarefree (hMsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))]
    have hexpα : ∏ p ∈ P₁, (1 + (p : ℝ) ^ (α - 1)) = ∑ d ∈ M.divisors, (d : ℝ) ^ (α - 1) := by
      rw [prod_one_add_eq_sum_divisors hP₁pr]; refine sum_congr rfl fun d hd ↦ ?_
      have hprod_d : ∏ p ∈ d.primeFactors, (p : ℝ) = (d : ℝ) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree
          (hMsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))]
      calc ∏ p ∈ d.primeFactors, (p : ℝ) ^ (α - 1)
          = Real.exp (∑ p ∈ d.primeFactors, Real.log (p : ℝ) * (α - 1)) := by
            rw [Real.exp_sum]; exact prod_congr rfl fun p hp ↦ Real.rpow_def_of_pos
              (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) _
        _ = (d : ℝ) ^ (α - 1) := by
            rw [← sum_mul, ← Real.log_prod fun p hp ↦ by
              exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero, hprod_d,
              ← Real.rpow_def_of_pos (by exact_mod_cast Nat.pos_of_mem_divisors hd)]
    have hhead_le : ∑ d ∈ M.divisors.filter (fun d ↦ d ≤ ⌊y⌋₊), (1 / (d : ℝ)) ≤
        ∑ k ∈ (Icc 1 ⌊y⌋₊).filter IsSumTwoSq, (1 / (k : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg (fun d hd ↦ by
        rcases mem_filter.mp hd with ⟨hdM, hdy⟩
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdM, hdy⟩,
          isSumTwoSq_iff_factorization.mpr fun p hp hp3 ↦ ?_⟩
        have hpP₁ : p ∈ P₁ := hMpf ▸ Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
          (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mem_divisors hdM), hMsq.ne_zero⟩
        have := (mem_filter.mp hpP₁).2; omega) fun _ _ _ ↦ by positivity
    have htail_le : ∑ d ∈ M.divisors.filter (fun d ↦ ¬ d ≤ ⌊y⌋₊), (1 / (d : ℝ)) ≤
        Real.exp (-10) * ∏ p ∈ P₁, (1 + (p : ℝ) ^ (α - 1)) := by
      have hyα : y ^ (-α) = Real.exp (-10) := by
        rw [Real.rpow_def_of_pos (by linarith)]; congr 1
        simp only [α]; field_simp [show Real.log z ≠ 0 by linarith]; linarith
      rw [hexpα, ← hyα, mul_sum]
      refine (sum_le_sum fun d hd ↦ ?_).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity)
      have hdy : y < (d : ℝ) := by
        have h1 : (⌊y⌋₊ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast not_le.mp (mem_filter.mp hd).2
        linarith [Nat.lt_floor_add_one y]
      have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
      have h2 : 1 ≤ (d : ℝ) ^ α * y ^ (-α) := by
        have := Real.one_le_rpow ((one_le_div (by linarith)).mpr hdy.le) hα_pos.le
        rwa [Real.div_rpow hdpos.le (by linarith), div_eq_mul_inv,
          ← Real.rpow_neg (by linarith : 0 ≤ y)] at this
      exact (div_le_div_of_nonneg_right h2 hdpos.le).trans_eq
        (by rw [Real.rpow_sub hdpos, Real.rpow_one]; ring)
    have hratio_le : ∏ p ∈ P₁, (1 + (p : ℝ) ^ (α - 1)) ≤
        Real.exp 6 * ∏ p ∈ P₁, (1 + 1 / (p : ℝ)) := by
      have hprod_div : ∏ p ∈ P₁, ((1 + (p : ℝ) ^ (α - 1)) / (1 + 1 / (p : ℝ))) ≤ Real.exp 6 := by
        have hle_exp : ∏ p ∈ P₁, ((1 + (p : ℝ) ^ (α - 1)) / (1 + 1 / (p : ℝ))) ≤
            Real.exp (3 * α * ∑ p ∈ P₁, Real.log (p : ℝ) / (p : ℝ)) := by
          rw [mul_sum, Real.exp_sum]
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hP₁pr p hp).pos
          have hpz : (p : ℝ) ≤ z := (Nat.cast_le.mpr
            (Nat.le_of_mem_primesLE (mem_filter.mp hp).1)).trans (Nat.floor_le (by linarith))
          have hu_le : α * Real.log (p : ℝ) ≤ 1 := by
            simp only [α, one_div_mul_eq_div]
            exact (div_le_one (by linarith)).mpr (Real.log_le_log hp_pos hpz)
          have hexp_u : Real.exp (α * Real.log (p : ℝ)) - 1 ≤ 3 * α * Real.log (p : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(α * Real.log (p : ℝ))))
              (Real.exp_pos (α * Real.log (p : ℝ))).le
            rw [add_mul, one_mul, neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
            have h2 : Real.exp (α * Real.log (p : ℝ)) ≤ 3 :=
              (Real.exp_le_exp.mpr hu_le).trans Real.exp_one_lt_three.le
            have hnn : 0 ≤ α * Real.log (p : ℝ) := mul_nonneg hα_pos.le (Real.log_natCast_nonneg p)
            nlinarith
          have hpα : (p : ℝ) ^ α = Real.exp (α * Real.log (p : ℝ)) := by
            rw [Real.rpow_def_of_pos hp_pos, mul_comm]
          have hsub : (1 + (p : ℝ) ^ (α - 1)) / (1 + 1 / (p : ℝ)) - 1 ≤
              3 * α * (Real.log (p : ℝ) / (p : ℝ)) := by
            have hden : 0 < 1 + 1 / (p : ℝ) := by positivity
            rw [Real.rpow_sub hp_pos, Real.rpow_one,
              show (1 + (p : ℝ) ^ α / (p : ℝ)) / (1 + 1 / (p : ℝ)) - 1 =
                ((p : ℝ) ^ α - 1) / ((p : ℝ) + 1) by
                  field_simp [hp_pos.ne', hden.ne', (by linarith : (p : ℝ) + 1 ≠ 0)]; ring]
            have hnum_nn : 0 ≤ (p : ℝ) ^ α - 1 := by
              rw [hpα]; linarith [Real.add_one_le_exp (α * Real.log (p : ℝ))]
            exact ((div_le_div_of_nonneg_left hnum_nn hp_pos (by linarith)).trans
              (div_le_div_of_nonneg_right (hpα ▸ hexp_u) hp_pos.le)).trans_eq (by ring)
          linarith [Real.add_one_le_exp (3 * α * (Real.log (p : ℝ) / (p : ℝ)))]
        have hmert : ∑ p ∈ P₁, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log z + 7 :=
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦
            div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)).trans
            (by linarith [(abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le hz2)).2])
        have h6 : 3 * α * (Real.log z + 7) ≤ 6 := by
          simp only [α]
          rw [show 3 * (1 / Real.log z) * (Real.log z + 7) = 3 + 21 / Real.log z by
            field_simp [show Real.log z ≠ 0 by linarith]; ring]
          linarith [(div_le_iff₀ (by linarith)).mpr (by linarith : (21 : ℝ) ≤ 3 * Real.log z)]
        exact hle_exp.trans (Real.exp_le_exp.mpr
          ((mul_le_mul_of_nonneg_left hmert (by positivity)).trans h6))
      rw [Finset.prod_div_distrib] at hprod_div
      exact (div_le_iff₀ (prod_pos fun _ _ ↦ by positivity)).mp hprod_div
    have hexp_half : Real.exp (-10) * Real.exp 6 ≤ 1 / 2 := by
      rw [← Real.exp_add, show (-10 : ℝ) + 6 = -4 by norm_num, Real.exp_neg]
      have h5 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
      exact (inv_anti₀ (by norm_num) h5).trans (by norm_num)
    have hhalf_prod : (1 / 2 : ℝ) * ∏ p ∈ P₁, (1 + 1 / (p : ℝ)) ≤
        ∑ k ∈ (Icc 1 ⌊y⌋₊).filter IsSumTwoSq, (1 / (k : ℝ)) := by
      have htail2 : ∑ d ∈ M.divisors.filter (fun d ↦ ¬ d ≤ ⌊y⌋₊), (1 / (d : ℝ)) ≤
          (1 / 2) * ∏ p ∈ P₁, (1 + 1 / (p : ℝ)) :=
        (htail_le.trans (mul_le_mul_of_nonneg_left hratio_le (Real.exp_pos _).le)).trans <| by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hexp_half (prod_nonneg fun _ _ ↦ by positivity)
      linarith [hexp1, sum_filter_add_sum_filter_not M.divisors (· ≤ ⌊y⌋₊) (fun d ↦ 1 / (d : ℝ)),
        hhead_le, htail2]
    calc _ ≤ (c₁ / (2 * Real.sqrt 10)) * Real.sqrt (Real.log y) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)
      _ = (1 / 2) * (c₁ * Real.sqrt (Real.log z)) := by rw [hlogz_eq, Real.sqrt_div hlogy.le]; ring
      _ ≤ (1 / 2) * ∏ p ∈ P₁, (1 + 1 / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left (hprod z hz2) (by norm_num)
      _ ≤ _ := hhalf_prod
  · have hsum1 : (1 : ℝ) ≤ ∑ k ∈ (Icc 1 ⌊y⌋₊).filter IsSumTwoSq, (1 / (k : ℝ)) := by
      have h1mem : 1 ∈ (Icc 1 ⌊y⌋₊).filter IsSumTwoSq :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by norm_num; linarith)⟩, isSumTwoSq_one⟩
      simpa using single_le_sum (f := fun k : ℕ ↦ 1 / (k : ℝ)) (fun _ _ ↦ by positivity) h1mem
    have hlog_le : Real.log y ≤ 70 := by
      simpa [Real.log_exp] using Real.log_le_log (by linarith) (not_le.mp hbig).le
    calc _ ≤ (1 / Real.sqrt 70) * Real.sqrt (Real.log y) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
      _ ≤ (1 / Real.sqrt 70) * Real.sqrt 70 :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog_le) (by positivity)
      _ = 1 := by field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 70)).ne']
      _ ≤ _ := hsum1

/-- **Landau lower bound** for sums of two squares:
there exists `c > 0` such that `c x / √(log x) ≤ B(x)` for all `x ≥ 2`. -/
theorem exists_sumTwoSqCount_ge :
    ∃ c > 0, ∀ x : ℝ, 2 ≤ x → c * x / Real.sqrt (Real.log x) ≤ (sumTwoSqCount x : ℝ) := by
  obtain ⟨Csw, hCsw, hSW⟩ := Chebyshev.exists_siegel_walfisz_thetaIntMod 1 1 zero_lt_one
  obtain ⟨cr, hcr, hrankin⟩ := exists_sum_inv_sumTwoSq_ge
  set X₀ : ℝ := max (Real.exp (max 12 (12 * Csw))) ((48 : ℝ) ^ 12)
  have hX₀pos : 0 < X₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨min (cr / (4 * Real.sqrt 3)) (Real.sqrt (Real.log 2) / X₀), by positivity, fun x hx ↦ ?_⟩
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hsqx : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr hlogx
  by_cases hbig : X₀ ≤ x
  · have hlogx_ge : max 12 (12 * Csw) ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((le_max_left _ _).trans hbig)
    have hx48 : (48 : ℝ) ≤ x ^ (1 / 12 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hbig)
        (by norm_num : (0 : ℝ) ≤ 1 / 12)
      rwa [← Real.rpow_natCast (48 : ℝ) 12, ← Real.rpow_mul (by norm_num),
        show ((12 : ℕ) : ℝ) * (1 / 12) = 1 by norm_num, Real.rpow_one] at this
    set Kset := (Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊).filter IsSumTwoSq
    let Pset : ℕ → Finset ℕ := fun k ↦
      (Ioc ⌊Real.sqrt x⌋₊ ⌊x / (k : ℝ)⌋₊).filter (fun p ↦ p.Prime ∧ p % 4 = 1)
    have hcard_ge : ∑ k ∈ Kset, ((Pset k).card : ℝ) ≤ (sumTwoSqCount x : ℝ) := by
      rw [sumTwoSqCount_def, ← Nat.cast_sum]
      exact_mod_cast (Finset.card_sigma (s := Kset) (t := Pset)).symm.le.trans <|
        Finset.card_le_card_of_injOn (fun kp : Σ _ : ℕ, ℕ ↦ kp.1 * kp.2)
          (fun ⟨k, p⟩ hkp ↦ by
            simp only [Finset.mem_coe, mem_sigma, Kset, Pset, mem_filter, mem_Icc,
              mem_Ioc] at hkp ⊢
            rcases hkp with ⟨⟨⟨hk1, _⟩, hksq⟩, ⟨⟨_, hp_hi⟩, hpr, hp1⟩⟩
            have hkp_le : k * p ≤ ⌊x⌋₊ := Nat.le_floor <| by
              have h1 := (le_div_iff₀ (by exact_mod_cast hk1 : (0 : ℝ) < (k : ℝ))).mp
                ((Nat.cast_le.mpr hp_hi).trans (Nat.floor_le (by positivity)))
              push_cast; linarith
            have hp_sq : IsSumTwoSq p := by
              have : Fact p.Prime := ⟨hpr⟩
              obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (by omega : p % 4 ≠ 3)
              exact ⟨a, b, hab.symm⟩
            exact ⟨⟨Nat.mul_pos hk1 hpr.pos, hkp_le⟩, isSumTwoSq_mul hksq hp_sq⟩)
          (fun ⟨k₁, p₁⟩ h1 ⟨k₂, p₂⟩ h2 heq ↦ by
            simp only [Finset.mem_coe, mem_sigma, Kset, Pset, mem_filter, mem_Icc,
              mem_Ioc] at h1 h2; dsimp only at heq
            have h1_lt : k₂ < p₁ := (h2.1.1.2.trans (Nat.floor_mono <| by
              rw [Real.sqrt_eq_rpow]
              exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))).trans_lt h1.2.1.1
            have hp1_p2 : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq h1.2.2.1 h2.2.2.1).mp <|
              (h1.2.2.1.dvd_mul.mp (heq ▸ dvd_mul_left p₁ k₁)).resolve_left fun hd ↦
                not_le_of_gt h1_lt (Nat.le_of_dvd h2.1.1.1 hd)
            exact Sigma.ext (Nat.eq_of_mul_eq_mul_right h1.2.2.1.pos (hp1_p2 ▸ heq))
              (heq_of_eq hp1_p2))
    have hPset_lo : ∀ k ∈ Kset,
        (1 / 4 : ℝ) * (x / ((k : ℝ) * Real.log x)) ≤ ((Pset k).card : ℝ) := fun k hk ↦ by
      rcases mem_Icc.mp (mem_filter.mp hk).1 with ⟨hk1, hk3⟩
      set t : ℝ := x / (k : ℝ)
      have ht_ge : x ^ (2 / 3 : ℝ) ≤ t := (le_div_iff₀ (by exact_mod_cast hk1)).mpr <|
        (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hk3).trans (Nat.floor_le (by positivity)))
          (by positivity)).trans_eq (by rw [← Real.rpow_add (by linarith)]; norm_num)
      have hlogt_ge : max 8 (8 * Csw) ≤ Real.log t := by
        have h1 := Real.log_le_log (by positivity) ht_ge; rw [Real.log_rpow (by linarith)] at h1
        exact max_le (by linarith [le_max_left 12 (12 * Csw)])
          (by linarith [le_max_right 12 (12 * Csw)])
      have hlogt_pos : 0 < Real.log t :=
        lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hlogt_ge)
      have ht3 : 3 ≤ t := by
        have : Real.exp 8 ≤ t := by
          rw [← Real.exp_log (lt_of_lt_of_le (by positivity) ht_ge)]
          exact Real.exp_le_exp.mpr ((le_max_left _ _).trans hlogt_ge)
        linarith [Real.add_one_le_exp (8 : ℝ)]
      have hsw := hSW t ht3 4 (by omega)
        (by rw [Real.rpow_one]; norm_num; linarith [le_max_left 8 (8 * Csw)]) 1 isCoprime_one_left
      rw [show (4 : ℕ).totient = 2 by decide, Nat.cast_ofNat, Real.rpow_one] at hsw
      have hθt_ge : (3 / 8 : ℝ) * t ≤ Chebyshev.thetaIntMod t 4 1 := by
        have : Csw * t / Real.log t ≤ (1 / 8) * t :=
          (div_le_iff₀ hlogt_pos).mpr (by nlinarith [(le_max_right 8 (8 * Csw)).trans hlogt_ge])
        linarith [(abs_le.mp hsw).1]
      have hθsq_le : Chebyshev.thetaIntMod (Real.sqrt x) 4 1 ≤ (1 / 8 : ℝ) * t := by
        have htriv :
            Chebyshev.thetaIntMod (Real.sqrt x) 4 1 ≤ Real.sqrt x * Real.log (Real.sqrt x) := by
          rw [Chebyshev.thetaIntMod_def]
          have hlnn : 0 ≤ Real.log (Real.sqrt x) :=
            Real.log_nonneg (by rw [Real.le_sqrt zero_le_one (by linarith)]; linarith)
          calc _ ≤ ∑ _p ∈ (Ioc 0 ⌊Real.sqrt x⌋₊).filter (fun p : ℕ ↦
                p.Prime ∧ (p : ℤ) ≡ 1 [ZMOD (4 : ℤ)]), Real.log (Real.sqrt x) :=
                sum_le_sum fun p hp ↦ Real.log_le_log
                  (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1)
                  ((Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hp).1).2).trans
                    (Nat.floor_le (Real.sqrt_nonneg x)))
            _ ≤ Real.sqrt x * Real.log (Real.sqrt x) := by
                rw [sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right
                  (((Nat.cast_le.mpr (card_filter_le _ _)).trans_eq (by simp [Nat.card_Ioc])).trans
                    (Nat.floor_le (Real.sqrt_nonneg x))) hlnn
        have hlogsq : Real.log (Real.sqrt x) ≤ 6 * x ^ (1 / 12 : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < x ^ (1 / 12 : ℝ))
          rw [Real.log_sqrt (by linarith)]; rw [Real.log_rpow (by linarith)] at h1; linarith
        have hmul : 48 * x ^ (7 / 12 : ℝ) ≤ x ^ (2 / 3 : ℝ) := by
          have := mul_le_mul_of_nonneg_right hx48 (by positivity : 0 ≤ x ^ (7 / 12 : ℝ))
          rwa [← Real.rpow_add (by linarith),
            show (1 / 12 : ℝ) + 7 / 12 = 2 / 3 by norm_num] at this
        calc _ ≤ Real.sqrt x * (6 * x ^ (1 / 12 : ℝ)) :=
              htriv.trans (mul_le_mul_of_nonneg_left hlogsq (Real.sqrt_nonneg x))
          _ = 6 * x ^ (7 / 12 : ℝ) := by
              rw [Real.sqrt_eq_rpow, show x ^ (1 / 2 : ℝ) * (6 * x ^ (1 / 12 : ℝ)) =
                6 * (x ^ (1 / 2 : ℝ) * x ^ (1 / 12 : ℝ)) by ring, ← Real.rpow_add (by linarith)]
              norm_num
          _ ≤ (1 / 8) * t := (by linarith : 6 * x ^ (7 / 12 : ℝ) ≤ (1 / 8) * x ^ (2 / 3 : ℝ)).trans
              (mul_le_mul_of_nonneg_left ht_ge (by norm_num))
      have hdiff_le : Chebyshev.thetaIntMod t 4 1 - Chebyshev.thetaIntMod (Real.sqrt x) 4 1 ≤
          ((Pset k).card : ℝ) * Real.log x := by
        have hfl_le : ⌊Real.sqrt x⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono <|
          (by rw [Real.sqrt_eq_rpow]
              exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num) :
            Real.sqrt x ≤ x ^ (2 / 3 : ℝ)).trans ht_ge
        have hIoc : Ioc 0 ⌊t⌋₊ = Ioc 0 ⌊Real.sqrt x⌋₊ ∪ Ioc ⌊Real.sqrt x⌋₊ ⌊t⌋₊ := by
          ext n; simp only [mem_Ioc, mem_union]; omega
        rw [Chebyshev.thetaIntMod_def, Chebyshev.thetaIntMod_def, hIoc, filter_union,
          sum_union ((disjoint_left.mpr fun n h1 h2 ↦ by rw [mem_Ioc] at h1 h2; omega).mono
            (filter_subset _ _) (filter_subset _ _)), add_sub_cancel_left]
        rw [show (Ioc ⌊Real.sqrt x⌋₊ ⌊t⌋₊).filter
            (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ 1 [ZMOD ((4 : ℕ) : ℤ)]) = Pset k from
          filter_congr fun p _ ↦ and_congr_right fun _ ↦
            by simpa using mod4_iff_zmodEq (p := p) (a := 1) (by omega)]
        exact (sum_le_sum fun p hp ↦ Real.log_le_log (by exact_mod_cast (mem_filter.mp hp).2.1.pos)
          (((Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hp).1).2).trans
            (Nat.floor_le (by positivity))).trans
            (_root_.div_le_self (by linarith) (by exact_mod_cast hk1)))).trans_eq
          (by rw [sum_const, nsmul_eq_mul])
      rw [show (1 / 4 : ℝ) * (x / ((k : ℝ) * Real.log x)) = ((1 / 4 : ℝ) * t) / Real.log x by
        simp only [t]; ring]
      exact (div_le_iff₀ hlogx).mpr (by linarith)
    have hy2 : 2 ≤ x ^ (1 / 3 : ℝ) := by
      have : Real.exp 4 ≤ x ^ (1 / 3 : ℝ) := by
        rw [← Real.exp_log (by positivity : 0 < x ^ (1 / 3 : ℝ)), Real.log_rpow (by linarith)]
        exact Real.exp_le_exp.mpr (by linarith [le_max_left 12 (12 * Csw)])
      linarith [Real.add_one_le_exp (4 : ℝ)]
    have hmain : (cr / (4 * Real.sqrt 3)) * x / Real.sqrt (Real.log x) ≤ (sumTwoSqCount x : ℝ) := by
      have h1 : ((1 / 4 : ℝ) * (x / Real.log x)) * ∑ k ∈ Kset, (1 / (k : ℝ)) ≤
          ∑ k ∈ Kset, ((Pset k).card : ℝ) := by
        rw [mul_sum]; exact sum_le_sum fun k hk ↦ by
          have := hPset_lo k hk; linarith [show (1 / 4 : ℝ) * (x / Real.log x) * (1 / (k : ℝ)) =
            (1 / 4 : ℝ) * (x / ((k : ℝ) * Real.log x)) by ring]
      have h2 := mul_le_mul_of_nonneg_left (hrankin (x ^ (1 / 3 : ℝ)) hy2)
        (by positivity : 0 ≤ (1 / 4 : ℝ) * (x / Real.log x))
      rw [Real.log_rpow (by linarith), show (1 / 3 : ℝ) * Real.log x = Real.log x / 3 by ring,
        Real.sqrt_div hlogx.le] at h2
      have hsimp : (1 / 4 : ℝ) * (x / Real.log x) * (cr * (Real.sqrt (Real.log x) / Real.sqrt 3)) =
          (cr / (4 * Real.sqrt 3)) * x / Real.sqrt (Real.log x) := by
        have hsq : Real.sqrt (Real.log x) ^ 2 = Real.log x := Real.sq_sqrt hlogx.le
        field_simp [hlogx.ne', hsqx.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
        nlinarith
      linarith [h1, h2, hcard_ge]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (by linarith)) hsqx.le).trans hmain
  · have hge1 : (1 : ℝ) ≤ (sumTwoSqCount x : ℝ) := by
      rw [sumTwoSqCount_def]
      exact_mod_cast Finset.card_pos.mpr ⟨1,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by norm_num; linarith)⟩, isSumTwoSq_one⟩⟩
    have hsq2 : Real.sqrt (Real.log 2) ≤ Real.sqrt (Real.log x) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) hx)
    calc _ ≤ (Real.sqrt (Real.log 2) / X₀) * x / Real.sqrt (Real.log x) := by
          gcongr; exact min_le_right _ _
      _ ≤ (Real.sqrt (Real.log 2) / X₀) * X₀ / Real.sqrt (Real.log 2) := by
          gcongr; exact (not_le.mp hbig).le
      _ = 1 := by field_simp [hX₀pos.ne', (Real.sqrt_pos.mpr hlog2).ne']
      _ ≤ _ := hge1

/-- Relative zero-density criterion on `Nat.sumTwoSqSet` at Landau scale `x / √(log x)`. -/
theorem hasZeroDensityIn_sumTwoSqSet_of_tendsto_div_landau {B : Set ℕ} [DecidablePred (· ∈ B)]
    (hB : Tendsto (fun x : ℝ ↦
      (((Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ B ∧ IsSumTwoSq n)).card : ℝ) /
      (x / Real.sqrt (Real.log x))) atTop (nhds 0)) :
    HasZeroDensityIn B sumTwoSqSet := by
  classical
  rw [hasZeroDensityIn_iff_filter]
  obtain ⟨c, hc, hge⟩ := exists_sumTwoSqCount_ge
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
    (by simpa only [mul_zero] using hB.const_mul (1 / c))
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hnum : (((Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ B ∧ n ∈ sumTwoSqSet)).card : ℝ) =
      (((Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ B ∧ IsSumTwoSq n)).card : ℝ) := by
    congr 2; ext n; rw [mem_filter, mem_filter]; rfl
  have hden : (((Icc 1 ⌊x⌋₊).filter (· ∈ sumTwoSqSet)).card : ℝ) = (sumTwoSqCount x : ℝ) := by
    rw [sumTwoSqCount_def]; congr 2; ext n; rw [mem_filter, mem_filter]; rfl
  rw [hnum, hden]
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (_root_.div_pos (by positivity) (Real.sqrt_pos.mpr (Real.log_pos (by linarith))))
    (hge x hx)).trans_eq (by field_simp [hc.ne'])

/-- Dyadic block criterion specialized to `Nat.sumTwoSqSet`, discharging the Landau lower bound
automatically via `Nat.exists_sumTwoSqCount_ge`. -/
theorem hasZeroDensityIn_sumTwoSqSet_of_dyadic {B : ℕ → Set ℕ} [∀ k, DecidablePred (· ∈ B k)]
    (hB_sub : ∀ k, B k ⊆ {n ∈ sumTwoSqSet | 2 ^ k ≤ n ∧ n < 2 ^ (k + 1)})
    (hB_tendsto : Tendsto (fun k : ℕ ↦
      (((Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ B k)).card : ℝ) /
      ((2 : ℝ) ^ k / Real.sqrt (k : ℝ))) atTop (nhds 0)) :
    HasZeroDensityIn (⋃ k, B k) sumTwoSqSet := by
  classical
  obtain ⟨c, hc, hge⟩ := exists_sumTwoSqCount_ge
  refine hasZeroDensityIn_of_dyadic ⟨c, hc, ?_⟩ hB_sub hB_tendsto
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hden : (((Icc 1 ⌊x⌋₊).filter (· ∈ sumTwoSqSet)).card : ℝ) = (sumTwoSqCount x : ℝ) := by
    rw [sumTwoSqCount_def]; congr 2; ext n; rw [mem_filter, mem_filter]; rfl
  rw [hden]; exact hge x hx

end LandauBounds

end Nat
