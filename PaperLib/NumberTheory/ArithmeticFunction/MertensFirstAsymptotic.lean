module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.PrimeCounting
public import PaperLib.NumberTheory.ArithmeticFunction.Carmichael

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.NumberTheory.ArithmeticFunction.NormalOrder
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError

/-!
# Mertens' First Theorem with Exact Euler–Mascheroni Constant

This module establishes Mertens' first theorem with the exact Euler–Mascheroni constant $-\gamma$
and an $O(1 / \log y)$ remainder, via the Dirichlet hyperbola identity for $\log(N!)$ and the
Prime Number Theorem error bound for Chebyshev's $\psi$-function:
$$\sum_{d \le y} \frac{\Lambda(d)}{d} = \log y - \gamma + O\!\left(\frac{1}{\log y}\right),
  \qquad
  \sum_{p \le y} \frac{\log p}{p - 1} = \log y - \gamma + O\!\left(\frac{1}{\log y}\right).$$

## References

- G. Tenenbaum (2015), *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed.,
  *Grad. Stud. Math.* **163**, American Mathematical Society, `doi:10.1090/gsm/163`.
- P. Erdős, C. Pomerance, and E. Schmutz (1991), *Carmichael's lambda function*, *Acta Arith.*
  **58**, no. 4, 363–385, `doi:10.4064/aa-58-4-363-385` (`MR1121092`).
-/

public section

open Filter Finset MeasureTheory

namespace PaperLib.Nat

/-! ### Part 1: Mertens' First Theorem with Exact Euler–Mascheroni Constant -/

private lemma log_four_le_two : Real.log 4 ≤ 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
  linarith [Real.log_two_lt_d9]

private lemma harmonic_cast_eq_sum_Icc (n : ℕ) :
    (harmonic n : ℝ) = ∑ k ∈ Icc 1 n, (1 : ℝ) / (k : ℝ) := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ m ih =>
    rw [harmonic_succ, Rat.cast_add, ih, sum_Icc_succ_top (Nat.succ_pos m)]
    simp [one_div]

private lemma floor_natCast_div (N d : ℕ) : ⌊(N : ℝ) / (d : ℝ)⌋₊ = N / d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · rw [le_div_iff₀ hd0]
      exact_mod_cast Nat.div_mul_le_self N d
    · rw [div_lt_iff₀ hd0]
      have h := Nat.lt_div_mul_add (a := N) (b := d) (Nat.pos_of_ne_zero hd)
      have h' : N < (N / d + 1) * d := by linarith
      exact_mod_cast h'

private lemma abs_sum_log_sub_mul_log_sub_le (N : ℕ) (hN : 1 ≤ N) :
    |(∑ n ∈ Icc 1 N, Real.log (n : ℝ)) - ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ))| ≤
      1 + Real.log (N : ℝ) := by
  have hlog_int : ∫ t in (1 : ℝ)..(N : ℝ), Real.log t =
      (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) + 1 := by
    rw [integral_log]; simp
  have hstep_lo : ∀ k ∈ Icc 1 (N - 1),
      ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log t ≤ Real.log ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    calc ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log t
        ≤ ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log ((k + 1 : ℕ) : ℝ) := by
          refine intervalIntegral.integral_mono_on hle ?_ intervalIntegrable_const fun t ht ↦ ?_
          · exact (Real.continuousOn_log.mono fun u hu ↦ by
              have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
              rw [Set.uIcc_of_le hle] at hu; exact (hk0.trans_le hu.1).ne').intervalIntegrable
          · exact Real.log_le_log (lt_of_lt_of_le (by exact_mod_cast hk1) ht.1) ht.2
      _ = Real.log ((k + 1 : ℕ) : ℝ) := by simp
  have hstep_hi : ∀ k ∈ Icc 1 (N - 1),
      Real.log (k : ℝ) ≤ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log t := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    calc Real.log (k : ℝ)
        = ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log (k : ℝ) := by simp
      _ ≤ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log t := by
          refine intervalIntegral.integral_mono_on hle intervalIntegrable_const ?_ fun t ht ↦ ?_
          · exact (Real.continuousOn_log.mono fun u hu ↦ by
              have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
              rw [Set.uIcc_of_le hle] at hu; exact (hk0.trans_le hu.1).ne').intervalIntegrable
          · exact Real.log_le_log (by exact_mod_cast hk1) ht.1
  have htel : ∑ k ∈ Icc 1 (N - 1), ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log t =
      ∫ t in (1 : ℝ)..(N : ℝ), Real.log t := by
    have hsum : ∀ m : ℕ, 1 ≤ m →
        ∑ k ∈ Icc 1 (m - 1), ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log t =
          ∫ t in (1 : ℝ)..(m : ℝ), Real.log t := by
      intro m hm
      induction m with
      | zero => omega
      | succ r ih =>
        rcases eq_or_ne r 0 with rfl | hr
        · simp
        · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
          rw [Nat.add_sub_cancel]
          have htop : ∑ k ∈ Icc 1 r, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log t =
              (∑ k ∈ Icc 1 (r - 1), ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log t) +
                ∫ t in (r : ℝ)..((r + 1 : ℕ) : ℝ), Real.log t := by
            have heq : Icc 1 r = insert r (Icc 1 (r - 1)) := by
              ext k; simp only [mem_Icc, mem_insert]; omega
            rw [heq, sum_insert (by simp only [mem_Icc]; omega), add_comm]
          rw [htop, ih hr1]
          have h1 : IntervalIntegrable Real.log volume (1 : ℝ) (r : ℝ) :=
            (Real.continuousOn_log.mono fun u hu ↦ by
              rw [Set.uIcc_of_le (by exact_mod_cast hr1)] at hu
              exact (zero_lt_one.trans_le hu.1).ne').intervalIntegrable
          have h2 : IntervalIntegrable Real.log volume (r : ℝ) ((r + 1 : ℕ) : ℝ) :=
            (Real.continuousOn_log.mono fun u hu ↦ by
              rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ r)] at hu
              exact ((by exact_mod_cast hr1 : (0 : ℝ) < r).trans_le hu.1).ne').intervalIntegrable
          exact intervalIntegral.integral_add_adjacent_intervals h1 h2
    exact hsum N hN
  have hshift_lo : ∑ k ∈ Icc 1 (N - 1), Real.log ((k + 1 : ℕ) : ℝ) =
      ∑ n ∈ Icc 1 N, Real.log (n : ℝ) := by
    have hsplit : Icc 1 N = insert 1 (Icc 2 N) := by ext n; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, sum_insert (by simp), Nat.cast_one, Real.log_one, zero_add]
    refine sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun n hn ↦ ⟨n - 1, ?_, by have := (mem_Icc.mp hn).1; omega⟩) (fun _ _ ↦ rfl)
    · have := mem_Icc.mp hk; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · have := mem_Icc.mp hn; exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hshift_hi : (∑ k ∈ Icc 1 (N - 1), Real.log (k : ℝ)) + Real.log (N : ℝ) =
      ∑ n ∈ Icc 1 N, Real.log (n : ℝ) := by
    have hsplit : Icc 1 N = insert N (Icc 1 (N - 1)) := by
      ext n; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, sum_insert (by simp only [mem_Icc]; omega), add_comm]
  have hlo : (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) + 1 ≤ ∑ n ∈ Icc 1 N, Real.log (n : ℝ) := by
    rw [← hlog_int, ← htel, ← hshift_lo]
    exact sum_le_sum hstep_lo
  have hhi : ∑ n ∈ Icc 1 N, Real.log (n : ℝ) ≤
      (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) + 1 + Real.log (N : ℝ) := by
    have hsum_hi := sum_le_sum hstep_hi
    rw [htel, hlog_int] at hsum_hi
    linarith
  rw [abs_le]
  exact ⟨by linarith [Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N)], by linarith⟩

private lemma sum_Icc_log_eq_sum_vonMangoldt_mul_div (N : ℕ) :
    ∑ n ∈ Icc 1 N, Real.log (n : ℝ) =
      ∑ d ∈ Icc 1 N, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) := by
  have hstep : ∀ n ∈ Icc 1 N,
      Real.log (n : ℝ) = ∑ d ∈ Icc 1 N,
        if d ∣ n then ArithmeticFunction.vonMangoldt d else 0 := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have hn0 : n ≠ 0 := by omega
    rw [← ArithmeticFunction.vonMangoldt_sum, ← sum_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    exact ⟨fun ⟨hd, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hd hn1,
        (Nat.le_of_dvd hn1 hd).trans (mem_Icc.mp hn).2⟩, hd⟩,
      fun h ↦ ⟨h.2, hn0⟩⟩
  rw [sum_congr rfl hstep, sum_comm]
  refine sum_congr rfl fun d hd ↦ ?_
  have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hcard : ((Icc 1 N).filter (d ∣ ·)).card = N / d := by
    have hbi : ((Icc 1 N).filter (d ∣ ·)) = (Icc 1 (N / d)).image (d * ·) := by
      ext m; simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨hm1, hmN⟩, ⟨k, rfl⟩⟩
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · by_contra hk0; simp only [not_le, Nat.lt_one_iff] at hk0; subst hk0; omega
        · exact (Nat.le_div_iff_mul_le hd1).mpr (by rw [mul_comm]; exact hmN)
      · rintro ⟨k, ⟨hk1, hkdiv⟩, rfl⟩
        refine ⟨⟨Nat.mul_pos hd1 hk1, ?_⟩, dvd_mul_right d k⟩
        exact (mul_comm k d ▸ (Nat.le_div_iff_mul_le hd1).mp hkdiv)
    rw [hbi, card_image_of_injective _ (mul_right_injective₀ (by omega : d ≠ 0)),
      Nat.card_Icc, Nat.add_sub_cancel]
  exact_mod_cast hcard

private lemma dirichlet_hyperbola_vonMangoldt {Y K : ℕ} (hY : 1 ≤ Y) (hK : 1 ≤ K) :
    ∑ n ∈ Icc 1 (Y * K), Real.log (n : ℝ) =
      (∑ d ∈ Icc 1 Y, ArithmeticFunction.vonMangoldt d * (((Y * K) / d : ℕ) : ℝ)) +
        (∑ k ∈ Icc 1 (K - 1), Chebyshev.psi (((Y * K : ℕ) : ℝ) / (k : ℝ))) -
          ((K - 1 : ℕ) : ℝ) * Chebyshev.psi (Y : ℝ) := by
  let N := Y * K
  have hYN : Y ≤ N := Nat.le_mul_of_pos_right Y hK
  have hsplit : Icc 1 N = Icc 1 Y ∪ Icc (Y + 1) N := by ext d; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Icc 1 Y) (Icc (Y + 1) N) :=
    disjoint_left.mpr fun d h1 h2 ↦ by rw [mem_Icc] at h1 h2; omega
  rw [sum_Icc_log_eq_sum_vonMangoldt_mul_div, hsplit, sum_union hdisj]
  have htail : ∑ d ∈ Icc (Y + 1) N, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) =
      (∑ k ∈ Icc 1 (K - 1), Chebyshev.psi ((N : ℝ) / (k : ℝ))) -
        ((K - 1 : ℕ) : ℝ) * Chebyshev.psi (Y : ℝ) := by
    have hstep : ∀ d ∈ Icc (Y + 1) N,
        ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) =
          ∑ k ∈ Icc 1 (K - 1), if k ≤ N / d then ArithmeticFunction.vonMangoldt d else 0 := by
      intro d hd
      have hd_gt : Y < d := by have := (mem_Icc.mp hd).1; omega
      have hdiv_lt : N / d < K := by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < d)]
        exact mul_comm d K ▸ Nat.mul_lt_mul_of_pos_right hd_gt hK
      rw [← sum_filter, show (Icc 1 (K - 1)).filter (· ≤ N / d) = Icc 1 (N / d) by
        ext k; simp only [mem_filter, mem_Icc]; omega,
        sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
    rw [sum_congr rfl hstep, sum_comm]
    have hinner : ∀ k ∈ Icc 1 (K - 1),
        (∑ d ∈ Icc (Y + 1) N, if k ≤ N / d then ArithmeticFunction.vonMangoldt d else 0) =
          Chebyshev.psi ((N : ℝ) / (k : ℝ)) - Chebyshev.psi (Y : ℝ) := by
      intro k hk
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      have hklt : k < K := by have := (mem_Icc.mp hk).2; omega
      have hfl : ⌊(N : ℝ) / (k : ℝ)⌋₊ = N / k := floor_natCast_div N k
      have hY_le_Nk : Y ≤ N / k := by
        rw [Nat.le_div_iff_mul_le hk1]
        exact Nat.mul_le_mul_left Y hklt.le
      have hNk_le_N : N / k ≤ N := Nat.div_le_self N k
      have hfilt : (Icc (Y + 1) N).filter (fun d ↦ k ≤ N / d) = Icc (Y + 1) (N / k) := by
        ext d; simp only [mem_filter, mem_Icc]
        constructor
        · rintro ⟨⟨hd1, _⟩, hle⟩
          refine ⟨hd1, (Nat.le_div_iff_mul_le hk1).mpr ?_⟩
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le (by omega)).mp hle
        · rintro ⟨hd1, hdk⟩
          refine ⟨⟨hd1, hdk.trans hNk_le_N⟩, (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le hk1).mp hdk
      rw [← sum_filter, hfilt, Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc,
        hfl, Nat.floor_natCast]
      have hsub : Icc 0 (N / k) = Icc 0 Y ∪ Icc (Y + 1) (N / k) := by
        ext d; simp only [mem_Icc, mem_union]; omega
      have hdj : Disjoint (Icc 0 Y) (Icc (Y + 1) (N / k)) :=
        disjoint_left.mpr fun d h1 h2 ↦ by rw [mem_Icc] at h1 h2; omega
      rw [hsub, sum_union hdj]; ring
    rw [sum_congr rfl hinner, sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul]
  rw [htail]; ring

private lemma abs_harmonic_sub_log_succ_sub_gamma_le (m : ℕ) (hm : 1 ≤ m) :
    |(harmonic m : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) - Real.eulerMascheroniConstant| ≤
      1 / (m : ℝ) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlo : (harmonic m : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) < Real.eulerMascheroniConstant := by
    simpa [Real.eulerMascheroniSeq, Nat.cast_add, Nat.cast_one] using
      Real.eulerMascheroniSeq_lt_eulerMascheroniConstant m
  have hhi : Real.eulerMascheroniConstant < (harmonic m : ℝ) - Real.log (m : ℝ) := by
    have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' m
    simp only [Real.eulerMascheroniSeq', Nat.pos_iff_ne_zero.mp hm, ↓reduceIte] at h
    exact h
  have hlog_diff : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
    rw [← Real.log_div (by positivity) hm0.ne',
      show ((m + 1 : ℕ) : ℝ) / (m : ℝ) = 1 + 1 / (m : ℝ) by push_cast; field_simp]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma abs_sum_vonMangoldt_div_sub_log_add_gamma_large {C₂ : ℝ} (hC₂ : 0 < C₂)
    (hpsi : ∀ x : ℝ, 2 ≤ x → |Chebyshev.psi x - x| ≤ C₂ * x / (Real.log x) ^ 2)
    {y : ℝ} (hbig : Real.exp 4 ≤ y) :
    |(∑ d ∈ Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
        (Real.log y - Real.eulerMascheroniConstant)| ≤ (12 * C₂ + 30) / Real.log y := by
  have hy_ge10 : (10 : ℝ) ≤ y := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : (2 : ℝ) ^ (4 : ℕ) ≤ (Real.exp 1) ^ (4 : ℕ) := by gcongr
    rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith
  have hlogy4 : 4 ≤ Real.log y := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) hbig
  have hlogy_pos : 0 < Real.log y := by linarith
  let Y : ℕ := ⌊y⌋₊
  let K : ℕ := ⌊(Real.log y) ^ 2⌋₊
  have hY_ge10 : 10 ≤ Y := Nat.le_floor hy_ge10
  have hK_ge16 : 16 ≤ K := Nat.le_floor (by norm_num; nlinarith only [hlogy4])
  have hYR_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hKR_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hKR_le : (K : ℝ) ≤ (Real.log y) ^ 2 := Nat.floor_le (by positivity)
  have hK_ge_half : (Real.log y) ^ 2 / 2 ≤ (K : ℝ) := by
    have := Nat.lt_floor_add_one ((Real.log y) ^ 2); nlinarith
  have hY_le_y : (Y : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hy_lt_Y1 : y < (Y : ℝ) + 1 := Nat.lt_floor_add_one y
  have hlogY_le : Real.log (Y : ℝ) ≤ Real.log y := Real.log_le_log hYR_pos hY_le_y
  have hlogY_diff : 0 ≤ Real.log y - Real.log (Y : ℝ) ∧
      Real.log y - Real.log (Y : ℝ) ≤ 1 / (Y : ℝ) := by
    refine ⟨by linarith, ?_⟩
    rw [← Real.log_div (by linarith) hYR_pos.ne']
    calc Real.log (y / (Y : ℝ))
        ≤ y / (Y : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = (y - (Y : ℝ)) / (Y : ℝ) := by field_simp
      _ ≤ 1 / (Y : ℝ) := div_le_div_of_nonneg_right (by linarith) hYR_pos.le
  have hlogY_ge_half : Real.log y / 2 ≤ Real.log (Y : ℝ) := by
    have h1Y : 1 / (Y : ℝ) ≤ 1 := (div_le_one hYR_pos).mpr (by exact_mod_cast (by omega : 1 ≤ Y))
    linarith [hlogY_diff.2]
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
  let N : ℕ := Y * K
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hN1 : 1 ≤ N := Nat.mul_pos (by omega) (by omega)
  have hhyp := dirichlet_hyperbola_vonMangoldt (by omega : 1 ≤ Y) (by omega : 1 ≤ K)
  have hstirl := abs_sum_log_sub_mul_log_sub_le N hN1
  have hlogN_eq : Real.log (N : ℝ) = Real.log (Y : ℝ) + Real.log (K : ℝ) := by
    simp only [N, Nat.cast_mul]; exact Real.log_mul hYR_pos.ne' hKR_pos.ne'
  have hfl_err : |(∑ d ∈ Icc 1 Y, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ)) -
      (N : ℝ) * (∑ d ∈ Icc 1 Y, ArithmeticFunction.vonMangoldt d / (d : ℝ))| ≤ 6 * (Y : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib]
    have hterm : ∀ d ∈ Icc 1 Y,
        |ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) -
            (N : ℝ) * (ArithmeticFunction.vonMangoldt d / (d : ℝ))| ≤
          ArithmeticFunction.vonMangoldt d := fun d hd ↦ by
      have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (mem_Icc.mp hd).1
      rw [show ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) -
          (N : ℝ) * (ArithmeticFunction.vonMangoldt d / (d : ℝ)) =
        -(ArithmeticFunction.vonMangoldt d * ((N : ℝ) / (d : ℝ) - ((N / d : ℕ) : ℝ))) by ring,
        abs_neg, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hfl_le : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
        rw [← floor_natCast_div]; exact Nat.floor_le (by positivity)
      have hlt_fl : (N : ℝ) / (d : ℝ) - ((N / d : ℕ) : ℝ) ≤ 1 := by
        rw [← floor_natCast_div]; linarith [Nat.lt_floor_add_one ((N : ℝ) / (d : ℝ))]
      rw [abs_of_nonneg (by linarith)]
      exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg hlt_fl
    calc _ ≤ ∑ d ∈ Icc 1 Y, ArithmeticFunction.vonMangoldt d :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
      _ ≤ Chebyshev.psi (Y : ℝ) := by
          rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
          exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (Nat.zero_le 1))
            fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ 6 * (Y : ℝ) := (Chebyshev.psi_le_const_mul_self hYR_pos.le).trans
          (mul_le_mul_of_nonneg_right (by linarith [log_four_le_two]) hYR_pos.le)
  have hharm_eq : ∑ k ∈ Icc 1 (K - 1), (N : ℝ) / (k : ℝ) =
      (N : ℝ) * (harmonic (K - 1) : ℝ) := by
    rw [harmonic_cast_eq_sum_Icc, mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  have hpsi_sum_err : |(∑ k ∈ Icc 1 (K - 1), Chebyshev.psi ((N : ℝ) / (k : ℝ))) -
      (N : ℝ) * (harmonic (K - 1) : ℝ)| ≤
      (C₂ * (N : ℝ) / (Real.log (Y : ℝ)) ^ 2) * (harmonic (K - 1) : ℝ) := by
    rw [← hharm_eq, ← sum_sub_distrib]
    calc _ ≤ ∑ k ∈ Icc 1 (K - 1), |Chebyshev.psi ((N : ℝ) / (k : ℝ)) - (N : ℝ) / (k : ℝ)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Icc 1 (K - 1),
            C₂ * ((N : ℝ) / (k : ℝ)) / (Real.log ((N : ℝ) / (k : ℝ))) ^ 2 := by
          refine sum_le_sum fun k hk ↦ hpsi ((N : ℝ) / (k : ℝ)) ?_
          have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
          have hklt : (k : ℝ) ≤ (K : ℝ) := by
            exact_mod_cast (mem_Icc.mp hk).2.trans (Nat.sub_le K 1)
          have hY2 : (2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 2 ≤ Y)
          have hgeY : (Y : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
            rw [le_div_iff₀ hk0, show (N : ℝ) = (Y : ℝ) * (K : ℝ) by simp [N]]
            exact mul_le_mul_of_nonneg_left hklt hYR_pos.le
          exact hY2.trans hgeY
      _ ≤ ∑ k ∈ Icc 1 (K - 1), (C₂ * (N : ℝ) / (Real.log (Y : ℝ)) ^ 2) * (1 / (k : ℝ)) := by
          refine sum_le_sum fun k hk ↦ ?_
          have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
          have hklt : (k : ℝ) ≤ (K : ℝ) := by
            exact_mod_cast (mem_Icc.mp hk).2.trans (Nat.sub_le K 1)
          have hgeY : (Y : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
            rw [le_div_iff₀ hk0, show (N : ℝ) = (Y : ℝ) * (K : ℝ) by simp [N]]
            exact mul_le_mul_of_nonneg_left hklt hYR_pos.le
          have hsq : (Real.log (Y : ℝ)) ^ 2 ≤ (Real.log ((N : ℝ) / (k : ℝ))) ^ 2 :=
            pow_le_pow_left₀ hlogY_pos.le (Real.log_le_log hYR_pos hgeY) 2
          calc C₂ * ((N : ℝ) / (k : ℝ)) / (Real.log ((N : ℝ) / (k : ℝ))) ^ 2
              ≤ C₂ * ((N : ℝ) / (k : ℝ)) / (Real.log (Y : ℝ)) ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlogY_pos) hsq
            _ = (C₂ * (N : ℝ) / (Real.log (Y : ℝ)) ^ 2) * (1 / (k : ℝ)) := by ring
      _ = (C₂ * (N : ℝ) / (Real.log (Y : ℝ)) ^ 2) * (harmonic (K - 1) : ℝ) := by
          rw [← mul_sum, harmonic_cast_eq_sum_Icc]
  have hpsiY_err : |((K - 1 : ℕ) : ℝ) * Chebyshev.psi (Y : ℝ) - (N : ℝ)| ≤
      C₂ * (N : ℝ) / (Real.log (Y : ℝ)) ^ 2 + 6 * (Y : ℝ) := by
    have hKsub : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
    have h1 : |((K : ℝ) * Chebyshev.psi (Y : ℝ) - (N : ℝ))| ≤
        C₂ * (N : ℝ) / (Real.log (Y : ℝ)) ^ 2 := by
      rw [show (N : ℝ) = (K : ℝ) * (Y : ℝ) by simp [N, mul_comm], ← mul_sub, abs_mul,
        abs_of_pos hKR_pos]
      calc (K : ℝ) * |Chebyshev.psi (Y : ℝ) - (Y : ℝ)|
          ≤ (K : ℝ) * (C₂ * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left (hpsi (Y : ℝ) (by exact_mod_cast (by omega : 2 ≤ Y)))
              hKR_pos.le
        _ = C₂ * ((K : ℝ) * (Y : ℝ)) / (Real.log (Y : ℝ)) ^ 2 := by ring
    have h2 : Chebyshev.psi (Y : ℝ) ≤ 6 * (Y : ℝ) :=
      (Chebyshev.psi_le_const_mul_self hYR_pos.le).trans
        (mul_le_mul_of_nonneg_right (by linarith [log_four_le_two]) hYR_pos.le)
    rw [hKsub, show ((K : ℝ) - 1) * Chebyshev.psi (Y : ℝ) - (N : ℝ) =
      ((K : ℝ) * Chebyshev.psi (Y : ℝ) - (N : ℝ)) - Chebyshev.psi (Y : ℝ) by ring]
    calc _ ≤ |(K : ℝ) * Chebyshev.psi (Y : ℝ) - (N : ℝ)| + |Chebyshev.psi (Y : ℝ)| := abs_sub _ _
      _ ≤ C₂ * (N : ℝ) / (Real.log (Y : ℝ)) ^ 2 + 6 * (Y : ℝ) := by
          rw [abs_of_nonneg (Chebyshev.psi_nonneg _)]; linarith
  have hharm_bd : |(harmonic (K - 1) : ℝ) - Real.log (K : ℝ) - Real.eulerMascheroniConstant| ≤
      1 / ((K - 1 : ℕ) : ℝ) := by
    have h := abs_harmonic_sub_log_succ_sub_gamma_le (K - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ K)] at h
  have hlogK_le : Real.log (K : ℝ) ≤ 2 * Real.log (Real.log y) := by
    calc Real.log (K : ℝ) ≤ Real.log ((Real.log y) ^ 2) := Real.log_le_log hKR_pos hKR_le
      _ = 2 * Real.log (Real.log y) := by rw [Real.log_pow]; ring
  have hharm_le : (harmonic (K - 1) : ℝ) ≤ 2 * Real.log y := by
    have hγ := Real.eulerMascheroniConstant_lt_two_thirds
    have h1K1 : 1 / ((K - 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (by exact_mod_cast (by omega : 0 < K - 1))).mpr
        (by exact_mod_cast (by omega : 1 ≤ K - 1))
    have hll : Real.log (Real.log y) ≤ Real.log y / 2 := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < Real.log y / 2 by linarith)
      rw [Real.log_div hlogy_pos.ne' two_ne_zero] at h1
      linarith [Real.log_two_lt_d9]
    linarith [(abs_le.mp hharm_bd).2]
  let S := ∑ d ∈ Icc 1 Y, ArithmeticFunction.vonMangoldt d / (d : ℝ)
  have hcomb : |(N : ℝ) * (S - (Real.log (Y : ℝ) - Real.eulerMascheroniConstant))| ≤
      (1 + Real.log (N : ℝ)) + 6 * (Y : ℝ) +
        (C₂ * (N : ℝ) / (Real.log (Y : ℝ)) ^ 2) * (harmonic (K - 1) : ℝ) +
        (N : ℝ) * (1 / ((K - 1 : ℕ) : ℝ)) +
        (C₂ * (N : ℝ) / (Real.log (Y : ℝ)) ^ 2 + 6 * (Y : ℝ)) := by
    have hid : (N : ℝ) * (S - (Real.log (Y : ℝ) - Real.eulerMascheroniConstant)) =
        ((∑ n ∈ Icc 1 N, Real.log (n : ℝ)) - ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ))) -
        ((∑ d ∈ Icc 1 Y, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ)) - (N : ℝ) * S) -
        ((∑ k ∈ Icc 1 (K - 1), Chebyshev.psi ((N : ℝ) / (k : ℝ))) -
          (N : ℝ) * (harmonic (K - 1) : ℝ)) -
        (N : ℝ) * ((harmonic (K - 1) : ℝ) - Real.log (K : ℝ) - Real.eulerMascheroniConstant) +
        (((K - 1 : ℕ) : ℝ) * Chebyshev.psi (Y : ℝ) - (N : ℝ)) := by
      rw [hhyp, hlogN_eq]; ring
    rw [hid]
    have htri : ∀ a b c d e : ℝ, |a - b - c - d + e| ≤ |a| + |b| + |c| + |d| + |e| :=
      fun a b c d e ↦ by
        calc |a - b - c - d + e| ≤ |a - b - c - d| + |e| := abs_add_le _ _
          _ ≤ |a - b - c| + |d| + |e| := by linarith [abs_sub (a - b - c) d]
          _ ≤ |a - b| + |c| + |d| + |e| := by linarith [abs_sub (a - b) c]
          _ ≤ |a| + |b| + |c| + |d| + |e| := by linarith [abs_sub a b]
    have h4 : |(N : ℝ) * ((harmonic (K - 1) : ℝ) - Real.log (K : ℝ) -
        Real.eulerMascheroniConstant)| ≤ (N : ℝ) * (1 / ((K - 1 : ℕ) : ℝ)) := by
      rw [abs_mul, abs_of_pos hN_pos]; exact mul_le_mul_of_nonneg_left hharm_bd hN_pos.le
    exact (htri _ _ _ _ _).trans (by linarith)
  have hY_ge_logy : Real.log y ≤ (Y : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < y); linarith
  have hp1 : (1 + Real.log (N : ℝ)) / (N : ℝ) ≤ 1 / Real.log y := by
    rw [div_le_div_iff₀ hN_pos hlogy_pos]
    have hN_ge : (Real.log y) ^ 2 * 5 ≤ (N : ℝ) := by
      have hNYK : (N : ℝ) = (Y : ℝ) * (K : ℝ) := by simp [N]
      have hY10 : (10 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY_ge10
      nlinarith only [hNYK, hY10, hK_ge_half]
    have hlogN_le : Real.log (N : ℝ) ≤ 3 * Real.log y := by
      rw [hlogN_eq]; linarith [Real.log_le_sub_one_of_pos hlogy_pos]
    nlinarith only [hN_ge, hlogN_le, hlogy4]
  have hp2 : 12 * (Y : ℝ) / (N : ℝ) ≤ 24 / Real.log y := by
    rw [show (N : ℝ) = (Y : ℝ) * (K : ℝ) by simp [N],
      show 12 * (Y : ℝ) / ((Y : ℝ) * (K : ℝ)) = 12 / (K : ℝ) by field_simp [hYR_pos.ne']]
    calc 12 / (K : ℝ) ≤ 12 / ((Real.log y) ^ 2 / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hK_ge_half
      _ = 24 / (Real.log y) ^ 2 := by ring
      _ ≤ 24 / Real.log y :=
          div_le_div_of_nonneg_left (by norm_num) hlogy_pos (by nlinarith only [hlogy4])
  have hp3 : (C₂ * (N : ℝ) / (Real.log (Y : ℝ)) ^ 2) * (harmonic (K - 1) : ℝ) / (N : ℝ) ≤
      8 * C₂ / Real.log y := by
    rw [show (C₂ * (N : ℝ) / (Real.log (Y : ℝ)) ^ 2) * (harmonic (K - 1) : ℝ) / (N : ℝ) =
      C₂ * (harmonic (K - 1) : ℝ) / (Real.log (Y : ℝ)) ^ 2 by field_simp [hN_pos.ne']]
    calc C₂ * (harmonic (K - 1) : ℝ) / (Real.log (Y : ℝ)) ^ 2
        ≤ C₂ * (2 * Real.log y) / ((Real.log y / 2) ^ 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hharm_le hC₂.le)
            (by positivity) (pow_le_pow_left₀ (by positivity) hlogY_ge_half 2)
      _ = 8 * C₂ / Real.log y := by field_simp [hlogy_pos.ne']; ring
  have hp4 : (N : ℝ) * (1 / ((K - 1 : ℕ) : ℝ)) / (N : ℝ) ≤ 4 / Real.log y := by
    rw [show (N : ℝ) * (1 / ((K - 1 : ℕ) : ℝ)) / (N : ℝ) = 1 / ((K - 1 : ℕ) : ℝ) by
      field_simp [hN_pos.ne']]
    have hK1_ge : (Real.log y) ^ 2 / 4 ≤ ((K - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]; nlinarith only [hK_ge_half, hlogy4]
    calc 1 / ((K - 1 : ℕ) : ℝ) ≤ 1 / ((Real.log y) ^ 2 / 4) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hK1_ge
      _ = 4 / (Real.log y) ^ 2 := by ring
      _ ≤ 4 / Real.log y :=
          div_le_div_of_nonneg_left (by norm_num) hlogy_pos (by nlinarith only [hlogy4])
  have hp5 : (C₂ * (N : ℝ) / (Real.log (Y : ℝ)) ^ 2) / (N : ℝ) ≤ 4 * C₂ / Real.log y := by
    rw [show (C₂ * (N : ℝ) / (Real.log (Y : ℝ)) ^ 2) / (N : ℝ) =
      C₂ / (Real.log (Y : ℝ)) ^ 2 by field_simp [hN_pos.ne']]
    calc C₂ / (Real.log (Y : ℝ)) ^ 2 ≤ C₂ / ((Real.log y / 2) ^ 2) :=
          div_le_div_of_nonneg_left hC₂.le (by positivity)
            (pow_le_pow_left₀ (by positivity) hlogY_ge_half 2)
      _ = 4 * C₂ / (Real.log y) ^ 2 := by ring
      _ ≤ 4 * C₂ / Real.log y :=
          div_le_div_of_nonneg_left (by positivity) hlogy_pos (by nlinarith only [hlogy4])
  have hS_Y : |S - (Real.log (Y : ℝ) - Real.eulerMascheroniConstant)| ≤
      (12 * C₂ + 29) / Real.log y := by
    rw [abs_mul, abs_of_pos hN_pos] at hcomb
    have hdiv := (le_div_iff₀' hN_pos).mpr hcomb
    have hsum_eq : ((1 + Real.log (N : ℝ)) + 6 * (Y : ℝ) +
          (C₂ * (N : ℝ) / (Real.log (Y : ℝ)) ^ 2) * (harmonic (K - 1) : ℝ) +
          (N : ℝ) * (1 / ((K - 1 : ℕ) : ℝ)) +
          (C₂ * (N : ℝ) / (Real.log (Y : ℝ)) ^ 2 + 6 * (Y : ℝ))) / (N : ℝ) =
        (1 + Real.log (N : ℝ)) / (N : ℝ) + 12 * (Y : ℝ) / (N : ℝ) +
          (C₂ * (N : ℝ) / (Real.log (Y : ℝ)) ^ 2) * (harmonic (K - 1) : ℝ) / (N : ℝ) +
          (N : ℝ) * (1 / ((K - 1 : ℕ) : ℝ)) / (N : ℝ) +
          (C₂ * (N : ℝ) / (Real.log (Y : ℝ)) ^ 2) / (N : ℝ) := by ring
    rw [hsum_eq] at hdiv
    linarith [show 1 / Real.log y + 24 / Real.log y + 8 * C₂ / Real.log y +
      4 / Real.log y + 4 * C₂ / Real.log y = (12 * C₂ + 29) / Real.log y by ring]
  have hlog_err : |Real.log y - Real.log (Y : ℝ)| ≤ 1 / Real.log y := by
    rw [abs_of_nonneg hlogY_diff.1]
    exact hlogY_diff.2.trans (div_le_div_of_nonneg_left zero_le_one hlogy_pos hY_ge_logy)
  have hrew : S - (Real.log y - Real.eulerMascheroniConstant) =
      (S - (Real.log (Y : ℝ) - Real.eulerMascheroniConstant)) -
        (Real.log y - Real.log (Y : ℝ)) := by ring
  change |S - (Real.log y - Real.eulerMascheroniConstant)| ≤ _
  rw [hrew]
  calc _ ≤ |S - (Real.log (Y : ℝ) - Real.eulerMascheroniConstant)| +
          |Real.log y - Real.log (Y : ℝ)| := abs_sub _ _
    _ ≤ (12 * C₂ + 29) / Real.log y + 1 / Real.log y := add_le_add hS_Y hlog_err
    _ = (12 * C₂ + 30) / Real.log y := by ring

/-- **Mertens' first theorem for the von Mangoldt function with exact constant $-\gamma$**:
there exists $C > 0$ such that for all $y \ge 2$,
$\bigl|\sum_{d \le y} \frac{\Lambda(d)}{d} - (\log y - \gamma)\bigr| \le \frac{C}{\log y}$. -/
theorem exists_abs_sum_vonMangoldt_div_sub_log_add_gamma_le :
    ∃ C > 0, ∀ y : ℝ, 2 ≤ y →
      |(∑ d ∈ Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
          (Real.log y - Real.eulerMascheroniConstant)| ≤ C / Real.log y := by
  obtain ⟨C₂, hC₂, hpsi⟩ := Chebyshev.exists_abs_psi_sub_self_le 2
  refine ⟨max (12 * C₂ + 30) 200, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun y hy ↦ ?_⟩
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  by_cases hbig : Real.exp 4 ≤ y
  · exact (abs_sum_vonMangoldt_div_sub_log_add_gamma_large hC₂ hpsi hbig).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hlogy_pos.le)
  · push Not at hbig
    have hlog_le : Real.log y ≤ 4 := by
      simpa [Real.log_exp] using Real.log_le_log (by linarith) hbig.le
    have hS_nn : 0 ≤ ∑ d ∈ Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt d / (d : ℝ) :=
      sum_nonneg fun d _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)
    have hS_le : ∑ d ∈ Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤ 24 := by
      calc ∑ d ∈ Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt d / (d : ℝ)
          ≤ ∑ d ∈ Icc 1 ⌊y⌋₊, (4 : ℝ) / (d : ℝ) := by
            refine sum_le_sum fun d hd ↦ div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg d)
            have hd_le : (d : ℝ) ≤ y :=
              (Nat.cast_le.mpr (mem_Icc.mp hd).2).trans (Nat.floor_le (by linarith))
            exact ArithmeticFunction.vonMangoldt_le_log.trans
              ((Real.log_le_log (by exact_mod_cast (mem_Icc.mp hd).1) hd_le).trans hlog_le)
        _ = 4 * (harmonic ⌊y⌋₊ : ℝ) := by
            rw [harmonic_cast_eq_sum_Icc, mul_sum]
            exact sum_congr rfl fun _ _ ↦ by ring
        _ ≤ 4 * 6 := by
            have hh := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant ⌊y⌋₊
            have hγ := Real.eulerMascheroniConstant_lt_two_thirds
            have hfl_le : (⌊y⌋₊ : ℝ) ≤ Real.exp 4 := (Nat.floor_le (by linarith)).trans hbig.le
            have hlog_fl : Real.log ((⌊y⌋₊ : ℝ) + 1) ≤ 5 := by
              have h1 : (1 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
              calc Real.log ((⌊y⌋₊ : ℝ) + 1) ≤ Real.log (2 * Real.exp 4) :=
                    Real.log_le_log (by positivity) (by linarith)
                _ = Real.log 2 + 4 := by
                    rw [Real.log_mul two_ne_zero (Real.exp_pos 4).ne', Real.log_exp]
                _ ≤ 5 := by linarith [Real.log_two_lt_d9]
            simp only [Real.eulerMascheroniSeq] at hh
            linarith
        _ = 24 := by norm_num
    have hγ_lo := Real.one_half_lt_eulerMascheroniConstant
    have hγ_hi := Real.eulerMascheroniConstant_lt_two_thirds
    have habs_le : |(∑ d ∈ Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
        (Real.log y - Real.eulerMascheroniConstant)| ≤ 25 := by
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    calc |(∑ d ∈ Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
            (Real.log y - Real.eulerMascheroniConstant)|
        ≤ 25 := habs_le
      _ ≤ 200 / Real.log y := (le_div_iff₀ hlogy_pos).mpr (by linarith)
      _ ≤ max (12 * C₂ + 30) 200 / Real.log y :=
          div_le_div_of_nonneg_right (le_max_right _ _) hlogy_pos.le

private lemma sum_Icc_vonMangoldt_div_eq_sum_primesLE (Y : ℕ) :
    ∑ d ∈ Icc 1 Y, ArithmeticFunction.vonMangoldt d / (d : ℝ) =
      ∑ p ∈ Nat.primesLE Y,
        Real.log (p : ℝ) * ∑ k ∈ Icc 1 (Nat.log p Y), 1 / ((p : ℝ) ^ k) := by
  let T := (Nat.primesLE Y).sigma fun p ↦ Icc 1 (Nat.log p Y)
  let emb : (Σ _ : ℕ, ℕ) → ℕ := fun x ↦ x.1 ^ x.2
  have hinj : ∀ x₁ ∈ T, ∀ x₂ ∈ T, emb x₁ = emb x₂ → x₁ = x₂ := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    rcases mem_sigma.mp hx₁ with ⟨hp₁, hk₁⟩; rcases mem_sigma.mp hx₂ with ⟨hp₂, _⟩
    have hpr₁ := (Nat.mem_primesLE.mp hp₁).2; have hpr₂ := (Nat.mem_primesLE.mp hp₂).2
    have ha₁ : 1 ≤ x₁.2 := (mem_Icc.mp hk₁).1
    dsimp only [emb] at heq
    have heq1 : x₁.1 = x₂.1 := ((hpr₂.dvd_iff_eq hpr₁.ne_one).mp
      (hpr₁.dvd_of_dvd_pow (heq ▸ dvd_pow_self x₁.1 (by omega)))).symm
    rcases x₁ with ⟨p₁, k₁⟩; rcases x₂ with ⟨p₂, k₂⟩
    dsimp only at heq1 heq; subst heq1
    exact Sigma.ext rfl (heq_of_eq (Nat.pow_right_injective hpr₁.two_le heq))
  have hmaps : T.image emb ⊆ Icc 1 Y := by
    intro d hd; rcases mem_image.mp hd with ⟨⟨p, k⟩, hpk, rfl⟩
    rcases mem_sigma.mp hpk with ⟨hp, hk⟩
    have hpr := (Nat.mem_primesLE.mp hp).2
    have hY0 : Y ≠ 0 := by have := (Nat.mem_primesLE.mp hp).1; have := hpr.two_le; omega
    exact mem_Icc.mpr ⟨Nat.one_le_pow k p hpr.pos,
      (Nat.pow_le_pow_right hpr.pos (mem_Icc.mp hk).2).trans (Nat.pow_log_le_self p hY0)⟩
  have hsupp : ∀ d ∈ Icc 1 Y, d ∉ T.image emb → ArithmeticFunction.vonMangoldt d / (d : ℝ) = 0 := by
    intro d hd hnot
    by_cases hpp : IsPrimePow d
    · exfalso; apply hnot; rw [mem_image]
      rcases hpp with ⟨p, k, hpr, hk, rfl⟩
      have hpr' : p.Prime := Nat.prime_iff.mpr hpr
      have hdY : p ^ k ≤ Y := (mem_Icc.mp hd).2
      have hpY : p ≤ Y := (Nat.le_self_pow (by omega : k ≠ 0) p).trans hdY
      exact ⟨⟨p, k⟩, mem_sigma.mpr ⟨Nat.mem_primesLE.mpr ⟨hpY, hpr'⟩,
        mem_Icc.mpr ⟨hk, Nat.le_log_of_pow_le hpr'.one_lt hdY⟩⟩, rfl⟩
    · simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
  rw [← sum_subset hmaps hsupp, sum_image hinj, sum_sigma]
  refine sum_congr rfl fun p hp ↦ ?_
  have hpr := (Nat.mem_primesLE.mp hp).2
  rw [mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
  dsimp only [emb]
  rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
    ArithmeticFunction.vonMangoldt_apply_prime hpr, Nat.cast_pow, mul_one_div]

/-- **Mertens' first theorem for $\sum_{p \le y} \frac{\log p}{p - 1}$ with exact constant
$-\gamma$**: there exists $C > 0$ such that for all $y \ge 2$,
$\bigl|\sum_{p \le y} \frac{\log p}{p - 1} - (\log y - \gamma)\bigr| \le \frac{C}{\log y}$. -/
theorem exists_abs_sum_primesLE_log_div_sub_one_sub_log_add_gamma_le :
    ∃ C > 0, ∀ y : ℝ, 2 ≤ y →
      |(∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) / ((p : ℝ) - 1)) -
          (Real.log y - Real.eulerMascheroniConstant)| ≤ C / Real.log y := by
  obtain ⟨C₁, hC₁, hΛ⟩ := exists_abs_sum_vonMangoldt_div_sub_log_add_gamma_le
  refine ⟨C₁ + 40, by positivity, fun y hy ↦ ?_⟩
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  let Y : ℕ := ⌊y⌋₊
  have hY2 : 2 ≤ Y := Nat.le_floor hy
  have hYR_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hdiff_eq : (∑ p ∈ Nat.primesLE Y, Real.log (p : ℝ) / ((p : ℝ) - 1)) -
      (∑ d ∈ Icc 1 Y, ArithmeticFunction.vonMangoldt d / (d : ℝ)) =
      ∑ p ∈ Nat.primesLE Y,
        Real.log (p : ℝ) / ((p : ℝ) ^ (Nat.log p Y) * ((p : ℝ) - 1)) := by
    rw [sum_Icc_vonMangoldt_div_eq_sum_primesLE Y, ← sum_sub_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    have hpr := (Nat.mem_primesLE.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have hgeom : ∀ m : ℕ, ∑ k ∈ Icc 1 m, 1 / ((p : ℝ) ^ k) =
        1 / ((p : ℝ) - 1) - 1 / ((p : ℝ) ^ m * ((p : ℝ) - 1)) := by
      intro m; induction m with
      | zero => simp
      | succ r ih =>
        rw [sum_Icc_succ_top (by omega), ih, pow_succ]
        field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0),
          pow_ne_zero r (by linarith : (p : ℝ) ≠ 0)]
        ring
    rw [hgeom (Nat.log p Y)]; ring
  have hdiff_nn : 0 ≤ (∑ p ∈ Nat.primesLE Y, Real.log (p : ℝ) / ((p : ℝ) - 1)) -
      (∑ d ∈ Icc 1 Y, ArithmeticFunction.vonMangoldt d / (d : ℝ)) := by
    rw [hdiff_eq]
    refine sum_nonneg fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have hden : 0 ≤ (p : ℝ) ^ (Nat.log p Y) * ((p : ℝ) - 1) :=
      mul_nonneg (pow_nonneg (by linarith) _) (by linarith)
    exact div_nonneg (Real.log_nonneg (by linarith)) hden
  have hdiff_le : (∑ p ∈ Nat.primesLE Y, Real.log (p : ℝ) / ((p : ℝ) - 1)) -
      (∑ d ∈ Icc 1 Y, ArithmeticFunction.vonMangoldt d / (d : ℝ)) ≤ 40 / Real.log y := by
    rw [hdiff_eq]
    let S₁ := (Nat.primesLE Y).filter (fun p : ℕ ↦ (p : ℝ) ≤ Real.sqrt (Y : ℝ))
    let S₂ := (Nat.primesLE Y).filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ Real.sqrt (Y : ℝ))
    have hpart : ∑ p ∈ Nat.primesLE Y,
        Real.log (p : ℝ) / ((p : ℝ) ^ (Nat.log p Y) * ((p : ℝ) - 1)) =
        (∑ p ∈ S₁, Real.log (p : ℝ) / ((p : ℝ) ^ (Nat.log p Y) * ((p : ℝ) - 1))) +
        ∑ p ∈ S₂, Real.log (p : ℝ) / ((p : ℝ) ^ (Nat.log p Y) * ((p : ℝ) - 1)) :=
      (sum_filter_add_sum_filter_not (Nat.primesLE Y)
        (fun p ↦ (p : ℝ) ≤ Real.sqrt (Y : ℝ)) _).symm
    have hS₁ : ∑ p ∈ S₁, Real.log (p : ℝ) / ((p : ℝ) ^ (Nat.log p Y) * ((p : ℝ) - 1)) ≤
        4 / Real.sqrt (Y : ℝ) := by
      have hterm : ∀ p ∈ S₁,
          Real.log (p : ℝ) / ((p : ℝ) ^ (Nat.log p Y) * ((p : ℝ) - 1)) ≤
            (2 / (Y : ℝ)) * Real.log (p : ℝ) := fun p hp ↦ by
        have hpr := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        have hpow_gt : (Y : ℝ) < (p : ℝ) ^ (Nat.log p Y + 1) := by
          exact_mod_cast Nat.lt_pow_succ_log_self hpr.one_lt Y
        have hden : (Y : ℝ) / 2 ≤ (p : ℝ) ^ (Nat.log p Y) * ((p : ℝ) - 1) := by
          rw [pow_succ] at hpow_gt
          have h1 : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
          calc (Y : ℝ) / 2 ≤ (p : ℝ) ^ (Nat.log p Y) * (p : ℝ) / 2 := by linarith
            _ = (p : ℝ) ^ (Nat.log p Y) * ((p : ℝ) / 2) := by ring
            _ ≤ (p : ℝ) ^ (Nat.log p Y) * ((p : ℝ) - 1) :=
                mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) _)
        calc Real.log (p : ℝ) / ((p : ℝ) ^ (Nat.log p Y) * ((p : ℝ) - 1))
            ≤ Real.log (p : ℝ) / ((Y : ℝ) / 2) :=
              div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by positivity) hden
          _ = (2 / (Y : ℝ)) * Real.log (p : ℝ) := by ring
      have hsub : S₁ ⊆ Nat.primesLE ⌊Real.sqrt (Y : ℝ)⌋₊ := fun p hp ↦ by
        rcases mem_filter.mp hp with ⟨hpY, hpsq⟩
        exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hpsq, (Nat.mem_primesLE.mp hpY).2⟩
      calc _ ≤ (2 / (Y : ℝ)) * ∑ p ∈ S₁, Real.log (p : ℝ) :=
            (sum_le_sum hterm).trans_eq (mul_sum _ _ _).symm
        _ ≤ (2 / (Y : ℝ)) * ∑ p ∈ Nat.primesLE ⌊Real.sqrt (Y : ℝ)⌋₊, Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ Real.log_natCast_nonneg p)
              (by positivity)
        _ ≤ (2 / (Y : ℝ)) * (2 * Real.sqrt (Y : ℝ)) := by
            have hth : ∑ p ∈ Nat.primesLE ⌊Real.sqrt (Y : ℝ)⌋₊, Real.log (p : ℝ) ≤
                2 * Real.sqrt (Y : ℝ) := by
              have h1 : ∑ p ∈ Nat.primesLE ⌊Real.sqrt (Y : ℝ)⌋₊, Real.log (p : ℝ) =
                  Chebyshev.theta (Real.sqrt (Y : ℝ)) := by
                rw [Chebyshev.theta_eq_sum_Icc]
                refine sum_congr ?_ fun _ _ ↦ rfl
                ext p; simp only [Nat.mem_primesLE, mem_filter, mem_Icc]
                exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨Nat.zero_le p, h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
              rw [h1]
              exact (Chebyshev.theta_le_log4_mul_x (Real.sqrt_nonneg _)).trans
                (mul_le_mul_of_nonneg_right log_four_le_two (Real.sqrt_nonneg _))
            exact mul_le_mul_of_nonneg_left hth (by positivity)
        _ = 4 / Real.sqrt (Y : ℝ) := by
            have hsq : Real.sqrt (Y : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hYR_pos).ne'
            field_simp [hYR_pos.ne', hsq]; rw [Real.sq_sqrt hYR_pos.le]; ring
    have hS₂ : ∑ p ∈ S₂, Real.log (p : ℝ) / ((p : ℝ) ^ (Nat.log p Y) * ((p : ℝ) - 1)) ≤
        16 / Real.sqrt (Y : ℝ) := by
      have hterm : ∀ p ∈ S₂,
          Real.log (p : ℝ) / ((p : ℝ) ^ (Nat.log p Y) * ((p : ℝ) - 1)) ≤
            2 * (if p.Prime ∧ Real.sqrt (Y : ℝ) < (p : ℝ) then
              Real.log (p : ℝ) / (p : ℝ) ^ 2 else 0) := fun p hp ↦ by
        rcases mem_filter.mp hp with ⟨hpY, hgt⟩
        have hpr := (Nat.mem_primesLE.mp hpY).2
        have hgt' : Real.sqrt (Y : ℝ) < (p : ℝ) := not_le.mp hgt
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        have hlog1 : 1 ≤ Nat.log p Y :=
          Nat.le_log_of_pow_le hpr.one_lt (by simpa using (Nat.mem_primesLE.mp hpY).1)
        have hpow_ge : (p : ℝ) ≤ (p : ℝ) ^ (Nat.log p Y) := by
          calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (p : ℝ) ^ (Nat.log p Y) := pow_le_pow_right₀ (by linarith) hlog1
        have hden : (p : ℝ) ^ 2 / 2 ≤ (p : ℝ) ^ (Nat.log p Y) * ((p : ℝ) - 1) := by
          have h1 : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
          calc (p : ℝ) ^ 2 / 2 = (p : ℝ) * ((p : ℝ) / 2) := by ring
            _ ≤ (p : ℝ) ^ (Nat.log p Y) * ((p : ℝ) - 1) :=
                mul_le_mul hpow_ge h1 (by positivity) (pow_nonneg (by linarith) _)
        simp only [hpr, hgt', and_self, ↓reduceIte]
        calc Real.log (p : ℝ) / ((p : ℝ) ^ (Nat.log p Y) * ((p : ℝ) - 1))
            ≤ Real.log (p : ℝ) / ((p : ℝ) ^ 2 / 2) :=
              div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by positivity) hden
          _ = 2 * (Real.log (p : ℝ) / (p : ℝ) ^ 2) := by ring
      have hsq_ge : 1 ≤ Real.sqrt (Y : ℝ) := by
        rw [Real.le_sqrt zero_le_one hYR_pos.le]; norm_num; exact_mod_cast (by omega : 1 ≤ Y)
      calc _ ≤ 2 * ∑ p ∈ S₂,
              (if p.Prime ∧ Real.sqrt (Y : ℝ) < (p : ℝ) then
                Real.log (p : ℝ) / (p : ℝ) ^ 2 else 0) :=
            (sum_le_sum hterm).trans_eq (mul_sum _ _ _).symm
        _ ≤ 2 * ∑' p : ℕ,
              (if p.Prime ∧ Real.sqrt (Y : ℝ) < (p : ℝ) then
                Real.log (p : ℝ) / (p : ℝ) ^ 2 else 0) :=
            mul_le_mul_of_nonneg_left
              ((ArithmeticFunction.summable_prime_gt_log_div_sq (Real.sqrt (Y : ℝ))).sum_le_tsum S₂
                fun _ _ ↦ by split_ifs <;> positivity) zero_le_two
        _ ≤ 2 * (4 * Real.log 4 / Real.sqrt (Y : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (ArithmeticFunction.tsum_prime_gt_log_div_sq_le (by linarith)) zero_le_two
        _ ≤ 16 / Real.sqrt (Y : ℝ) := by
            rw [show 2 * (4 * Real.log 4 / Real.sqrt (Y : ℝ)) =
              (8 * Real.log 4) / Real.sqrt (Y : ℝ) by ring]
            exact div_le_div_of_nonneg_right (by linarith [log_four_le_two]) (Real.sqrt_nonneg _)
    have hlogy_le_sq : Real.log y ≤ 2 * Real.sqrt (Y : ℝ) := by
      have hy_le : y ≤ 2 * (Y : ℝ) := by
        have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
        linarith [Nat.lt_floor_add_one y]
      have hlog_sq := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hYR_pos)
      rw [Real.log_sqrt hYR_pos.le] at hlog_sq
      calc Real.log y ≤ Real.log (2 * (Y : ℝ)) := Real.log_le_log (by linarith) hy_le
        _ = Real.log 2 + Real.log (Y : ℝ) := Real.log_mul two_ne_zero hYR_pos.ne'
        _ ≤ 2 * Real.sqrt (Y : ℝ) := by linarith [Real.log_two_lt_d9]
    have h20 : 20 / Real.sqrt (Y : ℝ) ≤ 40 / Real.log y := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hYR_pos) hlogy_pos]; linarith
    have hadd : 4 / Real.sqrt (Y : ℝ) + 16 / Real.sqrt (Y : ℝ) = 20 / Real.sqrt (Y : ℝ) := by ring
    rw [hpart]; linarith
  have htri := abs_add_le
    ((∑ d ∈ Icc 1 Y, ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
      (Real.log y - Real.eulerMascheroniConstant))
    ((∑ p ∈ Nat.primesLE Y, Real.log (p : ℝ) / ((p : ℝ) - 1)) -
      (∑ d ∈ Icc 1 Y, ArithmeticFunction.vonMangoldt d / (d : ℝ)))
  rw [show (∑ d ∈ Icc 1 Y, ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
      (Real.log y - Real.eulerMascheroniConstant) +
      ((∑ p ∈ Nat.primesLE Y, Real.log (p : ℝ) / ((p : ℝ) - 1)) -
        (∑ d ∈ Icc 1 Y, ArithmeticFunction.vonMangoldt d / (d : ℝ))) =
    (∑ p ∈ Nat.primesLE Y, Real.log (p : ℝ) / ((p : ℝ) - 1)) -
      (Real.log y - Real.eulerMascheroniConstant) by ring,
    abs_of_nonneg hdiff_nn] at htri
  have h1 := hΛ y hy
  linarith [show (C₁ + 40) / Real.log y = C₁ / Real.log y + 40 / Real.log y by ring]

end PaperLib.Nat

