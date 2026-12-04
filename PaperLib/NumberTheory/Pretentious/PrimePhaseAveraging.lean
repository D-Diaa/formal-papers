module

public import PaperLib.NumberTheory.Pretentious.Basic

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Periodic Prime-Phase Averaging, Cosine Repulsion, and Sine Prime-Sum Bounds

Unconditional (under standard Lean axioms) prime-sum averaging estimates derived from the classical
Prime Number
Theorem (`Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log`) and Euler–Abel summation:

1. `Pretentious.exists_cos_repulsion_distanceSqOn_ge`: the $1 - 2/\pi$ cosine-repulsion lower
   bound
   $$\mathbb{D}^2(f, n^{it_1}; z, x) + \mathbb{D}^2(f, n^{it_2}; z, x) \ge
     2\Bigl(1 - \frac{2}{\pi}\Bigr)\log\frac{\log x}{\log z} - C$$
   whenever
   $\log z \ge \max(2, 2\pi / |t_2 - t_1|, c (\log(2 + |t_2 - t_1|) + \log(\log x + 2))^2)$.
2. `Pretentious.exists_sin_diff_prime_sum_le`: the $4/\pi$ sine prime-sum upper bound
   $$\sum_{z < p \le x} \frac{\|p^{it_1} - p^{it_2}\|}{p} \le
     \frac{4}{\pi}\log\frac{\log x}{\log z} + C$$
   whenever $\log z \ge \max(2, c (\log(2 + |t_2 - t_1|) + \log(\log x + 2))^2)$.

## Main declarations

* `Pretentious.exists_cos_repulsion_distanceSqOn_ge`
* `Pretentious.exists_sin_diff_prime_sum_le`
-/

@[expose] public section

open Complex Real Filter Finset MeasureTheory
open scoped BigOperators Topology ComplexConjugate

namespace Pretentious

section PeriodicPrimeAveraging

private lemma primesInRange_self_empty (a : ℝ) : primesInRange a a = ∅ := by
  ext p; simp only [mem_primesInRange, Finset.notMem_empty, iff_false, not_and]
  intro _ h1 h2; linarith

private lemma primesInRange_split {A B C : ℝ} (hAB : A ≤ B) (hBC : B ≤ C) (φ : ℕ → ℝ) :
    ∑ p ∈ primesInRange A C, φ p =
      ∑ p ∈ primesInRange A B, φ p + ∑ p ∈ primesInRange B C, φ p := by
  rw [← primesInRange_union_primesInRange hAB hBC,
    Finset.sum_union (disjoint_primesInRange A B C)]

private lemma theta_nat_sub_theta_pred {n : ℕ} (hn : 1 ≤ n) :
    Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ) =
      if n.Prime then Real.log (n : ℝ) else 0 := by
  rw [Chebyshev.theta, Chebyshev.theta, Nat.floor_natCast, Nat.floor_natCast]
  have hIoc : Finset.Ioc 0 n = insert n (Finset.Ioc 0 (n - 1)) := by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  have hmem : n ∉ Finset.Ioc 0 (n - 1) := by simp
  rw [hIoc, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.sum_insert (fun h ↦ hmem (Finset.mem_filter.mp h).1)]
    ring
  · ring

private lemma sum_Ioc_eq_Ico_succ (M_lo M_hi : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc M_lo M_hi, f n = ∑ n ∈ Ico M_lo M_hi, f (n + 1) := by
  refine sum_bij (fun n _ ↦ n - 1) ?_ ?_ ?_ ?_
  · intro n hn; rcases mem_Ioc.mp hn with ⟨h1, h2⟩; exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    have h1 := (mem_Ioc.mp hn₁).1; have h2 := (mem_Ioc.mp hn₂).1; omega
  · intro m hm; rcases mem_Ico.mp hm with ⟨h1, h2⟩
    exact ⟨m + 1, mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro n hn; rw [show n - 1 + 1 = n by have := (mem_Ioc.mp hn).1; omega]

private lemma Ioc_add_succ_insert (a k : ℕ) :
    Ioc a (a + (k + 1)) = insert (a + k + 1) (Ioc a (a + k)) := by
  ext x; simp only [mem_Ioc, mem_insert]; omega

private lemma Ico_add_succ_insert (a k : ℕ) :
    Ico a (a + (k + 1)) = insert (a + k) (Ico a (a + k)) := by
  ext x; simp only [mem_Ico, mem_insert]; omega

private lemma abel_theta_Ioc (M_lo M_hi : ℕ) (hM : M_lo ≤ M_hi) :
    ∑ n ∈ Ioc M_lo M_hi,
      (Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ)) / (n : ℝ) =
    Chebyshev.theta (M_hi : ℝ) / (M_hi : ℝ) - Chebyshev.theta (M_lo : ℝ) / (M_lo : ℝ) +
      ∑ n ∈ Ico M_lo M_hi,
        Chebyshev.theta (n : ℝ) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
  obtain ⟨k, rfl⟩ : ∃ k, M_hi = M_lo + k := ⟨M_hi - M_lo, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Ioc_add_succ_insert, sum_insert (by simp), Ico_add_succ_insert, sum_insert (by simp),
      ih (by omega), show M_lo + k + 1 - 1 = M_lo + k by omega,
      show ((M_lo + (k + 1) : ℕ) : ℝ) = ((M_lo + k + 1 : ℕ) : ℝ) by push_cast; ring]
    ring

private lemma sum_Ioc_one_div_eq_abel (M_lo M_hi : ℕ) (hMlo : 1 ≤ M_lo) (hM : M_lo ≤ M_hi) :
    ∑ n ∈ Ioc M_lo M_hi, (1 : ℝ) / (n : ℝ) =
    ∑ n ∈ Ico M_lo M_hi, (n : ℝ) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
  obtain ⟨k, rfl⟩ : ∃ k, M_hi = M_lo + k := ⟨M_hi - M_lo, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Ioc_add_succ_insert, sum_insert (by simp), Ico_add_succ_insert, sum_insert (by simp),
      ih (by omega)]
    have hMk : ((M_lo + k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hMk1 : ((M_lo + k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : ((M_lo + k : ℕ) : ℝ) + 1 = ((M_lo + k + 1 : ℕ) : ℝ) := by push_cast; ring
    field_simp [hMk, hMk1]; rw [← h2]; ring

private lemma sum_Ico_log_nat_div (M_lo M_hi : ℕ) (hMlo : 1 ≤ M_lo) (hM : M_lo ≤ M_hi) :
    ∑ n ∈ Ico M_lo M_hi, Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) =
      Real.log ((M_hi : ℝ) / (M_lo : ℝ)) := by
  have hMlo_pos : (0 : ℝ) < M_lo := Nat.cast_pos.mpr hMlo
  obtain ⟨k, rfl⟩ : ∃ k, M_hi = M_lo + k := ⟨M_hi - M_lo, by omega⟩
  induction k with
  | zero => simp [div_self hMlo_pos.ne']
  | succ k ih =>
    have hk_pos : (0 : ℝ) < ((M_lo + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((M_lo + k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Ico_add_succ_insert, sum_insert (by simp), ih (by omega),
      show M_lo + (k + 1) = M_lo + k + 1 by omega,
      ← Real.log_mul (div_pos hk1_pos hk_pos).ne' (div_pos hk_pos hMlo_pos).ne',
      div_mul_div_cancel₀ hk_pos.ne']

private lemma abs_sum_Ioc_one_div_sub_log_le {A B : ℝ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    |∑ n ∈ Ioc ⌊A⌋₊ ⌊B⌋₊, (1 : ℝ) / (n : ℝ) - Real.log (B / A)| ≤ 6 / A := by
  set N_A : ℕ := ⌊A⌋₊
  set N_B : ℕ := ⌊B⌋₊
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by linarith
  have hB2 : 2 ≤ B := hA.trans hAB
  have hNA_ge1 : 1 ≤ N_A := Nat.le_floor (by norm_num; linarith)
  have hNA_le_NB : N_A ≤ N_B := Nat.floor_mono hAB
  have hNA_pos : (0 : ℝ) < N_A := Nat.cast_pos.mpr hNA_ge1
  have hNB_pos : (0 : ℝ) < N_B := Nat.cast_pos.mpr (hNA_ge1.trans hNA_le_NB)
  have hNA_gt_half : A / 2 ≤ (N_A : ℝ) := by
    have := Nat.lt_floor_add_one A
    have : (1 : ℝ) ≤ (N_A : ℝ) := Nat.one_le_cast.mpr hNA_ge1
    linarith
  have hlog_step : ∀ n : ℕ, 1 ≤ n →
      ((n + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ∧
        Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ (n : ℝ)⁻¹ := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hlo : 1 - (n : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
        Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn1_pos hn_pos)
      rwa [inv_div] at h1
    have hhi := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
    refine ⟨le_trans (le_of_eq ?_) hlo, hhi.trans (le_of_eq ?_)⟩
    · rw [hcast]; field_simp [hn1_pos.ne']; ring
    · rw [hcast]; field_simp [hn_pos.ne']; ring
  have hIoc_eq : ∑ n ∈ Ioc N_A N_B, (1 : ℝ) / (n : ℝ) =
      ∑ n ∈ Ico N_A N_B, ((n + 1 : ℕ) : ℝ)⁻¹ := by
    simpa [one_div] using sum_Ioc_eq_Ico_succ N_A N_B (fun n ↦ (1 : ℝ) / (n : ℝ))
  have hlo_sum : ∑ n ∈ Ioc N_A N_B, (1 : ℝ) / (n : ℝ) ≤
      Real.log ((N_B : ℝ) / (N_A : ℝ)) := by
    rw [hIoc_eq, ← sum_Ico_log_nat_div N_A N_B hNA_ge1 hNA_le_NB]
    exact sum_le_sum fun n hn ↦ (hlog_step n (hNA_ge1.trans (mem_Ico.mp hn).1)).1
  have hhi_sum : Real.log ((N_B : ℝ) / (N_A : ℝ)) ≤
      ∑ n ∈ Ioc N_A N_B, (1 : ℝ) / (n : ℝ) + (N_A : ℝ)⁻¹ := by
    have h1 : Real.log ((N_B : ℝ) / (N_A : ℝ)) ≤
        ∑ n ∈ Ico N_A N_B, (n : ℝ)⁻¹ := by
      rw [← sum_Ico_log_nat_div N_A N_B hNA_ge1 hNA_le_NB]
      exact sum_le_sum fun n hn ↦ (hlog_step n (hNA_ge1.trans (mem_Ico.mp hn).1)).2
    have htele : ∀ M_lo M_hi : ℕ, 1 ≤ M_lo → M_lo ≤ M_hi →
        ∑ n ∈ Ico M_lo M_hi, ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) ≤
          (M_lo : ℝ)⁻¹ := fun M_lo M_hi _ hM ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, M_hi = M_lo + k := ⟨M_hi - M_lo, by omega⟩
      have hte : ∑ n ∈ Ico M_lo (M_lo + k), ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) =
          (M_lo : ℝ)⁻¹ - ((M_lo + k : ℕ) : ℝ)⁻¹ := by
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Ico_add_succ_insert, sum_insert (by simp), ihk (by omega),
            show M_lo + (k + 1) = M_lo + k + 1 by omega]; ring
      rw [hte]; linarith [show (0 : ℝ) ≤ ((M_lo + k : ℕ) : ℝ)⁻¹ by positivity]
    have hdiff := htele N_A N_B hNA_ge1 hNA_le_NB
    rw [sum_sub_distrib, ← hIoc_eq] at hdiff; linarith
  have hlog_floor : ∀ {u : ℝ}, 2 ≤ u → |Real.log ((⌊u⌋₊ : ℝ) / u)| ≤ 2 / u :=
    fun {u} hu ↦ by
    have hu_pos : 0 < u := by linarith
    have hfl_gt : u / 2 ≤ (⌊u⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one u
      have : (1 : ℝ) ≤ (⌊u⌋₊ : ℝ) :=
        Nat.one_le_cast.mpr (Nat.le_floor (by norm_num; linarith))
      linarith
    have hq_pos : 0 < (⌊u⌋₊ : ℝ) / u := div_pos (by linarith) hu_pos
    have hq_le1 : (⌊u⌋₊ : ℝ) / u ≤ 1 := (div_le_one hu_pos).mpr (Nat.floor_le hu_pos.le)
    have hneg : Real.log ((⌊u⌋₊ : ℝ) / u) ≤ 0 := Real.log_nonpos hq_pos.le hq_le1
    have hlow : -(2 / u) ≤ Real.log ((⌊u⌋₊ : ℝ) / u) := by
      have h1 := Real.one_sub_inv_le_log_of_pos hq_pos
      have h2 : 1 - ((⌊u⌋₊ : ℝ) / u)⁻¹ =
          -(u - (⌊u⌋₊ : ℝ)) / (⌊u⌋₊ : ℝ) := by
        field_simp [hu_pos.ne', (by linarith : (⌊u⌋₊ : ℝ) ≠ 0)]; ring
      rw [h2, neg_div] at h1
      have h4 : (u - (⌊u⌋₊ : ℝ)) / (⌊u⌋₊ : ℝ) ≤ 1 / (u / 2) :=
        div_le_div₀ zero_le_one (by linarith [Nat.lt_floor_add_one u]) (by linarith) hfl_gt
      rw [one_div_div] at h4; linarith
    rw [abs_of_nonpos hneg]; linarith
  have hlog_err : |Real.log ((N_B : ℝ) / (N_A : ℝ)) - Real.log (B / A)| ≤ 2 / B + 2 / A := by
    have heq : Real.log ((N_B : ℝ) / (N_A : ℝ)) - Real.log (B / A) =
        Real.log ((N_B : ℝ) / B) - Real.log ((N_A : ℝ) / A) := by
      rw [Real.log_div hNB_pos.ne' hNA_pos.ne', Real.log_div hB_pos.ne' hA_pos.ne',
        Real.log_div hNB_pos.ne' hB_pos.ne', Real.log_div hNA_pos.ne' hA_pos.ne']; ring
    rw [heq]; exact (abs_sub _ _).trans (add_le_add (hlog_floor hB2) (hlog_floor hA))
  have hNA_inv : (N_A : ℝ)⁻¹ ≤ 2 / A := by
    have h1 := inv_anti₀ (by linarith) hNA_gt_half; rwa [inv_div] at h1
  have h2B : 2 / B ≤ 2 / A := by gcongr
  have hpart1 :
      |∑ n ∈ Ioc N_A N_B, (1 : ℝ) / (n : ℝ) - Real.log ((N_B : ℝ) / (N_A : ℝ))| ≤
        (N_A : ℝ)⁻¹ := abs_le.mpr ⟨by linarith, by linarith⟩
  calc |∑ n ∈ Ioc N_A N_B, (1 : ℝ) / (n : ℝ) - Real.log (B / A)|
      ≤ |∑ n ∈ Ioc N_A N_B, (1 : ℝ) / (n : ℝ) - Real.log ((N_B : ℝ) / (N_A : ℝ))| +
          |Real.log ((N_B : ℝ) / (N_A : ℝ)) - Real.log (B / A)| := abs_sub_le _ _ _
    _ ≤ 2 / A + (2 / A + 2 / A) := by linarith [hpart1, hlog_err]
    _ = 6 / A := by ring

private lemma abs_sum_primesInRange_log_div_sub_log_le :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ {A B : ℝ}, 2 ≤ A → A ≤ B →
      |∑ p ∈ primesInRange A B, Real.log (p : ℝ) / (p : ℝ) - Real.log (B / A)| ≤
        C₀ * (1 + Real.log (B / A)) * Real.exp (-c₀ * Real.sqrt (Real.log A)) := by
  obtain ⟨c₀, C₁, hc₀, hC₁, htheta⟩ :=
    Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log
  let K_inv : ℝ := Real.exp (c₀ ^ 2 / 4)
  let K_c : ℝ := Real.exp c₀
  let C₀ : ℝ := C₁ * K_c + C₁ * K_c + C₁ * K_c * (1 + 6 * K_inv) + 6 * K_inv
  refine ⟨c₀, C₀, hc₀, by positivity, fun {A B} hA hAB ↦ ?_⟩
  set N_A : ℕ := ⌊A⌋₊
  set N_B : ℕ := ⌊B⌋₊
  have hNA_ge2 : 2 ≤ N_A := Nat.le_floor (by exact_mod_cast hA)
  have hNA_le_NB : N_A ≤ N_B := Nat.floor_mono hAB
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by linarith
  let E_A : ℝ := Real.exp (-c₀ * Real.sqrt (Real.log A))
  have hE_pos : 0 < E_A := Real.exp_pos _
  have hE_le1 : E_A ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₀.le) (Real.sqrt_nonneg _))
  have hA_inv : A⁻¹ ≤ K_inv * E_A := by
    have hlu : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
    have hsq : 0 ≤ (Real.sqrt (Real.log A) - c₀ / 2) ^ 2 := sq_nonneg _
    have hsqrt_sq : Real.sqrt (Real.log A) ^ 2 = Real.log A := Real.sq_sqrt hlu
    calc A⁻¹ = Real.exp (-Real.log A) := by rw [Real.exp_neg, Real.exp_log hA_pos]
      _ ≤ Real.exp (c₀ ^ 2 / 4 - c₀ * Real.sqrt (Real.log A)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = K_inv * E_A := by rw [sub_eq_add_neg, Real.exp_add, ← neg_mul]
  have hNA_pos : (0 : ℝ) < N_A := Nat.cast_pos.mpr (by omega)
  have hNB_pos : (0 : ℝ) < N_B := Nat.cast_pos.mpr (by omega)
  have hsum_eq : ∑ p ∈ primesInRange A B, Real.log (p : ℝ) / (p : ℝ) =
      ∑ n ∈ Ioc N_A N_B,
        (Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ)) / (n : ℝ) := by
    have hP_sub : primesInRange A B ⊆ Ioc N_A N_B := fun p hp ↦ by
      rcases mem_primesInRange.mp hp with ⟨_, hpA, hpB⟩
      refine mem_Ioc.mpr ⟨?_, (Nat.le_floor_iff hB_pos.le).mpr hpB⟩
      by_contra hle; push Not at hle
      linarith [(Nat.cast_le.mpr hle).trans (Nat.floor_le hA_pos.le)]
    have hzero : ∀ n ∈ Ioc N_A N_B, n ∉ primesInRange A B →
        (Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ)) / (n : ℝ) = 0 := by
      intro n hn hnP
      rcases mem_Ioc.mp hn with ⟨hnA, hnB⟩
      have hn_not_prime : ¬ n.Prime := fun hp ↦ hnP <| mem_primesInRange.mpr ⟨hp, by
        have := Nat.lt_floor_add_one A
        have : (N_A : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnA
        linarith, (Nat.cast_le.mpr hnB).trans (Nat.floor_le hB_pos.le)⟩
      rw [theta_nat_sub_theta_pred (by omega),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hn_not_prime), zero_div]
    rw [← sum_subset hP_sub hzero]
    refine sum_congr rfl fun p hp ↦ ?_
    have hp_pr : p.Prime := (mem_primesInRange.mp hp).1
    rw [theta_nat_sub_theta_pred hp_pr.one_le, ite_eq_left_iff.mpr (fun h ↦ absurd hp_pr h)]
  have hrewrite :
      ∑ n ∈ Ioc N_A N_B,
        (Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ)) / (n : ℝ) -
      ∑ n ∈ Ioc N_A N_B, (1 : ℝ) / (n : ℝ) =
      (Chebyshev.theta (N_B : ℝ) - (N_B : ℝ)) / (N_B : ℝ) -
      (Chebyshev.theta (N_A : ℝ) - (N_A : ℝ)) / (N_A : ℝ) +
      ∑ n ∈ Ico N_A N_B,
        (Chebyshev.theta (n : ℝ) - (n : ℝ)) *
          ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
    rw [abel_theta_Ioc N_A N_B hNA_le_NB, sum_Ioc_one_div_eq_abel N_A N_B (by omega) hNA_le_NB]
    have hsum_sub :
        (∑ n ∈ Ico N_A N_B,
          Chebyshev.theta (n : ℝ) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)) -
        (∑ n ∈ Ico N_A N_B, (n : ℝ) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)) =
        ∑ n ∈ Ico N_A N_B,
          (Chebyshev.theta (n : ℝ) - (n : ℝ)) *
            ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun n _ ↦ by ring
    have hsplit : (Chebyshev.theta (N_B : ℝ) - (N_B : ℝ)) / (N_B : ℝ) -
        (Chebyshev.theta (N_A : ℝ) - (N_A : ℝ)) / (N_A : ℝ) =
        Chebyshev.theta (N_B : ℝ) / (N_B : ℝ) - Chebyshev.theta (N_A : ℝ) / (N_A : ℝ) -
          ((N_B : ℝ) / (N_B : ℝ) - (N_A : ℝ) / (N_A : ℝ)) := by ring
    rw [hsplit, div_self hNB_pos.ne', div_self hNA_pos.ne']; linarith
  have hE_NA : Real.exp (-c₀ * Real.sqrt (Real.log (N_A : ℝ))) ≤ K_c * E_A := by
    have hlog_le : Real.log A ≤ Real.log (N_A : ℝ) + 1 := by
      calc Real.log A ≤ Real.log ((N_A : ℝ) * 2) :=
            Real.log_le_log hA_pos (by linarith [Nat.lt_floor_add_one A])
        _ = Real.log (N_A : ℝ) + Real.log 2 := Real.log_mul hNA_pos.ne' two_ne_zero
        _ ≤ Real.log (N_A : ℝ) + 1 := by linarith [Real.log_two_lt_d9]
    have hsqrt_le : Real.sqrt (Real.log A) ≤ Real.sqrt (Real.log (N_A : ℝ)) + 1 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have := Real.sq_sqrt (Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ N_A)))
      nlinarith [Real.sqrt_nonneg (Real.log (N_A : ℝ))]
    rw [show K_c * E_A = Real.exp (c₀ + -c₀ * Real.sqrt (Real.log A)) from
      (Real.exp_add c₀ _).symm]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hbd_theta_B :
      |(Chebyshev.theta (N_B : ℝ) - (N_B : ℝ)) / (N_B : ℝ)| ≤ C₁ * K_c * E_A := by
    have hNB2 : (2 : ℝ) ≤ (N_B : ℝ) := by exact_mod_cast hNA_ge2.trans hNA_le_NB
    have hE_NB : Real.exp (-c₀ * Real.sqrt (Real.log (N_B : ℝ))) ≤ K_c * E_A := by
      refine le_trans (Real.exp_le_exp.mpr ?_) hE_NA
      have := Real.sqrt_le_sqrt (Real.log_le_log hNA_pos (Nat.cast_le.mpr hNA_le_NB))
      nlinarith
    rw [abs_div, abs_of_pos hNB_pos, div_le_iff₀ hNB_pos]
    calc |Chebyshev.theta (N_B : ℝ) - (N_B : ℝ)|
        ≤ C₁ * (N_B : ℝ) * Real.exp (-c₀ * Real.sqrt (Real.log (N_B : ℝ))) :=
          htheta _ hNB2
      _ ≤ C₁ * K_c * E_A * (N_B : ℝ) := by
          nlinarith [mul_le_mul_of_nonneg_left hE_NB (by positivity : 0 ≤ C₁ * (N_B : ℝ))]
  have hbd_theta_A :
      |(Chebyshev.theta (N_A : ℝ) - (N_A : ℝ)) / (N_A : ℝ)| ≤ C₁ * K_c * E_A := by
    rw [abs_div, abs_of_pos hNA_pos, div_le_iff₀ hNA_pos]
    calc |Chebyshev.theta (N_A : ℝ) - (N_A : ℝ)|
        ≤ C₁ * (N_A : ℝ) * Real.exp (-c₀ * Real.sqrt (Real.log (N_A : ℝ))) :=
          htheta _ (by exact_mod_cast hNA_ge2)
      _ ≤ C₁ * K_c * E_A * (N_A : ℝ) := by
          nlinarith [mul_le_mul_of_nonneg_left hE_NA (by positivity : 0 ≤ C₁ * (N_A : ℝ))]
  have hharm_err :
      |∑ n ∈ Ioc N_A N_B, (1 : ℝ) / (n : ℝ) - Real.log (B / A)| ≤ 6 * K_inv * E_A :=
    (abs_sum_Ioc_one_div_sub_log_le hA hAB).trans (by rw [div_eq_mul_inv]; nlinarith)
  have hharm_ub :
      ∑ n ∈ Ioc N_A N_B, (1 : ℝ) / (n : ℝ) ≤ Real.log (B / A) + 6 * K_inv := by
    have := (abs_le.mp hharm_err).2
    have := mul_le_of_le_one_right (show (0 : ℝ) ≤ 6 * K_inv by positivity) hE_le1
    linarith
  have hbd_sum_ico :
      |∑ n ∈ Ico N_A N_B,
        (Chebyshev.theta (n : ℝ) - (n : ℝ)) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)| ≤
        C₁ * K_c * (1 + 6 * K_inv) * (1 + Real.log (B / A)) * E_A := by
    have hterm_bd : ∀ n ∈ Ico N_A N_B,
        |(Chebyshev.theta (n : ℝ) - (n : ℝ)) *
            ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)| ≤
          C₁ * K_c * E_A * (1 / ((n + 1 : ℕ) : ℝ)) := fun n hn ↦ by
      rcases mem_Ico.mp hn with ⟨hnA, _⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hdiff_nn : 0 ≤ (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ :=
        sub_nonneg.mpr (inv_anti₀ hn_pos (by push_cast; linarith))
      have hmul_eq : (n : ℝ) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) =
          ((n + 1 : ℕ) : ℝ)⁻¹ := by
        rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
        field_simp [hn_pos.ne', (by linarith : (n : ℝ) + 1 ≠ 0)]; ring
      have hE_n : Real.exp (-c₀ * Real.sqrt (Real.log (n : ℝ))) ≤ K_c * E_A := by
        refine le_trans (Real.exp_le_exp.mpr ?_) hE_NA
        have := Real.sqrt_le_sqrt (Real.log_le_log hNA_pos (Nat.cast_le.mpr hnA))
        nlinarith
      have htheta_n : |Chebyshev.theta (n : ℝ) - (n : ℝ)| ≤ C₁ * (n : ℝ) * (K_c * E_A) :=
        (htheta n (by exact_mod_cast hNA_ge2.trans hnA)).trans (by gcongr)
      rw [abs_mul, abs_of_nonneg hdiff_nn]
      calc |Chebyshev.theta (n : ℝ) - (n : ℝ)| * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)
          ≤ (C₁ * (n : ℝ) * (K_c * E_A)) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right htheta_n hdiff_nn
        _ = C₁ * K_c * E_A *
            ((n : ℝ) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)) := by ring
        _ = C₁ * K_c * E_A * (1 / ((n + 1 : ℕ) : ℝ)) := by rw [hmul_eq, one_div]
    have hIoc_eq : ∑ n ∈ Ico N_A N_B, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) =
        ∑ n ∈ Ioc N_A N_B, (1 : ℝ) / (n : ℝ) :=
      (sum_Ioc_eq_Ico_succ N_A N_B (fun n ↦ (1 : ℝ) / (n : ℝ))).symm
    have hlog_ba_nn : 0 ≤ Real.log (B / A) := Real.log_nonneg ((one_le_div hA_pos).mpr hAB)
    have hK_prod : Real.log (B / A) + 6 * K_inv ≤
        (1 + 6 * K_inv) * (1 + Real.log (B / A)) := by
      have hK1 : 1 ≤ 1 + 6 * K_inv := by linarith [show 0 ≤ 6 * K_inv by positivity]
      nlinarith
    calc |∑ n ∈ Ico N_A N_B,
            (Chebyshev.theta (n : ℝ) - (n : ℝ)) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)|
        ≤ ∑ n ∈ Ico N_A N_B,
            |(Chebyshev.theta (n : ℝ) - (n : ℝ)) *
              ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Ico N_A N_B, C₁ * K_c * E_A * (1 / ((n + 1 : ℕ) : ℝ)) :=
          sum_le_sum hterm_bd
      _ = C₁ * K_c * E_A * ∑ n ∈ Ioc N_A N_B, (1 : ℝ) / (n : ℝ) := by
          rw [← mul_sum, hIoc_eq]
      _ ≤ C₁ * K_c * E_A * ((1 + 6 * K_inv) * (1 + Real.log (B / A))) := by
          exact mul_le_mul_of_nonneg_left (hharm_ub.trans hK_prod) (by positivity)
      _ = C₁ * K_c * (1 + 6 * K_inv) * (1 + Real.log (B / A)) * E_A := by ring
  have hlog_ba_nn : 0 ≤ Real.log (B / A) := Real.log_nonneg ((one_le_div hA_pos).mpr hAB)
  have hsplit_eq :
      ∑ p ∈ primesInRange A B, Real.log (p : ℝ) / (p : ℝ) - Real.log (B / A) =
      ((Chebyshev.theta (N_B : ℝ) - (N_B : ℝ)) / (N_B : ℝ) -
       (Chebyshev.theta (N_A : ℝ) - (N_A : ℝ)) / (N_A : ℝ) +
       ∑ n ∈ Ico N_A N_B,
         (Chebyshev.theta (n : ℝ) - (n : ℝ)) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)) +
      (∑ n ∈ Ioc N_A N_B, (1 : ℝ) / (n : ℝ) - Real.log (B / A)) := by
    rw [hsum_eq]; linarith
  have htri : |∑ p ∈ primesInRange A B, Real.log (p : ℝ) / (p : ℝ) - Real.log (B / A)| ≤
      |(Chebyshev.theta (N_B : ℝ) - (N_B : ℝ)) / (N_B : ℝ)| +
      |(Chebyshev.theta (N_A : ℝ) - (N_A : ℝ)) / (N_A : ℝ)| +
      |∑ n ∈ Ico N_A N_B,
        (Chebyshev.theta (n : ℝ) - (n : ℝ)) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)| +
      |∑ n ∈ Ioc N_A N_B, (1 : ℝ) / (n : ℝ) - Real.log (B / A)| := by
    rw [hsplit_eq]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
  have hmul_ba : ∀ X : ℝ, 0 ≤ X → X ≤ X * (1 + Real.log (B / A)) := fun X hX ↦
    le_mul_of_one_le_right hX (by linarith)
  have h1 := hmul_ba (C₁ * K_c * E_A) (by positivity)
  have h2 := hmul_ba (6 * K_inv * E_A) (by positivity)
  linarith

private lemma sum_range_div_sub_log_le {u_lo u_hi L : ℝ} {N_per : ℕ}
    (hu_lo2 : 2 ≤ u_lo) (hu_le : u_lo ≤ u_hi) (hL_pos : 0 < L) (hL_le : L ≤ u_lo)
    (hN_le : u_lo + (N_per : ℝ) * L ≤ u_hi) (hN_diff : u_hi - (u_lo + (N_per : ℝ) * L) < L) :
    |∑ k ∈ Finset.range N_per, L / (u_lo + (k : ℝ) * L) - Real.log (u_hi / u_lo)| ≤ 2 := by
  let v : ℕ → ℝ := fun k ↦ u_lo + (k : ℝ) * L
  have hv0 : v 0 = u_lo := by simp [v]
  have hv_pos : ∀ k : ℕ, 0 < v k := fun k ↦ by
    have : 0 ≤ (k : ℝ) * L := by positivity
    dsimp only [v]; linarith
  have hstep_log : ∀ k : ℕ, L / v (k + 1) ≤ Real.log (v (k + 1) / v k) ∧
      Real.log (v (k + 1) / v k) ≤ L / v k := fun k ↦ by
    have hv_diff : v (k + 1) - v k = L := by dsimp only [v]; push_cast; ring
    have h1 : 1 - v k / v (k + 1) ≤ Real.log (v (k + 1) / v k) := by
      have := Real.one_sub_inv_le_log_of_pos (div_pos (hv_pos (k + 1)) (hv_pos k))
      rwa [inv_div] at this
    have h2 := Real.log_le_sub_one_of_pos (div_pos (hv_pos (k + 1)) (hv_pos k))
    refine ⟨le_trans (le_of_eq ?_) h1, h2.trans (le_of_eq ?_)⟩
    · rw [← hv_diff]; field_simp [(hv_pos (k + 1)).ne']
    · rw [← hv_diff]; field_simp [(hv_pos k).ne']
  have hsum_log : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, Real.log (v (k + 1) / v k) = Real.log (v N / u_lo) := fun N ↦ by
    induction N with
    | zero => simp [v, div_self (by linarith : u_lo ≠ 0)]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, ← Real.log_mul (div_pos (hv_pos N) (by linarith)).ne'
        (div_pos (hv_pos (N + 1)) (hv_pos N)).ne',
        mul_comm (v N / u_lo), div_mul_div_cancel₀ (hv_pos N).ne']
  have hlo_v : Real.log (v N_per / u_lo) ≤ ∑ k ∈ Finset.range N_per, L / v k := by
    rw [← hsum_log N_per]
    exact Finset.sum_le_sum fun k _ ↦ (hstep_log k).2
  have hrem_log : Real.log (u_hi / v N_per) ≤ 1 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < u_hi) (hv_pos N_per))
    have hv_ge : u_lo ≤ v N_per := by
      have : 0 ≤ (N_per : ℝ) * L := by positivity
      dsimp only [v]; linarith
    have h2 : (u_hi - v N_per) / v N_per ≤ L / u_lo :=
      div_le_div₀ hL_pos.le hN_diff.le (by linarith) hv_ge
    have h3 : u_hi / v N_per - 1 = (u_hi - v N_per) / v N_per := by
      field_simp [(hv_pos N_per).ne']
    have h4 : L / u_lo ≤ 1 := (div_le_one (by linarith)).mpr hL_le
    linarith
  have hlog_add : Real.log (u_hi / u_lo) =
      Real.log (v N_per / u_lo) + Real.log (u_hi / v N_per) := by
    rw [← Real.log_mul (div_pos (hv_pos N_per) (by linarith)).ne'
      (div_pos (by linarith) (hv_pos N_per)).ne']
    congr 1; field_simp [(hv_pos N_per).ne', (by linarith : u_lo ≠ 0)]
  have hhi_v : ∑ k ∈ Finset.range N_per, L / v k ≤ Real.log (u_hi / u_lo) + 1 := by
    cases N_per with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      linarith [Real.log_nonneg ((one_le_div (by linarith)).mpr hu_le)]
    | succ m =>
      rw [Finset.sum_range_succ']
      have hsum_tail : ∑ k ∈ Finset.range m, L / v (k + 1) ≤ Real.log (v m / u_lo) := by
        rw [← hsum_log m]
        exact Finset.sum_le_sum fun k _ ↦ (hstep_log k).1
      have hlog_le : Real.log (v m / u_lo) ≤ Real.log (u_hi / u_lo) := by
        refine Real.log_le_log (div_pos (hv_pos _) (by linarith)) ?_
        have hv_sub : v m ≤ v (m + 1) := by dsimp only [v]; gcongr; exact Nat.le_succ m
        exact div_le_div_of_nonneg_right (hv_sub.trans hN_le) (by linarith)
      have hL0 : L / v 0 ≤ 1 := by rw [hv0]; exact (div_le_one (by linarith)).mpr hL_le
      linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma periodic_period_err_le
    {g : ℝ → ℝ} {μ a L v_k u_hi δ E_z c₀ C₀ : ℝ} {m : ℕ}
    (hper : ∀ u, g (u + Real.pi) = g u) (hlip : ∀ u v, |g u - g v| ≤ |u - v|)
    (hnn : ∀ u, 0 ≤ g u) (hle1 : ∀ u, g u ≤ 1)
    (hμ : μ = (1 / Real.pi) * ∫ u in (0 : ℝ)..Real.pi, g u)
    (ha : 0 < a) (hL_def : L = Real.pi / a) (hvk2 : 2 ≤ v_k) (hvk1_le : v_k + L ≤ u_hi)
    (hm_pos : 0 < m) (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1) (hah_le : a * (L / (m : ℝ)) ≤ δ)
    (hEz_def : ∀ w, v_k ≤ w → Real.exp (-c₀ * Real.sqrt w) ≤ E_z)
    (hPNT : ∀ {A B : ℝ}, 2 ≤ A → A ≤ B →
      |∑ p ∈ primesInRange A B, Real.log (p : ℝ) / (p : ℝ) - Real.log (B / A)| ≤
        C₀ * (1 + Real.log (B / A)) * Real.exp (-c₀ * Real.sqrt (Real.log A)))
    (hC₀ : 0 < C₀) (hEz_pos : 0 < E_z) :
    |∑ p ∈ primesInRange (Real.exp v_k) (Real.exp (v_k + L)),
        g (a * Real.log (p : ℝ)) / (p : ℝ) - μ * (L / v_k)| ≤
      (1 / v_k - 1 / (v_k + L)) * (L + C₀ * (u_hi + 2) * E_z) +
      2 * (L / v_k) * δ + 2 * (m : ℝ) * C₀ * (1 + L / (m : ℝ)) * E_z / v_k := by
  have hL_pos : 0 < L := by rw [hL_def]; exact div_pos Real.pi_pos ha
  have hvk_pos : 0 < v_k := by linarith
  have hexp_vk2 : 2 ≤ Real.exp v_k := by
    have : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    exact this.trans (Real.exp_le_exp.mpr hvk2)
  set h : ℝ := L / (m : ℝ)
  let w : ℕ → ℝ := fun j ↦ v_k + (j : ℝ) * h
  have hw0 : w 0 = v_k := by simp [w]
  have hw_m : w m = v_k + L := by
    dsimp only [w, h]; rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hm_pos).ne']
  have hw_mono : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → w j₁ ≤ w j₂ := fun hj ↦ by
    dsimp only [w]; gcongr
  have hcont : Continuous g :=
    Metric.continuous_iff.mpr fun u ε hε ↦ ⟨ε, hε, fun v huv ↦ (hlip v u).trans_lt huv⟩
  have hper_int : ∫ t in (0 : ℝ)..L, g (a * (v_k + t)) = L * μ := by
    have heq1 : (∫ t in (0 : ℝ)..L, g (a * (v_k + t))) =
        ∫ t in (0 : ℝ)..L, g (a * t + a * v_k) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_; ring_nf
    rw [heq1, intervalIntegral.integral_comp_mul_add g ha.ne' (a * v_k), smul_eq_mul, mul_zero,
      zero_add, hL_def, mul_div_cancel₀ _ ha.ne', add_comm]
    have hpf : Function.Periodic g Real.pi := hper
    rw [hpf.intervalIntegral_add_eq (a * v_k) 0, zero_add, hμ]
    field_simp [ha.ne', Real.pi_ne_zero]
  have hreplace_den :
      |∑ p ∈ primesInRange (Real.exp v_k) (Real.exp (v_k + L)),
          g (a * Real.log (p : ℝ)) / (p : ℝ) -
        v_k⁻¹ * ∑ p ∈ primesInRange (Real.exp v_k) (Real.exp (v_k + L)),
          g (a * Real.log (p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ))| ≤
        (1 / v_k - 1 / (v_k + L)) * (L + C₀ * (u_hi + 2) * E_z) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm_diff : ∀ p ∈ primesInRange (Real.exp v_k) (Real.exp (v_k + L)),
        |g (a * Real.log (p : ℝ)) / (p : ℝ) -
          v_k⁻¹ * (g (a * Real.log (p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)))| ≤
          (1 / v_k - 1 / (v_k + L)) * (Real.log (p : ℝ) / (p : ℝ)) := fun p hp ↦ by
      rcases mem_primesInRange.mp hp with ⟨hp_pr, hplo, hphi⟩
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pr.pos
      have hlogp_lo : v_k < Real.log (p : ℝ) := by
        rw [← Real.log_exp v_k]; exact Real.log_lt_log (Real.exp_pos _) hplo
      have hlogp_hi : Real.log (p : ℝ) ≤ v_k + L := by
        rw [← Real.log_exp (v_k + L)]; exact Real.log_le_log hp_pos hphi
      have hfac_nn : 0 ≤ v_k⁻¹ - (Real.log (p : ℝ))⁻¹ :=
        sub_nonneg.mpr (inv_anti₀ hvk_pos hlogp_lo.le)
      have heq : g (a * Real.log (p : ℝ)) / (p : ℝ) -
          v_k⁻¹ * (g (a * Real.log (p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ))) =
          -(g (a * Real.log (p : ℝ)) * (v_k⁻¹ - (Real.log (p : ℝ))⁻¹) *
            (Real.log (p : ℝ) / (p : ℝ))) := by
        have hlp_ne : Real.log (p : ℝ) ≠ 0 := by linarith
        field_simp [hp_pos.ne', hvk_pos.ne', hlp_ne]; ring
      rw [heq, abs_neg, abs_mul, abs_mul, abs_of_nonneg (hnn _), abs_of_nonneg hfac_nn,
        abs_of_nonneg (div_nonneg (by linarith) hp_pos.le)]
      have hlogp_pos : 0 < Real.log (p : ℝ) := by linarith
      have hinv_le : v_k⁻¹ - (Real.log (p : ℝ))⁻¹ ≤ 1 / v_k - 1 / (v_k + L) := by
        rw [one_div, one_div]; exact sub_le_sub_left (inv_anti₀ hlogp_pos hlogp_hi) _
      calc g (a * Real.log (p : ℝ)) * (v_k⁻¹ - (Real.log (p : ℝ))⁻¹) *
            (Real.log (p : ℝ) / (p : ℝ))
          ≤ 1 * (1 / v_k - 1 / (v_k + L)) * (Real.log (p : ℝ) / (p : ℝ)) := by
            gcongr; exact hle1 _
        _ = (1 / v_k - 1 / (v_k + L)) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
    have hpnt_k := (abs_le.mp (hPNT hexp_vk2
      (Real.exp_le_exp.mpr (show v_k ≤ v_k + L by linarith)))).2
    have hlog_vk : Real.log (Real.exp (v_k + L) / Real.exp v_k) = L := by
      rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]; ring
    rw [hlog_vk, Real.log_exp] at hpnt_k
    have hEk := hEz_def v_k le_rfl
    have h1L : 1 + L ≤ u_hi + 2 := by linarith
    have hsum_k_ub : ∑ p ∈ primesInRange (Real.exp v_k) (Real.exp (v_k + L)),
        Real.log (p : ℝ) / (p : ℝ) ≤ L + C₀ * (u_hi + 2) * E_z := by
      have hCu_nn : 0 ≤ C₀ * (u_hi + 2) := by
        have : 0 ≤ u_hi + 2 := by linarith
        positivity
      have : C₀ * (1 + L) * Real.exp (-c₀ * Real.sqrt v_k) ≤ C₀ * (u_hi + 2) * E_z := by
        gcongr
      linarith
    have hdiff_nn : 0 ≤ 1 / v_k - 1 / (v_k + L) := by
      rw [sub_nonneg, one_div, one_div]; exact inv_anti₀ hvk_pos (by linarith)
    calc |∑ p ∈ primesInRange (Real.exp v_k) (Real.exp (v_k + L)), _|
        ≤ ∑ p ∈ primesInRange (Real.exp v_k) (Real.exp (v_k + L)),
            (1 / v_k - 1 / (v_k + L)) * (Real.log (p : ℝ) / (p : ℝ)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_diff)
      _ = (1 / v_k - 1 / (v_k + L)) *
            ∑ p ∈ primesInRange (Real.exp v_k) (Real.exp (v_k + L)),
              Real.log (p : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / v_k - 1 / (v_k + L)) * (L + C₀ * (u_hi + 2) * E_z) :=
          mul_le_mul_of_nonneg_left hsum_k_ub hdiff_nn
  have hsplit_num :
      ∑ p ∈ primesInRange (Real.exp v_k) (Real.exp (v_k + L)),
        g (a * Real.log (p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) =
      ∑ j ∈ Finset.range m,
        ∑ p ∈ primesInRange (Real.exp (w j)) (Real.exp (w (j + 1))),
          g (a * Real.log (p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) := by
    have hind : ∀ J : ℕ,
        ∑ p ∈ primesInRange (Real.exp v_k) (Real.exp (w J)),
          g (a * Real.log (p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) =
        ∑ j ∈ Finset.range J,
          ∑ p ∈ primesInRange (Real.exp (w j)) (Real.exp (w (j + 1))),
            g (a * Real.log (p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) := fun J ↦ by
      induction J with
      | zero => simp [hw0, primesInRange_self_empty]
      | succ J ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hv_wJ : v_k ≤ w J := by rw [← hw0]; exact hw_mono (Nat.zero_le J)
        exact primesInRange_split (Real.exp_le_exp.mpr hv_wJ)
          (Real.exp_le_exp.mpr (hw_mono (Nat.le_succ J))) _
    rw [← hw_m, hind m]
  have hriemann_bd : |∑ j ∈ Finset.range m, g (a * w j) * h - L * μ| ≤ L * δ := by
    rw [← hper_int]
    have hcont_t : Continuous (fun t ↦ g (a * (v_k + t))) := hcont.comp (by fun_prop)
    have hsum_int : ∫ t in (0 : ℝ)..L, g (a * (v_k + t)) =
        ∑ j ∈ Finset.range m, ∫ t in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h),
          g (a * (v_k + t)) := by
      have hind_int : ∀ J : ℕ, ∫ t in (0 : ℝ)..((J : ℝ) * h), g (a * (v_k + t)) =
          ∑ j ∈ Finset.range J, ∫ t in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h),
            g (a * (v_k + t)) := fun J ↦ by
        induction J with
        | zero => simp
        | succ J ih =>
          rw [Finset.sum_range_succ, ← ih]
          exact (intervalIntegral.integral_add_adjacent_intervals
            (hcont_t.intervalIntegrable _ _) (hcont_t.intervalIntegrable _ _)).symm
      rw [← hind_int m, show (m : ℝ) * h = L by
        dsimp only [h]; exact mul_div_cancel₀ _ (Nat.cast_pos.mpr hm_pos).ne']
    have hsum_const : ∑ j ∈ Finset.range m, g (a * w j) * h =
        ∑ j ∈ Finset.range m,
          ∫ _ in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), g (a * w j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show ((j + 1 : ℕ) : ℝ) * h - (j : ℝ) * h = h by push_cast; ring, mul_comm]
    rw [hsum_int, hsum_const, ← Finset.sum_sub_distrib]
    have hj_bd : ∀ j ∈ Finset.range m,
        |∫ t in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h),
            (g (a * w j) - g (a * (v_k + t)))| ≤ h * δ := fun j _ ↦ by
      have hle_ab : (j : ℝ) * h ≤ ((j + 1 : ℕ) : ℝ) * h := by
        gcongr; exact Nat.cast_le.mpr (Nat.le_succ j)
      calc |∫ t in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h),
              (g (a * w j) - g (a * (v_k + t)))|
          ≤ ∫ t in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h),
              |g (a * w j) - g (a * (v_k + t))| :=
            intervalIntegral.abs_integral_le_integral_abs hle_ab
        _ ≤ ∫ _ in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), δ := by
            refine intervalIntegral.integral_mono_on hle_ab
              ((continuous_const.sub hcont_t).abs.intervalIntegrable _ _)
              intervalIntegrable_const fun t ht ↦ ?_
            refine (hlip _ _).trans ?_
            rw [show a * w j - a * (v_k + t) = a * ((j : ℝ) * h - t) by dsimp only [w]; ring,
              abs_mul, abs_of_pos ha]
            have h3 : ((j + 1 : ℕ) : ℝ) * h = (j : ℝ) * h + h := by push_cast; ring
            have habs : |(j : ℝ) * h - t| ≤ h :=
              abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
            exact (mul_le_mul_of_nonneg_left habs ha.le).trans hah_le
        _ = h * δ := by
            rw [intervalIntegral.integral_const, smul_eq_mul,
              show ((j + 1 : ℕ) : ℝ) * h - (j : ℝ) * h = h by push_cast; ring]
    calc |∑ j ∈ Finset.range m, _|
        ≤ ∑ j ∈ Finset.range m,
            |∫ t in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h),
              (g (a * w j) - g (a * (v_k + t)))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [intervalIntegral.integral_sub intervalIntegrable_const
            (hcont_t.intervalIntegrable _ _)]
      _ ≤ ∑ _ ∈ Finset.range m, h * δ := Finset.sum_le_sum hj_bd
      _ = L * δ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp only [h]; field_simp [(Nat.cast_pos.mpr hm_pos).ne']
  have hj_num_bd : ∀ j ∈ Finset.range m,
      |∑ p ∈ primesInRange (Real.exp (w j)) (Real.exp (w (j + 1))),
          g (a * Real.log (p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) - g (a * w j) * h| ≤
        δ * (h + C₀ * (1 + h) * E_z) + C₀ * (1 + h) * E_z := fun j _ ↦ by
    have hw_ge_vk : v_k ≤ w j := by rw [← hw0]; exact hw_mono (Nat.zero_le j)
    have hexp_wj2 : 2 ≤ Real.exp (w j) := hexp_vk2.trans (Real.exp_le_exp.mpr hw_ge_vk)
    have hpnt_j := hPNT hexp_wj2 (Real.exp_le_exp.mpr (hw_mono (Nat.le_succ j)))
    have hlog_j : Real.log (Real.exp (w (j + 1)) / Real.exp (w j)) = h := by
      rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
      dsimp only [w]; push_cast; ring
    rw [hlog_j, Real.log_exp] at hpnt_j
    have hEj := hEz_def (w j) hw_ge_vk
    have hsum_j_ub :
        ∑ p ∈ primesInRange (Real.exp (w j)) (Real.exp (w (j + 1))),
          Real.log (p : ℝ) / (p : ℝ) ≤ h + C₀ * (1 + h) * E_z := by
      have h1 := (abs_le.mp hpnt_j).2
      have : C₀ * (1 + h) * Real.exp (-c₀ * Real.sqrt (w j)) ≤ C₀ * (1 + h) * E_z := by
        gcongr
      linarith
    have hpart_a :
        |∑ p ∈ primesInRange (Real.exp (w j)) (Real.exp (w (j + 1))),
            (g (a * Real.log (p : ℝ)) - g (a * w j)) * (Real.log (p : ℝ) / (p : ℝ))| ≤
          δ * (h + C₀ * (1 + h) * E_z) := by
      calc |∑ p ∈ primesInRange (Real.exp (w j)) (Real.exp (w (j + 1))), _|
          ≤ ∑ p ∈ primesInRange (Real.exp (w j)) (Real.exp (w (j + 1))),
              |(g (a * Real.log (p : ℝ)) - g (a * w j)) * (Real.log (p : ℝ) / (p : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ primesInRange (Real.exp (w j)) (Real.exp (w (j + 1))),
              δ * (Real.log (p : ℝ) / (p : ℝ)) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            rcases mem_primesInRange.mp hp with ⟨hp_pr, hplo, hphi⟩
            have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pr.pos
            have hlogp_lo : w j < Real.log (p : ℝ) := by
              rw [← Real.log_exp (w j)]; exact Real.log_lt_log (Real.exp_pos _) hplo
            have hlogp_hi : Real.log (p : ℝ) ≤ w (j + 1) := by
              rw [← Real.log_exp (w (j + 1))]; exact Real.log_le_log hp_pos hphi
            have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
              Real.log_nonneg (Nat.one_le_cast.mpr hp_pr.one_le)
            have hgd : |g (a * Real.log (p : ℝ)) - g (a * w j)| ≤ δ := by
              refine (hlip _ _).trans ?_
              have hw_diff : w (j + 1) - w j = h := by dsimp only [w]; push_cast; ring
              rw [show a * Real.log (p : ℝ) - a * w j = a * (Real.log (p : ℝ) - w j) by ring,
                abs_mul, abs_of_pos ha, abs_of_nonneg (by linarith)]
              exact (mul_le_mul_of_nonneg_left (by linarith) ha.le).trans hah_le
            rw [abs_mul, abs_of_nonneg (div_nonneg hlogp_nn hp_pos.le)]
            exact mul_le_mul_of_nonneg_right hgd (div_nonneg hlogp_nn hp_pos.le)
        _ = δ * ∑ p ∈ primesInRange (Real.exp (w j)) (Real.exp (w (j + 1))),
              Real.log (p : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ δ * (h + C₀ * (1 + h) * E_z) := mul_le_mul_of_nonneg_left hsum_j_ub hδ_pos.le
    have hpart_b :
        |g (a * w j) * (∑ p ∈ primesInRange (Real.exp (w j)) (Real.exp (w (j + 1))),
            Real.log (p : ℝ) / (p : ℝ) - h)| ≤ C₀ * (1 + h) * E_z := by
      rw [abs_mul, abs_of_nonneg (hnn _)]
      calc g (a * w j) * |∑ p ∈ primesInRange (Real.exp (w j)) (Real.exp (w (j + 1))),
              Real.log (p : ℝ) / (p : ℝ) - h|
          ≤ 1 * (C₀ * (1 + h) * Real.exp (-c₀ * Real.sqrt (w j))) :=
            mul_le_mul (hle1 _) hpnt_j (abs_nonneg _) zero_le_one
        _ ≤ C₀ * (1 + h) * E_z := by rw [one_mul]; gcongr
    have hsum_split :
        ∑ p ∈ primesInRange (Real.exp (w j)) (Real.exp (w (j + 1))),
            g (a * Real.log (p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) - g (a * w j) * h =
          ∑ p ∈ primesInRange (Real.exp (w j)) (Real.exp (w (j + 1))),
            (g (a * Real.log (p : ℝ)) - g (a * w j)) * (Real.log (p : ℝ) / (p : ℝ)) +
          g (a * w j) * (∑ p ∈ primesInRange (Real.exp (w j)) (Real.exp (w (j + 1))),
            Real.log (p : ℝ) / (p : ℝ) - h) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    rw [hsum_split]; exact (abs_add_le _ _).trans (add_le_add hpart_a hpart_b)
  have hstep2 :
      |v_k⁻¹ * ∑ p ∈ primesInRange (Real.exp v_k) (Real.exp (v_k + L)),
          g (a * Real.log (p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) - μ * (L / v_k)| ≤
        2 * (L / v_k) * δ + 2 * (m : ℝ) * C₀ * (1 + h) * E_z / v_k := by
    have hm_h : (m : ℝ) * h = L := by
      dsimp only [h]; exact mul_div_cancel₀ _ (Nat.cast_pos.mpr hm_pos).ne'
    have heq : v_k⁻¹ * ∑ p ∈ primesInRange (Real.exp v_k) (Real.exp (v_k + L)),
          g (a * Real.log (p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) - μ * (L / v_k) =
        v_k⁻¹ * (∑ j ∈ Finset.range m,
          (∑ p ∈ primesInRange (Real.exp (w j)) (Real.exp (w (j + 1))),
            g (a * Real.log (p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) - g (a * w j) * h) +
          (∑ j ∈ Finset.range m, g (a * w j) * h - L * μ)) := by
      rw [hsplit_num, Finset.sum_sub_distrib]; ring
    have hsum_j_le :
        |∑ j ∈ Finset.range m,
          (∑ p ∈ primesInRange (Real.exp (w j)) (Real.exp (w (j + 1))),
            g (a * Real.log (p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) - g (a * w j) * h)| ≤
          δ * L + 2 * (m : ℝ) * C₀ * (1 + h) * E_z := by
      calc |∑ j ∈ Finset.range m, _|
          ≤ ∑ j ∈ Finset.range m,
              |∑ p ∈ primesInRange (Real.exp (w j)) (Real.exp (w (j + 1))),
                g (a * Real.log (p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) - g (a * w j) * h| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range m, (δ * (h + C₀ * (1 + h) * E_z) + C₀ * (1 + h) * E_z) :=
            Finset.sum_le_sum hj_num_bd
        _ = (m : ℝ) * (δ * (h + C₀ * (1 + h) * E_z) + C₀ * (1 + h) * E_z) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = δ * ((m : ℝ) * h) + (m : ℝ) * C₀ * (1 + h) * E_z * (1 + δ) := by ring
        _ ≤ δ * L + (m : ℝ) * C₀ * (1 + h) * E_z * 2 := by rw [hm_h]; gcongr; linarith
        _ = δ * L + 2 * (m : ℝ) * C₀ * (1 + h) * E_z := by ring
    rw [heq, abs_mul, abs_of_nonneg (inv_pos.mpr hvk_pos).le]
    calc v_k⁻¹ * |∑ j ∈ range m, _ + (∑ j ∈ range m, g (a * w j) * h - L * μ)|
        ≤ v_k⁻¹ * (|∑ j ∈ range m, _| +
            |∑ j ∈ range m, g (a * w j) * h - L * μ|) := by
          gcongr; exact abs_add_le _ _
      _ ≤ v_k⁻¹ * ((δ * L + 2 * (m : ℝ) * C₀ * (1 + h) * E_z) + L * δ) := by gcongr
      _ = 2 * (L / v_k) * δ + 2 * (m : ℝ) * C₀ * (1 + h) * E_z / v_k := by ring
  have htri := abs_sub_le
    (∑ p ∈ primesInRange (Real.exp v_k) (Real.exp (v_k + L)),
      g (a * Real.log (p : ℝ)) / (p : ℝ))
    (v_k⁻¹ * ∑ p ∈ primesInRange (Real.exp v_k) (Real.exp (v_k + L)),
      g (a * Real.log (p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)))
    (μ * (L / v_k))
  linarith

private lemma periodic_rem_err_le {g : ℝ → ℝ} {a z x v_end L u_hi E_z c₀ C₀ : ℝ}
    (hnn : ∀ u, 0 ≤ g u) (hle1 : ∀ u, g u ≤ 1) (hz_pos : 0 < z) (hz_ge2 : 2 ≤ z)
    (hx_pos : 0 < x) (hlogz2 : 2 ≤ Real.log z) (hL_pos : 0 < L) (hL_le : L ≤ Real.log z)
    (hv_ge : Real.log z ≤ v_end) (hv_le : v_end ≤ Real.log x) (hu_hi : u_hi = Real.log x)
    (hv_diff : Real.log x - v_end < L) (hEz_pos : 0 < E_z)
    (h1uh_Ez : (u_hi + 2) * E_z ≤ 1)
    (hEz_rem : Real.exp (-c₀ * Real.sqrt v_end) ≤ E_z)
    (hPNT : ∀ {A B : ℝ}, 2 ≤ A → A ≤ B →
      |∑ p ∈ primesInRange A B, Real.log (p : ℝ) / (p : ℝ) - Real.log (B / A)| ≤
        C₀ * (1 + Real.log (B / A)) * Real.exp (-c₀ * Real.sqrt (Real.log A)))
    (hC₀ : 0 < C₀) :
    |∑ p ∈ primesInRange (Real.exp v_end) x,
      g (a * Real.log (p : ℝ)) / (p : ℝ)| ≤ 1 + C₀ := by
  have hrem_nn : 0 ≤ ∑ p ∈ primesInRange (Real.exp v_end) x,
      g (a * Real.log (p : ℝ)) / (p : ℝ) :=
    sum_nonneg fun p _ ↦ div_nonneg (hnn _) (Nat.cast_nonneg p)
  rw [abs_of_nonneg hrem_nn]
  have hexp_ge2 : 2 ≤ Real.exp v_end :=
    hz_ge2.trans (by rw [← Real.exp_log hz_pos]; exact Real.exp_le_exp.mpr hv_ge)
  have hexp_le_x : Real.exp v_end ≤ x := by
    rw [← Real.exp_log hx_pos]; exact Real.exp_le_exp.mpr hv_le
  have hterm : ∑ p ∈ primesInRange (Real.exp v_end) x,
      g (a * Real.log (p : ℝ)) / (p : ℝ) ≤
      v_end⁻¹ * ∑ p ∈ primesInRange (Real.exp v_end) x, Real.log (p : ℝ) / (p : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    rcases mem_primesInRange.mp hp with ⟨hp_pr, hpy, _⟩
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pr.pos
    have hlogp_gt : v_end < Real.log (p : ℝ) := by
      rw [← Real.log_exp v_end]; exact Real.log_lt_log (Real.exp_pos _) hpy
    have hv_pos : 0 < v_end := by linarith
    calc g (a * Real.log (p : ℝ)) / (p : ℝ)
        ≤ 1 / (p : ℝ) := div_le_div_of_nonneg_right (hle1 _) hp_pos.le
      _ ≤ (Real.log (p : ℝ) / v_end) / (p : ℝ) := by
          gcongr; exact (one_le_div hv_pos).mpr hlogp_gt.le
      _ = v_end⁻¹ * (Real.log (p : ℝ) / (p : ℝ)) := by ring
  have hpnt_rem := (abs_le.mp (hPNT hexp_ge2 hexp_le_x)).2
  have hlog_rem : Real.log (x / Real.exp v_end) = Real.log x - v_end := by
    rw [Real.log_div hx_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [hlog_rem, Real.log_exp] at hpnt_rem
  have h1L_Ez : (1 + (Real.log x - v_end)) * E_z ≤ 1 := by
    have : 1 + (Real.log x - v_end) ≤ u_hi + 2 := by rw [hu_hi]; linarith
    exact (mul_le_mul_of_nonneg_right this hEz_pos.le).trans h1uh_Ez
  have hsum_ub :
      ∑ p ∈ primesInRange (Real.exp v_end) x, Real.log (p : ℝ) / (p : ℝ) ≤ L + C₀ := by
    have hC_pos : 0 ≤ C₀ * (1 + (Real.log x - v_end)) := by
      have : 0 ≤ Real.log x - v_end := sub_nonneg.mpr hv_le; positivity
    have := mul_le_mul_of_nonneg_left hEz_rem hC_pos
    nlinarith [mul_le_mul_of_nonneg_left h1L_Ez hC₀.le]
  have hv_ge2 : 2 ≤ v_end := hlogz2.trans hv_ge
  calc ∑ p ∈ primesInRange (Real.exp v_end) x, g (a * Real.log (p : ℝ)) / (p : ℝ)
      ≤ v_end⁻¹ * (L + C₀) := hterm.trans (by gcongr)
    _ = L / v_end + C₀ / v_end := by ring
    _ ≤ L / Real.log z + C₀ / 2 := by gcongr
    _ ≤ 1 + C₀ := by
        have hLu : L / Real.log z ≤ 1 := (div_le_one (by linarith)).mpr hL_le
        linarith

private lemma nper_mul_m_mul_ez_le {u_lo u_hi a L δ E_z : ℝ} {N_per m : ℕ}
    (ha : 0 < a) (hL_def : L = Real.pi / a) (hL_pos : 0 < L)
    (hu_lo2 : 2 ≤ u_lo) (hu_le : u_lo ≤ u_hi) (hδ_pos : 0 < δ)
    (hδ_inv : δ = (Real.log (u_hi + 2))⁻¹)
    (hN_le : (N_per : ℝ) ≤ (u_hi - u_lo) / L) (hm_le : (m : ℝ) ≤ (L + Real.pi) / δ + 2)
    (hEz_nn : 0 ≤ E_z) (hEz_bd : E_z ≤ (2 + a) ^ (-6 : ℝ) * (u_hi + 2) ^ (-6 : ℝ)) :
    (N_per : ℝ) * (m : ℝ) * E_z ≤ 3 := by
  have hu_hi_nn : 0 ≤ u_hi := by linarith
  have hu2_pos : 0 < u_hi + 2 := by linarith
  have h2a_pos : 0 < 2 + a := by linarith
  have hN_le' : (N_per : ℝ) ≤ u_hi / L :=
    hN_le.trans (div_le_div_of_nonneg_right (by linarith) hL_pos.le)
  have hδ_inv_le : δ⁻¹ ≤ u_hi + 2 := by
    rw [hδ_inv, inv_inv]
    exact (Real.log_le_sub_one_of_pos hu2_pos).trans (by linarith)
  have hNm_le : (N_per : ℝ) * (m : ℝ) ≤ 3 * (2 + a) * (u_hi + 2) ^ 2 := by
    have hprod := mul_le_mul hN_le' hm_le (by positivity) (by positivity)
    have hpi_inv : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
    have heq : (u_hi / L) * ((L + Real.pi) / δ + 2) =
        u_hi * (1 + a) * δ⁻¹ + 2 * Real.pi⁻¹ * a * u_hi := by
      rw [hL_def]; field_simp [ha.ne', Real.pi_ne_zero]
    rw [heq] at hprod
    have h1 : u_hi * (1 + a) * δ⁻¹ ≤ (u_hi + 2) * (2 + a) * (u_hi + 2) := by
      have : 0 ≤ u_hi * (1 + a) := by positivity
      gcongr <;> linarith
    have h2 : 2 * Real.pi⁻¹ * a * u_hi ≤ 2 * (2 + a) * (u_hi + 2) ^ 2 := by
      calc 2 * Real.pi⁻¹ * a * u_hi ≤ 2 * 1 * (2 + a) * (u_hi + 2) := by gcongr <;> linarith
        _ ≤ 2 * (2 + a) * (u_hi + 2) * (u_hi + 2) := by
            have : (1 : ℝ) ≤ u_hi + 2 := by linarith
            nlinarith [show 0 ≤ 2 * (2 + a) * (u_hi + 2) by positivity]
        _ = 2 * (2 + a) * (u_hi + 2) ^ 2 := by ring
    linarith
  have h2a_rpow : (2 + a) * (2 + a) ^ (-6 : ℝ) ≤ 1 := by
    calc (2 + a) * (2 + a) ^ (-6 : ℝ) = (2 + a) ^ (1 : ℝ) * (2 + a) ^ (-6 : ℝ) := by
          rw [Real.rpow_one]
      _ = (2 + a) ^ (-5 : ℝ) := by rw [← Real.rpow_add h2a_pos]; norm_num
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hu2_rpow : (u_hi + 2) ^ 2 * (u_hi + 2) ^ (-6 : ℝ) ≤ 1 := by
    calc (u_hi + 2) ^ 2 * (u_hi + 2) ^ (-6 : ℝ)
        = (u_hi + 2) ^ (2 : ℝ) * (u_hi + 2) ^ (-6 : ℝ) := by norm_cast
      _ = (u_hi + 2) ^ (-4 : ℝ) := by rw [← Real.rpow_add hu2_pos]; norm_num
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  calc (N_per : ℝ) * (m : ℝ) * E_z
      ≤ 3 * (2 + a) * (u_hi + 2) ^ 2 *
          ((2 + a) ^ (-6 : ℝ) * (u_hi + 2) ^ (-6 : ℝ)) := by gcongr
    _ = 3 * ((2 + a) * (2 + a) ^ (-6 : ℝ)) * ((u_hi + 2) ^ 2 * (u_hi + 2) ^ (-6 : ℝ)) := by ring
    _ ≤ 3 * 1 * 1 := by
        have : 0 ≤ (2 + a) * (2 + a) ^ (-6 : ℝ) := by positivity
        have : 0 ≤ (u_hi + 2) ^ 2 * (u_hi + 2) ^ (-6 : ℝ) := by positivity
        gcongr
    _ = 3 := by ring

private lemma sum_primesInRange_periodic_div_sub_le :
    ∃ c_p C_p : ℝ, 0 < c_p ∧ 0 < C_p ∧
      ∀ {g : ℝ → ℝ} {μ a z x : ℝ},
        (∀ u, g (u + Real.pi) = g u) →
        (∀ u v, |g u - g v| ≤ |u - v|) →
        (∀ u, 0 ≤ g u) →
        (∀ u, g u ≤ 1) →
        μ = (1 / Real.pi) * ∫ u in (0 : ℝ)..Real.pi, g u →
        0 < a → Real.exp 2 ≤ z → z ≤ x → Real.pi ≤ a * Real.log z →
        c_p * (Real.log (2 + a) + Real.log (Real.log x + 2)) ^ 2 ≤ Real.log z →
        |∑ p ∈ primesInRange z x, g (a * Real.log (p : ℝ)) / (p : ℝ) -
          μ * Real.log (Real.log x / Real.log z)| ≤ C_p := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hPNT⟩ := abs_sum_primesInRange_log_div_sub_log_le
  refine ⟨(6 / c₀) ^ 2, 8 * C₀ + 10, by positivity, by positivity, ?_⟩
  intro g μ a z x hper hlip hnn hle1 hμ ha hexp2_z hzx hpi_az hcutoff
  have hz_pos : 0 < z := lt_of_lt_of_le (Real.exp_pos 2) hexp2_z
  have hlogz2 : 2 ≤ Real.log z := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hexp2_z
  have hz_ge2 : 2 ≤ z :=
    (by linarith [Real.add_one_le_exp (2 : ℝ)] : (2 : ℝ) ≤ Real.exp 2).trans hexp2_z
  have hx_pos : 0 < x := by linarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hu_lo_le : Real.log z ≤ Real.log x := Real.log_le_log hz_pos hzx
  have hμ_nn : 0 ≤ μ := by
    rw [hμ]; exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg Real.pi_pos.le fun u _ ↦ hnn u)
  have hμ_le1 : μ ≤ 1 := by
    rw [hμ]
    have hcont : Continuous g := Metric.continuous_iff.mpr fun u ε hε ↦
      ⟨ε, hε, fun v huv ↦ (hlip v u).trans_lt huv⟩
    have hint := intervalIntegral.integral_mono_on (μ := volume) Real.pi_pos.le
      (hcont.intervalIntegrable 0 Real.pi) intervalIntegrable_const fun u _ ↦ hle1 u
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hint
    exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq
      (one_div_mul_cancel Real.pi_ne_zero)
  let L : ℝ := Real.pi / a
  have hL_pos : 0 < L := div_pos Real.pi_pos ha
  have hL_le : L ≤ Real.log z := (div_le_iff₀ ha).mpr (by linarith)
  let E_z : ℝ := Real.exp (-c₀ * Real.sqrt (Real.log z))
  have hEz_pos : 0 < E_z := Real.exp_pos _
  have hEz_bd : E_z ≤ (2 + a) ^ (-6 : ℝ) * (Real.log x + 2) ^ (-6 : ℝ) := by
    have hsqrt_ge : 6 / c₀ * (Real.log (2 + a) + Real.log (Real.log x + 2)) ≤
        Real.sqrt (Real.log z) := by
      have h1 : 0 ≤ Real.log (2 + a) := Real.log_nonneg (by linarith)
      have h2 : 0 ≤ Real.log (Real.log x + 2) := Real.log_nonneg (by linarith)
      refine Real.le_sqrt_of_sq_le ?_
      calc (6 / c₀ * (Real.log (2 + a) + Real.log (Real.log x + 2))) ^ 2
          = (6 / c₀) ^ 2 * (Real.log (2 + a) + Real.log (Real.log x + 2)) ^ 2 := by ring
        _ ≤ Real.log z := hcutoff
    have hexp_le : -c₀ * Real.sqrt (Real.log z) ≤
        -6 * Real.log (2 + a) + -6 * Real.log (Real.log x + 2) := by
      have hc_mul := mul_le_mul_of_nonneg_left hsqrt_ge hc₀.le
      have hdiv : c₀ * (6 / c₀ * (Real.log (2 + a) + Real.log (Real.log x + 2))) =
          6 * (Real.log (2 + a) + Real.log (Real.log x + 2)) := by field_simp [hc₀.ne']
      linarith
    calc E_z ≤ Real.exp (-6 * Real.log (2 + a) + -6 * Real.log (Real.log x + 2)) :=
          Real.exp_le_exp.mpr hexp_le
      _ = Real.exp ((-6 : ℝ) * Real.log (2 + a)) *
            Real.exp ((-6 : ℝ) * Real.log (Real.log x + 2)) := Real.exp_add _ _
      _ = (2 + a) ^ (-6 : ℝ) * (Real.log x + 2) ^ (-6 : ℝ) := by
          rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos (by linarith),
            mul_comm (Real.log (2 + a)) (-6 : ℝ), mul_comm (Real.log (Real.log x + 2)) (-6 : ℝ)]
  have h1uh_Ez : (Real.log x + 2) * E_z ≤ 1 := by
    have h2 : (2 + a) ^ (-6 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have h3 : (Real.log x + 2) * (Real.log x + 2) ^ (-6 : ℝ) ≤ 1 := by
      calc (Real.log x + 2) * (Real.log x + 2) ^ (-6 : ℝ)
          = (Real.log x + 2) ^ (1 : ℝ) * (Real.log x + 2) ^ (-6 : ℝ) := by rw [Real.rpow_one]
        _ = (Real.log x + 2) ^ (-5 : ℝ) := by rw [← Real.rpow_add (by linarith)]; norm_num
        _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have h2_nn : 0 ≤ (2 + a) ^ (-6 : ℝ) := by positivity
    have h3_nn : 0 ≤ (Real.log x + 2) * (Real.log x + 2) ^ (-6 : ℝ) := by positivity
    calc (Real.log x + 2) * E_z
        ≤ (Real.log x + 2) * ((2 + a) ^ (-6 : ℝ) * (Real.log x + 2) ^ (-6 : ℝ)) := by gcongr
      _ = (2 + a) ^ (-6 : ℝ) * ((Real.log x + 2) * (Real.log x + 2) ^ (-6 : ℝ)) := by ring
      _ ≤ 1 * 1 := mul_le_mul h2 h3 h3_nn zero_le_one
      _ = 1 := one_mul 1
  have hlog_uh2_gt1 : 1 < Real.log (Real.log x + 2) := by
    have he4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    exact (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) (by linarith))
  let δ : ℝ := (Real.log (Real.log x + 2))⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr (by linarith)
  have hδ_lt1 : δ < 1 := inv_lt_one_of_one_lt₀ hlog_uh2_gt1
  let N_per : ℕ := ⌊(Real.log x - Real.log z) / L⌋₊
  let v : ℕ → ℝ := fun k ↦ Real.log z + (k : ℝ) * L
  have hv0 : v 0 = Real.log z := by simp [v]
  have hv_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → v k₁ ≤ v k₂ := fun h ↦ by
    dsimp only [v]; gcongr
  have hv_Nper_le : v N_per ≤ Real.log x := by
    have hfl := Nat.floor_le (div_nonneg (sub_nonneg.mpr hu_lo_le) hL_pos.le)
    have hmul := mul_le_mul_of_nonneg_right hfl hL_pos.le
    rw [div_mul_cancel₀ _ hL_pos.ne'] at hmul
    dsimp only [v]; linarith
  have hv_Nper_diff : Real.log x - v N_per < L := by
    have hfl := Nat.lt_floor_add_one ((Real.log x - Real.log z) / L)
    have hmul := mul_lt_mul_of_pos_right hfl hL_pos
    rw [add_mul, div_mul_cancel₀ _ hL_pos.ne', one_mul] at hmul
    dsimp only [v]; linarith
  let m : ℕ := ⌈(L + Real.pi) / δ⌉₊ + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_ge : (L + Real.pi) / δ ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  let h : ℝ := L / (m : ℝ)
  have hh_le_δ : h ≤ δ := (div_le_iff₀ (Nat.cast_pos.mpr hm_pos)).mpr
    (by have := (div_le_iff₀ hδ_pos).mp hm_ge; linarith [Real.pi_pos])
  have hah_le_δ : a * h ≤ δ := by
    have heq : a * h = Real.pi / (m : ℝ) := by
      dsimp only [h, L]; field_simp [ha.ne', (Nat.cast_pos.mpr hm_pos).ne']
    rw [heq, div_le_iff₀ (Nat.cast_pos.mpr hm_pos)]
    have := (div_le_iff₀ hδ_pos).mp hm_ge; linarith
  have hper_split :
      ∑ p ∈ primesInRange z x, g (a * Real.log (p : ℝ)) / (p : ℝ) =
        (∑ k ∈ range N_per,
          ∑ p ∈ primesInRange (Real.exp (v k)) (Real.exp (v (k + 1))),
            g (a * Real.log (p : ℝ)) / (p : ℝ)) +
        ∑ p ∈ primesInRange (Real.exp (v N_per)) x, g (a * Real.log (p : ℝ)) / (p : ℝ) := by
    have hsub_ind : ∀ N : ℕ,
        ∑ p ∈ primesInRange z (Real.exp (v N)), g (a * Real.log (p : ℝ)) / (p : ℝ) =
          ∑ k ∈ range N,
            ∑ p ∈ primesInRange (Real.exp (v k)) (Real.exp (v (k + 1))),
              g (a * Real.log (p : ℝ)) / (p : ℝ) := fun N ↦ by
      induction N with
      | zero => simp [hv0, Real.exp_log hz_pos, primesInRange_self_empty]
      | succ N ih =>
        rw [sum_range_succ, ← ih]
        have hz_vN : z ≤ Real.exp (v N) := by
          rw [← Real.exp_log hz_pos, ← hv0]; exact Real.exp_le_exp.mpr (hv_mono (Nat.zero_le N))
        have hvN_vN1 : Real.exp (v N) ≤ Real.exp (v (N + 1)) :=
          Real.exp_le_exp.mpr (hv_mono (Nat.le_succ N))
        exact primesInRange_split hz_vN hvN_vN1 _
    have hz_vNp : z ≤ Real.exp (v N_per) := by
      rw [← Real.exp_log hz_pos, ← hv0]; exact Real.exp_le_exp.mpr (hv_mono (Nat.zero_le N_per))
    have hvNp_x : Real.exp (v N_per) ≤ x := by
      rw [← Real.exp_log hx_pos]; exact Real.exp_le_exp.mpr hv_Nper_le
    rw [primesInRange_split hz_vNp hvNp_x, hsub_ind N_per]
  have hvNp_ge : Real.log z ≤ v N_per := by rw [← hv0]; exact hv_mono (Nat.zero_le N_per)
  have hEz_rem : Real.exp (-c₀ * Real.sqrt (v N_per)) ≤ E_z := by
    refine Real.exp_le_exp.mpr ?_; have := Real.sqrt_le_sqrt hvNp_ge; nlinarith
  have hrem_bd := periodic_rem_err_le (a := a) hnn hle1 hz_pos hz_ge2 hx_pos hlogz2 hL_pos hL_le
    hvNp_ge hv_Nper_le rfl hv_Nper_diff hEz_pos h1uh_Ez hEz_rem hPNT hC₀
  have hsum_k_L_bd :
      |∑ k ∈ range N_per, L / v k - Real.log (Real.log x / Real.log z)| ≤ 2 :=
    sum_range_div_sub_log_le hlogz2 hu_lo_le hL_pos hL_le hv_Nper_le hv_Nper_diff
  have hsum_k_L_ub : ∑ k ∈ range N_per, L / v k ≤ 3 * Real.log (Real.log x + 2) := by
    have h1 := (abs_le.mp hsum_k_L_bd).2
    have hlog_le : Real.log (Real.log x / Real.log z) ≤ Real.log (Real.log x + 2) := by
      refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
      calc Real.log x / Real.log z ≤ Real.log x / 1 :=
            div_le_div_of_nonneg_left (by linarith) zero_lt_one (by linarith)
        _ ≤ Real.log x + 2 := by rw [div_one]; linarith
    linarith [hlog_uh2_gt1]
  have hper_err : ∀ k ∈ range N_per,
      |∑ p ∈ primesInRange (Real.exp (v k)) (Real.exp (v (k + 1))),
          g (a * Real.log (p : ℝ)) / (p : ℝ) - μ * (L / v k)| ≤
        (1 / v k - 1 / v (k + 1)) * (L + C₀ * (Real.log x + 2) * E_z) +
        2 * (L / v k) * δ + 2 * (m : ℝ) * C₀ * (1 + h) * E_z / v k := fun k hk ↦ by
    have hk_lt : k < N_per := mem_range.mp hk
    have hv_k_ge : Real.log z ≤ v k := by rw [← hv0]; exact hv_mono (Nat.zero_le k)
    have hv_k1_eq : v (k + 1) = v k + L := by dsimp only [v]; push_cast; ring
    have hv_k1_le : v k + L ≤ Real.log x := by
      rw [← hv_k1_eq]; exact (hv_mono hk_lt).trans hv_Nper_le
    have hEz_w : ∀ w, v k ≤ w → Real.exp (-c₀ * Real.sqrt w) ≤ E_z := fun w hw ↦ by
      refine Real.exp_le_exp.mpr ?_; have := Real.sqrt_le_sqrt (hv_k_ge.trans hw); nlinarith
    rw [hv_k1_eq]
    exact periodic_period_err_le hper hlip hnn hle1 hμ ha rfl (by linarith) hv_k1_le hm_pos
      hδ_pos hδ_lt1 hah_le_δ hEz_w hPNT hC₀ hEz_pos
  have hsum_inv_diff :
      ∑ k ∈ range N_per, (1 / v k - 1 / v (k + 1)) ≤ 1 / Real.log z := by
    have hte : ∀ N : ℕ, ∑ k ∈ range N, (1 / v k - 1 / v (k + 1)) =
        1 / Real.log z - 1 / v N := fun N ↦ by
      induction N with
      | zero => simp [hv0]
      | succ N ih => rw [sum_range_succ, ih]; ring
    rw [hte N_per]
    have hv_pos : 0 < v N_per := by linarith
    linarith [show (0 : ℝ) ≤ 1 / v N_per by positivity]
  have hterm1 : (∑ k ∈ range N_per, (1 / v k - 1 / v (k + 1))) *
      (L + C₀ * (Real.log x + 2) * E_z) ≤ 1 + C₀ := by
    have hpos : 0 ≤ L + C₀ * (Real.log x + 2) * E_z := by positivity
    calc (∑ k ∈ range N_per, (1 / v k - 1 / v (k + 1))) *
            (L + C₀ * (Real.log x + 2) * E_z)
        ≤ (1 / Real.log z) * (L + C₀ * (Real.log x + 2) * E_z) :=
          mul_le_mul_of_nonneg_right hsum_inv_diff hpos
      _ = L / Real.log z + C₀ * ((Real.log x + 2) * E_z) / Real.log z := by ring
      _ ≤ 1 + C₀ * 1 / 2 := by
          have hLu : L / Real.log z ≤ 1 := (div_le_one (by linarith)).mpr hL_le
          gcongr
      _ ≤ 1 + C₀ := by linarith
  have hterm2 : ∑ k ∈ range N_per, 2 * (L / v k) * δ ≤ 6 := by
    rw [← sum_mul, ← mul_sum]
    calc 2 * (∑ k ∈ range N_per, L / v k) * δ
        ≤ 2 * (3 * Real.log (Real.log x + 2)) * δ := by gcongr
      _ = 6 * (Real.log (Real.log x + 2) * (Real.log (Real.log x + 2))⁻¹) := by
          dsimp only [δ]; ring
      _ = 6 := by rw [mul_inv_cancel₀ (by linarith)]; ring
  have hNper_m_Ez : (N_per : ℝ) * (m : ℝ) * E_z ≤ 3 :=
    nper_mul_m_mul_ez_le ha rfl hL_pos hlogz2 hu_lo_le hδ_pos rfl
      (Nat.floor_le (div_nonneg (sub_nonneg.mpr hu_lo_le) hL_pos.le))
      (by
        have hceil := Nat.ceil_lt_add_one
          (div_nonneg (by linarith [Real.pi_pos] : 0 ≤ L + Real.pi) hδ_pos.le)
        have hm_eq : (m : ℝ) = (⌈(L + Real.pi) / δ⌉₊ : ℝ) + 1 := by
          dsimp only [m]; push_cast; ring
        linarith)
      hEz_pos.le hEz_bd
  have hterm3 :
      ∑ k ∈ range N_per, 2 * (m : ℝ) * C₀ * (1 + h) * E_z / v k ≤ 6 * C₀ := by
    have hpt : ∀ k ∈ range N_per,
        2 * (m : ℝ) * C₀ * (1 + h) * E_z / v k ≤ 2 * (m : ℝ) * C₀ * E_z := fun k _ ↦ by
      have hvk_ge2 : 2 ≤ v k := hlogz2.trans (by rw [← hv0]; exact hv_mono (Nat.zero_le k))
      have h1h : 1 + h ≤ 2 := by linarith [hh_le_δ]
      calc 2 * (m : ℝ) * C₀ * (1 + h) * E_z / v k
          ≤ 2 * (m : ℝ) * C₀ * 2 * E_z / 2 := by gcongr
        _ = 2 * (m : ℝ) * C₀ * E_z := by ring
    calc ∑ k ∈ range N_per, 2 * (m : ℝ) * C₀ * (1 + h) * E_z / v k
        ≤ ∑ _ ∈ range N_per, 2 * (m : ℝ) * C₀ * E_z := sum_le_sum hpt
      _ = 2 * C₀ * ((N_per : ℝ) * (m : ℝ) * E_z) := by
          rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ 2 * C₀ * 3 := by gcongr
      _ = 6 * C₀ := by ring
  have hsum_per_err :
      |∑ k ∈ range N_per,
          ∑ p ∈ primesInRange (Real.exp (v k)) (Real.exp (v (k + 1))),
            g (a * Real.log (p : ℝ)) / (p : ℝ) -
          μ * ∑ k ∈ range N_per, L / v k| ≤ (1 + C₀) + 6 + 6 * C₀ := by
    rw [mul_sum, ← sum_sub_distrib]
    calc |∑ k ∈ range N_per, _|
        ≤ ∑ k ∈ range N_per,
            |∑ p ∈ primesInRange (Real.exp (v k)) (Real.exp (v (k + 1))),
              g (a * Real.log (p : ℝ)) / (p : ℝ) - μ * (L / v k)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ range N_per,
            ((1 / v k - 1 / v (k + 1)) * (L + C₀ * (Real.log x + 2) * E_z) +
              2 * (L / v k) * δ + 2 * (m : ℝ) * C₀ * (1 + h) * E_z / v k) :=
          sum_le_sum hper_err
      _ = (∑ k ∈ range N_per, (1 / v k - 1 / v (k + 1))) *
            (L + C₀ * (Real.log x + 2) * E_z) +
            (∑ k ∈ range N_per, 2 * (L / v k) * δ) +
            ∑ k ∈ range N_per, 2 * (m : ℝ) * C₀ * (1 + h) * E_z / v k := by
          simp_rw [sum_add_distrib, sum_mul]
      _ ≤ (1 + C₀) + 6 + 6 * C₀ := by linarith
  have hlog_err : |μ * ∑ k ∈ range N_per, L / v k -
      μ * Real.log (Real.log x / Real.log z)| ≤ 2 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hμ_nn]
    exact (mul_le_mul hμ_le1 hsum_k_L_bd (abs_nonneg _) zero_le_one).trans_eq (one_mul 2)
  rw [hper_split]
  let P_main : ℝ := ∑ k ∈ range N_per,
    ∑ p ∈ primesInRange (Real.exp (v k)) (Real.exp (v (k + 1))),
      g (a * Real.log (p : ℝ)) / (p : ℝ) - μ * ∑ k ∈ range N_per, L / v k
  let P_log : ℝ :=
    μ * ∑ k ∈ range N_per, L / v k - μ * Real.log (Real.log x / Real.log z)
  let P_rem : ℝ :=
    ∑ p ∈ primesInRange (Real.exp (v N_per)) x, g (a * Real.log (p : ℝ)) / (p : ℝ)
  have hP_main : |P_main| ≤ (1 + C₀) + 6 + 6 * C₀ := hsum_per_err
  have hP_log : |P_log| ≤ 2 := hlog_err
  have hP_rem : |P_rem| ≤ 1 + C₀ := hrem_bd
  have hsplit_all :
      (∑ k ∈ range N_per,
          ∑ p ∈ primesInRange (Real.exp (v k)) (Real.exp (v (k + 1))),
            g (a * Real.log (p : ℝ)) / (p : ℝ)) + P_rem -
        μ * Real.log (Real.log x / Real.log z) = (P_main + P_log) + P_rem := by
    dsimp only [P_main, P_log]; ring
  rw [hsplit_all]
  calc |(P_main + P_log) + P_rem|
      ≤ |P_main| + |P_log| + |P_rem| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ ((1 + C₀) + 6 + 6 * C₀) + 2 + (1 + C₀) :=
        add_le_add (add_le_add hP_main hP_log) hP_rem
    _ = 8 * C₀ + 10 := by ring

private lemma archTwist_eq_cexp_mul_I (t : ℝ) {p : ℕ} (hp : p ≠ 0) :
    archTwist t p = Complex.exp ((t * Real.log (p : ℝ) : ℝ) * Complex.I) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  rw [archTwist_apply_of_ne_zero t hp, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp),
    ← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le]
  congr 1; push_cast; ring

private lemma norm_archTwist_add_archTwist (t₁ t₂ : ℝ) {p : ℕ} (hp : p ≠ 0) :
    ‖starRingEnd ℂ (archTwist t₁ p) + starRingEnd ℂ (archTwist t₂ p)‖ =
      2 * |Real.cos ((|t₂ - t₁| / 2) * Real.log (p : ℝ))| := by
  rw [← map_add, Complex.norm_conj, archTwist_eq_cexp_mul_I t₁ hp,
    archTwist_eq_cexp_mul_I t₂ hp]
  set α : ℝ := (t₁ + t₂) / 2 * Real.log (p : ℝ)
  set β : ℝ := (t₂ - t₁) / 2 * Real.log (p : ℝ)
  have hsum : Complex.exp ((t₁ * Real.log (p : ℝ) : ℝ) * Complex.I) +
      Complex.exp ((t₂ * Real.log (p : ℝ) : ℝ) * Complex.I) =
      Complex.exp ((α : ℂ) * Complex.I) * ((2 * Real.cos β : ℝ) : ℂ) := by
    rw [show (t₁ * Real.log (p : ℝ) : ℝ) * Complex.I =
          (α : ℂ) * Complex.I - (β : ℂ) * Complex.I by dsimp only [α, β]; push_cast; ring,
      show (t₂ * Real.log (p : ℝ) : ℝ) * Complex.I =
          (α : ℂ) * Complex.I + (β : ℂ) * Complex.I by dsimp only [α, β]; push_cast; ring,
      Complex.exp_sub, Complex.exp_add, div_eq_mul_inv, ← mul_add]
    congr 1
    rw [← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_neg, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  rw [hsum, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
  rcases le_total t₁ t₂ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    simp only [β, neg_div, neg_mul, Real.cos_neg]

private lemma norm_archTwist_sub_archTwist (t₁ t₂ : ℝ) {p : ℕ} (hp : p ≠ 0) :
    ‖archTwist t₁ p - archTwist t₂ p‖ =
      2 * |Real.sin ((|t₂ - t₁| / 2) * Real.log (p : ℝ))| := by
  rw [archTwist_eq_cexp_mul_I t₁ hp, archTwist_eq_cexp_mul_I t₂ hp]
  set α : ℝ := (t₁ + t₂) / 2 * Real.log (p : ℝ)
  set β : ℝ := (t₂ - t₁) / 2 * Real.log (p : ℝ)
  have hdiff : Complex.exp ((t₁ * Real.log (p : ℝ) : ℝ) * Complex.I) -
      Complex.exp ((t₂ * Real.log (p : ℝ) : ℝ) * Complex.I) =
      Complex.exp ((α : ℂ) * Complex.I) * (-Complex.I * ((2 * Real.sin β : ℝ) : ℂ)) := by
    rw [show (t₁ * Real.log (p : ℝ) : ℝ) * Complex.I =
          (α : ℂ) * Complex.I - (β : ℂ) * Complex.I by dsimp only [α, β]; push_cast; ring,
      show (t₂ * Real.log (p : ℝ) : ℝ) * Complex.I =
          (α : ℂ) * Complex.I + (β : ℂ) * Complex.I by dsimp only [α, β]; push_cast; ring,
      Complex.exp_sub, Complex.exp_add]
    have hsin : (Complex.exp ((β : ℂ) * Complex.I))⁻¹ - Complex.exp ((β : ℂ) * Complex.I) =
        -Complex.I * ((2 * Real.sin β : ℝ) : ℂ) := by
      rw [← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_neg, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
      push_cast; ring
    rw [div_eq_mul_inv, ← mul_sub, hsin]
  rw [hdiff, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_neg, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
  rcases le_total t₁ t₂ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    simp only [β, neg_div, neg_mul, Real.sin_neg, abs_neg]

/-- **Cosine repulsion bound for `Pretentious.distanceSqOn`**: for `f : ℕ → ℂ` with
`‖f p‖ ≤ 1` on `primesInRange z x`, `t₁, t₂ : ℝ`, and `exp 2 ≤ z ≤ x` satisfying
`|t₂ - t₁| * log z ≥ 2π` and `log z ≥ c (log(2 + |t₂ - t₁|) + log(log x + 2))^2`,
$\mathbb{D}^2(f, n^{it_1}; z, x) + \mathbb{D}^2(f, n^{it_2}; z, x) \ge
2(1 - 2/\pi) \log(\log x / \log z) - C$. -/
theorem exists_cos_repulsion_distanceSqOn_ge :
    ∃ c_cos C_cos : ℝ, 0 < c_cos ∧ 0 < C_cos ∧
      ∀ {f : ℕ → ℂ} {t₁ t₂ z x : ℝ},
        (∀ p ∈ primesInRange z x, ‖f p‖ ≤ 1) →
        Real.exp 2 ≤ z → z ≤ x →
        2 * Real.pi ≤ |t₂ - t₁| * Real.log z →
        c_cos * (Real.log (2 + |t₂ - t₁|) + Real.log (Real.log x + 2)) ^ 2 ≤ Real.log z →
        2 * (1 - 2 / Real.pi) * Real.log (Real.log x / Real.log z) - C_cos ≤
          distanceSqOn f (archTwist t₁) z x + distanceSqOn f (archTwist t₂) z x := by
  obtain ⟨c_p, C_p, hc_p, hC_p, havg⟩ := sum_primesInRange_periodic_div_sub_le
  refine ⟨c_p, 2 * C_p, hc_p, by positivity, ?_⟩
  intro f t₁ t₂ z x hf hexp2_z hzx hpi hcut
  have hz_pos : 0 < z := lt_of_lt_of_le (Real.exp_pos 2) hexp2_z
  have hlogz : 2 ≤ Real.log z := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hexp2_z
  have hx_pos : 0 < x := by linarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by
    linarith [show (2 : ℝ) ≤ Real.exp 2 by linarith [Real.add_one_le_exp (2 : ℝ)]])
  let g : ℝ → ℝ := fun u ↦ 1 - |Real.cos u|
  have hper : ∀ u, g (u + Real.pi) = g u := fun u ↦ by simp [g]
  have hlip : ∀ u v, |g u - g v| ≤ |u - v| := fun u v ↦ by
    dsimp only [g]
    rw [show 1 - |Real.cos u| - (1 - |Real.cos v|) = |Real.cos v| - |Real.cos u| by ring]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans
      ((Real.abs_cos_sub_cos_le v u).trans_eq (abs_sub_comm v u))
  have hnn : ∀ u, 0 ≤ g u := fun u ↦ sub_nonneg.mpr (Real.abs_cos_le_one u)
  have hle1 : ∀ u, g u ≤ 1 := fun u ↦ sub_le_self 1 (abs_nonneg _)
  have hint_g : (1 / Real.pi) * ∫ u in (0 : ℝ)..Real.pi, g u = 1 - 2 / Real.pi := by
    have h1 : ∫ u in (0 : ℝ)..Real.pi, g u =
        (∫ _ in (0 : ℝ)..Real.pi, (1 : ℝ)) - ∫ u in (0 : ℝ)..Real.pi, |Real.cos u| :=
      intervalIntegral.integral_sub intervalIntegrable_const
        (Real.continuous_cos.abs.intervalIntegrable _ _)
    have h2 : ∫ u in (0 : ℝ)..Real.pi, |Real.cos u| =
        (∫ u in (0 : ℝ)..(Real.pi / 2), Real.cos u) +
          ∫ u in (Real.pi / 2)..Real.pi, (-Real.cos u) := by
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (Real.continuous_cos.abs.intervalIntegrable 0 (Real.pi / 2))
        (Real.continuous_cos.abs.intervalIntegrable (Real.pi / 2) Real.pi)).symm
      rw [hsplit]; congr 1
      · refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hu
        exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩)
      · refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi)] at hu
        exact abs_of_nonpos
          (Real.cos_nonpos_of_pi_div_two_le_of_le hu.1 (by linarith [hu.2, Real.pi_pos]))
    have ha : ∫ u in (0 : ℝ)..(Real.pi / 2), Real.cos u = 1 := by simp [integral_cos]
    have hb : ∫ u in (Real.pi / 2)..Real.pi, (-Real.cos u) = 1 := by
      rw [intervalIntegral.integral_neg, integral_cos]; norm_num
    rw [h1, h2, ha, hb, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    field_simp [Real.pi_ne_zero]; ring
  set a : ℝ := |t₂ - t₁| / 2
  have ha_pos : 0 < a := by
    have h1 : 0 < |t₂ - t₁| * Real.log z := lt_of_lt_of_le (by positivity) hpi
    have h2 : 0 < |t₂ - t₁| := pos_of_mul_pos_left h1 (by linarith)
    dsimp only [a]; linarith
  have hpi_az : Real.pi ≤ a * Real.log z := by dsimp only [a]; linarith
  have hcut' : c_p * (Real.log (2 + a) + Real.log (Real.log x + 2)) ^ 2 ≤ Real.log z := by
    have hlog_nn : 0 ≤ Real.log (2 + a) + Real.log (Real.log x + 2) :=
      add_nonneg (Real.log_nonneg (by linarith [ha_pos])) (Real.log_nonneg (by linarith))
    refine le_trans ?_ hcut
    gcongr; dsimp only [a]; linarith [abs_nonneg (t₂ - t₁)]
  have havg_bd :=
    (abs_le.mp (havg hper hlip hnn hle1 hint_g.symm ha_pos hexp2_z hzx hpi_az hcut')).1
  have hdist_ge :
      2 * ∑ p ∈ primesInRange z x, g (a * Real.log (p : ℝ)) / (p : ℝ) ≤
        distanceSqOn f (archTwist t₁) z x + distanceSqOn f (archTwist t₂) z x := by
    rw [distanceSqOn_def, distanceSqOn_def, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p hp ↦ ?_
    have hp_pr : p.Prime := (mem_primesInRange.mp hp).1
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pr.pos
    have hsum_re : ((f p * starRingEnd ℂ (archTwist t₁ p)) +
        (f p * starRingEnd ℂ (archTwist t₂ p))).re ≤
        2 * |Real.cos (a * Real.log (p : ℝ))| := by
      calc ((f p * starRingEnd ℂ (archTwist t₁ p)) +
            (f p * starRingEnd ℂ (archTwist t₂ p))).re
          ≤ ‖f p * starRingEnd ℂ (archTwist t₁ p) +
              f p * starRingEnd ℂ (archTwist t₂ p)‖ := Complex.re_le_norm _
        _ = ‖f p‖ *
              ‖starRingEnd ℂ (archTwist t₁ p) + starRingEnd ℂ (archTwist t₂ p)‖ := by
            rw [← mul_add, norm_mul]
        _ ≤ 1 * (2 * |Real.cos (a * Real.log (p : ℝ))|) := by
            rw [norm_archTwist_add_archTwist t₁ t₂ hp_pr.ne_zero]
            exact mul_le_mul (hf p hp) le_rfl (by positivity) zero_le_one
        _ = 2 * |Real.cos (a * Real.log (p : ℝ))| := one_mul _
    have hineq : 2 * g (a * Real.log (p : ℝ)) ≤
        (1 - (f p * starRingEnd ℂ (archTwist t₁ p)).re) +
          (1 - (f p * starRingEnd ℂ (archTwist t₂ p)).re) := by
      dsimp only [g]; rw [Complex.add_re] at hsum_re; linarith
    calc 2 * (g (a * Real.log (p : ℝ)) / (p : ℝ))
        = (2 * g (a * Real.log (p : ℝ))) / (p : ℝ) := by ring
      _ ≤ ((1 - (f p * starRingEnd ℂ (archTwist t₁ p)).re) +
            (1 - (f p * starRingEnd ℂ (archTwist t₂ p)).re)) / (p : ℝ) :=
          div_le_div_of_nonneg_right hineq hp_pos.le
      _ = (1 - (f p * starRingEnd ℂ (archTwist t₁ p)).re) / (p : ℝ) +
            (1 - (f p * starRingEnd ℂ (archTwist t₂ p)).re) / (p : ℝ) := add_div _ _ _
  linarith

/-- **Sine difference prime-sum upper bound**: for all `t₁, t₂ : ℝ` and `exp 2 ≤ z ≤ x`
satisfying `log z ≥ c (log(2 + |t₂ - t₁|) + log(log x + 2))^2`,
$\sum_{z < p \le x} \|p^{it_1} - p^{it_2}\| / p \le \frac{4}{\pi}\log(\log x / \log z) + C$. -/
theorem exists_sin_diff_prime_sum_le :
    ∃ c_sin C_sin : ℝ, 0 < c_sin ∧ 0 < C_sin ∧
      ∀ {t₁ t₂ z x : ℝ},
        Real.exp 2 ≤ z → z ≤ x →
        c_sin * (Real.log (2 + |t₂ - t₁|) + Real.log (Real.log x + 2)) ^ 2 ≤ Real.log z →
        ∑ p ∈ primesInRange z x,
          ‖archTwist t₁ p - archTwist t₂ p‖ / (p : ℝ) ≤
            (4 / Real.pi) * Real.log (Real.log x / Real.log z) + C_sin := by
  obtain ⟨c_p, C_p, hc_p, hC_p, havg⟩ := sum_primesInRange_periodic_div_sub_le
  refine ⟨c_p, 2 * C_p + 10 * Real.pi, hc_p, by positivity, ?_⟩
  intro t₁ t₂ z x hexp2_z hzx hcut
  have hz_pos : 0 < z := lt_of_lt_of_le (Real.exp_pos 2) hexp2_z
  have hlogz : 2 ≤ Real.log z := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hexp2_z
  have hz_ge2 : 2 ≤ z :=
    (by linarith [Real.add_one_le_exp (2 : ℝ)] : (2 : ℝ) ≤ Real.exp 2).trans hexp2_z
  have hx_ge2 : 2 ≤ x := hz_ge2.trans hzx
  have hlogx2 : 2 ≤ Real.log x := hlogz.trans (Real.log_le_log hz_pos hzx)
  have hlog_ratio_nn : 0 ≤ Real.log (Real.log x / Real.log z) :=
    Real.log_nonneg ((one_le_div (by linarith)).mpr (Real.log_le_log hz_pos hzx))
  set a : ℝ := |t₂ - t₁| / 2
  have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
  rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
  · have ht_eq : t₁ = t₂ := by
      have : |t₂ - t₁| = 0 := by dsimp only [a] at ha0; linarith
      linarith [abs_eq_zero.mp this]
    subst ht_eq; simp only [sub_self, norm_zero, zero_div, sum_const_zero]; positivity
  · let g : ℝ → ℝ := fun u ↦ |Real.sin u|
    have hper : ∀ u, g (u + Real.pi) = g u := fun u ↦ by simp [g]
    have hlip : ∀ u v, |g u - g v| ≤ |u - v| := fun u v ↦ by
      dsimp only [g]; exact (abs_abs_sub_abs_le_abs_sub _ _).trans (Real.abs_sin_sub_sin_le u v)
    have hnn : ∀ u, 0 ≤ g u := fun _ ↦ abs_nonneg _
    have hle1 : ∀ u, g u ≤ 1 := fun u ↦ Real.abs_sin_le_one u
    have hint_g : (1 / Real.pi) * ∫ u in (0 : ℝ)..Real.pi, g u = 2 / Real.pi := by
      have heq : ∫ u in (0 : ℝ)..Real.pi, g u = ∫ u in (0 : ℝ)..Real.pi, Real.sin u := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le Real.pi_pos.le] at hu
        exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hu)
      rw [heq, integral_sin, Real.cos_pi, Real.cos_zero]; ring
    have hcut_a : c_p * (Real.log (2 + a) + Real.log (Real.log x + 2)) ^ 2 ≤ Real.log z := by
      have hlog_nn : 0 ≤ Real.log (2 + a) + Real.log (Real.log x + 2) :=
        add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith))
      refine le_trans ?_ hcut; gcongr; dsimp only [a]; linarith [abs_nonneg (t₂ - t₁)]
    have hsum_eq_g : ∀ {A B : ℝ},
        ∑ p ∈ primesInRange A B, ‖archTwist t₁ p - archTwist t₂ p‖ / (p : ℝ) =
          2 * ∑ p ∈ primesInRange A B,
            g (a * Real.log (p : ℝ)) / (p : ℝ) := fun {A B} ↦ by
      rw [mul_sum]; refine sum_congr rfl fun p hp ↦ ?_
      rw [norm_archTwist_sub_archTwist t₁ t₂ (mem_primesInRange.mp hp).1.ne_zero]
      dsimp only [g, a]; ring
    by_cases hpi_az : Real.pi ≤ a * Real.log z
    · have havg_bd := (abs_le.mp (havg hper hlip hnn hle1 hint_g.symm ha_pos hexp2_z hzx hpi_az
        hcut_a)).2
      rw [hsum_eq_g]
      have : (4 / Real.pi) * Real.log (Real.log x / Real.log z) =
          2 * ((2 / Real.pi) * Real.log (Real.log x / Real.log z)) := by ring
      linarith [Real.pi_pos]
    · push Not at hpi_az
      have ha_lt : a < Real.pi / 2 :=
        ((lt_div_iff₀ (by linarith)).mpr hpi_az).trans_le
          (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hlogz)
      have hsmall_bd : ∀ {B : ℝ}, B ≤ Real.exp (Real.pi / a) →
          ∑ p ∈ primesInRange z B,
            ‖archTwist t₁ p - archTwist t₂ p‖ / (p : ℝ) ≤ 10 * Real.pi :=
        fun {B} hB ↦ by
        by_cases hBz : B < 2
        · have hempty : primesInRange z B = ∅ := by
            ext p; simp only [mem_primesInRange, notMem_empty, iff_false, not_and]
            intro hp _ hpB
            exact absurd ((Nat.cast_le.mpr hp.two_le).trans hpB) (not_le.mpr hBz)
          rw [hempty, sum_empty]; positivity
        · push Not at hBz
          have hB_pos : 0 < B := by linarith
          have hsub : primesInRange z B ⊆ Nat.primesLE ⌊B⌋₊ := fun p hp ↦ by
            rcases mem_primesInRange.mp hp with ⟨hp_pr, _, hpB⟩
            exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hB_pos.le).mpr hpB, hp_pr⟩
          have hpt :
              ∑ p ∈ primesInRange z B, ‖archTwist t₁ p - archTwist t₂ p‖ / (p : ℝ) ≤
              2 * a * ∑ p ∈ primesInRange z B, Real.log (p : ℝ) / (p : ℝ) := by
            rw [hsum_eq_g]; simp_rw [mul_sum]; refine sum_le_sum fun p hp ↦ ?_
            rcases mem_primesInRange.mp hp with ⟨hp_pr, _, _⟩
            have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pr.pos
            have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
              Real.log_nonneg (Nat.one_le_cast.mpr hp_pr.one_le)
            have hsin : |Real.sin (a * Real.log (p : ℝ))| ≤ a * Real.log (p : ℝ) :=
              (Real.abs_sin_le_abs).trans_eq (abs_of_nonneg (mul_nonneg ha_pos.le hlog_nn))
            calc 2 * (g (a * Real.log (p : ℝ)) / (p : ℝ))
                ≤ 2 * ((a * Real.log (p : ℝ)) / (p : ℝ)) := by gcongr
              _ = 2 * a * (Real.log (p : ℝ) / (p : ℝ)) := by ring
          have hsub_sum : ∑ p ∈ primesInRange z B, Real.log (p : ℝ) / (p : ℝ) ≤
              ∑ p ∈ Nat.primesLE ⌊B⌋₊, Real.log (p : ℝ) / (p : ℝ) :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
          have hmert := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le hBz)).2
          have hlogB_le : Real.log B ≤ Real.pi / a :=
            (Real.log_le_log hB_pos hB).trans_eq (Real.log_exp _)
          calc ∑ p ∈ primesInRange z B, ‖archTwist t₁ p - archTwist t₂ p‖ / (p : ℝ)
              ≤ 2 * a * ∑ p ∈ Nat.primesLE ⌊B⌋₊, Real.log (p : ℝ) / (p : ℝ) :=
                hpt.trans (mul_le_mul_of_nonneg_left hsub_sum (by positivity))
            _ ≤ 2 * a * (Real.pi / a + 7) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = 2 * Real.pi + 14 * a := by field_simp [ha_pos.ne']; ring
            _ ≤ 2 * Real.pi + 14 * (Real.pi / 2) := by gcongr
            _ ≤ 10 * Real.pi := by linarith [Real.pi_pos]
      set z₁ : ℝ := Real.exp (Real.pi / a)
      by_cases hxz₁ : x ≤ z₁
      · refine (hsmall_bd hxz₁).trans ?_
        have h1 : 0 ≤ (4 / Real.pi) * Real.log (Real.log x / Real.log z) := by positivity
        linarith [hC_p]
      · push Not at hxz₁
        have hz_lt_z₁ : z ≤ z₁ := by
          rw [← Real.exp_log hz_pos]
          exact Real.exp_le_exp.mpr ((lt_div_iff₀ ha_pos).mpr (by linarith)).le
        rw [primesInRange_split hz_lt_z₁ hxz₁.le]
        have h1 :
            ∑ p ∈ primesInRange z z₁,
              ‖archTwist t₁ p - archTwist t₂ p‖ / (p : ℝ) ≤ 10 * Real.pi :=
          hsmall_bd le_rfl
        have hlogz₁ : Real.pi / a = Real.log z₁ := (Real.log_exp _).symm
        have hexp2_z₁ : Real.exp 2 ≤ z₁ := hexp2_z.trans hz_lt_z₁
        have hlogz₁_ge2 : 2 ≤ Real.log z₁ := hlogz.trans (Real.log_le_log hz_pos hz_lt_z₁)
        have hpi_az₁ : Real.pi ≤ a * Real.log z₁ := by
          rw [← hlogz₁]; exact le_of_eq (mul_div_cancel₀ _ ha_pos.ne').symm
        have hcut_z₁ :
            c_p * (Real.log (2 + a) + Real.log (Real.log x + 2)) ^ 2 ≤ Real.log z₁ :=
          hcut_a.trans (Real.log_le_log hz_pos hz_lt_z₁)
        have havg_bd := (abs_le.mp (havg hper hlip hnn hle1 hint_g.symm ha_pos hexp2_z₁ hxz₁.le
          hpi_az₁ hcut_z₁)).2
        have hlog_mono : Real.log (Real.log x / Real.log z₁) ≤
            Real.log (Real.log x / Real.log z) :=
          Real.log_le_log (div_pos (by linarith) (by linarith))
            (div_le_div_of_nonneg_left (by linarith) (by linarith)
              (Real.log_le_log hz_pos hz_lt_z₁))
        have h2 :
            ∑ p ∈ primesInRange z₁ x,
              ‖archTwist t₁ p - archTwist t₂ p‖ / (p : ℝ) ≤
                (4 / Real.pi) * Real.log (Real.log x / Real.log z) + 2 * C_p := by
          rw [hsum_eq_g]
          have hmul := mul_le_mul_of_nonneg_left hlog_mono (by positivity : 0 ≤ 4 / Real.pi)
          have : (4 / Real.pi) * Real.log (Real.log x / Real.log z₁) =
              2 * ((2 / Real.pi) * Real.log (Real.log x / Real.log z₁)) := by ring
          linarith
        linarith

end PeriodicPrimeAveraging

end Pretentious
