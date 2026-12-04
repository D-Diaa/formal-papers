module

public import PaperLib.NumberTheory.Pretentious.Basic

import PaperLib.NumberTheory.Analytic.LargeSieve.Arithmetic
import PaperLib.NumberTheory.Analytic.LargeSieve.Basic
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.Pretentious.Halasz
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Chebyshev

/-!
# Shifted Montgomery–Brun–Titchmarsh Prime Averaging

Extends Montgomery's Brun–Titchmarsh prime-averaging inequality
(`PaperLib.NumberTheory.Pretentious.HalaszAveraging`) to shifted partial-sum differences
$$\Delta(u) := \sum_{1 \le n \le u} f(n) - y^{1 + i t_0} \sum_{1 \le n \le u / y} f(n)$$
for $1$-bounded completely multiplicative $f : \mathrm{ArithmeticFunction}\,\mathbb{C}$,
$1 \le y \le x^{1/2}$, and $t_0 \in \mathbb{R}$, reducing $\|\Delta(x)\| / x$ to the logarithmic
average $\frac{1}{\log x} \int_1^x \|\Delta(u)\| / u^2\,du$.

## Main declarations

* `Pretentious.norm_shifted_sum_Icc_div_le_integral`
-/

@[expose] public section

open Complex Real Filter Finset MeasureTheory
open scoped BigOperators Topology

namespace Pretentious

section ShiftedAveraging

private lemma integral_inv_sq_Ioc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in Set.Ioc a b, (1 : ℝ) / u ^ 2 = 1 / a - 1 / b := by
  rw [← intervalIntegral.integral_of_le hab]
  have hpow : ∫ u in a..b, (1 : ℝ) / u ^ 2 = ∫ u in a..b, u ^ (-2 : ℝ) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hab] at hu
    have hu_pos : 0 < u := ha.trans_le hu.1
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le,
      Real.rpow_natCast, one_div]
  rw [hpow, integral_rpow (Or.inr ⟨by norm_num, fun h ↦ by
    rcases Set.mem_uIcc.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith⟩)]
  norm_num; rw [Real.rpow_neg_one, Real.rpow_neg_one]; ring

private lemma integral_log_le_sum_Icc :
    ∀ N : ℕ, 1 ≤ N →
      ∫ u in (1 : ℝ)..(N : ℝ), Real.log u ≤ ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ)
  | 0, h => by omega
  | m + 1, _ => by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have h1m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hm_m1 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hcont1 : ContinuousOn Real.log (Set.uIcc (1 : ℝ) ((m + 1 : ℕ) : ℝ)) :=
        Real.continuousOn_log.mono fun u hu ↦ by
          rw [Set.uIcc_of_le (h1m.trans hm_m1)] at hu
          exact Set.mem_compl_singleton_iff.mpr (by linarith [hu.1])
      have hmem : (m : ℝ) ∈ Set.uIcc (1 : ℝ) ((m + 1 : ℕ) : ℝ) :=
        Set.mem_uIcc.mpr (Or.inl ⟨h1m, hm_m1⟩)
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hcont1.mono (Set.uIcc_subset_uIcc_left hmem)).intervalIntegrable (μ := volume))
        ((hcont1.mono (Set.uIcc_subset_uIcc_right hmem)).intervalIntegrable (μ := volume))).symm
      have hstep : ∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), Real.log u ≤
          Real.log ((m + 1 : ℕ) : ℝ) := by
        have hle_on : ∀ u ∈ Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ),
            Real.log u ≤ Real.log ((m + 1 : ℕ) : ℝ) := fun u hu ↦
          Real.log_le_log (hm_pos.trans_le hu.1) hu.2
        have hint_m : IntervalIntegrable Real.log volume (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
          (hcont1.mono (Set.uIcc_subset_uIcc_right hmem)).intervalIntegrable
        calc ∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), Real.log u
            ≤ ∫ _ in (m : ℝ)..((m + 1 : ℕ) : ℝ), Real.log ((m + 1 : ℕ) : ℝ) :=
              intervalIntegral.integral_mono_on hm_m1 hint_m intervalIntegrable_const hle_on
          _ = Real.log ((m + 1 : ℕ) : ℝ) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
      have hsplit_sum : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, hsplit_sum, Finset.sum_insert (by simp)]
      linarith [integral_log_le_sum_Icc m hm1]

private lemma sum_Icc_log_le_chebyshev {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Real.log x - Real.log (n : ℝ)) ≤ x := by
  set N : ℕ := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.floor_pos.mpr hx
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hint_log : ∫ u in (1 : ℝ)..(N : ℝ), Real.log u =
      (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) + 1 := by
    have hderiv : ∀ u ∈ Set.uIcc (1 : ℝ) (N : ℝ),
        HasDerivAt (fun r : ℝ ↦ r * Real.log r - r) (Real.log u) u := fun u hu ↦ by
      rw [Set.uIcc_of_le (by exact_mod_cast hN1)] at hu
      have hu0 : u ≠ 0 := by linarith [hu.1]
      exact (((hasDerivAt_id u).mul (Real.hasDerivAt_log hu0)).sub
        (hasDerivAt_id u)).congr_deriv (by
          simp only [id_eq, one_mul, mul_inv_cancel₀ hu0]; ring)
    have hcont : ContinuousOn Real.log (Set.uIcc (1 : ℝ) (N : ℝ)) :=
      Real.continuousOn_log.mono fun u hu ↦ by
        rw [Set.uIcc_of_le (by exact_mod_cast hN1)] at hu
        exact Set.mem_compl_singleton_iff.mpr (by linarith [hu.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp only [Real.log_one, mul_zero, zero_sub]; ring
  have hsum_ge := integral_log_le_sum_Icc N hN1
  have hlog_div : Real.log (x / (N : ℝ)) ≤ x / (N : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) hN_pos)
  calc ∑ n ∈ Finset.Icc 1 N, (Real.log x - Real.log (n : ℝ))
      = (N : ℝ) * Real.log x - ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
          nsmul_eq_mul]
    _ ≤ (N : ℝ) * Real.log x - ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ) + 1) := by
        linarith [hint_log ▸ hsum_ge]
    _ = (N : ℝ) * Real.log (x / (N : ℝ)) + (N : ℝ) - 1 := by
        rw [Real.log_div (by linarith) hN_pos.ne']; ring
    _ ≤ (N : ℝ) * (x / (N : ℝ) - 1) + (N : ℝ) - 1 := by gcongr
    _ = x - 1 := by field_simp; ring
    _ ≤ x := by linarith

private lemma sum_primes_Ioc_log_le_brun_titchmarsh {a b : ℝ} (ha : 0 ≤ a) (hab : 2 ≤ b - a) :
    ∑ p ∈ (Finset.Icc 1 ⌊b⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ a < (p : ℝ)),
      Real.log (p : ℝ) ≤ (3 * Real.pi + 4) * (b - a) * Real.log b / Real.log (b - a) := by
  have hb_pos : 0 < b := by linarith
  have hlogb_nn : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
  set S : Finset ℕ := (Finset.Icc 1 ⌊b⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ a < (p : ℝ))
  set Sb : Finset ℕ :=
    (Finset.Icc 1 ⌊b⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ((p : ℕ) : ZMod 1) = 0)
  set Sa : Finset ℕ :=
    (Finset.Icc 1 ⌊a⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ((p : ℕ) : ZMod 1) = 0)
  have hSa_sub : Sa ⊆ Sb := fun p hp ↦ by
    simp only [Sa, Sb, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono (by linarith))⟩, hp.2⟩
  have hS_eq : S = Sb \ Sa := by
    ext p; simp only [S, Sb, Sa, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hp1, hpb⟩, hpr, hpa⟩
      refine ⟨⟨⟨hp1, hpb⟩, hpr, Subsingleton.elim _ _⟩, fun h ↦ ?_⟩
      linarith [(Nat.le_floor_iff ha).mp h.1.2]
    · rintro ⟨⟨⟨hp1, hpb⟩, hpr, _⟩, hnot⟩
      refine ⟨⟨hp1, hpb⟩, hpr, ?_⟩
      by_contra! hle
      exact hnot ⟨⟨hp1, (Nat.le_floor_iff ha).mpr hle⟩, hpr, Subsingleton.elim _ _⟩
  have hcard : (#S : ℝ) =
      (LargeSieve.primeCountMod 1 (0 : ZMod 1) b : ℝ) -
        (LargeSieve.primeCountMod 1 (0 : ZMod 1) a : ℝ) := by
    rw [hS_eq, Finset.card_sdiff_of_subset hSa_sub,
      Nat.cast_sub (Finset.card_le_card hSa_sub),
      LargeSieve.primeCountMod_def, LargeSieve.primeCountMod_def]
  have hbt := LargeSieve.brun_titchmarsh_bound (k := 1) (a := (0 : ZMod 1))
    ⟨1, Subsingleton.elim _ _⟩ ha (by norm_num; linarith : 2 * ((1 : ℕ) : ℝ) ≤ b - a)
  rw [show a + (b - a) = b by ring, Nat.totient_one, Nat.cast_one, one_mul, div_one] at hbt
  have hsum_le : ∑ p ∈ S, Real.log (p : ℝ) ≤ (#S : ℝ) * Real.log b := by
    calc ∑ p ∈ S, Real.log (p : ℝ)
        ≤ ∑ _ ∈ S, Real.log b := Finset.sum_le_sum fun p hp ↦ by
          have hp_mem := Finset.mem_filter.mp hp
          exact Real.log_le_log (Nat.cast_pos.mpr hp_mem.2.1.pos)
            ((Nat.le_floor_iff hb_pos.le).mp (Finset.mem_Icc.mp hp_mem.1).2)
      _ = (#S : ℝ) * Real.log b := by rw [Finset.sum_const, nsmul_eq_mul]
  calc ∑ p ∈ S, Real.log (p : ℝ) ≤ (#S : ℝ) * Real.log b := hsum_le
    _ ≤ ((3 * Real.pi + 4) * (b - a) / Real.log (b - a)) * Real.log b := by
        rw [hcard]; exact mul_le_mul_of_nonneg_right hbt.le hlogb_nn
    _ = (3 * Real.pi + 4) * (b - a) * Real.log b / Real.log (b - a) := by ring

private lemma sum_Icc_logMul_eq_conv {f : ArithmeticFunction ℂ}
    (hf_cm : f.IsCompletelyMultiplicative) {x : ℝ} (hx_pos : 0 < x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * ((Real.log (n : ℝ) : ℝ) : ℂ) =
      ∑ m ∈ Finset.Icc 1 ⌊x⌋₊,
        f m * ∑ d ∈ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊,
          f d * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) := by
  have hlog_eq : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      f n * ((Real.log (n : ℝ) : ℝ) : ℂ) =
        ∑ d ∈ n.divisors,
          f (n / d) * (f d * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ)) :=
    fun n _ ↦ by
      rw [← ArithmeticFunction.vonMangoldt_sum (n := n), Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hmul_eq : n / d * d = n := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
      rw [← mul_assoc, ← hf_cm.map_mul, hmul_eq]
  rw [Finset.sum_congr rfl hlog_eq]
  have hLHS : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ∑ d ∈ n.divisors, f (n / d) * (f d * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ)) =
      ∑ md ∈ (Finset.Icc 1 ⌊x⌋₊).biUnion
        (fun n ↦ n.divisors.image fun d ↦ (n / d, d)),
        f md.1 * (f md.2 * ((ArithmeticFunction.vonMangoldt md.2 : ℝ) : ℂ)) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.sum_image fun _ _ _ _ heq ↦ (Prod.mk.inj heq).2]
    · intro n₁ _ n₂ _ hne
      refine Finset.disjoint_left.mpr fun md h1 h2 ↦ hne ?_
      rcases Finset.mem_image.mp h1 with ⟨d₁, hd₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨d₂, hd₂, h2'⟩
      have hdm1 : n₁ / d₁ * d₁ = n₁ := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd₁)
      have hdm2 : n₂ / d₂ * d₂ = n₂ := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd₂)
      have h1eq := Prod.mk.inj h2'
      rw [← hdm1, ← hdm2, h1eq.1, h1eq.2]
  have hRHS : ∑ m ∈ Finset.Icc 1 ⌊x⌋₊,
        f m * ∑ d ∈ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊,
          f d * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) =
      ∑ md ∈ (Finset.Icc 1 ⌊x⌋₊).biUnion (fun m ↦
        (Finset.Icc 1 ⌊x / (m : ℝ)⌋₊).image fun d ↦ (m, d)),
        f md.1 * (f md.2 * ((ArithmeticFunction.vonMangoldt md.2 : ℝ) : ℂ)) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_image fun _ _ _ _ heq ↦ (Prod.mk.inj heq).2]
    · intro m₁ _ m₂ _ hne
      refine Finset.disjoint_left.mpr fun md h1 h2 ↦ hne ?_
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩
      exact (Prod.mk.inj h2').1.symm
  rw [hLHS, hRHS]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext ⟨m, d⟩
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Nat.mem_divisors, Finset.mem_image]
  constructor
  · rintro ⟨n, ⟨hn1, hn_fl⟩, d', ⟨hd'n, hn0⟩, hpair⟩
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    have hd'_pos : 1 ≤ d' := Nat.pos_of_ne_zero fun h0 ↦ hn0 (eq_zero_of_zero_dvd (h0 ▸ hd'n))
    have hm_pos : 1 ≤ n / d' := Nat.div_pos (Nat.le_of_dvd (by omega) hd'n) hd'_pos
    have hmd_eq : n / d' * d' = n := Nat.div_mul_cancel hd'n
    have hmd_x : ((n / d' : ℕ) : ℝ) * (d' : ℝ) ≤ x := by
      have : ((n : ℕ) : ℝ) ≤ x := (Nat.le_floor_iff hx_pos.le).mp hn_fl
      simpa [← Nat.cast_mul, hmd_eq] using this
    have hm_fl : n / d' ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx_pos.le).mpr
      (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hd'_pos)) hmd_x)
    have hd_fl : d' ≤ ⌊x / ((n / d' : ℕ) : ℝ)⌋₊ :=
      (Nat.le_floor_iff (by positivity)).mpr
        ((le_div_iff₀' (Nat.cast_pos.mpr hm_pos)).mpr hmd_x)
    exact ⟨n / d', ⟨hm_pos, hm_fl⟩, d', ⟨hd'_pos, hd_fl⟩, rfl⟩
  · rintro ⟨m', ⟨hm1, _⟩, d', ⟨hd1, hd_fl⟩, hpair⟩
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    have hmd_x : (m' : ℝ) * (d' : ℝ) ≤ x :=
      (le_div_iff₀' (Nat.cast_pos.mpr hm1)).mp ((Nat.le_floor_iff (by positivity)).mp hd_fl)
    have hmd_fl : m' * d' ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx_pos.le).mpr (by simpa using hmd_x)
    refine ⟨m' * d', ⟨Nat.mul_pos hm1 hd1, hmd_fl⟩, d', ⟨dvd_mul_left d' m',
      (Nat.mul_pos hm1 hd1).ne'⟩, ?_⟩
    simp [Nat.mul_div_cancel _ hd1]

private lemma sum_Icc_rpow_neg_three_quarters_le (x : ℝ) (hx_pos : 0 < x) :
    ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (m : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ^ (-(3 / 4 : ℝ)) ≤
        4 * ((k : ℝ) ^ (1 / 4 : ℝ) - ((k - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk1_le : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h4_le : (4 : ℝ) ≤ 4 * (k : ℝ) := by linarith
    have hconv : (1 - 1 / (k : ℝ)) ^ (1 / 4 : ℝ) ≤ 1 - 1 / (4 * (k : ℝ)) := by
      have hnn : 0 ≤ 1 - 1 / (4 * (k : ℝ)) := by
        have : 1 / (4 * (k : ℝ)) ≤ 1 / 4 :=
          div_le_div_of_nonneg_left zero_le_one (by norm_num) h4_le
        linarith
      have h4 : 1 - 1 / (k : ℝ) ≤ (1 - 1 / (4 * (k : ℝ))) ^ (4 : ℕ) := by
        have hpow := one_add_mul_le_pow (a := -(1 / (4 * (k : ℝ)))) (by linarith) 4
        have h4eq : 1 + (4 : ℕ) * -(1 / (4 * (k : ℝ))) = 1 - 1 / (k : ℝ) := by
          push_cast; field_simp; ring
        linarith
      have hr := Real.rpow_le_rpow (by
        have : 1 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hk1_le
        linarith) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast (1 - 1 / (4 * (k : ℝ))) 4, ← Real.rpow_mul hnn] at hr
      simpa [show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num] using hr
    rcases eq_or_ne k 1 with rfl | hk1
    · norm_num
    · have hk2 : 2 ≤ k := by omega
      have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) * (1 - 1 / (k : ℝ)) := by
        rw [Nat.cast_sub hk, Nat.cast_one]; field_simp
      have h1sub_pos : 0 < 1 - 1 / (k : ℝ) := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        rw [sub_pos, div_lt_one hk_pos]; linarith
      rw [hk_sub, Real.mul_rpow hk_pos.le h1sub_pos.le,
        show (k : ℝ) ^ (1 / 4 : ℝ) -
            (k : ℝ) ^ (1 / 4 : ℝ) * (1 - 1 / (k : ℝ)) ^ (1 / 4 : ℝ) =
          (k : ℝ) ^ (1 / 4 : ℝ) * (1 - (1 - 1 / (k : ℝ)) ^ (1 / 4 : ℝ)) by ring]
      calc (k : ℝ) ^ (-(3 / 4 : ℝ))
          = 4 * ((k : ℝ) ^ (1 / 4 : ℝ) * (1 / (4 * (k : ℝ)))) := by
            rw [show (-(3 / 4 : ℝ)) = (1 / 4 : ℝ) - 1 by norm_num, Real.rpow_sub hk_pos,
              Real.rpow_one]; field_simp
        _ ≤ 4 * ((k : ℝ) ^ (1 / 4 : ℝ) * (1 - (1 - 1 / (k : ℝ)) ^ (1 / 4 : ℝ))) := by
            gcongr; linarith
  have htele : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-(3 / 4 : ℝ)) ≤
      4 * (N : ℝ) ^ (1 / 4 : ℝ) := fun N ↦ by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
      have hs := hstep (m + 1) (Nat.succ_pos m)
      simp only [Nat.add_sub_cancel] at hs
      linarith
  exact (htele ⌊x⌋₊).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hx_pos.le) (by norm_num)) (by norm_num))

private lemma swap_prime_sum_Icc (f : ℕ → ℂ) {x : ℝ} (hx_pos : 0 < x) :
    ∑ m ∈ Finset.Icc 1 ⌊x⌋₊,
        f m * ∑ p ∈ (Finset.Icc 1 ⌊x / (m : ℝ)⌋₊).filter Nat.Prime,
          f p * ((Real.log (p : ℝ) : ℝ) : ℂ) =
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
        f p * ((Real.log (p : ℝ) : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 ⌊x / (p : ℝ)⌋₊, f m := by
  set N : ℕ := ⌊x⌋₊
  have hLHS : ∑ m ∈ Finset.Icc 1 N, f m *
      ∑ p ∈ (Finset.Icc 1 ⌊x / (m : ℝ)⌋₊).filter Nat.Prime,
        f p * ((Real.log (p : ℝ) : ℝ) : ℂ) =
      ∑ mp ∈ (Finset.Icc 1 N).biUnion (fun m ↦
        ((Finset.Icc 1 ⌊x / (m : ℝ)⌋₊).filter Nat.Prime).image fun p ↦ (m, p)),
        f mp.1 * (f mp.2 * ((Real.log (mp.2 : ℝ) : ℝ) : ℂ)) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_image fun _ _ _ _ heq ↦ (Prod.mk.inj heq).2]
    · intro m₁ _ m₂ _ hne
      refine Finset.disjoint_left.mpr fun mp h1 h2 ↦ hne ?_
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩
      exact (Prod.mk.inj h2').1.symm
  have hRHS : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        f p * ((Real.log (p : ℝ) : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 ⌊x / (p : ℝ)⌋₊, f m =
      ∑ mp ∈ ((Finset.Icc 1 N).filter Nat.Prime).biUnion (fun p ↦
        (Finset.Icc 1 ⌊x / (p : ℝ)⌋₊).image fun m ↦ (m, p)),
        f mp.1 * (f mp.2 * ((Real.log (mp.2 : ℝ) : ℝ) : ℂ)) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_image fun _ _ _ _ heq ↦ (Prod.mk.inj heq).1]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    · intro p₁ _ p₂ _ hne
      refine Finset.disjoint_left.mpr fun mp h1 h2 ↦ hne ?_
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩
      exact (Prod.mk.inj h2').2.symm
  rw [hLHS, hRHS]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext ⟨m, p⟩
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨m', ⟨hm1, _⟩, p', ⟨⟨hp1, hp_fl⟩, hpr⟩, hpair⟩
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    have hmp : (m' : ℝ) * (p' : ℝ) ≤ x :=
      (le_div_iff₀' (Nat.cast_pos.mpr hm1)).mp ((Nat.le_floor_iff (by positivity)).mp hp_fl)
    have hpN : p' ≤ N := (Nat.le_floor_iff hx_pos.le).mpr
      (le_trans (le_mul_of_one_le_left (Nat.cast_nonneg p') (by exact_mod_cast hm1)) hmp)
    have hm_fl : m' ≤ ⌊x / (p' : ℝ)⌋₊ := (Nat.le_floor_iff (by positivity)).mpr
      ((le_div_iff₀ (Nat.cast_pos.mpr hp1)).mpr hmp)
    exact ⟨p', ⟨⟨hp1, hpN⟩, hpr⟩, m', ⟨hm1, hm_fl⟩, rfl⟩
  · rintro ⟨p', ⟨⟨hp1, _⟩, hpr⟩, m', ⟨hm1, hm_fl⟩, hpair⟩
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    have hmp : (m' : ℝ) * (p' : ℝ) ≤ x :=
      (le_div_iff₀ (Nat.cast_pos.mpr hp1)).mp ((Nat.le_floor_iff (by positivity)).mp hm_fl)
    have hmN : m' ≤ N := (Nat.le_floor_iff hx_pos.le).mpr
      (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg m') (by exact_mod_cast hp1)) hmp)
    have hp_fl : p' ≤ ⌊x / (m' : ℝ)⌋₊ := (Nat.le_floor_iff (by positivity)).mpr
      ((le_div_iff₀' (Nat.cast_pos.mpr hm1)).mpr hmp)
    exact ⟨m', ⟨hm1, hmN⟩, p', ⟨⟨hp1, hp_fl⟩, hpr⟩, rfl⟩

private lemma norm_sum_Icc_logMul_sub_prime_sum_le {f : ArithmeticFunction ℂ}
    (hf_cm : f.IsCompletelyMultiplicative) (hf : ∀ n, ‖f n‖ ≤ 1) {x : ℝ} (hx : 1 ≤ x) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * ((Real.log (n : ℝ) : ℝ) : ℂ)) -
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
        f p * ((Real.log (p : ℝ) : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 ⌊x / (p : ℝ)⌋₊, f m‖ ≤ 32 * x := by
  have hx_pos : 0 < x := by linarith
  rw [sum_Icc_logMul_eq_conv hf_cm hx_pos, ← swap_prime_sum_Icc (fun n ↦ f n) hx_pos,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm_le : ∀ m ∈ Finset.Icc 1 ⌊x⌋₊,
      ‖f m * ∑ d ∈ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊,
          f d * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) -
        f m * ∑ p ∈ (Finset.Icc 1 ⌊x / (m : ℝ)⌋₊).filter Nat.Prime,
          f p * ((Real.log (p : ℝ) : ℝ) : ℂ)‖ ≤
        8 * (x / (m : ℝ)) ^ (3 / 4 : ℝ) := fun m hm ↦ by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hmx : (m : ℝ) ≤ x := (Nat.le_floor_iff hx_pos.le).mp (Finset.mem_Icc.mp hm).2
    have hxm1 : 1 ≤ x / (m : ℝ) := (one_le_div hm_pos).mpr hmx
    have hxm0 : 0 < x / (m : ℝ) := by linarith
    rw [← mul_sub, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hf m)).trans ?_
    have hsplit : ∑ d ∈ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊,
          f d * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) -
        ∑ p ∈ (Finset.Icc 1 ⌊x / (m : ℝ)⌋₊).filter Nat.Prime,
          f p * ((Real.log (p : ℝ) : ℝ) : ℂ) =
        ∑ d ∈ (Finset.Icc 1 ⌊x / (m : ℝ)⌋₊).filter (fun d ↦ ¬ d.Prime),
          f d * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) := by
      have hs := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊x / (m : ℝ)⌋₊)
        Nat.Prime (fun d ↦ f d * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ))).symm
      have hp_eq : ∑ p ∈ (Finset.Icc 1 ⌊x / (m : ℝ)⌋₊).filter Nat.Prime,
            f p * ((ArithmeticFunction.vonMangoldt p : ℝ) : ℂ) =
          ∑ p ∈ (Finset.Icc 1 ⌊x / (m : ℝ)⌋₊).filter Nat.Prime,
            f p * ((Real.log (p : ℝ) : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun p hp ↦ by
          rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
      rw [hp_eq] at hs; exact (eq_sub_of_add_eq' hs.symm).symm
    rw [hsplit]
    have hnorm_sum :
        ‖∑ d ∈ (Finset.Icc 1 ⌊x / (m : ℝ)⌋₊).filter (fun d ↦ ¬ d.Prime),
          f d * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ)‖ ≤
        ∑ d ∈ (Finset.Icc 1 ⌊x / (m : ℝ)⌋₊).filter (fun d ↦ ¬ d.Prime),
          ArithmeticFunction.vonMangoldt d := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (hf d)
    have hdiff_psi : ∑ d ∈ (Finset.Icc 1 ⌊x / (m : ℝ)⌋₊).filter (fun d ↦ ¬ d.Prime),
          ArithmeticFunction.vonMangoldt d =
        Chebyshev.psi (x / (m : ℝ)) - Chebyshev.theta (x / (m : ℝ)) := by
      have hs := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊x / (m : ℝ)⌋₊)
        Nat.Prime (fun d ↦ ArithmeticFunction.vonMangoldt d)
      have hpsi : ∑ d ∈ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊, ArithmeticFunction.vonMangoldt d =
          Chebyshev.psi (x / (m : ℝ)) := by
        rw [Chebyshev.psi_eq_sum_Icc,
          show Finset.Icc 0 ⌊x / (m : ℝ)⌋₊ =
              insert 0 (Finset.Icc 1 ⌊x / (m : ℝ)⌋₊) by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
      have htheta : ∑ p ∈ (Finset.Icc 1 ⌊x / (m : ℝ)⌋₊).filter Nat.Prime,
            ArithmeticFunction.vonMangoldt p =
          Chebyshev.theta (x / (m : ℝ)) := by
        rw [Chebyshev.theta_eq_sum_Icc,
          show (Finset.Icc 0 ⌊x / (m : ℝ)⌋₊).filter Nat.Prime =
            (Finset.Icc 1 ⌊x / (m : ℝ)⌋₊).filter Nat.Prime by
            ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨fun ⟨hk, hp⟩ ↦ ⟨⟨hp.pos, hk.2⟩, hp⟩,
              fun ⟨hk, hp⟩ ↦ ⟨⟨Nat.zero_le _, hk.2⟩, hp⟩⟩]
        exact Finset.sum_congr rfl fun p hp ↦
          ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
      linarith
    calc _ ≤ Chebyshev.psi (x / (m : ℝ)) - Chebyshev.theta (x / (m : ℝ)) :=
          hnorm_sum.trans_eq hdiff_psi
      _ ≤ 2 * Real.sqrt (x / (m : ℝ)) * Real.log (x / (m : ℝ)) :=
          Chebyshev.psi_sub_theta_le hxm1
      _ ≤ 8 * (x / (m : ℝ)) ^ (3 / 4 : ℝ) := by
          have hlog : Real.log (x / (m : ℝ)) ≤ 4 * (x / (m : ℝ)) ^ (1 / 4 : ℝ) := by
            have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxm0 (1 / 4))
            rw [Real.log_rpow hxm0] at h; linarith
          calc 2 * Real.sqrt (x / (m : ℝ)) * Real.log (x / (m : ℝ))
              ≤ 2 * (x / (m : ℝ)) ^ (1 / 2 : ℝ) * (4 * (x / (m : ℝ)) ^ (1 / 4 : ℝ)) := by
                rw [Real.sqrt_eq_rpow]
                exact mul_le_mul_of_nonneg_left hlog (by positivity)
            _ = 8 * ((x / (m : ℝ)) ^ (1 / 2 : ℝ) * (x / (m : ℝ)) ^ (1 / 4 : ℝ)) := by ring
            _ = 8 * (x / (m : ℝ)) ^ (3 / 4 : ℝ) := by
                rw [← Real.rpow_add hxm0]; norm_num
  calc ∑ m ∈ Finset.Icc 1 ⌊x⌋₊,
          ‖f m * ∑ d ∈ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊,
              f d * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) -
            f m * ∑ p ∈ (Finset.Icc 1 ⌊x / (m : ℝ)⌋₊).filter Nat.Prime,
              f p * ((Real.log (p : ℝ) : ℝ) : ℂ)‖
      ≤ ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, 8 * (x / (m : ℝ)) ^ (3 / 4 : ℝ) :=
        Finset.sum_le_sum hterm_le
    _ = 8 * x ^ (3 / 4 : ℝ) *
          ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (m : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
        rw [Real.div_rpow hx_pos.le hm_pos.le, Real.rpow_neg hm_pos.le, div_eq_mul_inv]; ring
    _ ≤ 8 * x ^ (3 / 4 : ℝ) * (4 * x ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_three_quarters_le x hx_pos) (by positivity)
    _ = 32 * x := by
        rw [show (8 : ℝ) * x ^ (3 / 4 : ℝ) * (4 * x ^ (1 / 4 : ℝ)) =
          32 * (x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) by ring, ← Real.rpow_add hx_pos]
        norm_num

private lemma telescope_setIntegral_Ioc {g : ℝ → ℝ} {a : ℕ → ℝ} {J : ℕ}
    (hint : IntegrableOn g (Set.Ioc (a J) (a 0)) volume)
    (hanti : ∀ j < J, a (j + 1) ≤ a j) (hsub : ∀ j < J, a (j + 1) ≤ a 0) :
    ∑ j ∈ Finset.range J, ∫ u in Set.Ioc (a (j + 1)) (a j), g u =
      ∫ u in Set.Ioc (a J) (a 0), g u := by
  induction J with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hanti_m : ∀ j < m, a (j + 1) ≤ a j := fun j hj ↦ hanti j (Nat.lt_succ_of_lt hj)
    have hsub_m : ∀ j < m, a (j + 1) ≤ a 0 := fun j hj ↦ hsub j (Nat.lt_succ_of_lt hj)
    have ham_le_a0 : a m ≤ a 0 := by
      rcases m with _ | k
      · exact le_rfl
      · exact hsub_m k (Nat.lt_succ_self k)
    have hm1_le_m : a (m + 1) ≤ a m := hanti m (Nat.lt_succ_self m)
    have hint1 : IntegrableOn g (Set.Ioc (a (m + 1)) (a m)) volume :=
      hint.mono_set (Set.Ioc_subset_Ioc_right ham_le_a0)
    have hint2 : IntegrableOn g (Set.Ioc (a m) (a 0)) volume :=
      hint.mono_set (Set.Ioc_subset_Ioc_left hm1_le_m)
    rw [ih hint2 hanti_m hsub_m]
    have hunion : Set.Ioc (a (m + 1)) (a m) ∪ Set.Ioc (a m) (a 0) = Set.Ioc (a (m + 1)) (a 0) :=
      Set.Ioc_union_Ioc_eq_Ioc hm1_le_m ham_le_a0
    have hdisj : Disjoint (Set.Ioc (a (m + 1)) (a m)) (Set.Ioc (a m) (a 0)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
    rw [add_comm, ← MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hint1 hint2, hunion]

private lemma norm_delta_shell_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {x y H t₀ : ℝ} (hx_pos : 0 < x) (hy1 : 1 ≤ y) (hH : 500 < H)
    (hΔ_int : IntegrableOn (fun u : ℝ ↦
      ‖(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n) -
        (y : ℂ) ^ (1 + Complex.I * (t₀ : ℂ)) *
          ∑ n ∈ Finset.Icc 1 ⌊u / y⌋₊, f n‖ / u ^ 2)
      (Set.Ioc (1 : ℝ) x) volume)
    (v : ℕ → ℝ) (hv_def : ∀ j, v j = H ^ 2 * (1 + 1 / H) ^ j)
    (J : ℕ) (hvJ_le : v J ≤ x / y) :
    let S : ℝ → ℂ := fun u ↦ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n
    let Δ : ℝ → ℂ := fun u ↦ S u - (y : ℂ) ^ (1 + Complex.I * (t₀ : ℂ)) * S (u / y)
    let P_large : Finset ℕ :=
      ((Finset.Icc 1 ⌊x / y⌋₊).filter Nat.Prime).filter (fun p ↦ ¬ (p : ℝ) ≤ H ^ 2)
    let shell : ℕ → Finset ℕ := fun j ↦
      P_large.filter (fun p ↦ v j < (p : ℝ) ∧ (p : ℝ) ≤ v (j + 1))
    ∀ j < J,
      ‖∑ p ∈ shell j, f p * ((Real.log (p : ℝ) : ℝ) : ℂ) * Δ (x / (p : ℝ))‖ ≤
        60 * x * (∫ u in Set.Ioc (x / v (j + 1)) (x / v j), ‖Δ u‖ / u ^ 2) +
          240 * (1 / H) ^ 2 * x + 240 * (1 / H) * y * v j := by
  intro S Δ P_large shell j hj
  set δ : ℝ := 1 / H
  have hy_pos : 0 < y := zero_lt_one.trans_le hy1
  have hH_pos : 0 < H := by linarith
  have hδ_pos : 0 < δ := by positivity
  have hnorm_yc : ‖(y : ℂ) ^ (1 + Complex.I * (t₀ : ℂ))‖ = y := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]; simp
  have hv_pos : ∀ k, 0 < v k := fun k ↦ by rw [hv_def]; positivity
  have hv_ge : ∀ k, H ^ 2 ≤ v k := fun k ↦ by
    rw [hv_def]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
  have hv_lt : ∀ k, v k < v (k + 1) := fun k ↦ by
    have hv1 : v (k + 1) = v k * (1 + δ) := by rw [hv_def, hv_def, pow_succ]; ring
    rw [hv1]; nlinarith [hv_pos k, hδ_pos]
  have hv_mono : ∀ {a b : ℕ}, a ≤ b → v a ≤ v b := fun {a b} hab ↦ by
    rw [hv_def, hv_def]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hab) (by positivity)
  have hshell_log : ∑ p ∈ shell j, Real.log (p : ℝ) ≤ 60 * δ * v j := by
    have hv_diff : v (j + 1) - v j = δ * v j := by rw [hv_def, hv_def, pow_succ]; ring
    have hv_diff_ge2 : 2 ≤ v (j + 1) - v j := by
      rw [hv_diff]
      have : H ≤ δ * v j := by
        dsimp only [δ]; rw [one_div_mul_eq_div, le_div_iff₀ hH_pos]; linarith [hv_ge j]
      linarith
    have hbt := sum_primes_Ioc_log_le_brun_titchmarsh (a := v j) (b := v (j + 1))
      (hv_pos j).le hv_diff_ge2
    have hsub : shell j ⊆
        (Finset.Icc 1 ⌊v (j + 1)⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ v j < (p : ℝ)) :=
      fun p hp ↦ by
        obtain ⟨hp_l, hgt, hle⟩ := Finset.mem_filter.mp hp
        have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp_l).1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le,
          (Nat.le_floor_iff (hv_pos (j + 1)).le).mpr hle⟩, hpr, hgt⟩
    have hlog_ratio : Real.log (v (j + 1)) / Real.log (v (j + 1) - v j) ≤ 4 := by
      rw [hv_diff]
      have hvj_sqrt : Real.sqrt (v j) ≤ δ * v j := by
        have hH_le_sq : H ≤ Real.sqrt (v j) := by
          have := Real.sqrt_le_sqrt (hv_ge j); rwa [Real.sqrt_sq hH_pos.le] at this
        dsimp only [δ]; rw [one_div_mul_eq_div, le_div_iff₀ hH_pos]
        calc Real.sqrt (v j) * H ≤ Real.sqrt (v j) * Real.sqrt (v j) :=
              mul_le_mul_of_nonneg_left hH_le_sq (Real.sqrt_nonneg _)
          _ = v j := Real.mul_self_sqrt (hv_pos j).le
      have hlog_den : (1 / 2 : ℝ) * Real.log (v j) ≤ Real.log (δ * v j) := by
        rw [show (1 / 2 : ℝ) * Real.log (v j) = Real.log (Real.sqrt (v j)) by
          rw [Real.log_sqrt (hv_pos j).le]; ring]
        exact Real.log_le_log (Real.sqrt_pos.mpr (hv_pos j)) hvj_sqrt
      have hlog_vj_pos : 0 < Real.log (v j) := Real.log_pos (by nlinarith [hv_ge j])
      have hlog_num : Real.log (v (j + 1)) ≤ 2 * Real.log (v j) := by
        have hv1_le : v (j + 1) ≤ (v j) ^ 2 := by
          have hv1 : v (j + 1) = v j * (1 + δ) := by rw [hv_def, hv_def, pow_succ]; ring
          have hδ_le1 : δ ≤ 1 := by dsimp only [δ]; rw [div_le_one hH_pos]; linarith
          have h1d_le : 1 + δ ≤ v j := by nlinarith [hv_ge j]
          rw [hv1, sq]; exact mul_le_mul_of_nonneg_left h1d_le (hv_pos j).le
        calc Real.log (v (j + 1)) ≤ Real.log ((v j) ^ 2) :=
              Real.log_le_log (hv_pos (j + 1)) hv1_le
          _ = 2 * Real.log (v j) := by rw [Real.log_pow]; norm_num
      rw [div_le_iff₀ (by linarith)]; linarith
    have hpi : (3 * Real.pi + 4) * 4 ≤ 60 := by linarith [Real.pi_lt_d2]
    calc ∑ p ∈ shell j, Real.log (p : ℝ)
        ≤ ∑ p ∈ (Finset.Icc 1 ⌊v (j + 1)⌋₊).filter
              (fun p : ℕ ↦ p.Prime ∧ v j < (p : ℝ)),
            Real.log (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦
            Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_lt.le)
      _ ≤ (3 * Real.pi + 4) * (v (j + 1) - v j) * Real.log (v (j + 1)) /
            Real.log (v (j + 1) - v j) := hbt
      _ = (3 * Real.pi + 4) * (Real.log (v (j + 1)) / Real.log (v (j + 1) - v j)) *
            (δ * v j) := by rw [hv_diff]; ring
      _ ≤ (3 * Real.pi + 4) * 4 * (δ * v j) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_ratio (by positivity))
            (mul_pos hδ_pos (hv_pos j)).le
      _ ≤ 60 * δ * v j := by nlinarith [mul_pos hδ_pos (hv_pos j)]
  have hvj1_le_xy : v (j + 1) ≤ x / y := (hv_mono hj).trans hvJ_le
  have hy_le_xvj1 : y ≤ x / v (j + 1) := by
    rw [le_div_iff₀ (hv_pos (j + 1)), mul_comm]
    exact (le_div_iff₀ hy_pos).mp hvj1_le_xy
  have h1_le_xvj1 : 1 ≤ x / v (j + 1) := hy1.trans hy_le_xvj1
  have hxv_lt : x / v (j + 1) < x / v j := div_lt_div_of_pos_left hx_pos (hv_pos j) (hv_lt j)
  have hdiff_S : ∀ {u₁ u₂ : ℝ}, 1 ≤ u₁ → u₁ ≤ u₂ →
      ‖S u₂ - S u₁‖ ≤ (u₂ - u₁) + 1 :=
    fun {u₁ u₂} hu1 h12 ↦ by
      dsimp only [S]
      have hsub : Finset.Icc 1 ⌊u₁⌋₊ ⊆ Finset.Icc 1 ⌊u₂⌋₊ :=
        Finset.Icc_subset_Icc_right (Nat.floor_mono h12)
      rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ hf n).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_sdiff_of_subset hsub, Nat.card_Icc, Nat.card_Icc,
        Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.cast_sub (Nat.floor_mono h12)]
      linarith [Nat.floor_le (by linarith : 0 ≤ u₂), Nat.lt_floor_add_one u₁]
  have hdiff_Δ : ∀ {u₁ u₂ : ℝ}, y ≤ u₁ → u₁ ≤ u₂ →
      ‖Δ u₂ - Δ u₁‖ ≤ 2 * (u₂ - u₁) + 2 * y :=
    fun {u₁ u₂} hu1 h12 ↦ by
      have heq : Δ u₂ - Δ u₁ = (S u₂ - S u₁) -
          (y : ℂ) ^ (1 + Complex.I * (t₀ : ℂ)) * (S (u₂ / y) - S (u₁ / y)) := by
        dsimp only [Δ]; ring
      rw [heq]
      have h1 := hdiff_S (hy1.trans hu1) h12
      have h2 := hdiff_S ((one_le_div hy_pos).mpr hu1) (div_le_div_of_nonneg_right h12 hy_pos.le)
      calc ‖(S u₂ - S u₁) -
              (y : ℂ) ^ (1 + Complex.I * (t₀ : ℂ)) * (S (u₂ / y) - S (u₁ / y))‖
          ≤ ‖S u₂ - S u₁‖ +
              ‖(y : ℂ) ^ (1 + Complex.I * (t₀ : ℂ))‖ *
                ‖S (u₂ / y) - S (u₁ / y)‖ :=
            (norm_sub_le _ _).trans_eq (by rw [norm_mul])
        _ ≤ ((u₂ - u₁) + 1) + y * ((u₂ / y - u₁ / y) + 1) := by
            rw [hnorm_yc]; gcongr
        _ = 2 * (u₂ - u₁) + y + 1 := by field_simp; ring
        _ ≤ 2 * (u₂ - u₁) + 2 * y := by linarith
  have hstep_gap : x / v j - x / v (j + 1) ≤ δ * x / v j := by
    have hv1 : v (j + 1) = v j * (1 + δ) := by rw [hv_def, hv_def, pow_succ]; ring
    rw [hv1, show x / v j - x / (v j * (1 + δ)) = (δ / (1 + δ)) * (x / v j) by
      have := (hv_pos j).ne'; field_simp; ring]
    calc (δ / (1 + δ)) * (x / v j) ≤ δ * (x / v j) :=
          mul_le_mul_of_nonneg_right (div_le_self hδ_pos.le (by linarith))
            (div_nonneg hx_pos.le (hv_pos j).le)
      _ = δ * x / v j := by ring
  have hΔ_p : ∀ p ∈ shell j,
      ‖Δ (x / (p : ℝ))‖ ≤ ‖Δ (x / v j)‖ + 2 * δ * x / v j + 2 * y := by
    intro p hp
    obtain ⟨_, hp_lo, hp_hi⟩ := Finset.mem_filter.mp hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := (hv_pos j).trans hp_lo
    have hlo : x / v (j + 1) ≤ x / (p : ℝ) := div_le_div_of_nonneg_left hx_pos.le hp_pos hp_hi
    have hhi : x / (p : ℝ) ≤ x / v j := div_le_div_of_nonneg_left hx_pos.le (hv_pos j) hp_lo.le
    have h1 := norm_sub_norm_le (Δ (x / (p : ℝ))) (Δ (x / v j))
    have h2 := hdiff_Δ (hy_le_xvj1.trans hlo) hhi
    have h3 : 2 * (x / v j - x / (p : ℝ)) ≤ 2 * δ * x / v j := by
      calc 2 * (x / v j - x / (p : ℝ)) ≤ 2 * (x / v j - x / v (j + 1)) := by linarith
        _ ≤ 2 * (δ * x / v j) := by gcongr
        _ = 2 * δ * x / v j := by ring
    rw [norm_sub_rev (Δ (x / (p : ℝ))) (Δ (x / v j))] at h1; linarith
  have hΔ_avg : (δ * v j) * ‖Δ (x / v j)‖ ≤
      x * (∫ u in Set.Ioc (x / v (j + 1)) (x / v j), ‖Δ u‖ / u ^ 2) +
        2 * δ ^ 2 * x + 2 * δ * y * v j := by
    have hint_inv : ∫ u in Set.Ioc (x / v (j + 1)) (x / v j), (1 : ℝ) / u ^ 2 = δ * v j / x := by
      rw [integral_inv_sq_Ioc (by positivity) hxv_lt.le]
      have hv1 : v (j + 1) = v j * (1 + δ) := by rw [hv_def, hv_def, pow_succ]; ring
      have hx0 := hx_pos.ne'; have hv0 := (hv_pos j).ne'; have hv10 := (hv_pos (j + 1)).ne'
      rw [one_div_div, one_div_div, hv1]; field_simp; ring
    have hsub_x : Set.Ioc (x / v (j + 1)) (x / v j) ⊆ Set.Ioc (1 : ℝ) x := fun u hu ↦
      ⟨h1_le_xvj1.trans_lt hu.1, hu.2.trans (div_le_self hx_pos.le (by nlinarith [hv_ge j]))⟩
    have hint_1 : IntegrableOn (fun u : ℝ ↦ (1 : ℝ) / u ^ 2)
        (Set.Ioc (x / v (j + 1)) (x / v j)) volume :=
      (continuousOn_const.div (continuousOn_id.pow 2) fun u hu ↦ by
        have hu0 : 0 < u := zero_lt_one.trans_le (h1_le_xvj1.trans hu.1)
        exact pow_ne_zero 2 hu0.ne').integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hmono : ∫ u in Set.Ioc (x / v (j + 1)) (x / v j), ‖Δ (x / v j)‖ * (1 / u ^ 2) ≤
        ∫ u in Set.Ioc (x / v (j + 1)) (x / v j),
          (‖Δ u‖ / u ^ 2 + (2 * δ * x / v j + 2 * y) * (1 / u ^ 2)) := by
      refine MeasureTheory.setIntegral_mono_on (hint_1.const_mul _)
        ((hΔ_int.mono_set hsub_x).add (hint_1.const_mul _)) measurableSet_Ioc fun u hu ↦ ?_
      have h1 := norm_sub_norm_le (Δ (x / v j)) (Δ u)
      have h2 := hdiff_Δ (hy_le_xvj1.trans hu.1.le) hu.2
      have hgap_u : 2 * (x / v j - u) ≤ 2 * δ * x / v j := by
        calc 2 * (x / v j - u) ≤ 2 * (x / v j - x / v (j + 1)) := by linarith [hu.1]
          _ ≤ 2 * (δ * x / v j) := by gcongr
          _ = 2 * δ * x / v j := by ring
      have h3 : ‖Δ (x / v j)‖ ≤ ‖Δ u‖ + (2 * δ * x / v j + 2 * y) := by linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (1 : ℝ) / u ^ 2)
      linarith [show ‖Δ u‖ * (1 / u ^ 2) = ‖Δ u‖ / u ^ 2 by ring]
    rw [MeasureTheory.integral_const_mul, hint_inv,
      MeasureTheory.integral_add (hΔ_int.mono_set hsub_x) (hint_1.const_mul _),
      MeasureTheory.integral_const_mul, hint_inv] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono hx_pos.le
    have hL : x * (‖Δ (x / v j)‖ * (δ * v j / x)) = δ * v j * ‖Δ (x / v j)‖ := by field_simp
    have hR : x * ((2 * δ * x / v j + 2 * y) * (δ * v j / x)) =
        2 * δ ^ 2 * x + 2 * δ * y * v j := by
      have := (hv_pos j).ne'; field_simp
    linarith
  calc ‖∑ p ∈ shell j, f p * ((Real.log (p : ℝ) : ℝ) : ℂ) * Δ (x / (p : ℝ))‖
      ≤ ∑ p ∈ shell j, ‖f p * ((Real.log (p : ℝ) : ℝ) : ℂ) * Δ (x / (p : ℝ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p ∈ shell j, Real.log (p : ℝ) * (‖Δ (x / v j)‖ + 2 * δ * x / v j + 2 * y) :=
        Finset.sum_le_sum fun p hp ↦ by
          have hpr : p.Prime := (Finset.mem_filter.mp
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
          have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
            Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogp_nn]
          exact mul_le_mul (mul_le_of_le_one_left hlogp_nn (hf p)) (hΔ_p p hp)
            (norm_nonneg _) hlogp_nn
    _ = (∑ p ∈ shell j, Real.log (p : ℝ)) * (‖Δ (x / v j)‖ + 2 * δ * x / v j + 2 * y) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (60 * δ * v j) * (‖Δ (x / v j)‖ + 2 * δ * x / v j + 2 * y) :=
        mul_le_mul_of_nonneg_right hshell_log
          (add_nonneg (add_nonneg (norm_nonneg _)
            (div_nonneg (by positivity) (hv_pos j).le)) (by positivity))
    _ = 60 * ((δ * v j) * ‖Δ (x / v j)‖) + 120 * δ ^ 2 * x + 120 * δ * y * v j := by
        have := (hv_pos j).ne'; field_simp; ring
    _ ≤ 60 * (x * (∫ u in Set.Ioc (x / v (j + 1)) (x / v j), ‖Δ u‖ / u ^ 2) +
          2 * δ ^ 2 * x + 2 * δ * y * v j) + 120 * δ ^ 2 * x + 120 * δ * y * v j := by gcongr
    _ = 60 * x * (∫ u in Set.Ioc (x / v (j + 1)) (x / v j), ‖Δ u‖ / u ^ 2) +
          240 * δ ^ 2 * x + 240 * δ * y * v j := by ring

/-- **Shifted Montgomery–Brun–Titchmarsh prime-averaging inequality**: for any $1$-bounded
completely multiplicative $f : \mathrm{ArithmeticFunction}\,\mathbb{C}$, $x$ with
$\log x > 500$, $1 \le y \le x^{1/2}$, and $t_0 \in \mathbb{R}$, setting
$$\Delta(u) := \sum_{1 \le n \le u} f(n) - y^{1 + i t_0} \sum_{1 \le n \le u / y} f(n),$$
one has
$$\frac{\|\Delta(x)\|}{x} \le \frac{60}{\log x} \int_1^x \frac{\|\Delta(u)\|}{u^2}\,du
  + \frac{2 \log y}{\log x} + \frac{1000 \log\log x}{\log x}.$$ -/
theorem norm_shifted_sum_Icc_div_le_integral {f : ArithmeticFunction ℂ}
    (hf_cm : f.IsCompletelyMultiplicative) (hf : ∀ n, ‖f n‖ ≤ 1)
    {x y t₀ : ℝ} (hL : 500 < Real.log x) (hy1 : 1 ≤ y) (hyx2 : y ≤ x ^ (1 / 2 : ℝ)) :
    let S : ℝ → ℂ := fun u ↦ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n
    let Δ : ℝ → ℂ := fun u ↦ S u - (y : ℂ) ^ (1 + Complex.I * (t₀ : ℂ)) * S (u / y)
    ‖Δ x‖ / x ≤
      60 / Real.log x * (∫ u in Set.Ioc (1 : ℝ) x, ‖Δ u‖ / u ^ 2) +
        2 * Real.log y / Real.log x + 1000 * Real.log (Real.log x) / Real.log x := by
  intro S Δ
  have hx_pos : 0 < x := by
    by_contra! hx0
    have hrp0 : x ^ (1 / 2 : ℝ) = 0 := by
      rcases eq_or_lt_of_le hx0 with rfl | hx_neg
      · simp
      · rw [Real.rpow_def_of_neg hx_neg, show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring,
          Real.cos_pi_div_two, mul_zero]
    linarith
  have hx_gt3 : 3 ≤ x := by
    have h1 : Real.log 3 < Real.log x := by
      have : Real.log 3 < 2 := by
        have : (3 : ℝ) < Real.exp 2 := by
          have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith [Real.add_one_le_exp (1 : ℝ)]
        rw [← Real.log_exp 2]; exact Real.log_lt_log (by norm_num) this
      linarith
    exact (Real.log_lt_log_iff (by norm_num) hx_pos).mp h1 |>.le
  have hy_pos : 0 < y := by linarith
  have hlogy_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
  set X' : ℝ := x / y
  have hX'_ge : x ^ (1 / 2 : ℝ) ≤ X' := by
    dsimp only [X']; rw [le_div_iff₀ hy_pos]
    calc x ^ (1 / 2 : ℝ) * y ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hyx2 (by positivity)
      _ = x := by rw [← Real.rpow_add hx_pos]; norm_num
  have hX'_ge1 : 1 ≤ X' :=
    (Real.one_le_rpow (by linarith : (1 : ℝ) ≤ x) (by norm_num)).trans hX'_ge
  have hX'_pos : 0 < X' := by linarith
  have hX'_le_x : X' ≤ x := div_le_self hx_pos.le hy1
  have hy_le_x : y ≤ x := hyx2.trans
    ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one x))
  have hnorm_yc : ‖(y : ℂ) ^ (1 + Complex.I * (t₀ : ℂ))‖ = y := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]; simp
  set H : ℝ := Real.log x
  have hH_pos : 0 < H := by linarith
  have hlogH_gt1 : 1 < Real.log H := by
    have h1 : Real.exp 1 < 500 := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (h1.trans hL)
  have hH2_lt_X' : H ^ 2 < X' := by
    have hpow : (H / 2) ^ 3 / 6 ≤ Real.exp (H / 2) := by
      simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (H / 2) (by linarith) 3
    have h3 : H ^ 2 < (H / 2) ^ 3 / 6 := by nlinarith
    have h4 : Real.exp (H / 2) = x ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos hx_pos]; congr 1; dsimp only [H]; ring
    linarith
  have hΔ_meas : Measurable Δ := by
    have hS : Measurable S :=
      (measurable_of_countable (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, f n)).comp
        (Monotone.measurable fun _ _ h ↦ Nat.floor_mono h)
    exact hS.sub (measurable_const.mul (hS.comp (measurable_id.div_const y)))
  have hΔ_int : IntegrableOn (fun u : ℝ ↦ ‖Δ u‖ / u ^ 2) (Set.Ioc (1 : ℝ) x) volume := by
    refine ((continuousOn_const.div (continuousOn_id.pow 2) fun u (hu : u ∈ Set.Icc 1 x) ↦
      pow_ne_zero 2 (zero_lt_one.trans_le hu.1).ne').integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self : IntegrableOn (fun u : ℝ ↦ 2 * x / u ^ 2) (Set.Ioc 1 x) volume).mono'
      (hΔ_meas.norm.div (measurable_id.pow_const 2)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hSu : ∀ {v : ℝ}, 0 ≤ v → ‖S v‖ ≤ v := fun {v} hv ↦
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ hf n)).trans
        (by simpa using Nat.floor_le hv)
    have hu_nn : 0 ≤ u := by linarith [hu.1]
    have hΔu : ‖Δ u‖ ≤ 2 * u := by
      calc ‖Δ u‖ ≤ ‖S u‖ + ‖(y : ℂ) ^ (1 + Complex.I * (t₀ : ℂ))‖ * ‖S (u / y)‖ := by
            dsimp only [Δ]; exact (norm_sub_le _ _).trans_eq (by rw [norm_mul])
        _ ≤ u + y * (u / y) := by
            rw [hnorm_yc]; gcongr
            · exact hSu hu_nn
            · exact hSu (div_nonneg hu_nn hy_pos.le)
        _ = 2 * u := by field_simp; ring
    exact div_le_div_of_nonneg_right (hΔu.trans (by linarith [hu.2])) (sq_nonneg u)
  have hS_log_step : ∀ {v : ℝ}, 1 ≤ v →
      ‖S v * ((Real.log v : ℝ) : ℂ) -
        ∑ n ∈ Finset.Icc 1 ⌊v⌋₊, f n * ((Real.log (n : ℝ) : ℝ) : ℂ)‖ ≤ v := fun {v} hv ↦ by
    have heq : S v * ((Real.log v : ℝ) : ℂ) -
        ∑ n ∈ Finset.Icc 1 ⌊v⌋₊, f n * ((Real.log (n : ℝ) : ℝ) : ℂ) =
        ∑ n ∈ Finset.Icc 1 ⌊v⌋₊, f n * (((Real.log v - Real.log (n : ℝ) : ℝ) : ℂ)) := by
      dsimp only [S]; rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [Complex.ofReal_sub]; ring
    rw [heq]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun n hn ↦ ?_).trans (sum_Icc_log_le_chebyshev hv)
    have hnv : (n : ℝ) ≤ v := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hn).2
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnn : 0 ≤ Real.log v - Real.log (n : ℝ) :=
      sub_nonneg.mpr (Real.log_le_log (by positivity) hnv)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
    exact mul_le_of_le_one_left hnn (hf n)
  let S_log : ℝ → ℂ := fun u ↦ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n * ((Real.log (n : ℝ) : ℝ) : ℂ)
  let yc : ℂ := (y : ℂ) ^ (1 + Complex.I * (t₀ : ℂ))
  have hΔ_log : ‖Δ x‖ * H ≤ ‖S_log x - yc * S_log X'‖ + 2 * x + x * Real.log y := by
    have hlog_X' : Real.log X' = H - Real.log y := by
      dsimp only [H, X']; rw [Real.log_div hx_pos.ne' hy_pos.ne']
    have heq : Δ x * (H : ℂ) = (S_log x - yc * S_log X') +
        (S x * (H : ℂ) - S_log x) - yc * (S X' * ((Real.log X' : ℝ) : ℂ) - S_log X') -
        yc * S X' * ((Real.log y : ℝ) : ℂ) := by
      dsimp only [Δ, yc, X'] at *
      rw [hlog_X', Complex.ofReal_sub]; ring
    have hSX' : ‖S X'‖ ≤ X' := ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ hf n)).trans
      (by simpa using Nat.floor_le hX'_pos.le)
    have h1 := hS_log_step (v := x) (by linarith)
    have h2 := hS_log_step (v := X') hX'_ge1
    calc ‖Δ x‖ * H = ‖Δ x * (H : ℂ)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hH_pos.le]
      _ ≤ ‖S_log x - yc * S_log X'‖ + ‖S x * (H : ℂ) - S_log x‖ +
            ‖yc‖ * ‖S X' * ((Real.log X' : ℝ) : ℂ) - S_log X'‖ +
            ‖yc‖ * ‖S X'‖ * Real.log y := by
          rw [heq]
          have ht1 := norm_sub_le ((S_log x - yc * S_log X') + (S x * (H : ℂ) - S_log x) -
            yc * (S X' * ((Real.log X' : ℝ) : ℂ) - S_log X')) (yc * S X' * ((Real.log y : ℝ) : ℂ))
          have ht2 := norm_sub_le ((S_log x - yc * S_log X') + (S x * (H : ℂ) - S_log x))
            (yc * (S X' * ((Real.log X' : ℝ) : ℂ) - S_log X'))
          have ht3 := norm_add_le (S_log x - yc * S_log X') (S x * (H : ℂ) - S_log x)
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogy_nn] at ht1
          rw [norm_mul] at ht2
          linarith
      _ ≤ ‖S_log x - yc * S_log X'‖ + x + y * X' + y * X' * Real.log y := by
          change ‖_‖ + _ + ‖(y : ℂ) ^ (1 + Complex.I * (t₀ : ℂ))‖ * _ +
            ‖(y : ℂ) ^ (1 + Complex.I * (t₀ : ℂ))‖ * _ * _ ≤ _
          rw [hnorm_yc]; gcongr
      _ = ‖S_log x - yc * S_log X'‖ + 2 * x + x * Real.log y := by
          have hyX' : y * X' = x := by dsimp only [X']; field_simp
          rw [hyX']; ring
  set Px : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
  set PX' : Finset ℕ := (Finset.Icc 1 ⌊X'⌋₊).filter Nat.Prime
  have hPX'_sub : PX' ⊆ Px := fun p hp ↦ by
    simp only [PX', Px, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono hX'_le_x)⟩, hp.2⟩
  set P_hi : Finset ℕ := Px \ PX'
  set P_small : Finset ℕ := PX'.filter (fun p ↦ (p : ℝ) ≤ H ^ 2)
  set P_large : Finset ℕ := PX'.filter (fun p ↦ ¬ (p : ℝ) ≤ H ^ 2)
  let term : ℕ → ℂ := fun p ↦ f p * ((Real.log (p : ℝ) : ℝ) : ℂ)
  have hprime_id : (∑ p ∈ Px, term p * S (x / (p : ℝ))) -
        yc * ∑ p ∈ PX', term p * S (X' / (p : ℝ)) =
      (∑ p ∈ PX', term p * Δ (x / (p : ℝ))) + ∑ p ∈ P_hi, term p * S (x / (p : ℝ)) := by
    rw [← Finset.sum_sdiff hPX'_sub, Finset.mul_sum,
      show ∑ x_1 ∈ Px \ PX', term x_1 * S (x / ↑x_1) +
        ∑ x_1 ∈ PX', term x_1 * S (x / ↑x_1) - ∑ i ∈ PX', yc * (term i * S (X' / ↑i)) =
      (∑ x_1 ∈ PX', term x_1 * S (x / ↑x_1) - ∑ i ∈ PX', yc * (term i * S (X' / ↑i))) +
        ∑ p ∈ P_hi, term p * S (x / ↑p) by ring, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hxy_p : x / (p : ℝ) / y = X' / (p : ℝ) := by dsimp only [X']; field_simp
    dsimp only [Δ, yc]; rw [hxy_p]; ring
  have hx_conv := norm_sum_Icc_logMul_sub_prime_sum_le hf_cm hf (by linarith : 1 ≤ x)
  have hX'_conv := norm_sum_Icc_logMul_sub_prime_sum_le hf_cm hf hX'_ge1
  have hhi_bd : ‖∑ p ∈ P_hi, term p * S (x / (p : ℝ))‖ ≤ x * (Real.log y + 14) := by
    have hsub_ioc : P_hi ⊆ (Finset.Ioc ⌊X'⌋₊ ⌊x⌋₊).filter Nat.Prime := fun p hp ↦ by
      rw [Finset.mem_sdiff] at hp
      simp only [Px, PX', Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
      refine ⟨⟨?_, hp.1.1.2⟩, hp.1.2⟩
      by_contra! hle; exact hp.2 ⟨⟨hp.1.1.1, hle⟩, hp.1.2⟩
    have hmert := sum_primes_Ioc_log_div_le hX'_le_x (by linarith : 1 ≤ x)
    rw [max_eq_right hX'_ge1, show x / X' = y by dsimp only [X']; field_simp] at hmert
    calc ‖∑ p ∈ P_hi, term p * S (x / (p : ℝ))‖
        ≤ ∑ p ∈ P_hi, ‖term p * S (x / (p : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ P_hi, x * (Real.log (p : ℝ) / (p : ℝ)) := Finset.sum_le_sum fun p hp ↦ by
          have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
          have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
          have hSp : ‖S (x / (p : ℝ))‖ ≤ x / (p : ℝ) :=
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ hf n)).trans
              (by simpa using Nat.floor_le (div_nonneg hx_pos.le (Nat.cast_nonneg p)))
          rw [norm_mul, show term p = f p * ((Real.log (p : ℝ) : ℝ) : ℂ) by rfl, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg hlogp]
          calc ‖f p‖ * Real.log (p : ℝ) * ‖S (x / (p : ℝ))‖
              ≤ 1 * Real.log (p : ℝ) * (x / (p : ℝ)) := by gcongr; exact hf p
            _ = x * (Real.log (p : ℝ) / (p : ℝ)) := by ring
      _ = x * ∑ p ∈ P_hi, Real.log (p : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ x * ∑ p ∈ (Finset.Ioc ⌊X'⌋₊ ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
          gcongr
      _ ≤ x * (Real.log y + 14) := by gcongr
  have hsmall_bd : ‖∑ p ∈ P_small, term p * Δ (x / (p : ℝ))‖ ≤ 2 * x * (2 * Real.log H + 7) := by
    have hsub : P_small ⊆ Nat.primesLE ⌊H ^ 2⌋₊ := fun p hp ↦ by
      obtain ⟨hp_all, hpH⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (by positivity)).mpr hpH,
        (Finset.mem_filter.mp hp_all).2⟩
    have hm1 := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le
      (by nlinarith : 2 ≤ H ^ 2))).2
    have hlogH2 : Real.log (H ^ 2) = 2 * Real.log H := by rw [Real.log_pow]; norm_num
    calc ‖∑ p ∈ P_small, term p * Δ (x / (p : ℝ))‖
        ≤ ∑ p ∈ P_small, ‖term p * Δ (x / (p : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ P_small, 2 * x * (Real.log (p : ℝ) / (p : ℝ)) := Finset.sum_le_sum fun p hp ↦ by
          have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
          have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
          have hSp : ∀ {v : ℝ}, 0 ≤ v → ‖S v‖ ≤ v := fun {v} hv ↦
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ hf n)).trans
              (by simpa using Nat.floor_le hv)
          have hΔp : ‖Δ (x / (p : ℝ))‖ ≤ 2 * (x / (p : ℝ)) := by
            calc ‖Δ (x / (p : ℝ))‖
                ≤ ‖S (x / (p : ℝ))‖ +
                    ‖(y : ℂ) ^ (1 + Complex.I * (t₀ : ℂ))‖ * ‖S (x / (p : ℝ) / y)‖ := by
                  dsimp only [Δ]; exact (norm_sub_le _ _).trans_eq (by rw [norm_mul])
              _ ≤ x / (p : ℝ) + y * (x / (p : ℝ) / y) := by
                  rw [hnorm_yc]; gcongr <;> exact hSp (by positivity)
              _ = 2 * (x / (p : ℝ)) := by field_simp; ring
          rw [norm_mul, show term p = f p * ((Real.log (p : ℝ) : ℝ) : ℂ) by rfl, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg hlogp]
          calc ‖f p‖ * Real.log (p : ℝ) * ‖Δ (x / (p : ℝ))‖
              ≤ 1 * Real.log (p : ℝ) * (2 * (x / (p : ℝ))) := by gcongr; exact hf p
            _ = 2 * x * (Real.log (p : ℝ) / (p : ℝ)) := by ring
      _ = 2 * x * ∑ p ∈ P_small, Real.log (p : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * x * ∑ p ∈ Nat.primesLE ⌊H ^ 2⌋₊, Real.log (p : ℝ) / (p : ℝ) := by gcongr
      _ ≤ 2 * x * (2 * Real.log H + 7) := by gcongr; linarith
  set δ : ℝ := 1 / H
  have hδ_pos : 0 < δ := by positivity
  set v : ℕ → ℝ := fun j ↦ H ^ 2 * (1 + δ) ^ j
  have hv_pos : ∀ j, 0 < v j := fun j ↦ by dsimp only [v]; positivity
  have hv_ge : ∀ j, H ^ 2 ≤ v j := fun j ↦ by
    dsimp only [v]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
  have hv_lt : ∀ j, v j < v (j + 1) := fun j ↦ by
    have hv1 : v (j + 1) = v j * (1 + δ) := by dsimp only [v]; rw [pow_succ]; ring
    rw [hv1]; nlinarith [hv_pos j, hδ_pos]
  have hv_mono : ∀ {a b : ℕ}, a ≤ b → v a ≤ v b := fun {a b} hab ↦ by
    dsimp only [v]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hab) (by positivity)
  have hlog1d_pos : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  have hlog1d_ge : δ / 2 ≤ Real.log (1 + δ) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + δ))
    rw [Real.log_inv] at h1
    have hδ_le : δ ≤ 1 := by dsimp only [δ]; rw [div_le_one hH_pos]; linarith
    have h2 : δ / 2 ≤ 1 - (1 + δ)⁻¹ := by
      rw [show 1 - (1 + δ)⁻¹ = δ / (1 + δ) by field_simp; ring]
      exact div_le_div_of_nonneg_left hδ_pos.le (by linarith) (by linarith)
    linarith
  set J : ℕ := ⌊Real.log (X' / H ^ 2) / Real.log (1 + δ)⌋₊
  have hJ_le : (J : ℝ) ≤ 2 * H ^ 2 := by
    have h1 : (J : ℝ) ≤ Real.log (X' / H ^ 2) / Real.log (1 + δ) :=
      Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div (by positivity)).mpr hH2_lt_X'.le))
        hlog1d_pos.le)
    have h2 : Real.log (X' / H ^ 2) ≤ H := by
      rw [Real.log_div hX'_pos.ne' (by positivity)]
      have : 0 ≤ Real.log (H ^ 2) := Real.log_nonneg (by nlinarith)
      linarith [Real.log_le_log hX'_pos hX'_le_x]
    calc (J : ℝ) ≤ Real.log (X' / H ^ 2) / Real.log (1 + δ) := h1
      _ ≤ H / (δ / 2) := div_le_div₀ hH_pos.le h2 (by positivity) hlog1d_ge
      _ = 2 * H ^ 2 := by dsimp only [δ]; field_simp
  have hvJ_le : v J ≤ X' := by
    have h1 : (J : ℝ) * Real.log (1 + δ) ≤ Real.log (X' / H ^ 2) :=
      (le_div_iff₀ hlog1d_pos).mp (Nat.floor_le (div_nonneg
        (Real.log_nonneg ((one_le_div (by positivity)).mpr hH2_lt_X'.le)) hlog1d_pos.le))
    have h2 := Real.exp_le_exp.mpr h1
    rw [← Real.log_pow, Real.exp_log (by positivity),
      Real.exp_log (div_pos hX'_pos (by positivity))] at h2
    dsimp only [v]; exact (le_div_iff₀' (by positivity)).mp h2
  have hX'_lt_vJ1 : X' < v (J + 1) := by
    have h1 : Real.log (X' / H ^ 2) < ((J : ℝ) + 1) * Real.log (1 + δ) :=
      (div_lt_iff₀ hlog1d_pos).mp (Nat.lt_floor_add_one _)
    have h2 := Real.exp_lt_exp.mpr h1
    rw [show ((J : ℝ) + 1) * Real.log (1 + δ) = Real.log ((1 + δ) ^ (J + 1)) by
      rw [Real.log_pow, Nat.cast_add, Nat.cast_one],
      Real.exp_log (div_pos hX'_pos (by positivity)), Real.exp_log (by positivity)] at h2
    dsimp only [v]; exact (div_lt_iff₀' (by positivity)).mp h2
  let shell : ℕ → Finset ℕ := fun j ↦
    P_large.filter (fun p ↦ v j < (p : ℝ) ∧ (p : ℝ) ≤ v (j + 1))
  let P_tail : Finset ℕ := P_large.filter (fun p ↦ v J < (p : ℝ))
  have hdisj_shells : Set.PairwiseDisjoint (↑(Finset.range J) : Set ℕ) shell := by
    intro i _ j _ hne; change Disjoint (shell i) (shell j)
    refine Finset.disjoint_left.mpr fun p hi hj ↦ ?_
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd (hj'.1.trans_le (hi'.2.trans (hv_mono (Nat.succ_le_of_lt hlt)))) (lt_irrefl _)
    · exact absurd (hi'.1.trans_le (hj'.2.trans (hv_mono (Nat.succ_le_of_lt hgt)))) (lt_irrefl _)
  have hdisj_tail : Disjoint ((Finset.range J).biUnion shell) P_tail := by
    refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
    rcases Finset.mem_biUnion.mp h1 with ⟨j, hj, hpj⟩
    exact absurd ((Finset.mem_filter.mp h2).2.trans_le ((Finset.mem_filter.mp hpj).2.2.trans
      (hv_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj))))) (lt_irrefl _)
  have hcover : P_large = ((Finset.range J).biUnion shell) ∪ P_tail := by
    ext p; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, shell, P_tail]
    constructor
    · intro hp
      have hp_gt : H ^ 2 < (p : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hp).2
      by_cases htail : v J < (p : ℝ)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hp, htail⟩)
      · push Not at htail
        have hlog_nn : 0 ≤ Real.log ((p : ℝ) / H ^ 2) / Real.log (1 + δ) :=
          div_nonneg (Real.log_nonneg ((one_le_div (by positivity)).mpr hp_gt.le)) hlog1d_pos.le
        set k : ℕ := ⌊Real.log ((p : ℝ) / H ^ 2) / Real.log (1 + δ)⌋₊
        have hlo : v k ≤ (p : ℝ) := by
          have h1 := (le_div_iff₀ hlog1d_pos).mp (Nat.floor_le hlog_nn)
          have h2 := Real.exp_le_exp.mpr h1
          rw [← Real.log_pow, Real.exp_log (by positivity),
            Real.exp_log (div_pos (by linarith [sq_nonneg H]) (by positivity))] at h2
          dsimp only [v]; exact (le_div_iff₀' (by positivity)).mp h2
        have hhi : (p : ℝ) < v (k + 1) := by
          have h1 := (div_lt_iff₀ hlog1d_pos).mp
            (Nat.lt_floor_add_one (Real.log ((p : ℝ) / H ^ 2) / Real.log (1 + δ)))
          have h2 := Real.exp_lt_exp.mpr h1
          rw [show ((k : ℝ) + 1) * Real.log (1 + δ) = Real.log ((1 + δ) ^ (k + 1)) by
            rw [Real.log_pow, Nat.cast_add, Nat.cast_one],
            Real.exp_log (div_pos (by linarith [sq_nonneg H]) (by positivity)),
            Real.exp_log (by positivity)] at h2
          dsimp only [v]; exact (div_lt_iff₀' (by positivity)).mp h2
        by_cases heq : (p : ℝ) = v k
        · have hk_pos : 0 < k := by
            by_contra! hk0; have hk0' : k = 0 := by omega
            rw [hk0'] at heq; simp [v] at heq; linarith
          have hk_le_J : k ≤ J := by
            by_contra! hgt
            exact absurd ((hv_lt J).trans_le (hv_mono (Nat.succ_le_of_lt hgt)))
              (not_lt_of_ge (heq ▸ htail))
          refine Or.inl ⟨k - 1, by omega, Finset.mem_filter.mpr ⟨hp, ?_, ?_⟩⟩
          · rw [heq]; dsimp only [v]
            exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by linarith) (by omega))
              (by positivity)
          · rw [Nat.sub_add_cancel hk_pos]; exact heq.le
        · have hlt : v k < (p : ℝ) := lt_of_le_of_ne hlo (Ne.symm heq)
          have hk_lt_J : k < J := by
            by_contra! hge; exact absurd (hlt.trans_le htail) (not_lt_of_ge (hv_mono hge))
          exact Or.inl ⟨k, hk_lt_J, Finset.mem_filter.mpr ⟨hp, hlt, hhi.le⟩⟩
    · rintro (⟨_, _, hpj⟩ | hpt)
      · exact (Finset.mem_filter.mp hpj).1
      · exact (Finset.mem_filter.mp hpt).1
  have htail_bd : ‖∑ p ∈ P_tail, term p * Δ (x / (p : ℝ))‖ ≤ 24 * x := by
    have hlog4 : Real.log 4 + 4 ≤ 6 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num; linarith [Real.log_two_lt_d9]
    have hterm_bd : ∀ p ∈ P_tail, ‖term p * Δ (x / (p : ℝ))‖ ≤ 4 * y * Real.log (p : ℝ) := by
      intro p hp
      have hpr : p.Prime :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
      have hp_gt : v J < (p : ℝ) := (Finset.mem_filter.mp hp).2
      have hxp_le : x / (p : ℝ) ≤ 2 * y := by
        have hv1 : v (J + 1) = v J * (1 + δ) := by dsimp only [v]; rw [pow_succ]; ring
        have h1 : X' / (p : ℝ) < 1 + δ := by
          rw [div_lt_iff₀ (Nat.cast_pos.mpr hpr.pos)]
          calc X' < v (J + 1) := hX'_lt_vJ1
            _ = v J * (1 + δ) := hv1
            _ ≤ (p : ℝ) * (1 + δ) := mul_le_mul_of_nonneg_right hp_gt.le (by linarith)
            _ = (1 + δ) * (p : ℝ) := mul_comm _ _
        have hδ1 : δ < 1 := by dsimp only [δ]; rw [div_lt_one hH_pos]; linarith
        have h2 : X' / (p : ℝ) ≤ 2 := by linarith
        calc x / (p : ℝ) = y * (X' / (p : ℝ)) := by dsimp only [X']; field_simp
          _ ≤ y * 2 := by gcongr
          _ = 2 * y := by ring
      have hSp : ∀ {v : ℝ}, 0 ≤ v → ‖S v‖ ≤ v := fun {v} hv ↦
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ hf n)).trans
          (by simpa using Nat.floor_le hv)
      have hΔp : ‖Δ (x / (p : ℝ))‖ ≤ 4 * y := by
        calc ‖Δ (x / (p : ℝ))‖
            ≤ ‖S (x / (p : ℝ))‖ +
                ‖(y : ℂ) ^ (1 + Complex.I * (t₀ : ℂ))‖ * ‖S (x / (p : ℝ) / y)‖ := by
              dsimp only [Δ]; exact (norm_sub_le _ _).trans_eq (by rw [norm_mul])
          _ ≤ x / (p : ℝ) + y * (x / (p : ℝ) / y) := by
              rw [hnorm_yc]; gcongr <;> exact hSp (by positivity)
          _ = 2 * (x / (p : ℝ)) := by field_simp; ring
          _ ≤ 2 * (2 * y) := by gcongr
          _ = 4 * y := by ring
      rw [norm_mul, show term p = f p * ((Real.log (p : ℝ) : ℝ) : ℂ) by rfl, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hlogp]
      calc ‖f p‖ * Real.log (p : ℝ) * ‖Δ (x / (p : ℝ))‖
          ≤ 1 * Real.log (p : ℝ) * (4 * y) := by gcongr; exact hf p
        _ = 4 * y * Real.log (p : ℝ) := by ring
    have hsub_X' : P_tail ⊆ Finset.Ioc 0 ⌊X'⌋₊ := fun p hp ↦ by
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
      rw [Finset.mem_Icc] at h1; exact Finset.mem_Ioc.mpr ⟨by omega, h1.2⟩
    calc ‖∑ p ∈ P_tail, term p * Δ (x / (p : ℝ))‖
        ≤ ∑ p ∈ P_tail, ‖term p * Δ (x / (p : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ P_tail, 4 * y * Real.log (p : ℝ) := Finset.sum_le_sum hterm_bd
      _ = 4 * y * ∑ p ∈ P_tail, Real.log (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * y * Chebyshev.psi X' := by
          gcongr
          calc ∑ p ∈ P_tail, Real.log (p : ℝ)
              = ∑ p ∈ P_tail, ArithmeticFunction.vonMangoldt p :=
                Finset.sum_congr rfl fun p hp ↦ (ArithmeticFunction.vonMangoldt_apply_prime
                  (Finset.mem_filter.mp (Finset.mem_filter.mp
                    (Finset.mem_filter.mp hp).1).1).2).symm
            _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊X'⌋₊, ArithmeticFunction.vonMangoldt n :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_X' fun _ _ _ ↦
                  ArithmeticFunction.vonMangoldt_nonneg
            _ = Chebyshev.psi X' := rfl
      _ ≤ 4 * y * (6 * X') := by
          gcongr
          exact (Chebyshev.psi_le_const_mul_self hX'_pos.le).trans
            (mul_le_mul_of_nonneg_right hlog4 hX'_pos.le)
      _ = 24 * x := by dsimp only [X']; field_simp; ring
  have hshell_bd := norm_delta_shell_le hf hx_pos hy1 hL hΔ_int v (fun _ ↦ rfl) J hvJ_le
  have hsum_int : ∑ j ∈ Finset.range J,
      ∫ u in Set.Ioc (x / v (j + 1)) (x / v j), ‖Δ u‖ / u ^ 2 ≤
      ∫ u in Set.Ioc (1 : ℝ) x, ‖Δ u‖ / u ^ 2 := by
    have hsub_J : Set.Ioc (x / v J) (x / v 0) ⊆ Set.Ioc (1 : ℝ) x := fun u hu ↦ by
      have hv0 : 1 ≤ v 0 := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ H)).trans (hv_ge 0)
      exact ⟨((one_le_div (hv_pos J)).mpr (hvJ_le.trans hX'_le_x)).trans_lt hu.1,
        hu.2.trans (div_le_self hx_pos.le hv0)⟩
    have htele := telescope_setIntegral_Ioc (g := fun u ↦ ‖Δ u‖ / u ^ 2)
      (a := fun j ↦ x / v j) (J := J) (hΔ_int.mono_set hsub_J)
      (fun j _ ↦ div_le_div_of_nonneg_left hx_pos.le (hv_pos j) (hv_lt j).le)
      (fun j _ ↦ div_le_div_of_nonneg_left hx_pos.le (hv_pos 0) (hv_mono (Nat.zero_le _)))
    exact htele.trans_le (MeasureTheory.setIntegral_mono_set hΔ_int
      (.of_forall fun u ↦ div_nonneg (norm_nonneg _) (sq_nonneg u)) hsub_J.eventuallySubset)
  have hsum_vj : ∑ j ∈ Finset.range J, δ * y * v j ≤ x := by
    have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, δ * v j = v m - v 0 := fun m ↦ by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have hv1 : v (k + 1) - v k = δ * v k := by dsimp only [v]; rw [pow_succ]; ring
        linarith
    have h1 : ∑ j ∈ Finset.range J, δ * y * v j = y * ∑ j ∈ Finset.range J, δ * v j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, hgeom J]
    calc y * (v J - v 0) ≤ y * v J := by gcongr; linarith [hv_pos 0]
      _ ≤ y * X' := by gcongr
      _ = x := by dsimp only [X']; field_simp
  have hsum_d2 : ∑ _ ∈ Finset.range J, 240 * δ ^ 2 * x ≤ 480 * x := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (J : ℝ) * (240 * δ ^ 2 * x) ≤ (2 * H ^ 2) * (240 * δ ^ 2 * x) :=
          mul_le_mul_of_nonneg_right hJ_le (by positivity)
      _ = 480 * x := by dsimp only [δ]; field_simp; ring
  have hlarge_bd : ‖∑ p ∈ P_large, term p * Δ (x / (p : ℝ))‖ ≤
      60 * x * (∫ u in Set.Ioc (1 : ℝ) x, ‖Δ u‖ / u ^ 2) + 744 * x := by
    rw [hcover, Finset.sum_union hdisj_tail, Finset.sum_biUnion hdisj_shells]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖∑ j ∈ Finset.range J, ∑ p ∈ shell j, term p * Δ (x / (p : ℝ))‖ ≤
        60 * x * (∫ u in Set.Ioc (1 : ℝ) x, ‖Δ u‖ / u ^ 2) + 480 * x + 240 * x := by
      calc _ ≤ ∑ j ∈ Finset.range J, ‖∑ p ∈ shell j, term p * Δ (x / (p : ℝ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range J,
              (60 * x * (∫ u in Set.Ioc (x / v (j + 1)) (x / v j), ‖Δ u‖ / u ^ 2) +
                240 * δ ^ 2 * x + 240 * δ * y * v j) :=
            Finset.sum_le_sum fun j hj ↦ hshell_bd j (Finset.mem_range.mp hj)
        _ = 60 * x * (∑ j ∈ Finset.range J,
              ∫ u in Set.Ioc (x / v (j + 1)) (x / v j), ‖Δ u‖ / u ^ 2) +
              (∑ _ ∈ Finset.range J, 240 * δ ^ 2 * x) +
              240 * ∑ j ∈ Finset.range J, δ * y * v j := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
        _ ≤ 60 * x * (∫ u in Set.Ioc (1 : ℝ) x, ‖Δ u‖ / u ^ 2) + 480 * x + 240 * x := by gcongr
    linarith [htail_bd]
  have hPX'_split : ∑ p ∈ PX', term p * Δ (x / (p : ℝ)) =
      (∑ p ∈ P_small, term p * Δ (x / (p : ℝ))) + ∑ p ∈ P_large, term p * Δ (x / (p : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not PX' (fun p ↦ (p : ℝ) ≤ H ^ 2) _).symm
  have hSlog_diff : ‖S_log x - yc * S_log X'‖ ≤
      ‖(∑ p ∈ Px, term p * S (x / (p : ℝ))) - yc * ∑ p ∈ PX', term p * S (X' / (p : ℝ))‖ +
        64 * x := by
    have hsplit : S_log x - yc * S_log X' =
        ((∑ p ∈ Px, term p * S (x / (p : ℝ))) - yc * ∑ p ∈ PX', term p * S (X' / (p : ℝ))) +
        ((S_log x - ∑ p ∈ Px, term p * S (x / (p : ℝ))) -
          yc * (S_log X' - ∑ p ∈ PX', term p * S (X' / (p : ℝ)))) := by ring
    rw [hsplit]
    calc ‖_‖ ≤ ‖(∑ p ∈ Px, term p * S (x / (p : ℝ))) -
            yc * ∑ p ∈ PX', term p * S (X' / (p : ℝ))‖ +
          (‖S_log x - ∑ p ∈ Px, term p * S (x / (p : ℝ))‖ +
            ‖yc‖ * ‖S_log X' - ∑ p ∈ PX', term p * S (X' / (p : ℝ))‖) := by
          have ha := norm_add_le
            ((∑ p ∈ Px, term p * S (x / (p : ℝ))) - yc * ∑ p ∈ PX', term p * S (X' / (p : ℝ)))
            ((S_log x - ∑ p ∈ Px, term p * S (x / (p : ℝ))) -
              yc * (S_log X' - ∑ p ∈ PX', term p * S (X' / (p : ℝ))))
          have hb := norm_sub_le (S_log x - ∑ p ∈ Px, term p * S (x / (p : ℝ)))
            (yc * (S_log X' - ∑ p ∈ PX', term p * S (X' / (p : ℝ))))
          rw [norm_mul] at hb; linarith
      _ ≤ ‖(∑ p ∈ Px, term p * S (x / (p : ℝ))) - yc * ∑ p ∈ PX', term p * S (X' / (p : ℝ))‖ +
            (32 * x + y * (32 * X')) := by
          dsimp only [yc]; rw [hnorm_yc]; gcongr
      _ = ‖(∑ p ∈ Px, term p * S (x / (p : ℝ))) - yc * ∑ p ∈ PX', term p * S (X' / (p : ℝ))‖ +
            64 * x := by
          have hyX' : y * X' = x := by dsimp only [X']; field_simp
          rw [show 32 * x + y * (32 * X') = 64 * x by linear_combination 32 * hyX']
  have htotal : ‖Δ x‖ * H ≤ 60 * x * (∫ u in Set.Ioc (1 : ℝ) x, ‖Δ u‖ / u ^ 2) +
      2 * x * Real.log y + x * (4 * Real.log H + 838) := by
    have hprime_all : ‖(∑ p ∈ Px, term p * S (x / (p : ℝ))) -
          yc * ∑ p ∈ PX', term p * S (X' / (p : ℝ))‖ ≤
        (2 * x * (2 * Real.log H + 7) +
          (60 * x * (∫ u in Set.Ioc (1 : ℝ) x, ‖Δ u‖ / u ^ 2) + 744 * x)) +
          x * (Real.log y + 14) := by
      rw [hprime_id, hPX'_split]
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add hsmall_bd hlarge_bd)) hhi_bd)
    linarith
  have hdiv : ‖Δ x‖ / x ≤ 60 / H * (∫ u in Set.Ioc (1 : ℝ) x, ‖Δ u‖ / u ^ 2) +
      2 * Real.log y / H + (4 * Real.log H + 838) / H := by
    rw [div_le_iff₀ hx_pos]
    exact ((le_div_iff₀ hH_pos).mpr htotal).trans_eq (by field_simp)
  have hrem : (4 * Real.log H + 838) / H ≤ 1000 * Real.log H / H := by
    gcongr; linarith
  linarith

end ShiftedAveraging

end Pretentious
