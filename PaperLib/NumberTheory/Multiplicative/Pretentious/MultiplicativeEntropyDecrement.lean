module

public import PaperLib.NumberTheory.Pretentious.Basic

import PaperLib.NumberTheory.Multiplicative.Pretentious.MultiplicativeEntropyCore
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Multiplicative Entropy-Decrement and Dyadic Prime-Shift Reduction

Proves the complete Pillar 0 (amplitude defect) and Pillar 1 (multiplicative entropy decrement
and dyadic reduction) theorem for arbitrary $1$-bounded multiplicative arithmetic functions
$f : \mathrm{ArithmeticFunction}\,\mathbb{C}$, without assuming complete multiplicativity or
unimodularity.

## Main declarations

* `PaperLib.Pretentious.exists_scale_logCorrelationSum_le_dyadic_primeShift`: for every
  $\varepsilon > 0$, $h \ge 1$, and $H_{\min} \ge 2$, there exist $H_{\max} \ge H_{\min}$,
  $\eta \in (0, 1/4]$, and $x_0 \ge 2$ such that for every $1$-bounded multiplicative function
  $f$ and $x \ge x_0$, either $\|\mathrm{logCorrelationSum}(f, h, x)\| \le \varepsilon \log x$,
  or there is a scale $H \in [H_{\min}, H_{\max}]$ with nonempty prime set
  $\mathcal{P} = \mathrm{primesInRange}(H, 2H)$ at which uniform dyadic $L^2$ cancellation of
  short prime-shift averages over $X \in [x^\eta, x]$ implies
  $\|\mathrm{logCorrelationSum}(f, h, x)\| \le \varepsilon \log x$.
-/

public section

open Filter Topology MeasureTheory InformationTheory _root_.Pretentious
open scoped BigOperators ENNReal NNReal

namespace PaperLib.Pretentious

/-! ### Section 1: Prime range bounds and scale tower divergence -/

section ScaleTower

private lemma sum_Icc_inv_eq_harmonic_real (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) = (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc]; push_cast
  exact Finset.sum_congr rfl fun n _ ↦ one_div (n : ℝ)

private lemma sum_primesInRange_log_eq_theta_sub {H : ℕ} :
    ∑ p ∈ primesInRange (H : ℝ) (2 * (H : ℝ)), Real.log (p : ℝ) =
      Chebyshev.theta (2 * (H : ℝ)) - Chebyshev.theta (H : ℝ) := by
  have h0 : ∀ y : ℝ, 0 ≤ y → ∑ p ∈ primesInRange 0 y, Real.log (p : ℝ) = Chebyshev.theta y :=
    fun y hy ↦ by
      rw [Chebyshev.theta_eq_sum_Icc]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext p; simp only [mem_primesInRange, Finset.mem_filter, Finset.mem_Icc, zero_le, true_and]
      exact ⟨fun ⟨hp, _, hpy⟩ ↦ ⟨(Nat.le_floor_iff hy).mpr hpy, hp⟩,
        fun ⟨hpy, hp⟩ ↦ ⟨hp, Nat.cast_pos.mpr hp.pos, (Nat.le_floor_iff hy).mp hpy⟩⟩
  have hunion := Finset.sum_union (f := fun p : ℕ ↦ Real.log (p : ℝ))
    (disjoint_primesInRange 0 (H : ℝ) (2 * (H : ℝ)))
  rw [primesInRange_union_primesInRange (Nat.cast_nonneg H) (by linarith : (H : ℝ) ≤ 2 * (H : ℝ)),
    h0 (2 * (H : ℝ)) (by positivity), h0 (H : ℝ) (Nat.cast_nonneg H)] at hunion
  linarith

private lemma exists_pnt_prime_range_bounds :
    ∃ H_pnt : ℕ, 4 ≤ H_pnt ∧ ∀ H : ℕ, H_pnt ≤ H →
      (primesInRange (H : ℝ) (2 * (H : ℝ))).Nonempty ∧
      (H : ℝ) / (4 * Real.log (H : ℝ)) ≤ ((primesInRange (H : ℝ) (2 * (H : ℝ))).card : ℝ) ∧
      ∑ p ∈ primesInRange (H : ℝ) (2 * (H : ℝ)), Real.log (p : ℝ) ≤ 3 * (H : ℝ) := by
  obtain ⟨c, C, hc, hC, htheta⟩ := Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log
  set s₀ : ℝ := max 0 (Real.log (8 * C) / c)
  refine ⟨max 4 ⌈Real.exp (s₀ ^ 2)⌉₊, le_max_left _ _, fun H hH ↦ ?_⟩
  set P := primesInRange (H : ℝ) (2 * (H : ℝ))
  have hH4 : 4 ≤ H := (le_max_left _ _).trans hH
  have hH_real : (4 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH4
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by linarith)
  have hsmall : ∀ y : ℝ, (H : ℝ) ≤ y → |Chebyshev.theta y - y| ≤ y / 8 := fun y hy ↦ by
    have hy_exp : Real.exp (s₀ ^ 2) ≤ y :=
      (Nat.le_ceil _).trans
        ((by exact_mod_cast (le_max_right 4 _).trans hH : _ ≤ (H : ℝ)).trans hy)
    have hlogy : s₀ ^ 2 ≤ Real.log y := by
      have := Real.log_le_log (Real.exp_pos _) hy_exp; rwa [Real.log_exp] at this
    have hs : Real.log (8 * C) / c ≤ Real.sqrt (Real.log y) :=
      (le_max_right 0 _).trans ((Real.sqrt_sq (le_max_left _ _)).symm.trans_le
        (Real.sqrt_le_sqrt hlogy))
    have hmul : Real.log (8 * C) ≤ c * Real.sqrt (Real.log y) := by
      rw [mul_comm c]; exact (div_le_iff₀ hc).mp hs
    have hexp : Real.exp (-c * Real.sqrt (Real.log y)) ≤ 1 / (8 * C) :=
      (Real.exp_le_exp.mpr (by linarith : -c * Real.sqrt (Real.log y) ≤ -Real.log (8 * C))).trans_eq
        (by rw [Real.exp_neg, Real.exp_log (by positivity), one_div])
    exact (htheta y (by linarith)).trans
      ((mul_le_mul_of_nonneg_left hexp (mul_nonneg hC.le (by linarith))).trans_eq
        (by field_simp [hC.ne']))
  have h1 := abs_le.mp (hsmall (H : ℝ) le_rfl)
  have h2 := abs_le.mp (hsmall (2 * (H : ℝ)) (by linarith))
  have hsum_lo : (H : ℝ) / 2 ≤ ∑ p ∈ P, Real.log (p : ℝ) := by
    rw [sum_primesInRange_log_eq_theta_sub]; linarith
  have hsum_hi : ∑ p ∈ P, Real.log (p : ℝ) ≤ 3 * (H : ℝ) := by
    rw [sum_primesInRange_log_eq_theta_sub]; linarith
  have hsum_card : ∑ p ∈ P, Real.log (p : ℝ) ≤ (P.card : ℝ) * (2 * Real.log (H : ℝ)) := by
    calc ∑ p ∈ P, Real.log (p : ℝ)
        ≤ ∑ _p ∈ P, (2 * Real.log (H : ℝ)) := Finset.sum_le_sum fun p hp ↦ by
          rcases mem_primesInRange.mp hp with ⟨hprime, _, hp2H⟩
          have hpH2 : (p : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith
          exact (Real.log_le_log (Nat.cast_pos.mpr hprime.pos) hpH2).trans_eq
            (by rw [Real.log_pow]; ring)
      _ = (P.card : ℝ) * (2 * Real.log (H : ℝ)) := by simp [nsmul_eq_mul]
  have hcard_ge : (H : ℝ) / (4 * Real.log (H : ℝ)) ≤ (P.card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hPne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hempty ↦ by
    have hpos : (0 : ℝ) < (H : ℝ) / (4 * Real.log (H : ℝ)) := by positivity
    rw [hempty, Finset.card_empty, Nat.cast_zero] at hcard_ge; linarith
  exact ⟨hPne, hcard_ge, hsum_hi⟩

private lemma exists_sum_inv_mul_log_ge (T : ℝ) :
    ∃ M : ℕ, 1 ≤ M ∧
      T ≤ ∑ k ∈ Finset.range M, 1 / (((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set N : ℕ := max 1 ⌈Real.exp (2 * Real.log 2 * max 0 T + 2)⌉₊
  refine ⟨2 ^ (N + 1), Nat.one_le_two_pow, ?_⟩
  let B : ℕ → Finset ℕ := fun j ↦ Finset.Ico (2 ^ j - 2) (2 ^ (j + 1) - 2)
  have hdisj : (Finset.Icc 1 N : Set ℕ).PairwiseDisjoint B := fun j₁ _ j₂ _ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro k hk₁ hk₂
    simp only [B, Finset.mem_Ico] at hk₁ hk₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) hlt; omega
    · have : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by norm_num) hgt; omega
  have hsub : (Finset.Icc 1 N).biUnion B ⊆ Finset.range (2 ^ (N + 1)) := fun k hk ↦ by
    rcases Finset.mem_biUnion.mp hk with ⟨j, hj, hkB⟩
    have : 2 ^ (j + 1) ≤ 2 ^ (N + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by have := (Finset.mem_Icc.mp hj).2; omega)
    exact Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hkB).2; omega)
  have hblock : ∀ j ∈ Finset.Icc 1 N,
      (1 / (2 * Real.log 2)) * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤
        ∑ k ∈ B j, 1 / (((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ)) := fun j hj ↦ by
    have h2j : 2 ≤ 2 ^ j :=
      (by norm_num : 2 = 2 ^ 1).trans_le
        (Nat.pow_le_pow_right (by norm_num) (Finset.mem_Icc.mp hj).1)
    have hcardB : (B j).card = 2 ^ j := by dsimp only [B]; rw [Nat.card_Ico, pow_succ]; omega
    calc (1 / (2 * Real.log 2)) * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ))
        = ∑ _k ∈ B j, 1 / (((2 ^ (j + 1) : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.log 2)) := by
          rw [Finset.sum_const, hcardB, nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow,
            Nat.cast_ofNat, pow_succ]
          have h2jp : ((2 : ℝ) ^ j) ≠ 0 := by positivity
          have hj1p : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [h2jp, hj1p, hlog2.ne']
      _ ≤ ∑ k ∈ B j, 1 / (((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun k hk ↦ by
            have hk2_le : k + 2 ≤ 2 ^ (j + 1) := by have := (Finset.mem_Ico.mp hk).2; omega
            have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
            have hk2_log : 0 < Real.log ((k + 2 : ℕ) : ℝ) :=
              Real.log_pos (by exact_mod_cast (by omega : 1 < k + 2))
            have hcast_le : ((k + 2 : ℕ) : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by
              exact_mod_cast hk2_le
            have hlog_le : Real.log ((k + 2 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * Real.log 2 :=
              (Real.log_le_log hk2_pos hcast_le).trans_eq (by
                rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow])
            exact one_div_le_one_div_of_le (mul_pos hk2_pos hk2_log)
              (mul_le_mul hcast_le hlog_le hk2_log.le (by positivity))
  have hharm : (harmonic (N + 1) : ℝ) - 1 =
      ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
    rw [← sum_Icc_inv_eq_harmonic_real (N + 1), show Finset.Icc 1 (N + 1) =
      insert 1 (Finset.Icc 2 (N + 1)) by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
    have hshift : ∑ n ∈ Finset.Icc 2 (N + 1), (1 : ℝ) / (n : ℝ) =
        ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) :=
      (Finset.sum_nbij (fun j ↦ j + 1)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
          by have := (Finset.mem_Icc.mp hj).2; omega⟩)
        (fun _ _ _ _ h ↦ by dsimp at h; omega)
        (fun n hn ↦ ⟨n - 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hn).1; omega,
          by have := (Finset.mem_Icc.mp hn).2; omega⟩, by
            dsimp; have := (Finset.mem_Icc.mp hn).1; omega⟩)
        (fun _ _ ↦ rfl)).symm
    rw [hshift]; norm_num
  have hsum_ge : (1 / (2 * Real.log 2)) * ((harmonic (N + 1) : ℝ) - 1) ≤
      ∑ k ∈ Finset.range (2 ^ (N + 1)),
        1 / (((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ)) := by
    rw [hharm, Finset.mul_sum]
    exact ((Finset.sum_le_sum hblock).trans_eq (Finset.sum_biUnion hdisj).symm).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ by
        have := Real.log_nonneg (show (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) by
          exact_mod_cast (by omega : 1 ≤ k + 2)); positivity)
  have hlogN : 2 * Real.log 2 * max 0 T + 2 ≤ (harmonic (N + 1) : ℝ) := by
    have hNge : Real.exp (2 * Real.log 2 * max 0 T + 2) ≤ ((N + 1 + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans (by omega : N ≤ N + 1 + 1))
    have hlog := Real.log_le_log (Real.exp_pos _) hNge; rw [Real.log_exp] at hlog
    have hhg := log_add_one_le_harmonic (N + 1); push_cast at hlog hhg; linarith
  have h2 : max 0 T ≤ (1 / (2 * Real.log 2)) * ((harmonic (N + 1) : ℝ) - 1) := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  linarith [le_max_right 0 T]

private lemma log_le_half_self {t : ℝ} (ht : 0 < t) : Real.log t ≤ t / 2 := by
  have h1 := Real.log_le_sub_one_of_pos (half_pos ht)
  rw [Real.log_div ht.ne' two_ne_zero] at h1; linarith [Real.log_two_lt_d9]

private noncomputable def scaleTower (H0 : ℕ) (Cm : ℝ) : ℕ → ℕ
  | 0 => H0
  | k + 1 => max 2 ⌈Cm * Real.log (scaleTower H0 Cm k : ℝ)⌉₊ * scaleTower H0 Cm k

private lemma scaleTower_ge_base (H0 : ℕ) (Cm : ℝ) : ∀ k : ℕ, H0 ≤ scaleTower H0 Cm k
  | 0 => le_rfl
  | k + 1 => by
    dsimp only [scaleTower]
    have := scaleTower_ge_base H0 Cm k
    have : 2 ≤ max 2 ⌈Cm * Real.log (scaleTower H0 Cm k : ℝ)⌉₊ := le_max_left _ _
    nlinarith

private lemma scaleTower_mono (H0 : ℕ) (Cm : ℝ) : Monotone (scaleTower H0 Cm) :=
  monotone_nat_of_le_succ fun k ↦ Nat.le_mul_of_pos_left _
    (le_trans (by norm_num) (le_max_left 2 _))

private lemma scaleTower_two_mul_le_succ (H0 : ℕ) (Cm : ℝ) (k : ℕ) :
    2 * scaleTower H0 Cm k ≤ scaleTower H0 Cm (k + 1) :=
  Nat.mul_le_mul_right _ (le_max_left _ _)

private lemma log_scaleTower_le {H0 : ℕ} (hH0 : 4 ≤ H0) {Cm : ℝ} (hCm : 0 < Cm) :
    ∃ A_tw : ℝ, 0 < A_tw ∧ ∀ k : ℕ,
      Real.log (scaleTower H0 Cm k : ℝ) ≤
        A_tw * ((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) := by
  set Km : ℝ := max 2 (Cm + 3)
  set A_tw : ℝ := max (Real.log (H0 : ℝ)) (2 * Real.log Km + 4)
  have hKm2 : 2 ≤ Km := le_max_left _ _
  have hA_ge4 : 4 ≤ A_tw :=
    (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Km)] :
      (4 : ℝ) ≤ 2 * Real.log Km + 4).trans (le_max_right _ _)
  have hlog3 : 1 < Real.log (3 : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3)
    rwa [Real.log_exp] at this
  have hlog4 : 1 < Real.log (4 : ℝ) :=
    hlog3.trans (Real.log_lt_log (by norm_num) (by norm_num))
  refine ⟨A_tw, by linarith, fun k ↦ ?_⟩
  induction k with
  | zero =>
    simp only [scaleTower, zero_add, Nat.cast_ofNat]
    nlinarith [Real.log_two_gt_d9, le_max_left (Real.log (H0 : ℝ)) (2 * Real.log Km + 4)]
  | succ k ih =>
    set Hk : ℕ := scaleTower H0 Cm k
    have hHk4 : 4 ≤ Hk := hH0.trans (scaleTower_ge_base H0 Cm k)
    have hHk_pos : (0 : ℝ) < (Hk : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogHk_gt1 : 1 < Real.log (Hk : ℝ) :=
      hlog4.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hHk4))
    set mk : ℕ := max 2 ⌈Cm * Real.log (Hk : ℝ)⌉₊
    have hmk_pos : (0 : ℝ) < (mk : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (le_max_left 2 _))
    have hmk_le : (mk : ℝ) ≤ Km * Real.log (Hk : ℝ) := by
      have hceil : (⌈Cm * Real.log (Hk : ℝ)⌉₊ : ℝ) ≤ Cm * Real.log (Hk : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hmax : (mk : ℝ) ≤ max (2 : ℝ) (Cm * Real.log (Hk : ℝ) + 1) := by
        dsimp only [mk]; rw [Nat.cast_max]; exact max_le_max_left _ hceil
      exact hmax.trans (max_le (by nlinarith) (by nlinarith [le_max_right (2 : ℝ) (Cm + 3)]))
    have hstep : Real.log (scaleTower H0 Cm (k + 1) : ℝ) ≤
        Real.log (Hk : ℝ) + Real.log Km + Real.log (Real.log (Hk : ℝ)) := by
      rw [show (scaleTower H0 Cm (k + 1) : ℝ) = (mk : ℝ) * (Hk : ℝ) by
        dsimp only [scaleTower, mk, Hk]; push_cast; rfl, Real.log_mul hmk_pos.ne' hHk_pos.ne']
      have hlm := Real.log_le_log hmk_pos hmk_le
      rw [Real.log_mul (by linarith) (by linarith)] at hlm; linarith
    have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hlogk3 : 1 < Real.log ((k + 1 + 2 : ℕ) : ℝ) :=
      hlog3.trans_le (Real.log_le_log (by norm_num)
        (by exact_mod_cast (by omega : 3 ≤ k + 1 + 2)))
    have hlogk2_pos : 0 < Real.log ((k + 2 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < k + 2))
    have hlogk2_le : Real.log ((k + 2 : ℕ) : ℝ) ≤ Real.log ((k + 1 + 2 : ℕ) : ℝ) :=
      Real.log_le_log hk2_pos (by exact_mod_cast (by omega : k + 2 ≤ k + 1 + 2))
    have hlog_logHk : Real.log (Real.log (Hk : ℝ)) ≤
        Real.log A_tw + 2 * Real.log ((k + 1 + 2 : ℕ) : ℝ) := by
      have h1 := Real.log_le_log (by linarith) ih
      rw [Real.log_mul (by positivity) hlogk2_pos.ne',
        Real.log_mul (by linarith) hk2_pos.ne'] at h1
      linarith [Real.log_le_sub_one_of_pos hlogk2_pos]
    have hKmA : Real.log Km + Real.log A_tw + 2 ≤ A_tw := by
      linarith [log_le_half_self (by linarith : 0 < A_tw),
        le_max_right (Real.log (H0 : ℝ)) (2 * Real.log Km + 4)]
    have hcomb : Real.log Km + Real.log A_tw + 2 * Real.log ((k + 1 + 2 : ℕ) : ℝ) ≤
        A_tw * Real.log ((k + 1 + 2 : ℕ) : ℝ) := by
      nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Km),
        Real.log_nonneg (by linarith : (1 : ℝ) ≤ A_tw)]
    have hih2 : Real.log (Hk : ℝ) ≤
        A_tw * ((k + 2 : ℕ) : ℝ) * Real.log ((k + 1 + 2 : ℕ) : ℝ) :=
      ih.trans (mul_le_mul_of_nonneg_left hlogk2_le (by positivity))
    have hmul_eq : A_tw * ((k + 1 + 2 : ℕ) : ℝ) * Real.log ((k + 1 + 2 : ℕ) : ℝ) =
        A_tw * ((k + 2 : ℕ) : ℝ) * Real.log ((k + 1 + 2 : ℕ) : ℝ) +
          A_tw * Real.log ((k + 1 + 2 : ℕ) : ℝ) := by
      have hcast : ((k + 1 + 2 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]; ring
    linarith

end ScaleTower

/-! ### Section 2: Dyadic decomposition of the logarithmic integral -/

section DyadicReduction

private lemma Ioc_subset_biUnion_dyadic (x0 : ℝ) (hx0 : 0 < x0) :
    ∀ K : ℕ, Finset.Ioc ⌊x0⌋₊ ⌊x0 * (2 : ℝ) ^ K⌋₊ ⊆
      (Finset.range K).biUnion (fun j ↦
        Finset.Ioc ⌊x0 * (2 : ℝ) ^ j⌋₊ ⌊2 * (x0 * (2 : ℝ) ^ j)⌋₊)
  | 0 => by simp
  | K + 1 => fun n hn ↦ by
    simp only [Finset.mem_Ioc] at hn
    by_cases hle : n ≤ ⌊x0 * (2 : ℝ) ^ K⌋₊
    · rcases Finset.mem_biUnion.mp (Ioc_subset_biUnion_dyadic x0 hx0 K
        (Finset.mem_Ioc.mpr ⟨hn.1, hle⟩)) with ⟨j, hj, hnj⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr
        ((Finset.mem_range.mp hj).trans (Nat.lt_succ_self K)), hnj⟩
    · refine Finset.mem_biUnion.mpr ⟨K, Finset.mem_range.mpr (Nat.lt_succ_self K),
        Finset.mem_Ioc.mpr ⟨not_le.mp hle, ?_⟩⟩
      rw [show 2 * (x0 * (2 : ℝ) ^ K) = x0 * (2 : ℝ) ^ (K + 1) by rw [pow_succ]; ring]
      exact hn.2

private lemma integral_logProbMeasure_le_of_dyadic_l2
    {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : Real.exp (max 16 (32 / ε)) ≤ x)
    {g : ℕ → ℝ} (hg0 : ∀ n, 0 ≤ g n) (hg1 : ∀ n, g n ≤ 1)
    (hdyad : ∀ X : ℝ, x ^ (min (1 / 4 : ℝ) (ε / 16)) ≤ X → X ≤ x →
      (1 / X) * ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, g n ^ 2 ≤ (ε / 32) ^ 2) :
    ∫ n, g n ∂(logProbMeasure x) ≤ (9 / 32 : ℝ) * ε := by
  set η : ℝ := min (1 / 4 : ℝ) (ε / 16)
  have hlogx_ge : max 16 (32 / ε) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx; rwa [Real.log_exp] at this
  have hlogx16 : 16 ≤ Real.log x := (le_max_left _ _).trans hlogx_ge
  have hlogx_eps : 32 / ε ≤ Real.log x := (le_max_right _ _).trans hlogx_ge
  have hlogx_pos : 0 < Real.log x := by linarith
  have hx_ge2 : 2 ≤ x :=
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
      ((Real.exp_le_exp.mpr (by linarith [le_max_left (16 : ℝ) (32 / ε)])).trans hx)
  have hx_pos : 0 < x := by linarith
  have hL_ge : Real.log x ≤ logHarmonicSum x := log_le_logHarmonicSum hx_pos.le
  set xη : ℝ := x ^ η
  have hxη_log : Real.log xη = η * Real.log x := Real.log_rpow hx_pos η
  have hxη_ge2 : 2 ≤ xη := by
    have hη_log : 2 ≤ η * Real.log x := by
      rcases min_cases (1 / 4 : ℝ) (ε / 16) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [show η = min (1 / 4 : ℝ) (ε / 16) from rfl, hmin]; linarith
      · rw [show η = min (1 / 4 : ℝ) (ε / 16) from rfl, hmin]
        have := (div_le_iff₀ hε).mp hlogx_eps; linarith
    calc (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      _ ≤ Real.exp (η * Real.log x) := Real.exp_le_exp.mpr hη_log
      _ = xη := by rw [← hxη_log, Real.exp_log (Real.rpow_pos_of_pos hx_pos η)]
  have hxη_le_x : xη ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith)
      ((min_le_left _ _).trans (by norm_num))).trans_eq (Real.rpow_one x)
  have hsplit : Finset.Icc 1 ⌊x⌋₊ = Finset.Icc 1 ⌊xη⌋₊ ∪ Finset.Ioc ⌊xη⌋₊ ⌊x⌋₊ := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
    have := Nat.floor_mono hxη_le_x; have := Nat.floor_pos.mpr (by linarith : 1 ≤ xη); omega
  have hdisj : Disjoint (Finset.Icc 1 ⌊xη⌋₊) (Finset.Ioc ⌊xη⌋₊ ⌊x⌋₊) :=
    Finset.disjoint_left.mpr fun n h1 h2 ↦ by
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hsmall : ∑ n ∈ Finset.Icc 1 ⌊xη⌋₊, (1 / (n : ℝ)) * g n ≤ 1 + η * Real.log x := by
    calc ∑ n ∈ Finset.Icc 1 ⌊xη⌋₊, (1 / (n : ℝ)) * g n
        ≤ ∑ n ∈ Finset.Icc 1 ⌊xη⌋₊, (1 : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum fun n _ ↦ mul_le_of_le_one_right (by positivity) (hg1 n)
      _ = logHarmonicSum xη := (logHarmonicSum_def xη).symm
      _ ≤ 1 + η * Real.log x := by
          rw [← hxη_log]; exact logHarmonicSum_le_one_add_log (by linarith)
  set J : ℕ := ⌊Real.log (x / xη) / Real.log 2⌋₊
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hratio_nn : 0 ≤ Real.log (x / xη) / Real.log 2 :=
    div_nonneg (Real.log_nonneg ((one_le_div (by linarith)).mpr hxη_le_x)) hlog2_pos.le
  have hJ_le_log : (J : ℝ) ≤ Real.log (x / xη) / Real.log 2 := Nat.floor_le hratio_nn
  have h2J_le : xη * (2 : ℝ) ^ J ≤ x := by
    have h2 : (2 : ℝ) ^ J ≤ x / xη := by
      have := Real.exp_le_exp.mpr ((le_div_iff₀ hlog2_pos).mp hJ_le_log)
      rwa [Real.exp_log (by positivity), mul_comm, ← Real.rpow_def_of_pos two_pos,
        Real.rpow_natCast] at this
    have := (le_div_iff₀ (by linarith : 0 < xη)).mp h2; linarith
  have hx_lt_2J1 : x < xη * (2 : ℝ) ^ (J + 1) := by
    have h1 : Real.log (x / xη) < ((J + 1 : ℕ) : ℝ) * Real.log 2 := by
      push_cast; exact (div_lt_iff₀ hlog2_pos).mp (Nat.lt_floor_add_one _)
    have h2 : x / xη < (2 : ℝ) ^ (J + 1) := by
      have := Real.exp_lt_exp.mpr h1
      rwa [Real.exp_log (by positivity), mul_comm, ← Real.rpow_def_of_pos two_pos,
        Real.rpow_natCast] at this
    have := (div_lt_iff₀ (by linarith : 0 < xη)).mp h2; linarith
  have hblock_le : ∀ j ∈ Finset.range (J + 1),
      ∑ n ∈ Finset.Ioc ⌊xη * (2 : ℝ) ^ j⌋₊ ⌊2 * (xη * (2 : ℝ) ^ j)⌋₊, (1 / (n : ℝ)) * g n ≤
        ε / 16 := fun j hj ↦ by
    set X : ℝ := xη * (2 : ℝ) ^ j
    have hX_ge : xη ≤ X := le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two)
    have hX_le : X ≤ x := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (by linarith)).trans h2J_le
    have hX_pos : 0 < X := by linarith
    set S := Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊
    have hcardS : (S.card : ℝ) ≤ 2 * X := by
      rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
      linarith [Nat.floor_le (by linarith : 0 ≤ 2 * X), Nat.lt_floor_add_one X]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) g
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsum_sq_le : ∑ n ∈ S, g n ^ 2 ≤ X * (ε / 32) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (hdyad X hX_ge hX_le) hX_pos.le
      rwa [one_div, ← mul_assoc, mul_inv_cancel₀ hX_pos.ne', one_mul] at this
    have hsum_g_sq : (∑ n ∈ S, g n) ^ 2 ≤ (2 * X * (ε / 32)) ^ 2 :=
      (hcs.trans (mul_le_mul hcardS hsum_sq_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (by linarith))).trans (by nlinarith [sq_nonneg (X * (ε / 32))])
    have hsum_g : ∑ n ∈ S, g n ≤ 2 * X * (ε / 32) := by
      nlinarith [sq_nonneg (∑ n ∈ S, g n - 2 * X * (ε / 32)),
        Finset.sum_nonneg (s := S) fun n _ ↦ hg0 n, show (0 : ℝ) ≤ 2 * X * (ε / 32) by positivity]
    calc ∑ n ∈ S, (1 / (n : ℝ)) * g n
        ≤ (1 / X) * ∑ n ∈ S, g n := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_right
            (one_div_le_one_div_of_le hX_pos
              ((Nat.floor_lt hX_pos.le).mp (Finset.mem_Ioc.mp hn).1).le) (hg0 n)
      _ ≤ (1 / X) * (2 * X * (ε / 32)) := mul_le_mul_of_nonneg_left hsum_g (by positivity)
      _ = ε / 16 := by field_simp [hX_pos.ne']; ring
  have hdisj_dyad : (Finset.range (J + 1) : Set ℕ).PairwiseDisjoint
      (fun j ↦ Finset.Ioc ⌊xη * (2 : ℝ) ^ j⌋₊ ⌊2 * (xη * (2 : ℝ) ^ j)⌋₊) := fun j₁ _ j₂ _ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_Ioc] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 * (xη * (2 : ℝ) ^ j₁) ≤ xη * (2 : ℝ) ^ j₂ := by
        rw [show 2 * (xη * (2 : ℝ) ^ j₁) = xη * (2 : ℝ) ^ (j₁ + 1) by rw [pow_succ]; ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hlt) (by linarith)
      have := Nat.floor_mono this; omega
    · have : 2 * (xη * (2 : ℝ) ^ j₂) ≤ xη * (2 : ℝ) ^ j₁ := by
        rw [show 2 * (xη * (2 : ℝ) ^ j₂) = xη * (2 : ℝ) ^ (j₂ + 1) by rw [pow_succ]; ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hgt) (by linarith)
      have := Nat.floor_mono this; omega
  have hlarge : ∑ n ∈ Finset.Ioc ⌊xη⌋₊ ⌊x⌋₊, (1 / (n : ℝ)) * g n ≤
      ((J + 1 : ℕ) : ℝ) * (ε / 16) := by
    have hsub := (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hx_lt_2J1.le)).trans
      (Ioc_subset_biUnion_dyadic xη (by linarith) (J + 1))
    calc ∑ n ∈ Finset.Ioc ⌊xη⌋₊ ⌊x⌋₊, (1 / (n : ℝ)) * g n
        ≤ ∑ j ∈ Finset.range (J + 1),
            ∑ n ∈ Finset.Ioc ⌊xη * (2 : ℝ) ^ j⌋₊ ⌊2 * (xη * (2 : ℝ) ^ j)⌋₊,
              (1 / (n : ℝ)) * g n :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦
            mul_nonneg (by positivity) (hg0 n)).trans_eq (Finset.sum_biUnion hdisj_dyad)
      _ ≤ ((J + 1 : ℕ) : ℝ) * (ε / 16) :=
          (Finset.sum_le_sum hblock_le).trans_eq (by simp [nsmul_eq_mul])
  have hJ1_le : ((J + 1 : ℕ) : ℝ) ≤ 3 * Real.log x := by
    have hlog_div : Real.log (x / xη) ≤ Real.log x :=
      Real.log_le_log (by positivity) (div_le_self hx_pos.le (by linarith))
    have hJ_le : (J : ℝ) ≤ 2 * Real.log x := by
      calc (J : ℝ) ≤ Real.log (x / xη) / Real.log 2 := hJ_le_log
        _ ≤ Real.log x / Real.log 2 := div_le_div_of_nonneg_right hlog_div hlog2_pos.le
        _ ≤ Real.log x / (1 / 2 : ℝ) :=
            div_le_div_of_nonneg_left hlogx_pos.le (by norm_num) (by linarith [Real.log_two_gt_d9])
        _ = 2 * Real.log x := by ring
    push_cast; linarith
  rw [integral_logProbMeasure, smul_eq_mul, hsplit, Finset.sum_union hdisj]
  have htot_num : (1 + η * Real.log x) + ((J + 1 : ℕ) : ℝ) * (ε / 16) ≤
      (9 / 32 : ℝ) * ε * Real.log x := by
    have h1 : 1 ≤ (ε / 32) * Real.log x := by linarith [(div_le_iff₀ hε).mp hlogx_eps]
    have h2 : η * Real.log x ≤ (ε / 16) * Real.log x :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hlogx_pos.le
    have h3 : ((J + 1 : ℕ) : ℝ) * (ε / 16) ≤ (3 * Real.log x) * (ε / 16) :=
      mul_le_mul_of_nonneg_right hJ1_le (by positivity)
    linarith
  calc (logHarmonicSum x)⁻¹ * ((∑ n ∈ Finset.Icc 1 ⌊xη⌋₊, (1 / (n : ℝ)) * g n) +
          ∑ n ∈ Finset.Ioc ⌊xη⌋₊ ⌊x⌋₊, (1 / (n : ℝ)) * g n)
      ≤ (Real.log x)⁻¹ * ((9 / 32 : ℝ) * ε * Real.log x) :=
        mul_le_mul (inv_anti₀ hlogx_pos hL_ge) ((add_le_add hsmall hlarge).trans htot_num)
          (add_nonneg (Finset.sum_nonneg fun n _ ↦ mul_nonneg (by positivity) (hg0 n))
            (Finset.sum_nonneg fun n _ ↦ mul_nonneg (by positivity) (hg0 n)))
          (inv_nonneg.mpr hlogx_pos.le)
    _ = (9 / 32 : ℝ) * ε := by field_simp [hlogx_pos.ne']

end DyadicReduction

/-! ### Section 3: Main theorem — Pillar 0 + Pillar 1 + Dyadic Reduction -/

section MainTheorem

/-- **Multiplicative entropy-decrement and dyadic prime-shift reduction** (Pillar 0 + Pillar 1):
for every $\varepsilon > 0$, $h \ge 1$, and $H_{\min} \ge 2$, there exist an upper scale
$H_{\max} \ge H_{\min}$, a dyadic cutoff exponent $\eta \in (0, 1/4]$, and a threshold
$x_0 \ge 2$ (all independent of $f$) such that for every $1$-bounded multiplicative arithmetic
function $f$ and every $x \ge x_0$, either
$\|\mathrm{logCorrelationSum}(f, h, x)\| \le \varepsilon \log x$ directly (via the amplitude
defect bound), or there exists a scale $H \in [H_{\min}, H_{\max}]$ with nonempty prime set
$\mathcal{P} = \mathrm{primesInRange}(H, 2H)$ at which uniform dyadic $L^2$ cancellation of
short prime-shift averages over $X \in [x^\eta, x]$ implies
$\|\mathrm{logCorrelationSum}(f, h, x)\| \le \varepsilon \log x$. -/
theorem exists_scale_logCorrelationSum_le_dyadic_primeShift :
    ∀ (ε : ℝ), 0 < ε → ∀ (h H_min : ℕ), 1 ≤ h → 2 ≤ H_min →
      ∃ H_max : ℕ, H_min ≤ H_max ∧ ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ ∃ x₀ : ℝ, 2 ≤ x₀ ∧
        ∀ (f : ArithmeticFunction ℂ), f.IsMultiplicative → (∀ n : ℕ, ‖f n‖ ≤ 1) →
          ∀ (x : ℝ), x₀ ≤ x →
            ‖_root_.Pretentious.logCorrelationSum f h x‖ ≤ ε * Real.log x ∨
            ∃ H ∈ Finset.Icc H_min H_max,
              let P := _root_.Pretentious.primesInRange (H : ℝ) (2 * (H : ℝ))
              P.Nonempty ∧
              ((∀ X : ℝ, x ^ η ≤ X → X ≤ x →
                (1 / X) * ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
                  ‖(1 / (P.card : ℂ)) * ∑ p ∈ P, starRingEnd ℂ (f (n + p * h))‖ ^ 2 ≤
                    (ε / 32) ^ 2) →
               ‖_root_.Pretentious.logCorrelationSum f h x‖ ≤ ε * Real.log x) := by
  intro ε hε h H_min hh hH_min
  obtain ⟨C_abs, hC_abs, hamp_dich⟩ := exists_amplitude_defect_dichotomy
  obtain ⟨H_pnt, hH_pnt4, hpnt⟩ := exists_pnt_prime_range_bounds
  set K₀ : ℝ := 2 * max 1 (Real.log (C_abs / ε))
  set δ : ℝ := ε / 64; have hδ_pos : 0 < δ := by positivity
  set N : ℕ := ⌈4 / δ⌉₊ + 1; have hN1 : 1 ≤ N := by omega
  let A := Fin N × Fin N
  set c_ent : ℝ := ε ^ 2 / (2048 * ((h + 1 : ℕ) : ℝ)); have hc_ent : 0 < c_ent := by positivity
  set c_amp : ℝ := ε / 128; have hc_amp : 0 < c_amp := by positivity
  set Cm : ℝ := 12 / c_ent; have hCm : 0 < Cm := by positivity
  set H0 : ℕ := max (max H_min H_pnt) (max 4 ⌈64 / ε⌉₊)
  have hH0_min : H_min ≤ H0 := (le_max_left _ _).trans (le_max_left _ _)
  have hH0_pnt : H_pnt ≤ H0 := (le_max_right _ _).trans (le_max_left _ _)
  have hH0_4 : 4 ≤ H0 := (le_max_left _ _).trans (le_max_right _ _)
  have hH0_eps : 64 / ε ≤ (H0 : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))
  let Hseq : ℕ → ℕ := scaleTower H0 Cm
  let mseq : ℕ → ℕ := fun k ↦ max 2 ⌈Cm * Real.log (Hseq k : ℝ)⌉₊
  let Bseq : ℕ → ℕ := fun k ↦ 2 * (h + 1) * Hseq k
  let Pseq : ℕ → Finset ℕ := fun k ↦ primesInRange (Hseq k : ℝ) (2 * (Hseq k : ℝ))
  obtain ⟨A_tw, hA_tw, hlog_tw⟩ := log_scaleTower_le hH0_4 hCm
  set target : ℝ :=
    A_tw * ((4 / 3 : ℝ) * ((1 / c_ent) * Real.log (Fintype.card A : ℝ) + (1 / c_amp) * K₀) + 1)
  obtain ⟨M, hM1, hM_sum⟩ := exists_sum_inv_mul_log_ge target
  have hsum_inv_logH :
      (4 / 3 : ℝ) * ((1 / c_ent) * Real.log (Fintype.card A : ℝ) + (1 / c_amp) * K₀) <
        ∑ k ∈ Finset.range M, 1 / Real.log (Hseq k : ℝ) := by
    have h1 : (1 / A_tw) * target ≤ ∑ k ∈ Finset.range M, 1 / Real.log (Hseq k : ℝ) := by
      refine ((mul_le_mul_of_nonneg_left hM_sum (by positivity)).trans_eq
        (Finset.mul_sum _ _ _)).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      have hHk4 : 4 ≤ Hseq k := hH0_4.trans (scaleTower_ge_base H0 Cm k)
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le (Real.log_pos (by exact_mod_cast (by omega : 1 < Hseq k)))
        (by linarith [hlog_tw k])
    have h2 : (1 / A_tw) * target =
        (4 / 3 : ℝ) * ((1 / c_ent) * Real.log (Fintype.card A : ℝ) + (1 / c_amp) * K₀) + 1 := by
      dsimp only [target]; field_simp [hA_tw.ne']
    linarith
  let eP : ∀ k : ℕ, Fin (Pseq k).card ≃ {p : ℕ // p ∈ Pseq k} :=
    fun k ↦ (Fintype.equivFinOfCardEq (Fintype.card_coe (Pseq k))).symm
  let pIdx : ∀ k : ℕ, Fin (Pseq k).card → ℕ := fun k i ↦ (eP k i).1
  have hpIdx_inj : ∀ k, Function.Injective (pIdx k) := fun k _ _ h ↦
    (eP k).injective (Subtype.ext h)
  have hpIdx_prime : ∀ k i, (pIdx k i).Prime := fun k i ↦ (mem_primesInRange.mp (eP k i).2).1
  let ηk : ℕ → ℝ := fun k ↦ (c_ent / 8) / Real.log (Hseq k : ℝ)
  have hηk_pos : ∀ k, 0 < ηk k := fun k ↦ by
    have hHk4 : 4 ≤ Hseq k := hH0_4.trans (scaleTower_ge_base H0 Cm k)
    exact div_pos (by positivity) (Real.log_pos (by exact_mod_cast (by omega : 1 < Hseq k)))
  choose Xmi hXmi2 hXmi_spec using fun k ↦
    exists_threshold_multiInfo_le (pIdx k) (hpIdx_inj k) (hpIdx_prime k)
      (by positivity : 0 < ε ^ 2 / 256)
  choose Xsh hXsh2 hXsh_spec using fun k ↦
    exists_threshold_condEntropy_shift_le A (Bseq k) (Pseq k).card (pIdx k)
      (fun i ↦ (hpIdx_prime k i).one_lt.le) (Bseq (k + 1)) (hηk_pos k)
  set H_max : ℕ := Hseq M
  set η : ℝ := min (1 / 4 : ℝ) (ε / 16)
  set err_num : ℝ := (4 * (H_max : ℝ) + 3) * (Real.log (2 * (H_max : ℝ)) + 1) + 4
  set X_base : ℝ := max (Real.exp (max 16 (32 / ε)))
    (max (2 * (H_max : ℝ)) (Real.exp (16 * err_num / ε)))
  set x₀ : ℝ := max X_base (∑ k ∈ Finset.range M, (Xmi k + Xsh k))
  have hx₀_ge2 : 2 ≤ x₀ :=
    ((by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
      (Real.exp_le_exp.mpr (by linarith [le_max_left (16 : ℝ) (32 / ε)]))).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨H_max, hH0_min.trans (scaleTower_ge_base H0 Cm M), η,
    lt_min (by norm_num) (by positivity), min_le_left _ _, x₀, hx₀_ge2, fun f hf_mult hb x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := hx₀_ge2.trans hx; have hx1 : 1 ≤ x := by linarith
  rcases hamp_dich ε hε f hf_mult hb h x hx2 with hleft | hamp_sum
  · exact Or.inl hleft
  right
  have hx_exp : Real.exp (max 16 (32 / ε)) ≤ x :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx_2Hmax : 2 * (H_max : ℝ) ≤ x :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hx
  have hx_err : Real.exp (16 * err_num / ε) ≤ x :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hx
  have hXmi_le : ∀ k < M, Xmi k ≤ x := fun k hk ↦
    ((by linarith [hXsh2 k] : Xmi k ≤ Xmi k + Xsh k).trans (Finset.single_le_sum
      (f := fun j ↦ Xmi j + Xsh j) (fun j _ ↦ by linarith [hXmi2 j, hXsh2 j])
      (Finset.mem_range.mpr hk))).trans ((le_max_right _ _).trans hx)
  have hXsh_le : ∀ k < M, Xsh k ≤ x := fun k hk ↦
    ((by linarith [hXmi2 k] : Xsh k ≤ Xmi k + Xsh k).trans (Finset.single_le_sum
      (f := fun j ↦ Xmi j + Xsh j) (fun j _ ↦ by linarith [hXmi2 j, hXsh2 j])
      (Finset.mem_range.mpr hk))).trans ((le_max_right _ _).trans hx)
  have hP_prob : IsProbabilityMeasure (logProbMeasure x) := isProbabilityMeasure_logProbMeasure hx1
  let q : ℕ → A := fun n ↦ unitDiskQuantMap N hN1 (f n)
  let v : A → ℂ := unitDiskQuantVal N
  have hv : ∀ a : A, ‖v a‖ ≤ 1 := norm_unitDiskQuantVal_le_one N
  have hN_ge : 4 / δ ≤ (N : ℝ) := by
    have hceil : 4 / δ ≤ (⌈4 / δ⌉₊ : ℝ) := Nat.le_ceil (4 / δ)
    have hNcast : (N : ℝ) = (⌈4 / δ⌉₊ : ℝ) + 1 := by dsimp only [N]; push_cast; rfl
    linarith
  have hδ_f : ∀ n : ℕ, ‖f n - v (q n)‖ ≤ δ := fun n ↦
    (norm_sub_unitDiskQuantVal_le hN1 (hb n)).trans
      ((div_le_div_of_nonneg_left (by norm_num) (by positivity) hN_ge).trans_eq
        (by field_simp [hδ_pos.ne']))
  let Xproc : ℕ → ℕ → A := fun j n ↦ q (n + j)
  let Wseq : ∀ k : ℕ, ℕ → (∀ i : Fin (Pseq k).card, Fin (max (pIdx k i) 1)) :=
    fun k n i ↦ modResidue (pIdx k i) n
  let Dseq : ℕ → ℝ := fun k ↦ ∑ p ∈ Pseq k, (1 - ‖f p‖) / (p : ℝ)
  let Δent : ℕ → ℝ := fun k ↦
    entropyRate (logProbMeasure x) Xproc (Bseq k) -
      entropyRate (logProbMeasure x) Xproc (Bseq (k + 1))
  let Useq : ℕ → ℝ := fun k ↦ Δent k + (c_ent / 4) / Real.log (Hseq k : ℝ)
  have hMI_le_U : ∀ k < M,
      (mutualInfoRV (fun n (i : Fin (Bseq k)) ↦ q (n + i.1)) (Wseq k) (logProbMeasure x)).toReal /
        (Bseq k : ℝ) ≤ Useq k := fun k hk ↦ by
    have hHk_pnt : H_pnt ≤ Hseq k := hH0_pnt.trans (scaleTower_ge_base H0 Cm k)
    have hHk4 : 4 ≤ Hseq k := hH0_4.trans (scaleTower_ge_base H0 Cm k)
    have hlogHk_pos : 0 < Real.log (Hseq k : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < Hseq k))
    have hBk1 : 1 ≤ Bseq k := by dsimp only [Bseq]; nlinarith
    have hBstep : Bseq (k + 1) = mseq k * Bseq k := by
      dsimp only [Bseq, Hseq, scaleTower, mseq]; ring
    have hdec := entropyRate_mul_le_sub_mutualInfo (P := logProbMeasure x) Xproc
      (fun _ ↦ Measurable.of_discrete) (Wseq k) Measurable.of_discrete hBk1
      (le_trans (by norm_num) (le_max_left 2 _)) fun j ↦
        hXsh_spec k q (j.1 * Bseq k) (by rw [hBstep]; exact Nat.mul_le_mul_right _ j.2.le) x
          (hXsh_le k hk)
    rw [← hBstep] at hdec
    have hHW_le : shannonEntropyRVReal (Wseq k) (logProbMeasure x) ≤ 3 * (Hseq k : ℝ) := by
      rw [shannonEntropyRVReal_def]
      have : IsProbabilityMeasure ((logProbMeasure x).map (Wseq k)) :=
        (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
      calc shannonEntropyReal ((logProbMeasure x).map (Wseq k))
          ≤ Real.log (Fintype.card (∀ i : Fin (Pseq k).card, Fin (max (pIdx k i) 1)) : ℝ) :=
            shannonEntropyReal_le_log_card _
        _ = ∑ i : Fin (Pseq k).card, Real.log (pIdx k i : ℝ) := by
            rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun i _ ↦ by
              rw [Fintype.card_fin, max_eq_left (hpIdx_prime k i).one_lt.le]
              exact Nat.cast_ne_zero.mpr (hpIdx_prime k i).ne_zero]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [Fintype.card_fin, max_eq_left (hpIdx_prime k i).one_lt.le]
        _ = ∑ p ∈ Pseq k, Real.log (p : ℝ) := by
            rw [(eP k).sum_comp (fun s : {p : ℕ // p ∈ Pseq k} ↦ Real.log (s.1 : ℝ)),
              Finset.sum_coe_sort (Pseq k) (fun p ↦ Real.log (p : ℝ))]
        _ ≤ 3 * (Hseq k : ℝ) := (hpnt (Hseq k) hHk_pnt).2.2
    have hHW_div : shannonEntropyRVReal (Wseq k) (logProbMeasure x) / (Bseq (k + 1) : ℝ) ≤
        (c_ent / 8) / Real.log (Hseq k : ℝ) := by
      have hHk_pos : (0 : ℝ) < (Hseq k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmk_ge : Cm * Real.log (Hseq k : ℝ) ≤ (mseq k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
      have hh1 : (1 : ℝ) ≤ ((h + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ h + 1)
      have hden_le : 2 * 1 * (Cm * Real.log (Hseq k : ℝ)) ≤
          2 * ((h + 1 : ℕ) : ℝ) * (mseq k : ℝ) :=
        mul_le_mul (by linarith) hmk_ge (by positivity) (by positivity)
      calc shannonEntropyRVReal (Wseq k) (logProbMeasure x) / (Bseq (k + 1) : ℝ)
          ≤ (3 * (Hseq k : ℝ)) / (Bseq (k + 1) : ℝ) :=
            div_le_div_of_nonneg_right hHW_le (by positivity)
        _ = 3 / (2 * ((h + 1 : ℕ) : ℝ) * (mseq k : ℝ)) := by
            rw [hBstep]; dsimp only [Bseq]; push_cast; field_simp [hHk_pos.ne']
        _ ≤ 3 / (2 * 1 * (Cm * Real.log (Hseq k : ℝ))) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le
        _ = (c_ent / 8) / Real.log (Hseq k : ℝ) := by
            dsimp only [Cm]; field_simp [hc_ent.ne', hlogHk_pos.ne']; ring
    have hη_div : ηk k / (Bseq k : ℝ) ≤ (c_ent / 8) / Real.log (Hseq k : ℝ) :=
      div_le_self (hηk_pos k).le (by exact_mod_cast hBk1)
    change entropyRate (logProbMeasure x) Xproc (Bseq (k + 1)) ≤
      entropyRate (logProbMeasure x) Xproc (Bseq k) -
        (mutualInfoRV (fun n (i : Fin (Bseq k)) ↦ q (n + i.1)) (Wseq k) (logProbMeasure x)).toReal /
          (Bseq k : ℝ) +
        shannonEntropyRVReal (Wseq k) (logProbMeasure x) / (Bseq (k + 1) : ℝ) +
        ηk k / (Bseq k : ℝ) at hdec
    have hqtr : (c_ent / 8) / Real.log (Hseq k : ℝ) + (c_ent / 8) / Real.log (Hseq k : ℝ) =
        (c_ent / 4) / Real.log (Hseq k : ℝ) := by ring
    dsimp only [Useq, Δent]; linarith
  have hsum_D : ∑ k ∈ Finset.range M, Dseq k ≤ K₀ := by
    have hdisj : (Finset.range M : Set ℕ).PairwiseDisjoint Pseq := fun k₁ _ k₂ _ hne ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro p hp1 hp2
      rcases mem_primesInRange.mp hp1 with ⟨_, h1l, h1u⟩
      rcases mem_primesInRange.mp hp2 with ⟨_, h2l, h2u⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 * (Hseq k₁ : ℝ) ≤ (Hseq k₂ : ℝ) := by
          exact_mod_cast (scaleTower_two_mul_le_succ H0 Cm k₁).trans (scaleTower_mono H0 Cm hlt)
        linarith
      · have : 2 * (Hseq k₂ : ℝ) ≤ (Hseq k₁ : ℝ) := by
          exact_mod_cast (scaleTower_two_mul_le_succ H0 Cm k₂).trans (scaleTower_mono H0 Cm hgt)
        linarith
    have hsub : (Finset.range M).biUnion Pseq ⊆ primesInRange 0 x := fun p hp ↦ by
      rcases Finset.mem_biUnion.mp hp with ⟨k, hk, hpP⟩
      rcases mem_primesInRange.mp hpP with ⟨hprime, _, hpu⟩
      have : (Hseq k : ℝ) ≤ (H_max : ℝ) := by
        exact_mod_cast scaleTower_mono H0 Cm (Finset.mem_range.mp hk).le
      exact mem_primesInRange.mpr ⟨hprime, Nat.cast_pos.mpr hprime.pos, by linarith⟩
    exact ((Finset.sum_biUnion hdisj).symm.le.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun p _ _ ↦ div_nonneg (sub_nonneg.mpr (hb p)) (Nat.cast_nonneg p))).trans hamp_sum
  have hgood_k : ∃ k < M,
      Useq k ≤ c_ent / Real.log (Hseq k : ℝ) ∧ Dseq k ≤ c_amp / Real.log (Hseq k : ℝ) := by
    by_contra hbad; push Not at hbad
    have hpt : ∀ k ∈ Finset.range M,
        1 / Real.log (Hseq k : ℝ) < (1 / c_ent) * Useq k + (1 / c_amp) * Dseq k := fun k hk ↦ by
      have hkM : k < M := Finset.mem_range.mp hk
      have hU_nn : 0 ≤ Useq k :=
        (div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)).trans (hMI_le_U k hkM)
      have hD_nn : 0 ≤ Dseq k :=
        Finset.sum_nonneg fun p _ ↦ div_nonneg (sub_nonneg.mpr (hb p)) (Nat.cast_nonneg p)
      by_cases hU : Useq k ≤ c_ent / Real.log (Hseq k : ℝ)
      · have h1 : 1 / Real.log (Hseq k : ℝ) < (1 / c_amp) * Dseq k :=
          (by field_simp [hc_amp.ne'] :
            1 / Real.log (Hseq k : ℝ) = (1 / c_amp) * (c_amp / Real.log (Hseq k : ℝ))).trans_lt
            (mul_lt_mul_of_pos_left (hbad k hkM hU) (by positivity))
        linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / c_ent) hU_nn]
      · have h1 : 1 / Real.log (Hseq k : ℝ) < (1 / c_ent) * Useq k :=
          (by field_simp [hc_ent.ne'] :
            1 / Real.log (Hseq k : ℝ) = (1 / c_ent) * (c_ent / Real.log (Hseq k : ℝ))).trans_lt
            (mul_lt_mul_of_pos_left (not_le.mp hU) (by positivity))
        linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / c_amp) hD_nn]
    have hsum_lt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hpt
    have htele : ∑ k ∈ Finset.range M, Δent k ≤ Real.log (Fintype.card A : ℝ) := by
      have h1 := Finset.sum_range_sub' (fun k ↦ entropyRate (logProbMeasure x) Xproc (Bseq k)) M
      have hB0 : 1 ≤ Bseq 0 := by dsimp only [Bseq, Hseq, scaleTower]; nlinarith
      linarith [entropyRate_le_log_card (P := logProbMeasure x) Xproc
          (fun _ ↦ Measurable.of_discrete) hB0,
        entropyRate_nonneg (P := logProbMeasure x) Xproc (fun _ ↦ Measurable.of_discrete) (Bseq M)]
    have hsum_U : ∑ k ∈ Finset.range M, Useq k ≤
        Real.log (Fintype.card A : ℝ) +
          (c_ent / 4) * ∑ k ∈ Finset.range M, 1 / Real.log (Hseq k : ℝ) := by
      dsimp only [Useq]; rw [Finset.sum_add_distrib]
      have : ∑ k ∈ Finset.range M, (c_ent / 4) / Real.log (Hseq k : ℝ) =
          (c_ent / 4) * ∑ k ∈ Finset.range M, 1 / Real.log (Hseq k : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    have hsum_rhs : ∑ k ∈ Finset.range M, ((1 / c_ent) * Useq k + (1 / c_amp) * Dseq k) ≤
        (1 / c_ent) * Real.log (Fintype.card A : ℝ) +
          (1 / 4 : ℝ) * (∑ k ∈ Finset.range M, 1 / Real.log (Hseq k : ℝ)) +
          (1 / c_amp) * K₀ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h1 : (1 / c_ent) * ∑ k ∈ Finset.range M, Useq k ≤
          (1 / c_ent) * Real.log (Fintype.card A : ℝ) +
            (1 / 4 : ℝ) * ∑ k ∈ Finset.range M, 1 / Real.log (Hseq k : ℝ) :=
        (mul_le_mul_of_nonneg_left hsum_U (by positivity)).trans_eq (by
          field_simp [hc_ent.ne'])
      linarith [mul_le_mul_of_nonneg_left hsum_D (by positivity : (0 : ℝ) ≤ 1 / c_amp)]
    linarith
  obtain ⟨k, hkM, hUk, hDk⟩ := hgood_k
  have hHk_max : Hseq k ≤ H_max := scaleTower_mono H0 Cm hkM.le
  have hHk4 : 4 ≤ Hseq k := hH0_4.trans (scaleTower_ge_base H0 Cm k)
  have hHk_pos : (0 : ℝ) < (Hseq k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogHk_pos : 0 < Real.log (Hseq k : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Hseq k))
  obtain ⟨hPk_ne, hPk_card, _⟩ := hpnt (Hseq k) (hH0_pnt.trans (scaleTower_ge_base H0 Cm k))
  have hPk_card_pos : (0 : ℝ) < ((Pseq k).card : ℝ) := Nat.cast_pos.mpr hPk_ne.card_pos
  refine ⟨Hseq k, Finset.mem_Icc.mpr ⟨hH0_min.trans (scaleTower_ge_base H0 Cm k), hHk_max⟩,
    hPk_ne, fun hdyad ↦ ?_⟩
  have hred := norm_logCorrelationSum_le_avg_primeShift_of_multiplicative (h := h) hf_mult hb q v
    hv hδ_f (by omega : 2 ≤ Hseq k) hPk_ne hx1
  have hT_dyad : ∫ n, ‖(1 / ((Pseq k).card : ℂ)) *
        ∑ p ∈ Pseq k, starRingEnd ℂ (f (n + p * h))‖ ∂(logProbMeasure x) ≤ (9 / 32 : ℝ) * ε :=
    integral_logProbMeasure_le_of_dyadic_l2 hε hx_exp (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      have hsum1 : ‖∑ p ∈ Pseq k, starRingEnd ℂ (f (n + p * h))‖ ≤ ((Pseq k).card : ℝ) := by
        calc ‖∑ p ∈ Pseq k, starRingEnd ℂ (f (n + p * h))‖
            ≤ ∑ _p ∈ Pseq k, (1 : ℝ) := (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun p _ ↦ by rw [Complex.norm_conj]; exact hb _)
          _ = ((Pseq k).card : ℝ) := by simp
      exact (mul_le_mul_of_nonneg_left hsum1 (by positivity)).trans_eq
        (by field_simp [hPk_card_pos.ne'])) hdyad
  have hT_amp : (2 / ((Pseq k).card : ℝ)) * ∑ p ∈ Pseq k, (1 - ‖f p‖) ≤ ε / 8 := by
    have hsum1 : ∑ p ∈ Pseq k, (1 - ‖f p‖) ≤ 2 * (Hseq k : ℝ) * Dseq k := by
      dsimp only [Dseq]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      rcases mem_primesInRange.mp hp with ⟨hprime, _, hp2H⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hprime.pos
      have h1f : 0 ≤ 1 - ‖f p‖ := sub_nonneg.mpr (hb p)
      exact (by field_simp [hp_pos.ne'] : 1 - ‖f p‖ = (p : ℝ) * ((1 - ‖f p‖) / (p : ℝ))).trans_le
        (mul_le_mul_of_nonneg_right hp2H (by positivity))
    have h2 : 2 * (Hseq k : ℝ) * Dseq k ≤ (ε / 16) * ((Pseq k).card : ℝ) :=
      ((mul_le_mul_of_nonneg_left hDk (by positivity)).trans_eq (by dsimp only [c_amp]; ring)).trans
        (mul_le_mul_of_nonneg_left hPk_card (by positivity))
    exact (mul_le_mul_of_nonneg_left (hsum1.trans h2) (by positivity)).trans_eq
      (by field_simp [hPk_card_pos.ne']; ring)
  have hT_H : 4 / (Hseq k : ℝ) ≤ ε / 16 := by
    have h1 : 64 / ε ≤ (Hseq k : ℝ) :=
      hH0_eps.trans (by exact_mod_cast scaleTower_ge_base H0 Cm k)
    rw [div_le_iff₀ hHk_pos]; linarith only [(div_le_iff₀ hε).mp h1]
  have hT_mi : (1 / ((Pseq k).card : ℝ)) * ∑ p ∈ Pseq k,
      Real.sqrt (2 * (mutualInfoRV (fun n (i : Fin (Bseq k)) ↦ q (n + i.1))
        (modResidue p) (logProbMeasure x)).toReal) ≤ ε / 8 := by
    have hsubadd := sum_toReal_mutualInfoRV_le_add_multiInfo (P := logProbMeasure x)
      (Z := fun n (i : Fin (Bseq k)) ↦ q (n + i.1))
      (W := fun i n ↦ modResidue (pIdx k i) n) Measurable.of_discrete
      (fun _ ↦ Measurable.of_discrete)
    have hMI_joint : (mutualInfoRV (fun n (i : Fin (Bseq k)) ↦ q (n + i.1)) (Wseq k)
        (logProbMeasure x)).toReal ≤ (ε ^ 2 / 256) * ((Pseq k).card : ℝ) := by
      have hBk_pos : (0 : ℝ) < (Bseq k : ℝ) := by dsimp only [Bseq]; positivity
      have h2 := (div_le_iff₀ hBk_pos).mp ((hMI_le_U k hkM).trans hUk)
      exact (h2.trans_eq (by
        dsimp only [c_ent, Bseq]; push_cast
        have hh1 : ((h : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hh1, hlogHk_pos.ne']; ring)).trans
        (mul_le_mul_of_nonneg_left hPk_card (by positivity))
    have hMI_tot : (multiInfo ((logProbMeasure x).map (Wseq k))).toReal ≤
        (ε ^ 2 / 256) * ((Pseq k).card : ℝ) :=
      (hXmi_spec k x (hXmi_le k hkM)).trans
        (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr hPk_ne.card_pos))
    have hsum_I : ∑ p ∈ Pseq k, (mutualInfoRV (fun n (i : Fin (Bseq k)) ↦ q (n + i.1))
        (modResidue p) (logProbMeasure x)).toReal ≤ (ε ^ 2 / 128) * ((Pseq k).card : ℝ) := by
      have hrew : ∑ p ∈ Pseq k, (mutualInfoRV (fun n (i : Fin (Bseq k)) ↦ q (n + i.1))
          (modResidue p) (logProbMeasure x)).toReal =
          ∑ i : Fin (Pseq k).card, (mutualInfoRV (fun n (i : Fin (Bseq k)) ↦ q (n + i.1))
            (modResidue (pIdx k i)) (logProbMeasure x)).toReal := by
        rw [← Finset.sum_coe_sort (Pseq k), ← (eP k).sum_comp]
      rw [hrew]; linarith only [hsubadd, hMI_joint, hMI_tot]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Pseq k) (fun _ ↦ (1 : ℝ))
      (fun p ↦ Real.sqrt (2 * (mutualInfoRV (fun n (i : Fin (Bseq k)) ↦ q (n + i.1))
        (modResidue p) (logProbMeasure x)).toReal))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsq_sum : ∑ p ∈ Pseq k, Real.sqrt (2 * (mutualInfoRV
        (fun n (i : Fin (Bseq k)) ↦ q (n + i.1)) (modResidue p) (logProbMeasure x)).toReal) ^ 2 =
        2 * ∑ p ∈ Pseq k, (mutualInfoRV (fun n (i : Fin (Bseq k)) ↦ q (n + i.1))
          (modResidue p) (logProbMeasure x)).toReal := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦
        Real.sq_sqrt (mul_nonneg zero_le_two ENNReal.toReal_nonneg)
    rw [hsq_sum] at hcs
    have hsq_le : (∑ p ∈ Pseq k, Real.sqrt (2 * (mutualInfoRV
        (fun n (i : Fin (Bseq k)) ↦ q (n + i.1)) (modResidue p) (logProbMeasure x)).toReal)) ^ 2 ≤
        ((ε / 8) * ((Pseq k).card : ℝ)) ^ 2 :=
      (hcs.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_I zero_le_two)
        hPk_card_pos.le)).trans_eq (by ring)
    have hsum_sqrt : ∑ p ∈ Pseq k, Real.sqrt (2 * (mutualInfoRV
        (fun n (i : Fin (Bseq k)) ↦ q (n + i.1)) (modResidue p) (logProbMeasure x)).toReal) ≤
        (ε / 8) * ((Pseq k).card : ℝ) :=
      (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (by positivity)).mp hsq_le
    exact (mul_le_mul_of_nonneg_left hsum_sqrt (by positivity)).trans_eq
      (by field_simp [hPk_card_pos.ne'])
  have hT_err : ((4 * (Hseq k : ℝ) + 3) * (Real.log (2 * (Hseq k : ℝ)) + 1) + 4) /
      logHarmonicSum x ≤ ε / 16 := by
    have hL_pos : 0 < logHarmonicSum x := logHarmonicSum_pos hx1
    have hlogx_err : 16 * err_num / ε ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx_err; rwa [Real.log_exp] at this
    have hnum_le : ((4 * (Hseq k : ℝ) + 3) * (Real.log (2 * (Hseq k : ℝ)) + 1) + 4) ≤ err_num := by
      dsimp only [err_num]
      have hleR : (Hseq k : ℝ) ≤ (H_max : ℝ) := by exact_mod_cast hHk_max
      have hlog_nn : 0 ≤ Real.log (2 * (Hseq k : ℝ)) + 1 := by
        have h1le : (1 : ℝ) ≤ 2 * (Hseq k : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * Hseq k)
        linarith only [Real.log_nonneg h1le]
      have hlog_le : Real.log (2 * (Hseq k : ℝ)) ≤ Real.log (2 * (H_max : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith only [hleR])
      have hmul := mul_le_mul (by linarith only [hleR] : 4 * (Hseq k : ℝ) + 3 ≤ 4 * (H_max : ℝ) + 3)
        (by linarith only [hlog_le] :
          Real.log (2 * (Hseq k : ℝ)) + 1 ≤ Real.log (2 * (H_max : ℝ)) + 1)
        hlog_nn (by positivity)
      linarith only [hmul]
    have h1 : err_num ≤ (ε / 16) * Real.log x := by
      have h16 := (div_le_iff₀ hε).mp hlogx_err; linarith only [h16]
    have h2 : (ε / 16) * Real.log x ≤ (ε / 16) * logHarmonicSum x :=
      mul_le_mul_of_nonneg_left (log_le_logHarmonicSum (by linarith only [hx1])) (by positivity)
    rw [div_le_iff₀ hL_pos]; linarith only [hnum_le, h1, h2]
  have hnorm_div : ‖logCorrelationSum f h x / (logHarmonicSum x : ℂ)‖ ≤ (7 / 8 : ℝ) * ε := by
    have h4δ : 4 * δ = ε / 16 := by dsimp only [δ]; ring
    dsimp only at hred
    change ‖logCorrelationSum f h x / (logHarmonicSum x : ℂ)‖ ≤
      (∫ n, ‖(1 / ((Pseq k).card : ℂ)) *
        ∑ p ∈ Pseq k, starRingEnd ℂ (f (n + p * h))‖ ∂(logProbMeasure x)) +
      4 * δ + (2 / ((Pseq k).card : ℝ)) * ∑ p ∈ Pseq k, (1 - ‖f p‖) + 4 / (Hseq k : ℝ) +
      (1 / ((Pseq k).card : ℝ)) * ∑ p ∈ Pseq k, Real.sqrt (2 * (mutualInfoRV
        (fun n (i : Fin (Bseq k)) ↦ q (n + i.1)) (modResidue p) (logProbMeasure x)).toReal) +
      ((4 * (Hseq k : ℝ) + 3) * (Real.log (2 * (Hseq k : ℝ)) + 1) + 4) / logHarmonicSum x at hred
    linarith only [hred, hT_dyad, hT_amp, hT_H, hT_mi, hT_err, h4δ, hε]
  have hL_pos : 0 < logHarmonicSum x := logHarmonicSum_pos hx1
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL_pos,
    div_le_iff₀ hL_pos] at hnorm_div
  have hlogx16 : 16 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx_exp; rw [Real.log_exp] at this
    exact (le_max_left _ _).trans this
  have hL_le : logHarmonicSum x ≤ (17 / 16 : ℝ) * Real.log x := by
    linarith only [logHarmonicSum_le_one_add_log hx1, hlogx16]
  calc ‖logCorrelationSum f h x‖
      ≤ (7 / 8 : ℝ) * ε * logHarmonicSum x := hnorm_div
    _ ≤ (7 / 8 : ℝ) * ε * ((17 / 16 : ℝ) * Real.log x) :=
        mul_le_mul_of_nonneg_left hL_le (by positivity)
    _ ≤ ε * Real.log x := by
        have hpos : 0 ≤ ε * Real.log x :=
          mul_nonneg hε.le (by linarith only [hlogx16])
        linarith only [hpos]

end MainTheorem

end PaperLib.Pretentious
