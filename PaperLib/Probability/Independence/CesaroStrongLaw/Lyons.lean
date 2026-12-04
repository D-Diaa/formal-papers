module

public import PaperLib.Probability.Independence.CesaroStrongLaw.Summation
public import Mathlib.Data.Nat.Dist

import PaperLib.Probability.Independence.CesaroStrongLaw.BlockAveraging
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Lyons's Strong Law of Large Numbers for Weakly Correlated Random Variables

Lyons's second-moment strong law of large numbers for uniformly bounded, weakly correlated random
variables on finite measure spaces, deduced from the $L^2$ Davenport–Erdős–LeVeque block-averaging
strong law (`PaperLib.ProbabilityTheory.ae_tendsto_cesaroMean_zero_of_summable_integral_sq_div`),
together with direct 1-indexed and 0-indexed finite-sum forms and concrete positive and negative
witnesses on `Bool`.

## Main declarations

* `PaperLib.ProbabilityTheory.ae_tendsto_cesaroMean_zero_of_integral_mul_le`: Lyons's strong law
  of large numbers for 1-indexed Cesàro means `cesaroMean` under
  $\sum_{d=1}^\infty \Phi(d)/d < \infty$.
* `PaperLib.ProbabilityTheory.ae_tendsto_inv_mul_sum_Icc_zero_of_integral_mul_le`,
  `PaperLib.ProbabilityTheory.ae_tendsto_div_sum_Icc_zero_of_integral_mul_le`: explicit 1-indexed
  partial-sum forms over `Finset.Icc 1 N`.
* `PaperLib.ProbabilityTheory.ae_tendsto_div_sum_range_zero_of_integral_mul_le`,
  `PaperLib.ProbabilityTheory.ae_tendsto_inv_mul_sum_range_zero_of_integral_mul_le`: 0-indexed
  partial-sum forms over `Finset.range N`.
* `PaperLib.ProbabilityTheory.exists_lyons_nonvacuity_witness`: positive non-vacuity witness on
  `Bool` with uniform probability measure satisfying all hypotheses of Lyons's strong law.
* `PaperLib.ProbabilityTheory.exists_lyons_harmonic_counterexample`: divergence counterexample on
  `Bool` with uniform probability measure showing that the harmonic summability hypothesis
  $\sum_{d=1}^\infty \Phi(d)/d < \infty$ cannot be omitted.
-/

public section

open Filter Finset MeasureTheory
open scoped Topology ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Algebraic double-sum and harmonic telescoping helpers -/

private lemma sq_sum_Icc_eq (y : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, y k) ^ 2 =
      ∑ k ∈ Finset.Icc 1 N, (y k) ^ 2 +
        2 * ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Ico 1 n, y m * y n := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hcross : (∑ k ∈ Finset.Icc 1 N, y k) * y (N + 1) =
        ∑ m ∈ Finset.Ico 1 (N + 1), y m * y (N + 1) := by
      have hs : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hs, Finset.sum_mul]
    calc (∑ k ∈ Finset.Icc 1 (N + 1), y k) ^ 2
        = ((∑ k ∈ Finset.Icc 1 N, y k) + y (N + 1)) ^ 2 := by
            rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N)]
      _ = (∑ k ∈ Finset.Icc 1 N, y k) ^ 2 + (y (N + 1)) ^ 2 +
            2 * ((∑ k ∈ Finset.Icc 1 N, y k) * y (N + 1)) := by ring
      _ = (∑ k ∈ Finset.Icc 1 N, (y k) ^ 2 +
            2 * ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Ico 1 n, y m * y n) + (y (N + 1)) ^ 2 +
            2 * ∑ m ∈ Finset.Ico 1 (N + 1), y m * y (N + 1) := by rw [ih, hcross]
      _ = ∑ k ∈ Finset.Icc 1 (N + 1), (y k) ^ 2 +
            2 * ∑ n ∈ Finset.Icc 1 (N + 1), ∑ m ∈ Finset.Ico 1 n, y m * y n := by
            rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N),
              Finset.sum_Icc_succ_top (Nat.le_add_left 1 N)]
            ring

private lemma sum_Icc_sum_Ico_sub_eq (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Ico 1 n, f (n - m) =
      ∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ) * f d := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), ih]
    have hrefl : ∑ m ∈ Finset.Ico 1 (N + 1), f (N + 1 - m) =
        ∑ d ∈ Finset.Ico 1 (N + 1), f d := by
      refine Finset.sum_bij (fun m _ ↦ N + 1 - m)
        (fun m hm ↦ Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hm).2; omega,
          by have := (Finset.mem_Ico.mp hm).1; omega⟩)
        (fun m₁ hm₁ m₂ hm₂ h ↦ by
          have h1 := Finset.mem_Ico.mp hm₁
          have h2 := Finset.mem_Ico.mp hm₂
          omega)
        (fun d hd ↦ ⟨N + 1 - d,
          Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hd).2; omega,
            by have := (Finset.mem_Ico.mp hd).1; omega⟩,
          by have := (Finset.mem_Ico.mp hd).2; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hrefl]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [Finset.sum_Ico_succ_top hN, Finset.sum_Ico_succ_top hN]
      rw [show N + 1 - N = 1 by omega, Nat.cast_one, one_mul]
      have hterm : ∑ d ∈ Finset.Ico 1 N, ((N + 1 - d : ℕ) : ℝ) * f d =
          ∑ d ∈ Finset.Ico 1 N, (((N - d : ℕ) : ℝ) * f d + f d) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hdN : d < N := (Finset.mem_Ico.mp hd).2
        rw [show N + 1 - d = (N - d) + 1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      rw [hterm, Finset.sum_add_distrib]
      ring

private lemma sum_Ico_succ_inv_sq_le {d K : ℕ} (hd : 1 ≤ d) (hdK : d ≤ K) :
    ∑ k ∈ Finset.Ico d K, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (d : ℝ)⁻¹ - (K : ℝ)⁻¹ := by
  induction K with
  | zero => omega
  | succ K ih =>
    rcases eq_or_lt_of_le hdK with rfl | hlt
    · simp
    · have hle : d ≤ K := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_Ico_succ_top hle]
      have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
      have hK1pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      have hstep : (((K + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (K : ℝ)⁻¹ - ((K + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast
        have hprod : (K : ℝ) * ((K : ℝ) + 1) ≤ ((K : ℝ) + 1) ^ 2 := by nlinarith
        have hinv : (((K : ℝ) + 1) ^ 2)⁻¹ ≤ ((K : ℝ) * ((K : ℝ) + 1))⁻¹ :=
          inv_anti₀ (mul_pos hKpos hK1pos) hprod
        have hpart : ((K : ℝ) * ((K : ℝ) + 1))⁻¹ = (K : ℝ)⁻¹ - ((K : ℝ) + 1)⁻¹ := by
          field_simp [hKpos.ne', hK1pos.ne']; ring
        linarith
      linarith [ih hle]

private lemma sum_Ico_inv_sq_le {d M : ℕ} (hd : 1 ≤ d) (hdM : d < M) :
    ∑ N ∈ Finset.Ico (d + 1) M, ((N : ℝ) ^ 2)⁻¹ ≤ (d : ℝ)⁻¹ := by
  have hshift : ∑ N ∈ Finset.Ico (d + 1) M, ((N : ℝ) ^ 2)⁻¹ =
      ∑ k ∈ Finset.Ico d (M - 1), (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    refine Finset.sum_bij (fun N _ ↦ N - 1)
      (fun N hN ↦ Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hN).1; omega,
        by have := (Finset.mem_Ico.mp hN).2; omega⟩)
      (fun N₁ hN₁ N₂ hN₂ h ↦ by
        have h1 := (Finset.mem_Ico.mp hN₁).1
        have h2 := (Finset.mem_Ico.mp hN₂).1
        omega)
      (fun k hk ↦ ⟨k + 1,
        Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hk).1; omega,
          by have := (Finset.mem_Ico.mp hk).2; omega⟩,
        by omega⟩)
      (fun N hN ↦ by
        have h1 := (Finset.mem_Ico.mp hN).1
        rw [show N - 1 + 1 = N by omega])
  rw [hshift]
  have hle : d ≤ M - 1 := by omega
  have hnn : (0 : ℝ) ≤ ((M - 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  linarith [sum_Ico_succ_inv_sq_le hd hle]

private lemma summable_sum_Ico_div_sq {Φ : ℕ → ℝ} (hΦ_nonneg : ∀ d, 0 ≤ Φ d)
    (hΦ_sum : Summable (fun d : ℕ ↦ Φ d / (d : ℝ))) :
    Summable (fun N : ℕ ↦ (∑ d ∈ Finset.Ico 1 N, Φ d) / (N : ℝ) ^ 2) := by
  have hu_nn : ∀ N : ℕ, 0 ≤ (∑ d ∈ Finset.Ico 1 N, Φ d) / (N : ℝ) ^ 2 := fun N ↦
    div_nonneg (Finset.sum_nonneg fun d _ ↦ hΦ_nonneg d) (sq_nonneg _)
  have hΦ_div_nn : ∀ d : ℕ, 0 ≤ Φ d / (d : ℝ) := fun d ↦
    div_nonneg (hΦ_nonneg d) (Nat.cast_nonneg d)
  refine summable_of_sum_range_le (c := ∑' d : ℕ, Φ d / (d : ℝ)) hu_nn fun M ↦ ?_
  have h1 : ∑ N ∈ Finset.range M, (∑ d ∈ Finset.Ico 1 N, Φ d) / (N : ℝ) ^ 2 =
      ∑ N ∈ Finset.range M, ∑ d ∈ Finset.Ico 1 M,
        if d < N then Φ d * ((N : ℝ) ^ 2)⁻¹ else 0 := by
    refine Finset.sum_congr rfl fun N hN ↦ ?_
    have hNM : N < M := Finset.mem_range.mp hN
    rw [Finset.sum_div]
    have hsub : Finset.Ico 1 N = (Finset.Ico 1 M).filter (fun d ↦ d < N) := by
      ext d; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> simp [div_eq_mul_inv]
  rw [h1, Finset.sum_comm]
  have h2 : ∑ d ∈ Finset.Ico 1 M, ∑ N ∈ Finset.range M,
        (if d < N then Φ d * ((N : ℝ) ^ 2)⁻¹ else 0) ≤
      ∑ d ∈ Finset.Ico 1 M, Φ d / (d : ℝ) := by
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd_mem := Finset.mem_Ico.mp hd
    have hfilt : (Finset.range M).filter (fun N ↦ d < N) = Finset.Ico (d + 1) M := by
      ext N; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    have hinner : ∑ N ∈ Finset.range M, (if d < N then Φ d * ((N : ℝ) ^ 2)⁻¹ else 0) =
        Φ d * ∑ N ∈ Finset.Ico (d + 1) M, ((N : ℝ) ^ 2)⁻¹ := by
      rw [← Finset.sum_filter, hfilt, ← Finset.mul_sum]
    rw [hinner, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (sum_Ico_inv_sq_le hd_mem.1 hd_mem.2) (hΦ_nonneg d)
  exact h2.trans (hΦ_sum.sum_le_tsum _ fun d _ ↦ hΦ_div_nn d)

/-! ### 2. Lyons's strong law of large numbers -/

/-- **Lyons's strong law of large numbers for weakly correlated random variables** (1988):
on any finite measure space, if $(Y_n)_{n \ge 1}$ are `AEStronglyMeasurable` with $|Y_n| \le 1$ a.e.
and $\int Y_m Y_n \, d\mu \le \Phi(|m - n|)$ for a nonnegative sequence $\Phi$ satisfying
$\sum_{d=1}^\infty \Phi(d)/d < \infty$, then $\mathrm{cesaroMean}(Y(\omega), N) \to 0$ almost
everywhere. -/
theorem ae_tendsto_cesaroMean_zero_of_integral_mul_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : ℕ → Ω → ℝ} {Φ : ℕ → ℝ}
    (hY_meas : ∀ n, 1 ≤ n → AEStronglyMeasurable (Y n) μ)
    (hY_bound : ∀ n, 1 ≤ n → ∀ᵐ ω ∂μ, |Y n ω| ≤ 1)
    (hΦ_nonneg : ∀ d, 0 ≤ Φ d)
    (hΦ_sum : Summable (fun d : ℕ ↦ Φ d / (d : ℝ)))
    (hY_corr : ∀ m n, 1 ≤ m → 1 ≤ n →
      ∫ ω, Y m ω * Y n ω ∂μ ≤ Φ (Nat.dist m n)) :
    ∀ᵐ ω ∂μ, Tendsto (fun N ↦ cesaroMean (fun n ↦ Y n ω) N) atTop (𝓝 0) := by
  have hY_norm : ∀ n, 1 ≤ n → ∀ᵐ ω ∂μ, ‖Y n ω‖ ≤ 1 := fun n hn ↦ by
    simpa only [Real.norm_eq_abs] using hY_bound n hn
  have hY_sq_int : ∀ k, 1 ≤ k → Integrable (fun ω ↦ (Y k ω) ^ 2) μ := fun k hk ↦ by
    refine Integrable.of_bound ((hY_meas k hk).pow 2) 1 ?_
    filter_upwards [hY_bound k hk] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [abs_nonneg (Y k ω), sq_abs (Y k ω)]
  have hY_sq_le : ∀ k, 1 ≤ k → ∫ ω, (Y k ω) ^ 2 ∂μ ≤ μ.real Set.univ := fun k hk ↦ by
    have hle : (fun ω ↦ (Y k ω) ^ 2) ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hY_bound k hk] with ω hω
      nlinarith [abs_nonneg (Y k ω), sq_abs (Y k ω)]
    calc ∫ ω, (Y k ω) ^ 2 ∂μ
        ≤ ∫ _ : Ω, (1 : ℝ) ∂μ := integral_mono_ae (hY_sq_int k hk) (integrable_const 1) hle
      _ = μ.real Set.univ := by simp
  have hY_mul_int : ∀ m n, 1 ≤ m → 1 ≤ n → Integrable (fun ω ↦ Y m ω * Y n ω) μ :=
    fun m n hm hn ↦ by
      refine Integrable.of_bound ((hY_meas m hm).mul (hY_meas n hn)) 1 ?_
      filter_upwards [hY_bound m hm, hY_bound n hn] with ω hmω hnω
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [abs_nonneg (Y m ω), abs_nonneg (Y n ω)]
  have hmom_le : ∀ N : ℕ,
      (∫ ω, ‖cesaroMean (fun n ↦ Y n ω) N‖ ^ 2 ∂μ) / (N : ℝ) ≤
        μ.real Set.univ / (N : ℝ) ^ 2 +
          2 * ((∑ d ∈ Finset.Ico 1 N, Φ d) / (N : ℝ) ^ 2) := fun N ↦ by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hdiag_int : Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 N, (Y k ω) ^ 2) μ :=
        integrable_finsetSum _ fun k hk ↦ hY_sq_int k (Finset.mem_Icc.mp hk).1
      have hoff_int : Integrable
          (fun ω ↦ ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Ico 1 n, Y m ω * Y n ω) μ :=
        integrable_finsetSum _ fun n hn ↦ integrable_finsetSum _ fun m hm ↦
          hY_mul_int m n (Finset.mem_Ico.mp hm).1 (Finset.mem_Icc.mp hn).1
      have hces_eq : (fun ω ↦ ‖cesaroMean (fun n ↦ Y n ω) N‖ ^ 2) =
          fun ω ↦ ((N : ℝ) ^ 2)⁻¹ *
            ((∑ k ∈ Finset.Icc 1 N, (Y k ω) ^ 2) +
              2 * ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Ico 1 n, Y m ω * Y n ω) := by
        ext ω
        rw [Real.norm_eq_abs, sq_abs, cesaroMean_real_eq, mul_pow, inv_pow,
          sq_sum_Icc_eq (fun k ↦ Y k ω) N]
      have hint_eq : ∫ ω, ‖cesaroMean (fun n ↦ Y n ω) N‖ ^ 2 ∂μ =
          ((N : ℝ) ^ 2)⁻¹ *
            ((∑ k ∈ Finset.Icc 1 N, ∫ ω, (Y k ω) ^ 2 ∂μ) +
              2 * ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Ico 1 n,
                ∫ ω, Y m ω * Y n ω ∂μ) := by
        rw [hces_eq, integral_const_mul, integral_add hdiag_int (hoff_int.const_mul 2),
          integral_const_mul, integral_finsetSum _ fun k hk ↦ hY_sq_int k (Finset.mem_Icc.mp hk).1]
        congr 3
        rw [integral_finsetSum _ fun n hn ↦ integrable_finsetSum _ fun m hm ↦
          hY_mul_int m n (Finset.mem_Ico.mp hm).1 (Finset.mem_Icc.mp hn).1]
        exact Finset.sum_congr rfl fun n hn ↦ integral_finsetSum _ fun m hm ↦
          hY_mul_int m n (Finset.mem_Ico.mp hm).1 (Finset.mem_Icc.mp hn).1
      have hdiag_le : ∑ k ∈ Finset.Icc 1 N, ∫ ω, (Y k ω) ^ 2 ∂μ ≤
          (N : ℝ) * μ.real Set.univ := by
        calc ∑ k ∈ Finset.Icc 1 N, ∫ ω, (Y k ω) ^ 2 ∂μ
            ≤ ∑ _k ∈ Finset.Icc 1 N, μ.real Set.univ :=
              Finset.sum_le_sum fun k hk ↦ hY_sq_le k (Finset.mem_Icc.mp hk).1
          _ = (N : ℝ) * μ.real Set.univ := by simp [Nat.card_Icc]
      have hoff_le : ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Ico 1 n, ∫ ω, Y m ω * Y n ω ∂μ ≤
          (N : ℝ) * ∑ d ∈ Finset.Ico 1 N, Φ d := by
        calc ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Ico 1 n, ∫ ω, Y m ω * Y n ω ∂μ
            ≤ ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Ico 1 n, Φ (n - m) := by
              refine Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun m hm ↦ ?_
              have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
              have hmn : m < n := (Finset.mem_Ico.mp hm).2
              have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
              have hdist : Nat.dist m n = n - m := Nat.dist_eq_sub_of_le hmn.le
              exact hdist ▸ hY_corr m n hm1 hn1
          _ = ∑ d ∈ Finset.Ico 1 N, ((N - d : ℕ) : ℝ) * Φ d :=
              sum_Icc_sum_Ico_sub_eq Φ N
          _ ≤ ∑ d ∈ Finset.Ico 1 N, (N : ℝ) * Φ d := by
              refine Finset.sum_le_sum fun d _ ↦ ?_
              exact mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (Nat.sub_le N d)) (hΦ_nonneg d)
          _ = (N : ℝ) * ∑ d ∈ Finset.Ico 1 N, Φ d := (Finset.mul_sum ..).symm
      rw [hint_eq]
      calc (((N : ℝ) ^ 2)⁻¹ *
              ((∑ k ∈ Finset.Icc 1 N, ∫ ω, (Y k ω) ^ 2 ∂μ) +
                2 * ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Ico 1 n,
                  ∫ ω, Y m ω * Y n ω ∂μ)) / (N : ℝ)
          ≤ (((N : ℝ) ^ 2)⁻¹ *
              ((N : ℝ) * μ.real Set.univ + 2 * ((N : ℝ) * ∑ d ∈ Finset.Ico 1 N, Φ d))) /
              (N : ℝ) := by
            refine div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (add_le_add hdiag_le (mul_le_mul_of_nonneg_left hoff_le
                zero_le_two)) (by positivity)) hNpos.le
        _ = μ.real Set.univ / (N : ℝ) ^ 2 +
              2 * ((∑ d ∈ Finset.Ico 1 N, Φ d) / (N : ℝ) ^ 2) := by
            field_simp [hNpos.ne']
  have hsum1 : Summable (fun N : ℕ ↦ μ.real Set.univ / (N : ℝ) ^ 2) := by
    have hbase : Summable (fun N : ℕ ↦ ((N : ℝ) ^ (2 : ℕ))⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    simpa only [div_eq_mul_inv] using hbase.mul_left (μ.real Set.univ)
  have hsum2 : Summable (fun N : ℕ ↦ (∑ d ∈ Finset.Ico 1 N, Φ d) / (N : ℝ) ^ 2) :=
    summable_sum_Ico_div_sq hΦ_nonneg hΦ_sum
  have hsum : Summable (fun N : ℕ ↦
      (∫ ω, ‖cesaroMean (fun n ↦ Y n ω) N‖ ^ 2 ∂μ) / (N : ℝ)) := by
    refine Summable.of_nonneg_of_le
      (fun N ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (Nat.cast_nonneg N))
      hmom_le (hsum1.add (hsum2.mul_left 2))
  exact ae_tendsto_cesaroMean_zero_of_summable_integral_sq_div hY_meas hY_norm hsum

/-- Direct `((N : ℝ)⁻¹) * ∑ k ∈ Finset.Icc 1 N, Y k ω` form of Lyons's strong law. -/
theorem ae_tendsto_inv_mul_sum_Icc_zero_of_integral_mul_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : ℕ → Ω → ℝ} {Φ : ℕ → ℝ}
    (hY_meas : ∀ n, 1 ≤ n → AEStronglyMeasurable (Y n) μ)
    (hY_bound : ∀ n, 1 ≤ n → ∀ᵐ ω ∂μ, |Y n ω| ≤ 1)
    (hΦ_nonneg : ∀ d, 0 ≤ Φ d)
    (hΦ_sum : Summable (fun d : ℕ ↦ Φ d / (d : ℝ)))
    (hY_corr : ∀ m n, 1 ≤ m → 1 ≤ n →
      ∫ ω, Y m ω * Y n ω ∂μ ≤ Φ (Nat.dist m n)) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹) * ∑ k ∈ Finset.Icc 1 N, Y k ω) atTop (𝓝 0) := by
  simpa only [cesaroMean_real_eq] using
    ae_tendsto_cesaroMean_zero_of_integral_mul_le hY_meas hY_bound hΦ_nonneg hΦ_sum hY_corr

/-- Direct `(∑ k ∈ Finset.Icc 1 N, Y k ω) / (N : ℝ)` form of Lyons's strong law. -/
theorem ae_tendsto_div_sum_Icc_zero_of_integral_mul_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : ℕ → Ω → ℝ} {Φ : ℕ → ℝ}
    (hY_meas : ∀ n, 1 ≤ n → AEStronglyMeasurable (Y n) μ)
    (hY_bound : ∀ n, 1 ≤ n → ∀ᵐ ω ∂μ, |Y n ω| ≤ 1)
    (hΦ_nonneg : ∀ d, 0 ≤ Φ d)
    (hΦ_sum : Summable (fun d : ℕ ↦ Φ d / (d : ℝ)))
    (hY_corr : ∀ m n, 1 ≤ m → 1 ≤ n →
      ∫ ω, Y m ω * Y n ω ∂μ ≤ Φ (Nat.dist m n)) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.Icc 1 N, Y k ω) / (N : ℝ)) atTop (𝓝 0) := by
  simpa only [div_eq_inv_mul] using
    ae_tendsto_inv_mul_sum_Icc_zero_of_integral_mul_le hY_meas hY_bound hΦ_nonneg hΦ_sum hY_corr

private lemma sum_Icc_shift_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, f (k - 1) = ∑ k ∈ Finset.range N, f k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), Finset.sum_range_succ, ih,
      Nat.add_sub_cancel]

/-- 0-indexed `(∑ k ∈ Finset.range N, Y k ω) / (N : ℝ)` form of Lyons's strong law. -/
theorem ae_tendsto_div_sum_range_zero_of_integral_mul_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : ℕ → Ω → ℝ} {Φ : ℕ → ℝ}
    (hY_meas : ∀ n, AEStronglyMeasurable (Y n) μ)
    (hY_bound : ∀ n, ∀ᵐ ω ∂μ, |Y n ω| ≤ 1)
    (hΦ_nonneg : ∀ d, 0 ≤ Φ d)
    (hΦ_sum : Summable (fun d : ℕ ↦ Φ d / (d : ℝ)))
    (hY_corr : ∀ m n, ∫ ω, Y m ω * Y n ω ∂μ ≤ Φ (Nat.dist m n)) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range N, Y k ω) / (N : ℝ)) atTop (𝓝 0) := by
  let Y' : ℕ → Ω → ℝ := fun n ω ↦ Y (n - 1) ω
  have hY'_meas : ∀ n, 1 ≤ n → AEStronglyMeasurable (Y' n) μ := fun n _ ↦ hY_meas (n - 1)
  have hY'_bound : ∀ n, 1 ≤ n → ∀ᵐ ω ∂μ, |Y' n ω| ≤ 1 := fun n _ ↦ hY_bound (n - 1)
  have hY'_corr : ∀ m n, 1 ≤ m → 1 ≤ n →
      ∫ ω, Y' m ω * Y' n ω ∂μ ≤ Φ (Nat.dist m n) := fun m n hm hn ↦ by
    have hdist : Nat.dist (m - 1) (n - 1) = Nat.dist m n := by
      simp only [Nat.dist]; omega
    exact hdist ▸ hY_corr (m - 1) (n - 1)
  have hres := ae_tendsto_div_sum_Icc_zero_of_integral_mul_le
    hY'_meas hY'_bound hΦ_nonneg hΦ_sum hY'_corr
  filter_upwards [hres] with ω hω
  refine hω.congr fun N ↦ ?_
  dsimp only [Y']
  rw [sum_Icc_shift_eq_sum_range (fun k ↦ Y k ω) N]

/-- 0-indexed `((N : ℝ)⁻¹) * ∑ k ∈ Finset.range N, Y k ω` form of Lyons's strong law. -/
theorem ae_tendsto_inv_mul_sum_range_zero_of_integral_mul_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : ℕ → Ω → ℝ} {Φ : ℕ → ℝ}
    (hY_meas : ∀ n, AEStronglyMeasurable (Y n) μ)
    (hY_bound : ∀ n, ∀ᵐ ω ∂μ, |Y n ω| ≤ 1)
    (hΦ_nonneg : ∀ d, 0 ≤ Φ d)
    (hΦ_sum : Summable (fun d : ℕ ↦ Φ d / (d : ℝ)))
    (hY_corr : ∀ m n, ∫ ω, Y m ω * Y n ω ∂μ ≤ Φ (Nat.dist m n)) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹) * ∑ k ∈ Finset.range N, Y k ω) atTop (𝓝 0) := by
  simpa only [div_eq_inv_mul] using
    ae_tendsto_div_sum_range_zero_of_integral_mul_le hY_meas hY_bound hΦ_nonneg hΦ_sum hY_corr

/-! ### 3. Non-vacuity witness and divergence counterexample on `Bool` -/

section Witnesses

private noncomputable def uniformBoolMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

private lemma isProbabilityMeasure_uniformBoolMeasure :
    IsProbabilityMeasure uniformBoolMeasure := by
  refine ⟨?_⟩
  simp only [uniformBoolMeasure, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul]
  rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- Non-vacuity witness on `Bool` with uniform probability measure: there exist a probability
measure `μ`, a uniformly bounded measurable sequence `Y` (realized by
`Y n b = (if b then 1 else -1) / n`), and a nonnegative decay bound `Φ` (realized by
`Φ d = 1 / (d + 1)`) satisfying all hypotheses of Lyons's strong law and whose Cesàro means
converge almost surely to `0`. -/
theorem exists_lyons_nonvacuity_witness :
    ∃ (μ : Measure Bool) (Y : ℕ → Bool → ℝ) (Φ : ℕ → ℝ), IsProbabilityMeasure μ ∧
      (∀ n, 1 ≤ n → AEStronglyMeasurable (Y n) μ) ∧
      (∀ n, 1 ≤ n → ∀ᵐ ω ∂μ, |Y n ω| ≤ 1) ∧
      (∀ d, 0 ≤ Φ d) ∧
      Summable (fun d : ℕ ↦ Φ d / (d : ℝ)) ∧
      (∀ m n, 1 ≤ m → 1 ≤ n → ∫ ω, Y m ω * Y n ω ∂μ ≤ Φ (Nat.dist m n)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun N ↦ cesaroMean (fun n ↦ Y n ω) N) atTop (𝓝 0)) := by
  have hprob : IsProbabilityMeasure uniformBoolMeasure := isProbabilityMeasure_uniformBoolMeasure
  let Y : ℕ → Bool → ℝ := fun n b ↦ (if b then (1 : ℝ) else -1) / (n : ℝ)
  let Φ : ℕ → ℝ := fun d ↦ 1 / ((d : ℝ) + 1)
  have hmeas : ∀ n, 1 ≤ n → AEStronglyMeasurable (Y n) uniformBoolMeasure :=
    fun _ _ ↦ Measurable.of_discrete.aestronglyMeasurable
  have hbnd : ∀ n, 1 ≤ n → ∀ᵐ ω ∂uniformBoolMeasure, |Y n ω| ≤ 1 := fun n hn ↦ by
    refine Filter.Eventually.of_forall fun b ↦ ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hsign : |if b then (1 : ℝ) else -1| = 1 := by cases b <;> norm_num
    dsimp only [Y]
    rw [abs_div, hsign, abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ hn1 (by positivity)
  have hΦ_nn : ∀ d, 0 ≤ Φ d := fun d ↦ by dsimp only [Φ]; positivity
  have hΦ_sum : Summable (fun d : ℕ ↦ Φ d / (d : ℝ)) := by
    have hdom : Summable (fun d : ℕ ↦ ((d : ℝ) ^ (2 : ℕ))⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    refine Summable.of_nonneg_of_le (fun d ↦ div_nonneg (hΦ_nn d) (Nat.cast_nonneg d))
      (fun d ↦ ?_) hdom
    dsimp only [Φ]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      have hsq : (d : ℝ) ^ (2 : ℕ) ≤ ((d : ℝ) + 1) * (d : ℝ) := by nlinarith
      rw [one_div, div_eq_mul_inv, ← mul_inv]
      exact inv_anti₀ (sq_pos_of_pos hdpos) hsq
  have hcorr : ∀ m n, 1 ≤ m → 1 ≤ n →
      ∫ ω, Y m ω * Y n ω ∂uniformBoolMeasure ≤ Φ (Nat.dist m n) := fun m n hm hn ↦ by
    have hprod : ∀ b : Bool, Y m b * Y n b = ((m : ℝ) * (n : ℝ))⁻¹ := fun b ↦ by
      dsimp only [Y]; cases b <;> simp <;> ring
    simp_rw [hprod, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    dsimp only [Φ]
    rw [one_div]
    have hnat : Nat.dist m n + 1 ≤ m * n := by
      rcases le_total m n with hmn | hnm
      · have hd : Nat.dist m n = n - m := Nat.dist_eq_sub_of_le hmn
        have h1 : Nat.dist m n + 1 ≤ n := by omega
        calc Nat.dist m n + 1 ≤ 1 * n := by omega
          _ ≤ m * n := Nat.mul_le_mul_right n hm
      · have hd : Nat.dist m n = m - n := Nat.dist_comm m n ▸ Nat.dist_eq_sub_of_le hnm
        have h1 : Nat.dist m n + 1 ≤ m := by omega
        calc Nat.dist m n + 1 ≤ m * 1 := by omega
          _ ≤ m * n := Nat.mul_le_mul_left m hn
    have hreal : (Nat.dist m n : ℝ) + 1 ≤ (m : ℝ) * (n : ℝ) := by exact_mod_cast hnat
    exact inv_anti₀ (by positivity) hreal
  exact ⟨uniformBoolMeasure, Y, Φ, hprob, hmeas, hbnd, hΦ_nn, hΦ_sum, hcorr,
    ae_tendsto_cesaroMean_zero_of_integral_mul_le hmeas hbnd hΦ_nn hΦ_sum hcorr⟩

/-- Divergence counterexample on `Bool` with uniform probability measure showing that the
harmonic summability condition `∑ Φ(d)/d < ∞` cannot be omitted: the centered constant-in-time
sequence `Y n b = if b then 1 else -1` satisfies `|Y n b| ≤ 1` and
`∫ Y m * Y n dμ ≤ Φ(|m - n|)` for `Φ ≡ 1`, yet `∑ Φ(d)/d = ∞` and `cesaroMean` fails to
converge to `0` at every point `b : Bool`. -/
theorem exists_lyons_harmonic_counterexample :
    ∃ (μ : Measure Bool) (Y : ℕ → Bool → ℝ) (Φ : ℕ → ℝ), IsProbabilityMeasure μ ∧
      (∀ n, 1 ≤ n → AEStronglyMeasurable (Y n) μ) ∧
      (∀ n ω, |Y n ω| ≤ 1) ∧
      (∀ d, 0 ≤ Φ d) ∧
      (∀ m n, ∫ ω, Y m ω * Y n ω ∂μ ≤ Φ (Nat.dist m n)) ∧
      ¬ Summable (fun d : ℕ ↦ Φ d / (d : ℝ)) ∧
      ∀ ω, ¬ Tendsto (fun N ↦ cesaroMean (fun n ↦ Y n ω) N) atTop (𝓝 0) := by
  have hprob : IsProbabilityMeasure uniformBoolMeasure := isProbabilityMeasure_uniformBoolMeasure
  let Y : ℕ → Bool → ℝ := fun _ b ↦ if b then (1 : ℝ) else -1
  let Φ : ℕ → ℝ := fun _ ↦ (1 : ℝ)
  refine ⟨uniformBoolMeasure, Y, Φ, hprob,
    fun _ _ ↦ Measurable.of_discrete.aestronglyMeasurable,
    fun _ b ↦ by dsimp only [Y]; cases b <;> norm_num,
    fun _ ↦ zero_le_one,
    fun _ _ ↦ ?_,
    fun hs ↦ Real.not_summable_one_div_natCast hs,
    fun b hlim ↦ ?_⟩
  · have hprod : ∀ m n (b : Bool), Y m b * Y n b = (1 : ℝ) := fun _ _ b ↦ by
      dsimp only [Y]; cases b <;> norm_num
    simp_rw [hprod, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
      one_smul, Φ, le_refl]
  · let c : ℝ := if b then 1 else -1
    have hc : Tendsto (fun N ↦ cesaroMean (fun n ↦ Y n b) N) atTop (𝓝 c) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        exact (cesaroMean_const c hN).symm)
    have h0 : c = 0 := tendsto_nhds_unique hc hlim
    dsimp only [c] at h0
    cases b <;> norm_num at h0

end Witnesses

end PaperLib.ProbabilityTheory
