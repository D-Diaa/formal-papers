module

public import PaperLib.NumberTheory.ShortIntervalDispersion.Defs

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum
import PaperLib.NumberTheory.ShortIntervalDispersion.DivisorPowerMoments
import PaperLib.NumberTheory.ShortIntervalDispersion.RationalFrequencyMV
import PaperLib.NumberTheory.ShortIntervalDispersion.ShortIntervalFourier
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Function.Floor

/-!
# Type I Bilinear Short-Interval Dispersion Bounds

Establishes Mikawa's unconditional Type I bilinear short-interval dispersion estimate across both
dyadic regimes $0 < U \le \Delta$ and $\Delta < U$:

- **Sub-window regime ($0 < U \le \Delta$,
  `CircleMethod.dyadicBilinearExpSumMeanSquare_le_of_le`)**: reindexes the bilinear sum over
  $1 \le n \le \lfloor 2N + \Delta \rfloor_+ / \lceil U \rceil_+$, applies Cauchy–Schwarz in $n$,
  bounds $\sum d_5(n)^2$ by `sum_Icc_zeta_pow_sq_le`, and bounds the inner exponential sum in
  $L^\infty \cap L^1([N, 2N])$ via `norm_sum_Ioc_stdExp_le_expSumCap` and the
  rational-approximation reciprocal sums `sum_Icc_expSumCap_div_le` and
  `sum_Icc_expSumCap_const_le`.
- **Super-window regime ($\Delta < U$,
  `CircleMethod.exists_dyadicBilinearExpSumMeanSquare_le_of_lt`)**: removes the pairwise-disjoint
  endpoint transition strips $[M_1 n - \Delta, M_1 n)$ and $[(M_2 + 1) n - \Delta, (M_2 + 1) n)$,
  decouples the $t$-dependent $n$-interval on each dyadic shell $[V, 2V)$ via
  `exists_dyadic_Ico_decomp`, expands the unclipped short-interval sum via
  `integral_norm_sum_Ioc_div_sub_fourier_sq_le`, groups rational frequencies in $\mathbb{Q}$ by
  dyadic denominator shells $v \in [W, 2W)$, and applies `integral_norm_sum_stdExp_sq_le` together
  with the dual individual/mean-square divisor bounds.

## Main declarations

- `CircleMethod.dyadicBilinearExpSumMeanSquare_le_of_le`: explicit Type I bound for $0 < U \le
  \Delta$.
- `CircleMethod.exists_dyadicBilinearExpSumMeanSquare_le_of_lt`: Type I bound for $\Delta < U$.
-/

public section

namespace CircleMethod

open Complex Finset MeasureTheory Real
open scoped ArithmeticFunction.zeta

/-! ### 1. Shared bilinear reindexing and elementary inequalities -/

private lemma expSumCap_add_le {Y₁ Y₂ : ℝ} (h₁ : 0 ≤ Y₁) (h₂ : 0 ≤ Y₂) (β : ℝ) :
    Real.expSumCap (Y₁ + Y₂) β ≤ Real.expSumCap Y₁ β + Real.expSumCap Y₂ β := by
  by_cases h0 : Real.distInt β = 0
  · simp [h0]
  · have hpos : 0 < Real.distInt β := lt_of_le_of_ne (Real.distInt_nonneg β) (Ne.symm h0)
    rw [Real.expSumCap_of_distInt_pos hpos, Real.expSumCap_of_distInt_pos hpos,
      Real.expSumCap_of_distInt_pos hpos]
    set C := (Real.distInt β)⁻¹
    have hC : 0 ≤ C := by positivity
    rcases le_total Y₁ C with hY1 | hCY1
    · rcases le_total Y₂ C with hY2 | hCY2
      · rw [min_eq_left hY1, min_eq_left hY2]
        exact min_le_left _ _
      · rw [min_eq_left hY1, min_eq_right hCY2]
        exact (min_le_right _ _).trans (le_add_of_nonneg_left h₁)
    · rw [min_eq_right hCY1]
      exact (min_le_right _ _).trans (le_add_of_nonneg_right (le_min h₂ hC))

private lemma log_bound_aux {N X : ℝ} (hN : 2 < N) (hX1 : 1 ≤ X) (hXN : X ≤ 16 * N) :
    1 + Real.log X ≤ 10 * Real.log N := by
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogN : Real.log 2 < Real.log N := Real.log_lt_log zero_lt_two hN
  have hlogX : Real.log X ≤ 4 * Real.log 2 + Real.log N := by
    calc Real.log X
        ≤ Real.log (16 * N) := Real.log_le_log (by positivity) hXN
      _ = Real.log ((2 : ℝ) ^ 4 * N) := by norm_num
      _ = Real.log ((2 : ℝ) ^ 4) + Real.log N := Real.log_mul (by positivity) (by positivity)
      _ = 4 * Real.log 2 + Real.log N := by rw [Real.log_pow]; push_cast; rfl
  linarith

private lemma nat_log_two_add_two_le {N : ℝ} {M : ℕ} (hN : 2 < N) (hM1 : 1 ≤ M)
    (hMN : (M : ℝ) ≤ 16 * N) :
    ((Nat.log 2 M + 2 : ℕ) : ℝ) ≤ 20 * Real.log N := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hpow : ((2 ^ Nat.log 2 M : ℕ) : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hM1)
  have hlog_pow : (Nat.log 2 M : ℝ) * Real.log 2 ≤ Real.log M := by
    have h := Real.log_le_log (by positivity) hpow
    rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
  have h1 : (Nat.log 2 M : ℝ) ≤ 2 * Real.log M := by nlinarith
  have h2 := log_bound_aux hN (Nat.one_le_cast.mpr hM1) hMN
  have hlogN : (69 / 100 : ℝ) < Real.log N :=
    (by linarith [Real.log_two_gt_d9] : (69 / 100 : ℝ) < Real.log 2).trans
      (Real.log_lt_log zero_lt_two hN)
  push_cast
  linarith

private lemma norm_sum_sq_le_card_mul_sum_norm_sq {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (#s : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  calc ‖∑ i ∈ s, f i‖ ^ 2
      ≤ (∑ i ∈ s, (1 : ℝ) * ‖f i‖) ^ 2 := by
        simpa only [one_mul] using pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2
    _ ≤ (∑ _i ∈ s, (1 : ℝ) ^ 2) * ∑ i ∈ s, ‖f i‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖f i‖)
    _ = (#s : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by simp

private lemma norm_add_sq_le_two_mul (z w : ℂ) :
    ‖z + w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have h1 : ‖z + w‖ ^ 2 ≤ (‖z‖ + ‖w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2
  nlinarith [sq_nonneg (‖z‖ - ‖w‖)]

private lemma dyadicBilinear_eq_zero_of_empty_or_gt (g : ℕ → ℂ) (α Δ N U : ℝ)
    (hN : 0 ≤ N) (h : ⌊2 * U⌋₊ < ⌈U⌉₊ ∨ ⌊2 * N + Δ⌋₊ < ⌈U⌉₊) :
    dyadicBilinearExpSumMeanSquare g α Δ N U = 0 := by
  rw [dyadicBilinearExpSumMeanSquare_def]
  have hcongr := shortIntervalExpSumMeanSquare_congr
    (c₁ := fun k ↦ ∑ p ∈ k.divisorsAntidiagonal with ⌈U⌉₊ ≤ p.1 ∧ p.1 ≤ ⌊2 * U⌋₊, g p.2)
    (c₂ := 0) (α := α) (Δ := Δ) hN fun k hk ↦ by
    simp only [Pi.zero_apply]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rcases Finset.mem_filter.mp hp with ⟨hmem, hlo, hhi⟩
    rcases h with hemp | hbig
    · omega
    · rcases Nat.mem_divisorsAntidiagonal.mp hmem with ⟨hmul, hk0⟩
      have hp2_pos : 1 ≤ p.2 :=
        Nat.one_le_iff_ne_zero.mpr fun hp0 ↦ hk0 (by rw [← hmul, hp0, mul_zero])
      have hp1_le_k : p.1 ≤ k := by rw [← hmul]; exact Nat.le_mul_of_pos_right p.1 hp2_pos
      have hk_le : k ≤ ⌊2 * N + Δ⌋₊ := (Finset.mem_Ioc.mp hk).2
      omega
  rw [hcongr, shortIntervalExpSumMeanSquare_zero]

private noncomputable def innerBilinearSum (U α t Δ : ℝ) (n : ℕ) : ℂ :=
  ∑ m ∈ Finset.Ioc (max (⌈U⌉₊ - 1) (⌊t⌋₊ / n)) (min ⌊2 * U⌋₊ (⌊t + Δ⌋₊ / n)),
    stdExp (α * ((m * n : ℕ) : ℝ))

private lemma measurable_innerBilinearSum (U α Δ : ℝ) (n : ℕ) :
    Measurable fun t : ℝ ↦ innerBilinearSum U α t Δ n :=
  (measurable_of_countable fun p : ℕ × ℕ ↦
    ∑ m ∈ Finset.Ioc (max (⌈U⌉₊ - 1) (p.1 / n)) (min ⌊2 * U⌋₊ (p.2 / n)),
      stdExp (α * ((m * n : ℕ) : ℝ))).comp
    (Measurable.prodMk Nat.measurable_floor
      (Nat.measurable_floor.comp (measurable_id.add_const Δ)))

private lemma norm_innerBilinearSum_le_two_mul_add_one (U α t Δ : ℝ) (n : ℕ) :
    ‖innerBilinearSum U α t Δ n‖ ≤ (⌊2 * U⌋₊ + 1 : ℝ) := by
  dsimp [innerBilinearSum]
  calc ‖∑ m ∈ Finset.Ioc (max (⌈U⌉₊ - 1) (⌊t⌋₊ / n)) (min ⌊2 * U⌋₊ (⌊t + Δ⌋₊ / n)),
          stdExp (α * ((m * n : ℕ) : ℝ))‖
      ≤ ∑ _m ∈ Finset.Ioc (max (⌈U⌉₊ - 1) (⌊t⌋₊ / n)) (min ⌊2 * U⌋₊ (⌊t + Δ⌋₊ / n)), (1 : ℝ) :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_stdExp _)
    _ ≤ (⌊2 * U⌋₊ + 1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
        have hsub : min ⌊2 * U⌋₊ (⌊t + Δ⌋₊ / n) - max (⌈U⌉₊ - 1) (⌊t⌋₊ / n) ≤ ⌊2 * U⌋₊ :=
          (Nat.sub_le _ _).trans (min_le_left _ _)
        exact (Nat.cast_le.mpr hsub).trans (by linarith)

private lemma intervalIntegrable_norm_innerBilinearSum_pow (U α Δ : ℝ) (n k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ ‖innerBilinearSum U α t Δ n‖ ^ k) volume a b := by
  refine (intervalIntegrable_const (c := ((⌊2 * U⌋₊ + 1 : ℝ)) ^ k)).mono_fun'
    (((measurable_innerBilinearSum U α Δ n).norm).pow_const k).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_innerBilinearSum_le_two_mul_add_one U α t Δ n) k

private lemma intervalIntegrable_norm_sum_mul_sq (g : ℕ → ℂ) (S : Finset ℕ) (F : ℕ → ℝ → ℂ)
    {N B : ℝ} (hF_meas : ∀ n ∈ S, Measurable (F n))
    (hF_bd : ∀ n ∈ S, ∀ t ∈ Set.uIoc N (2 * N), ‖F n t‖ ≤ B) :
    IntervalIntegrable (fun t ↦ ‖∑ n ∈ S, g n * F n t‖ ^ 2) volume N (2 * N) := by
  have hm : Measurable fun t ↦ ∑ n ∈ S, g n * F n t :=
    Finset.measurable_sum _ fun n hn ↦ measurable_const.mul (hF_meas n hn)
  set B0 : ℝ := ∑ n ∈ S, ‖g n‖ * max B 0
  refine (intervalIntegrable_const (c := B0 ^ 2)).mono_fun'
    (hm.norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2
  refine Finset.sum_le_sum fun n hn ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hF_bd n hn t ht).trans (le_max_left B 0)) (norm_nonneg _)

private noncomputable def indStrip (M : ℕ) (Δ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if ((M * n : ℕ) : ℝ) - Δ ≤ t ∧ t < ((M * n : ℕ) : ℝ) then 1 else 0

private lemma intervalIntegrable_indStrip (M : ℕ) (Δ : ℝ) (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (indStrip M Δ n) volume a b := by
  have hmeas : Measurable (indStrip M Δ n) := Measurable.ite
    ((measurableSet_le measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const))
    measurable_const measurable_const
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hmeas.aestronglyMeasurable ?_
  filter_upwards with t
  dsimp [indStrip]; split_ifs <;> simp

private lemma integral_indStrip_le {N Δ : ℝ} (hN : 0 ≤ N) (hΔ : 0 < Δ) (M n : ℕ) :
    (∫ t in N..(2 * N), indStrip M Δ n t) ≤ Δ := by
  set K : ℝ := ((M * n : ℕ) : ℝ)
  set E : Set ℝ := Set.Ico (K - Δ) K
  have hEq : indStrip M Δ n = Set.indicator E (fun _ ↦ (1 : ℝ)) := by
    ext t; simp [indStrip, K, E, Set.indicator_apply]
  rw [intervalIntegral.integral_of_le (by linarith : N ≤ 2 * N), hEq,
    MeasureTheory.setIntegral_indicator measurableSet_Ico, MeasureTheory.setIntegral_const,
    smul_eq_mul, mul_one, Measure.real]
  have hvol : volume (Set.Ioc N (2 * N) ∩ E) ≤ ENNReal.ofReal Δ := by
    calc volume (Set.Ioc N (2 * N) ∩ E)
        ≤ volume E := measure_mono Set.inter_subset_right
      _ = ENNReal.ofReal (K - (K - Δ)) := Real.volume_Ico
      _ = ENNReal.ofReal Δ := by ring_nf
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans_eq (ENNReal.toReal_ofReal hΔ.le)

private lemma shortIntervalExpSum_bilinear_eq_sum (g : ℕ → ℂ) {α t Δ N U : ℝ}
    (ht2N : t ≤ 2 * N) (hU : 1 / 2 ≤ U) :
    shortIntervalExpSum
      (fun k ↦ ∑ p ∈ k.divisorsAntidiagonal with ⌈U⌉₊ ≤ p.1 ∧ p.1 ≤ ⌊2 * U⌋₊, g p.2) α t Δ =
      ∑ n ∈ Finset.Icc 1 (⌊2 * N + Δ⌋₊ / ⌈U⌉₊), g n * innerBilinearSum U α t Δ n := by
  have hM1_pos : 1 ≤ ⌈U⌉₊ := Nat.ceil_pos.mpr (by linarith)
  rw [shortIntervalExpSum_def]
  let S₁ := (Finset.Ioc ⌊t⌋₊ ⌊t + Δ⌋₊).sigma fun k ↦
    k.divisorsAntidiagonal.filter (fun p ↦ ⌈U⌉₊ ≤ p.1 ∧ p.1 ≤ ⌊2 * U⌋₊)
  let S₂ := (Finset.Icc 1 (⌊2 * N + Δ⌋₊ / ⌈U⌉₊)).sigma fun n ↦
    Finset.Ioc (max (⌈U⌉₊ - 1) (⌊t⌋₊ / n)) (min ⌊2 * U⌋₊ (⌊t + Δ⌋₊ / n))
  have hlhs : (∑ k ∈ Finset.Ioc ⌊t⌋₊ ⌊t + Δ⌋₊,
      (∑ p ∈ k.divisorsAntidiagonal with ⌈U⌉₊ ≤ p.1 ∧ p.1 ≤ ⌊2 * U⌋₊, g p.2) *
        stdExp (α * k)) =
      ∑ x ∈ S₁, g x.2.2 * stdExp (α * x.1) := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_mul _ _ _
  have hrhs : (∑ n ∈ Finset.Icc 1 (⌊2 * N + Δ⌋₊ / ⌈U⌉₊), g n * innerBilinearSum U α t Δ n) =
      ∑ y ∈ S₂, g y.1 * stdExp (α * ((y.2 * y.1 : ℕ) : ℝ)) := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun n _ ↦ Finset.mul_sum _ _ _
  rw [hlhs, hrhs]
  refine Finset.sum_nbij (fun x ↦ ⟨x.2.2, x.2.1⟩) ?_ ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hk, hp⟩
    rw [Finset.mem_Ioc] at hk
    rcases Finset.mem_filter.mp hp with ⟨had, hlo, hhi⟩
    rcases Nat.mem_divisorsAntidiagonal.mp had with ⟨hmul, hk0⟩
    have hn_pos : 1 ≤ x.2.2 :=
      Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hk0 (by rw [← hmul, h0, mul_zero])
    have hk_hi : x.1 ≤ ⌊2 * N + Δ⌋₊ := hk.2.trans (Nat.floor_mono (by linarith))
    have hn_hi : x.2.2 ≤ ⌊2 * N + Δ⌋₊ / ⌈U⌉₊ :=
      (Nat.le_div_iff_mul_le hM1_pos).mpr
        ((Nat.mul_le_mul_left x.2.2 hlo).trans
          ((mul_comm x.2.2 x.2.1).trans_le (hmul.trans_le hk_hi)))
    have hm_gt1 : ⌈U⌉₊ - 1 < x.2.1 := by omega
    have hm_gt : ⌊t⌋₊ / x.2.2 < x.2.1 := by
      by_contra! hle
      have := (Nat.le_div_iff_mul_le hn_pos).mp hle
      omega
    have hm_le : x.2.1 ≤ ⌊t + Δ⌋₊ / x.2.2 :=
      (Nat.le_div_iff_mul_le hn_pos).mpr (hmul ▸ hk.2)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hn_pos, hn_hi⟩,
      Finset.mem_Ioc.mpr ⟨max_lt hm_gt1 hm_gt, le_min hhi hm_le⟩⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    rcases Finset.mem_sigma.mp hx₁ with ⟨_, hp₁⟩
    rcases Finset.mem_sigma.mp hx₂ with ⟨_, hp₂⟩
    have hm₁ := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hp₁).1).1
    have hm₂ := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hp₂).1).1
    rcases Sigma.mk.inj_iff.mp heq with ⟨hn_eq, hm_heq⟩
    have hm_eq : x₁.2.1 = x₂.2.1 := eq_of_heq hm_heq
    rcases x₁ with ⟨k₁, m₁, n₁⟩
    rcases x₂ with ⟨k₂, m₂, n₂⟩
    dsimp at hn_eq hm_eq hm₁ hm₂
    subst hn_eq hm_eq
    rw [← hm₁, ← hm₂]
  · intro y hy
    rw [Set.mem_image]
    rcases Finset.mem_sigma.mp hy with ⟨hn, hm⟩
    rw [Finset.mem_Icc] at hn
    rw [Finset.mem_Ioc] at hm
    set k := y.2 * y.1
    have hm1 : ⌈U⌉₊ ≤ y.2 := by have := (max_lt_iff.mp hm.1).1; omega
    have hm2 : y.2 ≤ ⌊2 * U⌋₊ := (le_min_iff.mp hm.2).1
    have hk_lo : ⌊t⌋₊ < k := by
      have hgt := (max_lt_iff.mp hm.1).2
      by_contra! hle
      have := Nat.div_le_div_right (c := y.1) hle
      rw [Nat.mul_div_cancel y.2 hn.1] at this
      omega
    have hk_hi : k ≤ ⌊t + Δ⌋₊ := (Nat.le_div_iff_mul_le hn.1).mp (le_min_iff.mp hm.2).2
    have hk0 : k ≠ 0 := by omega
    refine ⟨⟨k, (y.2, y.1)⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hk_lo, hk_hi⟩, Finset.mem_filter.mpr
        ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hk0⟩, hm1, hm2⟩⟩), ?_⟩
    rcases y with ⟨n, m⟩; rfl
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨_, hp⟩
    have hmul := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hp).1).1
    dsimp; rw [hmul]

/-! ### 2. Sub-window Type I bound ($0 < U \le \Delta$) -/

private lemma norm_innerBilinearSum_le_expSumCap {U α t Δ : ℝ} {n : ℕ}
    (ht : 0 ≤ t) (hΔ : 1 < Δ) (hn : 1 ≤ n) :
    ‖innerBilinearSum U α t Δ n‖ ≤
      Real.expSumCap (2 * Δ / n) (n * α) + Real.expSumCap 1 (n * α) := by
  dsimp [innerBilinearSum]
  set A := max (⌈U⌉₊ - 1) (⌊t⌋₊ / n)
  set B := min ⌊2 * U⌋₊ (⌊t + Δ⌋₊ / n)
  by_cases hAB : A < B
  · have hbij : (∑ m ∈ Finset.Ioc A B, stdExp (α * ((m * n : ℕ) : ℝ))) =
        ∑ z ∈ Finset.Ioc (A : ℤ) (B : ℤ), stdExp ((z : ℝ) * ((n : ℝ) * α)) := by
      refine Finset.sum_nbij (Nat.cast : ℕ → ℤ) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Ioc] at hm ⊢; omega
      · exact fun _ _ _ _ h ↦ Int.ofNat.inj h
      · intro z hz
        rw [Set.mem_image]
        rw [Finset.mem_coe, Finset.mem_Ioc] at hz
        have hpos_z : 0 ≤ z := le_trans (Int.natCast_nonneg A) hz.1.le
        have hz_eq : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hpos_z
        exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr
          ⟨Int.ofNat_lt.mp (hz_eq.symm ▸ hz.1), Int.ofNat_le.mp (hz_eq.symm ▸ hz.2)⟩), hz_eq⟩
      · intro m _; push_cast; ring_nf
    have hdiff_le : ((B - A : ℤ) : ℝ) ≤ 2 * Δ / n + 1 := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hB_le : B ≤ ⌊t + Δ⌋₊ / n := min_le_right _ _
      have hA_ge : ⌊t⌋₊ / n ≤ A := le_max_right _ _
      have hfl_hi : (⌊t + Δ⌋₊ : ℝ) ≤ t + Δ := Nat.floor_le (by linarith)
      have hfl_lo : t - 1 < (⌊t⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one t]
      have hBR : (B : ℝ) * n ≤ t + Δ := by
        have h1 : B * n ≤ ⌊t + Δ⌋₊ := (Nat.mul_le_mul_right n hB_le).trans (Nat.div_mul_le_self _ _)
        exact (show (B : ℝ) * n ≤ (⌊t + Δ⌋₊ : ℝ) by exact_mod_cast h1).trans hfl_hi
      have hAR : t - 1 - n < (A : ℝ) * n := by
        have h1 : ⌊t⌋₊ < (⌊t⌋₊ / n + 1) * n := by
          rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hn
        have h2 : ⌊t⌋₊ < (A + 1) * n := h1.trans_le (Nat.mul_le_mul_right n (by omega))
        have h2R : (⌊t⌋₊ : ℝ) < ((A : ℝ) + 1) * n := by exact_mod_cast h2
        linarith
      have hsub_mul : ((B : ℝ) - A) * n < Δ + 1 + n := by linarith
      have hsub_div : (B : ℝ) - A ≤ (Δ + 1) / n + 1 := by
        have : (B : ℝ) - A < (Δ + 1 + n) / n := (lt_div_iff₀ hn_pos).mpr hsub_mul
        have heq : (Δ + 1 + n) / n = (Δ + 1) / n + 1 := by field_simp
        linarith
      have h2Δ : (Δ + 1) / n ≤ 2 * Δ / n := div_le_div_of_nonneg_right (by linarith) hn_pos.le
      push_cast; linarith
    rw [hbij]
    calc ‖∑ z ∈ Finset.Ioc (A : ℤ) (B : ℤ), stdExp ((z : ℝ) * ((n : ℝ) * α))‖
        ≤ Real.expSumCap ((B - A : ℤ) : ℝ) (n * α) :=
          norm_sum_Ioc_stdExp_le_expSumCap (by omega) (n * α)
      _ ≤ Real.expSumCap (2 * Δ / n + 1) (n * α) := Real.expSumCap_mono_left hdiff_le (n * α)
      _ ≤ Real.expSumCap (2 * Δ / n) (n * α) + Real.expSumCap 1 (n * α) :=
          expSumCap_add_le (by positivity) zero_le_one (n * α)
  · rw [Finset.Ioc_eq_empty_of_le (not_lt.mp hAB), Finset.sum_empty, norm_zero]
    exact add_nonneg (Real.expSumCap_nonneg (by positivity) _)
      (Real.expSumCap_nonneg zero_le_one _)

private lemma integral_norm_innerBilinearSum_le {U α Δ N : ℝ} (hN : 0 ≤ N) (hΔ : 0 < Δ)
    (hU : 1 / 2 ≤ U) (n : ℕ) (hn : 1 ≤ n) :
    (∫ t in N..(2 * N), ‖innerBilinearSum U α t Δ n‖) ≤ 4 * U * Δ := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ ‖innerBilinearSum U α t Δ n‖) volume N (2 * N) := by
    simpa using intervalIntegrable_norm_innerBilinearSum_pow U α Δ n 1 N (2 * N)
  let ind : ℕ → ℝ → ℝ := fun m ↦ indStrip m Δ n
  have hind_int : ∀ m : ℕ, IntervalIntegrable (ind m) volume N (2 * N) :=
    fun m ↦ intervalIntegrable_indStrip m Δ n N (2 * N)
  have hind_bound : ∀ m : ℕ, (∫ t in N..(2 * N), ind m t) ≤ Δ :=
    fun m ↦ integral_indStrip_le hN hΔ m n
  have hpt : ∀ t ∈ Set.Icc N (2 * N),
      ‖innerBilinearSum U α t Δ n‖ ≤ ∑ m ∈ Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊, ind m t := by
    intro t ht
    have ht0 : 0 ≤ t := hN.trans ht.1
    have htΔ0 : 0 ≤ t + Δ := by linarith
    dsimp [innerBilinearSum]
    calc ‖∑ m ∈ Finset.Ioc (max (⌈U⌉₊ - 1) (⌊t⌋₊ / n)) (min ⌊2 * U⌋₊ (⌊t + Δ⌋₊ / n)),
            stdExp (α * ((m * n : ℕ) : ℝ))‖
        ≤ ∑ _m ∈ Finset.Ioc (max (⌈U⌉₊ - 1) (⌊t⌋₊ / n)) (min ⌊2 * U⌋₊ (⌊t + Δ⌋₊ / n)), (1 : ℝ) :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_stdExp _)
      _ = ∑ m ∈ Finset.Ioc (max (⌈U⌉₊ - 1) (⌊t⌋₊ / n)) (min ⌊2 * U⌋₊ (⌊t + Δ⌋₊ / n)),
            ind m t := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.mem_Ioc] at hm
          have hgt := (max_lt_iff.mp hm.1).2
          have hle := (le_min_iff.mp hm.2).2
          have hk_gt : ⌊t⌋₊ < m * n := by
            by_contra! hc
            have := Nat.div_le_div_right (c := n) hc
            rw [Nat.mul_div_cancel m hn] at this; omega
          have hk_le : m * n ≤ ⌊t + Δ⌋₊ := (Nat.le_div_iff_mul_le hn).mp hle
          have ht_lt : t < ((m * n : ℕ) : ℝ) := (Nat.floor_lt ht0).mp hk_gt
          have ht_ge : ((m * n : ℕ) : ℝ) - Δ ≤ t := by
            have := (Nat.le_floor_iff htΔ0).mp hk_le; linarith
          dsimp only [ind, indStrip]
          exact (ite_eq_left ⟨ht_ge, ht_lt⟩).symm
      _ ≤ ∑ m ∈ Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊, ind m t := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ ↦ by
            dsimp [ind, indStrip]; split_ifs <;> positivity
          intro m hm
          rw [Finset.mem_Ioc] at hm; rw [Finset.mem_Icc]
          have h1 := (max_lt_iff.mp hm.1).1
          have h2 := (le_min_iff.mp hm.2).1
          have hceil_pos : 1 ≤ ⌈U⌉₊ := Nat.ceil_pos.mpr (by linarith)
          exact ⟨by omega, h2⟩
  have hsum_int : IntervalIntegrable (fun t ↦ ∑ m ∈ Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊, ind m t)
      volume N (2 * N) :=
    (show (fun t ↦ ∑ m ∈ Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊, ind m t) =
      ∑ m ∈ Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊, ind m by ext t; simp) ▸
      IntervalIntegrable.sum _ fun m _ ↦ hind_int m
  have hcard_le : (#(Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊) : ℝ) ≤ 4 * U := by
    by_cases hle : ⌈U⌉₊ ≤ ⌊2 * U⌋₊
    · have h1 : 1 ≤ ⌈U⌉₊ := Nat.ceil_pos.mpr (by linarith)
      have h2 : (⌊2 * U⌋₊ : ℝ) ≤ 2 * U := Nat.floor_le (by linarith)
      rw [Nat.card_Icc]
      have hsub : ((⌊2 * U⌋₊ + 1 - ⌈U⌉₊ : ℕ) : ℝ) ≤ (⌊2 * U⌋₊ : ℝ) := by
        exact_mod_cast (show ⌊2 * U⌋₊ + 1 - ⌈U⌉₊ ≤ ⌊2 * U⌋₊ by omega)
      linarith
    · rw [Finset.Icc_eq_empty_of_lt (not_le.mp hle), Finset.card_empty, Nat.cast_zero]; linarith
  calc ∫ t in N..(2 * N), ‖innerBilinearSum U α t Δ n‖
      ≤ ∫ t in N..(2 * N), ∑ m ∈ Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊, ind m t :=
        intervalIntegral.integral_mono_on (by linarith) hint hsum_int hpt
    _ = ∑ m ∈ Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊, ∫ t in N..(2 * N), ind m t :=
        intervalIntegral.integral_finsetSum fun m _ ↦ hind_int m
    _ ≤ ∑ _m ∈ Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊, Δ := Finset.sum_le_sum fun m _ ↦ hind_bound m
    _ = (#(Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊) : ℝ) * Δ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * U * Δ := by nlinarith

private lemma nat_div_ceil_le_five_mul {Δ N U : ℝ} (hΔ_pos : 0 < Δ) (hΔN : Δ < N / 2)
    (hU0 : 0 < U) (hU_ge : 1 / 2 ≤ U) :
    ((⌊2 * N + Δ⌋₊ / ⌈U⌉₊ : ℕ) : ℝ) ≤ 5 * N / (2 * U) ∧
      ((⌊2 * N + Δ⌋₊ / ⌈U⌉₊ : ℕ) : ℝ) ≤ 5 * N := by
  set N₁ := ⌊2 * N + Δ⌋₊ / ⌈U⌉₊
  have h1 : N₁ * ⌈U⌉₊ ≤ ⌊2 * N + Δ⌋₊ := Nat.div_mul_le_self _ _
  have h2 : (N₁ : ℝ) * U ≤ 2 * N + Δ :=
    (mul_le_mul_of_nonneg_left (Nat.le_ceil U) (Nat.cast_nonneg _)).trans
      ((show (N₁ : ℝ) * ⌈U⌉₊ ≤ ⌊2 * N + Δ⌋₊ by exact_mod_cast h1).trans
        (Nat.floor_le (by linarith)))
  have hNU : (N₁ : ℝ) ≤ 5 * N / (2 * U) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  refine ⟨hNU, hNU.trans ?_⟩
  exact (div_le_div_of_nonneg_left (by linarith) zero_lt_one (by linarith)).trans_eq (div_one _)

private lemma dyadicBilinear_eq_integral_innerBilinearSum (g : ℕ → ℂ) {α Δ N U : ℝ}
    (hN0 : 0 ≤ N) (hU_ge : 1 / 2 ≤ U) :
    dyadicBilinearExpSumMeanSquare g α Δ N U =
      ∫ t in N..(2 * N),
        ‖∑ n ∈ Finset.Icc 1 (⌊2 * N + Δ⌋₊ / ⌈U⌉₊), g n * innerBilinearSum U α t Δ n‖ ^ 2 := by
  rw [dyadicBilinearExpSumMeanSquare_def, shortIntervalExpSumMeanSquare_def]
  simp_rw [← shortIntervalExpSum_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le (by linarith : N ≤ 2 * N)] at ht
  rw [shortIntervalExpSum_bilinear_eq_sum g ht.2 hU_ge]

private noncomputable def t1Maj (Δ N U : ℝ) (q : ℕ) : ℝ :=
  Δ * N * (Δ * (q : ℝ) ^ (-1 / 2 : ℝ) + ((q : ℝ) * Δ) ^ (1 / 2 : ℝ)) +
    Δ ^ 2 * (N / U) ^ 2 + Δ ^ 3

private lemma t1Maj_pos {Δ N : ℝ} (U : ℝ) {q : ℕ} (hq1 : 1 ≤ q) (hΔ1 : 1 < Δ) (hN0 : 0 ≤ N) :
    0 < t1Maj Δ N U q := by
  have hqR : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq1
  have hΔ_pos : 0 < Δ := zero_lt_one.trans hΔ1
  dsimp [t1Maj]
  positivity

/-- **Sub-window Type I bilinear short-interval dispersion bound ($0 < U \le \Delta$)** with
explicit constants. -/
theorem dyadicBilinearExpSumMeanSquare_le_of_le {g : ℕ → ℂ} {α Δ N U : ℝ} {a : ℤ} {q : ℕ}
    (hg : IsDivisorPowerBounded 5 g) (hq1 : 1 ≤ q) (hcop : Nat.Coprime a.natAbs q)
    (hα : |α - (a : ℝ) / q| ≤ ((q : ℝ) ^ 2)⁻¹) (hqΔ : (q : ℝ) < Δ) (hΔN : Δ < N / 2)
    (hU0 : 0 < U) (hUΔ : U ≤ Δ) :
    dyadicBilinearExpSumMeanSquare g α Δ N U ≤
      (115200 * 10 ^ 27 : ℝ) * Real.log N ^ (27 : ℝ) *
        (Δ * N * (Δ * (q : ℝ) ^ (-1 / 2 : ℝ) + ((q : ℝ) * Δ) ^ (1 / 2 : ℝ)) +
          Δ ^ 2 * (N / U) ^ 2 + Δ ^ 3) := by
  change dyadicBilinearExpSumMeanSquare g α Δ N U ≤
    (115200 * 10 ^ 27 : ℝ) * Real.log N ^ (27 : ℝ) * t1Maj Δ N U q
  rw [isDivisorPowerBounded_iff] at hg
  have hqR : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq1
  have hΔ1 : 1 < Δ := hqR.trans_lt hqΔ
  have hΔ_pos : 0 < Δ := zero_lt_one.trans hΔ1
  have hN2 : 2 < N := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by linarith)
  have hMik_pos : 0 < t1Maj Δ N U q := t1Maj_pos U hq1 hΔ1 hN0
  by_cases hU_half : U < 1 / 2
  · rw [dyadicBilinearExpSumMeanSquare_eq_zero_of_lt_half g α Δ N hU0 hU_half]; positivity
  · have hU_ge : 1 / 2 ≤ U := not_lt.mp hU_half
    by_cases hemp : ⌊2 * U⌋₊ < ⌈U⌉₊ ∨ ⌊2 * N + Δ⌋₊ < ⌈U⌉₊
    · rw [dyadicBilinear_eq_zero_of_empty_or_gt g α Δ N U hN0 hemp]; positivity
    · have hemp' : ⌈U⌉₊ ≤ ⌊2 * U⌋₊ ∧ ⌈U⌉₊ ≤ ⌊2 * N + Δ⌋₊ :=
        ⟨not_lt.mp fun h ↦ hemp (Or.inl h), not_lt.mp fun h ↦ hemp (Or.inr h)⟩
      set N₁ := ⌊2 * N + Δ⌋₊ / ⌈U⌉₊
      have hN₁_pos : 1 ≤ N₁ := Nat.div_pos hemp'.2 (Nat.ceil_pos.mpr hU0)
      obtain ⟨hN₁_NU, hN₁_le_5N⟩ := nat_div_ceil_le_five_mul hΔ_pos hΔN hU0 hU_ge
      obtain ⟨L₁₀, hL₁₀⟩ : ∃ L₁₀ : ℝ, 10 * Real.log N = L₁₀ := ⟨_, rfl⟩
      have hL₁₀_1 : 1 ≤ L₁₀ := by
        have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hlogN : Real.log 2 < Real.log N := Real.log_lt_log zero_lt_two hN2
        rw [← hL₁₀]; linarith
      have hL₁₀_pos : 0 < L₁₀ := zero_lt_one.trans_le hL₁₀_1
      have hlog_N₁ : 1 + Real.log N₁ ≤ L₁₀ :=
        hL₁₀ ▸ log_bound_aux hN2 (Nat.one_le_cast.mpr hN₁_pos) (by linarith)
      have hlog_q : 1 + Real.log q ≤ L₁₀ := hL₁₀ ▸ log_bound_aux hN2 hqR (by linarith)
      set G₂ : ℝ := ∑ n ∈ Finset.Icc 1 N₁, ‖g n‖ ^ 2
      have hG₂_nn : 0 ≤ G₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hG₂_le : G₂ ≤ (5 / 2 : ℝ) * (N / U) * L₁₀ ^ 25 := by
        have hg_zeta : G₂ ≤
            ∑ n ∈ Finset.Icc 1 N₁, (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ) ^ 2 :=
          Finset.sum_le_sum fun n hn ↦
            pow_le_pow_left₀ (norm_nonneg _) (hg n (Finset.mem_Icc.mp hn).1) 2
        calc G₂ ≤ (N₁ : ℝ) * (1 + Real.log N₁) ^ 25 :=
              hg_zeta.trans (sum_Icc_zeta_pow_sq_le 5 hN₁_pos)
          _ ≤ (5 * N / (2 * U)) * L₁₀ ^ 25 :=
              mul_le_mul hN₁_NU
                (pow_le_pow_left₀ (by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hN₁_pos)])
                  hlog_N₁ 25)
                (by positivity) (by positivity)
          _ = (5 / 2 : ℝ) * (N / U) * L₁₀ ^ 25 := by ring
      rw [dyadicBilinear_eq_integral_innerBilinearSum g hN0 hU_ge]
      have hint_lhs : IntervalIntegrable
          (fun t ↦ ‖∑ n ∈ Finset.Icc 1 N₁, g n * innerBilinearSum U α t Δ n‖ ^ 2)
          volume N (2 * N) :=
        intervalIntegrable_norm_sum_mul_sq g (Finset.Icc 1 N₁)
          (fun n t ↦ innerBilinearSum U α t Δ n)
          (fun n _ ↦ measurable_innerBilinearSum U α Δ n)
          (fun n _ t _ ↦ norm_innerBilinearSum_le_two_mul_add_one U α t Δ n)
      have hint_fn : ∀ n ∈ Finset.Icc 1 N₁,
          IntervalIntegrable (fun t ↦ ‖innerBilinearSum U α t Δ n‖ ^ 2) volume N (2 * N) :=
        fun n _ ↦ intervalIntegrable_norm_innerBilinearSum_pow U α Δ n 2 N (2 * N)
      have hcs_int : (∫ t in N..(2 * N),
          ‖∑ n ∈ Finset.Icc 1 N₁, g n * innerBilinearSum U α t Δ n‖ ^ 2) ≤
          G₂ * ∑ n ∈ Finset.Icc 1 N₁, ∫ t in N..(2 * N), ‖innerBilinearSum U α t Δ n‖ ^ 2 := by
        have hint_rhs : IntervalIntegrable
            (fun t ↦ G₂ * ∑ n ∈ Finset.Icc 1 N₁, ‖innerBilinearSum U α t Δ n‖ ^ 2)
            volume N (2 * N) :=
          ((show (fun t ↦ ∑ n ∈ Finset.Icc 1 N₁, ‖innerBilinearSum U α t Δ n‖ ^ 2) =
            ∑ n ∈ Finset.Icc 1 N₁, fun t ↦ ‖innerBilinearSum U α t Δ n‖ ^ 2 by
              ext t; simp) ▸ IntervalIntegrable.sum _ hint_fn).const_mul G₂
        calc ∫ t in N..(2 * N), ‖∑ n ∈ Finset.Icc 1 N₁, g n * innerBilinearSum U α t Δ n‖ ^ 2
            ≤ ∫ t in N..(2 * N),
                G₂ * ∑ n ∈ Finset.Icc 1 N₁, ‖innerBilinearSum U α t Δ n‖ ^ 2 := by
              refine intervalIntegral.integral_mono_on (by linarith) hint_lhs hint_rhs fun t _ ↦ ?_
              calc ‖∑ n ∈ Finset.Icc 1 N₁, g n * innerBilinearSum U α t Δ n‖ ^ 2
                  ≤ (∑ n ∈ Finset.Icc 1 N₁, ‖g n‖ * ‖innerBilinearSum U α t Δ n‖) ^ 2 := by
                    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2
                    exact Finset.sum_le_sum fun n _ ↦ (norm_mul _ _).le
                _ ≤ G₂ * ∑ n ∈ Finset.Icc 1 N₁, ‖innerBilinearSum U α t Δ n‖ ^ 2 :=
                    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
          _ = G₂ * ∑ n ∈ Finset.Icc 1 N₁, ∫ t in N..(2 * N), ‖innerBilinearSum U α t Δ n‖ ^ 2 := by
              rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hint_fn]
      have hn_int : ∀ n ∈ Finset.Icc 1 N₁,
          (∫ t in N..(2 * N), ‖innerBilinearSum U α t Δ n‖ ^ 2) ≤
            4 * U * Δ * (Real.expSumCap (2 * Δ / n) (n * α) + Real.expSumCap 1 (n * α)) := by
        intro n hn
        rw [Finset.mem_Icc] at hn
        set K_n := Real.expSumCap (2 * Δ / n) (n * α) + Real.expSumCap 1 (n * α)
        have hKn_nn : 0 ≤ K_n := add_nonneg (Real.expSumCap_nonneg (by positivity) _)
          (Real.expSumCap_nonneg zero_le_one _)
        have hint1 : IntervalIntegrable
            (fun t ↦ ‖innerBilinearSum U α t Δ n‖) volume N (2 * N) := by
          simpa using intervalIntegrable_norm_innerBilinearSum_pow U α Δ n 1 N (2 * N)
        calc ∫ t in N..(2 * N), ‖innerBilinearSum U α t Δ n‖ ^ 2
            ≤ ∫ t in N..(2 * N), K_n * ‖innerBilinearSum U α t Δ n‖ := by
              refine intervalIntegral.integral_mono_on (by linarith)
                (hint_fn n (Finset.mem_Icc.mpr hn)) (hint1.const_mul K_n) fun t ht ↦ ?_
              rw [sq, mul_comm K_n]
              exact mul_le_mul_of_nonneg_left
                (norm_innerBilinearSum_le_expSumCap (hN0.trans ht.1) hΔ1 hn.1) (norm_nonneg _)
          _ = K_n * ∫ t in N..(2 * N), ‖innerBilinearSum U α t Δ n‖ :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ K_n * (4 * U * Δ) :=
              mul_le_mul_of_nonneg_left
                (integral_norm_innerBilinearSum_le hN0 hΔ_pos hU_ge n hn.1) hKn_nn
          _ = 4 * U * Δ * K_n := by ring
      have hcopZ : IsCoprime a (q : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_natCast] using hcop)
      have hα_div : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by simpa [one_div] using hα
      have hsum_div := sum_Icc_expSumCap_div_le hq1 hN₁_pos (N := 2 * Δ) (by linarith) hcopZ hα_div
      have hsum_const := sum_Icc_expSumCap_const_le hq1 hN₁_pos (Y := 1) zero_le_one hcopZ hα_div
      have hrec_sum : ∑ n ∈ Finset.Icc 1 N₁,
          (Real.expSumCap (2 * Δ / n) (n * α) + Real.expSumCap 1 (n * α)) ≤
            96 * L₁₀ ^ 2 * (Δ / (q : ℝ) + (N₁ : ℝ) + (q : ℝ)) := by
        rw [Finset.sum_add_distrib]
        have h1 : (20 * (2 * Δ) / (q : ℝ) + 24 * (N₁ : ℝ) + 14 * (q : ℝ)) *
            (1 + Real.log N₁) * (1 + Real.log q) ≤
              40 * (Δ / (q : ℝ) + (N₁ : ℝ) + (q : ℝ)) * L₁₀ ^ 2 := by
          have hbase : 20 * (2 * Δ) / (q : ℝ) + 24 * (N₁ : ℝ) + 14 * (q : ℝ) ≤
              40 * (Δ / (q : ℝ) + (N₁ : ℝ) + (q : ℝ)) := by
            have hq_pos : (0 : ℝ) < q := by positivity
            have : 20 * (2 * Δ) / (q : ℝ) = 40 * (Δ / (q : ℝ)) := by ring
            linarith [div_nonneg hΔ_pos.le hq_pos.le]
          have hlogs : (1 + Real.log N₁) * (1 + Real.log q) ≤ L₁₀ ^ 2 := by
            rw [sq]
            exact mul_le_mul hlog_N₁ hlog_q (by linarith [Real.log_nonneg hqR]) hL₁₀_pos.le
          calc (20 * (2 * Δ) / (q : ℝ) + 24 * (N₁ : ℝ) + 14 * (q : ℝ)) *
                  (1 + Real.log N₁) * (1 + Real.log q)
              = (20 * (2 * Δ) / (q : ℝ) + 24 * (N₁ : ℝ) + 14 * (q : ℝ)) *
                  ((1 + Real.log N₁) * (1 + Real.log q)) := mul_assoc _ _ _
            _ ≤ 40 * (Δ / (q : ℝ) + (N₁ : ℝ) + (q : ℝ)) * L₁₀ ^ 2 :=
                mul_le_mul hbase hlogs
                  (mul_nonneg (by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hN₁_pos)])
                    (by linarith [Real.log_nonneg hqR])) (by positivity)
        have h2 : (3 * (N₁ : ℝ) / (q : ℝ) + 1) * (2 * 1 + 4 * (q : ℝ) * (1 + Real.log q)) ≤
            56 * (Δ / (q : ℝ) + (N₁ : ℝ) + (q : ℝ)) * L₁₀ ^ 2 := by
          have hN₁_div : (N₁ : ℝ) / (q : ℝ) ≤ (N₁ : ℝ) :=
            div_le_self (Nat.cast_nonneg N₁) hqR
          have hexact : (3 * (N₁ : ℝ) / (q : ℝ) + 1) * (2 * 1 + 4 * (q : ℝ) * (1 + Real.log q)) =
              (6 * ((N₁ : ℝ) / q) + 2) + (12 * (N₁ : ℝ) + 4 * (q : ℝ)) * (1 + Real.log q) := by
            have hq_ne : (q : ℝ) ≠ 0 := by positivity
            field_simp [hq_ne]; ring
          rw [hexact]
          have hsq1 : 1 ≤ L₁₀ ^ 2 := one_le_pow₀ hL₁₀_1
          have hN₁_1 : (1 : ℝ) ≤ N₁ := Nat.one_le_cast.mpr hN₁_pos
          have hpart1 : 6 * ((N₁ : ℝ) / q) + 2 ≤ 8 * ((N₁ : ℝ) + (q : ℝ)) * L₁₀ ^ 2 := by
            nlinarith only [hN₁_div, hqR, hN₁_1, hsq1]
          have hpart2 : (12 * (N₁ : ℝ) + 4 * (q : ℝ)) * (1 + Real.log q) ≤
              16 * ((N₁ : ℝ) + (q : ℝ)) * L₁₀ ^ 2 := by
            calc (12 * (N₁ : ℝ) + 4 * (q : ℝ)) * (1 + Real.log q)
                ≤ (16 * ((N₁ : ℝ) + (q : ℝ))) * L₁₀ :=
                  mul_le_mul (by linarith) hlog_q
                    (by linarith [Real.log_nonneg hqR]) (by positivity)
              _ ≤ 16 * ((N₁ : ℝ) + (q : ℝ)) * L₁₀ ^ 2 := by
                  rw [sq, ← mul_assoc]
                  exact le_mul_of_one_le_right (by positivity) hL₁₀_1
          have h0a : 0 ≤ (Δ / (q : ℝ)) * L₁₀ ^ 2 := by positivity
          have h0b : 0 ≤ ((N₁ : ℝ) + (q : ℝ)) * L₁₀ ^ 2 := by positivity
          linarith only [hpart1, hpart2, h0a, h0b]
        have hrhs_add : 40 * (Δ / (q : ℝ) + (N₁ : ℝ) + (q : ℝ)) * L₁₀ ^ 2 +
            56 * (Δ / (q : ℝ) + (N₁ : ℝ) + (q : ℝ)) * L₁₀ ^ 2 =
            96 * L₁₀ ^ 2 * (Δ / (q : ℝ) + (N₁ : ℝ) + (q : ℝ)) := by ring
        linarith only [hsum_div, hsum_const, h1, h2, hrhs_add]
      have hterm1 : Δ / (q : ℝ) ≤ Δ * (q : ℝ) ^ (-1 / 2 : ℝ) := by
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ hΔ_pos.le
        rw [← Real.rpow_neg_one (q : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hqR (by norm_num)
      have hterm2 : (q : ℝ) ≤ ((q : ℝ) * Δ) ^ (1 / 2 : ℝ) := by
        have hsq : (q : ℝ) ^ 2 ≤ (q : ℝ) * Δ := by nlinarith only [hqR, hqΔ]
        calc (q : ℝ) = ((q : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ ((q : ℝ) * Δ) ^ (1 / 2 : ℝ) := by
              rw [Real.rpow_two]
              exact Real.rpow_le_rpow (by positivity) hsq (by positivity)
      have hterm3 : Δ * N * (N₁ : ℝ) ≤ (5 / 2 : ℝ) * (Δ ^ 2 * (N / U) ^ 2) := by
        calc Δ * N * (N₁ : ℝ)
            ≤ Δ * N * (5 * N / (2 * U)) := mul_le_mul_of_nonneg_left hN₁_NU (by positivity)
          _ = (5 / 2 : ℝ) * (Δ * (N / U * U) * (N / U)) := by
              rw [div_mul_cancel₀ N hU0.ne']; ring
          _ = (5 / 2 : ℝ) * (Δ * U * (N / U) ^ 2) := by ring
          _ ≤ (5 / 2 : ℝ) * (Δ * Δ * (N / U) ^ 2) := by gcongr
          _ = (5 / 2 : ℝ) * (Δ ^ 2 * (N / U) ^ 2) := by ring
      have hinner : Δ * N * (Δ / (q : ℝ) + (N₁ : ℝ) + (q : ℝ)) ≤
          (5 / 2 : ℝ) * t1Maj Δ N U q := by
        have hsplit : Δ * N * (Δ / (q : ℝ) + (N₁ : ℝ) + (q : ℝ)) =
            Δ * N * (Δ / (q : ℝ) + (q : ℝ)) + Δ * N * (N₁ : ℝ) := by ring
        have ha : Δ * N * (Δ / (q : ℝ) + (q : ℝ)) ≤
            Δ * N * (Δ * (q : ℝ) ^ (-1 / 2 : ℝ) + ((q : ℝ) * Δ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
        have hb : 0 ≤ Δ * N * (Δ * (q : ℝ) ^ (-1 / 2 : ℝ) + ((q : ℝ) * Δ) ^ (1 / 2 : ℝ)) := by
          positivity
        have hc : 0 ≤ Δ ^ 3 := by positivity
        rw [hsplit]; dsimp only [t1Maj]
        linarith only [ha, hb, hterm3, hc]
      calc ∫ t in N..(2 * N), ‖∑ n ∈ Finset.Icc 1 N₁, g n * innerBilinearSum U α t Δ n‖ ^ 2
          ≤ G₂ * ∑ n ∈ Finset.Icc 1 N₁,
              (4 * U * Δ * (Real.expSumCap (2 * Δ / n) (n * α) + Real.expSumCap 1 (n * α))) :=
            hcs_int.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hn_int) hG₂_nn)
        _ = G₂ * (4 * U * Δ) * ∑ n ∈ Finset.Icc 1 N₁,
              (Real.expSumCap (2 * Δ / n) (n * α) + Real.expSumCap 1 (n * α)) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ ((5 / 2 : ℝ) * (N / U) * L₁₀ ^ 25) * (4 * U * Δ) *
              (96 * L₁₀ ^ 2 * (Δ / (q : ℝ) + (N₁ : ℝ) + (q : ℝ))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hG₂_le (by positivity)) hrec_sum
              (Finset.sum_nonneg fun _ _ ↦ add_nonneg (Real.expSumCap_nonneg (by positivity) _)
                (Real.expSumCap_nonneg zero_le_one _))
              (by positivity)
        _ = 960 * L₁₀ ^ 27 * ((N / U * U) * Δ * (Δ / (q : ℝ) + (N₁ : ℝ) + (q : ℝ))) := by ring
        _ = (960 * 10 ^ 27 : ℝ) * Real.log N ^ (27 : ℝ) *
              (Δ * N * (Δ / (q : ℝ) + (N₁ : ℝ) + (q : ℝ))) := by
            rw [div_mul_cancel₀ N hU0.ne', Real.rpow_ofNat, ← hL₁₀]; ring
        _ ≤ (960 * 10 ^ 27 : ℝ) * Real.log N ^ (27 : ℝ) * ((5 / 2 : ℝ) * t1Maj Δ N U q) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ ≤ (115200 * 10 ^ 27 : ℝ) * Real.log N ^ (27 : ℝ) * t1Maj Δ N U q := by
            have hpos : 0 ≤ Real.log N ^ (27 : ℝ) * t1Maj Δ N U q := by positivity
            linarith only [hpos]

/-! ### 3. Super-window Type I bound ($\Delta < U$) -/

private noncomputable def unclippedInnerSum (α t Δ : ℝ) (n : ℕ) : ℂ :=
  ∑ m ∈ Finset.Ioc (⌊t⌋₊ / n) (⌊t + Δ⌋₊ / n), stdExp (α * ((m * n : ℕ) : ℝ))

private noncomputable def clippedInnerSum (U α t Δ : ℝ) (n : ℕ) : ℂ :=
  if ⌈U⌉₊ * n ≤ ⌊t⌋₊ ∧ ⌊t⌋₊ < (⌊2 * U⌋₊ + 1) * n then unclippedInnerSum α t Δ n else 0

private noncomputable def stripErr (U α t Δ : ℝ) (n : ℕ) : ℂ :=
  innerBilinearSum U α t Δ n - clippedInnerSum U α t Δ n

private lemma measurable_unclippedInnerSum (α Δ : ℝ) (n : ℕ) :
    Measurable fun t : ℝ ↦ unclippedInnerSum α t Δ n :=
  measurable_sum_Ioc_div_stdExp α Δ n

private lemma measurable_clippedInnerSum (U α Δ : ℝ) (n : ℕ) :
    Measurable fun t : ℝ ↦ clippedInnerSum U α t Δ n :=
  Measurable.ite
    ((measurableSet_le measurable_const Nat.measurable_floor).inter
      (measurableSet_lt Nat.measurable_floor measurable_const))
    (measurable_unclippedInnerSum α Δ n) measurable_const

private lemma measurable_stripErr (U α Δ : ℝ) (n : ℕ) :
    Measurable fun t : ℝ ↦ stripErr U α t Δ n :=
  (measurable_innerBilinearSum U α Δ n).sub (measurable_clippedInnerSum U α Δ n)

private lemma card_Ioc_div_le {t Δ : ℝ} {n : ℕ} (ht : 0 ≤ t) (hΔ : 1 < Δ) (hn : 1 ≤ n) :
    (#(Finset.Ioc (⌊t⌋₊ / n) (⌊t + Δ⌋₊ / n)) : ℝ) ≤ 2 * Δ / (n : ℝ) + 1 := by
  set A := ⌊t⌋₊ / n
  set B := ⌊t + Δ⌋₊ / n
  rw [Nat.card_Ioc]
  by_cases hAB : A < B
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hfl_hi : (⌊t + Δ⌋₊ : ℝ) ≤ t + Δ := Nat.floor_le (by linarith)
    have hfl_lo : t - 1 < (⌊t⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one t]
    have hBR : (B : ℝ) * n ≤ t + Δ := by
      have h1 : B * n ≤ ⌊t + Δ⌋₊ := Nat.div_mul_le_self _ _
      exact (show (B : ℝ) * n ≤ (⌊t + Δ⌋₊ : ℝ) by exact_mod_cast h1).trans hfl_hi
    have hAR : t - 1 - n < (A : ℝ) * n := by
      have h1 : ⌊t⌋₊ < (A + 1) * n := by rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hn
      have h1R : (⌊t⌋₊ : ℝ) < ((A : ℝ) + 1) * n := by exact_mod_cast h1
      linarith
    have hsub_mul : ((B : ℝ) - A) * n < Δ + 1 + n := by linarith
    have hsub_div : (B : ℝ) - A ≤ (Δ + 1) / n + 1 := by
      have : (B : ℝ) - A < (Δ + 1 + n) / n := (lt_div_iff₀ hn_pos).mpr hsub_mul
      have heq : (Δ + 1 + n) / n = (Δ + 1) / n + 1 := by field_simp
      linarith
    have h2Δ : (Δ + 1) / n ≤ 2 * Δ / n := div_le_div_of_nonneg_right (by linarith) hn_pos.le
    rw [Nat.cast_sub hAB.le]
    linarith
  · rw [Nat.sub_eq_zero_of_le (not_lt.mp hAB), Nat.cast_zero]
    positivity

private lemma norm_stripErr_sq_le {U α t Δ : ℝ} {n : ℕ} (ht : 0 ≤ t) (hΔ : 1 < Δ) (hn : 1 ≤ n) :
    ‖stripErr U α t Δ n‖ ^ 2 ≤ 32 * Δ ^ 2 / (n : ℝ) ^ 2 + 8 := by
  have h1 : ‖unclippedInnerSum α t Δ n‖ ≤ 2 * Δ / (n : ℝ) + 1 := by
    dsimp [unclippedInnerSum]
    calc ‖∑ m ∈ Finset.Ioc (⌊t⌋₊ / n) (⌊t + Δ⌋₊ / n), stdExp (α * ((m * n : ℕ) : ℝ))‖
        ≤ ∑ _m ∈ Finset.Ioc (⌊t⌋₊ / n) (⌊t + Δ⌋₊ / n), (1 : ℝ) :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_stdExp _)
      _ = (#(Finset.Ioc (⌊t⌋₊ / n) (⌊t + Δ⌋₊ / n)) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ 2 * Δ / (n : ℝ) + 1 := card_Ioc_div_le ht hΔ hn
  have h2 : ‖innerBilinearSum U α t Δ n‖ ≤ 2 * Δ / (n : ℝ) + 1 := by
    dsimp [innerBilinearSum]
    have hsub : Finset.Ioc (max (⌈U⌉₊ - 1) (⌊t⌋₊ / n)) (min ⌊2 * U⌋₊ (⌊t + Δ⌋₊ / n)) ⊆
        Finset.Ioc (⌊t⌋₊ / n) (⌊t + Δ⌋₊ / n) := fun m hm ↦ by
      rw [Finset.mem_Ioc] at hm ⊢
      exact ⟨(le_max_right _ _).trans_lt hm.1, hm.2.trans (min_le_right _ _)⟩
    calc ‖∑ m ∈ Finset.Ioc (max (⌈U⌉₊ - 1) (⌊t⌋₊ / n)) (min ⌊2 * U⌋₊ (⌊t + Δ⌋₊ / n)),
            stdExp (α * ((m * n : ℕ) : ℝ))‖
        ≤ ∑ _m ∈ Finset.Ioc (max (⌈U⌉₊ - 1) (⌊t⌋₊ / n)) (min ⌊2 * U⌋₊ (⌊t + Δ⌋₊ / n)), (1 : ℝ) :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_stdExp _)
      _ = (#(Finset.Ioc (max (⌈U⌉₊ - 1) (⌊t⌋₊ / n)) (min ⌊2 * U⌋₊ (⌊t + Δ⌋₊ / n))) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (#(Finset.Ioc (⌊t⌋₊ / n) (⌊t + Δ⌋₊ / n)) : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ 2 * Δ / (n : ℝ) + 1 := card_Ioc_div_le ht hΔ hn
  have h3 : ‖clippedInnerSum U α t Δ n‖ ≤ 2 * Δ / (n : ℝ) + 1 := by
    dsimp [clippedInnerSum]
    split_ifs
    · exact h1
    · rw [norm_zero]; positivity
  have hsum : ‖stripErr U α t Δ n‖ ≤ 2 * (2 * Δ / (n : ℝ) + 1) := by
    dsimp [stripErr]
    linarith [norm_sub_le (innerBilinearSum U α t Δ n) (clippedInnerSum U α t Δ n)]
  set x : ℝ := 2 * Δ / (n : ℝ)
  have hsq : (2 * (x + 1)) ^ 2 ≤ 8 * x ^ 2 + 8 := by
    have hnn : 0 ≤ (2 * (x - 1)) ^ 2 := sq_nonneg _
    have hid : (2 * (x + 1)) ^ 2 + (2 * (x - 1)) ^ 2 = 8 * x ^ 2 + 8 := by ring
    linarith
  calc ‖stripErr U α t Δ n‖ ^ 2
      ≤ (2 * (x + 1)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsum 2
    _ ≤ 8 * x ^ 2 + 8 := hsq
    _ = 32 * Δ ^ 2 / (n : ℝ) ^ 2 + 8 := by dsimp [x]; ring

private lemma stripErr_eq_zero_of_not_strip {U α t Δ : ℝ} {n : ℕ}
    (ht : 0 ≤ t) (hΔ : 0 < Δ) (hM1_pos : 1 ≤ ⌈U⌉₊) (hM_le : ⌈U⌉₊ ≤ ⌊2 * U⌋₊) (hn : 1 ≤ n)
    (h1 : ¬ (((⌈U⌉₊ * n : ℕ) : ℝ) - Δ ≤ t ∧ t < ((⌈U⌉₊ * n : ℕ) : ℝ)))
    (h2 : ¬ ((((⌊2 * U⌋₊ + 1) * n : ℕ) : ℝ) - Δ ≤ t ∧ t < (((⌊2 * U⌋₊ + 1) * n : ℕ) : ℝ))) :
    stripErr U α t Δ n = 0 := by
  dsimp [stripErr]
  by_cases ht1 : t < ((⌈U⌉₊ * n : ℕ) : ℝ)
  · have hfl1 : ⌊t⌋₊ < ⌈U⌉₊ * n := (Nat.floor_lt ht).mpr ht1
    have hclip : clippedInnerSum U α t Δ n = 0 := by
      simp [clippedInnerSum, not_le.mpr hfl1]
    have htΔ : t + Δ < ((⌈U⌉₊ * n : ℕ) : ℝ) := by
      have hnot : ¬ (((⌈U⌉₊ * n : ℕ) : ℝ) - Δ ≤ t) := fun h ↦ h1 ⟨h, ht1⟩
      linarith
    have hflΔ : ⌊t + Δ⌋₊ < ⌈U⌉₊ * n := (Nat.floor_lt (by linarith)).mpr htΔ
    have hdiv : ⌊t + Δ⌋₊ / n < ⌈U⌉₊ :=
      (Nat.div_lt_iff_lt_mul hn).mpr (by linarith [mul_comm ⌈U⌉₊ n])
    have hinner : innerBilinearSum U α t Δ n = 0 := by
      dsimp [innerBilinearSum]
      rw [Finset.Ioc_eq_empty_of_le (by omega), Finset.sum_empty]
    rw [hinner, hclip, sub_zero]
  · have ht1_ge : ((⌈U⌉₊ * n : ℕ) : ℝ) ≤ t := not_lt.mp ht1
    have hfl1_ge : ⌈U⌉₊ * n ≤ ⌊t⌋₊ := (Nat.le_floor_iff ht).mpr ht1_ge
    by_cases ht2 : t < (((⌊2 * U⌋₊ + 1) * n : ℕ) : ℝ)
    · have hfl2 : ⌊t⌋₊ < (⌊2 * U⌋₊ + 1) * n := (Nat.floor_lt ht).mpr ht2
      have hclip : clippedInnerSum U α t Δ n = unclippedInnerSum α t Δ n := by
        simp [clippedInnerSum, hfl1_ge, hfl2]
      have htΔ2 : t + Δ < (((⌊2 * U⌋₊ + 1) * n : ℕ) : ℝ) := by
        have hnot : ¬ ((((⌊2 * U⌋₊ + 1) * n : ℕ) : ℝ) - Δ ≤ t) := fun h ↦ h2 ⟨h, ht2⟩
        linarith
      have hflΔ2 : ⌊t + Δ⌋₊ < (⌊2 * U⌋₊ + 1) * n := (Nat.floor_lt (by linarith)).mpr htΔ2
      have hdiv_hi : ⌊t + Δ⌋₊ / n < ⌊2 * U⌋₊ + 1 :=
        (Nat.div_lt_iff_lt_mul hn).mpr (by linarith [mul_comm (⌊2 * U⌋₊ + 1) n])
      have hdiv_lo : ⌈U⌉₊ ≤ ⌊t⌋₊ / n :=
        (Nat.le_div_iff_mul_le hn).mpr (by linarith [mul_comm ⌈U⌉₊ n])
      have hinner : innerBilinearSum U α t Δ n = unclippedInnerSum α t Δ n := by
        dsimp [innerBilinearSum, unclippedInnerSum]
        rw [max_eq_right (by omega), min_eq_right (by omega)]
      rw [hinner, hclip, sub_self]
    · have ht2_ge : (((⌊2 * U⌋₊ + 1) * n : ℕ) : ℝ) ≤ t := not_lt.mp ht2
      have hfl2_ge : (⌊2 * U⌋₊ + 1) * n ≤ ⌊t⌋₊ := (Nat.le_floor_iff ht).mpr ht2_ge
      have hclip : clippedInnerSum U α t Δ n = 0 := by
        simp [clippedInnerSum, not_lt.mpr hfl2_ge]
      have hdiv_lo : ⌊2 * U⌋₊ + 1 ≤ ⌊t⌋₊ / n :=
        (Nat.le_div_iff_mul_le hn).mpr (by linarith [mul_comm (⌊2 * U⌋₊ + 1) n])
      have hinner : innerBilinearSum U α t Δ n = 0 := by
        dsimp [innerBilinearSum]
        rw [Finset.Ioc_eq_empty_of_le (by omega), Finset.sum_empty]
      rw [hinner, hclip, sub_zero]

private lemma card_filter_strip_le_one {M : ℕ} {Δ t : ℝ} (hΔM : Δ < (M : ℝ)) (S : Finset ℕ) :
    #(S.filter (fun n ↦ ((M * n : ℕ) : ℝ) - Δ ≤ t ∧ t < ((M * n : ℕ) : ℝ))) ≤ 1 := by
  rw [Finset.card_le_one]
  intro n₁ h₁ n₂ h₂
  rcases (Finset.mem_filter.mp h₁).2 with ⟨h1_lo, h1_hi⟩
  rcases (Finset.mem_filter.mp h₂).2 with ⟨h2_lo, h2_hi⟩
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · have hstep : ((M * n₁ : ℕ) : ℝ) + (M : ℝ) ≤ ((M * n₂ : ℕ) : ℝ) := by
      have hN : M * n₁ + M ≤ M * n₂ := by
        calc M * n₁ + M = M * (n₁ + 1) := by ring
          _ ≤ M * n₂ := Nat.mul_le_mul_left M hlt
      exact_mod_cast hN
    linarith
  · rfl
  · have hstep : ((M * n₂ : ℕ) : ℝ) + (M : ℝ) ≤ ((M * n₁ : ℕ) : ℝ) := by
      have hN : M * n₂ + M ≤ M * n₁ := by
        calc M * n₂ + M = M * (n₂ + 1) := by ring
          _ ≤ M * n₁ := Nat.mul_le_mul_left M hgt
      exact_mod_cast hN
    linarith

private lemma intervalIntegrable_norm_sum_stripErr_sq (g : ℕ → ℂ) (U α Δ N : ℝ)
    (hN0 : 0 ≤ N) (hΔ1 : 1 < Δ) (N₁ : ℕ) :
    IntervalIntegrable (fun t ↦ ‖∑ n ∈ Finset.Icc 1 N₁, g n * stripErr U α t Δ n‖ ^ 2)
      volume N (2 * N) := by
  refine intervalIntegrable_norm_sum_mul_sq g (Finset.Icc 1 N₁)
    (fun n t ↦ stripErr U α t Δ n) (B := 8 * Δ + 4)
    (fun n _ ↦ measurable_stripErr U α Δ n) fun n hn t ht ↦ ?_
  rw [Set.uIoc_of_le (by linarith : N ≤ 2 * N)] at ht
  rw [Finset.mem_Icc] at hn
  have hsq := norm_stripErr_sq_le (U := U) (α := α) (hN0.trans ht.1.le) hΔ1 hn.1
  have hdiv : 32 * Δ ^ 2 / (n : ℝ) ^ 2 ≤ 32 * Δ ^ 2 :=
    div_le_self (by positivity) (one_le_pow₀ (Nat.one_le_cast.mpr hn.1))
  refine nonneg_le_nonneg_of_sq_le_sq (by linarith) ?_
  rw [← sq, ← sq]
  linarith only [hsq, hdiv, hΔ1, sq_nonneg Δ,
    show (8 * Δ + 4) ^ 2 = 64 * Δ ^ 2 + 64 * Δ + 16 by ring]

private lemma integral_norm_sum_stripErr_sq_le {g : ℕ → ℂ} {α Δ N U L : ℝ} {q N₁ : ℕ}
    (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ))
    (hq1 : 1 ≤ q) (hΔ1 : 1 < Δ) (hN0 : 0 ≤ N) (hΔU : Δ < U)
    (hM1_pos : 1 ≤ ⌈U⌉₊) (hM_le : ⌈U⌉₊ ≤ ⌊2 * U⌋₊)
    (hN₁_pos : 1 ≤ N₁) (hN₁_NU : (N₁ : ℝ) ≤ 5 * N / (2 * U))
    (hL1 : 1 ≤ L) (hlogN₁ : 1 + Real.log N₁ ≤ L) :
    (∫ t in N..(2 * N), ‖∑ n ∈ Finset.Icc 1 N₁, g n * stripErr U α t Δ n‖ ^ 2) ≤
      256 * L ^ 25 * t1Maj Δ N U q := by
  classical
  have hΔ_pos : 0 < Δ := zero_lt_one.trans hΔ1
  have hU_pos : 0 < U := hΔ_pos.trans hΔU
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  have hΔM1 : Δ < (⌈U⌉₊ : ℝ) := hΔU.trans_le (Nat.le_ceil U)
  have hΔM2 : Δ < ((⌊2 * U⌋₊ + 1 : ℕ) : ℝ) :=
    hΔM1.trans_le (by exact_mod_cast (show ⌈U⌉₊ ≤ ⌊2 * U⌋₊ + 1 by omega))
  let w_n : ℕ → ℝ := fun n ↦ 2 * ‖g n‖ ^ 2 * (32 * Δ ^ 2 / (n : ℝ) ^ 2 + 8)
  have hw_nn : ∀ n : ℕ, 0 ≤ w_n n := fun _ ↦ by dsimp [w_n]; positivity
  have hint_lhs := intervalIntegrable_norm_sum_stripErr_sq g U α Δ N hN0 hΔ1 N₁
  have hint_ind : ∀ n ∈ Finset.Icc 1 N₁, IntervalIntegrable
      (fun t ↦ w_n n * (indStrip ⌈U⌉₊ Δ n t + indStrip (⌊2 * U⌋₊ + 1) Δ n t))
      volume N (2 * N) := fun n _ ↦
    ((intervalIntegrable_indStrip ⌈U⌉₊ Δ n N (2 * N)).add
      (intervalIntegrable_indStrip (⌊2 * U⌋₊ + 1) Δ n N (2 * N))).const_mul (w_n n)
  have hint_rhs : IntervalIntegrable (fun t ↦ ∑ n ∈ Finset.Icc 1 N₁,
      w_n n * (indStrip ⌈U⌉₊ Δ n t + indStrip (⌊2 * U⌋₊ + 1) Δ n t)) volume N (2 * N) :=
    (show (fun t ↦ ∑ n ∈ Finset.Icc 1 N₁,
      w_n n * (indStrip ⌈U⌉₊ Δ n t + indStrip (⌊2 * U⌋₊ + 1) Δ n t)) =
      ∑ n ∈ Finset.Icc 1 N₁, fun t ↦
        w_n n * (indStrip ⌈U⌉₊ Δ n t + indStrip (⌊2 * U⌋₊ + 1) Δ n t) by ext t; simp) ▸
      IntervalIntegrable.sum _ hint_ind
  have hpt : ∀ t ∈ Set.Icc N (2 * N),
      ‖∑ n ∈ Finset.Icc 1 N₁, g n * stripErr U α t Δ n‖ ^ 2 ≤
        ∑ n ∈ Finset.Icc 1 N₁,
          w_n n * (indStrip ⌈U⌉₊ Δ n t + indStrip (⌊2 * U⌋₊ + 1) Δ n t) := by
    intro t ht
    have ht0 : 0 ≤ t := hN0.trans ht.1
    let Act := (Finset.Icc 1 N₁).filter (fun n ↦ stripErr U α t Δ n ≠ 0)
    have hsum_act : (∑ n ∈ Finset.Icc 1 N₁, g n * stripErr U α t Δ n) =
        ∑ n ∈ Act, g n * stripErr U α t Δ n := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot ↦ ?_).symm
      have h0 : stripErr U α t Δ n = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hn, hne⟩)
      rw [h0, mul_zero]
    have hsub_act : Act ⊆
        (Finset.Icc 1 N₁).filter
          (fun n ↦ ((⌈U⌉₊ * n : ℕ) : ℝ) - Δ ≤ t ∧ t < ((⌈U⌉₊ * n : ℕ) : ℝ)) ∪
        (Finset.Icc 1 N₁).filter (fun n ↦
          (((⌊2 * U⌋₊ + 1) * n : ℕ) : ℝ) - Δ ≤ t ∧ t < (((⌊2 * U⌋₊ + 1) * n : ℕ) : ℝ)) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hne⟩
      have hn1 := (Finset.mem_Icc.mp hnI).1
      by_cases h1 : ((⌈U⌉₊ * n : ℕ) : ℝ) - Δ ≤ t ∧ t < ((⌈U⌉₊ * n : ℕ) : ℝ)
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hnI, h1⟩))
      · by_cases h2 : (((⌊2 * U⌋₊ + 1) * n : ℕ) : ℝ) - Δ ≤ t ∧ t < (((⌊2 * U⌋₊ + 1) * n : ℕ) : ℝ)
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hnI, h2⟩))
        · exact False.elim
            (hne (stripErr_eq_zero_of_not_strip ht0 hΔ_pos hM1_pos hM_le hn1 h1 h2))
    have hcard_act : (#Act : ℝ) ≤ 2 := by
      have hc : #Act ≤ 2 :=
        (Finset.card_le_card hsub_act).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add (card_filter_strip_le_one hΔM1 _) (card_filter_strip_le_one hΔM2 _)))
      exact_mod_cast hc
    rw [hsum_act]
    calc ‖∑ n ∈ Act, g n * stripErr U α t Δ n‖ ^ 2
        ≤ (#Act : ℝ) * ∑ n ∈ Act, ‖g n * stripErr U α t Δ n‖ ^ 2 :=
          norm_sum_sq_le_card_mul_sum_norm_sq Act _
      _ ≤ 2 * ∑ n ∈ Act, ‖g n * stripErr U α t Δ n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcard_act (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = ∑ n ∈ Act, 2 * ‖g n‖ ^ 2 * ‖stripErr U α t Δ n‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [norm_mul]; ring
      _ ≤ ∑ n ∈ Act, w_n n * (indStrip ⌈U⌉₊ Δ n t + indStrip (⌊2 * U⌋₊ + 1) Δ n t) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hnI := (Finset.mem_filter.mp hn).1
          have hn1 := (Finset.mem_Icc.mp hnI).1
          have hsq := norm_stripErr_sq_le (U := U) (α := α) ht0 hΔ1 hn1
          have hind1 : 1 ≤ indStrip ⌈U⌉₊ Δ n t + indStrip (⌊2 * U⌋₊ + 1) Δ n t := by
            rcases Finset.mem_union.mp (hsub_act hn) with hA | hB
            · have hA2 := (Finset.mem_filter.mp hA).2
              have h02 : 0 ≤ indStrip (⌊2 * U⌋₊ + 1) Δ n t := by
                dsimp [indStrip]; split_ifs <;> positivity
              have h11 : indStrip ⌈U⌉₊ Δ n t = 1 := by
                dsimp only [indStrip]; exact ite_eq_left hA2
              linarith
            · have hB2 := (Finset.mem_filter.mp hB).2
              have h01 : 0 ≤ indStrip ⌈U⌉₊ Δ n t := by
                dsimp [indStrip]; split_ifs <;> positivity
              have h12 : indStrip (⌊2 * U⌋₊ + 1) Δ n t = 1 := by
                dsimp only [indStrip]; exact ite_eq_left hB2
              linarith
          calc 2 * ‖g n‖ ^ 2 * ‖stripErr U α t Δ n‖ ^ 2
              ≤ w_n n * 1 := by
                rw [mul_one]; dsimp [w_n]
                exact mul_le_mul_of_nonneg_left hsq (by positivity)
            _ ≤ w_n n * (indStrip ⌈U⌉₊ Δ n t + indStrip (⌊2 * U⌋₊ + 1) Δ n t) :=
                mul_le_mul_of_nonneg_left hind1 (hw_nn n)
      _ ≤ ∑ n ∈ Finset.Icc 1 N₁,
            w_n n * (indStrip ⌈U⌉₊ Δ n t + indStrip (⌊2 * U⌋₊ + 1) Δ n t) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ ↦ ?_
          refine mul_nonneg (hw_nn n) (add_nonneg ?_ ?_) <;>
            (dsimp [indStrip]; split_ifs <;> positivity)
  have hsum_div_sq : (∑ n ∈ Finset.Icc 1 N₁, ‖g n‖ ^ 2 / (n : ℝ) ^ 2) ≤ L ^ 25 := by
    calc ∑ n ∈ Finset.Icc 1 N₁, ‖g n‖ ^ 2 / (n : ℝ) ^ 2
        ≤ ∑ n ∈ Finset.Icc 1 N₁, (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ) ^ 2 / (n : ℝ) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [Finset.mem_Icc] at hn
          have hnR1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn.1
          have hg2 : ‖g n‖ ^ 2 ≤ (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hg n hn.1) 2
          calc ‖g n‖ ^ 2 / (n : ℝ) ^ 2
              ≤ (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ) ^ 2 / (n : ℝ) ^ 2 :=
                div_le_div_of_nonneg_right hg2 (sq_nonneg _)
            _ ≤ (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ) ^ 2 / (n : ℝ) :=
                div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
      _ ≤ (1 + Real.log N₁) ^ 25 := sum_Icc_zeta_pow_sq_div_le 5 hN₁_pos
      _ ≤ L ^ 25 := pow_le_pow_left₀
          (by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hN₁_pos)]) hlogN₁ 25
  have hsum_g2 : (∑ n ∈ Finset.Icc 1 N₁, ‖g n‖ ^ 2) ≤ (5 / 2 : ℝ) * (N / U) * L ^ 25 := by
    calc ∑ n ∈ Finset.Icc 1 N₁, ‖g n‖ ^ 2
        ≤ ∑ n ∈ Finset.Icc 1 N₁, (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ) ^ 2 :=
          Finset.sum_le_sum fun n hn ↦
            pow_le_pow_left₀ (norm_nonneg _) (hg n (Finset.mem_Icc.mp hn).1) 2
      _ ≤ (N₁ : ℝ) * (1 + Real.log N₁) ^ 25 := sum_Icc_zeta_pow_sq_le 5 hN₁_pos
      _ ≤ (5 * N / (2 * U)) * L ^ 25 :=
          mul_le_mul hN₁_NU
            (pow_le_pow_left₀
              (by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hN₁_pos)]) hlogN₁ 25)
            (by positivity) (by positivity)
      _ = (5 / 2 : ℝ) * (N / U) * L ^ 25 := by ring
  have hΔNU_le : Δ * (N / U) ≤ t1Maj Δ N U q := by
    have hsq : N / U ≤ (N / U) ^ 2 + 1 := by nlinarith [sq_nonneg (N / U - 1 / 2)]
    have h1 : Δ * (N / U) ≤ Δ * (N / U) ^ 2 + Δ := by nlinarith
    have h2 : Δ * (N / U) ^ 2 ≤ Δ ^ 2 * (N / U) ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith : Δ ≤ Δ ^ 2) (sq_nonneg _)
    have h3 : Δ ≤ Δ ^ 3 := by
      calc Δ ≤ Δ ^ 2 := by nlinarith
        _ ≤ Δ ^ 3 := by rw [pow_three, sq]; exact le_mul_of_one_le_left (by positivity) hΔ1.le
    have hqR : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq1
    dsimp [t1Maj]
    linarith [show 0 ≤ Δ * N * (Δ * (q : ℝ) ^ (-1 / 2 : ℝ) + ((q : ℝ) * Δ) ^ (1 / 2 : ℝ)) by
      positivity]
  have hΔ3_le : Δ ^ 3 ≤ t1Maj Δ N U q := by
    have hqR : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq1
    dsimp [t1Maj]
    linarith [show 0 ≤ Δ * N * (Δ * (q : ℝ) ^ (-1 / 2 : ℝ) + ((q : ℝ) * Δ) ^ (1 / 2 : ℝ)) +
      Δ ^ 2 * (N / U) ^ 2 by positivity]
  have hMik0 := (t1Maj_pos U hq1 hΔ1 hN0).le
  calc ∫ t in N..(2 * N), ‖∑ n ∈ Finset.Icc 1 N₁, g n * stripErr U α t Δ n‖ ^ 2
      ≤ ∫ t in N..(2 * N), ∑ n ∈ Finset.Icc 1 N₁,
          w_n n * (indStrip ⌈U⌉₊ Δ n t + indStrip (⌊2 * U⌋₊ + 1) Δ n t) :=
        intervalIntegral.integral_mono_on (by linarith) hint_lhs hint_rhs hpt
    _ = ∑ n ∈ Finset.Icc 1 N₁, w_n n *
          ((∫ t in N..(2 * N), indStrip ⌈U⌉₊ Δ n t) +
            (∫ t in N..(2 * N), indStrip (⌊2 * U⌋₊ + 1) Δ n t)) := by
        rw [intervalIntegral.integral_finsetSum hint_ind]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
          (intervalIntegrable_indStrip ⌈U⌉₊ Δ n N (2 * N))
          (intervalIntegrable_indStrip (⌊2 * U⌋₊ + 1) Δ n N (2 * N))]
    _ ≤ ∑ n ∈ Finset.Icc 1 N₁, w_n n * (2 * Δ) := by
        refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn n)
        linarith [integral_indStrip_le hN0 hΔ_pos ⌈U⌉₊ n,
          integral_indStrip_le hN0 hΔ_pos (⌊2 * U⌋₊ + 1) n]
    _ = 128 * Δ ^ 3 * (∑ n ∈ Finset.Icc 1 N₁, ‖g n‖ ^ 2 / (n : ℝ) ^ 2) +
          32 * Δ * (∑ n ∈ Finset.Icc 1 N₁, ‖g n‖ ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        dsimp [w_n]; ring
    _ ≤ 128 * Δ ^ 3 * L ^ 25 + 32 * Δ * ((5 / 2 : ℝ) * (N / U) * L ^ 25) :=
        add_le_add (mul_le_mul_of_nonneg_left hsum_div_sq (by positivity))
          (mul_le_mul_of_nonneg_left hsum_g2 (by positivity))
    _ = 128 * L ^ 25 * Δ ^ 3 + 80 * L ^ 25 * (Δ * (N / U)) := by ring
    _ ≤ 128 * L ^ 25 * t1Maj Δ N U q + 80 * L ^ 25 * t1Maj Δ N U q :=
        add_le_add (mul_le_mul_of_nonneg_left hΔ3_le (by positivity))
          (mul_le_mul_of_nonneg_left hΔNU_le (by positivity))
    _ = 208 * (L ^ 25 * t1Maj Δ N U q) := by ring
    _ ≤ 256 * (L ^ 25 * t1Maj Δ N U q) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 256 * L ^ 25 * t1Maj Δ N U q := by ring

private lemma shell_clipped_pointwise_le (g : ℕ → ℂ) {U α t Δ : ℝ} {N₁ i : ℕ}
    (hM1_pos : 1 ≤ ⌈U⌉₊) (hM_le : ⌈U⌉₊ ≤ ⌊2 * U⌋₊) (hVi_le : 2 ^ i ≤ N₁) :
    ‖∑ n ∈ Finset.Ico (2 ^ i) (min (N₁ + 1) (2 ^ (i + 1))),
        g n * clippedInnerSum U α t Δ n‖ ^ 2 ≤
      2 * ((i + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (i + 1),
        ∑ r ∈ Finset.range (2 ^ (i - k)),
          ‖∑ n ∈ Finset.Ico (2 ^ i + r * 2 ^ k) (2 ^ i + (r + 1) * 2 ^ k),
            g n * unclippedInnerSum α t Δ n‖ ^ 2 := by
  classical
  set V : ℕ := 2 ^ i
  set U_i : ℕ := min (N₁ + 1) (2 * V) - V
  have h2V_eq : 2 ^ (i + 1) = 2 * V := pow_succ' 2 i
  have hV_min : V ≤ min (N₁ + 1) (2 * V) := le_min (by omega) (by omega)
  have hshell_eq : Finset.Ico (2 ^ i) (min (N₁ + 1) (2 ^ (i + 1))) = Finset.Ico V (V + U_i) := by
    rw [h2V_eq]; congr 1; omega
  set A_raw : ℕ := ⌊t⌋₊ / (⌊2 * U⌋₊ + 1) + 1
  set B_raw : ℕ := ⌊t⌋₊ / ⌈U⌉₊ + 1
  have hpos2 : 0 < ⌊2 * U⌋₊ + 1 := Nat.add_pos_right _ zero_lt_one
  have hAB_raw : A_raw ≤ B_raw := Nat.add_le_add_right (Nat.div_le_div_left (by omega) hM1_pos) 1
  set a_t : ℕ := min U_i (A_raw - V)
  set b_t : ℕ := min U_i (B_raw - V)
  have hab_t : a_t ≤ b_t := by omega
  have hb_t : b_t ≤ 2 ^ i := (min_le_left _ _).trans (by omega : U_i ≤ V)
  have hact_eq : (Finset.Ico V (V + U_i)).filter
      (fun n ↦ ⌈U⌉₊ * n ≤ ⌊t⌋₊ ∧ ⌊t⌋₊ < (⌊2 * U⌋₊ + 1) * n) =
      (Finset.Ico a_t b_t).image (fun m ↦ V + m) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn_lo, hn_hi⟩, hM1_n, hM2_n⟩
      have hB_gt : n < B_raw := by
        have hle : n ≤ ⌊t⌋₊ / ⌈U⌉₊ :=
          (Nat.le_div_iff_mul_le hM1_pos).mpr (by linarith [mul_comm ⌈U⌉₊ n])
        omega
      have hA_le : A_raw ≤ n := by
        have hlt : ⌊t⌋₊ / (⌊2 * U⌋₊ + 1) < n :=
          (Nat.div_lt_iff_lt_mul hpos2).mpr (by linarith [mul_comm (⌊2 * U⌋₊ + 1) n])
        omega
      exact ⟨n - V, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨m, ⟨hm_lo, hm_hi⟩, rfl⟩
      have hA_le : A_raw ≤ V + m := by omega
      have hB_gt : V + m < B_raw := by omega
      have hle1 : V + m ≤ ⌊t⌋₊ / ⌈U⌉₊ := by dsimp [B_raw] at hB_gt; omega
      have hlt2 : ⌊t⌋₊ / (⌊2 * U⌋₊ + 1) < V + m := by dsimp [A_raw] at hA_le; omega
      have hM1_n : ⌈U⌉₊ * (V + m) ≤ ⌊t⌋₊ := by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hM1_pos).mp hle1
      have hM2_n : ⌊t⌋₊ < (⌊2 * U⌋₊ + 1) * (V + m) := by
        rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hpos2).mp hlt2
      exact ⟨⟨by omega, by omega⟩, hM1_n, hM2_n⟩
  have hinj_add : ∀ s : Finset ℕ, Set.InjOn (fun m ↦ V + m) s :=
    fun _ _ _ _ _ h ↦ Nat.add_left_cancel h
  have hsum_act : (∑ n ∈ Finset.Ico (2 ^ i) (min (N₁ + 1) (2 ^ (i + 1))),
      g n * clippedInnerSum U α t Δ n) =
      ∑ m ∈ Finset.Ico a_t b_t, g (V + m) * unclippedInnerSum α t Δ (V + m) := by
    rw [hshell_eq]
    have hite : ∀ n : ℕ, g n * clippedInnerSum U α t Δ n =
        if ⌈U⌉₊ * n ≤ ⌊t⌋₊ ∧ ⌊t⌋₊ < (⌊2 * U⌋₊ + 1) * n then
          g n * unclippedInnerSum α t Δ n else 0 := fun n ↦ by
      dsimp [clippedInnerSum]; split_ifs <;> simp
    simp_rw [hite, ← Finset.sum_filter, hact_eq]
    rw [Finset.sum_image
      (f := fun n : ℕ ↦ g n * unclippedInnerSum α t Δ n) (hinj_add _)]
  obtain ⟨T, hT_sub, hT_disj, hT_biU⟩ := exists_dyadic_Ico_decomp i a_t b_t hab_t hb_t
  have hblk_shift : ∀ k r : ℕ,
      (∑ m ∈ Finset.Ico (r * 2 ^ k) ((r + 1) * 2 ^ k),
        g (V + m) * unclippedInnerSum α t Δ (V + m)) =
      ∑ n ∈ Finset.Ico (V + r * 2 ^ k) (V + (r + 1) * 2 ^ k),
        g n * unclippedInnerSum α t Δ n := by
    intro k r
    have himg : (Finset.Ico (r * 2 ^ k) ((r + 1) * 2 ^ k)).image (fun m ↦ V + m) =
        Finset.Ico (V + r * 2 ^ k) (V + (r + 1) * 2 ^ k) := by
      ext n
      simp only [Finset.mem_image, Finset.mem_Ico]
      exact ⟨by rintro ⟨m, hm, rfl⟩; omega, fun hn ↦ ⟨n - V, by omega, by omega⟩⟩
    rw [← himg, Finset.sum_image
      (f := fun n : ℕ ↦ g n * unclippedInnerSum α t Δ n) (hinj_add _)]
  have htree_eq : (∑ m ∈ Finset.Ico a_t b_t, g (V + m) * unclippedInnerSum α t Δ (V + m)) =
      ∑ k ∈ Finset.range (i + 1), ∑ r ∈ T k,
        ∑ n ∈ Finset.Ico (V + r * 2 ^ k) (V + (r + 1) * 2 ^ k),
          g n * unclippedInnerSum α t Δ n := by
    rw [← hT_biU, Finset.sum_biUnion hT_disj, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ hblk_shift k r
  rw [hsum_act, htree_eq]
  calc ‖∑ k ∈ Finset.range (i + 1), ∑ r ∈ T k,
          ∑ n ∈ Finset.Ico (V + r * 2 ^ k) (V + (r + 1) * 2 ^ k),
            g n * unclippedInnerSum α t Δ n‖ ^ 2
      ≤ (#(Finset.range (i + 1)) : ℝ) * ∑ k ∈ Finset.range (i + 1),
          ‖∑ r ∈ T k, ∑ n ∈ Finset.Ico (V + r * 2 ^ k) (V + (r + 1) * 2 ^ k),
            g n * unclippedInnerSum α t Δ n‖ ^ 2 :=
        norm_sum_sq_le_card_mul_sum_norm_sq _ _
    _ ≤ ((i + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (i + 1),
          (2 * ∑ r ∈ Finset.range (2 ^ (i - k)),
            ‖∑ n ∈ Finset.Ico (V + r * 2 ^ k) (V + (r + 1) * 2 ^ k),
              g n * unclippedInnerSum α t Δ n‖ ^ 2) := by
        rw [Finset.card_range]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (Nat.cast_nonneg _)
        have hk_le : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        obtain ⟨hsub_k, hcard_k⟩ := hT_sub k hk_le
        calc ‖∑ r ∈ T k, ∑ n ∈ Finset.Ico (V + r * 2 ^ k) (V + (r + 1) * 2 ^ k),
                g n * unclippedInnerSum α t Δ n‖ ^ 2
            ≤ (#(T k) : ℝ) * ∑ r ∈ T k,
                ‖∑ n ∈ Finset.Ico (V + r * 2 ^ k) (V + (r + 1) * 2 ^ k),
                  g n * unclippedInnerSum α t Δ n‖ ^ 2 :=
              norm_sum_sq_le_card_mul_sum_norm_sq _ _
          _ ≤ 2 * ∑ r ∈ T k,
                ‖∑ n ∈ Finset.Ico (V + r * 2 ^ k) (V + (r + 1) * 2 ^ k),
                  g n * unclippedInnerSum α t Δ n‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_k)
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          _ ≤ 2 * ∑ r ∈ Finset.range (2 ^ (i - k)),
                ‖∑ n ∈ Finset.Ico (V + r * 2 ^ k) (V + (r + 1) * 2 ^ k),
                  g n * unclippedInnerSum α t Δ n‖ ^ 2 :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub_k fun _ _ _ ↦ sq_nonneg _)
                zero_le_two
    _ = 2 * ((i + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (i + 1),
          ∑ r ∈ Finset.range (2 ^ (i - k)),
            ‖∑ n ∈ Finset.Ico (V + r * 2 ^ k) (V + (r + 1) * 2 ^ k),
              g n * unclippedInnerSum α t Δ n‖ ^ 2 := by
        rw [← Finset.mul_sum]; ring

private lemma norm_unclippedInnerSum_le_on {α Δ N : ℝ} (hN : 0 ≤ N)
    (n : ℕ) {t : ℝ} (ht : t ∈ Set.uIoc N (2 * N)) :
    ‖unclippedInnerSum α t Δ n‖ ≤ (⌊2 * N + Δ⌋₊ + 1 : ℝ) := by
  rw [Set.uIoc_of_le (by linarith : N ≤ 2 * N)] at ht
  dsimp [unclippedInnerSum]
  calc ‖∑ m ∈ Finset.Ioc (⌊t⌋₊ / n) (⌊t + Δ⌋₊ / n), stdExp (α * ((m * n : ℕ) : ℝ))‖
      ≤ ∑ _m ∈ Finset.Ioc (⌊t⌋₊ / n) (⌊t + Δ⌋₊ / n), (1 : ℝ) :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_stdExp _)
    _ ≤ (⌊2 * N + Δ⌋₊ + 1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
        have hle : ⌊t + Δ⌋₊ / n - ⌊t⌋₊ / n ≤ ⌊2 * N + Δ⌋₊ :=
          (Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans
            (Nat.floor_mono (by linarith [ht.2])))
        exact (Nat.cast_le.mpr hle).trans (by linarith)

private lemma intervalIntegrable_norm_sum_clipped_sq (g : ℕ → ℂ) (U α Δ N : ℝ)
    (hN : 0 ≤ N) (S : Finset ℕ) :
    IntervalIntegrable (fun t ↦ ‖∑ n ∈ S, g n * clippedInnerSum U α t Δ n‖ ^ 2)
      volume N (2 * N) :=
  intervalIntegrable_norm_sum_mul_sq g S (fun n t ↦ clippedInnerSum U α t Δ n)
    (B := (⌊2 * N + Δ⌋₊ + 1 : ℝ)) (fun n _ ↦ measurable_clippedInnerSum U α Δ n)
    fun n _ t ht ↦ by
      dsimp [clippedInnerSum]; split_ifs
      · exact norm_unclippedInnerSum_le_on hN n ht
      · rw [norm_zero]; positivity

private lemma intervalIntegrable_norm_sum_unclipped_sq (g : ℕ → ℂ) (α Δ N : ℝ)
    (hN : 0 ≤ N) (S : Finset ℕ) :
    IntervalIntegrable (fun t ↦ ‖∑ n ∈ S, g n * unclippedInnerSum α t Δ n‖ ^ 2)
      volume N (2 * N) :=
  intervalIntegrable_norm_sum_mul_sq g S (fun n t ↦ unclippedInnerSum α t Δ n)
    (B := (⌊2 * N + Δ⌋₊ + 1 : ℝ)) (fun n _ ↦ measurable_unclippedInnerSum α Δ n)
    fun n _ _ ht ↦ norm_unclippedInnerSum_le_on hN n ht

private lemma integral_norm_sum_clippedInnerSum_sq_le {C₅ : ℝ} (hC₅ : 0 < C₅)
    (hC₅_bd : ∀ n : ℕ, 1 ≤ n →
      (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ) ≤ C₅ * (n : ℝ) ^ (1 / 4 : ℝ))
    {g : ℕ → ℂ} {α Δ N U L : ℝ} {a : ℤ} {q N₁ : ℕ}
    (hg : IsDivisorPowerBounded 5 g) (hq1 : 1 ≤ q) (hcop : Nat.Coprime a.natAbs q)
    (hα : |α - (a : ℝ) / q| ≤ ((q : ℝ) ^ 2)⁻¹) (hqΔ : (q : ℝ) < Δ) (hΔN : Δ < N / 2)
    (hΔU : Δ < U) (hM1_pos : 1 ≤ ⌈U⌉₊) (hM_le : ⌈U⌉₊ ≤ ⌊2 * U⌋₊)
    (hN₁_pos : 1 ≤ N₁) (hN₁_NU : (N₁ : ℝ) ≤ 5 * N / (2 * U))
    (hL_def : 20 * Real.log N = L) (hL1 : 1 ≤ L)
    (hI₀_L : ((Nat.log 2 N₁ + 1 : ℕ) : ℝ) ≤ L) :
    (∫ t in N..(2 * N), ‖∑ n ∈ Finset.Icc 1 N₁, g n * clippedInnerSum U α t Δ n‖ ^ 2) ≤
      131072 * (1 + C₅ ^ 2) * L ^ 57 * t1Maj Δ N U q := by
  classical
  have hΔ1 : 1 < Δ := (Nat.one_le_cast.mpr hq1).trans_lt hqΔ
  have hN0 : 0 ≤ N := by linarith
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  set I₀ : ℕ := Nat.log 2 N₁
  let S_sh : ℕ → Finset ℕ := fun i ↦ Finset.Ico (2 ^ i) (min (N₁ + 1) (2 ^ (i + 1)))
  have hbiU_sh : (Finset.range (I₀ + 1)).biUnion S_sh = Finset.Icc 1 N₁ := by
    ext n; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico, Finset.mem_Icc, S_sh]
    constructor
    · rintro ⟨i, _, hlo, hhi⟩; exact ⟨Nat.one_le_two_pow.trans hlo, by omega⟩
    · rintro ⟨hn1, hn_hi⟩
      set i := Nat.log 2 n
      have hi_le : i ≤ I₀ := Nat.log_mono_right hn_hi
      have hlo : 2 ^ i ≤ n := Nat.pow_log_le_self 2 (Nat.ne_of_gt hn1)
      have hhi : n < 2 ^ (i + 1) :=
        (Nat.log_lt_iff_lt_pow one_lt_two (Nat.ne_of_gt hn1)).mp (lt_add_one i)
      exact ⟨i, by omega, hlo, lt_min (by omega) hhi⟩
  have hdisj_sh : (Finset.range (I₀ + 1) : Set ℕ).PairwiseDisjoint S_sh := by
    intro i₁ _ i₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro n h₁ h₂
    rw [Finset.mem_Ico] at h₁ h₂
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have := Nat.pow_le_pow_right two_pos hlt; omega
    · exact hne rfl
    · have := Nat.pow_le_pow_right two_pos hgt; omega
  have hshell_bound : ∀ i ∈ Finset.range (I₀ + 1),
      (∫ t in N..(2 * N), ‖∑ n ∈ S_sh i, g n * clippedInnerSum U α t Δ n‖ ^ 2) ≤
        131072 * (1 + C₅ ^ 2) * L ^ 55 * t1Maj Δ N U q := by
    intro i hi_mem
    have hi_le : i ≤ I₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
    set V : ℕ := 2 ^ i
    have hV1 : 1 ≤ V := Nat.one_le_two_pow
    have hVi_le : V ≤ N₁ :=
      (Nat.pow_le_pow_right two_pos hi_le).trans (Nat.pow_log_le_self 2 (Nat.ne_of_gt hN₁_pos))
    have hV_NU : (V : ℝ) ≤ 5 * N / (2 * U) := (Nat.cast_le.mpr hVi_le).trans hN₁_NU
    have hi1_L : ((i + 1 : ℕ) : ℝ) ≤ L :=
      (Nat.cast_le.mpr (Nat.add_le_add_right hi_le 1)).trans hI₀_L
    let blk : ℕ → ℕ → Finset ℕ := fun k r ↦ Finset.Ico (V + r * 2 ^ k) (V + (r + 1) * 2 ^ k)
    have hint_blk : ∀ k r : ℕ, IntervalIntegrable
        (fun t ↦ ‖∑ n ∈ blk k r, g n * unclippedInnerSum α t Δ n‖ ^ 2) volume N (2 * N) :=
      fun k r ↦ intervalIntegrable_norm_sum_unclipped_sq g α Δ N hN0 (blk k r)
    have hint_k : ∀ k ∈ Finset.range (i + 1), IntervalIntegrable
        (fun t ↦ ∑ r ∈ Finset.range (2 ^ (i - k)),
          ‖∑ n ∈ blk k r, g n * unclippedInnerSum α t Δ n‖ ^ 2) volume N (2 * N) := fun k _ ↦
      (show (fun t ↦ ∑ r ∈ Finset.range (2 ^ (i - k)),
        ‖∑ n ∈ blk k r, g n * unclippedInnerSum α t Δ n‖ ^ 2) =
        ∑ r ∈ Finset.range (2 ^ (i - k)), fun t ↦
          ‖∑ n ∈ blk k r, g n * unclippedInnerSum α t Δ n‖ ^ 2 by ext t; simp) ▸
        IntervalIntegrable.sum _ fun r _ ↦ hint_blk k r
    have hint_rhs_i : IntervalIntegrable (fun t ↦ 2 * ((i + 1 : ℕ) : ℝ) *
        ∑ k ∈ Finset.range (i + 1), ∑ r ∈ Finset.range (2 ^ (i - k)),
          ‖∑ n ∈ blk k r, g n * unclippedInnerSum α t Δ n‖ ^ 2) volume N (2 * N) :=
      ((show (fun t ↦ ∑ k ∈ Finset.range (i + 1), ∑ r ∈ Finset.range (2 ^ (i - k)),
        ‖∑ n ∈ blk k r, g n * unclippedInnerSum α t Δ n‖ ^ 2) =
        ∑ k ∈ Finset.range (i + 1), fun t ↦ ∑ r ∈ Finset.range (2 ^ (i - k)),
          ‖∑ n ∈ blk k r, g n * unclippedInnerSum α t Δ n‖ ^ 2 by ext t; simp) ▸
        IntervalIntegrable.sum _ hint_k).const_mul (2 * ((i + 1 : ℕ) : ℝ))
    have hk_bound : ∀ k ∈ Finset.range (i + 1),
        (∑ r ∈ Finset.range (2 ^ (i - k)),
          ∫ t in N..(2 * N), ‖∑ n ∈ blk k r, g n * unclippedInnerSum α t Δ n‖ ^ 2) ≤
          65536 * (1 + C₅ ^ 2) * L ^ 53 * t1Maj Δ N U q := by
      intro k hk_mem
      have hk_le : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
      have hsub_blk : ∀ r ∈ Finset.range (2 ^ (i - k)), blk k r ⊆ Finset.Ico V (2 * V) := by
        intro r hr n hn; rw [Finset.mem_range] at hr; rw [Finset.mem_Ico] at hn ⊢
        have hr_hi : (r + 1) * 2 ^ k ≤ V :=
          (Nat.mul_le_mul_right _ hr).trans_eq (by rw [← pow_add, Nat.sub_add_cancel hk_le])
        omega
      have hdisj_blk : (Finset.range (2 ^ (i - k)) : Set ℕ).PairwiseDisjoint (blk k) := by
        intro r₁ _ r₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro n h₁ h₂
        rw [Finset.mem_Ico] at h₁ h₂
        rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
        · have : (r₁ + 1) * 2 ^ k ≤ r₂ * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) hlt
          omega
        · exact hne rfl
        · have : (r₂ + 1) * 2 ^ k ≤ r₁ * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) hgt
          omega
      have hrf := sum_disjoint_blocks_unclipped_sq_le hC₅ hC₅_bd hg hq1 hcop hα hqΔ hΔN hΔU
        hV1 hV_NU hsub_blk hdisj_blk
      have hrhs_rf : (65536 * 20 ^ 53 : ℝ) * (1 + C₅ ^ 2) * Real.log N ^ (53 : ℝ) *
          (Δ * N * (Δ * (q : ℝ) ^ (-1 / 2 : ℝ) + ((q : ℝ) * Δ) ^ (1 / 2 : ℝ)) +
            Δ ^ 2 * (N / U) ^ 2 + Δ ^ 3) =
          65536 * (1 + C₅ ^ 2) * L ^ 53 * t1Maj Δ N U q := by
        rw [Real.rpow_ofNat, ← hL_def]; dsimp [t1Maj]; ring
      rwa [hrhs_rf] at hrf
    calc ∫ t in N..(2 * N), ‖∑ n ∈ S_sh i, g n * clippedInnerSum U α t Δ n‖ ^ 2
        ≤ ∫ t in N..(2 * N), (2 * ((i + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (i + 1),
            ∑ r ∈ Finset.range (2 ^ (i - k)),
              ‖∑ n ∈ blk k r, g n * unclippedInnerSum α t Δ n‖ ^ 2) :=
          intervalIntegral.integral_mono_on (by linarith)
            (intervalIntegrable_norm_sum_clipped_sq g U α Δ N hN0 (S_sh i))
            hint_rhs_i fun t _ ↦ shell_clipped_pointwise_le g hM1_pos hM_le hVi_le
      _ = 2 * ((i + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (i + 1),
            ∑ r ∈ Finset.range (2 ^ (i - k)),
              ∫ t in N..(2 * N), ‖∑ n ∈ blk k r, g n * unclippedInnerSum α t Δ n‖ ^ 2 := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hint_k]
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact intervalIntegral.integral_finsetSum fun r _ ↦ hint_blk k r
      _ ≤ 2 * ((i + 1 : ℕ) : ℝ) * ∑ _k ∈ Finset.range (i + 1),
            (65536 * (1 + C₅ ^ 2) * L ^ 53 * t1Maj Δ N U q) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hk_bound) (by positivity)
      _ = 2 * ((i + 1 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) *
            (65536 * (1 + C₅ ^ 2) * L ^ 53 * t1Maj Δ N U q) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ 2 * L * L * (65536 * (1 + C₅ ^ 2) * L ^ 53 * t1Maj Δ N U q) := by
          have hsq_i : 2 * ((i + 1 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) ≤ 2 * L * L :=
            mul_le_mul (mul_le_mul_of_nonneg_left hi1_L zero_le_two) hi1_L
              (Nat.cast_nonneg _) (by positivity)
          have hMik0 := (t1Maj_pos U hq1 hΔ1 hN0).le
          exact mul_le_mul_of_nonneg_right hsq_i (by positivity)
      _ = 131072 * (1 + C₅ ^ 2) * L ^ 55 * t1Maj Δ N U q := by ring
  have hint_sh : ∀ i ∈ Finset.range (I₀ + 1), IntervalIntegrable
      (fun t ↦ ‖∑ n ∈ S_sh i, g n * clippedInnerSum U α t Δ n‖ ^ 2) volume N (2 * N) :=
    fun i _ ↦ intervalIntegrable_norm_sum_clipped_sq g U α Δ N hN0 (S_sh i)
  have hint_rhs_all : IntervalIntegrable (fun t ↦ ((I₀ + 1 : ℕ) : ℝ) *
      ∑ i ∈ Finset.range (I₀ + 1), ‖∑ n ∈ S_sh i, g n * clippedInnerSum U α t Δ n‖ ^ 2)
      volume N (2 * N) :=
    ((show (fun t ↦ ∑ i ∈ Finset.range (I₀ + 1),
      ‖∑ n ∈ S_sh i, g n * clippedInnerSum U α t Δ n‖ ^ 2) =
      ∑ i ∈ Finset.range (I₀ + 1), fun t ↦
        ‖∑ n ∈ S_sh i, g n * clippedInnerSum U α t Δ n‖ ^ 2 by ext t; simp) ▸
      IntervalIntegrable.sum _ hint_sh).const_mul ((I₀ + 1 : ℕ) : ℝ)
  calc ∫ t in N..(2 * N), ‖∑ n ∈ Finset.Icc 1 N₁, g n * clippedInnerSum U α t Δ n‖ ^ 2
      ≤ ∫ t in N..(2 * N), (((I₀ + 1 : ℕ) : ℝ) *
          ∑ i ∈ Finset.range (I₀ + 1),
            ‖∑ n ∈ S_sh i, g n * clippedInnerSum U α t Δ n‖ ^ 2) := by
        refine intervalIntegral.integral_mono_on (by linarith)
          (intervalIntegrable_norm_sum_clipped_sq g U α Δ N hN0 (Finset.Icc 1 N₁))
          hint_rhs_all fun t _ ↦ ?_
        rw [← hbiU_sh, Finset.sum_biUnion hdisj_sh]
        exact (norm_sum_sq_le_card_mul_sum_norm_sq (Finset.range (I₀ + 1)) _).trans_eq
          (by rw [Finset.card_range])
    _ = ((I₀ + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (I₀ + 1),
          ∫ t in N..(2 * N), ‖∑ n ∈ S_sh i, g n * clippedInnerSum U α t Δ n‖ ^ 2 := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hint_sh]
    _ ≤ ((I₀ + 1 : ℕ) : ℝ) * ∑ _i ∈ Finset.range (I₀ + 1),
          (131072 * (1 + C₅ ^ 2) * L ^ 55 * t1Maj Δ N U q) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hshell_bound) (Nat.cast_nonneg _)
    _ = ((I₀ + 1 : ℕ) : ℝ) * ((I₀ + 1 : ℕ) : ℝ) *
          (131072 * (1 + C₅ ^ 2) * L ^ 55 * t1Maj Δ N U q) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ L * L * (131072 * (1 + C₅ ^ 2) * L ^ 55 * t1Maj Δ N U q) := by
        have hsq_I : ((I₀ + 1 : ℕ) : ℝ) * ((I₀ + 1 : ℕ) : ℝ) ≤ L * L :=
          mul_le_mul hI₀_L hI₀_L (Nat.cast_nonneg _) hL_pos.le
        have hMik0 := (t1Maj_pos U hq1 hΔ1 hN0).le
        exact mul_le_mul_of_nonneg_right hsq_I (by positivity)
    _ = 131072 * (1 + C₅ ^ 2) * L ^ 57 * t1Maj Δ N U q := by ring

/-- **Super-window Type I bilinear short-interval dispersion bound ($\Delta < U$)**. -/
theorem exists_dyadicBilinearExpSumMeanSquare_le_of_lt :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (g : ℕ → ℂ) (α Δ N U : ℝ) (a : ℤ) (q : ℕ),
        IsDivisorPowerBounded 5 g → 1 ≤ q → Nat.Coprime a.natAbs q →
        |α - (a : ℝ) / q| ≤ ((q : ℝ) ^ 2)⁻¹ → (q : ℝ) < Δ → Δ < N / 2 → Δ < U →
        dyadicBilinearExpSumMeanSquare g α Δ N U ≤
          C₂ * Real.log N ^ (57 : ℝ) *
            (Δ * N * (Δ * (q : ℝ) ^ (-1 / 2 : ℝ) + ((q : ℝ) * Δ) ^ (1 / 2 : ℝ)) +
              Δ ^ 2 * (N / U) ^ 2 + Δ ^ 3) := by
  obtain ⟨C₅, hC₅, hC₅_bd⟩ := exists_zeta_pow_five_le_mul_rpow_quarter
  set C₂ : ℝ := (524288 * 20 ^ 57 : ℝ) * (1 + C₅ ^ 2)
  refine ⟨C₂, by positivity, fun g α Δ N U a q hg hq1 hcop hα hqΔ hΔN hΔU ↦ ?_⟩
  have hqR : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq1
  have hΔ1 : 1 < Δ := hqR.trans_lt hqΔ
  have hΔ_pos : 0 < Δ := zero_lt_one.trans hΔ1
  have hU1 : 1 < U := hΔ1.trans hΔU
  have hU_ge : 1 / 2 ≤ U := by linarith
  have hN2 : 2 < N := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by linarith)
  by_cases hemp : ⌊2 * U⌋₊ < ⌈U⌉₊ ∨ ⌊2 * N + Δ⌋₊ < ⌈U⌉₊
  · rw [dyadicBilinear_eq_zero_of_empty_or_gt g α Δ N U hN0 hemp]
    positivity
  · have hemp' : ⌈U⌉₊ ≤ ⌊2 * U⌋₊ ∧ ⌈U⌉₊ ≤ ⌊2 * N + Δ⌋₊ :=
      ⟨not_lt.mp fun h ↦ hemp (Or.inl h), not_lt.mp fun h ↦ hemp (Or.inr h)⟩
    set N₁ := ⌊2 * N + Δ⌋₊ / ⌈U⌉₊
    have hM1_pos : 1 ≤ ⌈U⌉₊ := Nat.ceil_pos.mpr (zero_lt_one.trans hU1)
    have hN₁_pos : 1 ≤ N₁ := Nat.div_pos hemp'.2 hM1_pos
    obtain ⟨hN₁_NU, hN₁_le_5N⟩ := nat_div_ceil_le_five_mul hΔ_pos hΔN (zero_lt_one.trans hU1) hU_ge
    have hlogN₁_raw : 1 + Real.log N₁ ≤ 20 * Real.log N :=
      (log_bound_aux hN2 (Nat.one_le_cast.mpr hN₁_pos) (by linarith)).trans (by linarith)
    have hI₀_raw : ((Nat.log 2 N₁ + 1 : ℕ) : ℝ) ≤ 20 * Real.log N := by
      have h := nat_log_two_add_two_le hN2 hN₁_pos (by linarith)
      push_cast at h ⊢; linarith
    have hrhs_eq : C₂ * Real.log N ^ (57 : ℝ) *
        (Δ * N * (Δ * (q : ℝ) ^ (-1 / 2 : ℝ) + ((q : ℝ) * Δ) ^ (1 / 2 : ℝ)) +
          Δ ^ 2 * (N / U) ^ 2 + Δ ^ 3) =
        524288 * (1 + C₅ ^ 2) * (20 * Real.log N) ^ 57 * t1Maj Δ N U q := by
      rw [Real.rpow_ofNat]; dsimp [C₂, t1Maj]; ring
    rw [dyadicBilinear_eq_integral_innerBilinearSum g hN0 hU_ge, hrhs_eq]
    obtain ⟨L, hL_def⟩ : ∃ L : ℝ, 20 * Real.log N = L := ⟨_, rfl⟩
    have hL1 : 1 ≤ L := by
      have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlogN : Real.log 2 < Real.log N := Real.log_lt_log zero_lt_two hN2
      rw [← hL_def]; linarith
    have hL_pos : 0 < L := zero_lt_one.trans_le hL1
    have hlogN₁ : 1 + Real.log N₁ ≤ L := hL_def ▸ hlogN₁_raw
    have hI₀_L : ((Nat.log 2 N₁ + 1 : ℕ) : ℝ) ≤ L := hL_def ▸ hI₀_raw
    rw [hL_def]
    have hg_pw : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ) :=
      (isDivisorPowerBounded_iff 5 g).mp hg
    have hstrip := integral_norm_sum_stripErr_sq_le (α := α) hg_pw hq1 hΔ1 hN0 hΔU
      hM1_pos hemp'.1 hN₁_pos hN₁_NU hL1 hlogN₁
    have hclip := integral_norm_sum_clippedInnerSum_sq_le hC₅ hC₅_bd hg hq1 hcop hα hqΔ hΔN
      hΔU hM1_pos hemp'.1 hN₁_pos hN₁_NU hL_def hL1 hI₀_L
    have hint_lhs : IntervalIntegrable
        (fun t ↦ ‖∑ n ∈ Finset.Icc 1 N₁, g n * innerBilinearSum U α t Δ n‖ ^ 2)
        volume N (2 * N) :=
      intervalIntegrable_norm_sum_mul_sq g (Finset.Icc 1 N₁)
        (fun n t ↦ innerBilinearSum U α t Δ n)
        (fun n _ ↦ measurable_innerBilinearSum U α Δ n)
        (fun n _ t _ ↦ norm_innerBilinearSum_le_two_mul_add_one U α t Δ n)
    have hint_c : IntervalIntegrable
        (fun t ↦ ‖∑ n ∈ Finset.Icc 1 N₁, g n * clippedInnerSum U α t Δ n‖ ^ 2)
        volume N (2 * N) :=
      intervalIntegrable_norm_sum_clipped_sq g U α Δ N hN0 (Finset.Icc 1 N₁)
    have hint_s : IntervalIntegrable
        (fun t ↦ ‖∑ n ∈ Finset.Icc 1 N₁, g n * stripErr U α t Δ n‖ ^ 2)
        volume N (2 * N) :=
      intervalIntegrable_norm_sum_stripErr_sq g U α Δ N hN0 hΔ1 N₁
    have hL25_57 : L ^ 25 ≤ L ^ 57 := pow_le_pow_right₀ hL1 (by omega)
    have hMik0 := (t1Maj_pos U hq1 hΔ1 hN0).le
    have hstrip_up : 256 * L ^ 25 * t1Maj Δ N U q ≤
        256 * (1 + C₅ ^ 2) * L ^ 57 * t1Maj Δ N U q := by
      calc 256 * L ^ 25 * t1Maj Δ N U q
          ≤ 256 * L ^ 57 * t1Maj Δ N U q :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hL25_57 (by positivity)) hMik0
        _ = (256 * 1) * (L ^ 57 * t1Maj Δ N U q) := by ring
        _ ≤ (256 * (1 + C₅ ^ 2)) * (L ^ 57 * t1Maj Δ N U q) :=
            mul_le_mul_of_nonneg_right (by linarith [sq_nonneg C₅]) (by positivity)
        _ = 256 * (1 + C₅ ^ 2) * L ^ 57 * t1Maj Δ N U q := by ring
    calc ∫ t in N..(2 * N), ‖∑ n ∈ Finset.Icc 1 N₁, g n * innerBilinearSum U α t Δ n‖ ^ 2
        ≤ ∫ t in N..(2 * N),
            (2 * ‖∑ n ∈ Finset.Icc 1 N₁, g n * clippedInnerSum U α t Δ n‖ ^ 2 +
              2 * ‖∑ n ∈ Finset.Icc 1 N₁, g n * stripErr U α t Δ n‖ ^ 2) := by
          refine intervalIntegral.integral_mono_on (by linarith) hint_lhs
            ((hint_c.const_mul 2).add (hint_s.const_mul 2)) fun t _ ↦ ?_
          have hadd : (∑ n ∈ Finset.Icc 1 N₁, g n * innerBilinearSum U α t Δ n) =
              (∑ n ∈ Finset.Icc 1 N₁, g n * clippedInnerSum U α t Δ n) +
              (∑ n ∈ Finset.Icc 1 N₁, g n * stripErr U α t Δ n) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            dsimp [stripErr]; ring
          rw [hadd]
          exact norm_add_sq_le_two_mul _ _
      _ = 2 * (∫ t in N..(2 * N),
            ‖∑ n ∈ Finset.Icc 1 N₁, g n * clippedInnerSum U α t Δ n‖ ^ 2) +
          2 * (∫ t in N..(2 * N),
            ‖∑ n ∈ Finset.Icc 1 N₁, g n * stripErr U α t Δ n‖ ^ 2) := by
          rw [intervalIntegral.integral_add (hint_c.const_mul 2) (hint_s.const_mul 2),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ ≤ 2 * (131072 * (1 + C₅ ^ 2) * L ^ 57 * t1Maj Δ N U q) +
            2 * (256 * (1 + C₅ ^ 2) * L ^ 57 * t1Maj Δ N U q) :=
          add_le_add (mul_le_mul_of_nonneg_left hclip zero_le_two)
            (mul_le_mul_of_nonneg_left (hstrip.trans hstrip_up) zero_le_two)
      _ = (262656 * (1 + C₅ ^ 2)) * (L ^ 57 * t1Maj Δ N U q) := by ring
      _ ≤ (524288 * (1 + C₅ ^ 2)) * (L ^ 57 * t1Maj Δ N U q) :=
          mul_le_mul_of_nonneg_right (by linarith [sq_nonneg C₅]) (by positivity)
      _ = 524288 * (1 + C₅ ^ 2) * L ^ 57 * t1Maj Δ N U q := by ring

end CircleMethod
