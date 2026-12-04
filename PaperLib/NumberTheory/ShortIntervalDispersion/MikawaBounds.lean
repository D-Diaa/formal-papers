module

public import PaperLib.NumberTheory.ShortIntervalDispersion.Defs

import PaperLib.NumberTheory.ShortIntervalDispersion.BilinearBound
import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum
import PaperLib.NumberTheory.ShortIntervalDispersion.DivisorPowerMoments
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.Floor

/-!
# Mikawa's Bilinear and Log-Weighted Short-Interval Dispersion Bounds

Proves Mikawa's Type I bilinear short-interval dispersion bound (Mikawa 1991, Lemma 6), Mikawa's
log-weighted bilinear short-interval dispersion bound (Mikawa 1991, Lemma 8), and their
constant-weight specializations, alongside the sub-unit base case and hypothesis-sharpness
counterexamples.

## Main results

- `CircleMethod.exists_dyadicBilinearExpSumMeanSquare_le`: Mikawa (1991), Lemma 6 (Type I
  bilinear short-interval dispersion bound for $J_1$).
- `CircleMethod.exists_dyadicWeightedBilinearExpSumMeanSquare_le`: Mikawa (1991), Lemma 8
  (log-weighted bilinear short-interval dispersion bound for $J_3$ on $0 < U < \Delta$).
- `CircleMethod.exists_dyadicBilinearExpSumMeanSquare_const_one_le`: unweighted Type I
  specialization ($g = 1$).
- `CircleMethod.exists_dyadicWeightedBilinearExpSumMeanSquare_const_one_le`: constant-$1$ outer
  weight specialization on $1 < U < \Delta$ deduced via `CircleMethod.logTwoIndicator`.
- `CircleMethod.dyadicWeightedBilinearExpSumMeanSquare_le_of_lt_one`: sub-unit base case
  ($0 < U < 1$).
- `CircleMethod.not_exists_bilinear_bound_without_divisor_bound`,
  `CircleMethod.not_exists_weighted_bound_without_log_bound`,
  `CircleMethod.not_exists_bilinear_bound_at_N_eq_one`: sharpness counterexamples showing that
  neither `IsDivisorPowerBounded 5 g`, `IsLogBounded f`, nor $\Delta < N / 2$ can be dropped.

## References

- H. Mikawa, *On prime twins*, Tsukuba J. Math. **15** (1991), 19--29, Lemmas 6 and 8.
- H. L. Montgomery, *Topics in Multiplicative Number Theory*, Lecture Notes in Mathematics,
  Vol. 227, Springer-Verlag (1971).
- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge University Press (2006).
-/

public section

namespace CircleMethod

open Complex Finset MeasureTheory Real
open scoped ArithmeticFunction.zeta

/-! ### Sub-unit base case and hypothesis-sharpness counterexamples -/

/-- Mikawa's log-weighted dispersion inequality in the sub-unit regime $0 < U < 1$: since
`IsLogBounded f` forces $f(1) = 0$ and $\lfloor 2U \rfloor_+ \le 1$, the left-hand side vanishes
identically while the right-hand side is nonnegative for $C_0 \ge 0$, $1 \le q < \Delta < N / 2$,
and $0 < U$. -/
theorem dyadicWeightedBilinearExpSumMeanSquare_le_of_lt_one {f g : ℕ → ℂ} {α Δ N U C₀ : ℝ}
    {q : ℕ} (hf : IsLogBounded f) (hC₀ : 0 ≤ C₀) (hq1 : 1 ≤ q) (hqΔ : (q : ℝ) < Δ)
    (hΔN : Δ < N / 2) (hU0 : 0 < U) (hU1 : U < 1) :
    dyadicWeightedBilinearExpSumMeanSquare f g α Δ N U ≤
      C₀ * Δ * N * Real.log N ^ (1 : ℝ) * (U + Δ / (q : ℝ) + Δ / U + (q : ℝ)) := by
  rw [dyadicWeightedBilinearExpSumMeanSquare_eq_zero_of_lt_one hf g α Δ N hU1]
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hΔ_pos : 0 < Δ := (zero_lt_one.trans_le hqR).trans hqΔ
  have hN_gt : 2 < N := by linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  positivity

private lemma one_le_dyadicBilinear_const_one {N : ℕ} (hN : 1 ≤ N) :
    (1 : ℝ) ≤ dyadicBilinearExpSumMeanSquare (fun _ ↦ 1) 0 2 (N : ℝ) 1 := by
  set c₁ : ℕ → ℂ := fun k ↦
    ∑ p ∈ k.divisorsAntidiagonal with ⌈(1 : ℝ)⌉₊ ≤ p.1 ∧ p.1 ≤ ⌊2 * (1 : ℝ)⌋₊, (1 : ℂ)
  change (1 : ℝ) ≤ ∫ t in (N : ℝ)..(2 * (N : ℝ)), ‖shortIntervalExpSum c₁ 0 t 2‖ ^ 2
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_norm_shortIntervalExpSum_sq c₁ 0 2 (N : ℝ) ((N : ℝ) + 1 / 2))
    (intervalIntegrable_norm_shortIntervalExpSum_sq c₁ 0 2 ((N : ℝ) + 1 / 2) (2 * (N : ℝ)))
  have hN1 : (N : ℝ) + 1 / 2 ≤ 2 * (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have htail :
      0 ≤ ∫ t in ((N : ℝ) + 1 / 2)..(2 * (N : ℝ)), ‖shortIntervalExpSum c₁ 0 t 2‖ ^ 2 :=
    intervalIntegral.integral_nonneg hN1 fun _ _ ↦ sq_nonneg _
  have hpt : ∀ t ∈ Set.Icc (N : ℝ) ((N : ℝ) + 1 / 2),
      (2 : ℝ) ≤ ‖shortIntervalExpSum c₁ 0 t 2‖ ^ 2 := by
    intro t ht
    have ht0 : 0 ≤ t := (Nat.cast_nonneg N).trans ht.1
    have hfl1 : ⌊t⌋₊ = N := (Nat.floor_eq_iff ht0).mpr ⟨ht.1, by linarith [ht.2]⟩
    have hfl2 : ⌊t + 2⌋₊ = N + 2 := (Nat.floor_eq_iff (by linarith)).mpr
      ⟨by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩
    have hc1 : 1 ≤ (#{p ∈ (N + 1).divisorsAntidiagonal |
        ⌈(1 : ℝ)⌉₊ ≤ p.1 ∧ p.1 ≤ ⌊2 * (1 : ℝ)⌋₊} : ℕ) := by
      refine Finset.card_pos.mpr ⟨(1, N + 1), Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
      · exact Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul (N + 1), Nat.succ_ne_zero N⟩
      · norm_num
      · norm_num
    have hc2 : 1 ≤ (#{p ∈ (N + 2).divisorsAntidiagonal |
        ⌈(1 : ℝ)⌉₊ ≤ p.1 ∧ p.1 ≤ ⌊2 * (1 : ℝ)⌋₊} : ℕ) := by
      refine Finset.card_pos.mpr ⟨(1, N + 2), Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
      · exact Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul (N + 2), Nat.succ_ne_zero _⟩
      · norm_num
      · norm_num
    have hpair : Finset.Ioc N (N + 2) = {N + 1, N + 2} := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]; omega
    set k₁ : ℕ := #{p ∈ (N + 1).divisorsAntidiagonal |
      ⌈(1 : ℝ)⌉₊ ≤ p.1 ∧ p.1 ≤ ⌊2 * (1 : ℝ)⌋₊}
    set k₂ : ℕ := #{p ∈ (N + 2).divisorsAntidiagonal |
      ⌈(1 : ℝ)⌉₊ ≤ p.1 ∧ p.1 ≤ ⌊2 * (1 : ℝ)⌋₊}
    have hval : shortIntervalExpSum c₁ 0 t 2 = ((k₁ + k₂ : ℕ) : ℂ) := by
      rw [shortIntervalExpSum_zero_freq, hfl1, hfl2, hpair, Finset.sum_pair (by omega)]
      dsimp [c₁, k₁, k₂]
      simp only [Finset.sum_const, nsmul_one, Nat.cast_add]
    have hge2 : (2 : ℝ) ≤ ‖shortIntervalExpSum c₁ 0 t 2‖ := by
      rw [hval, Complex.norm_natCast]
      exact_mod_cast Nat.add_le_add hc1 hc2
    nlinarith
  have hmono := intervalIntegral.integral_mono_on (μ := volume)
    (by linarith : (N : ℝ) ≤ (N : ℝ) + 1 / 2)
    (continuous_const.intervalIntegrable _ _)
    (intervalIntegrable_norm_shortIntervalExpSum_sq c₁ 0 2 (N : ℝ) ((N : ℝ) + 1 / 2))
    (f := fun _ ↦ (2 : ℝ)) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith

private lemma norm_sq_le_dyadicBilinear_const {N : ℕ} (hN : 1 ≤ N) (z : ℂ) :
    ‖z‖ ^ 2 ≤ dyadicBilinearExpSumMeanSquare (fun _ ↦ z) 0 2 (N : ℝ) 1 := by
  have hscale : dyadicBilinearExpSumMeanSquare (fun _ ↦ z) 0 2 (N : ℝ) 1 =
      ‖z‖ ^ 2 * dyadicBilinearExpSumMeanSquare (fun _ ↦ 1) 0 2 (N : ℝ) 1 := by
    rw [dyadicBilinearExpSumMeanSquare_def, dyadicBilinearExpSumMeanSquare_def,
      ← shortIntervalExpSumMeanSquare_const_mul]
    congr 1; funext k; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_one z).symm
  rw [hscale]
  nlinarith [one_le_dyadicBilinear_const_one hN, sq_nonneg ‖z‖]

/-- Sharpness of the divisor-power majorant `IsDivisorPowerBounded 5 g` in Mikawa's bilinear
dispersion bound: without a uniform growth bound on $g$, no constants $F, C_0 \in \mathbb{R}$ can
bound `dyadicBilinearExpSumMeanSquare g α Δ N U` across all $g : \mathbb{N} \to \mathbb{C}$, even at
fixed parameters $q = 1, a = 0, \alpha = 0, \Delta = 2, N = 5, U = 1$. -/
theorem not_exists_bilinear_bound_without_divisor_bound :
    ¬ ∃ F C₀ : ℝ, ∀ (g : ℕ → ℂ) (α Δ N U : ℝ) (a : ℤ) (q : ℕ),
      1 ≤ q → Nat.Coprime a.natAbs q →
      |α - (a : ℝ) / q| ≤ ((q : ℝ) ^ 2)⁻¹ → (q : ℝ) < Δ → Δ < N / 2 → 0 < U →
      dyadicBilinearExpSumMeanSquare g α Δ N U ≤
        C₀ * Real.log N ^ F *
          (Δ * N * (Δ * (q : ℝ) ^ (-1 / 2 : ℝ) + ((q : ℝ) * Δ) ^ (1 / 2 : ℝ)) +
            Δ ^ 2 * (N / U) ^ 2 + Δ ^ 3) := by
  rintro ⟨F, C₀, hbound⟩
  set R : ℝ := C₀ * Real.log 5 ^ F *
    (2 * 5 * (2 * ((1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) + (((1 : ℕ) : ℝ) * 2) ^ (1 / 2 : ℝ)) +
      2 ^ 2 * (5 / 1) ^ 2 + 2 ^ 3)
  set M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by positivity
  have hle := hbound (fun _ ↦ (M : ℂ)) 0 2 5 1 0 1 le_rfl (by decide)
    (by norm_num) (by norm_num) (by norm_num) one_pos
  have hge := norm_sq_le_dyadicBilinear_const (N := 5) (by decide) (M : ℂ)
  rw [Nat.cast_ofNat, Complex.norm_real, Real.norm_of_nonneg hM_pos.le] at hge
  have hMR : R < M ^ 2 := by
    have hR : R < M := (le_max_left R 0).trans_lt (lt_add_one _)
    have hM1 : 1 ≤ M := le_add_of_nonneg_left (le_max_right R 0)
    nlinarith
  linarith [show C₀ * Real.log 5 ^ F *
    (2 * 5 * (2 * ((1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) + (((1 : ℕ) : ℝ) * 2) ^ (1 / 2 : ℝ)) +
      2 ^ 2 * (5 / 1) ^ 2 + 2 ^ 3) = R from rfl]

/-- Sharpness of the logarithmic bound `IsLogBounded f` in Mikawa's log-weighted dispersion bound:
at $U = 1 < \Delta = 2$, $N = 5$, $q = 1$, $a = 0$, $\alpha = 0$, and $g = 1$ (which satisfies
`IsDivisorPowerBounded 5 g`), scaling $f$ violates the bound for every $F, C_0 \in \mathbb{R}$ once
`IsLogBounded f` is dropped. -/
theorem not_exists_weighted_bound_without_log_bound :
    ¬ ∃ F C₀ : ℝ, ∀ (f g : ℕ → ℂ) (α Δ N U : ℝ) (a : ℤ) (q : ℕ),
      IsDivisorPowerBounded 5 g → 1 ≤ q → Nat.Coprime a.natAbs q →
      |α - (a : ℝ) / q| ≤ ((q : ℝ) ^ 2)⁻¹ → (q : ℝ) < Δ → Δ < N / 2 → 0 < U → U < Δ →
      dyadicWeightedBilinearExpSumMeanSquare f g α Δ N U ≤
        C₀ * Δ * N * Real.log N ^ F * (U + Δ / (q : ℝ) + Δ / U + (q : ℝ)) := by
  rintro ⟨F, C₀, hbound⟩
  set R : ℝ := C₀ * 2 * 5 * Real.log 5 ^ F *
    (1 + 2 / ((1 : ℕ) : ℝ) + 2 / 1 + ((1 : ℕ) : ℝ))
  set M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by positivity
  have hle := hbound (fun _ ↦ (M : ℂ)) (fun _ ↦ 1) 0 2 5 1 0 1
    (isDivisorPowerBounded_const_one (by decide)) le_rfl (by decide)
    (by norm_num) (by norm_num) (by norm_num) one_pos (by norm_num)
  have heq : dyadicWeightedBilinearExpSumMeanSquare (fun _ ↦ (M : ℂ)) (fun _ ↦ 1) 0 2 5 1 =
      dyadicBilinearExpSumMeanSquare (fun _ ↦ (M : ℂ)) 0 2 5 1 := by
    rw [dyadicWeightedBilinearExpSumMeanSquare_def, dyadicBilinearExpSumMeanSquare_def]
    congr 1; funext k
    exact Finset.sum_congr rfl fun _ _ ↦ mul_one _
  have hge := norm_sq_le_dyadicBilinear_const (N := 5) (by decide) (M : ℂ)
  rw [Nat.cast_ofNat, Complex.norm_real, Real.norm_of_nonneg hM_pos.le, ← heq] at hge
  have hMR : R < M ^ 2 := by
    have hR : R < M := (le_max_left R 0).trans_lt (lt_add_one _)
    have hM1 : 1 ≤ M := le_add_of_nonneg_left (le_max_right R 0)
    nlinarith
  linarith [show C₀ * 2 * 5 * Real.log 5 ^ F *
    (1 + 2 / ((1 : ℕ) : ℝ) + 2 / 1 + ((1 : ℕ) : ℝ)) = R from rfl]

/-- Sharpness of the short-interval condition $\Delta < N / 2$: if $\Delta < N / 2$ is omitted
(allowing $N = 1$ with $q = 1 < \Delta = 2$), then for every $F > 0$ and every $C_0 \in \mathbb{R}$,
$\log N ^ F = (\log 1)^F = 0$ makes the right-hand side vanish whereas
`dyadicBilinearExpSumMeanSquare (fun _ ↦ 1) 0 2 1 1 ≥ 1`. -/
theorem not_exists_bilinear_bound_at_N_eq_one {F : ℝ} (hF : 0 < F) :
    ¬ ∃ C₀ : ℝ, ∀ (g : ℕ → ℂ) (α Δ N U : ℝ) (a : ℤ) (q : ℕ),
      IsDivisorPowerBounded 5 g → 1 ≤ q → Nat.Coprime a.natAbs q →
      |α - (a : ℝ) / q| ≤ ((q : ℝ) ^ 2)⁻¹ → (q : ℝ) < Δ → 1 ≤ N → 0 < U →
      dyadicBilinearExpSumMeanSquare g α Δ N U ≤
        C₀ * Real.log N ^ F *
          (Δ * N * (Δ * (q : ℝ) ^ (-1 / 2 : ℝ) + ((q : ℝ) * Δ) ^ (1 / 2 : ℝ)) +
            Δ ^ 2 * (N / U) ^ 2 + Δ ^ 3) := by
  rintro ⟨C₀, hbound⟩
  have hle := hbound (fun _ ↦ 1) 0 2 1 1 0 1
    (isDivisorPowerBounded_const_one (by decide)) le_rfl (by decide)
    (by norm_num) (by norm_num) le_rfl one_pos
  have hge := one_le_dyadicBilinear_const_one (N := 1) le_rfl
  rw [Nat.cast_one] at hge
  rw [Real.log_one, Real.zero_rpow hF.ne', mul_zero, zero_mul] at hle
  linarith

/-! ### Elementary helpers for Mikawa's log-weighted bilinear bound (Lemma 8) -/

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

private lemma norm_sum_sq_le_card_mul_sum_norm_sq {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (#s : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  calc ‖∑ i ∈ s, f i‖ ^ 2
      ≤ (∑ i ∈ s, (1 : ℝ) * ‖f i‖) ^ 2 := by
        simpa only [one_mul] using pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2
    _ ≤ (∑ _i ∈ s, (1 : ℝ) ^ 2) * ∑ i ∈ s, ‖f i‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖f i‖)
    _ = (#s : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by simp

private lemma dyadicWeightedBilinear_eq_zero_of_empty_or_gt (f g : ℕ → ℂ) (α Δ N U : ℝ)
    (hN : 0 ≤ N) (h : ⌊2 * U⌋₊ < ⌈U⌉₊ ∨ ⌊2 * N + Δ⌋₊ < ⌈U⌉₊) :
    dyadicWeightedBilinearExpSumMeanSquare f g α Δ N U = 0 := by
  rw [dyadicWeightedBilinearExpSumMeanSquare_def]
  have hcongr := shortIntervalExpSumMeanSquare_congr
    (c₁ := fun k ↦ ∑ p ∈ k.divisorsAntidiagonal with ⌈U⌉₊ ≤ p.1 ∧ p.1 ≤ ⌊2 * U⌋₊,
      f p.1 * g p.2)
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

private noncomputable def prodInd (k : ℕ) (Δ t : ℝ) : ℝ :=
  if (k : ℝ) - Δ ≤ t ∧ t < (k : ℝ) then 1 else 0

private lemma measurable_prodInd (k : ℕ) (Δ : ℝ) : Measurable (prodInd k Δ) :=
  Measurable.ite
    ((measurableSet_le measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const))
    measurable_const measurable_const

private lemma intervalIntegrable_prodInd_mul (k₁ k₂ : ℕ) (Δ a b : ℝ) :
    IntervalIntegrable (fun t ↦ prodInd k₁ Δ t * prodInd k₂ Δ t) volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    ((measurable_prodInd k₁ Δ).mul (measurable_prodInd k₂ Δ)).aestronglyMeasurable ?_
  filter_upwards with t
  dsimp [prodInd]
  split_ifs <;> simp

private noncomputable def overlapWt (Δ N : ℝ) (m n₁ n₂ : ℕ) : ℝ :=
  ∫ t in N..(2 * N), prodInd (m * n₁) Δ t * prodInd (m * n₂) Δ t

private lemma overlapWt_eq {Δ N : ℝ} (hN : 0 ≤ N) (m n₁ n₂ : ℕ) :
    overlapWt Δ N m n₁ n₂ =
      max 0 (min (2 * N) (min ((m * n₁ : ℕ) : ℝ) ((m * n₂ : ℕ) : ℝ)) -
        max N (max (((m * n₁ : ℕ) : ℝ) - Δ) (((m * n₂ : ℕ) : ℝ) - Δ))) := by
  set k₁ : ℝ := ((m * n₁ : ℕ) : ℝ)
  set k₂ : ℝ := ((m * n₂ : ℕ) : ℝ)
  set a : ℝ := max (k₁ - Δ) (k₂ - Δ)
  set b : ℝ := min k₁ k₂
  set A : ℝ := max N a
  set B : ℝ := min (2 * N) b
  have hind : (fun t ↦ prodInd (m * n₁) Δ t * prodInd (m * n₂) Δ t) =
      Set.indicator (Set.Ico a b) (fun _ ↦ (1 : ℝ)) := by
    ext t
    simp only [prodInd, Set.indicator_apply, Set.mem_Ico, a, b, k₁, k₂, max_le_iff, lt_min_iff]
    split_ifs <;> first | (exfalso; tauto) | norm_num
  rw [overlapWt, intervalIntegral.integral_of_le (by linarith : N ≤ 2 * N), hind,
    MeasureTheory.setIntegral_indicator measurableSet_Ico, MeasureTheory.setIntegral_const,
    smul_eq_mul, mul_one, Measure.real]
  have hsub1 : Set.Ioo A B ⊆ Set.Ioc N (2 * N) ∩ Set.Ico a b := by
    intro t ht
    refine ⟨⟨(le_max_left N a).trans_lt ht.1, ht.2.le.trans (min_le_left (2 * N) b)⟩,
      ⟨(le_max_right N a).trans ht.1.le, ht.2.trans_le (min_le_right (2 * N) b)⟩⟩
  have hsub2 : Set.Ioc N (2 * N) ∩ Set.Ico a b ⊆ Set.Icc A B := by
    intro t ⟨⟨hNt, ht2N⟩, ⟨hat, htb⟩⟩
    exact ⟨max_le hNt.le hat, le_min ht2N htb.le⟩
  have hvol : volume (Set.Ioc N (2 * N) ∩ Set.Ico a b) = ENNReal.ofReal (B - A) :=
    le_antisymm
      ((measure_mono hsub2).trans_eq Real.volume_Icc)
      (Real.volume_Ioo.symm.trans_le (measure_mono hsub1))
  rw [hvol]
  rcases le_total 0 (B - A) with hBA | hBA
  · rw [ENNReal.toReal_ofReal hBA, max_eq_right hBA]
  · rw [ENNReal.ofReal_eq_zero.mpr hBA, ENNReal.toReal_zero, max_eq_left hBA]

private lemma overlapWt_nonneg {Δ N : ℝ} (hN : 0 ≤ N) (m n₁ n₂ : ℕ) :
    0 ≤ overlapWt Δ N m n₁ n₂ := by
  rw [overlapWt_eq hN]
  exact le_max_left _ _

private lemma overlapWt_le_delta {Δ N : ℝ} (hN : 0 ≤ N) (hΔ : 0 ≤ Δ) (m n₁ n₂ : ℕ) :
    overlapWt Δ N m n₁ n₂ ≤ Δ := by
  rw [overlapWt_eq hN]
  refine max_le hΔ ?_
  have h1 : min (2 * N) (min ((m * n₁ : ℕ) : ℝ) ((m * n₂ : ℕ) : ℝ)) ≤ ((m * n₁ : ℕ) : ℝ) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h2 : ((m * n₁ : ℕ) : ℝ) - Δ ≤
      max N (max (((m * n₁ : ℕ) : ℝ) - Δ) (((m * n₂ : ℕ) : ℝ) - Δ)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  linarith

private lemma overlapWt_comm (Δ N : ℝ) (m n₁ n₂ : ℕ) :
    overlapWt Δ N m n₁ n₂ = overlapWt Δ N m n₂ n₁ := by
  dsimp [overlapWt]
  exact intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _

private lemma overlapWt_eq_zero_of_le {Δ N : ℝ} (hN : 0 ≤ N) {m n₁ n₂ : ℕ}
    (h : ((m * n₂ : ℕ) : ℝ) ≤ ((m * n₁ : ℕ) : ℝ) - Δ) :
    overlapWt Δ N m n₁ n₂ = 0 := by
  rw [overlapWt_eq hN, max_eq_left]
  have h1 : min (2 * N) (min ((m * n₁ : ℕ) : ℝ) ((m * n₂ : ℕ) : ℝ)) ≤ ((m * n₂ : ℕ) : ℝ) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have h2 : ((m * n₁ : ℕ) : ℝ) - Δ ≤
      max N (max (((m * n₁ : ℕ) : ℝ) - Δ) (((m * n₂ : ℕ) : ℝ) - Δ)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  linarith

/-! ### Abel summation for unimodal weights on integer intervals -/

private lemma abel_sum_Icc (w : ℕ → ℝ) (a : ℕ → ℂ) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    ∑ m ∈ Finset.Icc M₁ M₂, (w m : ℂ) * a m =
      (w M₂ : ℂ) * (∑ m ∈ Finset.Icc M₁ M₂, a m) +
        ∑ j ∈ Finset.Ico M₁ M₂, ((w j - w (j + 1) : ℝ) : ℂ) * (∑ m ∈ Finset.Icc M₁ j, a m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM
  induction d with
  | zero => simp
  | succ d ih =>
    have hle : M₁ ≤ M₁ + d := Nat.le_add_right M₁ d
    have hsucc : M₁ + (d + 1) = (M₁ + d) + 1 := by omega
    rw [hsucc, Finset.sum_Icc_succ_top (by omega), ih hle,
      Finset.sum_Icc_succ_top (a := M₁) (b := M₁ + d) (by omega),
      Finset.sum_Ico_succ_top hle]
    push_cast
    ring

private lemma sum_Ico_sub_succ_eq (w : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (w (j + 1) - w j) = w b - w a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hle : a ≤ a + d := Nat.le_add_right a d
    rw [show a + (d + 1) = (a + d) + 1 by omega, Finset.sum_Ico_succ_top hle, ih hle]
    ring

private lemma exists_unimodal_peak_of_concave {φ : ℕ → ℝ} {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (hconc : ∀ m : ℕ, φ (m + 2) - φ (m + 1) ≤ φ (m + 1) - φ m) :
    ∃ K ∈ Finset.Icc M₁ M₂,
      (∀ m, M₁ ≤ m → m < K → max 0 (φ m) ≤ max 0 (φ (m + 1))) ∧
      (∀ m, K ≤ m → m < M₂ → max 0 (φ (m + 1)) ≤ max 0 (φ m)) := by
  have hdiff_anti : ∀ i j : ℕ, i ≤ j → φ (j + 1) - φ j ≤ φ (i + 1) - φ i := by
    intro i j hij
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep := hconc (i + d)
      have heq1 : i + (d + 1) + 1 = i + d + 2 := by omega
      have heq2 : i + (d + 1) = i + d + 1 := by omega
      rw [heq1, heq2]
      exact hstep.trans (ih (Nat.le_add_right i d))
  have hne : (Finset.Icc M₁ M₂).Nonempty := ⟨M₁, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩
  obtain ⟨K, hK, hKmax⟩ := Finset.exists_max_image (Finset.Icc M₁ M₂) φ hne
  refine ⟨K, hK, fun m hm1 hmK ↦ ?_, fun m hKm hm2 ↦ ?_⟩
  · apply max_le_max_left 0
    by_contra hlt
    push Not at hlt
    have hstep_neg : φ (m + 1) - φ m < 0 := sub_neg.mpr hlt
    have hsum_neg : φ K - φ m < 0 := by
      rw [← sum_Ico_sub_succ_eq φ hmK.le]
      have hpos_card : (Finset.Ico m K).Nonempty := ⟨m, Finset.mem_Ico.mpr ⟨le_rfl, hmK⟩⟩
      exact Finset.sum_neg (fun j hj ↦
        (hdiff_anti m j (Finset.mem_Ico.mp hj).1).trans_lt hstep_neg) hpos_card
    have hle := hKmax m (Finset.mem_Icc.mpr ⟨hm1, hmK.le.trans (Finset.mem_Icc.mp hK).2⟩)
    linarith
  · apply max_le_max_left 0
    by_contra hlt
    push Not at hlt
    have hstep_pos : 0 < φ (m + 1) - φ m := sub_pos.mpr hlt
    have hsum_pos : 0 < φ (m + 1) - φ K := by
      rw [← sum_Ico_sub_succ_eq φ (by omega : K ≤ m + 1)]
      have hpos_card : (Finset.Ico K (m + 1)).Nonempty :=
        ⟨K, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
      exact Finset.sum_pos (fun j hj ↦
        hstep_pos.trans_le (hdiff_anti j m (by have := (Finset.mem_Ico.mp hj).2; omega))) hpos_card
    have hle := hKmax (m + 1)
      (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hK).1.trans (by omega), by omega⟩)
    linarith

private lemma norm_sum_Icc_stdExp_le_expSumCap {M₁ j : ℕ} {Y β : ℝ}
    (hM1 : 1 ≤ M₁) (hMj : M₁ ≤ j) (hjY : (j : ℝ) ≤ Y) :
    ‖∑ m ∈ Finset.Icc M₁ j, stdExp ((m : ℝ) * β)‖ ≤ Real.expSumCap Y β := by
  have hbij : ∑ m ∈ Finset.Icc M₁ j, stdExp ((m : ℝ) * β) =
      ∑ z ∈ Finset.Ioc ((M₁ : ℤ) - 1) (j : ℤ), stdExp ((z : ℝ) * β) := by
    refine Finset.sum_nbij (Nat.cast : ℕ → ℤ) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_Ioc]; omega
    · exact fun _ _ _ _ h ↦ Int.ofNat.inj h
    · intro z hz
      rw [Set.mem_image]
      rw [Finset.mem_coe, Finset.mem_Ioc] at hz
      exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        Int.toNat_of_nonneg (by omega)⟩
    · intro m _; simp
  rw [hbij]
  refine (norm_sum_Ioc_stdExp_le_expSumCap (by omega) β).trans (Real.expSumCap_mono_left ?_ β)
  have hM1R : (1 : ℝ) ≤ M₁ := Nat.one_le_cast.mpr hM1
  push_cast
  linarith

private lemma norm_sum_Icc_unimodal_mul_stdExp_le {w : ℕ → ℝ} {M₁ M₂ K : ℕ} {Δ Y β : ℝ}
    (hM1 : 1 ≤ M₁) (hM : M₁ ≤ M₂) (hK : K ∈ Finset.Icc M₁ M₂) (hY : (M₂ : ℝ) ≤ Y)
    (hw_bd : ∀ m ∈ Finset.Icc M₁ M₂, 0 ≤ w m ∧ w m ≤ Δ)
    (hw_inc : ∀ m, M₁ ≤ m → m < K → w m ≤ w (m + 1))
    (hw_dec : ∀ m, K ≤ m → m < M₂ → w (m + 1) ≤ w m) :
    ‖∑ m ∈ Finset.Icc M₁ M₂, (w m : ℂ) * stdExp ((m : ℝ) * β)‖ ≤
      2 * Δ * Real.expSumCap Y β := by
  have hK1 : M₁ ≤ K := (Finset.mem_Icc.mp hK).1
  have hK2 : K ≤ M₂ := (Finset.mem_Icc.mp hK).2
  have hY0 : 0 ≤ Y := (Nat.cast_nonneg M₂).trans hY
  have hcap_nn : 0 ≤ Real.expSumCap Y β := Real.expSumCap_nonneg hY0 β
  rw [abel_sum_Icc w (fun m ↦ stdExp ((m : ℝ) * β)) hM]
  have hS : ∀ j ∈ Finset.Icc M₁ M₂,
      ‖∑ m ∈ Finset.Icc M₁ j, stdExp ((m : ℝ) * β)‖ ≤ Real.expSumCap Y β := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact norm_sum_Icc_stdExp_le_expSumCap hM1 hj.1 ((Nat.cast_le.mpr hj.2).trans hY)
  have h1 : ‖(w M₂ : ℂ) * ∑ m ∈ Finset.Icc M₁ M₂, stdExp ((m : ℝ) * β)‖ ≤
      w M₂ * Real.expSumCap Y β := by
    have hwM2 : 0 ≤ w M₂ := (hw_bd M₂ (Finset.mem_Icc.mpr ⟨hM, le_rfl⟩)).1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hwM2]
    exact mul_le_mul_of_nonneg_left (hS M₂ (Finset.mem_Icc.mpr ⟨hM, le_rfl⟩)) hwM2
  have h2 : ‖∑ j ∈ Finset.Ico M₁ M₂,
      ((w j - w (j + 1) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc M₁ j, stdExp ((m : ℝ) * β)‖ ≤
      (∑ j ∈ Finset.Ico M₁ M₂, |w j - w (j + 1)|) * Real.expSumCap Y β := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    rw [Finset.mem_Ico] at hj
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (hS j (Finset.mem_Icc.mpr ⟨hj.1, hj.2.le⟩)) (abs_nonneg _)
  have hvar : w M₂ + ∑ j ∈ Finset.Ico M₁ M₂, |w j - w (j + 1)| ≤ 2 * Δ := by
    have hsplit : ∑ j ∈ Finset.Ico M₁ M₂, |w j - w (j + 1)| =
        (∑ j ∈ Finset.Ico M₁ K, |w j - w (j + 1)|) +
          ∑ j ∈ Finset.Ico K M₂, |w j - w (j + 1)| :=
      (Finset.sum_Ico_consecutive (f := fun j ↦ |w j - w (j + 1)|) hK1 hK2).symm
    have hinc_sum : ∑ j ∈ Finset.Ico M₁ K, |w j - w (j + 1)| = w K - w M₁ := by
      calc ∑ j ∈ Finset.Ico M₁ K, |w j - w (j + 1)|
          = ∑ j ∈ Finset.Ico M₁ K, (w (j + 1) - w j) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_Ico] at hj
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hw_inc j hj.1 hj.2))]
        _ = w K - w M₁ := sum_Ico_sub_succ_eq w hK1
    have hdec_sum : ∑ j ∈ Finset.Ico K M₂, |w j - w (j + 1)| = w K - w M₂ := by
      calc ∑ j ∈ Finset.Ico K M₂, |w j - w (j + 1)|
          = ∑ j ∈ Finset.Ico K M₂, (w j - w (j + 1)) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_Ico] at hj
            rw [abs_of_nonneg (sub_nonneg.mpr (hw_dec j hj.1 hj.2))]
        _ = -(∑ j ∈ Finset.Ico K M₂, (w (j + 1) - w j)) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = -(w M₂ - w K) := by rw [sum_Ico_sub_succ_eq w hK2]
        _ = w K - w M₂ := by ring
    have hwK : w K ≤ Δ := (hw_bd K hK).2
    have hwM1 : 0 ≤ w M₁ := (hw_bd M₁ (Finset.mem_Icc.mpr ⟨le_rfl, hM⟩)).1
    rw [hsplit, hinc_sum, hdec_sum]
    linarith
  calc ‖(w M₂ : ℂ) * (∑ m ∈ Finset.Icc M₁ M₂, stdExp ((m : ℝ) * β)) +
          ∑ j ∈ Finset.Ico M₁ M₂,
            ((w j - w (j + 1) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc M₁ j, stdExp ((m : ℝ) * β)‖
      ≤ ‖(w M₂ : ℂ) * ∑ m ∈ Finset.Icc M₁ M₂, stdExp ((m : ℝ) * β)‖ +
          ‖∑ j ∈ Finset.Ico M₁ M₂,
            ((w j - w (j + 1) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc M₁ j, stdExp ((m : ℝ) * β)‖ :=
        norm_add_le _ _
    _ ≤ w M₂ * Real.expSumCap Y β +
          (∑ j ∈ Finset.Ico M₁ M₂, |w j - w (j + 1)|) * Real.expSumCap Y β := add_le_add h1 h2
    _ = (w M₂ + ∑ j ∈ Finset.Ico M₁ M₂, |w j - w (j + 1)|) * Real.expSumCap Y β := by ring
    _ ≤ 2 * Δ * Real.expSumCap Y β := mul_le_mul_of_nonneg_right hvar hcap_nn

private lemma norm_sum_Icc_overlapWt_mul_stdExp_le {Δ N U β : ℝ} {M₁ M₂ n₁ n₂ : ℕ}
    (hN : 0 ≤ N) (hΔ : 0 ≤ Δ) (hM1 : 1 ≤ M₁) (hM : M₁ ≤ M₂) (hM2U : (M₂ : ℝ) ≤ 2 * U)
    (hn : n₂ ≤ n₁) :
    ‖∑ m ∈ Finset.Icc M₁ M₂, (overlapWt Δ N m n₁ n₂ : ℂ) * stdExp ((m : ℝ) * β)‖ ≤
      2 * Δ * Real.expSumCap (2 * U) β := by
  let φ : ℕ → ℝ := fun m ↦ min (2 * N) ((m : ℝ) * (n₂ : ℝ)) - max N ((m : ℝ) * (n₁ : ℝ) - Δ)
  have hwt_eq : ∀ m : ℕ, overlapWt Δ N m n₁ n₂ = max 0 (φ m) := by
    intro m
    rw [overlapWt_eq hN]
    have hmn : ((m * n₂ : ℕ) : ℝ) ≤ ((m * n₁ : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left m hn
    rw [min_eq_right hmn, max_eq_left (by linarith : ((m * n₂ : ℕ) : ℝ) - Δ ≤
      ((m * n₁ : ℕ) : ℝ) - Δ)]
    simp only [φ, Nat.cast_mul]
  have hconc : ∀ m : ℕ, φ (m + 2) - φ (m + 1) ≤ φ (m + 1) - φ m := by
    intro m
    dsimp only [φ]
    have hmin_conc : min (2 * N) ((m : ℝ) * n₂) + min (2 * N) (((m + 2 : ℕ) : ℝ) * n₂) ≤
        2 * min (2 * N) (((m + 1 : ℕ) : ℝ) * n₂) := by
      rcases min_cases (2 * N) (((m + 1 : ℕ) : ℝ) * (n₂ : ℝ)) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; linarith [min_le_left (2 * N) ((m : ℝ) * n₂),
          min_le_left (2 * N) (((m + 2 : ℕ) : ℝ) * n₂)]
      · rw [h]
        have h1 := min_le_right (2 * N) ((m : ℝ) * (n₂ : ℝ))
        have h2 := min_le_right (2 * N) (((m + 2 : ℕ) : ℝ) * (n₂ : ℝ))
        push_cast at h1 h2 ⊢; linarith
    have hmax_conv : 2 * max N (((m + 1 : ℕ) : ℝ) * n₁ - Δ) ≤
        max N ((m : ℝ) * n₁ - Δ) + max N (((m + 2 : ℕ) : ℝ) * n₁ - Δ) := by
      rcases max_cases N (((m + 1 : ℕ) : ℝ) * (n₁ : ℝ) - Δ) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; linarith [le_max_left N ((m : ℝ) * n₁ - Δ),
          le_max_left N (((m + 2 : ℕ) : ℝ) * n₁ - Δ)]
      · rw [h]
        have h1 := le_max_right N ((m : ℝ) * (n₁ : ℝ) - Δ)
        have h2 := le_max_right N (((m + 2 : ℕ) : ℝ) * (n₁ : ℝ) - Δ)
        push_cast at h1 h2 ⊢; linarith
    linarith
  obtain ⟨K, hK, hinc, hdec⟩ := exists_unimodal_peak_of_concave hM hconc
  refine norm_sum_Icc_unimodal_mul_stdExp_le hM1 hM hK hM2U
    (fun m _ ↦ ⟨overlapWt_nonneg hN m n₁ n₂, overlapWt_le_delta hN hΔ m n₁ n₂⟩) ?_ ?_
  · intro m hm1 hmK; rw [hwt_eq m, hwt_eq (m + 1)]; exact hinc m hm1 hmK
  · intro m hKm hm2; rw [hwt_eq m, hwt_eq (m + 1)]; exact hdec m hKm hm2

/-! ### Reindexing, dispersion expansion, and bounded-outer-weight Lemma 8 -/

private noncomputable def innerWeightedSum (g : ℕ → ℂ) (α Δ : ℝ) (N₁ m : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N₁,
    (prodInd (m * n) Δ t : ℂ) * (g n * stdExp (α * ((m * n : ℕ) : ℝ)))

private lemma intervalIntegrable_norm_innerWeightedSum_sq (g : ℕ → ℂ) (α Δ : ℝ) (N₁ m : ℕ)
    (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ ‖innerWeightedSum g α Δ N₁ m t‖ ^ 2) volume a b := by
  have hm : Measurable fun t : ℝ ↦ innerWeightedSum g α Δ N₁ m t :=
    Finset.measurable_sum _ fun n _ ↦
      (Complex.continuous_ofReal.measurable.comp (measurable_prodInd (m * n) Δ)).mul
        measurable_const
  set B : ℝ := ∑ n ∈ Finset.Icc 1 N₁, ‖g n‖
  refine (intervalIntegrable_const (c := B ^ 2)).mono_fun'
    (hm.norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [norm_mul, norm_mul, norm_stdExp, mul_one, Complex.norm_real]
  have hind : ‖prodInd (m * n) Δ t‖ ≤ 1 := by
    dsimp [prodInd]; split_ifs <;> simp
  exact (mul_le_mul_of_nonneg_right hind (norm_nonneg _)).trans_eq (one_mul _)

private lemma shortIntervalExpSum_weighted_eq_sum (f g : ℕ → ℂ) {α t Δ N U : ℝ}
    (ht0 : 0 ≤ t) (ht2N : t ≤ 2 * N) (hΔ : 0 < Δ) (hU : 1 / 2 ≤ U) :
    shortIntervalExpSum
      (fun k ↦ ∑ p ∈ k.divisorsAntidiagonal with ⌈U⌉₊ ≤ p.1 ∧ p.1 ≤ ⌊2 * U⌋₊, f p.1 * g p.2)
      α t Δ =
      ∑ m ∈ Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊,
        f m * innerWeightedSum g α Δ (⌊2 * N + Δ⌋₊ / ⌈U⌉₊) m t := by
  set M₁ := ⌈U⌉₊
  set M₂ := ⌊2 * U⌋₊
  set N₁ := ⌊2 * N + Δ⌋₊ / M₁
  have hM1_pos : 1 ≤ M₁ := Nat.ceil_pos.mpr (by linarith)
  rw [shortIntervalExpSum_def]
  let S₁ := (Finset.Ioc ⌊t⌋₊ ⌊t + Δ⌋₊).sigma fun k ↦
    k.divisorsAntidiagonal.filter (fun p ↦ M₁ ≤ p.1 ∧ p.1 ≤ M₂)
  let S₂ := (Finset.Icc M₁ M₂ ×ˢ Finset.Icc 1 N₁).filter
    fun p ↦ ((p.1 * p.2 : ℕ) : ℝ) - Δ ≤ t ∧ t < ((p.1 * p.2 : ℕ) : ℝ)
  have hlhs : (∑ k ∈ Finset.Ioc ⌊t⌋₊ ⌊t + Δ⌋₊,
      (∑ p ∈ k.divisorsAntidiagonal with M₁ ≤ p.1 ∧ p.1 ≤ M₂, f p.1 * g p.2) *
        stdExp (α * k)) =
      ∑ x ∈ S₁, f x.2.1 * g x.2.2 * stdExp (α * x.1) := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_mul _ _ _
  have hrhs : (∑ m ∈ Finset.Icc M₁ M₂, f m * innerWeightedSum g α Δ N₁ m t) =
      ∑ p ∈ S₂, f p.1 * g p.2 * stdExp (α * ((p.1 * p.2 : ℕ) : ℝ)) := by
    have hmul : ∀ m ∈ Finset.Icc M₁ M₂,
        f m * innerWeightedSum g α Δ N₁ m t =
          ∑ n ∈ Finset.Icc 1 N₁,
            if ((m * n : ℕ) : ℝ) - Δ ≤ t ∧ t < ((m * n : ℕ) : ℝ) then
              f m * g n * stdExp (α * ((m * n : ℕ) : ℝ))
            else 0 := by
      intro m _
      dsimp only [innerWeightedSum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [prodInd]
      split_ifs <;> simp [mul_assoc]
    rw [Finset.sum_congr rfl hmul, ← Finset.sum_product', ← Finset.sum_filter]
  rw [hlhs, hrhs]
  refine Finset.sum_nbij (fun x ↦ (x.2.1, x.2.2)) ?_ ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hk, hp⟩
    rw [Finset.mem_Ioc] at hk
    rcases Finset.mem_filter.mp hp with ⟨had, hlo, hhi⟩
    rcases Nat.mem_divisorsAntidiagonal.mp had with ⟨hmul, hk0⟩
    have hn_pos : 1 ≤ x.2.2 :=
      Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hk0 (by rw [← hmul, h0, mul_zero])
    have hk_hi : x.1 ≤ ⌊2 * N + Δ⌋₊ := hk.2.trans (Nat.floor_mono (by linarith))
    have hn_hi : x.2.2 ≤ N₁ :=
      (Nat.le_div_iff_mul_le hM1_pos).mpr
        ((Nat.mul_le_mul_left x.2.2 hlo).trans
          ((mul_comm x.2.2 x.2.1).trans_le (hmul.trans_le hk_hi)))
    have ht_lt : t < ((x.2.1 * x.2.2 : ℕ) : ℝ) := by
      rw [hmul]; exact (Nat.floor_lt ht0).mp hk.1
    have ht_ge : ((x.2.1 * x.2.2 : ℕ) : ℝ) - Δ ≤ t := by
      rw [hmul]
      have := (Nat.le_floor_iff (by linarith : 0 ≤ t + Δ)).mp hk.2
      linarith
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, Finset.mem_Icc.mpr ⟨hn_pos, hn_hi⟩⟩,
        ht_ge, ht_lt⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    rcases Finset.mem_sigma.mp hx₁ with ⟨_, hp₁⟩
    rcases Finset.mem_sigma.mp hx₂ with ⟨_, hp₂⟩
    have hm₁ := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hp₁).1).1
    have hm₂ := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hp₂).1).1
    rcases Prod.mk.inj heq with ⟨h1, h2⟩
    rcases x₁ with ⟨k₁, m₁, n₁⟩
    rcases x₂ with ⟨k₂, m₂, n₂⟩
    dsimp at h1 h2 hm₁ hm₂
    subst h1 h2
    rw [← hm₁, ← hm₂]
  · intro p hp
    rw [Set.mem_image]
    rcases Finset.mem_filter.mp hp with ⟨hmem, hge, hlt⟩
    rcases Finset.mem_product.mp hmem with ⟨hm, hn⟩
    rw [Finset.mem_Icc] at hm hn
    set k := p.1 * p.2
    have hk_lo : ⌊t⌋₊ < k := (Nat.floor_lt ht0).mpr hlt
    have hk_hi : k ≤ ⌊t + Δ⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by linarith)
    have hk0 : k ≠ 0 := by omega
    refine ⟨⟨k, (p.1, p.2)⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hk_lo, hk_hi⟩, Finset.mem_filter.mpr
        ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hk0⟩, hm.1, hm.2⟩⟩), ?_⟩
    rcases p with ⟨m, n⟩; rfl
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨_, hp⟩
    have hmul := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hp).1).1
    dsimp; rw [hmul]

private lemma integral_norm_innerWeightedSum_sq_eq (g : ℕ → ℂ) (α Δ N : ℝ) (N₁ m : ℕ) :
    (∫ t in N..(2 * N), ‖innerWeightedSum g α Δ N₁ m t‖ ^ 2) =
      ∑ n₁ ∈ Finset.Icc 1 N₁, ∑ n₂ ∈ Finset.Icc 1 N₁,
        (g n₁ * star (g n₂) *
          ((overlapWt Δ N m n₁ n₂ : ℂ) *
            stdExp ((m : ℝ) * (((n₁ : ℝ) - (n₂ : ℝ)) * α)))).re := by
  have hpt : ∀ t : ℝ, ‖innerWeightedSum g α Δ N₁ m t‖ ^ 2 =
      ∑ n₁ ∈ Finset.Icc 1 N₁, ∑ n₂ ∈ Finset.Icc 1 N₁,
        (prodInd (m * n₁) Δ t * prodInd (m * n₂) Δ t) *
          (g n₁ * star (g n₂) * stdExp ((m : ℝ) * (((n₁ : ℝ) - (n₂ : ℝ)) * α))).re := by
    intro t
    have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z ↦ by
      rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hnorm, innerWeightedSum, star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ ?_
    have hexp : stdExp (α * ((m * n₁ : ℕ) : ℝ)) * star (stdExp (α * ((m * n₂ : ℕ) : ℝ))) =
        stdExp ((m : ℝ) * (((n₁ : ℝ) - (n₂ : ℝ)) * α)) := by
      rw [star_stdExp, ← stdExp_add]
      congr 1; push_cast; ring
    have hterm :
        (prodInd (m * n₁) Δ t : ℂ) * (g n₁ * stdExp (α * ((m * n₁ : ℕ) : ℝ))) *
          star ((prodInd (m * n₂) Δ t : ℂ) * (g n₂ * stdExp (α * ((m * n₂ : ℕ) : ℝ)))) =
        (((prodInd (m * n₁) Δ t * prodInd (m * n₂) Δ t : ℝ) : ℂ)) *
          (g n₁ * star (g n₂) * stdExp ((m : ℝ) * (((n₁ : ℝ) - (n₂ : ℝ)) * α))) := by
      rw [star_mul, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul, ← hexp,
        Complex.star_def]
      ring
    rw [hterm, Complex.re_ofReal_mul]
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
      rw [intervalIntegral.integral_mul_const]
      dsimp only [overlapWt]
      set W : ℝ := ∫ t in N..(2 * N), prodInd (m * n₁) Δ t * prodInd (m * n₂) Δ t
      rw [show g n₁ * star (g n₂) * ((W : ℂ) * stdExp ((m : ℝ) * (((n₁ : ℝ) - (n₂ : ℝ)) * α))) =
          (W : ℂ) * (g n₁ * star (g n₂) * stdExp ((m : ℝ) * (((n₁ : ℝ) - (n₂ : ℝ)) * α))) by ring,
        Complex.re_ofReal_mul]
    · intro n₂ _
      exact (intervalIntegrable_prodInd_mul (m * n₁) (m * n₂) Δ N (2 * N)).mul_const _
  · intro n₁ _
    have hfun : (fun t ↦ ∑ n₂ ∈ Finset.Icc 1 N₁,
        prodInd (m * n₁) Δ t * prodInd (m * n₂) Δ t *
          (g n₁ * star (g n₂) * stdExp ((m : ℝ) * (((n₁ : ℝ) - (n₂ : ℝ)) * α))).re) =
        ∑ n₂ ∈ Finset.Icc 1 N₁, fun t ↦
          prodInd (m * n₁) Δ t * prodInd (m * n₂) Δ t *
            (g n₁ * star (g n₂) * stdExp ((m : ℝ) * (((n₁ : ℝ) - (n₂ : ℝ)) * α))).re := by
      ext t; simp
    rw [hfun]
    exact IntervalIntegrable.sum _ fun n₂ _ ↦
      (intervalIntegrable_prodInd_mul (m * n₁) (m * n₂) Δ N (2 * N)).mul_const _

private lemma sum_Icc_Icc_symm_decomp (N₁ : ℕ) {F : ℕ → ℕ → ℝ}
    (hF : ∀ i j, F j i = F i j) :
    ∑ n₁ ∈ Finset.Icc 1 N₁, ∑ n₂ ∈ Finset.Icc 1 N₁, F n₁ n₂ =
      (∑ n ∈ Finset.Icc 1 N₁, F n n) +
        2 * ∑ h ∈ Finset.Icc 1 N₁, ∑ n₂ ∈ Finset.Icc 1 (N₁ - h), F (n₂ + h) n₂ := by
  have hrow : ∀ n₁ ∈ Finset.Icc 1 N₁,
      ∑ n₂ ∈ Finset.Icc 1 N₁, F n₁ n₂ =
        F n₁ n₁ +
          (∑ n₂ ∈ (Finset.Icc 1 N₁).filter (· < n₁), F n₁ n₂) +
          (∑ n₂ ∈ (Finset.Icc 1 N₁).filter (n₁ < ·), F n₁ n₂) := by
    intro n₁ hn₁
    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N₁) (· < n₁) (F n₁)).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not
      ((Finset.Icc 1 N₁).filter (fun x ↦ ¬ x < n₁)) (n₁ < ·) (F n₁)).symm
    have hfilt_gt : ((Finset.Icc 1 N₁).filter (fun x ↦ ¬ x < n₁)).filter (n₁ < ·) =
        (Finset.Icc 1 N₁).filter (n₁ < ·) := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨⟨hx, _⟩, hgt⟩; exact ⟨hx, hgt⟩
      · intro ⟨hx, hgt⟩; exact ⟨⟨hx, by omega⟩, hgt⟩
    have hfilt_eq : ((Finset.Icc 1 N₁).filter (fun x ↦ ¬ x < n₁)).filter (fun x ↦ ¬ n₁ < x) =
        {n₁} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro ⟨⟨_, h1⟩, h2⟩; omega
      · rintro rfl; exact ⟨⟨hn₁, by omega⟩, by omega⟩
    rw [h1, h2, hfilt_gt, hfilt_eq, Finset.sum_singleton]
    ring
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsymm : ∑ n₁ ∈ Finset.Icc 1 N₁, ∑ n₂ ∈ (Finset.Icc 1 N₁).filter (n₁ < ·), F n₁ n₂ =
      ∑ n₁ ∈ Finset.Icc 1 N₁, ∑ n₂ ∈ (Finset.Icc 1 N₁).filter (· < n₁), F n₁ n₂ := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ ?_
    split_ifs <;> simp [hF]
  have hbij : ∑ n₁ ∈ Finset.Icc 1 N₁, ∑ n₂ ∈ (Finset.Icc 1 N₁).filter (· < n₁), F n₁ n₂ =
      ∑ h ∈ Finset.Icc 1 N₁, ∑ n₂ ∈ Finset.Icc 1 (N₁ - h), F (n₂ + h) n₂ := by
    let S₁ := (Finset.Icc 1 N₁).sigma fun n₁ ↦ (Finset.Icc 1 N₁).filter (· < n₁)
    let S₂ := (Finset.Icc 1 N₁).sigma fun h ↦ Finset.Icc 1 (N₁ - h)
    have hlhs : (∑ n₁ ∈ Finset.Icc 1 N₁, ∑ n₂ ∈ (Finset.Icc 1 N₁).filter (· < n₁), F n₁ n₂) =
        ∑ x ∈ S₁, F x.1 x.2 :=
      (Finset.sum_sigma (Finset.Icc 1 N₁) (fun n₁ ↦ (Finset.Icc 1 N₁).filter (· < n₁))
        (fun x ↦ F x.1 x.2)).symm
    have hrhs : (∑ h ∈ Finset.Icc 1 N₁, ∑ n₂ ∈ Finset.Icc 1 (N₁ - h), F (n₂ + h) n₂) =
        ∑ y ∈ S₂, F (y.2 + y.1) y.2 :=
      (Finset.sum_sigma (Finset.Icc 1 N₁) (fun h ↦ Finset.Icc 1 (N₁ - h))
        (fun y ↦ F (y.2 + y.1) y.2)).symm
    rw [hlhs, hrhs]
    refine Finset.sum_nbij (fun x ↦ ⟨x.1 - x.2, x.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hx
      simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hx ⊢
      omega
    · rintro ⟨a₁, b₁⟩ hx₁ ⟨a₂, b₂⟩ hx₂ heq
      simp only [S₁, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc,
        Finset.mem_filter] at hx₁ hx₂
      rcases Sigma.mk.inj_iff.mp heq with ⟨hd, hn_heq⟩
      have hn_eq : b₁ = b₂ := eq_of_heq hn_heq
      dsimp only at hd
      have ha : a₁ = a₂ := by omega
      subst ha hn_eq; rfl
    · rintro ⟨h, n₂⟩ hy
      rw [Set.mem_image]
      simp only [S₂, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hy
      refine ⟨⟨n₂ + h, n₂⟩, ?_, ?_⟩
      · simp only [S₁, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter]
        omega
      · exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
    · rintro ⟨a, b⟩ hx
      simp only [S₁, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hx
      dsimp only
      rw [show b + (a - b) = a by omega]
  rw [hsymm, hbij]
  ring

private lemma sum_Icc_mul_shift_le_sum_sq (g : ℕ → ℂ) (N₁ h : ℕ) :
    ∑ n₂ ∈ Finset.Icc 1 (N₁ - h), ‖g (n₂ + h)‖ * ‖g n₂‖ ≤
      ∑ n ∈ Finset.Icc 1 N₁, ‖g n‖ ^ 2 := by
  have h1 : ∑ n₂ ∈ Finset.Icc 1 (N₁ - h), ‖g (n₂ + h)‖ * ‖g n₂‖ ≤
      ∑ n₂ ∈ Finset.Icc 1 (N₁ - h), (‖g (n₂ + h)‖ ^ 2 / 2 + ‖g n₂‖ ^ 2 / 2) :=
    Finset.sum_le_sum fun n₂ _ ↦ by nlinarith [sq_nonneg (‖g (n₂ + h)‖ - ‖g n₂‖)]
  have hleft : ∑ n₂ ∈ Finset.Icc 1 (N₁ - h), ‖g (n₂ + h)‖ ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 N₁, ‖g n‖ ^ 2 := by
    have himg : ∑ n ∈ (Finset.Icc 1 (N₁ - h)).image (· + h), ‖g n‖ ^ 2 =
        ∑ n₂ ∈ Finset.Icc 1 (N₁ - h), ‖g (n₂ + h)‖ ^ 2 :=
      Finset.sum_image (f := fun n ↦ ‖g n‖ ^ 2) fun _ _ _ _ heq ↦ Nat.add_right_cancel heq
    rw [← himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ sq_nonneg _
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨n₂, hn₂, rfl⟩
    rw [Finset.mem_Icc] at hn₂ ⊢
    omega
  have hright : ∑ n₂ ∈ Finset.Icc 1 (N₁ - h), ‖g n₂‖ ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 N₁, ‖g n‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.sub_le N₁ h)) fun _ _ _ ↦ sq_nonneg _
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div] at h1
  linarith

private lemma sum_Icc_expSumCap_two_mul_le {α Δ N U : ℝ} {a : ℤ} {q : ℕ}
    (hq1 : 1 ≤ q) (hcop : Nat.Coprime a.natAbs q)
    (hα : |α - (a : ℝ) / q| ≤ ((q : ℝ) ^ 2)⁻¹) (hqΔ : (q : ℝ) < Δ) (hΔN : Δ < N / 2)
    (hU : 1 / 2 ≤ U) :
    ∑ h ∈ Finset.Icc 1 ⌊Δ / U⌋₊, Real.expSumCap (2 * U) ((h : ℝ) * α) ≤
      12 * (10 * Real.log N) * (U + Δ / (q : ℝ) + Δ / U + (q : ℝ)) := by
  set H := ⌊Δ / U⌋₊
  set L₁₀ := 10 * Real.log N
  have hqR : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq1
  have hq_pos : (0 : ℝ) < q := zero_lt_one.trans_le hqR
  have hΔ_pos : 0 < Δ := hq_pos.trans hqΔ
  have hU_pos : 0 < U := by linarith
  have hN2 : 2 < N := by linarith
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogN : Real.log 2 < Real.log N := Real.log_lt_log zero_lt_two hN2
  have hL1 : 1 ≤ L₁₀ := by dsimp [L₁₀]; linarith
  have hlogq : 1 + Real.log q ≤ L₁₀ := log_bound_aux hN2 hqR (by linarith)
  by_cases hH : H = 0
  · rw [hH, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty]
    positivity
  · have hH1 : 1 ≤ H := Nat.one_le_iff_ne_zero.mpr hH
    have hcopZ : IsCoprime a (q : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_natCast] using hcop)
    have hα_div : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by simpa [one_div] using hα
    have hsum := sum_Icc_expSumCap_const_le hq1 hH1 (Y := 2 * U) (by linarith) hcopZ hα_div
    have hH_le : (H : ℝ) ≤ Δ / U := Nat.floor_le (by positivity)
    have hHU : (H : ℝ) * U ≤ Δ := (le_div_iff₀ hU_pos).mp hH_le
    have hexpand :
        (3 * (H : ℝ) / (q : ℝ) + 1) * (2 * (2 * U) + 4 * (q : ℝ) * (1 + Real.log q)) =
          12 * ((H : ℝ) * U / (q : ℝ)) + 12 * (H : ℝ) * (1 + Real.log q) +
            4 * U + 4 * (q : ℝ) * (1 + Real.log q) := by
      have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
      field_simp [hq_ne]; ring
    have ht1 : 12 * ((H : ℝ) * U / (q : ℝ)) ≤ 12 * L₁₀ * (Δ / (q : ℝ)) := by
      have hdiv : (H : ℝ) * U / (q : ℝ) ≤ Δ / (q : ℝ) :=
        div_le_div_of_nonneg_right hHU hq_pos.le
      nlinarith [div_nonneg hΔ_pos.le hq_pos.le]
    have ht2 : 12 * (H : ℝ) * (1 + Real.log q) ≤ 12 * L₁₀ * (Δ / U) := by
      have h1 : (H : ℝ) * (1 + Real.log q) ≤ (Δ / U) * L₁₀ :=
        mul_le_mul hH_le hlogq (by linarith [Real.log_nonneg hqR]) (by positivity)
      linarith
    have ht3 : 4 * U ≤ 12 * L₁₀ * U := by nlinarith
    have ht4 : 4 * (q : ℝ) * (1 + Real.log q) ≤ 12 * L₁₀ * (q : ℝ) := by nlinarith
    calc ∑ h ∈ Finset.Icc 1 H, Real.expSumCap (2 * U) ((h : ℝ) * α)
        ≤ (3 * (H : ℝ) / (q : ℝ) + 1) * (2 * (2 * U) + 4 * (q : ℝ) * (1 + Real.log q)) := hsum
      _ = 12 * ((H : ℝ) * U / (q : ℝ)) + 12 * (H : ℝ) * (1 + Real.log q) +
            4 * U + 4 * (q : ℝ) * (1 + Real.log q) := hexpand
      _ ≤ 12 * L₁₀ * (U + Δ / (q : ℝ) + Δ / U + (q : ℝ)) := by linarith

/-- **Bounded-Outer-Weight Bilinear Short-Interval Dispersion Bound** (explicit form of Mikawa
1991, Lemma 8). For every sequence $f : \mathbb{N} \to \mathbb{C}$ bounded in norm by $B_f \ge 0$
on $[\lceil U \rceil_+, \lfloor 2U \rfloor_+]$, every $d_5$-bounded sequence
$g : \mathbb{N} \to \mathbb{C}$, every reduced rational $a / q$ ($q \ge 1$,
$\gcd(|a|, q) = 1$) with $|\alpha - a / q| \le q^{-2}$, and all real $\Delta, N, U$ satisfying
$q < \Delta < N / 2$ and $U \ge 1 / 2$,
$$J_3(f, g; \alpha, \Delta, N, U) \le
  250 \cdot 10^{26}\,B_f^2\,\Delta N\,(\log N)^{26}
    \left(U + \frac{\Delta}{q} + \frac{\Delta}{U} + q\right).$$ -/
private theorem dyadicWeightedBilinearExpSumMeanSquare_le_of_bdd {f g : ℕ → ℂ} {B_f α Δ N U : ℝ}
    {a : ℤ} {q : ℕ} (hBf : 0 ≤ B_f)
    (hf : ∀ m : ℕ, ⌈U⌉₊ ≤ m → m ≤ ⌊2 * U⌋₊ → ‖f m‖ ≤ B_f)
    (hg : IsDivisorPowerBounded 5 g) (hq1 : 1 ≤ q) (hcop : Nat.Coprime a.natAbs q)
    (hα : |α - (a : ℝ) / q| ≤ ((q : ℝ) ^ 2)⁻¹) (hqΔ : (q : ℝ) < Δ) (hΔN : Δ < N / 2)
    (hU : 1 / 2 ≤ U) :
    dyadicWeightedBilinearExpSumMeanSquare f g α Δ N U ≤
      (250 * 10 ^ 26 : ℝ) * B_f ^ 2 * Δ * N * Real.log N ^ (26 : ℝ) *
        (U + Δ / (q : ℝ) + Δ / U + (q : ℝ)) := by
  have hqR : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq1
  have hq_pos : (0 : ℝ) < q := zero_lt_one.trans_le hqR
  have hΔ_pos : 0 < Δ := hq_pos.trans hqΔ
  have hN2 : 2 < N := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hU_pos : 0 < U := by linarith
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by linarith)
  set M₁ := ⌈U⌉₊
  set M₂ := ⌊2 * U⌋₊
  set N₁ := ⌊2 * N + Δ⌋₊ / M₁
  set L₁₀ := 10 * Real.log N
  set P := U + Δ / (q : ℝ) + Δ / U + (q : ℝ)
  have hP_nn : 0 ≤ P := by dsimp [P]; positivity
  by_cases hemp : M₂ < M₁ ∨ ⌊2 * N + Δ⌋₊ < M₁
  · rw [dyadicWeightedBilinear_eq_zero_of_empty_or_gt f g α Δ N U hN0 hemp]
    positivity
  · push Not at hemp
    rcases hemp with ⟨hM, hMN⟩
    have hM1_pos : 1 ≤ M₁ := Nat.ceil_pos.mpr hU_pos
    have hN₁_pos : 1 ≤ N₁ := Nat.div_pos hMN hM1_pos
    have hM2U : (M₂ : ℝ) ≤ 2 * U := Nat.floor_le (by linarith)
    have hcard_M : (#(Finset.Icc M₁ M₂) : ℝ) ≤ 2 * U := by
      rw [Nat.card_Icc]
      have hle : M₂ + 1 - M₁ ≤ M₂ := by omega
      exact (Nat.cast_le.mpr hle).trans hM2U
    have hN₁_le_NU : (N₁ : ℝ) ≤ 5 * N / (2 * U) := by
      have h1 : N₁ * M₁ ≤ ⌊2 * N + Δ⌋₊ := Nat.div_mul_le_self _ _
      have h2 : (N₁ : ℝ) * U ≤ 2 * N + Δ :=
        (mul_le_mul_of_nonneg_left (Nat.le_ceil U) (Nat.cast_nonneg _)).trans
          ((show (N₁ : ℝ) * M₁ ≤ ⌊2 * N + Δ⌋₊ by exact_mod_cast h1).trans
            (Nat.floor_le (by linarith)))
      exact (le_div_iff₀ (by linarith)).mpr (by linarith)
    have hN₁_le_5N : (N₁ : ℝ) ≤ 5 * N :=
      hN₁_le_NU.trans
        ((div_le_div_of_nonneg_left (by linarith) zero_lt_one (by linarith)).trans_eq (div_one _))
    have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hL1 : 1 ≤ L₁₀ := by
      have hlogN : Real.log 2 < Real.log N := Real.log_lt_log zero_lt_two hN2
      dsimp [L₁₀]; linarith
    have hlogN₁ : 1 + Real.log N₁ ≤ L₁₀ :=
      log_bound_aux hN2 (Nat.one_le_cast.mpr hN₁_pos) (by linarith)
    -- Step 1: Cauchy–Schwarz in `m ∈ [M₁, M₂]` inside the `t`-integral
    set c : ℕ → ℂ := fun k ↦
      ∑ p ∈ k.divisorsAntidiagonal with M₁ ≤ p.1 ∧ p.1 ≤ M₂, f p.1 * g p.2
    have hcs_pt : ∀ t ∈ Set.Icc N (2 * N),
        ‖shortIntervalExpSum c α t Δ‖ ^ 2 ≤
          (2 * U * B_f ^ 2) * ∑ m ∈ Finset.Icc M₁ M₂, ‖innerWeightedSum g α Δ N₁ m t‖ ^ 2 := by
      intro t ht
      rw [shortIntervalExpSum_weighted_eq_sum f g (hN0.trans ht.1) ht.2 hΔ_pos hU]
      calc ‖∑ m ∈ Finset.Icc M₁ M₂, f m * innerWeightedSum g α Δ N₁ m t‖ ^ 2
          ≤ (#(Finset.Icc M₁ M₂) : ℝ) *
              ∑ m ∈ Finset.Icc M₁ M₂, ‖f m * innerWeightedSum g α Δ N₁ m t‖ ^ 2 :=
            norm_sum_sq_le_card_mul_sum_norm_sq _ _
        _ ≤ (2 * U) * ∑ m ∈ Finset.Icc M₁ M₂, B_f ^ 2 * ‖innerWeightedSum g α Δ N₁ m t‖ ^ 2 := by
            refine mul_le_mul hcard_M (Finset.sum_le_sum fun m hm ↦ ?_)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
            rw [Finset.mem_Icc] at hm
            rw [norm_mul, mul_pow]
            have hfm_sq : ‖f m‖ ^ 2 ≤ B_f ^ 2 := by
              rw [sq, sq]
              exact mul_le_mul (hf m hm.1 hm.2) (hf m hm.1 hm.2) (norm_nonneg _) hBf
            exact mul_le_mul_of_nonneg_right hfm_sq (sq_nonneg _)
        _ = (2 * U * B_f ^ 2) *
              ∑ m ∈ Finset.Icc M₁ M₂, ‖innerWeightedSum g α Δ N₁ m t‖ ^ 2 := by
            rw [← Finset.mul_sum]; ring
    have hint_rhs : IntervalIntegrable
        (fun t ↦ (2 * U * B_f ^ 2) *
          ∑ m ∈ Finset.Icc M₁ M₂, ‖innerWeightedSum g α Δ N₁ m t‖ ^ 2) volume N (2 * N) := by
      have hfun : (fun t ↦ ∑ m ∈ Finset.Icc M₁ M₂, ‖innerWeightedSum g α Δ N₁ m t‖ ^ 2) =
          ∑ m ∈ Finset.Icc M₁ M₂, fun t ↦ ‖innerWeightedSum g α Δ N₁ m t‖ ^ 2 := by
        ext t; simp
      have hsum : IntervalIntegrable
          (fun t ↦ ∑ m ∈ Finset.Icc M₁ M₂, ‖innerWeightedSum g α Δ N₁ m t‖ ^ 2) volume N (2 * N) :=
        hfun ▸ IntervalIntegrable.sum _ fun m _ ↦
          intervalIntegrable_norm_innerWeightedSum_sq g α Δ N₁ m N (2 * N)
      exact hsum.const_mul _
    have hJ_le_cs : dyadicWeightedBilinearExpSumMeanSquare f g α Δ N U ≤
        (2 * U * B_f ^ 2) *
          ∑ m ∈ Finset.Icc M₁ M₂, ∫ t in N..(2 * N), ‖innerWeightedSum g α Δ N₁ m t‖ ^ 2 := by
      rw [dyadicWeightedBilinearExpSumMeanSquare_def, shortIntervalExpSumMeanSquare_def]
      simp_rw [← shortIntervalExpSum_def]
      calc ∫ t in N..(2 * N), ‖shortIntervalExpSum c α t Δ‖ ^ 2
          ≤ ∫ t in N..(2 * N), (2 * U * B_f ^ 2) *
              ∑ m ∈ Finset.Icc M₁ M₂, ‖innerWeightedSum g α Δ N₁ m t‖ ^ 2 :=
            intervalIntegral.integral_mono_on (by linarith)
              (intervalIntegrable_norm_shortIntervalExpSum_sq c α Δ N (2 * N)) hint_rhs hcs_pt
        _ = (2 * U * B_f ^ 2) *
              ∫ t in N..(2 * N), ∑ m ∈ Finset.Icc M₁ M₂, ‖innerWeightedSum g α Δ N₁ m t‖ ^ 2 :=
            intervalIntegral.integral_const_mul _ _
        _ = (2 * U * B_f ^ 2) *
              ∑ m ∈ Finset.Icc M₁ M₂, ∫ t in N..(2 * N), ‖innerWeightedSum g α Δ N₁ m t‖ ^ 2 := by
            congr 1
            exact intervalIntegral.integral_finsetSum fun m _ ↦
              intervalIntegrable_norm_innerWeightedSum_sq g α Δ N₁ m N (2 * N)
    -- Step 2: Expand the `t`-integral into overlap weights and swap `∑ m` inside
    let T : ℕ → ℕ → ℂ := fun n₁ n₂ ↦
      ∑ m ∈ Finset.Icc M₁ M₂, (overlapWt Δ N m n₁ n₂ : ℂ) *
        stdExp ((m : ℝ) * (((n₁ : ℝ) - (n₂ : ℝ)) * α))
    let F : ℕ → ℕ → ℝ := fun n₁ n₂ ↦ ‖g n₁‖ * ‖g n₂‖ * ‖T n₁ n₂‖
    have hF_symm : ∀ n₁ n₂, F n₂ n₁ = F n₁ n₂ := by
      intro n₁ n₂
      have hT_star : T n₂ n₁ = star (T n₁ n₂) := by
        dsimp only [T]
        rw [star_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [star_mul, star_stdExp, Complex.star_def, Complex.conj_ofReal, overlapWt_comm, mul_comm]
        congr 2; ring
      dsimp only [F]
      rw [hT_star, norm_star]
      ring
    have hexpand_sum :
        (∑ m ∈ Finset.Icc M₁ M₂, ∫ t in N..(2 * N), ‖innerWeightedSum g α Δ N₁ m t‖ ^ 2) ≤
          ∑ n₁ ∈ Finset.Icc 1 N₁, ∑ n₂ ∈ Finset.Icc 1 N₁, F n₁ n₂ := by
      simp_rw [integral_norm_innerWeightedSum_sq_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun n₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun n₂ _ ↦ ?_
      rw [← Complex.re_sum, ← Finset.mul_sum]
      calc (g n₁ * star (g n₂) * T n₁ n₂).re
          ≤ ‖g n₁ * star (g n₂) * T n₁ n₂‖ := Complex.re_le_norm _
        _ = F n₁ n₂ := by simp only [F, norm_mul, norm_star]
    -- Step 3: Bound `S_g = ∑_{n=1}^{N₁} ‖g n‖^2`
    set S_g : ℝ := ∑ n ∈ Finset.Icc 1 N₁, ‖g n‖ ^ 2
    have hSg_le : S_g ≤ (5 / 2) * (N / U) * L₁₀ ^ 25 := by
      have h1 : S_g ≤ ∑ n ∈ Finset.Icc 1 N₁, (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ) ^ 2 :=
        Finset.sum_le_sum fun n hn ↦
          pow_le_pow_left₀ (norm_nonneg _)
            ((isDivisorPowerBounded_iff 5 g).mp hg n (Finset.mem_Icc.mp hn).1) 2
      have h2 := sum_Icc_zeta_pow_sq_le 5 hN₁_pos
      have hpow : (1 + Real.log N₁) ^ 25 ≤ L₁₀ ^ 25 :=
        pow_le_pow_left₀ (by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hN₁_pos)]) hlogN₁ 25
      calc S_g
          ≤ (N₁ : ℝ) * (1 + Real.log N₁) ^ 25 := h1.trans (by simpa using h2)
        _ ≤ (5 * N / (2 * U)) * L₁₀ ^ 25 :=
            mul_le_mul hN₁_le_NU hpow (by positivity) (by positivity)
        _ = (5 / 2) * (N / U) * L₁₀ ^ 25 := by ring
    -- Step 4: Bound diagonal and off-diagonal terms
    have hdiag : ∑ n ∈ Finset.Icc 1 N₁, F n n ≤ 5 * Δ * N * L₁₀ ^ 25 := by
      have hT_diag : ∀ n : ℕ, ‖T n n‖ ≤ 2 * U * Δ := fun n ↦ by
        calc ‖T n n‖
            ≤ ∑ m ∈ Finset.Icc M₁ M₂, ‖(overlapWt Δ N m n n : ℂ) *
                stdExp ((m : ℝ) * (((n : ℝ) - (n : ℝ)) * α))‖ := norm_sum_le _ _
          _ ≤ ∑ _m ∈ Finset.Icc M₁ M₂, Δ := by
              refine Finset.sum_le_sum fun m _ ↦ ?_
              rw [norm_mul, norm_stdExp, mul_one, Complex.norm_real,
                Real.norm_of_nonneg (overlapWt_nonneg hN0 m n n)]
              exact overlapWt_le_delta hN0 hΔ_pos.le m n n
          _ = (#(Finset.Icc M₁ M₂) : ℝ) * Δ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * U * Δ := mul_le_mul_of_nonneg_right hcard_M hΔ_pos.le
      calc ∑ n ∈ Finset.Icc 1 N₁, F n n
          ≤ ∑ n ∈ Finset.Icc 1 N₁, ‖g n‖ ^ 2 * (2 * U * Δ) := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            dsimp only [F]; rw [sq]
            exact mul_le_mul_of_nonneg_left (hT_diag n) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (2 * U * Δ) * S_g := by rw [← Finset.sum_mul]; ring
        _ ≤ (2 * U * Δ) * ((5 / 2) * (N / U) * L₁₀ ^ 25) :=
            mul_le_mul_of_nonneg_left hSg_le (by positivity)
        _ = 5 * Δ * N * L₁₀ ^ 25 := by field_simp [hU_pos.ne']
    have hoff : ∑ h ∈ Finset.Icc 1 N₁, ∑ n₂ ∈ Finset.Icc 1 (N₁ - h), F (n₂ + h) n₂ ≤
        60 * Δ * (N / U) * L₁₀ ^ 26 * P := by
      set H := ⌊Δ / U⌋₊
      have hzero : ∀ h ∈ Finset.Icc 1 N₁, H < h →
          ∑ n₂ ∈ Finset.Icc 1 (N₁ - h), F (n₂ + h) n₂ = 0 := by
        intro h _ hHlt
        refine Finset.sum_eq_zero fun n₂ _ ↦ ?_
        have hΔlt : Δ < (h : ℝ) * U :=
          (div_lt_iff₀ hU_pos).mp ((Nat.floor_lt (by positivity)).mp hHlt)
        have hT0 : T (n₂ + h) n₂ = 0 := by
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hmU : U ≤ (m : ℝ) := (Nat.le_ceil U).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).1)
          have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
          have hmh : Δ ≤ (m : ℝ) * (h : ℝ) := hΔlt.le.trans (by nlinarith)
          have hle : ((m * n₂ : ℕ) : ℝ) ≤ ((m * (n₂ + h) : ℕ) : ℝ) - Δ := by
            push_cast; linarith
          rw [overlapWt_eq_zero_of_le hN0 hle, Complex.ofReal_zero, zero_mul]
        simp [F, hT0]
      have htrunc : ∑ h ∈ Finset.Icc 1 N₁, ∑ n₂ ∈ Finset.Icc 1 (N₁ - h), F (n₂ + h) n₂ ≤
          ∑ h ∈ Finset.Icc 1 H, ∑ n₂ ∈ Finset.Icc 1 (N₁ - h), F (n₂ + h) n₂ := by
        have hsub : ∑ h ∈ Finset.Icc 1 N₁, ∑ n₂ ∈ Finset.Icc 1 (N₁ - h), F (n₂ + h) n₂ =
            ∑ h ∈ (Finset.Icc 1 N₁).filter (· ≤ H),
              ∑ n₂ ∈ Finset.Icc 1 (N₁ - h), F (n₂ + h) n₂ := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun h hh hnot ↦ ?_
          have hgt : H < h := by
            by_contra hle; exact hnot (Finset.mem_filter.mpr ⟨hh, not_lt.mp hle⟩)
          exact hzero h hh hgt
        rw [hsub]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ by dsimp [F]; positivity
        intro h hh
        rcases Finset.mem_filter.mp hh with ⟨hIcc, hleH⟩
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hIcc).1, hleH⟩
      have hinner : ∀ h ∈ Finset.Icc 1 H,
          ∑ n₂ ∈ Finset.Icc 1 (N₁ - h), F (n₂ + h) n₂ ≤
            (2 * Δ * S_g) * Real.expSumCap (2 * U) ((h : ℝ) * α) := by
        intro h _
        calc ∑ n₂ ∈ Finset.Icc 1 (N₁ - h), F (n₂ + h) n₂
            ≤ ∑ n₂ ∈ Finset.Icc 1 (N₁ - h),
                (‖g (n₂ + h)‖ * ‖g n₂‖) * (2 * Δ * Real.expSumCap (2 * U) ((h : ℝ) * α)) := by
              refine Finset.sum_le_sum fun n₂ _ ↦ ?_
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              have hT_eq : T (n₂ + h) n₂ = ∑ m ∈ Finset.Icc M₁ M₂,
                  (overlapWt Δ N m (n₂ + h) n₂ : ℂ) * stdExp ((m : ℝ) * ((h : ℝ) * α)) := by
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                congr 2; push_cast; ring
              rw [hT_eq]
              exact norm_sum_Icc_overlapWt_mul_stdExp_le hN0 hΔ_pos.le hM1_pos hM hM2U
                (Nat.le_add_right n₂ h)
          _ = (∑ n₂ ∈ Finset.Icc 1 (N₁ - h), ‖g (n₂ + h)‖ * ‖g n₂‖) *
                (2 * Δ * Real.expSumCap (2 * U) ((h : ℝ) * α)) := (Finset.sum_mul _ _ _).symm
          _ ≤ S_g * (2 * Δ * Real.expSumCap (2 * U) ((h : ℝ) * α)) :=
              mul_le_mul_of_nonneg_right (sum_Icc_mul_shift_le_sum_sq g N₁ h)
                (mul_nonneg (by positivity) (Real.expSumCap_nonneg (by positivity) _))
          _ = (2 * Δ * S_g) * Real.expSumCap (2 * U) ((h : ℝ) * α) := by ring
      have hcap_sum := sum_Icc_expSumCap_two_mul_le hq1 hcop hα hqΔ hΔN hU
      calc ∑ h ∈ Finset.Icc 1 N₁, ∑ n₂ ∈ Finset.Icc 1 (N₁ - h), F (n₂ + h) n₂
          ≤ ∑ h ∈ Finset.Icc 1 H, ∑ n₂ ∈ Finset.Icc 1 (N₁ - h), F (n₂ + h) n₂ := htrunc
        _ ≤ ∑ h ∈ Finset.Icc 1 H, (2 * Δ * S_g) * Real.expSumCap (2 * U) ((h : ℝ) * α) :=
            Finset.sum_le_sum hinner
        _ = (2 * Δ * S_g) * ∑ h ∈ Finset.Icc 1 H, Real.expSumCap (2 * U) ((h : ℝ) * α) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (2 * Δ * ((5 / 2) * (N / U) * L₁₀ ^ 25)) * (12 * L₁₀ * P) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hSg_le (by positivity)) hcap_sum
              (Finset.sum_nonneg fun _ _ ↦ Real.expSumCap_nonneg (by positivity) _) (by positivity)
        _ = 60 * Δ * (N / U) * L₁₀ ^ 26 * P := by ring
    -- Step 5: Assemble the total bound
    have htotal_inner :
        (∑ m ∈ Finset.Icc M₁ M₂, ∫ t in N..(2 * N), ‖innerWeightedSum g α Δ N₁ m t‖ ^ 2) ≤
          5 * Δ * N * L₁₀ ^ 25 + 120 * Δ * (N / U) * L₁₀ ^ 26 * P := by
      calc ∑ m ∈ Finset.Icc M₁ M₂, ∫ t in N..(2 * N), ‖innerWeightedSum g α Δ N₁ m t‖ ^ 2
          ≤ ∑ n₁ ∈ Finset.Icc 1 N₁, ∑ n₂ ∈ Finset.Icc 1 N₁, F n₁ n₂ := hexpand_sum
        _ = (∑ n ∈ Finset.Icc 1 N₁, F n n) +
              2 * ∑ h ∈ Finset.Icc 1 N₁, ∑ n₂ ∈ Finset.Icc 1 (N₁ - h), F (n₂ + h) n₂ :=
            sum_Icc_Icc_symm_decomp N₁ hF_symm
        _ ≤ 5 * Δ * N * L₁₀ ^ 25 + 2 * (60 * Δ * (N / U) * L₁₀ ^ 26 * P) :=
            add_le_add hdiag (mul_le_mul_of_nonneg_left hoff zero_le_two)
        _ = 5 * Δ * N * L₁₀ ^ 25 + 120 * Δ * (N / U) * L₁₀ ^ 26 * P := by ring
    have hdiag_abs : 10 * B_f ^ 2 * Δ * N * L₁₀ ^ 25 * U ≤
        10 * B_f ^ 2 * Δ * N * L₁₀ ^ 26 * P := by
      have hL25 : L₁₀ ^ 25 ≤ L₁₀ ^ 26 := by
        rw [show (26 : ℕ) = 25 + 1 from rfl, pow_succ]
        exact le_mul_of_one_le_right (by positivity) hL1
      have hUP : U ≤ P := by
        dsimp [P]
        linarith [div_nonneg hΔ_pos.le hq_pos.le, div_nonneg hΔ_pos.le hU_pos.le]
      have hmul : L₁₀ ^ 25 * U ≤ L₁₀ ^ 26 * P :=
        mul_le_mul hL25 hUP hU_pos.le (by positivity)
      have hcoef : 0 ≤ 10 * B_f ^ 2 * Δ * N := by positivity
      calc 10 * B_f ^ 2 * Δ * N * L₁₀ ^ 25 * U
          = (10 * B_f ^ 2 * Δ * N) * (L₁₀ ^ 25 * U) := by ring
        _ ≤ (10 * B_f ^ 2 * Δ * N) * (L₁₀ ^ 26 * P) := mul_le_mul_of_nonneg_left hmul hcoef
        _ = 10 * B_f ^ 2 * Δ * N * L₁₀ ^ 26 * P := by ring
    have hfinal_eq : 250 * B_f ^ 2 * Δ * N * L₁₀ ^ 26 * P =
        (250 * 10 ^ 26 : ℝ) * B_f ^ 2 * Δ * N * Real.log N ^ (26 : ℝ) * P := by
      rw [Real.rpow_ofNat]
      dsimp only [L₁₀]
      rw [mul_pow]
      ring
    calc dyadicWeightedBilinearExpSumMeanSquare f g α Δ N U
        ≤ (2 * U * B_f ^ 2) *
            (5 * Δ * N * L₁₀ ^ 25 + 120 * Δ * (N / U) * L₁₀ ^ 26 * P) :=
          hJ_le_cs.trans (mul_le_mul_of_nonneg_left htotal_inner (by positivity))
      _ = 10 * B_f ^ 2 * Δ * N * L₁₀ ^ 25 * U + 240 * B_f ^ 2 * Δ * N * L₁₀ ^ 26 * P := by
          field_simp [hU_pos.ne']; ring
      _ ≤ 10 * B_f ^ 2 * Δ * N * L₁₀ ^ 26 * P + 240 * B_f ^ 2 * Δ * N * L₁₀ ^ 26 * P :=
          add_le_add hdiag_abs le_rfl
      _ = 250 * B_f ^ 2 * Δ * N * L₁₀ ^ 26 * P := by ring
      _ = (250 * 10 ^ 26 : ℝ) * B_f ^ 2 * Δ * N * Real.log N ^ (26 : ℝ) * P := hfinal_eq

/-! ### Mikawa's dispersion bounds (Mikawa 1991, Lemmas 6 and 8) -/

/-- **Mikawa's Type I Bilinear Short-Interval Dispersion Bound** (Mikawa 1991, Lemma 6).
There exist $F > 0$ and $C_0 > 0$ such that for every sequence $g : \mathbb{N} \to \mathbb{C}$
satisfying $\|g(n)\| \le d_5(n)$ (`IsDivisorPowerBounded 5 g`), every reduced rational $a / q$
($q \ge 1$, $\gcd(|a|, q) = 1$) with $|\alpha - a / q| \le q^{-2}$, and all real $\Delta, N, U$
satisfying $q < \Delta < N / 2$ and $0 < U$,
$$J_1 \le C_0\,(\log N)^F
  \left(\Delta N \left(\Delta q^{-1/2} + (q \Delta)^{1/2}\right) +
    \Delta^2 \left(\frac{N}{U}\right)^2 + \Delta^3\right).$$
Reference: H. Mikawa, *On prime twins*, Tsukuba J. Math. 15 (1991), 19–29, Lemma 6;
-/
theorem exists_dyadicBilinearExpSumMeanSquare_le :
    ∃ F : ℝ, 0 < F ∧ ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (g : ℕ → ℂ) (α Δ N U : ℝ) (a : ℤ) (q : ℕ),
        IsDivisorPowerBounded 5 g → 1 ≤ q → Nat.Coprime a.natAbs q →
        |α - (a : ℝ) / q| ≤ ((q : ℝ) ^ 2)⁻¹ → (q : ℝ) < Δ → Δ < N / 2 → 0 < U →
        dyadicBilinearExpSumMeanSquare g α Δ N U ≤
          C₀ * Real.log N ^ F *
            (Δ * N * (Δ * (q : ℝ) ^ (-1 / 2 : ℝ) + ((q : ℝ) * Δ) ^ (1 / 2 : ℝ)) +
              Δ ^ 2 * (N / U) ^ 2 + Δ ^ 3) := by
  obtain ⟨C₂, hC₂, h_super⟩ := exists_dyadicBilinearExpSumMeanSquare_le_of_lt
  set C₁ : ℝ := (115200 * 10 ^ 27 * 20 ^ 30 : ℝ)
  set C₀ : ℝ := max C₁ C₂
  refine ⟨57, by norm_num, C₀, lt_max_of_lt_right hC₂,
    fun g α Δ N U a q hg hq1 hcop hα hqΔ hΔN hU0 ↦ ?_⟩
  have hqR : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq1
  have hΔ_pos : 0 < Δ := (zero_lt_one.trans_le hqR).trans hqΔ
  have hN2 : 2 < N := by linarith
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by linarith)
  set M_rhs : ℝ := Δ * N * (Δ * (q : ℝ) ^ (-1 / 2 : ℝ) + ((q : ℝ) * Δ) ^ (1 / 2 : ℝ)) +
    Δ ^ 2 * (N / U) ^ 2 + Δ ^ 3
  have hM_nn : 0 ≤ M_rhs := by dsimp [M_rhs]; positivity
  rcases le_or_gt U Δ with hUΔ | hΔU
  · have hsub := dyadicBilinearExpSumMeanSquare_le_of_le hg hq1 hcop hα hqΔ hΔN hU0 hUΔ
    have hL1 : 1 ≤ 20 * Real.log N := by
      have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlogN : Real.log 2 < Real.log N := Real.log_lt_log zero_lt_two hN2
      linarith
    have hlog_step : Real.log N ^ (27 : ℝ) ≤ (20 : ℝ) ^ 30 * Real.log N ^ (57 : ℝ) := by
      rw [Real.rpow_ofNat, Real.rpow_ofNat]
      calc (Real.log N) ^ 27
          ≤ (Real.log N) ^ 27 * (20 * Real.log N) ^ 30 :=
            le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL1)
        _ = (20 : ℝ) ^ 30 * (Real.log N) ^ 57 := by rw [mul_pow]; ring
    calc dyadicBilinearExpSumMeanSquare g α Δ N U
        ≤ (115200 * 10 ^ 27 : ℝ) * Real.log N ^ (27 : ℝ) * M_rhs := hsub
      _ ≤ (115200 * 10 ^ 27 : ℝ) * ((20 : ℝ) ^ 30 * Real.log N ^ (57 : ℝ)) * M_rhs :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_step (by positivity)) hM_nn
      _ = C₁ * Real.log N ^ (57 : ℝ) * M_rhs := by dsimp [C₁]; ring
      _ ≤ C₀ * Real.log N ^ (57 : ℝ) * M_rhs :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (by positivity)) hM_nn
  · exact (h_super g α Δ N U a q hg hq1 hcop hα hqΔ hΔN hΔU).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity)) hM_nn)

/-- **Mikawa's Log-Weighted Bilinear Short-Interval Dispersion Bound** (Mikawa 1991, Lemma 8).
There exist $F > 0$ and $C_0 > 0$ such that for all sequences $f, g : \mathbb{N} \to \mathbb{C}$
satisfying $\|f(n)\| \le \log n$ (`IsLogBounded f`) and $\|g(n)\| \le d_5(n)$
(`IsDivisorPowerBounded 5 g`), every reduced rational $a / q$ ($q \ge 1$, $\gcd(|a|, q) = 1$) with
$|\alpha - a / q| \le q^{-2}$, and all real $\Delta, N, U$ satisfying $q < \Delta < N / 2$ and
$0 < U < \Delta$,
$$J_3 \le C_0\,\Delta N\,(\log N)^F \left(U + \frac{\Delta}{q} + \frac{\Delta}{U} + q\right).$$
Reference: H. Mikawa, *On prime twins*, Tsukuba J. Math. 15 (1991), 19–29, Lemma 8;
-/
theorem exists_dyadicWeightedBilinearExpSumMeanSquare_le :
    ∃ F : ℝ, 0 < F ∧ ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (f g : ℕ → ℂ) (α Δ N U : ℝ) (a : ℤ) (q : ℕ),
        IsLogBounded f → IsDivisorPowerBounded 5 g → 1 ≤ q → Nat.Coprime a.natAbs q →
        |α - (a : ℝ) / q| ≤ ((q : ℝ) ^ 2)⁻¹ → (q : ℝ) < Δ → Δ < N / 2 → 0 < U → U < Δ →
        dyadicWeightedBilinearExpSumMeanSquare f g α Δ N U ≤
          C₀ * Δ * N * Real.log N ^ F * (U + Δ / (q : ℝ) + Δ / U + (q : ℝ)) := by
  refine ⟨28, by norm_num, (250 * 10 ^ 26 : ℝ), by positivity,
    fun f g α Δ N U a q hf hg hq1 hcop hα hqΔ hΔN hU0 hUΔ ↦ ?_⟩
  have hqR : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq1
  have hΔ_pos : 0 < Δ := (zero_lt_one.trans_le hqR).trans hqΔ
  have hN2 : 2 < N := by linarith
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by linarith)
  rcases lt_or_ge U 1 with hU1 | hU1
  · rw [dyadicWeightedBilinearExpSumMeanSquare_eq_zero_of_lt_one hf g α Δ N hU1]
    positivity
  · have hfb : ∀ m : ℕ, ⌈U⌉₊ ≤ m → m ≤ ⌊2 * U⌋₊ → ‖f m‖ ≤ Real.log N := by
      intro m hlo hhi
      have hm1 : 1 ≤ m := (Nat.succ_le_of_lt (Nat.ceil_pos.mpr hU0)).trans hlo
      have hmN : (m : ℝ) ≤ N :=
        (Nat.cast_le.mpr hhi).trans ((Nat.floor_le (by linarith)).trans (by linarith))
      exact ((isLogBounded_iff f).mp hf m hm1).trans
        (Real.log_le_log (Nat.cast_pos.mpr hm1) hmN)
    have hbd := dyadicWeightedBilinearExpSumMeanSquare_le_of_bdd hlogN_pos.le hfb hg
      hq1 hcop hα hqΔ hΔN (by linarith)
    refine hbd.trans_eq ?_
    rw [Real.rpow_ofNat, Real.rpow_ofNat]
    ring

/-! ### Unweighted and super-unit specializations -/

/-- Unweighted Type I bilinear short-interval dispersion bound ($g = 1$), deduced from
`exists_dyadicBilinearExpSumMeanSquare_le`. -/
theorem exists_dyadicBilinearExpSumMeanSquare_const_one_le :
    ∃ F : ℝ, 0 < F ∧ ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (α Δ N U : ℝ) (a : ℤ) (q : ℕ),
        1 ≤ q → Nat.Coprime a.natAbs q →
        |α - (a : ℝ) / q| ≤ ((q : ℝ) ^ 2)⁻¹ → (q : ℝ) < Δ → Δ < N / 2 → 0 < U →
        dyadicBilinearExpSumMeanSquare (fun _ ↦ 1) α Δ N U ≤
          C₀ * Real.log N ^ F *
            (Δ * N * (Δ * (q : ℝ) ^ (-1 / 2 : ℝ) + ((q : ℝ) * Δ) ^ (1 / 2 : ℝ)) +
              Δ ^ 2 * (N / U) ^ 2 + Δ ^ 3) := by
  obtain ⟨F, hF, C₀, hC₀, hbound⟩ := exists_dyadicBilinearExpSumMeanSquare_le
  exact ⟨F, hF, C₀, hC₀, fun α Δ N U a q ↦
    hbound (fun _ ↦ 1) α Δ N U a q (isDivisorPowerBounded_const_one (by decide))⟩

/-- Constant-$1$ outer-weight bilinear dispersion bound on the strictly super-unit range
$1 < U < \Delta$, deduced from `exists_dyadicWeightedBilinearExpSumMeanSquare_le` via
`logTwoIndicator` (rescaling by $(\log 2)^{-2}$ since every $m \ge \lceil U \rceil_+$ has
$m \ge 2$). -/
theorem exists_dyadicWeightedBilinearExpSumMeanSquare_const_one_le :
    ∃ F : ℝ, 0 < F ∧ ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (g : ℕ → ℂ) (α Δ N U : ℝ) (a : ℤ) (q : ℕ),
        IsDivisorPowerBounded 5 g → 1 ≤ q → Nat.Coprime a.natAbs q →
        |α - (a : ℝ) / q| ≤ ((q : ℝ) ^ 2)⁻¹ → (q : ℝ) < Δ → Δ < N / 2 → 1 < U → U < Δ →
        dyadicWeightedBilinearExpSumMeanSquare (fun _ ↦ 1) g α Δ N U ≤
          C₀ * Δ * N * Real.log N ^ F * (U + Δ / (q : ℝ) + Δ / U + (q : ℝ)) := by
  obtain ⟨F, hF, C₀, hC₀, hbound⟩ := exists_dyadicWeightedBilinearExpSumMeanSquare_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨F, hF, (Real.log 2)⁻¹ ^ 2 * C₀, by positivity,
    fun g α Δ N U a q hg hq1 hcop hα hqΔ hΔN hU1 hUΔ ↦ ?_⟩
  rw [dyadicWeightedBilinearExpSumMeanSquare_const_one_eq_logTwoIndicator g α Δ N hU1]
  have hle := hbound logTwoIndicator g α Δ N U a q isLogBounded_logTwoIndicator hg
    hq1 hcop hα hqΔ hΔN (zero_lt_one.trans hU1) hUΔ
  exact (mul_le_mul_of_nonneg_left hle (sq_nonneg _)).trans_eq (by ring)

end CircleMethod
