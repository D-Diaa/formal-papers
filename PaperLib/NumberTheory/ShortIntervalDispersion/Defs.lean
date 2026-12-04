module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.Floor

/-!
# Short-Interval Exponential Sums and Dyadic Dispersion Integrals

Layer (under standard Lean axioms) 3 definitions, algebraic identities, growth predicates, and
elementary mean-square
bounds for short-interval trigonometric sums
$$S(c; \alpha, t, \Delta) := \sum_{t < n \le t + \Delta} c(n)\,e(\alpha n)$$
and their dyadic bilinear, trilinear, and log-weighted bilinear mean-square integrals
$J_1, J_2, J_3$ over $[N, 2N]$.

## Main declarations

- **Short-interval exponential sums (`CircleMethod`)**:
  `CircleMethod.shortIntervalExpSum`, `CircleMethod.shortIntervalExpSum_eq_zero_of_add_lt_one`,
  `CircleMethod.shortIntervalExpSumMeanSquare`, linearity and finite-sum commutation lemmas,
  measurability and `IntervalIntegrable` instances, Cauchy–Schwarz finite-sum inequality
  `CircleMethod.shortIntervalExpSumMeanSquare_sum_le`, and elementary $L^1$ mean-square bound
  `CircleMethod.shortIntervalExpSumMeanSquare_le_mul_sum_sq`.
- **Dyadic dispersion integrals (`CircleMethod`)**:
  `CircleMethod.dyadicBilinearExpSumMeanSquare`, `CircleMethod.dyadicTrilinearExpSumMeanSquare`,
  `CircleMethod.dyadicWeightedBilinearExpSumMeanSquare`, and vanishing criteria for sub-unit dyadic
  scales (`CircleMethod.dyadicBilinearExpSumMeanSquare_eq_zero_of_lt_half`,
  `CircleMethod.dyadicWeightedBilinearExpSumMeanSquare_eq_zero_of_lt_one`).
- **Arithmetic sequence growth predicates (`CircleMethod`)**:
  `CircleMethod.IsLogBounded`, `CircleMethod.logTwoIndicator`,
  `CircleMethod.isLogBounded_logTwoIndicator`, `CircleMethod.not_isLogBounded_const_one`,
  `CircleMethod.dyadicWeightedBilinearExpSumMeanSquare_const_one_eq_logTwoIndicator`,
  `CircleMethod.IsDivisorPowerBounded`, and monotonicity/base witnesses.
-/

@[expose] public section

namespace CircleMethod

section ShortIntervalExpSum

open Complex Finset MeasureTheory Real

/-- The short-interval exponential sum
$S(c; \alpha, t, \Delta) := \sum_{t < n \le t + \Delta} c(n)\,e(\alpha n)$ over the integer
interval `Finset.Ioc ⌊t⌋₊ ⌊t + Δ⌋₊`, using `CircleMethod.stdExp`. -/
noncomputable def shortIntervalExpSum (c : ℕ → ℂ) (α t Δ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + Δ⌋₊, c n * stdExp (α * n)

/-- Definitional expansion of `CircleMethod.shortIntervalExpSum`. -/
theorem shortIntervalExpSum_def (c : ℕ → ℂ) (α t Δ : ℝ) :
    shortIntervalExpSum c α t Δ =
      ∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + Δ⌋₊, c n * stdExp (α * n) := rfl

@[simp]
theorem shortIntervalExpSum_zero (α t Δ : ℝ) : shortIntervalExpSum 0 α t Δ = 0 := by
  simp [shortIntervalExpSum_def]

/-- `shortIntervalExpSum` is additive in the coefficient sequence. -/
theorem shortIntervalExpSum_add (c₁ c₂ : ℕ → ℂ) (α t Δ : ℝ) :
    shortIntervalExpSum (c₁ + c₂) α t Δ =
      shortIntervalExpSum c₁ α t Δ + shortIntervalExpSum c₂ α t Δ := by
  simp only [shortIntervalExpSum_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- `shortIntervalExpSum` is homogeneous under left scalar multiplication. -/
theorem shortIntervalExpSum_const_mul (z : ℂ) (c : ℕ → ℂ) (α t Δ : ℝ) :
    shortIntervalExpSum (fun n ↦ z * c n) α t Δ = z * shortIntervalExpSum c α t Δ := by
  simp only [shortIntervalExpSum_def, mul_assoc, ← Finset.mul_sum]

/-- `shortIntervalExpSum` commutes with finite sums of coefficient sequences. -/
theorem shortIntervalExpSum_finset_sum {ι : Type*} (s : Finset ι) (c : ι → ℕ → ℂ) (α t Δ : ℝ) :
    shortIntervalExpSum (fun n ↦ ∑ i ∈ s, c i n) α t Δ =
      ∑ i ∈ s, shortIntervalExpSum (c i) α t Δ := by
  simp only [shortIntervalExpSum_def, Finset.sum_mul]; exact Finset.sum_comm

/-- Two sequences agreeing on `Finset.Ioc ⌊t⌋₊ ⌊t + Δ⌋₊` have equal short-interval exponential
sums. -/
theorem shortIntervalExpSum_congr {c₁ c₂ : ℕ → ℂ} {α t Δ : ℝ}
    (h : ∀ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + Δ⌋₊, c₁ n = c₂ n) :
    shortIntervalExpSum c₁ α t Δ = shortIntervalExpSum c₂ α t Δ :=
  Finset.sum_congr rfl fun n hn ↦ by rw [h n hn]

/-- At zero frequency $\alpha = 0$, `shortIntervalExpSum` reduces to the unmodulated short-interval
sum $\sum_{t < n \le t + \Delta} c(n)$. -/
@[simp]
theorem shortIntervalExpSum_zero_freq (c : ℕ → ℂ) (t Δ : ℝ) :
    shortIntervalExpSum c 0 t Δ = ∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + Δ⌋₊, c n := by
  simp [shortIntervalExpSum_def]

/-- When $t + \Delta < 1$, the summation window
$(\lfloor t \rfloor_+, \lfloor t + \Delta \rfloor_+]$ is empty and `shortIntervalExpSum` vanishes
identically. -/
theorem shortIntervalExpSum_eq_zero_of_add_lt_one (c : ℕ → ℂ) (α : ℝ) {t Δ : ℝ}
    (htΔ : t + Δ < 1) : shortIntervalExpSum c α t Δ = 0 := by
  rw [shortIntervalExpSum_def, Nat.floor_eq_zero.mpr htΔ]
  simp

/-- Triangle inequality for `shortIntervalExpSum`. -/
theorem norm_shortIntervalExpSum_le (c : ℕ → ℂ) (α t Δ : ℝ) :
    ‖shortIntervalExpSum c α t Δ‖ ≤ ∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + Δ⌋₊, ‖c n‖ :=
  (norm_sum_le _ _).trans <| le_of_eq <|
    Finset.sum_congr rfl fun n _ ↦ by rw [norm_mul, norm_stdExp, mul_one]

/-- The map $t \mapsto \sum_{t < n \le t + \Delta} c(n)\,e(\alpha n)$ is measurable. -/
@[fun_prop]
theorem measurable_shortIntervalExpSum (c : ℕ → ℂ) (α Δ : ℝ) :
    Measurable fun t : ℝ ↦ shortIntervalExpSum c α t Δ :=
  (measurable_of_countable fun p : ℕ × ℕ ↦
    ∑ n ∈ Finset.Ioc p.1 p.2, c n * stdExp (α * n)).comp
      (Measurable.prodMk Nat.measurable_floor
        (Nat.measurable_floor.comp (measurable_id.add_const Δ)))

/-- The squared norm $t \mapsto \|S(c; \alpha, t, \Delta)\|^2$ is interval integrable on any real
interval $[a, b]$. -/
theorem intervalIntegrable_norm_shortIntervalExpSum_sq (c : ℕ → ℂ) (α Δ a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ ‖shortIntervalExpSum c α t Δ‖ ^ 2) volume a b := by
  set M : ℝ := ∑ n ∈ Finset.Iic ⌊max a b + Δ⌋₊, ‖c n‖
  refine (intervalIntegrable_const (c := M ^ 2)).mono_fun'
    (((measurable_shortIntervalExpSum c α Δ).norm).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have ht_le : t ≤ max a b := (Set.uIoc_subset_uIcc ht).2
  have hsub : Finset.Ioc ⌊t⌋₊ ⌊t + Δ⌋₊ ⊆ Finset.Iic ⌊max a b + Δ⌋₊ := fun n hn ↦
    Finset.mem_Iic.mpr ((Finset.mem_Ioc.mp hn).2.trans (Nat.floor_mono (by linarith)))
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_shortIntervalExpSum_le c α t Δ).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _)) 2

/-- The dyadic mean-square integral
$\int_N^{2N} \left|\sum_{t < n \le t + \Delta} c(n)\,e(\alpha n)\right|^2 dt$. -/
noncomputable def shortIntervalExpSumMeanSquare (c : ℕ → ℂ) (α Δ N : ℝ) : ℝ :=
  ∫ t in N..(2 * N), ‖shortIntervalExpSum c α t Δ‖ ^ 2

/-- Definitional expansion of `CircleMethod.shortIntervalExpSumMeanSquare`. -/
theorem shortIntervalExpSumMeanSquare_def (c : ℕ → ℂ) (α Δ N : ℝ) :
    shortIntervalExpSumMeanSquare c α Δ N =
      ∫ t in N..(2 * N), ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + Δ⌋₊, c n * stdExp (α * n)‖ ^ 2 := rfl

@[simp]
theorem shortIntervalExpSumMeanSquare_zero (α Δ N : ℝ) :
    shortIntervalExpSumMeanSquare 0 α Δ N = 0 := by simp [shortIntervalExpSumMeanSquare]

/-- For $N \ge 0$, `shortIntervalExpSumMeanSquare` is nonnegative. -/
theorem shortIntervalExpSumMeanSquare_nonneg (c : ℕ → ℂ) (α Δ : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    0 ≤ shortIntervalExpSumMeanSquare c α Δ N :=
  intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _

/-- Scaling a sequence by $z \in \mathbb{C}$ scales its mean-square integral by $\|z\|^2$. -/
theorem shortIntervalExpSumMeanSquare_const_mul (z : ℂ) (c : ℕ → ℂ) (α Δ N : ℝ) :
    shortIntervalExpSumMeanSquare (fun n ↦ z * c n) α Δ N =
      ‖z‖ ^ 2 * shortIntervalExpSumMeanSquare c α Δ N := by
  simp only [shortIntervalExpSumMeanSquare, shortIntervalExpSum_const_mul, norm_mul, mul_pow,
    intervalIntegral.integral_const_mul]

/-- Two sequences agreeing on `Finset.Ioc ⌊N⌋₊ ⌊2 * N + Δ⌋₊` have equal mean-square integrals over
$[N, 2N]$ when $N \ge 0$. -/
theorem shortIntervalExpSumMeanSquare_congr {c₁ c₂ : ℕ → ℂ} {α Δ N : ℝ} (hN : 0 ≤ N)
    (h : ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N + Δ⌋₊, c₁ n = c₂ n) :
    shortIntervalExpSumMeanSquare c₁ α Δ N = shortIntervalExpSumMeanSquare c₂ α Δ N := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le (by linarith : N ≤ 2 * N)] at ht
  congr 2
  refine shortIntervalExpSum_congr fun n hn ↦ h n ?_
  rw [Finset.mem_Ioc] at hn ⊢
  exact ⟨(Nat.floor_mono ht.1).trans_lt hn.1, hn.2.trans (Nat.floor_mono (by linarith [ht.2]))⟩

/-- Cauchy–Schwarz bound for the mean-square of a finite sum of sequences:
$\int_N^{2N} \left|\sum_{i \in s} S(c_i; \alpha, t, \Delta)\right|^2 dt \le
|s| \sum_{i \in s} \int_N^{2N} |S(c_i; \alpha, t, \Delta)|^2\,dt$ for $N \ge 0$. -/
theorem shortIntervalExpSumMeanSquare_sum_le {ι : Type*} (s : Finset ι) (c : ι → ℕ → ℂ)
    (α Δ : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    shortIntervalExpSumMeanSquare (fun n ↦ ∑ i ∈ s, c i n) α Δ N ≤
      (#s : ℝ) * ∑ i ∈ s, shortIntervalExpSumMeanSquare (c i) α Δ N := by
  have hint_i : ∀ i ∈ s,
      IntervalIntegrable (fun t ↦ ‖shortIntervalExpSum (c i) α t Δ‖ ^ 2) volume N (2 * N) :=
    fun i _ ↦ intervalIntegrable_norm_shortIntervalExpSum_sq (c i) α Δ N (2 * N)
  have hint_sum : IntervalIntegrable
      (fun t ↦ (#s : ℝ) * ∑ i ∈ s, ‖shortIntervalExpSum (c i) α t Δ‖ ^ 2) volume N (2 * N) := by
    have heq : (fun t ↦ ∑ i ∈ s, ‖shortIntervalExpSum (c i) α t Δ‖ ^ 2) =
        ∑ i ∈ s, fun t ↦ ‖shortIntervalExpSum (c i) α t Δ‖ ^ 2 := by
      funext t; simp only [Finset.sum_apply]
    exact (heq ▸ IntervalIntegrable.sum s hint_i).const_mul (#s : ℝ)
  calc shortIntervalExpSumMeanSquare (fun n ↦ ∑ i ∈ s, c i n) α Δ N
      ≤ ∫ t in N..(2 * N), (#s : ℝ) * ∑ i ∈ s, ‖shortIntervalExpSum (c i) α t Δ‖ ^ 2 := by
        refine intervalIntegral.integral_mono_on (by linarith)
          (intervalIntegrable_norm_shortIntervalExpSum_sq _ α Δ N (2 * N)) hint_sum fun t _ ↦ ?_
        rw [shortIntervalExpSum_finset_sum]
        exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
    _ = (#s : ℝ) * ∑ i ∈ s, shortIntervalExpSumMeanSquare (c i) α Δ N := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hint_i]; rfl

/-- Elementary $L^1$ upper bound for `shortIntervalExpSumMeanSquare` on $[N, 2N]$ ($N \ge 0$):
$\int_N^{2N} |S(c; \alpha, t, \Delta)|^2\,dt \le
N \left(\sum_{\lfloor N \rfloor_+ < n \le \lfloor 2N + \Delta \rfloor_+} \|c(n)\|\right)^2$. -/
theorem shortIntervalExpSumMeanSquare_le_mul_sum_sq (c : ℕ → ℂ) (α Δ : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    shortIntervalExpSumMeanSquare c α Δ N ≤
      N * (∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N + Δ⌋₊, ‖c n‖) ^ 2 := by
  set M : ℝ := ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N + Δ⌋₊, ‖c n‖
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : N ≤ 2 * N)
    (intervalIntegrable_norm_shortIntervalExpSum_sq c α Δ N (2 * N))
    (continuous_const.intervalIntegrable _ _) (g := fun _ ↦ M ^ 2) fun t ht ↦ by
      have hsub : Finset.Ioc ⌊t⌋₊ ⌊t + Δ⌋₊ ⊆ Finset.Ioc ⌊N⌋₊ ⌊2 * N + Δ⌋₊ := fun n hn ↦ by
        rw [Finset.mem_Ioc] at hn ⊢
        exact ⟨(Nat.floor_mono ht.1).trans_lt hn.1,
          hn.2.trans (Nat.floor_mono (by linarith [ht.2]))⟩
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_shortIntervalExpSum_le c α t Δ).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _)) 2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  exact hmono.trans_eq (by ring)

end ShortIntervalExpSum

/-! ### Dyadic bilinear, trilinear, and log-weighted mean-square integrals -/

section DyadicDispersionAndBounds

open Complex Finset MeasureTheory Real
open scoped ArithmeticFunction.zeta

/-- The dyadic bilinear short-interval exponential sum mean-square
$$J_1 := \int_N^{2N} \left|\sum_{\substack{t < mn \le t + \Delta \\ U \le m \le 2U}}
g(n)\,e(\alpha mn)\right|^2 dt.$$ -/
noncomputable def dyadicBilinearExpSumMeanSquare (g : ℕ → ℂ) (α Δ N U : ℝ) : ℝ :=
  shortIntervalExpSumMeanSquare
    (fun k ↦ ∑ p ∈ k.divisorsAntidiagonal with ⌈U⌉₊ ≤ p.1 ∧ p.1 ≤ ⌊2 * U⌋₊, g p.2) α Δ N

/-- Definitional expansion of `CircleMethod.dyadicBilinearExpSumMeanSquare`. -/
theorem dyadicBilinearExpSumMeanSquare_def (g : ℕ → ℂ) (α Δ N U : ℝ) :
    dyadicBilinearExpSumMeanSquare g α Δ N U =
      shortIntervalExpSumMeanSquare
        (fun k ↦ ∑ p ∈ k.divisorsAntidiagonal with ⌈U⌉₊ ≤ p.1 ∧ p.1 ≤ ⌊2 * U⌋₊, g p.2) α Δ N :=
  rfl

/-- For $N \ge 0$, `dyadicBilinearExpSumMeanSquare` is nonnegative. -/
theorem dyadicBilinearExpSumMeanSquare_nonneg (g : ℕ → ℂ) (α Δ : ℝ) {N : ℝ} (hN : 0 ≤ N)
    (U : ℝ) : 0 ≤ dyadicBilinearExpSumMeanSquare g α Δ N U :=
  shortIntervalExpSumMeanSquare_nonneg _ α Δ hN

/-- When $0 < U < 1/2$, no positive integer $m$ satisfies $U \le m \le 2U$, so
`dyadicBilinearExpSumMeanSquare` vanishes identically. -/
theorem dyadicBilinearExpSumMeanSquare_eq_zero_of_lt_half (g : ℕ → ℂ) (α Δ N : ℝ) {U : ℝ}
    (hU0 : 0 < U) (hU : U < 1 / 2) :
    dyadicBilinearExpSumMeanSquare g α Δ N U = 0 := by
  have hceil : 1 ≤ ⌈U⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hU0).ne'
  have hfloor : ⌊2 * U⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
  have hfun : (fun k : ℕ ↦ ∑ p ∈ k.divisorsAntidiagonal with ⌈U⌉₊ ≤ p.1 ∧ p.1 ≤ ⌊2 * U⌋₊, g p.2) =
      0 := by
    funext k; simp only [Pi.zero_apply]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have := (Finset.mem_filter.mp hp).2; omega
  rw [dyadicBilinearExpSumMeanSquare_def, hfun, shortIntervalExpSumMeanSquare_zero]

/-- The dyadic trilinear short-interval exponential sum mean-square
$$J_2 := \int_N^{2N} \left|\sum_{\substack{t < dl \le t + \Delta \\ C \le l \le 2C}}
\left(\sum_{\substack{mn = d \\ U \le m \le 2U,\, V \le n \le 2V}} g(n)\right)
e(\alpha dl)\right|^2 dt.$$ -/
noncomputable def dyadicTrilinearExpSumMeanSquare (g : ℕ → ℂ) (α Δ N U V C : ℝ) : ℝ :=
  shortIntervalExpSumMeanSquare
    (fun k ↦ ∑ p ∈ k.divisorsAntidiagonal with ⌈C⌉₊ ≤ p.2 ∧ p.2 ≤ ⌊2 * C⌋₊,
      ∑ q ∈ p.1.divisorsAntidiagonal with
        ⌈U⌉₊ ≤ q.1 ∧ q.1 ≤ ⌊2 * U⌋₊ ∧ ⌈V⌉₊ ≤ q.2 ∧ q.2 ≤ ⌊2 * V⌋₊, g q.2) α Δ N

/-- Definitional expansion of `CircleMethod.dyadicTrilinearExpSumMeanSquare`. -/
theorem dyadicTrilinearExpSumMeanSquare_def (g : ℕ → ℂ) (α Δ N U V C : ℝ) :
    dyadicTrilinearExpSumMeanSquare g α Δ N U V C =
      shortIntervalExpSumMeanSquare
        (fun k ↦ ∑ p ∈ k.divisorsAntidiagonal with ⌈C⌉₊ ≤ p.2 ∧ p.2 ≤ ⌊2 * C⌋₊,
          ∑ q ∈ p.1.divisorsAntidiagonal with
            ⌈U⌉₊ ≤ q.1 ∧ q.1 ≤ ⌊2 * U⌋₊ ∧ ⌈V⌉₊ ≤ q.2 ∧ q.2 ≤ ⌊2 * V⌋₊, g q.2) α Δ N := rfl

/-- For $N \ge 0$, `dyadicTrilinearExpSumMeanSquare` is nonnegative. -/
theorem dyadicTrilinearExpSumMeanSquare_nonneg (g : ℕ → ℂ) (α Δ : ℝ) {N : ℝ} (hN : 0 ≤ N)
    (U V C : ℝ) : 0 ≤ dyadicTrilinearExpSumMeanSquare g α Δ N U V C :=
  shortIntervalExpSumMeanSquare_nonneg _ α Δ hN

/-- The dyadic weighted bilinear short-interval exponential sum mean-square
$$J_3 := \int_N^{2N} \left|\sum_{\substack{t < mn \le t + \Delta \\ U \le m \le 2U}}
f(m)\,g(n)\,e(\alpha mn)\right|^2 dt.$$ -/
noncomputable def dyadicWeightedBilinearExpSumMeanSquare (f g : ℕ → ℂ) (α Δ N U : ℝ) : ℝ :=
  shortIntervalExpSumMeanSquare
    (fun k ↦ ∑ p ∈ k.divisorsAntidiagonal with ⌈U⌉₊ ≤ p.1 ∧ p.1 ≤ ⌊2 * U⌋₊, f p.1 * g p.2)
    α Δ N

/-- Definitional expansion of `CircleMethod.dyadicWeightedBilinearExpSumMeanSquare`. -/
theorem dyadicWeightedBilinearExpSumMeanSquare_def (f g : ℕ → ℂ) (α Δ N U : ℝ) :
    dyadicWeightedBilinearExpSumMeanSquare f g α Δ N U =
      shortIntervalExpSumMeanSquare
        (fun k ↦ ∑ p ∈ k.divisorsAntidiagonal with ⌈U⌉₊ ≤ p.1 ∧ p.1 ≤ ⌊2 * U⌋₊, f p.1 * g p.2)
        α Δ N := rfl

/-- For $N \ge 0$, `dyadicWeightedBilinearExpSumMeanSquare` is nonnegative. -/
theorem dyadicWeightedBilinearExpSumMeanSquare_nonneg (f g : ℕ → ℂ) (α Δ : ℝ) {N : ℝ}
    (hN : 0 ≤ N) (U : ℝ) : 0 ≤ dyadicWeightedBilinearExpSumMeanSquare f g α Δ N U :=
  shortIntervalExpSumMeanSquare_nonneg _ α Δ hN

/-- Logarithmic sequence growth bound $\|f(n)\| \le \log n$ for all $n \ge 1$. -/
def IsLogBounded (f : ℕ → ℂ) : Prop := ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ Real.log n

/-- Characterization of `CircleMethod.IsLogBounded`. -/
theorem isLogBounded_iff (f : ℕ → ℂ) :
    IsLogBounded f ↔ ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ Real.log n := Iff.rfl

/-- Every `IsLogBounded` sequence vanishes at $n = 1$ since $\log 1 = 0$. -/
theorem IsLogBounded.apply_one {f : ℕ → ℂ} (hf : IsLogBounded f) : f 1 = 0 := by
  have h1 := hf 1 le_rfl
  rw [Nat.cast_one, Real.log_one] at h1
  exact norm_le_zero_iff.mp h1

/-- The zero sequence satisfies `IsLogBounded`. -/
theorem isLogBounded_zero : IsLogBounded 0 := fun n hn ↦ by
  simp only [Pi.zero_apply, norm_zero]; exact Real.log_nonneg (by exact_mod_cast hn)

/-- Counterexample showing that the constant sequence $f(n) = 1$ fails `IsLogBounded` at $n = 1$,
since $\|1\| = 1 > 0 = \log 1$. -/
theorem not_isLogBounded_const_one : ¬ IsLogBounded (fun _ ↦ 1) := fun h ↦ by
  have := h.apply_one; norm_num at this

/-- When $U < 1$ and `IsLogBounded f` holds, every divisor $m \ge 1$ in $[U, 2U]$ satisfies
$m \le \lfloor 2U \rfloor_+ \le 1$, so $m = 1$ and $f(1) = 0$; hence $J_3 = 0$. -/
theorem dyadicWeightedBilinearExpSumMeanSquare_eq_zero_of_lt_one {f : ℕ → ℂ} (hf : IsLogBounded f)
    (g : ℕ → ℂ) (α Δ N : ℝ) {U : ℝ} (hU : U < 1) :
    dyadicWeightedBilinearExpSumMeanSquare f g α Δ N U = 0 := by
  have hfloor : ⌊2 * U⌋₊ ≤ 1 := by
    by_cases h0 : 0 ≤ 2 * U
    · exact Nat.lt_succ_iff.mp ((Nat.floor_lt h0).mpr (by norm_num; linarith))
    · simp [Nat.floor_of_nonpos (le_of_not_ge h0)]
  have hfun : (fun k : ℕ ↦ ∑ p ∈ k.divisorsAntidiagonal with ⌈U⌉₊ ≤ p.1 ∧ p.1 ≤ ⌊2 * U⌋₊,
      f p.1 * g p.2) = 0 := by
    funext k; simp only [Pi.zero_apply]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rcases Finset.mem_filter.mp hp with ⟨hmem, _, hle⟩
    rcases Nat.mem_divisorsAntidiagonal.mp hmem with ⟨hmul, hk0⟩
    have hp1_pos : 1 ≤ p.1 :=
      Nat.one_le_iff_ne_zero.mpr fun hp0 ↦ hk0 (by rw [← hmul, hp0, zero_mul])
    have hp1 : p.1 = 1 := le_antisymm (hle.trans hfloor) hp1_pos
    rw [hp1, hf.apply_one, zero_mul]
  rw [dyadicWeightedBilinearExpSumMeanSquare_def, hfun, shortIntervalExpSumMeanSquare_zero]

/-- The truncated constant sequence $\mathbf{1}_{n \ge 2} \log 2$, which satisfies `IsLogBounded`
and agrees up to the scalar $\log 2$ with the constant sequence $1$ on all $n \ge 2$. -/
noncomputable def logTwoIndicator (n : ℕ) : ℂ := if 2 ≤ n then (Real.log 2 : ℂ) else 0

/-- Definitional expansion of `CircleMethod.logTwoIndicator`. -/
theorem logTwoIndicator_def (n : ℕ) :
    logTwoIndicator n = if 2 ≤ n then (Real.log 2 : ℂ) else 0 := rfl

/-- `logTwoIndicator` satisfies `IsLogBounded`. -/
theorem isLogBounded_logTwoIndicator : IsLogBounded logTwoIndicator := fun n hn ↦ by
  rw [logTwoIndicator_def]
  split_ifs with h2
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg one_le_two)]
    exact Real.log_le_log zero_lt_two (by exact_mod_cast h2)
  · rw [norm_zero]; exact Real.log_nonneg (by exact_mod_cast hn)

/-- For $U > 1$, every summation index $m \in [\lceil U \rceil_+, \lfloor 2 U \rfloor_+]$ satisfies
$m \ge 2$, so the $f = 1$ weighted bilinear mean-square equals $(\log 2)^{-2}$ times the
`logTwoIndicator` weighted bilinear mean-square. -/
theorem dyadicWeightedBilinearExpSumMeanSquare_const_one_eq_logTwoIndicator
    (g : ℕ → ℂ) (α Δ N : ℝ) {U : ℝ} (hU : 1 < U) :
    dyadicWeightedBilinearExpSumMeanSquare (fun _ ↦ 1) g α Δ N U =
      (Real.log 2)⁻¹ ^ 2 * dyadicWeightedBilinearExpSumMeanSquare logTwoIndicator g α Δ N U := by
  have hlog2C : (Real.log 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos one_lt_two).ne'
  have hfun : (fun k : ℕ ↦ ∑ p ∈ k.divisorsAntidiagonal with ⌈U⌉₊ ≤ p.1 ∧ p.1 ≤ ⌊2 * U⌋₊,
      (1 : ℂ) * g p.2) = fun k : ℕ ↦ (Real.log 2 : ℂ)⁻¹ *
        ∑ p ∈ k.divisorsAntidiagonal with ⌈U⌉₊ ≤ p.1 ∧ p.1 ≤ ⌊2 * U⌋₊,
          logTwoIndicator p.1 * g p.2 := by
    funext k; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have h2 : 2 ≤ p.1 := by
      have : (1 : ℝ) < (p.1 : ℝ) := hU.trans_le (Nat.ceil_le.mp (Finset.mem_filter.mp hp).2.1)
      exact_mod_cast this
    rw [logTwoIndicator_def, ite_eq_left h2, ← mul_assoc, inv_mul_cancel₀ hlog2C]
  rw [dyadicWeightedBilinearExpSumMeanSquare_def, dyadicWeightedBilinearExpSumMeanSquare_def, hfun,
    shortIntervalExpSumMeanSquare_const_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.log_nonneg one_le_two)]

/-- Divisor-power majorant bound $\|g(n)\| \le d_k(n)$ for all $n \ge 1$, where
$d_k = \zeta^k : \mathrm{ArithmeticFunction}\,\mathbb{N}$ is the $k$-fold Dirichlet convolution
power of the constant-one arithmetic function $\zeta$. -/
def IsDivisorPowerBounded (k : ℕ) (g : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ (((ζ : ArithmeticFunction ℕ) ^ k) n : ℝ)

/-- Characterization of `CircleMethod.IsDivisorPowerBounded`. -/
theorem isDivisorPowerBounded_iff (k : ℕ) (g : ℕ → ℂ) :
    IsDivisorPowerBounded k g ↔
      ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ (((ζ : ArithmeticFunction ℕ) ^ k) n : ℝ) := Iff.rfl

/-- The zero sequence satisfies `IsDivisorPowerBounded k` for every $k \in \mathbb{N}$. -/
theorem isDivisorPowerBounded_zero (k : ℕ) : IsDivisorPowerBounded k 0 := fun _ _ ↦ by
  simp only [Pi.zero_apply, norm_zero]; exact Nat.cast_nonneg _

private lemma one_le_zeta_pow {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    1 ≤ ((ζ : ArithmeticFunction ℕ) ^ k) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m generalizing n with
  | zero => simp [Nat.pos_iff_ne_zero.mp hn]
  | succ m ih =>
    rw [pow_succ, ArithmeticFunction.mul_apply]
    have hmem : (n, 1) ∈ n.divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one n, Nat.pos_iff_ne_zero.mp hn⟩
    have hterm : 1 ≤ ((ζ : ArithmeticFunction ℕ) ^ (m + 1)) n * (ζ : ArithmeticFunction ℕ) 1 := by
      simpa using ih hn
    exact hterm.trans (Finset.single_le_sum
      (f := fun p : ℕ × ℕ ↦ ((ζ : ArithmeticFunction ℕ) ^ (m + 1)) p.1 *
        (ζ : ArithmeticFunction ℕ) p.2) (fun _ _ ↦ Nat.zero_le _) hmem)

/-- Monotonicity of $d_k(n) = (\zeta^k)(n)$ in the exponent $k \ge 1$ for $n \in \mathbb{N}$. -/
theorem zeta_pow_mono_left {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (n : ℕ) :
    ((ζ : ArithmeticFunction ℕ) ^ j) n ≤ ((ζ : ArithmeticFunction ℕ) ^ k) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hj
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (hj.trans hjk)
    simp
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
    clear hjk
    induction d with
    | zero => simp
    | succ d ih =>
      refine ih.trans ?_
      rw [Nat.add_succ, pow_succ, ArithmeticFunction.mul_apply]
      have hmem : (n, 1) ∈ n.divisorsAntidiagonal :=
        Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one n, hn.ne'⟩
      have hterm : ((ζ : ArithmeticFunction ℕ) ^ (j + d)) n ≤
          ((ζ : ArithmeticFunction ℕ) ^ (j + d)) n * (ζ : ArithmeticFunction ℕ) 1 := by
        simp
      exact hterm.trans (Finset.single_le_sum
        (f := fun p : ℕ × ℕ ↦ ((ζ : ArithmeticFunction ℕ) ^ (j + d)) p.1 *
          (ζ : ArithmeticFunction ℕ) p.2) (fun _ _ ↦ Nat.zero_le _) hmem)

/-- Monotonicity of `IsDivisorPowerBounded` in the divisor-power exponent $k \ge 1$. -/
theorem IsDivisorPowerBounded.mono {j k : ℕ} {g : ℕ → ℂ} (hj : 1 ≤ j) (hjk : j ≤ k)
    (hg : IsDivisorPowerBounded j g) : IsDivisorPowerBounded k g := fun n hn ↦
  (hg n hn).trans (by exact_mod_cast zeta_pow_mono_left hj hjk n)

/-- For $k \ge 1$, the constant sequence $g(n) = 1$ satisfies `IsDivisorPowerBounded k`. -/
theorem isDivisorPowerBounded_const_one {k : ℕ} (hk : 1 ≤ k) :
    IsDivisorPowerBounded k (fun _ ↦ 1) := fun _ hn ↦ by
  rw [norm_one]; exact_mod_cast one_le_zeta_pow hk hn

/-- Evaluating $d_k(1) = (\zeta^k)(1) = 1$ for every $k \in \mathbb{N}$. -/
@[simp]
theorem zeta_pow_apply_one (k : ℕ) : ((ζ : ArithmeticFunction ℕ) ^ k) 1 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one]
    simp [ih]

/-- Negative witness: for every $k \in \mathbb{N}$, the constant sequence $g(n) = 2$ violates
`IsDivisorPowerBounded k` at $n = 1$, since $d_k(1) = 1 < 2$. -/
theorem not_isDivisorPowerBounded_const_two (k : ℕ) :
    ¬ IsDivisorPowerBounded k (fun _ ↦ 2) := fun h ↦ by
  have h1 := h 1 le_rfl
  rw [zeta_pow_apply_one, Nat.cast_one] at h1; norm_num at h1

end DyadicDispersionAndBounds

end CircleMethod
