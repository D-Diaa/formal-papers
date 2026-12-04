module

public import PaperLib.Probability.Moments.Central
public import PaperLib.Probability.Moments.FourthMomentDeviation
public import PaperLib.Probability.MonteCarlo.Multilevel.Basic

/-!
# Finite-Sample Power Sums, Fourth $h$-Statistic, Polyache, and Variance Factors

This module develops deterministic finite-sample power sums, higher-order unbiased symmetric
sample-moment statistics, population and sample variance-of-sample-variance factors, finite-sample
sign witnesses, and $L^4$ power-sum integrability guards:

1. **Finite-sample power sums** (`ProbabilityTheory.powerSum`):
   $S_r(N, y) = \sum_{n=0}^{N-1} y_n^r$, equipped with `_def`, `@[simp, grind =]` `_apply`,
   boundary evaluations, sample-count recursion, congruence, homogeneity, parity, binomial shift
   expansions, degree-$4$ monomial product expansions, and the exact bridge from
   `ProbabilityTheory.mcSampleBesselVariance` to `powerSum` for all $N \in \mathbb{N}$
   (`ProbabilityTheory.mcSampleBesselVariance_eq_powerSum`).
2. **Dwyer's fourth $h$-statistic and Tracy--Gupta polyache** (`ProbabilityTheory.hStat4`,
   `ProbabilityTheory.polyache22`): unbiased symmetric estimators of the fourth central moment
   $\mu_4$ and squared variance $\mu_2^2$ for $N \ge 4$ (totalized to $0$ for $N \le 3$), with
   exact degree-$4$ homogeneity and unconditional shift invariance for all $N \in \mathbb{N}$.
3. **Population and sample variance-of-sample-variance factors**
   (`ProbabilityTheory.sampleVarPopFactor`, `ProbabilityTheory.mcSampleVarFactor`):
   $V_2(N, \mu_2, \mu_4) = \mu_4 - \mu_2^2 (N - 3)/(N - 1)$ and its $h$-statistic estimator
   $\widehat{V}_{2,N}(y) = h_4(N, y) - h_{\{2,2\}}(N, y) (N - 3)/(N - 1)$, with nonnegativity of
   $V_2$ for $N \ge 2$ when $\mu_2^2 \le \mu_4$ and finite-sample sign witnesses showing that
   $\widehat{V}_{2,4}$ takes both negative ($-32/9$ on $(-1, -1, 1, 1)$) and positive ($2500$ on
   $(0, 0, 0, 10)$) values.
4. **Central-moment nonnegativity and $L^4$ power-sum integrability**: distributional invariance
   of central moments (`ProbabilityTheory.IdentDistrib.centralMoment_eq`), the bound
   $\mu_2(Y; \mu)^2 \le \mu_4(Y; \mu)$
   (`ProbabilityTheory.sq_centralMoment_two_le_centralMoment_four`),
   nonnegativity `ProbabilityTheory.sampleVarPopFactor_centralMoment_nonneg` for $Y \in L^4(\mu)$,
   fourfold product integrability (`ProbabilityTheory.integrable_mul_four_of_memLp_four`), and
   integrability of $S_r(N, Y)$ ($r \le 4$) and degree-$4$ power-sum monomials.

## Main declarations

- `ProbabilityTheory.powerSum`, `ProbabilityTheory.powerSum_def`,
  `ProbabilityTheory.powerSum_apply`, `ProbabilityTheory.powerSum_const_mul`,
  `ProbabilityTheory.powerSum_add_const`, `ProbabilityTheory.mcSampleBesselVariance_eq_powerSum`
- `ProbabilityTheory.hStat4`, `ProbabilityTheory.hStat4_def`, `ProbabilityTheory.hStat4_apply`,
  `ProbabilityTheory.hStat4_const_mul`, `ProbabilityTheory.hStat4_add_const`
- `ProbabilityTheory.polyache22`, `ProbabilityTheory.polyache22_def`,
  `ProbabilityTheory.polyache22_apply`, `ProbabilityTheory.polyache22_const_mul`,
  `ProbabilityTheory.polyache22_add_const`
- `ProbabilityTheory.sampleVarPopFactor`, `ProbabilityTheory.sampleVarPopFactor_def`,
  `ProbabilityTheory.sampleVarPopFactor_apply`, `ProbabilityTheory.sampleVarPopFactor_nonneg`,
  `ProbabilityTheory.sampleVarPopFactor_centralMoment_nonneg`
- `ProbabilityTheory.mcSampleVarFactor`, `ProbabilityTheory.mcSampleVarFactor_def`,
  `ProbabilityTheory.mcSampleVarFactor_apply`, `ProbabilityTheory.mcSampleVarFactor_const_mul`,
  `ProbabilityTheory.mcSampleVarFactor_add_const`,
  `ProbabilityTheory.exists_mcSampleVarFactor_neg`,
  `ProbabilityTheory.exists_mcSampleVarFactor_pos`
- `ProbabilityTheory.sq_centralMoment_two_le_centralMoment_four`,
  `ProbabilityTheory.IdentDistrib.centralMoment_eq`,
  `ProbabilityTheory.integrable_mul_four_of_memLp_four`,
  `ProbabilityTheory.integrable_powerSum`
-/

public section

namespace ProbabilityTheory

open Finset MeasureTheory
open scoped ENNReal

/-! ### Finite-sample power sums, $h$-statistics, and variance factors -/

section DeterministicSampleMoments

/-- The $r$-th finite-sample power sum $S_r(N, y) = \sum_{n=0}^{N-1} y_n^r$. -/
noncomputable def powerSum (r N : ℕ) (y : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, y n ^ r

/-- Definitional expansion of `ProbabilityTheory.powerSum`. -/
theorem powerSum_def (r N : ℕ) (y : ℕ → ℝ) :
    powerSum r N y = ∑ n ∈ Finset.range N, y n ^ r := by rfl

/-- Definitional evaluation formula for `ProbabilityTheory.powerSum`. -/
@[simp, grind =]
lemma powerSum_apply (r N : ℕ) (y : ℕ → ℝ) :
    powerSum r N y = ∑ n ∈ Finset.range N, y n ^ r := by rfl

/-- At $N = 0$ samples, every power sum vanishes. -/
theorem powerSum_zero_right (r : ℕ) (y : ℕ → ℝ) : powerSum r 0 y = 0 := by simp [powerSum_apply]

/-- At exponent $r = 0$, the power sum equals $(N : \mathbb{R})$. -/
theorem powerSum_zero_left (N : ℕ) (y : ℕ → ℝ) : powerSum 0 N y = (N : ℝ) := by
  simp [powerSum_apply]

/-- At exponent $r = 1$, the power sum equals $\sum_{n=0}^{N-1} y_n$. -/
theorem powerSum_one_left (N : ℕ) (y : ℕ → ℝ) :
    powerSum 1 N y = ∑ n ∈ Finset.range N, y n := by simp [powerSum_apply]

/-- For a single sample ($N = 1$), the $r$-th power sum equals $y_0^r$. -/
theorem powerSum_one_right (r : ℕ) (y : ℕ → ℝ) : powerSum r 1 y = y 0 ^ r := by
  simp [powerSum_apply]

/-- Recursion step in the sample count for `ProbabilityTheory.powerSum`. -/
theorem powerSum_succ_right (r N : ℕ) (y : ℕ → ℝ) :
    powerSum r (N + 1) y = powerSum r N y + y N ^ r := by simp [powerSum_apply, sum_range_succ]

/-- Congruence of `ProbabilityTheory.powerSum` for sequences agreeing on $\{0, \dots, N - 1\}$. -/
theorem powerSum_congr {r N : ℕ} {x y : ℕ → ℝ} (h : ∀ n < N, x n = y n) :
    powerSum r N x = powerSum r N y := by
  simp only [powerSum_apply]
  exact sum_congr rfl fun n hn ↦ by rw [h n (mem_range.mp hn)]

/-- Power sum of a constant sequence. -/
theorem powerSum_const (r N : ℕ) (c : ℝ) : powerSum r N (fun _ ↦ c) = (N : ℝ) * c ^ r := by
  simp [powerSum_apply]

/-- Degree-$r$ homogeneity of `ProbabilityTheory.powerSum` under $y_n \mapsto a y_n$. -/
theorem powerSum_const_mul (r N : ℕ) (a : ℝ) (y : ℕ → ℝ) :
    powerSum r N (fun n ↦ a * y n) = a ^ r * powerSum r N y := by
  simp only [powerSum_apply, mul_pow, ← mul_sum]

/-- Sign parity of `ProbabilityTheory.powerSum` under $y_n \mapsto -y_n$. -/
theorem powerSum_neg (r N : ℕ) (y : ℕ → ℝ) :
    powerSum r N (fun n ↦ -y n) = (-1) ^ r * powerSum r N y := by
  have h : (fun n ↦ -y n) = fun n ↦ (-1 : ℝ) * y n := by ext n; ring
  rw [h, powerSum_const_mul]

/-- Binomial shift expansion of `ProbabilityTheory.powerSum` under $y_n \mapsto y_n + c$. -/
theorem powerSum_add_const (r N : ℕ) (y : ℕ → ℝ) (c : ℝ) :
    powerSum r N (fun n ↦ y n + c) =
      ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * c ^ (r - k) * powerSum k N y := by
  simp only [powerSum_apply]
  have hbin : ∀ n ∈ Finset.range N, (y n + c) ^ r =
      ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * c ^ (r - k) * y n ^ k := by
    intro n _
    rw [add_pow]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [sum_congr rfl hbin, sum_comm]
  exact sum_congr rfl fun k _ ↦ by rw [← mul_sum]

/-- Binomial shift expansion of `ProbabilityTheory.powerSum` under $y_n \mapsto y_n - c$. -/
theorem powerSum_sub_const (r N : ℕ) (y : ℕ → ℝ) (c : ℝ) :
    powerSum r N (fun n ↦ y n - c) =
      ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * (-c) ^ (r - k) * powerSum k N y := by
  simp_rw [sub_eq_add_neg, powerSum_add_const]

/-- Relation between $S_1(N, y)$ and `ProbabilityTheory.mcSampleMean` for all $N \in \mathbb{N}$. -/
theorem powerSum_one_left_eq_mul_mcSampleMean (N : ℕ) (y : ℕ → ℝ) :
    powerSum 1 N y = (N : ℝ) * mcSampleMean N y := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [powerSum_apply]
  · have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    rw [powerSum_one_left, mcSampleMean_apply, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]

/-- Expression of `ProbabilityTheory.mcSampleMean` via `ProbabilityTheory.powerSum`. -/
theorem mcSampleMean_eq_powerSum (N : ℕ) (y : ℕ → ℝ) :
    mcSampleMean N y = (N : ℝ)⁻¹ * powerSum 1 N y := by
  simp [mcSampleMean_apply, powerSum_apply]

/-- Bridge expressing `ProbabilityTheory.mcSampleBesselVariance` via `ProbabilityTheory.powerSum`
for all $N \in \mathbb{N}$, including the totalized cases $N = 0, 1$. -/
theorem mcSampleBesselVariance_eq_powerSum (N : ℕ) (y : ℕ → ℝ) :
    mcSampleBesselVariance N y =
      ((N : ℝ) * powerSum 2 N y - powerSum 1 N y ^ 2) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  rcases N with _ | _ | m
  · simp
  · simp [powerSum_apply]
  · set M : ℕ := m + 2
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hMsub : (M : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 2 ≤ M)
      linarith
    rw [mcSampleBesselVariance_apply, sum_sq_sub_mcSampleMean (by omega), mcSampleMean_eq_powerSum]
    simp only [powerSum_apply, pow_one, pow_two]
    field_simp [hM0, hMsub]

private lemma sum_sq_eq (N : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ range N, f n) ^ 2 = ∑ i ∈ range N, ∑ j ∈ range N, f i * f j := by
  rw [sq, sum_mul]
  exact sum_congr rfl fun i _ ↦ by rw [mul_sum]

/-- Fourfold sum expansion of $S_1(N, z)^4$. -/
theorem powerSum_one_pow_four_eq (N : ℕ) (z : ℕ → ℝ) :
    powerSum 1 N z ^ 4 =
      ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, ∑ l ∈ range N, z i * z j * z k * z l := by
  rw [powerSum_apply]
  simp only [pow_one]
  rw [show (∑ n ∈ range N, z n) ^ 4 = (∑ n ∈ range N, z n) ^ 2 * (∑ n ∈ range N, z n) ^ 2 by ring,
    sum_sq_eq, sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun l _ ↦ by ring

/-- Threefold sum expansion of $S_1(N, z)^2 S_2(N, z)$. -/
theorem powerSum_one_sq_mul_two_eq (N : ℕ) (z : ℕ → ℝ) :
    powerSum 1 N z ^ 2 * powerSum 2 N z =
      ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, z i * z j * z k * z k := by
  rw [powerSum_apply, powerSum_apply]
  simp only [pow_one]
  rw [sum_sq_eq, sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun k _ ↦ by ring

/-- Double sum expansion of $S_2(N, z)^2$. -/
theorem powerSum_two_sq_eq (N : ℕ) (z : ℕ → ℝ) :
    powerSum 2 N z ^ 2 = ∑ i ∈ range N, ∑ j ∈ range N, z i * z i * z j * z j := by
  rw [powerSum_apply, sum_sq_eq]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

/-- Double sum expansion of $S_1(N, z) S_3(N, z)$. -/
theorem powerSum_one_mul_three_eq (N : ℕ) (z : ℕ → ℝ) :
    powerSum 1 N z * powerSum 3 N z = ∑ i ∈ range N, ∑ j ∈ range N, z i * z j * z j * z j := by
  rw [powerSum_apply, powerSum_apply]
  simp only [pow_one]
  rw [sum_mul]
  exact sum_congr rfl fun i _ ↦ by rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring

private lemma powerSum_add_const_one (N : ℕ) (y : ℕ → ℝ) (c : ℝ) :
    powerSum 1 N (fun n ↦ y n + c) = powerSum 1 N y + (N : ℝ) * c := by
  rw [powerSum_add_const, sum_range_succ, sum_range_one, powerSum_zero_left]
  norm_num [Nat.choose]; ring

private lemma powerSum_add_const_two (N : ℕ) (y : ℕ → ℝ) (c : ℝ) :
    powerSum 2 N (fun n ↦ y n + c) =
      powerSum 2 N y + 2 * c * powerSum 1 N y + (N : ℝ) * c ^ 2 := by
  rw [powerSum_add_const, sum_range_succ, sum_range_succ, sum_range_one, powerSum_zero_left]
  norm_num [Nat.choose]; ring

private lemma powerSum_add_const_three (N : ℕ) (y : ℕ → ℝ) (c : ℝ) :
    powerSum 3 N (fun n ↦ y n + c) =
      powerSum 3 N y + 3 * c * powerSum 2 N y + 3 * c ^ 2 * powerSum 1 N y +
        (N : ℝ) * c ^ 3 := by
  rw [powerSum_add_const, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one,
    powerSum_zero_left]
  norm_num [Nat.choose]; ring

private lemma powerSum_add_const_four (N : ℕ) (y : ℕ → ℝ) (c : ℝ) :
    powerSum 4 N (fun n ↦ y n + c) =
      powerSum 4 N y + 4 * c * powerSum 3 N y + 6 * c ^ 2 * powerSum 2 N y +
        4 * c ^ 3 * powerSum 1 N y + (N : ℝ) * c ^ 4 := by
  rw [powerSum_add_const, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_one, powerSum_zero_left]
  norm_num [Nat.choose]; ring

/-- Dwyer's fourth $h$-statistic $h_4(N, y)$, the unique symmetric unbiased estimator of the fourth
central moment $\mu_4$ for $N \ge 4$ (totalized to $0$ when $N \le 3$). -/
noncomputable def hStat4 (N : ℕ) (y : ℕ → ℝ) : ℝ :=
  (-3 * powerSum 1 N y ^ 4 + 6 * (N : ℝ) * powerSum 1 N y ^ 2 * powerSum 2 N y +
      (9 - 6 * (N : ℝ)) * powerSum 2 N y ^ 2 +
      (-4 * (N : ℝ) ^ 2 + 8 * (N : ℝ) - 12) * powerSum 1 N y * powerSum 3 N y +
      ((N : ℝ) ^ 3 - 2 * (N : ℝ) ^ 2 + 3 * (N : ℝ)) * powerSum 4 N y) /
    ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))

/-- Definitional expansion of `ProbabilityTheory.hStat4`. -/
theorem hStat4_def (N : ℕ) (y : ℕ → ℝ) :
    hStat4 N y =
      (-3 * powerSum 1 N y ^ 4 + 6 * (N : ℝ) * powerSum 1 N y ^ 2 * powerSum 2 N y +
          (9 - 6 * (N : ℝ)) * powerSum 2 N y ^ 2 +
          (-4 * (N : ℝ) ^ 2 + 8 * (N : ℝ) - 12) * powerSum 1 N y * powerSum 3 N y +
          ((N : ℝ) ^ 3 - 2 * (N : ℝ) ^ 2 + 3 * (N : ℝ)) * powerSum 4 N y) /
        ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3)) := by rfl

/-- Definitional evaluation formula for `ProbabilityTheory.hStat4`. -/
@[simp, grind =]
lemma hStat4_apply (N : ℕ) (y : ℕ → ℝ) :
    hStat4 N y =
      (-3 * powerSum 1 N y ^ 4 + 6 * (N : ℝ) * powerSum 1 N y ^ 2 * powerSum 2 N y +
          (9 - 6 * (N : ℝ)) * powerSum 2 N y ^ 2 +
          (-4 * (N : ℝ) ^ 2 + 8 * (N : ℝ) - 12) * powerSum 1 N y * powerSum 3 N y +
          ((N : ℝ) ^ 3 - 2 * (N : ℝ) ^ 2 + 3 * (N : ℝ)) * powerSum 4 N y) /
        ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3)) := by rfl

/-- At $N = 0$, `ProbabilityTheory.hStat4` vanishes. -/
theorem hStat4_zero (y : ℕ → ℝ) : hStat4 0 y = 0 := by simp [hStat4_apply]

/-- At $N = 1$, `ProbabilityTheory.hStat4` vanishes. -/
theorem hStat4_one (y : ℕ → ℝ) : hStat4 1 y = 0 := by simp [hStat4_apply]

/-- At $N = 2$, `ProbabilityTheory.hStat4` vanishes. -/
theorem hStat4_two (y : ℕ → ℝ) : hStat4 2 y = 0 := by simp [hStat4_apply]

/-- At $N = 3$, `ProbabilityTheory.hStat4` vanishes. -/
theorem hStat4_three (y : ℕ → ℝ) : hStat4 3 y = 0 := by simp [hStat4_apply]

/-- Congruence of `ProbabilityTheory.hStat4` for sequences agreeing on $\{0, \dots, N - 1\}$. -/
theorem hStat4_congr {N : ℕ} {x y : ℕ → ℝ} (h : ∀ n < N, x n = y n) :
    hStat4 N x = hStat4 N y := by
  simp only [hStat4_apply, powerSum_congr h]

/-- Degree-$4$ homogeneity of `ProbabilityTheory.hStat4` under $y_n \mapsto a y_n$. -/
theorem hStat4_const_mul (N : ℕ) (a : ℝ) (y : ℕ → ℝ) :
    hStat4 N (fun n ↦ a * y n) = a ^ 4 * hStat4 N y := by
  simp only [hStat4_apply, powerSum_const_mul]; ring

/-- Even sign invariance of `ProbabilityTheory.hStat4` under negation $y_n \mapsto -y_n$. -/
theorem hStat4_neg (N : ℕ) (y : ℕ → ℝ) : hStat4 N (fun n ↦ -y n) = hStat4 N y := by
  have h : (fun n ↦ -y n) = fun n ↦ (-1 : ℝ) * y n := by ext n; ring
  rw [h, hStat4_const_mul]; norm_num

/-- Unconditional shift invariance of `ProbabilityTheory.hStat4` under $y_n \mapsto y_n + c$. -/
theorem hStat4_add_const (N : ℕ) (y : ℕ → ℝ) (c : ℝ) :
    hStat4 N (fun n ↦ y n + c) = hStat4 N y := by
  simp only [hStat4_apply, powerSum_add_const_one, powerSum_add_const_two,
    powerSum_add_const_three, powerSum_add_const_four]
  ring

/-- Unconditional shift invariance of `ProbabilityTheory.hStat4` under $y_n \mapsto y_n - c$. -/
theorem hStat4_sub_const (N : ℕ) (y : ℕ → ℝ) (c : ℝ) :
    hStat4 N (fun n ↦ y n - c) = hStat4 N y := by
  simp_rw [sub_eq_add_neg, hStat4_add_const]

/-- `ProbabilityTheory.hStat4` vanishes on every constant sequence. -/
theorem hStat4_const (N : ℕ) (c : ℝ) : hStat4 N (fun _ ↦ c) = 0 := by
  have h : (fun _ : ℕ ↦ c) = fun n ↦ (0 : ℝ) + c := by ext n; ring
  rw [h, hStat4_add_const]
  simp [hStat4_apply, powerSum_apply]

/-- Tracy--Gupta polyache $h_{\{2,2\}}(N, y)$, the unique symmetric unbiased estimator of $\mu_2^2$
for $N \ge 4$ (totalized to $0$ when $N \le 3$). -/
noncomputable def polyache22 (N : ℕ) (y : ℕ → ℝ) : ℝ :=
  (powerSum 1 N y ^ 4 - 2 * (N : ℝ) * powerSum 1 N y ^ 2 * powerSum 2 N y +
      ((N : ℝ) ^ 2 - 3 * (N : ℝ) + 3) * powerSum 2 N y ^ 2 +
      (4 * (N : ℝ) - 4) * powerSum 1 N y * powerSum 3 N y +
      (-(N : ℝ) ^ 2 + (N : ℝ)) * powerSum 4 N y) /
    ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))

/-- Definitional expansion of `ProbabilityTheory.polyache22`. -/
theorem polyache22_def (N : ℕ) (y : ℕ → ℝ) :
    polyache22 N y =
      (powerSum 1 N y ^ 4 - 2 * (N : ℝ) * powerSum 1 N y ^ 2 * powerSum 2 N y +
          ((N : ℝ) ^ 2 - 3 * (N : ℝ) + 3) * powerSum 2 N y ^ 2 +
          (4 * (N : ℝ) - 4) * powerSum 1 N y * powerSum 3 N y +
          (-(N : ℝ) ^ 2 + (N : ℝ)) * powerSum 4 N y) /
        ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3)) := by rfl

/-- Definitional evaluation formula for `ProbabilityTheory.polyache22`. -/
@[simp, grind =]
lemma polyache22_apply (N : ℕ) (y : ℕ → ℝ) :
    polyache22 N y =
      (powerSum 1 N y ^ 4 - 2 * (N : ℝ) * powerSum 1 N y ^ 2 * powerSum 2 N y +
          ((N : ℝ) ^ 2 - 3 * (N : ℝ) + 3) * powerSum 2 N y ^ 2 +
          (4 * (N : ℝ) - 4) * powerSum 1 N y * powerSum 3 N y +
          (-(N : ℝ) ^ 2 + (N : ℝ)) * powerSum 4 N y) /
        ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3)) := by rfl

/-- At $N = 0$, `ProbabilityTheory.polyache22` vanishes. -/
theorem polyache22_zero (y : ℕ → ℝ) : polyache22 0 y = 0 := by simp [polyache22_apply]

/-- At $N = 1$, `ProbabilityTheory.polyache22` vanishes. -/
theorem polyache22_one (y : ℕ → ℝ) : polyache22 1 y = 0 := by simp [polyache22_apply]

/-- At $N = 2$, `ProbabilityTheory.polyache22` vanishes. -/
theorem polyache22_two (y : ℕ → ℝ) : polyache22 2 y = 0 := by simp [polyache22_apply]

/-- At $N = 3$, `ProbabilityTheory.polyache22` vanishes. -/
theorem polyache22_three (y : ℕ → ℝ) : polyache22 3 y = 0 := by simp [polyache22_apply]

/-- Congruence of `ProbabilityTheory.polyache22` for sequences agreeing on $\{0, \dots, N - 1\}$. -/
theorem polyache22_congr {N : ℕ} {x y : ℕ → ℝ} (h : ∀ n < N, x n = y n) :
    polyache22 N x = polyache22 N y := by
  simp only [polyache22_apply, powerSum_congr h]

/-- Degree-$4$ homogeneity of `ProbabilityTheory.polyache22` under $y_n \mapsto a y_n$. -/
theorem polyache22_const_mul (N : ℕ) (a : ℝ) (y : ℕ → ℝ) :
    polyache22 N (fun n ↦ a * y n) = a ^ 4 * polyache22 N y := by
  simp only [polyache22_apply, powerSum_const_mul]; ring

/-- Even sign invariance of `ProbabilityTheory.polyache22` under negation $y_n \mapsto -y_n$. -/
theorem polyache22_neg (N : ℕ) (y : ℕ → ℝ) : polyache22 N (fun n ↦ -y n) = polyache22 N y := by
  have h : (fun n ↦ -y n) = fun n ↦ (-1 : ℝ) * y n := by ext n; ring
  rw [h, polyache22_const_mul]; norm_num

/-- Unconditional shift invariance of `ProbabilityTheory.polyache22` under $y_n \mapsto y_n + c$. -/
theorem polyache22_add_const (N : ℕ) (y : ℕ → ℝ) (c : ℝ) :
    polyache22 N (fun n ↦ y n + c) = polyache22 N y := by
  simp only [polyache22_apply, powerSum_add_const_one, powerSum_add_const_two,
    powerSum_add_const_three, powerSum_add_const_four]
  ring

/-- Unconditional shift invariance of `ProbabilityTheory.polyache22` under $y_n \mapsto y_n - c$. -/
theorem polyache22_sub_const (N : ℕ) (y : ℕ → ℝ) (c : ℝ) :
    polyache22 N (fun n ↦ y n - c) = polyache22 N y := by
  simp_rw [sub_eq_add_neg, polyache22_add_const]

/-- `ProbabilityTheory.polyache22` vanishes on every constant sequence. -/
theorem polyache22_const (N : ℕ) (c : ℝ) : polyache22 N (fun _ ↦ c) = 0 := by
  have h : (fun _ : ℕ ↦ c) = fun n ↦ (0 : ℝ) + c := by ext n; ring
  rw [h, polyache22_add_const]
  simp [polyache22_apply, powerSum_apply]

/-- Population variance-of-sample-variance factor
$V_2(N, \mu_2, \mu_4) = \mu_4 - \mu_2^2 \frac{N - 3}{N - 1} = N \mathrm{Var}(S_N^2)$. -/
noncomputable def sampleVarPopFactor (N : ℕ) (μ₂ μ₄ : ℝ) : ℝ :=
  μ₄ - μ₂ ^ 2 * ((N : ℝ) - 3) / ((N : ℝ) - 1)

/-- Definitional expansion of `ProbabilityTheory.sampleVarPopFactor`. -/
theorem sampleVarPopFactor_def (N : ℕ) (μ₂ μ₄ : ℝ) :
    sampleVarPopFactor N μ₂ μ₄ = μ₄ - μ₂ ^ 2 * ((N : ℝ) - 3) / ((N : ℝ) - 1) := by rfl

/-- Definitional evaluation formula for `ProbabilityTheory.sampleVarPopFactor`. -/
@[simp, grind =]
lemma sampleVarPopFactor_apply (N : ℕ) (μ₂ μ₄ : ℝ) :
    sampleVarPopFactor N μ₂ μ₄ = μ₄ - μ₂ ^ 2 * ((N : ℝ) - 3) / ((N : ℝ) - 1) := by rfl

/-- At $N = 2$, `ProbabilityTheory.sampleVarPopFactor` equals $\mu_4 + \mu_2^2$. -/
theorem sampleVarPopFactor_two (μ₂ μ₄ : ℝ) : sampleVarPopFactor 2 μ₂ μ₄ = μ₄ + μ₂ ^ 2 := by
  simp only [sampleVarPopFactor_apply]; norm_num

/-- At $N = 3$, `ProbabilityTheory.sampleVarPopFactor` equals $\mu_4$. -/
theorem sampleVarPopFactor_three (μ₂ μ₄ : ℝ) : sampleVarPopFactor 3 μ₂ μ₄ = μ₄ := by
  simp only [sampleVarPopFactor_apply]; norm_num

/-- Degree-$4$ scaling of `ProbabilityTheory.sampleVarPopFactor` under
$(\mu_2, \mu_4) \mapsto (a^2 \mu_2, a^4 \mu_4)$. -/
theorem sampleVarPopFactor_const_mul (N : ℕ) (a μ₂ μ₄ : ℝ) :
    sampleVarPopFactor N (a ^ 2 * μ₂) (a ^ 4 * μ₄) =
      a ^ 4 * sampleVarPopFactor N μ₂ μ₄ := by
  simp only [sampleVarPopFactor_apply]; ring

/-- Nonnegativity of `ProbabilityTheory.sampleVarPopFactor` for $N \ge 2$ when
$\mu_2^2 \le \mu_4$. -/
theorem sampleVarPopFactor_nonneg {N : ℕ} (hN : 2 ≤ N) {μ₂ μ₄ : ℝ} (hμ : μ₂ ^ 2 ≤ μ₄) :
    0 ≤ sampleVarPopFactor N μ₂ μ₄ := by
  rw [sampleVarPopFactor_apply]
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hfrac_le : ((N : ℝ) - 3) / ((N : ℝ) - 1) ≤ 1 := by rw [div_le_one hN1_pos]; linarith
  have hmul : μ₂ ^ 2 * ((N : ℝ) - 3) / ((N : ℝ) - 1) ≤ μ₂ ^ 2 := by
    rw [mul_div_assoc]
    calc μ₂ ^ 2 * (((N : ℝ) - 3) / ((N : ℝ) - 1))
        ≤ μ₂ ^ 2 * 1 := mul_le_mul_of_nonneg_left hfrac_le (sq_nonneg _)
      _ = μ₂ ^ 2 := mul_one _
  linarith

/-- Sample-based unbiased estimator
$\widehat{V}_{2,N}(y) = h_4(N, y) - h_{\{2,2\}}(N, y) \frac{N - 3}{N - 1}$
of $V_2(N, \mu_2, \mu_4) = N \mathrm{Var}(S_N^2)$. -/
noncomputable def mcSampleVarFactor (N : ℕ) (y : ℕ → ℝ) : ℝ :=
  hStat4 N y - polyache22 N y * ((N : ℝ) - 3) / ((N : ℝ) - 1)

/-- Definitional expansion of `ProbabilityTheory.mcSampleVarFactor`. -/
theorem mcSampleVarFactor_def (N : ℕ) (y : ℕ → ℝ) :
    mcSampleVarFactor N y = hStat4 N y - polyache22 N y * ((N : ℝ) - 3) / ((N : ℝ) - 1) := by rfl

/-- Definitional evaluation formula for `ProbabilityTheory.mcSampleVarFactor`. -/
@[simp, grind =]
lemma mcSampleVarFactor_apply (N : ℕ) (y : ℕ → ℝ) :
    mcSampleVarFactor N y = hStat4 N y - polyache22 N y * ((N : ℝ) - 3) / ((N : ℝ) - 1) := by rfl

/-- At $N = 0$, `ProbabilityTheory.mcSampleVarFactor` vanishes. -/
theorem mcSampleVarFactor_zero (y : ℕ → ℝ) : mcSampleVarFactor 0 y = 0 := by
  simp [mcSampleVarFactor_apply]

/-- At $N = 1$, `ProbabilityTheory.mcSampleVarFactor` vanishes. -/
theorem mcSampleVarFactor_one (y : ℕ → ℝ) : mcSampleVarFactor 1 y = 0 := by
  simp [mcSampleVarFactor_apply]

/-- At $N = 2$, `ProbabilityTheory.mcSampleVarFactor` vanishes. -/
theorem mcSampleVarFactor_two (y : ℕ → ℝ) : mcSampleVarFactor 2 y = 0 := by
  simp [mcSampleVarFactor_apply]

/-- At $N = 3$, `ProbabilityTheory.mcSampleVarFactor` vanishes. -/
theorem mcSampleVarFactor_three (y : ℕ → ℝ) : mcSampleVarFactor 3 y = 0 := by
  simp [mcSampleVarFactor_apply]

/-- Congruence of `ProbabilityTheory.mcSampleVarFactor` on $\{0, \dots, N - 1\}$. -/
theorem mcSampleVarFactor_congr {N : ℕ} {x y : ℕ → ℝ} (h : ∀ n < N, x n = y n) :
    mcSampleVarFactor N x = mcSampleVarFactor N y := by
  simp only [mcSampleVarFactor_apply, hStat4_congr h, polyache22_congr h]

/-- Degree-$4$ homogeneity of `ProbabilityTheory.mcSampleVarFactor` under $y_n \mapsto a y_n$. -/
theorem mcSampleVarFactor_const_mul (N : ℕ) (a : ℝ) (y : ℕ → ℝ) :
    mcSampleVarFactor N (fun n ↦ a * y n) = a ^ 4 * mcSampleVarFactor N y := by
  simp only [mcSampleVarFactor_apply, hStat4_const_mul, polyache22_const_mul]; ring

/-- Even sign invariance of `ProbabilityTheory.mcSampleVarFactor` under $y_n \mapsto -y_n$. -/
theorem mcSampleVarFactor_neg (N : ℕ) (y : ℕ → ℝ) :
    mcSampleVarFactor N (fun n ↦ -y n) = mcSampleVarFactor N y := by
  have h : (fun n ↦ -y n) = fun n ↦ (-1 : ℝ) * y n := by ext n; ring
  rw [h, mcSampleVarFactor_const_mul]; norm_num

/-- Unconditional shift invariance of `ProbabilityTheory.mcSampleVarFactor` under
$y_n \mapsto y_n + c$ for all $N \in \mathbb{N}$. -/
theorem mcSampleVarFactor_add_const (N : ℕ) (y : ℕ → ℝ) (c : ℝ) :
    mcSampleVarFactor N (fun n ↦ y n + c) = mcSampleVarFactor N y := by
  simp only [mcSampleVarFactor_apply, hStat4_add_const, polyache22_add_const]

/-- Unconditional shift invariance of `ProbabilityTheory.mcSampleVarFactor` under
$y_n \mapsto y_n - c$. -/
theorem mcSampleVarFactor_sub_const (N : ℕ) (y : ℕ → ℝ) (c : ℝ) :
    mcSampleVarFactor N (fun n ↦ y n - c) = mcSampleVarFactor N y := by
  simp_rw [sub_eq_add_neg, mcSampleVarFactor_add_const]

/-- `ProbabilityTheory.mcSampleVarFactor` vanishes on every constant sequence. -/
theorem mcSampleVarFactor_const (N : ℕ) (c : ℝ) : mcSampleVarFactor N (fun _ ↦ c) = 0 := by
  rw [mcSampleVarFactor_apply, hStat4_const, polyache22_const]; ring

/-- Exact evaluation of the $N = 4$ negativity witness $(-1, -1, 1, 1)$:
`mcSampleVarFactor 4 y = -32 / 9`. -/
theorem mcSampleVarFactor_four_neg_witness_eq :
    mcSampleVarFactor 4 (fun i ↦ if i = 0 ∨ i = 1 then (-1 : ℝ) else 1) = -32 / 9 := by
  simp only [mcSampleVarFactor_apply, hStat4_apply, polyache22_apply, powerSum_apply,
    sum_range_succ, sum_range_zero]
  norm_num

/-- Finite-sample negativity witness for `ProbabilityTheory.mcSampleVarFactor`: at $N = 4$, the
sample $(-1, -1, 1, 1)$ gives $\widehat{V}_{2,4} = -32 / 9 < 0$, even though the population
factor `ProbabilityTheory.sampleVarPopFactor` is nonnegative. -/
theorem exists_mcSampleVarFactor_neg :
    ∃ y : ℕ → ℝ, mcSampleVarFactor 4 y = -32 / 9 ∧ mcSampleVarFactor 4 y < 0 := by
  refine ⟨fun i ↦ if i = 0 ∨ i = 1 then (-1 : ℝ) else 1,
    mcSampleVarFactor_four_neg_witness_eq, ?_⟩
  rw [mcSampleVarFactor_four_neg_witness_eq]; norm_num

/-- Exact evaluation of the $N = 4$ positivity witness $(0, 0, 0, 10)$:
`mcSampleVarFactor 4 y = 2500`. -/
theorem mcSampleVarFactor_four_pos_witness_eq :
    mcSampleVarFactor 4 (fun i ↦ if i = 3 then (10 : ℝ) else 0) = 2500 := by
  simp only [mcSampleVarFactor_apply, hStat4_apply, polyache22_apply, powerSum_apply,
    sum_range_succ, sum_range_zero]
  norm_num

/-- Finite-sample positivity witness for `ProbabilityTheory.mcSampleVarFactor`: at $N = 4$, the
sample $(0, 0, 0, 10)$ gives $\widehat{V}_{2,4} = 2500 > 0$. -/
theorem exists_mcSampleVarFactor_pos :
    ∃ y : ℕ → ℝ, mcSampleVarFactor 4 y = 2500 ∧ 0 < mcSampleVarFactor 4 y := by
  refine ⟨fun i ↦ if i = 3 then (10 : ℝ) else 0, mcSampleVarFactor_four_pos_witness_eq, ?_⟩
  rw [mcSampleVarFactor_four_pos_witness_eq]; norm_num

end DeterministicSampleMoments

/-! ### Central-moment nonnegativity and $L^4$ power-sum integrability -/

section CentralMomentAndPowerSumIntegrability

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'}

/-- On a probability space, for $Y \in L^4(\mu)$, the squared second central moment is bounded by
the fourth central moment: $\mu_2(Y; \mu)^2 \le \mu_4(Y; \mu)$. -/
theorem sq_centralMoment_two_le_centralMoment_four [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : MemLp Y 4 μ) :
    centralMoment Y 2 μ ^ 2 ≤ centralMoment Y 4 μ := by
  have hZ : MemLp (fun ω ↦ Y ω - μ[Y]) 4 μ := hY.sub (memLp_const _)
  simpa only [centralMoment, Pi.pow_apply, Pi.sub_apply] using
    sq_integral_sq_le_integral_pow_four hZ

/-- On a probability space, `ProbabilityTheory.sampleVarPopFactor` evaluated at the central moments
of any $Y \in L^4(\mu)$ is nonnegative whenever $N \ge 2$. -/
theorem sampleVarPopFactor_centralMoment_nonneg [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 2 ≤ N) {Y : Ω → ℝ} (hY : MemLp Y 4 μ) :
    0 ≤ sampleVarPopFactor N (centralMoment Y 2 μ) (centralMoment Y 4 μ) :=
  sampleVarPopFactor_nonneg hN (sq_centralMoment_two_le_centralMoment_four hY)

/-- Identically distributed real random variables have equal central moments of every order. -/
theorem IdentDistrib.centralMoment_eq {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hXY : IdentDistrib X Y μ ν) (k : ℕ) :
    centralMoment X k μ = centralMoment Y k ν := by
  have hc := (hXY.sub_const (∫ ω, X ω ∂μ)).pow (n := k)
  simpa only [centralMoment, Pi.pow_apply, Pi.sub_apply, Function.comp_def, hXY.integral_eq] using
    hc.integral_eq

private lemma abs_mul_four_le_sum_pow_four (a b c d : ℝ) :
    |a * b * c * d| ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by
  have h1 : 2 * |a * b * c * d| ≤ (a * b) ^ 2 + (c * d) ^ 2 := by
    have h := two_mul_le_add_sq |a * b| |c * d|
    rw [sq_abs, sq_abs, mul_assoc, ← abs_mul, ← mul_assoc] at h
    exact h
  have h2 : 2 * (a ^ 2 * b ^ 2) ≤ a ^ 4 + b ^ 4 := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  have h3 : 2 * (c ^ 2 * d ^ 2) ≤ c ^ 4 + d ^ 4 := by nlinarith [sq_nonneg (c ^ 2 - d ^ 2)]
  have h4 : (a * b) ^ 2 + (c * d) ^ 2 ≤ (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) / 2 := by
    linarith [show (a * b) ^ 2 = a ^ 2 * b ^ 2 by ring,
      show (c * d) ^ 2 = c ^ 2 * d ^ 2 by ring]
  have hnn : 0 ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by positivity
  linarith

/-- On a probability space, the fourfold pointwise product of any four $L^4(\mu)$ functions is
Bochner integrable. -/
theorem integrable_mul_four_of_memLp_four [IsProbabilityMeasure μ]
    {W X Y Z : Ω → ℝ} (hW : MemLp W 4 μ) (hX : MemLp X 4 μ)
    (hY : MemLp Y 4 μ) (hZ : MemLp Z 4 μ) :
    Integrable (fun ω ↦ W ω * X ω * Y ω * Z ω) μ := by
  have hw4 := integrable_pow_four_of_memLp_four hW
  have hx4 := integrable_pow_four_of_memLp_four hX
  have hy4 := integrable_pow_four_of_memLp_four hY
  have hz4 := integrable_pow_four_of_memLp_four hZ
  have hmeas : AEStronglyMeasurable (fun ω ↦ W ω * X ω * Y ω * Z ω) μ :=
    (((hW.aestronglyMeasurable.mul hX.aestronglyMeasurable).mul
      hY.aestronglyMeasurable).mul hZ.aestronglyMeasurable)
  refine ((hw4.add hx4).add hy4 |>.add hz4).mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  simpa only [Real.norm_eq_abs, Pi.add_apply] using
    abs_mul_four_le_sum_pow_four (W ω) (X ω) (Y ω) (Z ω)

/-- On a probability space, for $0 \le r \le 4$ and $Y_0, \dots, Y_{N-1} \in L^4(\mu)$, the random
power sum $\omega \mapsto S_r(N, n \mapsto Y_n(\omega))$ is Bochner integrable. -/
theorem integrable_powerSum [IsProbabilityMeasure μ] {r N : ℕ} (hr : r ≤ 4) {Y : ℕ → Ω → ℝ}
    (hY : ∀ n < N, MemLp (Y n) 4 μ) :
    Integrable (fun ω ↦ powerSum r N (fun n ↦ Y n ω)) μ := by
  simp only [powerSum_apply]
  exact integrable_finsetSum _ fun n hn ↦
    integrable_pow_of_memLp_of_le hr (hY n (mem_range.mp hn))

/-- On a probability space, for $Y_0, \dots, Y_{N-1} \in L^4(\mu)$, the fourth power
$\omega \mapsto S_1(N, n \mapsto Y_n(\omega))^4$ is Bochner integrable. -/
theorem integrable_powerSum_one_pow_four [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} {N : ℕ} (hY : ∀ n < N, MemLp (Y n) 4 μ) :
    Integrable (fun ω ↦ powerSum 1 N (fun n ↦ Y n ω) ^ 4) μ := by
  simp_rw [powerSum_one_pow_four_eq]
  refine integrable_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦
    integrable_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun l hl ↦ ?_
  exact integrable_mul_four_of_memLp_four (hY i (mem_range.mp hi)) (hY j (mem_range.mp hj))
    (hY k (mem_range.mp hk)) (hY l (mem_range.mp hl))

/-- On a probability space, for $Y_0, \dots, Y_{N-1} \in L^4(\mu)$, the product
$\omega \mapsto S_1(N, n \mapsto Y_n(\omega))^2 S_2(N, n \mapsto Y_n(\omega))$ is Bochner
integrable. -/
theorem integrable_powerSum_one_sq_mul_two [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} {N : ℕ} (hY : ∀ n < N, MemLp (Y n) 4 μ) :
    Integrable (fun ω ↦ powerSum 1 N (fun n ↦ Y n ω) ^ 2 * powerSum 2 N (fun n ↦ Y n ω)) μ := by
  simp_rw [powerSum_one_sq_mul_two_eq]
  refine integrable_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦
    integrable_finsetSum _ fun k hk ↦ ?_
  exact integrable_mul_four_of_memLp_four (hY i (mem_range.mp hi)) (hY j (mem_range.mp hj))
    (hY k (mem_range.mp hk)) (hY k (mem_range.mp hk))

/-- On a probability space, for $Y_0, \dots, Y_{N-1} \in L^4(\mu)$, the squared second power sum
$\omega \mapsto S_2(N, n \mapsto Y_n(\omega))^2$ is Bochner integrable. -/
theorem integrable_powerSum_two_sq [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} {N : ℕ} (hY : ∀ n < N, MemLp (Y n) 4 μ) :
    Integrable (fun ω ↦ powerSum 2 N (fun n ↦ Y n ω) ^ 2) μ := by
  simp_rw [powerSum_two_sq_eq]
  refine integrable_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦ ?_
  exact integrable_mul_four_of_memLp_four (hY i (mem_range.mp hi)) (hY i (mem_range.mp hi))
    (hY j (mem_range.mp hj)) (hY j (mem_range.mp hj))

/-- On a probability space, for $Y_0, \dots, Y_{N-1} \in L^4(\mu)$, the product
$\omega \mapsto S_1(N, n \mapsto Y_n(\omega)) S_3(N, n \mapsto Y_n(\omega))$ is Bochner
integrable. -/
theorem integrable_powerSum_one_mul_three [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} {N : ℕ} (hY : ∀ n < N, MemLp (Y n) 4 μ) :
    Integrable (fun ω ↦ powerSum 1 N (fun n ↦ Y n ω) * powerSum 3 N (fun n ↦ Y n ω)) μ := by
  simp_rw [powerSum_one_mul_three_eq]
  refine integrable_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦ ?_
  exact integrable_mul_four_of_memLp_four (hY i (mem_range.mp hi)) (hY j (mem_range.mp hj))
    (hY j (mem_range.mp hj)) (hY j (mem_range.mp hj))

end CentralMomentAndPowerSumIntegrability

end ProbabilityTheory
