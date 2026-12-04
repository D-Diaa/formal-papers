module

public import PaperLib.NumberTheory.ArithmeticFunction.PowerFree
public import Mathlib.NumberTheory.FactorisationProperties
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import PaperLib.NumberTheory.ArithmeticFunction.HyperbolaMethod
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.AbundancyEulerProduct
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Dirichlet's Hyperbola Method, Hooley Divisor Concentration, and Squarefree Density

This module develops quantitative divisor-summatory asymptotics, Hooley-style dyadic divisor
concentration bounds, and natural asymptotic densities for squarefree and $k$-free integers using
standard Lean axioms:

1. **Dirichlet's two-term divisor summatory asymptotic**: uniform $6\sqrt{x}$ error bound around
   $x \log x + (2\gamma - 1)x$.
2. **Summatory $\sigma_1$, abundancy average, and Hooley divisor concentration**: $\pi^2 x^2 / 12$
   asymptotic for $\sum_{n \le x} \sigma_1(n)$, sharp $O(\log x)$ error bound around
   $(\pi^2 / 6) x$ for $\sum_{n \le x} I(n)$, and Hooley's dyadic divisor concentration function
   $\Delta(n) = \sup_{y > 0} \#\{d \mid n : y < d \le 2y\}$ satisfying
   $\sum_{1 \le n \le \lfloor x \rfloor} \Delta(n)^2 \le 4 x (1 + \log x)^2$, together with
   exact evaluations $\Delta(6) = 2$, $\Delta(12) = 2$, and $\Delta(60) = 3$.
3. **Natural density, squarefree density $6 / \pi^2$, and $k$-free density $1 / \zeta(k)$**:
   general `HasNaturalDensity` API, periodic and scaling invariance, explicit $3\sqrt{x}$ error
   bound for squarefree counts, asymptotic densities for `Squarefree` and `Nat.IsKFree k`
   ($k \ge 2$), and the concrete witness `hasNaturalDensity_even`.

## Main declarations

- `dirichletHyperbola_divisorSummatory_twoEuler`: Dirichlet's $6\sqrt{x}$ remainder bound for
  $\sum_{1 \le n \le \lfloor x \rfloor} \sigma_0(n)$.
- `summatorySigma_piSqOverTwelve_error`, `summatoryAbundancy_piSqOverSix_error`,
  `isBigO_summatoryAbundancy_piSqOverSix`: explicit mean-value remainder bounds and $O(\log x + 1)$
  asymptotic for $\sigma_1$ and $I(n) = \sigma_1(n) / n$.
- `hooleyDelta`, `card_filter_Ioc_divisors_le_hooleyDelta`, `hooleyDelta_mul_le_mul_sigma_zero`,
  `hooleyDivisorConcentration`, `isBigO_hooleyDivisorConcentration`: Hooley's dyadic divisor
  concentration function $\Delta(n)$ and quadratic mean bound $4x(1 + \log x)^2$.
- `HasNaturalDensity`, `hasNaturalDensity_periodic`, `hasNaturalDensity_image_mul`,
  `hasNaturalDensity_even`: natural asymptotic density predicate and structural API.
- `squarefreeDensity_sixOverPiSq_mobius`, `hasAsymptoticDensity_kFree`,
  `hasAsymptoticDensity_squarefree`: quantitative squarefree remainder $3\sqrt{x}$ and natural
  densities $1 / \mathrm{Re}\,\zeta(k)$ and $6 / \pi^2$.

## Implementation notes

- `HasNaturalDensity` is defined inside `PaperLib.NumberTheory.HyperbolaSatakeProth` as a
  self-contained natural asymptotic density predicate for sets of natural numbers.
-/

public section

namespace PaperLib.NumberTheory.HyperbolaSatakeProth

open PaperLib
open scoped ArithmeticFunction.sigma ArithmeticFunction.Moebius

/-! ### 1. Dirichlet's Hyperbola Method and Divisor Summatory Asymptotic -/

/-- Dirichlet's two-term divisor summatory estimate with explicit $6\sqrt{x}$ remainder bound:
for all $x \ge 1$, $|\sum_{1 \le n \le \lfloor x \rfloor} \sigma_0(n) - (x \log x + (2\gamma - 1)
x)| \le 6\sqrt{x}$. -/
theorem dirichletHyperbola_divisorSummatory_twoEuler {x : ℝ} (hx : 1 ≤ x) :
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.sigma 0 n : ℝ)) -
        (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x)| ≤ 6 * Real.sqrt x := by
  have h := ArithmeticFunction.abs_summatory_sigma_zero_sub_le hx
  simpa [ArithmeticFunction.summatory_apply, Nat.cast_sum] using h

/-! ### 2. Summatory `σ₁`, Abundancy Average, and Hooley Divisor Concentration -/

/-- Explicit remainder bound for the summatory function of $\sigma_1$:
for all $x \ge 1$, $|\sum_{1 \le n \le \lfloor x \rfloor} \sigma_1(n) - \frac{\pi^2}{12} x^2|
\le 2 x (\log x + 1)$. -/
theorem summatorySigma_piSqOverTwelve_error {x : ℝ} (hx : 1 ≤ x) :
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.sigma 1 n : ℝ)) -
        (Real.pi ^ 2 / 12) * x ^ 2| ≤ 2 * x * (Real.log x + 1) := by
  have h := ArithmeticFunction.abs_summatory_sigma_one_sub_le hx
  simpa [ArithmeticFunction.summatory_apply, Nat.cast_sum] using h


private lemma card_filter_Icc_dvd (N d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 N).filter (d ∣ ·)).card = N / d := by
  rw [show (Finset.Icc 1 N).filter (d ∣ ·) = (Finset.Icc 1 (N / d)).image (d * ·) from by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, k, rfl⟩
      exact ⟨k, ⟨Nat.pos_of_ne_zero (by rintro rfl; omega),
        (Nat.le_div_iff_mul_le hd).mpr (by linarith)⟩, rfl⟩
    · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hd hk1, by linarith [(Nat.le_div_iff_mul_le hd).mp hkN]⟩, ⟨k, rfl⟩⟩]
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ mul_left_cancel₀ (by omega) h),
    Nat.card_Icc, Nat.add_sub_cancel]

private lemma floor_nat_div_nat (N d : ℕ) : ⌊(N : ℝ) / (d : ℝ)⌋₊ = N / d := by
  by_cases hd : d = 0
  · subst hd; simp
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ hd0, div_lt_iff₀ hd0]
  exact ⟨by exact_mod_cast Nat.div_mul_le_self N d,
    by exact_mod_cast (Nat.lt_mul_div_succ N (Nat.pos_of_ne_zero hd)).trans_eq (mul_comm _ _)⟩

private lemma sum_Ioc_add_one_div_sq_le (y k : ℕ) (hy : 1 ≤ y) :
    ∑ d ∈ Finset.Ioc y (y + k), (1 : ℝ) / (d : ℝ) ^ 2 ≤
      1 / (y : ℝ) - 1 / ((y + k : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Ioc y (y + (k + 1)) = Finset.Ioc y (y + k) ∪ {y + k + 1} := by
      ext d
      simp only [Finset.mem_Ioc, Finset.mem_union, Finset.mem_singleton]
      omega
    have hdisj : Disjoint (Finset.Ioc y (y + k)) {y + k + 1} :=
      Finset.disjoint_singleton_right.mpr (by simp)
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton]
    have hm1 : 1 ≤ y + k := by omega
    have hm0 : (0 : ℝ) < ((y + k : ℕ) : ℝ) := by exact_mod_cast hm1
    have hstep : (1 : ℝ) / (((y + k + 1 : ℕ) : ℝ)) ^ 2 ≤
        1 / ((y + k : ℕ) : ℝ) - 1 / (((y + k + 1 : ℕ) : ℝ)) := by
      rw [show (((y + k + 1 : ℕ) : ℝ)) = ((y + k : ℕ) : ℝ) + 1 by push_cast; ring,
        div_sub_div _ _ hm0.ne' (by linarith), one_mul, mul_one, add_sub_cancel_left]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    rw [show y + (k + 1) = y + k + 1 by omega]
    linarith

private lemma sum_Ioc_one_div_sq_le {y N : ℕ} (hy : 1 ≤ y) :
    ∑ d ∈ Finset.Ioc y N, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / (y : ℝ) := by
  by_cases hyN : N ≤ y
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : y ≤ N)
  exact (sum_Ioc_add_one_div_sq_le y k hy).trans (sub_le_self _ (by positivity))

private lemma harmonic_Icc_le {N : ℕ} {x : ℝ} (hN : 1 ≤ N) (hNx : (N : ℝ) ≤ x) :
    ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log x := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [show ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) = (harmonic N : ℝ) from by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    simp [one_div]]
  linarith [harmonic_le_one_add_log N, Real.log_le_log hN0 hNx]

/-- Explicit $O(\log x)$ error bound for the summatory abundancy index:
for all $x \ge 1$,
$|\sum_{1 \le n \le \lfloor x \rfloor} I(n) - \frac{\pi^2}{6} x| \le \log x + 4$. -/
theorem summatoryAbundancy_piSqOverSix_error {x : ℝ} (hx : 1 ≤ x) :
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.abundancyIndex : ℝ)) - (Real.pi ^ 2 / 6) * x| ≤
      Real.log x + 4 := by
  classical
  set N := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using hx)
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxN : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hsum_eq : ∑ n ∈ Finset.Icc 1 N, (n.abundancyIndex : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, (⌊(N : ℝ) / (d : ℝ)⌋₊ : ℝ) / (d : ℝ) := by
    have h1 : ∑ n ∈ Finset.Icc 1 N, (n.abundancyIndex : ℝ) =
        ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, if d ∣ n then (1 : ℝ) / (d : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
      have hdiv : n.divisors = (Finset.Icc 1 N).filter (· ∣ n) := by
        ext d
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨hd, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn0),
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd).trans (Finset.mem_Icc.mp hn).2⟩, hd⟩,
          fun ⟨_, hd⟩ ↦ ⟨hd, hn0⟩⟩
      rw [Nat.cast_abundancyIndex_eq_sum_one_div_divisors_real hn0, hdiv, Finset.sum_filter]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div,
      card_filter_Icc_dvd N d (Finset.mem_Icc.mp hd).1, floor_nat_div_nat]
  rw [hsum_eq]
  have hsq_le : ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
    have hsum := hasSum_zeta_two.summable.sum_le_tsum (Finset.Icc 1 N) fun d _ ↦ by positivity
    rw [hasSum_zeta_two.tsum_eq] at hsum
    simpa [one_div] using hsum
  have htail : Real.pi ^ 2 / 6 - ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
    have hlim : Filter.Tendsto (fun M : ℕ ↦
        ∑ d ∈ Finset.range (M + 1), (1 : ℝ) / (d : ℝ) ^ 2 -
          ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2)
        Filter.atTop (nhds (Real.pi ^ 2 / 6 - ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2)) := by
      simpa [one_div] using
        (hasSum_zeta_two.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).sub_const _
    refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop N] with M hNM
    have hr : ∑ d ∈ Finset.range (M + 1), (1 : ℝ) / (d : ℝ) ^ 2 =
        ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) ^ 2 := by
      rw [Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le M),
        Finset.sum_insert (by simp)]
      simp
    rw [hr, show Finset.Icc 1 M = Finset.Icc 1 N ∪ Finset.Ioc N M from by ext; simp; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        by simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega), add_sub_cancel_left]
    exact sum_Ioc_one_div_sq_le hN1
  have hmul_sq : ∑ d ∈ Finset.Icc 1 N, ((N : ℝ) / (d : ℝ)) / (d : ℝ) =
      (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  have hupper : ∑ d ∈ Finset.Icc 1 N, (⌊(N : ℝ) / (d : ℝ)⌋₊ : ℝ) / (d : ℝ) ≤
      (Real.pi ^ 2 / 6) * x := by
    have h1 : ∑ d ∈ Finset.Icc 1 N, (⌊(N : ℝ) / (d : ℝ)⌋₊ : ℝ) / (d : ℝ) ≤
        ∑ d ∈ Finset.Icc 1 N, ((N : ℝ) / (d : ℝ)) / (d : ℝ) :=
      Finset.sum_le_sum fun d _ ↦ div_le_div_of_nonneg_right (Nat.floor_le (by positivity))
        (Nat.cast_nonneg d)
    nlinarith [mul_le_mul_of_nonneg_left hsq_le hN0.le,
      mul_le_mul_of_nonneg_right hNx (by positivity : 0 ≤ Real.pi ^ 2 / 6)]
  have hfloor_sub : ∑ d ∈ Finset.Icc 1 N, ((N : ℝ) / (d : ℝ)) / (d : ℝ) -
      ∑ d ∈ Finset.Icc 1 N, (⌊(N : ℝ) / (d : ℝ)⌋₊ : ℝ) / (d : ℝ) ≤ 1 + Real.log x := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun d _ ↦ ?_).trans (harmonic_Icc_le hN1 hNx)
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one ((N : ℝ) / (d : ℝ))])
      (Nat.cast_nonneg d)
  have htail2 : (N : ℝ) * (Real.pi ^ 2 / 6) -
      ∑ d ∈ Finset.Icc 1 N, ((N : ℝ) / (d : ℝ)) / (d : ℝ) ≤ 1 := by
    rw [hmul_sq, ← mul_sub]
    calc (N : ℝ) * (Real.pi ^ 2 / 6 - ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2)
        ≤ (N : ℝ) * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left htail hN0.le
      _ = 1 := mul_one_div_cancel hN0.ne'
  have hpi : Real.pi ^ 2 / 6 * (x - (N : ℝ)) ≤ 2 := by
    have hpi2 : Real.pi ^ 2 / 6 ≤ 2 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    nlinarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [abs_le]
  constructor <;> linarith

/-- Asymptotic $O(\log x + 1)$ form of the summatory abundancy average. -/
theorem isBigO_summatoryAbundancy_piSqOverSix :
    (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.abundancyIndex : ℝ)) -
        (Real.pi ^ 2 / 6) * x) =O[Filter.atTop] (fun x ↦ Real.log x + 1) := by
  refine Asymptotics.IsBigO.of_bound 4 ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by linarith)]
  linarith [summatoryAbundancy_piSqOverSix_error hx]

/-- Hooley's dyadic divisor concentration function $\Delta(n) = \sup_{y > 0} \#\{d \mid n :
y < d \le 2y\}$, realized equivalently as the maximum over $d_0 \mid n$ of
$\#\{d \mid n : d_0 < 2d \wedge d \le d_0\}$. -/
@[expose] def hooleyDelta (n : ℕ) : ℕ :=
  n.divisors.sup fun d₀ ↦ (n.divisors.filter fun d ↦ d₀ < 2 * d ∧ d ≤ d₀).card

/-- Definitional unfolding of `hooleyDelta`. -/
theorem hooleyDelta_def (n : ℕ) :
    hooleyDelta n =
      n.divisors.sup fun d₀ ↦ (n.divisors.filter fun d ↦ d₀ < 2 * d ∧ d ≤ d₀).card :=
  rfl

/-- At $n = 0$, `hooleyDelta 0 = 0`. -/
@[simp]
theorem hooleyDelta_zero : hooleyDelta 0 = 0 := by
  simp [hooleyDelta_def]

/-- At $n = 1$, `hooleyDelta 1 = 1`. -/
@[simp]
theorem hooleyDelta_one : hooleyDelta 1 = 1 := by
  rw [hooleyDelta_def]
  decide

/-- Concrete non-degenerate evaluation at $n = 6$:
`hooleyDelta 6 = 2` (whereas $\sigma_0(6) = 4$). -/
theorem hooleyDelta_six : hooleyDelta 6 = 2 := by
  rw [hooleyDelta_def]
  decide

/-- Concrete evaluation at $n = 12$: `hooleyDelta 12 = 2` (whereas $\sigma_0(12) = 6$). -/
theorem hooleyDelta_twelve : hooleyDelta 12 = 2 := by
  rw [hooleyDelta_def]
  decide

/-- Concrete evaluation at $n = 60$: `hooleyDelta 60 = 3` (whereas $\sigma_0(60) = 12$),
witnessing $\Delta(60) = 3$ from the divisor triple $(3, 4, 5)$. -/
theorem hooleyDelta_sixty : hooleyDelta 60 = 3 := by
  rw [hooleyDelta_def]
  decide

/-- For every $y > 0$, the number of divisors of $n$ in $(y, 2y]$ is at most `hooleyDelta n`. -/
theorem card_filter_Ioc_divisors_le_hooleyDelta (n : ℕ) {y : ℝ} (hy : 0 < y) :
    (n.divisors.filter fun (d : ℕ) ↦ y < (d : ℝ) ∧ (d : ℝ) ≤ 2 * y).card ≤ hooleyDelta n := by
  set S := n.divisors.filter fun (d : ℕ) ↦ y < (d : ℝ) ∧ (d : ℝ) ≤ 2 * y
  by_cases hS : S.Nonempty
  · set d₀ := S.max' hS
    have hd₀ := Finset.mem_filter.mp (Finset.max'_mem S hS)
    have h2y : 0 < 2 * y := mul_pos two_pos hy
    refine (Finset.card_le_card fun d hd ↦ ?_).trans (Finset.le_sup (f := fun d₀ ↦
      (n.divisors.filter fun d ↦ d₀ < 2 * d ∧ d ≤ d₀).card) hd₀.1)
    have hdm := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨hdm.1, by exact_mod_cast (by linarith [hd₀.2.2, hdm.2.1, h2y] :
      (d₀ : ℝ) < 2 * (d : ℝ)), Finset.le_max' S d hd⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    simp [S, hS]

/-- Pointwise bound `hooleyDelta n ≤ σ₀(n)`. -/
theorem hooleyDelta_le_sigma_zero (n : ℕ) : hooleyDelta n ≤ ArithmeticFunction.sigma 0 n := by
  rw [hooleyDelta_def, ArithmeticFunction.sigma_zero_apply]
  exact Finset.sup_le fun _ _ ↦ Finset.card_filter_le _ _

/-- For every $n \ge 1$, `1 ≤ hooleyDelta n`. -/
theorem one_le_hooleyDelta {n : ℕ} (hn : 1 ≤ n) : 1 ≤ hooleyDelta n := by
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  exact (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨h1, by omega⟩⟩)).trans
    (Finset.le_sup (f := fun d₀ ↦ (n.divisors.filter fun d ↦ d₀ < 2 * d ∧ d ≤ d₀).card) h1)

/-- Submultiplicative divisor-concentration inequality:
`hooleyDelta (m * n) ≤ hooleyDelta m * σ₀(n)`. -/
theorem hooleyDelta_mul_le_mul_sigma_zero (m n : ℕ) :
    hooleyDelta (m * n) ≤ hooleyDelta m * ArithmeticFunction.sigma 0 n := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  by_cases hn0 : n = 0
  · subst hn0; simp
  rw [hooleyDelta_def, ArithmeticFunction.sigma_zero_apply]
  refine Finset.sup_le fun d₀ _ ↦ ?_
  by_cases hd₀ : d₀ = 0
  · subst hd₀
    have he : ((m * n).divisors.filter fun d ↦ 0 < 2 * d ∧ d ≤ 0) = ∅ := by
      ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.notMem_empty, iff_false]
      omega
    rw [he]; simp
  have hsub : ((m * n).divisors.filter fun d ↦ d₀ < 2 * d ∧ d ≤ d₀) ⊆ n.divisors.biUnion fun b ↦
      (m.divisors.filter fun (a : ℕ) ↦ (d₀ : ℝ) / (2 * (b : ℝ)) < (a : ℝ) ∧
        (a : ℝ) ≤ (d₀ : ℝ) / (b : ℝ)).image (· * b) := fun d hd ↦ by
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_biUnion, Finset.mem_image] at hd ⊢
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd.1.1
    have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; omega)
    exact ⟨b, ⟨hb, hn0⟩, a, ⟨⟨ha, hm0⟩, (div_lt_iff₀ (by positivity)).mpr
      (by exact_mod_cast (by linarith [hd.2.1] : d₀ < a * (2 * b))),
      (le_div_iff₀ hb0).mpr (by exact_mod_cast hd.2.2)⟩, rfl⟩
  calc ((m * n).divisors.filter _).card
      ≤ ∑ b ∈ n.divisors, ((m.divisors.filter _).image (· * b)).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ n.divisors, hooleyDelta m := Finset.sum_le_sum fun b hb ↦ by
        have hb0 : (0 : ℝ) < (b : ℝ) := by
          exact_mod_cast Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hb).1 (Nat.pos_of_ne_zero hn0)
        refine Finset.card_image_le.trans ?_
        simpa [show (d₀ : ℝ) / (b : ℝ) = 2 * ((d₀ : ℝ) / (2 * (b : ℝ))) from by ring] using
          card_filter_Ioc_divisors_le_hooleyDelta m (y := (d₀ : ℝ) / (2 * (b : ℝ))) (by positivity)
    _ = hooleyDelta m * n.divisors.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma sum_Icc_inv_ratio_le_four (a N : ℕ) (ha : 1 ≤ a) :
    ∑ b ∈ (Finset.Icc 1 N).filter (fun b ↦ a ≤ 2 * b ∧ b ≤ 2 * a), (1 : ℝ) / (b : ℝ) ≤ 4 := by
  set B := (Finset.Icc 1 N).filter fun b ↦ a ≤ 2 * b ∧ b ≤ 2 * a
  have hsub : B ⊆ Finset.Icc ((a + 1) / 2) (2 * a) := fun b hb ↦ by
    simp only [B, Finset.mem_filter, Finset.mem_Icc] at hb ⊢; omega
  have hcard : B.card ≤ 2 * a := by
    calc B.card ≤ (Finset.Icc ((a + 1) / 2) (2 * a)).card := Finset.card_le_card hsub
      _ = 2 * a + 1 - (a + 1) / 2 := Nat.card_Icc _ _
      _ ≤ 2 * a := by omega
  have hterm : ∀ b ∈ B, (1 : ℝ) / (b : ℝ) ≤ 2 / (a : ℝ) := fun b hb ↦ by
    have hbm := Finset.mem_filter.mp hb
    rw [div_le_div_iff₀ (by exact_mod_cast (Finset.mem_Icc.mp hbm.1).1) (by exact_mod_cast ha)]
    exact_mod_cast (by linarith [hbm.2.1] : 1 * a ≤ 2 * b)
  calc ∑ b ∈ B, (1 : ℝ) / (b : ℝ)
      ≤ (B.card : ℝ) * (2 / (a : ℝ)) :=
        (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ ((2 * a : ℕ) : ℝ) * (2 / (a : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = 4 := by
        have ha0 : (a : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [ha0]; ring

/-- **Hooley-style divisor-concentration bound**:
for all $x \ge 1$, $\sum_{1 \le n \le \lfloor x \rfloor} \Delta(n)^2 \le 4 x (1 + \log x)^2$,
saving a full logarithmic factor over the $\sigma_0(n)^2$ moment $x(1 + \log x)^3$. -/
theorem hooleyDivisorConcentration {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (hooleyDelta n : ℝ) ^ 2 ≤ 4 * x * (1 + Real.log x) ^ 2 := by
  set N := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using hx)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  set T : Finset (ℕ × ℕ × ℕ) :=
    (Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).filter
      fun t ↦ t.2.1 ≤ 2 * t.2.2 ∧ t.2.2 ≤ 2 * t.2.1
  have hpair_le : ∀ n ∈ Finset.Icc 1 N, (hooleyDelta n) ^ 2 ≤
      (T.filter fun t ↦ t.1 * t.2.1 * t.2.2 ∣ n).card := fun n hn ↦ by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    obtain ⟨d₀, _, hd₀⟩ := Finset.exists_mem_eq_sup n.divisors
      ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      (fun d₀ ↦ (n.divisors.filter fun d ↦ d₀ < 2 * d ∧ d ≤ d₀).card)
    have hsq : (hooleyDelta n) ^ 2 ≤
        ((n.divisors ×ˢ n.divisors).filter fun p ↦ p.1 ≤ 2 * p.2 ∧ p.2 ≤ 2 * p.1).card := by
      rw [hooleyDelta_def, hd₀, sq, ← Finset.card_product]
      refine Finset.card_le_card fun ⟨d₁, d₂⟩ hp ↦ ?_
      simp only [Finset.mem_product, Finset.mem_filter] at hp ⊢
      exact ⟨⟨hp.1.1, hp.2.1⟩, by omega, by omega⟩
    refine hsq.trans (Finset.card_le_card_of_injOn
      (fun p ↦ (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2)) ?_ ?_)
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at hp
      obtain ⟨⟨⟨hd1, _⟩, ⟨hd2, _⟩⟩, hle1, hle2⟩ := hp
      set g := Nat.gcd p.1 p.2
      have hg : 0 < g := Nat.gcd_pos_of_pos_left p.2 (Nat.pos_of_dvd_of_pos hd1 hn1)
      have ha : g * (p.1 / g) = p.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)
      have hb : g * (p.2 / g) = p.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)
      have hlcm : Nat.lcm p.1 p.2 = g * (p.1 / g) * (p.2 / g) :=
        Nat.mul_left_cancel hg (by calc g * Nat.lcm p.1 p.2 = p.1 * p.2 := Nat.gcd_mul_lcm p.1 p.2
          _ = (g * (p.1 / g)) * (g * (p.2 / g)) := by rw [ha, hb]
          _ = g * (g * (p.1 / g) * (p.2 / g)) := by ring)
      simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨⟨hg, (Nat.le_of_dvd hn1 ((Nat.gcd_dvd_left _ _).trans hd1)).trans hnN⟩,
        ⟨Nat.pos_of_mul_pos_left (ha.symm ▸ Nat.pos_of_dvd_of_pos hd1 hn1),
          (Nat.le_of_dvd hn1 ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans hd1)).trans hnN⟩,
        ⟨Nat.pos_of_mul_pos_left (hb.symm ▸ Nat.pos_of_dvd_of_pos hd2 hn1),
          (Nat.le_of_dvd hn1 ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)).trans hd2)).trans
            hnN⟩⟩,
        Nat.le_of_mul_le_mul_left (by nlinarith) hg, Nat.le_of_mul_le_mul_left (by nlinarith) hg⟩,
        hlcm ▸ Nat.lcm_dvd hd1 hd2⟩
    · intro p _ q _ heq
      have hg_eq : Nat.gcd p.1 p.2 = Nat.gcd q.1 q.2 := congrArg Prod.fst heq
      have ha_eq : p.1 / Nat.gcd p.1 p.2 = q.1 / Nat.gcd q.1 q.2 := congrArg (·.2.1) heq
      have hb_eq : p.2 / Nat.gcd p.1 p.2 = q.2 / Nat.gcd q.1 q.2 := congrArg (·.2.2) heq
      ext
      · rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2), ha_eq, hg_eq,
          Nat.mul_div_cancel' (Nat.gcd_dvd_left q.1 q.2)]
      · rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2), hb_eq, hg_eq,
          Nat.mul_div_cancel' (Nat.gcd_dvd_right q.1 q.2)]
  have hsum_le : ∑ n ∈ Finset.Icc 1 N, (hooleyDelta n : ℝ) ^ 2 ≤
      ∑ t ∈ T, (x / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ))) := by
    calc ∑ n ∈ Finset.Icc 1 N, (hooleyDelta n : ℝ) ^ 2
        ≤ ∑ n ∈ Finset.Icc 1 N, ∑ t ∈ T, if t.1 * t.2.1 * t.2.2 ∣ n then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun n hn ↦ by
            simpa [Finset.sum_filter] using (Nat.cast_le (α := ℝ)).mpr (hpair_le n hn)
      _ = ∑ t ∈ T, ∑ n ∈ Finset.Icc 1 N, if t.1 * t.2.1 * t.2.2 ∣ n then (1 : ℝ) else 0 :=
          Finset.sum_comm
      _ ≤ ∑ t ∈ T, x / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) := Finset.sum_le_sum fun t ht ↦ by
          simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
          have hm1 : 1 ≤ t.1 * t.2.1 * t.2.2 :=
            Nat.mul_pos (Nat.mul_pos ht.1.1.1 ht.1.2.1.1) ht.1.2.2.1
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
            card_filter_Icc_dvd N _ hm1]
          simpa using (Nat.cast_div_le (m := N) (n := t.1 * t.2.1 * t.2.2) (α := ℝ)).trans
            (div_le_div_of_nonneg_right hNx (by positivity))
  have hT_eq : ∑ t ∈ T, x / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) =
      x * (∑ g ∈ Finset.Icc 1 N, (1 : ℝ) / (g : ℝ)) *
        (∑ a ∈ Finset.Icc 1 N, ((1 : ℝ) / (a : ℝ)) *
          ∑ b ∈ (Finset.Icc 1 N).filter (fun b ↦ a ≤ 2 * b ∧ b ≤ 2 * a), (1 : ℝ) / (b : ℝ)) := by
    dsimp only [T]; rw [Finset.sum_filter, Finset.sum_product]
    simp_rw [Finset.sum_product, ← Finset.sum_filter,
      show ∀ g a b : ℕ, x / ((g : ℝ) * (a : ℝ) * (b : ℝ)) =
        x * ((1 : ℝ) / (g : ℝ)) * (((1 : ℝ) / (a : ℝ)) * ((1 : ℝ) / (b : ℝ))) from
        fun _ _ _ ↦ by ring,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  have hharm := harmonic_Icc_le hN1 hNx
  have hinner : ∑ a ∈ Finset.Icc 1 N, ((1 : ℝ) / (a : ℝ)) *
      ∑ b ∈ (Finset.Icc 1 N).filter (fun b ↦ a ≤ 2 * b ∧ b ≤ 2 * a), (1 : ℝ) / (b : ℝ) ≤
      4 * (1 + Real.log x) := by
    calc _ ≤ ∑ a ∈ Finset.Icc 1 N, ((1 : ℝ) / (a : ℝ)) * 4 := Finset.sum_le_sum fun a ha ↦
          mul_le_mul_of_nonneg_left (sum_Icc_inv_ratio_le_four a N (Finset.mem_Icc.mp ha).1)
            (by positivity)
      _ = 4 * ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / (a : ℝ) := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ 4 * (1 + Real.log x) := mul_le_mul_of_nonneg_left hharm (by norm_num)
  have hx0 : 0 ≤ x := by linarith
  have hlog1 : 0 ≤ 1 + Real.log x := add_nonneg (by norm_num) (Real.log_nonneg hx)
  calc ∑ n ∈ Finset.Icc 1 N, (hooleyDelta n : ℝ) ^ 2
      ≤ _ := hsum_le.trans_eq hT_eq
    _ ≤ x * (1 + Real.log x) * (4 * (1 + Real.log x)) := mul_le_mul
        (mul_le_mul_of_nonneg_left hharm hx0) hinner
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (mul_nonneg hx0 hlog1)
    _ = 4 * x * (1 + Real.log x) ^ 2 := by ring

/-- Asymptotic $O(x (1 + \log x)^2)$ form of Hooley's divisor-concentration bound. -/
theorem isBigO_hooleyDivisorConcentration :
    (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (hooleyDelta n : ℝ) ^ 2) =O[Filter.atTop]
      (fun x ↦ x * (1 + Real.log x) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 4 ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  have h0 : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (hooleyDelta n : ℝ) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have h1 : 0 ≤ x * (1 + Real.log x) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg h1]
  exact (hooleyDivisorConcentration hx).trans_eq (by ring)

/-! ### 3. Natural Density, Squarefree Density `6 / π²`, and `k`-Free Density -/

/-- Natural asymptotic density of a subset `S ⊆ ℕ`:
`lim_{N → ∞} #{1 ≤ n ≤ N : n ∈ S} / N = d`. -/
@[expose] def HasNaturalDensity (S : Set ℕ) (d : ℝ) : Prop :=
  Filter.Tendsto
    (fun N : ℕ ↦ ((@Finset.filter ℕ (· ∈ S) (Classical.decPred _) (Finset.Icc 1 N)).card : ℝ) /
      (N : ℝ))
    Filter.atTop (nhds d)

/-- Definitional unfolding of `HasNaturalDensity`. -/
theorem hasNaturalDensity_def (S : Set ℕ) (d : ℝ) :
    HasNaturalDensity S d =
      Filter.Tendsto
        (fun N : ℕ ↦
          ((@Finset.filter ℕ (· ∈ S) (Classical.decPred _) (Finset.Icc 1 N)).card : ℝ) /
            (N : ℝ))
        Filter.atTop (nhds d) :=
  rfl

/-- Equivalence characterization of `HasNaturalDensity` for any decidability instance. -/
theorem hasNaturalDensity_iff {S : Set ℕ} [DecidablePred (· ∈ S)] {d : ℝ} :
    HasNaturalDensity S d ↔
      Filter.Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter (· ∈ S)).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds d) := by
  simp only [HasNaturalDensity]
  have h : ∀ N : ℕ, @Finset.filter ℕ (· ∈ S) (Classical.decPred _) (Finset.Icc 1 N) =
      (Finset.Icc 1 N).filter (· ∈ S) := fun N ↦
    Finset.filter_congr_decidable (Finset.Icc 1 N) (· ∈ S) (Classical.decPred _)
  simp_rw [h]

/-- Uniqueness of natural density. -/
theorem hasNaturalDensity_unique {S : Set ℕ} {d₁ d₂ : ℝ}
    (h₁ : HasNaturalDensity S d₁) (h₂ : HasNaturalDensity S d₂) : d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

/-- The universal set `Set.univ : Set ℕ` has natural density `1`. -/
@[simp]
theorem hasNaturalDensity_univ : HasNaturalDensity Set.univ 1 := by
  classical
  rw [hasNaturalDensity_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  simp [Finset.filter_true_of_mem, Nat.card_Icc, hN0]

/-- The empty set `∅ : Set ℕ` has natural density `0`. -/
@[simp]
theorem hasNaturalDensity_empty : HasNaturalDensity (∅ : Set ℕ) 0 := by
  classical
  rw [hasNaturalDensity_iff]
  simp

/-- Every finite subset of `ℕ` has natural density `0`. -/
theorem hasNaturalDensity_of_finite {S : Set ℕ} (hS : S.Finite) : HasNaturalDensity S 0 := by
  classical
  rw [hasNaturalDensity_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop) (fun _ ↦ by positivity)
    (fun N ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun n hn ↦
      hS.mem_toFinset.mpr (Finset.mem_filter.mp hn).2)) (by positivity))

/-- Sandwich criterion: if `A ⊆ B ⊆ C` and both `A` and `C` have natural density `d`, then `B`
also has natural density `d`. -/
theorem hasNaturalDensity_mono_sandwich {A B C : Set ℕ} {d : ℝ}
    (hAB : A ⊆ B) (hBC : B ⊆ C)
    (hA : HasNaturalDensity A d) (hC : HasNaturalDensity C d) : HasNaturalDensity B d := by
  classical
  rw [hasNaturalDensity_iff] at hA hC ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hA hC ?_ ?_ <;> intro N <;>
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun n hn ↦ ?_))
      (by positivity)
  · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, hAB (Finset.mem_filter.mp hn).2⟩
  · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, hBC (Finset.mem_filter.mp hn).2⟩

/-- Monotonicity of natural density under subset inclusion. -/
theorem hasNaturalDensity_mono {A B : Set ℕ} {dA dB : ℝ}
    (hAB : A ⊆ B) (hA : HasNaturalDensity A dA) (hB : HasNaturalDensity B dB) : dA ≤ dB := by
  classical
  rw [hasNaturalDensity_iff] at hA hB
  refine le_of_tendsto_of_tendsto hA hB (Filter.Eventually.of_forall fun N ↦ ?_)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun n hn ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, hAB (Finset.mem_filter.mp hn).2⟩))
    (by positivity)

/-- Subsets of a natural-density-zero set also have natural density `0`. -/
theorem hasNaturalDensity_subset_zero {A B : Set ℕ} (hAB : A ⊆ B)
    (hB : HasNaturalDensity B 0) : HasNaturalDensity A 0 :=
  hasNaturalDensity_mono_sandwich (Set.empty_subset A) hAB hasNaturalDensity_empty hB

/-- Difference of nested sets with natural densities. -/
theorem hasNaturalDensity_sdiff_of_subset {A B : Set ℕ} {dA dB : ℝ}
    (hAB : A ⊆ B) (hA : HasNaturalDensity A dA) (hB : HasNaturalDensity B dB) :
    HasNaturalDensity (B \ A) (dB - dA) := by
  classical
  rw [hasNaturalDensity_iff] at hA hB ⊢
  refine (hB.sub hA).congr fun N ↦ ?_
  have hcast : (((Finset.Icc 1 N).filter (· ∈ B)).card : ℝ) =
      (((Finset.Icc 1 N).filter (· ∈ B \ A)).card : ℝ) +
        (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ) := by
    exact_mod_cast (by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2)]
      congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_union, Set.mem_sdiff]
      exact ⟨fun ⟨hn, hB⟩ ↦ if hA : n ∈ A then Or.inr ⟨hn, hA⟩ else Or.inl ⟨hn, hB, hA⟩,
        fun h ↦ h.elim (fun ⟨hn, hB, _⟩ ↦ ⟨hn, hB⟩) (fun ⟨hn, hA⟩ ↦ ⟨hn, hAB hA⟩)⟩)
  rw [hcast, add_div]; ring

/-- Complement natural density: if `S` has natural density `d`, then `Sᶜ` has density `1 - d`. -/
theorem hasNaturalDensity_compl {S : Set ℕ} {d : ℝ} (hS : HasNaturalDensity S d) :
    HasNaturalDensity Sᶜ (1 - d) := by
  simpa [Set.compl_eq_univ_sdiff] using
    hasNaturalDensity_sdiff_of_subset (Set.subset_univ S) hS hasNaturalDensity_univ

/-- Periodic sets of positive period `M` have exact rational natural density. -/
theorem hasNaturalDensity_periodic {M : ℕ} (hM : 1 ≤ M) {S : Set ℕ} [DecidablePred (· ∈ S)]
    (hper : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a % M = b % M → (a ∈ S ↔ b ∈ S)) :
    HasNaturalDensity S ((((Finset.Icc 1 M).filter (· ∈ S)).card : ℝ) / (M : ℝ)) := by
  rw [hasNaturalDensity_iff]
  set c := ((Finset.Icc 1 M).filter (· ∈ S)).card
  have hcM : c ≤ M := (Finset.card_filter_le _ _).trans_eq (by simp [Nat.card_Icc])
  have herr : ∀ N : ℕ, 1 ≤ N →
      |(((Finset.Icc 1 N).filter (· ∈ S)).card : ℝ) / (N : ℝ) - (c : ℝ) / (M : ℝ)| ≤
        (M : ℝ) / (N : ℝ) := fun N hN ↦ by
    set q := N / M; set r := N % M
    have hqr : N = q * M + r := (Nat.div_add_mod' N M).symm
    have hblocks : ((Finset.Icc 1 (q * M)).filter (· ∈ S)).card = q * c := by
      induction q with
      | zero => simp
      | succ k ih =>
        have hsplit : Finset.Icc 1 ((k + 1) * M) =
            Finset.Icc 1 (k * M) ∪ Finset.Icc (k * M + 1) ((k + 1) * M) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_union]; rw [Nat.add_one_mul]; omega
        have hdisj : Disjoint (Finset.Icc 1 (k * M)) (Finset.Icc (k * M + 1) ((k + 1) * M)) :=
          Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
        rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
          (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih]
        have htail : ((Finset.Icc (k * M + 1) ((k + 1) * M)).filter (· ∈ S)).card = c := by
          refine Finset.card_bij (fun n _ ↦ n - k * M)
            (fun n hn ↦ by
              simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
              rw [Nat.add_one_mul] at hn
              have hmod : n % M = (n - k * M) % M := by
                conv_lhs => rw [show n = (n - k * M) + k * M from by omega]
                simp
              exact ⟨⟨by omega, by omega⟩, (hper n (n - k * M) (by omega) (by omega) hmod).mp hn.2⟩)
            (fun a ha b hb hab ↦ by
              simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb; omega)
            (fun m hm ↦ by
              simp only [Finset.mem_filter, Finset.mem_Icc] at hm
              refine ⟨m + k * M, ?_, by omega⟩
              simp only [Finset.mem_filter, Finset.mem_Icc]
              exact ⟨⟨by omega, by rw [Nat.add_one_mul]; omega⟩,
                (hper (m + k * M) m (by omega) hm.1.1 (by simp)).mpr hm.2⟩)
        rw [htail]; ring
    have hsplitN : Finset.Icc 1 N = Finset.Icc 1 (q * M) ∪ Finset.Icc (q * M + 1) N := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisjN : Disjoint (Finset.Icc 1 (q * M)) (Finset.Icc (q * M + 1) N) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    have hcard_lo : q * c ≤ ((Finset.Icc 1 N).filter (· ∈ S)).card := by
      rw [hsplitN, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisjN.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), hblocks]; omega
    have hcard_hi : ((Finset.Icc 1 N).filter (· ∈ S)).card ≤ q * c + r := by
      rw [hsplitN, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisjN.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), hblocks]
      have hrem : ((Finset.Icc (q * M + 1) N).filter (· ∈ S)).card ≤ r :=
        (Finset.card_filter_le _ _).trans_eq (by rw [Nat.card_Icc]; omega)
      omega
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hN_eq : (N : ℝ) = (q : ℝ) * (M : ℝ) + (r : ℝ) := by exact_mod_cast hqr
    have habs : |(((Finset.Icc 1 N).filter (· ∈ S)).card : ℝ) * (M : ℝ) - (N : ℝ) * (c : ℝ)| ≤
        (M : ℝ) * (M : ℝ) := by
      have hlo : (q : ℝ) * (c : ℝ) ≤ (((Finset.Icc 1 N).filter (· ∈ S)).card : ℝ) := by
        exact_mod_cast hcard_lo
      have hhi : (((Finset.Icc 1 N).filter (· ∈ S)).card : ℝ) ≤ (q : ℝ) * (c : ℝ) + (r : ℝ) := by
        exact_mod_cast hcard_hi
      have hcM_r : (c : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcM
      have hrM_r : (r : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.mod_lt N (by omega)).le
      rw [abs_le]; constructor <;> nlinarith
    rw [div_sub_div _ _ hN0.ne' hM0.ne', abs_div, abs_of_pos (mul_pos hN0 hM0)]
    calc _ ≤ ((M : ℝ) * (M : ℝ)) / ((N : ℝ) * (M : ℝ)) :=
          div_le_div_of_nonneg_right habs (by positivity)
      _ = (M : ℝ) / (N : ℝ) := by field_simp [hM0.ne', hN0.ne']
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Filter.Tendsto (fun N : ℕ ↦ (M : ℝ) / (N : ℝ)) Filter.atTop (nhds 0)) ε hε
  refine ⟨max 1 N₀, fun N hN ↦ ?_⟩
  have hd := hN₀ N ((le_max_right 1 N₀).trans hN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
  exact (herr N ((le_max_left 1 N₀).trans hN)).trans_lt hd

/-- Concrete non-vacuity witness: the even natural numbers have natural density `1 / 2`. -/
theorem hasNaturalDensity_even : HasNaturalDensity {n : ℕ | Even n} (1 / 2) := by
  classical
  have hper : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a % 2 = b % 2 →
      (a ∈ {n : ℕ | Even n} ↔ b ∈ {n : ℕ | Even n}) := fun a b _ _ hmod ↦ by
    simp [Nat.even_iff, hmod]
  have h := hasNaturalDensity_periodic (by decide : 1 ≤ 2) hper
  have hcard : ((Finset.Icc 1 2).filter (· ∈ {n : ℕ | Even n})).card = 1 := by
    rw [show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.filter_insert,
      ite_eq_right (by decide : ¬ ((1 : ℕ) ∈ {n : ℕ | Even n})), Finset.filter_singleton,
      ite_eq_left (by decide : (2 : ℕ) ∈ {n : ℕ | Even n}), Finset.card_singleton]
  rw [hcard] at h
  norm_num at h
  exact h

private lemma tendsto_nat_div_cast_div {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (fun N : ℕ ↦ ((N / m : ℕ) : ℝ) / (N : ℝ)) Filter.atTop (nhds (1 / (m : ℝ))) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hbnd : ∀ N : ℕ, 1 ≤ N → |((N / m : ℕ) : ℝ) / (N : ℝ) - 1 / (m : ℝ)| ≤ 1 / (N : ℝ) := by
    intro N hN
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hqr : ((N / m : ℕ) : ℝ) * (m : ℝ) + ((N % m : ℕ) : ℝ) = (N : ℝ) := by
      exact_mod_cast Nat.div_add_mod' N m
    have habs : |((N / m : ℕ) : ℝ) * (m : ℝ) - (N : ℝ)| ≤ (m : ℝ) := by
      have : (0 : ℝ) ≤ ((N % m : ℕ) : ℝ) ∧ ((N % m : ℕ) : ℝ) ≤ (m : ℝ) :=
        ⟨by positivity, by exact_mod_cast (Nat.mod_lt N (by omega)).le⟩
      rw [abs_le]; constructor <;> linarith
    rw [div_sub_div _ _ hN0.ne' hm0.ne', mul_one, abs_div, abs_of_pos (mul_pos hN0 hm0)]
    calc _ ≤ (m : ℝ) / ((N : ℝ) * (m : ℝ)) := div_le_div_of_nonneg_right habs (by positivity)
      _ = 1 / (N : ℝ) := by field_simp [hm0.ne', hN0.ne']
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0)) ε hε
  refine ⟨max 1 N₀, fun N hN ↦ ?_⟩
  have hd := hN₀ N ((le_max_right 1 N₀).trans hN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
  exact (hbnd N ((le_max_left 1 N₀).trans hN)).trans_lt hd

/-- Scaling a set by a positive multiplier `m ≥ 1` scales its natural density by `1 / m`. -/
theorem hasNaturalDensity_image_mul {m : ℕ} (hm : 1 ≤ m) {S : Set ℕ} {d : ℝ}
    (hS : HasNaturalDensity S d) :
    HasNaturalDensity ((m * ·) '' S) (d / (m : ℝ)) := by
  classical
  have heq : ∀ N : ℕ,
      (((Finset.Icc 1 N).filter (· ∈ (m * ·) '' S)).card : ℝ) / (N : ℝ) =
        (((Finset.Icc 1 (N / m)).filter (· ∈ S)).card : ℝ) / (N : ℝ) := fun N ↦ by
    congr 1
    exact_mod_cast Finset.card_bij (fun n _ ↦ n / m)
      (fun n hn ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_image] at hn ⊢
        obtain ⟨⟨_, hnN⟩, k, hkS, rfl⟩ := hn
        rw [Nat.mul_div_right k (by omega)]
        exact ⟨⟨Nat.pos_of_mul_pos_left (by omega : 0 < m * k),
          (Nat.le_div_iff_mul_le hm).mpr (by linarith)⟩, hkS⟩)
      (fun a ha b hb hab ↦ by
        simp only [Finset.mem_filter, Set.mem_image] at ha hb
        obtain ⟨_, ka, _, rfl⟩ := ha; obtain ⟨_, kb, _, rfl⟩ := hb
        simp only [Nat.mul_div_right _ (by omega : 0 < m)] at hab; rw [hab])
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_image] at hk ⊢
        exact ⟨m * k, ⟨⟨Nat.mul_pos hm hk.1.1, by linarith [(Nat.le_div_iff_mul_le hm).mp hk.1.2]⟩,
          k, hk.2, rfl⟩, Nat.mul_div_right k (by omega)⟩)
  have hcomp := (hasNaturalDensity_iff.mp hS).comp (Filter.tendsto_atTop_atTop.mpr fun b ↦
    ⟨b * m, fun a ha ↦ (Nat.le_div_iff_mul_le hm).mpr ha⟩)
  have hprod := hcomp.mul (tendsto_nat_div_cast_div hm)
  rw [mul_one_div] at hprod
  rw [hasNaturalDensity_iff]
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop m] with N hN
  have hdiv_pos : (0 : ℝ) < ((N / m : ℕ) : ℝ) := by exact_mod_cast Nat.div_pos hN hm
  dsimp only [Function.comp_apply]
  rw [heq N]; field_simp [hdiv_pos.ne']

/-- Explicit $3\sqrt{x}$ error bound for the squarefree counting function around $(6 / \pi^2) x$. -/
theorem squarefreeDensity_sixOverPiSq_mobius {x : ℝ} (hx : 1 ≤ x) :
    |(((Finset.Icc 1 ⌊x⌋₊).filter Squarefree).card : ℝ) - (6 / Real.pi ^ 2) * x| ≤
      3 * Real.sqrt x := by
  have h1 : ((Finset.Icc 1 ⌊x⌋₊).filter Squarefree).card = Nat.kFreeCount 2 x := by
    rw [Nat.kFreeCount_eq_card_filter_Icc]
    exact congrArg Finset.card (Finset.filter_congr fun n _ ↦ Nat.isKFree_two_iff_squarefree.symm)
  have hzeta2 : (1 : ℝ) / (riemannZeta ((2 : ℕ) : ℂ)).re = 6 / Real.pi ^ 2 := by
    rw [← ArithmeticFunction.tsum_moebius_div_pow (by decide : 2 ≤ 2)]
    simpa using ArithmeticFunction.tsum_moebius_div_sq
  have h2 := Nat.abs_kFreeCount_sub_le_three_mul (k := 2) (X := x) (by decide : 2 ≤ 2)
    (zero_le_one.trans hx)
  have hsq : x ^ (1 / ((2 : ℕ) : ℝ)) = Real.sqrt x := by
    norm_num; exact (Real.sqrt_eq_rpow x).symm
  rw [h1]
  rw [div_eq_mul_one_div, hzeta2, mul_comm x, hsq] at h2
  exact h2

/-- Natural density of the `k`-free integers for `k ≥ 2` is `1 / Re ζ(k)`. -/
theorem hasAsymptoticDensity_kFree {k : ℕ} (hk : 2 ≤ k) :
    HasNaturalDensity {n : ℕ | Nat.IsKFree k n} (1 / (riemannZeta (k : ℂ)).re) := by
  classical
  have hexp : 0 < -(1 / (k : ℝ) - 1) := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith [one_div_le_one_div_of_le (by norm_num) hk2]
  have hlim : Filter.Tendsto (fun N : ℕ ↦ 3 * (N : ℝ) ^ (1 / (k : ℝ) - 1))
      Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop)
  rw [hasNaturalDensity_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨max 1 N₀, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left 1 N₀).trans hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hd := hN₀ N ((le_max_right 1 N₀).trans hN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
  have heq : (((Finset.Icc 1 N).filter (· ∈ {n : ℕ | Nat.IsKFree k n})).card : ℝ) =
      (Nat.kFreeCount k (N : ℝ) : ℝ) := by
    rw [Nat.kFreeCount_eq_card_filter_Icc, Nat.floor_natCast]
    congr 1
  have hrew : (Nat.kFreeCount k (N : ℝ) : ℝ) / (N : ℝ) - 1 / (riemannZeta (k : ℂ)).re =
      ((Nat.kFreeCount k (N : ℝ) : ℝ) - (N : ℝ) / (riemannZeta (k : ℂ)).re) / (N : ℝ) := by
    rw [sub_div, div_right_comm, div_self hN0.ne', one_div]
  rw [Real.dist_eq, heq, hrew, abs_div, abs_of_pos hN0]
  calc _ ≤ (3 * (N : ℝ) ^ (1 / (k : ℝ))) / (N : ℝ) := div_le_div_of_nonneg_right
        (Nat.abs_kFreeCount_sub_le_three_mul hk (Nat.cast_nonneg N)) hN0.le
    _ = 3 * (N : ℝ) ^ (1 / (k : ℝ) - 1) := by rw [mul_div_assoc, Real.rpow_sub hN0, Real.rpow_one]
    _ < ε := hd

/-- Natural density of the squarefree natural numbers is `6 / π²`. -/
theorem hasAsymptoticDensity_squarefree :
    HasNaturalDensity {n : ℕ | Squarefree n} (6 / Real.pi ^ 2) := by
  have hzeta2 : (1 : ℝ) / (riemannZeta ((2 : ℕ) : ℂ)).re = 6 / Real.pi ^ 2 := by
    rw [← ArithmeticFunction.tsum_moebius_div_pow (by decide : 2 ≤ 2)]
    simpa using ArithmeticFunction.tsum_moebius_div_sq
  rw [show {n : ℕ | Squarefree n} = {n : ℕ | Nat.IsKFree 2 n} from by
    ext n; exact Nat.isKFree_two_iff_squarefree.symm, ← hzeta2]
  exact hasAsymptoticDensity_kFree (by decide : 2 ≤ 2)

end PaperLib.NumberTheory.HyperbolaSatakeProth
