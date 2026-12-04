module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.NumberTheory.Harmonic.LogarithmicBound
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Weighted Logarithmic Harmonic Sums and the First Stieltjes Constant

This module establishes explicit uniform discrepancy bounds and $O(1)$ asymptotics for real-cutoff,
integer-cutoff, and floor-quotient harmonic sums, evaluates the logarithmic-reciprocal integral
$\int_1^x \frac{\log t}{t}\,\mathrm{d}t = \frac{(\log x)^2}{2}$, defines the logarithm-weighted
harmonic discrepancy sequence `Real.weightedLogHarmonicDiscrepancy` and the first Stieltjes constant
$\gamma_1$ (`Real.firstStieltjesConstant`), proves convergence to $\gamma_1$ with explicit tail
bound $\frac{\log N}{N}$ for $N \ge 3$ and uniform bound $\le 1$ for $N \ge 1$, proves strict
negativity $\gamma_1 < 0$ together with non-$O(\log N / N)$ behavior of the unshifted discrepancy,
and establishes summability and uniform $O(1)$ partial-sum bounds for quadratic reciprocal and
logarithmic-moment quadratic reciprocal series $\sum_{r=1}^N \frac{(\log r)^k}{r^2}$, following.

## Main declarations

- `Real.log_le_sum_Icc_floor_one_div`, `Real.sum_Icc_floor_one_div_le_one_add_log`,
  `Real.abs_sum_Icc_floor_one_div_sub_log_le`, `Real.abs_sum_Icc_one_div_sub_log_le_one`,
  `Real.isBigO_sum_Icc_floor_one_div_sub_log`, `Real.isBigO_sum_Icc_one_div_sub_log`,
  `Real.abs_sum_Icc_div_one_div_sub_log_div_le`: real-cutoff, integer-cutoff, and floor-quotient
  harmonic discrepancy bounds and $O(1)$ asymptotics.
- `Real.integral_log_div_eq_sq_log_div_two`, `Real.integral_log_div_natCast_eq_sq_log_div_two`,
  `Real.weightedLogHarmonicDiscrepancy`, `Real.firstStieltjesConstant`: integral evaluation
  $\int_1^x \frac{\log t}{t}\,\mathrm{d}t = \frac{(\log x)^2}{2}$, weighted harmonic discrepancy,
  and the first Stieltjes constant $\gamma_1$.
- `Real.strictAntiOn_log_div_Ici_three`, `Real.antitoneOn_log_div_Ici_three`,
  `Real.strictAntiOn_weightedLogHarmonicDiscrepancy`,
  `Real.tendsto_weightedLogHarmonicDiscrepancy`,
  `Real.firstStieltjesConstant_le_weightedLogHarmonicDiscrepancy`,
  `Real.sub_firstStieltjesConstant_nonneg`,
  `Real.weightedLogHarmonicDiscrepancy_sub_firstStieltjesConstant_le`,
  `Real.abs_weightedLogHarmonicDiscrepancy_sub_firstStieltjesConstant_le`,
  `Real.isBigO_sum_Icc_log_div_sub_sq_log_div_two_sub_firstStieltjesConstant`,
  `Real.isBigO_sum_Icc_log_div_sub_integral_sub_firstStieltjesConstant`,
  `Real.abs_weightedLogHarmonicDiscrepancy_le_one`,
  `Real.isBigO_sum_Icc_log_div_sub_sq_log_div_two`: monotonicity, convergence to $\gamma_1$,
  explicit $\frac{\log N}{N}$ tail bounds for $N \ge 3$, and uniform $O(1)$ bound for $N \ge 1$.
- `Real.firstStieltjesConstant_neg`, `Real.firstStieltjesConstant_ne_zero`,
  `Real.not_isBigO_sum_Icc_log_div_sub_sq_log_div_two`,
  `Real.not_isBigO_sum_Icc_log_div_sub_integral`: strict negativity $\gamma_1 < 0$ and refutation
  of $O(\log N / N)$ decay without subtracting $\gamma_1$.
- `Real.sum_Icc_one_div_sq_le_two`, `Real.isBigO_sum_Icc_one_div_sq`,
  `Real.summable_log_pow_div_sq`, `Real.summable_log_div_sq`,
  `Real.sum_Icc_log_pow_div_sq_le_tsum`, `Real.isBigO_sum_Icc_log_pow_div_sq`,
  `Real.sum_Icc_log_div_sq_le_one`, `Real.isBigO_sum_Icc_log_div_sq`: summability and explicit
  uniform $O(1)$ bounds for $\sum_{r=1}^N \frac{1}{r^2}$ and
  $\sum_{r=1}^N \frac{(\log r)^k}{r^2}$.
-/

@[expose] public section

open Finset Filter Asymptotics MeasureTheory
open scoped Topology

namespace Real

/-! ### Real-Cutoff and Floor-Quotient Harmonic Discrepancy -/

/-- For every positive real number $x > 0$,
$\log x \le \sum_{n=1}^{\lfloor x \rfloor_+} \frac{1}{n}$. -/
theorem log_le_sum_Icc_floor_one_div {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) / n := by
  rw [sum_Icc_one_div_eq_harmonic]
  exact (Real.log_le_log hx (Nat.lt_floor_add_one x).le).trans
    (by simpa only [Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic ⌊x⌋₊)

/-- For every real number $x \ge 1$,
$\sum_{n=1}^{\lfloor x \rfloor_+} \frac{1}{n} \le 1 + \log x$. -/
theorem sum_Icc_floor_one_div_le_one_add_log {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) / n ≤ 1 + Real.log x := by
  rw [sum_Icc_one_div_eq_harmonic]
  exact harmonic_floor_le_one_add_log x hx

/-- Quantitative real-cutoff harmonic discrepancy: for every real number $x \ge 1$,
$\left|\left(\sum_{n=1}^{\lfloor x \rfloor_+} \frac{1}{n}\right) - \log x\right| \le 1$. -/
theorem abs_sum_Icc_floor_one_div_sub_log_le {x : ℝ} (hx : 1 ≤ x) :
    |(∑ n ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) / n) - Real.log x| ≤ 1 := by
  have hlow := log_le_sum_Icc_floor_one_div (zero_lt_one.trans_le hx)
  have hhigh := sum_Icc_floor_one_div_le_one_add_log hx
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Quantitative integer-cutoff harmonic discrepancy: for every natural number $N \ge 1$,
$\left|\left(\sum_{n=1}^N \frac{1}{n}\right) - \log N\right| \le 1$. -/
theorem abs_sum_Icc_one_div_sub_log_le_one {N : ℕ} (hN : 1 ≤ N) :
    |(∑ n ∈ Icc 1 N, (1 : ℝ) / n) - Real.log N| ≤ 1 := by
  simpa only [Nat.floor_natCast] using
    abs_sum_Icc_floor_one_div_sub_log_le (Nat.one_le_cast.mpr hN)

/-- Real-cutoff harmonic sum asymptotic discrepancy:
$\left(\sum_{n=1}^{\lfloor x \rfloor_+} \frac{1}{n}\right) - \log x = O(1)$ as $x \to \infty$. -/
theorem isBigO_sum_Icc_floor_one_div_sub_log :
    (fun x : ℝ ↦ (∑ n ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) / n) - Real.log x) =O[atTop]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs, norm_one, mul_one]
  exact abs_sum_Icc_floor_one_div_sub_log_le hx

/-- Integer-cutoff harmonic sum asymptotic discrepancy:
$\left(\sum_{n=1}^N \frac{1}{n}\right) - \log N = O(1)$ as $N \to \infty$. -/
theorem isBigO_sum_Icc_one_div_sub_log :
    (fun N : ℕ ↦ (∑ n ∈ Icc 1 N, (1 : ℝ) / n) - Real.log N) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.norm_eq_abs, norm_one, mul_one]
  exact abs_sum_Icc_one_div_sub_log_le_one hN

/-- Uniform harmonic discrepancy bound for integer floor quotients: for all $r, N \in \mathbb{N}$
satisfying $1 \le r$ and $r \le N$,
$\left|\left(\sum_{c=1}^{N / r} \frac{1}{c}\right) - \log\frac{N}{r}\right| \le 1$. -/
theorem abs_sum_Icc_div_one_div_sub_log_div_le {r N : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N) :
    |(∑ c ∈ Icc 1 (N / r), (1 : ℝ) / c) - Real.log ((N : ℝ) / r)| ≤ 1 := by
  have hx1 : (1 : ℝ) ≤ (N : ℝ) / r :=
    (one_le_div (Nat.cast_pos.mpr hr)).mpr (Nat.cast_le.mpr hrN)
  simpa only [Nat.floor_div_eq_div N r] using abs_sum_Icc_floor_one_div_sub_log_le hx1

/-! ### The First Stieltjes Constant and Integral Comparison -/

private lemma hasDerivAt_Ici_helpers {a : ℝ} (ha : 0 < a) {f f' : ℝ → ℝ}
    (hd : ∀ {t : ℝ}, t ≠ 0 → HasDerivAt f (f' t) t) :
    ContinuousOn f (Set.Ici a) ∧
      ∀ t ∈ interior (Set.Ici a), HasDerivWithinAt f (f' t) (interior (Set.Ici a)) t :=
  ⟨fun _ ht ↦ (hd (ha.trans_le ht).ne').continuousAt.continuousWithinAt,
    fun _ ht ↦ (hd (ha.trans (by rwa [interior_Ici] at ht)).ne').hasDerivWithinAt⟩

private lemma exists_deriv_eq_slope_of_pos {f f' : ℝ → ℝ}
    (hd : ∀ {t : ℝ}, t ≠ 0 → HasDerivAt f (f' t) t) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ c ∈ Set.Ioo a b, f' c = (f b - f a) / (b - a) :=
  exists_hasDerivAt_eq_slope f f' hab
    (fun _ hx ↦ (hd (ha.trans_le hx.1).ne').continuousAt.continuousWithinAt)
    (fun _ hx ↦ hd (ha.trans hx.1).ne')

private lemma hasDerivAt_sq_log_div_two {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ 2 / 2) (Real.log t / t) t := by
  have hd : HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ 2 / 2) (2 * Real.log t ^ (2 - 1) * t⁻¹ / 2) t :=
    ((Real.hasDerivAt_log ht).pow 2).div_const 2
  refine hd.congr_deriv ?_
  rw [pow_one]
  field_simp [ht]

/-- For every positive real number $x > 0$,
$\int_1^x \frac{\log t}{t}\,\mathrm{d}t = \frac{(\log x)^2}{2}$. -/
theorem integral_log_div_eq_sq_log_div_two {x : ℝ} (hx : 0 < x) :
    (∫ t in (1 : ℝ)..x, Real.log t / t) = (Real.log x) ^ 2 / 2 := by
  have hpos : ∀ t ∈ Set.uIcc (1 : ℝ) x, 0 < t := fun t ht ↦
    lt_of_lt_of_le (lt_min zero_lt_one hx) ht.1
  have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) x,
      HasDerivAt (fun y : ℝ ↦ (Real.log y) ^ 2 / 2) (Real.log t / t) t :=
    fun t ht ↦ hasDerivAt_sq_log_div_two (hpos t ht).ne'
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.log t / t) volume (1 : ℝ) x := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    have ht0 : t ≠ 0 := (hpos t ht).ne'
    exact (Real.continuousAt_log ht0).continuousWithinAt.div continuousWithinAt_id ht0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.log_one,
    zero_pow two_ne_zero, zero_div, sub_zero]

/-- For every natural number $N \ge 1$,
$\int_1^N \frac{\log t}{t}\,\mathrm{d}t = \frac{(\log N)^2}{2}$. -/
theorem integral_log_div_natCast_eq_sq_log_div_two {N : ℕ} (hN : 1 ≤ N) :
    (∫ t in (1 : ℝ)..(N : ℝ), Real.log t / t) = (Real.log (N : ℝ)) ^ 2 / 2 :=
  integral_log_div_eq_sq_log_div_two (Nat.cast_pos.mpr hN)

/-- For $N \in \mathbb{N}$, the logarithm-weighted harmonic discrepancy sequence is
$u_N = \left(\sum_{b=1}^N \frac{\log b}{b}\right) - \frac{(\log N)^2}{2}$. -/
noncomputable def weightedLogHarmonicDiscrepancy (N : ℕ) : ℝ :=
  (∑ b ∈ Icc 1 N, Real.log b / (b : ℝ)) - (Real.log N) ^ 2 / 2

/-- Explicit formula for `weightedLogHarmonicDiscrepancy`. -/
theorem weightedLogHarmonicDiscrepancy_def (N : ℕ) :
    weightedLogHarmonicDiscrepancy N =
      (∑ b ∈ Icc 1 N, Real.log b / (b : ℝ)) - (Real.log N) ^ 2 / 2 :=
  rfl

/-- At $N = 1$, the logarithm-weighted harmonic discrepancy vanishes. -/
@[simp, grind =]
theorem weightedLogHarmonicDiscrepancy_one : weightedLogHarmonicDiscrepancy 1 = 0 := by
  simp [weightedLogHarmonicDiscrepancy]

private lemma weightedLogHarmonicDiscrepancy_eq_sub_integral {N : ℕ} (hN : 1 ≤ N) :
    weightedLogHarmonicDiscrepancy N =
      (∑ b ∈ Icc 1 N, Real.log b / (b : ℝ)) - ∫ t in (1 : ℝ)..(N : ℝ), Real.log t / t := by
  rw [weightedLogHarmonicDiscrepancy_def, integral_log_div_natCast_eq_sq_log_div_two hN]

private lemma weightedLogHarmonicDiscrepancy_succ_sub (N : ℕ) :
    weightedLogHarmonicDiscrepancy (N + 1) - weightedLogHarmonicDiscrepancy N =
      Real.log (N + 1 : ℕ) / (N + 1 : ℕ) -
        ((Real.log (N + 1 : ℕ)) ^ 2 - (Real.log N) ^ 2) / 2 := by
  rw [weightedLogHarmonicDiscrepancy_def, weightedLogHarmonicDiscrepancy_def,
    sum_Icc_succ_top (Nat.le_add_left 1 N)]
  ring

/-- The first Stieltjes constant
$\gamma_1 = \lim_{N \to \infty} \left(\sum_{b=1}^N \frac{\log b}{b} -
\frac{(\log N)^2}{2}\right)$. -/
noncomputable def firstStieltjesConstant : ℝ :=
  limUnder atTop weightedLogHarmonicDiscrepancy

/-- Explicit limit definition of `firstStieltjesConstant`. -/
theorem firstStieltjesConstant_def :
    firstStieltjesConstant = limUnder atTop weightedLogHarmonicDiscrepancy :=
  rfl

private lemma hasDerivAt_log_div {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.log x / x) ((1 - Real.log t) / t ^ 2) t := by
  have hd : HasDerivAt (fun x : ℝ ↦ Real.log x / x) ((t⁻¹ * t - Real.log t * 1) / t ^ 2) t :=
    (Real.hasDerivAt_log ht).div (hasDerivAt_id' t) ht
  exact hd.congr_deriv (by rw [inv_mul_cancel₀ ht, mul_one])

/-- On $[3, \infty)$, the function $t \mapsto \frac{\log t}{t}$ is strictly decreasing. -/
theorem strictAntiOn_log_div_Ici_three :
    StrictAntiOn (fun t : ℝ ↦ Real.log t / t) (Set.Ici 3) := by
  obtain ⟨hcont, hderiv⟩ := hasDerivAt_Ici_helpers (a := 3) (by norm_num) @hasDerivAt_log_div
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 3) hcont hderiv fun t ht ↦ ?_
  rw [interior_Ici] at ht
  have hlog3 : 1 < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hlogt : 1 < Real.log t := hlog3.trans (Real.log_lt_log (by norm_num) ht)
  exact div_neg_of_neg_of_pos (by linarith) (pow_pos (by linarith [Set.mem_Ioi.mp ht]) 2)

/-- On $[3, \infty)$, the function $t \mapsto \frac{\log t}{t}$ is antitone. -/
theorem antitoneOn_log_div_Ici_three :
    AntitoneOn (fun t : ℝ ↦ Real.log t / t) (Set.Ici 3) :=
  strictAntiOn_log_div_Ici_three.antitoneOn

private lemma sq_log_succ_sub_sq_log_sandwich {k : ℕ} (hk : 3 ≤ k) :
    Real.log (k + 1 : ℕ) / (k + 1 : ℕ) < ((Real.log (k + 1 : ℕ)) ^ 2 - (Real.log k) ^ 2) / 2 ∧
      ((Real.log (k + 1 : ℕ)) ^ 2 - (Real.log k) ^ 2) / 2 < Real.log k / (k : ℝ) := by
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope_of_pos @hasDerivAt_sq_log_div_two
    (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < k)
    (by exact_mod_cast Nat.lt_succ_self k : (k : ℝ) < (k + 1 : ℕ))
  have hsub : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
  rw [hsub, div_one, ← sub_div] at hslope
  rw [← hslope]
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hc3 : (3 : ℝ) ≤ c := hk3.trans hc.1.le
  have hk13 : (3 : ℝ) ≤ (k + 1 : ℕ) := hc3.trans hc.2.le
  exact ⟨strictAntiOn_log_div_Ici_three (Set.mem_Ici.mpr hc3) (Set.mem_Ici.mpr hk13) hc.2,
    strictAntiOn_log_div_Ici_three (Set.mem_Ici.mpr hk3) (Set.mem_Ici.mpr hc3) hc.1⟩

private lemma weightedLogHarmonicDiscrepancy_succ_sub_bounds {k : ℕ} (hk : 3 ≤ k) :
    Real.log (k + 1 : ℕ) / (k + 1 : ℕ) - Real.log k / (k : ℝ) <
      weightedLogHarmonicDiscrepancy (k + 1) - weightedLogHarmonicDiscrepancy k ∧
    weightedLogHarmonicDiscrepancy (k + 1) - weightedLogHarmonicDiscrepancy k < 0 := by
  obtain ⟨hlow, hhigh⟩ := sq_log_succ_sub_sq_log_sandwich hk
  rw [weightedLogHarmonicDiscrepancy_succ_sub]
  exact ⟨by linarith, by linarith⟩

/-- On $\{N \in \mathbb{N} : 3 \le N\}$, the weighted harmonic discrepancy sequence $u_N$ is
strictly decreasing. -/
theorem strictAntiOn_weightedLogHarmonicDiscrepancy :
    StrictAntiOn weightedLogHarmonicDiscrepancy (Set.Ici 3) := by
  intro m hm n _ hmn
  have hm3 : 3 ≤ m := Set.mem_Ici.mp hm
  have hd : ∀ k : ℕ, 3 ≤ k →
      weightedLogHarmonicDiscrepancy (k + 1) < weightedLogHarmonicDiscrepancy k := fun k hk ↦ by
    linarith [(weightedLogHarmonicDiscrepancy_succ_sub_bounds hk).2]
  have hstep : ∀ d : ℕ,
      weightedLogHarmonicDiscrepancy (m + (d + 1)) < weightedLogHarmonicDiscrepancy m := by
    intro d
    induction d with
    | zero => simpa only [Nat.zero_add] using hd m hm3
    | succ d ih =>
      rw [← Nat.add_assoc]
      exact (hd (m + (d + 1)) (by omega)).trans ih
  obtain ⟨d, rfl⟩ : ∃ d, n = m + (d + 1) := ⟨n - m - 1, by omega⟩
  exact hstep d

private lemma weightedLogHarmonicDiscrepancy_sub_bounds {N M : ℕ} (hN : 3 ≤ N) (hNM : N ≤ M) :
    weightedLogHarmonicDiscrepancy N - Real.log N / (N : ℝ) + Real.log M / (M : ℝ) ≤
      weightedLogHarmonicDiscrepancy M ∧
    weightedLogHarmonicDiscrepancy M ≤ weightedLogHarmonicDiscrepancy N := by
  obtain ⟨d, rfl⟩ : ∃ d, M = N + d := ⟨M - N, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    obtain ⟨ih_low, ih_high⟩ := ih (by omega)
    obtain ⟨hstep_low, hstep_high⟩ :=
      weightedLogHarmonicDiscrepancy_succ_sub_bounds (k := N + d) (by omega)
    exact ⟨by linarith, by linarith⟩

private lemma tendsto_log_natCast_div_atTop :
    Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hreal : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact hreal.comp tendsto_natCast_atTop_atTop

/-- The logarithm-weighted harmonic discrepancy sequence $u_N$ converges as $N \to \infty$ to the
first Stieltjes constant $\gamma_1$. -/
theorem tendsto_weightedLogHarmonicDiscrepancy :
    Tendsto weightedLogHarmonicDiscrepancy atTop (𝓝 firstStieltjesConstant) := by
  let v : ℕ → ℝ := fun k ↦ weightedLogHarmonicDiscrepancy (k + 3)
  have hv_anti : Antitone v := antitone_nat_of_succ_le fun k ↦
    (strictAntiOn_weightedLogHarmonicDiscrepancy
      (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)).le
  have hv_bdd : BddBelow (Set.range v) := by
    refine ⟨weightedLogHarmonicDiscrepancy 3 - Real.log (3 : ℝ) / 3, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hlow := (weightedLogHarmonicDiscrepancy_sub_bounds (N := 3) (M := k + 3)
      le_rfl (by omega)).1
    have hpos : 0 ≤ Real.log ((k + 3 : ℕ) : ℝ) / ((k + 3 : ℕ) : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 3))) (by positivity)
    dsimp only [v]
    linarith
  have hv_tendsto : Tendsto v atTop (𝓝 (⨅ k, v k)) := tendsto_atTop_ciInf hv_anti hv_bdd
  have hu_tendsto : Tendsto weightedLogHarmonicDiscrepancy atTop (𝓝 (⨅ k, v k)) :=
    (tendsto_add_atTop_iff_nat 3).mp hv_tendsto
  rwa [firstStieltjesConstant_def, hu_tendsto.limUnder_eq]

/-- For every natural number $N \ge 3$, the first Stieltjes constant satisfies
$\gamma_1 \le u_N$. -/
theorem firstStieltjesConstant_le_weightedLogHarmonicDiscrepancy {N : ℕ} (hN : 3 ≤ N) :
    firstStieltjesConstant ≤ weightedLogHarmonicDiscrepancy N := by
  refine le_of_tendsto tendsto_weightedLogHarmonicDiscrepancy ?_
  filter_upwards [eventually_ge_atTop N] with M hNM
  exact (weightedLogHarmonicDiscrepancy_sub_bounds hN hNM).2

/-- For every natural number $N \ge 3$, $0 \le u_N - \gamma_1$. -/
theorem sub_firstStieltjesConstant_nonneg {N : ℕ} (hN : 3 ≤ N) :
    0 ≤ weightedLogHarmonicDiscrepancy N - firstStieltjesConstant :=
  sub_nonneg.mpr (firstStieltjesConstant_le_weightedLogHarmonicDiscrepancy hN)

/-- For every natural number $N \ge 3$, $u_N - \gamma_1 \le \frac{\log N}{N}$. -/
theorem weightedLogHarmonicDiscrepancy_sub_firstStieltjesConstant_le {N : ℕ} (hN : 3 ≤ N) :
    weightedLogHarmonicDiscrepancy N - firstStieltjesConstant ≤ Real.log N / (N : ℝ) := by
  have htend : Tendsto (fun M : ℕ ↦
      weightedLogHarmonicDiscrepancy N - Real.log N / (N : ℝ) + Real.log M / (M : ℝ))
      atTop (𝓝 (weightedLogHarmonicDiscrepancy N - Real.log N / (N : ℝ) + 0)) :=
    tendsto_const_nhds.add tendsto_log_natCast_div_atTop
  rw [add_zero] at htend
  have hlower : weightedLogHarmonicDiscrepancy N - Real.log N / (N : ℝ) ≤
      firstStieltjesConstant := by
    refine le_of_tendsto_of_tendsto htend tendsto_weightedLogHarmonicDiscrepancy ?_
    filter_upwards [eventually_ge_atTop N] with M hNM
    exact (weightedLogHarmonicDiscrepancy_sub_bounds hN hNM).1
  linarith

/-- Explicit Stieltjes tail bound: for every natural number $N \ge 3$,
$\left|u_N - \gamma_1\right| \le \frac{\log N}{N}$. -/
theorem abs_weightedLogHarmonicDiscrepancy_sub_firstStieltjesConstant_le {N : ℕ} (hN : 3 ≤ N) :
    |weightedLogHarmonicDiscrepancy N - firstStieltjesConstant| ≤ Real.log N / (N : ℝ) := by
  have hnn := sub_firstStieltjesConstant_nonneg hN
  have hle := weightedLogHarmonicDiscrepancy_sub_firstStieltjesConstant_le hN
  have hlog_nn : 0 ≤ Real.log (N : ℝ) / (N : ℝ) := hnn.trans hle
  rw [abs_le]
  exact ⟨by linarith, hle⟩

/-- Asymptotic Stieltjes expansion in logarithmic-square form:
$\left(\sum_{b=1}^N \frac{\log b}{b}\right) - \frac{(\log N)^2}{2} - \gamma_1 =
O\left(\frac{\log N}{N}\right)$ as $N \to \infty$. -/
theorem isBigO_sum_Icc_log_div_sub_sq_log_div_two_sub_firstStieltjesConstant :
    (fun N : ℕ ↦ (∑ b ∈ Icc 1 N, Real.log b / (b : ℝ)) - (Real.log N) ^ 2 / 2 -
      firstStieltjesConstant) =O[atTop]
      (fun N : ℕ ↦ Real.log N / (N : ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 3] with N hN
  have hnn : 0 ≤ Real.log (N : ℝ) / (N : ℝ) :=
    (sub_firstStieltjesConstant_nonneg hN).trans
      (weightedLogHarmonicDiscrepancy_sub_firstStieltjesConstant_le hN)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, one_mul,
    ← weightedLogHarmonicDiscrepancy_def]
  exact abs_weightedLogHarmonicDiscrepancy_sub_firstStieltjesConstant_le hN

/-- Asymptotic Stieltjes expansion in integral comparison form:
$\left(\sum_{b=1}^N \frac{\log b}{b}\right) - \int_1^N \frac{\log t}{t}\,\mathrm{d}t - \gamma_1 =
O\left(\frac{\log N}{N}\right)$ as $N \to \infty$. -/
theorem isBigO_sum_Icc_log_div_sub_integral_sub_firstStieltjesConstant :
    (fun N : ℕ ↦ (∑ b ∈ Icc 1 N, Real.log b / (b : ℝ)) -
      (∫ t in (1 : ℝ)..(N : ℝ), Real.log t / t) - firstStieltjesConstant) =O[atTop]
      (fun N : ℕ ↦ Real.log N / (N : ℝ)) := by
  refine isBigO_sum_Icc_log_div_sub_sq_log_div_two_sub_firstStieltjesConstant.congr' ?_
    EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [integral_log_div_natCast_eq_sq_log_div_two hN]

/-- Uniform bound on the weighted harmonic discrepancy: for every natural number $N \ge 1$,
$\left|u_N\right| \le 1$. -/
theorem abs_weightedLogHarmonicDiscrepancy_le_one {N : ℕ} (hN : 1 ≤ N) :
    |weightedLogHarmonicDiscrepancy N| ≤ 1 := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · simp
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN2) with rfl | hN3
    · rw [weightedLogHarmonicDiscrepancy_def, abs_le]
      simp only [Nat.reduceLeDiff, sum_Icc_succ_top, Icc_self, sum_singleton, Nat.cast_one,
        Real.log_one, zero_div, zero_add]
      norm_num
      exact ⟨by nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9],
        by nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]⟩
    · have hge : 3 ≤ N := Nat.succ_le_of_lt hN3
      have hu3_eq : weightedLogHarmonicDiscrepancy 3 =
          Real.log 2 / 2 + Real.log 3 / 3 - (Real.log 3) ^ 2 / 2 := by
        rw [weightedLogHarmonicDiscrepancy_def]
        simp only [Nat.reduceLeDiff, sum_Icc_succ_top, Icc_self, sum_singleton, Nat.cast_one,
          Real.log_one, zero_div, zero_add, Nat.cast_ofNat]
        norm_num
      have hhigh : weightedLogHarmonicDiscrepancy N ≤ weightedLogHarmonicDiscrepancy 3 :=
        (weightedLogHarmonicDiscrepancy_sub_bounds le_rfl hge).2
      have hlow : weightedLogHarmonicDiscrepancy 3 - Real.log (3 : ℝ) / 3 ≤
          weightedLogHarmonicDiscrepancy N := by
        have h1 := (weightedLogHarmonicDiscrepancy_sub_bounds le_rfl hge).1
        have hnn : 0 ≤ Real.log (N : ℝ) / (N : ℝ) :=
          div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hN)) (by positivity)
        linarith
      rw [abs_le]
      exact ⟨by nlinarith [hu3_eq, Real.log_two_gt_d9, Real.log_two_lt_d9,
          Real.log_three_gt_d9, Real.log_three_lt_d9],
        by nlinarith [hu3_eq, Real.log_two_gt_d9, Real.log_two_lt_d9,
          Real.log_three_gt_d9, Real.log_three_lt_d9]⟩

/-- Asymptotic $O(1)$ comparison for the logarithm-weighted harmonic sum:
$\left(\sum_{b=1}^N \frac{\log b}{b}\right) - \frac{(\log N)^2}{2} = O(1)$ as $N \to \infty$. -/
theorem isBigO_sum_Icc_log_div_sub_sq_log_div_two :
    (fun N : ℕ ↦ (∑ b ∈ Icc 1 N, Real.log b / (b : ℝ)) - (Real.log N) ^ 2 / 2) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.norm_eq_abs, norm_one, mul_one, ← weightedLogHarmonicDiscrepancy_def]
  exact abs_weightedLogHarmonicDiscrepancy_le_one hN

/-! ### Strict Negativity of the First Stieltjes Constant -/

private lemma hasDerivAt_one_sub_log_div_sq {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (1 - Real.log x) / x ^ 2) ((2 * Real.log t - 3) / t ^ 3) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - Real.log x) (0 - t⁻¹) t :=
    (hasDerivAt_const t 1).sub (Real.hasDerivAt_log ht)
  have hd : HasDerivAt (fun x : ℝ ↦ (1 - Real.log x) / x ^ 2)
      (((0 - t⁻¹) * t ^ 2 - (1 - Real.log t) * (2 * t ^ (2 - 1))) / (t ^ 2) ^ 2) t :=
    h1.div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht)
  exact hd.congr_deriv (by field_simp [ht]; ring)

private lemma strictMonoOn_one_sub_log_div_sq_Ici_five :
    StrictMonoOn (fun t : ℝ ↦ (1 - Real.log t) / t ^ 2) (Set.Ici 5) := by
  obtain ⟨hcont, hderiv⟩ :=
    hasDerivAt_Ici_helpers (a := 5) (by norm_num) @hasDerivAt_one_sub_log_div_sq
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 5) hcont hderiv fun t ht ↦ ?_
  rw [interior_Ici] at ht
  have h5 := Real.log_five_near_10
  rw [abs_le] at h5
  have hlog5 : (3 : ℝ) / 2 < Real.log 5 := by linarith
  have hlogt : (3 : ℝ) / 2 < Real.log t := hlog5.trans (Real.log_lt_log (by norm_num) ht)
  exact div_pos (by linarith) (pow_pos (by linarith [Set.mem_Ioi.mp ht]) 3)

private lemma tangent_le_log_div_Icc {k : ℕ} (hk : 5 ≤ k) {t : ℝ}
    (ht : t ∈ Set.Icc (k : ℝ) (k + 1 : ℕ)) :
    Real.log (k + 1 : ℕ) / (k + 1 : ℕ) -
      ((1 - Real.log (k + 1 : ℕ)) / ((k + 1 : ℕ) : ℝ) ^ 2) * (((k + 1 : ℕ) : ℝ) - t) ≤
      Real.log t / t := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · simp
  · have ht_pos : 0 < t := lt_of_lt_of_le (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < k) ht.1
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope_of_pos @hasDerivAt_log_div ht_pos hlt
    have hk5 : (5 : ℝ) ≤ k := by exact_mod_cast hk
    have hc5 : c ∈ Set.Ici (5 : ℝ) := Set.mem_Ici.mpr (hk5.trans (ht.1.trans hc.1.le))
    have hk15 : ((k + 1 : ℕ) : ℝ) ∈ Set.Ici (5 : ℝ) :=
      Set.mem_Ici.mpr (hk5.trans (ht.1.trans hlt.le))
    have hlt_deriv : (1 - Real.log c) / c ^ 2 <
        (1 - Real.log (k + 1 : ℕ)) / ((k + 1 : ℕ) : ℝ) ^ 2 :=
      strictMonoOn_one_sub_log_div_sq_Ici_five hc5 hk15 hc.2
    rw [hslope, div_lt_iff₀ (sub_pos.mpr hlt)] at hlt_deriv
    linarith

private lemma weightedLogHarmonicDiscrepancy_succ_sub_le_half_diff {k : ℕ} (hk : 5 ≤ k) :
    weightedLogHarmonicDiscrepancy (k + 1) - weightedLogHarmonicDiscrepancy k ≤
      (Real.log (k + 2 : ℕ) / (k + 2 : ℕ) - Real.log (k + 1 : ℕ) / (k + 1 : ℕ)) / 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_le : (k : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_succ k
  let slope1 : ℝ := (1 - Real.log (k + 1 : ℕ)) / ((k + 1 : ℕ) : ℝ) ^ 2
  have hint_tan : IntervalIntegrable
      (fun t : ℝ ↦ Real.log (k + 1 : ℕ) / (k + 1 : ℕ) - slope1 * (((k + 1 : ℕ) : ℝ) - t))
      volume (k : ℝ) (k + 1 : ℕ) :=
    (continuous_const.sub
      (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _
  have hint_f : IntervalIntegrable (fun t : ℝ ↦ Real.log t / t) volume (k : ℝ) (k + 1 : ℕ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hk_le]
    intro t ht
    have ht0 : t ≠ 0 := (hk_pos.trans_le ht.1).ne'
    exact (Real.continuousAt_log ht0).continuousWithinAt.div continuousWithinAt_id ht0
  have hmono_int : (∫ t in (k : ℝ)..(k + 1 : ℕ),
      (Real.log (k + 1 : ℕ) / (k + 1 : ℕ) - slope1 * (((k + 1 : ℕ) : ℝ) - t))) ≤
      ∫ t in (k : ℝ)..(k + 1 : ℕ), Real.log t / t :=
    intervalIntegral.integral_mono_on hk_le hint_tan hint_f fun t ht ↦ tangent_le_log_div_Icc hk ht
  have htan_eval : (∫ t in (k : ℝ)..(k + 1 : ℕ),
      (Real.log (k + 1 : ℕ) / (k + 1 : ℕ) - slope1 * (((k + 1 : ℕ) : ℝ) - t))) =
      Real.log (k + 1 : ℕ) / (k + 1 : ℕ) - slope1 / 2 := by
    have hd : ∀ t ∈ Set.uIcc (k : ℝ) (k + 1 : ℕ),
        HasDerivAt (fun x : ℝ ↦ Real.log (k + 1 : ℕ) / (k + 1 : ℕ) * x +
          slope1 * (((k + 1 : ℕ) : ℝ) - x) ^ 2 / 2)
          (Real.log (k + 1 : ℕ) / (k + 1 : ℕ) - slope1 * (((k + 1 : ℕ) : ℝ) - t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.log (k + 1 : ℕ) / (k + 1 : ℕ) * x)
          (Real.log (k + 1 : ℕ) / (k + 1 : ℕ) * 1) t := (hasDerivAt_id' t).const_mul _
      have h2 : HasDerivAt (fun x : ℝ ↦ ((k + 1 : ℕ) : ℝ) - x) (0 - 1) t :=
        (hasDerivAt_const t ((k + 1 : ℕ) : ℝ)).sub (hasDerivAt_id' t)
      have h3 : HasDerivAt (fun x : ℝ ↦ slope1 * (((k + 1 : ℕ) : ℝ) - x) ^ 2 / 2)
          (slope1 * (2 * (((k + 1 : ℕ) : ℝ) - t) ^ (2 - 1) * (0 - 1)) / 2) t :=
        ((h2.pow 2).const_mul slope1).div_const 2
      exact (h1.add h3).congr_deriv (by norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_tan]
    push_cast
    ring
  have hf_eval : (∫ t in (k : ℝ)..(k + 1 : ℕ), Real.log t / t) =
      ((Real.log (k + 1 : ℕ)) ^ 2 - (Real.log k) ^ 2) / 2 := by
    have hd : ∀ t ∈ Set.uIcc (k : ℝ) (k + 1 : ℕ),
        HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ 2 / 2) (Real.log t / t) t := by
      intro t ht
      rw [Set.uIcc_of_le hk_le] at ht
      exact hasDerivAt_sq_log_div_two (hk_pos.trans_le ht.1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_f, sub_div]
  have hslope_le : slope1 ≤ Real.log (k + 2 : ℕ) / (k + 2 : ℕ) -
      Real.log (k + 1 : ℕ) / (k + 1 : ℕ) := by
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope_of_pos @hasDerivAt_log_div
      (by positivity : (0 : ℝ) < (k + 1 : ℕ))
      (by exact_mod_cast Nat.lt_succ_self (k + 1) : ((k + 1 : ℕ) : ℝ) < (k + 2 : ℕ))
    have hk15 : (5 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast (by omega : 5 ≤ k + 1)
    have hc5 : (5 : ℝ) ≤ c := hk15.trans hc.1.le
    have hlt_d : slope1 < (1 - Real.log c) / c ^ 2 :=
      strictMonoOn_one_sub_log_div_sq_Ici_five (Set.mem_Ici.mpr hk15) (Set.mem_Ici.mpr hc5) hc.1
    have hsub : ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
    rw [hsub, div_one] at hslope
    linarith
  rw [htan_eval, hf_eval] at hmono_int
  rw [weightedLogHarmonicDiscrepancy_succ_sub]
  linarith

/-- The first Stieltjes constant is strictly negative: $\gamma_1 < 0$. -/
theorem firstStieltjesConstant_neg : firstStieltjesConstant < 0 := by
  have htele : ∀ d : ℕ, weightedLogHarmonicDiscrepancy (5 + d) ≤
      weightedLogHarmonicDiscrepancy 5 - Real.log (6 : ℝ) / 12 +
        Real.log ((5 + d + 1 : ℕ) : ℝ) / (2 * ((5 + d + 1 : ℕ) : ℝ)) := by
    intro d
    induction d with
    | zero =>
      have h6 : ((5 + 0 + 1 : ℕ) : ℝ) = 6 := by norm_num
      rw [Nat.add_zero, h6]
      linarith
    | succ d ih =>
      rw [← Nat.add_assoc]
      have hstep := weightedLogHarmonicDiscrepancy_succ_sub_le_half_diff (k := 5 + d) (by omega)
      have h1 : Real.log ((5 + d + 1 : ℕ) : ℝ) / (2 * ((5 + d + 1 : ℕ) : ℝ)) +
          (Real.log ((5 + d + 2 : ℕ) : ℝ) / ((5 + d + 2 : ℕ) : ℝ) -
            Real.log ((5 + d + 1 : ℕ) : ℝ) / ((5 + d + 1 : ℕ) : ℝ)) / 2 =
          Real.log ((5 + d + 2 : ℕ) : ℝ) / (2 * ((5 + d + 2 : ℕ) : ℝ)) := by ring
      linarith
  have hlim_le : firstStieltjesConstant ≤
      weightedLogHarmonicDiscrepancy 5 - Real.log (6 : ℝ) / 12 := by
    have hlhs : Tendsto (fun d : ℕ ↦ weightedLogHarmonicDiscrepancy (5 + d))
        atTop (𝓝 firstStieltjesConstant) := by
      simpa only [Nat.add_comm 5] using
        (tendsto_add_atTop_iff_nat 5).mpr tendsto_weightedLogHarmonicDiscrepancy
    have hrhs : Tendsto (fun d : ℕ ↦
        weightedLogHarmonicDiscrepancy 5 - Real.log (6 : ℝ) / 12 +
          (1 / 2 : ℝ) * (Real.log ((d + 6 : ℕ) : ℝ) / ((d + 6 : ℕ) : ℝ)))
        atTop (𝓝 (weightedLogHarmonicDiscrepancy 5 - Real.log (6 : ℝ) / 12 +
          (1 / 2 : ℝ) * 0)) := by
      refine tendsto_const_nhds.add (Tendsto.const_mul (1 / 2) ?_)
      exact (tendsto_add_atTop_iff_nat 6).mpr tendsto_log_natCast_div_atTop
    rw [mul_zero, add_zero] at hrhs
    refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun d ↦ ?_)
    have hd_eq : 5 + d + 1 = d + 6 := by omega
    have hdiv : Real.log ((d + 6 : ℕ) : ℝ) / (2 * ((d + 6 : ℕ) : ℝ)) =
        (1 / 2 : ℝ) * (Real.log ((d + 6 : ℕ) : ℝ) / ((d + 6 : ℕ) : ℝ)) := by ring
    simpa only [hd_eq, hdiv] using htele d
  have hu5_lt_u4 : weightedLogHarmonicDiscrepancy 5 < weightedLogHarmonicDiscrepancy 4 :=
    strictAntiOn_weightedLogHarmonicDiscrepancy
      (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
  have hu4_neg : weightedLogHarmonicDiscrepancy 4 - Real.log (6 : ℝ) / 12 < 0 := by
    have hu4_eq : weightedLogHarmonicDiscrepancy 4 =
        Real.log 2 / 2 + Real.log 3 / 3 + Real.log 4 / 4 - (Real.log 4) ^ 2 / 2 := by
      rw [weightedLogHarmonicDiscrepancy_def]
      simp only [Nat.reduceLeDiff, sum_Icc_succ_top, Icc_self, sum_singleton, Nat.cast_one,
        Real.log_one, zero_div, zero_add, Nat.cast_ofNat]
      norm_num
    have hlog6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    rw [hu4_eq, hlog6, Real.log_four_eq]
    nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_lt_d9]
  linarith

/-- The first Stieltjes constant is nonzero: $\gamma_1 \ne 0$. -/
theorem firstStieltjesConstant_ne_zero : firstStieltjesConstant ≠ 0 :=
  firstStieltjesConstant_neg.ne

private lemma not_isBigO_of_tendsto_ne_zero {f g : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hf : Tendsto f atTop (𝓝 c)) (hg : Tendsto g atTop (𝓝 0)) :
    ¬ (f =O[atTop] g) := fun hO ↦
  hc (tendsto_nhds_unique hf (hO.trans_tendsto hg))

/-- Without subtracting $\gamma_1$, the discrepancy between $\sum_{b=1}^N \frac{\log b}{b}$ and
$\frac{(\log N)^2}{2}$ is not $O(\log N / N)$ as $N \to \infty$. -/
theorem not_isBigO_sum_Icc_log_div_sub_sq_log_div_two :
    ¬ ((fun N : ℕ ↦ (∑ b ∈ Icc 1 N, Real.log b / (b : ℝ)) - (Real.log N) ^ 2 / 2) =O[atTop]
      (fun N : ℕ ↦ Real.log N / (N : ℝ))) :=
  not_isBigO_of_tendsto_ne_zero firstStieltjesConstant_ne_zero
    tendsto_weightedLogHarmonicDiscrepancy tendsto_log_natCast_div_atTop

/-- Without subtracting $\gamma_1$, the discrepancy between $\sum_{b=1}^N \frac{\log b}{b}$ and
$\int_1^N \frac{\log t}{t}\,\mathrm{d}t$ is not $O(\log N / N)$ as $N \to \infty$. -/
theorem not_isBigO_sum_Icc_log_div_sub_integral :
    ¬ ((fun N : ℕ ↦ (∑ b ∈ Icc 1 N, Real.log b / (b : ℝ)) -
      ∫ t in (1 : ℝ)..(N : ℝ), Real.log t / t) =O[atTop]
      (fun N : ℕ ↦ Real.log N / (N : ℝ))) := by
  have htend : Tendsto (fun N : ℕ ↦ (∑ b ∈ Icc 1 N, Real.log b / (b : ℝ)) -
      ∫ t in (1 : ℝ)..(N : ℝ), Real.log t / t) atTop (𝓝 firstStieltjesConstant) := by
    refine tendsto_weightedLogHarmonicDiscrepancy.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact weightedLogHarmonicDiscrepancy_eq_sub_integral hN
  exact not_isBigO_of_tendsto_ne_zero firstStieltjesConstant_ne_zero htend
    tendsto_log_natCast_div_atTop

/-! ### Quadratic Reciprocal and Logarithmic-Moment Bounds -/

/-- For every natural number $N \in \mathbb{N}$, the quadratic reciprocal partial sum satisfies
$\sum_{r=1}^N \frac{1}{r^2} \le 2$. -/
theorem sum_Icc_one_div_sq_le_two (N : ℕ) :
    ∑ r ∈ Icc 1 N, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 2 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have hstrong : ∀ M : ℕ, 1 ≤ M →
        ∑ r ∈ Icc 1 M, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 2 - 1 / (M : ℝ) := by
      intro M hM
      induction hM with
      | refl => norm_num
      | @step m hm ih =>
        rw [sum_Icc_succ_top (Nat.le_add_right_of_le hm)]
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
        have htele : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤
            1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          have hdiff : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) =
              1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
            field_simp [hm_pos.ne', hm1_pos.ne']
            push_cast
            ring
          rw [hdiff]
          exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
        linarith
    have h1 := hstrong N (Nat.pos_of_ne_zero hN0)
    have hpos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith

/-- Uniform $O(1)$ asymptotic bound for the quadratic reciprocal partial sums:
$\sum_{r=1}^N \frac{1}{r^2} = O(1)$ as $N \to \infty$. -/
theorem isBigO_sum_Icc_one_div_sq :
    (fun N : ℕ ↦ ∑ r ∈ Icc 1 N, (1 : ℝ) / (r : ℝ) ^ 2) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound 2 (Eventually.of_forall fun N ↦ ?_)
  have hnn : 0 ≤ ∑ r ∈ Icc 1 N, (1 : ℝ) / (r : ℝ) ^ 2 := sum_nonneg fun r _ ↦ by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, norm_one, mul_one]
  exact sum_Icc_one_div_sq_le_two N

/-- For every exponent $k \in \mathbb{N}$, the shifted logarithmic-moment quadratic reciprocal
series $\sum_{r=0}^\infty \frac{(\log(r + 1))^k}{(r + 1)^2}$ is summable. -/
theorem summable_log_pow_div_sq (k : ℕ) :
    Summable (fun r : ℕ ↦ (Real.log ((r + 1 : ℕ) : ℝ)) ^ k / ((r + 1 : ℕ) : ℝ) ^ 2) := by
  have hlittle : (fun x : ℝ ↦ (Real.log x) ^ (k : ℝ)) =o[atTop]
      (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) :=
    isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num)
  have hev_real : ∀ᶠ x : ℝ in atTop, ‖(Real.log x) ^ k‖ ≤ ‖x ^ (1 / 2 : ℝ)‖ := by
    filter_upwards [hlittle.bound zero_lt_one] with _ hx
    simpa only [one_mul, Real.rpow_natCast] using hx
  have hev_shift : ∀ᶠ r : ℕ in atTop,
      ‖(Real.log ((r + 1 : ℕ) : ℝ)) ^ k‖ ≤ ‖((r + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)‖ :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).eventually hev_real
  have hev_nat : ∀ᶠ r : ℕ in atTop,
      ‖(Real.log ((r + 1 : ℕ) : ℝ)) ^ k / ((r + 1 : ℕ) : ℝ) ^ 2‖ ≤
        ((r + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    filter_upwards [hev_shift] with r hlog
    have hr1 : (1 : ℝ) ≤ (r + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 r
    have hr_pos : (0 : ℝ) < (r + 1 : ℕ) := zero_lt_one.trans_le hr1
    have hlog_nn : 0 ≤ Real.log ((r + 1 : ℕ) : ℝ) := Real.log_nonneg hr1
    rw [Real.norm_of_nonneg (pow_nonneg hlog_nn k),
      Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _)] at hlog
    rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hlog_nn k) (sq_nonneg _))]
    calc (Real.log ((r + 1 : ℕ) : ℝ)) ^ k / ((r + 1 : ℕ) : ℝ) ^ 2
      _ ≤ ((r + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 := by gcongr
      _ = ((r + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast ((r + 1 : ℕ) : ℝ) 2, ← Real.rpow_sub hr_pos]
        norm_num
  have hsum : Summable (fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1))
  exact Summable.of_norm_bounded_eventually_nat hsum hev_nat

/-- The shifted logarithmic quadratic reciprocal series
$\sum_{r=0}^\infty \frac{\log(r + 1)}{(r + 1)^2}$ is summable. -/
theorem summable_log_div_sq :
    Summable (fun r : ℕ ↦ Real.log ((r + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2) := by
  simpa only [pow_one] using summable_log_pow_div_sq 1

/-- For every $k, N \in \mathbb{N}$, the partial sum $\sum_{r=1}^N \frac{(\log r)^k}{r^2}$ is
bounded above by the convergent infinite series
$\sum_{r=0}^\infty \frac{(\log(r + 1))^k}{(r + 1)^2}$. -/
theorem sum_Icc_log_pow_div_sq_le_tsum (k N : ℕ) :
    ∑ r ∈ Icc 1 N, (Real.log (r : ℝ)) ^ k / (r : ℝ) ^ 2 ≤
      ∑' r : ℕ, (Real.log ((r + 1 : ℕ) : ℝ)) ^ k / ((r + 1 : ℕ) : ℝ) ^ 2 := by
  have hreindex : ∀ M : ℕ, ∑ r ∈ Icc 1 M, (Real.log (r : ℝ)) ^ k / (r : ℝ) ^ 2 =
      ∑ r ∈ range M, (Real.log ((r + 1 : ℕ) : ℝ)) ^ k / ((r + 1 : ℕ) : ℝ) ^ 2 := by
    intro M
    induction M with
    | zero => simp
    | succ m ih => rw [sum_Icc_succ_top (Nat.le_add_left 1 m), sum_range_succ, ih]
  rw [hreindex N]
  exact (summable_log_pow_div_sq k).sum_le_tsum (range N) fun r _ ↦
    div_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 r)) k)
      (sq_nonneg _)

/-- For every $k \in \mathbb{N}$, the logarithmic-moment quadratic reciprocal partial sums satisfy
$\sum_{r=1}^N \frac{(\log r)^k}{r^2} = O(1)$ as $N \to \infty$. -/
theorem isBigO_sum_Icc_log_pow_div_sq (k : ℕ) :
    (fun N : ℕ ↦ ∑ r ∈ Icc 1 N, (Real.log (r : ℝ)) ^ k / (r : ℝ) ^ 2) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound
    (∑' r : ℕ, (Real.log ((r + 1 : ℕ) : ℝ)) ^ k / ((r + 1 : ℕ) : ℝ) ^ 2)
    (Eventually.of_forall fun N ↦ ?_)
  have hnn : 0 ≤ ∑ r ∈ Icc 1 N, (Real.log (r : ℝ)) ^ k / (r : ℝ) ^ 2 :=
    sum_nonneg fun r hr ↦ div_nonneg
      (pow_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (mem_Icc.mp hr).1)) k) (sq_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, norm_one, mul_one]
  exact sum_Icc_log_pow_div_sq_le_tsum k N

private lemma hasDerivAt_neg_log_add_one_div {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ -(Real.log x + 1) / x) (Real.log t / t ^ 2) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -(Real.log x + 1)) (-(t⁻¹ + 0)) t :=
    ((Real.hasDerivAt_log ht).add (hasDerivAt_const t 1)).neg
  have hd : HasDerivAt (fun x : ℝ ↦ -(Real.log x + 1) / x)
      ((-(t⁻¹ + 0) * t - -(Real.log t + 1) * 1) / t ^ 2) t :=
    h1.div (hasDerivAt_id' t) ht
  exact hd.congr_deriv (by field_simp [ht]; ring)

private lemma hasDerivAt_log_div_sq {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.log x / x ^ 2) ((1 - 2 * Real.log t) / t ^ 3) t := by
  have hd : HasDerivAt (fun x : ℝ ↦ Real.log x / x ^ 2)
      ((t⁻¹ * t ^ 2 - Real.log t * (2 * t ^ (2 - 1))) / (t ^ 2) ^ 2) t :=
    (Real.hasDerivAt_log ht).div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht)
  exact hd.congr_deriv (by field_simp [ht]; ring)

private lemma strictAntiOn_log_div_sq_Ici_two :
    StrictAntiOn (fun t : ℝ ↦ Real.log t / t ^ 2) (Set.Ici 2) := by
  obtain ⟨hcont, hderiv⟩ :=
    hasDerivAt_Ici_helpers (a := 2) (by norm_num) @hasDerivAt_log_div_sq
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 2) hcont hderiv fun t ht ↦ ?_
  rw [interior_Ici] at ht
  have hlogt : Real.log 2 < Real.log t := Real.log_lt_log (by norm_num) ht
  exact div_neg_of_neg_of_pos (by linarith [Real.log_two_gt_d9])
    (pow_pos (by linarith [Set.mem_Ioi.mp ht]) 3)

private lemma log_succ_div_sq_le_sub {k : ℕ} (hk : 2 ≤ k) :
    Real.log (k + 1 : ℕ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤
      (Real.log k + 1) / (k : ℝ) - (Real.log (k + 1 : ℕ) + 1) / (k + 1 : ℕ) := by
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope_of_pos @hasDerivAt_neg_log_add_one_div
    (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < k)
    (by exact_mod_cast Nat.lt_succ_self k : (k : ℝ) < (k + 1 : ℕ))
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hc2 : (2 : ℝ) ≤ c := hk2.trans hc.1.le
  have hk12 : (2 : ℝ) ≤ (k + 1 : ℕ) := hc2.trans hc.2.le
  have hanti : Real.log (k + 1 : ℕ) / ((k + 1 : ℕ) : ℝ) ^ 2 < Real.log c / c ^ 2 :=
    strictAntiOn_log_div_sq_Ici_two (Set.mem_Ici.mpr hc2) (Set.mem_Ici.mpr hk12) hc.2
  have hsub : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
  rw [hsub, div_one] at hslope
  have heq : -(Real.log (k + 1 : ℕ) + 1) / (k + 1 : ℕ) - -(Real.log k + 1) / (k : ℝ) =
      (Real.log k + 1) / (k : ℝ) - (Real.log (k + 1 : ℕ) + 1) / (k + 1 : ℕ) := by ring
  linarith

/-- Explicit uniform constant bound: for every natural number $N \in \mathbb{N}$,
$\sum_{r=1}^N \frac{\log r}{r^2} \le 1$. -/
theorem sum_Icc_log_div_sq_le_one (N : ℕ) :
    ∑ r ∈ Icc 1 N, Real.log (r : ℝ) / (r : ℝ) ^ 2 ≤ 1 := by
  rcases lt_or_ge N 3 with hlt | hge
  · interval_cases N
    · simp
    · simp
    · simp only [Nat.reduceLeDiff, sum_Icc_succ_top, Icc_self, sum_singleton, Nat.cast_one,
        Real.log_one, zero_div, zero_add]
      norm_num
      linarith [Real.log_two_lt_d9]
  · have htele : ∀ d : ℕ, ∑ r ∈ Icc 1 (3 + d), Real.log (r : ℝ) / (r : ℝ) ^ 2 ≤
        Real.log 2 / 4 + Real.log 3 / 9 + (Real.log 3 + 1) / 3 -
          (Real.log ((3 + d : ℕ) : ℝ) + 1) / ((3 + d : ℕ) : ℝ) := by
      intro d
      induction d with
      | zero =>
        rw [Nat.add_zero]
        simp only [Nat.reduceLeDiff, sum_Icc_succ_top, Icc_self, sum_singleton, Nat.cast_one,
          Real.log_one, zero_div, zero_add, Nat.cast_ofNat, Nat.reduceAdd]
        norm_num
      | succ d ih =>
        rw [← Nat.add_assoc, sum_Icc_succ_top (by omega)]
        have hstep := log_succ_div_sq_le_sub (k := 3 + d) (by omega)
        linarith
    obtain ⟨d, rfl⟩ : ∃ d, N = 3 + d := ⟨N - 3, by omega⟩
    have hd := htele d
    have h1le : (1 : ℝ) ≤ ((3 + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 3 + d)
    have hnn : 0 ≤ (Real.log ((3 + d : ℕ) : ℝ) + 1) / ((3 + d : ℕ) : ℝ) :=
      div_nonneg (by linarith [Real.log_nonneg h1le]) (by positivity)
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]

/-- Uniform $O(1)$ asymptotic bound for the logarithm-weighted quadratic reciprocal partial sums:
$\sum_{r=1}^N \frac{\log r}{r^2} = O(1)$ as $N \to \infty$. -/
theorem isBigO_sum_Icc_log_div_sq :
    (fun N : ℕ ↦ ∑ r ∈ Icc 1 N, Real.log (r : ℝ) / (r : ℝ) ^ 2) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  simpa only [pow_one] using isBigO_sum_Icc_log_pow_div_sq 1

end Real
