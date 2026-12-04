module

public import PaperLib.Probability.LevyProcess.BallotSpitzer
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Truncated Moment Scale, Self-Normalized Partial-Sum Maxima, and Cauchy–Schwarz Deletion

Self-contained analytical and combinatorial infrastructure for self-normalized sums and maxima
of partial sums:

1. **Truncated third-moment kernel** `ProbabilityTheory.selfNormTruncKernel`
   ($F(z) = z^2 \min(|z|, 1)$), its monotonicity, $L^p$ domination ($F(z) \le |z|^p$ for
   $2 \le p \le 3$), and two-sided positive scaling inequalities.
2. **Self-normalized partial-sum statistics** `ProbabilityTheory.selfNormSqSum` ($V_n^2$),
   `ProbabilityTheory.selfNormScale` ($V_n$), `ProbabilityTheory.walkPrefixMax`
   ($M_n = \max_{1 \le k \le n} S_k^X$), and the Lyapunov ratio
   `ProbabilityTheory.lyapunovRatio` ($\beta_{n,p}$).
3. **Truncated-moment error scale** `ProbabilityTheory.selfNormTruncScale` ($R_n(x)$): exact
   truncated second- and third-moment decomposition, continuity, strict monotonicity on
   $[0, \infty)$, Lyapunov upper bound, quadratic asymptotics $R_n(x) / (1 + x)^2 \to 1$,
   local comparison across $|t - x| \le (1 + x)^{-1}$, sample-size lower bound under small
   error budget, and $\sqrt{n} R_n(0)$ convergence under finite third moment.
4. **Deterministic Cauchy–Schwarz deletion lemma** for finite-horizon self-normalized
   partial-sum maxima (`ProbabilityTheory.finPartialSumMax`,
   `ProbabilityTheory.finSelfNormScale`,
   `ProbabilityTheory.exists_retained_partialSum_ge_of_delete`, and order-preserving
   reindexing corollary `ProbabilityTheory.finPartialSumMax_delete_le`).
5. **Nontrivial Rademacher witness** verifying all moment and positivity hypotheses on
   `TauCeti.Probability.rademacherMeasure`.

## Main declarations

- `ProbabilityTheory.selfNormTruncKernel`, `ProbabilityTheory.selfNormTruncKernel_le_abs_rpow`,
  `ProbabilityTheory.selfNormTruncKernel_mul_bounds`
- `ProbabilityTheory.selfNormSqSum`, `ProbabilityTheory.selfNormScale`,
  `ProbabilityTheory.walkPrefixMax`, `ProbabilityTheory.lyapunovRatio`,
  `ProbabilityTheory.selfNormTruncScale`
- `ProbabilityTheory.selfNormTruncScale_eq_truncated_moments`,
  `ProbabilityTheory.continuousOn_selfNormTruncScale`,
  `ProbabilityTheory.strictMonoOn_selfNormTruncScale`,
  `ProbabilityTheory.selfNormTruncScale_le_lyapunovRatio_mul`,
  `ProbabilityTheory.tendsto_selfNormTruncScale_div_sq`,
  `ProbabilityTheory.selfNormTruncScale_local_equiv`,
  `ProbabilityTheory.selfNormTruncScale_sampleSize_lower`,
  `ProbabilityTheory.tendsto_sqrt_mul_selfNormTruncScale_zero`
- `ProbabilityTheory.finPartialSumMax`, `ProbabilityTheory.finSelfNormScale`,
  `ProbabilityTheory.exists_retained_partialSum_ge_of_delete`,
  `ProbabilityTheory.finPartialSumMax_delete_le`
- `ProbabilityTheory.selfNormTruncScale_rademacher_witness`
-/

@[expose] public section

open Finset Filter MeasureTheory Set Topology PaperLib.Probability

namespace ProbabilityTheory

/-! ### Truncated third-moment kernel -/

section TruncKernel

/-- The truncated third-moment kernel $F(z) = z^2 \min(|z|, 1)$. -/
def selfNormTruncKernel (z : ℝ) : ℝ := z ^ 2 * min |z| 1

/-- Definitional expansion of `selfNormTruncKernel`. -/
theorem selfNormTruncKernel_def (z : ℝ) : selfNormTruncKernel z = z ^ 2 * min |z| 1 := rfl

/-- The kernel `selfNormTruncKernel` is everywhere nonnegative. -/
theorem selfNormTruncKernel_nonneg (z : ℝ) : 0 ≤ selfNormTruncKernel z :=
  mul_nonneg (sq_nonneg z) (le_min (abs_nonneg z) zero_le_one)

@[simp, grind =] theorem selfNormTruncKernel_zero : selfNormTruncKernel 0 = 0 := by
  simp [selfNormTruncKernel]

@[simp, grind =] theorem selfNormTruncKernel_neg (z : ℝ) :
    selfNormTruncKernel (-z) = selfNormTruncKernel z := by simp [selfNormTruncKernel]

@[simp, grind =] theorem selfNormTruncKernel_abs (z : ℝ) :
    selfNormTruncKernel |z| = selfNormTruncKernel z := by simp [selfNormTruncKernel]

/-- Continuity of `selfNormTruncKernel`. -/
theorem continuous_selfNormTruncKernel : Continuous selfNormTruncKernel :=
  (continuous_pow 2).mul (continuous_abs.min continuous_const)

/-- For `|z| ≤ 1`, `selfNormTruncKernel z = |z| ^ 3`. -/
theorem selfNormTruncKernel_eq_abs_cube_of_abs_le_one {z : ℝ} (hz : |z| ≤ 1) :
    selfNormTruncKernel z = |z| ^ 3 := by
  rw [selfNormTruncKernel, min_eq_left hz, ← sq_abs]; ring

/-- For `1 ≤ |z|`, `selfNormTruncKernel z = z ^ 2`. -/
theorem selfNormTruncKernel_eq_sq_of_one_le_abs {z : ℝ} (hz : 1 ≤ |z|) :
    selfNormTruncKernel z = z ^ 2 := by
  rw [selfNormTruncKernel, min_eq_right hz, mul_one]

/-- Pointwise quadratic upper bound `selfNormTruncKernel z ≤ z ^ 2`. -/
theorem selfNormTruncKernel_le_sq (z : ℝ) : selfNormTruncKernel z ≤ z ^ 2 :=
  mul_le_of_le_one_right (sq_nonneg z) (min_le_right _ _)

/-- Pointwise cubic upper bound `selfNormTruncKernel z ≤ |z| ^ 3`. -/
theorem selfNormTruncKernel_le_abs_cube (z : ℝ) : selfNormTruncKernel z ≤ |z| ^ 3 := by
  rw [selfNormTruncKernel, ← sq_abs]
  calc |z| ^ 2 * min |z| 1 ≤ |z| ^ 2 * |z| :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)
    _ = |z| ^ 3 := by ring

/-- Positivity of `selfNormTruncKernel z` for `z ≠ 0`. -/
theorem selfNormTruncKernel_pos_of_ne_zero {z : ℝ} (hz : z ≠ 0) :
    0 < selfNormTruncKernel z :=
  mul_pos (sq_pos_of_ne_zero hz) (lt_min (abs_pos.mpr hz) zero_lt_one)

@[simp] theorem selfNormTruncKernel_eq_zero_iff {z : ℝ} :
    selfNormTruncKernel z = 0 ↔ z = 0 :=
  ⟨fun h ↦ by_contra fun hz ↦ (selfNormTruncKernel_pos_of_ne_zero hz).ne' h,
   fun h ↦ h ▸ selfNormTruncKernel_zero⟩

/-- Monotonicity of `selfNormTruncKernel` on `[0, ∞)`. -/
theorem selfNormTruncKernel_mono_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    selfNormTruncKernel x ≤ selfNormTruncKernel y := by
  rw [selfNormTruncKernel, selfNormTruncKernel, abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]
  exact mul_le_mul (pow_le_pow_left₀ hx hxy 2) (min_le_min_right 1 hxy)
    (le_min hx zero_le_one) (sq_nonneg y)

/-- Strict monotonicity of `selfNormTruncKernel` on `[0, ∞)`. -/
theorem strictMonoOn_selfNormTruncKernel_nonneg :
    StrictMonoOn selfNormTruncKernel (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [selfNormTruncKernel, selfNormTruncKernel, abs_of_nonneg hx, abs_of_nonneg hy]
  calc x ^ 2 * min x 1 ≤ x ^ 2 * min y 1 :=
        mul_le_mul_of_nonneg_left (min_le_min_right 1 hxy.le) (sq_nonneg x)
    _ < y ^ 2 * min y 1 :=
        mul_lt_mul_of_pos_right (by nlinarith [Set.mem_Ici.mp hx])
          (lt_min ((Set.mem_Ici.mp hx).trans_lt hxy) zero_lt_one)

/-- Domination by `|z| ^ p` for every exponent `2 ≤ p ≤ 3`. -/
theorem selfNormTruncKernel_le_abs_rpow {z p : ℝ} (hp2 : 2 ≤ p) (hp3 : p ≤ 3) :
    selfNormTruncKernel z ≤ |z| ^ p := by
  by_cases hz0 : z = 0
  · subst hz0; simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · by_cases h1 : |z| ≤ 1
    · rw [selfNormTruncKernel_eq_abs_cube_of_abs_le_one h1]
      simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hz0) h1 hp3
    · push Not at h1
      rw [selfNormTruncKernel_eq_sq_of_one_le_abs h1.le, ← sq_abs]
      simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le h1.le hp2

/-- Two-sided scaling inequality for `selfNormTruncKernel`:
`min (a^2) (a^3) * F(z) ≤ F(a * z) ≤ max (a^2) (a^3) * F(z)` for every `0 < a`. -/
theorem selfNormTruncKernel_mul_bounds {a : ℝ} (ha : 0 < a) (z : ℝ) :
    min (a ^ 2) (a ^ 3) * selfNormTruncKernel z ≤ selfNormTruncKernel (a * z) ∧
      selfNormTruncKernel (a * z) ≤ max (a ^ 2) (a ^ 3) * selfNormTruncKernel z := by
  have hge1 : ∀ {b : ℝ}, 1 ≤ b → ∀ w : ℝ,
      b ^ 2 * selfNormTruncKernel w ≤ selfNormTruncKernel (b * w) ∧
        selfNormTruncKernel (b * w) ≤ b ^ 3 * selfNormTruncKernel w := by
    intro b hb w
    have hb0 : 0 ≤ b := zero_le_one.trans hb
    rw [selfNormTruncKernel, selfNormTruncKernel, mul_pow, abs_mul, abs_of_nonneg hb0]
    refine ⟨?_, ?_⟩
    · have hmin : min |w| 1 ≤ min (b * |w|) 1 :=
        min_le_min_right 1 (le_mul_of_one_le_left (abs_nonneg w) hb)
      nlinarith [mul_le_mul_of_nonneg_left hmin (mul_nonneg (sq_nonneg b) (sq_nonneg w))]
    · have hmin : min (b * |w|) 1 ≤ b * min |w| 1 := by
        rw [mul_min_of_nonneg _ _ hb0]; exact min_le_min_left _ (by simpa using hb)
      have := mul_le_mul_of_nonneg_left hmin (mul_nonneg (sq_nonneg b) (sq_nonneg w))
      linarith [show b ^ 2 * w ^ 2 * (b * min |w| 1) = b ^ 3 * (w ^ 2 * min |w| 1) by ring]
  rcases le_total 1 a with ha1 | ha1
  · rw [min_eq_left (by nlinarith : a ^ 2 ≤ a ^ 3), max_eq_right (by nlinarith : a ^ 2 ≤ a ^ 3)]
    exact hge1 ha1 z
  · rw [min_eq_right (by nlinarith : a ^ 3 ≤ a ^ 2), max_eq_left (by nlinarith : a ^ 3 ≤ a ^ 2)]
    have h := hge1 ((one_le_inv₀ ha).mpr ha1) (a * z)
    rw [inv_mul_cancel_left₀ ha.ne'] at h
    have hc3 : a ^ 3 * (a⁻¹ ^ 3 * selfNormTruncKernel (a * z)) = selfNormTruncKernel (a * z) := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha.ne', one_pow, one_mul]
    have hc2 : a ^ 2 * (a⁻¹ ^ 2 * selfNormTruncKernel (a * z)) = selfNormTruncKernel (a * z) := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha.ne', one_pow, one_mul]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left h.2 (pow_nonneg ha.le 3)],
           by linarith [mul_le_mul_of_nonneg_left h.1 (sq_nonneg a)]⟩

end TruncKernel

/-! ### Self-normalized partial-sum statistics and Lyapunov ratio -/

section SelfNormStats

variable {Ω : Type*}

/-- Sum of squares `V_n^2 = ∑_{j < n} X_j^2` for a sequence of real random variables. -/
def selfNormSqSum (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∑ j ∈ Finset.range n, X j ω ^ 2

/-- Definitional expansion of `selfNormSqSum`. -/
theorem selfNormSqSum_def (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    selfNormSqSum X n ω = ∑ j ∈ Finset.range n, X j ω ^ 2 := rfl

@[simp, grind =] theorem selfNormSqSum_zero (X : ℕ → Ω → ℝ) (ω : Ω) :
    selfNormSqSum X 0 ω = 0 := by simp [selfNormSqSum]

@[simp, grind =] theorem selfNormSqSum_succ (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    selfNormSqSum X (n + 1) ω = selfNormSqSum X n ω + X n ω ^ 2 := by
  simp [selfNormSqSum, Finset.sum_range_succ]

/-- `selfNormSqSum` is everywhere nonnegative. -/
theorem selfNormSqSum_nonneg (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : 0 ≤ selfNormSqSum X n ω :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Self-normalizing scale `V_n = √(∑_{j < n} X_j^2)`. -/
noncomputable def selfNormScale (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt (selfNormSqSum X n ω)

/-- Definitional expansion of `selfNormScale`. -/
theorem selfNormScale_def (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    selfNormScale X n ω = Real.sqrt (selfNormSqSum X n ω) := rfl

@[simp, grind =] theorem selfNormScale_zero (X : ℕ → Ω → ℝ) (ω : Ω) :
    selfNormScale X 0 ω = 0 := by simp [selfNormScale]

/-- `selfNormScale` is everywhere nonnegative. -/
theorem selfNormScale_nonneg (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : 0 ≤ selfNormScale X n ω :=
  Real.sqrt_nonneg _

@[simp] theorem selfNormScale_sq (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    selfNormScale X n ω ^ 2 = selfNormSqSum X n ω :=
  Real.sq_sqrt (selfNormSqSum_nonneg X n ω)

/-- Maximum over nonempty prefixes `M_n = max_{1 ≤ k ≤ n} S_k^X` (with convention `M_0 = 0`).
Unlike `walkMax` (which includes `k = 0` and is always nonnegative), `walkPrefixMax` can be
strictly negative when all nonempty partial sums are negative. -/
def walkPrefixMax (X : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | m + 1, ω =>
    (Finset.Icc 1 (m + 1)).sup' (Finset.nonempty_Icc.mpr (Nat.succ_pos m))
      (fun k ↦ walkSum X k ω)

@[simp, grind =] theorem walkPrefixMax_zero (X : ℕ → Ω → ℝ) (ω : Ω) :
    walkPrefixMax X 0 ω = 0 := rfl

/-- Definitional expansion of `walkPrefixMax` for positive horizon `m + 1`. -/
theorem walkPrefixMax_def (X : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    walkPrefixMax X (m + 1) ω =
      (Finset.Icc 1 (m + 1)).sup' (Finset.nonempty_Icc.mpr (Nat.succ_pos m))
        (fun k ↦ walkSum X k ω) := rfl

@[simp, grind =] theorem walkPrefixMax_one (X : ℕ → Ω → ℝ) (ω : Ω) :
    walkPrefixMax X 1 ω = X 0 ω := by simp [walkPrefixMax, walkSum_succ]

@[simp, grind =] theorem walkPrefixMax_succ_succ (X : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    walkPrefixMax X (m + 2) ω = max (walkPrefixMax X (m + 1) ω) (walkSum X (m + 2) ω) := by
  have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  simp only [walkPrefixMax]
  rw [show (Finset.Icc 1 (m + 2)).sup' (Finset.nonempty_Icc.mpr (Nat.succ_pos (m + 1)))
        (fun k ↦ walkSum X k ω) =
      (insert (m + 2) (Finset.Icc 1 (m + 1))).sup'
        (Finset.insert_nonempty _ _) (fun k ↦ walkSum X k ω) by congr 1]
  rw [Finset.sup'_insert (Finset.nonempty_Icc.mpr (Nat.succ_pos m)), max_comm]

/-- For `1 ≤ k ≤ n`, `walkSum X k ω ≤ walkPrefixMax X n ω`. -/
theorem walkSum_le_walkPrefixMax (X : ℕ → Ω → ℝ) {k n : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ n) (ω : Ω) : walkSum X k ω ≤ walkPrefixMax X n ω := by
  cases n with
  | zero => omega
  | succ m => exact Finset.le_sup' (fun j ↦ walkSum X j ω) (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)

/-- Characterization of `walkPrefixMax X n ω ≤ y` for `1 ≤ n`. -/
theorem walkPrefixMax_le_iff (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) (y : ℝ) :
    walkPrefixMax X n ω ≤ y ↔ ∀ k ∈ Finset.Icc 1 n, walkSum X k ω ≤ y := by
  cases n with
  | zero => omega
  | succ m => exact Finset.sup'_le_iff (Finset.nonempty_Icc.mpr (Nat.succ_pos m)) _

/-- Characterization of `y ≤ walkPrefixMax X n ω` for `1 ≤ n`. -/
theorem le_walkPrefixMax_iff (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) (y : ℝ) :
    y ≤ walkPrefixMax X n ω ↔ ∃ k ∈ Finset.Icc 1 n, y ≤ walkSum X k ω := by
  cases n with
  | zero => omega
  | succ m => exact Finset.le_sup'_iff (Finset.nonempty_Icc.mpr (Nat.succ_pos m))

/-- Whenever `walkPrefixMax X n ω` is nonnegative, it agrees with `walkMax X n ω`. -/
theorem walkPrefixMax_eq_walkMax_of_nonneg (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (hnonneg : 0 ≤ walkPrefixMax X n ω) : walkPrefixMax X n ω = walkMax X n ω := by
  cases n with
  | zero => simp
  | succ m =>
    refine le_antisymm
      ((walkPrefixMax_le_iff X (Nat.succ_pos m) ω _).mpr fun k hk ↦
        walkSum_le_walkMax X (Finset.mem_Icc.mp hk).2 ω) ?_
    rw [walkMax_def]
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simpa using hnonneg
    · exact walkSum_le_walkPrefixMax X hkpos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) ω

/-- Measurability of `selfNormSqSum`. -/
theorem measurable_selfNormSqSum [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (n : ℕ) : Measurable (selfNormSqSum X n) :=
  Finset.measurable_sum _ fun i _ ↦ (hX i).pow_const 2

/-- A.e.-measurability of `selfNormSqSum`. -/
theorem aemeasurable_selfNormSqSum [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) P) (n : ℕ) : AEMeasurable (selfNormSqSum X n) P :=
  Finset.aemeasurable_fun_sum _ fun i _ ↦ (hX i).pow_const 2

/-- Measurability of `selfNormScale`. -/
theorem measurable_selfNormScale [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (n : ℕ) : Measurable (selfNormScale X n) :=
  (measurable_selfNormSqSum hX n).sqrt

/-- A.e.-measurability of `selfNormScale`. -/
theorem aemeasurable_selfNormScale [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) P) (n : ℕ) : AEMeasurable (selfNormScale X n) P :=
  Real.continuous_sqrt.measurable.comp_aemeasurable (aemeasurable_selfNormSqSum hX n)

/-- Measurability of `walkPrefixMax`. -/
theorem measurable_walkPrefixMax [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (n : ℕ) : Measurable (walkPrefixMax X n) := by
  induction n with
  | zero => exact measurable_const
  | succ m ih =>
    cases m with
    | zero =>
      rw [show walkPrefixMax X 1 = X 0 from funext fun ω ↦ walkPrefixMax_one X ω]; exact hX 0
    | succ k =>
      rw [show walkPrefixMax X (k + 2) = fun ω ↦ max (walkPrefixMax X (k + 1) ω)
          (walkSum X (k + 2) ω) from funext fun ω ↦ walkPrefixMax_succ_succ X k ω]
      exact ih.sup (Finset.measurable_sum _ fun i _ ↦ hX i)

/-- A.e.-measurability of `walkPrefixMax`. -/
theorem aemeasurable_walkPrefixMax [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) P) (n : ℕ) : AEMeasurable (walkPrefixMax X n) P := by
  induction n with
  | zero => exact aemeasurable_const
  | succ m ih =>
    cases m with
    | zero =>
      rw [show walkPrefixMax X 1 = X 0 from funext fun ω ↦ walkPrefixMax_one X ω]; exact hX 0
    | succ k =>
      rw [show walkPrefixMax X (k + 2) = fun ω ↦ max (walkPrefixMax X (k + 1) ω)
          (walkSum X (k + 2) ω) from funext fun ω ↦ walkPrefixMax_succ_succ X k ω]
      exact ih.sup (Finset.aemeasurable_fun_sum _ fun i _ ↦ hX i)

/-- The $p$-th Lyapunov ratio $\beta_{n,p} = \mathbb{E}[|X|^p] / (n^{(p-2)/2} \sigma^p)$,
where $\sigma = \sqrt{\mathbb{E}[X^2]}$. -/
noncomputable def lyapunovRatio [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (n : ℕ)
    (p : ℝ) : ℝ :=
  (∫ ω, |X ω| ^ p ∂P) / ((n : ℝ) ^ ((p - 2) / 2) * (Real.sqrt (∫ ω, X ω ^ 2 ∂P)) ^ p)

/-- Definitional expansion of `lyapunovRatio`. -/
theorem lyapunovRatio_def [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (n : ℕ)
    (p : ℝ) :
    lyapunovRatio P X n p =
      (∫ ω, |X ω| ^ p ∂P) /
        ((n : ℝ) ^ ((p - 2) / 2) * (Real.sqrt (∫ ω, X ω ^ 2 ∂P)) ^ p) := rfl

/-- The truncated-moment error scale
$R_n(x) = n\,\mathbb{E}\bigl[F\bigl((1 + x) X / (\sigma\sqrt{n})\bigr)\bigr]$,
where $\sigma = \sqrt{\mathbb{E}[X^2]}$ and $F(z) = z^2 \min(|z|, 1)$. -/
noncomputable def selfNormTruncScale [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (n : ℕ) (x : ℝ) : ℝ :=
  (n : ℝ) * ∫ ω, selfNormTruncKernel
    ((1 + x) * X ω / (Real.sqrt (∫ ω', X ω' ^ 2 ∂P) * Real.sqrt (n : ℝ))) ∂P

/-- Definitional expansion of `selfNormTruncScale`. -/
theorem selfNormTruncScale_def [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (n : ℕ)
    (x : ℝ) :
    selfNormTruncScale P X n x =
      (n : ℝ) * ∫ ω, selfNormTruncKernel
        ((1 + x) * X ω / (Real.sqrt (∫ ω', X ω' ^ 2 ∂P) * Real.sqrt (n : ℝ))) ∂P := rfl

end SelfNormStats

/-! ### Analytical properties of `selfNormTruncScale` -/

section TruncScaleProperties

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_selfNormTruncScale_integrand {P : Measure Ω} {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hX2 : Integrable (fun ω ↦ X ω ^ 2) P) (n : ℕ) (x : ℝ) :
    Integrable (fun ω ↦ selfNormTruncKernel
      ((1 + x) * X ω / (Real.sqrt (∫ ω', X ω' ^ 2 ∂P) * Real.sqrt (n : ℝ)))) P := by
  set c := (1 + x) / (Real.sqrt (∫ ω', X ω' ^ 2 ∂P) * Real.sqrt (n : ℝ))
  have heq : (fun ω ↦ selfNormTruncKernel
      ((1 + x) * X ω / (Real.sqrt (∫ ω', X ω' ^ 2 ∂P) * Real.sqrt (n : ℝ)))) =
      (fun ω ↦ selfNormTruncKernel (c * X ω)) := by ext ω; congr 1; ring
  rw [heq]
  have hmeas : AEStronglyMeasurable (fun ω ↦ selfNormTruncKernel (c * X ω)) P :=
    ((continuous_selfNormTruncKernel.comp
      (continuous_const.mul continuous_id)).measurable.comp_aemeasurable hX).aestronglyMeasurable
  refine Integrable.mono' (hX2.const_mul (c ^ 2)) hmeas (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (selfNormTruncKernel_nonneg _)]
  calc selfNormTruncKernel (c * X ω) ≤ (c * X ω) ^ 2 := selfNormTruncKernel_le_sq _
    _ = c ^ 2 * X ω ^ 2 := by ring

/-- Nonnegativity of `selfNormTruncScale`. -/
theorem selfNormTruncScale_nonneg (P : Measure Ω) (X : Ω → ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ selfNormTruncScale P X n x :=
  mul_nonneg (Nat.cast_nonneg n) (integral_nonneg fun _ ↦ selfNormTruncKernel_nonneg _)

/-- Exact truncated second- and third-moment representation of `selfNormTruncScale`:
for `1 ≤ n`, `0 < ∫ X^2`, and `0 ≤ x`, with threshold `t = √(∫ X^2) * √n / (1 + x)`,
`R_n(x) = ((1 + x)^2 / ∫ X^2) * (∫_{|X| > t} X^2 + t⁻¹ * ∫_{|X| ≤ t} |X|^3)`. -/
theorem selfNormTruncScale_eq_truncated_moments {P : Measure Ω} {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hX2 : Integrable (fun ω ↦ X ω ^ 2) P)
    (hσ2 : 0 < ∫ ω, X ω ^ 2 ∂P) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    let σ := Real.sqrt (∫ ω, X ω ^ 2 ∂P)
    let t := σ * Real.sqrt (n : ℝ) / (1 + x)
    selfNormTruncScale P X n x =
      ((1 + x) ^ 2 / σ ^ 2) *
        ((∫ ω in {ω | t < |X ω|}, X ω ^ 2 ∂P) +
          t⁻¹ * (∫ ω in {ω | |X ω| ≤ t}, |X ω| ^ 3 ∂P)) := by
  intro σ t
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h1x_pos : 0 < 1 + x := by linarith
  have ht_pos : 0 < t := div_pos (mul_pos hσ_pos hsqn_pos) h1x_pos
  have hD_meas : NullMeasurableSet {ω | |X ω| ≤ t} P :=
    (continuous_abs.measurable.comp_aemeasurable hX).nullMeasurable
      (measurableSet_le measurable_id measurable_const)
  have hDc_eq : {ω | |X ω| ≤ t}ᶜ = {ω | t < |X ω|} := by ext ω; simp [not_le]
  set f : Ω → ℝ := fun ω ↦ selfNormTruncKernel ((1 + x) * X ω / (σ * Real.sqrt (n : ℝ)))
  have hsplit : ∫ ω, f ω ∂P = (∫ ω in {ω | |X ω| ≤ t}, f ω ∂P) +
      (∫ ω in {ω | t < |X ω|}, f ω ∂P) :=
    hDc_eq ▸ (integral_add_compl₀ hD_meas (integrable_selfNormTruncScale_integrand hX hX2 n x)).symm
  have harg : ∀ ω, (1 + x) * X ω / (σ * Real.sqrt (n : ℝ)) = X ω / t := fun ω ↦ by
    dsimp only [t]; field_simp [hσ_pos.ne', hsqn_pos.ne', h1x_pos.ne']
  have hOnD : ∫ ω in {ω | |X ω| ≤ t}, f ω ∂P =
      t⁻¹ ^ 3 * ∫ ω in {ω | |X ω| ≤ t}, |X ω| ^ 3 ∂P := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun₀ hD_meas fun ω hω ↦ ?_
    change selfNormTruncKernel ((1 + x) * X ω / (σ * Real.sqrt (n : ℝ))) = t⁻¹ ^ 3 * |X ω| ^ 3
    rw [harg ω, selfNormTruncKernel_eq_abs_cube_of_abs_le_one
      (by rw [abs_div, abs_of_pos ht_pos, div_le_one ht_pos]; exact hω),
      abs_div, abs_of_pos ht_pos, div_eq_inv_mul, mul_pow]
  have hOnDc : ∫ ω in {ω | t < |X ω|}, f ω ∂P =
      t⁻¹ ^ 2 * ∫ ω in {ω | t < |X ω|}, X ω ^ 2 ∂P := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun₀ (hDc_eq ▸ hD_meas.compl) fun ω hω ↦ ?_
    change selfNormTruncKernel ((1 + x) * X ω / (σ * Real.sqrt (n : ℝ))) = t⁻¹ ^ 2 * X ω ^ 2
    rw [harg ω, selfNormTruncKernel_eq_sq_of_one_le_abs
      (by rw [abs_div, abs_of_pos ht_pos, one_le_div ht_pos]; exact le_of_lt hω),
      div_eq_inv_mul, mul_pow]
  have hnt2 : (n : ℝ) * t⁻¹ ^ 2 = (1 + x) ^ 2 / σ ^ 2 := by
    dsimp only [t]
    field_simp [hσ_pos.ne', hsqn_pos.ne', h1x_pos.ne']
    exact (Real.sq_sqrt hn_pos.le).symm
  rw [selfNormTruncScale_def]
  change (n : ℝ) * ∫ ω, f ω ∂P = _
  rw [hsplit, hOnD, hOnDc]
  calc (n : ℝ) * (t⁻¹ ^ 3 * (∫ ω in {ω | |X ω| ≤ t}, |X ω| ^ 3 ∂P) +
          t⁻¹ ^ 2 * (∫ ω in {ω | t < |X ω|}, X ω ^ 2 ∂P))
      = (n : ℝ) * t⁻¹ ^ 2 * ((∫ ω in {ω | t < |X ω|}, X ω ^ 2 ∂P) +
          t⁻¹ * (∫ ω in {ω | |X ω| ≤ t}, |X ω| ^ 3 ∂P)) := by ring
    _ = _ := by rw [hnt2]

/-- Positivity of `selfNormTruncScale` for `0 ≤ x` when `0 < ∫ X^2` and `1 ≤ n`. -/
theorem selfNormTruncScale_pos {P : Measure Ω} {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hX2 : Integrable (fun ω ↦ X ω ^ 2) P)
    (hσ2 : 0 < ∫ ω, X ω ^ 2 ∂P) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    0 < selfNormTruncScale P X n x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1x_pos : 0 < 1 + x := by linarith
  rw [selfNormTruncScale_def]
  refine mul_pos hn_pos ?_
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ selfNormTruncKernel_nonneg _)
    (integrable_selfNormTruncScale_integrand hX hX2 n x)]
  have hsupp_eq : Function.support (fun ω ↦ selfNormTruncKernel
      ((1 + x) * X ω / (Real.sqrt (∫ ω', X ω' ^ 2 ∂P) * Real.sqrt (n : ℝ)))) =
      Function.support (fun ω ↦ X ω ^ 2) := by
    ext ω
    simp only [Function.mem_support, ne_eq, selfNormTruncKernel_eq_zero_iff, div_eq_zero_iff,
      mul_eq_zero, sq_eq_zero_iff, Real.sqrt_eq_zero', not_or]
    simp [h1x_pos.ne', not_le.mpr hσ2, show n ≠ 0 by omega]
  rw [hsupp_eq]
  exact (integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hX2).mp hσ2

/-- Continuity of `selfNormTruncScale P X n` on `[0, ∞)`. -/
theorem continuousOn_selfNormTruncScale {P : Measure Ω} {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hX2 : Integrable (fun ω ↦ X ω ^ 2) P) (n : ℕ) :
    ContinuousOn (selfNormTruncScale P X n) (Set.Ici 0) := by
  intro x₀ _
  refine ContinuousWithinAt.mul continuousWithinAt_const ?_
  set d := Real.sqrt (∫ ω', X ω' ^ 2 ∂P) * Real.sqrt (n : ℝ)
  let B : ℝ := (1 + |x₀| + 1) ^ 2 / d ^ 2
  refine (continuousAt_of_dominated (bound := fun ω ↦ B * X ω ^ 2) ?_ ?_
    (hX2.const_mul B) ?_).continuousWithinAt
  · exact Eventually.of_forall fun x ↦
      (continuous_selfNormTruncKernel.comp
        (((continuous_const.mul continuous_id).div_const d))).measurable.comp_aemeasurable
        hX |>.aestronglyMeasurable
  · refine Metric.eventually_nhds_iff.mpr
      ⟨1, zero_lt_one, fun x hx ↦ Eventually.of_forall fun ω ↦ ?_⟩
    rw [Real.norm_of_nonneg (selfNormTruncKernel_nonneg _)]
    have hx_abs : |1 + x| ≤ 1 + |x₀| + 1 := by
      have hdist : |x - x₀| < 1 := by simpa [Real.dist_eq] using hx
      have h1 : |x| ≤ |x₀| + 1 := by linarith [abs_sub_abs_le_abs_sub x x₀]
      linarith [abs_add_le (1 : ℝ) x, show |(1 : ℝ)| = 1 by norm_num]
    calc selfNormTruncKernel ((1 + x) * X ω / d)
          ≤ ((1 + x) * X ω / d) ^ 2 := selfNormTruncKernel_le_sq _
      _ = ((1 + x) ^ 2 / d ^ 2) * X ω ^ 2 := by ring
      _ ≤ B * X ω ^ 2 := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (sq_abs (1 + x) ▸ pow_le_pow_left₀ (abs_nonneg _) hx_abs 2)
            (sq_nonneg d)) (sq_nonneg _)
  · exact Eventually.of_forall fun ω ↦
      (continuous_selfNormTruncKernel.comp
        (((continuous_const.add continuous_id).mul continuous_const).div_const d)).continuousAt

/-- Strict monotonicity of `selfNormTruncScale P X n` on `[0, ∞)` for `0 < ∫ X^2`, `1 ≤ n`. -/
theorem strictMonoOn_selfNormTruncScale {P : Measure Ω} {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hX2 : Integrable (fun ω ↦ X ω ^ 2) P)
    (hσ2 : 0 < ∫ ω, X ω ^ 2 ∂P) {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (selfNormTruncScale P X n) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1x_pos : (0 : ℝ) < 1 + x := by linarith [Set.mem_Ici.mp hx]
  have h1y_pos : (0 : ℝ) < 1 + y := by linarith [Set.mem_Ici.mp hy]
  set d := Real.sqrt (∫ ω', X ω' ^ 2 ∂P) * Real.sqrt (n : ℝ)
  have hd_pos : 0 < d := mul_pos (Real.sqrt_pos.mpr hσ2) (Real.sqrt_pos.mpr hn_pos)
  set fx : Ω → ℝ := fun ω ↦ selfNormTruncKernel ((1 + x) * X ω / d)
  set fy : Ω → ℝ := fun ω ↦ selfNormTruncKernel ((1 + y) * X ω / d)
  have hfx_int : Integrable fx P := integrable_selfNormTruncScale_integrand hX hX2 n x
  have hfy_int : Integrable fy P := integrable_selfNormTruncScale_integrand hX hX2 n y
  have habs_arg : ∀ (t : ℝ), 0 < 1 + t → ∀ ω, |(1 + t) * X ω / d| = (1 + t) * |X ω| / d :=
    fun t ht ω ↦ by rw [abs_div, abs_mul, abs_of_pos ht, abs_of_pos hd_pos]
  have hdiff_nn : ∀ ω, 0 ≤ fy ω - fx ω := fun ω ↦ by
    rw [sub_nonneg]
    dsimp only [fx, fy]
    rw [← selfNormTruncKernel_abs ((1 + x) * X ω / d),
      ← selfNormTruncKernel_abs ((1 + y) * X ω / d)]
    refine selfNormTruncKernel_mono_nonneg (abs_nonneg _) ?_
    rw [habs_arg x h1x_pos ω, habs_arg y h1y_pos ω]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) hd_pos.le
  have hdiff_pos : 0 < ∫ ω, (fy ω - fx ω) ∂P := by
    rw [integral_pos_iff_support_of_nonneg hdiff_nn (hfy_int.sub hfx_int)]
    have hsupp : Function.support (fun ω ↦ fy ω - fx ω) =
        Function.support (fun ω ↦ X ω ^ 2) := by
      ext ω
      simp only [Function.mem_support, ne_eq, sub_eq_zero, sq_eq_zero_iff]
      refine ⟨fun h hX0 ↦ h (by simp [fx, fy, hX0]), fun hX0 ↦ (ne_of_lt ?_).symm⟩
      dsimp only [fx, fy]
      rw [← selfNormTruncKernel_abs ((1 + x) * X ω / d),
        ← selfNormTruncKernel_abs ((1 + y) * X ω / d)]
      refine strictMonoOn_selfNormTruncKernel_nonneg (abs_nonneg _) (abs_nonneg _) ?_
      rw [habs_arg x h1x_pos ω, habs_arg y h1y_pos ω]
      exact div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_right (by linarith) (abs_pos.mpr hX0)) hd_pos
    rw [hsupp]
    exact (integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hX2).mp hσ2
  rw [selfNormTruncScale_def, selfNormTruncScale_def]
  exact mul_lt_mul_of_pos_left (by linarith [integral_sub hfy_int hfx_int]) hn_pos

/-- Lyapunov upper bound `R_n(x) ≤ β_{n,p} (1 + x)^p` for `2 ≤ p ≤ 3` and `0 ≤ x`. -/
theorem selfNormTruncScale_le_lyapunovRatio_mul {P : Measure Ω} {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hX2 : Integrable (fun ω ↦ X ω ^ 2) P)
    (hσ2 : 0 < ∫ ω, X ω ^ 2 ∂P) {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp2 : 2 ≤ p)
    (hp3 : p ≤ 3) (hXp : Integrable (fun ω ↦ |X ω| ^ p) P) {x : ℝ} (hx : 0 ≤ x) :
    selfNormTruncScale P X n x ≤ lyapunovRatio P X n p * (1 + x) ^ p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hσ_pos : 0 < Real.sqrt (∫ ω, X ω ^ 2 ∂P) := Real.sqrt_pos.mpr hσ2
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h1x_pos : 0 < 1 + x := by linarith
  set σ := Real.sqrt (∫ ω, X ω ^ 2 ∂P)
  set c := (1 + x) / (σ * Real.sqrt (n : ℝ))
  have hc_pos : 0 < c := div_pos h1x_pos (mul_pos hσ_pos hsqn_pos)
  have hmono : ∫ ω, selfNormTruncKernel ((1 + x) * X ω / (σ * Real.sqrt (n : ℝ))) ∂P ≤
      ∫ ω, c ^ p * |X ω| ^ p ∂P := by
    refine integral_mono (integrable_selfNormTruncScale_integrand hX hX2 n x)
      (hXp.const_mul (c ^ p)) fun ω ↦ ?_
    rw [show (1 + x) * X ω / (σ * Real.sqrt (n : ℝ)) = c * X ω by dsimp only [c]; ring]
    calc selfNormTruncKernel (c * X ω) ≤ |c * X ω| ^ p :=
          selfNormTruncKernel_le_abs_rpow hp2 hp3
      _ = c ^ p * |X ω| ^ p := by
          rw [abs_mul, abs_of_pos hc_pos, Real.mul_rpow hc_pos.le (abs_nonneg _)]
  have hcp : c ^ p = (1 + x) ^ p / (σ ^ p * (n : ℝ) ^ (p / 2)) := by
    dsimp only [c]
    rw [Real.div_rpow h1x_pos.le (mul_pos hσ_pos hsqn_pos).le,
      Real.mul_rpow hσ_pos.le hsqn_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
    ring_nf
  have hnp : (n : ℝ) ^ ((p - 2) / 2) * (n : ℝ) = (n : ℝ) ^ (p / 2) := by
    calc (n : ℝ) ^ ((p - 2) / 2) * (n : ℝ)
        = (n : ℝ) ^ ((p - 2) / 2) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ ((p - 2) / 2 + 1) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ (p / 2) := by congr 1; ring
  rw [selfNormTruncScale_def, lyapunovRatio_def]
  calc (n : ℝ) * ∫ ω, selfNormTruncKernel ((1 + x) * X ω / (σ * Real.sqrt (n : ℝ))) ∂P
      ≤ (n : ℝ) * ∫ ω, c ^ p * |X ω| ^ p ∂P := mul_le_mul_of_nonneg_left hmono hn_pos.le
    _ = (n : ℝ) * c ^ p * ∫ ω, |X ω| ^ p ∂P := by rw [integral_const_mul]; ring
    _ = (∫ ω, |X ω| ^ p ∂P) / ((n : ℝ) ^ ((p - 2) / 2) * σ ^ p) * (1 + x) ^ p := by
      rw [hcp]
      field_simp [(Real.rpow_pos_of_pos hσ_pos p).ne',
        (Real.rpow_pos_of_pos hn_pos (p / 2)).ne',
        (Real.rpow_pos_of_pos hn_pos ((p - 2) / 2)).ne']
      rw [← hnp]; ring

/-- Quadratic asymptotic limit: `R_n(x) / (1 + x)^2 → 1` as `x → +∞`. -/
theorem tendsto_selfNormTruncScale_div_sq {P : Measure Ω} {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hX2 : Integrable (fun ω ↦ X ω ^ 2) P)
    (hσ2 : 0 < ∫ ω, X ω ^ 2 ∂P) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun x ↦ selfNormTruncScale P X n x / (1 + x) ^ 2) atTop (nhds 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set d := Real.sqrt (∫ ω, X ω ^ 2 ∂P) * Real.sqrt (n : ℝ)
  have hd_pos : 0 < d := mul_pos (Real.sqrt_pos.mpr hσ2) (Real.sqrt_pos.mpr hn_pos)
  set F : ℝ → Ω → ℝ := fun x ω ↦ (X ω / d) ^ 2 * min ((1 + x) * |X ω / d|) 1
  have hEq : (fun x ↦ selfNormTruncScale P X n x / (1 + x) ^ 2) =ᶠ[atTop]
      (fun x ↦ (n : ℝ) * ∫ ω, F x ω ∂P) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have h1x_pos : 0 < 1 + x := by linarith
    rw [selfNormTruncScale_def, mul_div_assoc, ← integral_div]
    refine congrArg ((n : ℝ) * ·) (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_))
    dsimp only [F]
    rw [selfNormTruncKernel_def, show (1 + x) * X ω / d = (1 + x) * (X ω / d) by ring,
      abs_mul, abs_of_pos h1x_pos, mul_pow]
    field_simp [h1x_pos.ne']
  have htarget : (n : ℝ) * ∫ ω, (X ω / d) ^ 2 ∂P = 1 := by
    rw [show (fun ω ↦ (X ω / d) ^ 2) = (fun ω ↦ (1 / d ^ 2) * X ω ^ 2) by ext ω; ring,
      integral_const_mul, show d ^ 2 = (∫ ω, X ω ^ 2 ∂P) * (n : ℝ) by
        dsimp only [d]; rw [mul_pow, Real.sq_sqrt hσ2.le, Real.sq_sqrt hn_pos.le]]
    field_simp [hσ2.ne', hn_pos.ne']
  rw [tendsto_congr' hEq, ← htarget]
  refine Tendsto.const_mul (n : ℝ)
    (tendsto_integral_filter_of_dominated_convergence (fun ω ↦ (X ω / d) ^ 2) ?_ ?_ ?_ ?_)
  · exact Eventually.of_forall fun x ↦
      (((hX.div_const d).pow_const 2).mul
        (((continuous_const.mul continuous_abs).min continuous_const).measurable.comp_aemeasurable
          (hX.div_const d))).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    refine Eventually.of_forall fun ω ↦ ?_
    dsimp only [F]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
      (le_min (mul_nonneg (by linarith) (abs_nonneg _)) zero_le_one))]
    exact mul_le_of_le_one_right (sq_nonneg _) (min_le_right _ _)
  · rw [show (fun ω ↦ (X ω / d) ^ 2) = (fun ω ↦ (1 / d ^ 2) * X ω ^ 2) by ext ω; ring]
    exact hX2.const_mul (1 / d ^ 2)
  · refine Eventually.of_forall fun ω ↦ ?_
    dsimp only [F]
    by_cases hX0 : X ω = 0
    · simp [hX0]
    · have hpos : 0 < |X ω / d| := abs_pos.mpr (div_ne_zero hX0 hd_pos.ne')
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (|X ω / d|⁻¹)] with x hx
      have h1 : 1 ≤ (1 + x) * |X ω / d| := by
        simpa [inv_mul_cancel₀ hpos.ne'] using
          mul_le_mul_of_nonneg_right (by linarith : |X ω / d|⁻¹ ≤ 1 + x) hpos.le
      rw [min_eq_right h1, mul_one]

/-- Local two-sided comparison of `selfNormTruncScale` across `|t - x| ≤ (1 + x)⁻¹`:
`R_n(t) / 8 ≤ R_n(x) ≤ 8 * R_n(t)`. -/
theorem selfNormTruncScale_local_equiv {P : Measure Ω} {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hX2 : Integrable (fun ω ↦ X ω ^ 2) P) (n : ℕ)
    {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (hdist : |t - x| ≤ (1 + x)⁻¹) :
    selfNormTruncScale P X n t / 8 ≤ selfNormTruncScale P X n x ∧
      selfNormTruncScale P X n x ≤ 8 * selfNormTruncScale P X n t := by
  have h1x_pos : 0 < 1 + x := by linarith
  set a := (1 + t) / (1 + x)
  have ha_pos : 0 < a := div_pos (by linarith) h1x_pos
  have ha_lo : (1 / 2 : ℝ) ≤ a := by
    dsimp only [a]; rw [div_le_div_iff₀ two_pos h1x_pos]
    rcases le_total x 1 with hx1 | hx1
    · linarith
    · have hsub := (abs_le.mp hdist).1
      have hinv : (1 + x)⁻¹ ≤ (1 + x) / 2 := by
        rw [inv_eq_one_div, div_le_div_iff₀ h1x_pos two_pos]; nlinarith
      linarith
  have ha_hi : a ≤ 2 := by
    have hsub := (abs_le.mp hdist).2
    have hinv : (1 + x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact (div_le_iff₀ h1x_pos).mpr (by linarith)
  have hmin_ge : (1 / 8 : ℝ) ≤ min (a ^ 2) (a ^ 3) :=
    le_min (by nlinarith) (by nlinarith [sq_nonneg a])
  have hmax_le : max (a ^ 2) (a ^ 3) ≤ 8 :=
    max_le (by nlinarith) (by nlinarith [sq_nonneg a])
  set d := Real.sqrt (∫ ω', X ω' ^ 2 ∂P) * Real.sqrt (n : ℝ)
  have hint_x := integrable_selfNormTruncScale_integrand hX hX2 n x
  have hint_t := integrable_selfNormTruncScale_integrand hX hX2 n t
  have harg : ∀ ω, (1 + t) * X ω / d = a * ((1 + x) * X ω / d) := fun ω ↦ by
    dsimp only [a]; field_simp [h1x_pos.ne']
  have hlower : (1 / 8 : ℝ) * selfNormTruncScale P X n x ≤ selfNormTruncScale P X n t := by
    rw [selfNormTruncScale_def, selfNormTruncScale_def]
    calc (1 / 8 : ℝ) * ((n : ℝ) * ∫ ω, selfNormTruncKernel ((1 + x) * X ω / d) ∂P)
        = (n : ℝ) * ∫ ω, (1 / 8 : ℝ) * selfNormTruncKernel ((1 + x) * X ω / d) ∂P := by
            rw [integral_const_mul]; ring
      _ ≤ (n : ℝ) * ∫ ω, selfNormTruncKernel ((1 + t) * X ω / d) ∂P :=
          mul_le_mul_of_nonneg_left (integral_mono (hint_x.const_mul _) hint_t fun ω ↦ by
            rw [harg ω]
            exact (mul_le_mul_of_nonneg_right hmin_ge (selfNormTruncKernel_nonneg _)).trans
              (selfNormTruncKernel_mul_bounds ha_pos _).1) (Nat.cast_nonneg n)
  have hupper : selfNormTruncScale P X n t ≤ 8 * selfNormTruncScale P X n x := by
    rw [selfNormTruncScale_def, selfNormTruncScale_def]
    calc (n : ℝ) * ∫ ω, selfNormTruncKernel ((1 + t) * X ω / d) ∂P
        ≤ (n : ℝ) * ∫ ω, 8 * selfNormTruncKernel ((1 + x) * X ω / d) ∂P :=
          mul_le_mul_of_nonneg_left (integral_mono hint_t (hint_x.const_mul _) fun ω ↦ by
            rw [harg ω]
            exact (selfNormTruncKernel_mul_bounds ha_pos _).2.trans
              (mul_le_mul_of_nonneg_right hmax_le (selfNormTruncKernel_nonneg _)))
            (Nat.cast_nonneg n)
      _ = 8 * ((n : ℝ) * ∫ ω, selfNormTruncKernel ((1 + x) * X ω / d) ∂P) := by
          rw [integral_const_mul]; ring
  exact ⟨by linarith, by linarith⟩

/-- Elementary Lyapunov inequality `(∫_D X^2)^3 ≤ (∫_D |X|^3)^2` on `D = {|X| ≤ t}`
for a probability measure `P`. -/
private lemma setIntegral_sq_cube_le_abs_cube_sq {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hX2 : Integrable (fun ω ↦ X ω ^ 2) P)
    {t : ℝ} (ht : 0 < t) :
    (∫ ω in {ω | |X ω| ≤ t}, X ω ^ 2 ∂P) ^ 3 ≤
      (∫ ω in {ω | |X ω| ≤ t}, |X ω| ^ 3 ∂P) ^ 2 := by
  set D : Set Ω := {ω | |X ω| ≤ t}
  have hD_meas : NullMeasurableSet D P :=
    (continuous_abs.measurable.comp_aemeasurable hX).nullMeasurable
      (measurableSet_le measurable_id measurable_const)
  set I2 := ∫ ω in D, X ω ^ 2 ∂P
  set I3 := ∫ ω in D, |X ω| ^ 3 ∂P
  have hI2_nn : 0 ≤ I2 := setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hI3_nn : 0 ≤ I3 :=
    setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) 3)
  have hf2 : Integrable (D.indicator fun ω ↦ X ω ^ 2) P :=
    hX2.integrableOn.integrable_indicator₀ hD_meas
  have hf3 : Integrable (D.indicator fun ω ↦ |X ω| ^ 3) P := by
    refine Integrable.mono' (hX2.const_mul t)
      (((continuous_abs.pow 3).measurable.comp_aemeasurable
        hX).aestronglyMeasurable.indicator₀ hD_meas) (Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ D
    · simp only [Set.indicator_of_mem hω, Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
      calc |X ω| ^ 3 = |X ω| * |X ω| ^ 2 := by ring
        _ ≤ t * |X ω| ^ 2 := mul_le_mul_of_nonneg_right hω (sq_nonneg _)
        _ = t * X ω ^ 2 := by rw [sq_abs]
    · simp only [Set.indicator_of_notMem hω, norm_zero]
      exact mul_nonneg ht.le (sq_nonneg _)
  have hkey : ∀ c : ℝ, 0 < c → I2 ≤ (2 / 3 : ℝ) * c⁻¹ * I3 + (1 / 3 : ℝ) * c ^ 2 := by
    intro c hc
    rw [show I2 = ∫ ω, D.indicator (fun ω ↦ X ω ^ 2) ω ∂P from (integral_indicator₀ hD_meas).symm,
      show I3 = ∫ ω, D.indicator (fun ω ↦ |X ω| ^ 3) ω ∂P from (integral_indicator₀ hD_meas).symm]
    calc ∫ ω, D.indicator (fun ω ↦ X ω ^ 2) ω ∂P
        ≤ ∫ ω, ((2 / 3 : ℝ) * c⁻¹ * D.indicator (fun ω ↦ |X ω| ^ 3) ω +
            (1 / 3 : ℝ) * c ^ 2) ∂P := by
          refine integral_mono hf2 ((hf3.const_mul _).add (integrable_const _)) fun ω ↦ ?_
          by_cases hω : ω ∈ D
          · simp only [Set.indicator_of_mem hω]
            have h3 : 3 * c * X ω ^ 2 ≤ 2 * |X ω| ^ 3 + c ^ 3 := by
              have hnn : 0 ≤ (|X ω| - c) ^ 2 * (2 * |X ω| + c) :=
                mul_nonneg (sq_nonneg _) (by linarith [abs_nonneg (X ω)])
              have halg : 2 * |X ω| ^ 3 + c ^ 3 - 3 * c * X ω ^ 2 =
                  (|X ω| - c) ^ 2 * (2 * |X ω| + c) := by rw [← sq_abs (X ω)]; ring
              linarith
            have hdiv := div_le_div_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 3 * c)
            have hlhs : 3 * c * X ω ^ 2 / (3 * c) = X ω ^ 2 := by field_simp [hc.ne']
            have hrhs : (2 * |X ω| ^ 3 + c ^ 3) / (3 * c) =
                (2 / 3 : ℝ) * c⁻¹ * |X ω| ^ 3 + (1 / 3 : ℝ) * c ^ 2 := by field_simp [hc.ne']
            linarith
          · simp only [Set.indicator_of_notMem hω]; positivity
      _ = (2 / 3 : ℝ) * c⁻¹ * (∫ ω, D.indicator (fun ω ↦ |X ω| ^ 3) ω ∂P) +
          (1 / 3 : ℝ) * c ^ 2 := by
        rw [integral_add (hf3.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
  by_cases hI3_zero : I3 = 0
  · have hI2_le0 : I2 ≤ 0 := by_contra fun hpos ↦ by
      push Not at hpos
      have hstep := hkey (Real.sqrt I2) (Real.sqrt_pos.mpr hpos)
      rw [hI3_zero, mul_zero, zero_add, Real.sq_sqrt hpos.le] at hstep
      linarith
    rw [le_antisymm hI2_le0 hI2_nn, hI3_zero]; norm_num
  · have hI3_pos : 0 < I3 := lt_of_le_of_ne hI3_nn (Ne.symm hI3_zero)
    set c := I3 ^ ((1 : ℝ) / 3)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hI3_pos _
    have hc3 : c ^ 3 = I3 := by
      dsimp only [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul hI3_pos.le]; norm_num
    have hstep := hkey c hc_pos
    rw [show (2 / 3 : ℝ) * c⁻¹ * I3 + (1 / 3 : ℝ) * c ^ 2 = c ^ 2 by
      rw [← hc3]; field_simp [hc_pos.ne']; ring] at hstep
    calc I2 ^ 3 ≤ (c ^ 2) ^ 3 := pow_le_pow_left₀ hI2_nn hstep 3
      _ = I3 ^ 2 := by rw [← hc3]; ring

/-- Sample-size lower bound under a small error budget `R_n(x) ≤ ρ ≤ 1 / 16`:
`(1 - ρ)^3 * (1 + x)^6 / R_n(x)^2 ≤ n` and `(1 + x)^6 < n`. -/
theorem selfNormTruncScale_sampleSize_lower {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hX2 : Integrable (fun ω ↦ X ω ^ 2) P)
    (hσ2 : 0 < ∫ ω, X ω ^ 2 ∂P) {n : ℕ} (hn : 1 ≤ n) {x ρ : ℝ} (hx : 0 ≤ x)
    (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 16) (hR : selfNormTruncScale P X n x ≤ ρ) :
    (1 - ρ) ^ 3 * (1 + x) ^ 6 / (selfNormTruncScale P X n x) ^ 2 ≤ (n : ℝ) ∧
      (1 + x) ^ 6 < (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hσ_pos : 0 < Real.sqrt (∫ ω, X ω ^ 2 ∂P) := Real.sqrt_pos.mpr hσ2
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h1x_pos : 0 < 1 + x := by linarith
  have hR_pos : 0 < selfNormTruncScale P X n x := selfNormTruncScale_pos hX hX2 hσ2 hn hx
  set σ := Real.sqrt (∫ ω, X ω ^ 2 ∂P)
  set t := σ * Real.sqrt (n : ℝ) / (1 + x)
  have ht_pos : 0 < t := div_pos (mul_pos hσ_pos hsqn_pos) h1x_pos
  have hD_meas : NullMeasurableSet {ω | |X ω| ≤ t} P :=
    (continuous_abs.measurable.comp_aemeasurable hX).nullMeasurable
      (measurableSet_le measurable_id measurable_const)
  have hDc_eq : {ω | |X ω| ≤ t}ᶜ = {ω | t < |X ω|} := by ext ω; simp [not_le]
  have hdecomp := selfNormTruncScale_eq_truncated_moments hX hX2 hσ2 hn hx
  dsimp only at hdecomp
  set I2_tail := ∫ ω in {ω | t < |X ω|}, X ω ^ 2 ∂P
  set I3_body := ∫ ω in {ω | |X ω| ≤ t}, |X ω| ^ 3 ∂P
  set I2_body := ∫ ω in {ω | |X ω| ≤ t}, X ω ^ 2 ∂P
  have hI2_tail_nn : 0 ≤ I2_tail :=
    setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hI3_body_nn : 0 ≤ I3_body :=
    setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) 3)
  have hI2_split : I2_body + I2_tail = σ ^ 2 := by
    rw [Real.sq_sqrt hσ2.le]
    dsimp only [I2_body, I2_tail]
    rw [← hDc_eq]
    exact integral_add_compl₀ hD_meas hX2
  have hbody_lower : (1 - ρ) * σ ^ 2 ≤ I2_body := by
    have h1 : ((1 + x) ^ 2 / σ ^ 2) * I2_tail ≤ selfNormTruncScale P X n x := by
      rw [hdecomp]
      exact mul_le_mul_of_nonneg_left
        (by linarith [mul_nonneg (inv_nonneg.mpr ht_pos.le) hI3_body_nn])
        (div_nonneg (sq_nonneg _) (sq_nonneg _))
    have h2 : I2_tail / σ ^ 2 ≤ ((1 + x) ^ 2 / σ ^ 2) * I2_tail := by
      rw [show I2_tail / σ ^ 2 = (1 / σ ^ 2) * I2_tail by ring]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg σ)) hI2_tail_nn
    have : I2_tail ≤ ρ * σ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hσ_pos)).mp (by linarith)
    linarith
  have hI3_sq_lower : (1 - ρ) ^ 3 * σ ^ 6 ≤ I3_body ^ 2 :=
    calc (1 - ρ) ^ 3 * σ ^ 6 = ((1 - ρ) * σ ^ 2) ^ 3 := by ring
      _ ≤ I2_body ^ 3 := pow_le_pow_left₀ (mul_nonneg (by linarith) (sq_nonneg σ)) hbody_lower 3
      _ ≤ I3_body ^ 2 := setIntegral_sq_cube_le_abs_cube_sq hX hX2 ht_pos
  have hR_ge_body : (1 + x) ^ 2 / σ ^ 2 * t⁻¹ * I3_body ≤ selfNormTruncScale P X n x := by
    have := mul_le_mul_of_nonneg_left (by linarith : t⁻¹ * I3_body ≤ I2_tail + t⁻¹ * I3_body)
      (div_nonneg (sq_nonneg (1 + x)) (sq_nonneg σ))
    linarith [hdecomp]
  have hR_sq_ge : ((1 + x) ^ 2 / σ ^ 2 * t⁻¹) ^ 2 * I3_body ^ 2 ≤
      (selfNormTruncScale P X n x) ^ 2 := by
    have hc : 0 ≤ (1 + x) ^ 2 / σ ^ 2 * t⁻¹ :=
      mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (inv_nonneg.mpr ht_pos.le)
    simpa [mul_pow] using pow_le_pow_left₀ (mul_nonneg hc hI3_body_nn) hR_ge_body 2
  have hcoeff_sq : ((1 + x) ^ 2 / σ ^ 2 * t⁻¹) ^ 2 * σ ^ 6 = (1 + x) ^ 6 / (n : ℝ) := by
    dsimp only [t]
    field_simp [hσ_pos.ne', hsqn_pos.ne', h1x_pos.ne']
    exact (Real.sq_sqrt hn_pos.le).symm
  have hmain : (1 - ρ) ^ 3 * (1 + x) ^ 6 / (n : ℝ) ≤ (selfNormTruncScale P X n x) ^ 2 :=
    calc (1 - ρ) ^ 3 * (1 + x) ^ 6 / (n : ℝ)
        = (1 - ρ) ^ 3 * ((1 + x) ^ 6 / (n : ℝ)) := by ring
      _ = ((1 + x) ^ 2 / σ ^ 2 * t⁻¹) ^ 2 * ((1 - ρ) ^ 3 * σ ^ 6) := by
          rw [← hcoeff_sq]; ring
      _ ≤ ((1 + x) ^ 2 / σ ^ 2 * t⁻¹) ^ 2 * I3_body ^ 2 :=
          mul_le_mul_of_nonneg_left hI3_sq_lower (sq_nonneg _)
      _ ≤ (selfNormTruncScale P X n x) ^ 2 := hR_sq_ge
  have hbound1 : (1 - ρ) ^ 3 * (1 + x) ^ 6 / (selfNormTruncScale P X n x) ^ 2 ≤ (n : ℝ) := by
    rw [div_le_iff₀ (sq_pos_of_pos hR_pos)]; linarith [(div_le_iff₀ hn_pos).mp hmain]
  refine ⟨hbound1, ?_⟩
  have hratio : (1 : ℝ) < (1 - ρ) ^ 3 / (selfNormTruncScale P X n x) ^ 2 := by
    rw [one_lt_div (sq_pos_of_pos hR_pos)]
    nlinarith [pow_le_pow_left₀ hR_pos.le hR 2]
  calc (1 + x) ^ 6 = 1 * (1 + x) ^ 6 := by ring
    _ < ((1 - ρ) ^ 3 / (selfNormTruncScale P X n x) ^ 2) * (1 + x) ^ 6 :=
        mul_lt_mul_of_pos_right hratio (pow_pos h1x_pos 6)
    _ = (1 - ρ) ^ 3 * (1 + x) ^ 6 / (selfNormTruncScale P X n x) ^ 2 := by ring
    _ ≤ (n : ℝ) := hbound1

/-- Finite-third-moment asymptotic at threshold `0`:
`√n * R_n(0) → (∫ |X|^3) / (√(∫ X^2))^3` as `n → ∞`. -/
theorem tendsto_sqrt_mul_selfNormTruncScale_zero {P : Measure Ω} {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hX3 : Integrable (fun ω ↦ |X ω| ^ 3) P)
    (hσ2 : 0 < ∫ ω, X ω ^ 2 ∂P) :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * selfNormTruncScale P X n 0) atTop
      (nhds ((∫ ω, |X ω| ^ 3 ∂P) / (Real.sqrt (∫ ω, X ω ^ 2 ∂P)) ^ 3)) := by
  set σ := Real.sqrt (∫ ω, X ω ^ 2 ∂P)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ2
  set G : ℕ → Ω → ℝ := fun n ω ↦
    (|X ω| ^ 3 / σ ^ 3) * min 1 (σ * Real.sqrt (n : ℝ) / |X ω|)
  have hEq : (fun n : ℕ ↦ Real.sqrt (n : ℝ) * selfNormTruncScale P X n 0) =ᶠ[atTop]
      (fun n : ℕ ↦ ∫ ω, G n ω ∂P) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    rw [selfNormTruncScale_def, ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [G]
    rw [selfNormTruncKernel_def, add_zero, one_mul]
    by_cases hX0 : X ω = 0
    · simp [hX0]
    · have habs_pos : 0 < |X ω| := abs_pos.mpr hX0
      have hsqn3 : Real.sqrt (n : ℝ) * (n : ℝ) = Real.sqrt (n : ℝ) ^ 3 := by
        calc Real.sqrt (n : ℝ) * (n : ℝ)
            = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) ^ 2 := by rw [Real.sq_sqrt hn_pos.le]
          _ = Real.sqrt (n : ℝ) ^ 3 := by ring
      have hmin : min |X ω / (σ * Real.sqrt (n : ℝ))| 1 =
          (|X ω| / (σ * Real.sqrt (n : ℝ))) * min 1 (σ * Real.sqrt (n : ℝ) / |X ω|) := by
        rw [abs_div, abs_of_pos (mul_pos hσ_pos hsqn_pos),
          mul_min_of_nonneg _ _ (div_nonneg habs_pos.le (mul_pos hσ_pos hsqn_pos).le),
          mul_one, div_mul_div_cancel₀ (mul_pos hσ_pos hsqn_pos).ne', div_self habs_pos.ne']
      rw [hmin, ← sq_abs (X ω / (σ * Real.sqrt (n : ℝ))), abs_div,
        abs_of_pos (mul_pos hσ_pos hsqn_pos), hsqn3]
      field_simp [hσ_pos.ne', hsqn_pos.ne', habs_pos.ne']
  rw [tendsto_congr' hEq, (integral_div (σ ^ 3) _).symm]
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ |X ω| ^ 3 / σ ^ 3) ?_
    (hX3.div_const (σ ^ 3)) ?_ ?_
  · refine fun n ↦ ?_
    have h1 : AEMeasurable (fun ω ↦ |X ω| ^ 3 / σ ^ 3) P :=
      ((continuous_abs.pow 3).div_const _).measurable.comp_aemeasurable hX
    have h2 : AEMeasurable (fun ω ↦ min 1 (σ * Real.sqrt (n : ℝ) / |X ω|)) P :=
      aemeasurable_const.min
        (aemeasurable_const.div (continuous_abs.measurable.comp_aemeasurable hX))
    exact (h1.mul h2).aestronglyMeasurable
  · refine fun n ↦ Eventually.of_forall fun ω ↦ ?_
    dsimp only [G]
    have hc : 0 ≤ |X ω| ^ 3 / σ ^ 3 :=
      div_nonneg (pow_nonneg (abs_nonneg _) 3) (pow_nonneg hσ_pos.le 3)
    rw [Real.norm_of_nonneg (mul_nonneg hc (le_min zero_le_one
      (div_nonneg (mul_nonneg hσ_pos.le (Real.sqrt_nonneg _)) (abs_nonneg _))))]
    exact mul_le_of_le_one_right hc (min_le_left _ _)
  · refine Eventually.of_forall fun ω ↦ ?_
    dsimp only [G]
    by_cases hX0 : X ω = 0
    · simp [hX0]
    · have habs_pos : 0 < |X ω| := abs_pos.mpr hX0
      have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          tendsto_natCast_atTop_atTop).congr fun n ↦ (Real.sqrt_eq_rpow (n : ℝ)).symm
      have htend : Tendsto (fun n : ℕ ↦ σ * Real.sqrt (n : ℝ) / |X ω|) atTop atTop :=
        (Tendsto.const_mul_atTop (div_pos hσ_pos habs_pos) hsqrt).congr fun n ↦ by ring
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [htend.eventually_ge_atTop 1] with n hn
      rw [min_eq_left hn, mul_one]

end TruncScaleProperties

/-! ### Deterministic Cauchy–Schwarz deletion lemma for finite samples -/

section CauchySchwarzDeletion

/-- Maximum of nonempty prefix sums `max_{1 ≤ k ≤ n} ∑_{i < k} x i` for `x : Fin n → ℝ`
(with convention `0` for `n = 0`). -/
def finPartialSumMax : {n : ℕ} → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | m + 1, x =>
    (Finset.Icc 1 (m + 1)).sup' (Finset.nonempty_Icc.mpr (Nat.succ_pos m))
      (fun k ↦ ∑ i : Fin (m + 1) with i.val < k, x i)

@[simp, grind =] theorem finPartialSumMax_zero (x : Fin 0 → ℝ) : finPartialSumMax x = 0 := rfl

/-- Definitional expansion of `finPartialSumMax` for positive sample size `m + 1`. -/
theorem finPartialSumMax_def {m : ℕ} (x : Fin (m + 1) → ℝ) :
    finPartialSumMax x =
      (Finset.Icc 1 (m + 1)).sup' (Finset.nonempty_Icc.mpr (Nat.succ_pos m))
        (fun k ↦ ∑ i : Fin (m + 1) with i.val < k, x i) := rfl

/-- Characterization of `y ≤ finPartialSumMax x` for positive sample size `1 ≤ n`. -/
theorem le_finPartialSumMax_iff {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (y : ℝ) :
    y ≤ finPartialSumMax x ↔
      ∃ k ∈ Finset.Icc 1 n, y ≤ ∑ i : Fin n with i.val < k, x i := by
  cases n with
  | zero => omega
  | succ m => exact Finset.le_sup'_iff (Finset.nonempty_Icc.mpr (Nat.succ_pos m))

/-- Self-normalizing scale `√(∑ i, x i ^ 2)` for a finite sample `x : Fin n → ℝ`. -/
noncomputable def finSelfNormScale {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, x i ^ 2)

/-- Definitional expansion of `finSelfNormScale`. -/
theorem finSelfNormScale_def {n : ℕ} (x : Fin n → ℝ) :
    finSelfNormScale x = Real.sqrt (∑ i : Fin n, x i ^ 2) := rfl

/-- `finSelfNormScale` is nonnegative. -/
theorem finSelfNormScale_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ finSelfNormScale x :=
  Real.sqrt_nonneg _

private lemma two_dim_cauchy_schwarz_sqrt {t j v2 z2 : ℝ} (ht : 0 ≤ t) (hj : 0 ≤ j)
    (hjt : j ≤ t ^ 2) (hv : 0 ≤ v2) (hz : 0 ≤ z2) :
    Real.sqrt (t ^ 2 - j) * Real.sqrt v2 + Real.sqrt j * Real.sqrt z2 ≤
      t * Real.sqrt (v2 + z2) := by
  have h1 := Real.sq_sqrt (sub_nonneg.mpr hjt)
  have h2 := Real.sq_sqrt hj
  have h3 := Real.sq_sqrt hv
  have h4 := Real.sq_sqrt hz
  have h5 := Real.sq_sqrt (add_nonneg hv hz)
  have hlhs : (t * Real.sqrt (v2 + z2)) ^ 2 -
      (Real.sqrt (t ^ 2 - j) * Real.sqrt v2 + Real.sqrt j * Real.sqrt z2) ^ 2 =
      (Real.sqrt (t ^ 2 - j) * Real.sqrt z2 - Real.sqrt j * Real.sqrt v2) ^ 2 := by
    rw [mul_pow, h5, add_sq, sub_sq, mul_pow, mul_pow, mul_pow, mul_pow, h1, h2, h3, h4]; ring
  exact le_of_sq_le_sq (by linarith [sq_nonneg (Real.sqrt (t ^ 2 - j) * Real.sqrt z2 -
    Real.sqrt j * Real.sqrt v2)]) (mul_nonneg ht (Real.sqrt_nonneg _))

/-- Deterministic Cauchy–Schwarz deletion lemma:
if some nonempty prefix sum of `x : Fin n → ℝ` reaches `t * √(∑ x_i^2)` and we delete a
proper subset `I` of indices with `|I| ≤ t^2`, then there exists a prefix containing at
least one retained index whose retained partial sum reaches
`√(t^2 - |I|) * √(∑_{i ∉ I} x_i^2)`. -/
theorem exists_retained_partialSum_ge_of_delete {n : ℕ} (x : Fin n → ℝ) {t : ℝ}
    (ht : 0 ≤ t) {I : Finset (Fin n)} (hI_lt : I.card < n) (hI_le : (I.card : ℝ) ≤ t ^ 2)
    (hcross : ∃ k ∈ Finset.Icc 1 n,
      t * Real.sqrt (∑ i : Fin n, x i ^ 2) ≤ ∑ i : Fin n with i.val < k, x i) :
    ∃ k ∈ Finset.Icc 1 n,
      (∃ i : Fin n, i.val < k ∧ i ∉ I) ∧
      Real.sqrt (t ^ 2 - (I.card : ℝ)) * Real.sqrt (∑ i ∈ Finset.univ \ I, x i ^ 2) ≤
        ∑ i ∈ (Finset.univ \ I).filter (fun i ↦ i.val < k), x i := by
  set R : Finset (Fin n) := Finset.univ \ I
  have hR_card : R.card = n - I.card := by
    dsimp only [R]; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hR_ne : R.Nonempty := Finset.card_pos.mp (by omega)
  set v2 : ℝ := ∑ i ∈ R, x i ^ 2
  set z2 : ℝ := ∑ i ∈ I, x i ^ 2
  have hv2_nn : 0 ≤ v2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hz2_nn : 0 ≤ z2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have htotal : ∑ i : Fin n, x i ^ 2 = v2 + z2 := (Finset.sum_sdiff (Finset.subset_univ I)).symm
  by_cases hv2_zero : v2 = 0
  · obtain ⟨i₀, hi₀⟩ := hR_ne
    refine ⟨n, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
      ⟨i₀, i₀.isLt, (Finset.mem_sdiff.mp hi₀).2⟩, ?_⟩
    have hx0 : ∀ i ∈ R, x i = 0 := fun i hi ↦ sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hv2_zero i hi
    rw [hv2_zero, Real.sqrt_zero, mul_zero,
      Finset.sum_eq_zero fun i hi ↦ hx0 i (Finset.mem_filter.mp hi).1]
  · have hv2_pos : 0 < v2 := lt_of_le_of_ne hv2_nn (Ne.symm hv2_zero)
    obtain ⟨k, hk_mem, hk_ge⟩ := hcross
    set R_k : Finset (Fin n) := R.filter (fun i ↦ i.val < k)
    set I_k : Finset (Fin n) := I.filter (fun i ↦ i.val < k)
    have hsplit : ∑ i : Fin n with i.val < k, x i = (∑ i ∈ R_k, x i) + (∑ i ∈ I_k, x i) := by
      have hunion : R_k ∪ I_k = Finset.univ.filter (fun i : Fin n ↦ i.val < k) := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
          true_and, R_k, I_k, R]; tauto
      rw [← hunion, Finset.sum_union
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) Finset.sdiff_disjoint)]
    have hcs_del : ∑ i ∈ I_k, x i ≤ Real.sqrt (I.card : ℝ) * Real.sqrt z2 := by
      have h1 : (∑ i ∈ I_k, x i) ^ 2 ≤ (I_k.card : ℝ) * ∑ i ∈ I_k, x i ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq I_k (fun _ ↦ (1 : ℝ)) x
      have hsq : (∑ i ∈ I_k, x i) ^ 2 ≤ (Real.sqrt (I.card : ℝ) * Real.sqrt z2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hz2_nn]
        exact h1.trans (mul_le_mul
          (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _))
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have h2d := two_dim_cauchy_schwarz_sqrt ht (Nat.cast_nonneg I.card) hI_le hv2_nn hz2_nn
    have hret_ge : Real.sqrt (t ^ 2 - (I.card : ℝ)) * Real.sqrt v2 ≤ ∑ i ∈ R_k, x i := by
      rw [htotal, hsplit] at hk_ge; linarith
    by_cases hRk_ne : R_k.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hRk_ne
      have hi₀' := Finset.mem_filter.mp hi₀
      exact ⟨k, hk_mem, ⟨i₀, hi₀'.2, (Finset.mem_sdiff.mp hi₀'.1).2⟩, hret_ge⟩
    · exfalso
      rw [Finset.not_nonempty_iff_eq_empty] at hRk_ne
      rcases Nat.eq_zero_or_pos I.card with hI0 | hIpos
      · have hI_empty : I = ∅ := Finset.card_eq_zero.mp hI0
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem).1
        have h0 : (⟨0, by omega⟩ : Fin n) ∈ R_k := by
          simp only [R_k, R, hI_empty, Finset.sdiff_empty, Finset.mem_filter, Finset.mem_univ,
            true_and]; omega
        rw [hRk_ne] at h0; exact Finset.notMem_empty _ h0
      · have hR0 : ∑ i ∈ R_k, x i = 0 := by rw [hRk_ne, Finset.sum_empty]
        have hsqrt0 : Real.sqrt (t ^ 2 - (I.card : ℝ)) = 0 := by
          nlinarith [Real.sqrt_nonneg (t ^ 2 - (I.card : ℝ)), Real.sqrt_pos.mpr hv2_pos]
        have ht_eq : t = Real.sqrt (I.card : ℝ) := by
          have := (Real.sqrt_eq_zero (sub_nonneg.mpr hI_le)).mp hsqrt0
          rw [show (I.card : ℝ) = t ^ 2 by linarith, Real.sqrt_sq ht]
        rw [htotal, hsplit, hR0, zero_add, ht_eq] at hk_ge
        have hstrict : Real.sqrt (I.card : ℝ) * Real.sqrt z2 <
            Real.sqrt (I.card : ℝ) * Real.sqrt (v2 + z2) :=
          mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hz2_nn (by linarith))
            (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hIpos))
        linarith

private lemma card_fin_filter_lt {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter (fun r : Fin m ↦ r.val < k)).card = k := by
  have hbij : (Finset.univ.filter (fun r : Fin m ↦ r.val < k)).card = (Finset.range k).card :=
    Finset.card_nbij (fun r ↦ r.val)
      (fun _ hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
  rw [hbij, Finset.card_range]

/-- Order-preserving reindexing corollary of the Cauchy–Schwarz deletion lemma:
writing `e : Fin (n - I.card) ↪o Fin n` for the canonical increasing enumeration of the retained
indices `Finset.univ \ I`, the crossing event `t * finSelfNormScale x ≤ finPartialSumMax x`
implies `√(t^2 - |I|) * finSelfNormScale (x ∘ e) ≤ finPartialSumMax (x ∘ e)`. -/
theorem finPartialSumMax_delete_le {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t)
    {I : Finset (Fin n)} (hI_lt : I.card < n) (hI_le : (I.card : ℝ) ≤ t ^ 2)
    (hcross : t * finSelfNormScale x ≤ finPartialSumMax x) :
    let hcard : (Finset.univ \ I).card = n - I.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    let e : Fin (n - I.card) ↪o Fin n := (Finset.univ \ I).orderEmbOfFin hcard
    Real.sqrt (t ^ 2 - (I.card : ℝ)) * finSelfNormScale (x ∘ e) ≤
      finPartialSumMax (x ∘ e) := by
  intro hcard e
  have hcross' : ∃ k ∈ Finset.Icc 1 n,
      t * Real.sqrt (∑ i : Fin n, x i ^ 2) ≤ ∑ i : Fin n with i.val < k, x i := by
    rw [finSelfNormScale_def] at hcross; exact (le_finPartialSumMax_iff (by omega) x _).mp hcross
  obtain ⟨k, _, ⟨i₀, hi₀_lt, hi₀_notI⟩, hret⟩ :=
    exists_retained_partialSum_ge_of_delete x ht hI_lt hI_le hcross'
  set S : Finset (Fin (n - I.card)) := Finset.univ.filter (fun r ↦ (e r).val < k)
  set m : ℕ := S.card
  have hS_ne : S.Nonempty := by
    have : i₀ ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin (Finset.univ \ I) hcard]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi₀_notI⟩
    obtain ⟨r₀, hr₀⟩ := this
    exact ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀.symm ▸ hi₀_lt⟩⟩
  have hm_pos : 1 ≤ m := Finset.card_pos.mpr hS_ne
  have hm_le : m ≤ n - I.card := (Finset.card_le_univ S).trans_eq (Fintype.card_fin _)
  have hS_eq : S = Finset.univ.filter (fun r : Fin (n - I.card) ↦ r.val < m) := by
    refine Finset.eq_of_subset_of_card_le (fun r hr ↦ ?_) (by rw [card_fin_filter_lt hm_le])
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hsub : Finset.univ.filter (fun s : Fin (n - I.card) ↦ s.val < r.val + 1) ⊆ S := by
      intro s hs
      have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_filter.mp hs).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_lt (e.monotone hsr) (Finset.mem_filter.mp hr).2⟩
    have hcle := Finset.card_le_card hsub
    rw [card_fin_filter_lt (Nat.succ_le_of_lt r.isLt)] at hcle
    omega
  have hsq_eq : ∑ r : Fin (n - I.card), (x ∘ e) r ^ 2 = ∑ i ∈ Finset.univ \ I, x i ^ 2 := by
    rw [← Finset.image_orderEmbOfFin_univ (Finset.univ \ I) hcard,
      Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]; rfl
  have hpref_eq : ∑ r : Fin (n - I.card) with r.val < m, (x ∘ e) r =
      ∑ i ∈ (Finset.univ \ I).filter (fun i ↦ i.val < k), x i := by
    rw [← hS_eq]
    have himg : S.image e = (Finset.univ \ I).filter (fun i ↦ i.val < k) := by
      ext i; simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨r, hr, h⟩ ↦ h ▸ ⟨Finset.orderEmbOfFin_mem _ hcard r, hr⟩, fun ⟨hiR, hik⟩ ↦ ?_⟩
      obtain ⟨r, rfl⟩ : i ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin (Finset.univ \ I) hcard]; exact hiR
      exact ⟨r, hik, rfl⟩
    rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]; rfl
  rw [le_finPartialSumMax_iff (by omega)]
  refine ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, ?_⟩
  rw [finSelfNormScale_def, hsq_eq, hpref_eq]
  exact hret

end CauchySchwarzDeletion

/-! ### Nontrivial Rademacher witness -/

section RademacherWitness

/-- Explicit Rademacher witness verifying all moment, integrability, positivity, and
truncated-scale hypotheses simultaneously on `TauCeti.Probability.rademacherMeasure`. -/
theorem selfNormTruncScale_rademacher_witness :
    let P := TauCeti.Probability.rademacherMeasure
    IsProbabilityMeasure P ∧
      AEMeasurable (id : ℝ → ℝ) P ∧
      Integrable (fun ω : ℝ ↦ ω ^ 2) P ∧
      0 < ∫ ω : ℝ, ω ^ 2 ∂P ∧
      Integrable (fun ω : ℝ ↦ |ω| ^ (3 : ℝ)) P ∧
      selfNormTruncScale P id 1 0 = 1 := by
  intro P
  refine ⟨inferInstance, aemeasurable_id, TauCeti.Probability.integrable_rademacherMeasure _,
    ?_, TauCeti.Probability.integrable_rademacherMeasure _, ?_⟩
  · rw [TauCeti.Probability.integral_rademacherMeasure]; norm_num
  · rw [selfNormTruncScale_def]
    have hvar : ∫ ω : ℝ, (id ω) ^ 2 ∂P = 1 := by
      rw [TauCeti.Probability.integral_rademacherMeasure]; norm_num
    rw [hvar, TauCeti.Probability.integral_rademacherMeasure]
    simp [selfNormTruncKernel]; norm_num

end RademacherWitness

end ProbabilityTheory
