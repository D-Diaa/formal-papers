module

public import PaperLib.Probability.RandomAssignment.Cavity

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Existence, Uniqueness, and Monotone Iteration for the Truncated Cavity Equation

This module establishes the analytic fixed-point core of Wästlund's replica-symmetry theorem for
all pseudo-dimensions $d \ge 1$ and truncation levels $\lambda > 0$:

1. Antitonicity, continuity, and strict antitonicity of the truncated cavity operator
   `truncatedCavityOp d lam` on $[-\lambda, \lambda]$.
2. Monotone lower/upper iterates `cavityLowerIter` and `cavityUpperIter` converging pointwise to a
   coupled pair $(a, b)$ satisfying $a = T_{d,\lambda} b$ and $b = T_{d,\lambda} a$.
3. Pointwise uniqueness $a = b$ on $[-\lambda, \lambda]$ via a symmetric Tonelli quantile identity
   on $(0, 1)^2$, yielding existence and uniqueness of `IsTruncatedCavitySolution d lam` uniformly
   across all $d \ge 1$.
4. Exact double-integral representation of `truncatedCavityEntropy` and convergence of the
   monotone iterates' double integrals.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace ProbabilityTheory

section OperatorProperties

/-- Kernel $u \mapsto \mathbf{1}_{[0, \infty)}(u) \cdot d u^{d - 1}$ appearing in the truncated
cavity operator. -/
noncomputable def cavityKernel (d : ℝ) (u : ℝ) : ℝ :=
  (Ici (0 : ℝ)).indicator (fun t ↦ d * t ^ (d - 1)) u

lemma cavityKernel_nonneg {d : ℝ} (hd : 1 ≤ d) (u : ℝ) : 0 ≤ cavityKernel d u := by
  unfold cavityKernel
  by_cases hu : 0 ≤ u
  · rw [indicator_of_mem (mem_Ici.mpr hu)]
    exact mul_nonneg (zero_le_one.trans hd) (rpow_nonneg hu _)
  · rw [indicator_of_notMem (mt mem_Ici.mp hu)]

lemma cavityKernel_of_nonneg {d u : ℝ} (hu : 0 ≤ u) :
    cavityKernel d u = d * u ^ (d - 1) := by
  unfold cavityKernel
  rw [indicator_of_mem (mem_Ici.mpr hu)]

lemma cavityKernel_of_neg {d u : ℝ} (hu : u < 0) :
    cavityKernel d u = 0 := by
  unfold cavityKernel
  rw [indicator_of_notMem (fun h ↦ not_lt_of_ge (mem_Ici.mp h) hu)]

lemma cavityKernel_mono {d : ℝ} (hd : 1 ≤ d) : Monotone (cavityKernel d) := by
  intro u₁ u₂ hle
  by_cases h1 : 0 ≤ u₁
  · have h2 : 0 ≤ u₂ := h1.trans hle
    rw [cavityKernel_of_nonneg h1, cavityKernel_of_nonneg h2]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow h1 hle (sub_nonneg.mpr hd)) (zero_le_one.trans hd)
  · rw [cavityKernel_of_neg (lt_of_not_ge h1)]
    exact cavityKernel_nonneg hd u₂

lemma cavityKernel_le_bound {d M u : ℝ} (hd : 1 ≤ d) (hM : 0 ≤ M) (hu : u ≤ M) :
    cavityKernel d u ≤ d * M ^ (d - 1) := by
  calc cavityKernel d u ≤ cavityKernel d M := cavityKernel_mono hd hu
    _ = d * M ^ (d - 1) := cavityKernel_of_nonneg hM

lemma measurable_cavityKernel (d : ℝ) : Measurable (cavityKernel d) :=
  (measurable_const.mul (measurable_id.pow_const (d - 1))).indicator measurableSet_Ici

/-- Exact integral of $t \mapsto d (x + t)^{d - 1}$ over $[a, b]$ when $a \le b$ and $d \ge 1$. -/
lemma setIntegral_cavityKernel_Icc {d x a b : ℝ} (hd : 1 ≤ d) (hab : a ≤ b) :
    ∫ t in Icc a b, d * (x + t) ^ (d - 1) = (x + b) ^ d - (x + a) ^ d := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun w : ℝ ↦ (x + w) ^ d) (d * (x + t) ^ (d - 1)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun w : ℝ ↦ x + w) 1 t := (hasDerivAt_id t).const_add x
    convert h1.rpow_const (Or.inr hd) using 1
    ring
  have hcont : ContinuousOn (fun t : ℝ ↦ d * (x + t) ^ (d - 1)) (uIcc a b) :=
    (continuous_const.mul ((continuous_const.add continuous_id).rpow_const
      fun _ ↦ Or.inr (sub_nonneg.mpr hd))).continuousOn
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)

/-- Single-integral representation of $(\max(x + y, 0))^d$ for $d \ge 1$ and
$x, y \in [-\lambda, \lambda]$. -/
theorem rpow_max_eq_integral {d lam x y : ℝ} (hd : 1 ≤ d)
    (_hx : x ∈ Icc (-lam) lam) (hy : y ∈ Icc (-lam) lam) :
    (max (x + y) 0) ^ d =
      ∫ t in Icc (-x) lam, (Iic y).indicator (fun t ↦ d * (x + t) ^ (d - 1)) t := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  by_cases hxy : y ≤ -x
  · rw [max_eq_right (by linarith), zero_rpow hd_pos.ne']
    symm
    refine integral_eq_zero_of_ae ?_
    have hne : ∀ᵐ t ∂volume.restrict (Icc (-x) lam), t ≠ -x := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (-x))] with t ht _
      exact ht
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with t ht htn
    exact indicator_of_notMem (fun hty ↦ htn (le_antisymm ((mem_Iic.mp hty).trans hxy) ht.1)) _
  · push Not at hxy
    rw [max_eq_left (by linarith)]
    have hsplit : Icc (-x) lam = Icc (-x) y ∪ Ioc y lam :=
      (Icc_union_Ioc_eq_Icc hxy.le hy.2).symm
    have hdisj : Disjoint (Icc (-x) y) (Ioc y lam) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
    have hcont : ContinuousOn (fun t : ℝ ↦ d * (x + t) ^ (d - 1)) (Icc (-x) y) :=
      (continuous_const.mul ((continuous_const.add continuous_id).rpow_const
        fun _ ↦ Or.inr (sub_nonneg.mpr hd))).continuousOn
    have heq1 : EqOn (fun t ↦ (Iic y).indicator (fun t ↦ d * (x + t) ^ (d - 1)) t)
        (fun t ↦ d * (x + t) ^ (d - 1)) (Icc (-x) y) := fun t ht ↦
      indicator_of_mem (mem_Iic.mpr ht.2) (fun t ↦ d * (x + t) ^ (d - 1))
    have hint1 : IntegrableOn
        (fun t ↦ (Iic y).indicator (fun t ↦ d * (x + t) ^ (d - 1)) t) (Icc (-x) y) volume :=
      hcont.integrableOn_Icc.congr_fun heq1.symm measurableSet_Icc
    have hzero2 : EqOn (fun t ↦ (Iic y).indicator (fun t ↦ d * (x + t) ^ (d - 1)) t)
        (fun _ ↦ 0) (Ioc y lam) := fun t ht ↦
      indicator_of_notMem (fun h ↦ not_lt_of_ge (mem_Iic.mp h) ht.1) _
    have hint2 : IntegrableOn
        (fun t ↦ (Iic y).indicator (fun t ↦ d * (x + t) ^ (d - 1)) t) (Ioc y lam) volume :=
      (integrableOn_zero (s := Ioc y lam)).congr_fun hzero2.symm measurableSet_Ioc
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hint1 hint2,
      setIntegral_congr_fun measurableSet_Ioc hzero2, integral_zero, add_zero,
      setIntegral_congr_fun measurableSet_Icc heq1,
      setIntegral_cavityKernel_Icc hd hxy.le, add_neg_cancel,
      zero_rpow hd_pos.ne', sub_zero]

/-- Indicator version of `rpow_max_eq_integral` over $[-\lambda, \lambda]$. -/
theorem rpow_max_eq_integral_Icc {d lam x y : ℝ} (hd : 1 ≤ d)
    (hx : x ∈ Icc (-lam) lam) (hy : y ∈ Icc (-lam) lam) :
    (max (x + y) 0) ^ d =
      ∫ t in Icc (-lam) lam, (Iic y).indicator (fun t ↦ cavityKernel d (x + t)) t := by
  rw [rpow_max_eq_integral hd hx hy]
  have hsplit : Icc (-lam) lam = Ico (-lam) (-x) ∪ Icc (-x) lam :=
    (Ico_union_Icc_eq_Icc (by linarith [hx.2]) (by linarith [hx.1])).symm
  have hdisj : Disjoint (Ico (-lam) (-x)) (Icc (-x) lam) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  have hzero1 : EqOn (fun t ↦ (Iic y).indicator (fun t ↦ cavityKernel d (x + t)) t)
      (fun _ ↦ 0) (Ico (-lam) (-x)) := fun t ht ↦ by
    dsimp only
    by_cases hty : t ≤ y
    · rw [indicator_of_mem (mem_Iic.mpr hty), cavityKernel_of_neg (by linarith [ht.2])]
    · rw [indicator_of_notMem (mt mem_Iic.mp hty)]
  have hint1 : IntegrableOn (fun t ↦ (Iic y).indicator (fun t ↦ cavityKernel d (x + t)) t)
      (Ico (-lam) (-x)) volume :=
    (integrableOn_zero (s := Ico (-lam) (-x))).congr_fun hzero1.symm measurableSet_Ico
  have hcont : ContinuousOn (fun t : ℝ ↦ d * (x + t) ^ (d - 1)) (Icc (-x) lam) :=
    (continuous_const.mul ((continuous_const.add continuous_id).rpow_const
      fun _ ↦ Or.inr (sub_nonneg.mpr hd))).continuousOn
  have heq2 : EqOn (fun t ↦ (Iic y).indicator (fun t ↦ cavityKernel d (x + t)) t)
      (fun t ↦ (Iic y).indicator (fun t ↦ d * (x + t) ^ (d - 1)) t) (Icc (-x) lam) :=
    fun t ht ↦ by
      dsimp only
      by_cases hty : t ≤ y
      · rw [indicator_of_mem (mem_Iic.mpr hty), indicator_of_mem (mem_Iic.mpr hty),
          cavityKernel_of_nonneg (by linarith [ht.1])]
      · rw [indicator_of_notMem (mt mem_Iic.mp hty), indicator_of_notMem (mt mem_Iic.mp hty)]
  have hint2 : IntegrableOn (fun t ↦ (Iic y).indicator (fun t ↦ cavityKernel d (x + t)) t)
      (Icc (-x) lam) volume :=
    (hcont.integrableOn_Icc.indicator measurableSet_Iic).congr_fun heq2.symm measurableSet_Icc
  rw [hsplit, setIntegral_union hdisj measurableSet_Icc hint1 hint2,
    setIntegral_congr_fun measurableSet_Ico hzero1, integral_zero, zero_add,
    setIntegral_congr_fun measurableSet_Icc heq2]

/-- Exact double-integral representation of $\frac{d}{d + 1} (\max(x + y, 0))^{d + 1}$ for
$d \ge 1$ and $x, y \in [-\lambda, \lambda]$. -/
theorem rpow_add_one_max_eq_double_integral {d lam x y : ℝ} (hd : 1 ≤ d)
    (hx : x ∈ Icc (-lam) lam) (hy : y ∈ Icc (-lam) lam) :
    (d / (d + 1)) * (max (x + y) 0) ^ (d + 1) =
      d * ∫ s in Icc (-lam) lam, ∫ t in Icc (-lam) lam,
        (Iic x).indicator (fun s ↦ (Iic y).indicator (fun t ↦ cavityKernel d (s + t)) t) s := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  have hd1_pos : 0 < d + 1 := by linarith
  have hinner : EqOn
      (fun s ↦ ∫ t in Icc (-lam) lam,
        (Iic x).indicator (fun s ↦ (Iic y).indicator (fun t ↦ cavityKernel d (s + t)) t) s)
      (fun s ↦ (Iic x).indicator (fun s ↦ (max (s + y) 0) ^ d) s) (Icc (-lam) lam) :=
    fun s hs ↦ by
      dsimp only
      by_cases hsx : s ≤ x
      · rw [indicator_of_mem (mem_Iic.mpr hsx)]
        have hind : (fun t ↦ (Iic x).indicator
            (fun s ↦ (Iic y).indicator (fun t ↦ cavityKernel d (s + t)) t) s) =
            fun t ↦ (Iic y).indicator (fun t ↦ cavityKernel d (s + t)) t := by
          ext t; exact indicator_of_mem (mem_Iic.mpr hsx) _
        rw [hind, ← rpow_max_eq_integral_Icc hd hs hy]
      · simp [indicator_of_notMem (mt mem_Iic.mp hsx)]
  rw [setIntegral_congr_fun measurableSet_Icc hinner]
  have h1 : (max (x + y) 0) ^ (d + 1) / (d + 1) =
      ∫ s in Icc (-lam) lam, (Iic x).indicator (fun s ↦ (max (s + y) 0) ^ d) s := by
    have hsplit : Icc (-lam) lam = Icc (-lam) x ∪ Ioc x lam :=
      (Icc_union_Ioc_eq_Icc hx.1 hx.2).symm
    have hdisj : Disjoint (Icc (-lam) x) (Ioc x lam) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
    have hcont_pow : Continuous (fun s : ℝ ↦ (max (s + y) 0) ^ d) :=
      ((continuous_id.add continuous_const).max continuous_const).rpow_const
        fun _ ↦ Or.inr hd_pos.le
    have heq1 : EqOn (fun s ↦ (Iic x).indicator (fun s ↦ (max (s + y) 0) ^ d) s)
        (fun s ↦ (max (s + y) 0) ^ d) (Icc (-lam) x) := fun s hs ↦
      indicator_of_mem (mem_Iic.mpr hs.2) (fun s ↦ (max (s + y) 0) ^ d)
    have hint1 : IntegrableOn (fun s ↦ (Iic x).indicator (fun s ↦ (max (s + y) 0) ^ d) s)
        (Icc (-lam) x) volume :=
      hcont_pow.continuousOn.integrableOn_Icc.congr_fun heq1.symm measurableSet_Icc
    have hzero2 : EqOn (fun s ↦ (Iic x).indicator (fun s ↦ (max (s + y) 0) ^ d) s)
        (fun _ ↦ 0) (Ioc x lam) := fun s hs ↦
      indicator_of_notMem (fun h ↦ not_lt_of_ge (mem_Iic.mp h) hs.1) _
    have hint2 : IntegrableOn (fun s ↦ (Iic x).indicator (fun s ↦ (max (s + y) 0) ^ d) s)
        (Ioc x lam) volume :=
      (integrableOn_zero (s := Ioc x lam)).congr_fun hzero2.symm measurableSet_Ioc
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hint1 hint2,
      setIntegral_congr_fun measurableSet_Ioc hzero2, integral_zero, add_zero,
      setIntegral_congr_fun measurableSet_Icc heq1]
    by_cases hxy : x ≤ -y
    · rw [max_eq_right (by linarith), zero_rpow hd1_pos.ne', zero_div]
      symm
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      change (max (s + y) 0) ^ d = 0
      rw [max_eq_right (by linarith [hs.2]), zero_rpow hd_pos.ne']
    · push Not at hxy
      have hsplit2 : Icc (-lam) x = Ico (-lam) (-y) ∪ Icc (-y) x :=
        (Ico_union_Icc_eq_Icc (by linarith [hy.2]) hxy.le).symm
      have hdisj2 : Disjoint (Ico (-lam) (-y)) (Icc (-y) x) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
      have hzero_left : EqOn (fun s ↦ (max (s + y) 0) ^ d) (fun _ ↦ 0) (Ico (-lam) (-y)) :=
        fun s hs ↦ by dsimp only; rw [max_eq_right (by linarith [hs.2]), zero_rpow hd_pos.ne']
      rw [hsplit2, setIntegral_union hdisj2 measurableSet_Icc
        (hcont_pow.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self)
        hcont_pow.continuousOn.integrableOn_Icc,
        setIntegral_congr_fun measurableSet_Ico hzero_left, integral_zero, zero_add]
      have hcongr_r : EqOn (fun s ↦ (max (s + y) 0) ^ d) (fun s ↦ (y + s) ^ d) (Icc (-y) x) :=
        fun s hs ↦ by dsimp only; rw [max_eq_left (by linarith [hs.1]), add_comm]
      rw [setIntegral_congr_fun measurableSet_Icc hcongr_r,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hxy.le]
      have hderiv : ∀ s ∈ uIcc (-y) x,
          HasDerivAt (fun w : ℝ ↦ (y + w) ^ (d + 1) / (d + 1)) ((y + s) ^ d) s := fun s _ ↦ by
        have hbase : HasDerivAt (fun w : ℝ ↦ y + w) 1 s := (hasDerivAt_id s).const_add y
        have hpow := hbase.rpow_const (p := d + 1) (Or.inr (by linarith))
        convert hpow.div_const (d + 1) using 1
        have hne : d + 1 ≠ 0 := hd1_pos.ne'
        rw [add_sub_cancel_right]
        field_simp
      have hcont_r : ContinuousOn (fun s : ℝ ↦ (y + s) ^ d) (uIcc (-y) x) :=
        ((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr hd_pos.le).continuousOn
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_r.intervalIntegrable,
        add_neg_cancel, zero_rpow hd1_pos.ne', zero_div, sub_zero, max_eq_left (by linarith),
        add_comm x y]
  rw [← h1]; ring

/-- `truncatedCavityOp d lam` is order-reversing (antitone) in the profile $f$ on
$[-\lambda, \lambda]$. -/
theorem truncatedCavityOp_anti_profile {d lam : ℝ} (hd : 1 ≤ d)
    {f₁ f₂ : ℝ → ℝ}
    (hf₁_meas : AEStronglyMeasurable f₁ (volume.restrict (Icc (-lam) lam)))
    (hf₁_range : ∀ y ∈ Icc (-lam) lam, f₁ y ∈ Icc 0 1)
    (hf₂_meas : AEStronglyMeasurable f₂ (volume.restrict (Icc (-lam) lam)))
    (hf₂_range : ∀ y ∈ Icc (-lam) lam, f₂ y ∈ Icc 0 1)
    (hle : ∀ y ∈ Icc (-lam) lam, f₁ y ≤ f₂ y)
    {x : ℝ} (hx : x ∈ Icc (-lam) lam) :
    truncatedCavityOp d lam f₂ x ≤ truncatedCavityOp d lam f₁ x := by
  rw [truncatedCavityOp_eq_setIntegral hd hf₁_meas hf₁_range hx,
    truncatedCavityOp_eq_setIntegral hd hf₂_meas hf₂_range hx]
  refine exp_le_exp.mpr (neg_le_neg ?_)
  have hsub : Icc (-x) lam ⊆ Icc (-lam) lam := Icc_subset_Icc (neg_le_neg hx.2) le_rfl
  refine setIntegral_mono_on
    (integrableOn_truncatedCavityKernel hd hf₁_meas hf₁_range hx)
    (integrableOn_truncatedCavityKernel hd hf₂_meas hf₂_range hx)
    measurableSet_Icc fun y hy ↦ ?_
  exact mul_le_mul_of_nonneg_left (hle y (hsub hy))
    (mul_nonneg (zero_le_one.trans hd) (rpow_nonneg (by linarith [hy.1]) _))

/-- Uniform positive lower bound $\exp(-(2 \lambda)^d) \le (T_{d,\lambda} f)(x)$ on
$[-\lambda, \lambda]$. -/
theorem exp_neg_two_mul_rpow_le_truncatedCavityOp {d lam : ℝ} (hd : 1 ≤ d)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc (-lam) lam)))
    (hf_range : ∀ y ∈ Icc (-lam) lam, f y ∈ Icc 0 1)
    {x : ℝ} (hx : x ∈ Icc (-lam) lam) :
    exp (- (2 * lam) ^ d) ≤ truncatedCavityOp d lam f x := by
  rw [truncatedCavityOp_eq_setIntegral hd hf_meas hf_range hx]
  refine exp_le_exp.mpr (neg_le_neg ?_)
  have hsub : Icc (-x) lam ⊆ Icc (-lam) lam := Icc_subset_Icc (neg_le_neg hx.2) le_rfl
  have hcont : ContinuousOn (fun y : ℝ ↦ d * (x + y) ^ (d - 1)) (Icc (-x) lam) :=
    (continuous_const.mul ((continuous_const.add continuous_id).rpow_const
      fun _ ↦ Or.inr (sub_nonneg.mpr hd))).continuousOn
  calc ∫ y in Icc (-x) lam, d * (x + y) ^ (d - 1) * f y ≤
        ∫ y in Icc (-x) lam, d * (x + y) ^ (d - 1) := by
          refine setIntegral_mono_on (integrableOn_truncatedCavityKernel hd hf_meas hf_range hx)
            hcont.integrableOn_Icc measurableSet_Icc fun y hy ↦ ?_
          have hnn : 0 ≤ d * (x + y) ^ (d - 1) :=
            mul_nonneg (zero_le_one.trans hd) (rpow_nonneg (by linarith [hy.1]) _)
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf_range y (hsub hy)).2 hnn
    _ = (x + lam) ^ d - (x + (-x)) ^ d :=
          setIntegral_cavityKernel_Icc hd (by linarith [hx.1])
    _ = (x + lam) ^ d := by
          rw [add_neg_cancel, zero_rpow (zero_lt_one.trans_le hd).ne', sub_zero]
    _ ≤ (2 * lam) ^ d :=
          rpow_le_rpow (by linarith [hx.1]) (by linarith [hx.2]) (zero_le_one.trans hd)

private lemma integrableOn_cavityKernel_mul {d lam : ℝ} (hd : 1 ≤ d)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc (-lam) lam)))
    (hf_range : ∀ y ∈ Icc (-lam) lam, f y ∈ Icc 0 1) {x : ℝ} (hx : x ∈ Icc (-lam) lam) :
    IntegrableOn (fun y ↦ cavityKernel d (x + y) * f y) (Icc (-lam) lam) volume := by
  have hdom : IntegrableOn (fun _ : ℝ ↦ d * (2 * lam) ^ (d - 1)) (Icc (-lam) lam) volume :=
    continuousOn_const.integrableOn_Icc
  have hker_meas : AEStronglyMeasurable (fun y ↦ cavityKernel d (x + y))
      (volume.restrict (Icc (-lam) lam)) :=
    ((measurable_cavityKernel d).comp (measurable_const.add measurable_id)).aestronglyMeasurable
  refine Integrable.mono' hdom (hker_meas.mul hf_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  have hnn : 0 ≤ cavityKernel d (x + y) * f y :=
    mul_nonneg (cavityKernel_nonneg hd _) (hf_range y hy).1
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  calc cavityKernel d (x + y) * f y ≤ cavityKernel d (x + y) * 1 :=
        mul_le_mul_of_nonneg_left (hf_range y hy).2 (cavityKernel_nonneg hd _)
    _ = cavityKernel d (x + y) := mul_one _
    _ ≤ d * (2 * lam) ^ (d - 1) :=
        cavityKernel_le_bound hd (by linarith [hx.1, hx.2]) (by linarith [hx.2, hy.2])

/-- For any measurable $[0, 1]$-valued profile $f$ on $[-\lambda, \lambda]$, the image
`truncatedCavityOp d lam f` is antitone on $[-\lambda, \lambda]$. -/
theorem truncatedCavityOp_antitoneOn {d lam : ℝ} (hd : 1 ≤ d)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc (-lam) lam)))
    (hf_range : ∀ y ∈ Icc (-lam) lam, f y ∈ Icc 0 1) :
    AntitoneOn (truncatedCavityOp d lam f) (Icc (-lam) lam) := by
  intro x₁ hx₁ x₂ hx₂ hxle
  rw [truncatedCavityOp_eq_integral_indicator hd hf_meas hf_range hx₁,
    truncatedCavityOp_eq_integral_indicator hd hf_meas hf_range hx₂]
  refine exp_le_exp.mpr (neg_le_neg ?_)
  exact setIntegral_mono_on (integrableOn_cavityKernel_mul hd hf_meas hf_range hx₁)
    (integrableOn_cavityKernel_mul hd hf_meas hf_range hx₂) measurableSet_Icc fun y hy ↦
    mul_le_mul_of_nonneg_right (cavityKernel_mono hd (by linarith)) (hf_range y hy).1

/-- For any measurable $[0, 1]$-valued profile $f$ on $[-\lambda, \lambda]$, the image
`truncatedCavityOp d lam f` is continuous on $[-\lambda, \lambda]$. -/
theorem truncatedCavityOp_continuousOn {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 ≤ lam)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc (-lam) lam)))
    (hf_range : ∀ y ∈ Icc (-lam) lam, f y ∈ Icc 0 1) :
    ContinuousOn (truncatedCavityOp d lam f) (Icc (-lam) lam) := by
  have heq : EqOn (truncatedCavityOp d lam f)
      (fun x ↦ exp (- ∫ y in Icc (-lam) lam, cavityKernel d (x + y) * f y)) (Icc (-lam) lam) :=
    fun x hx ↦ truncatedCavityOp_eq_integral_indicator hd hf_meas hf_range hx
  refine ContinuousOn.congr (fun x₀ hx₀ ↦ ?_) heq
  refine continuous_exp.continuousAt.comp_continuousWithinAt (ContinuousWithinAt.neg ?_)
  refine continuousWithinAt_of_dominated
    (bound := fun _ ↦ d * (2 * lam) ^ (d - 1)) ?_ ?_ continuousOn_const.integrableOn_Icc ?_
  · refine eventually_nhdsWithin_of_forall fun x _ ↦ ?_
    have hker : AEStronglyMeasurable (fun y ↦ cavityKernel d (x + y))
        (volume.restrict (Icc (-lam) lam)) :=
      ((measurable_cavityKernel d).comp (measurable_const.add measurable_id)).aestronglyMeasurable
    exact hker.mul hf_meas
  · refine eventually_nhdsWithin_of_forall fun x hx ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hnn : 0 ≤ cavityKernel d (x + y) * f y :=
      mul_nonneg (cavityKernel_nonneg hd _) (hf_range y hy).1
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc cavityKernel d (x + y) * f y ≤ cavityKernel d (x + y) * 1 :=
          mul_le_mul_of_nonneg_left (hf_range y hy).2 (cavityKernel_nonneg hd _)
      _ = cavityKernel d (x + y) := mul_one _
      _ ≤ d * (2 * lam) ^ (d - 1) :=
          cavityKernel_le_bound hd (by linarith) (by linarith [hx.2, hy.2])
  · have hne : ∀ᵐ y ∂volume.restrict (Icc (-lam) lam), y ≠ -x₀ := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (-x₀))] with y hy _
      exact hy
    filter_upwards [hne] with y hy
    refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ continuousAt_const)
    by_cases hpos : 0 < x₀ + y
    · have hev : (fun x ↦ cavityKernel d (x + y)) =ᶠ[𝓝 x₀] (fun x ↦ d * (x + y) ^ (d - 1)) := by
        filter_upwards [Ioi_mem_nhds (show -y < x₀ by linarith)] with x hx
        exact cavityKernel_of_nonneg (by linarith [mem_Ioi.mp hx])
      refine ContinuousAt.congr ?_ hev.symm
      exact (continuous_const.mul ((continuous_id.add continuous_const).rpow_const
        fun _ ↦ Or.inr (sub_nonneg.mpr hd))).continuousAt
    · have hneg : x₀ + y < 0 := lt_of_le_of_ne (not_lt.mp hpos) (fun h ↦ hy (by linarith))
      have hev : (fun x ↦ cavityKernel d (x + y)) =ᶠ[𝓝 x₀] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [Iio_mem_nhds (show x₀ < -y by linarith)] with x hx
        exact cavityKernel_of_neg (by linarith [mem_Iio.mp hx])
      exact continuousAt_const.congr hev.symm

/-- If $f \ge c > 0$ on $[-\lambda, \lambda]$, then `truncatedCavityOp d lam f` is strictly antitone
on $[-\lambda, \lambda]$. -/
theorem truncatedCavityOp_strictAntiOn {d lam c : ℝ} (hd : 1 ≤ d) (hc : 0 < c)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc (-lam) lam)))
    (hf_range : ∀ y ∈ Icc (-lam) lam, f y ∈ Icc 0 1)
    (hf_low : ∀ y ∈ Icc (-lam) lam, c ≤ f y) :
    StrictAntiOn (truncatedCavityOp d lam f) (Icc (-lam) lam) := by
  intro x₁ hx₁ x₂ hx₂ hxlt
  rw [truncatedCavityOp_eq_setIntegral hd hf_meas hf_range hx₁,
    truncatedCavityOp_eq_setIntegral hd hf_meas hf_range hx₂]
  refine exp_lt_exp.mpr (neg_lt_neg ?_)
  have hsub1 : Icc (-x₁) lam ⊆ Icc (-lam) lam := Icc_subset_Icc (neg_le_neg hx₁.2) le_rfl
  have hsub2 : Icc (-x₂) lam ⊆ Icc (-lam) lam := Icc_subset_Icc (neg_le_neg hx₂.2) le_rfl
  have hsplit : Icc (-x₂) lam = Ico (-x₂) (-x₁) ∪ Icc (-x₁) lam :=
    (Ico_union_Icc_eq_Icc (by linarith) (by linarith [hx₁.1])).symm
  have hdisj : Disjoint (Ico (-x₂) (-x₁)) (Icc (-x₁) lam) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  have hint2 := integrableOn_truncatedCavityKernel hd hf_meas hf_range hx₂
  have hint2_l : IntegrableOn (fun y ↦ d * (x₂ + y) ^ (d - 1) * f y) (Ico (-x₂) (-x₁)) volume :=
    hint2.mono_set (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by linarith [hx₁.1])))
  have hint2_r : IntegrableOn (fun y ↦ d * (x₂ + y) ^ (d - 1) * f y) (Icc (-x₁) lam) volume :=
    hint2.mono_set (Icc_subset_Icc (by linarith) le_rfl)
  rw [hsplit, setIntegral_union hdisj measurableSet_Icc hint2_l hint2_r]
  have hge_r : ∫ y in Icc (-x₁) lam, d * (x₁ + y) ^ (d - 1) * f y ≤
      ∫ y in Icc (-x₁) lam, d * (x₂ + y) ^ (d - 1) * f y := by
    refine setIntegral_mono_on (integrableOn_truncatedCavityKernel hd hf_meas hf_range hx₁)
      hint2_r measurableSet_Icc fun y hy ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (rpow_le_rpow (by linarith [hy.1]) (by linarith) (sub_nonneg.mpr hd))
        (zero_le_one.trans hd))
      (hf_range y (hsub1 hy)).1
  have hpos_l : 0 < ∫ y in Ico (-x₂) (-x₁), d * (x₂ + y) ^ (d - 1) * f y := by
    have hcont_l : ContinuousOn (fun y : ℝ ↦ d * (x₂ + y) ^ (d - 1) * c) (Icc (-x₂) (-x₁)) :=
      ((continuous_const.mul ((continuous_const.add continuous_id).rpow_const
        fun _ ↦ Or.inr (sub_nonneg.mpr hd))).mul continuous_const).continuousOn
    have hle_l : ∫ y in Icc (-x₂) (-x₁), d * (x₂ + y) ^ (d - 1) * c ≤
        ∫ y in Ico (-x₂) (-x₁), d * (x₂ + y) ^ (d - 1) * f y := by
      rw [integral_Icc_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
      refine setIntegral_mono_on (hcont_l.integrableOn_Icc.mono_set Ico_subset_Icc_self)
        hint2_l measurableSet_Ico fun y hy ↦ ?_
      have hy_mem : y ∈ Icc (-lam) lam := hsub2 ⟨hy.1, by linarith [hy.2, hx₁.1]⟩
      exact mul_le_mul_of_nonneg_left (hf_low y hy_mem)
        (mul_nonneg (zero_le_one.trans hd) (rpow_nonneg (by linarith [hy.1]) _))
    have hval_l : ∫ y in Icc (-x₂) (-x₁), d * (x₂ + y) ^ (d - 1) * c =
        ((x₂ - x₁) ^ d) * c := by
      rw [integral_mul_const, setIntegral_cavityKernel_Icc hd (by linarith),
        add_neg_cancel, zero_rpow (zero_lt_one.trans_le hd).ne', sub_zero, ← sub_eq_add_neg]
    have hpos_val : 0 < ((x₂ - x₁) ^ d) * c :=
      mul_pos (rpow_pos_of_pos (sub_pos.mpr hxlt) d) hc
    linarith
  linarith

end OperatorProperties

section MonotoneIteration

/-- Simultaneous pair of lower and upper monotone iterates of `truncatedCavityOp d lam`,
starting from $(0, 1)$. -/
noncomputable def cavityIterPair (d lam : ℝ) : ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (fun _ ↦ 0, fun _ ↦ 1)
  | k + 1 =>
    let p := cavityIterPair d lam k
    (truncatedCavityOp d lam p.2, truncatedCavityOp d lam p.1)

/-- $k$-th lower monotone iterate $a_k$ of the truncated cavity operator on $[-\lambda, \lambda]$.
-/
noncomputable def cavityLowerIter (d lam : ℝ) (k : ℕ) : ℝ → ℝ :=
  (cavityIterPair d lam k).1

/-- $k$-th upper monotone iterate $b_k$ of the truncated cavity operator on $[-\lambda, \lambda]$.
-/
noncomputable def cavityUpperIter (d lam : ℝ) (k : ℕ) : ℝ → ℝ :=
  (cavityIterPair d lam k).2

@[simp]
lemma cavityLowerIter_zero (d lam : ℝ) : cavityLowerIter d lam 0 = fun _ ↦ 0 := rfl

@[simp]
lemma cavityUpperIter_zero (d lam : ℝ) : cavityUpperIter d lam 0 = fun _ ↦ 1 := rfl

lemma cavityLowerIter_succ (d lam : ℝ) (k : ℕ) :
    cavityLowerIter d lam (k + 1) = truncatedCavityOp d lam (cavityUpperIter d lam k) := rfl

lemma cavityUpperIter_succ (d lam : ℝ) (k : ℕ) :
    cavityUpperIter d lam (k + 1) = truncatedCavityOp d lam (cavityLowerIter d lam k) := rfl

lemma cavityLowerIter_mem_Icc (d lam : ℝ) (k : ℕ) (x : ℝ) :
    cavityLowerIter d lam k x ∈ Icc 0 1 := by
  cases k with
  | zero => exact ⟨le_rfl, zero_le_one⟩
  | succ k => exact truncatedCavityOp_mem_Icc d lam _ x

lemma cavityUpperIter_mem_Icc (d lam : ℝ) (k : ℕ) (x : ℝ) :
    cavityUpperIter d lam k x ∈ Icc 0 1 := by
  cases k with
  | zero => exact ⟨zero_le_one, le_rfl⟩
  | succ k => exact truncatedCavityOp_mem_Icc d lam _ x

lemma cavityIter_continuousOn_and_meas {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 ≤ lam) (k : ℕ) :
    ContinuousOn (cavityLowerIter d lam k) (Icc (-lam) lam) ∧
    ContinuousOn (cavityUpperIter d lam k) (Icc (-lam) lam) := by
  induction k with
  | zero => exact ⟨continuousOn_const, continuousOn_const⟩
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · rw [cavityLowerIter_succ]
      exact truncatedCavityOp_continuousOn hd hlam
        (ih.2.aestronglyMeasurable measurableSet_Icc) (fun y _ ↦ cavityUpperIter_mem_Icc d lam k y)
    · rw [cavityUpperIter_succ]
      exact truncatedCavityOp_continuousOn hd hlam
        (ih.1.aestronglyMeasurable measurableSet_Icc) (fun y _ ↦ cavityLowerIter_mem_Icc d lam k y)

lemma cavityLowerIter_continuousOn {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 ≤ lam) (k : ℕ) :
    ContinuousOn (cavityLowerIter d lam k) (Icc (-lam) lam) :=
  (cavityIter_continuousOn_and_meas hd hlam k).1

lemma cavityUpperIter_continuousOn {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 ≤ lam) (k : ℕ) :
    ContinuousOn (cavityUpperIter d lam k) (Icc (-lam) lam) :=
  (cavityIter_continuousOn_and_meas hd hlam k).2

lemma cavityLowerIter_aestronglyMeasurable {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 ≤ lam) (k : ℕ) :
    AEStronglyMeasurable (cavityLowerIter d lam k) (volume.restrict (Icc (-lam) lam)) :=
  (cavityLowerIter_continuousOn hd hlam k).aestronglyMeasurable measurableSet_Icc

lemma cavityUpperIter_aestronglyMeasurable {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 ≤ lam) (k : ℕ) :
    AEStronglyMeasurable (cavityUpperIter d lam k) (volume.restrict (Icc (-lam) lam)) :=
  (cavityUpperIter_continuousOn hd hlam k).aestronglyMeasurable measurableSet_Icc

lemma cavityLowerIter_antitoneOn {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 ≤ lam) (k : ℕ) :
    AntitoneOn (cavityLowerIter d lam k) (Icc (-lam) lam) := by
  cases k with
  | zero => exact antitoneOn_const
  | succ k =>
    exact truncatedCavityOp_antitoneOn hd (cavityUpperIter_aestronglyMeasurable hd hlam k)
      (fun y _ ↦ cavityUpperIter_mem_Icc d lam k y)

lemma cavityUpperIter_antitoneOn {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 ≤ lam) (k : ℕ) :
    AntitoneOn (cavityUpperIter d lam k) (Icc (-lam) lam) := by
  cases k with
  | zero => exact antitoneOn_const
  | succ k =>
    exact truncatedCavityOp_antitoneOn hd (cavityLowerIter_aestronglyMeasurable hd hlam k)
      (fun y _ ↦ cavityLowerIter_mem_Icc d lam k y)

lemma cavityIter_step_mono {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 ≤ lam) (k : ℕ) :
    (∀ x ∈ Icc (-lam) lam, cavityLowerIter d lam k x ≤ cavityLowerIter d lam (k + 1) x) ∧
    (∀ x ∈ Icc (-lam) lam, cavityUpperIter d lam (k + 1) x ≤ cavityUpperIter d lam k x) := by
  induction k with
  | zero =>
    exact ⟨fun x _ ↦ (cavityLowerIter_mem_Icc d lam 1 x).1,
      fun x _ ↦ (cavityUpperIter_mem_Icc d lam 1 x).2⟩
  | succ k ih =>
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · exact truncatedCavityOp_anti_profile hd
        (cavityUpperIter_aestronglyMeasurable hd hlam (k + 1))
        (fun y _ ↦ cavityUpperIter_mem_Icc d lam (k + 1) y)
        (cavityUpperIter_aestronglyMeasurable hd hlam k)
        (fun y _ ↦ cavityUpperIter_mem_Icc d lam k y)
        ih.2 hx
    · exact truncatedCavityOp_anti_profile hd
        (cavityLowerIter_aestronglyMeasurable hd hlam k)
        (fun y _ ↦ cavityLowerIter_mem_Icc d lam k y)
        (cavityLowerIter_aestronglyMeasurable hd hlam (k + 1))
        (fun y _ ↦ cavityLowerIter_mem_Icc d lam (k + 1) y)
        ih.1 hx

/-- For each $x \in [-\lambda, \lambda]$, $k \mapsto a_k(x)$ is monotone non-decreasing. -/
theorem cavityLowerIter_mono {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 ≤ lam)
    {x : ℝ} (hx : x ∈ Icc (-lam) lam) :
    Monotone (fun k ↦ cavityLowerIter d lam k x) :=
  monotone_nat_of_le_succ fun k ↦ (cavityIter_step_mono hd hlam k).1 x hx

/-- For each $x \in [-\lambda, \lambda]$, $k \mapsto b_k(x)$ is antitone non-increasing. -/
theorem cavityUpperIter_anti {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 ≤ lam)
    {x : ℝ} (hx : x ∈ Icc (-lam) lam) :
    Antitone (fun k ↦ cavityUpperIter d lam k x) :=
  antitone_nat_of_succ_le fun k ↦ (cavityIter_step_mono hd hlam k).2 x hx

/-- For every $k$ and $x \in [-\lambda, \lambda]$, $a_k(x) \le b_k(x)$. -/
theorem cavityLowerIter_le_cavityUpperIter {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 ≤ lam) (k : ℕ) :
    ∀ x ∈ Icc (-lam) lam, cavityLowerIter d lam k x ≤ cavityUpperIter d lam k x := by
  induction k with
  | zero => intro _ _; exact zero_le_one
  | succ k ih =>
    intro x hx
    exact truncatedCavityOp_anti_profile hd
      (cavityLowerIter_aestronglyMeasurable hd hlam k)
      (fun y _ ↦ cavityLowerIter_mem_Icc d lam k y)
      (cavityUpperIter_aestronglyMeasurable hd hlam k)
      (fun y _ ↦ cavityUpperIter_mem_Icc d lam k y)
      ih hx

/-- Every truncated cavity solution is sandwiched between $a_k$ and $b_k$ on $[-\lambda, \lambda]$.
-/
theorem cavityIter_sandwich_of_isTruncatedCavitySolution {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 ≤ lam)
    {f : ℝ → ℝ} (hf : IsTruncatedCavitySolution d lam f) (k : ℕ) :
    (∀ x ∈ Icc (-lam) lam, cavityLowerIter d lam k x ≤ f x) ∧
    (∀ x ∈ Icc (-lam) lam, f x ≤ cavityUpperIter d lam k x) := by
  induction k with
  | zero =>
    exact ⟨fun x hx ↦ (hf.mem_Icc hx).1, fun x hx ↦ (hf.mem_Icc hx).2⟩
  | succ k ih =>
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hf.fixed_point hx, cavityLowerIter_succ]
      exact truncatedCavityOp_anti_profile hd hf.aestronglyMeasurable hf.2.1
        (cavityUpperIter_aestronglyMeasurable hd hlam k)
        (fun y _ ↦ cavityUpperIter_mem_Icc d lam k y) ih.2 hx
    · rw [hf.fixed_point hx, cavityUpperIter_succ]
      exact truncatedCavityOp_anti_profile hd
        (cavityLowerIter_aestronglyMeasurable hd hlam k)
        (fun y _ ↦ cavityLowerIter_mem_Icc d lam k y)
        hf.aestronglyMeasurable hf.2.1 ih.1 hx

/-- Pointwise limit $a = \sup_k a_k$ of the lower monotone iterates. -/
noncomputable def cavityLowerLim (d lam : ℝ) (x : ℝ) : ℝ :=
  ⨆ k, cavityLowerIter d lam k x

/-- Pointwise limit $b = \inf_k b_k$ of the upper monotone iterates. -/
noncomputable def cavityUpperLim (d lam : ℝ) (x : ℝ) : ℝ :=
  ⨅ k, cavityUpperIter d lam k x

lemma tendsto_cavityLowerLim {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 ≤ lam)
    {x : ℝ} (hx : x ∈ Icc (-lam) lam) :
    Tendsto (fun k ↦ cavityLowerIter d lam k x) atTop (𝓝 (cavityLowerLim d lam x)) :=
  tendsto_atTop_ciSup (cavityLowerIter_mono hd hlam hx)
    ⟨1, fun _ ⟨k, hk⟩ ↦ hk ▸ (cavityLowerIter_mem_Icc d lam k x).2⟩

lemma tendsto_cavityUpperLim {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 ≤ lam)
    {x : ℝ} (hx : x ∈ Icc (-lam) lam) :
    Tendsto (fun k ↦ cavityUpperIter d lam k x) atTop (𝓝 (cavityUpperLim d lam x)) :=
  tendsto_atTop_ciInf (cavityUpperIter_anti hd hlam hx)
    ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ (cavityUpperIter_mem_Icc d lam k x).1⟩

lemma cavityLowerLim_mem_Icc {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 ≤ lam)
    {x : ℝ} (hx : x ∈ Icc (-lam) lam) :
    cavityLowerLim d lam x ∈ Icc 0 1 :=
  ⟨ge_of_tendsto (tendsto_cavityLowerLim hd hlam hx)
      (Eventually.of_forall fun k ↦ (cavityLowerIter_mem_Icc d lam k x).1),
    le_of_tendsto (tendsto_cavityLowerLim hd hlam hx)
      (Eventually.of_forall fun k ↦ (cavityLowerIter_mem_Icc d lam k x).2)⟩

lemma cavityUpperLim_mem_Icc {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 ≤ lam)
    {x : ℝ} (hx : x ∈ Icc (-lam) lam) :
    cavityUpperLim d lam x ∈ Icc 0 1 :=
  ⟨ge_of_tendsto (tendsto_cavityUpperLim hd hlam hx)
      (Eventually.of_forall fun k ↦ (cavityUpperIter_mem_Icc d lam k x).1),
    le_of_tendsto (tendsto_cavityUpperLim hd hlam hx)
      (Eventually.of_forall fun k ↦ (cavityUpperIter_mem_Icc d lam k x).2)⟩

lemma cavityLowerLim_le_cavityUpperLim {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 ≤ lam)
    {x : ℝ} (hx : x ∈ Icc (-lam) lam) :
    cavityLowerLim d lam x ≤ cavityUpperLim d lam x :=
  le_of_tendsto_of_tendsto (tendsto_cavityLowerLim hd hlam hx)
    (tendsto_cavityUpperLim hd hlam hx)
    (Eventually.of_forall fun k ↦ cavityLowerIter_le_cavityUpperIter hd hlam k x hx)

lemma cavityLowerLim_aestronglyMeasurable {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 ≤ lam) :
    AEStronglyMeasurable (cavityLowerLim d lam) (volume.restrict (Icc (-lam) lam)) :=
  aestronglyMeasurable_of_tendsto_ae atTop (cavityLowerIter_aestronglyMeasurable hd hlam)
    ((ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall fun _ hx ↦ tendsto_cavityLowerLim hd hlam hx))

lemma cavityUpperLim_aestronglyMeasurable {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 ≤ lam) :
    AEStronglyMeasurable (cavityUpperLim d lam) (volume.restrict (Icc (-lam) lam)) :=
  aestronglyMeasurable_of_tendsto_ae atTop (cavityUpperIter_aestronglyMeasurable hd hlam)
    ((ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall fun _ hx ↦ tendsto_cavityUpperLim hd hlam hx))

private lemma tendsto_truncatedCavityOp_of_pointwise {d lam : ℝ} (hd : 1 ≤ d)
    {seq : ℕ → ℝ → ℝ} {lim : ℝ → ℝ}
    (hseq_meas : ∀ k, AEStronglyMeasurable (seq k) (volume.restrict (Icc (-lam) lam)))
    (hseq_range : ∀ k, ∀ y ∈ Icc (-lam) lam, seq k y ∈ Icc 0 1)
    (hlim_meas : AEStronglyMeasurable lim (volume.restrict (Icc (-lam) lam)))
    (hlim_range : ∀ y ∈ Icc (-lam) lam, lim y ∈ Icc 0 1)
    (htend : ∀ y ∈ Icc (-lam) lam, Tendsto (fun k ↦ seq k y) atTop (𝓝 (lim y)))
    {x : ℝ} (hx : x ∈ Icc (-lam) lam) :
    Tendsto (fun k ↦ truncatedCavityOp d lam (seq k) x) atTop
      (𝓝 (truncatedCavityOp d lam lim x)) := by
  have hsub : Icc (-x) lam ⊆ Icc (-lam) lam := Icc_subset_Icc (neg_le_neg hx.2) le_rfl
  simp_rw [truncatedCavityOp_eq_setIntegral hd (hseq_meas _) (hseq_range _) hx,
    truncatedCavityOp_eq_setIntegral hd hlim_meas hlim_range hx]
  refine continuous_exp.continuousAt.tendsto.comp (Tendsto.neg ?_)
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ d * (2 * lam) ^ (d - 1))
    (fun k ↦ (integrableOn_truncatedCavityKernel hd (hseq_meas k) (hseq_range k) hx).1)
    continuousOn_const.integrableOn_Icc (fun k ↦ ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hnn : 0 ≤ d * (x + y) ^ (d - 1) * seq k y :=
      mul_nonneg (mul_nonneg (zero_le_one.trans hd) (rpow_nonneg (by linarith [hy.1]) _))
        (hseq_range k y (hsub hy)).1
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc d * (x + y) ^ (d - 1) * seq k y ≤ d * (x + y) ^ (d - 1) * 1 :=
          mul_le_mul_of_nonneg_left (hseq_range k y (hsub hy)).2
            (mul_nonneg (zero_le_one.trans hd) (rpow_nonneg (by linarith [hy.1]) _))
      _ = d * (x + y) ^ (d - 1) := mul_one _
      _ ≤ d * (2 * lam) ^ (d - 1) :=
          mul_le_mul_of_nonneg_left
            (rpow_le_rpow (by linarith [hy.1]) (by linarith [hx.2, hy.2]) (sub_nonneg.mpr hd))
            (zero_le_one.trans hd)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact (htend y (hsub hy)).const_mul (d * (x + y) ^ (d - 1))

/-- The monotone limits $(a, b)$ satisfy the coupled cavity system $a = T_{d,\lambda} b$ and
$b = T_{d,\lambda} a$ on $[-\lambda, \lambda]$. -/
lemma cavityLowerLim_eq_op_upperLim {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 ≤ lam)
    {x : ℝ} (hx : x ∈ Icc (-lam) lam) :
    cavityLowerLim d lam x = truncatedCavityOp d lam (cavityUpperLim d lam) x := by
  have h1 : Tendsto (fun k ↦ cavityLowerIter d lam (k + 1) x) atTop (𝓝 (cavityLowerLim d lam x)) :=
    (tendsto_cavityLowerLim hd hlam hx).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun k ↦ truncatedCavityOp d lam (cavityUpperIter d lam k) x) atTop
      (𝓝 (truncatedCavityOp d lam (cavityUpperLim d lam) x)) :=
    tendsto_truncatedCavityOp_of_pointwise hd
      (cavityUpperIter_aestronglyMeasurable hd hlam)
      (fun k y _ ↦ cavityUpperIter_mem_Icc d lam k y)
      (cavityUpperLim_aestronglyMeasurable hd hlam)
      (fun y hy ↦ cavityUpperLim_mem_Icc hd hlam hy)
      (fun y hy ↦ tendsto_cavityUpperLim hd hlam hy) hx
  exact tendsto_nhds_unique h1 h2

lemma cavityUpperLim_eq_op_lowerLim {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 ≤ lam)
    {x : ℝ} (hx : x ∈ Icc (-lam) lam) :
    cavityUpperLim d lam x = truncatedCavityOp d lam (cavityLowerLim d lam) x := by
  have h1 : Tendsto (fun k ↦ cavityUpperIter d lam (k + 1) x) atTop (𝓝 (cavityUpperLim d lam x)) :=
    (tendsto_cavityUpperLim hd hlam hx).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun k ↦ truncatedCavityOp d lam (cavityLowerIter d lam k) x) atTop
      (𝓝 (truncatedCavityOp d lam (cavityLowerLim d lam) x)) :=
    tendsto_truncatedCavityOp_of_pointwise hd
      (cavityLowerIter_aestronglyMeasurable hd hlam)
      (fun k y _ ↦ cavityLowerIter_mem_Icc d lam k y)
      (cavityLowerLim_aestronglyMeasurable hd hlam)
      (fun y hy ↦ cavityLowerLim_mem_Icc hd hlam hy)
      (fun y hy ↦ tendsto_cavityLowerLim hd hlam hy) hx
  exact tendsto_nhds_unique h1 h2

end MonotoneIteration

section QuantileUniqueness

/-- Globally antitone inverse quantile profile $X_h : \mathbb{R} \to [-\lambda, \lambda]$
attached to a continuous strictly antitone profile $h$ on $[-\lambda, \lambda]$. -/
noncomputable def invProfile (lam : ℝ) (h : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u ≤ h lam then lam else if 1 ≤ u then -lam else sInf {x ∈ Icc (-lam) lam | h x ≤ u}

lemma invProfile_spec {lam : ℝ} (hlam : 0 < lam) {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Icc (-lam) lam))
    (hstrict : StrictAntiOn h (Icc (-lam) lam))
    (hneg : h (-lam) = 1)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    invProfile lam h u ∈ Icc (-lam) lam ∧
      (∀ x ∈ Icc (-lam) lam, x ≤ invProfile lam h u ↔ u ≤ h x) ∧
      (h lam < u → h (invProfile lam h u) = u) := by
  by_cases hle : u ≤ h lam
  · have hval : invProfile lam h u = lam := ite_eq_left hle
    rw [hval]
    refine ⟨⟨by linarith, le_rfl⟩, fun x hx ↦ ?_, fun hlt ↦ (not_lt_of_ge hle hlt).elim⟩
    have hlam_mem : lam ∈ Icc (-lam) lam := ⟨by linarith, le_rfl⟩
    have hle_hx : h lam ≤ h x := hstrict.antitoneOn hx hlam_mem hx.2
    exact ⟨fun _ ↦ hle.trans hle_hx, fun _ ↦ hx.2⟩
  · have hlt : h lam < u := lt_of_not_ge hle
    have hval : invProfile lam h u = sInf {x ∈ Icc (-lam) lam | h x ≤ u} := by
      unfold invProfile
      rw [ite_eq_right hle, ite_eq_right (not_le.mpr hu.2)]
    have hmem_Icc : u ∈ Icc (h lam) (h (-lam)) := ⟨hlt.le, hneg.symm ▸ hu.2.le⟩
    obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc' (by linarith) hcont hmem_Icc
    have hset : {x ∈ Icc (-lam) lam | h x ≤ u} = Icc x₀ lam := by
      ext x
      simp only [mem_ofPred_eq, mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hfx⟩
        refine ⟨?_, h2⟩
        by_contra hlt_x
        push Not at hlt_x
        have := hstrict ⟨h1, h2⟩ hx₀_mem hlt_x
        linarith
      · rintro ⟨h1, h2⟩
        have hx_mem : x ∈ Icc (-lam) lam := ⟨hx₀_mem.1.trans h1, h2⟩
        exact ⟨hx_mem, hx₀_eq ▸ hstrict.antitoneOn hx₀_mem hx_mem h1⟩
    have hsInf : invProfile lam h u = x₀ := by
      rw [hval, hset, csInf_Icc hx₀_mem.2]
    rw [hsInf]
    refine ⟨hx₀_mem, fun x hx ↦ ?_, fun _ ↦ hx₀_eq⟩
    rw [← hx₀_eq]
    constructor
    · intro hxx₀
      exact hstrict.antitoneOn hx hx₀_mem hxx₀
    · intro hle_h
      by_contra hlt_x
      push Not at hlt_x
      exact not_lt_of_ge hle_h (hstrict hx₀_mem hx hlt_x)

lemma invProfile_antitone {lam : ℝ} (hlam : 0 < lam) {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Icc (-lam) lam))
    (hstrict : StrictAntiOn h (Icc (-lam) lam))
    (hneg : h (-lam) = 1)
    (hpos : 0 < h lam) :
    Antitone (invProfile lam h) := by
  intro u₁ u₂ hle
  by_cases h1 : u₁ ≤ h lam
  · rw [show invProfile lam h u₁ = lam from ite_eq_left h1]
    by_cases h2 : u₂ ≤ h lam
    · rw [show invProfile lam h u₂ = lam from ite_eq_left h2]
    · by_cases h2' : 1 ≤ u₂
      · rw [show invProfile lam h u₂ = -lam by
          unfold invProfile; rw [ite_eq_right h2, ite_eq_left h2']]
        linarith
      · have hu₂ : u₂ ∈ Ioo (0 : ℝ) 1 := ⟨hpos.trans (lt_of_not_ge h2), lt_of_not_ge h2'⟩
        exact (invProfile_spec hlam hcont hstrict hneg hu₂).1.2
  · have hu₁_pos : 0 < u₁ := hpos.trans (lt_of_not_ge h1)
    have h2 : ¬ u₂ ≤ h lam := fun h ↦ h1 (hle.trans h)
    by_cases h2' : 1 ≤ u₂
    · rw [show invProfile lam h u₂ = -lam by
        unfold invProfile; rw [ite_eq_right h2, ite_eq_left h2']]
      by_cases h1' : 1 ≤ u₁
      · rw [show invProfile lam h u₁ = -lam by
          unfold invProfile; rw [ite_eq_right h1, ite_eq_left h1']]
      · exact (invProfile_spec hlam hcont hstrict hneg ⟨hu₁_pos, lt_of_not_ge h1'⟩).1.1
    · have hu₂ : u₂ ∈ Ioo (0 : ℝ) 1 := ⟨hu₁_pos.trans_le hle, lt_of_not_ge h2'⟩
      have hu₁ : u₁ ∈ Ioo (0 : ℝ) 1 := ⟨hu₁_pos, hle.trans_lt hu₂.2⟩
      have hs1 := invProfile_spec hlam hcont hstrict hneg hu₁
      have hs2 := invProfile_spec hlam hcont hstrict hneg hu₂
      rw [hs1.2.1 _ hs2.1]
      exact hle.trans ((hs2.2.1 _ hs2.1).mp le_rfl)

/-- Key Tonelli identity: for coupled $(a, b)$ with $a = T_{d,\lambda} b$,
$\int_0^1 (\max(x + X_b(v), 0))^d \, dv = -\log a(x)$. -/
lemma integral_rpow_max_invProfile {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    {a b : ℝ → ℝ}
    (hb_cont : ContinuousOn b (Icc (-lam) lam))
    (hb_strict : StrictAntiOn b (Icc (-lam) lam))
    (hb_neg : b (-lam) = 1)
    (hb_pos : 0 < b lam)
    (hb_range : ∀ y ∈ Icc (-lam) lam, b y ∈ Icc 0 1)
    (ha_eq : ∀ x ∈ Icc (-lam) lam, a x = truncatedCavityOp d lam b x)
    {x : ℝ} (hx : x ∈ Icc (-lam) lam) :
    ∫ v in Ioo (0 : ℝ) 1, (max (x + invProfile lam b v) 0) ^ d = - log (a x) := by
  have hb_meas : AEStronglyMeasurable b (volume.restrict (Icc (-lam) lam)) :=
    hb_cont.aestronglyMeasurable measurableSet_Icc
  have hlog : - log (a x) = ∫ t in Icc (-x) lam, d * (x + t) ^ (d - 1) * b t := by
    rw [ha_eq x hx, truncatedCavityOp_eq_setIntegral hd hb_meas hb_range hx, log_exp, neg_neg]
  rw [hlog]
  have hXb_meas : Measurable (invProfile lam b) :=
    (invProfile_antitone hlam hb_cont hb_strict hb_neg hb_pos).measurable
  have heq_v : EqOn (fun v ↦ (max (x + invProfile lam b v) 0) ^ d)
      (fun v ↦ ∫ t in Icc (-x) lam,
        (Iic (invProfile lam b v)).indicator (fun t ↦ d * (x + t) ^ (d - 1)) t) (Ioo (0 : ℝ) 1) :=
    fun v hv ↦ rpow_max_eq_integral hd hx (invProfile_spec hlam hb_cont hb_strict hb_neg hv).1
  rw [setIntegral_congr_fun measurableSet_Ioo heq_v]
  let F : ℝ → ℝ → ℝ := fun v t ↦
    if t ≤ invProfile lam b v then d * (x + t) ^ (d - 1) else 0
  have hF_eq : ∀ v t,
      (Iic (invProfile lam b v)).indicator (fun t ↦ d * (x + t) ^ (d - 1)) t = F v t :=
    fun v t ↦ by simp [F, indicator, mem_Iic]
  simp_rw [hF_eq]
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Icc (-x) lam))) := by
    have hF_meas : Measurable (Function.uncurry F) := by
      have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ invProfile lam b p.1} :=
        measurableSet_le measurable_snd (hXb_meas.comp measurable_fst)
      have hker : Measurable (fun p : ℝ × ℝ ↦ d * (x + p.2) ^ (d - 1)) :=
        measurable_const.mul ((measurable_const.add measurable_snd).pow_const (d - 1))
      have hind : Function.uncurry F =
          {p : ℝ × ℝ | p.2 ≤ invProfile lam b p.1}.indicator
            (fun p : ℝ × ℝ ↦ d * (x + p.2) ^ (d - 1)) := by
        ext ⟨v, t⟩; simp [Function.uncurry, F, indicator]
      rw [hind]
      exact hker.indicator hset
    refine (integrable_const (d * (2 * lam) ^ (d - 1))).mono' hF_meas.aestronglyMeasurable ?_
    have h1 := ae_restrict_mem (μ := volume) measurableSet_Ioo (s := Ioo (0 : ℝ) 1)
    have h2 := ae_restrict_mem (μ := volume) measurableSet_Icc (s := Icc (-x) lam)
    have hprod_ae : ∀ᵐ p ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod
        (volume.restrict (Icc (-x) lam))), p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Icc (-x) lam :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod measurableSet_Icc)).mpr
        (by filter_upwards [h1] with v hv; filter_upwards [h2] with t ht; exact ⟨hv, ht⟩)
    filter_upwards [hprod_ae] with ⟨v, t⟩ ⟨_, ht⟩
    dsimp only [Function.uncurry, F]
    split_ifs
    · have hnn : 0 ≤ d * (x + t) ^ (d - 1) :=
        mul_nonneg (zero_le_one.trans hd) (rpow_nonneg (by linarith [ht.1]) _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left
        (rpow_le_rpow (by linarith [ht.1]) (by linarith [hx.2, ht.2]) (sub_nonneg.mpr hd))
        (zero_le_one.trans hd)
    · rw [norm_zero]
      exact mul_nonneg (zero_le_one.trans hd) (rpow_nonneg (by linarith) _)
  rw [integral_integral_swap hF_int]
  have hsub : Icc (-x) lam ⊆ Icc (-lam) lam := Icc_subset_Icc (neg_le_neg hx.2) le_rfl
  refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  have ht_mem : t ∈ Icc (-lam) lam := hsub ht
  have heq_t : EqOn (fun v ↦ F v t)
      (fun v ↦ (Iic (b t)).indicator (fun _ ↦ d * (x + t) ^ (d - 1)) v) (Ioo (0 : ℝ) 1) :=
    fun v hv ↦ by
      dsimp only [F]
      have hiff := (invProfile_spec hlam hb_cont hb_strict hb_neg hv).2.1 t ht_mem
      by_cases htv : t ≤ invProfile lam b v
      · rw [ite_eq_left htv, indicator_of_mem (mem_Iic.mpr (hiff.mp htv))]
      · rw [ite_eq_right htv, indicator_of_notMem (fun h ↦ htv (hiff.mpr (mem_Iic.mp h)))]
  rw [setIntegral_congr_fun measurableSet_Ioo heq_t, setIntegral_indicator measurableSet_Iic,
    setIntegral_const, Measure.real]
  have hvol : volume (Ioo (0 : ℝ) 1 ∩ Iic (b t)) = ENNReal.ofReal (b t) := by
    rcases (hb_range t ht_mem).2.eq_or_lt with h1 | hlt1
    · have : Ioo (0 : ℝ) 1 ∩ Iic (b t) = Ioo 0 1 := by
        ext v; simp only [mem_inter_iff, mem_Ioo, mem_Iic, h1]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.2.le⟩⟩
      rw [this, Real.volume_Ioo, sub_zero, h1]
    · have : Ioo (0 : ℝ) 1 ∩ Iic (b t) = Ioc 0 (b t) := by
        ext v; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans_lt hlt1⟩, h.2⟩⟩
      rw [this, Real.volume_Ioc, sub_zero]
  rw [hvol, ENNReal.toReal_ofReal (hb_range t ht_mem).1, smul_eq_mul, mul_comm]

/-- Second stage of the symmetric Tonelli identity:
$\int_0^1 \int_0^1 (\max(X_a(u) + X_b(v), 0))^d \, dv \, du = 1 - a(\lambda)$. -/
lemma double_integral_rpow_max_invProfile {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    {a b : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Icc (-lam) lam))
    (ha_strict : StrictAntiOn a (Icc (-lam) lam))
    (ha_neg : a (-lam) = 1)
    (ha_pos : 0 < a lam)
    (ha_le : a lam ≤ 1)
    (hb_cont : ContinuousOn b (Icc (-lam) lam))
    (hb_strict : StrictAntiOn b (Icc (-lam) lam))
    (hb_neg : b (-lam) = 1)
    (hb_pos : 0 < b lam)
    (hb_range : ∀ y ∈ Icc (-lam) lam, b y ∈ Icc 0 1)
    (ha_eq : ∀ x ∈ Icc (-lam) lam, a x = truncatedCavityOp d lam b x) :
    ∫ u in Ioo (0 : ℝ) 1, ∫ v in Ioo (0 : ℝ) 1,
      (max (invProfile lam a u + invProfile lam b v) 0) ^ d = 1 - a lam := by
  have heq_u : EqOn
      (fun u ↦ ∫ v in Ioo (0 : ℝ) 1, (max (invProfile lam a u + invProfile lam b v) 0) ^ d)
      (fun u ↦ - log (a (invProfile lam a u))) (Ioo (0 : ℝ) 1) :=
    fun u hu ↦ integral_rpow_max_invProfile hd hlam hb_cont hb_strict hb_neg hb_pos hb_range ha_eq
      (invProfile_spec hlam ha_cont ha_strict ha_neg hu).1
  rw [setIntegral_congr_fun measurableSet_Ioo heq_u]
  set p := a lam
  rcases ha_le.eq_or_lt with hp1 | hp_lt1
  · have hzero : EqOn (fun u ↦ - log (a (invProfile lam a u)))
        (fun _ ↦ 0) (Ioo (0 : ℝ) 1) := by
      intro u hu
      dsimp only
      have hval : invProfile lam a u = lam := ite_eq_left (hu.2.le.trans_eq hp1.symm)
      rw [hval]
      change - log p = 0
      rw [hp1, log_one, neg_zero]
    rw [setIntegral_congr_fun measurableSet_Ioo hzero, integral_zero, hp1, sub_self]
  · have hsplit : Ioo (0 : ℝ) 1 = Ioc 0 p ∪ Ioo p 1 :=
      (Ioc_union_Ioo_eq_Ioo ha_pos.le hp_lt1).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) p) (Ioo p 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
    have heq1 : EqOn (fun u ↦ - log (a (invProfile lam a u)))
        (fun _ ↦ - log p) (Ioc (0 : ℝ) p) :=
      fun u hu ↦ by
        dsimp only
        have hval : invProfile lam a u = lam := ite_eq_left hu.2
        rw [hval]
    have heq2 : EqOn (fun u ↦ - log (a (invProfile lam a u))) (fun u ↦ - log u) (Ioo p 1) :=
      fun u hu ↦ by
        dsimp only
        have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨ha_pos.trans hu.1, hu.2⟩
        rw [(invProfile_spec hlam ha_cont ha_strict ha_neg hu01).2.2 hu.1]
    have hint1 : IntegrableOn (fun u ↦ - log (a (invProfile lam a u))) (Ioc 0 p) volume :=
      (continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
        heq1.symm measurableSet_Ioc
    have hcont_log : ContinuousOn (fun u : ℝ ↦ - log u) (Icc p 1) :=
      (continuousOn_log.mono fun u (hu : u ∈ Icc p 1) ↦ (ha_pos.trans_le hu.1).ne').neg
    have hint2 : IntegrableOn (fun u ↦ - log (a (invProfile lam a u))) (Ioo p 1) volume :=
      (hcont_log.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
        heq2.symm measurableSet_Ioo
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioo hint1 hint2,
      setIntegral_congr_fun measurableSet_Ioc heq1,
      setIntegral_congr_fun measurableSet_Ioo heq2,
      setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal ha_pos.le, smul_eq_mul,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hp_lt1.le]
    have hderiv : ∀ u ∈ uIcc p 1, HasDerivAt (fun w : ℝ ↦ w - w * log w) (- log u) u :=
      fun u hu ↦ by
        rw [uIcc_of_le hp_lt1.le] at hu
        have hu_ne : u ≠ 0 := (ha_pos.trans_le hu.1).ne'
        have hmul : HasDerivAt (fun w : ℝ ↦ w * log w) (1 * log u + u * u⁻¹) u :=
          (hasDerivAt_id u).mul (hasDerivAt_log hu_ne)
        have hsub : HasDerivAt (fun w : ℝ ↦ w - w * log w) (1 - (1 * log u + u * u⁻¹)) u :=
          (hasDerivAt_id u).sub hmul
        convert hsub using 1
        rw [one_mul, mul_inv_cancel₀ hu_ne]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_log.mono (by rw [uIcc_of_le hp_lt1.le])).intervalIntegrable,
      log_one, mul_zero, sub_zero]
    ring

/-- The monotone limits coincide: `cavityLowerLim d lam = cavityUpperLim d lam` on
$[-\lambda, \lambda]$ for every $d \ge 1$ and $\lambda > 0$. -/
theorem cavityLowerLim_eq_cavityUpperLim {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam) :
    EqOn (cavityLowerLim d lam) (cavityUpperLim d lam) (Icc (-lam) lam) := by
  set a := cavityLowerLim d lam
  set b := cavityUpperLim d lam
  have ha_meas : AEStronglyMeasurable a (volume.restrict (Icc (-lam) lam)) :=
    cavityLowerLim_aestronglyMeasurable hd hlam.le
  have hb_meas : AEStronglyMeasurable b (volume.restrict (Icc (-lam) lam)) :=
    cavityUpperLim_aestronglyMeasurable hd hlam.le
  have ha_range : ∀ y ∈ Icc (-lam) lam, a y ∈ Icc 0 1 :=
    fun y hy ↦ cavityLowerLim_mem_Icc hd hlam.le hy
  have hb_range : ∀ y ∈ Icc (-lam) lam, b y ∈ Icc 0 1 :=
    fun y hy ↦ cavityUpperLim_mem_Icc hd hlam.le hy
  have ha_eq : ∀ x ∈ Icc (-lam) lam, a x = truncatedCavityOp d lam b x :=
    fun x hx ↦ cavityLowerLim_eq_op_upperLim hd hlam.le hx
  have hb_eq : ∀ x ∈ Icc (-lam) lam, b x = truncatedCavityOp d lam a x :=
    fun x hx ↦ cavityUpperLim_eq_op_lowerLim hd hlam.le hx
  have ha_low : ∀ y ∈ Icc (-lam) lam, exp (- (2 * lam) ^ d) ≤ a y := fun y hy ↦
    (ha_eq y hy).symm ▸ exp_neg_two_mul_rpow_le_truncatedCavityOp hd hb_meas hb_range hy
  have hb_low : ∀ y ∈ Icc (-lam) lam, exp (- (2 * lam) ^ d) ≤ b y := fun y hy ↦
    (hb_eq y hy).symm ▸ exp_neg_two_mul_rpow_le_truncatedCavityOp hd ha_meas ha_range hy
  have ha_cont : ContinuousOn a (Icc (-lam) lam) :=
    (truncatedCavityOp_continuousOn hd hlam.le hb_meas hb_range).congr ha_eq
  have hb_cont : ContinuousOn b (Icc (-lam) lam) :=
    (truncatedCavityOp_continuousOn hd hlam.le ha_meas ha_range).congr hb_eq
  have ha_strict : StrictAntiOn a (Icc (-lam) lam) :=
    (truncatedCavityOp_strictAntiOn hd (exp_pos _) hb_meas hb_range hb_low).congr
      fun x hx ↦ (ha_eq x hx).symm
  have hb_strict : StrictAntiOn b (Icc (-lam) lam) :=
    (truncatedCavityOp_strictAntiOn hd (exp_pos _) ha_meas ha_range ha_low).congr
      fun x hx ↦ (hb_eq x hx).symm
  have hneg_mem : -lam ∈ Icc (-lam) lam := ⟨le_rfl, by linarith⟩
  have hlam_mem : lam ∈ Icc (-lam) lam := ⟨by linarith, le_rfl⟩
  have ha_neg : a (-lam) = 1 :=
    (ha_eq (-lam) hneg_mem).trans (truncatedCavityOp_of_le_neg d lam b le_rfl)
  have hb_neg : b (-lam) = 1 :=
    (hb_eq (-lam) hneg_mem).trans (truncatedCavityOp_of_le_neg d lam a le_rfl)
  have ha_pos : 0 < a lam := (exp_pos _).trans_le (ha_low lam hlam_mem)
  have hb_pos : 0 < b lam := (exp_pos _).trans_le (hb_low lam hlam_mem)
  have hIab : ∫ u in Ioo (0 : ℝ) 1, ∫ v in Ioo (0 : ℝ) 1,
      (max (invProfile lam a u + invProfile lam b v) 0) ^ d = 1 - a lam :=
    double_integral_rpow_max_invProfile hd hlam ha_cont ha_strict ha_neg ha_pos
      (ha_range lam hlam_mem).2 hb_cont hb_strict hb_neg hb_pos hb_range ha_eq
  have hIba : ∫ v in Ioo (0 : ℝ) 1, ∫ u in Ioo (0 : ℝ) 1,
      (max (invProfile lam b v + invProfile lam a u) 0) ^ d = 1 - b lam :=
    double_integral_rpow_max_invProfile hd hlam hb_cont hb_strict hb_neg hb_pos
      (hb_range lam hlam_mem).2 ha_cont ha_strict ha_neg ha_pos ha_range hb_eq
  have hswap : ∫ u in Ioo (0 : ℝ) 1, ∫ v in Ioo (0 : ℝ) 1,
      (max (invProfile lam a u + invProfile lam b v) 0) ^ d =
      ∫ v in Ioo (0 : ℝ) 1, ∫ u in Ioo (0 : ℝ) 1,
      (max (invProfile lam b v + invProfile lam a u) 0) ^ d := by
    have hXa_meas : Measurable (invProfile lam a) :=
      (invProfile_antitone hlam ha_cont ha_strict ha_neg ha_pos).measurable
    have hXb_meas : Measurable (invProfile lam b) :=
      (invProfile_antitone hlam hb_cont hb_strict hb_neg hb_pos).measurable
    have hint_prod : Integrable
        (fun p : ℝ × ℝ ↦ (max (invProfile lam a p.1 + invProfile lam b p.2) 0) ^ d)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
      have hmeas_p : Measurable
          (fun p : ℝ × ℝ ↦ (max (invProfile lam a p.1 + invProfile lam b p.2) 0) ^ d) :=
        (((hXa_meas.comp measurable_fst).add (hXb_meas.comp measurable_snd)).max
          measurable_const).pow_const d
      refine (integrable_const ((2 * lam) ^ d)).mono' hmeas_p.aestronglyMeasurable ?_
      have h1 := ae_restrict_mem (μ := volume) measurableSet_Ioo (s := Ioo (0 : ℝ) 1)
      have hprod_ae : ∀ᵐ p ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod
          (volume.restrict (Ioo (0 : ℝ) 1))), p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 :=
        (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
          (by filter_upwards [h1] with u hu; filter_upwards [h1] with v hv; exact ⟨hu, hv⟩)
      filter_upwards [hprod_ae] with ⟨u, v⟩ ⟨hu, hv⟩
      have hXa := (invProfile_spec hlam ha_cont ha_strict ha_neg hu).1
      have hXb := (invProfile_spec hlam hb_cont hb_strict hb_neg hv).1
      rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (le_max_right _ _) _)]
      exact rpow_le_rpow (le_max_right _ _)
        (max_le (by linarith [hXa.2, hXb.2]) (by linarith)) (zero_le_one.trans hd)
    rw [integral_integral_swap hint_prod]
    congr 1; ext v; congr 1; ext u; rw [add_comm]
  have halam_eq : a lam = b lam := by linarith
  have hdiff_zero : ∫ y in Icc (-lam) lam, d * (lam + y) ^ (d - 1) * (b y - a y) = 0 := by
    have ha_log : - log (a lam) = ∫ y in Icc (-lam) lam, d * (lam + y) ^ (d - 1) * b y := by
      rw [ha_eq lam hlam_mem, truncatedCavityOp_eq_setIntegral hd hb_meas hb_range hlam_mem,
        log_exp, neg_neg]
    have hb_log : - log (b lam) = ∫ y in Icc (-lam) lam, d * (lam + y) ^ (d - 1) * a y := by
      rw [hb_eq lam hlam_mem, truncatedCavityOp_eq_setIntegral hd ha_meas ha_range hlam_mem,
        log_exp, neg_neg]
    have hsub_eq : (fun y ↦ d * (lam + y) ^ (d - 1) * (b y - a y)) =
        fun y ↦ d * (lam + y) ^ (d - 1) * b y - d * (lam + y) ^ (d - 1) * a y := by
      ext y; ring
    rw [hsub_eq, integral_sub
      (integrableOn_truncatedCavityKernel hd hb_meas hb_range hlam_mem)
      (integrableOn_truncatedCavityKernel hd ha_meas ha_range hlam_mem),
      ← ha_log, ← hb_log, halam_eq, sub_self]
  intro y hy
  by_contra hne
  have hlt : a y < b y := lt_of_le_of_ne (cavityLowerLim_le_cavityUpperLim hd hlam.le hy) hne
  have hcont_g : ContinuousOn (fun t ↦ d * (lam + t) ^ (d - 1) * (b t - a t)) (Icc (-lam) lam) :=
    ((continuous_const.mul ((continuous_const.add continuous_id).rpow_const
      fun _ ↦ Or.inr (sub_nonneg.mpr hd))).continuousOn).mul (hb_cont.sub ha_cont)
  have hnn_g : ∀ t ∈ Icc (-lam) lam, 0 ≤ d * (lam + t) ^ (d - 1) * (b t - a t) := fun t ht ↦
    mul_nonneg (mul_nonneg (zero_le_one.trans hd) (rpow_nonneg (by linarith [ht.1]) _))
      (sub_nonneg.mpr (cavityLowerLim_le_cavityUpperLim hd hlam.le ht))
  have hex_int : ∃ y₀ ∈ Ioo (-lam) lam, a y₀ < b y₀ := by
    have hcont_diff : ContinuousOn (fun t ↦ b t - a t) (Icc (-lam) lam) := hb_cont.sub ha_cont
    have hmem_nhds : {t | 0 < b t - a t} ∈ 𝓝[Icc (-lam) lam] y :=
      hcont_diff y hy (Ioi_mem_nhds (sub_pos.mpr hlt))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hmem_nhds
    rcases lt_or_eq_of_le hy.1 with hy1 | hy1_eq
    · rcases lt_or_eq_of_le hy.2 with hy2 | hy2_eq
      · exact ⟨y, ⟨hy1, hy2⟩, hlt⟩
      · let y₀ := lam - min (δ / 2) lam
        have hy₀_mem : y₀ ∈ Ioo (-lam) lam := by
          dsimp [y₀]; constructor <;>
            linarith [min_le_left (δ / 2) lam, min_le_right (δ / 2) lam,
              lt_min (half_pos hδ_pos) hlam]
        have hdist : dist y₀ y < δ := by
          rw [hy2_eq, Real.dist_eq, abs_of_neg (by linarith [hy₀_mem.2])]
          dsimp [y₀]; linarith [min_le_left (δ / 2) lam]
        exact ⟨y₀, hy₀_mem, sub_pos.mp (hδ ⟨hdist, ⟨hy₀_mem.1.le, hy₀_mem.2.le⟩⟩)⟩
    · exact (hlt.ne (by rw [← hy1_eq]; exact ha_neg.trans hb_neg.symm)).elim
  obtain ⟨y₀, hy₀_mem, hy₀_lt⟩ := hex_int
  have hpos_g0 : 0 < d * (lam + y₀) ^ (d - 1) * (b y₀ - a y₀) :=
    mul_pos (mul_pos (zero_lt_one.trans_le hd) (rpow_pos_of_pos (by linarith [hy₀_mem.1]) _))
      (sub_pos.mpr hy₀_lt)
  have hmem_nhds_g :
      {t | d * (lam + y₀) ^ (d - 1) * (b y₀ - a y₀) / 2 <
        d * (lam + t) ^ (d - 1) * (b t - a t)} ∈ 𝓝[Icc (-lam) lam] y₀ :=
    hcont_g y₀ ⟨hy₀_mem.1.le, hy₀_mem.2.le⟩
      (Ioi_mem_nhds (show d * (lam + y₀) ^ (d - 1) * (b y₀ - a y₀) / 2 <
        d * (lam + y₀) ^ (d - 1) * (b y₀ - a y₀) by linarith))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hmem_nhds_g
  let ε := min (δ / 2) (min (y₀ + lam) (lam - y₀))
  have hε_pos : 0 < ε :=
    lt_min (half_pos hδ_pos) (lt_min (by linarith [hy₀_mem.1]) (by linarith [hy₀_mem.2]))
  have hsub_ε : Icc y₀ (y₀ + ε) ⊆ Icc (-lam) lam := fun t ht ↦
    ⟨by linarith [ht.1, hy₀_mem.1],
      by linarith [ht.2, min_le_right (δ / 2) (min (y₀ + lam) (lam - y₀)),
        min_le_right (y₀ + lam) (lam - y₀)]⟩
  have hpos_int : 0 < ∫ t in Icc (-lam) lam, d * (lam + t) ^ (d - 1) * (b t - a t) := by
    have hlow_ε : (d * (lam + y₀) ^ (d - 1) * (b y₀ - a y₀) / 2) * ε ≤
        ∫ t in Icc y₀ (y₀ + ε), d * (lam + t) ^ (d - 1) * (b t - a t) := by
      have hconst_eq : ∫ _t in Icc y₀ (y₀ + ε),
          (d * (lam + y₀) ^ (d - 1) * (b y₀ - a y₀) / 2) =
          (d * (lam + y₀) ^ (d - 1) * (b y₀ - a y₀) / 2) * ε := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc, add_sub_cancel_left,
          ENNReal.toReal_ofReal hε_pos.le, smul_eq_mul, mul_comm]
      rw [← hconst_eq]
      refine setIntegral_mono_on (continuousOn_const.integrableOn_Icc (μ := volume))
        (hcont_g.integrableOn_Icc.mono_set hsub_ε) measurableSet_Icc fun t ht ↦ ?_
      have hdist : dist t y₀ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
        have hle1 : ε ≤ δ / 2 := min_le_left _ _
        linarith [ht.2]
      exact (hδ ⟨hdist, hsub_ε ht⟩).le
    have hmono := setIntegral_mono_set (hcont_g.integrableOn_Icc (μ := volume))
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hnn_g))
      hsub_ε.eventuallySubset
    have : 0 < (d * (lam + y₀) ^ (d - 1) * (b y₀ - a y₀) / 2) * ε :=
      mul_pos (half_pos hpos_g0) hε_pos
    linarith
  linarith

/-- **Existence of truncated cavity solutions**: for every $d \ge 1$ and $\lambda > 0$,
`cavityLowerLim d lam` solves `IsTruncatedCavitySolution d lam`. -/
theorem isTruncatedCavitySolution_cavityLowerLim {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam) :
    IsTruncatedCavitySolution d lam (cavityLowerLim d lam) := by
  refine ⟨cavityLowerLim_aestronglyMeasurable hd hlam.le,
    fun x hx ↦ cavityLowerLim_mem_Icc hd hlam.le hx, fun x hx ↦ ?_⟩
  rw [cavityLowerLim_eq_op_upperLim hd hlam.le hx]
  exact (truncatedCavityOp_congr_eqOn d lam (cavityLowerLim_eq_cavityUpperLim hd hlam) hx).symm

/-- **Existence of truncated cavity solutions** for all $d \ge 1$ and $\lambda > 0$. -/
theorem exists_isTruncatedCavitySolution_of_one_le {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam) :
    ∃ f : ℝ → ℝ, IsTruncatedCavitySolution d lam f :=
  ⟨cavityLowerLim d lam, isTruncatedCavitySolution_cavityLowerLim hd hlam⟩

/-- **Uniqueness of truncated cavity solutions**: any two solutions of
`IsTruncatedCavitySolution d lam` coincide pointwise on $[-\lambda, \lambda]$. -/
theorem eqOn_of_isTruncatedCavitySolution_of_one_le {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsTruncatedCavitySolution d lam f₁)
    (hf₂ : IsTruncatedCavitySolution d lam f₂) :
    EqOn f₁ f₂ (Icc (-lam) lam) := by
  have heq : ∀ {f : ℝ → ℝ}, IsTruncatedCavitySolution d lam f →
      EqOn f (cavityLowerLim d lam) (Icc (-lam) lam) := fun {f} hf x hx ↦ by
    have hlow : cavityLowerLim d lam x ≤ f x :=
      le_of_tendsto (tendsto_cavityLowerLim hd hlam.le hx)
        (Eventually.of_forall fun k ↦
          (cavityIter_sandwich_of_isTruncatedCavitySolution hd hlam.le hf k).1 x hx)
    have hhigh : f x ≤ cavityUpperLim d lam x :=
      ge_of_tendsto (tendsto_cavityUpperLim hd hlam.le hx)
        (Eventually.of_forall fun k ↦
          (cavityIter_sandwich_of_isTruncatedCavitySolution hd hlam.le hf k).2 x hx)
    linarith [cavityLowerLim_eq_cavityUpperLim hd hlam hx]
  exact (heq hf₁).trans (heq hf₂).symm

/-- Pointwise convergence $a_k(x) \to f(x)$ on $[-\lambda, \lambda]$ for any truncated cavity
solution $f$. -/
theorem tendsto_cavityLowerIter_of_isTruncatedCavitySolution {d lam : ℝ} (hd : 1 ≤ d)
    (hlam : 0 < lam) {f : ℝ → ℝ} (hf : IsTruncatedCavitySolution d lam f)
    {x : ℝ} (hx : x ∈ Icc (-lam) lam) :
    Tendsto (fun k ↦ cavityLowerIter d lam k x) atTop (𝓝 (f x)) := by
  have h := eqOn_of_isTruncatedCavitySolution_of_one_le hd hlam hf
    (isTruncatedCavitySolution_cavityLowerLim hd hlam) hx
  rw [h]
  exact tendsto_cavityLowerLim hd hlam.le hx

/-- Pointwise convergence $b_k(x) \to f(x)$ on $[-\lambda, \lambda]$ for any truncated cavity
solution $f$. -/
theorem tendsto_cavityUpperIter_of_isTruncatedCavitySolution {d lam : ℝ} (hd : 1 ≤ d)
    (hlam : 0 < lam) {f : ℝ → ℝ} (hf : IsTruncatedCavitySolution d lam f)
    {x : ℝ} (hx : x ∈ Icc (-lam) lam) :
    Tendsto (fun k ↦ cavityUpperIter d lam k x) atTop (𝓝 (f x)) := by
  have h := eqOn_of_isTruncatedCavitySolution_of_one_le hd hlam hf
    (isTruncatedCavitySolution_cavityLowerLim hd hlam) hx
  rw [h, cavityLowerLim_eq_cavityUpperLim hd hlam hx]
  exact tendsto_cavityUpperLim hd hlam.le hx

/-- Continuity of any truncated cavity solution on $[-\lambda, \lambda]$. -/
theorem IsTruncatedCavitySolution.continuousOn {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 ≤ lam)
    {f : ℝ → ℝ} (hf : IsTruncatedCavitySolution d lam f) :
    ContinuousOn f (Icc (-lam) lam) :=
  (truncatedCavityOp_continuousOn hd hlam hf.aestronglyMeasurable hf.2.1).congr
    fun _ hx ↦ hf.fixed_point hx

/-- Strict antitonicity of any truncated cavity solution on $[-\lambda, \lambda]$. -/
theorem IsTruncatedCavitySolution.strictAntiOn {d lam : ℝ} (hd : 1 ≤ d)
    {f : ℝ → ℝ} (hf : IsTruncatedCavitySolution d lam f) :
    StrictAntiOn f (Icc (-lam) lam) :=
  (truncatedCavityOp_strictAntiOn hd (exp_pos _) hf.aestronglyMeasurable hf.2.1
    fun _ hy ↦ (hf.fixed_point hy).symm ▸
      exp_neg_two_mul_rpow_le_truncatedCavityOp hd hf.aestronglyMeasurable hf.2.1 hy).congr
    fun _ hx ↦ (hf.fixed_point hx).symm

end QuantileUniqueness

section EntropyDoubleIntegral

/-- Exact double-integral representation of `truncatedCavityEntropy d lam f` for any truncated
cavity solution $f$. -/
theorem truncatedCavityEntropy_eq_double_integral {d lam : ℝ} (hd : 1 ≤ d)
    {f : ℝ → ℝ} (hf : IsTruncatedCavitySolution d lam f) :
    truncatedCavityEntropy d lam f =
      d * ∫ x in Icc (-lam) lam, ∫ y in Icc (-lam) lam,
        cavityKernel d (x + y) * f x * f y := by
  rw [truncatedCavityEntropy_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
  have hlog : - log (f x) = ∫ y in Icc (-lam) lam, cavityKernel d (x + y) * f y := by
    rw [hf.fixed_point hx,
      truncatedCavityOp_eq_integral_indicator hd hf.aestronglyMeasurable hf.2.1 hx,
      log_exp, neg_neg]
    rfl
  calc negMulLog (f x) = f x * (- log (f x)) := by rw [negMulLog_def]; ring
    _ = f x * ∫ y in Icc (-lam) lam, cavityKernel d (x + y) * f y := by rw [hlog]
    _ = ∫ y in Icc (-lam) lam, f x * (cavityKernel d (x + y) * f y) :=
        (integral_const_mul (f x) _).symm
    _ = ∫ y in Icc (-lam) lam, cavityKernel d (x + y) * f x * f y := by
        refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ by ring

private lemma tendsto_double_integral_of_pointwise {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    {seq : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (hf : IsTruncatedCavitySolution d lam f)
    (hseq_meas : ∀ k, AEStronglyMeasurable (seq k) (volume.restrict (Icc (-lam) lam)))
    (hseq_range : ∀ k x, seq k x ∈ Icc 0 1)
    (htend : ∀ x ∈ Icc (-lam) lam, Tendsto (fun k ↦ seq k x) atTop (𝓝 (f x))) :
    Tendsto (fun k ↦ d * ∫ x in Icc (-lam) lam, ∫ y in Icc (-lam) lam,
      cavityKernel d (x + y) * seq k x * seq k y)
      atTop (𝓝 (truncatedCavityEntropy d lam f)) := by
  rw [truncatedCavityEntropy_eq_double_integral hd hf]
  refine Tendsto.const_mul d ?_
  have hM : 0 ≤ 2 * lam := by linarith
  have hbound_pt : ∀ k, ∀ x ∈ Icc (-lam) lam, ∀ y ∈ Icc (-lam) lam,
      ‖cavityKernel d (x + y) * seq k x * seq k y‖ ≤ d * (2 * lam) ^ (d - 1) :=
    fun k x hx y hy ↦ by
      have hnn : 0 ≤ cavityKernel d (x + y) * seq k x * seq k y :=
        mul_nonneg (mul_nonneg (cavityKernel_nonneg hd _) (hseq_range k x).1) (hseq_range k y).1
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hle1 : cavityKernel d (x + y) * seq k x * seq k y ≤ cavityKernel d (x + y) := by
        have h1 : cavityKernel d (x + y) * seq k x ≤ cavityKernel d (x + y) := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (hseq_range k x).2 (cavityKernel_nonneg hd _)
        have h2 : cavityKernel d (x + y) * seq k x * seq k y ≤
            cavityKernel d (x + y) * seq k x := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (hseq_range k y).2
            (mul_nonneg (cavityKernel_nonneg hd _) (hseq_range k x).1)
        exact h2.trans h1
      exact hle1.trans (cavityKernel_le_bound hd hM (by linarith [hx.2, hy.2]))
  have hbound_y : ∀ x ∈ Icc (-lam) lam,
      Tendsto (fun k ↦ ∫ y in Icc (-lam) lam, cavityKernel d (x + y) * seq k x * seq k y)
        atTop (𝓝 (∫ y in Icc (-lam) lam, cavityKernel d (x + y) * f x * f y)) := fun x hx ↦ by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ d * (2 * lam) ^ (d - 1))
      (fun k ↦ (((measurable_cavityKernel d).comp
        (measurable_const.add measurable_id)).aestronglyMeasurable.mul_const _).mul (hseq_meas k))
      continuousOn_const.integrableOn_Icc (fun k ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact hbound_pt k x hx y hy
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact ((htend x hx).const_mul (cavityKernel d (x + y))).mul (htend y hy)
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ d * (2 * lam) ^ (d - 1) * (2 * lam))
    (fun k ↦ ?_) continuousOn_const.integrableOn_Icc (fun k ↦ ?_) ?_
  · have hker_prod : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ cavityKernel d (p.1 + p.2))
        ((volume.restrict (Icc (-lam) lam)).prod (volume.restrict (Icc (-lam) lam))) :=
      ((measurable_cavityKernel d).comp (measurable_fst.add measurable_snd)).aestronglyMeasurable
    have hF_meas : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ cavityKernel d (p.1 + p.2) * seq k p.1 * seq k p.2)
        ((volume.restrict (Icc (-lam) lam)).prod (volume.restrict (Icc (-lam) lam))) :=
      (hker_prod.mul ((hseq_meas k).comp_fst)).mul ((hseq_meas k).comp_snd)
    exact hF_meas.integral_prod_right'
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hnn : 0 ≤ ∫ y in Icc (-lam) lam, cavityKernel d (x + y) * seq k x * seq k y :=
      integral_nonneg_of_ae <| (ae_restrict_iff' measurableSet_Icc).mpr <|
        Eventually.of_forall fun y _ ↦
          mul_nonneg (mul_nonneg (cavityKernel_nonneg hd _) (hseq_range k x).1) (hseq_range k y).1
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hint_y : IntegrableOn (fun y ↦ cavityKernel d (x + y) * seq k x * seq k y)
        (Icc (-lam) lam) volume :=
      continuousOn_const.integrableOn_Icc.mono'
        ((((measurable_cavityKernel d).comp
          (measurable_const.add measurable_id)).aestronglyMeasurable.mul_const _).mul (hseq_meas k))
        ((ae_restrict_iff' measurableSet_Icc).mpr
          (Eventually.of_forall fun y hy ↦ hbound_pt k x hx y hy))
    calc ∫ y in Icc (-lam) lam, cavityKernel d (x + y) * seq k x * seq k y
        ≤ ∫ _y in Icc (-lam) lam, d * (2 * lam) ^ (d - 1) := by
          refine setIntegral_mono_on hint_y continuousOn_const.integrableOn_Icc measurableSet_Icc
            fun y hy ↦ ?_
          have h := hbound_pt k x hx y hy
          have hnn' : 0 ≤ cavityKernel d (x + y) * seq k x * seq k y :=
            mul_nonneg (mul_nonneg (cavityKernel_nonneg hd _) (hseq_range k x).1) (hseq_range k y).1
          rwa [Real.norm_eq_abs, abs_of_nonneg hnn'] at h
      _ = d * (2 * lam) ^ (d - 1) * (2 * lam) := by
          rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_neg_eq_add, ← two_mul,
            ENNReal.toReal_ofReal hM, smul_eq_mul, mul_comm]
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hbound_y x hx

/-- Convergence of the lower iterate double integrals to `truncatedCavityEntropy d lam f`. -/
theorem tendsto_double_integral_cavityLowerIter {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf : IsTruncatedCavitySolution d lam f) :
    Tendsto (fun k ↦ d * ∫ x in Icc (-lam) lam, ∫ y in Icc (-lam) lam,
      cavityKernel d (x + y) * cavityLowerIter d lam k x * cavityLowerIter d lam k y)
      atTop (𝓝 (truncatedCavityEntropy d lam f)) :=
  tendsto_double_integral_of_pointwise hd hlam hf
    (cavityLowerIter_aestronglyMeasurable hd hlam.le)
    (cavityLowerIter_mem_Icc d lam)
    (fun _ hx ↦ tendsto_cavityLowerIter_of_isTruncatedCavitySolution hd hlam hf hx)

/-- Convergence of the upper iterate double integrals to `truncatedCavityEntropy d lam f`. -/
theorem tendsto_double_integral_cavityUpperIter {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf : IsTruncatedCavitySolution d lam f) :
    Tendsto (fun k ↦ d * ∫ x in Icc (-lam) lam, ∫ y in Icc (-lam) lam,
      cavityKernel d (x + y) * cavityUpperIter d lam k x * cavityUpperIter d lam k y)
      atTop (𝓝 (truncatedCavityEntropy d lam f)) :=
  tendsto_double_integral_of_pointwise hd hlam hf
    (cavityUpperIter_aestronglyMeasurable hd hlam.le)
    (cavityUpperIter_mem_Icc d lam)
    (fun _ hx ↦ tendsto_cavityUpperIter_of_isTruncatedCavitySolution hd hlam hf hx)

end EntropyDoubleIntegral

end ProbabilityTheory
