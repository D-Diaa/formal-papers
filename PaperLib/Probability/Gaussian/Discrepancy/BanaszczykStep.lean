module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.Cdf.QuantileConvergence
import PaperLib.Probability.Gaussian.Ehrhard.Inequality
import PaperLib.Probability.GaussianDiscrepancy.GaussianScaling
import PaperLib.Probability.GaussianDiscrepancy.Isoperimetry
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Banaszczyk's Convex Gaussian-Measure Step Lemma

This module defines Banaszczyk's convex step operator
`PaperLib.ProbabilityTheory.banaszczykOp` and proves Banaszczyk's (1998) convex
Gaussian-measure step lemma unconditionally under standard Lean axioms.

Given a set $K \subseteq E$ and a vector $u \in E$, define
$$K * u := ((K - u) \cap (K + u)) + [-2, 2] \cdot u
  = \{x \in E \mid \exists y \in E,\, y + u \in K \wedge y - u \in K
    \wedge \exists s \in [-2, 2],\, x = y + s u\}.$$

## Main definitions

- `PaperLib.ProbabilityTheory.banaszczykOp`: the operator $K * u$.

## Main results

- `PaperLib.ProbabilityTheory.banaszczykOp_zero`,
  `PaperLib.ProbabilityTheory.convex_banaszczykOp`,
  `PaperLib.ProbabilityTheory.neg_mem_banaszczykOp`,
  `PaperLib.ProbabilityTheory.banaszczykOp_subset_union`,
  `PaperLib.ProbabilityTheory.isClosed_banaszczykOp`: structural properties of $K * u$,
  showing that $K * u$ preserves convexity, origin symmetry, and closedness, and
  satisfies $K * u \subseteq (K - u) \cup (K + u)$ whenever $K$ is convex.
- `PaperLib.ProbabilityTheory.stdGaussian_real_banaszczykOp_ge`: for every closed
  convex set $K \subseteq E$ on a finite-dimensional real inner product space
  with $\gamma_E(K) \ge 3/4$ and every vector $u \in E$ with $\|u\| \le 1/20000$,
  we have $\gamma_E(K * u) \ge \gamma_E(K)$.

## References

- W. Banaszczyk, *Balancing vectors and Gaussian measures of $n$-dimensional
  convex bodies*, Random Structures & Algorithms 12 (1998), 351–360.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped Pointwise ENNReal NNReal RealInnerProductSpace

public section

namespace PaperLib.ProbabilityTheory

/-! ### Banaszczyk's convex step operator and structural properties -/

/-- Banaszczyk's convex step operator: for a set `K` in a real vector space `E`
and a step vector `u : E`, `banaszczykOp K u` is the set of points `y + s • u`
with `y + u ∈ K`, `y - u ∈ K`, and `s ∈ [-2, 2]`. -/
def banaszczykOp {E : Type*} [AddCommGroup E] [Module ℝ E] (K : Set E) (u : E) : Set E :=
  {x : E | ∃ y : E, y + u ∈ K ∧ y - u ∈ K ∧ ∃ s ∈ Icc (-2 : ℝ) 2, x = y + s • u}

/-- Membership characterization for `banaszczykOp`. -/
theorem mem_banaszczykOp_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} {u x : E} :
    x ∈ banaszczykOp K u ↔
      ∃ y : E, y + u ∈ K ∧ y - u ∈ K ∧ ∃ s ∈ Icc (-2 : ℝ) 2, x = y + s • u := by
  rfl

/-- Applying `banaszczykOp` along the zero vector leaves every set unchanged. -/
@[simp]
theorem banaszczykOp_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (K : Set E) :
    banaszczykOp K 0 = K := by
  ext x
  simp only [mem_banaszczykOp_iff, add_zero, sub_zero, smul_zero]
  constructor
  · rintro ⟨y, hy, _, _, _, rfl⟩
    exact hy
  · intro hx
    exact ⟨x, hx, hx, 0, ⟨by norm_num, by norm_num⟩, rfl⟩

/-- `banaszczykOp K u` preserves convexity. -/
theorem convex_banaszczykOp {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hK : Convex ℝ K) (u : E) :
    Convex ℝ (banaszczykOp K u) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rcases hx₁ with ⟨y₁, hy₁p, hy₁m, s₁, hs₁, rfl⟩
  rcases hx₂ with ⟨y₂, hy₂p, hy₂m, s₂, hs₂, rfl⟩
  refine ⟨a • y₁ + b • y₂, ?_, ?_, a * s₁ + b * s₂,
    ⟨by nlinarith [hs₁.1, hs₂.1], by nlinarith [hs₁.2, hs₂.2]⟩, ?_⟩
  · have h : a • (y₁ + u) + b • (y₂ + u) = (a • y₁ + b • y₂) + u := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    rw [← h]; exact hK hy₁p hy₂p ha hb hab
  · have h : a • (y₁ - u) + b • (y₂ - u) = (a • y₁ + b • y₂) - u := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    rw [← h]; exact hK hy₁m hy₂m ha hb hab
  · rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]; abel

/-- `banaszczykOp K u` preserves origin symmetry. -/
theorem neg_mem_banaszczykOp {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hK_sym : ∀ x ∈ K, -x ∈ K) (u : E) {x : E}
    (hx : x ∈ banaszczykOp K u) :
    -x ∈ banaszczykOp K u := by
  rcases hx with ⟨y, hyp, hym, s, hs, rfl⟩
  refine ⟨-y, ?_, ?_, -s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
  · have h : -(y - u) = -y + u := by abel
    rw [← h]; exact hK_sym _ hym
  · have h : -(y + u) = -y - u := by abel
    rw [← h]; exact hK_sym _ hyp
  · rw [neg_add, neg_smul]

/-- For convex `K`, every point `x ∈ banaszczykOp K u` satisfies either
`x + u ∈ K` or `x - u ∈ K`. -/
theorem banaszczykOp_subset_union {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hK : Convex ℝ K) (u : E) :
    banaszczykOp K u ⊆ {x : E | x + u ∈ K ∨ x - u ∈ K} := by
  rintro x ⟨y, hyp, hym, s, hs, rfl⟩
  rcases le_or_gt 0 s with hs0 | hs0
  · right
    have hcomb : ((2 - s) / 2) • (y - u) + (s / 2) • (y + u) = (y + s • u) - u := by
      module
    rw [← hcomb]
    exact hK hym hyp (by linarith [hs.2]) (by linarith) (by ring)
  · left
    have hcomb : ((-s) / 2) • (y - u) + ((2 + s) / 2) • (y + u) = (y + s • u) + u := by
      module
    rw [← hcomb]
    exact hK hym hyp (by linarith) (by linarith [hs.1]) (by ring)

/-- `banaszczykOp K u` preserves closedness in any real normed space. -/
theorem isClosed_banaszczykOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsClosed K) (u : E) :
    IsClosed (banaszczykOp K u) := by
  refine IsSeqClosed.isClosed fun xn x hxn hlim ↦ ?_
  choose yn hynp hynm sn hsn hxeq using hxn
  obtain ⟨s, hs, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hsn
  have hy_lim : Tendsto (fun n ↦ yn (φ n)) atTop (𝓝 (x - s • u)) := by
    have hsub : (fun n ↦ yn (φ n)) = fun n ↦ xn (φ n) - sn (φ n) • u := by
      ext n; rw [hxeq (φ n)]; abel
    rw [hsub]
    exact (hlim.comp hφ_mono.tendsto_atTop).sub (hφ_lim.smul_const u)
  refine ⟨x - s • u, ?_, ?_, s, hs, by abel⟩
  · exact hK.mem_of_tendsto (hy_lim.add tendsto_const_nhds)
      (Eventually.of_forall fun n ↦ hynp (φ n))
  · exact hK.mem_of_tendsto (hy_lim.sub tendsto_const_nhds)
      (Eventually.of_forall fun n ↦ hynm (φ n))

/-! ### Part 1: One-dimensional Gaussian constant inequalities -/

private lemma stdGaussian_real_eq_gaussianReal' :
    stdGaussian ℝ = gaussianReal 0 1 := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_gaussianReal]
  have hL := charFunDual_stdGaussian (E := ℝ) (t • ContinuousLinearMap.id ℝ ℝ)
  have hchar : charFun (stdGaussian ℝ) t =
      charFunDual (stdGaussian ℝ) (t • ContinuousLinearMap.id ℝ ℝ) := by
    rw [charFun_apply_real, charFunDual_apply]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [mul_comm]
  rw [hchar, hL]
  have hnorm : ‖t • ContinuousLinearMap.id ℝ ℝ‖ = |t| := by
    rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one]
  rw [hnorm, ← Complex.ofReal_pow, sq_abs]
  simp [neg_div]

private lemma continuous_cdf_gaussianReal_zero_one :
    Continuous (cdf (gaussianReal 0 1)) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt

private lemma hasDerivAt_gaussianPDFReal_zero_one' (s : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-s * gaussianPDFReal 0 1 s) s := by
  simpa using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 s

private lemma continuous_gaussianPDFReal_zero_one :
    Continuous (gaussianPDFReal 0 1) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_gaussianPDFReal_zero_one' x).continuousAt

private lemma integral_Ioi_comp_add_right (f : ℝ → ℝ) (t r : ℝ) :
    ∫ x in Ioi t, f (x + r) = ∫ y in Ioi (t + r), f y := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have heq : (Ioi t).indicator (fun x ↦ f (x + r)) =
      fun x ↦ (Ioi (t + r)).indicator f (x + r) := by
    ext x
    by_cases hx : t < x
    · have hx' : t + r < x + r := by linarith
      simp [indicator_of_mem (mem_Ioi.mpr hx), indicator_of_mem (mem_Ioi.mpr hx')]
    · have hx' : ¬t + r < x + r := by linarith
      simp [indicator_of_notMem (show x ∉ Ioi t from hx),
        indicator_of_notMem (show x + r ∉ Ioi (t + r) from hx')]
  rw [heq, integral_add_right_eq_self]

private lemma gaussianSymStripMass_eq_two_cdf_sub_one {r : ℝ} (hr : 0 ≤ r) :
    gaussianSymStripMass r = 2 * cdf (gaussianReal 0 1) r - 1 := by
  rw [gaussianSymStripMass_eq_one_sub_two_gaussianQ hr, gaussianQ_eq_cdf_neg,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  ring

private lemma gaussianSymStripMass_mem_Ioo {r : ℝ} (hr : 0 < r) :
    gaussianSymStripMass r ∈ Ioo (0 : ℝ) 1 := by
  rw [gaussianSymStripMass_eq_two_cdf_sub_one hr.le]
  have h0 : (1 / 2 : ℝ) < cdf (gaussianReal 0 1) r := by
    rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hr
  exact ⟨by linarith, by linarith [TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero r]⟩

private lemma inv_20000_lt_cdf_neg_three :
    (1 / 20000 : ℝ) < cdf (gaussianReal 0 1) (-3) := by
  have h1 : (1 : ℝ) * gaussianPDFReal 0 1 (3 + 1) ≤ (gaussianReal 0 1).real (Ioi 3) :=
    TauCeti.Probability.mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal
      (m := 0) (s := 3) (t := 1) 1 (by norm_num)
  have h2 : (gaussianReal 0 1).real (Ioi 3) = cdf (gaussianReal 0 1) (-3) := by
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero 3]; norm_num
  rw [one_mul, h2] at h1
  have h3 : (1 / 20000 : ℝ) < gaussianPDFReal 0 1 4 := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hsqrt : Real.sqrt (2 * Real.pi) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]; nlinarith [Real.pi_lt_four]
    have hexp8 : Real.exp 8 < 6561 := by
      have hpow : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]
      have hlt : (Real.exp 1) ^ 8 < (3 : ℝ) ^ 8 :=
        pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by norm_num)
      linarith [show (3 : ℝ) ^ 8 = 6561 by norm_num]
    have hprod : Real.sqrt (2 * Real.pi) * Real.exp 8 < 20000 := by
      nlinarith [Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi), Real.exp_pos 8]
    rw [show -(4 : ℝ) ^ 2 / 2 = -8 by norm_num, Real.exp_neg, ← mul_inv, one_div]
    exact inv_strictAnti₀ (by positivity) hprod
  exact lt_of_lt_of_le h3 (by norm_num at h1; exact h1)

private lemma banaszczyk_t0_lt_neg_three {r : ℝ} (hr : 0 < r) (hr_le : r ≤ 1 / 20000) :
    stdNormalQuantile (gaussianSymStripMass r) < -3 := by
  have hm := gaussianSymStripMass_mem_Ioo hr
  have hlt : cdf (gaussianReal 0 1) (stdNormalQuantile (gaussianSymStripMass r)) <
      cdf (gaussianReal 0 1) (-3) := by
    rw [cdf_gaussianReal_stdNormalQuantile hm.1 hm.2]
    exact lt_trans (gaussianSymStripMass_lt_self hr)
      (lt_of_le_of_lt hr_le inv_20000_lt_cdf_neg_three)
  exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.mp hlt

private lemma cdf_add_lt_one_sixth {t₀ r : ℝ} (ht₀ : t₀ < -3) (hr_le : r ≤ 1 / 20000) :
    cdf (gaussianReal 0 1) (t₀ + r) < 1 / 6 := by
  have h2 : cdf (gaussianReal 0 1) (t₀ + r) < cdf (gaussianReal 0 1) (-2) :=
    TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith)
  have h4 : gaussianQ 2 < (1 / 2 : ℝ) * Real.exp (-(2 : ℝ) ^ 2 / 2) :=
    gaussianQ_lt_half_mul_exp_neg_sq_div_two (by norm_num)
  have h5 : (1 / 2 : ℝ) * Real.exp (-(2 : ℝ) ^ 2 / 2) < 1 / 6 := by
    have hexp2 : (3 : ℝ) < Real.exp 2 := by
      have hpow : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_one_gt_d9]
    rw [show -(2 : ℝ) ^ 2 / 2 = -2 by norm_num, Real.exp_neg]
    linarith [inv_strictAnti₀ (by norm_num) hexp2]
  linarith [gaussianQ_eq_cdf_neg 2]

private lemma hasDerivAt_cdf_antideriv (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x * cdf (gaussianReal 0 1) x + gaussianPDFReal 0 1 x)
      (cdf (gaussianReal 0 1) s) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x * cdf (gaussianReal 0 1) x)
      (1 * cdf (gaussianReal 0 1) s + s * gaussianPDFReal 0 1 s) s :=
    (hasDerivAt_id s).mul (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero s)
  exact (h1.add (hasDerivAt_gaussianPDFReal_zero_one' s)).congr_deriv (by ring)

private lemma tendsto_gaussianPDFReal_atBot :
    Tendsto (gaussianPDFReal 0 1) atBot (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ ↦ -(x ^ 2) / 2) atBot atBot := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ 2) atBot atTop := by
      have hpow : Tendsto (fun y : ℝ ↦ y ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
      simpa [Function.comp_def] using hpow.comp tendsto_neg_atBot_atTop
    exact Tendsto.atBot_div_const (by norm_num : (0 : ℝ) < 2) (tendsto_neg_atTop_atBot.comp h1)
  have hmul := tendsto_const_nhds (x := (Real.sqrt (2 * Real.pi))⁻¹)
    |>.mul (Real.tendsto_exp_atBot.comp hsq)
  rw [mul_zero] at hmul
  exact hmul.congr fun x ↦ by simp [gaussianPDFReal_def]

private lemma tendsto_cdf_antideriv_atBot :
    Tendsto (fun x : ℝ ↦ x * cdf (gaussianReal 0 1) x + gaussianPDFReal 0 1 x) atBot (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_gaussianPDFReal_atBot ?_ ?_
  · filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    have hq := mul_gaussianQ_lt_gaussianPDFReal (-x)
    have hpdf : gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by simp [gaussianPDFReal_def]
    rw [gaussianQ_eq_cdf_neg, neg_neg, hpdf] at hq; linarith
  · filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    nlinarith [TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x]

private lemma integrableOn_cdf_Iic {t : ℝ} (ht : t ≤ 0) :
    IntegrableOn (cdf (gaussianReal 0 1)) (Iic t) volume := by
  have hdom : IntegrableOn (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi) / 2) * gaussianPDFReal 0 1 x)
      (Iic t) volume :=
    ((integrable_gaussianPDFReal 0 (1 : ℝ≥0)).const_mul _).integrableOn
  refine hdom.mono' continuous_cdf_gaussianReal_zero_one.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
  rw [Real.norm_of_nonneg (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x).le]
  have hq := gaussianQ_le_half_mul_exp_neg_sq_div_two (show 0 ≤ -x by linarith [mem_Iic.mp hx])
  rw [gaussianQ_eq_cdf_neg, neg_neg] at hq
  have hpdf : (Real.sqrt (2 * Real.pi) / 2) * gaussianPDFReal 0 1 x =
      (1 / 2 : ℝ) * Real.exp (-x ^ 2 / 2) := by
    rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
    have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp
  rw [hpdf]; simpa using hq

private lemma integral_Iic_cdf_le_div_three {r : ℝ} (hr : 0 < r) (hr_le : r ≤ 1 / 20000) :
    ∫ s in Iic (stdNormalQuantile (gaussianSymStripMass r)), cdf (gaussianReal 0 1) s ≤ r / 3 := by
  set t₀ := stdNormalQuantile (gaussianSymStripMass r)
  have ht₀ : t₀ < -3 := banaszczyk_t0_lt_neg_three hr hr_le
  have hint_eq : ∫ s in Iic t₀, cdf (gaussianReal 0 1) s =
      t₀ * cdf (gaussianReal 0 1) t₀ + gaussianPDFReal 0 1 t₀ := by
    simpa using integral_Iic_of_hasDerivAt_of_tendsto'
      (fun s _ ↦ hasDerivAt_cdf_antideriv s) (integrableOn_cdf_Iic (by linarith))
      tendsto_cdf_antideriv_atBot
  rw [hint_eq]
  set x := -t₀ with hx_def
  have hx3 : 3 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hcdf_eq : cdf (gaussianReal 0 1) t₀ = gaussianQ x := by
    rw [gaussianQ_eq_cdf_neg, hx_def, neg_neg]
  have hpdf_eq : gaussianPDFReal 0 1 t₀ = gaussianPDFReal 0 1 x := by
    simp [gaussianPDFReal_def, hx_def]
  have hmills : x / (x ^ 2 + 1) < millsRatio x := div_add_one_lt_millsRatio x
  have hpdf_pos : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  have h1 : t₀ * cdf (gaussianReal 0 1) t₀ + gaussianPDFReal 0 1 t₀ =
      gaussianPDFReal 0 1 x * (1 - x * millsRatio x) := by
    rw [hcdf_eq, hpdf_eq, gaussianQ_eq_millsRatio_mul_gaussianPDFReal, show t₀ = -x by linarith]
    ring
  have h2 : 1 - x * millsRatio x < 1 / (x ^ 2 + 1) := by
    have hmul := mul_lt_mul_of_pos_left hmills hx0
    have halg : 1 - x * (x / (x ^ 2 + 1)) = 1 / (x ^ 2 + 1) := by
      have hd : x ^ 2 + 1 ≠ 0 := by positivity
      field_simp; ring
    linarith
  have h3 : gaussianPDFReal 0 1 x * (1 / (x ^ 2 + 1)) < gaussianQ x / x := by
    have hmul := mul_lt_mul_of_pos_right hmills hpdf_pos
    rw [← gaussianQ_eq_millsRatio_mul_gaussianPDFReal] at hmul
    rw [lt_div_iff₀ hx0]
    have halg : gaussianPDFReal 0 1 x * (1 / (x ^ 2 + 1)) * x =
        x / (x ^ 2 + 1) * gaussianPDFReal 0 1 x := by ring
    linarith
  have hq_lt_r : gaussianQ x < r := by
    have hm := gaussianSymStripMass_mem_Ioo hr
    rw [← hcdf_eq, cdf_gaussianReal_stdNormalQuantile hm.1 hm.2]
    exact gaussianSymStripMass_lt_self hr
  have hdiv : gaussianQ x / x < r / 3 := calc
    gaussianQ x / x < r / x := div_lt_div_of_pos_right hq_lt_r hx0
    _ < r / 3 := div_lt_div_of_pos_left hr (by norm_num) hx3
  linarith [mul_lt_mul_of_pos_left h2 hpdf_pos]

private lemma integral_Icc_cdf_sub_ge_div_three {r : ℝ} (hr : 0 < r) (hr_le : r ≤ 1 / 20000) :
    r / 3 ≤ ∫ s in (stdNormalQuantile (gaussianSymStripMass r))..(-r / 2),
      (cdf (gaussianReal 0 1) (s + r) - cdf (gaussianReal 0 1) s) := by
  set t₀ := stdNormalQuantile (gaussianSymStripMass r)
  have ht₀ : t₀ < -3 := banaszczyk_t0_lt_neg_three hr hr_le
  have hcont := continuous_cdf_gaussianReal_zero_one
  have hint1 : IntervalIntegrable (fun s ↦ cdf (gaussianReal 0 1) (s + r)) volume t₀ (-r / 2) :=
    (hcont.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (cdf (gaussianReal 0 1)) volume t₀ (-r / 2) :=
    hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_comp_add_right (f := fun x ↦ cdf (gaussianReal 0 1) x) r]
  have hshift : (∫ x in (t₀ + r)..(-r / 2 + r), cdf (gaussianReal 0 1) x) -
      (∫ s in t₀..(-r / 2), cdf (gaussianReal 0 1) s) =
      (∫ x in (-r / 2)..(r / 2), cdf (gaussianReal 0 1) x) -
      (∫ x in t₀..(t₀ + r), cdf (gaussianReal 0 1) x) := by
    have hA := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) t₀ (t₀ + r))
      (hcont.intervalIntegrable (μ := volume) (t₀ + r) (-r / 2))
    have hB := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (t₀ + r) (-r / 2))
      (hcont.intervalIntegrable (μ := volume) (-r / 2) (r / 2))
    rw [show -r / 2 + r = r / 2 by ring]; linarith
  rw [hshift]
  have hmid : ∫ x in (-r / 2)..(r / 2), cdf (gaussianReal 0 1) x = r / 2 := by
    have hneg : ∫ x in (-r / 2)..(r / 2), cdf (gaussianReal 0 1) (-x) =
        ∫ x in (-r / 2)..(r / 2), cdf (gaussianReal 0 1) x := by
      have h := intervalIntegral.integral_comp_neg (f := fun x ↦ cdf (gaussianReal 0 1) x)
        (a := -r / 2) (b := r / 2)
      rw [show -(-r / 2) = r / 2 by ring, show -(r / 2) = -r / 2 by ring] at h; exact h
    have hint_neg : IntervalIntegrable (fun x ↦ cdf (gaussianReal 0 1) (-x))
        volume (-r / 2) (r / 2) :=
      (hcont.comp continuous_neg).intervalIntegrable _ _
    have hsum : (∫ x in (-r / 2)..(r / 2), cdf (gaussianReal 0 1) x) +
        (∫ x in (-r / 2)..(r / 2), cdf (gaussianReal 0 1) (-x)) = r := by
      rw [← intervalIntegral.integral_add (hcont.intervalIntegrable _ _) hint_neg]
      simp_rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg, add_sub_cancel]
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
    linarith
  have htail : ∫ x in t₀..(t₀ + r), cdf (gaussianReal 0 1) x ≤ r / 6 := by
    calc ∫ x in t₀..(t₀ + r), cdf (gaussianReal 0 1) x
        ≤ ∫ _ in t₀..(t₀ + r), (1 / 6 : ℝ) :=
          intervalIntegral.integral_mono_on (by linarith)
            (hcont.intervalIntegrable _ _) intervalIntegrable_const fun x hx ↦
              le_trans ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
                hx.2) (cdf_add_lt_one_sixth ht₀ hr_le).le
      _ = r / 6 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  linarith

/-! ### Part 2: Smooth linear-quantile comparison -/

private lemma integrable_cdf_mul_pdf {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_bdd : ∀ s, ‖f s‖ ≤ 1) (c : ℝ) :
    Integrable (fun s : ℝ ↦ f s * gaussianPDFReal 0 1 (s + c)) volume := by
  have hpdf := (integrable_gaussianPDFReal 0 (1 : ℝ≥0)).comp_add_right c
  refine hpdf.mono' (hf_meas.mul (continuous_gaussianPDFReal_zero_one.comp
    (continuous_id.add continuous_const)).aestronglyMeasurable) (Eventually.of_forall fun s ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
  exact mul_le_of_le_one_left (gaussianPDFReal_nonneg 0 1 _) (hf_bdd s)

private lemma integrable_pdf_affine_mul_cdf {a b c : ℝ} (hb : b ≠ 0) :
    Integrable (fun s : ℝ ↦
      gaussianPDFReal 0 1 (a - b * s) * cdf (gaussianReal 0 1) (s + c)) volume := by
  have hpdf : Integrable (fun s : ℝ ↦ gaussianPDFReal 0 1 (a - b * s)) volume := by
    have h1 := ((integrable_gaussianPDFReal 0 (1 : ℝ≥0)).comp_add_right a).comp_mul_left'
      (neg_ne_zero.mpr hb)
    exact h1.congr (Eventually.of_forall fun s ↦ by ring_nf)
  have hcont : Continuous (fun s : ℝ ↦
      gaussianPDFReal 0 1 (a - b * s) * cdf (gaussianReal 0 1) (s + c)) :=
    (continuous_gaussianPDFReal_zero_one.comp
      (continuous_const.sub (continuous_const.mul continuous_id))).mul
      (continuous_cdf_gaussianReal_zero_one.comp (continuous_id.add continuous_const))
  refine hpdf.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 _),
    Real.norm_of_nonneg (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).le]
  exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 _)
    (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _).le

private lemma tendsto_cdf_mul_cdf_affine_atBot (a b : ℝ) :
    Tendsto (fun s : ℝ ↦ cdf (gaussianReal 0 1) s * cdf (gaussianReal 0 1) (a - b * s))
      atBot (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_cdf_atBot (gaussianReal 0 1))
    (fun _ ↦ mul_nonneg (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).le
      (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).le)
    (fun _ ↦ mul_le_of_le_one_right (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).le
      (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _).le)

private lemma tendsto_cdf_mul_cdf_affine_atTop {a b : ℝ} (hb : 0 < b) (c : ℝ) :
    Tendsto (fun s : ℝ ↦ cdf (gaussianReal 0 1) (s + c) * cdf (gaussianReal 0 1) (a - b * s))
      atTop (𝓝 0) := by
  have hlin : Tendsto (fun s : ℝ ↦ a - b * s) atTop atBot := by
    have hneg := tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hb tendsto_id)
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left atTop a hneg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_cdf_atBot (gaussianReal 0 1)).comp hlin)
    (fun _ ↦ mul_nonneg (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).le
      (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).le)
    (fun _ ↦ mul_le_of_le_one_left (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).le
      (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _).le)

private lemma hasDerivAt_cdf_shift_mul_cdf_affine (a b c s : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ cdf (gaussianReal 0 1) (x + c) * cdf (gaussianReal 0 1) (a - b * x))
      (cdf (gaussianReal 0 1) (a - b * s) * gaussianPDFReal 0 1 (s + c) -
        b * (gaussianPDFReal 0 1 (a - b * s) * cdf (gaussianReal 0 1) (s + c))) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ cdf (gaussianReal 0 1) (x + c))
      (gaussianPDFReal 0 1 (s + c)) s := by
    have h := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (s + c)).comp s
      ((hasDerivAt_id s).add_const c)
    simpa [Function.comp_def] using h
  have h2 : HasDerivAt (fun x : ℝ ↦ cdf (gaussianReal 0 1) (a - b * x))
      (gaussianPDFReal 0 1 (a - b * s) * (-b)) s := by
    have hl : HasDerivAt (fun x : ℝ ↦ a - b * x) (-b) s := by
      have h := (hasDerivAt_const s a).sub ((hasDerivAt_id s).const_mul b)
      simpa [Pi.sub_def] using h
    have h := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (a - b * s)).comp s hl
    simpa [Function.comp_def] using h
  convert h1.mul h2 using 1; ring

private lemma gaussianPDFReal_antitone_on_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    gaussianPDFReal 0 1 y ≤ gaussianPDFReal 0 1 x := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)

private lemma linear_quantile_step_ge {r a b : ℝ} (hr : 0 < r) (hr_le : r ≤ 1 / 20000)
    (hb : 0 < b)
    (hc : 0 < a - b * stdNormalQuantile (gaussianSymStripMass r))
    (ha_mid : 0 ≤ a + b * r / 2) :
    ∫ s, cdf (gaussianReal 0 1) (a - b * s) * gaussianPDFReal 0 1 s ≤
      cdf (gaussianReal 0 1) (stdNormalQuantile (gaussianSymStripMass r) + r) *
        cdf (gaussianReal 0 1) (a - b * stdNormalQuantile (gaussianSymStripMass r)) +
      ∫ s in Ioi (stdNormalQuantile (gaussianSymStripMass r)),
        cdf (gaussianReal 0 1) (a - b * s) * gaussianPDFReal 0 1 (s + r) := by
  set t₀ := stdNormalQuantile (gaussianSymStripMass r)
  set c := a - b * t₀
  set pL : ℝ → ℝ := fun s ↦ cdf (gaussianReal 0 1) (a - b * s)
  have hpL_meas : AEStronglyMeasurable pL volume :=
    (continuous_cdf_gaussianReal_zero_one.comp
      (continuous_const.sub (continuous_const.mul continuous_id))).aestronglyMeasurable
  have hpL_bdd : ∀ s, ‖pL s‖ ≤ 1 := fun s ↦ by
    rw [Real.norm_of_nonneg (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).le]
    exact (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _).le
  have hint_pL0 : Integrable (fun s ↦ pL s * gaussianPDFReal 0 1 s) volume := by
    simpa using integrable_cdf_mul_pdf hpL_meas hpL_bdd 0
  have hint_pLr : Integrable (fun s ↦ pL s * gaussianPDFReal 0 1 (s + r)) volume :=
    integrable_cdf_mul_pdf hpL_meas hpL_bdd r
  have hint_q0 : Integrable
      (fun s ↦ gaussianPDFReal 0 1 (a - b * s) * cdf (gaussianReal 0 1) s) volume := by
    simpa using integrable_pdf_affine_mul_cdf (a := a) hb.ne' (c := 0)
  have hint_qr : Integrable
      (fun s ↦ gaussianPDFReal 0 1 (a - b * s) * cdf (gaussianReal 0 1) (s + r)) volume :=
    integrable_pdf_affine_mul_cdf (a := a) hb.ne' (c := r)
  have hibp_left :
      (∫ s in Iic t₀, pL s * gaussianPDFReal 0 1 s) -
      b * (∫ s in Iic t₀, gaussianPDFReal 0 1 (a - b * s) * cdf (gaussianReal 0 1) s) =
        cdf (gaussianReal 0 1) t₀ * pL t₀ := by
    have h := integral_Iic_of_hasDerivAt_of_tendsto' (a := t₀) (m := 0)
      (f := fun s ↦ cdf (gaussianReal 0 1) s * pL s)
      (f' := fun s ↦ pL s * gaussianPDFReal 0 1 s -
        b * (gaussianPDFReal 0 1 (a - b * s) * cdf (gaussianReal 0 1) s))
      (fun s _ ↦ by simpa using hasDerivAt_cdf_shift_mul_cdf_affine a b 0 s)
      (hint_pL0.integrableOn.sub (hint_q0.integrableOn.const_mul b))
      (tendsto_cdf_mul_cdf_affine_atBot a b)
    rwa [integral_sub hint_pL0.integrableOn (hint_q0.integrableOn.const_mul b),
      integral_const_mul, sub_zero] at h
  have hibp_right : ∀ d : ℝ,
      (∫ s in Ioi t₀, pL s * gaussianPDFReal 0 1 (s + d)) -
      b * (∫ s in Ioi t₀, gaussianPDFReal 0 1 (a - b * s) * cdf (gaussianReal 0 1) (s + d)) =
        -(cdf (gaussianReal 0 1) (t₀ + d) * pL t₀) := fun d ↦ by
    have h1 := (integrable_cdf_mul_pdf hpL_meas hpL_bdd d).integrableOn (s := Ioi t₀)
    have h2 := ((integrable_pdf_affine_mul_cdf (a := a) hb.ne' (c := d)).integrableOn
      (s := Ioi t₀)).const_mul b
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := t₀) (m := 0)
      (f := fun s ↦ cdf (gaussianReal 0 1) (s + d) * pL s)
      (f' := fun s ↦ pL s * gaussianPDFReal 0 1 (s + d) -
        b * (gaussianPDFReal 0 1 (a - b * s) * cdf (gaussianReal 0 1) (s + d)))
      (fun s _ ↦ hasDerivAt_cdf_shift_mul_cdf_affine a b d s) (h1.sub h2)
      (tendsto_cdf_mul_cdf_affine_atTop (a := a) hb d)
    rwa [integral_sub h1 h2, integral_const_mul, zero_sub] at h
  have hibp_right0 :
      (∫ s in Ioi t₀, pL s * gaussianPDFReal 0 1 s) -
      b * (∫ s in Ioi t₀, gaussianPDFReal 0 1 (a - b * s) * cdf (gaussianReal 0 1) s) =
        -(cdf (gaussianReal 0 1) t₀ * pL t₀) := by simpa using hibp_right 0
  have hibp_rightr := hibp_right r
  have hsplit_pL0 :
      ∫ s, pL s * gaussianPDFReal 0 1 s =
        (∫ s in Iic t₀, pL s * gaussianPDFReal 0 1 s) +
        (∫ s in Ioi t₀, pL s * gaussianPDFReal 0 1 s) := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_pL0.integrableOn hint_pL0.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
  have hsub_int :
      (∫ s in Ioi t₀, gaussianPDFReal 0 1 (a - b * s) * cdf (gaussianReal 0 1) (s + r)) -
      (∫ s in Ioi t₀, gaussianPDFReal 0 1 (a - b * s) * cdf (gaussianReal 0 1) s) =
      ∫ s in Ioi t₀, gaussianPDFReal 0 1 (a - b * s) *
        (cdf (gaussianReal 0 1) (s + r) - cdf (gaussianReal 0 1) s) := by
    rw [← integral_sub hint_qr.integrableOn hint_q0.integrableOn]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ by ring)
  have hdiff_eq :
      (cdf (gaussianReal 0 1) (t₀ + r) * pL t₀ +
        ∫ s in Ioi t₀, pL s * gaussianPDFReal 0 1 (s + r)) -
      ∫ s, pL s * gaussianPDFReal 0 1 s =
        b * (∫ s in Ioi t₀, gaussianPDFReal 0 1 (a - b * s) *
              (cdf (gaussianReal 0 1) (s + r) - cdf (gaussianReal 0 1) s)) -
        b * (∫ s in Iic t₀, gaussianPDFReal 0 1 (a - b * s) * cdf (gaussianReal 0 1) s) := by
    rw [← hsub_int, mul_sub]; linarith
  have ht₀ : t₀ < -3 := banaszczyk_t0_lt_neg_three hr hr_le
  have hleft_le :
      ∫ s in Iic t₀, gaussianPDFReal 0 1 (a - b * s) * cdf (gaussianReal 0 1) s ≤
        gaussianPDFReal 0 1 c * ∫ s in Iic t₀, cdf (gaussianReal 0 1) s := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_q0.integrableOn
      ((integrableOn_cdf_Iic (by linarith)).const_mul (gaussianPDFReal 0 1 c))
      measurableSet_Iic fun s hs ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (gaussianPDFReal_antitone_on_nonneg hc.le (by nlinarith [mem_Iic.mp hs]))
      (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero s).le
  have hmid_le :
      gaussianPDFReal 0 1 c *
        ∫ s in t₀..(-r / 2), (cdf (gaussianReal 0 1) (s + r) - cdf (gaussianReal 0 1) s) ≤
      ∫ s in Ioi t₀, gaussianPDFReal 0 1 (a - b * s) *
        (cdf (gaussianReal 0 1) (s + r) - cdf (gaussianReal 0 1) s) := by
    have ht₀_lt_mid : t₀ ≤ -r / 2 := by linarith
    have hnonneg : ∀ s, 0 ≤ gaussianPDFReal 0 1 (a - b * s) *
        (cdf (gaussianReal 0 1) (s + r) - cdf (gaussianReal 0 1) s) := fun s ↦
      mul_nonneg (gaussianPDFReal_nonneg 0 1 _)
        (sub_nonneg.mpr ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
          (by linarith)))
    have hint_diff : IntegrableOn
        (fun s ↦ gaussianPDFReal 0 1 (a - b * s) *
          (cdf (gaussianReal 0 1) (s + r) - cdf (gaussianReal 0 1) s))
        (Ioi t₀) volume := by
      refine (hint_qr.integrableOn.sub hint_q0.integrableOn).congr_fun (fun s _ ↦ ?_)
        measurableSet_Ioi
      change gaussianPDFReal 0 1 (a - b * s) * cdf (gaussianReal 0 1) (s + r) -
        gaussianPDFReal 0 1 (a - b * s) * cdf (gaussianReal 0 1) s = _
      ring
    have hsub_set : Ioc t₀ (-r / 2) ⊆ Ioi t₀ := fun _ hs ↦ hs.1
    have hstep1 := setIntegral_mono_set hint_diff (Eventually.of_forall hnonneg)
      (Eventually.of_forall hsub_set)
    have hstep2 :
        gaussianPDFReal 0 1 c *
          ∫ s in t₀..(-r / 2), (cdf (gaussianReal 0 1) (s + r) - cdf (gaussianReal 0 1) s) ≤
        ∫ s in Ioc t₀ (-r / 2), gaussianPDFReal 0 1 (a - b * s) *
          (cdf (gaussianReal 0 1) (s + r) - cdf (gaussianReal 0 1) s) := by
      rw [intervalIntegral.integral_of_le ht₀_lt_mid, ← integral_const_mul]
      have hcont_diff : Continuous
          (fun s ↦ cdf (gaussianReal 0 1) (s + r) - cdf (gaussianReal 0 1) s) :=
        (continuous_cdf_gaussianReal_zero_one.comp (continuous_id.add continuous_const)).sub
          continuous_cdf_gaussianReal_zero_one
      refine setIntegral_mono_on
        (hcont_diff.integrableOn_Ioc.const_mul (gaussianPDFReal 0 1 c))
        (hint_diff.mono_set hsub_set) measurableSet_Ioc fun s hs ↦ ?_
      exact mul_le_mul_of_nonneg_right
        (gaussianPDFReal_antitone_on_nonneg (by nlinarith [hs.2]) (by nlinarith [hs.1]))
        (sub_nonneg.mpr ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
          (by linarith)))
    exact le_trans hstep2 hstep1
  have hconst := le_trans (integral_Iic_cdf_le_div_three hr hr_le)
    (integral_Icc_cdf_sub_ge_div_three hr hr_le)
  have hpdf_c_pos : 0 < gaussianPDFReal 0 1 c := gaussianPDFReal_pos 0 1 c one_ne_zero
  have h1 := mul_le_mul_of_nonneg_left hconst hpdf_c_pos.le
  nlinarith

/-! ### Part 3a: Ehrhard-concave profile inequality -/

private lemma integral_Ioi_gaussianPDFReal_eq_one_sub_cdf (t : ℝ) :
    ∫ s in Ioi t, gaussianPDFReal 0 1 s = 1 - cdf (gaussianReal 0 1) t := by
  rw [TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero t]
  simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg]

private lemma integral_Iic_gaussianPDFReal_eq_cdf (t : ℝ) :
    ∫ s in Iic t, gaussianPDFReal 0 1 s = cdf (gaussianReal 0 1) t := by
  rw [TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero t,
    TauCeti.Probability.cdf_gaussianReal_zero_one]
  simp

private lemma integral_Ioc_gaussianPDFReal_eq_sub_cdf {a b : ℝ} (hab : a ≤ b) :
    ∫ s in Ioc a b, gaussianPDFReal 0 1 s =
      cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a := by
  rw [← intervalIntegral.integral_of_le hab,
    TauCeti.Probability.intervalIntegral_gaussianPDFReal,
    TauCeti.Probability.cdf_gaussianReal_zero_one,
    TauCeti.Probability.cdf_gaussianReal_zero_one]
  simp only [sub_zero, NNReal.coe_one, mul_one]; ring

private lemma antitone_profile_half_lt_mid {p : ℝ → ℝ} (hp_anti : Antitone p)
    (hp_range : ∀ s, p s ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 < r)
    (hp_mass : (3 / 4 : ℝ) ≤ ∫ s, p s * gaussianPDFReal 0 1 s) :
    (1 / 2 : ℝ) < p (-r / 2) := by
  by_contra hle; push Not at hle
  have hint_p : Integrable (fun s ↦ p s * gaussianPDFReal 0 1 s) volume := by
    simpa using integrable_cdf_mul_pdf hp_anti.measurable.aestronglyMeasurable
      (fun s ↦ by rw [Real.norm_of_nonneg (hp_range s).1]; exact (hp_range s).2) 0
  have hsplit : ∫ s, p s * gaussianPDFReal 0 1 s =
      (∫ s in Iic (-r / 2), p s * gaussianPDFReal 0 1 s) +
      (∫ s in Ioi (-r / 2), p s * gaussianPDFReal 0 1 s) := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_p.integrableOn hint_p.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
  have h1 : ∫ s in Iic (-r / 2), p s * gaussianPDFReal 0 1 s ≤
      cdf (gaussianReal 0 1) (-r / 2) := by
    rw [← integral_Iic_gaussianPDFReal_eq_cdf (-r / 2)]
    exact setIntegral_mono_on hint_p.integrableOn
      (integrable_gaussianPDFReal 0 (1 : ℝ≥0)).integrableOn measurableSet_Iic fun s _ ↦
        mul_le_of_le_one_left (gaussianPDFReal_nonneg 0 1 s) (hp_range s).2
  have h2 : ∫ s in Ioi (-r / 2), p s * gaussianPDFReal 0 1 s ≤
      (1 / 2 : ℝ) * (1 - cdf (gaussianReal 0 1) (-r / 2)) := by
    rw [← integral_Ioi_gaussianPDFReal_eq_one_sub_cdf (-r / 2), ← integral_const_mul]
    exact setIntegral_mono_on hint_p.integrableOn
      ((integrable_gaussianPDFReal 0 (1 : ℝ≥0)).integrableOn.const_mul (1 / 2 : ℝ))
      measurableSet_Ioi fun s hs ↦
        mul_le_mul_of_nonneg_right (le_trans (hp_anti (mem_Ioi.mp hs).le) hle)
          (gaussianPDFReal_nonneg 0 1 s)
  have hcdf_lt : cdf (gaussianReal 0 1) (-r / 2) < 1 / 2 := by
    rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith)
  linarith

private lemma gaussianPDFReal_shift_sub_sign {r s : ℝ} (hr : 0 < r) :
    (s ≤ -r / 2 → 0 ≤ gaussianPDFReal 0 1 (s + r) - gaussianPDFReal 0 1 s) ∧
    (-r / 2 ≤ s → gaussianPDFReal 0 1 (s + r) - gaussianPDFReal 0 1 s ≤ 0) := by
  constructor <;> intro hs
  · rw [sub_nonneg]; simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
  · rw [sub_nonpos]; simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)

private lemma ereal_coe_mul_le_of_add {lam y₁ y₂ : ℝ} {q : EReal} (hlam0 : 0 < lam)
    (h : (lam : EReal) * q + ((1 - lam : ℝ) : EReal) * (y₂ : EReal) ≤ (y₁ : EReal)) :
    q ≤ (((y₁ - (1 - lam) * y₂) / lam : ℝ) : EReal) := by
  induction q using EReal.rec with
  | bot => exact bot_le
  | top =>
    rw [EReal.coe_mul_top_of_pos hlam0, ← EReal.coe_mul, EReal.top_add_coe] at h
    exact absurd (top_le_iff.mp h) (EReal.coe_ne_top y₁)
  | coe x =>
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    rw [EReal.coe_le_coe_iff, le_div_iff₀ hlam0]
    linarith

private lemma ehrhard_concave_profile_step_ge {p : ℝ → ℝ} (hp_anti : Antitone p)
    (hp_range : ∀ s, p s ∈ Icc (0 : ℝ) 1)
    (hp_conc : ∀ (s₁ s₂ : ℝ) {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 →
      (t : EReal) * stdNormalQuantileEReal (p s₁) +
        ((1 - t : ℝ) : EReal) * stdNormalQuantileEReal (p s₂) ≤
      stdNormalQuantileEReal (p (t * s₁ + (1 - t) * s₂)))
    {r : ℝ} (hr : 0 < r) (hr_le : r ≤ 1 / 20000)
    (hp_mass : (3 / 4 : ℝ) ≤ ∫ s, p s * gaussianPDFReal 0 1 s) :
    ∫ s, p s * gaussianPDFReal 0 1 s ≤
      cdf (gaussianReal 0 1) (stdNormalQuantile (gaussianSymStripMass r) + r) *
        p (stdNormalQuantile (gaussianSymStripMass r)) +
      ∫ s in Ioi (stdNormalQuantile (gaussianSymStripMass r)),
        p s * gaussianPDFReal 0 1 (s + r) := by
  set t₀ := stdNormalQuantile (gaussianSymStripMass r)
  set m := -r / 2
  have ht₀ : t₀ < -3 := banaszczyk_t0_lt_neg_three hr hr_le
  have ht₀_lt_m : t₀ < m := by dsimp [m]; linarith
  have hp_bdd : ∀ s, ‖p s‖ ≤ 1 := fun s ↦ by
    rw [Real.norm_of_nonneg (hp_range s).1]; exact (hp_range s).2
  have hint_p0 : Integrable (fun s ↦ p s * gaussianPDFReal 0 1 s) volume := by
    simpa using integrable_cdf_mul_pdf hp_anti.measurable.aestronglyMeasurable hp_bdd 0
  have hint_pr : Integrable (fun s ↦ p s * gaussianPDFReal 0 1 (s + r)) volume :=
    integrable_cdf_mul_pdf hp_anti.measurable.aestronglyMeasurable hp_bdd r
  have hmid_gt_half : (1 / 2 : ℝ) < p m :=
    antitone_profile_half_lt_mid hp_anti hp_range hr hp_mass
  have ht₀_ge_mid : p m ≤ p t₀ := hp_anti ht₀_lt_m.le
  -- Case 1 helper: p constant on Iic t₀
  have hcase_const : (∀ s ≤ t₀, p s = p t₀) →
      ∫ s, p s * gaussianPDFReal 0 1 s ≤
        cdf (gaussianReal 0 1) (t₀ + r) * p t₀ +
        ∫ s in Ioi t₀, p s * gaussianPDFReal 0 1 (s + r) := by
    intro hconst
    have hsplit1 : ∫ s, p s * gaussianPDFReal 0 1 s =
        (∫ s in Iic (t₀ + r), p s * gaussianPDFReal 0 1 s) +
        (∫ s in Ioi (t₀ + r), p s * gaussianPDFReal 0 1 s) := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_p0.integrableOn hint_p0.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
    have hsplit2 : ∫ s in Iic (t₀ + r), p s * gaussianPDFReal 0 1 s =
        (∫ s in Iic t₀, p s * gaussianPDFReal 0 1 s) +
        (∫ s in Ioc t₀ (t₀ + r), p s * gaussianPDFReal 0 1 s) := by
      rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hint_p0.integrableOn hint_p0.integrableOn, Iic_union_Ioc_eq_Iic (by linarith)]
    have hpart1 : ∫ s in Iic t₀, p s * gaussianPDFReal 0 1 s =
        p t₀ * cdf (gaussianReal 0 1) t₀ := by
      rw [setIntegral_congr_fun measurableSet_Iic fun s hs ↦ by rw [hconst s hs],
        integral_const_mul, integral_Iic_gaussianPDFReal_eq_cdf]
    have hpart2 : ∫ s in Ioc t₀ (t₀ + r), p s * gaussianPDFReal 0 1 s ≤
        p t₀ * (cdf (gaussianReal 0 1) (t₀ + r) - cdf (gaussianReal 0 1) t₀) := by
      rw [← integral_Ioc_gaussianPDFReal_eq_sub_cdf (by linarith), ← integral_const_mul]
      exact setIntegral_mono_on hint_p0.integrableOn
        ((integrable_gaussianPDFReal 0 (1 : ℝ≥0)).integrableOn.const_mul (p t₀))
        measurableSet_Ioc fun s hs ↦
          mul_le_mul_of_nonneg_right (hp_anti hs.1.le) (gaussianPDFReal_nonneg 0 1 s)
    have hpart3 : ∫ s in Ioi (t₀ + r), p s * gaussianPDFReal 0 1 s ≤
        ∫ s in Ioi t₀, p s * gaussianPDFReal 0 1 (s + r) := by
      rw [← integral_Ioi_comp_add_right (fun s ↦ p s * gaussianPDFReal 0 1 s) t₀ r]
      exact setIntegral_mono_on (hint_p0.comp_add_right r).integrableOn hint_pr.integrableOn
        measurableSet_Ioi fun s _ ↦
          mul_le_mul_of_nonneg_right (hp_anti (by linarith)) (gaussianPDFReal_nonneg 0 1 _)
    linarith
  by_cases hp1 : p t₀ = 1
  · exact hcase_const fun s hs ↦ by
      rw [hp1]; exact le_antisymm (hp_range s).2 (by rw [← hp1]; exact hp_anti hs)
  have hpt₀_lt1 : p t₀ < 1 := lt_of_le_of_ne (hp_range t₀).2 hp1
  by_cases hpeq : p m = p t₀
  · refine hcase_const fun s hs ↦ le_antisymm ?_ (hp_anti hs)
    rcases eq_or_lt_of_le hs with rfl | hlt
    · exact le_rfl
    set lam := (m - t₀) / (m - s)
    have hlam0 : 0 < lam := div_pos (by linarith) (by linarith)
    have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hcomb : lam * s + (1 - lam) * m = t₀ := by
      have hd : m - s ≠ 0 := by linarith
      dsimp [lam]; field_simp; ring
    have hehr := hp_conc s m ⟨hlam0, hlam1⟩
    have hpt₀_mem : p t₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hpt₀_lt1⟩
    rw [hcomb, hpeq, stdNormalQuantileEReal_of_mem_Ioo hpt₀_mem] at hehr
    have hq_le := ereal_coe_mul_le_of_add hlam0 hehr
    have hsimp : (stdNormalQuantile (p t₀) - (1 - lam) * stdNormalQuantile (p t₀)) / lam =
        stdNormalQuantile (p t₀) := by field_simp [hlam0.ne']; ring
    rw [hsimp, ← stdNormalQuantileEReal_of_mem_Ioo hpt₀_mem] at hq_le
    by_contra hgt; push Not at hgt
    exact not_lt_of_ge hq_le (strictMonoOn_stdNormalQuantileEReal (hp_range t₀) (hp_range s) hgt)
  -- Case 2: 1/2 < p m < p t₀ < 1
  have hpmid_lt : p m < p t₀ := lt_of_le_of_ne ht₀_ge_mid hpeq
  have hpt₀_mem : p t₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hpt₀_lt1⟩
  have hpmid_mem : p m ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, lt_trans hpmid_lt hpt₀_lt1⟩
  set y₁ := stdNormalQuantile (p t₀)
  set y₂ := stdNormalQuantile (p m)
  have hy₂_pos : 0 < y₂ := by
    rw [← stdNormalQuantile_one_half]
    exact strictMonoOn_stdNormalQuantile (by norm_num) hpmid_mem hmid_gt_half
  have hy₂_lt_y₁ : y₂ < y₁ := strictMonoOn_stdNormalQuantile hpmid_mem hpt₀_mem hpmid_lt
  set b := (y₁ - y₂) / (m - t₀)
  set a := y₁ + b * t₀
  have hb : 0 < b := div_pos (by linarith) (by linarith)
  have hL_t₀ : a - b * t₀ = y₁ := by ring
  have hL_m : a - b * m = y₂ := by
    have hd : m - t₀ ≠ 0 := by linarith
    dsimp [a, b]; field_simp; ring
  have ha_mid : 0 ≤ a + b * r / 2 := by
    have h : a + b * r / 2 = a - b * m := by dsimp [m]; ring
    linarith
  set pL : ℝ → ℝ := fun s ↦ cdf (gaussianReal 0 1) (a - b * s)
  have hpL_t₀ : pL t₀ = p t₀ := by
    dsimp [pL]; rw [hL_t₀, cdf_gaussianReal_stdNormalQuantile hpt₀_mem.1 hpt₀_mem.2]
  have hpL_m : pL m = p m := by
    dsimp [pL]; rw [hL_m, cdf_gaussianReal_stdNormalQuantile hpmid_mem.1 hpmid_mem.2]
  have hpL_mem : ∀ s, pL s ∈ Icc (0 : ℝ) 1 := fun s ↦
    ⟨(TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).le,
     (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _).le⟩
  have hsec_le : ∀ {s u v lam : ℝ}, lam ∈ Ioo (0 : ℝ) 1 → lam * s + (1 - lam) * v = u →
      a - b * u = stdNormalQuantile (p u) → a - b * v = stdNormalQuantile (p v) →
      p u ∈ Ioo (0 : ℝ) 1 → p v ∈ Ioo (0 : ℝ) 1 → p s ≤ pL s := by
    intro s u v lam hlam hcomb hLu hLv hpu hpv
    have hehr := hp_conc s v (t := lam) hlam
    rw [hcomb, stdNormalQuantileEReal_of_mem_Ioo hpu, stdNormalQuantileEReal_of_mem_Ioo hpv] at hehr
    have hq_le := ereal_coe_mul_le_of_add hlam.1 hehr
    have hval : (stdNormalQuantile (p u) - (1 - lam) * stdNormalQuantile (p v)) / lam =
        a - b * s := by
      have h1 : lam * (a - b * s) + (1 - lam) * stdNormalQuantile (p v) =
          stdNormalQuantile (p u) := by rw [← hLv, ← hLu, ← hcomb]; ring
      rw [div_eq_iff hlam.1.ne']; linarith
    rw [hval, ← stdNormalQuantileEReal_cdf_gaussianReal (a - b * s)] at hq_le
    by_contra hgt; push Not at hgt
    exact not_lt_of_ge hq_le (strictMonoOn_stdNormalQuantileEReal (hpL_mem s) (hp_range s) hgt)
  have hcomp_left : ∀ s ≤ t₀, p s ≤ pL s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hlt
    · exact hpL_t₀.symm.le
    refine hsec_le (u := t₀) (v := m) (lam := (m - t₀) / (m - s))
      ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
      (by have : m - s ≠ 0 := sub_ne_zero.mpr (by linarith); field_simp; ring)
      hL_t₀ hL_m hpt₀_mem hpmid_mem
  have hcomp_mid : ∀ s ∈ Ioc t₀ m, pL s ≤ p s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact hpL_m.le
    set lam := (m - s) / (m - t₀)
    have hlam : lam ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith [hs.1])⟩
    have hcomb : lam * t₀ + (1 - lam) * m = s := by
      have : m - t₀ ≠ 0 := sub_ne_zero.mpr (by linarith)
      dsimp [lam]; field_simp; ring
    have hehr := hp_conc t₀ m hlam
    rw [hcomb, stdNormalQuantileEReal_of_mem_Ioo hpt₀_mem,
      stdNormalQuantileEReal_of_mem_Ioo hpmid_mem] at hehr
    have hval : lam * y₁ + (1 - lam) * y₂ = a - b * s := by rw [← hL_t₀, ← hL_m, ← hcomb]; ring
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, hval] at hehr
    exact (cdf_gaussianReal_le_iff_le_stdNormalQuantileEReal (a - b * s) (p s)).mpr hehr
  have hcomp_right : ∀ s ∈ Ioi m, p s ≤ pL s := fun s hs ↦ by
    have hs_gt : m < s := mem_Ioi.mp hs
    refine hsec_le (u := m) (v := t₀) (lam := (m - t₀) / (s - t₀))
      ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
      (by have : s - t₀ ≠ 0 := sub_ne_zero.mpr (by linarith); field_simp; ring)
      hL_m hL_t₀ hpmid_mem hpt₀_mem
  have hpL_meas : AEStronglyMeasurable pL volume :=
    (continuous_cdf_gaussianReal_zero_one.comp
      (continuous_const.sub (continuous_const.mul continuous_id))).aestronglyMeasurable
  have hpL_bdd : ∀ s, ‖pL s‖ ≤ 1 := fun s ↦ by
    rw [Real.norm_of_nonneg (hpL_mem s).1]; exact (hpL_mem s).2
  have hint_pL0 : Integrable (fun s ↦ pL s * gaussianPDFReal 0 1 s) volume := by
    simpa using integrable_cdf_mul_pdf hpL_meas hpL_bdd 0
  have hint_pLr : Integrable (fun s ↦ pL s * gaussianPDFReal 0 1 (s + r)) volume :=
    integrable_cdf_mul_pdf hpL_meas hpL_bdd r
  have hlin_ge := linear_quantile_step_ge hr hr_le hb (by rw [hL_t₀]; linarith) ha_mid
  have hdiff_left : ∫ s in Iic t₀, p s * gaussianPDFReal 0 1 s ≤
      ∫ s in Iic t₀, pL s * gaussianPDFReal 0 1 s :=
    setIntegral_mono_on hint_p0.integrableOn hint_pL0.integrableOn measurableSet_Iic
      fun s hs ↦ mul_le_mul_of_nonneg_right (hcomp_left s hs) (gaussianPDFReal_nonneg 0 1 s)
  have hint_sub : Integrable
      (fun s ↦ (p s - pL s) * (gaussianPDFReal 0 1 (s + r) - gaussianPDFReal 0 1 s)) volume :=
    ((hint_pr.sub hint_p0).sub (hint_pLr.sub hint_pL0)).congr
      (Eventually.of_forall fun s ↦ by simp only [Pi.sub_apply]; ring)
  have hdiff_Ioi_nonneg :
      0 ≤ ∫ s in Ioi t₀, (p s - pL s) *
        (gaussianPDFReal 0 1 (s + r) - gaussianPDFReal 0 1 s) := by
    rw [← Ioc_union_Ioi_eq_Ioi ht₀_lt_m.le,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_sub.integrableOn hint_sub.integrableOn]
    refine add_nonneg
      (setIntegral_nonneg measurableSet_Ioc fun s hs ↦
        mul_nonneg (sub_nonneg.mpr (hcomp_mid s hs)) ((gaussianPDFReal_shift_sub_sign hr).1 hs.2))
      (setIntegral_nonneg measurableSet_Ioi fun s hs ↦
        mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hcomp_right s hs))
          ((gaussianPDFReal_shift_sub_sign hr).2 (mem_Ioi.mp hs).le))
  have hdiff_Ioi_eq :
      ∫ s in Ioi t₀, (p s - pL s) *
        (gaussianPDFReal 0 1 (s + r) - gaussianPDFReal 0 1 s) =
      ((∫ s in Ioi t₀, p s * gaussianPDFReal 0 1 (s + r)) -
        (∫ s in Ioi t₀, p s * gaussianPDFReal 0 1 s)) -
      ((∫ s in Ioi t₀, pL s * gaussianPDFReal 0 1 (s + r)) -
        (∫ s in Ioi t₀, pL s * gaussianPDFReal 0 1 s)) := by
    have h1 : (∫ s in Ioi t₀, p s * gaussianPDFReal 0 1 (s + r)) -
        (∫ s in Ioi t₀, p s * gaussianPDFReal 0 1 s) =
        ∫ s in Ioi t₀, (p s * gaussianPDFReal 0 1 (s + r) - p s * gaussianPDFReal 0 1 s) :=
      (integral_sub hint_pr.integrableOn hint_p0.integrableOn).symm
    have h2 : (∫ s in Ioi t₀, pL s * gaussianPDFReal 0 1 (s + r)) -
        (∫ s in Ioi t₀, pL s * gaussianPDFReal 0 1 s) =
        ∫ s in Ioi t₀, (pL s * gaussianPDFReal 0 1 (s + r) - pL s * gaussianPDFReal 0 1 s) :=
      (integral_sub hint_pLr.integrableOn hint_pL0.integrableOn).symm
    have h3 : (∫ s in Ioi t₀, (p s * gaussianPDFReal 0 1 (s + r) - p s * gaussianPDFReal 0 1 s)) -
        (∫ s in Ioi t₀, (pL s * gaussianPDFReal 0 1 (s + r) - pL s * gaussianPDFReal 0 1 s)) =
        ∫ s in Ioi t₀, ((p s * gaussianPDFReal 0 1 (s + r) - p s * gaussianPDFReal 0 1 s) -
          (pL s * gaussianPDFReal 0 1 (s + r) - pL s * gaussianPDFReal 0 1 s)) :=
      (integral_sub (hint_pr.integrableOn.sub hint_p0.integrableOn)
        (hint_pLr.integrableOn.sub hint_pL0.integrableOn)).symm
    rw [h1, h2, h3]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
  have hsplit_p : ∫ s, p s * gaussianPDFReal 0 1 s =
      (∫ s in Iic t₀, p s * gaussianPDFReal 0 1 s) +
      (∫ s in Ioi t₀, p s * gaussianPDFReal 0 1 s) := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_p0.integrableOn hint_p0.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
  have hsplit_pL : ∫ s, pL s * gaussianPDFReal 0 1 s =
      (∫ s in Iic t₀, pL s * gaussianPDFReal 0 1 s) +
      (∫ s in Ioi t₀, pL s * gaussianPDFReal 0 1 s) := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_pL0.integrableOn hint_pL0.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
  change ∫ s, pL s * gaussianPDFReal 0 1 s ≤
      cdf (gaussianReal 0 1) (t₀ + r) * pL t₀ +
      ∫ s in Ioi t₀, pL s * gaussianPDFReal 0 1 (s + r) at hlin_ge
  rw [hpL_t₀] at hlin_ge
  linarith

/-! ### Part 3b: Slice geometry, layer-cake representation, and Ehrhard concavity -/

private lemma exists_gap_of_gaussian_gt_strip {A : Set ℝ} (hA_closed : IsClosed A)
    {r : ℝ} (hr : 0 < r)
    (hA_gt : gaussianSymStripMass r < (gaussianReal 0 1).real A) :
    ∃ t₁ ∈ A, ∃ t₂ ∈ A, 2 * r ≤ t₂ - t₁ := by
  by_contra hno; push Not at hno
  have hAne : A.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measureReal_empty] at hA_gt
    linarith [(gaussianSymStripMass_mem_Ioo hr).1]
  rcases hAne with ⟨t₀, ht₀⟩
  have hAne' : A.Nonempty := ⟨t₀, ht₀⟩
  have hbdd_above : BddAbove A := ⟨t₀ + 2 * r, fun t ht ↦ by linarith [hno t₀ ht₀ t ht]⟩
  have hbdd_below : BddBelow A := ⟨t₀ - 2 * r, fun t ht ↦ by linarith [hno t ht t₀ ht₀]⟩
  set a := sInf A
  set b := sSup A
  have hba : b - a < 2 * r :=
    hno a (hA_closed.csInf_mem hAne' hbdd_below) b (hA_closed.csSup_mem hAne' hbdd_above)
  set m := (a + b) / 2
  have hsub : A ⊆ m +ᵥ Icc (-r) r := fun t ht ↦ by
    have hta := csInf_le hbdd_below ht
    have htb := le_csSup hbdd_above ht
    exact ⟨t - m, ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩, by simp⟩
  have hle1 := measureReal_mono (μ := gaussianReal 0 1) hsub
  have hle2 : (gaussianReal 0 1).real (m +ᵥ Icc (-r) r) ≤ (gaussianReal 0 1).real (Icc (-r) r) :=
    IsGaussian.measureReal_vadd_le_of_convex_symmetric (gaussianReal 0 1)
      (by simp [integral_id_gaussianReal]) measurableSet_Icc (convex_Icc (-r) r)
      (fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩) m
  rw [← gaussianSymStripMass_def] at hle2
  linarith

private lemma cthickening_subset_add_Icc {A : Set ℝ} (hA_closed : IsClosed A)
    (hAne : A.Nonempty) {r : ℝ} (hr : 0 < r) :
    Metric.cthickening r A ⊆ A + Icc (-r) r := by
  intro x hx
  have hinf_edist : Metric.infEDist x A ≤ ENNReal.ofReal r := Metric.mem_cthickening_iff.mp hx
  have hinf : Metric.infDist x A ≤ r := by
    rw [Metric.infDist]
    exact ENNReal.toReal_le_of_le_ofReal hr.le hinf_edist
  obtain ⟨y, hy, hdist⟩ := hA_closed.exists_infDist_eq_dist hAne x
  have habs : |x - y| ≤ r := by rw [← Real.dist_eq, ← hdist]; exact hinf
  exact ⟨y, hy, x - y, abs_le.mp habs, by ring⟩

private lemma slice_add_Icc_subset_banaszczykOp {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hK_conv : Convex ℝ K) {û : E} {r : ℝ} (hr : 0 < r) (z : E)
    {t₁ t₂ : ℝ} (ht₁ : t₁ • û + z ∈ K) (ht₂ : t₂ • û + z ∈ K) (hgap : 2 * r ≤ t₂ - t₁) :
    {t : ℝ | t • û + z ∈ K} + Icc (-r) r ⊆
      {t : ℝ | t • û + z ∈ banaszczykOp K (r • û)} := by
  rintro _ ⟨t, ht, δ, hδ, rfl⟩
  change (t + δ) • û + z ∈ banaszczykOp K (r • û)
  have hI_conv : Convex ℝ {s : ℝ | s • û + z ∈ K} := fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ by
    change (a * s₁ + b * s₂) • û + z ∈ K
    have heq : a • (s₁ • û + z) + b • (s₂ • û + z) = (a * s₁ + b * s₂) • û + z := by
      rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul,
        ← add_smul, hab, one_smul]
    rw [← heq]; exact hK_conv hs₁ hs₂ ha hb hab
  set a := min t₁ t
  set b := max t₂ t
  have ha : a ∈ {s : ℝ | s • û + z ∈ K} := by
    rcases le_total t₁ t with h | h
    · simpa [a, min_eq_left h] using ht₁
    · simpa [a, min_eq_right h] using ht
  have hb : b ∈ {s : ℝ | s • û + z ∈ K} := by
    rcases le_total t₂ t with h | h
    · simpa [b, max_eq_right h] using ht
    · simpa [b, max_eq_left h] using ht₂
  have hab_gap : 2 * r ≤ b - a := by linarith [min_le_left t₁ t, le_max_left t₂ t]
  set y₀ := max (a + r) (min (b - r) t)
  have hy₀_ge : a + r ≤ y₀ := le_max_left _ _
  have hy₀_le : y₀ ≤ b - r := max_le (by linarith) (min_le_left _ _)
  have hdist_t : |t - y₀| ≤ r := by
    have hat := min_le_right t₁ t; have htb := le_max_right t₂ t
    rw [abs_le]; constructor
    · have h1 : y₀ ≤ max (a + r) t := max_le_max_left _ (min_le_right _ _)
      rcases le_total (a + r) t with h | h <;> [rw [max_eq_right h] at h1; rw [max_eq_left h] at h1]
      all_goals linarith
    · have h1 : min (b - r) t ≤ y₀ := le_max_right _ _
      rcases le_total (b - r) t with h | h <;> [rw [min_eq_left h] at h1; rw [min_eq_right h] at h1]
      all_goals linarith
  have hdist : |(t + δ) - y₀| ≤ 2 * r := calc
    |(t + δ) - y₀| = |(t - y₀) + δ| := by ring_nf
    _ ≤ |t - y₀| + |δ| := abs_add_le _ _
    _ ≤ r + r := add_le_add hdist_t (abs_le.mpr hδ)
    _ = 2 * r := by ring
  set s := ((t + δ) - y₀) / r
  have hs_mem : s ∈ Icc (-2 : ℝ) 2 := abs_le.mp <| by
    dsimp [s]; rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]; exact hdist
  refine ⟨y₀ • û + z, ?_, ?_, s, hs_mem, ?_⟩
  · rw [show (y₀ • û + z) + r • û = (y₀ + r) • û + z by rw [add_smul]; abel]
    exact hI_conv.ordConnected.out ha hb ⟨by linarith, by linarith⟩
  · rw [show (y₀ • û + z) - r • û = (y₀ - r) • û + z by rw [sub_smul]; abel]
    exact hI_conv.ordConnected.out ha hb ⟨by linarith, by linarith⟩
  · rw [smul_smul, div_mul_cancel₀ _ hr.ne', sub_smul]; abel

private lemma closed_eq_univ_of_gaussianReal_eq_one {A : Set ℝ} (hA_closed : IsClosed A)
    (hA_one : (gaussianReal 0 1).real A = 1) :
    A = univ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_compl.mpr hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hA_closed.isOpen_compl x hx
  have hsub : Real.toEReal ⁻¹' Ioo ((x - ε : ℝ) : EReal) ((x + ε : ℝ) : EReal) ⊆ Aᶜ := by
    intro y hy
    simp only [mem_preimage, mem_Ioo, EReal.coe_lt_coe_iff] at hy
    exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
  have hpos := TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
    (EReal.coe_lt_coe_iff.mpr (by linarith)) hsub
  have hcompl : (gaussianReal 0 1).real Aᶜ = 1 - (gaussianReal 0 1).real A :=
    probReal_compl_eq_one_sub hA_closed.measurableSet
  linarith

private lemma integral_indicator_cdf_lt_mul_pdf {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ∫ s, (if cdf (gaussianReal 0 1) s < y then (1 : ℝ) else 0) * gaussianPDFReal 0 1 s = y := by
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · have h0 : ∀ s, (if cdf (gaussianReal 0 1) s < 0 then (1 : ℝ) else 0) *
        gaussianPDFReal 0 1 s = 0 := fun s ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦
        absurd h (not_lt_of_ge (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero s).le)),
        zero_mul]
    simp [h0]
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · have h1 : ∀ s, (if cdf (gaussianReal 0 1) s < 1 then (1 : ℝ) else 0) *
        gaussianPDFReal 0 1 s = gaussianPDFReal 0 1 s := fun s ↦ by
      rw [ite_eq_left_iff.mpr (fun h ↦
        absurd (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero s) h), one_mul]
    simp [h1, ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero]
  set q := stdNormalQuantile y
  have hiff : ∀ s, cdf (gaussianReal 0 1) s < y ↔ s < q := fun s ↦ by
    rw [← cdf_gaussianReal_stdNormalQuantile hy0 hy1]
    exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt
  have heq : (fun s ↦ (if cdf (gaussianReal 0 1) s < y then (1 : ℝ) else 0) *
      gaussianPDFReal 0 1 s) = (Iio q).indicator (gaussianPDFReal 0 1) := by
    ext s
    by_cases hs : s < q
    · simp [indicator_of_mem (mem_Iio.mpr hs), (hiff s).mpr hs]
    · simp [indicator_of_notMem (show s ∉ Iio q from hs), mt (hiff s).mp hs]
  rw [heq, integral_indicator measurableSet_Iio, setIntegral_congr_set Iio_ae_eq_Iic,
    integral_Iic_gaussianPDFReal_eq_cdf, cdf_gaussianReal_stdNormalQuantile hy0 hy1]

private lemma integral_Ioi_indicator_cdf_lt_mul_pdf_shift {t₀ r y : ℝ}
    (hy_gt : cdf (gaussianReal 0 1) t₀ < y) (hy_le : y ≤ 1) :
    cdf (gaussianReal 0 1) (t₀ + r) +
      ∫ s in Ioi t₀, (if cdf (gaussianReal 0 1) s < y then (1 : ℝ) else 0) *
        gaussianPDFReal 0 1 (s + r) =
      if y < 1 then cdf (gaussianReal 0 1) (stdNormalQuantile y + r) else 1 := by
  have hy0 : 0 < y := lt_trans (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero t₀) hy_gt
  by_cases hy1 : y < 1
  · simp only [hy1, ↓reduceIte]
    set q := stdNormalQuantile y
    have hq_gt : t₀ < q := by
      rw [← cdf_gaussianReal_stdNormalQuantile hy0 hy1] at hy_gt
      exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.mp hy_gt
    have hiff : ∀ s, cdf (gaussianReal 0 1) s < y ↔ s < q := fun s ↦ by
      rw [← cdf_gaussianReal_stdNormalQuantile hy0 hy1]
      exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt
    have hcongr :
        ∫ s in Ioi t₀, (if cdf (gaussianReal 0 1) s < y then (1 : ℝ) else 0) *
          gaussianPDFReal 0 1 (s + r) =
        ∫ s in Ioi t₀, (Iio q).indicator (fun s ↦ gaussianPDFReal 0 1 (s + r)) s := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      by_cases hs : s < q
      · simp [indicator_of_mem (mem_Iio.mpr hs), (hiff s).mpr hs]
      · simp [indicator_of_notMem (show s ∉ Iio q from hs), mt (hiff s).mp hs]
    rw [hcongr, setIntegral_indicator measurableSet_Iio]
    change cdf (gaussianReal 0 1) (t₀ + r) +
        ∫ s in Ioo t₀ q, gaussianPDFReal 0 1 (s + r) = _
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hq_gt.le,
      intervalIntegral.integral_comp_add_right (f := gaussianPDFReal 0 1) r,
      intervalIntegral.integral_of_le (by linarith : t₀ + r ≤ q + r),
      integral_Ioc_gaussianPDFReal_eq_sub_cdf (by linarith)]
    ring
  · simp only [hy1, ↓reduceIte]
    have hy_eq : y = 1 := le_antisymm hy_le (not_lt.mp hy1)
    subst hy_eq
    have hcongr :
        ∫ s in Ioi t₀, (if cdf (gaussianReal 0 1) s < 1 then (1 : ℝ) else 0) *
          gaussianPDFReal 0 1 (s + r) =
        ∫ s in Ioi t₀, gaussianPDFReal 0 1 (s + r) :=
      setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
        simp [TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero s]
    rw [hcongr, integral_Ioi_comp_add_right (gaussianPDFReal 0 1) t₀ r,
      integral_Ioi_gaussianPDFReal_eq_one_sub_cdf (t₀ + r)]
    ring

private lemma stdGaussian_real_eq_integral_slice {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {û : E} (hû : ‖û‖ = 1) {S : Set E} (hS : MeasurableSet S) :
    (stdGaussian E).real S =
      ∫ z : (ℝ ∙ û)ᗮ, (gaussianReal 0 1).real {t : ℝ | t • û + (z : E) ∈ S}
        ∂(stdGaussian (ℝ ∙ û)ᗮ) := by
  let ψ : ℝ × (ℝ ∙ û)ᗮ → E := fun q ↦ q.1 • û + (q.2 : E)
  have hψ_meas : Measurable ψ :=
    ((continuous_fst.smul continuous_const).add
      (continuous_subtype_val.comp continuous_snd)).measurable
  have hpre : MeasurableSet (ψ ⁻¹' S) := hS.preimage hψ_meas
  have h1 : (stdGaussian E) S =
      ∫⁻ z : (ℝ ∙ û)ᗮ, (gaussianReal 0 1) ((fun t ↦ (t, z)) ⁻¹' (ψ ⁻¹' S))
        ∂(stdGaussian (ℝ ∙ û)ᗮ) := by
    rw [← map_unitLine_prod_stdGaussian hû, Measure.map_apply hψ_meas hS]
    exact Measure.prod_apply_symm hpre
  have hmeas_g : Measurable (fun z : (ℝ ∙ û)ᗮ ↦
      (gaussianReal 0 1).real {t : ℝ | t • û + (z : E) ∈ S}) :=
    (measurable_measure_prodMk_right hpre).ennreal_toReal
  have hint_g : Integrable (fun z : (ℝ ∙ û)ᗮ ↦
      (gaussianReal 0 1).real {t : ℝ | t • û + (z : E) ∈ S}) (stdGaussian (ℝ ∙ û)ᗮ) :=
    Integrable.of_bound hmeas_g.aestronglyMeasurable 1 (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [Measure.real, h1]
  have hboch : ENNReal.ofReal
      (∫ z : (ℝ ∙ û)ᗮ, (gaussianReal 0 1).real {t : ℝ | t • û + (z : E) ∈ S}
        ∂(stdGaussian (ℝ ∙ û)ᗮ)) =
      ∫⁻ z : (ℝ ∙ û)ᗮ, (gaussianReal 0 1) ((fun t ↦ (t, z)) ⁻¹' (ψ ⁻¹' S))
        ∂(stdGaussian (ℝ ∙ û)ᗮ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_g
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)]
    exact lintegral_congr fun z ↦ ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [← hboch, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]

private lemma superlevel_ehrhard_subset {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {û : E} {s₁ s₂ t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let H := (ℝ ∙ û)ᗮ
    let g : H → ℝ := fun z ↦ (gaussianReal 0 1).real {x : ℝ | x • û + (z : E) ∈ K}
    t • {z : H | cdf (gaussianReal 0 1) s₁ < g z} +
      (1 - t) • {z : H | cdf (gaussianReal 0 1) s₂ < g z} ⊆
      {z : H | cdf (gaussianReal 0 1) (t * s₁ + (1 - t) * s₂) < g z} := by
  intro H g
  rintro _ ⟨_, ⟨z₁, hz₁, rfl⟩, _, ⟨z₂, hz₂, rfl⟩, rfl⟩
  change cdf (gaussianReal 0 1) (t * s₁ + (1 - t) * s₂) < g (t • z₁ + (1 - t) • z₂)
  set A₁ : Set ℝ := {x : ℝ | x • û + (z₁ : E) ∈ K}
  set A₂ : Set ℝ := {x : ℝ | x • û + (z₂ : E) ∈ K}
  set A : Set ℝ := {x : ℝ | x • û + ((t • z₁ + (1 - t) • z₂ : H) : E) ∈ K}
  have hA₁_meas : MeasurableSet A₁ :=
    (hK_closed.preimage ((continuous_id.smul continuous_const).add continuous_const)).measurableSet
  have hA₂_meas : MeasurableSet A₂ :=
    (hK_closed.preimage ((continuous_id.smul continuous_const).add continuous_const)).measurableSet
  have hsub : t • A₁ + (1 - t) • A₂ ⊆ A := by
    rintro _ ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, rfl⟩
    change (t * x₁ + (1 - t) * x₂) • û + (t • (z₁ : E) + (1 - t) • (z₂ : E)) ∈ K
    have heq : t • (x₁ • û + (z₁ : E)) + (1 - t) • (x₂ • û + (z₂ : E)) =
        (t * x₁ + (1 - t) * x₂) • û + (t • (z₁ : E) + (1 - t) • (z₂ : E)) := by
      rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]; abel
    rw [← heq]
    exact hK_conv hx₁ hx₂ ht.1.le (by linarith [ht.2]) (by ring)
  have hehr := stdGaussian_ehrhard_borel_of_mem_Ioo (E := ℝ)
    hA₁_meas.nullMeasurableSet hA₂_meas.nullMeasurableSet ht hsub
  rw [stdGaussian_real_eq_gaussianReal'] at hehr
  have hg_mem : ∀ z : H, g z ∈ Icc (0 : ℝ) 1 := fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩
  have hc_mem : ∀ s : ℝ, cdf (gaussianReal 0 1) s ∈ Icc (0 : ℝ) 1 := fun _ ↦
    ⟨(TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).le,
     (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _).le⟩
  have hq₁ : (s₁ : EReal) < stdNormalQuantileEReal (g z₁) := by
    rw [← stdNormalQuantileEReal_cdf_gaussianReal s₁]
    exact strictMonoOn_stdNormalQuantileEReal (hc_mem s₁) (hg_mem z₁) hz₁
  have hq₂ : (s₂ : EReal) < stdNormalQuantileEReal (g z₂) := by
    rw [← stdNormalQuantileEReal_cdf_gaussianReal s₂]
    exact strictMonoOn_stdNormalQuantileEReal (hc_mem s₂) (hg_mem z₂) hz₂
  have hmul_lt : ∀ {c a : ℝ} {q : EReal}, 0 < c → (a : EReal) < q →
      ((c * a : ℝ) : EReal) < (c : EReal) * q := by
    intro c a q hc haq
    induction q using EReal.rec with
    | bot => exact absurd haq (not_lt_of_ge bot_le)
    | top => rw [EReal.coe_mul_top_of_pos hc]; exact EReal.coe_lt_top _
    | coe x =>
      rw [EReal.coe_lt_coe_iff] at haq
      rw [← EReal.coe_mul, EReal.coe_lt_coe_iff]
      exact mul_lt_mul_of_pos_left haq hc
  have hadd_lt : ((t * s₁ + (1 - t) * s₂ : ℝ) : EReal) <
      (t : EReal) * stdNormalQuantileEReal (g z₁) +
        ((1 - t : ℝ) : EReal) * stdNormalQuantileEReal (g z₂) := by
    have h1 := hmul_lt ht.1 hq₁
    have h2 := hmul_lt (c := 1 - t) (by linarith [ht.2]) hq₂
    generalize (t : EReal) * stdNormalQuantileEReal (g z₁) = q₁ at h1 ⊢
    generalize ((1 - t : ℝ) : EReal) * stdNormalQuantileEReal (g z₂) = q₂ at h2 ⊢
    induction q₁ using EReal.rec with
    | bot => exact absurd h1 (not_lt_of_ge bot_le)
    | top =>
      induction q₂ using EReal.rec with
      | bot => exact absurd h2 (not_lt_of_ge bot_le)
      | top => exact EReal.coe_lt_top _
      | coe y => rw [EReal.top_add_coe]; exact EReal.coe_lt_top _
    | coe x =>
      induction q₂ using EReal.rec with
      | bot => exact absurd h2 (not_lt_of_ge bot_le)
      | top => rw [EReal.coe_add_top]; exact EReal.coe_lt_top _
      | coe y =>
        rw [EReal.coe_lt_coe_iff] at h1 h2
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
  have hfinal := lt_of_lt_of_le hadd_lt hehr
  by_contra hle; push Not at hle
  have hmono := monotone_stdNormalQuantileEReal hle
  rw [stdNormalQuantileEReal_cdf_gaussianReal] at hmono
  exact not_lt_of_ge hmono hfinal

/-! ### Main theorem: Banaszczyk's convex Gaussian-measure step lemma -/

/-- **Banaszczyk's Convex Gaussian-Measure Step Lemma**: on any finite-dimensional
real inner product space `E`, for every closed convex set `K ⊆ E` with
`(stdGaussian E).real K ≥ 3 / 4` and every vector `u ∈ E` with `‖u‖ ≤ 1 / 20000`,
we have `(stdGaussian E).real K ≤ (stdGaussian E).real (banaszczykOp K u)`. -/
theorem stdGaussian_real_banaszczykOp_ge {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_meas : (3 / 4 : ℝ) ≤ (stdGaussian E).real K)
    {u : E} (hu : ‖u‖ ≤ 1 / 20000) :
    (stdGaussian E).real K ≤ (stdGaussian E).real (banaszczykOp K u) := by
  by_cases hu0 : u = 0
  · subst hu0; rw [banaszczykOp_zero]
  set r := ‖u‖
  have hr : 0 < r := norm_pos_iff.mpr hu0
  set û : E := r⁻¹ • u
  have hû : ‖û‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  have hu_eq : u = r • û := by dsimp [û]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  let H := (ℝ ∙ û)ᗮ
  let γH : Measure H := stdGaussian H
  let ψ : ℝ × H → E := fun q ↦ q.1 • û + (q.2 : E)
  have hψ_meas : Measurable ψ :=
    ((continuous_fst.smul continuous_const).add
      (continuous_subtype_val.comp continuous_snd)).measurable
  let I : H → Set ℝ := fun z ↦ {t : ℝ | t • û + (z : E) ∈ K}
  let J : H → Set ℝ := fun z ↦ {t : ℝ | t • û + (z : E) ∈ banaszczykOp K u}
  let g : H → ℝ := fun z ↦ (gaussianReal 0 1).real (I z)
  let h : H → ℝ := fun z ↦ (gaussianReal 0 1).real (J z)
  have hI_closed : ∀ z : H, IsClosed (I z) := fun _ ↦
    hK_closed.preimage ((continuous_id.smul continuous_const).add continuous_const)
  have hg_meas : Measurable g :=
    (measurable_measure_prodMk_right (hK_closed.measurableSet.preimage hψ_meas)).ennreal_toReal
  have hh_meas : Measurable h :=
    (measurable_measure_prodMk_right
      ((isClosed_banaszczykOp hK_closed u).measurableSet.preimage hψ_meas)).ennreal_toReal
  have hg_range : ∀ z : H, g z ∈ Icc (0 : ℝ) 1 := fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩
  have hh_int : Integrable h γH :=
    Integrable.of_bound hh_meas.aestronglyMeasurable 1 (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  let Eset : ℝ → Set H := fun s ↦ {z : H | cdf (gaussianReal 0 1) s < g z}
  let p : ℝ → ℝ := fun s ↦ γH.real (Eset s)
  have hEset_meas : ∀ s : ℝ, MeasurableSet (Eset s) := fun _ ↦
    measurableSet_lt measurable_const hg_meas
  have hp_anti : Antitone p := fun _ _ hs ↦ measureReal_mono fun _ hz ↦
    lt_of_le_of_lt ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hs) hz
  have hp_range : ∀ s : ℝ, p s ∈ Icc (0 : ℝ) 1 := fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩
  have hind_mul : ∀ (s c : ℝ),
      (fun z : H ↦ (if cdf (gaussianReal 0 1) s < g z then (1 : ℝ) else 0) * c) =
        (Eset s).indicator (fun _ ↦ c) := fun s c ↦ by
    ext z
    by_cases hz : z ∈ Eset s
    · simp [indicator_of_mem hz, show cdf (gaussianReal 0 1) s < g z from hz]
    · simp [indicator_of_notMem hz, show ¬cdf (gaussianReal 0 1) s < g z from hz]
  have hjoint_int_shift : ∀ (d : ℝ) (S : Set ℝ),
      Integrable (fun q : H × ℝ ↦
        (if cdf (gaussianReal 0 1) q.2 < g q.1 then (1 : ℝ) else 0) *
          gaussianPDFReal 0 1 (q.2 + d)) (γH.prod (volume.restrict S)) := fun d S ↦ by
    have hmeas : Measurable (fun q : H × ℝ ↦
        (if cdf (gaussianReal 0 1) q.2 < g q.1 then (1 : ℝ) else 0) *
          gaussianPDFReal 0 1 (q.2 + d)) :=
      (Measurable.ite (measurableSet_lt
          (continuous_cdf_gaussianReal_zero_one.measurable.comp measurable_snd)
          (hg_meas.comp measurable_fst))
        measurable_const measurable_const).mul
        ((continuous_gaussianPDFReal_zero_one.comp
          (continuous_id.add continuous_const)).measurable.comp measurable_snd)
    have hdom : Integrable (fun q : H × ℝ ↦ (1 : ℝ) * gaussianPDFReal 0 1 (q.2 + d))
        (γH.prod (volume.restrict S)) :=
      (integrable_const (1 : ℝ)).mul_prod
        ((integrable_gaussianPDFReal 0 (1 : ℝ≥0)).comp_add_right d).integrableOn
    refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 _), one_mul]
    split_ifs <;> simp [gaussianPDFReal_nonneg]
  have hK_layer : (stdGaussian E).real K = ∫ s, p s * gaussianPDFReal 0 1 s := by
    rw [stdGaussian_real_eq_integral_slice hû hK_closed.measurableSet]
    have hstep1 : ∫ z : H, g z ∂γH =
        ∫ z : H, (∫ s : ℝ, (if cdf (gaussianReal 0 1) s < g z then (1 : ℝ) else 0) *
          gaussianPDFReal 0 1 s) ∂γH :=
      integral_congr_ae (Eventually.of_forall fun z ↦
        (integral_indicator_cdf_lt_mul_pdf (hg_range z)).symm)
    rw [hstep1]
    have hji : Integrable (fun q : H × ℝ ↦
        (if cdf (gaussianReal 0 1) q.2 < g q.1 then (1 : ℝ) else 0) *
          gaussianPDFReal 0 1 q.2) (γH.prod volume) := by
      simpa using hjoint_int_shift 0 univ
    rw [integral_integral_swap hji]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [hind_mul s _, integral_indicator_const _ (hEset_meas s), smul_eq_mul]
  set t₀ := stdNormalQuantile (gaussianSymStripMass r)
  have hm := gaussianSymStripMass_mem_Ioo hr
  have hcdf_t₀ : cdf (gaussianReal 0 1) t₀ = gaussianSymStripMass r :=
    cdf_gaussianReal_stdNormalQuantile hm.1 hm.2
  have hslice_lb : ∀ z : H,
      (if cdf (gaussianReal 0 1) t₀ < g z then cdf (gaussianReal 0 1) (t₀ + r) else 0) +
        ∫ s in Ioi t₀, (if cdf (gaussianReal 0 1) s < g z then (1 : ℝ) else 0) *
          gaussianPDFReal 0 1 (s + r) ≤ h z := by
    intro z
    by_cases hz : cdf (gaussianReal 0 1) t₀ < g z
    · simp only [hz, ↓reduceIte]
      rw [integral_Ioi_indicator_cdf_lt_mul_pdf_shift hz (hg_range z).2]
      obtain ⟨t₁, ht₁, t₂, ht₂, hgap⟩ :=
        exists_gap_of_gaussian_gt_strip (hI_closed z) hr (by rwa [← hcdf_t₀])
      have hI_add_sub : I z + Icc (-r) r ⊆ J z := by
        simpa [I, J, ← hu_eq] using
          slice_add_Icc_subset_banaszczykOp hK_conv hr (z : E) ht₁ ht₂ hgap
      by_cases hgz1 : g z < 1
      · simp only [hgz1, ↓reduceIte]
        have hcthick : Metric.cthickening r (I z) ⊆ J z :=
          (cthickening_subset_add_Icc (hI_closed z) ⟨t₁, ht₁⟩ hr).trans hI_add_sub
        have hpos : 0 < (stdGaussian ℝ).real (I z) := by
          rw [stdGaussian_real_eq_gaussianReal']
          exact lt_trans (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero t₀) hz
        have hlt1 : (stdGaussian ℝ).real (I z) < 1 := by
          rw [stdGaussian_real_eq_gaussianReal']; exact hgz1
        have hiso := stdGaussian_cthickening_ge_cdf (E := ℝ)
          (hI_closed z).measurableSet hpos hlt1 hr.le
        rw [stdGaussian_real_eq_gaussianReal', ← stdNormalQuantile_eq_quantile] at hiso
        exact le_trans hiso (measureReal_mono hcthick)
      · simp only [hgz1, ↓reduceIte]
        have hI_univ := closed_eq_univ_of_gaussianReal_eq_one (hI_closed z)
          (le_antisymm (hg_range z).2 (not_lt.mp hgz1))
        have hJ_univ : J z = univ := eq_univ_of_forall fun t ↦
          hI_add_sub ⟨t, by simp [hI_univ], 0, ⟨by linarith, by linarith⟩, by ring⟩
        simp [h, hJ_univ]
    · simp only [hz, ↓reduceIte, zero_add]
      have hfun : ∀ s ∈ Ioi t₀, (if cdf (gaussianReal 0 1) s < g z then (1 : ℝ) else 0) *
          gaussianPDFReal 0 1 (s + r) = 0 := fun s hs ↦ by
        have hlt := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (mem_Ioi.mp hs)
        have hnot : ¬cdf (gaussianReal 0 1) s < g z := by linarith
        simp [hnot]
      rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_zero]
      exact measureReal_nonneg
  have hOp_lb :
      cdf (gaussianReal 0 1) (t₀ + r) * p t₀ +
        ∫ s in Ioi t₀, p s * gaussianPDFReal 0 1 (s + r) ≤
      (stdGaussian E).real (banaszczykOp K u) := by
    rw [stdGaussian_real_eq_integral_slice hû (isClosed_banaszczykOp hK_closed u).measurableSet]
    have hji := hjoint_int_shift r (Ioi t₀)
    have hterm1_fun : (fun z : H ↦ if cdf (gaussianReal 0 1) t₀ < g z
        then cdf (gaussianReal 0 1) (t₀ + r) else 0) =
        (Eset t₀).indicator (fun _ ↦ cdf (gaussianReal 0 1) (t₀ + r)) := by
      simpa using hind_mul t₀ (cdf (gaussianReal 0 1) (t₀ + r))
    have hterm1_int : Integrable (fun z : H ↦
        if cdf (gaussianReal 0 1) t₀ < g z then cdf (gaussianReal 0 1) (t₀ + r) else 0) γH := by
      rw [hterm1_fun]; exact (integrable_const _).indicator (hEset_meas t₀)
    have hterm1_eq : ∫ z : H,
        (if cdf (gaussianReal 0 1) t₀ < g z then cdf (gaussianReal 0 1) (t₀ + r) else 0) ∂γH =
        cdf (gaussianReal 0 1) (t₀ + r) * p t₀ := by
      rw [hterm1_fun, integral_indicator_const _ (hEset_meas t₀), smul_eq_mul, mul_comm]
    have hterm2_eq : ∫ z : H,
        (∫ s in Ioi t₀, (if cdf (gaussianReal 0 1) s < g z then (1 : ℝ) else 0) *
          gaussianPDFReal 0 1 (s + r)) ∂γH =
        ∫ s in Ioi t₀, p s * gaussianPDFReal 0 1 (s + r) := by
      rw [integral_integral_swap hji]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [hind_mul s _, integral_indicator_const _ (hEset_meas s), smul_eq_mul]
    calc cdf (gaussianReal 0 1) (t₀ + r) * p t₀ +
          ∫ s in Ioi t₀, p s * gaussianPDFReal 0 1 (s + r)
        = (∫ z : H, (if cdf (gaussianReal 0 1) t₀ < g z
              then cdf (gaussianReal 0 1) (t₀ + r) else 0) ∂γH) +
          (∫ z : H, (∫ s in Ioi t₀, (if cdf (gaussianReal 0 1) s < g z then (1 : ℝ) else 0) *
              gaussianPDFReal 0 1 (s + r)) ∂γH) := by rw [hterm1_eq, hterm2_eq]
      _ = ∫ z : H, ((if cdf (gaussianReal 0 1) t₀ < g z
              then cdf (gaussianReal 0 1) (t₀ + r) else 0) +
            ∫ s in Ioi t₀, (if cdf (gaussianReal 0 1) s < g z then (1 : ℝ) else 0) *
              gaussianPDFReal 0 1 (s + r)) ∂γH :=
          (integral_add hterm1_int hji.integral_prod_left).symm
      _ ≤ ∫ z : H, h z ∂γH :=
          integral_mono (hterm1_int.add hji.integral_prod_left) hh_int hslice_lb
  have hp_conc : ∀ (s₁ s₂ : ℝ) {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 →
      (t : EReal) * stdNormalQuantileEReal (p s₁) +
        ((1 - t : ℝ) : EReal) * stdNormalQuantileEReal (p s₂) ≤
      stdNormalQuantileEReal (p (t * s₁ + (1 - t) * s₂)) := fun s₁ s₂ {t} ht ↦
    stdGaussian_ehrhard_borel_of_mem_Ioo (hEset_meas s₁).nullMeasurableSet
      (hEset_meas s₂).nullMeasurableSet ht
      (superlevel_ehrhard_subset hK_closed hK_conv ht)
  rw [hK_layer] at hK_meas ⊢
  exact le_trans (ehrhard_concave_profile_step_ge hp_anti hp_range hp_conc hr hu hK_meas) hOp_lb

/-- Non-degenerate witness on `ℝ` confirming joint satisfiability of the hypotheses
of `stdGaussian_real_banaszczykOp_ge`, together with the explicit evaluation of
`banaszczykOp (Icc (-2) 2) (1 / 20000)`. -/
private theorem banaszczykOp_Icc_witness :
    IsClosed (Icc (-2 : ℝ) 2) ∧
    Convex ℝ (Icc (-2 : ℝ) 2) ∧
    (∀ x ∈ Icc (-2 : ℝ) 2, -x ∈ Icc (-2 : ℝ) 2) ∧
    (3 / 4 : ℝ) ≤ (stdGaussian ℝ).real (Icc (-2 : ℝ) 2) ∧
    ‖(1 / 20000 : ℝ)‖ ≤ 1 / 20000 ∧
    banaszczykOp (Icc (-2 : ℝ) 2) (1 / 20000 : ℝ) =
      Icc (-2 - 1 / 20000 : ℝ) (2 + 1 / 20000) := by
  refine ⟨isClosed_Icc, convex_Icc (-2) 2,
    fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_, by norm_num, ?_⟩
  · rw [stdGaussian_real_eq_gaussianReal', ← gaussianSymStripMass_def]
    have hge := gaussianSymStripMass_ge_one_sub_exp (r := 2) (by norm_num)
    have hexp2 : (4 : ℝ) < Real.exp 2 := by
      have hpow : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_one_gt_d9]
    rw [show -(2 : ℝ) ^ 2 / 2 = -2 by norm_num, Real.exp_neg] at hge
    linarith [inv_strictAnti₀ (by norm_num) hexp2]
  · ext x
    simp only [mem_banaszczykOp_iff, mem_Icc, smul_eq_mul]
    constructor
    · rintro ⟨y, ⟨_, hyp2⟩, ⟨hym1, _⟩, s, ⟨hs1, hs2⟩, rfl⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hx1, hx2⟩
      set r : ℝ := 1 / 20000
      have hr : 0 < r := by norm_num [r]
      set y := max (-2 + r) (min (2 - r) x)
      have hy1 : -2 + r ≤ y := le_max_left _ _
      have hy2 : y ≤ 2 - r := max_le (by norm_num [r]) (min_le_left _ _)
      have hdist : |x - y| ≤ 2 * r := by
        rw [abs_le]; constructor
        · have hle : y ≤ max (-2 + r) x := max_le_max_left _ (min_le_right _ _)
          rcases le_total (-2 + r) x with h | h <;>
            [rw [max_eq_right h] at hle; rw [max_eq_left h] at hle]
          all_goals linarith
        · have hge : min (2 - r) x ≤ y := le_max_right _ _
          rcases le_total (2 - r) x with h | h <;>
            [rw [min_eq_left h] at hge; rw [min_eq_right h] at hge]
          all_goals linarith
      refine ⟨y, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        (x - y) / r, ?_, ?_⟩
      · exact abs_le.mp (by rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]; exact hdist)
      · field_simp [hr.ne']; ring

end PaperLib.ProbabilityTheory
