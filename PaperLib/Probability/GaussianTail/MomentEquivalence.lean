module

public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import PaperLib.Probability.Distributions.GaussianMixture.Basic
public import PaperLib.Probability.GaussianTail.MillsRatio

import PaperLib.Probability.GaussianTail.LogConcavity
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Moment Equivalence for Centered Gaussian Measures and Quantile Tail Lower Bounds

This module establishes universal moment equivalence for centered Gaussian measures and random
vectors in separable Banach spaces, sharp upper bounds on the $L^q$ norms of the standard normal
distribution, and logarithmic quantile lower bounds for the standard Gaussian upper tail:

1. **Fernique $L^s$–$L^1$ moment comparison under rotational invariance**:
   `ProbabilityTheory.lintegral_rpow_norm_le_of_map_rotation_eq_self` deduces from Fernique's
   exponential integrability estimate that for every $s \ge 1$ there exists a universal constant
   $C_s > 0$ such that every probability measure $\mu$ on a separable normed space whose product
   $\mu \otimes \mu$ is invariant under rotation by $-\pi/4$ satisfies
   $\int^- \|x\|^s \, d\mu(x) \le C_s \left(\int \|x\| \, d\mu(x)\right)^s$.
2. **Centered Gaussian moment equivalence**:
   `ProbabilityTheory.integral_rpow_norm_le_const_mul_integral_norm`,
   `ProbabilityTheory.isGaussian_moment_equivalence`, and
   `ProbabilityTheory.hasGaussianLaw_moment_equivalence` establish two-sided equivalence between
   $(\mathbb{E}\|X\|^s)^{1/s}$ and $(\mathbb{E}\|X\|^q)^{1/q}$ for all $s, q \ge 1$ with
   dimension-free constants depending only on $s$ and $q$.
3. **Standard normal $L^q$ norm bound and inverse tail lower bound**:
   `ProbabilityTheory.rpow_stdGaussianAbsMoment_le` proves
   $(\mathbb{E}|g|^q)^{1/q} \le 2\sqrt{q}$ for $g \sim \mathcal{N}(0, 1)$ and all $q \ge 1$,
   while `ProbabilityTheory.gaussianQ_const_mul_sqrt_log_gt` and
   `ProbabilityTheory.gaussianReal_abs_ge_const_mul_sqrt_log_gt` establish the matching small-tail
   lower bound $Q\bigl(c_0 \sqrt{\log(1/\delta)}\bigr) > \delta$ for $0 < \delta \le e^{-1}$.

## Main declarations

- `ProbabilityTheory.lintegral_rpow_norm_le_of_map_rotation_eq_self`: universal $L^s$–$L^1$ norm
  moment bound for probability measures whose product is invariant under rotation by $-\pi/4$.
- `ProbabilityTheory.integral_rpow_norm_le_const_mul_integral_norm`: dimension-free $L^s$–$L^1$
  moment bound for centered Gaussian measures on separable Banach spaces.
- `ProbabilityTheory.isGaussian_moment_equivalence`: dimension-free two-sided $L^s$–$L^q$ moment
  equivalence for centered Gaussian measures.
- `ProbabilityTheory.hasGaussianLaw_moment_equivalence`: dimension-free two-sided $L^s$–$L^q$
  moment equivalence for centered Gaussian random vectors.
- `ProbabilityTheory.rpow_stdGaussianAbsMoment_le`: explicit subgaussian $L^q$ moment growth bound
  $(\mathbb{E}|g|^q)^{1/q} \le 2\sqrt{q}$ for $q \ge 1$.
- `ProbabilityTheory.gaussianQ_const_mul_sqrt_log_gt`,
  `ProbabilityTheory.gaussianReal_abs_ge_const_mul_sqrt_log_gt`: logarithmic quantile tail lower
  bounds for `ProbabilityTheory.gaussianQ` and `ProbabilityTheory.gaussianReal 0 1`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-! ### Fernique moment comparison and centered Gaussian moment equivalence -/

private lemma rpow_le_rpow_nat_mul_exp {s κ t : ℝ} (hs : 1 ≤ s) (hκ : 0 < κ) (ht : 0 ≤ t) :
    t ^ s ≤ (max 1 (⌈s⌉₊ / κ)) ^ ⌈s⌉₊ * Real.exp (κ * t ^ 2) := by
  set N : ℕ := ⌈s⌉₊
  have hN_ge_one : 1 ≤ N := Nat.ceil_pos.mpr (zero_lt_one.trans_le hs)
  have h1 : t ^ s ≤ (1 + t ^ 2) ^ s :=
    Real.rpow_le_rpow ht (by nlinarith [sq_nonneg (t - 1)]) (zero_le_one.trans hs)
  have h2 : (1 + t ^ 2) ^ s ≤ (1 + t ^ 2) ^ N := by
    conv_rhs => rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg t]) (Nat.le_ceil s)
  set A : ℝ := max 1 ((N : ℝ) / κ)
  have hA_pos : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge_one
  have hbase : 1 + t ^ 2 ≤ A * Real.exp (κ * t ^ 2 / N) := by
    have hstep := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) ((N : ℝ) / κ))
      (by positivity : 0 ≤ κ * t ^ 2 / N)
    have hcancel : (N : ℝ) / κ * (κ * t ^ 2 / N) = t ^ 2 := by field_simp [hκ.ne', hN_pos.ne']
    have hlin : 1 + t ^ 2 ≤ A * (κ * t ^ 2 / N + 1) := by
      have hA_one : 1 ≤ A := le_max_left _ _
      nlinarith
    exact hlin.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hA_pos.le)
  have hpow : (1 + t ^ 2) ^ N ≤ A ^ N * Real.exp (κ * t ^ 2) := by
    calc (1 + t ^ 2) ^ N
      _ ≤ (A * Real.exp (κ * t ^ 2 / N)) ^ N := pow_le_pow_left₀ (by positivity) hbase N
      _ = A ^ N * Real.exp ((N : ℝ) * (κ * t ^ 2 / N)) := by rw [mul_pow, ← Real.exp_nat_mul]
      _ = A ^ N * Real.exp (κ * t ^ 2) := by congr 2; field_simp [hN_pos.ne']
  exact h1.trans (h2.trans hpow)

private lemma integrable_norm_of_map_rotation_eq_self {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (h_rot : (μ.prod μ).map (ContinuousLinearMap.rotation (-(Real.pi / 4))) = μ.prod μ) :
    Integrable (fun x ↦ ‖x‖) μ := by
  obtain ⟨C₀, hC₀_pos, hC₀_int⟩ := exists_integrable_exp_sq_of_map_rotation_eq_self h_rot
  refine ((integrable_const (1 : ℝ)).add (hC₀_int.const_mul C₀⁻¹)).mono'
    continuous_norm.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg x)]
  have hexp := Real.add_one_le_exp (C₀ * ‖x‖ ^ 2)
  have hquad : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
  have hmul : C₀ * ‖x‖ ≤ C₀ + Real.exp (C₀ * ‖x‖ ^ 2) := by nlinarith
  calc ‖x‖
    _ = C₀⁻¹ * (C₀ * ‖x‖) := by field_simp [hC₀_pos.ne']
    _ ≤ C₀⁻¹ * (C₀ + Real.exp (C₀ * ‖x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hC₀_pos.le)
    _ = 1 + C₀⁻¹ * Real.exp (C₀ * ‖x‖ ^ 2) := by rw [mul_add, inv_mul_cancel₀ hC₀_pos.ne']

private lemma three_quarters_le_measure_norm_le {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (hint : Integrable (fun x ↦ ‖x‖) μ)
    (hm : 0 < ∫ x, ‖x‖ ∂μ) :
    ENNReal.ofReal (3 / 4) ≤ μ {x | ‖x‖ ≤ 4 * ∫ x, ‖x‖ ∂μ} := by
  set m : ℝ := ∫ x, ‖x‖ ∂μ
  set a : ℝ := 4 * m
  have ha : 0 < a := by positivity
  have hmarkov : ENNReal.ofReal a * μ {x | a ≤ ‖x‖} ≤ ENNReal.ofReal m := by
    have h0 := mul_meas_ge_le_lintegral₀ (μ := μ)
      (continuous_norm (E := E)).aemeasurable.ennreal_ofReal (ENNReal.ofReal a)
    have hset : {x : E | ENNReal.ofReal a ≤ ENNReal.ofReal ‖x‖} = {x : E | a ≤ ‖x‖} := by
      ext x; simp only [Set.mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (norm_nonneg x)]
    rw [hset, (ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x ↦ norm_nonneg x)).symm] at h0
    exact h0
  have hgt_le : μ {x | a < ‖x‖} ≤ μ {x | a ≤ ‖x‖} :=
    measure_mono fun x (hx : a < ‖x‖) ↦ show a ≤ ‖x‖ from le_of_lt hx
  have hle_quarter : μ {x | a < ‖x‖} ≤ ENNReal.ofReal (1 / 4) := by
    refine hgt_le.trans ?_
    have ha_ne : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
    have hmul := mul_le_mul_of_nonneg_left hmarkov (zero_le : 0 ≤ (ENNReal.ofReal a)⁻¹)
    rw [← mul_assoc, ENNReal.inv_mul_cancel ha_ne ENNReal.ofReal_ne_top, one_mul] at hmul
    refine hmul.trans_eq ?_
    have hprod : ENNReal.ofReal a * ENNReal.ofReal (1 / 4) = ENNReal.ofReal m := by
      rw [← ENNReal.ofReal_mul ha.le]; congr 1; dsimp only [a]; ring
    rw [← hprod, ← mul_assoc, ENNReal.inv_mul_cancel ha_ne ENNReal.ofReal_ne_top, one_mul]
  have hcompl : {x : E | ‖x‖ ≤ a} = {x : E | a < ‖x‖}ᶜ := by ext x; simp
  rw [hcompl, prob_compl_eq_one_sub (measurableSet_lt measurable_const continuous_norm.measurable),
    show ENNReal.ofReal (3 / 4) = 1 - ENNReal.ofReal (1 / 4) by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]; norm_num]
  exact tsub_le_tsub_left hle_quarter 1

/-- Universal $L^s$–$L^1$ norm moment comparison under rotational invariance: for every
$s \ge 1$, there exists a universal constant $C_s > 0$ independent of $E$ and $\mu$ such that
every probability measure $\mu$ on a separable normed space whose product $\mu \otimes \mu$ is
invariant under rotation by $-\pi/4$ satisfies
$\int^- \|x\|^s \, d\mu(x) \le C_s \left(\int \|x\| \, d\mu(x)\right)^s$. -/
theorem lintegral_rpow_norm_le_of_map_rotation_eq_self {s : ℝ} (hs : 1 ≤ s) :
    ∃ C > 0, ∀ {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
      [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
      (μ : Measure E) [IsProbabilityMeasure μ],
      (μ.prod μ).map (ContinuousLinearMap.rotation (-(Real.pi / 4))) = μ.prod μ →
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ s) ∂μ ≤ ENNReal.ofReal (C * (∫ x, ‖x‖ ∂μ) ^ s) := by
  set c : ℝ≥0∞ := ENNReal.ofReal (3 / 4)
  have hc_gt : (2 : ℝ≥0∞)⁻¹ < c := by
    have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [inv_eq_one_div, ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    rw [hhalf]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hc_lt : c < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  set κ : ℝ := Fernique.logRatio c
  have hκ : 0 < κ := Fernique.logRatio_pos hc_gt hc_lt
  set M₀ : ℝ≥0∞ := ENNReal.ofReal (Real.exp κ) +
    ∑' n, ENNReal.ofReal (Real.exp (-2⁻¹ * Real.log (c / (1 - c)).toReal * 2 ^ n))
  have hM₀_lt_top : M₀ < ⊤ := by
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ?_⟩
    refine Summable.tsum_ofReal_lt_top <|
      Real.summable_exp_nat_mul_of_ge ?_ (fun i ↦ mod_cast (Nat.lt_pow_self (by simp)).le)
    refine mul_neg_of_neg_of_pos (by simp) (Real.log_pos ?_)
    have h1c_eq : 1 - c = ENNReal.ofReal (1 / 4) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]
      norm_num
    rw [h1c_eq, ENNReal.toReal_div, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hM₀_pos : 0 < M₀.toReal := by
    refine ENNReal.toReal_pos (ne_of_gt ?_) hM₀_lt_top.ne
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos κ)) le_self_add
  set N : ℕ := ⌈s⌉₊
  set A : ℝ := max 1 ((N : ℝ) / κ)
  have hA_pos : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  set C : ℝ := (4 : ℝ) ^ s * A ^ N * M₀.toReal
  refine ⟨C, by positivity, fun {E} _ _ _ _ _ μ _ h_rot ↦ ?_⟩
  have hint : Integrable (fun x ↦ ‖x‖) μ := integrable_norm_of_map_rotation_eq_self μ h_rot
  have hm_nonneg : 0 ≤ ∫ x, ‖x‖ ∂μ := integral_nonneg fun x ↦ norm_nonneg x
  rcases hm_nonneg.eq_or_lt with hm_zero | hm_pos
  · have hae : (fun x ↦ ‖x‖) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ norm_nonneg x) hint).mp hm_zero.symm
    have hlint_zero : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ s) ∂μ = 0 := by
      rw [lintegral_eq_zero_iff' (continuous_norm.rpow_const
        (fun _ ↦ Or.inr (zero_le_one.trans hs))).aemeasurable.ennreal_ofReal]
      filter_upwards [hae] with x hx
      simp only [Pi.zero_apply] at hx
      simp [hx, Real.zero_rpow (zero_lt_one.trans_le hs).ne']
    rw [hlint_zero]
    exact zero_le
  · set m : ℝ := ∫ x, ‖x‖ ∂μ
    set a : ℝ := 4 * m
    have ha_pos : 0 < a := by positivity
    have hc_le : c ≤ μ {x | ‖x‖ ≤ a} := three_quarters_le_measure_norm_le μ hint hm_pos
    have hfern := lintegral_exp_mul_sq_norm_le_of_map_rotation_eq_self h_rot hc_le hc_gt
    have hpt : ∀ x : E,
        ENNReal.ofReal (‖x‖ ^ s) ≤
          ENNReal.ofReal (a ^ s * A ^ N) *
            ENNReal.ofReal (Real.exp (κ * a⁻¹ ^ 2 * ‖x‖ ^ 2)) := fun x ↦ by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have ht : 0 ≤ ‖x‖ / a := div_nonneg (norm_nonneg x) ha_pos.le
      have hrpow := rpow_le_rpow_nat_mul_exp hs hκ ht
      have hnorm_eq : ‖x‖ = a * (‖x‖ / a) := (mul_div_cancel₀ _ ha_pos.ne').symm
      calc ‖x‖ ^ s
        _ = (a * (‖x‖ / a)) ^ s := by rw [← hnorm_eq]
        _ = a ^ s * (‖x‖ / a) ^ s := Real.mul_rpow ha_pos.le ht
        _ ≤ a ^ s * (A ^ N * Real.exp (κ * (‖x‖ / a) ^ 2)) :=
            mul_le_mul_of_nonneg_left hrpow (by positivity)
        _ = a ^ s * A ^ N * Real.exp (κ * a⁻¹ ^ 2 * ‖x‖ ^ 2) := by
            rw [← mul_assoc]
            congr 1
            ring_nf
    calc ∫⁻ x, ENNReal.ofReal (‖x‖ ^ s) ∂μ
      _ ≤ ∫⁻ x, ENNReal.ofReal (a ^ s * A ^ N) *
            ENNReal.ofReal (Real.exp (κ * a⁻¹ ^ 2 * ‖x‖ ^ 2)) ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal (a ^ s * A ^ N) *
            ∫⁻ x, ENNReal.ofReal (Real.exp (κ * a⁻¹ ^ 2 * ‖x‖ ^ 2)) ∂μ :=
          lintegral_const_mul _ (by fun_prop)
      _ ≤ ENNReal.ofReal (a ^ s * A ^ N) * M₀ :=
          mul_le_mul_of_nonneg_left hfern zero_le
      _ = ENNReal.ofReal (C * m ^ s) := by
          rw [← ENNReal.ofReal_toReal hM₀_lt_top.ne, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have ha_rpow : a ^ s = (4 : ℝ) ^ s * m ^ s := Real.mul_rpow (by norm_num) hm_pos.le
          dsimp only [C]
          rw [ha_rpow]
          ring

/-- Dimension-free $L^s$–$L^1$ moment comparison for centered Gaussian measures on separable
Banach spaces: for every $s \ge 1$, there exists a universal constant $C_s > 0$ such that every
centered Gaussian measure $\mu$ satisfies
$\int \|x\|^s \, d\mu(x) \le C_s \left(\int \|x\| \, d\mu(x)\right)^s$. -/
theorem integral_rpow_norm_le_const_mul_integral_norm {s : ℝ} (hs : 1 ≤ s) :
    ∃ C > 0, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
      (μ : Measure E) [IsGaussian μ],
      μ[id] = 0 → ∫ x, ‖x‖ ^ s ∂μ ≤ C * (∫ x, ‖x‖ ∂μ) ^ s := by
  obtain ⟨C, hC_pos, hC⟩ := lintegral_rpow_norm_le_of_map_rotation_eq_self hs
  refine ⟨C, hC_pos, fun {E} _ _ _ _ _ _ μ _ hmean ↦ ?_⟩
  have hrot := IsGaussian.map_rotation_eq_self hmean (-(Real.pi / 4))
  have hlint := hC μ hrot
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg x) s)
    (continuous_norm.rpow_const (fun _ ↦ Or.inr (zero_le_one.trans hs))).aestronglyMeasurable]
  have hm_nonneg : 0 ≤ ∫ x, ‖x‖ ∂μ := integral_nonneg fun x ↦ norm_nonneg x
  have hrhs_nonneg : 0 ≤ C * (∫ x, ‖x‖ ∂μ) ^ s := by positivity
  calc (∫⁻ x, ENNReal.ofReal (‖x‖ ^ s) ∂μ).toReal
    _ ≤ (ENNReal.ofReal (C * (∫ x, ‖x‖ ∂μ) ^ s)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
    _ = C * (∫ x, ‖x‖ ∂μ) ^ s := ENNReal.toReal_ofReal hrhs_nonneg

private lemma rpow_integral_rpow_norm_two_sided {p : ℝ} (hp : 1 ≤ p) :
    ∃ a > 0, ∃ b > 0, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
      (μ : Measure E) [IsGaussian μ],
      μ[id] = 0 →
        a * ∫ x, ‖x‖ ∂μ ≤ (∫ x, ‖x‖ ^ p ∂μ) ^ (1 / p) ∧
        (∫ x, ‖x‖ ^ p ∂μ) ^ (1 / p) ≤ b * ∫ x, ‖x‖ ∂μ := by
  obtain ⟨C, hC_pos, hC⟩ := integral_rpow_norm_le_const_mul_integral_norm hp
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  refine ⟨1, one_pos, C ^ (1 / p), Real.rpow_pos_of_pos hC_pos _,
    fun {E} _ _ _ _ _ _ μ _ hmean ↦ ⟨?_, ?_⟩⟩
  · rw [one_mul]
    have hmem : MemLp id (ENNReal.ofReal p) μ := IsGaussian.memLp_id μ _ ENNReal.ofReal_ne_top
    have hint1 : Integrable (fun x : E ↦ ‖x‖) μ := (IsGaussian.integrable_id (μ := μ)).norm
    have hintp : Integrable (fun x : E ↦ ‖x‖ ^ p) μ := by
      have h := hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal hp_pos.le] at h
    have hjensen := ConvexOn.map_integral_le (convexOn_rpow hp)
      (Real.continuous_rpow_const (zero_le_one.trans hp)).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall fun x ↦ Set.mem_Ici.mpr (norm_nonneg x)) hint1 hintp
    have hm_nonneg : 0 ≤ ∫ x, ‖x‖ ∂μ := integral_nonneg fun x ↦ norm_nonneg x
    calc ∫ x, ‖x‖ ∂μ
      _ = ((∫ x, ‖x‖ ∂μ) ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul hm_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ ≤ (∫ x, ‖x‖ ^ p ∂μ) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hm_nonneg p) hjensen (one_div_nonneg.mpr hp_pos.le)
  · have hm_nonneg : 0 ≤ ∫ x, ‖x‖ ∂μ := integral_nonneg fun x ↦ norm_nonneg x
    have hupper := hC μ hmean
    calc (∫ x, ‖x‖ ^ p ∂μ) ^ (1 / p)
      _ ≤ (C * (∫ x, ‖x‖ ∂μ) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg x) p)
            hupper (one_div_nonneg.mpr hp_pos.le)
      _ = C ^ (1 / p) * ((∫ x, ‖x‖ ∂μ) ^ p) ^ (1 / p) :=
          Real.mul_rpow hC_pos.le (Real.rpow_nonneg hm_nonneg p)
      _ = C ^ (1 / p) * ∫ x, ‖x‖ ∂μ := by
          rw [← Real.rpow_mul hm_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Dimension-free two-sided $L^s$–$L^q$ moment equivalence for centered Gaussian measures on
separable Banach spaces: for all $s, q \ge 1$, there exist universal constants $c_1, c_2 > 0$
depending only on $s$ and $q$ such that every centered Gaussian measure $\mu$ satisfies
$c_1 (\int \|x\|^q \, d\mu)^{1/q} \le (\int \|x\|^s \, d\mu)^{1/s} \le
c_2 (\int \|x\|^q \, d\mu)^{1/q}$. -/
theorem isGaussian_moment_equivalence {s q : ℝ} (hs : 1 ≤ s) (hq : 1 ≤ q) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
      (μ : Measure E) [IsGaussian μ],
      μ[id] = 0 →
        c₁ * (∫ x, ‖x‖ ^ q ∂μ) ^ (1 / q) ≤ (∫ x, ‖x‖ ^ s ∂μ) ^ (1 / s) ∧
        (∫ x, ‖x‖ ^ s ∂μ) ^ (1 / s) ≤ c₂ * (∫ x, ‖x‖ ^ q ∂μ) ^ (1 / q) := by
  obtain ⟨a_s, ha_s, b_s, hb_s, hs_bounds⟩ := rpow_integral_rpow_norm_two_sided hs
  obtain ⟨a_q, ha_q, b_q, hb_q, hq_bounds⟩ := rpow_integral_rpow_norm_two_sided hq
  refine ⟨a_s / b_q, div_pos ha_s hb_q, b_s / a_q, div_pos hb_s ha_q,
    fun {E} _ _ _ _ _ _ μ _ hmean ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨hs_lo, _⟩ := hs_bounds μ hmean
    obtain ⟨_, hq_hi⟩ := hq_bounds μ hmean
    calc (a_s / b_q) * (∫ x, ‖x‖ ^ q ∂μ) ^ (1 / q)
      _ ≤ (a_s / b_q) * (b_q * ∫ x, ‖x‖ ∂μ) :=
          mul_le_mul_of_nonneg_left hq_hi (div_nonneg ha_s.le hb_q.le)
      _ = a_s * ∫ x, ‖x‖ ∂μ := by field_simp [hb_q.ne']
      _ ≤ (∫ x, ‖x‖ ^ s ∂μ) ^ (1 / s) := hs_lo
  · obtain ⟨_, hs_hi⟩ := hs_bounds μ hmean
    obtain ⟨hq_lo, _⟩ := hq_bounds μ hmean
    calc (∫ x, ‖x‖ ^ s ∂μ) ^ (1 / s)
      _ ≤ b_s * ∫ x, ‖x‖ ∂μ := hs_hi
      _ = (b_s / a_q) * (a_q * ∫ x, ‖x‖ ∂μ) := by field_simp [ha_q.ne']
      _ ≤ (b_s / a_q) * (∫ x, ‖x‖ ^ q ∂μ) ^ (1 / q) :=
          mul_le_mul_of_nonneg_left hq_lo (div_nonneg hb_s.le ha_q.le)

/-- Dimension-free two-sided $L^s$–$L^q$ moment equivalence for centered Gaussian random vectors
in separable Banach spaces: for all $s, q \ge 1$, there exist universal constants $c_1, c_2 > 0$
depending only on $s$ and $q$ such that every centered Gaussian random vector $X$ satisfies
$c_1 (\mathbb{E}\|X\|^q)^{1/q} \le (\mathbb{E}\|X\|^s)^{1/s} \le c_2 (\mathbb{E}\|X\|^q)^{1/q}$. -/
theorem hasGaussianLaw_moment_equivalence {s q : ℝ} (hs : 1 ≤ s) (hq : 1 ≤ q) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
      {X : Ω → E}, HasGaussianLaw X P → ∫ ω, X ω ∂P = 0 →
        c₁ * (∫ ω, ‖X ω‖ ^ q ∂P) ^ (1 / q) ≤ (∫ ω, ‖X ω‖ ^ s ∂P) ^ (1 / s) ∧
        (∫ ω, ‖X ω‖ ^ s ∂P) ^ (1 / s) ≤ c₂ * (∫ ω, ‖X ω‖ ^ q ∂P) ^ (1 / q) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hgauss⟩ := isGaussian_moment_equivalence hs hq
  refine ⟨c₁, hc₁, c₂, hc₂, fun {Ω E} _ {P} _ _ _ _ _ _ {X} hX hmean ↦ ?_⟩
  have : IsGaussian (P.map X) := hX.isGaussian_map
  have hmap_mean : (P.map X)[id] = 0 := by
    rw [integral_map hX.aemeasurable continuous_id.aestronglyMeasurable]
    simpa using hmean
  have hmap_rpow : ∀ p : ℝ, 0 ≤ p → ∫ x, ‖x‖ ^ p ∂(P.map X) = ∫ ω, ‖X ω‖ ^ p ∂P := fun p hp ↦ by
    rw [integral_map hX.aemeasurable
      (continuous_norm.rpow_const (fun _ ↦ Or.inr hp)).aestronglyMeasurable]
  have hbounds := hgauss (P.map X) hmap_mean
  rwa [hmap_rpow q (zero_le_one.trans hq), hmap_rpow s (zero_le_one.trans hs)] at hbounds

/-! ### Standard normal $L^q$ moment growth and logarithmic quantile tail lower bounds -/

private lemma gamma_le_one_of_mem_Icc {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    Real.Gamma x ≤ 1 := by
  have hx_eq : x = (2 - x) • (1 : ℝ) + (x - 1) • (2 : ℝ) := by
    simp only [smul_eq_mul]
    ring
  have hconv := Real.convexOn_Gamma.2
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show 0 ≤ 2 - x by linarith) (show 0 ≤ x - 1 by linarith) (show (2 - x) + (x - 1) = 1 by ring)
  rw [← hx_eq, smul_eq_mul, smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at hconv
  linarith

private lemma gamma_le_rpow_self_of_le_nat_add_one :
    ∀ (n : ℕ) {x : ℝ}, 1 ≤ x → x ≤ (n + 1 : ℕ) → Real.Gamma x ≤ x ^ x
  | 0, x, hx1, hxn => by
      simp only [zero_add, Nat.cast_one] at hxn
      have hx : x = 1 := le_antisymm hxn hx1
      simp [hx]
  | n + 1, x, hx1, hxn => by
      rcases le_or_gt x (n + 1 : ℕ) with hle | hgt
      · exact gamma_le_rpow_self_of_le_nat_add_one n hx1 hle
      · cases n with
        | zero =>
            simp only [zero_add, Nat.cast_one] at hgt
            simp only [Nat.reduceAdd, Nat.cast_ofNat] at hxn
            exact (gamma_le_one_of_mem_Icc hx1 hxn).trans
              (Real.one_le_rpow hx1 (zero_le_one.trans hx1))
        | succ m =>
            have hy1 : 1 ≤ x - 1 := by
              have : (2 : ℝ) ≤ (m + 1 + 1 : ℕ) := by exact_mod_cast (show 2 ≤ m + 2 by omega)
              linarith
            have hyn : x - 1 ≤ (m + 1 + 1 : ℕ) := by
              push_cast at hxn ⊢
              linarith
            have hy_pos : 0 < x - 1 := zero_lt_one.trans_le hy1
            have hx_eq : x = (x - 1) + 1 := by ring
            have hrec : Real.Gamma x = (x - 1) * Real.Gamma (x - 1) := by
              conv_lhs => rw [hx_eq]
              exact Real.Gamma_add_one hy_pos.ne'
            have hIH := gamma_le_rpow_self_of_le_nat_add_one (m + 1) hy1 hyn
            calc Real.Gamma x
              _ = (x - 1) * Real.Gamma (x - 1) := hrec
              _ ≤ (x - 1) * (x - 1) ^ (x - 1) :=
                  mul_le_mul_of_nonneg_left hIH hy_pos.le
              _ = (x - 1) ^ (1 : ℝ) * (x - 1) ^ (x - 1) := by rw [Real.rpow_one]
              _ = (x - 1) ^ (1 + (x - 1)) := (Real.rpow_add hy_pos _ _).symm
              _ = (x - 1) ^ x := by ring_nf
              _ ≤ x ^ x := Real.rpow_le_rpow hy_pos.le (by linarith) (zero_le_one.trans hx1)

private lemma gamma_le_rpow_self {x : ℝ} (hx : 1 ≤ x) : Real.Gamma x ≤ x ^ x :=
  gamma_le_rpow_self_of_le_nat_add_one ⌊x⌋₊ hx (by exact_mod_cast (Nat.lt_floor_add_one x).le)

private lemma rpow_half_le_two_rpow_half {q : ℝ} (hq : 1 ≤ q) :
    q ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (q / 2) := by
  have hq_le_pow : q ≤ (2 : ℝ) ^ q := by
    set n : ℕ := ⌊q⌋₊
    have hq_le_n1 : q ≤ (n + 1 : ℕ) := by exact_mod_cast (Nat.lt_floor_add_one q).le
    have hn1_le_pow : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))
    have hn_le_q : (n : ℝ) ≤ q := Nat.floor_le (zero_le_one.trans hq)
    calc q
      _ ≤ (n + 1 : ℕ) := hq_le_n1
      _ ≤ (2 : ℝ) ^ n := hn1_le_pow
      _ = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm
      _ ≤ (2 : ℝ) ^ q := Real.rpow_le_rpow_of_exponent_le one_le_two hn_le_q
  calc q ^ (1 / 2 : ℝ)
    _ ≤ ((2 : ℝ) ^ q) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (zero_le_one.trans hq) hq_le_pow (by norm_num)
    _ = (2 : ℝ) ^ (q * (1 / 2)) := (Real.rpow_mul zero_le_two q (1 / 2)).symm
    _ = (2 : ℝ) ^ (q / 2) := by ring_nf

/-- Explicit subgaussian upper bound on the $L^q$ norm of the standard Gaussian distribution:
for every $q \ge 1$, $(\mathbb{E}|g|^q)^{1/q} \le 2\sqrt{q}$ where $g \sim \mathcal{N}(0, 1)$. -/
theorem rpow_stdGaussianAbsMoment_le {q : ℝ} (hq : 1 ≤ q) :
    (stdGaussianAbsMoment q) ^ (1 / q) ≤ 2 * Real.sqrt q := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hx_ge_one : 1 ≤ (q + 1) / 2 := by linarith
  have hx_le_q : (q + 1) / 2 ≤ q := by linarith
  have hpi_ge_one : 1 ≤ Real.sqrt Real.pi :=
    Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
  have hmom_le : stdGaussianAbsMoment q ≤ (2 * Real.sqrt q) ^ q := by
    rw [stdGaussianAbsMoment_eq_gamma hq_pos.le]
    have hdiv : 2 ^ (q / 2) * Real.Gamma ((q + 1) / 2) / Real.sqrt Real.pi ≤
        2 ^ (q / 2) * Real.Gamma ((q + 1) / 2) :=
      div_le_self (by positivity) hpi_ge_one
    have hgam : Real.Gamma ((q + 1) / 2) ≤ q ^ (q / 2) * q ^ (1 / 2 : ℝ) := by
      calc Real.Gamma ((q + 1) / 2)
        _ ≤ ((q + 1) / 2) ^ ((q + 1) / 2) := gamma_le_rpow_self hx_ge_one
        _ ≤ q ^ ((q + 1) / 2) := Real.rpow_le_rpow (by positivity) hx_le_q (by positivity)
        _ = q ^ (q / 2 + 1 / 2) := by ring_nf
        _ = q ^ (q / 2) * q ^ (1 / 2 : ℝ) := Real.rpow_add hq_pos (q / 2) (1 / 2)
    calc 2 ^ (q / 2) * Real.Gamma ((q + 1) / 2) / Real.sqrt Real.pi
      _ ≤ 2 ^ (q / 2) * Real.Gamma ((q + 1) / 2) := hdiv
      _ ≤ 2 ^ (q / 2) * (q ^ (q / 2) * q ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hgam (by positivity)
      _ ≤ 2 ^ (q / 2) * (q ^ (q / 2) * 2 ^ (q / 2)) := by
          gcongr
          exact rpow_half_le_two_rpow_half hq
      _ = (2 ^ (q / 2) * 2 ^ (q / 2)) * q ^ (q / 2) := by ring
      _ = 2 ^ (q / 2 + q / 2) * (q ^ (1 / 2 : ℝ)) ^ q := by
          rw [← Real.rpow_add two_pos, ← Real.rpow_mul hq_pos.le]
          ring_nf
      _ = 2 ^ q * (Real.sqrt q) ^ q := by
          rw [add_halves, Real.sqrt_eq_rpow]
      _ = (2 * Real.sqrt q) ^ q := (Real.mul_rpow zero_le_two (Real.sqrt_nonneg q)).symm
  calc (stdGaussianAbsMoment q) ^ (1 / q)
    _ ≤ ((2 * Real.sqrt q) ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (stdGaussianAbsMoment_pos hq_pos.le).le hmom_le (by positivity)
    _ = 2 * Real.sqrt q := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne', Real.rpow_one]

private lemma exp_neg_one_lt_three_eighths : Real.exp (-1) < 3 / 8 := by
  have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 5
  have hval : (∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / Nat.factorial i) = 65 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  rw [hval] at hsum
  rw [Real.exp_neg]
  exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)

private lemma three_eighths_le_gaussianQ_quarter : 3 / 8 ≤ gaussianQ (1 / 4) := by
  rw [gaussianQ_eq_half_sub_intervalIntegral (1 / 4)]
  have hcont : Continuous (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) := by fun_prop
  have hint_le : ∫ u in (0 : ℝ)..(1 / 4), Real.exp (-u ^ 2 / 2) ≤ 1 / 4 := by
    have hmono := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1 / 4)
      (by norm_num) (hcont.intervalIntegrable (a := 0) (b := 1 / 4))
      (intervalIntegrable_const (μ := volume))
      (fun u _ ↦ Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u]))
    simpa using hmono
  have hsqrt : 2 ≤ Real.sqrt (2 * Real.pi) := by
    have h4 : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have h2 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    conv_lhs => rw [h2]
    exact Real.sqrt_le_sqrt h4
  have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 :=
    inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hint_nonneg : 0 ≤ ∫ u in (0 : ℝ)..(1 / 4), Real.exp (-u ^ 2 / 2) :=
    intervalIntegral.integral_nonneg (by norm_num) fun u _ ↦ Real.exp_nonneg _
  nlinarith

/-- Logarithmic quantile tail lower bound for the standard normal upper tail function: there
exists an explicit constant $c_0 > 0$ such that for all $0 < \delta \le e^{-1}$,
$\delta < Q\bigl(c_0 \sqrt{\log(1/\delta)}\bigr)$. -/
theorem gaussianQ_const_mul_sqrt_log_gt :
    ∃ c₀ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ Real.exp (-1) →
      δ < gaussianQ (c₀ * Real.sqrt (Real.log δ⁻¹)) := by
  refine ⟨1 / 8, by norm_num, fun δ hδ_pos hδ_le ↦ ?_⟩
  have hδ_lt_one : δ < 1 := hδ_le.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hinv_gt_one : 1 < δ⁻¹ := one_lt_inv₀ hδ_pos |>.mpr hδ_lt_one
  have hlog_pos : 0 < Real.log δ⁻¹ := Real.log_pos hinv_gt_one
  set x : ℝ := (1 / 8) * Real.sqrt (Real.log δ⁻¹)
  rcases le_or_gt x (1 / 4) with hx_le | hx_gt
  · calc δ
      _ ≤ Real.exp (-1) := hδ_le
      _ < 3 / 8 := exp_neg_one_lt_three_eighths
      _ ≤ gaussianQ (1 / 4) := three_eighths_le_gaussianQ_quarter
      _ ≤ gaussianQ x := antitone_gaussianQ hx_le
  · have hsqrt_gt : 2 < Real.sqrt (Real.log δ⁻¹) := by
      dsimp only [x] at hx_gt
      linarith
    have hlog_gt : 4 < Real.log δ⁻¹ := by
      have hsq := pow_lt_pow_left₀ hsqrt_gt (by norm_num) two_ne_zero
      rw [Real.sq_sqrt hlog_pos.le] at hsq
      linarith
    have hδ_lt_exp4 : δ < Real.exp (-4) := by
      rw [Real.log_inv] at hlog_gt
      have hlogδ : Real.log δ < -4 := by linarith
      rwa [← Real.log_exp (-4), Real.log_lt_log_iff hδ_pos (Real.exp_pos (-4))] at hlogδ
    have hx_sq : x ^ 2 = (1 / 64) * Real.log δ⁻¹ := by
      dsimp only [x]
      rw [mul_pow, Real.sq_sqrt hlog_pos.le]
      ring
    have hexp_eq : Real.exp (-x ^ 2) = δ ^ (1 / 64 : ℝ) := by
      rw [hx_sq, Real.log_inv, Real.rpow_def_of_pos hδ_pos]
      congr 1
      ring
    have hδ_pow : δ ^ (63 / 64 : ℝ) < Real.exp (-3) := by
      calc δ ^ (63 / 64 : ℝ)
        _ < (Real.exp (-4)) ^ (63 / 64 : ℝ) :=
            Real.rpow_lt_rpow hδ_pos.le hδ_lt_exp4 (by norm_num)
        _ = Real.exp (-63 / 16) := by
            rw [← Real.exp_mul]
            ring_nf
        _ ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by norm_num)
    have hpi_gt_one : 1 < Real.pi := by linarith [Real.pi_gt_three]
    have hinv_pi : 1 / Real.pi < 1 := div_lt_one (zero_lt_one.trans hpi_gt_one) |>.mpr hpi_gt_one
    have hcoeff : Real.exp (-3) < (1 / 2) * Real.exp (-(1 / Real.pi)) := by
      have hexp3 : Real.exp (-3) ≤ Real.exp (-1) * Real.exp (-(1 / Real.pi)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have hhalf : Real.exp (-1) < 1 / 2 := exp_neg_one_lt_three_eighths.trans (by norm_num)
      calc Real.exp (-3)
        _ ≤ Real.exp (-1) * Real.exp (-(1 / Real.pi)) := hexp3
        _ < (1 / 2) * Real.exp (-(1 / Real.pi)) :=
            mul_lt_mul_of_pos_right hhalf (Real.exp_pos _)
    have hδ_split : δ = δ ^ (63 / 64 : ℝ) * δ ^ (1 / 64 : ℝ) := by
      rw [← Real.rpow_add hδ_pos]
      norm_num
    calc δ
      _ = δ ^ (63 / 64 : ℝ) * δ ^ (1 / 64 : ℝ) := hδ_split
      _ < ((1 / 2) * Real.exp (-(1 / Real.pi))) * δ ^ (1 / 64 : ℝ) :=
          mul_lt_mul_of_pos_right (hδ_pow.trans hcoeff) (Real.rpow_pos_of_pos hδ_pos _)
      _ = (1 / 2) * Real.exp (-(1 / Real.pi)) * Real.exp (-x ^ 2) := by
          rw [hexp_eq, mul_assoc]
      _ ≤ gaussianQ x := half_mul_exp_neg_inv_pi_mul_exp_neg_sq_le_gaussianQ x

/-- Two-sided standard Gaussian logarithmic quantile tail lower bound: there exists an explicit
constant $c_0 > 0$ such that for all $0 < \delta \le e^{-1}$,
$\mathbb{P}_{g \sim \mathcal{N}(0, 1)}\bigl(|g| \ge c_0 \sqrt{\log(1/\delta)}\bigr) > \delta$. -/
theorem gaussianReal_abs_ge_const_mul_sqrt_log_gt :
    ∃ c₀ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ Real.exp (-1) →
      δ < (gaussianReal 0 1).real {x : ℝ | c₀ * Real.sqrt (Real.log δ⁻¹) ≤ |x|} := by
  obtain ⟨c₀, hc₀, hQ⟩ := gaussianQ_const_mul_sqrt_log_gt
  refine ⟨c₀, hc₀, fun δ hδ_pos hδ_le ↦ ?_⟩
  refine (hQ δ hδ_pos hδ_le).trans_le ?_
  rw [gaussianQ_eq_measureReal_Ioi]
  exact measureReal_mono fun x (hx : c₀ * Real.sqrt (Real.log δ⁻¹) < x) ↦
    hx.le.trans (le_abs_self x)

end ProbabilityTheory
