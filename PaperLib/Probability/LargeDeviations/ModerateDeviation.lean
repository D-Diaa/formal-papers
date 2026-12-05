module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Independence.InfinitePi

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.Probability.Moments.Basic

/-!
# Cramér–Billingsley Moderate Deviations and Non-Uniform Bernoulli Information Deviations

This module establishes local cubic-remainder quadratic asymptotics of moment-generating and
cumulant-generating functions around zero, abstract moderate deviations under local quadratic CGF
asymptotics with $O(1)$ additive error, Cramér–Billingsley moderate deviations for partial sums of
centered i.i.d. real random variables with exponential moments (`Billingsley, Theorem 9.4`),
non-uniform finite-alphabet Bernoulli entropy/information-variance moderate deviations, and
`[Nontrivial]` separation and hypothesis-sharpness witnesses.

## Main declarations

- Local quadratic expansion of `mgf` and `cgf`: `ProbabilityTheory.abs_exp_sub_quadratic_le`,
  `ProbabilityTheory.integrable_exp_mul_abs_of_ae_abs_le`,
  `ProbabilityTheory.integrable_exp_mul_abs_of_abs_le`,
  `ProbabilityTheory.integrable_exp_mul_abs_of_finite`,
  `ProbabilityTheory.exists_mgf_cgf_quadratic_error`.
- Abstract CGF quadratic-error moderate deviations:
  `ProbabilityTheory.slab_lower_bound_of_cgf_quadratic_error`,
  `ProbabilityTheory.tendsto_inv_sq_mul_log_prob_ge_of_cgf_quadratic_error`,
  `ProbabilityTheory.exists_tendsto_zero_prob_ge_eq_exp_of_cgf_quadratic_error`.
- Cramér–Billingsley moderate deviations for centered i.i.d. sequences:
  `ProbabilityTheory.tendsto_inv_sq_mul_log_prob_ge_moderate`,
  `ProbabilityTheory.exists_tendsto_zero_prob_ge_eq_exp_moderate`,
  `ProbabilityTheory.tendsto_inv_sq_mul_log_prob_le_moderate`,
  `ProbabilityTheory.exists_tendsto_zero_prob_le_eq_exp_moderate`,
  `ProbabilityTheory.tendsto_inv_sq_mul_log_prob_abs_ge_moderate`,
  `ProbabilityTheory.exists_tendsto_zero_prob_abs_ge_eq_exp_moderate`.
- Non-uniform finite-alphabet Bernoulli entropy and information variance:
  `ProbabilityTheory.bernoulliAlphabetMeasure`, `ProbabilityTheory.bernoulliEntropy`,
  `ProbabilityTheory.bernoulliInfoVariance`, `ProbabilityTheory.bernoulliInfoVariance_pos_iff`,
  `ProbabilityTheory.infinitePi_bernoulliAlphabetMeasure_real_cylinder`,
  `ProbabilityTheory.log_infinitePi_bernoulliAlphabetMeasure_real_cylinder_add`,
  `ProbabilityTheory.tendsto_inv_sq_mul_log_prob_bernoulli_info_ge`,
  `ProbabilityTheory.exists_tendsto_zero_prob_bernoulli_info_ge_eq_exp`,
  `ProbabilityTheory.tendsto_inv_sq_mul_log_prob_bernoulli_info_le`,
  `ProbabilityTheory.exists_tendsto_zero_prob_bernoulli_info_le_eq_exp`,
  `ProbabilityTheory.tendsto_inv_sq_mul_log_prob_bernoulli_info_abs_ge`,
  `ProbabilityTheory.exists_tendsto_zero_prob_bernoulli_info_abs_ge_eq_exp`.
- `[Nontrivial]` separation and hypothesis-sharpness witnesses:
  `ProbabilityTheory.nonuniformBoolWeights`, `ProbabilityTheory.lilModDevScale`,
  `ProbabilityTheory.bernoulli_moderateDeviation_bool_witness`,
  `ProbabilityTheory.uniform_bool_bernoulliInfoVariance_eq_zero_and_tail_zero`,
  `ProbabilityTheory.rademacher_sqrt_n_rate_ne_neg_half_witness`,
  `ProbabilityTheory.rademacher_two_sqrt_n_tail_zero_witness`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal BigOperators ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Local quadratic expansion of MGF and CGF near zero -/

section QuadraticCGF

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- Global cubic-remainder bound for the quadratic Taylor approximation of `Real.exp`. -/
theorem abs_exp_sub_quadratic_le (u : ℝ) :
    |Real.exp u - (1 + u + u ^ 2 / 2)| ≤ |u| ^ 3 * Real.exp |u| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (u : ℂ) 3
  have hsum : (∑ m ∈ Finset.range 3, (u : ℂ) ^ m / (m.factorial : ℂ)) =
      ((1 + u + u ^ 2 / 2 : ℝ) : ℂ) := by simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h

/-- Any a.e.-measurable random variable with a.e. bounded modulus has integrable exponential
moments of all orders on a finite measure space. -/
theorem integrable_exp_mul_abs_of_ae_abs_le [IsFiniteMeasure μ] (hX : AEMeasurable X μ)
    {B : ℝ} (hB : ∀ᵐ ω ∂μ, |X ω| ≤ B) (t₀ : ℝ) :
    Integrable (fun ω ↦ Real.exp (t₀ * |X ω|)) μ := by
  refine Integrable.of_bound ((hX.norm.const_mul t₀).exp.aestronglyMeasurable)
    (Real.exp (|t₀| * |B|)) ?_
  filter_upwards [hB] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  have h1 : t₀ * |X ω| ≤ |t₀| * |X ω| :=
    (le_abs_self _).trans_eq (by rw [abs_mul, abs_abs])
  exact h1.trans ((mul_le_mul_of_nonneg_left hω (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (le_abs_self B) (abs_nonneg _)))

/-- Any a.e.-measurable bounded random variable has integrable exponential moments of all orders
on a finite measure space. -/
theorem integrable_exp_mul_abs_of_abs_le [IsFiniteMeasure μ] (hX : AEMeasurable X μ)
    {B : ℝ} (hB : ∀ ω, |X ω| ≤ B) (t₀ : ℝ) :
    Integrable (fun ω ↦ Real.exp (t₀ * |X ω|)) μ :=
  integrable_exp_mul_abs_of_ae_abs_le hX (ae_of_all _ hB) t₀

/-- Any measurable composition through a finite alphabet has integrable exponential moments of all
orders on a finite measure space. -/
theorem integrable_exp_mul_abs_of_finite {ι : Type*} [IsFiniteMeasure μ] [Finite ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {Z : Ω → ι} (hZ : AEMeasurable Z μ)
    (f : ι → ℝ) (t₀ : ℝ) :
    Integrable (fun ω ↦ Real.exp (t₀ * |f (Z ω)|)) μ := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun i : ι ↦ |f i|).bddAbove
  exact integrable_exp_mul_abs_of_abs_le ((measurable_of_finite f).comp_aemeasurable hZ)
    (fun ω ↦ hB ⟨Z ω, rfl⟩) t₀

private lemma abs_log_one_add_sub_le {r : ℝ} (hr : 0 ≤ r) :
    |Real.log (1 + r) - r| ≤ r ^ 2 := by
  have h1r : 0 < 1 + r := by linarith
  have hupper : Real.log (1 + r) ≤ r := by linarith [Real.log_le_sub_one_of_pos h1r]
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1r)
  rw [Real.log_inv] at hinv
  have hdiff : 1 - (1 + r)⁻¹ = r / (1 + r) := by field_simp [h1r.ne']; ring
  have hsub : r - r / (1 + r) = r ^ 2 / (1 + r) := by field_simp [h1r.ne']; ring
  have hle : r ^ 2 / (1 + r) ≤ r ^ 2 := div_le_self (sq_nonneg r) (by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_log_sub_log_le_two_mul {x y : ℝ} (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y) :
    |Real.log x - Real.log y| ≤ 2 * |x - y| := by
  have aux {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) : Real.log a - Real.log b ≤ 2 * |a - b| := by
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    rw [← Real.log_div ha0.ne' hb0.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    have h2 : a / b - 1 = (a - b) / b := by field_simp [hb0.ne']
    linarith [div_le_div₀ (abs_nonneg (a - b)) (le_abs_self _) (by positivity : (0 : ℝ) < 1 / 2) hb]
  exact abs_le.mpr ⟨by linarith [abs_sub_comm x y ▸ aux hy hx], aux hx hy⟩

private lemma integrable_exp_mul_of_exp_mul_abs (hX : AEMeasurable X μ) {t₀ s : ℝ} (hs : |s| ≤ t₀)
    (hint : Integrable (fun ω ↦ Real.exp (t₀ * |X ω|)) μ) :
    Integrable (fun ω ↦ Real.exp (s * X ω)) μ := by
  refine hint.mono ((hX.const_mul s).exp.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.exp_le_exp]
  exact (le_abs_self _).trans ((abs_mul s (X ω)).trans_le
    (mul_le_mul_of_nonneg_right hs (abs_nonneg _)))

private lemma integrable_pow_three_abs_mul_exp_half_of_exp_abs
    (hX : AEMeasurable X μ) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hint : Integrable (fun ω ↦ Real.exp (t₀ * |X ω|)) μ) :
    Integrable (fun ω ↦ |X ω| ^ 3 * Real.exp ((t₀ / 2) * |X ω|)) μ := by
  have hpos := integrable_exp_mul_of_exp_mul_abs hX (s := 0 + t₀)
    (by rw [zero_add, abs_of_pos ht₀]) hint
  have hneg := integrable_exp_mul_of_exp_mul_abs hX (s := 0 - t₀)
    (by rw [zero_sub, abs_neg, abs_of_pos ht₀]) hint
  simpa [zero_mul, zero_add] using integrable_pow_abs_mul_exp_add_of_integrable_exp_mul hpos hneg
    (x := t₀ / 2) (by positivity) (by rw [abs_of_pos ht₀]; linarith) 3

/-- **Local quadratic expansion of `mgf` and `cgf` around zero.**
If `X` is a.e.-measurable on a probability space with `∫ ω, X ω ∂μ = 0` and an exponential moment
`∃ t₀ > 0, Integrable (fun ω ↦ Real.exp (t₀ * |X ω|)) μ`, then in a neighborhood `[-δ, δ]` of `0`,
both `mgf X μ t` and `cgf X μ t` match their second-order Taylor polynomials up to `O(|t| ^ 3)`
and `mgf X μ t > 0`. -/
theorem exists_mgf_cgf_quadratic_error [IsProbabilityMeasure μ] (hX : AEMeasurable X μ)
    (hmean : ∫ ω, X ω ∂μ = 0)
    (hexp : ∃ t₀ > 0, Integrable (fun ω ↦ Real.exp (t₀ * |X ω|)) μ) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ t : ℝ, |t| ≤ δ →
      |mgf X μ t - (1 + (∫ ω, (X ω) ^ 2 ∂μ) * t ^ 2 / 2)| ≤ C * |t| ^ 3 ∧
      0 < mgf X μ t ∧
      |cgf X μ t - (∫ ω, (X ω) ^ 2 ∂μ) * t ^ 2 / 2| ≤ C * |t| ^ 3 := by
  obtain ⟨t₀, ht₀, hint_abs⟩ := hexp
  set σSq : ℝ := ∫ ω, (X ω) ^ 2 ∂μ
  have hσSq : 0 ≤ σSq := integral_nonneg fun _ ↦ sq_nonneg _
  have h0_mem : 0 ∈ interior (integrableExpSet X μ) :=
    mem_interior_iff_mem_nhds.mpr <| Filter.mem_of_superset (Metric.ball_mem_nhds 0 ht₀) fun s hs ↦
      integrable_exp_mul_of_exp_mul_abs hX
        (by simpa [Real.dist_eq] using (Metric.mem_ball.mp hs).le) hint_abs
  have hX1 : Integrable X μ := integrable_of_mem_interior_integrableExpSet h0_mem
  have hX2 : Integrable (fun ω ↦ (X ω) ^ 2) μ :=
    integrable_pow_of_mem_interior_integrableExpSet h0_mem 2
  have hint_cube : Integrable (fun ω ↦ |X ω| ^ 3 * Real.exp ((t₀ / 2) * |X ω|)) μ :=
    integrable_pow_three_abs_mul_exp_half_of_exp_abs hX ht₀ hint_abs
  set C₁ : ℝ := ∫ ω, |X ω| ^ 3 * Real.exp ((t₀ / 2) * |X ω|) ∂μ
  have hC₁ : 0 ≤ C₁ := integral_nonneg fun _ ↦ by positivity
  set C : ℝ := 2 * C₁ + σSq ^ 2 / 4
  have hC : 0 ≤ C := by positivity
  set δ : ℝ := min (t₀ / 2) (min 1 (1 / (2 * (C₁ + 1))))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, C, hC, fun t ht ↦ ?_⟩
  have ht_t0 : |t| ≤ t₀ / 2 := ht.trans (min_le_left _ _)
  have ht_1 : |t| ≤ 1 := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht_C1 : |t| ≤ 1 / (2 * (C₁ + 1)) :=
    ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hint_t : Integrable (fun ω ↦ Real.exp (t * X ω)) μ :=
    integrable_exp_mul_of_exp_mul_abs hX (by linarith) hint_abs
  have hq_eq : (fun ω ↦ (t * X ω) ^ 2 / 2) = fun ω ↦ (t ^ 2 / 2) * (X ω) ^ 2 := by ext ω; ring
  have hint_q : Integrable (fun ω ↦ (t * X ω) ^ 2 / 2) μ := by
    rw [hq_eq]; exact hX2.const_mul (t ^ 2 / 2)
  have hint_1x : Integrable (fun ω ↦ 1 + t * X ω) μ := (integrable_const 1).add (hX1.const_mul t)
  have hint_poly : Integrable (fun ω ↦ 1 + t * X ω + (t * X ω) ^ 2 / 2) μ := hint_1x.add hint_q
  have hint_poly_val : ∫ ω, (1 + t * X ω + (t * X ω) ^ 2 / 2) ∂μ = 1 + σSq * t ^ 2 / 2 := by
    rw [integral_add hint_1x hint_q, integral_add (integrable_const (1 : ℝ)) (hX1.const_mul t),
      integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul, hmean,
      mul_zero, add_zero, hq_eq, integral_const_mul]
    ring
  have hmgf_diff : |mgf X μ t - (1 + σSq * t ^ 2 / 2)| ≤ C₁ * |t| ^ 3 := by
    rw [mgf, ← hint_poly_val, ← integral_sub hint_t hint_poly]
    calc |∫ ω, (Real.exp (t * X ω) - (1 + t * X ω + (t * X ω) ^ 2 / 2)) ∂μ|
      _ ≤ ∫ ω, |Real.exp (t * X ω) - (1 + t * X ω + (t * X ω) ^ 2 / 2)| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, |t| ^ 3 * (|X ω| ^ 3 * Real.exp ((t₀ / 2) * |X ω|)) ∂μ := by
          refine integral_mono (hint_t.sub hint_poly).abs (hint_cube.const_mul _) fun ω ↦ ?_
          refine (abs_exp_sub_quadratic_le (t * X ω)).trans ?_
          rw [abs_mul, mul_pow, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_right ht_t0 (abs_nonneg _))) (by positivity))
            (by positivity)
      _ = C₁ * |t| ^ 3 := by rw [integral_const_mul, mul_comm]
  have hmgf_pos : 0 < mgf X μ t := mgf_pos hint_t
  have hpow3_le : |t| ^ 3 ≤ |t| := by
    calc |t| ^ 3 = |t| * |t| ^ 2 := by ring
      _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg t) ht_1) (abs_nonneg t)
      _ = |t| := mul_one _
  have hmgf_ge_half : 1 / 2 ≤ mgf X μ t := by
    have h1 : C₁ * |t| ^ 3 ≤ C₁ * |t| := mul_le_mul_of_nonneg_left hpow3_le hC₁
    have h2 : C₁ * |t| < 1 / 2 := by
      have := mul_le_mul_of_nonneg_left ht_C1 hC₁
      have hlt : C₁ / (2 * (C₁ + 1)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith [show C₁ * (1 / (2 * (C₁ + 1))) = C₁ / (2 * (C₁ + 1)) by ring]
    have hlo := (abs_sub_le_iff.mp hmgf_diff).2
    have hquad_nn : 0 ≤ σSq * t ^ 2 / 2 := by positivity
    linarith
  have hC1_le_C : C₁ ≤ C := by dsimp only [C]; nlinarith [sq_nonneg σSq]
  have hcgf_diff : |cgf X μ t - σSq * t ^ 2 / 2| ≤ C * |t| ^ 3 := by
    rw [cgf]
    set r : ℝ := σSq * t ^ 2 / 2
    have hr : 0 ≤ r := by positivity
    have h1r : 1 / 2 ≤ 1 + r := by linarith
    have htri : |Real.log (mgf X μ t) - r| ≤
        |Real.log (mgf X μ t) - Real.log (1 + r)| + |Real.log (1 + r) - r| := by
      calc |Real.log (mgf X μ t) - r|
        _ = |(Real.log (mgf X μ t) - Real.log (1 + r)) + (Real.log (1 + r) - r)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have hterm1 : |Real.log (mgf X μ t) - Real.log (1 + r)| ≤ 2 * C₁ * |t| ^ 3 := by
      calc |Real.log (mgf X μ t) - Real.log (1 + r)|
        _ ≤ 2 * |mgf X μ t - (1 + r)| := abs_log_sub_log_le_two_mul hmgf_ge_half h1r
        _ ≤ 2 * (C₁ * |t| ^ 3) := by gcongr
        _ = 2 * C₁ * |t| ^ 3 := by ring
    have ht4 : t ^ 4 = |t| ^ 3 * |t| := by
      calc t ^ 4 = (t ^ 2) ^ 2 := by ring
        _ = (|t| ^ 2) ^ 2 := by rw [sq_abs]
        _ = |t| ^ 3 * |t| := by ring
    have hterm2 : |Real.log (1 + r) - r| ≤ (σSq ^ 2 / 4) * |t| ^ 3 := by
      calc |Real.log (1 + r) - r| ≤ r ^ 2 := abs_log_one_add_sub_le hr
        _ = (σSq ^ 2 / 4) * (|t| ^ 3 * |t|) := by rw [← ht4]; dsimp only [r]; ring
        _ ≤ (σSq ^ 2 / 4) * (|t| ^ 3 * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left ht_1 (by positivity)) (by positivity)
        _ = (σSq ^ 2 / 4) * |t| ^ 3 := by ring
    calc |Real.log (mgf X μ t) - r|
      _ ≤ 2 * C₁ * |t| ^ 3 + (σSq ^ 2 / 4) * |t| ^ 3 := htri.trans (add_le_add hterm1 hterm2)
      _ = C * |t| ^ 3 := by dsimp only [C]; ring
  exact ⟨hmgf_diff.trans (mul_le_mul_of_nonneg_right hC1_le_C (by positivity)),
    hmgf_pos, hcgf_diff⟩

end QuadraticCGF

/-! ### 2. Abstract CGF and Cramér–Billingsley moderate deviations -/

section ModerateDeviationIID

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma exists_tendsto_zero_eq_exp_of_tendsto_inv_sq_mul_log {p a : ℕ → ℝ}
    (ha_top : Tendsto a atTop atTop) (hp_pos : ∀ᶠ n in atTop, 0 < p n)
    (hp_lim : Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) * Real.log (p n)) atTop (𝓝 (-(1 / 2 : ℝ)))) :
    ∃ ζ : ℕ → ℝ, Tendsto ζ atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, p n = Real.exp (-(a n) ^ 2 * (1 + ζ n) / 2) := by
  let ζ : ℕ → ℝ := fun n ↦ -2 * ((1 / (a n) ^ 2) * Real.log (p n)) - 1
  refine ⟨ζ, by simpa [ζ] using (hp_lim.const_mul (-2)).sub_const 1, ?_⟩
  filter_upwards [hp_pos, ha_top.eventually_gt_atTop 0] with n hpn han
  have hlog : -(a n) ^ 2 * (1 + ζ n) / 2 = Real.log (p n) := by
    dsimp only [ζ]; field_simp [han.ne']; ring
  rw [hlog, Real.exp_log hpn]

private lemma cgf_sum_quadratic_error [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hmean : ∫ ω, X 0 ω ∂μ = 0)
    (hexp : ∃ t₀ > 0, Integrable (fun ω ↦ Real.exp (t₀ * |X 0 ω|)) μ) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ (n : ℕ) (t : ℝ), |t| ≤ δ →
      Integrable (fun ω ↦ Real.exp (t * ∑ k ∈ Finset.range n, X k ω)) μ ∧
      |cgf (fun ω ↦ ∑ k ∈ Finset.range n, X k ω) μ t -
          (n : ℝ) * (∫ ω, (X 0 ω) ^ 2 ∂μ) * t ^ 2 / 2| ≤ C * (n : ℝ) * |t| ^ 3 := by
  obtain ⟨δ, hδ, C, hC, hquad⟩ :=
    exists_mgf_cgf_quadratic_error (hident 0).aemeasurable_fst hmean hexp
  refine ⟨δ, hδ, C, hC, fun n t ht ↦ ?_⟩
  have hmeas : ∀ k ∈ Finset.range n, AEMeasurable (X k) μ := fun k _ ↦ (hident k).aemeasurable_fst
  have hint_k : ∀ k ∈ Finset.range n, Integrable (fun ω ↦ Real.exp (t * X k ω)) μ := fun k _ ↦ by
    rw [← mgf_pos_iff, mgf_congr_of_identDistrib (X k) (X 0) (hident k) t]
    exact (hquad t ht).2.1
  refine ⟨hindep.integrable_exp_mul_sum_of_aemeasurable hmeas hint_k, ?_⟩
  have hcgf_sum : cgf (fun ω ↦ ∑ k ∈ Finset.range n, X k ω) μ t = (n : ℝ) * cgf (X 0) μ t := by
    rw [cgf, hindep.mgf_sum_of_aemeasurable hmeas,
      Finset.prod_congr rfl fun k _ ↦ mgf_congr_of_identDistrib (X k) (X 0) (hident k) t,
      Finset.prod_const, Finset.card_range, Real.log_pow, cgf]
  rw [hcgf_sum, show (n : ℝ) * cgf (X 0) μ t - (n : ℝ) * (∫ ω, (X 0 ω) ^ 2 ∂μ) * t ^ 2 / 2 =
      (n : ℝ) * (cgf (X 0) μ t - (∫ ω, (X 0 ω) ^ 2 ∂μ) * t ^ 2 / 2) by ring, abs_mul, Nat.abs_cast]
  exact (mul_le_mul_of_nonneg_left (hquad t ht).2.2 (Nat.cast_nonneg n)).trans_eq (by ring)

private lemma scaling_cube_identity {C σSq u c : ℝ} {n : ℕ}
    (hvar : 0 < σSq) (hn_pos : 0 < (n : ℝ)) (hu_pos : 0 < u) (hc0 : 0 ≤ c) :
    C * (n : ℝ) * |c * (u / Real.sqrt (σSq * (n : ℝ)))| ^ 3 =
      c ^ 3 * ((C / (σSq * Real.sqrt σSq)) * (u / Real.sqrt (n : ℝ))) * u ^ 2 := by
  have hσ_pos : 0 < Real.sqrt σSq := Real.sqrt_pos.mpr hvar
  have hn_sqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hs_pos : 0 < u / Real.sqrt (σSq * (n : ℝ)) :=
    div_pos hu_pos (Real.sqrt_pos.mpr (mul_pos hvar hn_pos))
  rw [abs_mul, abs_of_nonneg hc0, abs_of_pos hs_pos, Real.sqrt_mul hvar.le]
  calc C * (n : ℝ) * (c * (u / (Real.sqrt σSq * Real.sqrt (n : ℝ)))) ^ 3
    _ = C * c ^ 3 * u ^ 3 * (n : ℝ) /
          ((Real.sqrt σSq ^ 2 * Real.sqrt σSq) * (Real.sqrt (n : ℝ) ^ 2 * Real.sqrt (n : ℝ))) := by
        ring
    _ = C * c ^ 3 * u ^ 3 * (n : ℝ) /
          ((σSq * Real.sqrt σSq) * ((n : ℝ) * Real.sqrt (n : ℝ))) := by
        rw [Real.sq_sqrt hvar.le, Real.sq_sqrt hn_pos.le]
    _ = c ^ 3 * ((C / (σSq * Real.sqrt σSq)) * (u / Real.sqrt (n : ℝ))) * u ^ 2 := by
        field_simp [hvar.ne', hn_pos.ne', hσ_pos.ne', hn_sqrt_pos.ne']

private lemma setIntegral_exp_mul_le_exp_add_cgf [NeZero μ] {S : Ω → ℝ} {A : Set Ω}
    (hA : NullMeasurableSet A μ) {s : ℝ} (K : ℝ) {u : ℝ}
    (hs : Integrable (fun ω ↦ Real.exp (s * S ω)) μ)
    (hu : Integrable (fun ω ↦ Real.exp (u * S ω)) μ)
    (hpt : ∀ ω ∈ A, s * S ω ≤ K + u * S ω) :
    ∫ ω in A, Real.exp (s * S ω) ∂μ ≤ Real.exp (K + cgf S μ u) := by
  calc ∫ ω in A, Real.exp (s * S ω) ∂μ
    _ ≤ ∫ ω in A, Real.exp K * Real.exp (u * S ω) ∂μ :=
        setIntegral_mono_on₀ hs.integrableOn (hu.const_mul _).integrableOn hA fun ω hω ↦ by
          rw [← Real.exp_add, Real.exp_le_exp]; exact hpt ω hω
    _ ≤ Real.exp K * ∫ ω, Real.exp (u * S ω) ∂μ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hu (ae_of_all _ fun _ ↦ (Real.exp_pos _).le))
          (Real.exp_pos _).le
    _ = Real.exp (K + cgf S μ u) := by rw [← mgf, ← exp_cgf hu, ← Real.exp_add]

/-- **Quantitative tilted-slab lower bound under local quadratic CGF asymptotics**: if a sequence
`S : ℕ → Ω → ℝ` of a.e.-measurable real random variables on a probability space satisfies
`|cgf (S n) μ t - n * σSq * t ^ 2 / 2| ≤ C * n * |t| ^ 3 + C₀` for `|t| ≤ δ` (`σSq > 0`,
`δ > 0`, `C, C₀ ≥ 0`), then for any `a n → +∞` with `a n / √n → 0` and `0 < η < 1 / 4`,
`μ.real {ω | a n * √(σSq * n) ≤ S n ω}` is eventually bounded below by
`(1 / 2) * exp (-((1 / 2 + η + err n) / (1 - η) ^ 2) * (a n) ^ 2)`. -/
theorem slab_lower_bound_of_cgf_quadratic_error [IsProbabilityMeasure μ] {S : ℕ → Ω → ℝ}
    (hmeas : ∀ n, AEMeasurable (S n) μ) {σSq δ C C₀ : ℝ}
    (hvar : 0 < σSq) (hδ : 0 < δ) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀)
    (hcgf : ∀ (n : ℕ) (t : ℝ), |t| ≤ δ →
      Integrable (fun ω ↦ Real.exp (t * S n ω)) μ ∧
      |cgf (S n) μ t - (n : ℝ) * σSq * t ^ 2 / 2| ≤ C * (n : ℝ) * |t| ^ 3 + C₀)
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    let err : ℕ → ℝ := fun n ↦
      (C / (σSq * Real.sqrt σSq)) * ((a n / (1 - η)) / Real.sqrt (n : ℝ)) +
        C₀ / (a n / (1 - η)) ^ 2
    ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * Real.exp (-((1 / 2 + η + err n) / (1 - η) ^ 2) * (a n) ^ 2) ≤
        μ.real {ω | a n * Real.sqrt (σSq * (n : ℝ)) ≤ S n ω} := by
  intro err
  let b : ℕ → ℝ := fun n ↦ a n / (1 - η)
  let s : ℕ → ℝ := fun n ↦ b n / Real.sqrt (σSq * (n : ℝ))
  let err₁ : ℕ → ℝ := fun n ↦ (C / (σSq * Real.sqrt σSq)) * (b n / Real.sqrt (n : ℝ))
  have h1mη : 0 < 1 - η := by linarith
  have h1pη : 0 < 1 + η := by linarith
  have hb2_top : Tendsto (fun n : ℕ ↦ (b n) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (ha_top.atTop_div_const h1mη)
  have hb_sqrt : Tendsto (fun n : ℕ ↦ b n / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    simpa only [b, div_right_comm, zero_div] using ha_sqrt.div_const (1 - η)
  have hs_zero : Tendsto s atTop (𝓝 0) := by
    simpa only [s, Real.sqrt_mul hvar.le, ← div_div, div_right_comm, zero_div] using
      hb_sqrt.div_const (Real.sqrt σSq)
  have herr_zero : Tendsto err atTop (𝓝 0) := by
    have hc0_zero : Tendsto (fun n : ℕ ↦ C₀ / (b n) ^ 2) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hb2_top.inv_tendsto_atTop.const_mul C₀
    simpa [err, b] using (hb_sqrt.const_mul (C / (σSq * Real.sqrt σSq))).add hc0_zero
  have herr_small : ∀ᶠ n : ℕ in atTop, 9 * err n ≤ η ^ 2 / 4 :=
    ((tendsto_order.mp (by simpa using herr_zero.const_mul 9)).2 (η ^ 2 / 4)
      (by positivity)).mono fun _ ↦ le_of_lt
  have h14_ev : ∀ᶠ n : ℕ in atTop,
      Real.exp ((-(η ^ 2 / 2) + 9 * err n) * (b n) ^ 2) ≤ 1 / 4 := by
    filter_upwards [herr_small, hb2_top.eventually_ge_atTop ((4 * Real.log 4) / η ^ 2)]
      with n herrn hbn2
    have h1 := mul_le_mul_of_nonneg_right (by linarith : -(η ^ 2 / 2) + 9 * err n ≤ -(η ^ 2 / 4))
      (sq_nonneg (b n))
    have h2 := (div_le_iff₀ (show (0 : ℝ) < η ^ 2 by positivity)).mp hbn2
    exact (Real.exp_le_exp.mpr
      (by linarith : (-(η ^ 2 / 2) + 9 * err n) * (b n) ^ 2 ≤ -Real.log 4)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num)
  have hs_le : ∀ᶠ n : ℕ in atTop, |(1 + η) * s n| ≤ δ :=
    ((tendsto_order.mp (by simpa using (hs_zero.const_mul (1 + η)).abs)).2 δ hδ).mono fun _ ↦
      le_of_lt
  filter_upwards [eventually_ge_atTop 1, ha_top.eventually_gt_atTop 0, hs_le, h14_ev]
    with n hn1 han hsn_delta hexp14
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hbn_pos : 0 < b n := div_pos han h1mη
  have hsn_pos : 0 < s n := div_pos hbn_pos (Real.sqrt_pos.mpr (mul_pos hvar hn_pos))
  have h1pη_abs : |(1 + η) * s n| = (1 + η) * |s n| := by rw [abs_mul, abs_of_pos h1pη]
  have hu1_delta : |(1 - η) * s n| ≤ δ := by
    rw [abs_mul, abs_of_pos h1mη]
    exact (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans (h1pη_abs ▸ hsn_delta)
  have hs_delta : |s n| ≤ δ :=
    (le_mul_of_one_le_left (abs_nonneg _) (by linarith)).trans (h1pη_abs ▸ hsn_delta)
  have hs_id : σSq * (n : ℝ) * (s n) ^ 2 = (b n) ^ 2 := by
    dsimp only [s]; rw [div_pow, Real.sq_sqrt (mul_nonneg hvar.le hn_pos.le)]
    field_simp [(mul_pos hvar hn_pos).ne']
  have hc_id : (1 - η) * σSq * s n * (n : ℝ) = a n * Real.sqrt (σSq * (n : ℝ)) := by
    have hsq : Real.sqrt (σSq * (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hvar hn_pos)).ne'
    dsimp only [s, b]; field_simp [h1mη.ne', hsq]
    rw [Real.sq_sqrt (mul_nonneg hvar.le hn_pos.le)]
  have herr1_nn : 0 ≤ err₁ n := by dsimp only [err₁]; positivity
  have herr_nn : 0 ≤ err n := by dsimp only [err]; positivity
  have herr_id : err n * (b n) ^ 2 = err₁ n * (b n) ^ 2 + C₀ := by
    have hb2_ne : (b n) ^ 2 ≠ 0 := (sq_pos_of_pos hbn_pos).ne'
    dsimp only [err, err₁, b] at hb2_ne ⊢; rw [add_mul, div_mul_cancel₀ _ hb2_ne]
  obtain ⟨hint_s, hcgf_s⟩ := hcgf n (s n) hs_delta
  obtain ⟨hint_u1, hcgf_u1⟩ := hcgf n ((1 - η) * s n) hu1_delta
  obtain ⟨hint_u3, hcgf_u3⟩ := hcgf n ((1 + η) * s n) hsn_delta
  have hI_lower : Real.exp ((1 / 2 - err n) * (b n) ^ 2) ≤ ∫ ω, Real.exp (s n * S n ω) ∂μ := by
    have h1 := (abs_sub_le_iff.mp hcgf_s).2
    have h2 : (n : ℝ) * σSq * (s n) ^ 2 / 2 = (1 / 2 : ℝ) * (b n) ^ 2 := by
      linear_combination (1 / 2 : ℝ) * hs_id
    have h3 : C * (n : ℝ) * |s n| ^ 3 = err₁ n * (b n) ^ 2 := by
      simpa [s, err₁] using scaling_cube_identity (C := C) hvar hn_pos hbn_pos zero_le_one
    exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (exp_cgf hint_s)
  let c₁ : ℝ := (1 - η) * σSq * s n * (n : ℝ)
  let c₂ : ℝ := (1 + η) * σSq * s n * (n : ℝ)
  let A₁ : Set Ω := {ω | S n ω < c₁}
  let A₂ : Set Ω := {ω | c₁ ≤ S n ω ∧ S n ω ≤ c₂}
  let A₃ : Set Ω := {ω | c₂ < S n ω}
  have hA1_nm : NullMeasurableSet A₁ μ := (hmeas n).nullMeasurable measurableSet_Iio
  have hA2_nm : NullMeasurableSet A₂ μ := (hmeas n).nullMeasurable measurableSet_Icc
  have hA3_nm : NullMeasurableSet A₃ μ := (hmeas n).nullMeasurable measurableSet_Ioi
  have hI_A1 : ∫ ω in A₁, Real.exp (s n * S n ω) ∂μ ≤
      Real.exp (((1 - η ^ 2) / 2 + err n) * (b n) ^ 2) := by
    let u₁ : ℝ := (1 - η) * s n
    have h2 : (n : ℝ) * σSq * u₁ ^ 2 / 2 = (1 - η) ^ 2 / 2 * (b n) ^ 2 := by
      dsimp only [u₁]; linear_combination ((1 - η) ^ 2 / 2) * hs_id
    have h3 : C * (n : ℝ) * |u₁| ^ 3 ≤ err₁ n * (b n) ^ 2 := by
      rw [show C * (n : ℝ) * |u₁| ^ 3 = (1 - η) ^ 3 * (err₁ n * (b n) ^ 2) by
        have := scaling_cube_identity (C := C) hvar hn_pos hbn_pos h1mη.le
        dsimp only [u₁, s, err₁] at this ⊢; linear_combination this]
      exact mul_le_of_le_one_left (mul_nonneg herr1_nn (sq_nonneg _))
        (pow_le_one₀ h1mη.le (by linarith))
    have hcgf_hi : cgf (S n) μ u₁ ≤ ((1 - η) ^ 2 / 2 + err n) * (b n) ^ 2 := by
      linarith [(abs_sub_le_iff.mp hcgf_u1).1, show ((1 - η) ^ 2 / 2 + err n) * (b n) ^ 2 =
        (1 - η) ^ 2 / 2 * (b n) ^ 2 + err n * (b n) ^ 2 by ring]
    refine (setIntegral_exp_mul_le_exp_add_cgf hA1_nm (η * (1 - η) * (b n) ^ 2) hint_s hint_u1
      fun ω hω ↦ ?_).trans (Real.exp_le_exp.mpr (by linarith [show η * (1 - η) * (b n) ^ 2 +
        ((1 - η) ^ 2 / 2 + err n) * (b n) ^ 2 = ((1 - η ^ 2) / 2 + err n) * (b n) ^ 2 by ring]))
    have hbd := mul_le_mul_of_nonneg_left (le_of_lt hω) (by positivity : 0 ≤ η * s n)
    linarith [show (s n - u₁) * S n ω = (η * s n) * S n ω by dsimp only [u₁]; ring,
      show (η * s n) * c₁ = η * (1 - η) * (b n) ^ 2 by
        dsimp only [c₁]; linear_combination η * (1 - η) * hs_id]
  have hI_A3 : ∫ ω in A₃, Real.exp (s n * S n ω) ∂μ ≤
      Real.exp (((1 - η ^ 2) / 2 + 8 * err n) * (b n) ^ 2) := by
    let u₃ : ℝ := (1 + η) * s n
    have h2 : (n : ℝ) * σSq * u₃ ^ 2 / 2 = (1 + η) ^ 2 / 2 * (b n) ^ 2 := by
      dsimp only [u₃]; linear_combination ((1 + η) ^ 2 / 2) * hs_id
    have hpow8 : (1 + η) ^ 3 ≤ 8 :=
      (pow_le_pow_left₀ h1pη.le (by linarith : 1 + η ≤ 2) 3).trans_eq (by norm_num)
    have h3 : C * (n : ℝ) * |u₃| ^ 3 ≤ 8 * (err₁ n * (b n) ^ 2) := by
      rw [show C * (n : ℝ) * |u₃| ^ 3 = (1 + η) ^ 3 * (err₁ n * (b n) ^ 2) by
        have := scaling_cube_identity (C := C) hvar hn_pos hbn_pos h1pη.le
        dsimp only [u₃, s, err₁] at this ⊢; linear_combination this]
      exact mul_le_mul_of_nonneg_right hpow8 (mul_nonneg herr1_nn (sq_nonneg _))
    have hcgf_hi : cgf (S n) μ u₃ ≤ ((1 + η) ^ 2 / 2 + 8 * err n) * (b n) ^ 2 := by
      linarith [(abs_sub_le_iff.mp hcgf_u3).1, show ((1 + η) ^ 2 / 2 + 8 * err n) * (b n) ^ 2 =
        (1 + η) ^ 2 / 2 * (b n) ^ 2 + 8 * (err n * (b n) ^ 2) by ring]
    refine (setIntegral_exp_mul_le_exp_add_cgf hA3_nm (-(η * (1 + η) * (b n) ^ 2)) hint_s hint_u3
      fun ω hω ↦ ?_).trans (Real.exp_le_exp.mpr (by linarith [show -(η * (1 + η) * (b n) ^ 2) +
        ((1 + η) ^ 2 / 2 + 8 * err n) * (b n) ^ 2 =
        ((1 - η ^ 2) / 2 + 8 * err n) * (b n) ^ 2 by ring]))
    have hbd := mul_le_mul_of_nonneg_left (le_of_lt hω) (by positivity : 0 ≤ η * s n)
    linarith [show (u₃ - s n) * S n ω = (η * s n) * S n ω by dsimp only [u₃]; ring,
      show (η * s n) * c₂ = η * (1 + η) * (b n) ^ 2 by
        dsimp only [c₂]; linear_combination (η * (1 + η)) * hs_id]
  have hexp_bound : Real.exp (((1 - η ^ 2) / 2 + 8 * err n) * (b n) ^ 2) ≤
      (1 / 4 : ℝ) * ∫ ω, Real.exp (s n * S n ω) ∂μ := by
    rw [show ((1 - η ^ 2) / 2 + 8 * err n) * (b n) ^ 2 =
        (-(η ^ 2 / 2) + 9 * err n) * (b n) ^ 2 + (1 / 2 - err n) * (b n) ^ 2 by ring,
      Real.exp_add]
    exact mul_le_mul hexp14 hI_lower (Real.exp_pos _).le (by norm_num)
  have hA1_frac : ∫ ω in A₁, Real.exp (s n * S n ω) ∂μ ≤
      (1 / 4 : ℝ) * ∫ ω, Real.exp (s n * S n ω) ∂μ :=
    (hI_A1.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)))).trans hexp_bound
  have hA3_frac : ∫ ω in A₃, Real.exp (s n * S n ω) ∂μ ≤
      (1 / 4 : ℝ) * ∫ ω, Real.exp (s n * S n ω) ∂μ := hI_A3.trans hexp_bound
  have hc1_le_c2 : c₁ ≤ c₂ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hvar.le) hsn_pos.le)
      hn_pos.le
  have hsplit : ∫ ω, Real.exp (s n * S n ω) ∂μ =
      (∫ ω in A₁, Real.exp (s n * S n ω) ∂μ) + (∫ ω in A₂, Real.exp (s n * S n ω) ∂μ) +
        (∫ ω in A₃, Real.exp (s n * S n ω) ∂μ) := by
    have huniv : A₁ ∪ A₂ ∪ A₃ = Set.univ := by
      ext ω; simp only [A₁, A₂, A₃, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (lt_or_ge (S n ω) c₁).elim (Or.inl ∘ Or.inl) fun h ↦
        (le_or_gt (S n ω) c₂).imp (fun h' ↦ Or.inr ⟨h, h'⟩) id
    have hd12 : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1 h2.1
    have hd123 : Disjoint (A₁ ∪ A₂) A₃ := Set.disjoint_left.mpr fun _ h12 h3 ↦
      h12.elim (fun h1 ↦ not_lt_of_ge (h1.le.trans hc1_le_c2) h3) (fun h2 ↦ not_lt_of_ge h2.2 h3)
    rw [← setIntegral_univ, ← huniv,
      setIntegral_union₀ hd123.aedisjoint hA3_nm hint_s.integrableOn hint_s.integrableOn,
      setIntegral_union₀ hd12.aedisjoint hA2_nm hint_s.integrableOn hint_s.integrableOn]
  have hA2_ge : (1 / 2 : ℝ) * Real.exp ((1 / 2 - err n) * (b n) ^ 2) ≤
      ∫ ω in A₂, Real.exp (s n * S n ω) ∂μ :=
    (mul_le_mul_of_nonneg_left hI_lower (by norm_num)).trans (by linarith)
  have hA2_le : ∫ ω in A₂, Real.exp (s n * S n ω) ∂μ ≤
      Real.exp ((1 + η) * (b n) ^ 2) * μ.real A₂ := by
    calc ∫ ω in A₂, Real.exp (s n * S n ω) ∂μ
      _ ≤ ∫ _ in A₂, Real.exp ((1 + η) * (b n) ^ 2) ∂μ :=
          setIntegral_mono_on₀ hint_s.integrableOn
            (integrableOn_const (hs := measure_ne_top μ A₂)) hA2_nm fun ω hω ↦
            Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hω.2 hsn_pos.le).trans_eq
              (by dsimp only [c₂]; linear_combination (1 + η) * hs_id))
      _ = Real.exp ((1 + η) * (b n) ^ 2) * μ.real A₂ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hA2_prob : (1 / 2 : ℝ) * Real.exp (-((1 / 2 + η + err n) / (1 - η) ^ 2) * (a n) ^ 2) ≤
      μ.real A₂ := by
    have hdiv : ((1 / 2 : ℝ) * Real.exp ((1 / 2 - err n) * (b n) ^ 2)) /
        Real.exp ((1 + η) * (b n) ^ 2) ≤ μ.real A₂ :=
      (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
    refine le_of_eq_of_le ?_ hdiv
    rw [mul_div_assoc, ← Real.exp_sub]; congr 2; dsimp only [b]; field_simp [h1mη.ne']; ring
  exact hA2_prob.trans (measureReal_mono fun ω hω ↦ hc_id ▸ hω.1)

/-- **Logarithmic moderate deviation theorem under local quadratic CGF asymptotics**: if a
sequence `S` of a.e.-measurable real random variables on a probability space satisfies
`|cgf (S n) μ t - n * σSq * t ^ 2 / 2| ≤ C * n * |t| ^ 3 + C₀` on `[-δ, δ]` (`σSq > 0`, `δ > 0`,
`C, C₀ ≥ 0`), then for any sequence `a n → +∞` with `a n / √n → 0`, the upper-tail probability is
eventually strictly positive and `(1 / (a n) ^ 2) * log μ.real {S n ≥ a n * √(σSq * n)} → -1/2`. -/
theorem tendsto_inv_sq_mul_log_prob_ge_of_cgf_quadratic_error [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hmeas : ∀ n, AEMeasurable (S n) μ) {σSq δ C C₀ : ℝ}
    (hvar : 0 < σSq) (hδ : 0 < δ) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀)
    (hcgf : ∀ (n : ℕ) (t : ℝ), |t| ≤ δ →
      Integrable (fun ω ↦ Real.exp (t * S n ω)) μ ∧
      |cgf (S n) μ t - (n : ℝ) * σSq * t ^ 2 / 2| ≤ C * (n : ℝ) * |t| ^ 3 + C₀)
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    (∀ᶠ n : ℕ in atTop,
      0 < μ.real {ω | a n * Real.sqrt (σSq * (n : ℝ)) ≤ S n ω}) ∧
    Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) *
      Real.log (μ.real {ω | a n * Real.sqrt (σSq * (n : ℝ)) ≤ S n ω}))
      atTop (𝓝 (-(1 / 2 : ℝ))) := by
  let p : ℕ → ℝ := fun n ↦ μ.real {ω | a n * Real.sqrt (σSq * (n : ℝ)) ≤ S n ω}
  have hp_pos : ∀ᶠ n : ℕ in atTop, 0 < p n :=
    (slab_lower_bound_of_cgf_quadratic_error hmeas hvar hδ hC hC₀ hcgf ha_top ha_sqrt
      (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1 / 4)).mono fun _ hn ↦
      lt_of_lt_of_le (by positivity) hn
  refine ⟨hp_pos, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hη_cont : ContinuousAt (fun η : ℝ ↦ (1 / 2 + η) / (1 - η) ^ 2) 0 :=
    (continuousAt_const.add continuousAt_id).div
      ((continuousAt_const.sub continuousAt_id).pow 2) (by norm_num)
  obtain ⟨r, hr, hr_spec⟩ := Metric.eventually_nhds_iff.mp
    ((tendsto_order.mp hη_cont).2 (1 / 2 + ε / 2) (by norm_num; linarith))
  let η : ℝ := min (1 / 8) (r / 2)
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hη_val : (1 / 2 + η) / (1 - η) ^ 2 < 1 / 2 + ε / 2 :=
    hr_spec (by rw [Real.dist_eq, sub_zero, abs_of_pos hη0]
                exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr))
  have h1mη_pos : 0 < 1 - η := by linarith
  have ha2 : Tendsto (fun n : ℕ ↦ (a n) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp ha_top
  have hc0_a2 : Tendsto (fun n : ℕ ↦ C₀ / (a n) ^ 2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ha2.inv_tendsto_atTop.const_mul C₀
  let err_u : ℕ → ℝ := fun n ↦
    (C / (σSq * Real.sqrt σSq)) * (a n / Real.sqrt (n : ℝ)) + C₀ / (a n) ^ 2
  let err_l : ℕ → ℝ := fun n ↦
    (C / (σSq * Real.sqrt σSq)) * ((a n / (1 - η)) / Real.sqrt (n : ℝ)) +
      C₀ / (a n / (1 - η)) ^ 2
  have herr_u_zero : Tendsto err_u atTop (𝓝 0) := by
    simpa [err_u] using (ha_sqrt.const_mul (C / (σSq * Real.sqrt σSq))).add hc0_a2
  have herr_l_zero : Tendsto err_l atTop (𝓝 0) := by
    have heq : err_l = fun n ↦
        (1 - η)⁻¹ * ((C / (σSq * Real.sqrt σSq)) * (a n / Real.sqrt (n : ℝ))) +
          (1 - η) ^ 2 * (C₀ / (a n) ^ 2) := by ext n; dsimp only [err_l]; field_simp [h1mη_pos.ne']
    rw [heq]; simpa using ((ha_sqrt.const_mul (C / (σSq * Real.sqrt σSq))).const_mul (1 - η)⁻¹).add
      (hc0_a2.const_mul ((1 - η) ^ 2))
  have ht_zero : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (σSq * (n : ℝ))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_mul hvar.le, ← div_div, div_right_comm, zero_div] using
      ha_sqrt.div_const (Real.sqrt σSq)
  have hlog2_zero : Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) * Real.log (1 / 2)) atTop (𝓝 0) := by
    simpa [one_div] using ha2.inv_tendsto_atTop.mul_const (Real.log (1 / 2))
  have ht_delta : ∀ᶠ n : ℕ in atTop, |a n / Real.sqrt (σSq * (n : ℝ))| ≤ δ :=
    ((tendsto_order.mp (by simpa using ht_zero.abs)).2 δ hδ).mono fun _ ↦ le_of_lt
  filter_upwards [hp_pos, eventually_ge_atTop 1, ha_top.eventually_gt_atTop 0, ht_delta,
    Metric.tendsto_nhds.mp herr_u_zero ε hε,
    Metric.tendsto_nhds.mp herr_l_zero (ε / 4 * (1 - η) ^ 2) (by positivity),
    Metric.tendsto_nhds.mp hlog2_zero (ε / 4) (by positivity),
    slab_lower_bound_of_cgf_quadratic_error hmeas hvar hδ hC hC₀ hcgf ha_top ha_sqrt hη0 hη1]
    with n hpn hn1 han htn_delta herru herrl hlog2 hslab
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have ha2_pos : 0 < (a n) ^ 2 := sq_pos_of_pos han
  have hupper : (1 / (a n) ^ 2) * Real.log (p n) < -(1 / 2 : ℝ) + ε := by
    let tn : ℝ := a n / Real.sqrt (σSq * (n : ℝ))
    let err₁ : ℝ := (C / (σSq * Real.sqrt σSq)) * (a n / Real.sqrt (n : ℝ))
    have htn_pos : 0 < tn := div_pos han (Real.sqrt_pos.mpr (mul_pos hvar hn_pos))
    obtain ⟨hint_tn, hcgf_tn⟩ := hcgf n tn htn_delta
    have hchern := measure_ge_le_exp_cgf (a n * Real.sqrt (σSq * (n : ℝ))) htn_pos.le hint_tn
    have htn_lin : tn * (a n * Real.sqrt (σSq * (n : ℝ))) = (a n) ^ 2 := by
      dsimp only [tn]; field_simp [(Real.sqrt_pos.mpr (mul_pos hvar hn_pos)).ne']
    have htn_quad : (n : ℝ) * σSq * tn ^ 2 / 2 = (a n) ^ 2 / 2 := by
      dsimp only [tn]; rw [div_pow, Real.sq_sqrt (mul_nonneg hvar.le hn_pos.le)]
      field_simp [(mul_pos hvar hn_pos).ne']
    have htn_cub : C * (n : ℝ) * |tn| ^ 3 = err₁ * (a n) ^ 2 := by
      simpa [tn, err₁] using scaling_cube_identity (C := C) hvar hn_pos han zero_le_one
    have herr_u_id : err_u n * (a n) ^ 2 = err₁ * (a n) ^ 2 + C₀ := by
      dsimp only [err_u, err₁]; rw [add_mul, div_mul_cancel₀ _ ha2_pos.ne']
    have hcgf_hi : -tn * (a n * Real.sqrt (σSq * (n : ℝ))) + cgf (S n) μ tn ≤
        (-(1 / 2 : ℝ) + err_u n) * (a n) ^ 2 := by
      linarith [(abs_sub_le_iff.mp hcgf_tn).1,
        show (-(1 / 2 : ℝ) + err_u n) * (a n) ^ 2 = -(a n) ^ 2 / 2 + err_u n * (a n) ^ 2 by ring]
    have hlog_p : Real.log (p n) ≤ (-(1 / 2 : ℝ) + err_u n) * (a n) ^ 2 :=
      (Real.log_le_log hpn (hchern.trans (Real.exp_le_exp.mpr hcgf_hi))).trans_eq (Real.log_exp _)
    have hdiv_p : (1 / (a n) ^ 2) * Real.log (p n) ≤ -(1 / 2 : ℝ) + err_u n :=
      (mul_le_mul_of_nonneg_left hlog_p (by positivity)).trans_eq (by field_simp [ha2_pos.ne'])
    rw [Real.dist_eq, sub_zero] at herru
    linarith [(abs_lt.mp herru).2]
  have hlower : -(1 / 2 : ℝ) - ε < (1 / (a n) ^ 2) * Real.log (p n) := by
    have hlog_p : Real.log (1 / 2) - ((1 / 2 + η + err_l n) / (1 - η) ^ 2) * (a n) ^ 2 ≤
        Real.log (p n) := by
      have h1 := Real.log_le_log (by positivity) hslab
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
      linarith
    have hdiv_p : (1 / (a n) ^ 2) * Real.log (1 / 2) - (1 / 2 + η + err_l n) / (1 - η) ^ 2 ≤
        (1 / (a n) ^ 2) * Real.log (p n) :=
      (mul_le_mul_of_nonneg_left hlog_p (by positivity)).trans'
        (le_of_eq (by field_simp [ha2_pos.ne']))
    rw [Real.dist_eq, sub_zero] at herrl hlog2
    have herrl_bd : err_l n / (1 - η) ^ 2 < ε / 4 :=
      (div_lt_iff₀ (sq_pos_of_pos h1mη_pos)).mpr (abs_lt.mp herrl).2
    linarith [(abs_lt.mp hlog2).1, show (1 / 2 + η + err_l n) / (1 - η) ^ 2 =
      (1 / 2 + η) / (1 - η) ^ 2 + err_l n / (1 - η) ^ 2 by ring]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Multiplicative moderate deviation theorem under local quadratic CGF asymptotics**: if a
sequence `S` of a.e.-measurable real random variables on a probability space satisfies
`|cgf (S n) μ t - n * σSq * t ^ 2 / 2| ≤ C * n * |t| ^ 3 + C₀` on `[-δ, δ]` (`σSq > 0`, `δ > 0`,
`C, C₀ ≥ 0`), then for any sequence `a n → +∞` with `a n / √n → 0`, there exists `ζ n → 0` such
that eventually `μ.real {ω | a n * √(σSq * n) ≤ S n ω} = exp (-(a n) ^ 2 * (1 + ζ n) / 2)`. -/
theorem exists_tendsto_zero_prob_ge_eq_exp_of_cgf_quadratic_error [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hmeas : ∀ n, AEMeasurable (S n) μ) {σSq δ C C₀ : ℝ}
    (hvar : 0 < σSq) (hδ : 0 < δ) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀)
    (hcgf : ∀ (n : ℕ) (t : ℝ), |t| ≤ δ →
      Integrable (fun ω ↦ Real.exp (t * S n ω)) μ ∧
      |cgf (S n) μ t - (n : ℝ) * σSq * t ^ 2 / 2| ≤ C * (n : ℝ) * |t| ^ 3 + C₀)
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    ∃ ζ : ℕ → ℝ, Tendsto ζ atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,
        μ.real {ω | a n * Real.sqrt (σSq * (n : ℝ)) ≤ S n ω} =
          Real.exp (-(a n) ^ 2 * (1 + ζ n) / 2) :=
  let ⟨hp_pos, hp_lim⟩ := tendsto_inv_sq_mul_log_prob_ge_of_cgf_quadratic_error
    hmeas hvar hδ hC hC₀ hcgf ha_top ha_sqrt
  exists_tendsto_zero_eq_exp_of_tendsto_inv_sq_mul_log ha_top hp_pos hp_lim

/-- **Logarithmic Cramér–Billingsley moderate deviation theorem** for partial sums of centered
i.i.d. real random variables with exponential moments and positive variance: for any sequence
`a n → +∞` with `a n / √n → 0`, the tail probability is eventually strictly positive and
`(1 / (a n) ^ 2) * log P(S_n ≥ a_n √(σ² n)) → -1/2`. -/
theorem tendsto_inv_sq_mul_log_prob_ge_moderate [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hmean : ∫ ω, X 0 ω ∂μ = 0) (hvar : 0 < ∫ ω, (X 0 ω) ^ 2 ∂μ)
    (hexp : ∃ t₀ > 0, Integrable (fun ω ↦ Real.exp (t₀ * |X 0 ω|)) μ)
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    (∀ᶠ n : ℕ in atTop,
      0 < μ.real {ω | a n * Real.sqrt ((∫ ω', (X 0 ω') ^ 2 ∂μ) * (n : ℝ)) ≤
        ∑ k ∈ Finset.range n, X k ω}) ∧
    Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) *
      Real.log (μ.real {ω | a n * Real.sqrt ((∫ ω', (X 0 ω') ^ 2 ∂μ) * (n : ℝ)) ≤
        ∑ k ∈ Finset.range n, X k ω})) atTop (𝓝 (-(1 / 2 : ℝ))) := by
  obtain ⟨δ, hδ, C, hC, hsum⟩ := cgf_sum_quadratic_error hindep hident hmean hexp
  exact tendsto_inv_sq_mul_log_prob_ge_of_cgf_quadratic_error
    (fun n ↦ Finset.aemeasurable_fun_sum _ fun k _ ↦ (hident k).aemeasurable_fst)
    hvar hδ hC le_rfl (fun n t ht ↦ by simpa only [add_zero] using hsum n t ht) ha_top ha_sqrt

/-- **Cramér–Billingsley moderate deviation theorem (multiplicative form)**: under centered
i.i.d. assumptions with positive variance and an exponential moment, for `a n → +∞` with
`a n / √n → 0`, there exists `ζ n → 0` such that eventually
`μ.real {ω | a n * √(σ² n) ≤ ∑ k ∈ range n, X k ω} = exp (-(a n)^2 * (1 + ζ n) / 2)`. -/
theorem exists_tendsto_zero_prob_ge_eq_exp_moderate [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hmean : ∫ ω, X 0 ω ∂μ = 0) (hvar : 0 < ∫ ω, (X 0 ω) ^ 2 ∂μ)
    (hexp : ∃ t₀ > 0, Integrable (fun ω ↦ Real.exp (t₀ * |X 0 ω|)) μ)
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    ∃ ζ : ℕ → ℝ, Tendsto ζ atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,
        μ.real {ω | a n * Real.sqrt ((∫ ω', (X 0 ω') ^ 2 ∂μ) * (n : ℝ)) ≤
          ∑ k ∈ Finset.range n, X k ω} =
          Real.exp (-(a n) ^ 2 * (1 + ζ n) / 2) :=
  let ⟨hp_pos, hp_lim⟩ :=
    tendsto_inv_sq_mul_log_prob_ge_moderate hindep hident hmean hvar hexp ha_top ha_sqrt
  exists_tendsto_zero_eq_exp_of_tendsto_inv_sq_mul_log ha_top hp_pos hp_lim

/-- **Lower-tail logarithmic Cramér–Billingsley moderate deviation theorem**, obtained by
applying the upper-tail theorem to `-X`. -/
theorem tendsto_inv_sq_mul_log_prob_le_moderate [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hmean : ∫ ω, X 0 ω ∂μ = 0) (hvar : 0 < ∫ ω, (X 0 ω) ^ 2 ∂μ)
    (hexp : ∃ t₀ > 0, Integrable (fun ω ↦ Real.exp (t₀ * |X 0 ω|)) μ)
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    (∀ᶠ n : ℕ in atTop,
      0 < μ.real {ω | ∑ k ∈ Finset.range n, X k ω ≤
        -a n * Real.sqrt ((∫ ω', (X 0 ω') ^ 2 ∂μ) * (n : ℝ))}) ∧
    Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) *
      Real.log (μ.real {ω | ∑ k ∈ Finset.range n, X k ω ≤
        -a n * Real.sqrt ((∫ ω', (X 0 ω') ^ 2 ∂μ) * (n : ℝ))})) atTop (𝓝 (-(1 / 2 : ℝ))) := by
  let Y : ℕ → Ω → ℝ := fun n ω ↦ -X n ω
  have hindepY : iIndepFun Y μ := hindep.comp (fun _ ↦ (- ·)) (fun _ ↦ measurable_neg)
  have hidentY : ∀ n, IdentDistrib (Y n) (Y 0) μ μ := fun n ↦ (hident n).comp measurable_neg
  have hmeanY : ∫ ω, Y 0 ω ∂μ = 0 := by simp [Y, integral_neg, hmean]
  have hvarY : ∫ ω, (Y 0 ω) ^ 2 ∂μ = ∫ ω, (X 0 ω) ^ 2 ∂μ := by simp [Y]
  have hexpY : ∃ t₀ > 0, Integrable (fun ω ↦ Real.exp (t₀ * |Y 0 ω|)) μ := by
    simpa [Y, abs_neg] using hexp
  have hset (n : ℕ) :
      {ω | a n * Real.sqrt ((∫ ω', (Y 0 ω') ^ 2 ∂μ) * (n : ℝ)) ≤ ∑ k ∈ Finset.range n, Y k ω} =
        {ω | ∑ k ∈ Finset.range n, X k ω ≤
          -a n * Real.sqrt ((∫ ω', (X 0 ω') ^ 2 ∂μ) * (n : ℝ))} := by
    ext ω; simp only [Set.mem_ofPred_eq, Y, Finset.sum_neg_distrib, hvarY, neg_mul]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hres := tendsto_inv_sq_mul_log_prob_ge_moderate hindepY hidentY hmeanY
    (hvarY ▸ hvar) hexpY ha_top ha_sqrt
  simpa only [hset] using hres

/-- **Lower-tail multiplicative Cramér–Billingsley moderate deviation theorem**. -/
theorem exists_tendsto_zero_prob_le_eq_exp_moderate [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hmean : ∫ ω, X 0 ω ∂μ = 0) (hvar : 0 < ∫ ω, (X 0 ω) ^ 2 ∂μ)
    (hexp : ∃ t₀ > 0, Integrable (fun ω ↦ Real.exp (t₀ * |X 0 ω|)) μ)
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    ∃ ζ : ℕ → ℝ, Tendsto ζ atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,
        μ.real {ω | ∑ k ∈ Finset.range n, X k ω ≤
          -a n * Real.sqrt ((∫ ω', (X 0 ω') ^ 2 ∂μ) * (n : ℝ))} =
          Real.exp (-(a n) ^ 2 * (1 + ζ n) / 2) :=
  let ⟨hp_pos, hp_lim⟩ :=
    tendsto_inv_sq_mul_log_prob_le_moderate hindep hident hmean hvar hexp ha_top ha_sqrt
  exists_tendsto_zero_eq_exp_of_tendsto_inv_sq_mul_log ha_top hp_pos hp_lim

private lemma tendsto_inv_sq_mul_log_union_of_sides {p₁ p₂ p_tot a : ℕ → ℝ}
    (ha_top : Tendsto a atTop atTop)
    (hlo : ∀ n, p₁ n ≤ p_tot n) (hhi : ∀ n, p_tot n ≤ p₁ n + p₂ n)
    (hp1_pos : ∀ᶠ n in atTop, 0 < p₁ n) (hp2_pos : ∀ᶠ n in atTop, 0 < p₂ n)
    (hp1_lim : Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) * Real.log (p₁ n)) atTop (𝓝 (-(1 / 2 : ℝ))))
    (hp2_lim : Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) * Real.log (p₂ n)) atTop (𝓝 (-(1 / 2 : ℝ)))) :
    (∀ᶠ n : ℕ in atTop, 0 < p_tot n) ∧
    Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) * Real.log (p_tot n)) atTop (𝓝 (-(1 / 2 : ℝ))) := by
  have hpt_pos : ∀ᶠ n : ℕ in atTop, 0 < p_tot n := by
    filter_upwards [hp1_pos] with n hn using lt_of_lt_of_le hn (hlo n)
  refine ⟨hpt_pos, ?_⟩
  have hlog2_zero : Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) * Real.log 2) atTop (𝓝 0) := by
    have ha2 : Tendsto (fun n : ℕ ↦ (a n) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp ha_top
    simpa [one_div] using ha2.inv_tendsto_atTop.mul_const (Real.log 2)
  have hmax_lim : Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) * Real.log 2 +
      max ((1 / (a n) ^ 2) * Real.log (p₁ n)) ((1 / (a n) ^ 2) * Real.log (p₂ n)))
      atTop (𝓝 (-(1 / 2 : ℝ))) := by
    simpa using hlog2_zero.add (hp1_lim.max hp2_lim)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hp1_lim hmax_lim ?_ ?_
  · filter_upwards [hp1_pos] with n hn
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hn (hlo n)) (by positivity)
  · filter_upwards [hpt_pos, hp1_pos, hp2_pos] with n hnt hn1 hn2
    have hsum_le : p_tot n ≤ 2 * max (p₁ n) (p₂ n) :=
      (hhi n).trans (two_mul (max (p₁ n) (p₂ n)) ▸ add_le_add (le_max_left _ _) (le_max_right _ _))
    have hlog_le : Real.log (p_tot n) ≤ Real.log 2 + max (Real.log (p₁ n)) (Real.log (p₂ n)) := by
      have h1 := Real.log_le_log hnt hsum_le
      rw [Real.log_mul (by norm_num) (lt_of_lt_of_le hn1 (le_max_left _ _)).ne'] at h1
      rcases le_total (p₁ n) (p₂ n) with h12 | h21
      · rw [max_eq_right h12] at h1; rwa [max_eq_right (Real.log_le_log hn1 h12)]
      · rw [max_eq_left h21] at h1; rwa [max_eq_left (Real.log_le_log hn2 h21)]
    have hmul : (1 / (a n) ^ 2) * Real.log (p_tot n) ≤
        (1 / (a n) ^ 2) * (Real.log 2 + max (Real.log (p₁ n)) (Real.log (p₂ n))) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    rwa [mul_add, mul_max_of_nonneg _ _ (by positivity)] at hmul

/-- **Two-sided logarithmic Cramér–Billingsley moderate deviation theorem**. -/
theorem tendsto_inv_sq_mul_log_prob_abs_ge_moderate [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hmean : ∫ ω, X 0 ω ∂μ = 0) (hvar : 0 < ∫ ω, (X 0 ω) ^ 2 ∂μ)
    (hexp : ∃ t₀ > 0, Integrable (fun ω ↦ Real.exp (t₀ * |X 0 ω|)) μ)
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    (∀ᶠ n : ℕ in atTop,
      0 < μ.real {ω | a n * Real.sqrt ((∫ ω', (X 0 ω') ^ 2 ∂μ) * (n : ℝ)) ≤
        |∑ k ∈ Finset.range n, X k ω|}) ∧
    Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) *
      Real.log (μ.real {ω | a n * Real.sqrt ((∫ ω', (X 0 ω') ^ 2 ∂μ) * (n : ℝ)) ≤
        |∑ k ∈ Finset.range n, X k ω|})) atTop (𝓝 (-(1 / 2 : ℝ))) := by
  obtain ⟨hp1_pos, hp1_lim⟩ :=
    tendsto_inv_sq_mul_log_prob_ge_moderate hindep hident hmean hvar hexp ha_top ha_sqrt
  obtain ⟨hp2_pos, hp2_lim⟩ :=
    tendsto_inv_sq_mul_log_prob_le_moderate hindep hident hmean hvar hexp ha_top ha_sqrt
  refine tendsto_inv_sq_mul_log_union_of_sides ha_top (fun n ↦ ?_) (fun n ↦ ?_)
    hp1_pos hp2_pos hp1_lim hp2_lim
  · exact measureReal_mono fun ω (hω : _ ≤ ∑ k ∈ Finset.range n, X k ω) ↦
      hω.trans (le_abs_self _)
  · let U :=
      {ω | a n * Real.sqrt ((∫ ω', (X 0 ω') ^ 2 ∂μ) * (n : ℝ)) ≤ ∑ k ∈ Finset.range n, X k ω} ∪
      {ω | ∑ k ∈ Finset.range n, X k ω ≤ -a n * Real.sqrt ((∫ ω', (X 0 ω') ^ 2 ∂μ) * (n : ℝ))}
    have hsub : {ω | a n * Real.sqrt ((∫ ω', (X 0 ω') ^ 2 ∂μ) * (n : ℝ)) ≤
        |∑ k ∈ Finset.range n, X k ω|} ⊆ U := fun ω hω ↦ by
      simp only [U, Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      exact (le_abs.mp hω).imp id fun h ↦ by linarith
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- **Two-sided multiplicative Cramér–Billingsley moderate deviation theorem**. -/
theorem exists_tendsto_zero_prob_abs_ge_eq_exp_moderate [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hmean : ∫ ω, X 0 ω ∂μ = 0) (hvar : 0 < ∫ ω, (X 0 ω) ^ 2 ∂μ)
    (hexp : ∃ t₀ > 0, Integrable (fun ω ↦ Real.exp (t₀ * |X 0 ω|)) μ)
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    ∃ ζ : ℕ → ℝ, Tendsto ζ atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,
        μ.real {ω | a n * Real.sqrt ((∫ ω', (X 0 ω') ^ 2 ∂μ) * (n : ℝ)) ≤
          |∑ k ∈ Finset.range n, X k ω|} =
          Real.exp (-(a n) ^ 2 * (1 + ζ n) / 2) :=
  let ⟨hp_pos, hp_lim⟩ :=
    tendsto_inv_sq_mul_log_prob_abs_ge_moderate hindep hident hmean hvar hexp ha_top ha_sqrt
  exists_tendsto_zero_eq_exp_of_tendsto_inv_sq_mul_log ha_top hp_pos hp_lim

end ModerateDeviationIID

/-! ### 3. Non-uniform Bernoulli entropy and information-deviation specialization -/

section BernoulliInfo

/-- Discrete measure on `ι` weighted by `ENNReal.ofReal (p i)` at each atom `i`. -/
def bernoulliAlphabetMeasure {ι : Type*} [MeasurableSpace ι] (p : ι → ℝ) : Measure ι :=
  Measure.sum fun i : ι ↦ ENNReal.ofReal (p i) • Measure.dirac i

/-- Definitional expansion of `bernoulliAlphabetMeasure`. -/
theorem bernoulliAlphabetMeasure_def {ι : Type*} [MeasurableSpace ι] (p : ι → ℝ) :
    bernoulliAlphabetMeasure p = Measure.sum fun i : ι ↦ ENNReal.ofReal (p i) • Measure.dirac i :=
  rfl

/-- Shannon entropy `-∑ i, p i * log (p i)` of finite-alphabet weights `p : ι → ℝ`. -/
def bernoulliEntropy {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  -∑ i : ι, p i * Real.log (p i)

/-- Definitional expansion of `bernoulliEntropy`. -/
theorem bernoulliEntropy_def {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    bernoulliEntropy p = -∑ i : ι, p i * Real.log (p i) := rfl

/-- Information variance `∑ i, p i * (log (p i)) ^ 2 - (bernoulliEntropy p) ^ 2`. -/
def bernoulliInfoVariance {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  ∑ i : ι, p i * (Real.log (p i)) ^ 2 - (bernoulliEntropy p) ^ 2

/-- Definitional expansion of `bernoulliInfoVariance`. -/
theorem bernoulliInfoVariance_def {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    bernoulliInfoVariance p = ∑ i : ι, p i * (Real.log (p i)) ^ 2 - (bernoulliEntropy p) ^ 2 :=
  rfl

/-- Singleton mass of `bernoulliAlphabetMeasure p`. -/
@[simp, grind =]
theorem bernoulliAlphabetMeasure_singleton {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (p : ι → ℝ) (i : ι) :
    bernoulliAlphabetMeasure p {i} = ENNReal.ofReal (p i) := by
  classical
  rw [bernoulliAlphabetMeasure_def, Measure.sum_apply _ (measurableSet_singleton i)]
  have hterm : ∀ j : ι, (ENNReal.ofReal (p j) • Measure.dirac j) {i} =
      if j = i then ENNReal.ofReal (p i) else 0 := fun j ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton i)]
    by_cases hji : j = i <;> simp [hji]
  simp_rw [hterm, tsum_ite_eq]

/-- Real singleton mass of `bernoulliAlphabetMeasure p` for nonnegative weights. -/
@[simp]
theorem bernoulliAlphabetMeasure_real_singleton {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {p : ι → ℝ} {i : ι} (hp : 0 ≤ p i) :
    (bernoulliAlphabetMeasure p).real {i} = p i := by
  rw [measureReal_def, bernoulliAlphabetMeasure_singleton, ENNReal.toReal_ofReal hp]

/-- Probability measure instance constructor for `bernoulliAlphabetMeasure p`. -/
theorem isProbabilityMeasure_bernoulliAlphabetMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    IsProbabilityMeasure (bernoulliAlphabetMeasure p) := by
  rw [bernoulliAlphabetMeasure_def]
  exact (hp1 ▸ hasSum_fintype p).isProbabilityMeasure_sum_dirac hp0

/-- Expectation under `bernoulliAlphabetMeasure p` is the weighted sum `∑ i, p i * f i`. -/
theorem integral_bernoulliAlphabetMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (_hp1 : ∑ i, p i = 1)
    (f : ι → ℝ) :
    ∫ i, f i ∂bernoulliAlphabetMeasure p = ∑ i, p i * f i := by
  rw [bernoulliAlphabetMeasure_def, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top),
    tsum_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [ENNReal.toReal_ofReal (hp0 i), smul_eq_mul]

/-- Centered-square form of `bernoulliInfoVariance`. -/
theorem bernoulliInfoVariance_eq_sum_sub_sq {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp1 : ∑ i, p i = 1) :
    bernoulliInfoVariance p = ∑ i : ι, p i * (-Real.log (p i) - bernoulliEntropy p) ^ 2 := by
  rw [bernoulliInfoVariance_def, bernoulliEntropy_def]
  have hexpand : ∀ i : ι, p i * (-Real.log (p i) - (-∑ j : ι, p j * Real.log (p j))) ^ 2 =
      p i * (Real.log (p i)) ^ 2 +
        2 * (-∑ j : ι, p j * Real.log (p j)) * (p i * Real.log (p i)) +
        (-∑ j : ι, p j * Real.log (p j)) ^ 2 * p i := fun _ ↦ by ring
  simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum, hp1, mul_one]
  ring

/-- Nonnegativity of `bernoulliInfoVariance` for any probability weights. -/
theorem bernoulliInfoVariance_nonneg {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) : 0 ≤ bernoulliInfoVariance p := by
  rw [bernoulliInfoVariance_eq_sum_sub_sq hp1]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp0 i) (sq_nonneg _)

/-- `bernoulliInfoVariance p` equals the `ProbabilityTheory.variance` of `-log ∘ p` under
`bernoulliAlphabetMeasure p`. -/
theorem variance_neg_log_bernoulliAlphabetMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    Var[fun i ↦ -Real.log (p i); bernoulliAlphabetMeasure p] = bernoulliInfoVariance p := by
  rw [variance_eq_integral (measurable_of_finite _).aemeasurable,
    integral_bernoulliAlphabetMeasure hp0 hp1, integral_bernoulliAlphabetMeasure hp0 hp1]
  have hmean : ∑ i : ι, p i * -Real.log (p i) = bernoulliEntropy p := by
    rw [bernoulliEntropy_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmean, bernoulliInfoVariance_eq_sum_sub_sq hp1]

/-- Sharp non-uniformity equivalence for nonnegative probability weights:
`0 < bernoulliInfoVariance p` iff two positively weighted symbols have unequal probabilities. -/
theorem bernoulliInfoVariance_pos_iff_of_nonneg {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    0 < bernoulliInfoVariance p ↔ ∃ i j : ι, 0 < p i ∧ 0 < p j ∧ p i ≠ p j := by
  rw [bernoulliInfoVariance_eq_sum_sub_sq hp1]
  refine ⟨fun hpos ↦ ?_, fun ⟨i, j, hi, hj, hij⟩ ↦ ?_⟩
  · by_contra hno; push Not at hno
    have ⟨i₀, hi₀⟩ : ∃ i₀ : ι, 0 < p i₀ := by
      by_contra hall; push Not at hall
      linarith [Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦ le_antisymm (hall i) (hp0 i)]
    have hlog_eq : ∑ i : ι, p i * Real.log (p i) = Real.log (p i₀) := by
      have hterm : ∀ i : ι, p i * Real.log (p i) = p i * Real.log (p i₀) := fun i ↦
        (hp0 i).eq_or_lt.elim (fun h0 ↦ by rw [← h0, zero_mul, zero_mul])
          (fun hpi ↦ by rw [hno i i₀ hpi hi₀])
      simp_rw [hterm, ← Finset.sum_mul, hp1, one_mul]
    linarith [show ∑ i : ι, p i * (-Real.log (p i) - bernoulliEntropy p) ^ 2 = 0 from
      Finset.sum_eq_zero fun i _ ↦ (hp0 i).eq_or_lt.elim (fun h0 ↦ by rw [← h0, zero_mul])
        (fun hpi ↦ by rw [bernoulliEntropy_def, hlog_eq, hno i i₀ hpi hi₀]; ring)]
  · have hlog_ne : Real.log (p i) ≠ Real.log (p j) :=
      fun heq ↦ hij (Real.strictMonoOn_log.injOn hi hj heq)
    have hne : (-Real.log (p i) - bernoulliEntropy p) ^ 2 ≠ 0 ∨
        (-Real.log (p j) - bernoulliEntropy p) ^ 2 ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hlog_ne (by linarith [sq_eq_zero_iff.mp hboth.1, sq_eq_zero_iff.mp hboth.2])
    have hnn : ∀ k ∈ (Finset.univ : Finset ι),
        0 ≤ p k * (-Real.log (p k) - bernoulliEntropy p) ^ 2 :=
      fun k _ ↦ mul_nonneg (hp0 k) (sq_nonneg _)
    exact hne.elim
      (fun hi0 ↦ lt_of_lt_of_le (mul_pos hi (lt_of_le_of_ne (sq_nonneg _) hi0.symm))
        (Finset.single_le_sum hnn (Finset.mem_univ i)))
      (fun hj0 ↦ lt_of_lt_of_le (mul_pos hj (lt_of_le_of_ne (sq_nonneg _) hj0.symm))
        (Finset.single_le_sum hnn (Finset.mem_univ j)))

/-- Sharp non-uniformity equivalence for strictly positive weights: `0 < bernoulliInfoVariance p`
iff `p` is non-constant (`∃ i j, p i ≠ p j`). -/
theorem bernoulliInfoVariance_pos_iff {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    0 < bernoulliInfoVariance p ↔ ∃ i j : ι, p i ≠ p j := by
  rw [bernoulliInfoVariance_pos_iff_of_nonneg (fun i ↦ (hp0 i).le) hp1]
  exact ⟨fun ⟨i, j, _, _, hij⟩ ↦ ⟨i, j, hij⟩, fun ⟨i, j, hij⟩ ↦ ⟨i, j, hp0 i, hp0 j, hij⟩⟩

/-- The uniform distribution on a nonempty finite alphabet has entropy `log |ι|`. -/
@[simp]
theorem bernoulliEntropy_uniform {ι : Type*} [Fintype ι] [Nonempty ι] :
    bernoulliEntropy (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) = Real.log (Fintype.card ι) := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [bernoulliEntropy_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.log_inv]
  field_simp [hc]

/-- The uniform distribution on a nonempty finite alphabet has zero information variance. -/
@[simp]
theorem bernoulliInfoVariance_uniform {ι : Type*} [Fintype ι] [Nonempty ι] :
    bernoulliInfoVariance (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) = 0 := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [bernoulliInfoVariance_def, bernoulliEntropy_uniform, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Real.log_inv, neg_sq]
  field_simp [hc]; ring

/-- Cylinder probability formula for the countable Bernoulli product measure. -/
theorem infinitePi_bernoulliAlphabetMeasure_real_cylinder {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (ω : ℕ → ι) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ bernoulliAlphabetMeasure p).real
        {η : ℕ → ι | ∀ k ∈ Finset.range n, η k = ω k} =
      ∏ k ∈ Finset.range n, p (ω k) := by
  have : IsProbabilityMeasure (bernoulliAlphabetMeasure p) :=
    isProbabilityMeasure_bernoulliAlphabetMeasure hp0 hp1
  have hset : {η : ℕ → ι | ∀ k ∈ Finset.range n, η k = ω k} =
      (Finset.range n : Set ℕ).pi (fun k ↦ {ω k}) := by ext η; simp [Set.mem_pi]
  rw [measureReal_def, hset,
    Measure.infinitePi_pi (fun _ : ℕ ↦ bernoulliAlphabetMeasure p)
      (fun k _ ↦ measurableSet_singleton (ω k)),
    ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun k _ ↦ by
    rw [bernoulliAlphabetMeasure_singleton, ENNReal.toReal_ofReal (hp0 (ω k))]

/-- Exact additive decomposition of the centered log cylinder probability into i.i.d. summands. -/
theorem log_infinitePi_bernoulliAlphabetMeasure_real_cylinder_add {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) (ω : ℕ → ι) (n : ℕ) :
    Real.log ((Measure.infinitePi fun _ : ℕ ↦ bernoulliAlphabetMeasure p).real
        {η : ℕ → ι | ∀ k ∈ Finset.range n, η k = ω k}) +
      bernoulliEntropy p * (n : ℝ) =
      ∑ k ∈ Finset.range n, (Real.log (p (ω k)) + bernoulliEntropy p) := by
  rw [infinitePi_bernoulliAlphabetMeasure_real_cylinder (fun i ↦ (hp0 i).le) hp1,
    Real.log_prod fun k _ ↦ (hp0 (ω k)).ne', Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_comm (n : ℝ)]

/-- For the uniform distribution on a finite nonempty alphabet, the centered log cylinder
probability vanishes identically. -/
theorem log_infinitePi_uniform_cylinder_add {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (ω : ℕ → ι) (n : ℕ) :
    Real.log ((Measure.infinitePi fun _ : ℕ ↦
        bernoulliAlphabetMeasure (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹)).real
        {η : ℕ → ι | ∀ k ∈ Finset.range n, η k = ω k}) +
      bernoulliEntropy (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) * (n : ℝ) = 0 := by
  have hp0 : ∀ _ : ι, (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ :=
    fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hp1 : ∑ _ : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  rw [log_infinitePi_bernoulliAlphabetMeasure_real_cylinder_add hp0 hp1,
    bernoulliEntropy_uniform, Real.log_inv]
  simp

private lemma integral_eval_zero_infinitePi {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (ν : Measure ι) [IsProbabilityMeasure ν] (g : ι → ℝ) :
    ∫ ω : ℕ → ι, g (ω 0) ∂(Measure.infinitePi fun _ : ℕ ↦ ν) = ∫ i, g i ∂ν := by
  have h1 := integral_map (μ := Measure.infinitePi fun _ : ℕ ↦ ν)
    (φ := Function.eval 0) (measurable_pi_apply 0).aemeasurable
    (f := g) (measurable_of_finite g).aestronglyMeasurable
  rw [Measure.infinitePi_map_eval] at h1
  exact h1.symm

private lemma bernoulli_info_summand_iid_data {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {p : ι → ℝ} (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hnonunif : ∃ i j : ι, p i ≠ p j) :
    let ν := bernoulliAlphabetMeasure p
    let P := Measure.infinitePi fun _ : ℕ ↦ ν
    let X : ℕ → (ℕ → ι) → ℝ := fun k ω ↦ Real.log (p (ω k)) + bernoulliEntropy p
    IsProbabilityMeasure ν ∧ IsProbabilityMeasure P ∧
      iIndepFun X P ∧ (∀ n, IdentDistrib (X n) (X 0) P P) ∧
      (∫ ω, X 0 ω ∂P = 0) ∧ (∫ ω, (X 0 ω) ^ 2 ∂P = bernoulliInfoVariance p) ∧
      (0 < bernoulliInfoVariance p) ∧
      (∃ t₀ > 0, Integrable (fun ω ↦ Real.exp (t₀ * |X 0 ω|)) P) := by
  intro ν P X
  have hν : IsProbabilityMeasure ν :=
    isProbabilityMeasure_bernoulliAlphabetMeasure (fun i ↦ (hp0 i).le) hp1
  have hP : IsProbabilityMeasure P := inferInstance
  let f : ι → ℝ := fun i ↦ Real.log (p i) + bernoulliEntropy p
  have hf : Measurable f := measurable_of_finite f
  have hindep : iIndepFun X P :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν)).comp
      (fun _ ↦ f) (fun _ ↦ hf)
  have hident : ∀ n, IdentDistrib (X n) (X 0) P P :=
    fun n ↦ (ν.identDistrib_eval_infinitePi n 0).comp hf
  have hmean : ∫ ω, X 0 ω ∂P = 0 := by
    rw [show (∫ ω, X 0 ω ∂P) = ∫ i, f i ∂ν from integral_eval_zero_infinitePi ν f,
      integral_bernoulliAlphabetMeasure (fun i ↦ (hp0 i).le) hp1]
    simp_rw [f, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp1, one_mul,
      bernoulliEntropy_def]
    ring
  have hvar_eq : ∫ ω, (X 0 ω) ^ 2 ∂P = bernoulliInfoVariance p := by
    rw [show (∫ ω, (X 0 ω) ^ 2 ∂P) = ∫ i, (f i) ^ 2 ∂ν from
      integral_eval_zero_infinitePi ν (fun i ↦ (f i) ^ 2),
      integral_bernoulliAlphabetMeasure (fun i ↦ (hp0 i).le) hp1,
      bernoulliInfoVariance_eq_sum_sub_sq hp1]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [f]; ring
  have hρ : 0 < bernoulliInfoVariance p := (bernoulliInfoVariance_pos_iff hp0 hp1).mpr hnonunif
  have hexp : ∃ t₀ > 0, Integrable (fun ω ↦ Real.exp (t₀ * |X 0 ω|)) P :=
    ⟨1, zero_lt_one, integrable_exp_mul_abs_of_finite (μ := P)
      (Z := fun ω : ℕ → ι ↦ ω 0) (measurable_pi_apply 0).aemeasurable f 1⟩
  exact ⟨hν, hP, hindep, hident, hmean, hvar_eq, hρ, hexp⟩

/-- **Non-uniform Bernoulli upper information-deviation moderate deviation (logarithmic form)**:
under a non-uniform finite-alphabet Bernoulli product measure `P` with entropy `h` and information
variance `ρ > 0`, for `a n → +∞` with `a n / √n → 0`, the scaled log probability of
`log P(cylinder_n(ω)) + h n ≥ a n √(ρ n)` converges to `-1/2`. -/
theorem tendsto_inv_sq_mul_log_prob_bernoulli_info_ge {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) (hnonunif : ∃ i j : ι, p i ≠ p j)
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    let P := Measure.infinitePi fun _ : ℕ ↦ bernoulliAlphabetMeasure p
    let h := bernoulliEntropy p
    let ρ := bernoulliInfoVariance p
    (∀ᶠ n : ℕ in atTop,
      0 < P.real {ω | a n * Real.sqrt (ρ * (n : ℝ)) ≤
        Real.log (P.real {η | ∀ k ∈ Finset.range n, η k = ω k}) + h * (n : ℝ)}) ∧
    Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) *
      Real.log (P.real {ω | a n * Real.sqrt (ρ * (n : ℝ)) ≤
        Real.log (P.real {η | ∀ k ∈ Finset.range n, η k = ω k}) + h * (n : ℝ)}))
      atTop (𝓝 (-(1 / 2 : ℝ))) := by
  intro P h ρ
  obtain ⟨hν, hP, hindep, hident, hmean, hvar_eq, hρ, hexp⟩ :=
    bernoulli_info_summand_iid_data hp0 hp1 hnonunif
  have hset (n : ℕ) :
      {ω : ℕ → ι | a n * Real.sqrt (ρ * (n : ℝ)) ≤
        Real.log (P.real {η | ∀ k ∈ Finset.range n, η k = ω k}) + h * (n : ℝ)} =
      {ω : ℕ → ι | a n * Real.sqrt ((∫ ω', (Real.log (p (ω' 0)) + h) ^ 2 ∂P) * (n : ℝ)) ≤
        ∑ k ∈ Finset.range n, (Real.log (p (ω k)) + h)} := by
    ext ω; simp only [Set.mem_ofPred_eq]; dsimp only [P, h, ρ] at hvar_eq ⊢
    rw [log_infinitePi_bernoulliAlphabetMeasure_real_cylinder_add hp0 hp1 ω n, ← hvar_eq]
  simpa only [hset] using tendsto_inv_sq_mul_log_prob_ge_moderate hindep hident hmean
    (hvar_eq ▸ hρ) hexp ha_top ha_sqrt

/-- **Non-uniform Bernoulli upper information-deviation moderate deviation (multiplicative form)**.
-/
theorem exists_tendsto_zero_prob_bernoulli_info_ge_eq_exp {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) (hnonunif : ∃ i j : ι, p i ≠ p j)
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    let P := Measure.infinitePi fun _ : ℕ ↦ bernoulliAlphabetMeasure p
    let h := bernoulliEntropy p
    let ρ := bernoulliInfoVariance p
    ∃ ζ : ℕ → ℝ, Tendsto ζ atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, P.real {ω | a n * Real.sqrt (ρ * (n : ℝ)) ≤
          Real.log (P.real {η | ∀ k ∈ Finset.range n, η k = ω k}) + h * (n : ℝ)} =
          Real.exp (-(a n) ^ 2 * (1 + ζ n) / 2) :=
  let ⟨hp_pos, hp_lim⟩ :=
    tendsto_inv_sq_mul_log_prob_bernoulli_info_ge hp0 hp1 hnonunif ha_top ha_sqrt
  exists_tendsto_zero_eq_exp_of_tendsto_inv_sq_mul_log ha_top hp_pos hp_lim

/-- **Non-uniform Bernoulli lower information-deviation moderate deviation (logarithmic form)**. -/
theorem tendsto_inv_sq_mul_log_prob_bernoulli_info_le {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) (hnonunif : ∃ i j : ι, p i ≠ p j)
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    let P := Measure.infinitePi fun _ : ℕ ↦ bernoulliAlphabetMeasure p
    let h := bernoulliEntropy p
    let ρ := bernoulliInfoVariance p
    (∀ᶠ n : ℕ in atTop, 0 < P.real {ω |
      Real.log (P.real {η | ∀ k ∈ Finset.range n, η k = ω k}) + h * (n : ℝ) ≤
        -a n * Real.sqrt (ρ * (n : ℝ))}) ∧
    Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) * Real.log (P.real {ω |
      Real.log (P.real {η | ∀ k ∈ Finset.range n, η k = ω k}) + h * (n : ℝ) ≤
        -a n * Real.sqrt (ρ * (n : ℝ))})) atTop (𝓝 (-(1 / 2 : ℝ))) := by
  intro P h ρ
  obtain ⟨_, _, hindep, hident, hmean, hvar_eq, hρ, hexp⟩ :=
    bernoulli_info_summand_iid_data hp0 hp1 hnonunif
  have hset (n : ℕ) :
      {ω : ℕ → ι | Real.log (P.real {η | ∀ k ∈ Finset.range n, η k = ω k}) + h * (n : ℝ) ≤
        -a n * Real.sqrt (ρ * (n : ℝ))} =
      {ω : ℕ → ι | ∑ k ∈ Finset.range n, (Real.log (p (ω k)) + h) ≤
        -a n * Real.sqrt ((∫ ω', (Real.log (p (ω' 0)) + h) ^ 2 ∂P) * (n : ℝ))} := by
    ext ω; simp only [Set.mem_ofPred_eq]; dsimp only [P, h, ρ] at hvar_eq ⊢
    rw [log_infinitePi_bernoulliAlphabetMeasure_real_cylinder_add hp0 hp1 ω n, ← hvar_eq]
  simpa only [hset] using tendsto_inv_sq_mul_log_prob_le_moderate hindep hident hmean
    (hvar_eq ▸ hρ) hexp ha_top ha_sqrt

/-- **Non-uniform Bernoulli lower information-deviation moderate deviation (multiplicative
form)**. -/
theorem exists_tendsto_zero_prob_bernoulli_info_le_eq_exp {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) (hnonunif : ∃ i j : ι, p i ≠ p j)
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    let P := Measure.infinitePi fun _ : ℕ ↦ bernoulliAlphabetMeasure p
    let h := bernoulliEntropy p
    let ρ := bernoulliInfoVariance p
    ∃ ζ : ℕ → ℝ, Tendsto ζ atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, P.real {ω |
        Real.log (P.real {η | ∀ k ∈ Finset.range n, η k = ω k}) + h * (n : ℝ) ≤
          -a n * Real.sqrt (ρ * (n : ℝ))} =
          Real.exp (-(a n) ^ 2 * (1 + ζ n) / 2) :=
  let ⟨hp_pos, hp_lim⟩ :=
    tendsto_inv_sq_mul_log_prob_bernoulli_info_le hp0 hp1 hnonunif ha_top ha_sqrt
  exists_tendsto_zero_eq_exp_of_tendsto_inv_sq_mul_log ha_top hp_pos hp_lim

/-- **Non-uniform Bernoulli two-sided information-deviation moderate deviation (logarithmic
form)**. -/
theorem tendsto_inv_sq_mul_log_prob_bernoulli_info_abs_ge {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) (hnonunif : ∃ i j : ι, p i ≠ p j)
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    let P := Measure.infinitePi fun _ : ℕ ↦ bernoulliAlphabetMeasure p
    let h := bernoulliEntropy p
    let ρ := bernoulliInfoVariance p
    (∀ᶠ n : ℕ in atTop, 0 < P.real {ω | a n * Real.sqrt (ρ * (n : ℝ)) ≤
        |Real.log (P.real {η | ∀ k ∈ Finset.range n, η k = ω k}) + h * (n : ℝ)|}) ∧
    Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) * Real.log (P.real {ω | a n * Real.sqrt (ρ * (n : ℝ)) ≤
        |Real.log (P.real {η | ∀ k ∈ Finset.range n, η k = ω k}) + h * (n : ℝ)|}))
      atTop (𝓝 (-(1 / 2 : ℝ))) := by
  intro P h ρ
  obtain ⟨_, _, hindep, hident, hmean, hvar_eq, hρ, hexp⟩ :=
    bernoulli_info_summand_iid_data hp0 hp1 hnonunif
  have hset (n : ℕ) :
      {ω : ℕ → ι | a n * Real.sqrt (ρ * (n : ℝ)) ≤
        |Real.log (P.real {η | ∀ k ∈ Finset.range n, η k = ω k}) + h * (n : ℝ)|} =
      {ω : ℕ → ι | a n * Real.sqrt ((∫ ω', (Real.log (p (ω' 0)) + h) ^ 2 ∂P) * (n : ℝ)) ≤
        |∑ k ∈ Finset.range n, (Real.log (p (ω k)) + h)|} := by
    ext ω; simp only [Set.mem_ofPred_eq]; dsimp only [P, h, ρ] at hvar_eq ⊢
    rw [log_infinitePi_bernoulliAlphabetMeasure_real_cylinder_add hp0 hp1 ω n, ← hvar_eq]
  simpa only [hset] using tendsto_inv_sq_mul_log_prob_abs_ge_moderate hindep hident hmean
    (hvar_eq ▸ hρ) hexp ha_top ha_sqrt

/-- **Non-uniform Bernoulli two-sided information-deviation moderate deviation (multiplicative
form)**. -/
theorem exists_tendsto_zero_prob_bernoulli_info_abs_ge_eq_exp {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) (hnonunif : ∃ i j : ι, p i ≠ p j)
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n : ℕ ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    let P := Measure.infinitePi fun _ : ℕ ↦ bernoulliAlphabetMeasure p
    let h := bernoulliEntropy p
    let ρ := bernoulliInfoVariance p
    ∃ ζ : ℕ → ℝ, Tendsto ζ atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, P.real {ω | a n * Real.sqrt (ρ * (n : ℝ)) ≤
          |Real.log (P.real {η | ∀ k ∈ Finset.range n, η k = ω k}) + h * (n : ℝ)|} =
          Real.exp (-(a n) ^ 2 * (1 + ζ n) / 2) :=
  let ⟨hp_pos, hp_lim⟩ :=
    tendsto_inv_sq_mul_log_prob_bernoulli_info_abs_ge hp0 hp1 hnonunif ha_top ha_sqrt
  exists_tendsto_zero_eq_exp_of_tendsto_inv_sq_mul_log ha_top hp_pos hp_lim

end BernoulliInfo

/-! ### 4. `[Nontrivial]` separation and hypothesis-sharpness witnesses -/

section Witnesses

/-- Non-uniform binary probability weights `(1/3, 2/3)` on `Bool`. -/
def nonuniformBoolWeights (b : Bool) : ℝ := if b then 1 / 3 else 2 / 3

/-- Definitional expansion of `nonuniformBoolWeights`. -/
theorem nonuniformBoolWeights_def (b : Bool) :
    nonuniformBoolWeights b = if b then 1 / 3 else 2 / 3 := rfl

/-- Evaluation of `nonuniformBoolWeights` on `true`. -/
@[simp] theorem nonuniformBoolWeights_true : nonuniformBoolWeights true = 1 / 3 := rfl

/-- Evaluation of `nonuniformBoolWeights` on `false`. -/
@[simp] theorem nonuniformBoolWeights_false : nonuniformBoolWeights false = 2 / 3 := rfl

/-- Iterated-logarithm moderate-deviation threshold `a n = √(log (log (n + 16)))`. -/
def lilModDevScale (n : ℕ) : ℝ := Real.sqrt (Real.log (Real.log ((n : ℝ) + 16)))

/-- Definitional expansion of `lilModDevScale`. -/
theorem lilModDevScale_def (n : ℕ) :
    lilModDevScale n = Real.sqrt (Real.log (Real.log ((n : ℝ) + 16))) := rfl

private lemma one_lt_log_add_sixteen (n : ℕ) : 1 < Real.log ((n : ℝ) + 16) := by
  have h1 : Real.log (16 : ℝ) ≤ Real.log ((n : ℝ) + 16) :=
    Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h2 : (1 : ℝ) < Real.log (16 : ℝ) := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_gt_d9]
  linarith

private lemma tendsto_lilModDevScale_atTop : Tendsto lilModDevScale atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))

private lemma tendsto_lilModDevScale_div_sqrt :
    Tendsto (fun n : ℕ ↦ lilModDevScale n / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 16) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 16) / ((n : ℝ) + 16)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hnat
  have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 16) / (n : ℝ)) atTop (𝓝 1) := by
    refine Tendsto.congr' ?_ (by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul 16))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [div_eq_mul_inv, add_mul, hn0]
  have hhi : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 16) / (n : ℝ)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 16) / ((n : ℝ) + 16)) *
        (((n : ℝ) + 16) / (n : ℝ))) atTop (𝓝 0) := by simpa using hlog_div.mul hratio
    exact hmul.congr fun n ↦ by
      have hpos : (0 : ℝ) < (n : ℝ) + 16 := by positivity
      field_simp [hpos.ne']
  have hsq : Tendsto (fun n : ℕ ↦ Real.log (Real.log ((n : ℝ) + 16)) / (n : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n _
      exact div_nonneg (Real.log_nonneg (one_lt_log_add_sixteen n).le) (Nat.cast_nonneg n)
    · filter_upwards [eventually_ge_atTop 1] with n _
      have hlp : 0 < Real.log ((n : ℝ) + 16) := lt_trans zero_lt_one (one_lt_log_add_sixteen n)
      exact div_le_div_of_nonneg_right
        ((Real.log_le_sub_one_of_pos hlp).trans (by linarith)) (Nat.cast_nonneg n)
  have heq : (fun n : ℕ ↦ lilModDevScale n / Real.sqrt (n : ℝ)) =ᶠ[atTop]
      fun n : ℕ ↦ Real.sqrt (Real.log (Real.log ((n : ℝ) + 16)) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [lilModDevScale_def, Real.sqrt_div (Real.log_nonneg (one_lt_log_add_sixteen n).le)]
  rw [tendsto_congr' heq]; simpa using hsq.sqrt

/-- **Positive witness**: concrete non-uniform binary Bernoulli measure with weights `(1/3, 2/3)`
satisfies `0 < bernoulliInfoVariance` and instantiates Cramér–Billingsley moderate deviations at
the LIL scale `a n = √(log (log (n + 16)))`. -/
theorem bernoulli_moderateDeviation_bool_witness :
    let P := Measure.infinitePi fun _ : ℕ ↦ bernoulliAlphabetMeasure nonuniformBoolWeights
    let h := bernoulliEntropy nonuniformBoolWeights
    let ρ := bernoulliInfoVariance nonuniformBoolWeights
    (0 < ρ) ∧
    (∃ ζ : ℕ → ℝ, Tendsto ζ atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,
        P.real {ω | lilModDevScale n * Real.sqrt (ρ * (n : ℝ)) ≤
          Real.log (P.real {η | ∀ k ∈ Finset.range n, η k = ω k}) + h * (n : ℝ)} =
          Real.exp (-(lilModDevScale n) ^ 2 * (1 + ζ n) / 2)) := by
  have hp0 : ∀ b : Bool, 0 < nonuniformBoolWeights b := by rintro (_ | _) <;> norm_num
  have hp1 : ∑ b : Bool, nonuniformBoolWeights b = 1 := by rw [Fintype.sum_bool]; norm_num
  have hnonunif : ∃ i j : Bool, nonuniformBoolWeights i ≠ nonuniformBoolWeights j :=
    ⟨true, false, by norm_num⟩
  exact ⟨(bernoulliInfoVariance_pos_iff hp0 hp1).mpr hnonunif,
    exists_tendsto_zero_prob_bernoulli_info_ge_eq_exp hp0 hp1 hnonunif
      tendsto_lilModDevScale_atTop tendsto_lilModDevScale_div_sqrt⟩

/-- **Negative / sharpness witness 1 (uniform Bernoulli failure)**: for the fair binary weights
`p = (1/2, 1/2)`, `bernoulliInfoVariance p = 0`, the centered log cylinder probability vanishes
identically, and every positive threshold `r > 0` has probability `0`. -/
theorem uniform_bool_bernoulliInfoVariance_eq_zero_and_tail_zero :
    let p : Bool → ℝ := fun _ ↦ (Fintype.card Bool : ℝ)⁻¹
    let P := Measure.infinitePi fun _ : ℕ ↦ bernoulliAlphabetMeasure p
    let h := bernoulliEntropy p
    bernoulliInfoVariance p = 0 ∧
    h = Real.log 2 ∧
    (∀ (ω : ℕ → Bool) (n : ℕ),
      Real.log (P.real {η | ∀ k ∈ Finset.range n, η k = ω k}) + h * (n : ℝ) = 0) ∧
    (∀ (n : ℕ) {r : ℝ}, 0 < r →
      P.real {ω | r ≤ Real.log (P.real {η | ∀ k ∈ Finset.range n, η k = ω k}) + h * (n : ℝ)} =
        0) := by
  refine ⟨bernoulliInfoVariance_uniform, by simpa using bernoulliEntropy_uniform (ι := Bool),
    fun ω n ↦ log_infinitePi_uniform_cylinder_add ω n, fun n r hr ↦ ?_⟩
  have hempty : {ω : ℕ → Bool | r ≤
      Real.log ((Measure.infinitePi fun _ : ℕ ↦
        bernoulliAlphabetMeasure (fun _ : Bool ↦ (Fintype.card Bool : ℝ)⁻¹)).real
        {η | ∀ k ∈ Finset.range n, η k = ω k}) +
      bernoulliEntropy (fun _ : Bool ↦ (Fintype.card Bool : ℝ)⁻¹) * (n : ℝ)} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    rwa [log_infinitePi_uniform_cylinder_add]
  rw [hempty, measureReal_empty]

private lemma rademacher_iid_data :
    let p : Bool → ℝ := fun _ ↦ 1 / 2
    let ν := bernoulliAlphabetMeasure p
    let P := Measure.infinitePi fun _ : ℕ ↦ ν
    let X : ℕ → (ℕ → Bool) → ℝ := fun n ω ↦ if ω n then 1 else -1
    IsProbabilityMeasure ν ∧ IsProbabilityMeasure P ∧
      iIndepFun X P ∧ (∀ n, IdentDistrib (X n) (X 0) P P) ∧
      (∫ ω, X 0 ω ∂P = 0) ∧ (∫ ω, (X 0 ω) ^ 2 ∂P = 1) ∧
      (∃ t₀ > 0, Integrable (fun ω ↦ Real.exp (t₀ * |X 0 ω|)) P) := by
  intro p ν P X
  have hp0 : ∀ b : Bool, 0 ≤ p b := fun _ ↦ by norm_num
  have hp1 : ∑ b : Bool, p b = 1 := by rw [Fintype.sum_bool]; norm_num
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_bernoulliAlphabetMeasure hp0 hp1
  have hP : IsProbabilityMeasure P := inferInstance
  let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hf : Measurable f := measurable_of_finite f
  have hindep : iIndepFun X P :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν)).comp
      (fun _ ↦ f) (fun _ ↦ hf)
  have hident : ∀ n, IdentDistrib (X n) (X 0) P P :=
    fun n ↦ (ν.identDistrib_eval_infinitePi n 0).comp hf
  have hmean : ∫ ω, X 0 ω ∂P = 0 := by
    rw [show (∫ ω, X 0 ω ∂P) = ∫ b, f b ∂ν from integral_eval_zero_infinitePi ν f,
      integral_bernoulliAlphabetMeasure hp0 hp1, Fintype.sum_bool]
    norm_num [f, p]
  have hvar : ∫ ω, (X 0 ω) ^ 2 ∂P = 1 := by
    rw [show (∫ ω, (X 0 ω) ^ 2 ∂P) = ∫ b, (f b) ^ 2 ∂ν from
      integral_eval_zero_infinitePi ν (fun b ↦ (f b) ^ 2),
      integral_bernoulliAlphabetMeasure hp0 hp1, Fintype.sum_bool]
    norm_num [f, p]
  have hexp : ∃ t₀ > 0, Integrable (fun ω ↦ Real.exp (t₀ * |X 0 ω|)) P :=
    ⟨1, zero_lt_one, integrable_exp_mul_abs_of_finite (μ := P)
      (Z := fun ω : ℕ → Bool ↦ ω 0) (measurable_pi_apply 0).aemeasurable f 1⟩
  exact ⟨hν, hP, hindep, hident, hmean, hvar, hexp⟩

/-- **Negative / sharpness witness 2a (`a n = √n` violates `a n / √n → 0`)**:
For symmetric i.i.d. Rademacher `±1` variables (`σ² = 1`), taking `a n = √n` gives
`P(S_n ≥ n) = 2⁻ⁿ`, so `(1 / (a n) ^ 2) * log P(S_n ≥ a_n √n) → -log 2 ≠ -1/2`. -/
theorem rademacher_sqrt_n_rate_ne_neg_half_witness :
    let p : Bool → ℝ := fun _ ↦ 1 / 2
    let P := Measure.infinitePi fun _ : ℕ ↦ bernoulliAlphabetMeasure p
    let X : ℕ → (ℕ → Bool) → ℝ := fun n ω ↦ if ω n then 1 else -1
    let a : ℕ → ℝ := fun n ↦ Real.sqrt (n : ℝ)
    iIndepFun X P ∧ (∀ n, IdentDistrib (X n) (X 0) P P) ∧
    (∫ ω, X 0 ω ∂P = 0) ∧ (∫ ω, (X 0 ω) ^ 2 ∂P = 1) ∧
    (∃ t₀ > 0, Integrable (fun ω ↦ Real.exp (t₀ * |X 0 ω|)) P) ∧
    Tendsto a atTop atTop ∧
    (∀ n ≥ 1, P.real {ω | a n * Real.sqrt ((∫ ω', (X 0 ω') ^ 2 ∂P) * (n : ℝ)) ≤
      ∑ k ∈ Finset.range n, X k ω} = (1 / 2 : ℝ) ^ n) ∧
    Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) *
      Real.log (P.real {ω | a n * Real.sqrt ((∫ ω', (X 0 ω') ^ 2 ∂P) * (n : ℝ)) ≤
        ∑ k ∈ Finset.range n, X k ω})) atTop (𝓝 (-Real.log 2)) ∧
    ¬ Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) *
      Real.log (P.real {ω | a n * Real.sqrt ((∫ ω', (X 0 ω') ^ 2 ∂P) * (n : ℝ)) ≤
        ∑ k ∈ Finset.range n, X k ω})) atTop (𝓝 (-(1 / 2 : ℝ))) := by
  intro p P X a
  obtain ⟨hν, hP, hindep, hident, hmean, hvar, hexp⟩ := rademacher_iid_data
  have hp0 : ∀ b : Bool, 0 ≤ p b := fun _ ↦ by norm_num
  have hp1 : ∑ b : Bool, p b = 1 := by rw [Fintype.sum_bool]; norm_num
  have ha_top : Tendsto a atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hprob (n : ℕ) (hn : 1 ≤ n) :
      P.real {ω | a n * Real.sqrt ((∫ ω', (X 0 ω') ^ 2 ∂P) * (n : ℝ)) ≤
        ∑ k ∈ Finset.range n, X k ω} = (1 / 2 : ℝ) ^ n := by
    have hset : {ω | a n * Real.sqrt ((∫ ω', (X 0 ω') ^ 2 ∂P) * (n : ℝ)) ≤
        ∑ k ∈ Finset.range n, X k ω} =
        {ω : ℕ → Bool | ∀ k ∈ Finset.range n, ω k = true} := by
      ext ω
      rw [hvar, one_mul, show a n * Real.sqrt (n : ℝ) = (n : ℝ) from
        Real.mul_self_sqrt (Nat.cast_nonneg n)]
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hsum k hk
        by_contra hk_false
        have hfalse : ω k = false := Bool.eq_false_iff.mpr hk_false
        have hle1 : ∀ j ∈ Finset.range n, X j ω ≤ 1 := fun j _ ↦ by
          dsimp only [X]; split_ifs <;> norm_num
        have hrest : ∑ j ∈ (Finset.range n).erase k, X j ω ≤ (n : ℝ) - 1 :=
          (Finset.sum_le_sum fun j hj ↦ hle1 j (Finset.mem_of_mem_erase hj)).trans_eq
            (by simp [Finset.card_erase_of_mem hk, Nat.cast_sub hn])
        have hxk : X k ω = -1 := by simp [X, hfalse]
        linarith [Finset.add_sum_erase (Finset.range n) (fun j ↦ X j ω) hk]
      · intro hall
        have h1 : ∀ k ∈ Finset.range n, X k ω = 1 := fun k hk ↦ by simp [X, hall k hk]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hset]
    have hcyl := infinitePi_bernoulliAlphabetMeasure_real_cylinder hp0 hp1 (fun _ ↦ true) n
    dsimp only [P]; rw [hcyl, Finset.prod_const, Finset.card_range]
  have hlim : Tendsto (fun n : ℕ ↦ (1 / (a n) ^ 2) *
      Real.log (P.real {ω | a n * Real.sqrt ((∫ ω', (X 0 ω') ^ 2 ∂P) * (n : ℝ)) ≤
        ∑ k ∈ Finset.range n, X k ω})) atTop (𝓝 (-Real.log 2)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [hprob n hn, Real.sq_sqrt hn_pos.le, Real.log_pow, one_div, one_div, Real.log_inv]
      field_simp [hn_pos.ne'])
  have hne : -Real.log 2 ≠ -(1 / 2 : ℝ) := by linarith [Real.log_two_gt_d9]
  exact ⟨hindep, hident, hmean, hvar, hexp, ha_top, hprob, hlim,
    fun hbad ↦ hne (tendsto_nhds_unique hlim hbad)⟩

/-- **Negative / sharpness witness 2b (`a n = 2 √n` violates `a n / √n → 0`)**:
For symmetric i.i.d. Rademacher `±1` variables (`σ² = 1`), taking `a n = 2 √n` gives
`P(S_n ≥ 2n) = 0` for all `n ≥ 1`, so even eventual positivity fails. -/
theorem rademacher_two_sqrt_n_tail_zero_witness :
    let p : Bool → ℝ := fun _ ↦ 1 / 2
    let P := Measure.infinitePi fun _ : ℕ ↦ bernoulliAlphabetMeasure p
    let X : ℕ → (ℕ → Bool) → ℝ := fun n ω ↦ if ω n then 1 else -1
    let a : ℕ → ℝ := fun n ↦ 2 * Real.sqrt (n : ℝ)
    Tendsto a atTop atTop ∧
    ∀ n ≥ 1, P.real {ω | a n * Real.sqrt ((∫ ω', (X 0 ω') ^ 2 ∂P) * (n : ℝ)) ≤
      ∑ k ∈ Finset.range n, X k ω} = 0 := by
  intro p P X a
  obtain ⟨_, _, _, _, _, hvar, _⟩ := rademacher_iid_data
  refine ⟨(Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num),
    fun n hn ↦ ?_⟩
  have hempty : {ω | a n * Real.sqrt ((∫ ω', (X 0 ω') ^ 2 ∂P) * (n : ℝ)) ≤
      ∑ k ∈ Finset.range n, X k ω} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    rw [hvar, one_mul, show a n * Real.sqrt (n : ℝ) = 2 * (n : ℝ) from by
      dsimp only [a]; rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]]
    have hsum_le : ∑ k ∈ Finset.range n, X k ω ≤ (n : ℝ) :=
      (Finset.sum_le_sum fun k _ ↦ (by dsimp only [X]; split_ifs <;> norm_num : X k ω ≤ 1)).trans_eq
        (by simp)
    linarith [show (0 : ℝ) < (n : ℝ) from Nat.cast_pos.mpr hn]
  rw [hempty, measureReal_empty]

end Witnesses

end ProbabilityTheory
