module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Finite-Window Cosine Resonance via Fejér–Riesz Products

Unconditional finite-window cosine-sum resonance lower bounds via positive Riesz trigonometric
products and rescaled Fejér bandwidth kernels, requiring no $\mathbb{Q}$-linear independence among
the resonating frequencies:

- **Riesz dominance factor & product resonator**: $F(\theta) = 1 + \frac{6}{5}\cos\theta +
  \frac{2}{5}\cos(2\theta)$, $F(\theta) \ge \frac{3}{20}$, $F(\theta) \le \frac{13}{5} < e$,
  positive cosine dominance, $P_{\mathcal{M}}(t) = \prod_{m \in \mathcal{M}} F(t\lambda_m)$,
  and Gaussian cosine-moment lower bounds;
- **Rescaled Fejér bandwidth kernel**: continuity, evenness, nonnegativity, $L^1$ integrability,
  $(\pi \alpha R)^{-1}$ tail concentration, unit mass, and tent-weighted cosine transform via
  $L^2(\mathbb{R})$ Plancherel duality;
- **Finite-window cosine resonance & sharpness**: quantitative resonance lower bounds on
  $[T^{A_3/2},\, 2 A_2^2 T^{A_2} (\log T)^2]$ with constants depending only on $(A_2, A_3, A_4)$,
  a $\mathbb{Q}$-linearly dependent positive resonance witness, and sharpness of the inclusion
  $\mathcal{M} \subseteq \{1, \dots, \lfloor T^{A_1} \rfloor\}$.

## Main declarations

- **Riesz dominance & resonator**: `PaperLib.AnalyticNumberTheory.rieszDominanceFactor`,
  `PaperLib.AnalyticNumberTheory.three_div_twenty_le_rieszDominanceFactor`,
  `PaperLib.AnalyticNumberTheory.rieszDominanceFactor_pos`,
  `PaperLib.AnalyticNumberTheory.rieszDominanceFactor_le`,
  `PaperLib.AnalyticNumberTheory.rieszDominanceFactor_lt_exp_one`,
  `PaperLib.AnalyticNumberTheory.rieszDominanceFactor_mul_cos_sub`,
  `PaperLib.AnalyticNumberTheory.rieszProductResonator`,
  `PaperLib.AnalyticNumberTheory.rieszProductResonator_le_exp_card`,
  `PaperLib.AnalyticNumberTheory.rieszProductResonator_le_exp_two_mul_div`,
  `PaperLib.AnalyticNumberTheory.one_le_integral_rieszProductResonator_mul_gaussian`,
  `PaperLib.AnalyticNumberTheory.integral_rieszProductResonator_mul_cos_mul_gaussian_nonneg`, and
  `three_div_five_mul_integral_le_integral_rieszProductResonator_mul_cos` (in the same namespace).
- **Fejér kernel**: `PaperLib.AnalyticNumberTheory.fejerBandwidthKernel`,
  `PaperLib.AnalyticNumberTheory.fejerBandwidthKernel_nonneg`,
  `PaperLib.AnalyticNumberTheory.continuous_fejerBandwidthKernel`,
  `PaperLib.AnalyticNumberTheory.integrable_fejerBandwidthKernel`,
  `PaperLib.AnalyticNumberTheory.setIntegral_abs_gt_fejerBandwidthKernel_le`,
  `PaperLib.AnalyticNumberTheory.integral_fejerBandwidthKernel`, and
  `PaperLib.AnalyticNumberTheory.integral_fejerBandwidthKernel_mul_cos_add`.
- **Resonance & sharpness**: `PaperLib.AnalyticNumberTheory.exists_mem_Icc_sum_cos_ge`,
  `PaperLib.AnalyticNumberTheory.le_csSup_image_Icc_sum_cos`,
  `PaperLib.AnalyticNumberTheory.exists_strictMono_pos_not_sum_cos_ge_without_subset`, and
  `PaperLib.AnalyticNumberTheory.exists_linearDependent_resonance_pos`.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexInnerProductSpace ENNReal FourierTransform Topology

namespace PaperLib.AnalyticNumberTheory

/-! ### 1. Riesz Dominance Factor and Product Resonator -/

/-- The degree-two even Riesz dominance trigonometric polynomial
$F(\theta) = 1 + \frac{6}{5}\cos\theta + \frac{2}{5}\cos(2\theta)$. -/
noncomputable def rieszDominanceFactor (θ : ℝ) : ℝ :=
  1 + (6 / 5 : ℝ) * Real.cos θ + (2 / 5 : ℝ) * Real.cos (2 * θ)

/-- Unfolding equation for `PaperLib.AnalyticNumberTheory.rieszDominanceFactor`. -/
theorem rieszDominanceFactor_def (θ : ℝ) :
    rieszDominanceFactor θ = 1 + (6 / 5 : ℝ) * Real.cos θ + (2 / 5 : ℝ) * Real.cos (2 * θ) := by
  rfl

@[simp, grind =]
theorem rieszDominanceFactor_zero : rieszDominanceFactor 0 = 13 / 5 := by
  rw [rieszDominanceFactor_def]; norm_num

@[simp, grind =]
theorem rieszDominanceFactor_neg (θ : ℝ) : rieszDominanceFactor (-θ) = rieszDominanceFactor θ := by
  rw [rieszDominanceFactor_def, rieszDominanceFactor_def, mul_neg, Real.cos_neg, Real.cos_neg]

/-- Uniform lower bound $\frac{3}{20} \le F(\theta)$ via completing the square in $\cos\theta$. -/
theorem three_div_twenty_le_rieszDominanceFactor (θ : ℝ) :
    (3 / 20 : ℝ) ≤ rieszDominanceFactor θ := by
  have : 0 ≤ (4 / 5 : ℝ) * (Real.cos θ + 3 / 4) ^ 2 := by positivity
  rw [rieszDominanceFactor_def, Real.cos_two_mul]; linarith

/-- Strict positivity $0 < F(\theta)$ of `rieszDominanceFactor` on all of $\mathbb{R}$. -/
theorem rieszDominanceFactor_pos (θ : ℝ) : 0 < rieszDominanceFactor θ :=
  lt_of_lt_of_le (by norm_num) (three_div_twenty_le_rieszDominanceFactor θ)

/-- Nonnegativity $0 \le F(\theta)$ of `rieszDominanceFactor` on all of $\mathbb{R}$. -/
theorem rieszDominanceFactor_nonneg (θ : ℝ) : 0 ≤ rieszDominanceFactor θ :=
  (rieszDominanceFactor_pos θ).le

/-- Sharp upper bound $F(\theta) \le \frac{13}{5}$ attained at $\theta = 0$. -/
theorem rieszDominanceFactor_le (θ : ℝ) : rieszDominanceFactor θ ≤ 13 / 5 := by
  rw [rieszDominanceFactor_def]; linarith [Real.cos_le_one θ, Real.cos_le_one (2 * θ)]

/-- Strict exponential bound $F(\theta) < e$ for all $\theta \in \mathbb{R}$. -/
theorem rieszDominanceFactor_lt_exp_one (θ : ℝ) : rieszDominanceFactor θ < Real.exp 1 :=
  (rieszDominanceFactor_le θ).trans_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)

/-- Positive-coefficient trigonometric dominance identity
$F(\theta)\cos\theta - \frac{3}{5}F(\theta) =
\frac{12}{25}\cos\theta + \frac{9}{25}\cos(2\theta) + \frac{1}{5}\cos(3\theta)$. -/
theorem rieszDominanceFactor_mul_cos_sub (θ : ℝ) :
    rieszDominanceFactor θ * Real.cos θ - (3 / 5 : ℝ) * rieszDominanceFactor θ =
      (12 / 25 : ℝ) * Real.cos θ + (9 / 25 : ℝ) * Real.cos (2 * θ) +
        (1 / 5 : ℝ) * Real.cos (3 * θ) := by
  rw [rieszDominanceFactor_def, Real.cos_two_mul, Real.cos_three_mul]; ring

/-- The finite Riesz product resonator
$P_{\mathcal{M}}(t) = \prod_{m \in \mathcal{M}} F(t\lambda_m)$. -/
noncomputable def rieszProductResonator (M : Finset ℕ) (lam : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∏ m ∈ M, rieszDominanceFactor (t * lam m)

/-- Unfolding equation for `PaperLib.AnalyticNumberTheory.rieszProductResonator`. -/
theorem rieszProductResonator_def (M : Finset ℕ) (lam : ℕ → ℝ) (t : ℝ) :
    rieszProductResonator M lam t = ∏ m ∈ M, rieszDominanceFactor (t * lam m) := by rfl

@[simp, grind =]
theorem rieszProductResonator_empty (lam : ℕ → ℝ) (t : ℝ) : rieszProductResonator ∅ lam t = 1 := by
  simp [rieszProductResonator_def]

@[simp, grind =]
theorem rieszProductResonator_neg (M : Finset ℕ) (lam : ℕ → ℝ) (t : ℝ) :
    rieszProductResonator M lam (-t) = rieszProductResonator M lam t := by
  simp [rieszProductResonator_def, neg_mul]

/-- Strict positivity $0 < P_{\mathcal{M}}(t)$ for every finite index set $\mathcal{M}$. -/
theorem rieszProductResonator_pos (M : Finset ℕ) (lam : ℕ → ℝ) (t : ℝ) :
    0 < rieszProductResonator M lam t :=
  Finset.prod_pos fun m _ ↦ rieszDominanceFactor_pos (t * lam m)

/-- Nonnegativity $0 \le P_{\mathcal{M}}(t)$ for every finite index set $\mathcal{M}$. -/
theorem rieszProductResonator_nonneg (M : Finset ℕ) (lam : ℕ → ℝ) (t : ℝ) :
    0 ≤ rieszProductResonator M lam t := (rieszProductResonator_pos M lam t).le

/-- Pointwise bound $P_{\mathcal{M}}(t) \le (13 / 5)^{|\mathcal{M}|}$. -/
theorem rieszProductResonator_le_pow (M : Finset ℕ) (lam : ℕ → ℝ) (t : ℝ) :
    rieszProductResonator M lam t ≤ (13 / 5 : ℝ) ^ M.card :=
  (Finset.prod_le_prod₀ (fun m _ ↦ rieszDominanceFactor_nonneg (t * lam m))
    fun m _ ↦ rieszDominanceFactor_le (t * lam m)).trans_eq (by simp [div_pow])

/-- Exponential cardinality bound $P_{\mathcal{M}}(t) \le e^{|\mathcal{M}|}$. -/
theorem rieszProductResonator_le_exp_card (M : Finset ℕ) (lam : ℕ → ℝ) (t : ℝ) :
    rieszProductResonator M lam t ≤ Real.exp (M.card : ℝ) :=
  (rieszProductResonator_le_pow M lam t).trans ((pow_le_pow_left₀ (by norm_num)
    ((lt_trans (by norm_num) Real.exp_one_gt_d9).le) M.card).trans_eq
      (by rw [← Real.exp_nat_mul, mul_one]))

/-- Scaled exponential growth bound $P_{\mathcal{M}}(t) \le \exp(2|\mathcal{M}| / C_0)$ when
$0 < C_0 < 2$. -/
theorem rieszProductResonator_le_exp_two_mul_div {C₀ : ℝ} (hC₀_pos : 0 < C₀) (hC₀_lt : C₀ < 2)
    (M : Finset ℕ) (lam : ℕ → ℝ) (t : ℝ) :
    rieszProductResonator M lam t ≤ Real.exp (2 * (M.card : ℝ) / C₀) := by
  refine (rieszProductResonator_le_exp_card M lam t).trans (Real.exp_le_exp.mpr ?_)
  exact ((mul_one (M.card : ℝ)).symm.trans_le (mul_le_mul_of_nonneg_left
    ((one_le_div hC₀_pos).mpr hC₀_lt.le) (Nat.cast_nonneg M.card))).trans_eq (by ring)

/-! ### 2. Nonnegative Cosine Expansions and Gaussian Expectations -/

private def HasNonnegCosineExpansion (cmin : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (c₀ : ℝ) (k : ℕ) (c ω : Fin k → ℝ),
    cmin ≤ c₀ ∧ (∀ i, 0 ≤ c i) ∧ ∀ t, f t = c₀ + ∑ i : Fin k, c i * Real.cos (t * ω i)

private lemma hasNonnegCosineExpansion_one : HasNonnegCosineExpansion 1 (fun _ ↦ (1 : ℝ)) :=
  ⟨1, 0, Fin.elim0, Fin.elim0, le_rfl, fun i ↦ i.elim0, fun _ ↦ by simp⟩

private lemma HasNonnegCosineExpansion.mono {c₁ c₂ : ℝ} {f : ℝ → ℝ}
    (hc : c₁ ≤ c₂) (hf : HasNonnegCosineExpansion c₂ f) : HasNonnegCosineExpansion c₁ f :=
  let ⟨c₀, k, c, ω, hc₀, hc_nn, hf_eq⟩ := hf; ⟨c₀, k, c, ω, hc.trans hc₀, hc_nn, hf_eq⟩

private lemma HasNonnegCosineExpansion.const_mul {a cmin : ℝ} {f : ℝ → ℝ}
    (ha : 0 ≤ a) (hf : HasNonnegCosineExpansion cmin f) :
    HasNonnegCosineExpansion (a * cmin) (fun t ↦ a * f t) := by
  rcases hf with ⟨c₀, k, c, ω, hc₀, hc_nn, hf_eq⟩
  exact ⟨a * c₀, k, fun i ↦ a * c i, ω, mul_le_mul_of_nonneg_left hc₀ ha,
    fun i ↦ mul_nonneg ha (hc_nn i), fun t ↦ by
      dsimp only; rw [hf_eq t, mul_add, Finset.mul_sum]; simp_rw [mul_assoc]⟩

private lemma HasNonnegCosineExpansion.add {c₁ c₂ : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : HasNonnegCosineExpansion c₁ f₁) (hf₂ : HasNonnegCosineExpansion c₂ f₂) :
    HasNonnegCosineExpansion (c₁ + c₂) (fun t ↦ f₁ t + f₂ t) := by
  rcases hf₁ with ⟨a₁, k₁, w₁, ν₁, ha₁, hw₁, heq₁⟩; rcases hf₂ with ⟨a₂, k₂, w₂, ν₂, ha₂, hw₂, heq₂⟩
  exact ⟨a₁ + a₂, k₁ + k₂, Fin.addCases w₁ w₂, Fin.addCases ν₁ ν₂, add_le_add ha₁ ha₂,
    fun i ↦ by induction i using Fin.addCases with
      | left j => simpa using hw₁ j | right j => simpa using hw₂ j,
    fun t ↦ by
      dsimp only; rw [heq₁ t, heq₂ t, Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]; ring⟩

private lemma HasNonnegCosineExpansion.mul_cos {f : ℝ → ℝ} (μ : ℝ)
    (hf : HasNonnegCosineExpansion 0 f) :
    HasNonnegCosineExpansion 0 (fun t ↦ f t * Real.cos (t * μ)) := by
  rcases hf with ⟨c₀, k, c, ω, hc₀, hc_nn, hf_eq⟩
  have hsingle : HasNonnegCosineExpansion 0 (fun t ↦ c₀ * Real.cos (t * μ)) :=
    ⟨0, 1, fun _ ↦ c₀, fun _ ↦ μ, le_rfl, fun _ ↦ hc₀, fun t ↦ by simp⟩
  have hpair : HasNonnegCosineExpansion 0
      (fun t ↦ (∑ i : Fin k, c i * Real.cos (t * ω i)) * Real.cos (t * μ)) :=
    ⟨0, k + k, Fin.addCases (fun i ↦ c i / 2) (fun i ↦ c i / 2),
      Fin.addCases (fun i ↦ ω i + μ) (fun i ↦ ω i - μ), le_rfl,
      fun i ↦ by cases i using Fin.addCases with
        | left j => dsimp only; rw [Fin.addCases_left]; exact div_nonneg (hc_nn j) zero_le_two
        | right j => dsimp only; rw [Fin.addCases_right]; exact div_nonneg (hc_nn j) zero_le_two,
      fun t ↦ by
        dsimp only; rw [zero_add, Fin.sum_univ_add, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [Fin.addCases_left, Fin.addCases_right]
        have htrig : Real.cos (t * (ω i + μ)) + Real.cos (t * (ω i - μ)) =
            2 * Real.cos (t * ω i) * Real.cos (t * μ) := by
          rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub]; ring
        linarith [congrArg (fun x ↦ (c i / 2) * x) htrig]⟩
  rcases hsingle.add hpair with ⟨a₀, m, w, ν, ha₀, hw, heq⟩; rw [zero_add] at ha₀
  exact ⟨a₀, m, w, ν, ha₀, hw, fun t ↦ by dsimp only; rw [hf_eq t, add_mul]; exact heq t⟩

private lemma HasNonnegCosineExpansion.mul_rieszDominanceFactor {cmin : ℝ} {f : ℝ → ℝ}
    (hcmin : 0 ≤ cmin) (μ : ℝ) (hf : HasNonnegCosineExpansion cmin f) :
    HasNonnegCosineExpansion cmin (fun t ↦ f t * rieszDominanceFactor (t * μ)) := by
  have hf0 : HasNonnegCosineExpansion 0 f := hf.mono hcmin
  have h1 : HasNonnegCosineExpansion 0 (fun t ↦ (6 / 5 : ℝ) * (f t * Real.cos (t * μ))) := by
    simpa using (hf0.mul_cos μ).const_mul (by norm_num : (0 : ℝ) ≤ 6 / 5)
  have h2 : HasNonnegCosineExpansion 0 (fun t ↦ (2 / 5 : ℝ) * (f t * Real.cos (t * (2 * μ)))) := by
    simpa using (hf0.mul_cos (2 * μ)).const_mul (by norm_num : (0 : ℝ) ≤ 2 / 5)
  rcases (hf.add h1).add h2 with ⟨c₀, k, c, ω, hc₀, hc_nn, heq⟩; rw [add_zero, add_zero] at hc₀
  exact ⟨c₀, k, c, ω, hc₀, hc_nn, fun t ↦ by
    dsimp only
    rw [show f t * rieszDominanceFactor (t * μ) = f t + (6 / 5 : ℝ) * (f t * Real.cos (t * μ)) +
        (2 / 5 : ℝ) * (f t * Real.cos (t * (2 * μ))) by
      rw [rieszDominanceFactor_def, show 2 * (t * μ) = t * (2 * μ) by ring]; ring]
    exact heq t⟩

private lemma hasNonnegCosineExpansion_rieszProductResonator (M : Finset ℕ) (lam : ℕ → ℝ) :
    HasNonnegCosineExpansion 1 (rieszProductResonator M lam) := by
  classical
  induction M using Finset.induction_on with
  | empty =>
    rw [show rieszProductResonator ∅ lam = fun _ ↦ (1 : ℝ) by ext t; simp]
    exact hasNonnegCosineExpansion_one
  | @insert m s hm ih =>
    rcases ih.mul_rieszDominanceFactor zero_le_one (lam m) with ⟨c₀, k, c, ω, hc₀, hc_nn, heq⟩
    exact ⟨c₀, k, c, ω, hc₀, hc_nn, fun t ↦ by
      rw [rieszProductResonator_def, Finset.prod_insert hm, mul_comm, ← rieszProductResonator_def]
      exact heq t⟩

private noncomputable def gaussDensity (σ t : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-t ^ 2 / (2 * σ ^ 2))

private lemma integrable_gaussDensity {σ : ℝ} (hσ : 0 < σ) : Integrable (gaussDensity σ) := by
  rw [show gaussDensity σ = fun s : ℝ ↦
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(2 * σ ^ 2)⁻¹ * s ^ 2) by
    ext s; dsimp only [gaussDensity]; congr 2; ring]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

private lemma integrable_cos_mul_gaussian {σ : ℝ} (hσ : 0 < σ) (ω : ℝ) :
    Integrable (fun t : ℝ ↦ Real.cos (t * ω) * gaussDensity σ t) :=
  (integrable_gaussDensity hσ).mono' (by unfold gaussDensity; fun_prop) (ae_of_all _ fun t ↦ by
    have hc : 0 < gaussDensity σ t := by dsimp only [gaussDensity]; positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hc]
    exact mul_le_of_le_one_left hc.le (Real.abs_cos_le_one (t * ω)))

private lemma integral_cos_mul_gaussian {σ : ℝ} (hσ : 0 < σ) (ω : ℝ) :
    ∫ t : ℝ, Real.cos (t * ω) * gaussDensity σ t = Real.exp (-σ ^ 2 * ω ^ 2 / 2) := by
  let b : ℝ := (2 * σ ^ 2)⁻¹
  have hb_re : 0 < (b : ℂ).re := by rw [Complex.ofReal_re]; dsimp only [b]; positivity
  have hint_c : Integrable (fun x : ℝ ↦
      Complex.exp (Complex.I * (ω : ℂ) * x) * Complex.exp (-(b : ℂ) * x ^ 2)) := by
    rw [show (fun x : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * x) * Complex.exp (-(b : ℂ) * x ^ 2)) =
      fun x : ℝ ↦ Complex.exp (-(b : ℂ) * x ^ 2 + (Complex.I * (ω : ℂ)) * x + 0) by
      ext x; rw [← Complex.exp_add]; ring_nf]
    exact integrable_cexp_quadratic hb_re (Complex.I * (ω : ℂ)) 0
  have hre_lhs : (∫ x : ℝ,
      Complex.exp (Complex.I * (ω : ℂ) * x) * Complex.exp (-(b : ℂ) * x ^ 2)).re =
      ∫ x : ℝ, Real.cos (x * ω) * Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
    rw [← RCLike.re_eq_complex_re, ← integral_re hint_c]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    rw [RCLike.re_eq_complex_re,
      show Complex.exp (Complex.I * (ω : ℂ) * x) = Complex.exp (((x * ω : ℝ) : ℂ) * Complex.I) by
        congr 1; push_cast; ring,
      show Complex.exp (-(b : ℂ) * x ^ 2) = ((Real.exp (-x ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) by
        rw [Complex.ofReal_exp]; congr 1; dsimp only [b]; push_cast; ring,
      Complex.exp_mul_I, add_mul, Complex.add_re, ← Complex.ofReal_cos, ← Complex.ofReal_mul,
      Complex.ofReal_re, ← Complex.ofReal_sin, mul_right_comm (_ : ℂ) Complex.I _,
      ← Complex.ofReal_mul, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  have hre_rhs : (((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) *
      Complex.exp (-(ω : ℂ) ^ 2 / (4 * (b : ℂ)))).re =
      Real.sqrt (2 * Real.pi) * σ * Real.exp (-σ ^ 2 * ω ^ 2 / 2) := by
    rw [show (Real.pi : ℂ) / (b : ℂ) = ((2 * Real.pi * σ ^ 2 : ℝ) : ℂ) by
        dsimp only [b]; push_cast; field_simp [hσ.ne'],
      show ((2 * Real.pi * σ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
          ((Real.sqrt (2 * Real.pi) * σ : ℝ) : ℂ) by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
          Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le],
      show Complex.exp (-(ω : ℂ) ^ 2 / (4 * (b : ℂ))) =
        ((Real.exp (-σ ^ 2 * ω ^ 2 / 2) : ℝ) : ℂ) by
        rw [Complex.ofReal_exp]; congr 1; dsimp only [b]; push_cast; field_simp [hσ.ne']; ring,
      ← Complex.ofReal_mul, Complex.ofReal_re, mul_assoc]
  rw [show ∫ t : ℝ, Real.cos (t * ω) * gaussDensity σ t = (Real.sqrt (2 * Real.pi) * σ)⁻¹ *
      ∫ t : ℝ, Real.cos (t * ω) * Real.exp (-t ^ 2 / (2 * σ ^ 2)) by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun t ↦ by dsimp only [gaussDensity]; ring),
    ← hre_lhs, fourierIntegral_gaussian hb_re (ω : ℂ), hre_rhs]
  have hne : Real.sqrt (2 * Real.pi) * σ ≠ 0 := by positivity
  field_simp [hne]

private lemma integrable_mul_gaussian_of_hasNonnegCosineExpansion {σ cmin : ℝ} (hσ : 0 < σ)
    {f : ℝ → ℝ} (hf : HasNonnegCosineExpansion cmin f) :
    Integrable (fun t : ℝ ↦ f t * gaussDensity σ t) := by
  rcases hf with ⟨c₀, k, c, ω, _, _, hf_eq⟩
  rw [show (fun t : ℝ ↦ f t * gaussDensity σ t) =
      fun t : ℝ ↦ c₀ * (Real.cos (t * 0) * gaussDensity σ t) +
        ∑ i : Fin k, c i * (Real.cos (t * ω i) * gaussDensity σ t) by
    ext t; rw [hf_eq t, mul_zero, Real.cos_zero, one_mul, add_mul, Finset.sum_mul]
    simp_rw [mul_assoc]]
  exact ((integrable_cos_mul_gaussian hσ 0).const_mul c₀).add
    (integrable_finsetSum Finset.univ fun i _ ↦ (integrable_cos_mul_gaussian hσ (ω i)).const_mul _)

private lemma le_integral_mul_gaussian_of_hasNonnegCosineExpansion {σ cmin : ℝ} (hσ : 0 < σ)
    {f : ℝ → ℝ} (hf : HasNonnegCosineExpansion cmin f) :
    cmin ≤ ∫ t : ℝ, f t * gaussDensity σ t := by
  rcases hf with ⟨c₀, k, c, ω, hc₀, hc_nn, hf_eq⟩
  have hint_sum : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      Integrable (fun t : ℝ ↦ c i * (Real.cos (t * ω i) * gaussDensity σ t)) :=
    fun i _ ↦ (integrable_cos_mul_gaussian hσ (ω i)).const_mul (c i)
  rw [show (fun t : ℝ ↦ f t * gaussDensity σ t) =
      fun t : ℝ ↦ c₀ * (Real.cos (t * 0) * gaussDensity σ t) +
        ∑ i : Fin k, c i * (Real.cos (t * ω i) * gaussDensity σ t) by
      ext t; rw [hf_eq t, mul_zero, Real.cos_zero, one_mul, add_mul, Finset.sum_mul]
      simp_rw [mul_assoc],
    integral_add ((integrable_cos_mul_gaussian hσ 0).const_mul c₀)
      (integrable_finsetSum Finset.univ hint_sum),
    integral_const_mul, integral_cos_mul_gaussian hσ 0, integral_finsetSum Finset.univ hint_sum]
  simp only [mul_zero, zero_div, Real.exp_zero, mul_one, zero_pow two_ne_zero]
  have hsum_nn : 0 ≤ ∑ i : Fin k, ∫ t : ℝ, c i * (Real.cos (t * ω i) * gaussDensity σ t) :=
    Finset.sum_nonneg fun i _ ↦ by
      rw [integral_const_mul, integral_cos_mul_gaussian hσ (ω i)]
      exact mul_nonneg (hc_nn i) (Real.exp_nonneg _)
  linarith

/-- Integrability of `rieszProductResonator M lam` against the centered Gaussian density of
standard deviation $\sigma > 0$. -/
theorem integrable_rieszProductResonator_mul_gaussian {σ : ℝ} (hσ : 0 < σ)
    (M : Finset ℕ) (lam : ℕ → ℝ) :
    Integrable (fun t : ℝ ↦ rieszProductResonator M lam t *
      ((Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-t ^ 2 / (2 * σ ^ 2)))) :=
  integrable_mul_gaussian_of_hasNonnegCosineExpansion hσ
    (hasNonnegCosineExpansion_rieszProductResonator M lam)

/-- Gaussian normalization lower bound
$\int_{\mathbb{R}} P_{\mathcal{M}}(t) w_\sigma(t)\,\mathrm{d}t \ge 1$ for every $\sigma > 0$. -/
theorem one_le_integral_rieszProductResonator_mul_gaussian {σ : ℝ} (hσ : 0 < σ)
    (M : Finset ℕ) (lam : ℕ → ℝ) :
    1 ≤ ∫ t : ℝ, rieszProductResonator M lam t *
      ((Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-t ^ 2 / (2 * σ ^ 2))) :=
  le_integral_mul_gaussian_of_hasNonnegCosineExpansion hσ
    (hasNonnegCosineExpansion_rieszProductResonator M lam)

/-- Nonnegativity of all Gaussian cosine moments
$\int_{\mathbb{R}} P_{\mathcal{M}}(t)\cos(t\omega) w_\sigma(t)\,\mathrm{d}t \ge 0$ for $\sigma > 0$
and $\omega \in \mathbb{R}$. -/
theorem integral_rieszProductResonator_mul_cos_mul_gaussian_nonneg {σ : ℝ} (hσ : 0 < σ)
    (M : Finset ℕ) (lam : ℕ → ℝ) (ω : ℝ) :
    0 ≤ ∫ t : ℝ, rieszProductResonator M lam t * Real.cos (t * ω) *
      ((Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-t ^ 2 / (2 * σ ^ 2))) :=
  le_integral_mul_gaussian_of_hasNonnegCosineExpansion hσ
    (((hasNonnegCosineExpansion_rieszProductResonator M lam).mono zero_le_one).mul_cos ω)

/-- Gaussian cosine-dominance inequality: for every $\sigma > 0$ and $m_0 \in \mathcal{M}$,
$\frac{3}{5} \int_{\mathbb{R}} P_{\mathcal{M}}(t) w_\sigma(t)\,\mathrm{d}t \le
\int_{\mathbb{R}} P_{\mathcal{M}}(t)\cos(t\lambda_{m_0}) w_\sigma(t)\,\mathrm{d}t$. -/
theorem three_div_five_mul_integral_le_integral_rieszProductResonator_mul_cos {σ : ℝ} (hσ : 0 < σ)
    {M : Finset ℕ} (lam : ℕ → ℝ) {m₀ : ℕ} (hm₀ : m₀ ∈ M) :
    (3 / 5 : ℝ) * (∫ t : ℝ, rieszProductResonator M lam t *
      ((Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-t ^ 2 / (2 * σ ^ 2)))) ≤
      ∫ t : ℝ, rieszProductResonator M lam t * Real.cos (t * lam m₀) *
        ((Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-t ^ 2 / (2 * σ ^ 2))) := by
  classical
  have hdiff_exp : HasNonnegCosineExpansion 0 (fun t ↦
      rieszProductResonator M lam t * Real.cos (t * lam m₀) -
        (3 / 5 : ℝ) * rieszProductResonator M lam t) := by
    have hQ0 := (hasNonnegCosineExpansion_rieszProductResonator (M.erase m₀) lam).mono zero_le_one
    have h1 : HasNonnegCosineExpansion 0 (fun t ↦
        (12 / 25 : ℝ) * (rieszProductResonator (M.erase m₀) lam t * Real.cos (t * lam m₀))) := by
      simpa using (hQ0.mul_cos (lam m₀)).const_mul (by norm_num : (0 : ℝ) ≤ 12 / 25)
    have h2 : HasNonnegCosineExpansion 0 (fun t ↦ (9 / 25 : ℝ) *
        (rieszProductResonator (M.erase m₀) lam t * Real.cos (t * (2 * lam m₀)))) := by
      simpa using (hQ0.mul_cos (2 * lam m₀)).const_mul (by norm_num : (0 : ℝ) ≤ 9 / 25)
    have h3 : HasNonnegCosineExpansion 0 (fun t ↦ (1 / 5 : ℝ) *
        (rieszProductResonator (M.erase m₀) lam t * Real.cos (t * (3 * lam m₀)))) := by
      simpa using (hQ0.mul_cos (3 * lam m₀)).const_mul (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rcases (h1.add h2).add h3 with ⟨c₀, k, c, ω, hc₀, hc_nn, heq⟩; rw [add_zero, add_zero] at hc₀
    refine ⟨c₀, k, c, ω, hc₀, hc_nn, fun t ↦ ?_⟩
    have hdom := rieszDominanceFactor_mul_cos_sub (t * lam m₀)
    rw [show 2 * (t * lam m₀) = t * (2 * lam m₀) by ring,
      show 3 * (t * lam m₀) = t * (3 * lam m₀) by ring] at hdom
    dsimp only
    calc _ = rieszProductResonator (M.erase m₀) lam t *
            (rieszDominanceFactor (t * lam m₀) * Real.cos (t * lam m₀) -
              3 / 5 * rieszDominanceFactor (t * lam m₀)) := by
          rw [rieszProductResonator_def M, ← Finset.prod_erase_mul M _ hm₀,
            ← rieszProductResonator_def]; ring
      _ = _ := by rw [← heq t, hdom]; ring
  have hint_pos := le_integral_mul_gaussian_of_hasNonnegCosineExpansion hσ hdiff_exp
  have hint2 : Integrable (fun t : ℝ ↦ (3 / 5 : ℝ) *
      (rieszProductResonator M lam t * gaussDensity σ t)) :=
    (integrable_rieszProductResonator_mul_gaussian hσ M lam).const_mul (3 / 5)
  rw [show (fun t : ℝ ↦ (rieszProductResonator M lam t * Real.cos (t * lam m₀) -
        (3 / 5 : ℝ) * rieszProductResonator M lam t) * gaussDensity σ t) =
      fun t : ℝ ↦ rieszProductResonator M lam t * Real.cos (t * lam m₀) * gaussDensity σ t -
        (3 / 5 : ℝ) * (rieszProductResonator M lam t * gaussDensity σ t) by ext t; ring,
    integral_sub (integrable_mul_gaussian_of_hasNonnegCosineExpansion hσ
        (((hasNonnegCosineExpansion_rieszProductResonator M lam).mono zero_le_one).mul_cos
          (lam m₀))) hint2,
    integral_const_mul] at hint_pos
  have hint_pos' : 0 ≤ (∫ t : ℝ, rieszProductResonator M lam t * Real.cos (t * lam m₀) *
      ((Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-t ^ 2 / (2 * σ ^ 2)))) -
      (3 / 5 : ℝ) * ∫ t : ℝ, rieszProductResonator M lam t *
        ((Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-t ^ 2 / (2 * σ ^ 2))) := hint_pos
  linarith

/-! ### 3. Rescaled Fejér Bandwidth Kernel -/

/-- The rescaled Fejér bandwidth kernel $K_\alpha(u) = \frac{\sin^2(2\alpha u)}{2\pi\alpha u^2}$
for $u \ne 0$ and $\frac{2\alpha}{\pi}$ at $u = 0$. -/
noncomputable def fejerBandwidthKernel (α u : ℝ) : ℝ :=
  if u = 0 then 2 * α / Real.pi else Real.sin (2 * α * u) ^ 2 / (2 * Real.pi * α * u ^ 2)

/-- Unfolding equation for `PaperLib.AnalyticNumberTheory.fejerBandwidthKernel`. -/
theorem fejerBandwidthKernel_def (α u : ℝ) :
    fejerBandwidthKernel α u = if u = 0 then 2 * α / Real.pi
      else Real.sin (2 * α * u) ^ 2 / (2 * Real.pi * α * u ^ 2) := by rfl

@[simp, grind =]
theorem fejerBandwidthKernel_zero_right (α : ℝ) : fejerBandwidthKernel α 0 = 2 * α / Real.pi := by
  simp [fejerBandwidthKernel_def]

/-- Away from $u = 0$, `fejerBandwidthKernel α u` evaluates to
$\sin^2(2\alpha u) / (2\pi\alpha u^2)$. -/
theorem fejerBandwidthKernel_of_ne_zero (α : ℝ) {u : ℝ} (hu : u ≠ 0) :
    fejerBandwidthKernel α u = Real.sin (2 * α * u) ^ 2 / (2 * Real.pi * α * u ^ 2) :=
  ite_eq_right hu

@[simp, grind =]
theorem fejerBandwidthKernel_neg_right (α u : ℝ) :
    fejerBandwidthKernel α (-u) = fejerBandwidthKernel α u := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [fejerBandwidthKernel_of_ne_zero α (neg_ne_zero.mpr hu),
      fejerBandwidthKernel_of_ne_zero α hu, mul_neg, Real.sin_neg, neg_sq, neg_sq]

/-- For $\alpha \ne 0$, `fejerBandwidthKernel α u` coincides everywhere with
$\frac{2\alpha}{\pi}\,\mathrm{sinc}(2\alpha u)^2$. -/
theorem fejerBandwidthKernel_eq_mul_sinc_sq {α : ℝ} (hα : α ≠ 0) (u : ℝ) :
    fejerBandwidthKernel α u = 2 * α / Real.pi * Real.sinc (2 * α * u) ^ 2 := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [fejerBandwidthKernel_of_ne_zero α hu,
      Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hα) hu)]
    field_simp [hα, hu, Real.pi_ne_zero]

/-- Nonnegativity of `fejerBandwidthKernel α` on $\mathbb{R}$ when $0 < \alpha$. -/
theorem fejerBandwidthKernel_nonneg {α : ℝ} (hα : 0 < α) (u : ℝ) :
    0 ≤ fejerBandwidthKernel α u := by
  rw [fejerBandwidthKernel_eq_mul_sinc_sq hα.ne']; positivity

/-- Continuity of `fejerBandwidthKernel α` on $\mathbb{R}$ when $0 < \alpha$. -/
theorem continuous_fejerBandwidthKernel {α : ℝ} (hα : 0 < α) :
    Continuous (fejerBandwidthKernel α) := by
  rw [show fejerBandwidthKernel α = fun u : ℝ ↦ 2 * α / Real.pi * Real.sinc (2 * α * u) ^ 2 by
    ext u; exact fejerBandwidthKernel_eq_mul_sinc_sq hα.ne' u]
  fun_prop

private lemma integrableOn_Ioi_inv_sq_and_integral {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun u : ℝ ↦ (u ^ 2)⁻¹) (Set.Ioi R) ∧ ∫ u in Set.Ioi R, (u ^ 2)⁻¹ = R⁻¹ := by
  have hderiv : ∀ u ∈ Set.Ici R, HasDerivAt (fun s : ℝ ↦ -s⁻¹) ((u ^ 2)⁻¹) u := fun u hu ↦ by
    convert (hasDerivAt_inv (lt_of_lt_of_le hR hu).ne').neg using 1; ring
  have hnn : ∀ u ∈ Set.Ioi R, (0 : ℝ) ≤ (u ^ 2)⁻¹ := fun u _ ↦ inv_nonneg.mpr (sq_nonneg u)
  have htend : Tendsto (fun s : ℝ ↦ -s⁻¹) atTop (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend, by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend]; ring⟩

/-- Lebesgue integrability of `fejerBandwidthKernel α` on $\mathbb{R}$ when $0 < \alpha$. -/
theorem integrable_fejerBandwidthKernel {α : ℝ} (hα : 0 < α) :
    Integrable (fejerBandwidthKernel α) := by
  have hcont := continuous_fejerBandwidthKernel hα
  have hint_right : IntegrableOn (fejerBandwidthKernel α) (Set.Ioi 1) :=
    ((integrableOn_Ioi_inv_sq_and_integral zero_lt_one).1.const_mul (2 * Real.pi * α)⁻¹).mono'
      hcont.aestronglyMeasurable.restrict ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (fejerBandwidthKernel_nonneg hα u),
          fejerBandwidthKernel_of_ne_zero α (lt_trans zero_lt_one hu).ne']
        calc Real.sin (2 * α * u) ^ 2 / (2 * Real.pi * α * u ^ 2)
            ≤ 1 / (2 * Real.pi * α * u ^ 2) := by gcongr; exact Real.sin_sq_le_one _
          _ = (2 * Real.pi * α)⁻¹ * (u ^ 2)⁻¹ := by field_simp)
  have hint_left : IntegrableOn (fejerBandwidthKernel α) (Set.Iio (-1)) := by
    have hneg := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (f := fejerBandwidthKernel α) (s := Set.Ioi (1 : ℝ))
      (Homeomorph.neg ℝ).measurableEmbedding).mpr hint_right
    rw [show ((fun x : ℝ ↦ -x) ⁻¹' Set.Ioi (1 : ℝ)) = Set.Iio (-1 : ℝ) by ext u; simp [lt_neg]]
      at hneg
    simpa only [Function.comp_def, fejerBandwidthKernel_neg_right] using hneg
  rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Iio (-1) ∪ Set.Icc (-1) 1 ∪ Set.Ioi 1 by
    ext u; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, true_iff]
    exact (lt_or_ge u (-1)).elim (fun h1 ↦ Or.inl (Or.inl h1)) fun h1 ↦
      (le_or_gt u 1).elim (fun h2 ↦ Or.inl (Or.inr ⟨h1, h2⟩)) Or.inr]
  exact (hint_left.union (hcont.continuousOn.integrableOn_compact isCompact_Icc)).union hint_right

/-- Tail concentration bound $\int_{|u| > R} K_\alpha(u)\,\mathrm{d}u \le (\pi \alpha R)^{-1}$ for
all $\alpha > 0$ and $R > 0$. -/
theorem setIntegral_abs_gt_fejerBandwidthKernel_le {α R : ℝ} (hα : 0 < α) (hR : 0 < R) :
    ∫ u in {u : ℝ | R < |u|}, fejerBandwidthKernel α u ≤ (Real.pi * α * R)⁻¹ := by
  have hset : {u : ℝ | R < |u|} = Set.Iio (-R) ∪ Set.Ioi R := by
    ext u; simp only [Set.mem_ofPred_eq, lt_abs, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    constructor <;> rintro (h | h) <;> [exact Or.inr h; exact Or.inl (by linarith);
      exact Or.inr (by linarith); exact Or.inl h]
  have hdisj : Disjoint (Set.Iio (-R)) (Set.Ioi R) :=
    Set.disjoint_left.mpr fun u h1 h2 ↦ by linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]
  have hint := integrable_fejerBandwidthKernel hα
  rw [hset, setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn,
    show (∫ u in Set.Iio (-R), fejerBandwidthKernel α u) =
      ∫ u in Set.Ioi R, fejerBandwidthKernel α u by
      rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi]
      simp only [fejerBandwidthKernel_neg_right]]
  obtain ⟨hinv_int, hinv_val⟩ := integrableOn_Ioi_inv_sq_and_integral hR
  have hright : (∫ u in Set.Ioi R, fejerBandwidthKernel α u) ≤ (2 * Real.pi * α * R)⁻¹ := by
    calc _ ≤ ∫ u in Set.Ioi R, (2 * Real.pi * α)⁻¹ * (u ^ 2)⁻¹ :=
          setIntegral_mono_on hint.integrableOn (hinv_int.const_mul _) measurableSet_Ioi
            fun u hu ↦ by
              rw [fejerBandwidthKernel_of_ne_zero α (lt_trans hR hu).ne']
              calc Real.sin (2 * α * u) ^ 2 / (2 * Real.pi * α * u ^ 2)
                  ≤ 1 / (2 * Real.pi * α * u ^ 2) := by gcongr; exact Real.sin_sq_le_one _
                _ = (2 * Real.pi * α)⁻¹ * (u ^ 2)⁻¹ := by field_simp
      _ = (2 * Real.pi * α)⁻¹ * R⁻¹ := by rw [integral_const_mul, hinv_val]
      _ = (2 * Real.pi * α * R)⁻¹ := by field_simp
  calc _ ≤ (2 * Real.pi * α * R)⁻¹ + (2 * Real.pi * α * R)⁻¹ := add_le_add hright hright
    _ = (Real.pi * α * R)⁻¹ := by field_simp; ring

private lemma fourier_indicator_Icc_symm {b : ℝ} (hb : 0 < b) (u : ℝ) :
    𝓕 ((Set.Icc (-b) b).indicator (1 : ℝ → ℂ)) u =
      ((2 * b * Real.sinc (2 * Real.pi * b * u) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul,
    show (fun x : ℝ ↦ Complex.exp (↑(-2 * Real.pi * x * u) * Complex.I) •
        (Set.Icc (-b) b).indicator (1 : ℝ → ℂ) x) = (Set.Icc (-b) b).indicator (fun x : ℝ ↦
          Complex.exp (((-2 * Real.pi * u * x : ℝ) : ℂ) * Complex.I)) by
      ext x; by_cases hx : x ∈ Set.Icc (-b) b
      · simp only [Set.indicator_of_mem hx, Pi.one_apply, smul_eq_mul, mul_one]; congr 2; ring_nf
      · simp [Set.indicator_of_notMem hx],
    integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -b ≤ b)]
  simp_rw [show ∀ x : ℝ, Complex.exp (((-2 * Real.pi * u * x : ℝ) : ℂ) * Complex.I) =
      (Real.cos (2 * Real.pi * u * x) : ℂ) - Complex.I * (Real.sin (2 * Real.pi * u * x) : ℂ) from
    fun x ↦ by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        show -2 * Real.pi * u * x = -(2 * Real.pi * u * x) by ring,
        Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal]
  have hsin : ∫ x in (-b)..b, Real.sin (2 * Real.pi * u * x) = 0 := by
    have := intervalIntegral.integral_comp_neg (fun x : ℝ ↦ Real.sin (2 * Real.pi * u * x))
      (a := -b) (b := b)
    simp only [neg_neg, mul_neg, Real.sin_neg, intervalIntegral.integral_neg] at this; linarith
  rw [hsin, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ x * Real.sinc (2 * Real.pi * u * x))
      (fun x _ ↦ Real.hasDerivAt_mul_sinc_mul (2 * Real.pi * u) x)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    mul_neg, Real.sinc_neg, show 2 * Real.pi * u * b = 2 * Real.pi * b * u by ring,
    Complex.ofReal_zero, mul_zero, sub_zero]
  push_cast; ring

private lemma integral_fejerBandwidthKernel_mul_cos {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) :
    ∫ u : ℝ, fejerBandwidthKernel α u * Real.cos (u * lam) = max 0 (1 - lam / (4 * α)) := by
  let b : ℝ := α / Real.pi; let ξ : ℝ := lam / (2 * Real.pi)
  have hb : 0 < b := div_pos hα Real.pi_pos
  let f : ℝ → ℂ := (Set.Icc (-b) b).indicator 1
  let g : ℝ → ℂ := (Set.Icc (-b + ξ) (b + ξ)).indicator 1
  have hf₁ : Integrable f :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hg₁ : Integrable g :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hf₂ : MemLp f 2 :=
    memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet 1 (Or.inr measure_Icc_lt_top.ne)
  have hg₂ : MemLp g 2 :=
    memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet 1 (Or.inr measure_Icc_lt_top.ne)
  have hFg : ∀ u : ℝ, 𝓕 g u = Complex.exp (((-(u * lam) : ℝ) : ℂ) * Complex.I) * 𝓕 f u := fun u ↦ by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← integral_add_right_eq_self
        (fun x : ℝ ↦ Complex.exp (((-2 * Real.pi * x * u : ℝ) : ℂ) * Complex.I) • g x) ξ,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hshift : g (x + ξ) = f x := by
      simp only [f, g, Set.indicator, Set.mem_Icc]
      split_ifs with h1 h2 h2 <;> [rfl; exact absurd ⟨by linarith [h1.1], by linarith [h1.2]⟩ h2;
        exact absurd ⟨by linarith [h2.1], by linarith [h2.2]⟩ h1; rfl]
    dsimp only; rw [hshift, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2; dsimp only [ξ]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi]; ring
  have hFf : ∀ u : ℝ, 𝓕 f u = ((2 * α / Real.pi * Real.sinc (2 * α * u) : ℝ) : ℂ) := fun u ↦ by
    rw [fourier_indicator_Icc_symm hb u]; congr 1; dsimp only [b]; field_simp [Real.pi_ne_zero]
  have hre := congrArg RCLike.re (Lp.inner_fourier_eq (hf₂.toLp f) (hg₂.toLp g))
  have hlhs_ae : (fun u : ℝ ↦ inner ℂ ((𝓕 (hf₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) u)
      ((𝓕 (hg₂.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) u)) =ᵐ[volume]
      fun u : ℝ ↦ inner ℂ (𝓕 f u) (𝓕 g u) :=
    (hf₁.coeFn_fourier_toLp hf₂).mp ((hg₁.coeFn_fourier_toLp hg₂).mono fun u hu₂ hu₁ ↦ by
      dsimp only; rw [hu₁, hu₂])
  have hrhs_ae : (fun x : ℝ ↦ inner ℂ ((hf₂.toLp f) x) ((hg₂.toLp g) x)) =ᵐ[volume]
      fun x : ℝ ↦ inner ℂ (f x) (g x) :=
    hf₂.coeFn_toLp.mp (hg₂.coeFn_toLp.mono fun x hx₂ hx₁ ↦ by dsimp only; rw [hx₁, hx₂])
  rw [L2.inner_def, L2.inner_def, integral_congr_ae hlhs_ae, integral_congr_ae hrhs_ae] at hre
  have hlhs_re : RCLike.re (∫ u : ℝ, inner ℂ (𝓕 f u) (𝓕 g u)) =
      2 * α / Real.pi * ∫ u : ℝ, fejerBandwidthKernel α u * Real.cos (u * lam) := by
    have hint_c : Integrable (fun u : ℝ ↦
        ((2 * α / Real.pi * fejerBandwidthKernel α u : ℝ) : ℂ) *
          Complex.exp (((-(u * lam) : ℝ) : ℂ) * Complex.I)) :=
      ((integrable_fejerBandwidthKernel hα).const_mul (2 * α / Real.pi)).mono'
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_fejerBandwidthKernel hα))).aestronglyMeasurable.mul
          (by fun_prop)) (ae_of_all _ fun u ↦ by
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
                (fejerBandwidthKernel_nonneg hα u))])
    rw [show (fun u : ℝ ↦ inner ℂ (𝓕 f u) (𝓕 g u)) =
          fun u : ℝ ↦ ((2 * α / Real.pi * fejerBandwidthKernel α u : ℝ) : ℂ) *
            Complex.exp (((-(u * lam) : ℝ) : ℂ) * Complex.I) by
        ext u; rw [hFg u, hFf u, RCLike.inner_apply, Complex.conj_ofReal,
          fejerBandwidthKernel_eq_mul_sinc_sq hα.ne' u]; push_cast; ring_nf,
      ← integral_re hint_c, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only
    rw [RCLike.re_eq_complex_re, Complex.exp_mul_I, mul_add, Complex.add_re,
      ← Complex.ofReal_cos, ← Complex.ofReal_mul, Complex.ofReal_re, ← Complex.ofReal_sin,
      ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, add_zero, Real.cos_neg]; ring
  have hrhs_re : RCLike.re (∫ x : ℝ, inner ℂ (f x) (g x)) =
      2 * α / Real.pi * max 0 (1 - lam / (4 * α)) := by
    rw [show (fun x : ℝ ↦ inner ℂ (f x) (g x)) =
          fun x : ℝ ↦ (((Set.Icc (-b + ξ) b).indicator (fun _ : ℝ ↦ (1 : ℝ)) x : ℝ) : ℂ) by
        ext x; simp only [f, g, RCLike.inner_apply]
        have hξ_nn : 0 ≤ ξ := div_nonneg hlam Real.two_pi_pos.le
        by_cases hx_lo : -b + ξ ≤ x
        · by_cases hx_hi : x ≤ b
          · have hx1 : x ∈ Set.Icc (-b) b := ⟨by linarith, hx_hi⟩
            have hx2 : x ∈ Set.Icc (-b + ξ) (b + ξ) := ⟨hx_lo, by linarith⟩
            have hx3 : x ∈ Set.Icc (-b + ξ) b := ⟨hx_lo, hx_hi⟩
            rw [Set.indicator_of_mem hx1, Set.indicator_of_mem hx2, Set.indicator_of_mem hx3]; simp
          · rw [Set.indicator_of_notMem (fun h ↦ hx_hi h.2 : x ∉ Set.Icc (-b) b),
              Set.indicator_of_notMem (fun h ↦ hx_hi h.2 : x ∉ Set.Icc (-b + ξ) b)]; simp
        · rw [Set.indicator_of_notMem (fun h ↦ hx_lo h.1 : x ∉ Set.Icc (-b + ξ) (b + ξ)),
            Set.indicator_of_notMem (fun h ↦ hx_lo h.1 : x ∉ Set.Icc (-b + ξ) b)]; simp,
      integral_complex_ofReal, RCLike.re_eq_complex_re, Complex.ofReal_re,
      integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc, max_comm,
      show b - (-b + ξ) = 2 * α / Real.pi * (1 - lam / (4 * α)) by
        dsimp only [b, ξ]; field_simp [hα.ne', Real.pi_ne_zero]; ring,
      mul_max_of_nonneg _ _ (by positivity : 0 ≤ 2 * α / Real.pi), mul_zero]
  rw [hlhs_re, hrhs_re] at hre
  exact mul_left_cancel₀ (by positivity : 2 * α / Real.pi ≠ 0) hre

/-- Unit total mass $\int_{\mathbb{R}} K_\alpha(u)\,\mathrm{d}u = 1$ for every $\alpha > 0$. -/
theorem integral_fejerBandwidthKernel {α : ℝ} (hα : 0 < α) :
    ∫ u : ℝ, fejerBandwidthKernel α u = 1 := by
  simpa using integral_fejerBandwidthKernel_mul_cos hα le_rfl

/-- Shifted cosine transform of `fejerBandwidthKernel α`: for $\alpha > 0$, $\lambda \ge 0$, and
$t_0 \in \mathbb{R}$,
$\int_{\mathbb{R}} K_\alpha(u)\cos((t_0 + u)\lambda)\,\mathrm{d}u =
\max(0, 1 - \lambda / (4\alpha))\cos(t_0\lambda)$. -/
theorem integral_fejerBandwidthKernel_mul_cos_add {α : ℝ} (t₀ : ℝ) {lam : ℝ}
    (hα : 0 < α) (hlam : 0 ≤ lam) :
    ∫ u : ℝ, fejerBandwidthKernel α u * Real.cos ((t₀ + u) * lam) =
      max 0 (1 - lam / (4 * α)) * Real.cos (t₀ * lam) := by
  have hint_cos : Integrable (fun u : ℝ ↦
      Real.cos (t₀ * lam) * (fejerBandwidthKernel α u * Real.cos (u * lam))) :=
    ((integrable_fejerBandwidthKernel hα).mono'
      ((continuous_fejerBandwidthKernel hα).aestronglyMeasurable.mul (by fun_prop))
      (ae_of_all _ fun u ↦ by
        change |fejerBandwidthKernel α u * Real.cos (u * lam)| ≤ fejerBandwidthKernel α u
        rw [abs_mul, abs_of_nonneg (fejerBandwidthKernel_nonneg hα u)]
        exact mul_le_of_le_one_right (fejerBandwidthKernel_nonneg hα u)
          (Real.abs_cos_le_one _))).const_mul _
  have hint_sin : Integrable (fun u : ℝ ↦
      Real.sin (t₀ * lam) * (fejerBandwidthKernel α u * Real.sin (u * lam))) :=
    ((integrable_fejerBandwidthKernel hα).mono'
      ((continuous_fejerBandwidthKernel hα).aestronglyMeasurable.mul (by fun_prop))
      (ae_of_all _ fun u ↦ by
        change |fejerBandwidthKernel α u * Real.sin (u * lam)| ≤ fejerBandwidthKernel α u
        rw [abs_mul, abs_of_nonneg (fejerBandwidthKernel_nonneg hα u)]
        exact mul_le_of_le_one_right (fejerBandwidthKernel_nonneg hα u)
          (Real.abs_sin_le_one _))).const_mul _
  have hodd : ∫ u : ℝ, fejerBandwidthKernel α u * Real.sin (u * lam) = 0 := by
    have := integral_neg_eq_self (fun u : ℝ ↦ fejerBandwidthKernel α u * Real.sin (u * lam)) volume
    simp only [fejerBandwidthKernel_neg_right, neg_mul, Real.sin_neg, mul_neg, integral_neg] at this
    linarith
  rw [show (fun u : ℝ ↦ fejerBandwidthKernel α u * Real.cos ((t₀ + u) * lam)) =
      fun u : ℝ ↦ Real.cos (t₀ * lam) * (fejerBandwidthKernel α u * Real.cos (u * lam)) -
        Real.sin (t₀ * lam) * (fejerBandwidthKernel α u * Real.sin (u * lam)) by
      ext u; rw [add_mul, Real.cos_add]; ring,
    integral_sub hint_cos hint_sin, integral_const_mul, integral_const_mul,
    integral_fejerBandwidthKernel_mul_cos hα hlam, hodd, mul_zero, sub_zero, mul_comm]

/-! ### 4. Finite-Window Cosine Resonance Theorem, Sharpness, and Non-Vacuity -/

private lemma setIntegral_abs_gt_gaussian_le {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) :
    ∫ t in {t : ℝ | L < |t|}, gaussDensity σ t ≤
      2 * (σ / (Real.sqrt (2 * Real.pi) * L)) * Real.exp (-L ^ 2 / (2 * σ ^ 2)) := by
  have hbase := integrable_gaussDensity hσ
  have hset : {t : ℝ | L < |t|} = Set.Iio (-L) ∪ Set.Ioi L := by
    ext t; simp only [Set.mem_ofPred_eq, lt_abs, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    constructor <;> rintro (h | h) <;> [exact Or.inr h; exact Or.inl (by linarith);
      exact Or.inr (by linarith); exact Or.inl h]
  have hdisj : Disjoint (Set.Iio (-L)) (Set.Ioi L) :=
    Set.disjoint_left.mpr fun t h1 h2 ↦ by linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]
  rw [hset, setIntegral_union hdisj measurableSet_Ioi hbase.integrableOn hbase.integrableOn,
    show (∫ t in Set.Iio (-L), gaussDensity σ t) = ∫ t in Set.Ioi L, gaussDensity σ t by
      rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi]
      simp only [gaussDensity, neg_sq]]
  have hderiv : ∀ t ∈ Set.Ici L, HasDerivAt (fun s : ℝ ↦ -Real.exp (-s ^ 2 / (2 * σ ^ 2)))
      (t / σ ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) t := fun t _ ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / (2 * σ ^ 2)) (-t / σ ^ 2) t := by
      convert (((hasDerivAt_pow 2 t).neg).div_const (2 * σ ^ 2)) using 1; field_simp [hσ.ne']; ring
    convert hd1.exp.neg using 1; ring
  have hnn : ∀ t ∈ Set.Ioi L, 0 ≤ t / σ ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2)) :=
    fun t ht ↦ by have := lt_trans hL ht; positivity
  have htend : Tendsto (fun s : ℝ ↦ -Real.exp (-s ^ 2 / (2 * σ ^ 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ Real.exp (-(s ^ 2 / (2 * σ ^ 2)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop two_ne_zero).atTop_div_const (by positivity)))
    have h2 : Tendsto (fun s : ℝ ↦ Real.exp (-s ^ 2 / (2 * σ ^ 2))) atTop (𝓝 0) := by
      simpa only [neg_div] using h1
    simpa only [neg_zero] using h2.neg
  have hright : (∫ t in Set.Ioi L, gaussDensity σ t) ≤
      (σ / (Real.sqrt (2 * Real.pi) * L)) * Real.exp (-L ^ 2 / (2 * σ ^ 2)) := by
    calc _ ≤ ∫ t in Set.Ioi L, (σ / (Real.sqrt (2 * Real.pi) * L)) *
            (t / σ ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) :=
          setIntegral_mono_on hbase.integrableOn
            ((integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend).const_mul _) measurableSet_Ioi
            fun t ht ↦ by
              have ht_le : L ≤ t := ht.le
              calc gaussDensity σ t = (σ / (Real.sqrt (2 * Real.pi) * L)) *
                    (L / σ ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) := by
                    dsimp only [gaussDensity]
                    field_simp [hσ.ne', hL.ne', Real.sqrt_ne_zero'.mpr Real.two_pi_pos]
                _ ≤ _ := by gcongr
      _ = (σ / (Real.sqrt (2 * Real.pi) * L)) * Real.exp (-L ^ 2 / (2 * σ ^ 2)) := by
          rw [integral_const_mul, integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend]; ring
  linarith

private lemma exists_threshold_parameters {A₂ A₃ A₄ : ℝ}
    (hA₄ : 0 < A₄) (hA₃ : A₄ < A₃) (hA₂ : A₃ < A₂) :
    ∃ T₀ ≥ (2 : ℝ), ∀ T ≥ T₀,
      (T ^ (A₃ / 2) ≤ T ^ A₃ - T ^ A₄) ∧
      (A₂ ^ 2 * T ^ A₂ * Real.log T ^ 2 + T ^ A₄ ≤ 2 * A₂ ^ 2 * T ^ A₂ * Real.log T ^ 2) ∧
      (1 ≤ A₂ * Real.log T) ∧
      (Real.exp (-(A₂ ^ 2 * Real.log T ^ 2) / 2) ≤ T ^ (A₃ - A₂)) ∧
      (T ^ (A₃ - A₂) / Real.log T ≤ T ^ (A₃ - A₂)) := by
  have hA₂_pos : 0 < A₂ := by linarith
  have h1_ev : ∀ᶠ T : ℝ in atTop, T ^ (A₃ / 2) ≤ T ^ A₃ - T ^ A₄ := by
    have hsum := (tendsto_rpow_neg_atTop (by linarith : 0 < A₃ / 2)).add
      (tendsto_rpow_neg_atTop (by linarith : 0 < A₃ - A₄))
    rw [add_zero] at hsum
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hsum.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with T hT hle
    have : T ^ (A₃ / 2) + T ^ A₄ ≤ T ^ A₃ := by
      calc T ^ (A₃ / 2) + T ^ A₄ = T ^ A₃ * (T ^ (-(A₃ / 2)) + T ^ (-(A₃ - A₄))) := by
            rw [mul_add, ← Real.rpow_add hT, ← Real.rpow_add hT,
              show A₃ + -(A₃ / 2) = A₃ / 2 by ring, show A₃ + -(A₃ - A₄) = A₄ by ring]
        _ ≤ T ^ A₃ * 1 := by gcongr
        _ = T ^ A₃ := mul_one _
    linarith
  have h2_ev : ∀ᶠ T : ℝ in atTop,
      A₂ ^ 2 * T ^ A₂ * Real.log T ^ 2 + T ^ A₄ ≤ 2 * A₂ ^ 2 * T ^ A₂ * Real.log T ^ 2 := by
    filter_upwards [eventually_ge_atTop (Real.exp 1),
      (tendsto_rpow_neg_atTop (by linarith : 0 < A₂ - A₄)).eventually
        (ge_mem_nhds (by positivity : (0 : ℝ) < A₂ ^ 2))] with T hT hpow
    have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hT
    have hlog_ge : 1 ≤ Real.log T := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hT
    have hlog_sq : 1 ≤ Real.log T ^ 2 := by nlinarith
    have : T ^ A₄ ≤ A₂ ^ 2 * T ^ A₂ * Real.log T ^ 2 := by
      calc T ^ A₄ = T ^ A₂ * T ^ (-(A₂ - A₄)) := by
            rw [← Real.rpow_add hT_pos, show A₂ + -(A₂ - A₄) = A₄ by ring]
        _ ≤ T ^ A₂ * A₂ ^ 2 := by gcongr
        _ = A₂ ^ 2 * T ^ A₂ * 1 := by ring
        _ ≤ A₂ ^ 2 * T ^ A₂ * Real.log T ^ 2 := by gcongr
    linarith
  have h3_ev : ∀ᶠ T : ℝ in atTop, 1 ≤ A₂ * Real.log T := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop A₂⁻¹] with T hT
    exact (mul_inv_cancel₀ hA₂_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left hT hA₂_pos.le)
  have h4_ev : ∀ᶠ T : ℝ in atTop,
      Real.exp (-(A₂ ^ 2 * Real.log T ^ 2) / 2) ≤ T ^ (A₃ - A₂) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (2 * (A₂ - A₃) / A₂ ^ 2)] with T hT hlog
    have hT_pos : 0 < T := by linarith
    have h1 : 2 * (A₂ - A₃) ≤ A₂ ^ 2 * Real.log T := by
      have := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ A₂ ^ 2)
      rwa [mul_div_cancel₀ _ (by positivity : A₂ ^ 2 ≠ 0)] at this
    have hmul : (A₂ - A₃) * Real.log T ≤ A₂ ^ 2 * Real.log T ^ 2 / 2 := by
      linarith [mul_le_mul_of_nonneg_right h1 (Real.log_pos (by linarith : (1 : ℝ) < T)).le]
    calc Real.exp (-(A₂ ^ 2 * Real.log T ^ 2) / 2)
        ≤ Real.exp (Real.log T * (A₃ - A₂)) := Real.exp_le_exp.mpr (by linarith)
      _ = T ^ (A₃ - A₂) := (Real.rpow_def_of_pos hT_pos (A₃ - A₂)).symm
  have h5_ev : ∀ᶠ T : ℝ in atTop, T ^ (A₃ - A₂) / Real.log T ≤ T ^ (A₃ - A₂) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hT_pos hT
    exact div_le_self (Real.rpow_nonneg hT_pos.le _) hT
  rcases eventually_atTop.mp ((eventually_ge_atTop (Real.exp 1)).and
      (h1_ev.and (h2_ev.and (h3_ev.and (h4_ev.and h5_ev))))) with ⟨T₀, hT₀⟩
  exact ⟨max (Real.exp 1) T₀,
    le_trans (lt_trans (by norm_num) Real.exp_one_gt_d9).le (le_max_left _ _),
    fun T hT ↦ (hT₀ T (le_trans (le_max_right _ _) hT)).2⟩

private lemma fejer_cosine_window_bound {I : Finset ℕ} {lam a : ℕ → ℝ} {α T A₄ μmax : ℝ}
    (hα : 0 < α) (hT_pos : 0 < T) (hlam : ∀ n, 0 ≤ lam n) (ha : ∀ n, 0 ≤ a n)
    {L₁ R₁ L₂ R₂ : ℝ} (hL₁_le_R₁ : L₁ ≤ R₁ - T ^ A₄) (hL₂_add_le : L₂ + T ^ A₄ ≤ R₂)
    (hle_μmax : ∀ t ∈ Set.Icc L₁ R₂, ∑ n ∈ I, a n * Real.cos (t * lam n) ≤ μmax)
    (hneg_S_le_μmax : -(∑ n ∈ I, a n) ≤ μmax) (hμmax_le_S : μmax ≤ ∑ n ∈ I, a n) :
    ∀ t₀ ∈ Set.Icc R₁ L₂,
      ∑ n ∈ I.filter (fun n ↦ lam n ≤ 4 * α),
        max 0 (1 - lam n / (4 * α)) * a n * Real.cos (t₀ * lam n) ≤
        μmax + (2 / Real.pi) * (T ^ (-A₄) / α) * ∑ n ∈ I, a n := by
  let g : ℝ → ℝ := fun t ↦ ∑ n ∈ I, a n * Real.cos (t * lam n); let S : ℝ := ∑ n ∈ I, a n
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hneg_S_le_g : ∀ t : ℝ, -S ≤ g t := fun t ↦ by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun n _ ↦ by nlinarith [ha n, Real.neg_one_le_cos (t * lam n)]
  have hg_le_S : ∀ t : ℝ, g t ≤ S := fun t ↦
    Finset.sum_le_sum fun n _ ↦ mul_le_of_le_one_right (ha n) (Real.cos_le_one _)
  intro t₀ ht₀
  have hgtilde_eq : ∫ u : ℝ, fejerBandwidthKernel α u * g (t₀ + u) =
      ∑ n ∈ I.filter (fun n ↦ lam n ≤ 4 * α),
        max 0 (1 - lam n / (4 * α)) * a n * Real.cos (t₀ * lam n) := by
    have hint_term : ∀ n ∈ I, Integrable (fun u : ℝ ↦
        a n * (fejerBandwidthKernel α u * Real.cos ((t₀ + u) * lam n))) := fun n _ ↦
      ((integrable_fejerBandwidthKernel hα).const_mul (a n)).mono'
        (continuous_const.mul ((continuous_fejerBandwidthKernel hα).mul
          (Real.continuous_cos.comp ((continuous_const.add continuous_id).mul
            continuous_const)))).aestronglyMeasurable (ae_of_all _ fun u ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (ha n),
            abs_of_nonneg (fejerBandwidthKernel_nonneg hα u)]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
            (fejerBandwidthKernel_nonneg hα u) (Real.abs_cos_le_one _)) (ha n))
    rw [show (fun u : ℝ ↦ fejerBandwidthKernel α u * g (t₀ + u)) = fun u : ℝ ↦
          ∑ n ∈ I, a n * (fejerBandwidthKernel α u * Real.cos ((t₀ + u) * lam n)) by
        ext u; dsimp only [g]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring,
      integral_finsetSum I hint_term, Finset.sum_congr rfl fun n _ ↦ by
        rw [integral_const_mul, integral_fejerBandwidthKernel_mul_cos_add t₀ hα (hlam n)],
      ← Finset.sum_filter_add_sum_filter_not I (fun n ↦ lam n ≤ 4 * α)]
    have hzero : (∑ n ∈ I.filter (fun n ↦ ¬lam n ≤ 4 * α),
        a n * (max 0 (1 - lam n / (4 * α)) * Real.cos (t₀ * lam n))) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        have hgt : 4 * α < lam n := not_le.mp (Finset.mem_filter.mp hn).2
        rw [max_eq_left (sub_nonpos.mpr ((one_le_div (by positivity)).mpr hgt.le)), zero_mul,
          mul_zero]
    rw [hzero, add_zero]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  let B : Set ℝ := Set.Icc (-(T ^ A₄)) (T ^ A₄); let Ttail : Set ℝ := {u : ℝ | T ^ A₄ < |u|}
  have huniv : B ∪ Ttail = Set.univ := by
    ext u
    simp only [Set.mem_union, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_univ, iff_true, B, Ttail]
    exact (le_or_gt |u| (T ^ A₄)).elim (fun h ↦ Or.inl (abs_le.mp h)) Or.inr
  have hdisj : Disjoint B Ttail := Set.disjoint_left.mpr fun u huB huT ↦ by
    have : |u| ≤ T ^ A₄ := abs_le.mpr huB; have : T ^ A₄ < |u| := huT; linarith
  have hint_f : Integrable (fun u : ℝ ↦ fejerBandwidthKernel α u * g (t₀ + u)) :=
    ((integrable_fejerBandwidthKernel hα).const_mul S).mono'
      ((continuous_fejerBandwidthKernel hα).aestronglyMeasurable.mul
        (hg_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fejerBandwidthKernel_nonneg hα u), mul_comm S]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hneg_S_le_g _, hg_le_S _⟩)
          (fejerBandwidthKernel_nonneg hα u))
  have hker_int := integrable_fejerBandwidthKernel hα
  have hTtail_m : MeasurableSet Ttail := measurableSet_lt measurable_const continuous_abs.measurable
  have hsplit : (∫ u : ℝ, fejerBandwidthKernel α u * g (t₀ + u)) =
      (∫ u in B, fejerBandwidthKernel α u * g (t₀ + u)) +
        ∫ u in Ttail, fejerBandwidthKernel α u * g (t₀ + u) := by
    rw [← setIntegral_univ, ← huniv,
      setIntegral_union hdisj hTtail_m hint_f.integrableOn hint_f.integrableOn]
  have hB_bound : (∫ u in B, fejerBandwidthKernel α u * g (t₀ + u)) ≤
      μmax * ∫ u in B, fejerBandwidthKernel α u := by
    rw [mul_comm, ← integral_mul_const]
    exact setIntegral_mono_on hint_f.integrableOn (hker_int.integrableOn.mul_const μmax)
      measurableSet_Icc fun u hu ↦ mul_le_mul_of_nonneg_left (hle_μmax (t₀ + u)
        ⟨by linarith [ht₀.1, hu.1, hL₁_le_R₁], by linarith [ht₀.2, hu.2, hL₂_add_le]⟩)
        (fejerBandwidthKernel_nonneg hα u)
  have hTtail_bound : (∫ u in Ttail, fejerBandwidthKernel α u * g (t₀ + u)) ≤
      S * ∫ u in Ttail, fejerBandwidthKernel α u := by
    rw [mul_comm, ← integral_mul_const]
    exact setIntegral_mono_on hint_f.integrableOn (hker_int.integrableOn.mul_const S)
      hTtail_m fun u _ ↦ mul_le_mul_of_nonneg_left (hg_le_S _) (fejerBandwidthKernel_nonneg hα u)
  let τ : ℝ := ∫ u in Ttail, fejerBandwidthKernel α u
  have hB_eq : (∫ u in B, fejerBandwidthKernel α u) = 1 - τ := by
    have hker : (∫ u in B, fejerBandwidthKernel α u) + τ = 1 := by
      dsimp only [τ]
      rw [← setIntegral_union hdisj hTtail_m hker_int.integrableOn hker_int.integrableOn,
        huniv, setIntegral_univ, integral_fejerBandwidthKernel hα]
    linarith
  have hτ_mul : τ * (S - μmax) ≤ (2 / Real.pi) * (T ^ (-A₄) / α) * S := by
    have h1 := mul_le_mul (setIntegral_abs_gt_fejerBandwidthKernel_le hα
      (Real.rpow_pos_of_pos hT_pos A₄)) (by linarith [hneg_S_le_μmax] : S - μmax ≤ 2 * S)
      (by linarith [hμmax_le_S]) (by positivity)
    rw [show (Real.pi * α * T ^ A₄)⁻¹ * (2 * S) = (2 / Real.pi) * (T ^ (-A₄) / α) * S by
      rw [Real.rpow_neg hT_pos.le]
      field_simp [hα.ne', Real.pi_ne_zero, (Real.rpow_pos_of_pos hT_pos A₄).ne']] at h1
    exact h1
  calc _ = (∫ u in B, fejerBandwidthKernel α u * g (t₀ + u)) +
          ∫ u in Ttail, fejerBandwidthKernel α u * g (t₀ + u) := by rw [← hgtilde_eq, hsplit]
    _ ≤ μmax * (1 - τ) + S * τ := by
        have := add_le_add hB_bound hTtail_bound; rwa [hB_eq] at this
    _ = μmax + τ * (S - μmax) := by ring
    _ ≤ μmax + (2 / Real.pi) * (T ^ (-A₄) / α) * S := by linarith

private lemma gaussian_window_error_le {M : Finset ℕ} {lam : ℕ → ℝ} {C₀ T A₂ A₃ : ℝ}
    (hC₀ : C₀ ∈ Set.Ioo (0 : ℝ) 2) (hT_pos : 0 < T) (hA₂_pos : 0 < A₂) (hlog_ge1 : 1 ≤ Real.log T)
    (hexp_le : Real.exp (-(A₂ ^ 2 * Real.log T ^ 2) / 2) ≤ T ^ (A₃ - A₂))
    (hdiv_log : T ^ (A₃ - A₂) / Real.log T ≤ T ^ (A₃ - A₂)) :
    let σ : ℝ := A₂ * T ^ A₂ * Real.log T; let R₁ : ℝ := T ^ A₃
    let L₂ : ℝ := A₂ ^ 2 * T ^ A₂ * Real.log T ^ 2
    (∫ t₀ in Set.Ioo (-R₁) R₁, rieszProductResonator M lam t₀ * gaussDensity σ t₀) +
      (∫ t₀ in {t₀ : ℝ | L₂ < |t₀|}, rieszProductResonator M lam t₀ * gaussDensity σ t₀) ≤
      (2 / (A₂ * Real.sqrt (2 * Real.pi)) + 2 / A₂) * T ^ (A₃ - A₂) *
        Real.exp (2 * (M.card : ℝ) / C₀) := by
  intro σ R₁ L₂; have hσ_pos : 0 < σ := by positivity
  let E_bound : ℝ := Real.exp (2 * (M.card : ℝ) / C₀); have hE_nn : 0 ≤ E_bound := Real.exp_nonneg _
  have hint_P : Integrable (fun t₀ : ℝ ↦ rieszProductResonator M lam t₀ * gaussDensity σ t₀) :=
    integrable_rieszProductResonator_mul_gaussian hσ_pos M lam
  have hP_le_E : ∀ t₀ : ℝ, rieszProductResonator M lam t₀ ≤ E_bound := fun t₀ ↦
    rieszProductResonator_le_exp_two_mul_div hC₀.1 hC₀.2 M lam t₀
  have hsmall_int : (∫ t₀ in Set.Ioo (-R₁) R₁,
      rieszProductResonator M lam t₀ * gaussDensity σ t₀) ≤
      (2 / (A₂ * Real.sqrt (2 * Real.pi))) * T ^ (A₃ - A₂) * E_bound := by
    have hvol : volume.real (Set.Ioo (-R₁) R₁) = 2 * R₁ := by
      rw [Real.volume_real_Ioo, max_eq_left (by linarith [Real.rpow_nonneg hT_pos.le A₃])]; ring
    calc _ ≤ ∫ _t₀ in Set.Ioo (-R₁) R₁, E_bound * (Real.sqrt (2 * Real.pi) * σ)⁻¹ :=
          setIntegral_mono_on hint_P.integrableOn
            (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun t₀ _ ↦
              mul_le_mul (hP_le_E t₀) (mul_le_of_le_one_right (by positivity)
                (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
                  (neg_nonpos.mpr (sq_nonneg t₀)) (by positivity))))
                (by dsimp only [gaussDensity]; positivity) hE_nn
      _ = (2 / (A₂ * Real.sqrt (2 * Real.pi))) * (T ^ (A₃ - A₂) / Real.log T) * E_bound := by
          rw [setIntegral_const, smul_eq_mul, hvol]; dsimp only [R₁, σ]
          have hlog_ne : Real.log T ≠ 0 := by linarith
          rw [Real.rpow_sub hT_pos A₃ A₂]
          field_simp [hA₂_pos.ne', Real.sqrt_ne_zero'.mpr Real.two_pi_pos,
            (Real.rpow_pos_of_pos hT_pos A₂).ne', hlog_ne]
      _ ≤ (2 / (A₂ * Real.sqrt (2 * Real.pi))) * T ^ (A₃ - A₂) * E_bound := by gcongr
  have htail_int : (∫ t₀ in {t₀ : ℝ | L₂ < |t₀|},
      rieszProductResonator M lam t₀ * gaussDensity σ t₀) ≤
      (2 / A₂) * T ^ (A₃ - A₂) * E_bound := by
    have hcoeff : σ / (Real.sqrt (2 * Real.pi) * L₂) ≤ 1 / A₂ := by
      have hlog_ne : Real.log T ≠ 0 := by linarith
      calc σ / (Real.sqrt (2 * Real.pi) * L₂)
          = (1 / A₂) * ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.log T)⁻¹) := by
            dsimp only [σ, L₂]
            field_simp [hA₂_pos.ne', Real.sqrt_ne_zero'.mpr Real.two_pi_pos,
              (Real.rpow_pos_of_pos hT_pos A₂).ne', hlog_ne]
        _ ≤ (1 / A₂) * (1 * 1) := by
            gcongr
            · exact inv_le_one_of_one_le₀ (by
                simpa using Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three] : 1 ≤ 2 * Real.pi))
            · exact inv_le_one_of_one_le₀ hlog_ge1
        _ = 1 / A₂ := by ring
    have hexp_tail : Real.exp (-L₂ ^ 2 / (2 * σ ^ 2)) ≤ T ^ (A₃ - A₂) := by
      have hlog_ne : Real.log T ≠ 0 := by linarith
      rwa [show -L₂ ^ 2 / (2 * σ ^ 2) = -(A₂ ^ 2 * Real.log T ^ 2) / 2 by
        dsimp only [L₂, σ]; field_simp [hA₂_pos.ne', (Real.rpow_pos_of_pos hT_pos A₂).ne', hlog_ne]]
    calc _ ≤ E_bound * ∫ t₀ in {t₀ : ℝ | L₂ < |t₀|}, gaussDensity σ t₀ := by
          rw [← integral_const_mul]
          exact setIntegral_mono_on hint_P.integrableOn
            ((integrable_gaussDensity hσ_pos).integrableOn.const_mul E_bound)
            (measurableSet_lt measurable_const continuous_abs.measurable) fun t₀ _ ↦
              mul_le_mul_of_nonneg_right (hP_le_E t₀) (by dsimp only [gaussDensity]; positivity)
      _ ≤ E_bound * (2 * (σ / (Real.sqrt (2 * Real.pi) * L₂)) *
            Real.exp (-L₂ ^ 2 / (2 * σ ^ 2))) :=
          mul_le_mul_of_nonneg_left (setIntegral_abs_gt_gaussian_le hσ_pos (by positivity)) hE_nn
      _ ≤ E_bound * (2 * (1 / A₂) * T ^ (A₃ - A₂)) := by gcongr
      _ = (2 / A₂) * T ^ (A₃ - A₂) * E_bound := by ring
  linarith

/-- Finite-window cosine-sum resonance lower bound (`\label{thm:lpd-cosine-resonance}`):
for `0 < A₄ < A₃ < A₂ < A₁`, there exist `C₁, C₂ > 0` and `T₀ ≥ 2` (depending only on
`(A₂, A₃, A₄)`) such that for every `T ≥ T₀`, `α > 0`, `C₀ ∈ (0, 2)`, nonnegative `(lam n)` and
`(a n)`, and `M ⊆ Finset.Icc 1 ⌊T ^ A₁⌋₊` satisfying `C₀ * α ≤ lam n ≤ 2 * α` on `M`, there is
`t ∈ [T ^ (A₃ / 2), 2 * A₂ ^ 2 * T ^ A₂ * (log T) ^ 2]` achieving the resonance lower bound. -/
theorem exists_mem_Icc_sum_cos_ge {A₁ A₂ A₃ A₄ : ℝ}
    (hA₄ : 0 < A₄) (hA₃ : A₄ < A₃) (hA₂ : A₃ < A₂) (hA₁ : A₂ < A₁) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ T₀ ≥ (2 : ℝ),
      ∀ ⦃T : ℝ⦄, T₀ ≤ T → ∀ ⦃α : ℝ⦄, 0 < α → ∀ ⦃C₀ : ℝ⦄, C₀ ∈ Set.Ioo (0 : ℝ) 2 →
      ∀ (lam a : ℕ → ℝ), (∀ n, 0 ≤ lam n) → (∀ n, 0 ≤ a n) →
      ∀ ⦃M : Finset ℕ⦄, M ⊆ Finset.Icc 1 ⌊T ^ A₁⌋₊ →
      (∀ n ∈ M, C₀ * α ≤ lam n ∧ lam n ≤ 2 * α) →
      ∃ t ∈ Set.Icc (T ^ (A₃ / 2)) (2 * A₂ ^ 2 * T ^ A₂ * Real.log T ^ 2),
        Real.pi / (4 * Real.exp 1) * ∑ n ∈ M, a n -
          C₁ * T ^ (A₃ - A₂) * Real.exp (2 * (M.card : ℝ) / C₀) *
            ∑ n ∈ (Finset.Icc 1 ⌊T ^ A₁⌋₊).filter (fun n ↦ lam n ≤ 4 * α), a n -
          C₂ * (T ^ (-A₄) / α) * ∑ n ∈ Finset.Icc 1 ⌊T ^ A₁⌋₊, a n ≤
          ∑ n ∈ Finset.Icc 1 ⌊T ^ A₁⌋₊, a n * Real.cos (t * lam n) := by
  have _ := hA₁
  obtain ⟨T₀, hT₀_ge, hT₀_prop⟩ := exists_threshold_parameters hA₄ hA₃ hA₂
  have hA₂_pos : 0 < A₂ := by linarith
  refine ⟨2 * (2 / (A₂ * Real.sqrt (2 * Real.pi)) + 2 / A₂), by positivity,
    2 / Real.pi, by positivity, max T₀ (Real.exp 1), le_max_of_le_left hT₀_ge,
    fun T hT α hα C₀ hC₀ lam a hlam ha M hM_sub hM_bd ↦ ?_⟩
  have hT_ge_e : Real.exp 1 ≤ T := le_trans (le_max_right T₀ (Real.exp 1)) hT
  obtain ⟨hwin_lo, hwin_hi, hlog_ge, hexp_le, hdiv_log⟩ :=
    hT₀_prop T (le_trans (le_max_left T₀ (Real.exp 1)) hT)
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hT_ge_e
  have hlog_ge1 : 1 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hT_ge_e
  let I : Finset ℕ := Finset.Icc 1 ⌊T ^ A₁⌋₊; let I₄ : Finset ℕ := I.filter (fun n ↦ lam n ≤ 4 * α)
  let L₁ : ℝ := T ^ (A₃ / 2); let L₂ : ℝ := A₂ ^ 2 * T ^ A₂ * Real.log T ^ 2
  let R₁ : ℝ := T ^ A₃; let R₂ : ℝ := 2 * A₂ ^ 2 * T ^ A₂ * Real.log T ^ 2
  let g : ℝ → ℝ := fun t ↦ ∑ n ∈ I, a n * Real.cos (t * lam n)
  let gtilde : ℝ → ℝ := fun t₀ ↦
    ∑ n ∈ I₄, max 0 (1 - lam n / (4 * α)) * a n * Real.cos (t₀ * lam n)
  have hR₁_le_L₂ : R₁ ≤ L₂ := by
    have : R₁ ≤ T ^ A₂ := by
      simpa [R₁] using Real.rpow_le_rpow_of_exponent_le
        ((le_trans (by norm_num) Real.exp_one_gt_d9.le).trans hT_ge_e) hA₂.le
    calc R₁ ≤ 1 ^ 2 * T ^ A₂ := by linarith
      _ ≤ (A₂ * Real.log T) ^ 2 * T ^ A₂ := by gcongr
      _ = L₂ := by dsimp only [L₂]; ring
  obtain ⟨tmax, htmax_mem, htmax_isMax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by linarith [Real.rpow_nonneg hT_pos.le A₄] : L₁ ≤ R₂))
    (show Continuous g by dsimp only [g]; fun_prop).continuousOn
  let μmax : ℝ := g tmax; let S : ℝ := ∑ n ∈ I, a n; let S₄ : ℝ := ∑ n ∈ I₄, a n
  have hpointwise_window : ∀ t₀ ∈ Set.Icc R₁ L₂,
      gtilde t₀ ≤ μmax + (2 / Real.pi) * (T ^ (-A₄) / α) * S :=
    fejer_cosine_window_bound hα hT_pos hlam ha hwin_lo hwin_hi (fun t ht ↦ htmax_isMax ht)
      (by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun n _ ↦ by nlinarith [ha n, Real.neg_one_le_cos (tmax * lam n)])
      (Finset.sum_le_sum fun n _ ↦ mul_le_of_le_one_right (ha n) (Real.cos_le_one _))
  let σ : ℝ := A₂ * T ^ A₂ * Real.log T; have hσ_pos : 0 < σ := by positivity
  let D : ℝ := ∫ t₀ : ℝ, rieszProductResonator M lam t₀ * gaussDensity σ t₀
  have hD_ge1 : 1 ≤ D := one_le_integral_rieszProductResonator_mul_gaussian hσ_pos M lam
  have hint_P : Integrable (fun t₀ ↦ rieszProductResonator M lam t₀ * gaussDensity σ t₀) :=
    integrable_rieszProductResonator_mul_gaussian hσ_pos M lam
  have hgtilde_term_int : ∀ n ∈ I₄, Integrable (fun t₀ : ℝ ↦ (max 0 (1 - lam n / (4 * α)) * a n) *
      (rieszProductResonator M lam t₀ * Real.cos (t₀ * lam n) * gaussDensity σ t₀)) := fun n _ ↦
    (integrable_mul_gaussian_of_hasNonnegCosineExpansion hσ_pos
      (((hasNonnegCosineExpansion_rieszProductResonator M lam).mono zero_le_one).mul_cos
        (lam n))).const_mul _
  have hgtilde_fun : (fun t₀ : ℝ ↦
        gtilde t₀ * (rieszProductResonator M lam t₀ * gaussDensity σ t₀)) =
      fun t₀ : ℝ ↦ ∑ n ∈ I₄, (max 0 (1 - lam n / (4 * α)) * a n) *
        (rieszProductResonator M lam t₀ * Real.cos (t₀ * lam n) * gaussDensity σ t₀) := by
    ext t₀; dsimp only [gtilde]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hgtilde_int :
      Integrable (fun t₀ ↦ gtilde t₀ * (rieszProductResonator M lam t₀ * gaussDensity σ t₀)) := by
    rw [hgtilde_fun]; exact integrable_finsetSum I₄ hgtilde_term_int
  have hgtilde_avg_ge : (3 / 10 : ℝ) * D * ∑ n ∈ M, a n ≤
      ∫ t₀ : ℝ, gtilde t₀ * (rieszProductResonator M lam t₀ * gaussDensity σ t₀) := by
    rw [hgtilde_fun, integral_finsetSum I₄ hgtilde_term_int]
    have hM_sub_I₄ : M ⊆ I₄ := fun n hn ↦
      Finset.mem_filter.mpr ⟨hM_sub hn, by linarith [(hM_bd n hn).2, hα]⟩
    have hsum_ge_M : ∑ n ∈ M, (max 0 (1 - lam n / (4 * α)) * a n) *
          ∫ t₀ : ℝ, rieszProductResonator M lam t₀ * Real.cos (t₀ * lam n) * gaussDensity σ t₀ ≤
        ∑ n ∈ I₄, ∫ t₀ : ℝ, (max 0 (1 - lam n / (4 * α)) * a n) *
          (rieszProductResonator M lam t₀ * Real.cos (t₀ * lam n) * gaussDensity σ t₀) := by
      rw [Finset.sum_congr rfl fun n _ ↦ (integral_const_mul _ _).symm]
      refine Finset.sum_le_sum_of_subset_of_nonneg hM_sub_I₄ fun n _ _ ↦ ?_
      rw [integral_const_mul]
      exact mul_nonneg (mul_nonneg (le_max_left _ _) (ha n))
        (integral_rieszProductResonator_mul_cos_mul_gaussian_nonneg hσ_pos M lam (lam n))
    calc (3 / 10 : ℝ) * D * ∑ n ∈ M, a n = ∑ n ∈ M, (3 / 10 : ℝ) * D * a n := by rw [Finset.mul_sum]
      _ ≤ _ := (Finset.sum_le_sum fun n hn ↦ by
          have hhalf : (1 / 2 : ℝ) ≤ max 0 (1 - lam n / (4 * α)) := le_max_of_le_right (by
            have : lam n / (4 * α) ≤ 1 / 2 := (div_le_div_iff₀ (by positivity) zero_lt_two).mpr
              (by linarith [(hM_bd n hn).2])
            linarith)
          calc (3 / 10 : ℝ) * D * a n = (1 / 2 * a n) * ((3 / 5 : ℝ) * D) := by ring
            _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hhalf (ha n))
                (three_div_five_mul_integral_le_integral_rieszProductResonator_mul_cos hσ_pos lam
                  hn) (by positivity) (mul_nonneg (le_max_left _ _) (ha n))).trans hsum_ge_M
  let A_mid : Set ℝ := Set.Icc R₁ L₂; let A_neg : Set ℝ := Set.Icc (-L₂) (-R₁)
  let A_small : Set ℝ := Set.Ioo (-R₁) R₁; let A_tail : Set ℝ := {t₀ : ℝ | L₂ < |t₀|}
  have hgtilde_abs : ∀ t₀ : ℝ, |gtilde t₀| ≤ S₄ := fun t₀ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (le_max_left _ _), abs_of_nonneg (ha n)]
      have hm : max 0 (1 - lam n / (4 * α)) ≤ 1 :=
        max_le zero_le_one (by linarith [div_nonneg (hlam n) (by positivity : 0 < 4 * α).le])
      simpa using mul_le_mul (mul_le_mul_of_nonneg_right hm (ha n)) (Real.abs_cos_le_one _)
        (abs_nonneg _) (mul_nonneg zero_le_one (ha n)))
  let E_bound : ℝ := Real.exp (2 * (M.card : ℝ) / C₀)
  let W_win : ℝ := ∫ t₀ in A_mid ∪ A_neg, rieszProductResonator M lam t₀ * gaussDensity σ t₀
  let W_err : ℝ := (∫ t₀ in A_small, rieszProductResonator M lam t₀ * gaussDensity σ t₀) +
    ∫ t₀ in A_tail, rieszProductResonator M lam t₀ * gaussDensity σ t₀
  have hW_err_le :
      W_err ≤ (2 / (A₂ * Real.sqrt (2 * Real.pi)) + 2 / A₂) * T ^ (A₃ - A₂) * E_bound :=
    gaussian_window_error_le hC₀ hT_pos hA₂_pos hlog_ge1 hexp_le hdiv_log
  have hgd_nn : ∀ t, 0 ≤ rieszProductResonator M lam t * gaussDensity σ t := fun t ↦
    mul_nonneg (rieszProductResonator_nonneg M lam t) (by dsimp only [gaussDensity]; positivity)
  have hA_tail_m : MeasurableSet A_tail :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hW_err_nn : 0 ≤ W_err :=
    add_nonneg (setIntegral_nonneg measurableSet_Ioo fun t _ ↦ hgd_nn t)
      (setIntegral_nonneg hA_tail_m fun t _ ↦ hgd_nn t)
  have hdisj_mn : Disjoint A_mid A_neg := Set.disjoint_left.mpr fun t h1 h2 ↦ by
    have : 0 < R₁ := Real.rpow_pos_of_pos hT_pos A₃; linarith [h1.1, h2.2]
  have hdisj_sm : Disjoint A_small (A_mid ∪ A_neg) := Set.disjoint_left.mpr fun t h1 h2 ↦ by
    rcases h2 with h2 | h2 <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hdisj_tail : Disjoint (A_small ∪ (A_mid ∪ A_neg)) A_tail :=
    Set.disjoint_left.mpr fun t h1 h2 ↦ by
      have hgt : L₂ < |t| := h2; have hR₁_nn : 0 ≤ R₁ := Real.rpow_nonneg hT_pos.le A₃
      rcases h1 with h1 | (h1 | h1)
      · linarith [abs_lt.mpr h1]
      · linarith [abs_le.mpr ⟨(by linarith [h1.1, hR₁_le_L₂] : -L₂ ≤ t), h1.2⟩]
      · linarith [abs_le.mpr ⟨h1.1, (by linarith [h1.2, hR₁_le_L₂] : t ≤ L₂)⟩]
  have huniv4 : A_small ∪ (A_mid ∪ A_neg) ∪ A_tail = Set.univ := by
    ext t; simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_univ,
      iff_true, A_small, A_mid, A_neg, A_tail]
    by_cases h1 : |t| < R₁
    · exact Or.inl (Or.inl (abs_lt.mp h1))
    · by_cases h2 : |t| ≤ L₂
      · exact (lt_or_ge t 0).elim
          (fun ht ↦ Or.inl (Or.inr (Or.inr ⟨(abs_le.mp h2).1,
            by linarith [not_lt.mp h1, abs_of_neg ht]⟩)))
          (fun ht ↦ Or.inl (Or.inr (Or.inl ⟨by linarith [not_lt.mp h1, abs_of_nonneg ht],
            (abs_le.mp h2).2⟩)))
      · exact Or.inr (lt_of_not_ge h2)
  have hD_split : D = W_win + W_err := by
    have h1 := setIntegral_union hdisj_tail hA_tail_m hint_P.integrableOn hint_P.integrableOn
    have h2 := setIntegral_union hdisj_sm (measurableSet_Icc.union measurableSet_Icc)
      hint_P.integrableOn hint_P.integrableOn
    rw [huniv4, setIntegral_univ] at h1; dsimp only [D, W_win, W_err]; linarith
  let M_rhs : ℝ := μmax + (2 / Real.pi) * (T ^ (-A₄) / α) * S
  have hgtilde_ub : (∫ t₀ : ℝ, gtilde t₀ * (rieszProductResonator M lam t₀ * gaussDensity σ t₀)) ≤
      M_rhs * W_win + S₄ * W_err := by
    have hset_bd : ∀ {s : Set ℝ} {c : ℝ}, MeasurableSet s → (∀ t₀ ∈ s, gtilde t₀ ≤ c) →
        (∫ t₀ in s, gtilde t₀ * (rieszProductResonator M lam t₀ * gaussDensity σ t₀)) ≤
          c * ∫ t₀ in s, rieszProductResonator M lam t₀ * gaussDensity σ t₀ := fun hs hle ↦ by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hgtilde_int.integrableOn (hint_P.integrableOn.const_mul _) hs
        fun t₀ ht₀ ↦ mul_le_mul_of_nonneg_right (hle t₀ ht₀) (hgd_nn t₀)
    have h1 := setIntegral_union hdisj_tail hA_tail_m hgtilde_int.integrableOn
      hgtilde_int.integrableOn
    have h2 := setIntegral_union hdisj_sm (measurableSet_Icc.union measurableSet_Icc)
      hgtilde_int.integrableOn hgtilde_int.integrableOn
    have h3 := setIntegral_union hdisj_mn measurableSet_Icc
      hgtilde_int.integrableOn hgtilde_int.integrableOn
    rw [huniv4, setIntegral_univ] at h1
    have hmid := hset_bd measurableSet_Icc hpointwise_window
    have hneg := hset_bd measurableSet_Icc (s := A_neg) fun t₀ ht₀ ↦ by
      rw [show gtilde t₀ = gtilde (-t₀) from Finset.sum_congr rfl fun n _ ↦ by
        rw [neg_mul, Real.cos_neg]]
      exact hpointwise_window (-t₀) ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩
    have hsm := hset_bd measurableSet_Ioo (s := A_small) fun t₀ _ ↦ (abs_le.mp (hgtilde_abs t₀)).2
    have htl := hset_bd hA_tail_m (s := A_tail) fun t₀ _ ↦ (abs_le.mp (hgtilde_abs t₀)).2
    have hW_win_eq : W_win = (∫ t₀ in A_mid, rieszProductResonator M lam t₀ * gaussDensity σ t₀) +
        ∫ t₀ in A_neg, rieszProductResonator M lam t₀ * gaussDensity σ t₀ :=
      setIntegral_union hdisj_mn measurableSet_Icc hint_P.integrableOn hint_P.integrableOn
    dsimp only [W_err]; rw [hW_win_eq]; linarith
  have hM_rhs_mul_W_win : M_rhs * W_win ≤ M_rhs * D + S₄ * W_err := by
    have : -M_rhs ≤ S₄ := by
      linarith [(abs_le.mp (hgtilde_abs R₁)).1.trans (hpointwise_window R₁ ⟨le_rfl, hR₁_le_L₂⟩)]
    rw [show M_rhs * W_win = M_rhs * D + (-M_rhs) * W_err by rw [hD_split]; ring]; gcongr
  have hS₄_nn : 0 ≤ S₄ := Finset.sum_nonneg fun n _ ↦ ha n
  have hdiv_D : (3 / 10 : ℝ) * ∑ n ∈ M, a n ≤ M_rhs + 2 * S₄ * W_err := by
    have := le_mul_of_one_le_left (by positivity : 0 ≤ 2 * S₄ * W_err) hD_ge1
    exact le_of_mul_le_mul_left (by linarith [hgtilde_avg_ge, hgtilde_ub, hM_rhs_mul_W_win] :
      D * ((3 / 10 : ℝ) * ∑ n ∈ M, a n) ≤ D * (M_rhs + 2 * S₄ * W_err))
      (lt_of_lt_of_le zero_lt_one hD_ge1)
  have hmain_coeff : Real.pi / (4 * Real.exp 1) * ∑ n ∈ M, a n ≤ (3 / 10 : ℝ) * ∑ n ∈ M, a n :=
    mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr (by
      have : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      calc Real.pi ≤ 3.15 := Real.pi_lt_d2.le
        _ ≤ (3 / 10 : ℝ) * (4 * 2.7) := by norm_num
        _ ≤ (3 / 10 : ℝ) * (4 * Real.exp 1) := by gcongr)) (Finset.sum_nonneg fun n _ ↦ ha n)
  have hW_err_bound : 2 * S₄ * W_err ≤
      (2 * (2 / (A₂ * Real.sqrt (2 * Real.pi)) + 2 / A₂)) * T ^ (A₃ - A₂) * E_bound * S₄ :=
    (mul_le_mul_of_nonneg_left hW_err_le (by positivity)).trans_eq (by ring)
  refine ⟨tmax, htmax_mem, ?_⟩
  change Real.pi / (4 * Real.exp 1) * ∑ n ∈ M, a n -
      (2 * (2 / (A₂ * Real.sqrt (2 * Real.pi)) + 2 / A₂)) * T ^ (A₃ - A₂) * E_bound * S₄ -
      (2 / Real.pi) * (T ^ (-A₄) / α) * S ≤ μmax
  dsimp only [M_rhs] at hdiv_D; linarith

/-- Supremum corollary of `exists_mem_Icc_sum_cos_ge`: the same lower bound holds for
`sSup ((fun t ↦ ∑ n ∈ Finset.Icc 1 ⌊T ^ A₁⌋₊, a n * Real.cos (t * lam n)) '' Icc ...)`. -/
theorem le_csSup_image_Icc_sum_cos {A₁ A₂ A₃ A₄ : ℝ}
    (hA₄ : 0 < A₄) (hA₃ : A₄ < A₃) (hA₂ : A₃ < A₂) (hA₁ : A₂ < A₁) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ T₀ ≥ (2 : ℝ),
      ∀ ⦃T : ℝ⦄, T₀ ≤ T → ∀ ⦃α : ℝ⦄, 0 < α → ∀ ⦃C₀ : ℝ⦄, C₀ ∈ Set.Ioo (0 : ℝ) 2 →
      ∀ (lam a : ℕ → ℝ), (∀ n, 0 ≤ lam n) → (∀ n, 0 ≤ a n) →
      ∀ ⦃M : Finset ℕ⦄, M ⊆ Finset.Icc 1 ⌊T ^ A₁⌋₊ →
      (∀ n ∈ M, C₀ * α ≤ lam n ∧ lam n ≤ 2 * α) →
      Real.pi / (4 * Real.exp 1) * ∑ n ∈ M, a n -
        C₁ * T ^ (A₃ - A₂) * Real.exp (2 * (M.card : ℝ) / C₀) *
          ∑ n ∈ (Finset.Icc 1 ⌊T ^ A₁⌋₊).filter (fun n ↦ lam n ≤ 4 * α), a n -
        C₂ * (T ^ (-A₄) / α) * ∑ n ∈ Finset.Icc 1 ⌊T ^ A₁⌋₊, a n ≤
        sSup ((fun t ↦ ∑ n ∈ Finset.Icc 1 ⌊T ^ A₁⌋₊, a n * Real.cos (t * lam n)) ''
          Set.Icc (T ^ (A₃ / 2)) (2 * A₂ ^ 2 * T ^ A₂ * Real.log T ^ 2)) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, T₀, hT₀, hbound⟩ := exists_mem_Icc_sum_cos_ge hA₄ hA₃ hA₂ hA₁
  refine ⟨C₁, hC₁, C₂, hC₂, T₀, hT₀, fun T hT α hα C₀ hC₀ lam a hlam ha M hM_sub hM_bd ↦ ?_⟩
  obtain ⟨t, ht_mem, ht_le⟩ := hbound hT hα hC₀ lam a hlam ha hM_sub hM_bd
  refine ht_le.trans (le_csSup ⟨∑ n ∈ Finset.Icc 1 ⌊T ^ A₁⌋₊, a n, ?_⟩ ⟨t, ht_mem, rfl⟩)
  rintro _ ⟨s, _, rfl⟩
  exact Finset.sum_le_sum fun n _ ↦ mul_le_of_le_one_right (ha n) (Real.cos_le_one _)

/-- Sharpness of the inclusion `M ⊆ Finset.Icc 1 ⌊T ^ A₁⌋₊` in `exists_mem_Icc_sum_cos_ge`:
even assuming `M` is nonempty, `ℚ`-linearly independent, and satisfies the spectral band
`C₀ * α ≤ lam n ≤ 2 * α` with `{1 ≤ n | lam n ≤ 4 * α}` finite, there exist fixed strictly
increasing unbounded positive sequences `lam` and `a > 0` violating the inequality for every choice
of constants `C₁, C₂ > 0` and `T₀`. -/
theorem exists_strictMono_pos_not_sum_cos_ge_without_subset {A₁ A₂ A₃ A₄ C₀ : ℝ}
    (hA₄ : 0 < A₄) (hA₃ : A₄ < A₃) (hA₂ : A₃ < A₂) (hA₁ : A₂ < A₁)
    (hC₀ : C₀ ∈ Set.Ioo (0 : ℝ) 2) :
    ∃ (lam a : ℕ → ℝ),
      StrictMono lam ∧ (∀ n, 0 < lam n) ∧ Tendsto lam atTop atTop ∧ (∀ n, 0 < a n) ∧
      ∀ ⦃C₁ : ℝ⦄, 0 < C₁ → ∀ ⦃C₂ : ℝ⦄, 0 < C₂ → ∀ (T₀ : ℝ),
        ∃ T ≥ T₀, ∃ α > 0, ∃ M : Finset ℕ,
          M.Nonempty ∧ LinearIndependent ℚ (fun m : M ↦ lam m.1) ∧
          (∀ n ∈ M, C₀ * α ≤ lam n ∧ lam n ≤ 2 * α) ∧
          ∃ (hfin : {n : ℕ | 1 ≤ n ∧ lam n ≤ 4 * α}.Finite),
            ∀ t : ℝ, ∑ n ∈ Finset.Icc 1 ⌊T ^ A₁⌋₊, a n * Real.cos (t * lam n) <
              Real.pi / (4 * Real.exp 1) * ∑ n ∈ M, a n -
                C₁ * T ^ (A₃ - A₂) * Real.exp (2 * (M.card : ℝ) / C₀) *
                  ∑ n ∈ hfin.toFinset, a n -
                C₂ * (T ^ (-A₄) / α) * ∑ n ∈ Finset.Icc 1 ⌊T ^ A₁⌋₊, a n := by
  classical
  have _ := hA₄; have hA₁_pos : 0 < A₁ := by linarith
  let B : ℕ := ⌈3 / A₁⌉₊ + 1
  have h2B_ge8 : (8 : ℝ) ≤ ((2 : ℝ) ^ B) ^ A₁ := by
    have hBA₁ : (3 : ℝ) ≤ (B : ℝ) * A₁ := by
      have h1 : 3 / A₁ ≤ (B : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      calc (3 : ℝ) = (3 / A₁) * A₁ := (div_mul_cancel₀ 3 hA₁_pos.ne').symm
        _ ≤ (B : ℝ) * A₁ := mul_le_mul_of_nonneg_right h1 hA₁_pos.le
    rw [← Real.rpow_natCast (2 : ℝ) B, ← Real.rpow_mul zero_le_two]
    exact (by norm_num : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ)) ▸
      Real.rpow_le_rpow_of_exponent_le one_le_two hBA₁
  let Tseq : ℕ → ℝ := fun k ↦ ((2 : ℝ) ^ B) ^ (k + 1)
  let m : ℕ → ℕ := fun k ↦ ⌊(Tseq k) ^ A₁⌋₊ + 1
  have hm_gap : ∀ k : ℕ, 4 * m k + 4 ≤ m (k + 1) := fun k ↦ by
    have hTkA₁_ge8 : (8 : ℝ) ≤ (Tseq k) ^ A₁ := le_trans h2B_ge8 (Real.rpow_le_rpow (by positivity)
      (le_self_pow₀ (one_le_pow₀ one_le_two) (Nat.succ_ne_zero k)) hA₁_pos.le)
    have hstep : 4 * ((Tseq k) ^ A₁ + 1) + 4 ≤ (Tseq (k + 1)) ^ A₁ := by
      have hpow_step : (Tseq (k + 1)) ^ A₁ = ((2 : ℝ) ^ B) ^ A₁ * (Tseq k) ^ A₁ := by
        dsimp only [Tseq]; rw [pow_succ', Real.mul_rpow (by positivity) (by positivity)]
      calc 4 * ((Tseq k) ^ A₁ + 1) + 4 ≤ 8 * (Tseq k) ^ A₁ := by linarith
        _ ≤ ((2 : ℝ) ^ B) ^ A₁ * (Tseq k) ^ A₁ := by gcongr
        _ = (Tseq (k + 1)) ^ A₁ := hpow_step.symm
    dsimp only [m]
    have h1 : (⌊(Tseq k) ^ A₁⌋₊ : ℝ) ≤ (Tseq k) ^ A₁ := Nat.floor_le (by positivity)
    have hfl : 4 * (⌊(Tseq k) ^ A₁⌋₊ + 1) + 3 ≤ ⌊(Tseq (k + 1)) ^ A₁⌋₊ :=
      (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast (by linarith :
        (4 * (⌊(Tseq k) ^ A₁⌋₊ + 1) + 3 : ℝ) ≤ (Tseq (k + 1)) ^ A₁))
    omega
  have hm_strictMono : StrictMono m := strictMono_nat_of_lt_succ fun k ↦ by linarith [hm_gap k]
  let lam : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hlam_pos : ∀ n, 0 < lam n := fun n ↦ by dsimp only [lam]; positivity
  let a : ℕ → ℝ := fun n ↦ if ∃ k : ℕ, m k = n then Real.exp (2 * (n : ℝ)) else 1
  have ha_pos : ∀ n, 0 < a n := fun n ↦ by dsimp only [a]; split_ifs <;> positivity
  refine ⟨lam, a, fun i j hij ↦ by dsimp only [lam]; exact_mod_cast Nat.add_lt_add_right hij 1,
    hlam_pos, by simpa [lam] using (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop).atTop_add tendsto_const_nhds,
    ha_pos, fun C₁ hC₁ C₂ hC₂ T₀ ↦ ?_⟩
  have hTseq_tendsto : Tendsto Tseq atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ one_lt_two (Nat.succ_ne_zero _))).comp
      (tendsto_add_atTop_nat 1)
  have hm_tendsto : Tendsto (fun k : ℕ ↦ (m k : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have : (m k : ℝ) + 1 ≤ (m (k + 1) : ℝ) := by exact_mod_cast (by linarith [hm_gap k] :
          m k + 1 ≤ m (k + 1))
        push_cast; linarith) tendsto_natCast_atTop_atTop
  have hT_pow_neg_tendsto : Tendsto (fun k : ℕ ↦ (Tseq k) ^ (A₃ - A₂)) atTop (𝓝 0) := by
    simpa [Function.comp_def, neg_sub] using
      (tendsto_rpow_neg_atTop (by linarith : 0 < A₂ - A₃)).comp hTseq_tendsto
  have h_inv_exp_tendsto : Tendsto (fun k : ℕ ↦
      ((m k : ℝ) + 1) * Real.exp (-(m k : ℝ))) atTop (𝓝 0) := by
    have ha1 : Tendsto (fun y : ℝ ↦ y * Real.exp (-y)) atTop (𝓝 0) := by
      simpa [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    exact (show Tendsto (fun x : ℝ ↦ (x + 1) * Real.exp (-x)) atTop (𝓝 0) by
      rw [show (fun x : ℝ ↦ (x + 1) * Real.exp (-x)) =
        fun x : ℝ ↦ x * Real.exp (-x) + Real.exp (-x) by ext x; ring]
      simpa using ha1.add Real.tendsto_exp_neg_atTop_nhds_zero).comp hm_tendsto
  have hev_err : ∀ᶠ k : ℕ in atTop,
      (C₁ * (Tseq k) ^ (A₃ - A₂) * Real.exp (2 / C₀) *
        ((4 * (m k : ℝ) + 3) * Real.exp (m k : ℝ) + Real.exp (2 * (m k : ℝ))) <
        Real.pi / (12 * Real.exp 1) * Real.exp (2 * (m k : ℝ))) ∧
      ((1 + C₂ * (Tseq k) ^ (-A₄)) * ((m k : ℝ) * Real.exp (m k : ℝ)) <
        Real.pi / (12 * Real.exp 1) * Real.exp (2 * (m k : ℝ))) := by
    have hfac1 : Tendsto (fun k : ℕ ↦ C₁ * Real.exp (2 / C₀) * (Tseq k) ^ (A₃ - A₂) *
        (4 * ((m k : ℝ) + 1) * Real.exp (-(m k : ℝ)) + 1)) atTop (𝓝 0) := by
      simpa [mul_assoc] using (hT_pow_neg_tendsto.const_mul (C₁ * Real.exp (2 / C₀))).mul
        ((h_inv_exp_tendsto.const_mul 4).add (tendsto_const_nhds (x := (1 : ℝ))))
    have hfac2 : Tendsto (fun k : ℕ ↦ (1 + C₂ * (Tseq k) ^ (-A₄)) *
        (((m k : ℝ) + 1) * Real.exp (-(m k : ℝ)))) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds.add (((tendsto_rpow_neg_atTop hA₄).comp
        hTseq_tendsto).const_mul C₂)).mul h_inv_exp_tendsto)
    filter_upwards [hfac1.eventually (gt_mem_nhds (by positivity :
        (0 : ℝ) < Real.pi / (12 * Real.exp 1))),
      hfac2.eventually (gt_mem_nhds (by positivity :
        (0 : ℝ) < Real.pi / (12 * Real.exp 1)))] with k hk₁ hk₂
    have hsplit : Real.exp (-(m k : ℝ)) * Real.exp (2 * (m k : ℝ)) = Real.exp (m k : ℝ) := by
      rw [← Real.exp_add]; ring_nf
    have hm₁ := mul_lt_mul_of_pos_right hk₁ (Real.exp_pos (2 * (m k : ℝ)))
    rw [show C₁ * Real.exp (2 / C₀) * (Tseq k) ^ (A₃ - A₂) *
          (4 * ((m k : ℝ) + 1) * Real.exp (-(m k : ℝ)) + 1) * Real.exp (2 * (m k : ℝ)) =
        C₁ * (Tseq k) ^ (A₃ - A₂) * Real.exp (2 / C₀) * (4 * ((m k : ℝ) + 1) *
          (Real.exp (-(m k : ℝ)) * Real.exp (2 * (m k : ℝ))) + Real.exp (2 * (m k : ℝ))) by ring,
      hsplit] at hm₁
    have hm₂ := mul_lt_mul_of_pos_right hk₂ (Real.exp_pos (2 * (m k : ℝ)))
    rw [show (1 + C₂ * (Tseq k) ^ (-A₄)) * (((m k : ℝ) + 1) * Real.exp (-(m k : ℝ))) *
          Real.exp (2 * (m k : ℝ)) = (1 + C₂ * (Tseq k) ^ (-A₄)) * ((m k : ℝ) + 1) *
          (Real.exp (-(m k : ℝ)) * Real.exp (2 * (m k : ℝ))) by ring, hsplit] at hm₂
    have hnn₂ : 0 ≤ 1 + C₂ * (Tseq k) ^ (-A₄) := by positivity
    have hle₂ : (1 + C₂ * (Tseq k) ^ (-A₄)) * ((m k : ℝ) * Real.exp (m k : ℝ)) ≤
        (1 + C₂ * (Tseq k) ^ (-A₄)) * ((m k : ℝ) + 1) * Real.exp (m k : ℝ) := by
      calc (1 + C₂ * (Tseq k) ^ (-A₄)) * ((m k : ℝ) * Real.exp (m k : ℝ))
          = (1 + C₂ * (Tseq k) ^ (-A₄)) * (m k : ℝ) * Real.exp (m k : ℝ) := by ring
        _ ≤ _ := by gcongr; linarith
    exact ⟨(by gcongr; linarith : C₁ * (Tseq k) ^ (A₃ - A₂) * Real.exp (2 / C₀) *
        ((4 * (m k : ℝ) + 3) * Real.exp (m k : ℝ) + Real.exp (2 * (m k : ℝ))) ≤ _).trans_lt hm₁,
      hle₂.trans_lt hm₂⟩
  obtain ⟨k, hk_T, hk_err1, hk_err2⟩ :=
    ((hTseq_tendsto.eventually_ge_atTop T₀).and hev_err).exists
  let T : ℝ := Tseq k; let α : ℝ := lam (m k) / 2; let M : Finset ℕ := {m k}
  have hα_pos : 0 < α := half_pos (hlam_pos (m k))
  have hα_ge1 : 1 ≤ α := by
    dsimp only [α, lam]
    linarith [show (1 : ℝ) ≤ (m k : ℝ) by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)]
  have hM_li : LinearIndependent ℚ (fun x : M ↦ lam x.1) := by
    let _ : Unique M := ⟨⟨⟨m k, Finset.mem_singleton_self _⟩⟩,
      fun x ↦ Subtype.ext (Finset.mem_singleton.mp x.2)⟩
    rw [linearIndependent_unique_iff]; change lam (default : M).1 ≠ 0; exact (hlam_pos _).ne'
  have hS₄_sub : {n : ℕ | 1 ≤ n ∧ lam n ≤ 4 * α} ⊆ Set.Iic (4 * m k + 3) := fun n hn ↦ by
    have : 4 * α = 2 * ((m k : ℝ) + 1) := by dsimp only [α, lam]; ring
    have : (n : ℝ) + 1 ≤ 2 * ((m k : ℝ) + 1) := by linarith [hn.2]
    exact_mod_cast (by push_cast; linarith [show (0 : ℝ) ≤ (m k : ℝ) from Nat.cast_nonneg _] :
      (n : ℝ) ≤ ((4 * m k + 3 : ℕ) : ℝ))
  have hfin : {n : ℕ | 1 ≤ n ∧ lam n ≤ 4 * α}.Finite := (Set.finite_Iic _).subset hS₄_sub
  refine ⟨T, hk_T, α, hα_pos, M, Finset.singleton_nonempty _, hM_li, fun n hn ↦ by
      rw [Finset.mem_singleton.mp hn, show lam (m k) = 2 * α by dsimp only [α]; ring]
      exact ⟨mul_le_mul_of_nonneg_right hC₀.2.le hα_pos.le, le_rfl⟩, hfin, fun t ↦ ?_⟩
  have ha_mk : a (m k) = Real.exp (2 * (m k : ℝ)) := by dsimp only [a]; exact ite_eq_left ⟨k, rfl⟩
  have ha_le_exp_mk : ∀ n : ℕ, n < m (k + 1) → n ≠ m k → a n ≤ Real.exp (m k : ℝ) := by
    intro n hn_lt hn_ne; dsimp only [a]
    by_cases h : ∃ j : ℕ, m j = n
    · rw [ite_eq_left h]; rcases h with ⟨j, rfl⟩
      rcases lt_trichotomy j k with hj | rfl | hj
      · have := hm_gap j; have : m (j + 1) ≤ m k := hm_strictMono.monotone hj
        exact Real.exp_le_exp.mpr (by exact_mod_cast (by omega : 2 * m j ≤ m k))
      · exact absurd rfl hn_ne
      · have hk1_le : k + 1 ≤ j := hj; have := hm_strictMono.monotone hk1_le; omega
    · rw [ite_eq_right h]; exact Real.one_le_exp (Nat.cast_nonneg _)
  have hfloor_lt : ⌊T ^ A₁⌋₊ < m k := by dsimp only [m, T]; omega
  have hmk_lt_mk1 : 4 * m k + 3 < m (k + 1) := by linarith [hm_gap k]
  have hsum_I_le : ∑ n ∈ Finset.Icc 1 ⌊T ^ A₁⌋₊, a n ≤ (m k : ℝ) * Real.exp (m k : ℝ) :=
    (Finset.sum_le_sum fun n hn ↦ ha_le_exp_mk n
      (by have := (Finset.mem_Icc.mp hn).2; omega)
      (by have := (Finset.mem_Icc.mp hn).2; omega)).trans (by
        simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast hfloor_lt.le :
          (⌊T ^ A₁⌋₊ : ℝ) ≤ (m k : ℝ)) (Real.exp_nonneg (m k : ℝ)))
  have hsum_S₄_le : ∑ n ∈ hfin.toFinset, a n ≤
      (4 * (m k : ℝ) + 3) * Real.exp (m k : ℝ) + Real.exp (2 * (m k : ℝ)) := by
    have h1 : ∑ n ∈ hfin.toFinset, a n ≤ ∑ n ∈ Finset.Icc 1 (4 * m k + 3), a n :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ by
        have hmem := hfin.mem_toFinset.mp hn; exact Finset.mem_Icc.mpr ⟨hmem.1, hS₄_sub hmem⟩)
        fun n _ _ ↦ (ha_pos n).le
    have hmk_mem : m k ∈ Finset.Icc 1 (4 * m k + 3) :=
      Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), by omega⟩
    have hsplit := Finset.add_sum_erase (Finset.Icc 1 (4 * m k + 3)) a hmk_mem
    have hcard_le : ((Finset.Icc 1 (4 * m k + 3)).erase (m k)).card ≤ 4 * m k + 3 := by
      rw [Finset.card_erase_of_mem hmk_mem, Nat.card_Icc]; omega
    have herase_le : ∑ n ∈ (Finset.Icc 1 (4 * m k + 3)).erase (m k), a n ≤
        (4 * (m k : ℝ) + 3) * Real.exp (m k : ℝ) :=
      (Finset.sum_le_sum fun n hn ↦ ha_le_exp_mk n
        (by have := (Finset.mem_Icc.mp (Finset.mem_erase.mp hn).2).2; omega)
        (Finset.mem_erase.mp hn).1).trans (by
          simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le :
            (((Finset.Icc 1 (4 * m k + 3)).erase (m k)).card : ℝ) ≤ 4 * (m k : ℝ) + 3)
            (Real.exp_nonneg (m k : ℝ)))
    linarith [ha_mk, hsplit]
  have hlhs_le : ∑ n ∈ Finset.Icc 1 ⌊T ^ A₁⌋₊, a n * Real.cos (t * lam n) ≤
      (m k : ℝ) * Real.exp (m k : ℝ) :=
    (Finset.sum_le_sum fun n _ ↦ mul_le_of_le_one_right (ha_pos n).le (Real.cos_le_one _)).trans
      hsum_I_le
  have herr1_bd : C₁ * T ^ (A₃ - A₂) * Real.exp (2 * (M.card : ℝ) / C₀) *
      ∑ n ∈ hfin.toFinset, a n < Real.pi / (12 * Real.exp 1) * Real.exp (2 * (m k : ℝ)) := by
    rw [show (M.card : ℝ) = 1 by simp [M], mul_one]
    exact (mul_le_mul_of_nonneg_left hsum_S₄_le (by positivity)).trans_lt hk_err1
  have herr2_bd : (m k : ℝ) * Real.exp (m k : ℝ) + C₂ * (T ^ (-A₄) / α) *
      ∑ n ∈ Finset.Icc 1 ⌊T ^ A₁⌋₊, a n < Real.pi / (12 * Real.exp 1) *
      Real.exp (2 * (m k : ℝ)) := by
    have hdiv_le : T ^ (-A₄) / α ≤ T ^ (-A₄) := div_le_self (by positivity) hα_ge1
    have hsum_I_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ A₁⌋₊, a n :=
      Finset.sum_nonneg fun n _ ↦ (ha_pos n).le
    have : C₂ * (T ^ (-A₄) / α) * ∑ n ∈ Finset.Icc 1 ⌊T ^ A₁⌋₊, a n ≤
        C₂ * T ^ (-A₄) * ((m k : ℝ) * Real.exp (m k : ℝ)) :=
      (by gcongr : _ ≤ C₂ * T ^ (-A₄) * ∑ n ∈ Finset.Icc 1 ⌊T ^ A₁⌋₊, a n).trans (by gcongr)
    exact (by linarith : _ ≤ (1 + C₂ * T ^ (-A₄)) * ((m k : ℝ) * Real.exp (m k : ℝ))).trans_lt
      hk_err2
  rw [show ∑ n ∈ M, a n = Real.exp (2 * (m k : ℝ)) by rw [Finset.sum_singleton, ha_mk]]
  linarith [hlhs_le, herr1_bd, herr2_bd, show Real.pi / (4 * Real.exp 1) *
    Real.exp (2 * (m k : ℝ)) = 3 * (Real.pi / (12 * Real.exp 1) * Real.exp (2 * (m k : ℝ))) by
    ring, show 0 < Real.pi / (12 * Real.exp 1) * Real.exp (2 * (m k : ℝ)) by positivity]

/-- Concrete non-vacuity and $\mathbb{Q}$-linear dependence witness for `exists_mem_Icc_sum_cos_ge`:
even when the resonating frequencies are $\mathbb{Q}$-linearly dependent (`lam 1 = 1`, `lam 2 = 2`,
so `2 * lam 1 - 1 * lam 2 = 0`), the theorem yields an unconditional positive resonance lower
bound on the prescribed compact window. -/
theorem exists_linearDependent_resonance_pos :
    ∃ (A₁ A₂ A₃ A₄ T α C₀ : ℝ) (lam a : ℕ → ℝ) (M : Finset ℕ),
      0 < A₄ ∧ A₄ < A₃ ∧ A₃ < A₂ ∧ A₂ < A₁ ∧ 2 ≤ T ∧ 0 < α ∧ C₀ ∈ Set.Ioo (0 : ℝ) 2 ∧
      (∀ n, 0 ≤ lam n) ∧ (∀ n, 0 ≤ a n) ∧ M ⊆ Finset.Icc 1 ⌊T ^ A₁⌋₊ ∧
      (∀ n ∈ M, C₀ * α ≤ lam n ∧ lam n ≤ 2 * α) ∧ ¬ LinearIndependent ℚ (fun m : M ↦ lam m.1) ∧
      ∃ t ∈ Set.Icc (T ^ (A₃ / 2)) (2 * A₂ ^ 2 * T ^ A₂ * Real.log T ^ 2),
        0 < ∑ n ∈ Finset.Icc 1 ⌊T ^ A₁⌋₊, a n * Real.cos (t * lam n) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, T₀, hT₀, hbound⟩ := exists_mem_Icc_sum_cos_ge (A₁ := 4) (A₂ := 3)
    (A₃ := 2) (A₄ := 1) zero_lt_one one_lt_two (by norm_num) (by norm_num)
  let lam : ℕ → ℝ := fun n ↦ (n : ℝ); let M : Finset ℕ := {1, 2}
  let T : ℝ := max (max T₀ 4) (10 + 4 * (C₁ * Real.exp 4 + C₂))
  have hT_ge_4 : (4 : ℝ) ≤ T := le_trans (le_max_right _ _) (le_max_left _ _)
  have hT_pos : 0 < T := by linarith
  let a : ℕ → ℝ := fun n ↦ if n ∈ M then 1 else 0
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦ by dsimp only [a]; split_ifs <;> norm_num
  have hM_sub : M ⊆ Finset.Icc 1 ⌊T ^ (4 : ℝ)⌋₊ := fun n hn ↦ by
    have h4_le_T4 : (4 : ℝ) ≤ T ^ (4 : ℝ) := hT_ge_4.trans ((Real.rpow_one T).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)))
    have : 2 ≤ ⌊T ^ (4 : ℝ)⌋₊ := by
      rw [Nat.le_floor_iff (by positivity)]; norm_num at h4_le_T4 ⊢; linarith
    simp only [M, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hM_bd : ∀ n ∈ M, (1 : ℝ) * (1 : ℝ) ≤ lam n ∧ lam n ≤ 2 * (1 : ℝ) := fun n hn ↦ by
    rcases Finset.mem_insert.mp hn with rfl | hn' <;> [simp [lam];
      (rw [Finset.mem_singleton.mp hn']; simp [lam])]
  have hnot_li : ¬ LinearIndependent ℚ (fun m : M ↦ lam m.1) := fun hli ↦ by
    let m1 : M := ⟨1, Finset.mem_insert_self 1 {2}⟩
    let m2 : M := ⟨2, Finset.mem_insert_of_mem (Finset.mem_singleton_self 2)⟩
    have hm12 : m1 ≠ m2 := fun h ↦ by have := congrArg Subtype.val h; norm_num at this
    let f : M → ℚ := fun x ↦ if x = m1 then 2 else if x = m2 then -1 else 0
    have hf0 : ∑ x : M, f x • lam x.1 = 0 := by
      rw [show (Finset.univ : Finset M) = {m1, m2} by
          ext ⟨n, hn⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
            Subtype.ext_iff, true_iff]; simpa [M] using hn, Finset.sum_pair hm12]
      simp only [f, ↓reduceIte, hm12.symm, m1, m2, lam, Nat.cast_one, Nat.cast_ofNat, Rat.smul_def]
      norm_num
    have := Fintype.linearIndependent_iff.mp hli f hf0 m1; simp [f] at this
  obtain ⟨t, ht_mem, ht_le⟩ := hbound (le_trans (le_max_left _ _) (le_max_left _ _)) zero_lt_one
    ⟨zero_lt_one, one_lt_two⟩ lam a (fun n ↦ Nat.cast_nonneg n) ha_nn hM_sub hM_bd
  refine ⟨4, 3, 2, 1, T, 1, 1, lam, a, M, zero_lt_one, one_lt_two, by norm_num, by norm_num,
    by linarith, zero_lt_one, ⟨zero_lt_one, one_lt_two⟩, fun n ↦ Nat.cast_nonneg n, ha_nn, hM_sub,
    hM_bd, hnot_li, t, ht_mem, ?_⟩
  have hsum_M : ∑ n ∈ M, a n = 2 := by
    rw [Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]; norm_num [a, M]
  have hsum_I : ∑ n ∈ Finset.Icc 1 ⌊T ^ (4 : ℝ)⌋₊, a n = 2 := by
    rw [(Finset.sum_sdiff hM_sub (f := a)).symm, Finset.sum_eq_zero fun n hn ↦ by
      simp [a, (Finset.mem_sdiff.mp hn).2], zero_add, hsum_M]
  have hpi_gt : (1 / 2 : ℝ) < Real.pi / (4 * Real.exp 1) * 2 := by
    calc (1 / 2 : ℝ) < Real.pi * 2 / (4 * Real.exp 1) := (lt_div_iff₀ (by positivity)).mpr
          (by nlinarith [Real.pi_gt_three, Real.exp_one_lt_three])
      _ = Real.pi / (4 * Real.exp 1) * 2 := by ring
  have herr_small : C₁ * T ^ ((2 : ℝ) - 3) * Real.exp (2 * (M.card : ℝ) / 1) *
      ∑ n ∈ (Finset.Icc 1 ⌊T ^ (4 : ℝ)⌋₊).filter (fun n ↦ lam n ≤ 4 * 1), a n +
      C₂ * (T ^ (-(1 : ℝ)) / 1) * ∑ n ∈ Finset.Icc 1 ⌊T ^ (4 : ℝ)⌋₊, a n ≤ 1 / 2 := by
    rw [show (M.card : ℝ) = 2 by rw [Finset.card_pair (by norm_num : (1 : ℕ) ≠ 2)]; norm_num,
      show T ^ ((2 : ℝ) - 3) = T⁻¹ by rw [show (2 : ℝ) - 3 = -1 by ring, Real.rpow_neg_one],
      Real.rpow_neg_one, hsum_I, show (2 : ℝ) * 2 / 1 = 4 by norm_num]
    have h1 : C₁ * T⁻¹ * Real.exp 4 * ∑ n ∈ (Finset.Icc 1 ⌊T ^ (4 : ℝ)⌋₊).filter
        (fun n ↦ lam n ≤ 4 * 1), a n ≤ C₁ * T⁻¹ * Real.exp 4 * 2 := by
      gcongr; exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun n _ _ ↦ ha_nn n).trans_eq hsum_I
    have hdiv : 2 * (C₁ * Real.exp 4 + C₂) * T⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hT_pos]
      linarith [le_max_right (max T₀ 4) (10 + 4 * (C₁ * Real.exp 4 + C₂))]
    linarith
  rw [hsum_M] at ht_le; linarith

end PaperLib.AnalyticNumberTheory
