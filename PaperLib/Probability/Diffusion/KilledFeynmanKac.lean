module

public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.KolmogorovExpectation

import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Killed Feynman–Kac Semigroups, Law Invariance, Continuity, and Chapman–Kolmogorov Identity

This module develops the foundational semigroup theory of killed Feynman–Kac operators associated
with multivariate additive-noise SDEs `dX_t = φ₁(X_t) dt + (diffSqrt A) dW_t` (`A.PosSemidef`,
globally Lipschitz drift `φ₁`) on `Euc(d) = EuclideanSpace ℝ (Fin d)`:

1. **Extended exponential, zero indicator, occupation penalty, and killed Feynman–Kac semigroups**:
   `PaperLib.ProbabilityTheory.expExt`, `PaperLib.ProbabilityTheory.deltaZeroIndicator`,
   `PaperLib.ProbabilityTheory.occupationPenalty`, `PaperLib.ProbabilityTheory.killedFeynmanKac`,
   and `PaperLib.ProbabilityTheory.killedFeynmanKacExt` with their `_def`, `_apply`, positivity,
   bound, measurability, continuity, and bridge APIs.
2. **Measurability, law invariance, joint space-time continuity, and Chapman–Kolmogorov semigroup**:
   `PaperLib.ProbabilityTheory.measurable_intervalIntegral_pathwiseFlow`,
   `PaperLib.ProbabilityTheory.killedFeynmanKac_eq_integral_of_isStandardBrownianVec`,
   `PaperLib.ProbabilityTheory.killedFeynmanKac_eq_integral_of_isAdditiveNoiseProcess`,
   `PaperLib.ProbabilityTheory.killedFeynmanKacExt_eq_integral_of_isStandardBrownianVec`,
   `PaperLib.ProbabilityTheory.continuous_uncurry_killedFeynmanKac`,
   `PaperLib.ProbabilityTheory.continuousOn_killedFeynmanKac_time`,
   `PaperLib.ProbabilityTheory.killedFeynmanKac_add`, and
   `PaperLib.ProbabilityTheory.killedFeynmanKac_add_comm`.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix Metric ProbabilityTheory Set Topology WithLp
open scoped ENNReal Gradient NNReal Real

namespace PaperLib.ProbabilityTheory

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### Section 1: Extended exponential, occupation penalty, and killed Feynman–Kac operators -/

section BasicDefinitions

/-- Extended real exponential `expExt z = exp (-z.toReal)` on `[0, ∞)` and `0` at `⊤`. -/
def expExt (z : ℝ≥0∞) : ℝ := if z = ⊤ then 0 else Real.exp (-z.toReal)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.expExt`. -/
theorem expExt_def (z : ℝ≥0∞) : expExt z = if z = ⊤ then 0 else Real.exp (-z.toReal) := by rfl

/-- At `⊤`, `expExt ⊤ = 0`. -/
@[simp, grind =] theorem expExt_top : expExt ⊤ = 0 := by simp [expExt]

/-- At `0`, `expExt 0 = 1`. -/
@[simp, grind =] theorem expExt_zero : expExt 0 = 1 := by simp [expExt]

/-- For `r ≥ 0`, `expExt (ENNReal.ofReal r) = Real.exp (-r)`. -/
@[simp, grind =] theorem expExt_ofReal {r : ℝ} (hr : 0 ≤ r) :
    expExt (ENNReal.ofReal r) = Real.exp (-r) := by simp [expExt, ENNReal.toReal_ofReal hr]

/-- Nonnegativity of `expExt`. -/
theorem expExt_nonneg (z : ℝ≥0∞) : 0 ≤ expExt z := by
  rw [expExt_def]; split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]

/-- Upper bound `expExt z ≤ 1`. -/
theorem expExt_le_one (z : ℝ≥0∞) : expExt z ≤ 1 := by
  rw [expExt_def]; split_ifs
  · exact zero_le_one
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)

/-- Antitonicity of `expExt` on `ℝ≥0∞`. -/
theorem expExt_antitone : Antitone expExt := fun a b hab ↦ by
  rw [expExt_def, expExt_def]
  by_cases hb : b = ⊤
  · subst hb; simp only [ite_true]; split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]
  · have ha : a ≠ ⊤ := fun h ↦ hb (top_unique (h ▸ hab))
    simp only [ha, hb, ite_false]
    exact Real.exp_le_exp.mpr (neg_le_neg (ENNReal.toReal_mono hb hab))

/-- Continuity of `expExt : ℝ≥0∞ → ℝ`. -/
theorem continuous_expExt : Continuous expExt := by
  rw [continuous_iff_continuousAt]; intro z₀
  by_cases hz₀ : z₀ = ⊤
  · subst hz₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    let M : ℝ := max 0 (-Real.log (ε / 2))
    have hM_nn : 0 ≤ M := le_max_left _ _
    have hM_lt : Real.exp (-M) < ε := by
      have h1 : -M ≤ Real.log (ε / 2) := by
        dsimp only [M]; linarith [le_max_right (0 : ℝ) (-Real.log (ε / 2))]
      exact (Real.exp_le_exp.mpr h1).trans_lt
        ((Real.exp_log (half_pos hε)).trans_lt (half_lt_self hε))
    filter_upwards [Ioi_mem_nhds (ENNReal.ofReal_lt_top (r := M))] with z hz
    rw [expExt_top, Real.dist_eq, sub_zero, abs_of_nonneg (expExt_nonneg z)]
    by_cases hz_top : z = ⊤
    · subst hz_top; simpa using hε
    · rw [expExt_def, ite_eq_right_iff.mpr (fun h ↦ (hz_top h).elim)]
      exact (Real.exp_lt_exp.mpr
        (neg_lt_neg ((ENNReal.ofReal_lt_iff_lt_toReal hM_nn hz_top).mp hz))).trans hM_lt
  · have hev : expExt =ᶠ[𝓝 z₀] fun z ↦ Real.exp (-z.toReal) := by
      filter_upwards [Iio_mem_nhds (lt_top_iff_ne_top.mpr hz₀)] with z hz
      rw [expExt_def, ite_eq_right_iff.mpr (fun h ↦ (hz.ne h).elim)]
    exact ((Real.continuous_exp.continuousAt.comp
      (ENNReal.continuousAt_toReal hz₀).neg)).congr hev.symm

/-- Measurability of `expExt`. -/
theorem measurable_expExt : Measurable expExt := continuous_expExt.measurable

/-- Convergence of `Real.exp (-u a)` to `expExt z` whenever `u a ≥ 0` eventually and
`ENNReal.ofReal (u a) → z`. -/
theorem tendsto_expExt_of_tendsto {α : Type*} {l : Filter α} {u : α → ℝ} {z : ℝ≥0∞}
    (hu : Tendsto (fun a ↦ ENNReal.ofReal (u a)) l (𝓝 z)) (hu_nn : ∀ᶠ a in l, 0 ≤ u a) :
    Tendsto (fun a ↦ Real.exp (-u a)) l (𝓝 (expExt z)) :=
  ((continuous_expExt.tendsto z).comp hu).congr' (hu_nn.mono fun _ ha ↦ expExt_ofReal ha)

/-- Indicator of `{0}` in `ℝ`: `1` if `u = 0` and `0` otherwise. -/
def deltaZeroIndicator (u : ℝ) : ℝ := if u = 0 then 1 else 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.deltaZeroIndicator`. -/
theorem deltaZeroIndicator_def (u : ℝ) :
    deltaZeroIndicator u = if u = 0 then 1 else 0 := by rfl

/-- At `0`, `deltaZeroIndicator 0 = 1`. -/
@[simp] theorem deltaZeroIndicator_zero : deltaZeroIndicator 0 = 1 := by simp [deltaZeroIndicator]

/-- Away from `0`, `deltaZeroIndicator u = 0`. -/
theorem deltaZeroIndicator_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    deltaZeroIndicator u = 0 := by simp [deltaZeroIndicator, hu]

/-- Nonnegativity of `deltaZeroIndicator`. -/
theorem deltaZeroIndicator_nonneg (u : ℝ) : 0 ≤ deltaZeroIndicator u := by
  rw [deltaZeroIndicator_def]; split_ifs <;> norm_num

/-- Upper bound `deltaZeroIndicator u ≤ 1`. -/
theorem deltaZeroIndicator_le_one (u : ℝ) : deltaZeroIndicator u ≤ 1 := by
  rw [deltaZeroIndicator_def]; split_ifs <;> norm_num

/-- Measurability of `deltaZeroIndicator`. -/
theorem measurable_deltaZeroIndicator : Measurable deltaZeroIndicator :=
  Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const

/-- Singular occupation penalty `ε₂ * (1 - χ y) / χ y` valued in `ℝ≥0∞`. -/
def occupationPenalty {d : ℕ} (ε₂ : ℝ≥0) (χ : Euc(d) → ℝ) (y : Euc(d)) : ℝ≥0∞ :=
  (ε₂ : ℝ≥0∞) * ENNReal.ofReal (1 - χ y) / ENNReal.ofReal (χ y)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.occupationPenalty`. -/
theorem occupationPenalty_def {d : ℕ} (ε₂ : ℝ≥0) (χ : Euc(d) → ℝ) :
    occupationPenalty ε₂ χ =
      fun y ↦ (ε₂ : ℝ≥0∞) * ENNReal.ofReal (1 - χ y) / ENNReal.ofReal (χ y) := by rfl

/-- Evaluation lemma for `PaperLib.ProbabilityTheory.occupationPenalty`. -/
@[grind =] theorem occupationPenalty_apply {d : ℕ} (ε₂ : ℝ≥0) (χ : Euc(d) → ℝ)
    (y : Euc(d)) :
    occupationPenalty ε₂ χ y =
      (ε₂ : ℝ≥0∞) * ENNReal.ofReal (1 - χ y) / ENNReal.ofReal (χ y) := by rfl

/-- At `ε₂ = 0`, `occupationPenalty 0 χ y = 0`. -/
theorem occupationPenalty_zero_left {d : ℕ} (χ : Euc(d) → ℝ) (y : Euc(d)) :
    occupationPenalty 0 χ y = 0 := by simp [occupationPenalty_apply]

/-- Where `χ y > 0`, `occupationPenalty ε₂ χ y = ENNReal.ofReal (ε₂ * (1 - χ y) / χ y)`. -/
theorem occupationPenalty_of_pos {d : ℕ} (ε₂ : ℝ≥0) {χ : Euc(d) → ℝ} {y : Euc(d)}
    (hχ : 0 < χ y) :
    occupationPenalty ε₂ χ y = ENNReal.ofReal ((ε₂ : ℝ) * (1 - χ y) / χ y) := by
  rw [occupationPenalty_apply, ENNReal.ofReal_div_of_pos hχ,
    ENNReal.ofReal_mul ε₂.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- Where `χ y ≤ 0` and `0 < ε₂`, `occupationPenalty ε₂ χ y = ⊤`. -/
theorem occupationPenalty_of_le_zero {d : ℕ} {ε₂ : ℝ≥0} (hε₂ : 0 < ε₂) {χ : Euc(d) → ℝ}
    {y : Euc(d)} (hχ : χ y ≤ 0) : occupationPenalty ε₂ χ y = ⊤ := by
  have hnum : (ε₂ : ℝ≥0∞) * ENNReal.ofReal (1 - χ y) ≠ 0 :=
    mul_ne_zero (ENNReal.coe_ne_zero.mpr hε₂.ne') (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  rw [occupationPenalty_apply, ENNReal.ofReal_of_nonpos hχ, ENNReal.div_zero hnum]

/-- For an indicator `χ = S.indicator 1` and `0 < ε₂`, `occupationPenalty ε₂ χ y` is `0` on `S`
and `⊤` on `Sᶜ`. -/
theorem occupationPenalty_indicator {d : ℕ} {ε₂ : ℝ≥0} (hε₂ : 0 < ε₂) (S : Set (Euc(d)))
    (y : Euc(d)) :
    occupationPenalty ε₂ (S.indicator fun _ ↦ (1 : ℝ)) y =
      Sᶜ.indicator (fun _ ↦ (⊤ : ℝ≥0∞)) y := by
  by_cases hy : y ∈ S
  · simp [occupationPenalty_apply, hy]
  · rw [Set.indicator_of_mem (by simp [hy]), occupationPenalty_of_le_zero hε₂ (by simp [hy])]

/-- Measurability of `occupationPenalty ε₂ χ` whenever `χ` is measurable. -/
theorem measurable_occupationPenalty {d : ℕ} (ε₂ : ℝ≥0) {χ : Euc(d) → ℝ} (hχ : Measurable χ) :
    Measurable (occupationPenalty ε₂ χ) :=
  (measurable_const.mul ((measurable_const.sub hχ).ennreal_ofReal)).div hχ.ennreal_ofReal

/-- Canonical killed Feynman–Kac semigroup
`Q_t^q ψ(x) = E[ψ(Φ_t(x)) * exp(-∫_0^t q(Φ_r(x)) dr)]`. -/
def killedFeynmanKac {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (φ₁ : Euc(d) → Euc(d))
    (q ψ : Euc(d) → ℝ) (t : ℝ) (x : Euc(d)) : ℝ :=
  ∫ a, ψ (pathwiseFlow φ₁
      (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x t) *
    Real.exp (-∫ r in (0 : ℝ)..t, q (pathwiseFlow φ₁
      (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x r))
    ∂(canonicalBrownianMeasure d)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.killedFeynmanKac`. -/
theorem killedFeynmanKac_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (φ₁ : Euc(d) → Euc(d))
    (q ψ : Euc(d) → ℝ) (t : ℝ) :
    killedFeynmanKac A φ₁ q ψ t = fun x ↦
      ∫ a, ψ (pathwiseFlow φ₁
          (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x t) *
        Real.exp (-∫ r in (0 : ℝ)..t, q (pathwiseFlow φ₁
          (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x r))
        ∂(canonicalBrownianMeasure d) := by rfl

/-- Evaluation lemma for `PaperLib.ProbabilityTheory.killedFeynmanKac`. -/
@[grind =] theorem killedFeynmanKac_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (φ₁ : Euc(d) → Euc(d)) (q ψ : Euc(d) → ℝ) (t : ℝ) (x : Euc(d)) :
    killedFeynmanKac A φ₁ q ψ t x =
      ∫ a, ψ (pathwiseFlow φ₁
          (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x t) *
        Real.exp (-∫ r in (0 : ℝ)..t, q (pathwiseFlow φ₁
          (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x r))
        ∂(canonicalBrownianMeasure d) := by rfl

/-- At `t = 0`, `killedFeynmanKac A φ₁ q ψ 0 x = ψ x`. -/
theorem killedFeynmanKac_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (φ₁ : Euc(d) → Euc(d))
    (q ψ : Euc(d) → ℝ) (x : Euc(d)) : killedFeynmanKac A φ₁ q ψ 0 x = ψ x := by
  have : IsProbabilityMeasure (canonicalBrownianMeasure d) :=
    (isStandardBrownianVec_canonical d).isProbabilityMeasure
  simp [killedFeynmanKac_apply]

/-- At killing rate `q = 0`, `killedFeynmanKac A φ₁ 0 ψ t x` coincides with
`kolmogorovExpectationSolution A ψ φ₁ t x`. -/
theorem killedFeynmanKac_q_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (φ₁ : Euc(d) → Euc(d))
    (ψ : Euc(d) → ℝ) (t : ℝ) (x : Euc(d)) :
    killedFeynmanKac A φ₁ 0 ψ t x = kolmogorovExpectationSolution A ψ φ₁ t x := by
  simp [killedFeynmanKac_apply, kolmogorovExpectationSolution_def]

/-- Nonnegativity of `killedFeynmanKac` for nonnegative `ψ`. -/
theorem killedFeynmanKac_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (φ₁ : Euc(d) → Euc(d))
    (q : Euc(d) → ℝ) {ψ : Euc(d) → ℝ} (hψ : ∀ y, 0 ≤ ψ y) (t : ℝ) (x : Euc(d)) :
    0 ≤ killedFeynmanKac A φ₁ q ψ t x :=
  integral_nonneg fun _ ↦ mul_nonneg (hψ _) (Real.exp_pos _).le

/-- Contraction bound `|killedFeynmanKac A φ₁ q ψ t x| ≤ M₀` for nonnegative killing rate `q ≥ 0`
and `|ψ y| ≤ M₀` (`0 ≤ t`). -/
theorem abs_killedFeynmanKac_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (φ₁ : Euc(d) → Euc(d))
    {q ψ : Euc(d) → ℝ} {M₀ : ℝ} (hψ_bd : ∀ y, |ψ y| ≤ M₀) (hq_nn : ∀ y, 0 ≤ q y)
    {t : ℝ} (ht : 0 ≤ t) (x : Euc(d)) : |killedFeynmanKac A φ₁ q ψ t x| ≤ M₀ := by
  have : IsProbabilityMeasure (canonicalBrownianMeasure d) :=
    (isStandardBrownianVec_canonical d).isProbabilityMeasure
  rw [killedFeynmanKac_apply, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := M₀) (.of_forall fun a ↦ ?_)).trans_eq (by simp)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp1 : Real.exp (-∫ r in (0 : ℝ)..t, q (pathwiseFlow φ₁
      (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x r)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (intervalIntegral.integral_nonneg ht fun _ _ ↦ hq_nn _))
  exact (mul_le_mul (hψ_bd _) hexp1 (Real.exp_pos _).le
    ((abs_nonneg (ψ 0)).trans (hψ_bd 0))).trans_eq (mul_one M₀)

/-- Exponential growth bound `|killedFeynmanKac A φ₁ q ψ t x| ≤ M₀ * Real.exp (c * t)` when
`q` is continuous and bounded below by `-c`. -/
theorem abs_killedFeynmanKac_le_exp {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (φ₁ : Euc(d) → Euc(d)) {q ψ : Euc(d) → ℝ} {M₀ c : ℝ}
    (hψ_bd : ∀ y, |ψ y| ≤ M₀) (hq_cont : Continuous q) (hq_lb : ∀ y, -c ≤ q y)
    {t : ℝ} (ht : 0 ≤ t) (x : Euc(d)) :
    |killedFeynmanKac A φ₁ q ψ t x| ≤ M₀ * Real.exp (c * t) := by
  have hW := isStandardBrownianVec_canonical d
  have : IsProbabilityMeasure (canonicalBrownianMeasure d) := hW.isProbabilityMeasure
  rw [killedFeynmanKac_apply, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := M₀ * Real.exp (c * t))
    (.of_forall fun a ↦ ?_)).trans_eq (by simp)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hBw : Continuous (fun s ↦
      Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) :=
    (Matrix.toEuclideanLin (diffSqrt A)).continuous_of_finiteDimensional.comp (hW.continuous_path a)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) ht intervalIntegrable_const
    ((hq_cont.comp (continuous_pathwiseFlow φ₁ hBw x)).intervalIntegrable 0 t) (fun _ _ ↦ hq_lb _)
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, Function.comp_apply] at hmono
  exact mul_le_mul (hψ_bd _) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
    ((abs_nonneg (ψ 0)).trans (hψ_bd 0))

/-- Extended-valued killed Feynman–Kac semigroup
`Q_t^{∞, q} ψ(x) = E[ψ(Φ_t(x)) * expExt(∫⁻ r in Ioc 0 t, q(Φ_r(x)))]`
for `ℝ≥0∞`-valued killing potentials `q`. -/
def killedFeynmanKacExt {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (φ₁ : Euc(d) → Euc(d))
    (q : Euc(d) → ℝ≥0∞) (ψ : Euc(d) → ℝ) (t : ℝ) (x : Euc(d)) : ℝ :=
  ∫ a, ψ (pathwiseFlow φ₁
      (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x t) *
    expExt (∫⁻ r in Set.Ioc 0 t, q (pathwiseFlow φ₁
      (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x r))
    ∂(canonicalBrownianMeasure d)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.killedFeynmanKacExt`. -/
theorem killedFeynmanKacExt_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (φ₁ : Euc(d) → Euc(d))
    (q : Euc(d) → ℝ≥0∞) (ψ : Euc(d) → ℝ) (t : ℝ) :
    killedFeynmanKacExt A φ₁ q ψ t = fun x ↦
      ∫ a, ψ (pathwiseFlow φ₁
          (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x t) *
        expExt (∫⁻ r in Set.Ioc 0 t, q (pathwiseFlow φ₁
          (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x r))
        ∂(canonicalBrownianMeasure d) := by rfl

/-- Evaluation lemma for `PaperLib.ProbabilityTheory.killedFeynmanKacExt`. -/
@[grind =] theorem killedFeynmanKacExt_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (φ₁ : Euc(d) → Euc(d)) (q : Euc(d) → ℝ≥0∞) (ψ : Euc(d) → ℝ) (t : ℝ) (x : Euc(d)) :
    killedFeynmanKacExt A φ₁ q ψ t x =
      ∫ a, ψ (pathwiseFlow φ₁
          (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x t) *
        expExt (∫⁻ r in Set.Ioc 0 t, q (pathwiseFlow φ₁
          (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x r))
        ∂(canonicalBrownianMeasure d) := by rfl

/-- At `t = 0`, `killedFeynmanKacExt A φ₁ q ψ 0 x = ψ x`. -/
theorem killedFeynmanKacExt_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (φ₁ : Euc(d) → Euc(d))
    (q : Euc(d) → ℝ≥0∞) (ψ : Euc(d) → ℝ) (x : Euc(d)) :
    killedFeynmanKacExt A φ₁ q ψ 0 x = ψ x := by
  have : IsProbabilityMeasure (canonicalBrownianMeasure d) :=
    (isStandardBrownianVec_canonical d).isProbabilityMeasure
  simp [killedFeynmanKacExt_apply]

/-- At `q = 0`, `killedFeynmanKacExt A φ₁ 0 ψ t x = kolmogorovExpectationSolution A ψ φ₁ t x`. -/
theorem killedFeynmanKacExt_q_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (φ₁ : Euc(d) → Euc(d))
    (ψ : Euc(d) → ℝ) (t : ℝ) (x : Euc(d)) :
    killedFeynmanKacExt A φ₁ 0 ψ t x = kolmogorovExpectationSolution A ψ φ₁ t x := by
  simp [killedFeynmanKacExt_apply, kolmogorovExpectationSolution_def]

/-- Nonnegativity of `killedFeynmanKacExt` for nonnegative `ψ`. -/
theorem killedFeynmanKacExt_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (φ₁ : Euc(d) → Euc(d))
    (q : Euc(d) → ℝ≥0∞) {ψ : Euc(d) → ℝ} (hψ : ∀ y, 0 ≤ ψ y) (t : ℝ) (x : Euc(d)) :
    0 ≤ killedFeynmanKacExt A φ₁ q ψ t x :=
  integral_nonneg fun _ ↦ mul_nonneg (hψ _) (expExt_nonneg _)

/-- Contraction bound `|killedFeynmanKacExt A φ₁ q ψ t x| ≤ M₀` when `|ψ y| ≤ M₀`. -/
theorem abs_killedFeynmanKacExt_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (φ₁ : Euc(d) → Euc(d))
    (q : Euc(d) → ℝ≥0∞) {ψ : Euc(d) → ℝ} {M₀ : ℝ} (hψ_bd : ∀ y, |ψ y| ≤ M₀)
    (t : ℝ) (x : Euc(d)) : |killedFeynmanKacExt A φ₁ q ψ t x| ≤ M₀ := by
  have : IsProbabilityMeasure (canonicalBrownianMeasure d) :=
    (isStandardBrownianVec_canonical d).isProbabilityMeasure
  rw [killedFeynmanKacExt_apply, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := M₀) (.of_forall fun a ↦ ?_)).trans_eq (by simp)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (expExt_nonneg _)]
  exact (mul_le_mul (hψ_bd _) (expExt_le_one _) (expExt_nonneg _)
    ((abs_nonneg (ψ 0)).trans (hψ_bd 0))).trans_eq (mul_one M₀)

/-- Bridge between `killedFeynmanKacExt` and `killedFeynmanKac` for continuous nonnegative `q`
and `0 ≤ t`. -/
theorem killedFeynmanKacExt_of_nonneg_continuous {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (φ₁ : Euc(d) → Euc(d)) {q : Euc(d) → ℝ} (hq_cont : Continuous q)
    (hq_nn : ∀ y, 0 ≤ q y) (ψ : Euc(d) → ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Euc(d)) :
    killedFeynmanKacExt A φ₁ (fun y ↦ ENNReal.ofReal (q y)) ψ t x =
      killedFeynmanKac A φ₁ q ψ t x := by
  have hW := isStandardBrownianVec_canonical d
  rw [killedFeynmanKacExt_apply, killedFeynmanKac_apply]
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  have hBw : Continuous (fun s ↦
      Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) :=
    (Matrix.toEuclideanLin (diffSqrt A)).continuous_of_finiteDimensional.comp (hW.continuous_path a)
  have hint : IntervalIntegrable (fun r ↦ q (pathwiseFlow φ₁
      (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x r))
      volume 0 t :=
    (hq_cont.comp (continuous_pathwiseFlow φ₁ hBw x)).intervalIntegrable 0 t
  have h_eq : ∫⁻ r in Set.Ioc 0 t, ENNReal.ofReal (q (pathwiseFlow φ₁
      (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x r)) =
      ENNReal.ofReal (∫ r in (0 : ℝ)..t, q (pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x r)) := by
    rw [intervalIntegral.integral_of_le ht, ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hint) (.of_forall fun _ ↦ hq_nn _)]
  dsimp only
  rw [h_eq, expExt_ofReal (intervalIntegral.integral_nonneg ht fun _ _ ↦ hq_nn _)]

end BasicDefinitions

/-! ### Section 2: Measurable flow functional, law invariance, continuity, and semigroup -/

section LawInvarianceAndContinuity

private lemma eulerGridState_eq_add_sum_aux {d m : ℕ} (h : ℝ) (f₁ : Euc(d) → Euc(d))
    (B : Matrix (Fin d) (Fin m) ℝ) (w : ℝ → Euc(m)) (x : Euc(d)) (k : ℕ) :
    eulerGridState h f₁ B w x k =
      x + (∑ j ∈ Finset.range k, h • f₁ (eulerGridState h f₁ B w x j)) +
        Matrix.toEuclideanLin B (w ((k : ℝ) * h) - w 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [eulerGridState_succ, ih, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, map_sub]
    abel

private lemma norm_eulerGridState_le_aux {d : ℕ} {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0}
    (hφ₁ : LipschitzWith K φ₁) (B : Matrix (Fin d) (Fin d) ℝ) {t : ℝ} (ht : 0 ≤ t)
    {w : ℝ → Euc(d)} (hw0 : w 0 = 0) {Mw0 : ℝ} (hMw0 : 0 ≤ Mw0)
    (hBw_le : ∀ s ∈ Icc 0 t, ‖Matrix.toEuclideanLin B (w s)‖ ≤ Mw0)
    (x : Euc(d)) {h : ℝ} (hh : 0 < h) {k : ℕ} (hk : (k : ℝ) * h ≤ t) :
    ‖eulerGridState h φ₁ B w x k‖ ≤
      (‖x‖ + Mw0 + t * ‖φ₁ 0‖) * Real.exp (K * t) := by
  have hgrowth : ∀ z, ‖φ₁ z‖ ≤ ‖φ₁ 0‖ + K * ‖z‖ := fun z ↦ by
    have h1 := hφ₁.norm_sub_le z 0; have h2 := norm_sub_norm_le (φ₁ z) (φ₁ 0)
    simp only [sub_zero] at h1; linarith
  let A₀ : ℝ := ‖x‖ + Mw0 + t * ‖φ₁ 0‖
  have hA₀_nn : 0 ≤ A₀ := by dsimp only [A₀]; positivity
  have hgeom : ∀ j : ℕ, 1 + (K : ℝ) * h * ∑ l ∈ Finset.range j, (1 + (K : ℝ) * h) ^ l =
      (1 + (K : ℝ) * h) ^ j := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ, mul_add, ← add_assoc, ih, pow_succ]; ring
  have hind : ∀ j : ℕ, (j : ℝ) * h ≤ t →
      ‖eulerGridState h φ₁ B w x j‖ ≤ A₀ * (1 + (K : ℝ) * h) ^ j := fun j hj_le ↦ by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rw [eulerGridState_eq_add_sum_aux h φ₁ B w x j, hw0, sub_zero]
      have hBwj : ‖Matrix.toEuclideanLin B (w ((j : ℝ) * h))‖ ≤ Mw0 :=
        hBw_le _ ⟨mul_nonneg (Nat.cast_nonneg j) hh.le, hj_le⟩
      have hsum_norm : ‖∑ l ∈ Finset.range j, h • φ₁ (eulerGridState h φ₁ B w x l)‖ ≤
          (j : ℝ) * h * ‖φ₁ 0‖ +
            (K : ℝ) * h * ∑ l ∈ Finset.range j, ‖eulerGridState h φ₁ B w x l‖ := by
        calc ‖∑ l ∈ Finset.range j, h • φ₁ (eulerGridState h φ₁ B w x l)‖
            ≤ ∑ l ∈ Finset.range j, ‖h • φ₁ (eulerGridState h φ₁ B w x l)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ l ∈ Finset.range j,
                (h * ‖φ₁ 0‖ + (K : ℝ) * h * ‖eulerGridState h φ₁ B w x l‖) :=
              Finset.sum_le_sum fun l _ ↦ by
                rw [norm_smul, Real.norm_of_nonneg hh.le]
                linarith [mul_le_mul_of_nonneg_left
                  (hgrowth (eulerGridState h φ₁ B w x l)) hh.le]
          _ = (j : ℝ) * h * ‖φ₁ 0‖ +
                (K : ℝ) * h * ∑ l ∈ Finset.range j, ‖eulerGridState h φ₁ B w x l‖ := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                ← Finset.mul_sum]; ring
      have htri : ‖x + (∑ l ∈ Finset.range j, h • φ₁ (eulerGridState h φ₁ B w x l)) +
          Matrix.toEuclideanLin B (w ((j : ℝ) * h))‖ ≤
          ‖x‖ + ‖∑ l ∈ Finset.range j, h • φ₁ (eulerGridState h φ₁ B w x l)‖ +
            ‖Matrix.toEuclideanLin B (w ((j : ℝ) * h))‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      have hrec : ∑ l ∈ Finset.range j, ‖eulerGridState h φ₁ B w x l‖ ≤
          A₀ * ∑ l ∈ Finset.range j, (1 + (K : ℝ) * h) ^ l := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun l hl ↦ ih l (Finset.mem_range.mp hl)
          ((mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.mem_range.mp hl).le) hh.le).trans hj_le)
      have hKmul := mul_le_mul_of_nonneg_left hrec (mul_nonneg K.coe_nonneg hh.le)
      have ht_mul := mul_le_mul_of_nonneg_right hj_le (norm_nonneg (φ₁ 0))
      have hident : A₀ + (K : ℝ) * h * (A₀ * ∑ l ∈ Finset.range j, (1 + (K : ℝ) * h) ^ l) =
          A₀ * (1 + (K : ℝ) * h) ^ j := by
        calc A₀ + (K : ℝ) * h * (A₀ * ∑ l ∈ Finset.range j, (1 + (K : ℝ) * h) ^ l)
            = A₀ * (1 + (K : ℝ) * h * ∑ l ∈ Finset.range j, (1 + (K : ℝ) * h) ^ l) := by ring
          _ = A₀ * (1 + (K : ℝ) * h) ^ j := by rw [hgeom j]
      change ‖x + (∑ l ∈ Finset.range j, h • φ₁ (eulerGridState h φ₁ B w x l)) +
          Matrix.toEuclideanLin B (w ((j : ℝ) * h))‖ ≤ _
      linarith
  have h_exp : (1 + (K : ℝ) * h) ^ k ≤ Real.exp (K * t) := by
    have h2 : (1 + (K : ℝ) * h) ^ k ≤ (Real.exp ((K : ℝ) * h)) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((K : ℝ) * h)]) k
    rw [← Real.exp_nat_mul] at h2
    exact h2.trans (Real.exp_le_exp.mpr (by
      calc (k : ℝ) * ((K : ℝ) * h) = (K : ℝ) * ((k : ℝ) * h) := by ring
        _ ≤ (K : ℝ) * t := mul_le_mul_of_nonneg_left hk K.coe_nonneg))
  exact (hind k hk).trans (mul_le_mul_of_nonneg_left h_exp hA₀_nn)

private lemma measurable_eulerGridApprox_aux {d : ℕ} {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0}
    (hφ₁ : LipschitzWith K φ₁) (B : Matrix (Fin d) (Fin d) ℝ) (h : ℝ) :
    Measurable (fun q : Euc(d) × ℝ × (ℝ≥0 → Euc(d)) ↦
      eulerGridState h φ₁ B (fun s : ℝ ↦ q.2.2 s.toNNReal) q.1 ⌊q.2.1 / h⌋₊) := by
  let extPath : (ℝ≥0 → Euc(d)) → (ℝ → Euc(d)) := fun f s ↦ f s.toNNReal
  have hB_meas : Measurable (Matrix.toEuclideanLin B) :=
    (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.measurable
  have hstep : ∀ k : ℕ, Measurable (fun p : Euc(d) × (ℝ≥0 → Euc(d)) ↦
      eulerGridState h φ₁ B (extPath p.2) p.1 k) := fun k ↦ by
    induction k with
    | zero =>
      have heq0 : (fun p : Euc(d) × (ℝ≥0 → Euc(d)) ↦
          eulerGridState h φ₁ B (extPath p.2) p.1 0) = Prod.fst :=
        funext fun p ↦ eulerGridState_zero _ _ _ _ _
      rw [heq0]; exact measurable_fst
    | succ k ih =>
      have hinc : Measurable (fun p : Euc(d) × (ℝ≥0 → Euc(d)) ↦
          Matrix.toEuclideanLin B
            (extPath p.2 (((k : ℝ) + 1) * h) - extPath p.2 ((k : ℝ) * h))) :=
        hB_meas.comp
          (((measurable_pi_apply (((k : ℝ) + 1) * h).toNNReal).comp measurable_snd).sub
            ((measurable_pi_apply ((k : ℝ) * h).toNNReal).comp measurable_snd))
      have heq : (fun p : Euc(d) × (ℝ≥0 → Euc(d)) ↦
          eulerGridState h φ₁ B (extPath p.2) p.1 (k + 1)) = fun p ↦
          eulerGridState h φ₁ B (extPath p.2) p.1 k +
            h • φ₁ (eulerGridState h φ₁ B (extPath p.2) p.1 k) +
            Matrix.toEuclideanLin B
              (extPath p.2 (((k : ℝ) + 1) * h) - extPath p.2 ((k : ℝ) * h)) :=
        funext fun p ↦ eulerGridState_succ _ _ _ _ _ k
      rw [heq]; exact (ih.add ((hφ₁.continuous.measurable.comp ih).const_smul h)).add hinc
  have huncurry : Measurable (Function.uncurry
      (fun (p : Euc(d) × (ℝ≥0 → Euc(d))) (k : ℕ) ↦
        eulerGridState h φ₁ B (extPath p.2) p.1 k)) :=
    measurable_from_prod_countable_left hstep
  exact huncurry.comp
    ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
      (Measurable.nat_floor ((measurable_fst.comp measurable_snd).div_const h)))

private lemma tendsto_eulerGridApprox_aux {d : ℕ} {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0}
    (hφ₁ : LipschitzWith K φ₁) (B : Matrix (Fin d) (Fin d) ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x : Euc(d)) {w : ℝ → Euc(d)} (hw0 : w 0 = 0) (hw : Continuous w)
    {r : ℝ} (hr : r ∈ Icc 0 t) :
    Tendsto (fun m : ℕ ↦
        let hm := (t + 1) / ((m : ℝ) + 1)
        eulerGridState hm φ₁ B (fun s : ℝ ↦ (fun u : ℝ≥0 ↦ w u) s.toNNReal) x ⌊r / hm⌋₊)
      atTop (𝓝 (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (w s)) x r)) := by
  let h : ℕ → ℝ := fun m ↦ (t + 1) / ((m : ℝ) + 1)
  let extPath : (ℝ≥0 → Euc(d)) → (ℝ → Euc(d)) := fun f s ↦ f s.toNNReal
  let Bw : ℝ → Euc(d) := fun s ↦ Matrix.toEuclideanLin B (w s)
  have hBw_cont : Continuous Bw :=
    (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp hw
  have hBw0 : Bw 0 = 0 := by simp [Bw, hw0]
  obtain ⟨Mw, hMw⟩ :=
    (isCompact_Icc (a := 0) (b := t)).exists_bound_of_continuousOn hBw_cont.continuousOn
  let Mw0 : ℝ := max Mw 0
  have hMw0_nn : 0 ≤ Mw0 := le_max_right _ _
  have hBw_le : ∀ s ∈ Icc 0 t, ‖Bw s‖ ≤ Mw0 := fun s hs ↦ (hMw s hs).trans (le_max_left _ _)
  let X : ℝ → Unit → Euc(d) := fun s _ ↦ pathwiseFlow φ₁ Bw x s
  have hX : IsAdditiveNoiseProcess t (fun _ ↦ x) φ₁ id B (fun s _ ↦ w s) X := by
    rw [isAdditiveNoiseProcess_iff]
    exact ⟨fun _ ↦ (continuous_pathwiseFlow φ₁ hBw_cont x).continuousOn, fun s _ _ ↦ by
      simpa [X, Bw, hBw0] using pathwiseFlow_eq_integral hφ₁ hBw_cont x s⟩
  have hgrowth : ∀ z, ‖φ₁ z‖ ≤ ‖φ₁ 0‖ + K * ‖z‖ := fun z ↦ by
    have h1 := hφ₁.norm_sub_le z 0; have h2 := norm_sub_norm_le (φ₁ z) (φ₁ 0)
    simp only [sub_zero] at h1; linarith
  let C_grid : ℝ := (‖x‖ + Mw0 + t * ‖φ₁ 0‖) * Real.exp (K * t)
  let f_w : ℝ≥0 → Euc(d) := fun s ↦ w s
  have hgw : ∀ (m k : ℕ),
      eulerGridState (h m) φ₁ B (extPath f_w) x k =
        eulerGridState (h m) φ₁ B w x k := fun m k ↦ by
    induction k with
    | zero => simp only [eulerGridState_zero]
    | succ k ih =>
      have hm_nn : 0 ≤ h m := by dsimp only [h]; positivity
      have hk1 : 0 ≤ ((k : ℝ) + 1) * h m := mul_nonneg (by positivity) hm_nn
      have hk0 : 0 ≤ (k : ℝ) * h m := mul_nonneg (Nat.cast_nonneg k) hm_nn
      rw [eulerGridState_succ, eulerGridState_succ, ih]
      simp only [extPath, f_w, Real.coe_toNNReal _ hk1, Real.coe_toNNReal _ hk0]
  rw [Metric.tendsto_nhds]; intro ε hε
  let C_eul : ℝ := Real.exp (K * t) * K * t + 1
  have hCe_pos : 0 < C_eul := by positivity
  let M_d : ℝ := ‖φ₁ 0‖ + K * C_grid + 1
  have hMd_pos : 0 < M_d := by dsimp only [M_d, C_grid]; positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hBw_cont.continuousOn)
    (ε / (4 * C_eul)) (by positivity)
  let δ₀ : ℝ := min δ (ε / (4 * C_eul * M_d))
  have hδ₀_pos : 0 < δ₀ := lt_min hδ_pos (by positivity)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((t + 1) / δ₀)
  refine eventually_atTop.mpr ⟨M₀, fun m hm ↦ ?_⟩
  have hm_pos : 0 < h m := by dsimp only [h]; positivity
  have hm_lt : h m < δ₀ := by
    have hm_gt : (t + 1) / δ₀ < (m : ℝ) + 1 := by
      have h1 : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    rw [show h m = (t + 1) / ((m : ℝ) + 1) from rfl, div_lt_iff₀ (by positivity)]
    exact ((div_lt_iff₀ hδ₀_pos).mp hm_gt).trans_eq (mul_comm _ _)
  let Y : ℝ → Unit → Euc(d) := eulerProcess (h m) φ₁ B (fun s _ ↦ w s) x
  have hY : IsAdditiveNoiseProcess t (fun _ ↦ x) φ₁ (eulerGridFloor (h m)) B
      (fun s _ ↦ w s) Y :=
    isAdditiveNoiseProcess_eulerProcess hm_pos φ₁ B (fun _ ↦ hw0) (fun _ ↦ hw) x
  have hstep : ∀ s ∈ Icc 0 t,
      ‖Y s () - Y (eulerGridFloor (h m) s) ()‖ ≤ ε / (2 * C_eul) := fun s hs ↦ by
    rw [sub_eulerGridFloor_eq_of_isAdditiveNoiseProcess hm_pos hY hs ()]
    have hfl_mem : eulerGridFloor (h m) s ∈ Icc 0 t :=
      ⟨eulerGridFloor_nonneg _ _, (eulerGridFloor_le _ hs.1).trans hs.2⟩
    have hfl_le : (⌊s / h m⌋₊ : ℝ) * h m ≤ t := by
      have := (eulerGridFloor_le (h m) hs.1).trans hs.2
      rwa [eulerGridFloor_of_pos hm_pos, mul_comm] at this
    have hYfl_bd : ‖Y (eulerGridFloor (h m) s) ()‖ ≤ C_grid := by
      dsimp only [Y]; rw [eulerProcess_apply, eulerProcessPath_eulerGridFloor hm_pos]
      exact norm_eulerGridState_le_aux hφ₁ B ht hw0 hMw0_nn hBw_le x hm_pos hfl_le
    have hdrift : ‖(s - eulerGridFloor (h m) s) • φ₁ (Y (eulerGridFloor (h m) s) ())‖ ≤
        ε / (4 * C_eul) := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (eulerGridFloor_le _ hs.1))]
      have hφ_le : ‖φ₁ (Y (eulerGridFloor (h m) s) ())‖ ≤ M_d := by
        have := hgrowth (Y (eulerGridFloor (h m) s) ())
        have := mul_le_mul_of_nonneg_left hYfl_bd K.coe_nonneg
        dsimp only [M_d]; linarith
      calc (s - eulerGridFloor (h m) s) * ‖φ₁ (Y (eulerGridFloor (h m) s) ())‖
          ≤ h m * M_d := mul_le_mul (sub_eulerGridFloor_le hm_pos s) hφ_le
            (norm_nonneg _) hm_pos.le
        _ ≤ (ε / (4 * C_eul * M_d)) * M_d :=
            mul_le_mul_of_nonneg_right (hm_lt.le.trans (min_le_right _ _)) hMd_pos.le
        _ = ε / (4 * C_eul) := by field_simp [hMd_pos.ne']
    have hnoise : ‖Matrix.toEuclideanLin B (w s - w (eulerGridFloor (h m) s))‖ ≤
        ε / (4 * C_eul) := by
      have hdist : dist s (eulerGridFloor (h m) s) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (eulerGridFloor_le _ hs.1))]
        exact (sub_eulerGridFloor_le hm_pos s).trans_lt (hm_lt.trans_le (min_le_left _ _))
      simpa [Bw, dist_eq_norm, map_sub] using (hδ s hs _ hfl_mem hdist).le
    exact (norm_add_le _ _).trans ((add_le_add hdrift hnoise).trans_eq (by
      field_simp [hCe_pos.ne']; ring))
  have hint_le : ∫ s in (0 : ℝ)..r, ‖Y s () - Y (eulerGridFloor (h m) s) ()‖ ≤
      t * (ε / (2 * C_eul)) := by
    have hcontY : ContinuousOn (fun s ↦ Y s ()) (Icc 0 t) := hY.continuousOn_path ()
    have hfl_int : IntervalIntegrable (fun s ↦ Y (eulerGridFloor (h m) s) ()) volume 0 r := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1]
      have hpi : Measurable ((Icc 0 t).piecewise (fun s ↦ Y s ()) 0) :=
        hcontY.measurable_piecewise continuousOn_const measurableSet_Icc
      obtain ⟨My, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontY
      refine IntegrableOn.of_bound measure_Ioc_lt_top
        ((hpi.comp (measurable_eulerGridFloor (h m))).aestronglyMeasurable.congr <|
          (ae_restrict_mem measurableSet_Ioc).mono fun q hq ↦
            Set.piecewise_eq_of_mem _ _ _ ⟨eulerGridFloor_nonneg _ _,
              (eulerGridFloor_le _ hq.1.le).trans (hq.2.trans hr.2)⟩)
        |My| ((ae_restrict_mem measurableSet_Ioc).mono fun q hq ↦
          (hMy _ ⟨eulerGridFloor_nonneg _ _,
            (eulerGridFloor_le _ hq.1.le).trans (hq.2.trans hr.2)⟩).trans (le_abs_self _))
    have hnorm_int := (((hcontY.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc
      hr.1).sub hfl_int).norm
    calc ∫ s in (0 : ℝ)..r, ‖Y s () - Y (eulerGridFloor (h m) s) ()‖
        ≤ ∫ _s in (0 : ℝ)..r, (ε / (2 * C_eul)) :=
          intervalIntegral.integral_mono_on hr.1 hnorm_int intervalIntegrable_const
            fun s hs ↦ hstep s ⟨hs.1, hs.2.trans hr.2⟩
      _ = r * (ε / (2 * C_eul)) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ t * (ε / (2 * C_eul)) := mul_le_mul_of_nonneg_right hr.2 (by positivity)
  have hpert := norm_sub_le_exp_mul_integral_of_isAdditiveNoiseProcess K.coe_nonneg
    hφ₁.norm_sub_le (measurable_eulerGridFloor (h m))
    (fun s hs ↦ ⟨eulerGridFloor_nonneg _ _, (eulerGridFloor_le _ hs.1).trans hs.2⟩) hX hY hr ()
  have hterm2 : ‖Y r () - pathwiseFlow φ₁ Bw x r‖ < ε / 2 := by
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..r, ‖Y s () - Y (eulerGridFloor (h m) s) ()‖ :=
      intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ norm_nonneg _
    have h2 : ‖Y r () - pathwiseFlow φ₁ Bw x r‖ ≤
        (Real.exp (K * t) * K * t / C_eul) * (ε / 2) := by
      rw [norm_sub_rev]
      refine hpert.trans ((mul_le_mul (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hr.2 K.coe_nonneg))
        (mul_le_mul_of_nonneg_left hint_le K.coe_nonneg)
        (mul_nonneg K.coe_nonneg hint_nn) (Real.exp_pos _).le).trans_eq ?_)
      field_simp [hCe_pos.ne']
    have hfrac : Real.exp (K * t) * K * t / C_eul < 1 := by
      rw [div_lt_one hCe_pos]; dsimp only [C_eul]; linarith
    exact h2.trans_lt ((mul_lt_mul_of_pos_right hfrac (by positivity)).trans_eq (one_mul _))
  have hterm1 : ‖eulerGridState (h m) φ₁ B (extPath f_w) x ⌊r / h m⌋₊ - Y r ()‖ ≤ ε / 2 := by
    have hfl_eq : eulerGridState (h m) φ₁ B (extPath f_w) x ⌊r / h m⌋₊ =
        Y (eulerGridFloor (h m) r) () := by
      dsimp only [Y]; rw [hgw, eulerProcess_apply, eulerProcessPath_eulerGridFloor hm_pos]
    rw [hfl_eq, norm_sub_rev]
    have hCe1 : (1 : ℝ) ≤ C_eul := by
      dsimp only [C_eul]; linarith [show 0 ≤ Real.exp (K * t) * K * t by positivity]
    exact (hstep r hr).trans (div_le_div_of_nonneg_left hε.le zero_lt_two (by linarith))
  rw [dist_eq_norm]
  have htri := norm_add_le
    (eulerGridState (h m) φ₁ B (extPath f_w) x ⌊r / h m⌋₊ - Y r ())
    (Y r () - pathwiseFlow φ₁ Bw x r)
  have hsum : eulerGridState (h m) φ₁ B (extPath f_w) x ⌊r / h m⌋₊ - pathwiseFlow φ₁ Bw x r =
      (eulerGridState (h m) φ₁ B (extPath f_w) x ⌊r / h m⌋₊ - Y r ()) +
        (Y r () - pathwiseFlow φ₁ Bw x r) := by abel
  rw [hsum]; linarith

private lemma exists_measurable_flow_on_Icc {d : ℕ} {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0}
    (hφ₁ : LipschitzWith K φ₁) (B : Matrix (Fin d) (Fin d) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ F : Euc(d) × ℝ × (ℝ≥0 → Euc(d)) → Euc(d),
      Measurable F ∧
      ∀ (x : Euc(d)) (w : ℝ → Euc(d)), w 0 = 0 → Continuous w → ∀ r ∈ Icc 0 t,
        F (x, r, fun s : ℝ≥0 ↦ w s) =
          pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (w s)) x r := by
  let Lm : ℕ → Euc(d) × ℝ × (ℝ≥0 → Euc(d)) → Euc(d) := fun m q ↦
    let hm := (t + 1) / ((m : ℝ) + 1)
    eulerGridState hm φ₁ B (fun s : ℝ ↦ q.2.2 s.toNNReal) q.1 ⌊q.2.1 / hm⌋₊
  refine ⟨fun q ↦ limUnder (atTop : Filter ℕ) (fun m ↦ Lm m q),
    (StronglyMeasurable.limUnder (l := (atTop : Filter ℕ)) fun m : ℕ ↦
      (measurable_eulerGridApprox_aux hφ₁ B
        ((t + 1) / ((m : ℝ) + 1))).stronglyMeasurable).measurable,
    fun x w hw0 hw r hr ↦ (tendsto_eulerGridApprox_aux hφ₁ B ht x hw0 hw hr).limUnder_eq⟩

private lemma measurable_integral_restrict_Ioc {α : Type*} [MeasurableSpace α]
    {g : α × ℝ → ℝ} (hg : Measurable g) (t : ℝ) :
    Measurable (fun a : α ↦ ∫ r, g (a, r) ∂(volume.restrict (Set.Ioc 0 t))) :=
  hg.stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_path_pi {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ → Ω → Euc(d)}
    (hW : IsStandardBrownianVec W P) :
    Measurable (fun ω : Ω ↦ fun s : ℝ≥0 ↦ W s ω) :=
  measurable_pi_iff.mpr fun s : ℝ≥0 ↦ hW.measurable_eval s

private lemma measurable_integral_F {d : ℕ} {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → Euc(d)} (hW : IsStandardBrownianVec W P)
    {F : X × ℝ × (ℝ≥0 → Euc(d)) → Euc(d)} (hF : Measurable F)
    {q : Euc(d) → ℝ} (hq : Measurable q) (t : ℝ) :
    Measurable (fun p : X × Ω ↦ ∫ r in Set.Ioc 0 t, q (F (p.1, r, fun s : ℝ≥0 ↦ W s p.2))) := by
  have hfst1 : Measurable (fun pr : (X × Ω) × ℝ ↦ pr.1.1) :=
    measurable_fst.comp measurable_fst
  have hsnd1 : Measurable (fun pr : (X × Ω) × ℝ ↦ pr.1.2) :=
    measurable_snd.comp measurable_fst
  have hqF : Measurable (fun pr : (X × Ω) × ℝ ↦
      q (F (pr.1.1, pr.2, fun s : ℝ≥0 ↦ W s pr.1.2))) :=
    hq.comp (hF.comp
      (hfst1.prodMk (measurable_snd.prodMk ((measurable_path_pi hW).comp hsnd1))))
  exact measurable_integral_restrict_Ioc hqF t

private def flowApproxOnIcc {d : ℕ} {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0}
    (hφ₁ : LipschitzWith K φ₁) (B : Matrix (Fin d) (Fin d) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Euc(d) × ℝ × (ℝ≥0 → Euc(d)) → Euc(d) :=
  Classical.choose (exists_measurable_flow_on_Icc hφ₁ B ht)

private lemma measurable_flowApproxOnIcc {d : ℕ} {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0}
    (hφ₁ : LipschitzWith K φ₁) (B : Matrix (Fin d) (Fin d) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (flowApproxOnIcc hφ₁ B ht) :=
  (Classical.choose_spec (exists_measurable_flow_on_Icc hφ₁ B ht)).1

private lemma flowApproxOnIcc_eq {d : ℕ} {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0}
    (hφ₁ : LipschitzWith K φ₁) (B : Matrix (Fin d) (Fin d) ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x : Euc(d)) (w : ℝ → Euc(d)) (hw0 : w 0 = 0) (hw : Continuous w)
    {r : ℝ} (hr : r ∈ Icc 0 t) :
    flowApproxOnIcc hφ₁ B ht (x, r, fun s : ℝ≥0 ↦ w s) =
      pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (w s)) x r :=
  (Classical.choose_spec (exists_measurable_flow_on_Icc hφ₁ B ht)).2 x w hw0 hw r hr

private lemma measurable_of_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f g : α → β} (hf : Measurable f) (hfg : ∀ x, f x = g x) : Measurable g := by
  have : f = g := funext hfg
  subst this
  exact hf

/-- Joint measurability of the pathwise time integral
`(x, ω) ↦ ∫ r in 0..t, q (pathwiseFlow φ₁ (B ∘ W · ω) x r)` for any standard Brownian motion
`W`, globally Lipschitz drift `φ₁`, measurable observable `q`, and `0 ≤ t`. -/
theorem measurable_intervalIntegral_pathwiseFlow {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ → Ω → Euc(d)}
    (hW : IsStandardBrownianVec W P) (B : Matrix (Fin d) (Fin d) ℝ)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {q : Euc(d) → ℝ} (hq : Measurable q) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun p : Euc(d) × Ω ↦ ∫ r in (0 : ℝ)..t,
      q (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s p.2)) p.1 r)) := by
  have htoEuc : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → Euc(d)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  have hfromEuc : Measurable (fun x : Euc(d) ↦ x.ofLp) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  let F := flowApproxOnIcc hφ₁ B ht
  let F' : (Fin d → ℝ) × ℝ × (ℝ≥0 → Euc(d)) → Euc(d) :=
    fun q0 ↦ F (WithLp.toLp 2 q0.1, q0.2.1, q0.2.2)
  have hF' : Measurable F' :=
    (measurable_flowApproxOnIcc hφ₁ B ht).comp
      ((htoEuc.comp measurable_fst).prodMk measurable_snd)
  have hm_base : Measurable (fun p : (Fin d → ℝ) × Ω ↦
      ∫ r in (0 : ℝ)..t,
        q (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s p.2))
          (WithLp.toLp 2 p.1) r)) :=
    measurable_of_eq (measurable_integral_F hW hF' hq t) fun p ↦ by
      rw [intervalIntegral.integral_of_le ht]
      exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦
        congrArg q (flowApproxOnIcc_eq hφ₁ B ht (WithLp.toLp 2 p.1) _
          (hW.init_zero p.2) (hW.continuous_path p.2) ⟨hr.1.le, hr.2⟩)
  exact measurable_of_eq (hm_base.comp (hfromEuc.prodMap measurable_id)) fun p ↦ by simp

private lemma measurable_intervalIntegral_flow_at {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ → Ω → Euc(d)}
    (hW : IsStandardBrownianVec W P) (B : Matrix (Fin d) (Fin d) ℝ)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {q : Euc(d) → ℝ} (hq : Measurable q) {t : ℝ} (ht : 0 ≤ t) (x : Euc(d)) :
    Measurable (fun a : Ω ↦ ∫ r in (0 : ℝ)..t,
      q (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) x r)) :=
  measurable_of_eq ((measurable_intervalIntegral_pathwiseFlow hW B hφ₁ hq ht).comp
    (measurable_const.prodMk measurable_id)) fun _ ↦ rfl

private lemma expectation_flow_eq_of_isStandardBrownianVec {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ → Ω → Euc(d)}
    (hW : IsStandardBrownianVec W P) {g : (ℝ≥0 → Euc(d)) → ℝ} (hg : Measurable g)
    {G : (ℝ → Euc(d)) → ℝ}
    (hG : ∀ w : ℝ → Euc(d), w 0 = 0 → Continuous w → G w = g (fun s : ℝ≥0 ↦ w s)) :
    ∫ a, G (fun s ↦ canonicalBrownianProcess d s a) ∂(canonicalBrownianMeasure d) =
      ∫ a, G (fun s ↦ W s a) ∂P := by
  have hWc := isStandardBrownianVec_canonical d
  have h1 : (∫ a, G (fun s ↦ canonicalBrownianProcess d s a) ∂(canonicalBrownianMeasure d)) =
      ∫ a, g (fun s : ℝ≥0 ↦ canonicalBrownianProcess d s a) ∂(canonicalBrownianMeasure d) :=
    integral_congr_ae (.of_forall fun a ↦ hG _ (hWc.init_zero a) (hWc.continuous_path a))
  have h2 : (∫ a, G (fun s ↦ W s a) ∂P) = ∫ a, g (fun s : ℝ≥0 ↦ W s a) ∂P :=
    integral_congr_ae (.of_forall fun a ↦ hG _ (hW.init_zero a) (hW.continuous_path a))
  rw [h1, h2]
  exact ((hWc.identDistrib_nonneg hW).comp hg).integral_eq

/-- Law invariance of `killedFeynmanKac` for any standard `d`-dimensional Brownian motion `W` on
any probability space `(Ω, P)`, continuous `q, ψ`, Lipschitz `φ₁`, and `t ≥ 0`. -/
theorem killedFeynmanKac_eq_integral_of_isStandardBrownianVec {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ → Ω → Euc(d)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {q ψ : Euc(d) → ℝ} (hq_cont : Continuous q) (hψ_cont : Continuous ψ)
    {t : ℝ} (ht : 0 ≤ t) (x : Euc(d)) :
    killedFeynmanKac A φ₁ q ψ t x =
      ∫ a, ψ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (W s a)) x t) *
        Real.exp (-∫ r in (0 : ℝ)..t, q (pathwiseFlow φ₁
          (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (W s a)) x r)) ∂P := by
  obtain ⟨F, hF_meas, hF_eq⟩ := exists_measurable_flow_on_Icc hφ₁ (diffSqrt A) ht
  have hqF : Measurable (Function.uncurry fun (f : ℝ≥0 → Euc(d)) (r : ℝ) ↦ q (F (x, r, f))) :=
    hq_cont.measurable.comp
      (hF_meas.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst)))
  have hg : Measurable (fun f : ℝ≥0 → Euc(d) ↦
      ψ (F (x, t, f)) * Real.exp (-∫ r in Set.Ioc 0 t, q (F (x, r, f)))) :=
    (hψ_cont.measurable.comp (hF_meas.comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id)))).mul
      (Real.continuous_exp.measurable.comp
        hqF.stronglyMeasurable.integral_prod_right'.measurable.neg)
  rw [killedFeynmanKac_apply]
  refine expectation_flow_eq_of_isStandardBrownianVec hW hg
    (G := fun w ↦ ψ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (w s)) x t) *
      Real.exp (-∫ r in (0 : ℝ)..t, q (pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (w s)) x r)))
    fun w hw0 hw ↦ by
      rw [← hF_eq x w hw0 hw t ⟨ht, le_rfl⟩, intervalIntegral.integral_of_le ht]
      congr 3
      exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦
        congrArg q (hF_eq x w hw0 hw r ⟨hr.1.le, hr.2⟩).symm

/-- Exact SDE identification for `killedFeynmanKac`: for any standard Brownian motion `W` and
any exact additive-noise SDE solution `X` starting at `x` on `[0, T]`, `killedFeynmanKac` equals
the path-integral expectation of `X` for every `t ∈ [0, T]`. -/
theorem killedFeynmanKac_eq_integral_of_isAdditiveNoiseProcess {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ → Ω → Euc(d)}
    (hW : IsStandardBrownianVec W P) {T : ℝ} (A : Matrix (Fin d) (Fin d) ℝ)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {q ψ : Euc(d) → ℝ} (hq_cont : Continuous q) (hψ_cont : Continuous ψ)
    {x : Euc(d)} {X : ℝ → Ω → Euc(d)}
    (hX : IsAdditiveNoiseProcess T (fun _ ↦ x) φ₁ id (diffSqrt A) W X)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    killedFeynmanKac A φ₁ q ψ t x =
      ∫ a, ψ (X t a) * Real.exp (-∫ r in (0 : ℝ)..t, q (X r a)) ∂P := by
  rw [killedFeynmanKac_eq_integral_of_isStandardBrownianVec hW A hφ₁ hq_cont hψ_cont ht.1 x]
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (W s a)) :=
    (Matrix.toEuclideanLin (diffSqrt A)).continuous_of_finiteDimensional.comp (hW.continuous_path a)
  have hsol : SolvesAdditiveIntegralEqOn T φ₁
      (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (W s a)) x (fun s ↦ X s a) := by
    rw [solvesAdditiveIntegralEqOn_iff]
    exact ⟨hX.continuousOn_path a, fun s hs ↦ by
      simpa [hW.init_zero] using hX.eq_add_integral hs a⟩
  have heq := eqOn_pathwiseFlow_of_solvesAdditiveIntegralEqOn hφ₁ hBw hsol
  have hint_eq : (∫ r in (0 : ℝ)..t,
        q (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (W s a)) x r)) =
      ∫ r in (0 : ℝ)..t, q (X r a) :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le ht.1] at hr; exact congrArg q (heq ⟨hr.1, hr.2.trans ht.2⟩).symm
  dsimp only; rw [← heq ht, hint_eq]

/-- Law invariance of `killedFeynmanKacExt` for any standard Brownian motion `W`, measurable
`q : Euc(d) → ℝ≥0∞`, measurable `ψ : Euc(d) → ℝ`, Lipschitz `φ₁`, and `t ≥ 0`. -/
theorem killedFeynmanKacExt_eq_integral_of_isStandardBrownianVec {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ → Ω → Euc(d)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {q : Euc(d) → ℝ≥0∞} (hq : Measurable q) {ψ : Euc(d) → ℝ} (hψ : Measurable ψ)
    {t : ℝ} (ht : 0 ≤ t) (x : Euc(d)) :
    killedFeynmanKacExt A φ₁ q ψ t x =
      ∫ a, ψ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (W s a)) x t) *
        expExt (∫⁻ r in Set.Ioc 0 t, q (pathwiseFlow φ₁
          (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (W s a)) x r)) ∂P := by
  obtain ⟨F, hF_meas, hF_eq⟩ := exists_measurable_flow_on_Icc hφ₁ (diffSqrt A) ht
  have hqF : Measurable (Function.uncurry fun (f : ℝ≥0 → Euc(d)) (r : ℝ) ↦ q (F (x, r, f))) :=
    hq.comp (hF_meas.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst)))
  have hg : Measurable (fun f : ℝ≥0 → Euc(d) ↦
      ψ (F (x, t, f)) * expExt (∫⁻ r in Set.Ioc 0 t, q (F (x, r, f)))) :=
    (hψ.comp (hF_meas.comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id)))).mul
      (measurable_expExt.comp hqF.lintegral_prod_right')
  rw [killedFeynmanKacExt_apply]
  refine expectation_flow_eq_of_isStandardBrownianVec hW hg
    (G := fun w ↦ ψ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (w s)) x t) *
      expExt (∫⁻ r in Set.Ioc 0 t, q (pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (w s)) x r)))
    fun w hw0 hw ↦ by
      rw [← hF_eq x w hw0 hw t ⟨ht, le_rfl⟩]
      congr 2
      exact setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦
        congrArg q (hF_eq x w hw0 hw r ⟨hr.1.le, hr.2⟩).symm

private lemma abs_intervalIntegral_le_mul {f : ℝ → ℝ} {M t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ r, |f r| ≤ M) : |∫ r in (0 : ℝ)..t, f r| ≤ M * t := by
  have h1 : ‖∫ r in (0 : ℝ)..t, f r‖ ≤ ∫ _ in (0 : ℝ)..t, M :=
    intervalIntegral.norm_integral_le_of_norm_le ht
      (.of_forall fun r _ ↦ (Real.norm_eq_abs _).trans_le (hf r)) intervalIntegrable_const
  rw [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul] at h1
  exact h1.trans_eq (by ring)

/-- Joint space-time continuity of `killedFeynmanKac A φ₁ q ψ` on `[0, ∞) × ℝ^d` for bounded
continuous `q, ψ` and globally Lipschitz `φ₁`. -/
theorem continuous_uncurry_killedFeynmanKac {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {q ψ : Euc(d) → ℝ} (hq_cont : Continuous q) (hψ_cont : Continuous ψ)
    {M_q M₀ : ℝ} (hq_bd : ∀ y, |q y| ≤ M_q) (hψ_bd : ∀ y, |ψ y| ≤ M₀) :
    ContinuousOn (Function.uncurry (killedFeynmanKac A φ₁ q ψ)) (Ici 0 ×ˢ univ) := by
  have hW := isStandardBrownianVec_canonical d
  have : IsProbabilityMeasure (canonicalBrownianMeasure d) := hW.isProbabilityMeasure
  let Mq' : ℝ := max M_q 0
  let M0' : ℝ := max M₀ 0
  have hMq'_nn : 0 ≤ Mq' := le_max_right _ _
  have hM0'_nn : 0 ≤ M0' := le_max_right _ _
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  rintro ⟨⟨t₀, x₀⟩, ht₀, _⟩
  let S : Set (ℝ × Euc(d)) := Ici 0 ×ˢ univ
  refine continuousAt_of_dominated (bound := fun _ ↦ M0' * Real.exp (Mq' * (t₀ + 1)))
    (.of_forall fun ⟨⟨t, x⟩, ht, _⟩ ↦ ?_) ?_ (integrable_const _) (.of_forall fun a ↦ ?_)
  · have hint_meas :=
      measurable_intervalIntegral_flow_at hW (diffSqrt A) hφ₁ hq_cont.measurable ht x
    exact ((hψ_cont.measurable.comp (IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁
      (diffSqrt A) x ht)).mul
      (Real.continuous_exp.measurable.comp hint_meas.neg)).aestronglyMeasurable
  · filter_upwards [(continuous_fst.comp continuous_subtype_val).continuousAt.eventually
        (Iio_mem_nhds (lt_add_one t₀))] with ⟨⟨t, x⟩, ht, _⟩ htt₁
    refine .of_forall fun a ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hq_int_le : |∫ r in (0 : ℝ)..t, q (pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x r)| ≤
        Mq' * t :=
      abs_intervalIntegral_le_mul ht fun _ ↦ (hq_bd _).trans (le_max_left _ _)
    exact mul_le_mul ((hψ_bd _).trans (le_max_left _ _))
      (Real.exp_le_exp.mpr (((neg_le_abs _).trans hq_int_le).trans
        (mul_le_mul_of_nonneg_left htt₁.le hMq'_nn)))
      (Real.exp_pos _).le hM0'_nn
  · let Bw : ℝ → Euc(d) := fun s ↦
      Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)
    have hBw : Continuous Bw :=
      (Matrix.toEuclideanLin (diffSqrt A)).continuous_of_finiteDimensional.comp
        (hW.continuous_path a)
    have hΦ_cont : Continuous (fun p : S ↦ pathwiseFlow φ₁ Bw p.1.2 p.1.1) :=
      (continuous_uncurry_pathwiseFlow hφ₁ hBw).comp
        ((continuous_snd.comp continuous_subtype_val).prodMk
          (continuous_fst.comp continuous_subtype_val))
    have hint_cont : ContinuousAt
        (fun p : S ↦ ∫ r in (0 : ℝ)..p.1.1, q (pathwiseFlow φ₁ Bw p.1.2 r))
        ⟨⟨t₀, x₀⟩, ht₀, trivial⟩ := by
      rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
      let T_b : ℝ := t₀ + 2
      have hTb_pos : 0 < T_b := by have ht₀' : 0 ≤ t₀ := ht₀; dsimp only [T_b]; linarith
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
        (((isCompact_closedBall x₀ 1).prod isCompact_Icc).uniformContinuousOn_of_continuous
          (hq_cont.comp (continuous_uncurry_pathwiseFlow hφ₁ hBw)).continuousOn)
        (ε / (2 * T_b)) (by positivity)
      let δ : ℝ := min (min 1 (ε / (2 * (Mq' + 1)))) δ₁
      have hδ_pos : 0 < δ := lt_min (lt_min zero_lt_one (by positivity)) hδ₁_pos
      rw [Metric.eventually_nhds_iff]
      refine ⟨δ, hδ_pos, fun {p} hp ↦ ?_⟩
      have hpt : |p.1.1 - t₀| < δ := by
        simpa [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq] using
          (le_max_left (dist p.1.1 t₀) (dist p.1.2 x₀)).trans_lt hp
      have hpx : dist p.1.2 x₀ < δ := (le_max_right (dist p.1.1 t₀) (dist p.1.2 x₀)).trans_lt hp
      have ht_le1 : p.1.1 ≤ t₀ + 1 := by
        linarith [(abs_lt.mp (hpt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))).2]
      have hx_ball : p.1.2 ∈ closedBall x₀ 1 :=
        mem_closedBall.mpr (hpx.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
      have hqΦ_cont : ∀ z, Continuous (fun r ↦ q (pathwiseFlow φ₁ Bw z r)) :=
        fun z ↦ hq_cont.comp (continuous_pathwiseFlow φ₁ hBw z)
      let I1 : ℝ := ∫ r in (0 : ℝ)..p.1.1, q (pathwiseFlow φ₁ Bw p.1.2 r)
      let I2 : ℝ := ∫ r in (0 : ℝ)..p.1.1, q (pathwiseFlow φ₁ Bw x₀ r)
      let I3 : ℝ := ∫ r in (0 : ℝ)..t₀, q (pathwiseFlow φ₁ Bw x₀ r)
      have h1 : |I1 - I2| ≤ ε / 2 := by
        have hsub := intervalIntegral.integral_sub
          ((hqΦ_cont p.1.2).intervalIntegrable (μ := volume) 0 p.1.1)
          ((hqΦ_cont x₀).intervalIntegrable (μ := volume) 0 p.1.1)
        dsimp only [I1, I2]; rw [← hsub, ← Real.norm_eq_abs]
        have hle : ‖∫ r in (0 : ℝ)..p.1.1,
              (q (pathwiseFlow φ₁ Bw p.1.2 r) - q (pathwiseFlow φ₁ Bw x₀ r))‖ ≤
            ∫ _ in (0 : ℝ)..p.1.1, (ε / (2 * T_b)) :=
          intervalIntegral.norm_integral_le_of_norm_le p.2.1
            (.of_forall fun r hr ↦ ?_) (intervalIntegrable_const (μ := volume))
        · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
          refine hle.trans ?_
          calc p.1.1 * (ε / (2 * T_b)) ≤ T_b * (ε / (2 * T_b)) :=
                mul_le_mul_of_nonneg_right (by dsimp only [T_b]; linarith) (by positivity)
            _ = ε / 2 := by field_simp [hTb_pos.ne']
        · have hr_mem : r ∈ Icc 0 (t₀ + 1) := ⟨hr.1.le, hr.2.trans ht_le1⟩
          have hdist_pr : dist (p.1.2, r) (x₀, r) < δ₁ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
            exact hpx.trans_le (min_le_right _ _)
          exact (hδ₁ (p.1.2, r) ⟨hx_ball, hr_mem⟩ (x₀, r) ⟨mem_closedBall_self zero_le_one, hr_mem⟩
            hdist_pr).le
      have h2 : |I2 - I3| < ε / 2 := by
        have hsub2 := intervalIntegral.integral_interval_sub_left
          ((hqΦ_cont x₀).intervalIntegrable (μ := volume) 0 p.1.1)
          ((hqΦ_cont x₀).intervalIntegrable (μ := volume) 0 t₀)
        dsimp only [I2, I3]; rw [← Real.norm_eq_abs, congrArg norm hsub2]
        have hle : ‖∫ r in t₀..p.1.1, q (pathwiseFlow φ₁ Bw x₀ r)‖ ≤ Mq' * |p.1.1 - t₀| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun r _ ↦
            (Real.norm_eq_abs _).trans_le ((hq_bd _).trans (le_max_left _ _))
        refine hle.trans_lt ?_
        have hpt2 : |p.1.1 - t₀| < ε / (2 * (Mq' + 1)) :=
          hpt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
        have hMq1_pos : 0 < Mq' + 1 := by positivity
        calc Mq' * |p.1.1 - t₀| ≤ (Mq' + 1) * |p.1.1 - t₀| := by
              nlinarith [abs_nonneg (p.1.1 - t₀)]
          _ < (Mq' + 1) * (ε / (2 * (Mq' + 1))) := mul_lt_mul_of_pos_left hpt2 hMq1_pos
          _ = ε / 2 := by field_simp [hMq1_pos.ne']
      rw [Real.dist_eq]
      exact (abs_sub_le I1 I2 I3).trans_lt ((add_lt_add_of_le_of_lt h1 h2).trans_eq (add_halves ε))
    exact (hψ_cont.continuousAt.comp hΦ_cont.continuousAt).mul
      (Real.continuous_exp.continuousAt.comp hint_cont.neg)

/-- Time continuity of `t ↦ killedFeynmanKac A φ₁ q ψ t x` on `[0, ∞)` for bounded continuous
`q, ψ` and globally Lipschitz `φ₁`. -/
theorem continuousOn_killedFeynmanKac_time {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {q ψ : Euc(d) → ℝ} (hq_cont : Continuous q) (hψ_cont : Continuous ψ)
    {M_q M₀ : ℝ} (hq_bd : ∀ y, |q y| ≤ M_q) (hψ_bd : ∀ y, |ψ y| ≤ M₀) (x : Euc(d)) :
    ContinuousOn (fun t ↦ killedFeynmanKac A φ₁ q ψ t x) (Ici 0) :=
  (continuous_uncurry_killedFeynmanKac A hφ₁ hq_cont hψ_cont hq_bd hψ_bd).comp
    (continuousOn_id.prodMk continuousOn_const) (fun _ ht ↦ ⟨ht, mem_univ x⟩)

private lemma isStandardBrownianVec_concat {d : ℕ} {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {W₁ : ℝ → Ω₁ → Euc(d)} {W₂ : ℝ → Ω₂ → Euc(d)}
    (hW₁ : IsStandardBrownianVec W₁ P₁) (hW₂ : IsStandardBrownianVec W₂ P₂)
    {h : ℝ} (hh : 0 ≤ h) :
    IsStandardBrownianVec
      (fun t (p : Ω₁ × Ω₂) ↦ if t ≤ h then W₁ t p.1 else W₁ h p.1 + W₂ (t - h) p.2)
      (P₁.prod P₂) := by
  have : IsProbabilityMeasure P₁ := hW₁.isProbabilityMeasure
  have : IsProbabilityMeasure P₂ := hW₂.isProbabilityMeasure
  let Wc : ℝ → Ω₁ × Ω₂ → Euc(d) :=
    fun t p ↦ if t ≤ h then W₁ t p.1 else W₁ h p.1 + W₂ (t - h) p.2
  refine ⟨fun p ↦ by simp [hh, hW₁.init_zero], fun p ↦ ?_, fun t ↦ ?_, fun i ↦ ?_, ?_⟩
  · have hjoin : (fun t ↦ Wc t p) =
        fun t ↦ W₁ (min t h) p.1 + W₂ (max (t - h) 0) p.2 := funext fun t ↦ by
      dsimp only [Wc]; split_ifs with ht
      · rw [min_eq_left ht, max_eq_right (sub_nonpos.mpr ht), hW₂.init_zero, add_zero]
      · push Not at ht; rw [min_eq_right ht.le, max_eq_left (sub_nonneg.mpr ht.le)]
    rw [hjoin]
    exact ((hW₁.continuous_path p.1).comp (continuous_id.min continuous_const)).add
      ((hW₂.continuous_path p.2).comp ((continuous_id.sub continuous_const).max continuous_const))
  · by_cases ht : t ≤ h
    · exact measurable_of_eq ((hW₁.measurable_eval t).comp measurable_fst) fun _ ↦ by simp [ht]
    · exact measurable_of_eq (((hW₁.measurable_eval h).comp measurable_fst).add
        ((hW₂.measurable_eval (t - h)).comp measurable_snd)) fun _ ↦ by simp [ht]
  · let h' : ℝ≥0 := ⟨h, hh⟩
    let B₁ : ℝ≥0 → Ω₁ × Ω₂ → ℝ := fun t p ↦ W₁ t p.1 i
    let B₂ : ℝ≥0 → Ω₁ × Ω₂ → ℝ := fun t p ↦ W₂ t p.2 i
    have hB₁ : IsPreBrownianReal B₁ (P₁.prod P₂) :=
      ⟨fun I ↦ ((hW₁.coord_preBrownian i).hasLaw I).fun_comp
        (MeasureTheory.measurePreserving_fst (μ := P₁) (ν := P₂)).hasLaw⟩
    have hB₂ : IsPreBrownianReal B₂ (P₁.prod P₂) :=
      ⟨fun I ↦ ((hW₂.coord_preBrownian i).hasLaw I).fun_comp
        (MeasureTheory.measurePreserving_snd (μ := P₁) (ν := P₂)).hasLaw⟩
    have hBc_eq : (fun (t : ℝ≥0) p ↦ Wc t p i) =
        fun (t : ℝ≥0) p ↦ B₁ (min t h') p + B₂ (t - h') p := funext fun t ↦ funext fun p ↦ by
      dsimp only [Wc, B₁, B₂]; split_ifs with ht
      · have hle : t ≤ h' := ht
        rw [min_eq_left hle, tsub_eq_zero_of_le hle, NNReal.coe_zero, hW₂.init_zero]; simp
      · push Not at ht; have hlt : h' < t := ht
        rw [min_eq_right hlt.le, NNReal.coe_sub hlt.le]; rfl
    rw [hBc_eq]
    have hgp : IsGaussianProcess (fun (t : ℝ≥0) p ↦ B₁ (min t h') p + B₂ (t - h') p)
        (P₁.prod P₂) := by
      refine ⟨fun I ↦ ?_⟩
      let J₁ : Finset ℝ≥0 := I.image fun t ↦ min t h'
      let L₁ : (J₁ → ℝ) →ₗ[ℝ] (I → ℝ) :=
        { toFun := fun f t ↦ f ⟨min t.1 h', Finset.mem_image_of_mem _ t.2⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      let J₂ : Finset ℝ≥0 := I.image fun t ↦ t - h'
      let L₂ : (J₂ → ℝ) →ₗ[ℝ] (I → ℝ) :=
        { toFun := fun f t ↦ f ⟨t.1 - h', Finset.mem_image_of_mem _ t.2⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hm_1 : Measurable (fun a₁ (t : I) ↦ W₁ ((min t.1 h' : ℝ≥0) : ℝ) a₁ i) :=
        measurable_pi_iff.mpr fun t ↦
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
            (hW₁.measurable_eval ((min t.1 h' : ℝ≥0) : ℝ))
      have hm_2 : Measurable (fun a₂ (t : I) ↦ W₂ ((t.1 - h' : ℝ≥0) : ℝ) a₂ i) :=
        measurable_pi_iff.mpr fun t ↦
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
            (hW₂.measurable_eval ((t.1 - h' : ℝ≥0) : ℝ))
      exact (iIndepFun.hasGaussianLaw_fun_add
        ((hB₁.isGaussianProcess.hasGaussianLaw J₁).map_fun L₁.toContinuousLinearMap)
        ((hB₂.isGaussianProcess.hasGaussianLaw J₂).map_fun L₂.toContinuousLinearMap)
        (indepFun_prod (μ := P₁) (ν := P₂) hm_1 hm_2)).congr (.of_forall fun _ ↦ rfl)
    refine hgp.isPreBrownianReal_of_covariance (fun t ↦ ?_) (fun s t hst ↦ ?_)
    · change ∫ p, (B₁ (min t h') p + B₂ (t - h') p) ∂(P₁.prod P₂) = 0
      rw [integral_add (hB₁.integrable_eval _) (hB₂.integrable_eval _),
        hB₁.integral_eval, hB₂.integral_eval, add_zero]
    · have hind : ∀ u v : ℝ≥0, IndepFun (B₁ u) (B₂ v) (P₁.prod P₂) := fun u v ↦
        indepFun_prod (μ := P₁) (ν := P₂)
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hW₁.measurable_eval u))
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hW₂.measurable_eval v))
      have hm1 : ∀ u, MemLp (B₁ u) 2 (P₁.prod P₂) := fun u ↦
        (hB₁.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
      have hm2 : ∀ u, MemLp (B₂ u) 2 (P₁.prod P₂) := fun u ↦
        (hB₂.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
      change cov[B₁ (min s h') + B₂ (s - h'), B₁ (min t h') + B₂ (t - h'); P₁.prod P₂] = (s : ℝ)
      rw [covariance_add_left (hm1 _) (hm2 _) ((hm1 _).add (hm2 _)),
        covariance_add_right (hm1 _) (hm1 _) (hm2 _),
        covariance_add_right (hm2 _) (hm1 _) (hm2 _),
        (hind _ _).covariance_eq_zero (hm1 _) (hm2 _),
        (hind _ _).symm.covariance_eq_zero (hm2 _) (hm1 _),
        add_zero, zero_add, hB₁.covariance_eval, hB₂.covariance_eval,
        min_eq_left (min_le_min_right h' hst), min_eq_left (tsub_le_tsub_right hst h')]
      rcases le_total s h' with hs | hs
      · simp [min_eq_left hs, tsub_eq_zero_of_le hs]
      · simp [min_eq_right hs, NNReal.coe_sub hs]
  · have hc1 : ∀ i : Fin d, Measurable (fun a₁ (t : ℝ≥0) ↦ W₁ t a₁ i) := fun i ↦
      measurable_pi_iff.mpr fun t ↦
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hW₁.measurable_eval t)
    have hc2 : ∀ i : Fin d, Measurable (fun a₂ (t : ℝ≥0) ↦ W₂ t a₂ i) := fun i ↦
      measurable_pi_iff.mpr fun t ↦
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hW₂.measurable_eval t)
    let h' : ℝ≥0 := ⟨h, hh⟩
    let ψ : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) :=
      fun fg t ↦ if (t : ℝ) ≤ h then fg.1 t else fg.1 h' + fg.2 (t - h')
    have hψ_meas : Measurable ψ := measurable_pi_iff.mpr fun t ↦ by
      by_cases ht : (t : ℝ) ≤ h
      · exact measurable_of_eq ((measurable_pi_apply t).comp measurable_fst) fun _ ↦ by
          simp [ψ, ht]
      · exact measurable_of_eq (((measurable_pi_apply h').comp measurable_fst).add
          ((measurable_pi_apply (t - h')).comp measurable_snd)) fun _ ↦ by simp [ψ, ht]
    have hpair_meas : ∀ i : Fin d, AEMeasurable (fun p : Ω₁ × Ω₂ ↦
        ((fun (t : ℝ≥0) ↦ W₁ t p.1 i), (fun (t : ℝ≥0) ↦ W₂ t p.2 i))) (P₁.prod P₂) := fun i ↦
      (((hc1 i).comp measurable_fst).prodMk ((hc2 i).comp measurable_snd)).aemeasurable
    have hpair_indep : iIndepFun (fun (i : Fin d) (p : Ω₁ × Ω₂) ↦
          ((fun (t : ℝ≥0) ↦ W₁ t p.1 i), (fun (t : ℝ≥0) ↦ W₂ t p.2 i))) (P₁.prod P₂) := by
      rw [iIndepFun_iff_map_fun_eq_pi_map hpair_meas]
      let e := MeasurableEquiv.arrowProdEquivProdArrow (ℝ≥0 → ℝ) (ℝ≥0 → ℝ) (Fin d)
      change Measure.map (e.symm ∘ Prod.map (fun a₁ i (t : ℝ≥0) ↦ W₁ t a₁ i)
        (fun a₂ i (t : ℝ≥0) ↦ W₂ t a₂ i)) (P₁.prod P₂) = _
      rw [← Measure.map_map e.symm.measurable
          ((measurable_pi_iff.mpr hc1).prodMap (measurable_pi_iff.mpr hc2)),
        ← Measure.map_prod_map _ _ (measurable_pi_iff.mpr hc1) (measurable_pi_iff.mpr hc2),
        hW₁.coord_indep.map_fun_eq_pi_map fun i ↦ (hc1 i).aemeasurable,
        hW₂.coord_indep.map_fun_eq_pi_map fun i ↦ (hc2 i).aemeasurable]
      have hmp := measurePreserving_arrowProdEquivProdArrow (ℝ≥0 → ℝ) (ℝ≥0 → ℝ) (Fin d)
        (fun i ↦ P₁.map (fun a₁ (t : ℝ≥0) ↦ W₁ t a₁ i))
        (fun i ↦ P₂.map (fun a₂ (t : ℝ≥0) ↦ W₂ t a₂ i))
      rw [hmp.symm.map_eq]; congr 1; funext i; rw [Measure.map_prod_map _ _ (hc1 i) (hc2 i)]; rfl
    have heq_fn : (fun (i : Fin d) (p : Ω₁ × Ω₂) (t : ℝ≥0) ↦ Wc t p i) =
        fun i p ↦ ψ ((fun (t : ℝ≥0) ↦ W₁ t p.1 i), (fun (t : ℝ≥0) ↦ W₂ t p.2 i)) := by
      ext i p t; dsimp only [Wc, ψ]; split_ifs with ht
      · rfl
      · push Not at ht; rw [NNReal.coe_sub ht.le]; rfl
    rw [heq_fn]; exact hpair_indep.comp (fun _ ↦ ψ) (fun _ ↦ hψ_meas)

private lemma killedFeynmanKac_add_aux {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ → Ω → Euc(d)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {q ψ : Euc(d) → ℝ} (hq_cont : Continuous q) (hψ_cont : Continuous ψ)
    {M_q M₀ : ℝ} (hq_bd : ∀ y, |q y| ≤ M_q) (hψ_bd : ∀ y, |ψ y| ≤ M₀)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (x : Euc(d)) :
    killedFeynmanKac A φ₁ q ψ (s + h) x =
      killedFeynmanKac A φ₁ q (killedFeynmanKac A φ₁ q ψ h) s x := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let B : Matrix (Fin d) (Fin d) ℝ := diffSqrt A
  let Wc : ℝ → Ω × Ω → Euc(d) :=
    fun r p ↦ if r ≤ s then W r p.1 else W s p.1 + W (r - s) p.2
  have hWc := isStandardBrownianVec_concat hW hW hs
  rw [killedFeynmanKac_eq_integral_of_isStandardBrownianVec hWc A hφ₁ hq_cont hψ_cont
    (add_nonneg hs hh) x]
  let Φ : ℝ → Euc(d) → Ω → Euc(d) := fun r z a ↦
    pathwiseFlow φ₁ (fun u ↦ Matrix.toEuclideanLin B (W u a)) z r
  have hBwc : ∀ p : Ω × Ω, Continuous (fun u ↦ Matrix.toEuclideanLin B (Wc u p)) := fun p ↦
    (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hWc.continuous_path p)
  have hcocycle : ∀ (p : Ω × Ω),
      (∀ r ∈ Icc 0 s, pathwiseFlow φ₁ (fun u ↦ Matrix.toEuclideanLin B (Wc u p)) x r =
        Φ r x p.1) ∧
      (∀ r ∈ Icc 0 h, pathwiseFlow φ₁ (fun u ↦ Matrix.toEuclideanLin B (Wc u p)) x (s + r) =
        Φ r (Φ s x p.1) p.2) := fun p ↦ by
    have hBw₁ : Continuous (fun u ↦ Matrix.toEuclideanLin B (W u p.1)) :=
      (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path p.1)
    have hBw₂ : Continuous (fun u ↦ Matrix.toEuclideanLin B (W u p.2)) :=
      (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path p.2)
    have h1 : EqOn (pathwiseFlow φ₁ (fun u ↦ Matrix.toEuclideanLin B (Wc u p)) x)
        (fun r ↦ Φ r x p.1) (Icc 0 s) := by
      refine eqOn_pathwiseFlow_of_solvesAdditiveIntegralEqOn hφ₁ hBw₁ ?_
      rw [solvesAdditiveIntegralEqOn_iff]
      exact ⟨(continuous_pathwiseFlow φ₁ (hBwc p) x).continuousOn, fun r hr ↦ by
        simpa [Wc, hr.2, hs, hW.init_zero] using pathwiseFlow_eq_integral hφ₁ (hBwc p) x r⟩
    refine ⟨fun r hr ↦ h1 hr, fun r hr ↦ ?_⟩
    rw [pathwiseFlow_add hφ₁ (hBwc p) x s r, h1 ⟨hs, le_rfl⟩]
    have hshift : ∀ u ≥ 0, Matrix.toEuclideanLin B (Wc (s + u) p) -
        Matrix.toEuclideanLin B (Wc s p) = Matrix.toEuclideanLin B (W u p.2) := fun u hu ↦ by
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · simp [hW.init_zero]
      · have hnot : ¬ (s + u ≤ s) := by linarith
        simp [Wc, hnot, map_add]
    have hBw_sh : Continuous (fun u ↦ Matrix.toEuclideanLin B (Wc (s + u) p) -
        Matrix.toEuclideanLin B (Wc s p)) :=
      ((hBwc p).comp (continuous_const.add continuous_id)).sub continuous_const
    refine eqOn_pathwiseFlow_of_solvesAdditiveIntegralEqOn hφ₁ hBw₂ ?_ hr
    rw [solvesAdditiveIntegralEqOn_iff]
    exact ⟨(continuous_pathwiseFlow φ₁ hBw_sh _).continuousOn, fun u hu ↦ by
      simpa [hshift u hu.1, hW.init_zero] using pathwiseFlow_eq_integral hφ₁ hBw_sh _ u⟩
  have hsplit : ∀ p : Ω × Ω,
      ψ (pathwiseFlow φ₁ (fun u ↦ Matrix.toEuclideanLin B (Wc u p)) x (s + h)) *
        Real.exp (-∫ r in (0 : ℝ)..(s + h),
          q (pathwiseFlow φ₁ (fun u ↦ Matrix.toEuclideanLin B (Wc u p)) x r)) =
      (ψ (Φ h (Φ s x p.1) p.2) * Real.exp (-∫ r in (0 : ℝ)..h, q (Φ r (Φ s x p.1) p.2))) *
        Real.exp (-∫ r in (0 : ℝ)..s, q (Φ r x p.1)) := fun p ↦ by
    have hqΦ_cont : Continuous (fun r ↦
        q (pathwiseFlow φ₁ (fun u ↦ Matrix.toEuclideanLin B (Wc u p)) x r)) :=
      hq_cont.comp (continuous_pathwiseFlow φ₁ (hBwc p) x)
    have hint_eq : ∫ r in (0 : ℝ)..(s + h),
          q (pathwiseFlow φ₁ (fun u ↦ Matrix.toEuclideanLin B (Wc u p)) x r) =
        (∫ r in (0 : ℝ)..s, q (Φ r x p.1)) +
          ∫ r in (0 : ℝ)..h, q (Φ r (Φ s x p.1) p.2) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hqΦ_cont.intervalIntegrable 0 s) (hqΦ_cont.intervalIntegrable s (s + h))]
      have hpart1 : ∫ r in (0 : ℝ)..s,
            q (pathwiseFlow φ₁ (fun u ↦ Matrix.toEuclideanLin B (Wc u p)) x r) =
          ∫ r in (0 : ℝ)..s, q (Φ r x p.1) := intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le hs] at hr; exact congrArg q ((hcocycle p).1 r hr)
      have hpart2 : ∫ r in s..(s + h),
            q (pathwiseFlow φ₁ (fun u ↦ Matrix.toEuclideanLin B (Wc u p)) x r) =
          ∫ r in (0 : ℝ)..h, q (Φ r (Φ s x p.1) p.2) := by
        have hcomp := intervalIntegral.integral_comp_add_left (fun r ↦
          q (pathwiseFlow φ₁ (fun u ↦ Matrix.toEuclideanLin B (Wc u p)) x r)) s (a := 0) (b := h)
        rw [add_zero] at hcomp; rw [← hcomp]
        exact intervalIntegral.integral_congr fun r hr ↦ by
          rw [uIcc_of_le hh] at hr; exact congrArg q ((hcocycle p).2 r hr)
      rw [hpart1, hpart2]
    rw [(hcocycle p).2 h ⟨hh, le_rfl⟩, hint_eq, neg_add, Real.exp_add]; ring
  change ∫ p : Ω × Ω, ψ (pathwiseFlow φ₁ (fun u ↦ Matrix.toEuclideanLin B (Wc u p)) x (s + h)) *
    Real.exp (-∫ r in (0 : ℝ)..(s + h),
      q (pathwiseFlow φ₁ (fun u ↦ Matrix.toEuclideanLin B (Wc u p)) x r)) ∂(P.prod P) = _
  simp_rw [hsplit]
  have h1_meas : Measurable (fun a₁ ↦ Real.exp (-∫ r in (0 : ℝ)..s, q (Φ r x a₁))) :=
    Real.continuous_exp.measurable.comp
      (measurable_intervalIntegral_flow_at hW B hφ₁ hq_cont.measurable hs x).neg
  have h2_meas : Measurable (fun q0 : Euc(d) × Ω ↦
      ψ (Φ h q0.1 q0.2) * Real.exp (-∫ r in (0 : ℝ)..h, q (Φ r q0.1 q0.2))) :=
    (hψ_cont.measurable.comp
      (IsStandardBrownianVec.measurable_uncurry_pathwiseFlow hW hφ₁ B hh)).mul
      (Real.continuous_exp.measurable.comp
        (measurable_intervalIntegral_pathwiseFlow hW B hφ₁ hq_cont.measurable hh).neg)
  have hprod_meas : Measurable (fun p : Ω × Ω ↦
      (ψ (Φ h (Φ s x p.1) p.2) * Real.exp (-∫ r in (0 : ℝ)..h, q (Φ r (Φ s x p.1) p.2))) *
        Real.exp (-∫ r in (0 : ℝ)..s, q (Φ r x p.1))) :=
    (h2_meas.comp (((IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁ B x hs).comp
      measurable_fst).prodMk measurable_snd)).mul (h1_meas.comp measurable_fst)
  let Mq' : ℝ := max M_q 0; let M0' : ℝ := max M₀ 0
  have hM0'_nn : 0 ≤ M0' := le_max_right _ _
  have hprod_int : Integrable (fun p : Ω × Ω ↦
      (ψ (Φ h (Φ s x p.1) p.2) * Real.exp (-∫ r in (0 : ℝ)..h, q (Φ r (Φ s x p.1) p.2))) *
        Real.exp (-∫ r in (0 : ℝ)..s, q (Φ r x p.1))) (P.prod P) := by
    refine Integrable.of_bound hprod_meas.aestronglyMeasurable
      (M0' * Real.exp (Mq' * (s + h))) (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _)]
    have hq_bd_s : |∫ r in (0 : ℝ)..s, q (Φ r x p.1)| ≤ Mq' * s :=
      abs_intervalIntegral_le_mul hs fun _ ↦ (hq_bd _).trans (le_max_left _ _)
    have hq_bd_h : |∫ r in (0 : ℝ)..h, q (Φ r (Φ s x p.1) p.2)| ≤ Mq' * h :=
      abs_intervalIntegral_le_mul hh fun _ ↦ (hq_bd _).trans (le_max_left _ _)
    calc |ψ (Φ h (Φ s x p.1) p.2)| * Real.exp (-∫ r in (0 : ℝ)..h, q (Φ r (Φ s x p.1) p.2)) *
          Real.exp (-∫ r in (0 : ℝ)..s, q (Φ r x p.1))
        ≤ M0' * Real.exp (Mq' * h) * Real.exp (Mq' * s) :=
          mul_le_mul (mul_le_mul ((hψ_bd _).trans (le_max_left _ _))
            (Real.exp_le_exp.mpr ((neg_le_abs _).trans hq_bd_h)) (Real.exp_pos _).le hM0'_nn)
            (Real.exp_le_exp.mpr ((neg_le_abs _).trans hq_bd_s))
            (Real.exp_pos _).le (mul_nonneg hM0'_nn (Real.exp_pos _).le)
      _ = M0' * Real.exp (Mq' * (s + h)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hinner_cont : Continuous (killedFeynmanKac A φ₁ q ψ h) :=
    continuousOn_univ.mp
      ((continuous_uncurry_killedFeynmanKac A hφ₁ hq_cont hψ_cont hq_bd hψ_bd).comp
        (continuousOn_const.prodMk continuousOn_id) (fun _ _ ↦ ⟨hh, mem_univ _⟩))
  rw [integral_prod _ hprod_int,
    killedFeynmanKac_eq_integral_of_isStandardBrownianVec hW A hφ₁ hq_cont hinner_cont hs x]
  exact integral_congr_ae (.of_forall fun a₁ ↦ by
    dsimp only; rw [integral_mul_const,
      killedFeynmanKac_eq_integral_of_isStandardBrownianVec hW A hφ₁ hq_cont hψ_cont hh (Φ s x a₁)])

/-- **Chapman–Kolmogorov semigroup identity** for `killedFeynmanKac`:
`Q_{s + h}^q ψ(x) = Q_s^q (Q_h^q ψ)(x)` for `s ≥ 0, h ≥ 0`, globally Lipschitz `φ₁`, and
bounded continuous `q, ψ`. -/
theorem killedFeynmanKac_add {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {q ψ : Euc(d) → ℝ} (hq_cont : Continuous q) (hψ_cont : Continuous ψ)
    {M_q M₀ : ℝ} (hq_bd : ∀ y, |q y| ≤ M_q) (hψ_bd : ∀ y, |ψ y| ≤ M₀)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (x : Euc(d)) :
    killedFeynmanKac A φ₁ q ψ (s + h) x =
      killedFeynmanKac A φ₁ q (killedFeynmanKac A φ₁ q ψ h) s x :=
  killedFeynmanKac_add_aux (isStandardBrownianVec_canonical d) A hφ₁ hq_cont hψ_cont
    hq_bd hψ_bd hs hh x

/-- Commuted Chapman–Kolmogorov semigroup identity `Q_{s + h}^q ψ(x) = Q_h^q (Q_s^q ψ)(x)`. -/
theorem killedFeynmanKac_add_comm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {q ψ : Euc(d) → ℝ} (hq_cont : Continuous q) (hψ_cont : Continuous ψ)
    {M_q M₀ : ℝ} (hq_bd : ∀ y, |q y| ≤ M_q) (hψ_bd : ∀ y, |ψ y| ≤ M₀)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (x : Euc(d)) :
    killedFeynmanKac A φ₁ q ψ (s + h) x =
      killedFeynmanKac A φ₁ q (killedFeynmanKac A φ₁ q ψ s) h x := by
  rw [add_comm s h]; exact killedFeynmanKac_add A hφ₁ hq_cont hψ_cont hq_bd hψ_bd hh hs x

end LawInvarianceAndContinuity
end PaperLib.ProbabilityTheory
