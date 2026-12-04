module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Notation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Tail Sub-Gaussian Random Variables and Truncated MGF Bounds

This module develops $(\beta^2, K)$-tail sub-Gaussian random variables, conditional tail
sub-Gaussianity given a sub-$\sigma$-algebra, even-moment bounds, truncated exponential moment
generating function bounds, and predictable scale/cutoff events:

1. **Tail sub-Gaussian random variables and conditional tails**
   (`ProbabilityTheory.IsTailSubgaussian`, `ProbabilityTheory.IsCondTailSubgaussian`): centered
   random variables satisfying
   $\mathbb{P}^{\mathrm{real}}(|Y| > A) \le \mathrm{e}^K \exp(-A^2 / (2 \beta^2))$ for $A > 0$,
   conditional tails given a sub-$\sigma$-algebra $m$, closure under negation, scaling,
   almost-everywhere congruence, monotonicity, and finite sums, and equivalence at $m = \bot$.
2. **Even moment bounds** (`ProbabilityTheory.integral_abs_pow_two_mul_le_of_isTailSubgaussian`,
   `ProbabilityTheory.integral_abs_pow_two_mul_le_eight_mul_of_isTailSubgaussian`): for $k \ge 1$,
   $0 < \beta$, and $0 \le K$,
   $\int |Y|^{2k}\,d\mathbb{P} \le (4 \beta^2 K)^k + k!\,(4 \beta^2)^k$.
3. **Truncated exponential MGF bounds** (`ProbabilityTheory.exp_sub_le_exp_sq`,
   `ProbabilityTheory.integral_exp_mul_sq_le_of_isTailSubgaussian_sharp`,
   `ProbabilityTheory.integral_exp_mul_sq_le_of_isTailSubgaussian`,
   `ProbabilityTheory.integral_exp_mul_le_of_isTailSubgaussian_sharp`,
   `ProbabilityTheory.integral_exp_mul_le_of_isTailSubgaussian`): for
   $\int Y^2\,d\mathbb{P} \le \nu^2$, $A \ge \beta\sqrt{4\log(\beta K/\nu)} + \beta\sqrt{2K}$,
   and $0 \le \lambda \le 1 / (2A)$,
   $\int \exp(\lambda^2 Y^2)\,d\mathbb{P} \le 1 + (56 / 9)\lambda^2\nu^2 \le 1 + 9\lambda^2\nu^2$
   and
   $\int \exp(\lambda Y)\,d\mathbb{P} \le \exp((56 / 9)\lambda^2\nu^2) \le \exp(9\lambda^2\nu^2)$.
4. **Predictable scale and cutoff events** (`MeasureTheory.tailSubgaussianScale`,
   `MeasureTheory.tailSubgaussianCutoff`): logarithmic scale multiplier
   $J = \max(1, K^{-1}\log(v^2 K / w^2))$ and cutoff event
   $\{\lambda J v \sqrt{K} \le c_0\}$ with measurability and antitonicity in $\lambda$.

## Main declarations

* `ProbabilityTheory.IsTailSubgaussian`, `ProbabilityTheory.IsCondTailSubgaussian`
* `ProbabilityTheory.integral_abs_pow_two_mul_le_of_isTailSubgaussian`,
  `ProbabilityTheory.integral_abs_pow_two_mul_le_eight_mul_of_isTailSubgaussian`
* `ProbabilityTheory.exp_sub_le_exp_sq`
* `ProbabilityTheory.integral_exp_mul_sq_le_of_isTailSubgaussian_sharp`,
  `ProbabilityTheory.integral_exp_mul_sq_le_of_isTailSubgaussian`,
  `ProbabilityTheory.integral_exp_mul_le_of_isTailSubgaussian_sharp`,
  `ProbabilityTheory.integral_exp_mul_le_of_isTailSubgaussian`
* `MeasureTheory.tailSubgaussianScale`, `MeasureTheory.tailSubgaussianCutoff`
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Tail sub-Gaussian random variables and conditional tails -/

section TailSubgaussian

variable {Ω : Type*}

/-- A real random variable `Y` on `(Ω, P)` is `(β ^ 2, K)`-tail sub-Gaussian if `∫ Y ∂P = 0`
and `P.real {ω | A < |Y ω|} ≤ Real.exp K * Real.exp (-A ^ 2 / (2 * β ^ 2))` for all `0 < A`. -/
def IsTailSubgaussian [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ) (β K : ℝ) : Prop :=
  (∫ ω, Y ω ∂P = 0) ∧
    ∀ A : ℝ, 0 < A → P.real {ω | A < |Y ω|} ≤ Real.exp K * Real.exp (-A ^ 2 / (2 * β ^ 2))

/-- Definitional unfolding of `ProbabilityTheory.IsTailSubgaussian`. -/
theorem isTailSubgaussian_def [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ) (β K : ℝ) :
    IsTailSubgaussian P Y β K ↔
      (∫ ω, Y ω ∂P = 0) ∧
        ∀ A : ℝ, 0 < A → P.real {ω | A < |Y ω|} ≤ Real.exp K * Real.exp (-A ^ 2 / (2 * β ^ 2)) :=
  Iff.rfl

/-- Mean-zero property of a tail sub-Gaussian random variable. -/
theorem IsTailSubgaussian.integral_eq_zero [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    {β K : ℝ} (h : IsTailSubgaussian P Y β K) : ∫ ω, Y ω ∂P = 0 := h.1

/-- Strict-threshold survival bound for a tail sub-Gaussian random variable. -/
theorem IsTailSubgaussian.measureReal_abs_gt_le [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    {β K : ℝ} (h : IsTailSubgaussian P Y β K) {A : ℝ} (hA : 0 < A) :
    P.real {ω | A < |Y ω|} ≤ Real.exp K * Real.exp (-A ^ 2 / (2 * β ^ 2)) := h.2 A hA

/-- Non-strict survival bound for a tail sub-Gaussian random variable on a finite measure space. -/
theorem IsTailSubgaussian.measureReal_abs_ge_le [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → ℝ} {β K : ℝ}
    (h : IsTailSubgaussian P Y β K) {A : ℝ} (hA : 0 < A) :
    P.real {ω | A ≤ |Y ω|} ≤ Real.exp K * Real.exp (-A ^ 2 / (2 * β ^ 2)) := by
  let a : ℕ → ℝ := fun n ↦ A * (1 - 1 / ((n : ℝ) + 2))
  have hle : ∀ n : ℕ, P.real {ω | A ≤ |Y ω|} ≤
      Real.exp K * Real.exp (-(a n) ^ 2 / (2 * β ^ 2)) := fun n ↦ by
    have hinv_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hinv_lt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have ha_pos : 0 < a n := mul_pos hA (sub_pos.mpr hinv_lt)
    have ha_lt : a n < A := (mul_lt_iff_lt_one_right hA).mpr (sub_lt_self 1 hinv_pos)
    exact (measureReal_mono fun _ hω ↦ ha_lt.trans_le hω).trans (h.measureReal_abs_gt_le ha_pos)
  have ha_lim : Tendsto a atTop (𝓝 A) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
    simpa [a] using (tendsto_const_nhds (x := A)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
  have hcont : Continuous fun x : ℝ ↦ Real.exp K * Real.exp (-x ^ 2 / (2 * β ^ 2)) :=
    continuous_const.mul (Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const _))
  exact ge_of_tendsto (hcont.continuousAt.tendsto.comp ha_lim) (Eventually.of_forall hle)

/-- Negation preserves `ProbabilityTheory.IsTailSubgaussian`. -/
theorem IsTailSubgaussian.neg [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ} {β K : ℝ}
    (h : IsTailSubgaussian P Y β K) : IsTailSubgaussian P (-Y) β K :=
  ⟨by simp [integral_neg, h.integral_eq_zero], fun A hA ↦ by
    simpa only [Pi.neg_apply, abs_neg] using h.measureReal_abs_gt_le hA⟩

/-- Scaling a tail sub-Gaussian random variable by `c : ℝ` scales `β` to `c * β`. -/
theorem IsTailSubgaussian.smul [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ} {β K : ℝ}
    (h : IsTailSubgaussian P Y β K) (c : ℝ) :
    IsTailSubgaussian P (fun ω ↦ c * Y ω) (c * β) K := by
  refine ⟨by rw [integral_const_mul, h.integral_eq_zero, mul_zero], fun A hA ↦ ?_⟩
  rcases eq_or_ne c 0 with rfl | hc
  · rw [show {ω : Ω | A < |0 * Y ω|} = ∅ by ext; simp [hA.not_gt], measureReal_empty]
    positivity
  · have hset : {ω | A < |c * Y ω|} = {ω | A / |c| < |Y ω|} := by
      ext ω
      dsimp only [Set.mem_ofPred_eq]
      rw [abs_mul, mul_comm, div_lt_iff₀ (abs_pos.mpr hc)]
    rw [hset]
    refine (h.measureReal_abs_gt_le (div_pos hA (abs_pos.mpr hc))).trans_eq ?_
    congr 2; rw [div_pow, sq_abs]; field_simp [hc]

/-- Congruence of `ProbabilityTheory.IsTailSubgaussian` under almost-everywhere equality. -/
theorem IsTailSubgaussian.congr [MeasurableSpace Ω] {P : Measure Ω} {Y Y' : Ω → ℝ} {β K : ℝ}
    (h : IsTailSubgaussian P Y β K) (hYY' : Y =ᵐ[P] Y') : IsTailSubgaussian P Y' β K := by
  refine ⟨(integral_congr_ae hYY').symm.trans h.integral_eq_zero, fun A hA ↦ ?_⟩
  have hset : ({ω | A < |Y' ω|} : Set Ω) =ᵐ[P] {ω | A < |Y ω|} :=
    hYY'.mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq, hω]
  rw [measureReal_congr hset]
  exact h.measureReal_abs_gt_le hA

/-- Monotonicity of `ProbabilityTheory.IsTailSubgaussian` in `(β, K)` when `0 < β ≤ β'`. -/
theorem IsTailSubgaussian.mono [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ} {β β' K K' : ℝ}
    (h : IsTailSubgaussian P Y β K) (hβ : 0 < β) (hβ' : β ≤ β') (hK : K ≤ K') :
    IsTailSubgaussian P Y β' K' := by
  refine ⟨h.integral_eq_zero, fun A hA ↦ (h.measureReal_abs_gt_le hA).trans ?_⟩
  have hβ'_pos : 0 < β' := hβ.trans_le hβ'
  refine mul_le_mul (Real.exp_le_exp.mpr hK) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    (Real.exp_pos _).le
  rw [neg_div, neg_div, neg_le_neg_iff]; gcongr

/-- Sum of two integrable tail sub-Gaussian random variables is tail sub-Gaussian with parameters
`β₁ + β₂` and `max K₁ K₂ + Real.log 2`. -/
theorem IsTailSubgaussian.add [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Y₁ Y₂ : Ω → ℝ} {β₁ β₂ K₁ K₂ : ℝ}
    (h₁ : IsTailSubgaussian P Y₁ β₁ K₁) (h₂ : IsTailSubgaussian P Y₂ β₂ K₂)
    (hY₁ : Integrable Y₁ P) (hY₂ : Integrable Y₂ P) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    IsTailSubgaussian P (fun ω ↦ Y₁ ω + Y₂ ω) (β₁ + β₂) (max K₁ K₂ + Real.log 2) := by
  refine ⟨?_, fun A hA ↦ ?_⟩
  · rw [integral_add hY₁ hY₂, h₁.integral_eq_zero, h₂.integral_eq_zero, add_zero]
  · have hβsum : 0 < β₁ + β₂ := add_pos hβ₁ hβ₂
    let A₁ : ℝ := β₁ / (β₁ + β₂) * A
    let A₂ : ℝ := β₂ / (β₁ + β₂) * A
    have hA_eq : A₁ + A₂ = A := by dsimp [A₁, A₂]; field_simp [hβsum.ne']
    have hsub : {ω | A < |Y₁ ω + Y₂ ω|} ⊆ {ω | A₁ < |Y₁ ω|} ∪ {ω | A₂ < |Y₂ ω|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra! hnot
      linarith [abs_add_le (Y₁ ω) (Y₂ ω), hnot.1, hnot.2, hA_eq]
    have h1 := h₁.measureReal_abs_gt_le (mul_pos (div_pos hβ₁ hβsum) hA)
    have h2 := h₂.measureReal_abs_gt_le (mul_pos (div_pos hβ₂ hβsum) hA)
    rw [show -A₁ ^ 2 / (2 * β₁ ^ 2) = -A ^ 2 / (2 * (β₁ + β₂) ^ 2) by
      dsimp [A₁]; field_simp [hβ₁.ne', hβsum.ne']] at h1
    rw [show -A₂ ^ 2 / (2 * β₂ ^ 2) = -A ^ 2 / (2 * (β₁ + β₂) ^ 2) by
      dsimp [A₂]; field_simp [hβ₂.ne', hβsum.ne']] at h2
    calc
      P.real {ω | A < |Y₁ ω + Y₂ ω|}
          ≤ P.real {ω | A₁ < |Y₁ ω|} + P.real {ω | A₂ < |Y₂ ω|} :=
            (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ ≤ (Real.exp (max K₁ K₂) + Real.exp (max K₁ K₂)) *
            Real.exp (-A ^ 2 / (2 * (β₁ + β₂) ^ 2)) := by
            have := add_le_add h1 h2
            have he1 : Real.exp K₁ ≤ Real.exp (max K₁ K₂) := Real.exp_le_exp.mpr (le_max_left _ _)
            have he2 : Real.exp K₂ ≤ Real.exp (max K₁ K₂) := Real.exp_le_exp.mpr (le_max_right _ _)
            nlinarith [Real.exp_pos (-A ^ 2 / (2 * (β₁ + β₂) ^ 2))]
      _ = Real.exp (max K₁ K₂ + Real.log 2) * Real.exp (-A ^ 2 / (2 * (β₁ + β₂) ^ 2)) := by
            rw [Real.exp_add, Real.exp_log two_pos]; ring

/-- Conditional `(v ^ 2, K)`-tail sub-Gaussianity of `Y` given a $\sigma$-algebra `m`. -/
def IsCondTailSubgaussian (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (P : Measure[mΩ] Ω) (Y v K : Ω → ℝ) : Prop :=
  (P[Y | m] =ᵐ[P] 0) ∧
    ∀ A : ℝ, 0 < A →
      P[Set.indicator {ω | A < |Y ω|} (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[P]
        fun ω ↦ Real.exp (K ω) * Real.exp (-A ^ 2 / (2 * v ω ^ 2))

/-- Definitional unfolding of `ProbabilityTheory.IsCondTailSubgaussian`. -/
theorem isCondTailSubgaussian_def (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (P : Measure[mΩ] Ω) (Y v K : Ω → ℝ) :
    IsCondTailSubgaussian m P Y v K ↔
      (P[Y | m] =ᵐ[P] 0) ∧
        ∀ A : ℝ, 0 < A →
          P[Set.indicator {ω | A < |Y ω|} (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[P]
            fun ω ↦ Real.exp (K ω) * Real.exp (-A ^ 2 / (2 * v ω ^ 2)) :=
  Iff.rfl

/-- Conditional mean-zero property of a conditionally tail sub-Gaussian random variable. -/
theorem IsCondTailSubgaussian.condExp_eq_zero {m mΩ : MeasurableSpace Ω} {P : Measure[mΩ] Ω}
    {Y v K : Ω → ℝ} (h : IsCondTailSubgaussian m P Y v K) : P[Y | m] =ᵐ[P] 0 := h.1

/-- Conditional tail indicator bound for a conditionally tail sub-Gaussian random variable. -/
theorem IsCondTailSubgaussian.condExp_indicator_abs_gt_le {m mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} {Y v K : Ω → ℝ} (h : IsCondTailSubgaussian m P Y v K) {A : ℝ}
    (hA : 0 < A) :
    P[Set.indicator {ω | A < |Y ω|} (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[P]
      fun ω ↦ Real.exp (K ω) * Real.exp (-A ^ 2 / (2 * v ω ^ 2)) :=
  h.2 A hA

/-- Negation preserves `ProbabilityTheory.IsCondTailSubgaussian`. -/
theorem IsCondTailSubgaussian.neg {m mΩ : MeasurableSpace Ω} {P : Measure[mΩ] Ω} {Y v K : Ω → ℝ}
    (h : IsCondTailSubgaussian m P Y v K) : IsCondTailSubgaussian m P (-Y) v K := by
  refine ⟨?_, fun A hA ↦ ?_⟩
  · filter_upwards [condExp_neg Y m, h.condExp_eq_zero] with ω h1 h2
    simp only [Pi.neg_apply, Pi.zero_apply] at h1 h2 ⊢; linarith
  · simpa only [Pi.neg_apply, abs_neg] using h.condExp_indicator_abs_gt_le hA

/-- Congruence of `ProbabilityTheory.IsCondTailSubgaussian` under almost-everywhere equality. -/
theorem IsCondTailSubgaussian.congr {m mΩ : MeasurableSpace Ω} {P : Measure[mΩ] Ω}
    {Y Y' v K : Ω → ℝ} (h : IsCondTailSubgaussian m P Y v K) (hYY' : Y =ᵐ[P] Y') :
    IsCondTailSubgaussian m P Y' v K := by
  refine ⟨(condExp_congr_ae hYY').symm.trans h.condExp_eq_zero, fun A hA ↦ ?_⟩
  have hind : Set.indicator {ω | A < |Y' ω|} (fun _ ↦ (1 : ℝ)) =ᵐ[P]
      Set.indicator {ω | A < |Y ω|} (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hYY'] with ω hω
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hω]
  exact (condExp_congr_ae hind).le.trans (h.condExp_indicator_abs_gt_le hA)

private lemma nullMeasurableSet_of_integrable_indicator_one [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {s : Set Ω}
    (hi : Integrable (s.indicator (fun _ ↦ (1 : ℝ))) P) : NullMeasurableSet s P := by
  obtain ⟨g, hg_sm, hfg⟩ := hi.aestronglyMeasurable
  have heq : s =ᵐ[P] ({ω | g ω = 1} : Set Ω) := by
    filter_upwards [hfg] with ω hω
    refine ⟨fun hmem ↦ ?_, fun h1 ↦ ?_⟩
    · rw [Set.indicator_of_mem hmem] at hω; exact hω.symm
    · by_contra hnot
      simp only [Set.indicator_of_notMem hnot] at hω
      rw [h1] at hω; norm_num at hω
  exact NullMeasurableSet.congr (hg_sm.measurable (measurableSet_singleton 1)).nullMeasurableSet
    heq.symm

/-- An unconditional tail sub-Gaussian random variable is conditionally tail sub-Gaussian
given `⊥`. -/
theorem IsTailSubgaussian.isCondTailSubgaussian_bot [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {β K : ℝ} (h : IsTailSubgaussian P Y β K) :
    IsCondTailSubgaussian ⊥ P Y (fun _ ↦ β) (fun _ ↦ K) := by
  refine ⟨by rw [condExp_bot]; exact ae_of_all _ fun _ ↦ h.integral_eq_zero, fun A hA ↦ ?_⟩
  rw [condExp_bot]
  refine ae_of_all _ fun _ ↦ ?_
  by_cases hi : Integrable (Set.indicator {ω | A < |Y ω|} (fun _ ↦ (1 : ℝ))) P
  · rw [integral_indicator₀ (nullMeasurableSet_of_integrable_indicator_one hi), setIntegral_const,
      smul_eq_mul, mul_one]
    exact h.measureReal_abs_gt_le hA
  · rw [integral_undef hi]; positivity

/-- Under `AEStronglyMeasurable Y P`, `IsCondTailSubgaussian ⊥ P Y (fun _ ↦ β) (fun _ ↦ K)`
reduces to `IsTailSubgaussian P Y β K`. -/
theorem IsCondTailSubgaussian.isTailSubgaussian_of_bot [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEStronglyMeasurable Y P) {β K : ℝ}
    (h : IsCondTailSubgaussian ⊥ P Y (fun _ ↦ β) (fun _ ↦ K)) :
    IsTailSubgaussian P Y β K := by
  refine ⟨?_, fun A hA ↦ ?_⟩
  · have hbot := h.condExp_eq_zero; rw [condExp_bot] at hbot; exact hbot.exists.choose_spec
  · have hbot := h.condExp_indicator_abs_gt_le hA; rw [condExp_bot] at hbot
    have hs : NullMeasurableSet {ω | A < |Y ω|} P :=
      (continuous_abs.measurable.comp_aemeasurable hY.aemeasurable).nullMeasurable
        measurableSet_Ioi
    obtain ⟨_, hω₀⟩ := hbot.exists
    dsimp only at hω₀
    rwa [integral_indicator₀ hs, setIntegral_const, smul_eq_mul, mul_one] at hω₀

/-- Equivalence between `IsCondTailSubgaussian ⊥ P Y (fun _ ↦ β) (fun _ ↦ K)` and
`IsTailSubgaussian P Y β K` for `AEStronglyMeasurable Y P`. -/
theorem isCondTailSubgaussian_bot_iff [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : AEStronglyMeasurable Y P) (β K : ℝ) :
    IsCondTailSubgaussian ⊥ P Y (fun _ ↦ β) (fun _ ↦ K) ↔ IsTailSubgaussian P Y β K :=
  ⟨fun h ↦ h.isTailSubgaussian_of_bot hY, fun h ↦ h.isCondTailSubgaussian_bot⟩

end TailSubgaussian

/-! ### 2. Even moment bounds for tail sub-Gaussian random variables -/

section EvenMoments

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

private lemma integrableOn_two_mul_rpow_exp_neg_div_Ioi {β : ℝ} (hβ : 0 < β) {k : ℕ}
    (hk : 1 ≤ k) :
    IntegrableOn (fun x : ℝ ↦ (2 * k : ℝ) * x ^ ((2 * k : ℝ) - 1) *
      Real.exp (-x ^ 2 / (4 * β ^ 2))) (Ioi 0) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hi : Integrable (fun x : ℝ ↦ (2 * k : ℝ) *
      (x ^ ((2 * k : ℝ) - 1) * Real.exp (-(4 * β ^ 2)⁻¹ * x ^ 2))) (volume.restrict (Ioi 0)) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq (by positivity : 0 < (4 * β ^ 2)⁻¹)
      (by linarith)).const_mul _
  exact hi.congr (ae_of_all _ fun x ↦ by dsimp only; ring_nf)

private lemma integral_two_mul_rpow_exp_neg_div_Ioi {β : ℝ} (hβ : 0 < β) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in Ioi (0 : ℝ), (2 * k : ℝ) * x ^ ((2 * k : ℝ) - 1) *
        Real.exp (-x ^ 2 / (4 * β ^ 2)) = (k.factorial : ℝ) * (4 * β ^ 2) ^ k := by
  let g : ℝ → ℝ := fun y ↦ (k : ℝ) * y ^ ((k : ℝ) - 1) * Real.exp (-((4 * β ^ 2)⁻¹ * y))
  have hcomp : ∫ x in Ioi (0 : ℝ), (2 * k : ℝ) * x ^ ((2 * k : ℝ) - 1) *
      Real.exp (-x ^ 2 / (4 * β ^ 2)) = ∫ y in Ioi (0 : ℝ), g y := by
    rw [← integral_comp_rpow_Ioi_of_pos zero_lt_two (g := g)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := hx
    rw [smul_eq_mul]; dsimp only [g]
    have hp : (x ^ (2 : ℝ)) ^ ((k : ℝ) - 1) = x ^ ((2 * k : ℝ) - 2) := by
      rw [← Real.rpow_mul hx_pos.le]; congr 1; ring
    have hx1 : x ^ ((2 : ℝ) - 1) * x ^ ((2 * k : ℝ) - 2) = x ^ ((2 * k : ℝ) - 1) := by
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    have hexp : Real.exp (-x ^ 2 / (4 * β ^ 2)) =
        Real.exp (-((4 * β ^ 2)⁻¹ * x ^ (2 : ℝ))) := by
      rw [Real.rpow_two]; congr 1; ring
    calc
      (2 * k : ℝ) * x ^ ((2 * k : ℝ) - 1) * Real.exp (-x ^ 2 / (4 * β ^ 2))
          = (2 * k : ℝ) * (x ^ ((2 : ℝ) - 1) * x ^ ((2 * k : ℝ) - 2)) *
              Real.exp (-x ^ 2 / (4 * β ^ 2)) := by rw [hx1]
      _ = (2 * x ^ ((2 : ℝ) - 1)) *
            ((k : ℝ) * x ^ ((2 * k : ℝ) - 2) * Real.exp (-x ^ 2 / (4 * β ^ 2))) := by ring
      _ = (2 * x ^ ((2 : ℝ) - 1)) *
            ((k : ℝ) * (x ^ (2 : ℝ)) ^ ((k : ℝ) - 1) *
              Real.exp (-((4 * β ^ 2)⁻¹ * x ^ (2 : ℝ)))) := by rw [hp, hexp]
  have hpull : ∫ y in Ioi (0 : ℝ), g y =
      (k : ℝ) * ∫ y in Ioi (0 : ℝ), y ^ ((k : ℝ) - 1) * Real.exp (-((4 * β ^ 2)⁻¹ * y)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by dsimp only [g]; ring
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hgam := Real.integral_rpow_mul_exp_neg_mul_Ioi hk_pos (by positivity : 0 < (4 * β ^ 2)⁻¹)
  rw [hcomp, hpull, hgam]
  simp only [one_div, inv_inv, Real.rpow_natCast]
  rw [mul_left_comm, ← Real.Gamma_add_one hk_pos.ne', Real.Gamma_nat_eq_factorial, mul_comm]

/-- **Even moment bound for tail sub-Gaussian random variables**: for `k ≥ 1`, `0 < β`, `0 ≤ K`,
`|Y| ^ (2 * k)` is integrable and
`∫ ω, |Y ω| ^ (2 * k) ∂P ≤ (4 * β ^ 2 * K) ^ k + (k.factorial : ℝ) * (4 * β ^ 2) ^ k`. -/
theorem integral_abs_pow_two_mul_le_of_isTailSubgaussian [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y P) {β K : ℝ}
    (hY : IsTailSubgaussian P Y β K) (hβ : 0 < β) (hK : 0 ≤ K) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ |Y ω| ^ (2 * k)) P ∧
      ∫ ω, |Y ω| ^ (2 * k) ∂P ≤ (4 * β ^ 2 * K) ^ k + (k.factorial : ℝ) * (4 * β ^ 2) ^ k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < 2 * k := by linarith
  have hlc := lintegral_rpow_eq_lintegral_meas_lt_mul P (f := fun ω ↦ |Y ω|)
    (ae_of_all _ fun _ ↦ abs_nonneg _)
    (continuous_abs.measurable.comp_aemeasurable hY_meas.aemeasurable) hk_pos
  have hrpow : ∀ x : ℝ, x ^ ((2 : ℝ) * (k : ℝ)) = x ^ (2 * k) := fun x ↦ by
    rw [← Real.rpow_natCast x (2 * k), Nat.cast_mul, Nat.cast_ofNat]
  simp_rw [hrpow] at hlc
  let x₁ : ℝ := 2 * β * √K
  have hx₁_nn : 0 ≤ x₁ := by positivity
  have hsplit : ∫⁻ x in Ioi (0 : ℝ), P {ω | x < |Y ω|} * ENNReal.ofReal (x ^ ((2 * k : ℝ) - 1)) =
      (∫⁻ x in Ioc 0 x₁, P {ω | x < |Y ω|} * ENNReal.ofReal (x ^ ((2 * k : ℝ) - 1))) +
        ∫⁻ x in Ioi x₁, P {ω | x < |Y ω|} * ENNReal.ofReal (x ^ ((2 * k : ℝ) - 1)) := by
    rw [← Ioc_union_Ioi_eq_Ioi hx₁_nn, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  have hpart1 : ENNReal.ofReal (2 * k : ℝ) *
      (∫⁻ x in Ioc 0 x₁, P {ω | x < |Y ω|} * ENNReal.ofReal (x ^ ((2 * k : ℝ) - 1))) ≤
        ENNReal.ofReal ((4 * β ^ 2 * K) ^ k) := by
    have hle1 : ∫⁻ x in Ioc 0 x₁, P {ω | x < |Y ω|} * ENNReal.ofReal (x ^ ((2 * k : ℝ) - 1)) ≤
        ∫⁻ x in Ioc 0 x₁, ENNReal.ofReal (x ^ ((2 * k : ℝ) - 1)) :=
      setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun x _ ↦
        (mul_le_mul_of_nonneg_right prob_le_one bot_le).trans_eq (one_mul _))
    have hint_r : IntervalIntegrable (fun x : ℝ ↦ x ^ ((2 * k : ℝ) - 1)) volume 0 x₁ :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < 2 * k - 1)
    have hnn_r : 0 ≤ᵐ[volume.restrict (Ioc 0 x₁)] (fun x : ℝ ↦ x ^ ((2 * k : ℝ) - 1)) :=
      (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ Real.rpow_nonneg hx.1.le _
    have hi_val : (2 * k : ℝ) * ∫ x in (0 : ℝ)..x₁, x ^ ((2 * k : ℝ) - 1) =
        (4 * β ^ 2 * K) ^ k := by
      rw [integral_rpow (Or.inl (by linarith)), show (2 * k : ℝ) - 1 + 1 = 2 * k by ring,
        Real.zero_rpow (by linarith), sub_zero, mul_div_cancel₀ _ (by linarith), hrpow]
      dsimp only [x₁]; rw [pow_mul, mul_pow, mul_pow, Real.sq_sqrt hK]; ring_nf
    calc
      ENNReal.ofReal (2 * k : ℝ) *
          ∫⁻ x in Ioc 0 x₁, P {ω | x < |Y ω|} * ENNReal.ofReal (x ^ ((2 * k : ℝ) - 1))
          ≤ ENNReal.ofReal (2 * k : ℝ) * ∫⁻ x in Ioc 0 x₁, ENNReal.ofReal (x ^ ((2 * k : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hle1 bot_le
      _ = ENNReal.ofReal ((2 * k : ℝ) * ∫ x in (0 : ℝ)..x₁, x ^ ((2 * k : ℝ) - 1)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hint_r.1 hnn_r,
              intervalIntegral.integral_of_le hx₁_nn, ← ENNReal.ofReal_mul hk_pos.le]
      _ = ENNReal.ofReal ((4 * β ^ 2 * K) ^ k) := by rw [hi_val]
  have hpart2 : ENNReal.ofReal (2 * k : ℝ) *
      (∫⁻ x in Ioi x₁, P {ω | x < |Y ω|} * ENNReal.ofReal (x ^ ((2 * k : ℝ) - 1))) ≤
        ENNReal.ofReal ((k.factorial : ℝ) * (4 * β ^ 2) ^ k) := by
    have hpt : ∀ x ∈ Ioi x₁, P {ω | x < |Y ω|} * ENNReal.ofReal (x ^ ((2 * k : ℝ) - 1)) ≤
        ENNReal.ofReal (x ^ ((2 * k : ℝ) - 1) * Real.exp (-x ^ 2 / (4 * β ^ 2))) := by
      intro x hx
      have hx_sq : 4 * β ^ 2 * K ≤ x ^ 2 := by
        have h1 : x₁ ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hx₁_nn (mem_Ioi.mp hx).le 2
        have h2 : x₁ ^ 2 = 4 * β ^ 2 * K := by
          dsimp only [x₁]; rw [mul_pow, mul_pow, Real.sq_sqrt hK]; ring
        linarith
      have hexp : Real.exp K * Real.exp (-x ^ 2 / (2 * β ^ 2)) ≤
          Real.exp (-x ^ 2 / (4 * β ^ 2)) := by
        rw [← Real.exp_add, Real.exp_le_exp, neg_div, neg_div]
        have hK_le : K ≤ x ^ 2 / (4 * β ^ 2) := (le_div_iff₀ (by positivity)).mpr (by linarith)
        have h2 : x ^ 2 / (2 * β ^ 2) = 2 * (x ^ 2 / (4 * β ^ 2)) := by field_simp; ring
        linarith
      have hm : P {ω | x < |Y ω|} ≤ ENNReal.ofReal (Real.exp (-x ^ 2 / (4 * β ^ 2))) := by
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal ((hY.measureReal_abs_gt_le (hx₁_nn.trans_lt hx)).trans hexp)
      calc
        P {ω | x < |Y ω|} * ENNReal.ofReal (x ^ ((2 * k : ℝ) - 1))
            ≤ ENNReal.ofReal (Real.exp (-x ^ 2 / (4 * β ^ 2))) *
                ENNReal.ofReal (x ^ ((2 * k : ℝ) - 1)) := by gcongr
        _ = ENNReal.ofReal (x ^ ((2 * k : ℝ) - 1) * Real.exp (-x ^ 2 / (4 * β ^ 2))) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    have hle2 := (setLIntegral_mono' (μ := volume) measurableSet_Ioi hpt).trans
      (lintegral_mono_set (μ := volume) (Ioi_subset_Ioi hx₁_nn))
    have hnn_g : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x : ℝ ↦
        (2 * k : ℝ) * x ^ ((2 * k : ℝ) - 1) * Real.exp (-x ^ 2 / (4 * β ^ 2)) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦
        mul_nonneg (mul_nonneg hk_pos.le (Real.rpow_nonneg (mem_Ioi.mp hx).le _))
          (Real.exp_pos _).le
    calc
      ENNReal.ofReal (2 * k : ℝ) *
          ∫⁻ x in Ioi x₁, P {ω | x < |Y ω|} * ENNReal.ofReal (x ^ ((2 * k : ℝ) - 1))
          ≤ ENNReal.ofReal (2 * k : ℝ) * ∫⁻ x in Ioi (0 : ℝ),
              ENNReal.ofReal (x ^ ((2 * k : ℝ) - 1) * Real.exp (-x ^ 2 / (4 * β ^ 2))) :=
            mul_le_mul_of_nonneg_left hle2 bot_le
      _ = ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((2 * k : ℝ) *
            x ^ ((2 * k : ℝ) - 1) * Real.exp (-x ^ 2 / (4 * β ^ 2))) := by
            rw [← lintegral_const_mul'' _ (by fun_prop)]
            refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
            rw [← ENNReal.ofReal_mul hk_pos.le]; ring_nf
      _ = ENNReal.ofReal ((k.factorial : ℝ) * (4 * β ^ 2) ^ k) := by
            rw [← ofReal_integral_eq_lintegral_ofReal
              (integrableOn_two_mul_rpow_exp_neg_div_Ioi hβ hk) hnn_g,
              integral_two_mul_rpow_exp_neg_div_Ioi hβ hk]
  have hbound : ∫⁻ ω, ENNReal.ofReal (|Y ω| ^ (2 * k)) ∂P ≤
      ENNReal.ofReal ((4 * β ^ 2 * K) ^ k + (k.factorial : ℝ) * (4 * β ^ 2) ^ k) := by
    rw [hlc, hsplit, mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add hpart1 hpart2
  have hpow_meas : AEStronglyMeasurable (fun ω ↦ |Y ω| ^ (2 * k)) P :=
    (continuous_abs.comp_aestronglyMeasurable hY_meas).pow (2 * k)
  have hpow_nn : ∀ ω, 0 ≤ |Y ω| ^ (2 * k) := fun _ ↦ pow_nonneg (abs_nonneg _) _
  refine ⟨⟨hpow_meas, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_of_nonneg (hpow_nn _), hasFiniteIntegral_def,
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hpow_nn _)]
      using hbound.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hpow_nn) hpow_meas]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    rwa [ENNReal.toReal_ofReal (by positivity)] at hto

/-- Corollary of `ProbabilityTheory.integral_abs_pow_two_mul_le_of_isTailSubgaussian` with
`8 ^ k`. -/
theorem integral_abs_pow_two_mul_le_eight_mul_of_isTailSubgaussian [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y P) {β K : ℝ}
    (hY : IsTailSubgaussian P Y β K) (hβ : 0 < β) (hK : 0 ≤ K) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, |Y ω| ^ (2 * k) ∂P ≤
      (8 : ℝ) ^ k * K ^ k * β ^ (2 * k) + (8 : ℝ) ^ k * (k.factorial : ℝ) * β ^ (2 * k) := by
  refine (integral_abs_pow_two_mul_le_of_isTailSubgaussian hY_meas hY hβ hK hk).2.trans ?_
  have h48 : (4 : ℝ) ^ k ≤ (8 : ℝ) ^ k := by gcongr; norm_num
  have h1 : (4 * β ^ 2 * K) ^ k ≤ (8 : ℝ) ^ k * K ^ k * β ^ (2 * k) := by
    have heq : (4 * β ^ 2 * K) ^ k = (4 : ℝ) ^ k * K ^ k * β ^ (2 * k) := by
      rw [mul_pow, mul_pow, pow_mul]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h48 (pow_nonneg hK k)) (by positivity)
  have h2 : (k.factorial : ℝ) * (4 * β ^ 2) ^ k ≤
      (8 : ℝ) ^ k * (k.factorial : ℝ) * β ^ (2 * k) := by
    have heq : (k.factorial : ℝ) * (4 * β ^ 2) ^ k =
        (4 : ℝ) ^ k * (k.factorial : ℝ) * β ^ (2 * k) := by
      rw [mul_pow, pow_mul]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h48 (by positivity)) (by positivity)
  exact add_le_add h1 h2

/-- Integrability of `|Y| ^ (2 * k)` for `k ≥ 1` under tail sub-Gaussianity. -/
theorem IsTailSubgaussian.integrable_abs_pow_two_mul [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y P) {β K : ℝ}
    (hY : IsTailSubgaussian P Y β K) (hβ : 0 < β) (hK : 0 ≤ K) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ |Y ω| ^ (2 * k)) P :=
  (integral_abs_pow_two_mul_le_of_isTailSubgaussian hY_meas hY hβ hK hk).1

/-- Integrability of `Y ^ (2 * k)` for `k ≥ 1` under tail sub-Gaussianity. -/
theorem IsTailSubgaussian.integrable_pow_two_mul [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y P) {β K : ℝ}
    (hY : IsTailSubgaussian P Y β K) (hβ : 0 < β) (hK : 0 ≤ K) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ Y ω ^ (2 * k)) P :=
  (hY.integrable_abs_pow_two_mul hY_meas hβ hK hk).mono' (hY_meas.pow (2 * k))
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_pow])

/-- Square-integrability `Integrable (fun ω ↦ Y ω ^ 2) P` under tail sub-Gaussianity. -/
theorem IsTailSubgaussian.integrable_sq [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y P) {β K : ℝ}
    (hY : IsTailSubgaussian P Y β K) (hβ : 0 < β) (hK : 0 ≤ K) :
    Integrable (fun ω ↦ Y ω ^ 2) P := by
  simpa using hY.integrable_pow_two_mul hY_meas hβ hK (k := 1) le_rfl

/-- `MemLp Y 2 P` under tail sub-Gaussianity. -/
theorem IsTailSubgaussian.memLp_two [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y P) {β K : ℝ}
    (hY : IsTailSubgaussian P Y β K) (hβ : 0 < β) (hK : 0 ≤ K) : MemLp Y 2 P :=
  (memLp_two_iff_integrable_sq hY_meas).mpr (hY.integrable_sq hY_meas hβ hK)

/-- `Integrable Y P` under tail sub-Gaussianity. -/
theorem IsTailSubgaussian.integrable [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y P) {β K : ℝ}
    (hY : IsTailSubgaussian P Y β K) (hβ : 0 < β) (hK : 0 ≤ K) : Integrable Y P :=
  (hY.memLp_two hY_meas hβ hK).integrable one_le_two

end EvenMoments

/-! ### 3. Truncated exponential MGF bounds -/

section TruncatedMGF

/-- Elementary quadratic-exponential bound: `Real.exp x - x ≤ Real.exp (x ^ 2)` for all `x : ℝ`. -/
theorem exp_sub_le_exp_sq (x : ℝ) : Real.exp x - x ≤ Real.exp (x ^ 2) := by
  rcases le_or_gt (|x|) 1 with hx1 | hx1
  · have h1 : Real.exp x - 1 - x ≤ x ^ 2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx1)).2
    linarith [Real.add_one_le_exp (x ^ 2)]
  · rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · have hx_lt : x < -1 := by rwa [abs_of_neg hx_neg, lt_neg] at hx1
      have hexp1 : Real.exp x < 1 := Real.exp_lt_one_iff.mpr hx_neg
      have hxsq : -x < x ^ 2 := by nlinarith
      linarith [Real.add_one_le_exp (x ^ 2)]
    · norm_num at hx1
    · have hx_gt : 1 < x := by rwa [abs_of_pos hx_pos] at hx1
      have hexp_le : Real.exp x ≤ Real.exp (x ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
      linarith

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

private lemma exp_sub_one_le_four_thirds_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    Real.exp u - 1 ≤ (4 / 3 : ℝ) * u := by
  have hb := Real.exp_bound_div_one_sub_of_interval hu0 (by linarith)
  have hinv : 1 / (1 - u) - 1 = u / (1 - u) := by
    have : 1 - u ≠ 0 := by linarith
    field_simp [this]; ring
  calc
    Real.exp u - 1 ≤ 1 / (1 - u) - 1 := sub_le_sub_right hb 1
    _ = u / (1 - u) := hinv
    _ ≤ u / (3 / 4) := div_le_div_of_nonneg_left hu0 (by norm_num) (by linarith)
    _ = (4 / 3 : ℝ) * u := by ring

private lemma integral_two_mul_sq_mul_exp_neg_Ioi {c lam A : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ 2 * lam ^ 2 * x * Real.exp (-c * x ^ 2)) (Ioi A) ∧
      ∫ x in Ioi A, 2 * lam ^ 2 * x * Real.exp (-c * x ^ 2) =
        (lam ^ 2 / c) * Real.exp (-c * A ^ 2) := by
  have hint : IntegrableOn (fun x : ℝ ↦ 2 * lam ^ 2 * x * Real.exp (-c * x ^ 2)) (Ioi A) :=
    ((integrable_mul_exp_neg_mul_sq hc).const_mul (2 * lam ^ 2)).integrableOn.congr_fun
      (fun x _ ↦ by dsimp only; ring) measurableSet_Ioi
  refine ⟨hint, ?_⟩
  let F : ℝ → ℝ := fun x ↦ -(lam ^ 2 / c) * Real.exp (-c * x ^ 2)
  have hderiv : ∀ x ∈ Ici A,
      HasDerivAt F (2 * lam ^ 2 * x * Real.exp (-c * x ^ 2)) x := fun x _ ↦ by
    have hd1 : HasDerivAt (fun y : ℝ ↦ -c * y ^ 2) (-2 * c * x) x := by
      convert ((hasDerivAt_pow 2 x).const_mul (-c)) using 1; ring
    convert (hd1.exp).const_mul (-(lam ^ 2 / c)) using 1; field_simp [hc.ne']
  have htend : Tendsto F atTop (𝓝 0) := by
    have hexp_lim : Tendsto (fun x : ℝ ↦ Real.exp (-c * x ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_pow_atTop (by norm_num)).const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
    simpa [F] using (tendsto_const_nhds.mul hexp_lim :
      Tendsto (fun x : ℝ ↦ -(lam ^ 2 / c) * Real.exp (-c * x ^ 2)) atTop (𝓝 (-(lam ^ 2 / c) * 0)))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]; simp [F]

/-- Sharp truncated quadratic-exponential MGF bound with constant `56 / 9`: under `(β ^ 2, K)`-tail
sub-Gaussianity (`0 < β`, `1 ≤ K`), second-moment bound `∫ Y ^ 2 ∂P ≤ ν ^ 2` (`0 < ν`),
threshold `A ≥ β * √(4 * log (β * K / ν)) + β * √(2 * K)`, and `0 ≤ lam ≤ 1 / (2 * A)`,
`exp (lam ^ 2 * Y ^ 2)` is integrable and has expectation at most `1 + (56 / 9) * lam ^ 2 * ν ^ 2`.
-/
theorem integral_exp_mul_sq_le_of_isTailSubgaussian_sharp [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y P) {β K ν A lam : ℝ}
    (hY : IsTailSubgaussian P Y β K) (hβ : 0 < β) (hK : 1 ≤ K) (hν : 0 < ν)
    (hvar : ∫ ω, Y ω ^ 2 ∂P ≤ ν ^ 2)
    (hA : β * √(4 * Real.log (β * K / ν)) + β * √(2 * K) ≤ A)
    (hlam0 : 0 ≤ lam) (hlamA : lam * A ≤ 1 / 2) :
    Integrable (fun ω ↦ Real.exp (lam ^ 2 * Y ω ^ 2)) P ∧
      ∫ ω, Real.exp (lam ^ 2 * Y ω ^ 2) ∂P ≤ 1 + (56 / 9 : ℝ) * lam ^ 2 * ν ^ 2 := by
  rcases hlam0.eq_or_lt with rfl | hlam_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, Real.exp_zero,
      mul_zero, add_zero]
    exact ⟨integrable_const 1, by simp⟩
  have hA_pos : 0 < A := by
    have h1 : 0 < β * √(2 * K) := mul_pos hβ (Real.sqrt_pos.mpr (by linarith))
    have h2 : 0 ≤ β * √(4 * Real.log (β * K / ν)) := by positivity
    linarith
  have hlamA_sq : lam ^ 2 * A ^ 2 ≤ 1 / 4 := by
    have : (lam * A) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hlam_pos.le hA_pos.le) hlamA 2
    linarith [show (lam * A) ^ 2 = lam ^ 2 * A ^ 2 by ring]
  have hlam_beta : lam ^ 2 ≤ 1 / (8 * β ^ 2) := by
    have hA_ge : β * √(2 * K) ≤ A := by
      have : 0 ≤ β * √(4 * Real.log (β * K / ν)) := by positivity
      linarith
    have hsq := pow_le_pow_left₀ (by positivity) hA_ge 2
    rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq
    have h2b2 : 2 * β ^ 2 ≤ A ^ 2 :=
      (le_mul_of_one_le_right (by positivity) hK).trans (by linarith)
    rw [le_div_iff₀ (by positivity)]
    linarith [(mul_le_mul_of_nonneg_left h2b2 (sq_nonneg lam)).trans hlamA_sq]
  let c : ℝ := 1 / (2 * β ^ 2) - lam ^ 2
  have hc_ge : 3 / (8 * β ^ 2) ≤ c := by
    have : 3 / (8 * β ^ 2) = 1 / (2 * β ^ 2) - 1 / (8 * β ^ 2) := by field_simp [hβ.ne']; ring
    dsimp only [c]; linarith
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) hc_ge
  let g : ℝ → ℝ := fun x ↦ if A < x then 2 * lam ^ 2 * x * Real.exp (lam ^ 2 * x ^ 2) else 0
  have hg_mble : Measurable g :=
    ((measurable_const.mul measurable_id).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id.pow_const 2)))).ite
      (measurableSet_lt measurable_const measurable_id) measurable_const
  have hg_intble : ∀ t > 0, IntervalIntegrable g volume 0 t := fun t ht ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    refine (integrableOn_const measure_Ioc_lt_top.ne :
      IntegrableOn (fun _ : ℝ ↦ 2 * lam ^ 2 * t * Real.exp (lam ^ 2 * t ^ 2)) (Ioc 0 t)).mono'
      hg_mble.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    dsimp only [g]; split_ifs with hAx
    · have hx_pos : 0 < x := hA_pos.trans hAx
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hx.2 (by positivity))
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hx.1.le hx.2 2) (sq_nonneg _))) (Real.exp_pos _).le (by positivity)
    · rw [norm_zero]; exact mul_nonneg (mul_nonneg (by positivity) ht.le) (Real.exp_pos _).le
  have hg_prim : ∀ y : ℝ, 0 ≤ y → ∫ x in (0 : ℝ)..y, g x =
      if A < y then Real.exp (lam ^ 2 * y ^ 2) - Real.exp (lam ^ 2 * A ^ 2) else 0 := fun y hy ↦ by
    split_ifs with hAy
    · have h1 : ∫ x in (0 : ℝ)..A, g x = 0 := by
        rw [intervalIntegral.integral_of_le hA_pos.le]
        exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
          simp only [g, ite_eq_right_iff]; intro hlt; linarith [hx.2]
      have h2 : ∫ x in A..y, g x = Real.exp (lam ^ 2 * y ^ 2) - Real.exp (lam ^ 2 * A ^ 2) := by
        have hcongr : ∫ x in Ioc A y, g x =
            ∫ x in Ioc A y, 2 * lam ^ 2 * x * Real.exp (lam ^ 2 * x ^ 2) :=
          setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by simp [g, hx.1]
        rw [intervalIntegral.integral_of_le hAy.le, hcongr,
          ← intervalIntegral.integral_of_le hAy.le]
        have hcont : Continuous fun z : ℝ ↦ 2 * lam ^ 2 * z * Real.exp (lam ^ 2 * z ^ 2) :=
          (continuous_const.mul continuous_id).mul
            (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ by
          convert ((hasDerivAt_pow 2 x).const_mul (lam ^ 2)).exp using 1; ring)
          (hcont.intervalIntegrable A y)
      have hAy_int : IntervalIntegrable g volume A y :=
        (hg_intble y (hA_pos.trans hAy)).mono_set (by
          rw [Set.uIcc_of_le hAy.le, Set.uIcc_of_le (hA_pos.trans hAy).le]
          exact Set.Icc_subset_Icc hA_pos.le le_rfl)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hg_intble A hA_pos) hAy_int,
        h1, zero_add, h2]
    · rw [intervalIntegral.integral_of_le hy]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        simp only [g, ite_eq_right_iff]; intro hlt; linarith [hx.2, not_lt.mp hAy]
  have hlc := lintegral_comp_eq_lintegral_meas_lt_mul P (f := fun ω ↦ |Y ω|)
    (ae_of_all _ fun _ ↦ abs_nonneg _)
    (continuous_abs.measurable.comp_aemeasurable hY_meas.aemeasurable) hg_intble
    (ae_of_all _ fun t ↦ by
      dsimp only [g]; split_ifs with ht
      · have : 0 < t := hA_pos.trans ht; positivity
      · exact le_rfl)
  have hlhs_eq : (fun ω ↦ ENNReal.ofReal (∫ x in (0 : ℝ)..|Y ω|, g x)) =
      fun ω ↦ ENNReal.ofReal (if A < |Y ω| then
        Real.exp (lam ^ 2 * Y ω ^ 2) - Real.exp (lam ^ 2 * A ^ 2) else 0) := by
    ext ω; rw [hg_prim (|Y ω|) (abs_nonneg _)]; simp only [sq_abs]
  have hrhs_eq : ∫⁻ x in Ioi (0 : ℝ), P {ω | x < |Y ω|} * ENNReal.ofReal (g x) =
      ∫⁻ x in Ioi A, P {ω | x < |Y ω|} *
        ENNReal.ofReal (2 * lam ^ 2 * x * Real.exp (lam ^ 2 * x ^ 2)) := by
    rw [← Ioc_union_Ioi_eq_Ioi hA_pos.le,
      lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    have hzero : ∫⁻ x in Ioc (0 : ℝ) A, P {ω | x < |Y ω|} * ENNReal.ofReal (g x) = 0 := by
      have h0 : ∫⁻ x in Ioc (0 : ℝ) A, P {ω | x < |Y ω|} * ENNReal.ofReal (g x) =
          ∫⁻ _ in Ioc (0 : ℝ) A, (0 : ℝ≥0∞) :=
        setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by simp [g, not_lt.mpr hx.2]
      rw [h0, lintegral_zero]
    rw [hzero, zero_add]
    exact setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by simp [g, mem_Ioi.mp hx]
  rw [hlhs_eq, hrhs_eq] at hlc
  have htail_le : ∫⁻ x in Ioi A, P {ω | x < |Y ω|} *
        ENNReal.ofReal (2 * lam ^ 2 * x * Real.exp (lam ^ 2 * x ^ 2)) ≤
      ENNReal.ofReal (Real.exp K * (lam ^ 2 / c) * Real.exp (-c * A ^ 2)) := by
    have hpt : ∀ x ∈ Ioi A, P {ω | x < |Y ω|} *
          ENNReal.ofReal (2 * lam ^ 2 * x * Real.exp (lam ^ 2 * x ^ 2)) ≤
        ENNReal.ofReal (Real.exp K * (2 * lam ^ 2 * x * Real.exp (-c * x ^ 2))) := fun x hx ↦ by
      have hm_le : P {ω | x < |Y ω|} ≤
          ENNReal.ofReal (Real.exp K * Real.exp (-x ^ 2 / (2 * β ^ 2))) := by
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal (hY.measureReal_abs_gt_le (hA_pos.trans hx))
      calc
        P {ω | x < |Y ω|} * ENNReal.ofReal (2 * lam ^ 2 * x * Real.exp (lam ^ 2 * x ^ 2))
            ≤ ENNReal.ofReal (Real.exp K * Real.exp (-x ^ 2 / (2 * β ^ 2))) *
                ENNReal.ofReal (2 * lam ^ 2 * x * Real.exp (lam ^ 2 * x ^ 2)) := by gcongr
        _ = ENNReal.ofReal (Real.exp K * (2 * lam ^ 2 * x * Real.exp (-c * x ^ 2))) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hexp : Real.exp (-x ^ 2 / (2 * β ^ 2)) * Real.exp (lam ^ 2 * x ^ 2) =
                Real.exp (-c * x ^ 2) := by
              rw [← Real.exp_add]; congr 1; dsimp only [c]; ring
            calc
              Real.exp K * Real.exp (-x ^ 2 / (2 * β ^ 2)) *
                  (2 * lam ^ 2 * x * Real.exp (lam ^ 2 * x ^ 2))
                  = Real.exp K * (2 * lam ^ 2 * x *
                      (Real.exp (-x ^ 2 / (2 * β ^ 2)) * Real.exp (lam ^ 2 * x ^ 2))) := by ring
              _ = Real.exp K * (2 * lam ^ 2 * x * Real.exp (-c * x ^ 2)) := by rw [hexp]
    have hgi := integral_two_mul_sq_mul_exp_neg_Ioi (A := A) (lam := lam) hc_pos
    have hnn_t : 0 ≤ᵐ[volume.restrict (Ioi A)] fun x : ℝ ↦
        Real.exp K * (2 * lam ^ 2 * x * Real.exp (-c * x ^ 2)) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ by
        have : 0 < x := hA_pos.trans hx; positivity
    refine (setLIntegral_mono' measurableSet_Ioi hpt).trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hgi.1.const_mul _) hnn_t, integral_const_mul, hgi.2]
    ring_nf
  have htail_num : Real.exp K * (lam ^ 2 / c) * Real.exp (-c * A ^ 2) ≤
      (32 / 9 : ℝ) * lam ^ 2 * ν ^ 2 := by
    have hpref : lam ^ 2 / c ≤ (8 / 3 : ℝ) * lam ^ 2 * β ^ 2 := by
      rw [div_le_iff₀ hc_pos]
      calc
        lam ^ 2 = (8 / 3 : ℝ) * lam ^ 2 * β ^ 2 * (3 / (8 * β ^ 2)) := by field_simp [hβ.ne']
        _ ≤ (8 / 3 : ℝ) * lam ^ 2 * β ^ 2 * c := by gcongr
    have hA_sq_ge : 4 * β ^ 2 * max 0 (Real.log (β * K / ν)) + 2 * β ^ 2 * K ≤ A ^ 2 := by
      have ha_nn : 0 ≤ β * √(4 * Real.log (β * K / ν)) := by positivity
      have hb_nn : 0 ≤ β * √(2 * K) := by positivity
      have hsq := pow_le_pow_left₀ (add_nonneg ha_nn hb_nn) hA 2
      have h2 : 4 * β ^ 2 * max 0 (Real.log (β * K / ν)) =
          (β * √(4 * Real.log (β * K / ν))) ^ 2 := by
        rcases le_or_gt (Real.log (β * K / ν)) 0 with hlog | hlog
        · simp [max_eq_left hlog,
            Real.sqrt_eq_zero'.mpr (by linarith : 4 * Real.log (β * K / ν) ≤ 0)]
        · rw [max_eq_right hlog.le, mul_pow, Real.sq_sqrt (by linarith)]; ring
      have h3 : 2 * β ^ 2 * K = (β * √(2 * K)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
      nlinarith [mul_nonneg ha_nn hb_nn]
    have hexp_exp : K - c * A ^ 2 ≤ 1 / 4 - 2 * Real.log (β * K / ν) := by
      have hcA : c * A ^ 2 = A ^ 2 / (2 * β ^ 2) - lam ^ 2 * A ^ 2 := by dsimp only [c]; ring
      have hdiv : 2 * max 0 (Real.log (β * K / ν)) + K ≤ A ^ 2 / (2 * β ^ 2) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      linarith [le_max_right 0 (Real.log (β * K / ν))]
    have hexp_bound : Real.exp K * Real.exp (-c * A ^ 2) ≤ (4 / 3 : ℝ) * (ν / (β * K)) ^ 2 := by
      rw [← Real.exp_add]
      calc
        Real.exp (K + -c * A ^ 2) ≤ Real.exp (1 / 4 - 2 * Real.log (β * K / ν)) :=
          Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (1 / 4) * (Real.exp (Real.log (ν / (β * K)))) ^ 2 := by
          rw [sub_eq_add_neg, Real.exp_add, show -(2 * Real.log (β * K / ν)) =
            ((2 : ℕ) : ℝ) * Real.log (ν / (β * K)) by
              rw [Real.log_div (by positivity) hν.ne', Real.log_div hν.ne' (by positivity)]
              push_cast; ring,
            Real.exp_nat_mul]
        _ = Real.exp (1 / 4) * (ν / (β * K)) ^ 2 := by rw [Real.exp_log (by positivity)]
        _ ≤ (4 / 3 : ℝ) * (ν / (β * K)) ^ 2 := by
          gcongr
          have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 4) (by norm_num) (by norm_num)
          norm_num at this; exact this
    calc
      Real.exp K * (lam ^ 2 / c) * Real.exp (-c * A ^ 2)
          = (lam ^ 2 / c) * (Real.exp K * Real.exp (-c * A ^ 2)) := by ring
      _ ≤ ((8 / 3 : ℝ) * lam ^ 2 * β ^ 2) * ((4 / 3 : ℝ) * (ν / (β * K)) ^ 2) :=
          mul_le_mul hpref hexp_bound (by positivity) (by positivity)
      _ = (32 / 9 : ℝ) * lam ^ 2 * ν ^ 2 / K ^ 2 := by
          field_simp [hβ.ne', (by linarith : K ≠ 0)]; norm_num
      _ ≤ (32 / 9 : ℝ) * lam ^ 2 * ν ^ 2 := div_le_self (by positivity) (by nlinarith)
  let f₁ : Ω → ℝ := {ω | |Y ω| ≤ A}.indicator fun ω ↦ Real.exp (lam ^ 2 * Y ω ^ 2) - 1
  let f₂ : Ω → ℝ := {ω | A < |Y ω|}.indicator fun _ ↦ Real.exp (lam ^ 2 * A ^ 2) - 1
  let f₃ : Ω → ℝ := {ω | A < |Y ω|}.indicator
    fun ω ↦ Real.exp (lam ^ 2 * Y ω ^ 2) - Real.exp (lam ^ 2 * A ^ 2)
  have hf_sum : (fun ω ↦ Real.exp (lam ^ 2 * Y ω ^ 2) - 1) = (f₁ + f₂) + f₃ := by
    ext ω; dsimp only [Pi.add_apply]; by_cases hω : A < |Y ω|
    · simp [f₁, f₂, f₃, hω, not_le.mpr hω]
    · simp [f₁, f₂, f₃, hω, not_lt.mp hω]
  have hs_le : NullMeasurableSet {ω | |Y ω| ≤ A} P :=
    (continuous_abs.measurable.comp_aemeasurable hY_meas.aemeasurable).nullMeasurable
      measurableSet_Iic
  have hs_gt : NullMeasurableSet {ω | A < |Y ω|} P :=
    (continuous_abs.measurable.comp_aemeasurable hY_meas.aemeasurable).nullMeasurable
      measurableSet_Ioi
  have hY2_int : Integrable (fun ω ↦ Y ω ^ 2) P :=
    hY.integrable_sq hY_meas hβ (zero_le_one.trans hK)
  have hf3_nn : ∀ ω, 0 ≤ f₃ ω := fun ω ↦ by
    dsimp only [f₃]; rw [Set.indicator_apply]; split_ifs with hω
    · dsimp only [Set.mem_ofPred_eq] at hω
      have : A ^ 2 ≤ Y ω ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ hA_pos.le hω.le 2
      exact sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left this (sq_nonneg _)))
    · exact le_rfl
  have hf3_meas : AEStronglyMeasurable f₃ P :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))).sub
      continuous_const).comp_aestronglyMeasurable hY_meas |>.indicator₀ hs_gt
  have hl3_eq : ∫⁻ ω, ENNReal.ofReal (f₃ ω) ∂P =
      ∫⁻ ω, ENNReal.ofReal (if A < |Y ω| then
        Real.exp (lam ^ 2 * Y ω ^ 2) - Real.exp (lam ^ 2 * A ^ 2) else 0) ∂P := by
    congr 1 with ω
  have hf3_int : Integrable f₃ P := by
    refine ⟨hf3_meas, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hlt : ∫⁻ ω, ENNReal.ofReal ‖f₃ ω‖ ∂P < ∞ := by
      simp_rw [Real.norm_of_nonneg (hf3_nn _)]
      rw [hl3_eq, hlc]
      exact (htail_le.trans (ENNReal.ofReal_le_ofReal htail_num)).trans_lt ENNReal.ofReal_lt_top
    simpa only [hasFiniteIntegral_def, Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs] using hlt
  have hf3_le : ∫ ω, f₃ ω ∂P ≤ (32 / 9 : ℝ) * lam ^ 2 * ν ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf3_nn) hf3_meas, hl3_eq, hlc]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (htail_le.trans (ENNReal.ofReal_le_ofReal htail_num))
    rwa [ENNReal.toReal_ofReal (by positivity)] at hto
  have hf1_pt : ∀ ω, 0 ≤ f₁ ω ∧ f₁ ω ≤ (4 / 3 : ℝ) * lam ^ 2 * Y ω ^ 2 := fun ω ↦ by
    dsimp only [f₁]; rw [Set.indicator_apply]; split_ifs with hω
    · dsimp only [Set.mem_ofPred_eq] at hω
      have hsq : lam ^ 2 * Y ω ^ 2 ≤ 1 / 4 := by
        have : Y ω ^ 2 ≤ A ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hω 2
        exact (mul_le_mul_of_nonneg_left this (sq_nonneg _)).trans hlamA_sq
      exact ⟨sub_nonneg.mpr (Real.one_le_exp (by positivity)),
        by linarith [exp_sub_one_le_four_thirds_mul (by positivity) hsq]⟩
    · exact ⟨le_rfl, by positivity⟩
  have hf1_int : Integrable f₁ P :=
    (hY2_int.const_mul ((4 / 3 : ℝ) * lam ^ 2)).mono'
      (((Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))).sub
        continuous_const).comp_aestronglyMeasurable hY_meas |>.indicator₀ hs_le)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hf1_pt ω).1]; exact (hf1_pt ω).2)
  have hf1_le : ∫ ω, f₁ ω ∂P ≤ (4 / 3 : ℝ) * lam ^ 2 * ν ^ 2 :=
    (integral_mono hf1_int (hY2_int.const_mul _) fun ω ↦ (hf1_pt ω).2).trans
      ((integral_const_mul _ _).trans_le (by gcongr))
  have hf2_int : Integrable f₂ P := (integrable_const _).indicator₀ hs_gt
  have hmarkov : A ^ 2 * P.real {ω | A < |Y ω|} ≤ ν ^ 2 := by
    have hpt : {ω | A < |Y ω|}.indicator (fun _ ↦ A ^ 2) ≤ fun ω ↦ Y ω ^ 2 := fun ω ↦ by
      rw [Set.indicator_apply]; split_ifs with hω
      · dsimp only [Set.mem_ofPred_eq] at hω
        simpa only [sq_abs] using pow_le_pow_left₀ hA_pos.le hω.le 2
      · positivity
    have hmono := integral_mono ((integrable_const _).indicator₀ hs_gt) hY2_int hpt
    rw [integral_indicator₀ hs_gt, setIntegral_const, smul_eq_mul, mul_comm] at hmono
    exact hmono.trans hvar
  have hf2_le : ∫ ω, f₂ ω ∂P ≤ (4 / 3 : ℝ) * lam ^ 2 * ν ^ 2 := by
    rw [integral_indicator₀ hs_gt, setIntegral_const, smul_eq_mul]
    calc
      P.real {ω | A < |Y ω|} * (Real.exp (lam ^ 2 * A ^ 2) - 1)
          ≤ P.real {ω | A < |Y ω|} * ((4 / 3 : ℝ) * (lam ^ 2 * A ^ 2)) :=
            mul_le_mul_of_nonneg_left (exp_sub_one_le_four_thirds_mul (by positivity) hlamA_sq)
              measureReal_nonneg
      _ = (4 / 3 : ℝ) * lam ^ 2 * (A ^ 2 * P.real {ω | A < |Y ω|}) := by ring
      _ ≤ (4 / 3 : ℝ) * lam ^ 2 * ν ^ 2 := by gcongr
  have hsub_int : Integrable (fun ω ↦ Real.exp (lam ^ 2 * Y ω ^ 2) - 1) P := by
    rw [hf_sum]; exact (hf1_int.add hf2_int).add hf3_int
  have hexp_int : Integrable (fun ω ↦ Real.exp (lam ^ 2 * Y ω ^ 2)) P :=
    (hsub_int.add (integrable_const 1)).congr (ae_of_all _ fun ω ↦ by simp)
  refine ⟨hexp_int, ?_⟩
  have hsum_int : ∫ ω, (Real.exp (lam ^ 2 * Y ω ^ 2) - 1) ∂P =
      ∫ ω, f₁ ω ∂P + ∫ ω, f₂ ω ∂P + ∫ ω, f₃ ω ∂P := by
    rw [hf_sum]
    change ∫ ω, ((f₁ + f₂) ω + f₃ ω) ∂P = _
    rw [integral_add (hf1_int.add hf2_int) hf3_int]
    change (∫ ω, (f₁ ω + f₂ ω) ∂P) + _ = _
    rw [integral_add hf1_int hf2_int]
  have hexp_eq : ∫ ω, Real.exp (lam ^ 2 * Y ω ^ 2) ∂P =
      1 + ∫ ω, (Real.exp (lam ^ 2 * Y ω ^ 2) - 1) ∂P := by
    rw [integral_sub hexp_int (integrable_const 1), integral_const, probReal_univ,
      smul_eq_mul, mul_one]; ring
  rw [hexp_eq, hsum_int]; linarith

/-- **Truncated quadratic-exponential MGF bound for tail sub-Gaussian random variables**. -/
theorem integral_exp_mul_sq_le_of_isTailSubgaussian [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y P) {β K ν A lam : ℝ}
    (hY : IsTailSubgaussian P Y β K) (hβ : 0 < β) (hK : 1 ≤ K) (hν : 0 < ν)
    (hvar : ∫ ω, Y ω ^ 2 ∂P ≤ ν ^ 2)
    (hA : β * √(4 * Real.log (β * K / ν)) + β * √(2 * K) ≤ A)
    (hlam0 : 0 ≤ lam) (hlamA : lam * A ≤ 1 / 2) :
    Integrable (fun ω ↦ Real.exp (lam ^ 2 * Y ω ^ 2)) P ∧
      ∫ ω, Real.exp (lam ^ 2 * Y ω ^ 2) ∂P ≤ 1 + 9 * lam ^ 2 * ν ^ 2 := by
  obtain ⟨hint, hle⟩ := integral_exp_mul_sq_le_of_isTailSubgaussian_sharp hY_meas hY hβ hK hν hvar
    hA hlam0 hlamA
  refine ⟨hint, hle.trans ?_⟩
  have : (56 / 9 : ℝ) * (lam ^ 2 * ν ^ 2) ≤ 9 * (lam ^ 2 * ν ^ 2) :=
    mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  linarith

/-- Sharp truncated exponential MGF bound with constant `56 / 9`: under `(β ^ 2, K)`-tail
sub-Gaussianity (`0 < β`, `1 ≤ K`), second-moment bound `∫ Y ^ 2 ∂P ≤ ν ^ 2` (`0 < ν`),
threshold `A ≥ β * √(4 * log (β * K / ν)) + β * √(2 * K)`, and `0 ≤ lam ≤ 1 / (2 * A)`,
`exp (lam * Y)` is integrable and has expectation at most `exp ((56 / 9) * lam ^ 2 * ν ^ 2)`. -/
theorem integral_exp_mul_le_of_isTailSubgaussian_sharp [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y P) {β K ν A lam : ℝ}
    (hY : IsTailSubgaussian P Y β K) (hβ : 0 < β) (hK : 1 ≤ K) (hν : 0 < ν)
    (hvar : ∫ ω, Y ω ^ 2 ∂P ≤ ν ^ 2)
    (hA : β * √(4 * Real.log (β * K / ν)) + β * √(2 * K) ≤ A)
    (hlam0 : 0 ≤ lam) (hlamA : lam * A ≤ 1 / 2) :
    Integrable (fun ω ↦ Real.exp (lam * Y ω)) P ∧
      ∫ ω, Real.exp (lam * Y ω) ∂P ≤ Real.exp ((56 / 9 : ℝ) * lam ^ 2 * ν ^ 2) := by
  obtain ⟨hsq_int, hsq_le⟩ := integral_exp_mul_sq_le_of_isTailSubgaussian_sharp hY_meas hY hβ hK hν
    hvar hA hlam0 hlamA
  have hY_int : Integrable Y P := hY.integrable hY_meas hβ (zero_le_one.trans hK)
  have hexp_meas : AEStronglyMeasurable (fun ω ↦ Real.exp (lam * Y ω)) P :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
      hY_meas
  have hpt : ∀ ω, Real.exp (lam * Y ω) ≤ lam * Y ω + Real.exp (lam ^ 2 * Y ω ^ 2) := fun ω ↦ by
    have h1 := exp_sub_le_exp_sq (lam * Y ω); rw [mul_pow] at h1; linarith
  have hexp_int : Integrable (fun ω ↦ Real.exp (lam * Y ω)) P :=
    ((hY_int.const_mul lam).add hsq_int).mono' hexp_meas (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt ω)
  refine ⟨hexp_int, ?_⟩
  calc
    ∫ ω, Real.exp (lam * Y ω) ∂P
        ≤ ∫ ω, (lam * Y ω + Real.exp (lam ^ 2 * Y ω ^ 2)) ∂P :=
          integral_mono hexp_int ((hY_int.const_mul lam).add hsq_int) hpt
    _ = lam * ∫ ω, Y ω ∂P + ∫ ω, Real.exp (lam ^ 2 * Y ω ^ 2) ∂P := by
          rw [integral_add (hY_int.const_mul lam) hsq_int, integral_const_mul]
    _ = ∫ ω, Real.exp (lam ^ 2 * Y ω ^ 2) ∂P := by rw [hY.integral_eq_zero, mul_zero, zero_add]
    _ ≤ 1 + (56 / 9 : ℝ) * lam ^ 2 * ν ^ 2 := hsq_le
    _ ≤ Real.exp ((56 / 9 : ℝ) * lam ^ 2 * ν ^ 2) := by
          linarith [Real.add_one_le_exp ((56 / 9 : ℝ) * lam ^ 2 * ν ^ 2)]

/-- **Truncated exponential MGF bound for tail sub-Gaussian random variables**. -/
theorem integral_exp_mul_le_of_isTailSubgaussian [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY_meas : AEStronglyMeasurable Y P) {β K ν A lam : ℝ}
    (hY : IsTailSubgaussian P Y β K) (hβ : 0 < β) (hK : 1 ≤ K) (hν : 0 < ν)
    (hvar : ∫ ω, Y ω ^ 2 ∂P ≤ ν ^ 2)
    (hA : β * √(4 * Real.log (β * K / ν)) + β * √(2 * K) ≤ A)
    (hlam0 : 0 ≤ lam) (hlamA : lam * A ≤ 1 / 2) :
    Integrable (fun ω ↦ Real.exp (lam * Y ω)) P ∧
      ∫ ω, Real.exp (lam * Y ω) ∂P ≤ Real.exp (9 * lam ^ 2 * ν ^ 2) := by
  obtain ⟨hint, hle⟩ := integral_exp_mul_le_of_isTailSubgaussian_sharp hY_meas hY hβ hK hν hvar hA
    hlam0 hlamA
  refine ⟨hint, hle.trans (Real.exp_le_exp.mpr ?_)⟩
  have : (56 / 9 : ℝ) * (lam ^ 2 * ν ^ 2) ≤ 9 * (lam ^ 2 * ν ^ 2) :=
    mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  linarith

end TruncatedMGF

end ProbabilityTheory

namespace MeasureTheory

/-! ### 4. Cutoff scale and predictable cutoff events -/

section CutoffDefinitions

variable {Ω : Type*}

/-- The logarithmic scale multiplier `J ω = max 1 ((1 / K ω) * Real.log (v ω ^ 2 * K ω / w ω ^ 2))`.
-/
def tailSubgaussianScale (v K w : Ω → ℝ) (ω : Ω) : ℝ :=
  max 1 ((1 / K ω) * Real.log (v ω ^ 2 * K ω / w ω ^ 2))

/-- Definitional equation for `MeasureTheory.tailSubgaussianScale`. -/
theorem tailSubgaussianScale_def (v K w : Ω → ℝ) (ω : Ω) :
    tailSubgaussianScale v K w ω =
      max 1 ((1 / K ω) * Real.log (v ω ^ 2 * K ω / w ω ^ 2)) := (rfl)

/-- Pointwise evaluation of `MeasureTheory.tailSubgaussianScale`. -/
@[simp, grind =]
theorem tailSubgaussianScale_apply (v K w : Ω → ℝ) (ω : Ω) :
    tailSubgaussianScale v K w ω =
      max 1 ((1 / K ω) * Real.log (v ω ^ 2 * K ω / w ω ^ 2)) := (rfl)

/-- `MeasureTheory.tailSubgaussianScale` is always at least `1`. -/
theorem one_le_tailSubgaussianScale (v K w : Ω → ℝ) (ω : Ω) :
    1 ≤ tailSubgaussianScale v K w ω := le_max_left _ _

/-- `MeasureTheory.tailSubgaussianScale` is always nonnegative. -/
theorem tailSubgaussianScale_nonneg (v K w : Ω → ℝ) (ω : Ω) :
    0 ≤ tailSubgaussianScale v K w ω := zero_le_one.trans (one_le_tailSubgaussianScale v K w ω)

/-- Strong measurability of `MeasureTheory.tailSubgaussianScale` with respect to `m`. -/
theorem stronglyMeasurable_tailSubgaussianScale {m : MeasurableSpace Ω}
    {v K w : Ω → ℝ} (hv : StronglyMeasurable[m] v) (hK : StronglyMeasurable[m] K)
    (hw : StronglyMeasurable[m] w) : StronglyMeasurable[m] (tailSubgaussianScale v K w) := by
  let _ : MeasurableSpace Ω := m
  have hlog : Measurable (fun ω ↦ Real.log (v ω ^ 2 * K ω / w ω ^ 2)) :=
    Real.measurable_log.comp
      (((hv.measurable.pow_const 2).mul hK.measurable).div (hw.measurable.pow_const 2))
  exact stronglyMeasurable_const.sup ((stronglyMeasurable_const.div hK).mul hlog.stronglyMeasurable)

/-- The predictable exponential-MGF cutoff event `{ω | lam * J ω * v ω * √(K ω) ≤ c₀}`. -/
def tailSubgaussianCutoff (J v K : Ω → ℝ) (c₀ lam : ℝ) : Set Ω :=
  {ω | lam * J ω * v ω * √(K ω) ≤ c₀}

/-- Definitional equation for `MeasureTheory.tailSubgaussianCutoff`. -/
theorem tailSubgaussianCutoff_def (J v K : Ω → ℝ) (c₀ lam : ℝ) :
    tailSubgaussianCutoff J v K c₀ lam = {ω | lam * J ω * v ω * √(K ω) ≤ c₀} := (rfl)

/-- Membership equivalence for `MeasureTheory.tailSubgaussianCutoff`. -/
@[simp, grind =]
theorem mem_tailSubgaussianCutoff (J v K : Ω → ℝ) (c₀ lam : ℝ) (ω : Ω) :
    ω ∈ tailSubgaussianCutoff J v K c₀ lam ↔ lam * J ω * v ω * √(K ω) ≤ c₀ := Iff.rfl

/-- `m`-measurability of `MeasureTheory.tailSubgaussianCutoff`. -/
theorem measurableSet_tailSubgaussianCutoff {m : MeasurableSpace Ω}
    {J v K : Ω → ℝ} (hJ : StronglyMeasurable[m] J) (hv : StronglyMeasurable[m] v)
    (hK : StronglyMeasurable[m] K) (c₀ lam : ℝ) :
    MeasurableSet[m] (tailSubgaussianCutoff J v K c₀ lam) := by
  let _ : MeasurableSpace Ω := m
  exact measurableSet_le
    (((measurable_const.mul hJ.measurable).mul hv.measurable).mul hK.measurable.sqrt)
    measurable_const

/-- Antitonicity of `MeasureTheory.tailSubgaussianCutoff` in `lam` when `0 ≤ J, v`. -/
theorem tailSubgaussianCutoff_mono_lam {J v K : Ω → ℝ} {c₀ lam₁ lam₂ : ℝ}
    (hle : lam₁ ≤ lam₂) (hJ : ∀ ω, 0 ≤ J ω) (hv : ∀ ω, 0 ≤ v ω) :
    tailSubgaussianCutoff J v K c₀ lam₂ ⊆ tailSubgaussianCutoff J v K c₀ lam₁ := fun ω hω ↦ by
  simp only [mem_tailSubgaussianCutoff] at hω ⊢
  have hfac : 0 ≤ J ω * v ω * √(K ω) :=
    mul_nonneg (mul_nonneg (hJ ω) (hv ω)) (Real.sqrt_nonneg _)
  calc
    lam₁ * J ω * v ω * √(K ω) = lam₁ * (J ω * v ω * √(K ω)) := by ring
    _ ≤ lam₂ * (J ω * v ω * √(K ω)) := mul_le_mul_of_nonneg_right hle hfac
    _ = lam₂ * J ω * v ω * √(K ω) := by ring
    _ ≤ c₀ := hω

end CutoffDefinitions

end MeasureTheory

end
