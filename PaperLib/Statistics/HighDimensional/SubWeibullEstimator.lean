/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sub-Weibull Robust Estimators and Log-Truncated Score Functions

Theory of $(A, B, C)$-$\mathrm{subW}(\theta)$ robust estimators generalizing sub-Gaussian mean
estimators, together with Catoni-type log-truncated score functions, their canonical odd
realization, weak triangle scaling profiles, and empirical log-truncated estimating equations.

## Main definitions

* `Statistics.IsSubWeibullEstimator`: $(A, B, C)$-$\mathrm{subW}(\theta)$ deviation guarantee for
  a real-valued estimator at sample size $n$ under a measure $\mu$.
* `Statistics.IsLogTruncatedScore`: continuous, monotone score functions bounded by the
  logarithmic envelope $-\log(1 - x + c(|x|)) \le \varphi(x) \le \log(1 + x + c(|x|))$ with
  $1 \pm x + c(|x|) > 0$.
* `Statistics.canonicalLogTruncatedScore`: the canonical odd realization $\varphi_c$ associated
  with a profile $c : \mathbb{R} \to \mathbb{R}$.
* `Statistics.HasWeakTriangleScaling`: weak triangle and scaling profile condition on $c$ with
  scaling envelope $f$ and constant $c_2 > 1$.
* `Statistics.logTruncatedEmpScore`: the empirical log-truncated estimating score
  $r_n(\theta; \omega) = (n \alpha)^{-1} \sum_{i = 1}^{n} \varphi(\alpha (X_i(\omega) - \theta))$.

## Main results

* `Statistics.IsSubWeibullEstimator.mono_params` and `Statistics.IsSubWeibullEstimator.congr_ae`:
  parameter monotonicity on finite measure spaces and almost-everywhere invariance.
* `Statistics.logTruncated_admissibility_iff`: exact admissibility threshold
  $-\log(1 - x + y) \le \log(1 + x + y) \iff \sqrt{1 + x^2} - 1 \le y$.
* `Statistics.isLogTruncatedScore_canonicalLogTruncatedScore`: admissibility criterion ensuring
  `canonicalLogTruncatedScore c` satisfies `IsLogTruncatedScore c`.
* `Statistics.logTruncatedEmpScore_antitone` and `Statistics.continuous_logTruncatedEmpScore`:
  antitonicity and continuity of the empirical log-truncated score in the location parameter.
* `Statistics.hasWeakTriangleScaling_sq_div_two`, `Statistics.not_hasWeakTriangleScaling_abs`,
  `Statistics.isLogTruncatedScore_canonical_sq_div_two`, and
  `Statistics.isSubWeibullEstimator_rademacher_shift`: Catoni's quadratic profile witness,
  sharpness failure of the linear profile, and a Rademacher-shift estimator witness.

## References

* O. Catoni, *Challenging the empirical mean and empirical variance: A deviation study*,
  Ann. Inst. Henri Poincaré Probab. Stat. **48** (2012), no. 4, 1148–1185,
  doi:10.1214/11-aihp454.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory
  of Independence*, Oxford University Press, Oxford, 2013,
  doi:10.1093/acprof:oso/9780199535255.001.0001.
* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, Cambridge, 2018,
  doi:10.1017/9781108231596.

## Tags

robust estimation, sub-Weibull estimator, Catoni estimator, log-truncated score,
heavy-tailed statistics
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Statistics

/-! ### Sub-Weibull type robust estimators -/

section SubWeibullEstimator

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An estimator $\hat{\mu} : \Omega \to \mathbb{R}$ of $\mu_P \in \mathbb{R}$ is an
$(A, B, C)$-$\mathrm{subW}(\theta)$ estimator at sample size $n$ under $\mu$ if for every
$t > 0$ with $\mathrm{ofReal}(t) < A$,
$$\mu_{\mathbb{R}}\bigl(\{\omega : |\hat{\mu}(\omega) - \mu_P| \le B (t / n)^{1/\theta}\}\bigr)
  \ge 1 - C e^{-t}.$$ -/
def IsSubWeibullEstimator (μHat : Ω → ℝ) (μP : ℝ) (μ : Measure Ω) (n : ℕ) (θ : ℝ)
    (A : ℝ≥0∞) (B C : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ENNReal.ofReal t < A →
    1 - C * Real.exp (-t) ≤ μ.real {ω | |μHat ω - μP| ≤ B * (t / (n : ℝ)) ^ (1 / θ)}

/-- Definitional expansion of `Statistics.IsSubWeibullEstimator`. -/
lemma isSubWeibullEstimator_def (μHat : Ω → ℝ) (μP : ℝ) (μ : Measure Ω) (n : ℕ) (θ : ℝ)
    (A : ℝ≥0∞) (B C : ℝ) : IsSubWeibullEstimator μHat μP μ n θ A B C =
    (∀ t : ℝ, 0 < t → ENNReal.ofReal t < A →
      1 - C * Real.exp (-t) ≤ μ.real {ω | |μHat ω - μP| ≤ B * (t / (n : ℝ)) ^ (1 / θ)}) := by
  rfl

/-- Characterization of `Statistics.IsSubWeibullEstimator`. -/
theorem isSubWeibullEstimator_iff {μHat : Ω → ℝ} {μP : ℝ} {μ : Measure Ω}
    {n : ℕ} {θ : ℝ} {A : ℝ≥0∞} {B C : ℝ} :
    IsSubWeibullEstimator μHat μP μ n θ A B C ↔
      ∀ t : ℝ, 0 < t → ENNReal.ofReal t < A →
        1 - C * Real.exp (-t) ≤ μ.real {ω | |μHat ω - μP| ≤ B * (t / (n : ℝ)) ^ (1 / θ)} := by
  rfl

/-- Parameter monotonicity of `IsSubWeibullEstimator` on a finite measure space: shrinking $A$
or enlarging $B$ or $C$ preserves the sub-Weibull deviation guarantee. -/
theorem IsSubWeibullEstimator.mono_params {μHat : Ω → ℝ} {μP : ℝ} {μ : Measure Ω}
    [IsFiniteMeasure μ] {n : ℕ} {θ : ℝ} {A A' : ℝ≥0∞} {B B' C C' : ℝ}
    (h : IsSubWeibullEstimator μHat μP μ n θ A B C)
    (hA : A' ≤ A) (hB : B ≤ B') (hC : C ≤ C') :
    IsSubWeibullEstimator μHat μP μ n θ A' B' C' := by
  rw [isSubWeibullEstimator_iff] at h ⊢
  intro t ht htA'
  have hpow : 0 ≤ (t / (n : ℝ)) ^ (1 / θ) :=
    Real.rpow_nonneg (div_nonneg ht.le (Nat.cast_nonneg n)) (1 / θ)
  have hC_le : 1 - C' * Real.exp (-t) ≤ 1 - C * Real.exp (-t) := by
    have hexp : 0 ≤ Real.exp (-t) := (Real.exp_pos (-t)).le
    linarith [mul_le_mul_of_nonneg_right hC hexp]
  have hsub : {ω | |μHat ω - μP| ≤ B * (t / (n : ℝ)) ^ (1 / θ)} ⊆
      {ω | |μHat ω - μP| ≤ B' * (t / (n : ℝ)) ^ (1 / θ)} := fun ω hω ↦
    hω.trans (mul_le_mul_of_nonneg_right hB hpow)
  exact (hC_le.trans (h t ht (lt_of_lt_of_le htA' hA))).trans (measureReal_mono hsub)

/-- Almost-everywhere equality preserves `IsSubWeibullEstimator`. -/
theorem IsSubWeibullEstimator.congr_ae {μHat μHat' : Ω → ℝ} {μP : ℝ} {μ : Measure Ω}
    {n : ℕ} {θ : ℝ} {A : ℝ≥0∞} {B C : ℝ}
    (h : IsSubWeibullEstimator μHat μP μ n θ A B C) (h_ae : μHat =ᵐ[μ] μHat') :
    IsSubWeibullEstimator μHat' μP μ n θ A B C := by
  rw [isSubWeibullEstimator_iff] at h ⊢
  intro t ht htA
  have hset : {ω | |μHat ω - μP| ≤ B * (t / (n : ℝ)) ^ (1 / θ)} =ᵐ[μ]
      {ω | |μHat' ω - μP| ≤ B * (t / (n : ℝ)) ^ (1 / θ)} := by
    filter_upwards [h_ae] with ω hω
    simp [hω]
  have hmeas : μ.real {ω | |μHat ω - μP| ≤ B * (t / (n : ℝ)) ^ (1 / θ)} =
      μ.real {ω | |μHat' ω - μP| ≤ B * (t / (n : ℝ)) ^ (1 / θ)} := by
    rw [measureReal_def, measureReal_def, measure_congr hset]
  rw [← hmeas]
  exact h t ht htA

end SubWeibullEstimator

/-! ### Log-truncated score functions and canonical realization -/

section LogTruncatedScore

/-- A function $\varphi : \mathbb{R} \to \mathbb{R}$ is a *log-truncated score function* with
profile $c : \mathbb{R} \to \mathbb{R}$ if it is continuous, monotone increasing, and satisfies
$1 - x + c(|x|) > 0$, $1 + x + c(|x|) > 0$, and
$-\log(1 - x + c(|x|)) \le \varphi(x) \le \log(1 + x + c(|x|))$ for all $x \in \mathbb{R}$. -/
def IsLogTruncatedScore (c φ : ℝ → ℝ) : Prop :=
  Continuous φ ∧ Monotone φ ∧
    ∀ x : ℝ, 0 < 1 - x + c |x| ∧ 0 < 1 + x + c |x| ∧
      -Real.log (1 - x + c |x|) ≤ φ x ∧ φ x ≤ Real.log (1 + x + c |x|)

/-- Definitional expansion of `Statistics.IsLogTruncatedScore`. -/
lemma isLogTruncatedScore_def (c φ : ℝ → ℝ) : IsLogTruncatedScore c φ =
    (Continuous φ ∧ Monotone φ ∧
      ∀ x : ℝ, 0 < 1 - x + c |x| ∧ 0 < 1 + x + c |x| ∧
        -Real.log (1 - x + c |x|) ≤ φ x ∧ φ x ≤ Real.log (1 + x + c |x|)) := by
  rfl

/-- Characterization of `Statistics.IsLogTruncatedScore`. -/
theorem isLogTruncatedScore_iff {c φ : ℝ → ℝ} :
    IsLogTruncatedScore c φ ↔
      Continuous φ ∧ Monotone φ ∧
        ∀ x : ℝ, 0 < 1 - x + c |x| ∧ 0 < 1 + x + c |x| ∧
          -Real.log (1 - x + c |x|) ≤ φ x ∧ φ x ≤ Real.log (1 + x + c |x|) := by
  rfl

/-- The canonical odd log-truncated score function associated with profile $c$:
$\varphi_c(x) = \log(1 + x + c(|x|))$ for $x \ge 0$ and
$\varphi_c(x) = -\log(1 - x + c(|x|))$ for $x < 0$. -/
def canonicalLogTruncatedScore (c : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then Real.log (1 + x + c |x|) else -Real.log (1 - x + c |x|)

/-- Definitional expansion of `Statistics.canonicalLogTruncatedScore`. -/
lemma canonicalLogTruncatedScore_def (c : ℝ → ℝ) (x : ℝ) :
    canonicalLogTruncatedScore c x =
      if 0 ≤ x then Real.log (1 + x + c |x|) else -Real.log (1 - x + c |x|) := by
  rfl

/-- Evaluation of `canonicalLogTruncatedScore` on $[0, \infty)$. -/
theorem canonicalLogTruncatedScore_of_nonneg (c : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    canonicalLogTruncatedScore c x = Real.log (1 + x + c |x|) := by
  rw [canonicalLogTruncatedScore_def, ite_eq_left hx]

/-- Evaluation of `canonicalLogTruncatedScore` on $(-\infty, 0)$. -/
theorem canonicalLogTruncatedScore_of_neg (c : ℝ → ℝ) {x : ℝ} (hx : x < 0) :
    canonicalLogTruncatedScore c x = -Real.log (1 - x + c |x|) := by
  rw [canonicalLogTruncatedScore_def, ite_eq_right (not_le.mpr hx)]

/-- When $c(0) = 0$, the canonical log-truncated score vanishes at $0$. -/
theorem canonicalLogTruncatedScore_zero {c : ℝ → ℝ} (hc0 : c 0 = 0) :
    canonicalLogTruncatedScore c 0 = 0 := by
  rw [canonicalLogTruncatedScore_of_nonneg c le_rfl]
  simp [hc0]

/-- When $c(0) = 0$, `canonicalLogTruncatedScore c` is an odd function on $\mathbb{R}$. -/
theorem canonicalLogTruncatedScore_neg {c : ℝ → ℝ} (hc0 : c 0 = 0) (x : ℝ) :
    canonicalLogTruncatedScore c (-x) = -canonicalLogTruncatedScore c x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [canonicalLogTruncatedScore_of_neg c hx,
      canonicalLogTruncatedScore_of_nonneg c (neg_nonneg.mpr hx.le)]
    simp [abs_neg, sub_eq_add_neg]
  · simp [canonicalLogTruncatedScore_zero hc0]
  · rw [canonicalLogTruncatedScore_of_nonneg c hx.le,
      canonicalLogTruncatedScore_of_neg c (neg_lt_zero.mpr hx)]
    simp [abs_neg]

/-- Exact admissibility characterization for the log-truncated envelope: for $y \ge 0$ with
$1 - x + y > 0$ and $1 + x + y > 0$, one has $-\log(1 - x + y) \le \log(1 + x + y)$ if and only
if $\sqrt{1 + x^2} - 1 \le y$. -/
theorem logTruncated_admissibility_iff {x y : ℝ}
    (hpos₁ : 0 < 1 - x + y) (hpos₂ : 0 < 1 + x + y) (hy : 0 ≤ y) :
    -Real.log (1 - x + y) ≤ Real.log (1 + x + y) ↔ √(1 + x ^ 2) - 1 ≤ y := by
  have hmul : 0 < (1 - x + y) * (1 + x + y) := mul_pos hpos₁ hpos₂
  have hstep1 : -Real.log (1 - x + y) ≤ Real.log (1 + x + y) ↔
      1 ≤ (1 - x + y) * (1 + x + y) := by
    calc
      -Real.log (1 - x + y) ≤ Real.log (1 + x + y)
          ↔ Real.log 1 ≤ Real.log (1 - x + y) + Real.log (1 + x + y) := by
        rw [Real.log_one]
        constructor <;> intro h <;> linarith
      _ ↔ Real.log 1 ≤ Real.log ((1 - x + y) * (1 + x + y)) := by
        rw [Real.log_mul hpos₁.ne' hpos₂.ne']
      _ ↔ 1 ≤ (1 - x + y) * (1 + x + y) :=
        Real.log_le_log_iff zero_lt_one hmul
  have halg : 1 ≤ (1 - x + y) * (1 + x + y) ↔ 1 + x ^ 2 ≤ (1 + y) ^ 2 := by
    constructor <;> intro h <;> nlinarith
  have hsqrt : 1 + x ^ 2 ≤ (1 + y) ^ 2 ↔ √(1 + x ^ 2) - 1 ≤ y := by
    have h1y : 0 ≤ 1 + y := add_nonneg zero_le_one hy
    have hsq : √(1 + x ^ 2) ≤ 1 + y ↔ 1 + x ^ 2 ≤ (1 + y) ^ 2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h1y, h⟩⟩
    rw [← hsq]
    constructor <;> intro h <;> linarith
  exact hstep1.trans (halg.trans hsqrt)

private lemma sqrt_one_add_sq_gt_abs (x : ℝ) : |x| < √(1 + x ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)

private lemma continuous_canonicalLogTruncatedScore {c : ℝ → ℝ}
    (hcont : ContinuousOn c (Set.Ici 0)) (hc0 : c 0 = 0)
    (hpos_plus : ∀ x : ℝ, 0 < 1 + x + c |x|) (hpos_minus : ∀ x : ℝ, 0 < 1 - x + c |x|) :
    Continuous (canonicalLogTruncatedScore c) := by
  have hcont_nonneg : ContinuousOn (canonicalLogTruncatedScore c) (Set.Ici 0) := by
    have hlog : ContinuousOn (fun x : ℝ ↦ Real.log (1 + x + c x)) (Set.Ici 0) :=
      ((continuousOn_const.add continuousOn_id).add hcont).log fun x hx ↦ by
        have h := hpos_plus x
        rw [abs_of_nonneg (Set.mem_Ici.mp hx)] at h
        exact h.ne'
    refine hlog.congr fun x hx ↦ ?_
    have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
    rw [canonicalLogTruncatedScore_of_nonneg c hx0, abs_of_nonneg hx0]
  have hcont_nonpos : ContinuousOn (canonicalLogTruncatedScore c) (Set.Iic 0) := by
    have hneg_maps : Set.MapsTo (fun x : ℝ ↦ -x) (Set.Iic 0) (Set.Ici 0) := fun x hx ↦
      Set.mem_Ici.mpr (neg_nonneg.mpr (Set.mem_Iic.mp hx))
    have hc_neg : ContinuousOn (fun x : ℝ ↦ c (-x)) (Set.Iic 0) :=
      hcont.comp continuous_neg.continuousOn hneg_maps
    have hlog : ContinuousOn (fun x : ℝ ↦ -Real.log (1 - x + c (-x))) (Set.Iic 0) :=
      (((continuousOn_const.sub continuousOn_id).add hc_neg).log fun x hx ↦ by
        have h := hpos_minus x
        rw [abs_of_nonpos (Set.mem_Iic.mp hx)] at h
        exact h.ne').neg
    refine hlog.congr fun x hx ↦ ?_
    rcases eq_or_lt_of_le (Set.mem_Iic.mp hx) with rfl | hlt
    · simp [canonicalLogTruncatedScore_zero hc0, hc0]
    · rw [canonicalLogTruncatedScore_of_neg c hlt, abs_of_neg hlt]
  rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
  exact hcont_nonpos.union_of_isClosed hcont_nonneg isClosed_Iic isClosed_Ici

private lemma monotone_canonicalLogTruncatedScore {c : ℝ → ℝ}
    (hc0 : c 0 = 0) (hmono : MonotoneOn c (Set.Ici 0))
    (hpos_plus : ∀ x : ℝ, 0 < 1 + x + c |x|) :
    Monotone (canonicalLogTruncatedScore c) := by
  have hmono_nonneg : MonotoneOn (canonicalLogTruncatedScore c) (Set.Ici 0) := by
    intro x hx y hy hxy
    have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
    have hy0 : 0 ≤ y := Set.mem_Ici.mp hy
    rw [canonicalLogTruncatedScore_of_nonneg c hx0, canonicalLogTruncatedScore_of_nonneg c hy0,
      abs_of_nonneg hx0, abs_of_nonneg hy0]
    have hpx : 0 < 1 + x + c x := by
      have h := hpos_plus x
      rwa [abs_of_nonneg hx0] at h
    exact Real.log_le_log hpx (by linarith [hmono hx hy hxy])
  intro x y hxy
  by_cases hx : 0 ≤ x
  · exact hmono_nonneg (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr (hx.trans hxy)) hxy
  · push Not at hx
    by_cases hy : 0 ≤ y
    · have h1 : canonicalLogTruncatedScore c x ≤ 0 := by
        have h0 := hmono_nonneg (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (neg_nonneg.mpr hx.le))
          (neg_nonneg.mpr hx.le)
        rw [canonicalLogTruncatedScore_zero hc0, canonicalLogTruncatedScore_neg hc0] at h0
        linarith
      have h2 : 0 ≤ canonicalLogTruncatedScore c y := by
        have h0 := hmono_nonneg (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
        rwa [canonicalLogTruncatedScore_zero hc0] at h0
      exact h1.trans h2
    · push Not at hy
      have hneg := hmono_nonneg (Set.mem_Ici.mpr (neg_nonneg.mpr hy.le))
        (Set.mem_Ici.mpr (neg_nonneg.mpr hx.le)) (neg_le_neg hxy)
      rw [canonicalLogTruncatedScore_neg hc0, canonicalLogTruncatedScore_neg hc0] at hneg
      linarith

/-- If $c$ is continuous and monotone on $[0, \infty)$ with $c(0) = 0$ and
$\sqrt{1 + x^2} - 1 \le c(|x|)$ for all $x \in \mathbb{R}$, then `canonicalLogTruncatedScore c`
is a log-truncated score function with profile $c$. -/
theorem isLogTruncatedScore_canonicalLogTruncatedScore {c : ℝ → ℝ}
    (hcont : ContinuousOn c (Set.Ici 0)) (hc0 : c 0 = 0)
    (hmono : MonotoneOn c (Set.Ici 0)) (hadm : ∀ x : ℝ, √(1 + x ^ 2) - 1 ≤ c |x|) :
    IsLogTruncatedScore c (canonicalLogTruncatedScore c) := by
  have hc_nonneg : ∀ x : ℝ, 0 ≤ c |x| := fun x ↦ by
    have h1 : (1 : ℝ) ≤ √(1 + x ^ 2) :=
      Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x]))
    linarith [hadm x]
  have hpos_plus : ∀ x : ℝ, 0 < 1 + x + c |x| := fun x ↦ by
    linarith [sqrt_one_add_sq_gt_abs x, neg_abs_le x, hadm x]
  have hpos_minus : ∀ x : ℝ, 0 < 1 - x + c |x| := fun x ↦ by
    linarith [sqrt_one_add_sq_gt_abs x, le_abs_self x, hadm x]
  rw [isLogTruncatedScore_iff]
  refine ⟨continuous_canonicalLogTruncatedScore hcont hc0 hpos_plus hpos_minus,
    monotone_canonicalLogTruncatedScore hc0 hmono hpos_plus, fun x ↦ ?_⟩
  have hgap : -Real.log (1 - x + c |x|) ≤ Real.log (1 + x + c |x|) :=
    (logTruncated_admissibility_iff (hpos_minus x) (hpos_plus x) (hc_nonneg x)).mpr (hadm x)
  by_cases hx : 0 ≤ x
  · rw [canonicalLogTruncatedScore_of_nonneg c hx]
    exact ⟨hpos_minus x, hpos_plus x, hgap, le_rfl⟩
  · push Not at hx
    rw [canonicalLogTruncatedScore_of_neg c hx]
    exact ⟨hpos_minus x, hpos_plus x, le_rfl, hgap⟩

end LogTruncatedScore

/-! ### Weak triangle inequality and scaling profiles -/

section WeakTriangleScaling

/-- A profile $c : \mathbb{R} \to \mathbb{R}$ satisfies the *weak triangle and scaling condition*
with scaling envelope $f : \mathbb{R} \to \mathbb{R}$ and constant $c_2 > 1$ if
$c(x + y) \le c_2 (c(x) + c(y))$, $c(tx) \le f(t) c(x)$, $f$ and $t \mapsto f(t) / |t|$ are
strictly increasing on $(0, \infty)$, and $f(t) / |t| \to 0$ as $t \to 0^+$. -/
def HasWeakTriangleScaling (c f : ℝ → ℝ) (c₂ : ℝ) : Prop :=
  1 < c₂ ∧ (∀ x y : ℝ, c (x + y) ≤ c₂ * (c x + c y)) ∧
    (∀ t x : ℝ, c (t * x) ≤ f t * c x) ∧ StrictMonoOn f (Set.Ioi 0) ∧
    StrictMonoOn (fun t ↦ f t / |t|) (Set.Ioi 0) ∧
    Filter.Tendsto (fun t ↦ f t / |t|) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

/-- Definitional expansion of `Statistics.HasWeakTriangleScaling`. -/
lemma hasWeakTriangleScaling_def (c f : ℝ → ℝ) (c₂ : ℝ) : HasWeakTriangleScaling c f c₂ =
    (1 < c₂ ∧ (∀ x y : ℝ, c (x + y) ≤ c₂ * (c x + c y)) ∧
      (∀ t x : ℝ, c (t * x) ≤ f t * c x) ∧ StrictMonoOn f (Set.Ioi 0) ∧
      StrictMonoOn (fun t ↦ f t / |t|) (Set.Ioi 0) ∧
      Filter.Tendsto (fun t ↦ f t / |t|) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by
  rfl

/-- Characterization of `Statistics.HasWeakTriangleScaling`. -/
theorem hasWeakTriangleScaling_iff {c f : ℝ → ℝ} {c₂ : ℝ} :
    HasWeakTriangleScaling c f c₂ ↔
      1 < c₂ ∧ (∀ x y : ℝ, c (x + y) ≤ c₂ * (c x + c y)) ∧
        (∀ t x : ℝ, c (t * x) ≤ f t * c x) ∧ StrictMonoOn f (Set.Ioi 0) ∧
        StrictMonoOn (fun t ↦ f t / |t|) (Set.Ioi 0) ∧
        Filter.Tendsto (fun t ↦ f t / |t|) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rfl

end WeakTriangleScaling

/-! ### Empirical log-truncated estimating score -/

section EmpiricalScore

variable {Ω : Type*}

/-- The empirical log-truncated estimating score
$$r_n(\theta; \omega) = \frac{1}{n\alpha} \sum_{i = 1}^{n} \varphi(\alpha (X_i(\omega) - \theta))$$
defining a Catoni-type Z-estimator. -/
def logTruncatedEmpScore {n : ℕ} (φ : ℝ → ℝ) (α : ℝ) (X : Fin n → Ω → ℝ) (θ : ℝ) (ω : Ω) : ℝ :=
  (1 / ((n : ℝ) * α)) * ∑ i : Fin n, φ (α * (X i ω - θ))

/-- Definitional expansion of `Statistics.logTruncatedEmpScore`. -/
lemma logTruncatedEmpScore_def {n : ℕ} (φ : ℝ → ℝ) (α : ℝ) (X : Fin n → Ω → ℝ) (θ : ℝ) (ω : Ω) :
    logTruncatedEmpScore φ α X θ ω =
      (1 / ((n : ℝ) * α)) * ∑ i : Fin n, φ (α * (X i ω - θ)) := by
  rfl

/-- For $\alpha > 0$ and monotone $\varphi$, the empirical log-truncated score is antitone in
the location parameter $\theta$. -/
theorem logTruncatedEmpScore_antitone {n : ℕ} {φ : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hφ : Monotone φ) (X : Fin n → Ω → ℝ) (ω : Ω) :
    Antitone (fun θ ↦ logTruncatedEmpScore φ α X θ ω) := by
  intro θ₁ θ₂ hθ
  dsimp only
  rw [logTruncatedEmpScore_def, logTruncatedEmpScore_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hφ ?_) (by positivity)
  nlinarith

/-- For continuous $\varphi$, the empirical log-truncated score is continuous in $\theta$. -/
@[fun_prop]
theorem continuous_logTruncatedEmpScore {n : ℕ} {φ : ℝ → ℝ} (hφ : Continuous φ)
    (α : ℝ) (X : Fin n → Ω → ℝ) (ω : Ω) :
    Continuous (fun θ ↦ logTruncatedEmpScore φ α X θ ω) := by
  simp_rw [logTruncatedEmpScore_def]
  fun_prop

end EmpiricalScore

/-! ### Canonical quadratic witness, linear counterexample, and estimator witness -/

section Witnesses

/-- Catoni's quadratic profile $c(x) = x^2 / 2$ satisfies `HasWeakTriangleScaling` with
$f(t) = t^2$ and $c_2 = 2$. -/
theorem hasWeakTriangleScaling_sq_div_two :
    HasWeakTriangleScaling (fun x ↦ x ^ 2 / 2) (fun t ↦ t ^ 2) 2 := by
  rw [hasWeakTriangleScaling_iff]
  refine ⟨by norm_num, fun x y ↦ ?_, fun t x ↦ ?_, ?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (x - y)]
  · exact le_of_eq (by ring)
  · intro a ha b hb hab
    have ha0 : 0 < a := Set.mem_Ioi.mp ha
    have hb0 : 0 < b := Set.mem_Ioi.mp hb
    nlinarith
  · intro a ha b hb hab
    have ha0 : 0 < a := Set.mem_Ioi.mp ha
    have hb0 : 0 < b := Set.mem_Ioi.mp hb
    simpa [abs_of_pos ha0, abs_of_pos hb0, sq, mul_div_cancel_right₀ _ ha0.ne',
      mul_div_cancel_right₀ _ hb0.ne'] using hab
  · have hev : (fun t : ℝ ↦ t ^ 2 / |t|) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] (fun t : ℝ ↦ t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      rw [abs_of_pos ht0, sq, mul_div_cancel_right₀ _ ht0.ne']
    exact (tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt).congr' hev.symm

/-- The linear profile $c(x) = |x|$ with $f(t) = |t|$ fails `HasWeakTriangleScaling` for every
constant $c_2 \in \mathbb{R}$, because $f(t) / |t| = 1$ on $(0, \infty)$ is neither strictly
increasing nor vanishing as $t \to 0^+$. -/
theorem not_hasWeakTriangleScaling_abs :
    ∀ c₂ : ℝ, ¬ HasWeakTriangleScaling (fun x ↦ |x|) (fun t ↦ |t|) c₂ := by
  intro c₂ h
  have hmono := (hasWeakTriangleScaling_iff.mp h).2.2.2.2.1
  have hlt := hmono (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1))
    (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2)) (by norm_num : (1 : ℝ) < 2)
  norm_num at hlt

/-- Catoni's quadratic profile $c(x) = x^2 / 2$ yields a valid log-truncated score function via
`canonicalLogTruncatedScore`. -/
theorem isLogTruncatedScore_canonical_sq_div_two :
    IsLogTruncatedScore (fun x ↦ x ^ 2 / 2)
      (canonicalLogTruncatedScore (fun x ↦ x ^ 2 / 2)) := by
  refine isLogTruncatedScore_canonicalLogTruncatedScore ?_ (by norm_num) ?_ ?_
  · exact ((continuous_pow 2).div_const 2).continuousOn
  · intro a ha b hb hab
    have ha0 : 0 ≤ a := Set.mem_Ici.mp ha
    have hb0 : 0 ≤ b := Set.mem_Ici.mp hb
    nlinarith
  · intro x
    have hsq : √(1 + x ^ 2) ≤ 1 + x ^ 2 / 2 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (x ^ 2)]⟩
    have habs : |x| ^ 2 = x ^ 2 := sq_abs x
    linarith

/-- Non-constant witness for `IsSubWeibullEstimator`: a Rademacher perturbation
$\hat{\mu}(\omega) = \mu_P + \omega$ is a $(\infty, 1, e)$-$\mathrm{subW}(\theta)$ estimator of
$\mu_P$ at sample size $n = 1$ for every $\theta > 0$. -/
theorem isSubWeibullEstimator_rademacher_shift (μP : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    IsSubWeibullEstimator (fun ω : ℝ ↦ μP + ω) μP
      TauCeti.Probability.rademacherMeasure 1 θ ⊤ 1 (Real.exp 1) := by
  rw [isSubWeibullEstimator_iff]
  intro t ht _
  by_cases ht1 : t < 1
  · have hexp : 1 ≤ Real.exp 1 * Real.exp (-t) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    exact (by linarith : 1 - Real.exp 1 * Real.exp (-t) ≤ 0).trans measureReal_nonneg
  · push Not at ht1
    have hpow : 1 ≤ (t / ((1 : ℕ) : ℝ)) ^ (1 / θ) := by
      simpa using Real.one_le_rpow ht1 (by positivity : (0 : ℝ) ≤ 1 / θ)
    have hae : ∀ᵐ ω ∂TauCeti.Probability.rademacherMeasure,
        |(μP + ω) - μP| ≤ 1 * (t / ((1 : ℕ) : ℝ)) ^ (1 / θ) := by
      have hpm := TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (μ := TauCeti.Probability.rademacherMeasure) (ε := id) Measure.map_id
      filter_upwards [hpm] with ω hω
      simp only [id_eq] at hω
      rcases hω with h1 | hneg1
      · simpa [h1] using hpow
      · simpa [hneg1] using hpow
    have hprob : TauCeti.Probability.rademacherMeasure.real
        {ω | |(μP + ω) - μP| ≤ 1 * (t / ((1 : ℕ) : ℝ)) ^ (1 / θ)} = 1 := by
      rw [measureReal_def, measure_congr (ae_eq_univ.mpr hae), measure_univ, ENNReal.toReal_one]
    rw [hprob]
    have hpos : 0 ≤ Real.exp 1 * Real.exp (-t) := by positivity
    linarith

end Witnesses

end Statistics
