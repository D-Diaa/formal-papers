module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.Tilted

/-!
# Siegmund–Yakir Localization, Gaussian Overshoot Integrals, and Chi-Squared Saddlepoint Prefactors

This module provides reusable analytic and measure-theoretic infrastructure for change-of-measure
boundary-crossing approximations:

1. **Finite-index Siegmund–Yakir localization** (`PaperLib.ProbabilityTheory.localMaxLogLik`,
   `PaperLib.ProbabilityTheory.localMaxRatio`, `PaperLib.ProbabilityTheory.localSumRatio`,
   `PaperLib.ProbabilityTheory.measureReal_localMaxLogLik_ge_eq_sum_integral`,
   `PaperLib.ProbabilityTheory.measureReal_localMaxLogLik_gt_eq_sum_integral`,
   `PaperLib.ProbabilityTheory.measureReal_localMax_ge_eq_sum_integral_of_affine`,
   `PaperLib.ProbabilityTheory.measureReal_localMax_gt_eq_sum_integral_of_affine`):
   exact change-of-measure identities decomposing the crossing probability of a finite maximum
   of log-likelihood ratios into a sum of localized expectations under exponentially tilted
   measures, plus a concrete Gaussian witness on `Fin 2 → ℝ`.
2. **Gaussian overshoot integrals and shifted-mean integrals**
   (`PaperLib.ProbabilityTheory.setIntegral_Ici_exp_neg_gaussianReal`,
   `PaperLib.ProbabilityTheory.setIntegral_Ici_exp_neg_gaussianReal_zero`,
   `PaperLib.ProbabilityTheory.tendsto_mul_setIntegral_Ici_exp_neg_gaussianReal_zero`,
   `PaperLib.ProbabilityTheory.integral_inv_mul_gaussianPDFReal_affine`):
   exact evaluation of $\int_0^\infty e^{-x}\,\mathrm{d}\mathcal{N}(m, \sigma^2)(x)$ in terms of
   `ProbabilityTheory.gaussianQ` and `ProbabilityTheory.millsRatio`, the large-variance limit
   $\sigma \int_0^\infty e^{-x}\,\mathrm{d}\mathcal{N}(0, \sigma^2)(x) \to (2\pi)^{-1/2}$, and
   the affine-argument Gaussian density integral
   $\int_{\mathbb{R}} \sigma^{-1} \phi((ax - c) / \sigma)\,\mathrm{d}x = a^{-1}$.
3. **Chi-squared saddlepoint prefactor and Stirling asymptotics**
   (`PaperLib.ProbabilityTheory.chisq_saddlepoint_prefactor_eq`,
   `PaperLib.ProbabilityTheory.tendsto_gamma_div_stirling_atTop`,
   `PaperLib.ProbabilityTheory.tendsto_gamma_nat_div_stirling_atTop`,
   `PaperLib.ProbabilityTheory.tendsto_gamma_half_nat_div_stirling_atTop`,
   `PaperLib.ProbabilityTheory.chisq_prefactor_one_eq_two_mul_gaussianPDFReal`):
   exact algebraic equivalence between the tilted exponential-family prefactor and the
   Stirling-approximated chi-squared prefactor, Stirling ratio convergence for `Real.Gamma` along
   real arguments as well as integer and half-integer sequences, and the exact $N = 1$ reduction
   to the two-sided standard Gaussian density.

## Main declarations

- `PaperLib.ProbabilityTheory.localMaxLogLik`, `PaperLib.ProbabilityTheory.localMaxLogLik_def`,
  `PaperLib.ProbabilityTheory.localMaxRatio`, `PaperLib.ProbabilityTheory.localMaxRatio_def`,
  `PaperLib.ProbabilityTheory.localSumRatio`, `PaperLib.ProbabilityTheory.localSumRatio_def`.
- `PaperLib.ProbabilityTheory.localMaxRatio_eq_exp_sub`,
  `PaperLib.ProbabilityTheory.log_localMaxRatio_eq_sub`,
  `PaperLib.ProbabilityTheory.one_le_localMaxRatio`,
  `PaperLib.ProbabilityTheory.localMaxRatio_pos`, `PaperLib.ProbabilityTheory.localSumRatio_pos`,
  `PaperLib.ProbabilityTheory.localMaxRatio_le_localSumRatio`,
  `PaperLib.ProbabilityTheory.localMaxRatio_div_localSumRatio_pos`,
  `PaperLib.ProbabilityTheory.localMaxRatio_div_localSumRatio_le_one`,
  `PaperLib.ProbabilityTheory.localMaxLogLik_ge_iff`,
  `PaperLib.ProbabilityTheory.localMaxLogLik_gt_iff`,
  `PaperLib.ProbabilityTheory.sum_exp_div_sum_exp_eq_one`,
  `PaperLib.ProbabilityTheory.inv_sum_exp_eq_exp_neg_mul_ratio`.
- `PaperLib.ProbabilityTheory.measureReal_localMaxLogLik_ge_eq_sum_integral`,
  `PaperLib.ProbabilityTheory.measureReal_localMaxLogLik_gt_eq_sum_integral`,
  `PaperLib.ProbabilityTheory.measureReal_localMax_ge_eq_sum_integral_of_affine`,
  `PaperLib.ProbabilityTheory.measureReal_localMax_gt_eq_sum_integral_of_affine`,
  `PaperLib.ProbabilityTheory.measureReal_localMaxLogLik_ge_eq_sum_integral_finTwo_gaussian`.
- `PaperLib.ProbabilityTheory.setIntegral_Ici_exp_neg_gaussianReal`,
  `PaperLib.ProbabilityTheory.setIntegral_Ici_exp_neg_gaussianReal_zero`,
  `PaperLib.ProbabilityTheory.tendsto_mul_setIntegral_Ici_exp_neg_gaussianReal_zero`,
  `PaperLib.ProbabilityTheory.integral_inv_mul_gaussianPDFReal_affine`.
- `PaperLib.ProbabilityTheory.chisq_saddlepoint_prefactor_eq`,
  `PaperLib.ProbabilityTheory.tendsto_gamma_div_stirling_atTop`,
  `PaperLib.ProbabilityTheory.tendsto_gamma_nat_div_stirling_atTop`,
  `PaperLib.ProbabilityTheory.tendsto_gamma_half_nat_div_stirling_atTop`,
  `PaperLib.ProbabilityTheory.chisq_prefactor_one_eq_two_mul_gaussianPDFReal`.

## References

- D. Siegmund and B. Yakir, *Tail Probabilities for the Null Distribution of Scanning Statistics*,
  Bernoulli (2000), DOI: 10.2307/3318574.
- D. Siegmund, *Sequential Analysis: Tests and Confidence Intervals*, Springer (1985),
  ISBN: 978-0-387-96134-7.
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press (1998),
  DOI: 10.1017/cbo9780511802256, ISBN: 978-0-521-78450-4.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Finite-index Siegmund–Yakir localization -/

section LocalSum

variable {ι Ω : Type*} [Fintype ι]

/-- Local sum of likelihood ratios
$S_t(\omega) = \sum_{s \in \iota} \exp(l_s(\omega) - l_t(\omega))$ centered at index $t \in \iota$.
-/
def localSumRatio (l : ι → Ω → ℝ) (t : ι) (ω : Ω) : ℝ :=
  ∑ s : ι, Real.exp (l s ω - l t ω)

/-- Unfolding identity for `PaperLib.ProbabilityTheory.localSumRatio`. -/
theorem localSumRatio_def (l : ι → Ω → ℝ) (t : ι) (ω : Ω) :
    localSumRatio l t ω = ∑ s : ι, Real.exp (l s ω - l t ω) := by
  rw [localSumRatio]

/-- Relation between `localSumRatio` and the unnormalized exponential sum:
$\sum_s \exp(l_s(\omega)) = \exp(l_t(\omega))\,S_t(\omega)$. -/
theorem sum_exp_eq_exp_mul_localSumRatio (l : ι → Ω → ℝ) (t : ι) (ω : Ω) :
    ∑ s : ι, Real.exp (l s ω) = Real.exp (l t ω) * localSumRatio l t ω := by
  rw [localSumRatio_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Real.exp_add, add_sub_cancel]

/-- Measurability of `localSumRatio l t` when each $l_s$ is measurable. -/
theorem measurable_localSumRatio [MeasurableSpace Ω] {l : ι → Ω → ℝ}
    (hl : ∀ s, Measurable (l s)) (t : ι) :
    Measurable (localSumRatio l t) := by
  have h : localSumRatio l t = fun ω ↦ ∑ s : ι, Real.exp (l s ω - l t ω) :=
    funext (localSumRatio_def l t)
  rw [h]
  exact Finset.measurable_sum Finset.univ fun s _ ↦ ((hl s).sub (hl t)).exp

end LocalSum

section LocalRatios

variable {ι Ω : Type*} [Fintype ι] [Nonempty ι]

/-- Pointwise finite maximum $\max_{s \in \iota} l_s(\omega)$ of a finite family of real-valued
log-likelihood functions. -/
def localMaxLogLik (l : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun s ↦ l s ω)

/-- Unfolding identity for `PaperLib.ProbabilityTheory.localMaxLogLik`. -/
theorem localMaxLogLik_def (l : ι → Ω → ℝ) (ω : Ω) :
    localMaxLogLik l ω = Finset.univ.sup' Finset.univ_nonempty (fun s ↦ l s ω) := by
  rw [localMaxLogLik]

/-- Local maximum likelihood ratio
$M_t(\omega) = \max_{s \in \iota} \exp(l_s(\omega) - l_t(\omega))$ centered at index $t \in \iota$.
-/
def localMaxRatio (l : ι → Ω → ℝ) (t : ι) (ω : Ω) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun s ↦ Real.exp (l s ω - l t ω))

/-- Unfolding identity for `PaperLib.ProbabilityTheory.localMaxRatio`. -/
theorem localMaxRatio_def (l : ι → Ω → ℝ) (t : ι) (ω : Ω) :
    localMaxRatio l t ω =
      Finset.univ.sup' Finset.univ_nonempty (fun s ↦ Real.exp (l s ω - l t ω)) := by
  rw [localMaxRatio]

/-- Each entry $l_s(\omega)$ is bounded above by `localMaxLogLik l ω`. -/
theorem le_localMaxLogLik (l : ι → Ω → ℝ) (s : ι) (ω : Ω) :
    l s ω ≤ localMaxLogLik l ω :=
  Finset.le_sup' (f := fun u ↦ l u ω) (Finset.mem_univ s)

/-- `localMaxRatio l t ω` is at least $1$, attained by the diagonal term $s = t$. -/
theorem one_le_localMaxRatio (l : ι → Ω → ℝ) (t : ι) (ω : Ω) :
    1 ≤ localMaxRatio l t ω := by
  have h := Finset.le_sup' (f := fun s ↦ Real.exp (l s ω - l t ω)) (Finset.mem_univ t)
  simpa only [sub_self, Real.exp_zero, ← localMaxRatio_def] using h

/-- `localMaxRatio l t ω` is strictly positive. -/
theorem localMaxRatio_pos (l : ι → Ω → ℝ) (t : ι) (ω : Ω) :
    0 < localMaxRatio l t ω :=
  lt_of_lt_of_le zero_lt_one (one_le_localMaxRatio l t ω)

/-- `localMaxRatio l t ω` is nonnegative. -/
theorem localMaxRatio_nonneg (l : ι → Ω → ℝ) (t : ι) (ω : Ω) :
    0 ≤ localMaxRatio l t ω :=
  (localMaxRatio_pos l t ω).le

/-- `localMaxRatio l t ω` is nonzero. -/
theorem localMaxRatio_ne_zero (l : ι → Ω → ℝ) (t : ι) (ω : Ω) :
    localMaxRatio l t ω ≠ 0 :=
  (localMaxRatio_pos l t ω).ne'

/-- `localMaxRatio l t ω` is bounded above by `localSumRatio l t ω`. -/
theorem localMaxRatio_le_localSumRatio (l : ι → Ω → ℝ) (t : ι) (ω : Ω) :
    localMaxRatio l t ω ≤ localSumRatio l t ω := by
  rw [localMaxRatio_def, localSumRatio_def, Finset.sup'_le_iff]
  intro s _
  exact Finset.single_le_sum (f := fun u ↦ Real.exp (l u ω - l t ω))
    (fun u _ ↦ (Real.exp_pos _).le) (Finset.mem_univ s)

/-- `localSumRatio l t ω` is at least $1$. -/
theorem one_le_localSumRatio (l : ι → Ω → ℝ) (t : ι) (ω : Ω) :
    1 ≤ localSumRatio l t ω :=
  (one_le_localMaxRatio l t ω).trans (localMaxRatio_le_localSumRatio l t ω)

/-- `localSumRatio l t ω` is strictly positive. -/
theorem localSumRatio_pos (l : ι → Ω → ℝ) (t : ι) (ω : Ω) :
    0 < localSumRatio l t ω :=
  lt_of_lt_of_le zero_lt_one (one_le_localSumRatio l t ω)

/-- `localSumRatio l t ω` is nonnegative. -/
theorem localSumRatio_nonneg (l : ι → Ω → ℝ) (t : ι) (ω : Ω) :
    0 ≤ localSumRatio l t ω :=
  (localSumRatio_pos l t ω).le

/-- `localSumRatio l t ω` is nonzero. -/
theorem localSumRatio_ne_zero (l : ι → Ω → ℝ) (t : ι) (ω : Ω) :
    localSumRatio l t ω ≠ 0 :=
  (localSumRatio_pos l t ω).ne'

/-- The localization weight $M_t(\omega) / S_t(\omega)$ is strictly positive. -/
theorem localMaxRatio_div_localSumRatio_pos (l : ι → Ω → ℝ) (t : ι) (ω : Ω) :
    0 < localMaxRatio l t ω / localSumRatio l t ω :=
  div_pos (localMaxRatio_pos l t ω) (localSumRatio_pos l t ω)

/-- The localization weight $M_t(\omega) / S_t(\omega)$ is at most $1$. -/
theorem localMaxRatio_div_localSumRatio_le_one (l : ι → Ω → ℝ) (t : ι) (ω : Ω) :
    localMaxRatio l t ω / localSumRatio l t ω ≤ 1 :=
  (div_le_one (localSumRatio_pos l t ω)).mpr (localMaxRatio_le_localSumRatio l t ω)

/-- Exponential representation $M_t(\omega) = \exp(\max_s l_s(\omega) - l_t(\omega))$. -/
@[simp, grind =]
theorem localMaxRatio_eq_exp_sub (l : ι → Ω → ℝ) (t : ι) (ω : Ω) :
    localMaxRatio l t ω = Real.exp (localMaxLogLik l ω - l t ω) := by
  rw [localMaxRatio_def, localMaxLogLik_def]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro s _
    exact Real.exp_le_exp.mpr (sub_le_sub_right
      (Finset.le_sup' (f := fun u ↦ l u ω) (Finset.mem_univ s)) _)
  · obtain ⟨s₀, _, hs₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun u ↦ l u ω)
    rw [hs₀]
    exact Finset.le_sup' (f := fun s ↦ Real.exp (l s ω - l t ω)) (Finset.mem_univ s₀)

/-- Logarithmic representation $\log M_t(\omega) = \max_s l_s(\omega) - l_t(\omega)$. -/
theorem log_localMaxRatio_eq_sub (l : ι → Ω → ℝ) (t : ι) (ω : Ω) :
    Real.log (localMaxRatio l t ω) = localMaxLogLik l ω - l t ω := by
  rw [localMaxRatio_eq_exp_sub, Real.log_exp]

/-- Shifted maximum identity: $l_t(\omega) + \log M_t(\omega) = \max_s l_s(\omega)$. -/
theorem add_log_localMaxRatio (l : ι → Ω → ℝ) (t : ι) (ω : Ω) :
    l t ω + Real.log (localMaxRatio l t ω) = localMaxLogLik l ω := by
  rw [log_localMaxRatio_eq_sub, add_sub_cancel]

/-- Weak threshold equivalence: $c \le \max_s l_s(\omega)$ holds if and only if
$0 \le (l_t(\omega) - c) + \log M_t(\omega)$. -/
theorem localMaxLogLik_ge_iff (l : ι → Ω → ℝ) (t : ι) (c : ℝ) (ω : Ω) :
    c ≤ localMaxLogLik l ω ↔ 0 ≤ (l t ω - c) + Real.log (localMaxRatio l t ω) := by
  rw [log_localMaxRatio_eq_sub]
  constructor <;> intro h <;> linarith

/-- Strict threshold equivalence: $c < \max_s l_s(\omega)$ holds if and only if
$0 < (l_t(\omega) - c) + \log M_t(\omega)$. -/
theorem localMaxLogLik_gt_iff (l : ι → Ω → ℝ) (t : ι) (c : ℝ) (ω : Ω) :
    c < localMaxLogLik l ω ↔ 0 < (l t ω - c) + Real.log (localMaxRatio l t ω) := by
  rw [log_localMaxRatio_eq_sub]
  constructor <;> intro h <;> linarith

/-- The exponential weights $\exp(l_t(\omega)) / \sum_s \exp(l_s(\omega))$ form a partition of
unity over $t \in \iota$. -/
theorem sum_exp_div_sum_exp_eq_one (l : ι → Ω → ℝ) (ω : Ω) :
    ∑ t : ι, Real.exp (l t ω) / (∑ s : ι, Real.exp (l s ω)) = 1 := by
  have hpos : 0 < ∑ s : ι, Real.exp (l s ω) :=
    Finset.sum_pos (fun s _ ↦ Real.exp_pos _) Finset.univ_nonempty
  rw [← Finset.sum_div, div_self hpos.ne']

/-- Exact Siegmund–Yakir pointwise factorization:
$\left(\sum_s \exp(l_s(\omega))\right)^{-1} =
  e^{-c} \frac{M_t(\omega)}{S_t(\omega)} \exp(-((l_t(\omega) - c) + \log M_t(\omega)))$. -/
theorem inv_sum_exp_eq_exp_neg_mul_ratio (l : ι → Ω → ℝ) (t : ι) (c : ℝ) (ω : Ω) :
    (∑ s : ι, Real.exp (l s ω))⁻¹ =
      Real.exp (-c) * ((localMaxRatio l t ω / localSumRatio l t ω) *
        Real.exp (-((l t ω - c) + Real.log (localMaxRatio l t ω)))) := by
  rw [sum_exp_eq_exp_mul_localSumRatio l t ω, localMaxRatio_eq_exp_sub, Real.log_exp]
  rw [mul_inv, div_eq_mul_inv]
  have hexp :
      Real.exp (-c) * (Real.exp (localMaxLogLik l ω - l t ω) *
        Real.exp (-((l t ω - c) + (localMaxLogLik l ω - l t ω)))) =
      (Real.exp (l t ω))⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_neg]
    congr 1
    ring
  calc
    (Real.exp (l t ω))⁻¹ * (localSumRatio l t ω)⁻¹
        = Real.exp (-c) * (Real.exp (localMaxLogLik l ω - l t ω) *
            Real.exp (-((l t ω - c) + (localMaxLogLik l ω - l t ω)))) *
            (localSumRatio l t ω)⁻¹ := by rw [hexp]
    _ = Real.exp (-c) * (Real.exp (localMaxLogLik l ω - l t ω) * (localSumRatio l t ω)⁻¹ *
          Real.exp (-((l t ω - c) + (localMaxLogLik l ω - l t ω)))) := by ring

/-- Measurability of `localMaxLogLik l` when each $l_s$ is measurable. -/
theorem measurable_localMaxLogLik [MeasurableSpace Ω] {l : ι → Ω → ℝ}
    (hl : ∀ s, Measurable (l s)) :
    Measurable (localMaxLogLik l) := by
  have h : localMaxLogLik l = Finset.univ.sup' Finset.univ_nonempty l := by
    ext ω
    rw [localMaxLogLik_def, Finset.sup'_apply]
  rw [h]
  exact Finset.measurable_sup' Finset.univ_nonempty fun s _ ↦ hl s

/-- Measurability of `localMaxRatio l t` when each $l_s$ is measurable. -/
theorem measurable_localMaxRatio [MeasurableSpace Ω] {l : ι → Ω → ℝ}
    (hl : ∀ s, Measurable (l s)) (t : ι) :
    Measurable (localMaxRatio l t) := by
  have h : localMaxRatio l t = fun ω ↦ Real.exp (localMaxLogLik l ω - l t ω) :=
    funext (localMaxRatio_eq_exp_sub l t)
  rw [h]
  exact ((measurable_localMaxLogLik hl).sub (hl t)).exp

/-- **General-event Siegmund–Yakir change-of-measure localization identity**: for any measurable
event $A \subseteq \Omega$, finite base measure $P_0$, and measurable log-likelihood family $l$,
$P_0(A) = e^{-c} \sum_t \int_A (M_t / S_t) e^{-((l_t - c) + \log M_t)}\,\mathrm{d}P_t$,
where $P_t = e^{l_t} \cdot P_0$. -/
theorem measureReal_eq_sum_integral_withDensity [MeasurableSpace Ω]
    (P₀ : Measure Ω) [IsFiniteMeasure P₀]
    {l : ι → Ω → ℝ} (hl : ∀ s, Measurable (l s))
    (c : ℝ) {A : Set Ω} (hA : MeasurableSet A) :
    P₀.real A =
      Real.exp (-c) * ∑ t : ι,
        ∫ ω in A,
          (localMaxRatio l t ω / localSumRatio l t ω) *
            Real.exp (-((l t ω - c) + Real.log (localMaxRatio l t ω)))
          ∂(P₀.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (l t ω)))) := by
  have hsum_pos (ω : Ω) : 0 < ∑ s : ι, Real.exp (l s ω) :=
    Finset.sum_pos (fun s _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hsum_meas : Measurable (fun ω ↦ ∑ s : ι, Real.exp (l s ω)) :=
    Finset.measurable_sum Finset.univ fun s _ ↦ (hl s).exp
  have hterm_int (t : ι) :
      IntegrableOn (fun ω ↦ Real.exp (l t ω) / ∑ s : ι, Real.exp (l s ω)) A P₀ := by
    refine Integrable.mono' (integrableOn_const (hs := measure_lt_top P₀ A |>.ne) (C := (1 : ℝ)))
      (((hl t).exp.div hsum_meas).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    have hnn : 0 ≤ Real.exp (l t ω) / ∑ s : ι, Real.exp (l s ω) :=
      div_nonneg (Real.exp_pos _).le (hsum_pos ω).le
    rw [Real.norm_of_nonneg hnn]
    exact (div_le_one (hsum_pos ω)).mpr
      (Finset.single_le_sum (f := fun s ↦ Real.exp (l s ω))
        (fun s _ ↦ (Real.exp_pos _).le) (Finset.mem_univ t))
  have hstep1 : P₀.real A =
      ∑ t : ι, ∫ ω in A, (Real.exp (l t ω) / ∑ s : ι, Real.exp (l s ω)) ∂P₀ := by
    rw [← integral_finsetSum Finset.univ (fun t _ ↦ hterm_int t)]
    have h1 : (fun ω ↦ ∑ t : ι, Real.exp (l t ω) / ∑ s : ι, Real.exp (l s ω)) = fun _ ↦ (1 : ℝ) :=
      funext (sum_exp_div_sum_exp_eq_one l)
    rw [h1, setIntegral_const, smul_eq_mul, mul_one]
  rw [hstep1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hdens_meas : Measurable (fun ω ↦ ENNReal.ofReal (Real.exp (l t ω))) :=
    (hl t).exp.ennreal_ofReal
  have hdens_lt_top : ∀ᵐ ω ∂(P₀.restrict A), ENNReal.ofReal (Real.exp (l t ω)) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hdens_meas hdens_lt_top _ hA,
    ← integral_const_mul]
  refine setIntegral_congr_fun hA fun ω _ ↦ ?_
  rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, div_eq_mul_inv,
    inv_sum_exp_eq_exp_neg_mul_ratio l t c ω]
  ring

/-- **Exact finite-index Siegmund–Yakir localization identity (weak threshold `≥ c`)**:
for a finite measure $P_0$, measurable log-likelihoods $l_s$, and tilted measures
$P_t = e^{l_t} \cdot P_0$,
$$P_0\bigl(\max_s l_s \ge c\bigr) = e^{-c} \sum_{t \in \iota} \int_{\{0 \le (l_t - c) + \log M_t\}}
  \frac{M_t}{S_t} e^{-((l_t - c) + \log M_t)}\,\mathrm{d}P_t.$$ -/
theorem measureReal_localMaxLogLik_ge_eq_sum_integral [MeasurableSpace Ω]
    (P₀ : Measure Ω) [IsFiniteMeasure P₀]
    {l : ι → Ω → ℝ} (hl : ∀ s, Measurable (l s)) (c : ℝ) :
    P₀.real {ω | c ≤ localMaxLogLik l ω} =
      Real.exp (-c) * ∑ t : ι,
        ∫ ω in {ω | 0 ≤ (l t ω - c) + Real.log (localMaxRatio l t ω)},
          (localMaxRatio l t ω / localSumRatio l t ω) *
            Real.exp (-((l t ω - c) + Real.log (localMaxRatio l t ω)))
          ∂(P₀.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (l t ω)))) := by
  have hA : MeasurableSet {ω | c ≤ localMaxLogLik l ω} :=
    measurableSet_le measurable_const (measurable_localMaxLogLik hl)
  rw [measureReal_eq_sum_integral_withDensity P₀ hl c hA]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hset : {ω | c ≤ localMaxLogLik l ω} =
      {ω | 0 ≤ (l t ω - c) + Real.log (localMaxRatio l t ω)} := by
    ext ω
    exact localMaxLogLik_ge_iff l t c ω
  rw [hset]

/-- **Exact finite-index Siegmund–Yakir localization identity (strict threshold `> c`)**:
for a finite measure $P_0$, measurable log-likelihoods $l_s$, and tilted measures
$P_t = e^{l_t} \cdot P_0$,
$$P_0\bigl(\max_s l_s > c\bigr) = e^{-c} \sum_{t \in \iota} \int_{\{0 < (l_t - c) + \log M_t\}}
  \frac{M_t}{S_t} e^{-((l_t - c) + \log M_t)}\,\mathrm{d}P_t.$$ -/
theorem measureReal_localMaxLogLik_gt_eq_sum_integral [MeasurableSpace Ω]
    (P₀ : Measure Ω) [IsFiniteMeasure P₀]
    {l : ι → Ω → ℝ} (hl : ∀ s, Measurable (l s)) (c : ℝ) :
    P₀.real {ω | c < localMaxLogLik l ω} =
      Real.exp (-c) * ∑ t : ι,
        ∫ ω in {ω | 0 < (l t ω - c) + Real.log (localMaxRatio l t ω)},
          (localMaxRatio l t ω / localSumRatio l t ω) *
            Real.exp (-((l t ω - c) + Real.log (localMaxRatio l t ω)))
          ∂(P₀.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (l t ω)))) := by
  have hA : MeasurableSet {ω | c < localMaxLogLik l ω} :=
    measurableSet_lt measurable_const (measurable_localMaxLogLik hl)
  rw [measureReal_eq_sum_integral_withDensity P₀ hl c hA]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hset : {ω | c < localMaxLogLik l ω} =
      {ω | 0 < (l t ω - c) + Real.log (localMaxRatio l t ω)} := by
    ext ω
    exact localMaxLogLik_gt_iff l t c ω
  rw [hset]

/-- **Affine exponential-family localization identity (weak threshold `≥ b`)**: for a finite family
of measurable statistics $Z_s$, tilt parameter $\theta > 0$, cumulant offset $\psi \in \mathbb{R}$,
and log-likelihood $l_s(\omega) = \theta Z_s(\omega) - \psi$,
$$P_0\bigl(\max_s Z_s \ge b\bigr) = e^{-(\theta b - \psi)} \sum_{t \in \iota}
  \int_{\{0 \le \theta (Z_t - b) + \log M_t\}}
    \frac{M_t}{S_t} e^{-(\theta (Z_t - b) + \log M_t)}\,\mathrm{d}P_t.$$ -/
theorem measureReal_localMax_ge_eq_sum_integral_of_affine [MeasurableSpace Ω]
    (P₀ : Measure Ω) [IsFiniteMeasure P₀]
    {Z : ι → Ω → ℝ} (hZ : ∀ s, Measurable (Z s))
    {θ : ℝ} (hθ : 0 < θ) (ψ b : ℝ) :
    let l : ι → Ω → ℝ := fun s ω ↦ θ * Z s ω - ψ
    P₀.real {ω | b ≤ localMaxLogLik Z ω} =
      Real.exp (-(θ * b - ψ)) * ∑ t : ι,
        ∫ ω in {ω | 0 ≤ θ * (Z t ω - b) + Real.log (localMaxRatio l t ω)},
          (localMaxRatio l t ω / localSumRatio l t ω) *
            Real.exp (-(θ * (Z t ω - b) + Real.log (localMaxRatio l t ω)))
          ∂(P₀.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (l t ω)))) := by
  intro l
  have hl : ∀ s, Measurable (l s) := fun s ↦ ((hZ s).const_mul θ).sub measurable_const
  have hmax : ∀ ω, localMaxLogLik l ω = θ * localMaxLogLik Z ω - ψ := fun ω ↦ by
    rw [localMaxLogLik_def, localMaxLogLik_def]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro s _
      exact sub_le_sub_right
        (mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun u ↦ Z u ω) (Finset.mem_univ s))
          hθ.le) ψ
    · obtain ⟨s₀, _, hs₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun u ↦ Z u ω)
      rw [hs₀]
      exact Finset.le_sup' (f := fun s ↦ θ * Z s ω - ψ) (Finset.mem_univ s₀)
  have hevent : {ω | b ≤ localMaxLogLik Z ω} = {ω | θ * b - ψ ≤ localMaxLogLik l ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hmax ω, sub_le_sub_iff_right]
    exact (mul_le_mul_iff_right₀ hθ).symm
  rw [hevent, measureReal_localMaxLogLik_ge_eq_sum_integral P₀ hl (θ * b - ψ)]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hsub (ω : Ω) : l t ω - (θ * b - ψ) = θ * (Z t ω - b) := by
    dsimp only [l]
    ring
  simp_rw [hsub]

/-- **Affine exponential-family localization identity (strict threshold `> b`)**: for a finite
family of measurable statistics $Z_s$, tilt parameter $\theta > 0$, cumulant offset
$\psi \in \mathbb{R}$, and log-likelihood $l_s(\omega) = \theta Z_s(\omega) - \psi$,
$$P_0\bigl(\max_s Z_s > b\bigr) = e^{-(\theta b - \psi)} \sum_{t \in \iota}
  \int_{\{0 < \theta (Z_t - b) + \log M_t\}}
    \frac{M_t}{S_t} e^{-(\theta (Z_t - b) + \log M_t)}\,\mathrm{d}P_t.$$ -/
theorem measureReal_localMax_gt_eq_sum_integral_of_affine [MeasurableSpace Ω]
    (P₀ : Measure Ω) [IsFiniteMeasure P₀]
    {Z : ι → Ω → ℝ} (hZ : ∀ s, Measurable (Z s))
    {θ : ℝ} (hθ : 0 < θ) (ψ b : ℝ) :
    let l : ι → Ω → ℝ := fun s ω ↦ θ * Z s ω - ψ
    P₀.real {ω | b < localMaxLogLik Z ω} =
      Real.exp (-(θ * b - ψ)) * ∑ t : ι,
        ∫ ω in {ω | 0 < θ * (Z t ω - b) + Real.log (localMaxRatio l t ω)},
          (localMaxRatio l t ω / localSumRatio l t ω) *
            Real.exp (-(θ * (Z t ω - b) + Real.log (localMaxRatio l t ω)))
          ∂(P₀.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (l t ω)))) := by
  intro l
  have hl : ∀ s, Measurable (l s) := fun s ↦ ((hZ s).const_mul θ).sub measurable_const
  have hmax : ∀ ω, localMaxLogLik l ω = θ * localMaxLogLik Z ω - ψ := fun ω ↦ by
    rw [localMaxLogLik_def, localMaxLogLik_def]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro s _
      exact sub_le_sub_right
        (mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun u ↦ Z u ω) (Finset.mem_univ s))
          hθ.le) ψ
    · obtain ⟨s₀, _, hs₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun u ↦ Z u ω)
      rw [hs₀]
      exact Finset.le_sup' (f := fun s ↦ θ * Z s ω - ψ) (Finset.mem_univ s₀)
  have hevent : {ω | b < localMaxLogLik Z ω} = {ω | θ * b - ψ < localMaxLogLik l ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hmax ω, sub_lt_sub_iff_right]
    exact (mul_lt_mul_iff_right₀ hθ).symm
  rw [hevent, measureReal_localMaxLogLik_gt_eq_sum_integral P₀ hl (θ * b - ψ)]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hsub (ω : Ω) : l t ω - (θ * b - ψ) = θ * (Z t ω - b) := by
    dsimp only [l]
    ring
  simp_rw [hsub]

end LocalRatios

/-! ### Concrete Gaussian witness on `Fin 2 → ℝ` -/

section GaussianWitness

private lemma pi_gaussianReal_withDensity_coord_eq_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι) (b : ℝ) :
    let P₀ : Measure (ι → ℝ) := Measure.pi (fun _ : ι ↦ gaussianReal 0 1)
    P₀.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (b * x t - b ^ 2 / 2))) =
      Measure.pi (fun i : ι ↦ gaussianReal (if i = t then b else 0) 1) := by
  intro P₀
  let f : ι → ℝ → ℝ≥0∞ := fun i u ↦
    if i = t then ENNReal.ofReal (Real.exp (b * u - b ^ 2 / 2)) else 1
  have hf_meas : ∀ i, Measurable (f i) := by
    intro i
    by_cases hi : i = t
    · simp only [f, hi, ↓reduceIte]
      exact ((measurable_id.const_mul b).sub measurable_const).exp.ennreal_ofReal
    · simp only [f, hi, ↓reduceIte]
      exact measurable_const
  have hfac : ∀ i, (gaussianReal 0 1).withDensity (f i) =
      gaussianReal (if i = t then b else 0) 1 := by
    intro i
    by_cases hi : i = t
    · simp only [f, hi, ↓reduceIte]
      have hZ : ∫ u, Real.exp (b * u) ∂gaussianReal 0 1 = Real.exp (b ^ 2 / 2) := by
        simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := 1)) b
      have htilt := TauCeti.Probability.gaussianReal_tilted_mul 0 1 b
      simp only [zero_add, NNReal.coe_one, one_mul] at htilt
      rw [← htilt, Measure.tilted, hZ]
      refine withDensity_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      rw [Real.exp_sub]
    · simp only [f, hi, ↓reduceIte]
      exact withDensity_one
  have : ∀ i, SigmaFinite ((gaussianReal 0 1).withDensity (f i)) := fun i ↦ by
    rw [hfac i]
    infer_instance
  have hpi := TauCeti.pi_withDensity (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) hf_meas
  have hpi_eq : Measure.pi (fun i : ι ↦ (gaussianReal 0 1).withDensity (f i)) =
      Measure.pi (fun i : ι ↦ gaussianReal (if i = t then b else 0) 1) := by
    congr 1
    exact funext hfac
  rw [← hpi_eq, hpi]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [f]
  rw [Finset.prod_ite_eq' Finset.univ t]
  simp only [Finset.mem_univ, ↓reduceIte]

/-- **Concrete `Fin 2` Gaussian witness for the Siegmund–Yakir localization identity**:
for two independent standard normal coordinates $X_0, X_1 \sim \mathcal{N}(0, 1)$ and threshold
$b > 0$, tilting by $l_t(x) = b x_t - b^2 / 2$ yields product measures
$P_t = \mathcal{N}(b \mathbf{1}_{i=t}, 1)^{\otimes 2}$, and the localization identity holds
exactly with these Gaussian tilted measures. -/
theorem measureReal_localMaxLogLik_ge_eq_sum_integral_finTwo_gaussian
    {b : ℝ} (hb : 0 < b) :
    let P₀ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1)
    let l : Fin 2 → (Fin 2 → ℝ) → ℝ := fun t x ↦ b * x t - b ^ 2 / 2
    P₀.real {x | b ≤ localMaxLogLik (fun t (y : Fin 2 → ℝ) ↦ y t) x} =
      Real.exp (-b ^ 2 / 2) * ∑ t : Fin 2,
        ∫ x in {x | 0 ≤ b * (x t - b) + Real.log (localMaxRatio l t x)},
          (localMaxRatio l t x / localSumRatio l t x) *
            Real.exp (-(b * (x t - b) + Real.log (localMaxRatio l t x)))
          ∂(Measure.pi (fun i : Fin 2 ↦ gaussianReal (if i = t then b else 0) 1)) := by
  intro P₀ l
  have hZ : ∀ t : Fin 2, Measurable (fun x : Fin 2 → ℝ ↦ x t) := fun t ↦ measurable_pi_apply t
  have h := measureReal_localMax_ge_eq_sum_integral_of_affine (ι := Fin 2)
    P₀ hZ hb (b ^ 2 / 2) b
  dsimp only at h
  have hconst : -(b * b - b ^ 2 / 2) = -b ^ 2 / 2 := by ring
  rw [hconst] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [pi_gaussianReal_withDensity_coord_eq_pi t b]

end GaussianWitness

/-! ### 2. Exact Gaussian overshoot integral and shifted-mean Gaussian integral -/

section GaussianOvershoot

/-- **Exact Gaussian overshoot integral**: for any mean $m \in \mathbb{R}$ and standard deviation
$\sigma > 0$,
$$\int_0^\infty e^{-x}\,\mathrm{d}\mathcal{N}(m, \sigma^2)(x) =
  e^{\sigma^2 / 2 - m} Q\left(\sigma - \frac{m}{\sigma}\right),$$
where $Q$ is `ProbabilityTheory.gaussianQ`. -/
theorem setIntegral_Ici_exp_neg_gaussianReal (m : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x in Set.Ici (0 : ℝ), Real.exp (-x) ∂(gaussianReal m ⟨σ ^ 2, sq_nonneg σ⟩) =
      Real.exp (σ ^ 2 / 2 - m) * gaussianQ (σ - m / σ) := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have : (v : ℝ) = 0 := congrArg NNReal.toReal h
    exact (sq_pos_of_pos hσ).ne' this
  have hneg : (fun x : ℝ ↦ Real.exp (-x)) = fun x : ℝ ↦ Real.exp ((-1 : ℝ) * x) := by
    ext x
    rw [neg_one_mul]
  rw [hneg, TauCeti.Probability.setIntegral_exp_mul_gaussianReal m v (-1) (Set.Ici (0 : ℝ))]
  have hexp : m * (-1) + (v : ℝ) * (-1) ^ 2 / 2 = σ ^ 2 / 2 - m := by
    change m * (-1) + σ ^ 2 * (-1) ^ 2 / 2 = σ ^ 2 / 2 - m
    ring
  rw [hexp]
  congr 1
  have hIci : (gaussianReal (m + (v : ℝ) * (-1)) v).real (Set.Ici (0 : ℝ)) =
      (gaussianReal (m + (v : ℝ) * (-1)) v).real (Set.Ioi (0 : ℝ)) := by
    have : NullSingletonClass (gaussianReal (m + (v : ℝ) * (-1)) v) :=
      nullSingletonClass_gaussianReal hv
    rw [measureReal_def, measureReal_def]
    congr 1
    exact measure_congr (MeasureTheory.Ioi_ae_eq_Ici.symm)
  rw [hIci, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf _ hv 0,
    gaussianQ_eq_cdf_neg]
  congr 1
  have hsqrt : Real.sqrt (v : ℝ) = σ := Real.sqrt_sq hσ.le
  rw [hsqrt]
  change (m + σ ^ 2 * (-1) - 0) / σ = -(σ - m / σ)
  field_simp [hσ.ne']
  ring

/-- **Zero-mean Gaussian overshoot integral in terms of Mills' ratio**: for every $\sigma > 0$,
$$\int_0^\infty e^{-x}\,\mathrm{d}\mathcal{N}(0, \sigma^2)(x) =
  \frac{1}{\sqrt{2\pi}} R(\sigma),$$
where $R$ is `ProbabilityTheory.millsRatio`. -/
theorem setIntegral_Ici_exp_neg_gaussianReal_zero {σ : ℝ} (hσ : 0 < σ) :
    ∫ x in Set.Ici (0 : ℝ), Real.exp (-x) ∂(gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) =
      (1 / Real.sqrt (2 * Real.pi)) * millsRatio σ := by
  rw [setIntegral_Ici_exp_neg_gaussianReal 0 hσ, sub_zero, zero_div, sub_zero,
    gaussianQ_eq_millsRatio_mul_gaussianPDFReal, TauCeti.Probability.gaussianPDFReal_zero_one]
  have hexp : Real.exp (σ ^ 2 / 2) * Real.exp (-(σ ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [one_div]
  linear_combination (Real.sqrt (2 * Real.pi))⁻¹ * millsRatio σ * hexp

/-- **Large-variance Gaussian overshoot limit**:
$$\lim_{\sigma \to \infty} \sigma \int_0^\infty e^{-x}\,\mathrm{d}\mathcal{N}(0, \sigma^2)(x) =
  \frac{1}{\sqrt{2\pi}}.$$ -/
theorem tendsto_mul_setIntegral_Ici_exp_neg_gaussianReal_zero :
    Tendsto
      (fun σ : ℝ ↦
        σ * ∫ x in Set.Ici (0 : ℝ), Real.exp (-x) ∂(gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩))
      atTop (𝓝 (1 / Real.sqrt (2 * Real.pi))) := by
  have hlim : Tendsto (fun σ : ℝ ↦ (1 / Real.sqrt (2 * Real.pi)) * (σ * millsRatio σ))
      atTop (𝓝 ((1 / Real.sqrt (2 * Real.pi)) * 1)) :=
    tendsto_const_nhds.mul tendsto_mul_millsRatio_atTop
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
  rw [setIntegral_Ici_exp_neg_gaussianReal_zero hσ]
  ring

/-- **Shifted-mean affine Gaussian density integral**: for $a > 0$, $\sigma > 0$, and
$c \in \mathbb{R}$,
$$\int_{\mathbb{R}} \frac{1}{\sigma} \phi\!\left(\frac{ax - c}{\sigma}\right)\,\mathrm{d}x =
  \frac{1}{a}.$$ -/
theorem integral_inv_mul_gaussianPDFReal_affine {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (c : ℝ) :
    ∫ x : ℝ, (1 / σ) * gaussianPDFReal 0 1 ((a * x - c) / σ) = 1 / a := by
  have hcomp :
      (fun x : ℝ ↦ gaussianPDFReal 0 1 ((a * x - c) / σ)) =
        fun x : ℝ ↦ gaussianPDFReal 0 1 ((a / σ) * x + (-(c / σ))) := by
    ext x
    congr 1
    ring
  rw [integral_const_mul, hcomp,
    Measure.integral_comp_mul_left (g := fun y ↦ gaussianPDFReal 0 1 (y + (-(c / σ)))) (a / σ),
    integral_add_right_eq_self (gaussianPDFReal 0 1) (-(c / σ)),
    integral_gaussianPDFReal_eq_one 0 one_ne_zero, smul_eq_mul, mul_one,
    abs_of_pos (inv_pos.mpr (div_pos ha hσ)), one_div, one_div, inv_div]
  field_simp [ha.ne', hσ.ne']

end GaussianOvershoot

/-! ### 3. Chi-squared saddlepoint prefactor and Stirling asymptotics -/

section ChiSquaredSaddlepoint

/-- **Exact chi-squared saddlepoint prefactor identity**: for $N > 0$, $b > 0$ with $N < b^2$, and
$\theta = (1 - N / b^2) / 2$,
$$e^{-N(\theta / (1 - 2\theta) + \frac{1}{2}\log(1 - 2\theta))}
  \frac{1}{\sqrt{2\pi}} \frac{1 - 2\theta}{\sqrt{2N}\,\theta}
  = \frac{1}{\sqrt{2\pi / (N / 2)} (N / (2e))^{N / 2}}
    \frac{(b^2 / 2)^{N / 2 - 1} e^{-b^2 / 2}}{1 - N / b^2}.$$ -/
theorem chisq_saddlepoint_prefactor_eq {N b : ℝ} (hN : 0 < N) (hb : 0 < b) (hNb : N < b ^ 2) :
    let θ : ℝ := (1 - N / b ^ 2) / 2
    Real.exp (-N * (θ / (1 - 2 * θ) + Real.log (1 - 2 * θ) / 2)) *
        (1 / Real.sqrt (2 * Real.pi)) * ((1 - 2 * θ) / (Real.sqrt (2 * N) * θ)) =
      (1 / (Real.sqrt (2 * Real.pi / (N / 2)) * (N / (2 * Real.exp 1)) ^ (N / 2))) *
        ((b ^ 2 / 2) ^ (N / 2 - 1) * Real.exp (-b ^ 2 / 2) / (1 - N / b ^ 2)) := by
  intro θ
  have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
  have h12θ : 1 - 2 * θ = N / b ^ 2 := by
    dsimp only [θ]
    ring
  have hgap_pos : 0 < 1 - N / b ^ 2 := sub_pos.mpr ((div_lt_one hb2).mpr hNb)
  have hθ_pos : 0 < θ := half_pos hgap_pos
  have hθ_div : θ / (1 - 2 * θ) = (b ^ 2 - N) / (2 * N) := by
    rw [h12θ]
    dsimp only [θ]
    field_simp [hN.ne', hb2.ne']
  have hN2_pos : 0 < N / 2 := half_pos hN
  have hb22_pos : 0 < b ^ 2 / 2 := half_pos hb2
  have hexp_lhs :
      Real.exp (-N * (θ / (1 - 2 * θ) + Real.log (1 - 2 * θ) / 2)) =
        Real.exp (-b ^ 2 / 2) * Real.exp (N / 2) * (b ^ 2 / N) ^ (N / 2) := by
    have hsplit :
        -N * (θ / (1 - 2 * θ) + Real.log (1 - 2 * θ) / 2) =
          -b ^ 2 / 2 + N / 2 + (N / 2) * Real.log (b ^ 2 / N) := by
      rw [hθ_div, h12θ, Real.log_div hN.ne' hb2.ne', Real.log_div hb2.ne' hN.ne']
      field_simp [hN.ne']
      ring
    rw [hsplit, Real.exp_add, Real.exp_add,
      show (N / 2) * Real.log (b ^ 2 / N) = Real.log (b ^ 2 / N) * (N / 2) by ring,
      ← Real.rpow_def_of_pos (div_pos hb2 hN)]
  have hrpow_rhs :
      (N / (2 * Real.exp 1)) ^ (N / 2) = (N / 2) ^ (N / 2) * (Real.exp (N / 2))⁻¹ := by
    rw [show N / (2 * Real.exp 1) = (N / 2) / Real.exp 1 by ring,
      Real.div_rpow hN2_pos.le (Real.exp_pos 1).le,
      ← Real.exp_mul, one_mul, div_eq_mul_inv]
  have hrpow_b :
      (b ^ 2 / 2) ^ (N / 2 - 1) = (b ^ 2 / 2) ^ (N / 2) * (b ^ 2 / 2)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hb22_pos, Real.rpow_neg hb22_pos.le, Real.rpow_one]
  have hrpow_ratio :
      (b ^ 2 / N) ^ (N / 2) = (b ^ 2 / 2) ^ (N / 2) / (N / 2) ^ (N / 2) := by
    rw [← Real.div_rpow hb22_pos.le hN2_pos.le]
    congr 1
    field_simp [hN.ne']
  have hsqrt_ident :
      Real.sqrt (2 * Real.pi) * Real.sqrt (2 * N) =
        N * Real.sqrt (2 * Real.pi / (N / 2)) := by
    have h1 : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * N) =
        Real.sqrt (2 * Real.pi * (2 * N)) :=
      (Real.sqrt_mul (by positivity) (2 * N)).symm
    have h2 : N * Real.sqrt (2 * Real.pi / (N / 2)) =
        Real.sqrt (N ^ 2 * (2 * Real.pi / (N / 2))) := by
      rw [Real.sqrt_mul (sq_nonneg N), Real.sqrt_sq hN.le]
    rw [h1, h2]
    congr 1
    field_simp [hN.ne']
  rw [hexp_lhs, hrpow_rhs, hrpow_b, hrpow_ratio, h12θ]
  have h_eq :
      (Real.exp (-b ^ 2 / 2) * Real.exp (N / 2) * ((b ^ 2 / 2) ^ (N / 2) / (N / 2) ^ (N / 2))) *
        (1 / Real.sqrt (2 * Real.pi)) * (N / b ^ 2 / (Real.sqrt (2 * N) * θ)) =
      (Real.exp (-b ^ 2 / 2) * Real.exp (N / 2) * (b ^ 2 / 2) ^ (N / 2) * N) /
        ((N / 2) ^ (N / 2) * (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * N)) * b ^ 2 * θ) := by
    have hne1 : (N / 2) ^ (N / 2) ≠ 0 := (Real.rpow_pos_of_pos hN2_pos _).ne'
    have hne2 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hne3 : Real.sqrt (2 * N) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hb2.ne', hθ_pos.ne', hne1, hne2, hne3]
  rw [h_eq, hsqrt_ident]
  dsimp only [θ]
  have hne1 : (N / 2) ^ (N / 2) ≠ 0 := (Real.rpow_pos_of_pos hN2_pos _).ne'
  have hne2 : Real.sqrt (2 * Real.pi / (N / 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hne3 : Real.exp (N / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hne4 : b ^ 2 / 2 ≠ 0 := hb22_pos.ne'
  field_simp [hN.ne', hb2.ne', hgap_pos.ne', hne1, hne2, hne3, hne4]

/-- **Quantitative real Stirling logarithm bound for `Real.Gamma`**: for every real $z > 0$,
$$|\log \Gamma(z) - \log(\sqrt{2\pi / z}\,(z / e)^z)| \le \frac{2}{z}.$$ -/
theorem abs_log_gamma_div_stirling_le {z : ℝ} (hz : 0 < z) :
    |Real.log (Real.Gamma z / (Real.sqrt (2 * Real.pi / z) * (z / Real.exp 1) ^ z))| ≤
      2 / z := by
  have harg : |((z : ℂ)).arg| ≤ Real.pi - Real.pi / 2 := by
    rw [Complex.arg_ofReal_of_nonneg hz.le, abs_zero]
    linarith [Real.pi_pos]
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (half_pos Real.pi_pos)
    (half_lt_self Real.pi_pos) harg (Complex.ofReal_ne_zero.mpr hz.ne')
  have hnorm_z : ‖(z : ℂ)‖ = z := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz]
  have hnorm_G : ‖Complex.Gamma (z : ℂ)‖ = Real.Gamma z := by
    rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.Gamma_pos_of_pos hz)]
  rw [hnorm_G, hnorm_z, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
  have hlog :
      Real.log (Real.Gamma z / (Real.sqrt (2 * Real.pi / z) * (z / Real.exp 1) ^ z)) =
        Real.log (Real.Gamma z) - ((z - 1 / 2) * Real.log z - z + Real.log (2 * Real.pi) / 2) := by
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi / z) := Real.sqrt_pos.mpr (by positivity)
    have hpow_pos : 0 < (z / Real.exp 1) ^ z := Real.rpow_pos_of_pos (by positivity) z
    rw [Real.log_div (Real.Gamma_pos_of_pos hz).ne' (mul_ne_zero hsqrt_pos.ne' hpow_pos.ne'),
      Real.log_mul hsqrt_pos.ne' hpow_pos.ne',
      Real.log_sqrt (by positivity), Real.log_div (by positivity) hz.ne',
      Real.log_rpow (by positivity), Real.log_div hz.ne' (Real.exp_pos 1).ne', Real.log_exp]
    ring
  rw [hlog]
  exact hst

/-- **Stirling ratio limit for `Real.Gamma` along real $z \to +\infty$**:
$$\lim_{z \to +\infty} \frac{\Gamma(z)}{\sqrt{2\pi / z}\,(z / e)^z} = 1.$$ -/
theorem tendsto_gamma_div_stirling_atTop :
    Tendsto
      (fun z : ℝ ↦ Real.Gamma z / (Real.sqrt (2 * Real.pi / z) * (z / Real.exp 1) ^ z))
      atTop (𝓝 1) := by
  have h2div : Tendsto (fun z : ℝ ↦ 2 / z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlow : Tendsto (fun z : ℝ ↦ Real.exp (-(2 / z))) atTop (𝓝 1) := by
    have hneg : Tendsto (fun z : ℝ ↦ -(2 / z)) atTop (𝓝 0) := by
      simpa only [neg_zero] using h2div.neg
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp hneg
  have hhigh : Tendsto (fun z : ℝ ↦ Real.exp (2 / z)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp h2div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    have hpos : 0 < Real.Gamma z / (Real.sqrt (2 * Real.pi / z) * (z / Real.exp 1) ^ z) :=
      div_pos (Real.Gamma_pos_of_pos hz)
        (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.rpow_pos_of_pos (by positivity) z))
    have habs := abs_le.mp (abs_log_gamma_div_stirling_le hz)
    simpa only [Real.exp_log hpos] using Real.exp_le_exp.mpr habs.1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    have hpos : 0 < Real.Gamma z / (Real.sqrt (2 * Real.pi / z) * (z / Real.exp 1) ^ z) :=
      div_pos (Real.Gamma_pos_of_pos hz)
        (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.rpow_pos_of_pos (by positivity) z))
    have habs := abs_le.mp (abs_log_gamma_div_stirling_le hz)
    simpa only [Real.exp_log hpos] using Real.exp_le_exp.mpr habs.2

/-- **Stirling ratio limit for `Real.Gamma` along integer arguments $k \to \infty$**:
$$\lim_{k \to \infty} \frac{\Gamma(k)}{\sqrt{2\pi / k}\,(k / e)^k} = 1.$$ -/
theorem tendsto_gamma_nat_div_stirling_atTop :
    Tendsto
      (fun k : ℕ ↦
        Real.Gamma (k : ℝ) /
          (Real.sqrt (2 * Real.pi / (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ (k : ℝ)))
      atTop (𝓝 1) :=
  tendsto_gamma_div_stirling_atTop.comp tendsto_natCast_atTop_atTop

/-- **Stirling ratio limit for `Real.Gamma` along half-integer arguments $N / 2 \to \infty$**:
$$\lim_{N \to \infty} \frac{\Gamma(N / 2)}{\sqrt{2\pi / (N / 2)}\,(N / (2e))^{N / 2}} = 1.$$ -/
theorem tendsto_gamma_half_nat_div_stirling_atTop :
    Tendsto
      (fun N : ℕ ↦
        Real.Gamma ((N : ℝ) / 2) /
          (Real.sqrt (2 * Real.pi / ((N : ℝ) / 2)) *
            ((N : ℝ) / (2 * Real.exp 1)) ^ ((N : ℝ) / 2)))
      atTop (𝓝 1) := by
  have hhalf : Tendsto (fun N : ℕ ↦ (N : ℝ) / 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const two_pos
  have h := tendsto_gamma_div_stirling_atTop.comp hhalf
  refine h.congr fun N ↦ ?_
  dsimp only [Function.comp_def]
  rw [show ((N : ℝ) / 2) / Real.exp 1 = (N : ℝ) / (2 * Real.exp 1) by ring]

/-- **Exact $N = 1$ reduction of the multivariate chi-squared prefactor**: for every $b > 0$,
$$2 \frac{(b^2 / 2)^{1/2}}{\Gamma(1/2)} e^{-b^2 / 2} = 2 b\,\phi(b),$$
matching the two-sided one-dimensional Gaussian prefactor. -/
theorem chisq_prefactor_one_eq_two_mul_gaussianPDFReal {b : ℝ} (hb : 0 < b) :
    2 * ((b ^ 2 / 2) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2 : ℝ)) * Real.exp (-b ^ 2 / 2) =
      2 * b * gaussianPDFReal 0 1 b := by
  rw [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg b),
    Real.sqrt_sq hb.le, TauCeti.Probability.gaussianPDFReal_zero_one,
    Real.sqrt_mul zero_le_two, show -(b ^ 2 / 2) = -b ^ 2 / 2 by ring]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hs2, hspi]

end ChiSquaredSaddlepoint

end PaperLib.ProbabilityTheory
