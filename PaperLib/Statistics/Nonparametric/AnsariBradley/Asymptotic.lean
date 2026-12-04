/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Nonparametric.AnsariBradley.Basic
public import PaperLib.Statistics.Nonparametric.LinearRank.HajekCLT

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Null Asymptotic Normality, Uniform CDF Convergence, and Level Calibration of Ansari–Bradley

Asymptotic distribution theory and Type I error calibration of the Ansari–Bradley two-sample
nonparametric dispersion test on $\mathbb{R}^{m_k + n_k}$ as $m_k \to \infty$ and $n_k \to \infty$,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Continuum tent profile moments and asymptotic variance scaling**: piecewise linear expansions
   of `ProbabilityTheory.ansariBradleyProfile` around $1 / 2$, exact unit-interval moments
   $\bar{\varphi}_{\mathrm{AB}} = 1 / 4$ and $\sigma_{\varphi_{\mathrm{AB}}}^2 = 1 / 48$, and
   parity-independent asymptotic scaling of `ProbabilityTheory.ansariBradleyMean` and
   `ProbabilityTheory.ansariBradleyVar`.
2. **Null asymptotic standard normality and Pólya uniform CDF convergence**: distributional
   convergence of `ProbabilityTheory.ansariBradleyZStat` to `gaussianReal 0 1` under uniform tuple
   ranks (and row-wise i.i.d. atomless marginals), uniform convergence of sublevel probabilities to
   `cdf (gaussianReal 0 1)`, and pointwise lower-tail, upper-tail, and two-sided tail limits.
3. **Standard normal quantile rejection regions and asymptotic level calibration**: exact
   equivalence of lower-tail, upper-tail, and two-sided normal $p$-value rejection at nominal level
   $\alpha \in (0, 1)$ with `(gaussianReal 0 1).quantile` critical thresholds, and convergence of
   null rejection probabilities to $\alpha$ as $m_k, n_k \to \infty$.

## Main results

All declarations live in `namespace ProbabilityTheory`:

- **Tent profile moments and variance scaling**:
  `ansariBradleyProfile_of_le_half`, `ansariBradleyProfile_of_half_le`,
  `scoreProfileMean_ansariBradleyProfile`, `scoreProfileVar_ansariBradleyProfile`,
  `scoreProfileVar_ansariBradleyProfile_pos`, `tendsto_ansariBradleyMean_div`,
  `tendsto_ansariBradleyVar_div`.
- **Null asymptotic normality and uniform CDF convergence**:
  `tendstoInDistribution_ansariBradleyZStat_unitCubeMeasure`,
  `tendstoInDistribution_ansariBradleyZStat_of_hasLaw_uniformMeasure`,
  `tendstoInDistribution_ansariBradleyZStat_of_iIndepFun_noAtoms`,
  `tendsto_sSup_abs_measureReal_ansariBradleyZStat_le_sub_cdf`,
  `tendsto_sSup_abs_measureReal_ansariBradleyZStat_le_sub_cdf_of_iIndepFun_noAtoms`,
  `tendsto_measureReal_ansariBradleyZStat_le`,
  `tendsto_measureReal_le_ansariBradleyZStat`,
  `tendsto_measureReal_le_abs_ansariBradleyZStat`.
- **Quantile rejection regions and asymptotic level calibration**:
  `ansariBradleyLeftPValue_le_iff`, `ansariBradleyRightPValue_le_iff`,
  `ansariBradleyTwoSidedPValue_le_iff`,
  `tendsto_measureReal_ansariBradleyLeftPValue_le`,
  `tendsto_measureReal_ansariBradleyLeftPValue_le_of_iIndepFun_noAtoms`,
  `tendsto_measureReal_ansariBradleyRightPValue_le`,
  `tendsto_measureReal_ansariBradleyRightPValue_le_of_iIndepFun_noAtoms`,
  `tendsto_measureReal_ansariBradleyTwoSidedPValue_le`,
  `tendsto_measureReal_ansariBradleyTwoSidedPValue_le_of_iIndepFun_noAtoms`.

## References

- A. R. Ansari and R. A. Bradley, *Rank-Sum Tests for Dispersions*, The Annals of Mathematical
  Statistics **31** (1960), no. 4, 1174–1189, `doi:10.1214/aoms/1177705688`.
- J. Hájek, *Asymptotic Normality of Simple Linear Rank Statistics Under Alternatives*, The Annals
  of Mathematical Statistics **39** (1968), no. 2, 325–346, `doi:10.1214/aoms/1177698394`.
- J. Hájek, Z. Šidák, and P. K. Sen, *Theory of Rank Tests*, 2nd ed., Academic Press / Elsevier,
  1999, `ISBN 0-12-642350-4`, `doi:10.1016/b978-0-12-642350-1.x5017-6`.
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998,
  `doi:10.1017/cbo9780511802256`.
-/

public section

namespace ProbabilityTheory

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Continuum tent profile moments and asymptotic variance scaling -/

section TentProfileMoments

/-- On $(-\infty, 1 / 2]$, the Ansari–Bradley tent profile satisfies $\varphi_{\mathrm{AB}}(u) =
u$. -/
theorem ansariBradleyProfile_of_le_half {u : ℝ} (hu : u ≤ 1 / 2) : ansariBradleyProfile u = u := by
  rw [ansariBradleyProfile_def, min_eq_left (by linarith)]

/-- On $[1 / 2, \infty)$, the Ansari–Bradley tent profile satisfies $\varphi_{\mathrm{AB}}(u) = 1 -
u$. -/
theorem ansariBradleyProfile_of_half_le {u : ℝ} (hu : 1 / 2 ≤ u) :
    ansariBradleyProfile u = 1 - u := by
  rw [ansariBradleyProfile_def, min_eq_right (by linarith)]

private lemma integral_Icc_zero_one_comp_ansariBradleyProfile {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ u in Set.Icc (0 : ℝ) 1, g (ansariBradleyProfile u)) =
      2 * ∫ u in (0 : ℝ)..(1 / 2), g u := by
  have hcomp : Continuous fun u : ℝ ↦ g (ansariBradleyProfile u) :=
    hg.comp lipschitzWith_ansariBradleyProfile.continuous
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcomp.intervalIntegrable (0 : ℝ) (1 / 2))
      (hcomp.intervalIntegrable (1 / 2 : ℝ) 1)]
  have hleft : (∫ u in (0 : ℝ)..(1 / 2), g (ansariBradleyProfile u)) =
      ∫ u in (0 : ℝ)..(1 / 2), g u :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hu
      rw [ansariBradleyProfile_of_le_half hu.2]
  have hright : (∫ u in (1 / 2 : ℝ)..1, g (ansariBradleyProfile u)) =
      ∫ u in (0 : ℝ)..(1 / 2), g u := by
    calc
      (∫ u in (1 / 2 : ℝ)..1, g (ansariBradleyProfile u))
          = ∫ u in (1 / 2 : ℝ)..1, g (1 - u) :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hu
          rw [ansariBradleyProfile_of_half_le hu.1]
      _ = ∫ u in (1 - 1 : ℝ)..(1 - 1 / 2), g u :=
        intervalIntegral.integral_comp_sub_left g 1
      _ = ∫ u in (0 : ℝ)..(1 / 2), g u := by norm_num
  rw [hleft, hright, two_mul]

/-- The continuum score mean of the Ansari–Bradley tent profile
$\varphi_{\mathrm{AB}}(u) = \min(u, 1 - u)$ over $[0, 1]$ is $1 / 4$. -/
@[simp, grind =] theorem scoreProfileMean_ansariBradleyProfile :
    scoreProfileMean ansariBradleyProfile = 1 / 4 := by
  rw [scoreProfileMean_def,
    integral_Icc_zero_one_comp_ansariBradleyProfile (g := fun x : ℝ ↦ x) continuous_id,
    integral_id]
  norm_num

/-- The continuum score variance of the Ansari–Bradley tent profile
$\varphi_{\mathrm{AB}}(u) = \min(u, 1 - u)$ over $[0, 1]$ is $1 / 48$. -/
@[simp, grind =] theorem scoreProfileVar_ansariBradleyProfile :
    scoreProfileVar ansariBradleyProfile = 1 / 48 := by
  rw [scoreProfileVar_def, scoreProfileMean_ansariBradleyProfile,
    integral_Icc_zero_one_comp_ansariBradleyProfile (g := fun x : ℝ ↦ (x - 1 / 4) ^ 2)
      ((continuous_id.sub continuous_const).pow 2),
    intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ 2) (1 / 4), integral_pow]
  norm_num

/-- Strict positivity $\sigma_{\varphi_{\mathrm{AB}}}^2 = 1 / 48 > 0$ of the Ansari–Bradley
continuum score variance. -/
theorem scoreProfileVar_ansariBradleyProfile_pos : 0 < scoreProfileVar ansariBradleyProfile := by
  rw [scoreProfileVar_ansariBradleyProfile]; norm_num

/-- Parity-independent asymptotic scaling of `ProbabilityTheory.ansariBradleyMean`: as
$m_k \to \infty$ and $n_k \to \infty$,
$\mu_{\mathrm{AB}}(m_k, n_k) / (m_k (m_k + n_k)) \to 1 / 4$. -/
theorem tendsto_ansariBradleyMean_div {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hn : Tendsto n atTop atTop) :
    Tendsto (fun k ↦ ansariBradleyMean (m k) (n k) / ((m k : ℝ) * ((m k + n k : ℕ) : ℝ)))
      atTop (𝓝 (1 / 4)) := by
  have hN_top : Tendsto (fun k ↦ m k + n k) atTop atTop :=
    tendsto_atTop.mpr fun B ↦ (hm.eventually_ge_atTop B).mono fun k hk ↦
      hk.trans (Nat.le_add_right _ _)
  have hmean := (tendsto_scoreMean_scoreProfileMean lipschitzWith_ansariBradleyProfile
    (fun _ hN r ↦ abs_ansariBradleyScore_div_sub_profile_le hN r)).comp hN_top
  rw [scoreProfileMean_ansariBradleyProfile] at hmean
  refine hmean.congr' ?_
  filter_upwards [hm.eventually_ge_atTop 1, hn.eventually_ge_atTop 1] with k hmk _
  have hm0 : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0 : (((m k + n k : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [Function.comp]
  rw [ansariBradleyMean_def, linearRankMean_def, ← Finset.sum_div]; field_simp [hm0, hN0]

/-- Parity-independent asymptotic scaling of `ProbabilityTheory.ansariBradleyVar`: as
$m_k \to \infty$ and $n_k \to \infty$,
$\sigma_{\mathrm{AB}}^2(m_k, n_k) / (m_k n_k (m_k + n_k) / 48) \to 1$. -/
theorem tendsto_ansariBradleyVar_div {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hn : Tendsto n atTop atTop) :
    Tendsto (fun k ↦ ansariBradleyVar (m k) (n k) /
      ((m k : ℝ) * (n k : ℝ) * ((m k + n k : ℕ) : ℝ) / 48)) atTop (𝓝 1) := by
  have hvar := tendsto_linearRankVar_div_scoreProfileVar lipschitzWith_ansariBradleyProfile
    scoreProfileVar_ansariBradleyProfile_pos
    (fun _ hN r ↦ abs_ansariBradleyScore_div_sub_profile_le hN r) hm hn
  rw [scoreProfileVar_ansariBradleyProfile] at hvar
  refine hvar.congr' ?_
  filter_upwards [hm.eventually_ge_atTop 1, hn.eventually_ge_atTop 1] with k hmk hnk
  have hm0 : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0 : (((m k + n k : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hscale : (fun r : Fin (m k + n k) ↦
      (ansariBradleyScore (m k + n k) r : ℝ) / ((m k + n k : ℕ) : ℝ)) =
      fun r : Fin (m k + n k) ↦
        (((m k + n k : ℕ) : ℝ))⁻¹ * (ansariBradleyScore (m k + n k) r : ℝ) := by ext r; ring
  rw [hscale, linearRankVar_score_const_mul, ← ansariBradleyVar_def]; field_simp [hm0, hn0, hN0]

end TentProfileMoments

/-! ### 2. Null asymptotic standard normality and Pólya uniform CDF convergence -/

section NullAsymptoticNormality

/-- Standard normal distributional convergence of `ProbabilityTheory.ansariBradleyZStat` on
`unitCubeMeasure (Fin (m k + n k))` as $m_k, n_k \to \infty$. -/
theorem tendstoInDistribution_ansariBradleyZStat_unitCubeMeasure
    {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun k (u : Fin (m k + n k) → ℝ) ↦ ansariBradleyZStat (m k) (n k) u)
      atTop W (fun k ↦ unitCubeMeasure (Fin (m k + n k))) P' := by
  simp_rw [ansariBradleyZStat_def]
  exact tendstoInDistribution_linearRankZStat_unitCubeMeasure lipschitzWith_ansariBradleyProfile
    scoreProfileVar_ansariBradleyProfile_pos
    (fun _ hN r ↦ abs_ansariBradleyScore_div_sub_profile_le hN r) hm hn hW

/-- **Null Asymptotic Standard Normality of the Ansari–Bradley Test** (uniform permutation rank
form): as $m_k \to \infty$ and $n_k \to \infty$, for any sequence of probability spaces
`(Ω k, P k)` and random vectors $Z^{(k)} : \Omega_k \to \mathbb{R}^{m_k + n_k}$ whose tuple
ranks follow `Equiv.Perm.uniformMeasure (Fin (m k + n k))`, `ansariBradleyZStat (m k) (n k)`
converges in distribution to $\mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_ansariBradleyZStat_of_hasLaw_uniformMeasure
    {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : (k : ℕ) → Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {Z : (k : ℕ) → Ω k → Fin (m k + n k) → ℝ}
    (hZ : ∀ k, HasLaw (fun ω ↦ tupleRank (Z k ω))
      (Equiv.Perm.uniformMeasure (Fin (m k + n k))) (P k))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun k ω ↦ ansariBradleyZStat (m k) (n k) (Z k ω)) atTop W P P' := by
  simp_rw [ansariBradleyZStat_def]
  exact tendstoInDistribution_linearRankZStat_of_hasLaw_uniformMeasure
    lipschitzWith_ansariBradleyProfile scoreProfileVar_ansariBradleyProfile_pos
    (fun _ hN r ↦ abs_ansariBradleyScore_div_sub_profile_le hN r) hm hn hZ hW

/-- **Null Asymptotic Standard Normality of the Ansari–Bradley Test** (i.i.d. atomless form):
when for each $k$, the pooled coordinates $X_0^{(k)}, \dots, X_{m_k + n_k - 1}^{(k)}$ are mutually
independent with a common atomless real law $\mu_k$, `ansariBradleyZStat (m k) (n k)` converges in
distribution to $\mathcal{N}(0, 1)$ as $m_k, n_k \to \infty$. -/
theorem tendstoInDistribution_ansariBradleyZStat_of_iIndepFun_noAtoms
    {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : (k : ℕ) → Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {μ : ℕ → Measure ℝ} [∀ k, NullSingletonClass (μ k)]
    {X : (k : ℕ) → Fin (m k + n k) → Ω k → ℝ}
    (h_indep : ∀ k, iIndepFun (X k) (P k)) (h_law : ∀ k i, HasLaw (X k i) (μ k) (P k))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun k ω ↦ ansariBradleyZStat (m k) (n k) (fun i ↦ X k i ω)) atTop W P P' :=
  tendstoInDistribution_ansariBradleyZStat_of_hasLaw_uniformMeasure hm hn
    (fun k ↦ hasLaw_tupleRank_of_iIndepFun_noAtoms (h_indep k) (h_law k)) hW

/-- **Uniform Pólya CDF Convergence for the Ansari–Bradley $Z$-Statistic** (uniform permutation rank
form): under uniform tuple ranks, as $m_k \to \infty$ and $n_k \to \infty$,
$\sup_{x \in \mathbb{R}} |\mathbb{P}_k(W_{m_k, n_k}^*(Z^{(k)}) \le x) - \Phi(x)| \to 0$. -/
theorem tendsto_sSup_abs_measureReal_ansariBradleyZStat_le_sub_cdf
    {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : (k : ℕ) → Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {Z : (k : ℕ) → Ω k → Fin (m k + n k) → ℝ}
    (hZ : ∀ k, HasLaw (fun ω ↦ tupleRank (Z k ω))
      (Equiv.Perm.uniformMeasure (Fin (m k + n k))) (P k)) :
    Tendsto
      (fun k ↦ sSup (Set.range fun x : ℝ ↦
        |(P k).real {ω | ansariBradleyZStat (m k) (n k) (Z k ω) ≤ x} -
          cdf (gaussianReal 0 1) x|))
      atTop (𝓝 0) := by
  simp_rw [ansariBradleyZStat_def]
  exact tendsto_sSup_abs_measureReal_linearRankZStat_le_sub_cdf
    lipschitzWith_ansariBradleyProfile scoreProfileVar_ansariBradleyProfile_pos
    (fun _ hN r ↦ abs_ansariBradleyScore_div_sub_profile_le hN r) hm hn hZ

/-- **Uniform Pólya CDF Convergence for the Ansari–Bradley $Z$-Statistic** (i.i.d. atomless form):
for row-wise mutually independent coordinates with common atomless laws $\mu_k$, as
$m_k, n_k \to \infty$,
$\sup_{x \in \mathbb{R}} |\mathbb{P}_k(W_{m_k, n_k}^*(X^{(k)}) \le x) - \Phi(x)| \to 0$. -/
theorem tendsto_sSup_abs_measureReal_ansariBradleyZStat_le_sub_cdf_of_iIndepFun_noAtoms
    {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : (k : ℕ) → Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {μ : ℕ → Measure ℝ} [∀ k, NullSingletonClass (μ k)]
    {X : (k : ℕ) → Fin (m k + n k) → Ω k → ℝ}
    (h_indep : ∀ k, iIndepFun (X k) (P k)) (h_law : ∀ k i, HasLaw (X k i) (μ k) (P k)) :
    Tendsto
      (fun k ↦ sSup (Set.range fun x : ℝ ↦
        |(P k).real {ω | ansariBradleyZStat (m k) (n k) (fun i ↦ X k i ω) ≤ x} -
          cdf (gaussianReal 0 1) x|))
      atTop (𝓝 0) :=
  tendsto_sSup_abs_measureReal_ansariBradleyZStat_le_sub_cdf hm hn
    fun k ↦ hasLaw_tupleRank_of_iIndepFun_noAtoms (h_indep k) (h_law k)

private lemma aemeasurable_ansariBradleyZStat_of_hasLaw_uniformMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (m n : ℕ) {Z : Ω → Fin (m + n) → ℝ}
    (hZ : HasLaw (fun ω ↦ tupleRank (Z ω)) (Equiv.Perm.uniformMeasure (Fin (m + n))) P) :
    AEMeasurable (fun ω ↦ ansariBradleyZStat m n (Z ω)) P :=
  (hasLaw_ansariBradleyZStat_of_hasLaw_uniformMeasure m n hZ).aemeasurable

/-- Pointwise lower-tail probability convergence: under uniform tuple ranks, for every $x \in
\mathbb{R}$, $\mathbb{P}_k(W_{m_k, n_k}^*(Z^{(k)}) \le x) \to \Phi(x)$ as $m_k, n_k \to \infty$. -/
theorem tendsto_measureReal_ansariBradleyZStat_le
    {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : (k : ℕ) → Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {Z : (k : ℕ) → Ω k → Fin (m k + n k) → ℝ}
    (hZ : ∀ k, HasLaw (fun ω ↦ tupleRank (Z k ω))
      (Equiv.Perm.uniformMeasure (Fin (m k + n k))) (P k))
    (x : ℝ) :
    Tendsto (fun k ↦ (P k).real {ω | ansariBradleyZStat (m k) (n k) (Z k ω) ≤ x})
      atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
  have hsup := tendsto_sSup_abs_measureReal_ansariBradleyZStat_le_sub_cdf hm hn hZ
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsup
  rw [Real.norm_eq_abs]
  have hbdd : BddAbove (Set.range fun y : ℝ ↦
      |(P k).real {ω | ansariBradleyZStat (m k) (n k) (Z k ω) ≤ y} -
        cdf (gaussianReal 0 1) y|) :=
    ⟨2, by
      rintro _ ⟨y, rfl⟩
      have h1 : |(P k).real {ω | ansariBradleyZStat (m k) (n k) (Z k ω) ≤ y}| ≤ 1 :=
        (abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one
      have h2 : |cdf (gaussianReal 0 1) y| ≤ 1 :=
        (abs_of_nonneg (cdf_nonneg _ _)).trans_le (cdf_le_one _ _)
      linarith [abs_sub ((P k).real {ω | ansariBradleyZStat (m k) (n k) (Z k ω) ≤ y})
        (cdf (gaussianReal 0 1) y)]⟩
  exact le_csSup hbdd ⟨x, rfl⟩

/-- Pointwise closed upper-tail probability convergence: under uniform tuple ranks, for every
$x \in \mathbb{R}$, $\mathbb{P}_k(x \le W_{m_k, n_k}^*(Z^{(k)})) \to 1 - \Phi(x)$ as
$m_k, n_k \to \infty$. -/
theorem tendsto_measureReal_le_ansariBradleyZStat
    {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : (k : ℕ) → Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {Z : (k : ℕ) → Ω k → Fin (m k + n k) → ℝ}
    (hZ : ∀ k, HasLaw (fun ω ↦ tupleRank (Z k ω))
      (Equiv.Perm.uniformMeasure (Fin (m k + n k))) (P k))
    (x : ℝ) :
    Tendsto (fun k ↦ (P k).real {ω | x ≤ ansariBradleyZStat (m k) (n k) (Z k ω)})
      atTop (𝓝 (1 - cdf (gaussianReal 0 1) x)) := by
  have hcompl (k : ℕ) (y : ℝ) :
      (P k).real {ω | y < ansariBradleyZStat (m k) (n k) (Z k ω)} =
        1 - (P k).real {ω | ansariBradleyZStat (m k) (n k) (Z k ω) ≤ y} := by
    have hae := aemeasurable_ansariBradleyZStat_of_hasLaw_uniformMeasure (m k) (n k) (hZ k)
    have hnull : NullMeasurableSet {ω | ansariBradleyZStat (m k) (n k) (Z k ω) ≤ y} (P k) :=
      nullMeasurableSet_le hae aemeasurable_const
    have hset : {ω | y < ansariBradleyZStat (m k) (n k) (Z k ω)} =
        {ω | ansariBradleyZStat (m k) (n k) (Z k ω) ≤ y}ᶜ := by
      ext ω; simp [not_le]
    rw [hset, measureReal_compl₀ hnull, probReal_univ]
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hlim1 : Tendsto
        (fun k ↦ 1 - (P k).real {ω | ansariBradleyZStat (m k) (n k) (Z k ω) ≤ x})
        atTop (𝓝 (1 - cdf (gaussianReal 0 1) x)) :=
      tendsto_const_nhds.sub (tendsto_measureReal_ansariBradleyZStat_le hm hn hZ x)
    filter_upwards [(tendsto_order.1 hlim1).1 a ha] with k hk
    refine hk.trans_le ?_
    rw [← hcompl k x]
    exact measureReal_mono fun _ (hω : x < _) ↦ hω.le
  · have hcont : Continuous fun y : ℝ ↦ 1 - cdf (gaussianReal 0 1) y :=
      continuous_const.sub (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.mem_nhds_iff.mp (hcont.continuousAt.eventually (gt_mem_nhds hb))
    let z : ℝ := x - δ / 2
    have hdist : dist z x < δ := by
      rw [Real.dist_eq, show z - x = -(δ / 2) by dsimp [z]; ring, abs_neg,
        abs_of_pos (half_pos hδ_pos)]
      exact half_lt_self hδ_pos
    have hzb : 1 - cdf (gaussianReal 0 1) z < b := hδ hdist
    have hlim2 : Tendsto
        (fun k ↦ 1 - (P k).real {ω | ansariBradleyZStat (m k) (n k) (Z k ω) ≤ z})
        atTop (𝓝 (1 - cdf (gaussianReal 0 1) z)) :=
      tendsto_const_nhds.sub (tendsto_measureReal_ansariBradleyZStat_le hm hn hZ z)
    filter_upwards [(tendsto_order.1 hlim2).2 b hzb] with k hk
    refine lt_of_le_of_lt ?_ hk
    rw [← hcompl k z]
    exact measureReal_mono fun _ (hω : x ≤ _) ↦ by dsimp [z]; linarith

/-- Pointwise two-sided critical-region probability convergence: under uniform tuple ranks, for
every threshold $c \ge 0$,
$\mathbb{P}_k(c \le |W_{m_k, n_k}^*(Z^{(k)})|) \to 2(1 - \Phi(c))$ as $m_k, n_k \to \infty$. -/
theorem tendsto_measureReal_le_abs_ansariBradleyZStat
    {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : (k : ℕ) → Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {Z : (k : ℕ) → Ω k → Fin (m k + n k) → ℝ}
    (hZ : ∀ k, HasLaw (fun ω ↦ tupleRank (Z k ω))
      (Equiv.Perm.uniformMeasure (Fin (m k + n k))) (P k))
    {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun k ↦ (P k).real {ω | c ≤ |ansariBradleyZStat (m k) (n k) (Z k ω)|})
      atTop (𝓝 (2 * (1 - cdf (gaussianReal 0 1) c))) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    norm_num
  · have hlim := (tendsto_measureReal_ansariBradleyZStat_le hm hn hZ (-c)).add
      (tendsto_measureReal_le_ansariBradleyZStat hm hn hZ c)
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg c, ← two_mul] at hlim
    refine hlim.congr fun k ↦ ?_
    have hae := aemeasurable_ansariBradleyZStat_of_hasLaw_uniformMeasure (m k) (n k) (hZ k)
    have hmeas₂ : NullMeasurableSet {ω | c ≤ ansariBradleyZStat (m k) (n k) (Z k ω)} (P k) :=
      nullMeasurableSet_le aemeasurable_const hae
    have hdisj : Disjoint {ω | ansariBradleyZStat (m k) (n k) (Z k ω) ≤ -c}
        {ω | c ≤ ansariBradleyZStat (m k) (n k) (Z k ω)} :=
      Set.disjoint_left.mpr fun _ (h1 : _ ≤ -c) (h2 : c ≤ _) ↦ by linarith
    have hunion : {ω | c ≤ |ansariBradleyZStat (m k) (n k) (Z k ω)|} =
        {ω | ansariBradleyZStat (m k) (n k) (Z k ω) ≤ -c} ∪
          {ω | c ≤ ansariBradleyZStat (m k) (n k) (Z k ω)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
      exact ⟨fun h ↦ h.elim Or.inr fun h' ↦ Or.inl (le_neg.mp h'),
        fun h ↦ h.elim (fun h' ↦ Or.inr (le_neg.mpr h')) Or.inl⟩
    rw [hunion, measureReal_union₀ hmeas₂ hdisj.aedisjoint (measure_ne_top _ _)
      (measure_ne_top _ _)]

end NullAsymptoticNormality

/-! ### 3. Standard normal quantile rejection regions and asymptotic level calibration -/

section LevelCalibration

private lemma cdf_quantile_gaussianReal_zero_one {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile t) = t :=
  Measure.cdf_quantile (gaussianReal 0 1)
    (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous ht.1 ht.2

private lemma quantile_gaussianReal_zero_one_one_sub_half_pos {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (gaussianReal 0 1).quantile (1 - α / 2) := by
  rw [Measure.lt_quantile_iff (gaussianReal 0 1) (by linarith [hα.2]) (by linarith [hα.1]),
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  linarith [hα.2]

/-- Lower-tail quantile rejection characterization: for $\alpha \in (0, 1)$,
$p_{m,n}^{-}(z) \le \alpha \iff W_{m,n}^*(z) \le \Phi^{-1}(\alpha)$. -/
theorem ansariBradleyLeftPValue_le_iff {m n : ℕ} {z : Fin (m + n) → ℝ} {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ansariBradleyLeftPValue m n z ≤ α ↔
      ansariBradleyZStat m n z ≤ (gaussianReal 0 1).quantile α := by
  have hq := cdf_quantile_gaussianReal_zero_one hα
  have hmono := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  rw [ansariBradleyLeftPValue_def]
  exact ⟨fun h ↦ hmono.le_iff_le.mp (h.trans_eq hq.symm),
    fun h ↦ (hmono.le_iff_le.mpr h).trans_eq hq⟩

/-- Upper-tail quantile rejection characterization: for $\alpha \in (0, 1)$,
$p_{m,n}^{+}(z) \le \alpha \iff \Phi^{-1}(1 - \alpha) \le W_{m,n}^*(z)$. -/
theorem ansariBradleyRightPValue_le_iff {m n : ℕ} {z : Fin (m + n) → ℝ} {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ansariBradleyRightPValue m n z ≤ α ↔
      (gaussianReal 0 1).quantile (1 - α) ≤ ansariBradleyZStat m n z := by
  rw [ansariBradleyRightPValue_def, sub_le_comm,
    Measure.quantile_le_iff (gaussianReal 0 1) (by linarith [hα.2]) (by linarith [hα.1])]

/-- Two-sided quantile rejection characterization: for $\alpha \in (0, 1)$,
$p_{m,n}^{\pm}(z) \le \alpha \iff \Phi^{-1}(1 - \alpha / 2) \le |W_{m,n}^*(z)|$. -/
theorem ansariBradleyTwoSidedPValue_le_iff {m n : ℕ} {z : Fin (m + n) → ℝ} {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ansariBradleyTwoSidedPValue m n z ≤ α ↔
      (gaussianReal 0 1).quantile (1 - α / 2) ≤ |ansariBradleyZStat m n z| := by
  rw [ansariBradleyTwoSidedPValue_def,
    Measure.quantile_le_iff (gaussianReal 0 1) (by linarith [hα.2]) (by linarith [hα.1])]
  constructor <;> intro h <;> linarith

/-- **Asymptotic Type I Error Calibration (Lower-Tail Test)**: for every nominal significance level
$\alpha \in (0, 1)$, under uniform tuple ranks,
$\mathbb{P}_k(p_{m_k, n_k}^{-}(Z^{(k)}) \le \alpha) \to \alpha$ as $m_k, n_k \to \infty$. -/
theorem tendsto_measureReal_ansariBradleyLeftPValue_le
    {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : (k : ℕ) → Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {Z : (k : ℕ) → Ω k → Fin (m k + n k) → ℝ}
    (hZ : ∀ k, HasLaw (fun ω ↦ tupleRank (Z k ω))
      (Equiv.Perm.uniformMeasure (Fin (m k + n k))) (P k))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun k ↦ (P k).real {ω | ansariBradleyLeftPValue (m k) (n k) (Z k ω) ≤ α})
      atTop (𝓝 α) := by
  have hlim := tendsto_measureReal_ansariBradleyZStat_le hm hn hZ
    ((gaussianReal 0 1).quantile α)
  rw [cdf_quantile_gaussianReal_zero_one hα] at hlim
  exact hlim.congr fun k ↦ by simp_rw [ansariBradleyLeftPValue_le_iff hα]

/-- **Asymptotic Type I Error Calibration (Lower-Tail Test, i.i.d. Atomless Form)**: for every
$\alpha \in (0, 1)$, when the pooled coordinates are mutually independent with common atomless laws
$\mu_k$, $\mathbb{P}_k(p_{m_k, n_k}^{-}(X^{(k)}) \le \alpha) \to \alpha$ as
$m_k, n_k \to \infty$. -/
theorem tendsto_measureReal_ansariBradleyLeftPValue_le_of_iIndepFun_noAtoms
    {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : (k : ℕ) → Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {μ : ℕ → Measure ℝ} [∀ k, NullSingletonClass (μ k)]
    {X : (k : ℕ) → Fin (m k + n k) → Ω k → ℝ}
    (h_indep : ∀ k, iIndepFun (X k) (P k)) (h_law : ∀ k i, HasLaw (X k i) (μ k) (P k))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun k ↦ (P k).real {ω | ansariBradleyLeftPValue (m k) (n k) (fun i ↦ X k i ω) ≤ α})
      atTop (𝓝 α) :=
  tendsto_measureReal_ansariBradleyLeftPValue_le hm hn
    (fun k ↦ hasLaw_tupleRank_of_iIndepFun_noAtoms (h_indep k) (h_law k)) hα

/-- **Asymptotic Type I Error Calibration (Upper-Tail Test)**: for every nominal significance level
$\alpha \in (0, 1)$, under uniform tuple ranks,
$\mathbb{P}_k(p_{m_k, n_k}^{+}(Z^{(k)}) \le \alpha) \to \alpha$ as $m_k, n_k \to \infty$. -/
theorem tendsto_measureReal_ansariBradleyRightPValue_le
    {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : (k : ℕ) → Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {Z : (k : ℕ) → Ω k → Fin (m k + n k) → ℝ}
    (hZ : ∀ k, HasLaw (fun ω ↦ tupleRank (Z k ω))
      (Equiv.Perm.uniformMeasure (Fin (m k + n k))) (P k))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun k ↦ (P k).real {ω | ansariBradleyRightPValue (m k) (n k) (Z k ω) ≤ α})
      atTop (𝓝 α) := by
  have h1α : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hlim := tendsto_measureReal_le_ansariBradleyZStat hm hn hZ
    ((gaussianReal 0 1).quantile (1 - α))
  rw [cdf_quantile_gaussianReal_zero_one h1α, sub_sub_cancel] at hlim
  exact hlim.congr fun k ↦ by simp_rw [ansariBradleyRightPValue_le_iff hα]

/-- **Asymptotic Type I Error Calibration (Upper-Tail Test, i.i.d. Atomless Form)**: for every
$\alpha \in (0, 1)$, when the pooled coordinates are mutually independent with common atomless laws
$\mu_k$, $\mathbb{P}_k(p_{m_k, n_k}^{+}(X^{(k)}) \le \alpha) \to \alpha$ as
$m_k, n_k \to \infty$. -/
theorem tendsto_measureReal_ansariBradleyRightPValue_le_of_iIndepFun_noAtoms
    {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : (k : ℕ) → Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {μ : ℕ → Measure ℝ} [∀ k, NullSingletonClass (μ k)]
    {X : (k : ℕ) → Fin (m k + n k) → Ω k → ℝ}
    (h_indep : ∀ k, iIndepFun (X k) (P k)) (h_law : ∀ k i, HasLaw (X k i) (μ k) (P k))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun k ↦ (P k).real {ω | ansariBradleyRightPValue (m k) (n k) (fun i ↦ X k i ω) ≤ α})
      atTop (𝓝 α) :=
  tendsto_measureReal_ansariBradleyRightPValue_le hm hn
    (fun k ↦ hasLaw_tupleRank_of_iIndepFun_noAtoms (h_indep k) (h_law k)) hα

/-- **Asymptotic Type I Error Calibration (Two-Sided Test)**: for every nominal significance level
$\alpha \in (0, 1)$, under uniform tuple ranks,
$\mathbb{P}_k(p_{m_k, n_k}^{\pm}(Z^{(k)}) \le \alpha) \to \alpha$ as $m_k, n_k \to \infty$. -/
theorem tendsto_measureReal_ansariBradleyTwoSidedPValue_le
    {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : (k : ℕ) → Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {Z : (k : ℕ) → Ω k → Fin (m k + n k) → ℝ}
    (hZ : ∀ k, HasLaw (fun ω ↦ tupleRank (Z k ω))
      (Equiv.Perm.uniformMeasure (Fin (m k + n k))) (P k))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun k ↦ (P k).real {ω | ansariBradleyTwoSidedPValue (m k) (n k) (Z k ω) ≤ α})
      atTop (𝓝 α) := by
  have hhalf : 1 - α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hlim := tendsto_measureReal_le_abs_ansariBradleyZStat hm hn hZ
    (quantile_gaussianReal_zero_one_one_sub_half_pos hα).le
  rw [cdf_quantile_gaussianReal_zero_one hhalf, show 2 * (1 - (1 - α / 2)) = α by ring] at hlim
  exact hlim.congr fun k ↦ by simp_rw [ansariBradleyTwoSidedPValue_le_iff hα]

/-- **Asymptotic Type I Error Calibration (Two-Sided Test, i.i.d. Atomless Form)**: for every
$\alpha \in (0, 1)$, when the pooled coordinates are mutually independent with common atomless laws
$\mu_k$, $\mathbb{P}_k(p_{m_k, n_k}^{\pm}(X^{(k)}) \le \alpha) \to \alpha$ as
$m_k, n_k \to \infty$. -/
theorem tendsto_measureReal_ansariBradleyTwoSidedPValue_le_of_iIndepFun_noAtoms
    {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : (k : ℕ) → Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {μ : ℕ → Measure ℝ} [∀ k, NullSingletonClass (μ k)]
    {X : (k : ℕ) → Fin (m k + n k) → Ω k → ℝ}
    (h_indep : ∀ k, iIndepFun (X k) (P k)) (h_law : ∀ k i, HasLaw (X k i) (μ k) (P k))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun k ↦ (P k).real {ω | ansariBradleyTwoSidedPValue (m k) (n k) (fun i ↦ X k i ω) ≤ α})
      atTop (𝓝 α) :=
  tendsto_measureReal_ansariBradleyTwoSidedPValue_le hm hn
    (fun k ↦ hasLaw_tupleRank_of_iIndepFun_noAtoms (h_indep k) (h_law k)) hα

end LevelCalibration

end ProbabilityTheory
