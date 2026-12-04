module

public import PaperLib.Probability.Distributions.PhaseType.LaplaceStieltjes
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Laplace–Stieltjes Transforms and Multivariate CDF Regularity

This module extends `PaperLib.ProbabilityTheory.laplaceStieltjes` (from
`PaperLib.Probability.Distributions.PhaseType.LaplaceStieltjes`) with full-line integral, zero-atom,
boundary limit, and `withDensity` lemmas, defines the complex unilateral and real/complex bivariate
and $n$-dimensional Laplace–Stieltjes transforms on $[0, \infty)$, $[0, \infty)^2$, and
$[0, \infty)^n$, establishes complex right-half-plane continuity and holomorphy, and develops
coordinatewise right-continuity, dyadic measurability, and finite-measure lower-orthant
extensionality for multivariate distribution functions.

## Main declarations

- `ProbabilityTheory.laplaceStieltjes_eq_integral`,
  `ProbabilityTheory.laplaceStieltjes_eq_zero_add_Ioi`,
  `ProbabilityTheory.tendsto_laplaceStieltjes_nhdsWithin_Ioi`,
  `ProbabilityTheory.tendsto_laplaceStieltjes_atTop`,
  `ProbabilityTheory.laplaceStieltjes_withDensity_eq`: unilateral extension lemmas for
  `PaperLib.ProbabilityTheory.laplaceStieltjes` on $[0, \infty)$.
- `MeasureTheory.complexLaplaceStieltjes`: complex unilateral Laplace–Stieltjes transform on
  $[0, \infty)$.
- `MeasureTheory.laplaceStieltjesBiv`, `MeasureTheory.complexLaplaceStieltjesBiv`: real and
  complex bivariate Laplace–Stieltjes transforms on $[0, \infty)^2$.
- `MeasureTheory.laplaceStieltjesPi`: multivariate real Laplace–Stieltjes transform on
  $[0, \infty)^n$.
- `MeasureTheory.continuousWithinAt_measureReal_Iic_real`,
  `MeasureTheory.continuousWithinAt_measureReal_Iic_update`,
  `MeasureTheory.measurable_measureReal_Iic_pi`,
  `MeasureTheory.eq_of_forall_measureReal_Iic_eq_of_isFiniteMeasure`: right-continuity,
  measurability, and finite-measure uniqueness for multivariate distribution functions.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Real Set Topology
open scoped ENNReal Finset BigOperators

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

/-! ### Unilateral Real Laplace–Stieltjes Extensions -/

/-- When `μ` is concentrated on `[0, ∞)`, `PaperLib.ProbabilityTheory.laplaceStieltjes μ s` equals
the full-line integral `∫ x, Real.exp (-(s * x)) ∂μ`. -/
lemma laplaceStieltjes_eq_integral {μ : Measure ℝ} (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (s : ℝ) :
    laplaceStieltjes μ s = ∫ x, Real.exp (-(s * x)) ∂μ := by
  rw [laplaceStieltjes_def, Measure.restrict_eq_self_of_ae_mem hμ]

/-- Decomposition of `PaperLib.ProbabilityTheory.laplaceStieltjes μ s` into the atom at `0` and
the open half-line integral over `(0, ∞)`, for `[IsFiniteMeasure μ]` and `0 ≤ s`. -/
lemma laplaceStieltjes_eq_zero_add_Ioi (μ : Measure ℝ) [IsFiniteMeasure μ] {s : ℝ} (hs : 0 ≤ s) :
    laplaceStieltjes μ s =
      μ.real {0} + ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(s * x)) ∂μ := by
  have hint := integrableOn_exp_neg_Ici μ hs
  have hunion : Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi (0 : ℝ) := by
    ext x
    simp [le_iff_eq_or_lt, eq_comm]
  have hdisj : Disjoint ({0} : Set ℝ) (Set.Ioi 0) := by
    rw [Set.disjoint_singleton_left]
    simp
  rw [laplaceStieltjes_def, hunion, setIntegral_union hdisj measurableSet_Ioi
    (hint.mono_set (Set.singleton_subset_iff.mpr le_rfl)) (hint.mono_set Set.Ioi_subset_Ici_self),
    integral_singleton]
  simp only [smul_eq_mul, mul_zero, neg_zero, Real.exp_zero, mul_one, measureReal_def]

/-- Small-parameter limit: for any finite measure `μ`, `laplaceStieltjes μ s → μ.real (Set.Ici 0)`
as `s → 0⁺`. -/
theorem tendsto_laplaceStieltjes_nhdsWithin_Ioi (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (laplaceStieltjes μ) (𝓝[>] 0) (𝓝 (μ.real (Set.Ici 0))) := by
  have hbd : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂μ.restrict (Set.Ici 0),
      ‖Real.exp (-(s * x))‖ ≤ (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : 0 ≤ x)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith
  have hlim : ∀ᵐ x ∂μ.restrict (Set.Ici 0),
      Tendsto (fun s ↦ Real.exp (-(s * x))) (𝓝[>] 0) (𝓝 1) := by
    filter_upwards with x
    have hc : Continuous fun s : ℝ ↦ Real.exp (-(s * x)) := by fun_prop
    simpa using (hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
  have ht := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun s ↦ (Continuous.aestronglyMeasurable (by fun_prop)))
    hbd (integrableOn_const (hs := measure_ne_top μ (Set.Ici 0)) (C := (1 : ℝ))) hlim
  have h1 : (∫ _ in Set.Ici (0 : ℝ), (1 : ℝ) ∂μ) = μ.real (Set.Ici 0) := by
    simp [measureReal_def]
  rw [h1] at ht
  exact ht.congr fun s ↦ (laplaceStieltjes_def μ s).symm

/-- Large-parameter limit: for any finite measure `μ`, `laplaceStieltjes μ s → μ.real {0}`
as `s → +∞`. -/
theorem tendsto_laplaceStieltjes_atTop (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (laplaceStieltjes μ) atTop (𝓝 (μ.real {0})) := by
  have hbd : ∀ᶠ s in (atTop : Filter ℝ), ∀ᵐ x ∂μ.restrict (Set.Ici 0),
      ‖Real.exp (-(s * x))‖ ≤ (1 : ℝ) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : 0 ≤ x)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith
  have hlim : ∀ᵐ x ∂μ.restrict (Set.Ici 0),
      Tendsto (fun s ↦ Real.exp (-(s * x))) atTop
        (𝓝 (Set.indicator {0} (fun _ ↦ (1 : ℝ)) x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : 0 ≤ x)
    rcases eq_or_lt_of_le hx with rfl | hpos
    · simp
    · simp only [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hpos.ne')]
      have harg : Tendsto (fun s : ℝ ↦ -(s * x)) atTop atBot :=
        (tendsto_id.atTop_mul_const_of_neg (neg_lt_zero.mpr hpos)).congr fun s ↦ by
          dsimp only [id_eq]
          ring
      exact Real.tendsto_exp_atBot.comp harg
  have ht := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun s ↦ (Continuous.aestronglyMeasurable (by fun_prop)))
    hbd (integrableOn_const (hs := measure_ne_top μ (Set.Ici 0)) (C := (1 : ℝ))) hlim
  have hind : (∫ x in Set.Ici (0 : ℝ), Set.indicator {0} (fun _ ↦ (1 : ℝ)) x ∂μ) =
      μ.real {0} := by
    rw [setIntegral_indicator (measurableSet_singleton 0), Set.inter_comm,
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr le_rfl),
      setIntegral_const, smul_eq_mul, mul_one]
  rw [hind] at ht
  exact ht.congr fun s ↦ (laplaceStieltjes_def μ s).symm

/-- Formula for `laplaceStieltjes (μ.withDensity f) s` in terms of `μ`. -/
lemma laplaceStieltjes_withDensity_eq {μ : Measure ℝ} {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (μ.restrict (Set.Ici 0)))
    (hf_top : ∀ᵐ x ∂μ.restrict (Set.Ici 0), f x < ⊤) (s : ℝ) :
    laplaceStieltjes (μ.withDensity f) s =
      ∫ x in Set.Ici (0 : ℝ), (f x).toReal * Real.exp (-(s * x)) ∂μ := by
  rw [laplaceStieltjes_def,
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hf hf_top _ measurableSet_Ici]
  rfl

end ProbabilityTheory

namespace MeasureTheory

/-! ### Section 1: Complex Unilateral, Bivariate, and Multivariate Laplace–Stieltjes Transforms -/

private lemma complexLaplace_parametric_regularity {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (φ : α → ℝ) (hφ_meas : Measurable φ) (hφ_nn : ∀ᵐ a ∂ν, 0 ≤ φ a)
    (c : α → ℂ) (hc : Integrable c ν) :
    let G : ℂ → ℂ := fun w ↦ ∫ a, c a * Complex.exp (-(w * (φ a : ℂ))) ∂ν
    (∀ w : ℂ, 0 ≤ w.re → ‖G w‖ ≤ ∫ a, ‖c a‖ ∂ν) ∧
      ContinuousOn G {w : ℂ | 0 ≤ w.re} ∧
      DifferentiableOn ℂ G {w : ℂ | 0 < w.re} := by
  intro G
  have hnorm_le (w : ℂ) (hw : 0 ≤ w.re) : ‖G w‖ ≤ ∫ a, ‖c a‖ ∂ν := by
    refine norm_integral_le_of_norm_le hc.norm ?_
    filter_upwards [hφ_nn] with a ha
    rw [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith))
  let S : ℕ → Set α := fun n ↦ {a : α | 0 ≤ φ a ∧ φ a ≤ (n : ℝ)}
  have hS_meas (n : ℕ) : MeasurableSet (S n) :=
    (measurableSet_le measurable_const hφ_meas).inter
      (measurableSet_le hφ_meas measurable_const)
  let Gn : ℕ → ℂ → ℂ := fun n w ↦
    ∫ a in S n, c a * Complex.exp (-(w * (φ a : ℂ))) ∂ν
  have hexp_meas (w : ℂ) :
      Measurable (fun a : α ↦ Complex.exp (-(w * (φ a : ℂ)))) :=
    Complex.continuous_exp.measurable.comp
      ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp hφ_meas)).neg)
  have hGn_diff (n : ℕ) : Differentiable ℂ (Gn n) := by
    intro w₀
    let K : ℝ := (n : ℝ) * Real.exp ((‖w₀‖ + 1) * (n : ℝ))
    have hK_int : Integrable (fun a ↦ K * ‖c a‖) (ν.restrict (S n)) :=
      (hc.norm.const_mul K).restrict
    have hF_meas (w : ℂ) : AEStronglyMeasurable
        (fun a ↦ c a * Complex.exp (-(w * (φ a : ℂ)))) (ν.restrict (S n)) :=
      hc.aestronglyMeasurable.restrict.mul (hexp_meas w).aestronglyMeasurable
    let F' : ℂ → α → ℂ := fun w a ↦
      c a * (Complex.exp (-(w * (φ a : ℂ))) * -(φ a : ℂ))
    have hF'_meas : AEStronglyMeasurable (F' w₀) (ν.restrict (S n)) :=
      hc.aestronglyMeasurable.restrict.mul
        ((hexp_meas w₀).mul
          (Complex.continuous_ofReal.measurable.comp hφ_meas).neg).aestronglyMeasurable
    have hF_int : Integrable (fun a ↦ c a * Complex.exp (-(w₀ * (φ a : ℂ))))
        (ν.restrict (S n)) := by
      refine (hc.norm.const_mul (Real.exp ((‖w₀‖ + 1) * (n : ℝ)))).restrict.mono'
        (hF_meas w₀) ?_
      filter_upwards [ae_restrict_mem (hS_meas n)] with a ha
      have hφ_abs : |φ a| ≤ (n : ℝ) := abs_le.mpr ⟨by linarith [ha.1], ha.2⟩
      have hre : -(w₀.re * φ a) ≤ (‖w₀‖ + 1) * (n : ℝ) := by
        have h1 : -(w₀.re * φ a) ≤ |w₀.re| * |φ a| :=
          (le_abs_self _).trans_eq (by rw [abs_neg, abs_mul])
        have h2 : |w₀.re| ≤ ‖w₀‖ + 1 := (Complex.abs_re_le_norm w₀).trans (by linarith)
        exact h1.trans (mul_le_mul h2 hφ_abs (abs_nonneg _) (by positivity))
      rw [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal, mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre) (norm_nonneg _)
    have h_bound : ∀ᵐ a ∂(ν.restrict (S n)), ∀ w ∈ ball w₀ 1,
        ‖F' w a‖ ≤ K * ‖c a‖ := by
      filter_upwards [ae_restrict_mem (hS_meas n)] with a ha w hw
      have hφ_abs : |φ a| ≤ (n : ℝ) := abs_le.mpr ⟨by linarith [ha.1], ha.2⟩
      have hw_norm : ‖w‖ ≤ ‖w₀‖ + 1 := by
        have h := norm_sub_norm_le w w₀
        rw [mem_ball_iff_norm] at hw
        linarith
      have hre : -(w.re * φ a) ≤ (‖w₀‖ + 1) * (n : ℝ) := by
        have h1 : -(w.re * φ a) ≤ |w.re| * |φ a| :=
          (le_abs_self _).trans_eq (by rw [abs_neg, abs_mul])
        exact h1.trans (mul_le_mul ((Complex.abs_re_le_norm w).trans hw_norm) hφ_abs
          (abs_nonneg _) (by positivity))
      dsimp only [F', K]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_exp, Complex.neg_re,
        Complex.re_mul_ofReal, Complex.norm_real, Real.norm_eq_abs]
      calc ‖c a‖ * (Real.exp (-(w.re * φ a)) * |φ a|)
          ≤ ‖c a‖ * (Real.exp ((‖w₀‖ + 1) * (n : ℝ)) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (Real.exp_le_exp.mpr hre) hφ_abs (abs_nonneg _)
                (Real.exp_pos _).le) (norm_nonneg _)
        _ = ((n : ℝ) * Real.exp ((‖w₀‖ + 1) * (n : ℝ))) * ‖c a‖ := by ring
    have h_diff : ∀ᵐ a ∂(ν.restrict (S n)), ∀ w ∈ ball w₀ 1,
        HasDerivAt (fun z ↦ c a * Complex.exp (-(z * (φ a : ℂ)))) (F' w a) w := by
      filter_upwards with a w _
      have hd := ((hasDerivAt_id' w).mul_const (φ a : ℂ)).neg.cexp.const_mul (c a)
      simpa [F', mul_assoc] using hd
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds w₀ one_pos)
      (.of_forall hF_meas) hF_int hF'_meas h_bound hK_int h_diff).2.differentiableAt
  let T : ℕ → Set α := fun n ↦ {a : α | (n : ℝ) < φ a}
  have hT_meas (n : ℕ) : MeasurableSet (T n) := measurableSet_lt measurable_const hφ_meas
  have htail_tend : Tendsto (fun n : ℕ ↦ ∫ a in T n, ‖c a‖ ∂ν) atTop (𝓝 0) := by
    let ψ : ℕ → α → ℝ := fun n a ↦ (T n).indicator (fun b ↦ ‖c b‖) a
    have hψ_meas (n : ℕ) : AEStronglyMeasurable (ψ n) ν :=
      hc.norm.aestronglyMeasurable.indicator (hT_meas n)
    have hψ_bd (n : ℕ) : ∀ᵐ a ∂ν, ‖ψ n a‖ ≤ ‖c a‖ :=
      Eventually.of_forall fun a ↦ by
        simpa [ψ, norm_norm] using norm_indicator_le_norm_self (fun b ↦ ‖c b‖) a
    have hψ_lim : ∀ᵐ a ∂ν, Tendsto (fun n ↦ ψ n a) atTop (𝓝 0) := by
      refine Eventually.of_forall fun a ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (φ a)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hnot : a ∉ T n := by
        simp only [T, Set.mem_ofPred_eq, not_lt]
        exact hN.trans (Nat.cast_le.mpr hn)
      simp [ψ, Set.indicator_of_notMem hnot]
    have hlim := tendsto_integral_of_dominated_convergence (fun a ↦ ‖c a‖)
      hψ_meas hc.norm hψ_bd hψ_lim
    simp only [integral_zero] at hlim
    refine hlim.congr fun n ↦ ?_
    change ∫ a, (T n).indicator (fun b ↦ ‖c b‖) a ∂ν = ∫ a in T n, ‖c a‖ ∂ν
    rw [integral_indicator (hT_meas n)]
  have htu : TendstoUniformlyOn Gn G atTop {w : ℂ | 0 ≤ w.re} := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [htail_tend.eventually (gt_mem_nhds hε)] with n hn w hw
    have hG_int : Integrable (fun a ↦ c a * Complex.exp (-(w * (φ a : ℂ)))) ν := by
      have hm : AEStronglyMeasurable (fun a ↦ c a * Complex.exp (-(w * (φ a : ℂ)))) ν :=
        hc.aestronglyMeasurable.mul (hexp_meas w).aestronglyMeasurable
      refine hc.norm.mono' hm ?_
      filter_upwards [hφ_nn] with a ha
      rw [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith))
    have hsplit : G w - Gn n w =
        ∫ a in (S n)ᶜ, c a * Complex.exp (-(w * (φ a : ℂ))) ∂ν := by
      have hsum := integral_add_compl (hS_meas n) hG_int
      change Gn n w + ∫ a in (S n)ᶜ, c a * Complex.exp (-(w * (φ a : ℂ))) ∂ν = G w at hsum
      rw [← hsum]
      ring
    have hcompl_ae : (S n)ᶜ =ᵐ[ν] T n := by
      filter_upwards [hφ_nn] with a ha
      simp only [S, T, mem_compl_iff, Set.mem_ofPred_eq, not_and, not_le]
      exact ⟨fun h ↦ h ha, fun h _ ↦ h⟩
    rw [dist_eq_norm, hsplit, setIntegral_congr_set hcompl_ae]
    refine lt_of_le_of_lt (norm_integral_le_of_norm_le hc.norm.restrict ?_) hn
    filter_upwards [ae_restrict_mem (hT_meas n)] with a (ha : (n : ℝ) < φ a)
    have ha0 : 0 ≤ φ a := (Nat.cast_nonneg n).trans ha.le
    rw [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith))
  have hcont : ContinuousOn G {w : ℂ | 0 ≤ w.re} :=
    htu.continuousOn (.of_forall fun n ↦ (hGn_diff n).continuous.continuousOn)
  have hdiff : DifferentiableOn ℂ G {w : ℂ | 0 < w.re} := by
    have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hsub : {w : ℂ | 0 < w.re} ⊆ {w : ℂ | 0 ≤ w.re} := fun _ (hw : 0 < _) ↦ hw.le
    exact TendstoLocallyUniformlyOn.differentiableOn
      ((htu.mono hsub).tendstoLocallyUniformlyOn)
      (.of_forall fun n ↦ (hGn_diff n).differentiableOn) hopen
  exact ⟨hnorm_le, hcont, hdiff⟩

/-- Complex unilateral Laplace–Stieltjes transform of `μ : Measure ℝ` on `[0, ∞)`:
`complexLaplaceStieltjes μ z = ∫ x in Set.Ici 0, Complex.exp (-(z * x)) ∂μ`. -/
def complexLaplaceStieltjes (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ x in Set.Ici (0 : ℝ), Complex.exp (-(z * (x : ℂ))) ∂μ

/-- Unfolding equality for `MeasureTheory.complexLaplaceStieltjes`. -/
lemma complexLaplaceStieltjes_def (μ : Measure ℝ) :
    complexLaplaceStieltjes μ =
      fun z ↦ ∫ x in Set.Ici (0 : ℝ), Complex.exp (-(z * (x : ℂ))) ∂μ := by
  funext z
  rw [complexLaplaceStieltjes]

/-- Pointwise evaluation of `MeasureTheory.complexLaplaceStieltjes`. -/
@[simp, grind =]
lemma complexLaplaceStieltjes_apply (μ : Measure ℝ) (z : ℂ) :
    complexLaplaceStieltjes μ z =
      ∫ x in Set.Ici (0 : ℝ), Complex.exp (-(z * (x : ℂ))) ∂μ := by
  rw [complexLaplaceStieltjes]

/-- Restriction of `complexLaplaceStieltjes μ` to real frequencies. -/
lemma complexLaplaceStieltjes_ofReal (μ : Measure ℝ) (s : ℝ) :
    complexLaplaceStieltjes μ (s : ℂ) = (PaperLib.ProbabilityTheory.laplaceStieltjes μ s : ℂ) := by
  rw [complexLaplaceStieltjes_apply, PaperLib.ProbabilityTheory.laplaceStieltjes_def,
    ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ici fun x _ ↦ ?_
  rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp]

/-- Uniform bound on `{z : ℂ | 0 ≤ z.re}` for `complexLaplaceStieltjes μ` when
`[IsFiniteMeasure μ]`. -/
theorem norm_complexLaplaceStieltjes_le (μ : Measure ℝ) [IsFiniteMeasure μ]
    {z : ℂ} (hz : 0 ≤ z.re) :
    ‖complexLaplaceStieltjes μ z‖ ≤ μ.real (Set.Ici 0) := by
  have h := complexLaplace_parametric_regularity (μ.restrict (Set.Ici 0)) id measurable_id
    (ae_restrict_mem measurableSet_Ici) (fun _ ↦ 1) (integrable_const (1 : ℂ))
  have hbd := h.1 z hz
  simpa [complexLaplaceStieltjes_apply, measureReal_def] using hbd

/-- Closed right-half-plane continuity of `complexLaplaceStieltjes μ` for `[IsFiniteMeasure μ]`. -/
theorem continuousOn_complexLaplaceStieltjes (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ContinuousOn (complexLaplaceStieltjes μ) {z : ℂ | 0 ≤ z.re} := by
  have h := complexLaplace_parametric_regularity (μ.restrict (Set.Ici 0)) id measurable_id
    (ae_restrict_mem measurableSet_Ici) (fun _ ↦ 1) (integrable_const (1 : ℂ))
  simpa [complexLaplaceStieltjes_def] using h.2.1

/-- Open right-half-plane holomorphy of `complexLaplaceStieltjes μ` for `[IsFiniteMeasure μ]`. -/
theorem differentiableOn_complexLaplaceStieltjes (μ : Measure ℝ) [IsFiniteMeasure μ] :
    DifferentiableOn ℂ (complexLaplaceStieltjes μ) {z : ℂ | 0 < z.re} := by
  have h := complexLaplace_parametric_regularity (μ.restrict (Set.Ici 0)) id measurable_id
    (ae_restrict_mem measurableSet_Ici) (fun _ ↦ 1) (integrable_const (1 : ℂ))
  simpa [complexLaplaceStieltjes_def] using h.2.2

/-- Bivariate real Laplace–Stieltjes transform of `H : Measure (ℝ × ℝ)` on `[0, ∞)^2`:
`laplaceStieltjesBiv H s t = ∫ p in Set.Ici 0 ×ˢ Set.Ici 0, Real.exp (-(s * p.1 + t * p.2)) ∂H`.
-/
def laplaceStieltjesBiv (H : Measure (ℝ × ℝ)) (s t : ℝ) : ℝ :=
  ∫ p in Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ), Real.exp (-(s * p.1 + t * p.2)) ∂H

/-- Unfolding equality for `MeasureTheory.laplaceStieltjesBiv`. -/
lemma laplaceStieltjesBiv_def (H : Measure (ℝ × ℝ)) :
    laplaceStieltjesBiv H = fun s t ↦
      ∫ p in Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ), Real.exp (-(s * p.1 + t * p.2)) ∂H := by
  funext s t
  rw [laplaceStieltjesBiv]

/-- Pointwise evaluation of `MeasureTheory.laplaceStieltjesBiv`. -/
@[simp, grind =]
lemma laplaceStieltjesBiv_apply (H : Measure (ℝ × ℝ)) (s t : ℝ) :
    laplaceStieltjesBiv H s t =
      ∫ p in Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ), Real.exp (-(s * p.1 + t * p.2)) ∂H := by
  rw [laplaceStieltjesBiv]

/-- When `H` is concentrated on `[0, ∞)^2`, `laplaceStieltjesBiv H s t` equals the full-plane
integral. -/
lemma laplaceStieltjesBiv_eq_integral {H : Measure (ℝ × ℝ)} (hH : ∀ᵐ p ∂H, 0 ≤ p.1 ∧ 0 ≤ p.2)
    (s t : ℝ) :
    laplaceStieltjesBiv H s t = ∫ p, Real.exp (-(s * p.1 + t * p.2)) ∂H := by
  rw [laplaceStieltjesBiv_apply, Measure.restrict_eq_self_of_ae_mem hH]

/-- Evaluating `laplaceStieltjesBiv H 0 t` yields the Laplace–Stieltjes transform of the second
marginal `H.map Prod.snd`. -/
lemma laplaceStieltjesBiv_zero_left {H : Measure (ℝ × ℝ)} (hH : ∀ᵐ p ∂H, 0 ≤ p.1 ∧ 0 ≤ p.2)
    (t : ℝ) :
    laplaceStieltjesBiv H 0 t = PaperLib.ProbabilityTheory.laplaceStieltjes (H.map Prod.snd) t := by
  have hsnd : ∀ᵐ y ∂(H.map Prod.snd), 0 ≤ y :=
    (ae_map_iff measurable_snd.aemeasurable measurableSet_Ici).mpr (hH.mono fun _ hp ↦ hp.2)
  rw [laplaceStieltjesBiv_eq_integral hH, ProbabilityTheory.laplaceStieltjes_eq_integral hsnd,
    integral_map measurable_snd.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  simp

/-- Evaluating `laplaceStieltjesBiv H s 0` yields the Laplace–Stieltjes transform of the first
marginal `H.map Prod.fst`. -/
lemma laplaceStieltjesBiv_zero_right {H : Measure (ℝ × ℝ)} (hH : ∀ᵐ p ∂H, 0 ≤ p.1 ∧ 0 ≤ p.2)
    (s : ℝ) :
    laplaceStieltjesBiv H s 0 = PaperLib.ProbabilityTheory.laplaceStieltjes (H.map Prod.fst) s := by
  have hfst : ∀ᵐ x ∂(H.map Prod.fst), 0 ≤ x :=
    (ae_map_iff measurable_fst.aemeasurable measurableSet_Ici).mpr (hH.mono fun _ hp ↦ hp.1)
  rw [laplaceStieltjesBiv_eq_integral hH, ProbabilityTheory.laplaceStieltjes_eq_integral hfst,
    integral_map measurable_fst.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  simp

/-- Formula for `laplaceStieltjesBiv (H.withDensity f) s t` in terms of `H`. -/
lemma laplaceStieltjesBiv_withDensity_eq {H : Measure (ℝ × ℝ)} {f : ℝ × ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (H.restrict (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))))
    (hf_top : ∀ᵐ p ∂H.restrict (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)), f p < ⊤) (s t : ℝ) :
    laplaceStieltjesBiv (H.withDensity f) s t =
      ∫ p in Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ),
        (f p).toReal * Real.exp (-(s * p.1 + t * p.2)) ∂H := by
  rw [laplaceStieltjesBiv_apply, setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hf hf_top _
    (measurableSet_Ici.prod measurableSet_Ici)]
  rfl

/-- Complex bivariate Laplace–Stieltjes transform of `H : Measure (ℝ × ℝ)` on `[0, ∞)^2`. -/
def complexLaplaceStieltjesBiv (H : Measure (ℝ × ℝ)) (z w : ℂ) : ℂ :=
  ∫ p in Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ),
    Complex.exp (-(z * (p.1 : ℂ) + w * (p.2 : ℂ))) ∂H

/-- Unfolding equality for `MeasureTheory.complexLaplaceStieltjesBiv`. -/
lemma complexLaplaceStieltjesBiv_def (H : Measure (ℝ × ℝ)) :
    complexLaplaceStieltjesBiv H = fun z w ↦
      ∫ p in Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ),
        Complex.exp (-(z * (p.1 : ℂ) + w * (p.2 : ℂ))) ∂H := by
  funext z w
  rw [complexLaplaceStieltjesBiv]

/-- Pointwise evaluation of `MeasureTheory.complexLaplaceStieltjesBiv`. -/
@[simp, grind =]
lemma complexLaplaceStieltjesBiv_apply (H : Measure (ℝ × ℝ)) (z w : ℂ) :
    complexLaplaceStieltjesBiv H z w =
      ∫ p in Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ),
        Complex.exp (-(z * (p.1 : ℂ) + w * (p.2 : ℂ))) ∂H := by
  rw [complexLaplaceStieltjesBiv]

/-- Restriction of `complexLaplaceStieltjesBiv H` to real frequencies. -/
lemma complexLaplaceStieltjesBiv_ofReal (H : Measure (ℝ × ℝ)) (s t : ℝ) :
    complexLaplaceStieltjesBiv H (s : ℂ) (t : ℂ) = (laplaceStieltjesBiv H s t : ℂ) := by
  rw [complexLaplaceStieltjesBiv_apply, laplaceStieltjesBiv_apply, ← integral_complex_ofReal]
  refine setIntegral_congr_fun (measurableSet_Ici.prod measurableSet_Ici) fun p _ ↦ ?_
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp]

/-- Uniform bound on `{z : ℂ | 0 ≤ z.re} × {w : ℂ | 0 ≤ w.re}` for
`complexLaplaceStieltjesBiv H` when `[IsFiniteMeasure H]`. -/
theorem norm_complexLaplaceStieltjesBiv_le (H : Measure (ℝ × ℝ)) [IsFiniteMeasure H]
    {z w : ℂ} (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) :
    ‖complexLaplaceStieltjesBiv H z w‖ ≤ H.real (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) := by
  rw [complexLaplaceStieltjesBiv_apply]
  have h1 : Integrable (fun _ : ℝ × ℝ ↦ (1 : ℝ))
      (H.restrict (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))) :=
    integrableOn_const (hs := measure_ne_top H _) (C := (1 : ℝ))
  refine (norm_integral_le_of_norm_le h1.norm ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem (measurableSet_Ici.prod measurableSet_Ici)] with p hp
    rcases hp with ⟨hp1, hp2⟩
    have he : -(z * (p.1 : ℂ) + w * (p.2 : ℂ)).re ≤ 0 := by
      simp only [Complex.add_re, Complex.re_mul_ofReal]
      exact neg_nonpos.mpr
        (add_nonneg (mul_nonneg hz (Set.mem_Ici.mp hp1)) (mul_nonneg hw (Set.mem_Ici.mp hp2)))
    rw [Complex.norm_exp, norm_one]
    exact Real.exp_le_one_iff.mpr he
  · simp [measureReal_def]

private lemma integrable_cexp_fst_on_quadrant (H : Measure (ℝ × ℝ)) [IsFiniteMeasure H]
    {z : ℂ} (hz : 0 ≤ z.re) :
    Integrable (fun p : ℝ × ℝ ↦ Complex.exp (-(z * (p.1 : ℂ))))
      (H.restrict (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Complex.exp (-(z * (p.1 : ℂ))))
      (H.restrict (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))) :=
    (Continuous.aestronglyMeasurable (by fun_prop))
  refine (integrable_const (1 : ℝ)).mono' hm ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ici.prod measurableSet_Ici)] with p hp
  rw [Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg hz hp.1)

private lemma integrable_cexp_snd_on_quadrant (H : Measure (ℝ × ℝ)) [IsFiniteMeasure H]
    {w : ℂ} (hw : 0 ≤ w.re) :
    Integrable (fun p : ℝ × ℝ ↦ Complex.exp (-(w * (p.2 : ℂ))))
      (H.restrict (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Complex.exp (-(w * (p.2 : ℂ))))
      (H.restrict (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))) :=
    (Continuous.aestronglyMeasurable (by fun_prop))
  refine (integrable_const (1 : ℝ)).mono' hm ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ici.prod measurableSet_Ici)] with p hp
  rw [Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg hw hp.2)

/-- Continuity in the second variable on `{w : ℂ | 0 ≤ w.re}` for `complexLaplaceStieltjesBiv H`,
when `0 ≤ z.re` and `[IsFiniteMeasure H]`. -/
theorem continuousOn_complexLaplaceStieltjesBiv_snd (H : Measure (ℝ × ℝ)) [IsFiniteMeasure H]
    {z : ℂ} (hz : 0 ≤ z.re) :
    ContinuousOn (fun w ↦ complexLaplaceStieltjesBiv H z w) {w : ℂ | 0 ≤ w.re} := by
  have h := complexLaplace_parametric_regularity
    (H.restrict (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))) Prod.snd measurable_snd
    ((ae_restrict_mem (measurableSet_Ici.prod measurableSet_Ici)).mono fun _ hp ↦ hp.2)
    (fun p ↦ Complex.exp (-(z * (p.1 : ℂ)))) (integrable_cexp_fst_on_quadrant H hz)
  refine h.2.1.congr fun w _ ↦ ?_
  refine setIntegral_congr_fun (measurableSet_Ici.prod measurableSet_Ici) fun p _ ↦ ?_
  rw [← Complex.exp_add, neg_add]

/-- Continuity in the first variable on `{z : ℂ | 0 ≤ z.re}` for `complexLaplaceStieltjesBiv H`,
when `0 ≤ w.re` and `[IsFiniteMeasure H]`. -/
theorem continuousOn_complexLaplaceStieltjesBiv_fst (H : Measure (ℝ × ℝ)) [IsFiniteMeasure H]
    {w : ℂ} (hw : 0 ≤ w.re) :
    ContinuousOn (fun z ↦ complexLaplaceStieltjesBiv H z w) {z : ℂ | 0 ≤ z.re} := by
  have h := complexLaplace_parametric_regularity
    (H.restrict (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))) Prod.fst measurable_fst
    ((ae_restrict_mem (measurableSet_Ici.prod measurableSet_Ici)).mono fun _ hp ↦ hp.1)
    (fun p ↦ Complex.exp (-(w * (p.2 : ℂ)))) (integrable_cexp_snd_on_quadrant H hw)
  refine h.2.1.congr fun z _ ↦ ?_
  refine setIntegral_congr_fun (measurableSet_Ici.prod measurableSet_Ici) fun p _ ↦ ?_
  rw [← Complex.exp_add, add_comm, neg_add]

/-- Holomorphy in the second variable on `{w : ℂ | 0 < w.re}` for `complexLaplaceStieltjesBiv H`,
when `0 ≤ z.re` and `[IsFiniteMeasure H]`. -/
theorem differentiableOn_complexLaplaceStieltjesBiv_snd (H : Measure (ℝ × ℝ)) [IsFiniteMeasure H]
    {z : ℂ} (hz : 0 ≤ z.re) :
    DifferentiableOn ℂ (fun w ↦ complexLaplaceStieltjesBiv H z w) {w : ℂ | 0 < w.re} := by
  have h := complexLaplace_parametric_regularity
    (H.restrict (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))) Prod.snd measurable_snd
    ((ae_restrict_mem (measurableSet_Ici.prod measurableSet_Ici)).mono fun _ hp ↦ hp.2)
    (fun p ↦ Complex.exp (-(z * (p.1 : ℂ)))) (integrable_cexp_fst_on_quadrant H hz)
  refine h.2.2.congr fun w _ ↦ ?_
  refine setIntegral_congr_fun (measurableSet_Ici.prod measurableSet_Ici) fun p _ ↦ ?_
  rw [← Complex.exp_add, neg_add]

/-- Holomorphy in the first variable on `{z : ℂ | 0 < z.re}` for `complexLaplaceStieltjesBiv H`,
when `0 ≤ w.re` and `[IsFiniteMeasure H]`. -/
theorem differentiableOn_complexLaplaceStieltjesBiv_fst (H : Measure (ℝ × ℝ)) [IsFiniteMeasure H]
    {w : ℂ} (hw : 0 ≤ w.re) :
    DifferentiableOn ℂ (fun z ↦ complexLaplaceStieltjesBiv H z w) {z : ℂ | 0 < z.re} := by
  have h := complexLaplace_parametric_regularity
    (H.restrict (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))) Prod.fst measurable_fst
    ((ae_restrict_mem (measurableSet_Ici.prod measurableSet_Ici)).mono fun _ hp ↦ hp.1)
    (fun p ↦ Complex.exp (-(w * (p.2 : ℂ)))) (integrable_cexp_snd_on_quadrant H hw)
  refine h.2.2.congr fun z _ ↦ ?_
  refine setIntegral_congr_fun (measurableSet_Ici.prod measurableSet_Ici) fun p _ ↦ ?_
  rw [← Complex.exp_add, add_comm, neg_add]

/-- Multivariate real Laplace–Stieltjes transform of `H : Measure (Fin n → ℝ)` on `[0, ∞)^n`. -/
def laplaceStieltjesPi {n : ℕ} (H : Measure (Fin n → ℝ)) (s : Fin n → ℝ) : ℝ :=
  ∫ x in Set.univ.pi (fun _ : Fin n ↦ Set.Ici (0 : ℝ)),
    Real.exp (-(∑ i : Fin n, s i * x i)) ∂H

/-- Unfolding equality for `MeasureTheory.laplaceStieltjesPi`. -/
lemma laplaceStieltjesPi_def {n : ℕ} (H : Measure (Fin n → ℝ)) :
    laplaceStieltjesPi H = fun s ↦
      ∫ x in Set.univ.pi (fun _ : Fin n ↦ Set.Ici (0 : ℝ)),
        Real.exp (-(∑ i : Fin n, s i * x i)) ∂H := by
  funext s
  rw [laplaceStieltjesPi]

/-- Pointwise evaluation of `MeasureTheory.laplaceStieltjesPi`. -/
@[simp, grind =]
lemma laplaceStieltjesPi_apply {n : ℕ} (H : Measure (Fin n → ℝ)) (s : Fin n → ℝ) :
    laplaceStieltjesPi H s =
      ∫ x in Set.univ.pi (fun _ : Fin n ↦ Set.Ici (0 : ℝ)),
        Real.exp (-(∑ i : Fin n, s i * x i)) ∂H := by
  rw [laplaceStieltjesPi]

/-- When `H` is concentrated on `[0, ∞)^n`, `laplaceStieltjesPi H s` equals the full-space
integral on `Fin n → ℝ`. -/
lemma laplaceStieltjesPi_eq_integral {n : ℕ} {H : Measure (Fin n → ℝ)}
    (hH : ∀ᵐ x ∂H, ∀ i, 0 ≤ x i) (s : Fin n → ℝ) :
    laplaceStieltjesPi H s = ∫ x, Real.exp (-(∑ i : Fin n, s i * x i)) ∂H := by
  have hmem : ∀ᵐ x ∂H, x ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Ici (0 : ℝ)) :=
    hH.mono fun x hx i _ ↦ hx i
  rw [laplaceStieltjesPi_apply, Measure.restrict_eq_self_of_ae_mem hmem]

/-- Identification between `laplaceStieltjesBiv` of the coordinate pushforward and
`laplaceStieltjesPi` in dimension `2`. -/
lemma laplaceStieltjesPi_finTwo (H : Measure (Fin 2 → ℝ)) (s t : ℝ) :
    laplaceStieltjesBiv (H.map (fun p : Fin 2 → ℝ ↦ (p 0, p 1))) s t =
      laplaceStieltjesPi H ![s, t] := by
  let e : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  have hpre : e ⁻¹' (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) =
      Set.univ.pi (fun _ : Fin 2 ↦ Set.Ici (0 : ℝ)) := by
    ext p
    simp [e, Pi.le_def, Fin.forall_fin_two]
  rw [laplaceStieltjesBiv_apply, laplaceStieltjesPi_apply]
  change ∫ q in Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ),
      Real.exp (-(s * q.1 + t * q.2)) ∂(H.map e) = _
  rw [Measure.restrict_map e.measurable (measurableSet_Ici.prod measurableSet_Ici),
    integral_map e.measurable.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)), hpre]
  refine setIntegral_congr_fun
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici) fun p _ ↦ ?_
  simp [e, Fin.sum_univ_two]

/-! ### Section 2: Right-Continuity, Measurability of CDFs, and Finite-Measure Extensionality -/

private lemma continuousWithinAt_measureReal_Iic_aux {α : Type*} [MeasurableSpace α]
    (H : Measure α) [IsFiniteMeasure H] (S : ℝ → Set α)
    (hS_meas : ∀ t, MeasurableSet (S t))
    (hS_mono : Monotone S)
    (x : ℝ)
    (hS_inter : (⋂ k : ℕ, S (x + 1 / ((k : ℝ) + 1))) = S x) :
    ContinuousWithinAt (fun t : ℝ ↦ H.real (S t)) (Set.Ici x) x := by
  have h_anti : Antitone (fun k : ℕ ↦ S (x + 1 / ((k : ℝ) + 1))) := fun a b hab ↦
    hS_mono (by gcongr)
  have ht_meas : Tendsto (fun k : ℕ ↦ H (S (x + 1 / ((k : ℝ) + 1)))) atTop (𝓝 (H (S x))) := by
    rw [← hS_inter]
    exact tendsto_measure_iInter_atTop (fun k ↦ (hS_meas _).nullMeasurableSet) h_anti
      ⟨0, measure_ne_top H _⟩
  have ht_real : Tendsto (fun k : ℕ ↦ H.real (S (x + 1 / ((k : ℝ) + 1)))) atTop
      (𝓝 (H.real (S x))) :=
    (ENNReal.tendsto_toReal (measure_ne_top H _)).comp ht_meas
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := (ht_real.eventually (Metric.ball_mem_nhds _ hε)).exists
  refine ⟨1 / ((k : ℝ) + 1), by positivity, fun t ht hdist ↦ ?_⟩
  have hxt : x ≤ t := ht
  have htu : t < x + 1 / ((k : ℝ) + 1) := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxt)] at hdist
    linarith
  have hle1 : H.real (S x) ≤ H.real (S t) := measureReal_mono (hS_mono hxt)
  have hle2 : H.real (S t) ≤ H.real (S (x + 1 / ((k : ℝ) + 1))) :=
    measureReal_mono (hS_mono htu.le)
  have hle3 : H.real (S (x + 1 / ((k : ℝ) + 1))) < H.real (S x) + ε := by
    have := mem_ball_iff_norm.mp hk
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self (H.real (S (x + 1 / ((k : ℝ) + 1))) - H.real (S x))]
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle1)]
  linarith

/-- Right-continuity of the 1D distribution function `t ↦ μ.real (Set.Iic t)` for any finite
measure `μ`. -/
theorem continuousWithinAt_measureReal_Iic_real (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    ContinuousWithinAt (fun t : ℝ ↦ μ.real (Set.Iic t)) (Set.Ici x) x := by
  refine continuousWithinAt_measureReal_Iic_aux μ Set.Iic (fun _ ↦ measurableSet_Iic)
    (fun _ _ h ↦ Set.Iic_subset_Iic.mpr h) x ?_
  ext y
  simp only [Set.mem_iInter, Set.mem_Iic]
  refine ⟨fun h ↦ ?_, fun h k ↦ ?_⟩
  · have ht : Tendsto (fun k : ℕ ↦ x + 1 / ((k : ℝ) + 1)) atTop (𝓝 (x + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at ht
    exact ge_of_tendsto ht (Eventually.of_forall h)
  · have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith

/-- Coordinatewise right-continuity of `t ↦ H.real (Set.Iic (Function.update x i t))` for any
finite measure `H` on `Fin n → ℝ`. -/
theorem continuousWithinAt_measureReal_Iic_update {n : ℕ} (H : Measure (Fin n → ℝ))
    [IsFiniteMeasure H] (x : Fin n → ℝ) (i : Fin n) :
    ContinuousWithinAt (fun t : ℝ ↦ H.real (Set.Iic (Function.update x i t)))
      (Set.Ici (x i)) (x i) := by
  refine continuousWithinAt_measureReal_Iic_aux H (fun t ↦ Set.Iic (Function.update x i t))
    (fun _ ↦ measurableSet_Iic) (fun a b hab y hy j ↦ ?_) (x i) ?_
  · by_cases hj : j = i
    · subst hj
      simpa using (hy j).trans (by simpa using hab)
    · simpa [hj] using hy j
  · rw [Function.update_eq_self]
    ext y
    simp only [Set.mem_iInter, Set.mem_Iic]
    refine ⟨fun h j ↦ ?_, fun h k j ↦ ?_⟩
    · by_cases hj : j = i
      · subst hj
        have h' : ∀ k : ℕ, y j ≤ x j + 1 / ((k : ℝ) + 1) := fun k ↦ by simpa using h k j
        have ht : Tendsto (fun k : ℕ ↦ x j + 1 / ((k : ℝ) + 1)) atTop (𝓝 (x j + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at ht
        exact ge_of_tendsto ht (Eventually.of_forall h')
      · simpa [hj] using h 0 j
    · by_cases hj : j = i
      · subst hj
        have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        simpa using (h j).trans (le_add_of_nonneg_right hk.le)
      · simpa [hj] using h j

/-- Measurability of the multivariate distribution function `x ↦ H.real (Set.Iic x)` on
`Fin n → ℝ` via decreasing dyadic ceiling approximations. -/
theorem measurable_measureReal_Iic_pi {n : ℕ} (H : Measure (Fin n → ℝ)) [IsFiniteMeasure H] :
    Measurable (fun x : Fin n → ℝ ↦ H.real (Set.Iic x)) := by
  let dyadicCode : ℕ → (Fin n → ℝ) → (Fin n → ℤ) :=
    fun k x i ↦ Int.ceil ((2 : ℝ) ^ k * x i)
  let dyadicCeil : ℕ → (Fin n → ℝ) → (Fin n → ℝ) :=
    fun k x i ↦ (dyadicCode k x i : ℝ) / (2 : ℝ) ^ k
  have hcode_meas (k : ℕ) : Measurable (dyadicCode k) := by
    rw [measurable_pi_iff]
    intro i
    have hm : Measurable (fun u : ℝ ↦ Int.ceil ((2 : ℝ) ^ k * u)) :=
      Monotone.measurable fun a b hab ↦ Int.ceil_mono (by gcongr)
    exact hm.comp (measurable_pi_apply i)
  have happrox_meas (k : ℕ) :
      Measurable (fun x : Fin n → ℝ ↦ H.real (Set.Iic (dyadicCeil k x))) := by
    let g : (Fin n → ℤ) → ℝ := fun q ↦ H.real (Set.Iic fun i ↦ (q i : ℝ) / (2 : ℝ) ^ k)
    change Measurable (g ∘ dyadicCode k)
    exact (Measurable.of_discrete (f := g)).comp (hcode_meas k)
  have hle (k : ℕ) (x : Fin n → ℝ) : x ≤ dyadicCeil k x := fun i ↦ by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [le_div_iff₀ h2, mul_comm]
    exact Int.le_ceil _
  have hanti (x : Fin n → ℝ) : Antitone (fun k : ℕ ↦ dyadicCeil k x) := by
    refine antitone_nat_of_succ_le fun k i ↦ ?_
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h2s : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    dsimp only [dyadicCeil, dyadicCode]
    rw [div_le_div_iff₀ h2s h2]
    have hm : Int.ceil ((2 : ℝ) ^ (k + 1) * x i) ≤ 2 * Int.ceil ((2 : ℝ) ^ k * x i) := by
      rw [Int.ceil_le, Int.cast_mul, Int.cast_ofNat, pow_succ']
      have h1 : (2 : ℝ) ^ k * x i ≤ (Int.ceil ((2 : ℝ) ^ k * x i) : ℝ) := Int.le_ceil _
      linarith
    have hmR : (Int.ceil ((2 : ℝ) ^ (k + 1) * x i) : ℝ) ≤
        2 * (Int.ceil ((2 : ℝ) ^ k * x i) : ℝ) := by exact_mod_cast hm
    rw [pow_succ'] at hmR ⊢
    nlinarith
  have hinter (x : Fin n → ℝ) : (⋂ k : ℕ, Set.Iic (dyadicCeil k x)) = Set.Iic x := by
    ext y
    simp only [Set.mem_iInter, Set.mem_Iic]
    refine ⟨fun h i ↦ ?_, fun h k i ↦ (h i).trans (hle k x i)⟩
    have ht_zero : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (show (1 / 2 : ℝ) < 1 by norm_num)
    have hbound (k : ℕ) : y i ≤ x i + 1 / (2 : ℝ) ^ k := by
      have hk := h k i
      have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hlt : (Int.ceil ((2 : ℝ) ^ k * x i) : ℝ) < (2 : ℝ) ^ k * x i + 1 :=
        Int.ceil_lt_add_one _
      have hceil : dyadicCeil k x i < x i + 1 / (2 : ℝ) ^ k := by
        dsimp only [dyadicCeil, dyadicCode]
        rw [div_lt_iff₀ h2]
        have hmul : (x i + 1 / (2 : ℝ) ^ k) * (2 : ℝ) ^ k = (2 : ℝ) ^ k * x i + 1 := by
          field_simp [h2.ne']
        linarith
      exact hk.trans hceil.le
    have ht : Tendsto (fun k : ℕ ↦ x i + 1 / (2 : ℝ) ^ k) atTop (𝓝 (x i + 0)) :=
      tendsto_const_nhds.add ht_zero
    rw [add_zero] at ht
    exact ge_of_tendsto ht (Eventually.of_forall hbound)
  have htend (x : Fin n → ℝ) :
      Tendsto (fun k : ℕ ↦ H.real (Set.Iic (dyadicCeil k x))) atTop (𝓝 (H.real (Set.Iic x))) := by
    have hm : Tendsto (fun k : ℕ ↦ H (Set.Iic (dyadicCeil k x))) atTop (𝓝 (H (Set.Iic x))) := by
      rw [← hinter x]
      exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
        (fun a b hab ↦ Set.Iic_subset_Iic.mpr (hanti x hab)) ⟨0, measure_ne_top H _⟩
    exact (ENNReal.tendsto_toReal (measure_ne_top H _)).comp hm
  exact measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr htend)

private lemma isPiSystem_Iic_pi (n : ℕ) :
    IsPiSystem (Set.range (Set.Iic : (Fin n → ℝ) → Set (Fin n → ℝ))) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ -
  exact ⟨x ⊓ y, Set.Iic_inter_Iic.symm⟩

private lemma generateFrom_Iic_pi (n : ℕ) :
    MeasurableSpace.generateFrom (Set.range (Set.Iic : (Fin n → ℝ) → Set (Fin n → ℝ))) =
      MeasurableSpace.pi := by
  have hR : MeasurableSpace.generateFrom (Set.range (Set.Iic : ℝ → Set ℝ)) =
      (inferInstance : MeasurableSpace ℝ) :=
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic (α := ℝ))).symm
  have hspan : IsCountablySpanning (Set.range (Set.Iic : ℝ → Set ℝ)) :=
    ⟨fun k : ℕ ↦ Set.Iic (k : ℝ), fun k ↦ ⟨k, rfl⟩, by ext x; simp [exists_nat_ge x]⟩
  have hfam :
      Set.pi Set.univ '' Set.pi Set.univ (fun _ : Fin n ↦ Set.range (Set.Iic : ℝ → Set ℝ)) =
        Set.range (Set.Iic : (Fin n → ℝ) → Set (Fin n → ℝ)) := by
    ext s
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      have hch : ∀ i : Fin n, ∃ x_i : ℝ, Set.Iic x_i = t i := fun i ↦ ht i (Set.mem_univ i)
      choose x hx using hch
      refine ⟨x, ?_⟩
      ext y
      simp only [Set.mem_Iic, Set.mem_univ_pi]
      exact forall_congr' fun i ↦ by rw [← hx i]; rfl
    · rintro ⟨x, rfl⟩
      refine ⟨fun i ↦ Set.Iic (x i), fun i _ ↦ ⟨x i, rfl⟩, ?_⟩
      ext y
      simp
  rw [← hfam]
  exact generateFrom_eq_pi (fun _ ↦ hR) (fun _ ↦ hspan)

/-- Finite-measure uniqueness from lower orthants on `Fin n → ℝ`: two finite measures on
`Fin n → ℝ` agreeing on `Set.Iic x` for all `x` are equal. -/
theorem eq_of_forall_measureReal_Iic_eq_of_isFiniteMeasure {n : ℕ}
    {μ₁ μ₂ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : ∀ x : Fin n → ℝ, μ₁.real (Set.Iic x) = μ₂.real (Set.Iic x)) :
    μ₁ = μ₂ := by
  let u : ℕ → Fin n → ℝ := fun k _ ↦ (k : ℝ)
  have hunion : (⋃ k : ℕ, Set.Iic (u k)) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
    obtain ⟨k, hk⟩ := exists_nat_ge (∑ i : Fin n, max (y i) 0)
    refine ⟨k, fun i ↦ ?_⟩
    have h1 : y i ≤ max (y i) 0 := le_max_left _ _
    have h2 : max (y i) 0 ≤ ∑ j : Fin n, max (y j) 0 :=
      Finset.single_le_sum (fun j _ ↦ le_max_right (y j) 0) (Finset.mem_univ i)
    exact h1.trans (h2.trans hk)
  have huniv : μ₁ Set.univ = μ₂ Set.univ := by
    have hmono : Monotone (fun k : ℕ ↦ Set.Iic (u k)) := fun a b hab y hy i ↦
      (hy i).trans (Nat.cast_le.mpr hab)
    have ht1 : Tendsto (fun k : ℕ ↦ μ₁ (Set.Iic (u k))) atTop (𝓝 (μ₁ Set.univ)) := by
      rw [← hunion]
      exact tendsto_measure_iUnion_atTop hmono
    have ht2 : Tendsto (fun k : ℕ ↦ μ₂ (Set.Iic (u k))) atTop (𝓝 (μ₂ Set.univ)) := by
      rw [← hunion]
      exact tendsto_measure_iUnion_atTop hmono
    have heq : (fun k : ℕ ↦ μ₁ (Set.Iic (u k))) = fun k : ℕ ↦ μ₂ (Set.Iic (u k)) := by
      ext k
      rw [← ofReal_measureReal, ← ofReal_measureReal, h (u k)]
    rw [heq] at ht1
    exact tendsto_nhds_unique ht1 ht2
  refine ext_of_generate_finite (Set.range (Set.Iic : (Fin n → ℝ) → Set (Fin n → ℝ)))
    (generateFrom_Iic_pi n).symm (isPiSystem_Iic_pi n) (fun s hs ↦ ?_) huniv
  rcases hs with ⟨x, rfl⟩
  rw [← ofReal_measureReal, ← ofReal_measureReal, h x]

end MeasureTheory

end
