module

public import PaperLib.MeasureTheory.MeasurableSpace.DoobDynkin
public import PaperLib.Probability.Decision.Admissibility.RaoBlackwell
public import PaperLib.Statistics.Sufficiency.Factorization
public import PaperLib.Statistics.Sufficiency.GaussianCompleteness
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Variance

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Neyman–Fisher Factorization, Strict Rao–Blackwell, and Lehmann–Scheffé UMVUE Theory

Classical statistical estimation theory built on arbitrary measurable spaces under standard Lean
axioms:

1. **Neyman–Fisher Factorization Criterion**: conditional-expectation sufficiency
   (`Statistics.Estim.IsCondExpSufficient`), factorized density families
   (`Statistics.Estim.IsFactorizedFamily`), the forward direction showing that densities factoring
   through a statistic $T$ preserve conditional expectations given $\sigma(T)$, the converse
   direction showing that parameter-free conditional expectations of indicator functions force the
   density to be $\sigma(T)$-measurable almost everywhere, and a bridge from fiber-concentrated
   Markov reconstruction kernels (`ProbabilityTheory.IsSufficientStatistic`) to
   conditional-expectation sufficiency.
2. **Rao–Blackwell Theorem for General, Strictly Convex, and Quadratic Losses**: risk and
   unbiasedness (`Statistics.Estim.estimatorRisk`, `Statistics.Estim.IsUnbiasedFor`),
   Banach-space lower-semicontinuous and continuous convex Rao–Blackwell risk reduction, a general
   strict conditional Jensen equality characterization via the right derivative of a strictly
   convex real function (with no differentiability or boundedness assumptions), strict risk
   reduction for strictly convex losses, and the exact Pythagorean variance drop.
3. **Completeness and Lehmann–Scheffé UMVUE Theorem**: complete statistics
   (`Statistics.Estim.IsCompleteStatistic`) bridged to `ProbabilityTheory.IsCompleteFamily`,
   simultaneous uniform minimum risk across all convex and strictly convex losses
   (`Statistics.Estim.lehmann_scheffe_umvue`), and specialization to variance / MSE.
4. **Non-Vacuity Witnesses**: $n$ i.i.d. $\mathrm{Bernoulli}(p)$ trials for $p \in (0, 1)$
   (factorization, conditional-expectation sufficiency, completeness via polynomial roots, UMVUE
   optimality of the sample mean for all strictly convex losses, and strict variance drop at
   $n = 2$), together with non-completeness of the centered Gaussian scale family.

## Main declarations

- `Statistics.Estim.IsCondExpSufficient`, `Statistics.Estim.IsFactorizedFamily`: conditional
  sufficiency and density factorization definitions.
- `Statistics.Estim.condExp_eq_of_withDensity_comp`, `Statistics.Estim.condExp_eq_of_factorized`,
  `Statistics.Estim.isCondExpSufficient_of_factorized_of_bdd`,
  `Statistics.Estim.factorized_of_condExp_indicator_eq`,
  `Statistics.Estim.isFactorizedFamily_of_condExp_indicator_eq`,
  `Statistics.Estim.isCondExpSufficient_of_fiber_kernel`: Neyman–Fisher factorization and kernel
  bridge.
- `Statistics.Estim.estimatorRisk`, `Statistics.Estim.IsUnbiasedFor`,
  `Statistics.Estim.rao_blackwell_convex_loss`,
  `Statistics.Estim.integral_comp_condExp_eq_iff_of_strictConvexOn`,
  `Statistics.Estim.rao_blackwell_strict_convex_loss`,
  `Statistics.Estim.rao_blackwell_variance_drop`: Rao–Blackwell risk and variance theorems.
- `Statistics.Estim.IsCompleteStatistic`, `Statistics.Estim.lehmann_scheffe_umvue`,
  `Statistics.Estim.lehmann_scheffe_umvue_variance`: completeness and Lehmann–Scheffé UMVUE
  theorems.
- `Statistics.Estim.isFactorizedFamily_bernoulliPi`,
  `Statistics.Estim.isCondExpSufficient_bernoulliPi`,
  `Statistics.Estim.isCompleteStatistic_bernoulliPi`,
  `Statistics.Estim.bernoulliSampleMean_umvue`,
  `Statistics.Estim.bernoulliSampleMean_two_strict_variance_drop`,
  `Statistics.Estim.not_isCompleteStatistic_gaussianReal_zero`: positive and negative witnesses.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators

namespace Statistics.Estim

/-! ### Section 1: Conditional-expectation sufficiency and Neyman–Fisher factorization -/

section Factorization

/-- A statistic $T : \Omega \to S$ is **conditional-expectation sufficient** for a family of
measures $P : \Theta \to \mathrm{Measure}\,\Omega$ if $T$ is measurable and every real-valued
measurable integrable estimator $\delta$ admits a parameter-free measurable function
$g : S \to \mathbb{R}$ such that $\mathbb{E}_{P(\theta)}[\delta \mid \sigma(T)] = g \circ T$
$P(\theta)$-a.e. for all $\theta \in \Theta$. -/
def IsCondExpSufficient {Θ Ω S : Type*} [m₀ : MeasurableSpace Ω] [mS : MeasurableSpace S]
    (P : Θ → Measure Ω) (T : Ω → S) : Prop :=
  Measurable T ∧ ∀ δ : Ω → ℝ, Measurable δ → (∀ θ, Integrable δ (P θ)) →
    ∃ g : S → ℝ, Measurable g ∧
      ∀ θ, (P θ)[δ | MeasurableSpace.comap T mS] =ᵐ[P θ] g ∘ T

/-- Definitional unfolding of `Statistics.Estim.IsCondExpSufficient`. -/
theorem isCondExpSufficient_def {Θ Ω S : Type*} [m₀ : MeasurableSpace Ω]
    [mS : MeasurableSpace S] (P : Θ → Measure Ω) (T : Ω → S) :
    IsCondExpSufficient P T =
      (Measurable T ∧ ∀ δ : Ω → ℝ, Measurable δ → (∀ θ, Integrable δ (P θ)) →
        ∃ g : S → ℝ, Measurable g ∧
          ∀ θ, (P θ)[δ | MeasurableSpace.comap T mS] =ᵐ[P θ] g ∘ T) := by
  unfold IsCondExpSufficient; rfl

/-- Characterization of `Statistics.Estim.IsCondExpSufficient`. -/
@[simp, grind =]
theorem isCondExpSufficient_iff {Θ Ω S : Type*} [m₀ : MeasurableSpace Ω]
    [mS : MeasurableSpace S] {P : Θ → Measure Ω} {T : Ω → S} :
    IsCondExpSufficient P T ↔
      Measurable T ∧ ∀ δ : Ω → ℝ, Measurable δ → (∀ θ, Integrable δ (P θ)) →
        ∃ g : S → ℝ, Measurable g ∧
          ∀ θ, (P θ)[δ | MeasurableSpace.comap T mS] =ᵐ[P θ] g ∘ T :=
  Iff.rfl

/-- A conditional-expectation sufficient statistic is measurable. -/
theorem IsCondExpSufficient.measurable {Θ Ω S : Type*} [m₀ : MeasurableSpace Ω]
    [mS : MeasurableSpace S] {P : Θ → Measure Ω} {T : Ω → S}
    (hT : IsCondExpSufficient P T) : Measurable T :=
  hT.1

/-- Existence of a parameter-free measurable version of the conditional expectation given a
conditional-expectation sufficient statistic. -/
theorem IsCondExpSufficient.exists_version {Θ Ω S : Type*} [m₀ : MeasurableSpace Ω]
    [mS : MeasurableSpace S] {P : Θ → Measure Ω} {T : Ω → S}
    (hT : IsCondExpSufficient P T) {δ : Ω → ℝ} (hδ_meas : Measurable δ)
    (hδ : ∀ θ, Integrable δ (P θ)) :
    ∃ g : S → ℝ, Measurable g ∧
      ∀ θ, (P θ)[δ | MeasurableSpace.comap T mS] =ᵐ[P θ] g ∘ T :=
  hT.2 δ hδ_meas hδ

/-- A dominated family $P : \Theta \to \mathrm{Measure}\,\Omega$ is **factorized** with respect
to a dominating measure $\nu$ and statistic $T : \Omega \to S$ if each density splits as
$dP_\theta / d\nu = (g_\theta \circ T) \cdot h$ with measurable nonnegative factors $g_\theta$
and $h$. -/
def IsFactorizedFamily {Θ Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (ν : Measure Ω) (P : Θ → Measure Ω) (T : Ω → S) : Prop :=
  ∃ (g : Θ → S → ℝ) (h : Ω → ℝ),
    (∀ θ, Measurable (g θ)) ∧ (∀ θ s, 0 ≤ g θ s) ∧
    Measurable h ∧ (∀ ω, 0 ≤ h ω) ∧
    ∀ θ, P θ = ν.withDensity (fun ω ↦ ENNReal.ofReal (g θ (T ω) * h ω))

/-- Definitional unfolding of `Statistics.Estim.IsFactorizedFamily`. -/
theorem isFactorizedFamily_def {Θ Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (ν : Measure Ω) (P : Θ → Measure Ω) (T : Ω → S) :
    IsFactorizedFamily ν P T =
      (∃ (g : Θ → S → ℝ) (h : Ω → ℝ),
        (∀ θ, Measurable (g θ)) ∧ (∀ θ s, 0 ≤ g θ s) ∧
        Measurable h ∧ (∀ ω, 0 ≤ h ω) ∧
        ∀ θ, P θ = ν.withDensity (fun ω ↦ ENNReal.ofReal (g θ (T ω) * h ω))) := by
  unfold IsFactorizedFamily; rfl

/-- Characterization of `Statistics.Estim.IsFactorizedFamily`. -/
@[simp, grind =]
theorem isFactorizedFamily_iff {Θ Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {ν : Measure Ω} {P : Θ → Measure Ω} {T : Ω → S} :
    IsFactorizedFamily ν P T ↔
      ∃ (g : Θ → S → ℝ) (h : Ω → ℝ),
        (∀ θ, Measurable (g θ)) ∧ (∀ θ s, 0 ≤ g θ s) ∧
        Measurable h ∧ (∀ ω, 0 ≤ h ω) ∧
        ∀ θ, P θ = ν.withDensity (fun ω ↦ ENNReal.ofReal (g θ (T ω) * h ω)) :=
  Iff.rfl

private lemma integrable_withDensity_ofReal_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ₀ : Measure Ω} {w f : Ω → ℝ} (hw : Measurable w) (hw_nn : ∀ ω, 0 ≤ w ω) :
    Integrable f (μ₀.withDensity (fun ω ↦ ENNReal.ofReal (w ω))) ↔
      Integrable (fun ω ↦ w ω * f ω) μ₀ := by
  have h1 : (fun ω ↦ ENNReal.ofReal (w ω)) = fun ω ↦ ((w ω).toNNReal : ℝ≥0∞) := by
    ext ω; simp [ENNReal.ofReal]
  rw [h1, integrable_withDensity_iff_integrable_smul hw.real_toNNReal]
  have hcongr : ∀ ω, ((w ω).toNNReal : ℝ≥0) • f ω = w ω * f ω := fun ω ↦ by
    simp [NNReal.smul_def, Real.coe_toNNReal _ (hw_nn ω)]
  exact ⟨fun h ↦ h.congr (ae_of_all _ hcongr),
    fun h ↦ h.congr (ae_of_all _ fun ω ↦ (hcongr ω).symm)⟩

private lemma setIntegral_withDensity_ofReal {Ω : Type*} [MeasurableSpace Ω]
    {μ₀ : Measure Ω} {w f : Ω → ℝ} (hw : Measurable w) (hw_nn : ∀ ω, 0 ≤ w ω)
    {s : Set Ω} (hs : MeasurableSet s) :
    ∫ ω in s, f ω ∂(μ₀.withDensity (fun ω ↦ ENNReal.ofReal (w ω))) =
      ∫ ω in s, w ω * f ω ∂μ₀ := by
  have h1 : (fun ω ↦ ENNReal.ofReal (w ω)) = fun ω ↦ ((w ω).toNNReal : ℝ≥0∞) := by
    ext ω; simp [ENNReal.ofReal]
  rw [h1, setIntegral_withDensity_eq_setIntegral_smul hw.real_toNNReal f hs]
  exact setIntegral_congr_fun hs fun ω _ ↦ by
    simp [NNReal.smul_def, Real.coe_toNNReal _ (hw_nn ω)]

private lemma integral_withDensity_ofReal {Ω : Type*} [MeasurableSpace Ω]
    {μ₀ : Measure Ω} {w f : Ω → ℝ} (hw : Measurable w) (hw_nn : ∀ ω, 0 ≤ w ω) :
    ∫ ω, f ω ∂(μ₀.withDensity (fun ω ↦ ENNReal.ofReal (w ω))) =
      ∫ ω, w ω * f ω ∂μ₀ := by
  simpa only [Measure.restrict_univ] using
    setIntegral_withDensity_ofReal (μ₀ := μ₀) (f := f) hw hw_nn MeasurableSet.univ

private lemma stronglyMeasurable_comap_comp {Ω S : Type*} [mS : MeasurableSpace S]
    {T : Ω → S} {g : S → ℝ} (hg : Measurable g) :
    StronglyMeasurable[MeasurableSpace.comap T mS] (g ∘ T) :=
  (hg.comp (comap_measurable T)).stronglyMeasurable

private lemma withDensity_ofReal_mul {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) {u v : Ω → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hv_nn : ∀ ω, 0 ≤ v ω) :
    ν.withDensity (fun ω ↦ ENNReal.ofReal (u ω * v ω)) =
      (ν.withDensity (fun ω ↦ ENNReal.ofReal (v ω))).withDensity
        (fun ω ↦ ENNReal.ofReal (u ω)) := by
  have hmul : (fun ω ↦ ENNReal.ofReal (u ω * v ω)) =
      (fun ω ↦ ENNReal.ofReal (v ω)) * (fun ω ↦ ENNReal.ofReal (u ω)) := by
    ext ω; simp only [Pi.mul_apply, mul_comm (u ω) (v ω)]; exact ENNReal.ofReal_mul (hv_nn ω)
  rw [hmul, withDensity_mul ν (f := fun ω ↦ ENNReal.ofReal (v ω))
    (g := fun ω ↦ ENNReal.ofReal (u ω))
    (ENNReal.measurable_ofReal.comp hv) (ENNReal.measurable_ofReal.comp hu)]

private lemma isFiniteMeasure_withDensity_ofReal {Ω : Type*} [MeasurableSpace Ω]
    {μ₀ : Measure Ω} {w : Ω → ℝ} (hw_nn : ∀ ω, 0 ≤ w ω) (hw_int : Integrable w μ₀) :
    IsFiniteMeasure (μ₀.withDensity (fun ω ↦ ENNReal.ofReal (w ω))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hw_int.2
  rw [← ofReal_norm, Real.norm_of_nonneg (hw_nn ω)]

private lemma norm_condExp_le_of_bdd {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ₀ : Measure Ω} [IsFiniteMeasure μ₀] (hm : m ≤ m₀) {f : Ω → ℝ} {C : ℝ}
    (hf : Integrable f μ₀) (hf_bdd : ∀ ω, ‖f ω‖ ≤ C) :
    ∀ᵐ ω ∂μ₀, ‖μ₀[f | m] ω‖ ≤ C := by
  have h1 : (fun ω ↦ ‖μ₀[f | m] ω‖) ≤ᵐ[μ₀] μ₀[fun ω ↦ ‖f ω‖ | m] := norm_condExp_le f
  have h2 : μ₀[fun ω ↦ ‖f ω‖ | m] ≤ᵐ[μ₀] μ₀[fun _ ↦ C | m] :=
    condExp_mono hf.norm (integrable_const C) (ae_of_all _ hf_bdd)
  filter_upwards [h1, h2] with ω hω1 hω2
  rw [condExp_const hm C] at hω2
  exact hω1.trans hω2

/-- **Neyman–Fisher Factorization (Forward Direction)**: if $\mu = \mu_0.\mathrm{withDensity}
(\mathrm{ofReal} \circ g \circ T)$ has a density factoring through $T$, then the conditional
expectation of $\delta$ given $\sigma(T)$ under $\mu$ agrees $\mu$-almost everywhere with the
parameter-free conditional expectation under $\mu_0$. -/
theorem condExp_eq_of_withDensity_comp {Ω S : Type*} [m₀ : MeasurableSpace Ω]
    [mS : MeasurableSpace S] {μ₀ : Measure Ω} {T : Ω → S} (hT : Measurable T)
    [SigmaFinite (μ₀.trim hT.comap_le)]
    {g : S → ℝ} (hg : Measurable g) (hg_nn : ∀ s, 0 ≤ g s)
    [SigmaFinite ((μ₀.withDensity (fun ω ↦ ENNReal.ofReal (g (T ω)))).trim hT.comap_le)]
    {δ : Ω → ℝ} (hδ_μ₀ : Integrable δ μ₀)
    (hδ_μ : Integrable δ (μ₀.withDensity (fun ω ↦ ENNReal.ofReal (g (T ω)))))
    (hg_cond : Integrable (fun ω ↦ g (T ω) * μ₀[δ | MeasurableSpace.comap T mS] ω) μ₀) :
    (μ₀.withDensity (fun ω ↦ ENNReal.ofReal (g (T ω))))[δ | MeasurableSpace.comap T mS] =ᵐ[
      μ₀.withDensity (fun ω ↦ ENNReal.ofReal (g (T ω)))]
      μ₀[δ | MeasurableSpace.comap T mS] := by
  have hm : MeasurableSpace.comap T mS ≤ m₀ := hT.comap_le
  have hgT : Measurable (fun ω ↦ g (T ω)) := hg.comp hT
  have hfg_int : Integrable ((g ∘ T) * δ) μ₀ :=
    (integrable_withDensity_ofReal_iff hgT (fun ω ↦ hg_nn (T ω))).mp hδ_μ
  have hcond_int_μ :
      Integrable (μ₀[δ | MeasurableSpace.comap T mS])
        (μ₀.withDensity (fun ω ↦ ENNReal.ofReal (g (T ω)))) :=
    (integrable_withDensity_ofReal_iff hgT (fun ω ↦ hg_nn (T ω))).mpr hg_cond
  have hpull : μ₀[(g ∘ T) * δ | MeasurableSpace.comap T mS] =ᵐ[μ₀]
      (g ∘ T) * μ₀[δ | MeasurableSpace.comap T mS] :=
    condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_comap_comp hg) hfg_int hδ_μ₀
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hδ_μ
    (fun s _ _ ↦ hcond_int_μ.integrableOn) (fun s hs _ ↦ ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  have hs₀ : MeasurableSet[m₀] s := hm s hs
  rw [setIntegral_withDensity_ofReal hgT (fun ω ↦ hg_nn (T ω)) hs₀,
    setIntegral_withDensity_ofReal hgT (fun ω ↦ hg_nn (T ω)) hs₀]
  have hpull_s : ∫ ω in s, g (T ω) * μ₀[δ | MeasurableSpace.comap T mS] ω ∂μ₀ =
      ∫ ω in s, μ₀[(g ∘ T) * δ | MeasurableSpace.comap T mS] ω ∂μ₀ :=
    setIntegral_congr_ae hs₀ (by filter_upwards [hpull] with ω hω _; exact hω.symm)
  rw [hpull_s, setIntegral_condExp hm hfg_int hs]; rfl

/-- Bounded-density corollary of `condExp_eq_of_withDensity_comp`: when the density factor $g$ is
bounded, the integrability condition on $g(T) \cdot \mathbb{E}_{\mu_0}[\delta \mid \sigma(T)]$ is
automatic. -/
theorem condExp_eq_of_withDensity_comp_of_bdd_density {Ω S : Type*} [m₀ : MeasurableSpace Ω]
    [mS : MeasurableSpace S] {μ₀ : Measure Ω} {T : Ω → S} (hT : Measurable T)
    [SigmaFinite (μ₀.trim hT.comap_le)]
    {g : S → ℝ} (hg : Measurable g) (hg_nn : ∀ s, 0 ≤ g s)
    {C : ℝ} (hg_bdd : ∀ s, g s ≤ C)
    [SigmaFinite ((μ₀.withDensity (fun ω ↦ ENNReal.ofReal (g (T ω)))).trim hT.comap_le)]
    {δ : Ω → ℝ} (hδ_μ₀ : Integrable δ μ₀) :
    (μ₀.withDensity (fun ω ↦ ENNReal.ofReal (g (T ω))))[δ | MeasurableSpace.comap T mS] =ᵐ[
      μ₀.withDensity (fun ω ↦ ENNReal.ofReal (g (T ω)))]
      μ₀[δ | MeasurableSpace.comap T mS] := by
  have hgT : Measurable (fun ω ↦ g (T ω)) := hg.comp hT
  have hC_nn : ∀ ω, ‖g (T ω)‖ ≤ C := fun ω ↦ by
    rw [Real.norm_of_nonneg (hg_nn (T ω))]; exact hg_bdd (T ω)
  have hδ_μ : Integrable δ (μ₀.withDensity (fun ω ↦ ENNReal.ofReal (g (T ω)))) :=
    (integrable_withDensity_ofReal_iff hgT (fun ω ↦ hg_nn (T ω))).mpr
      (Integrable.bdd_mul hδ_μ₀ hgT.aestronglyMeasurable (ae_of_all _ hC_nn))
  exact condExp_eq_of_withDensity_comp hT hg hg_nn hδ_μ₀ hδ_μ
    (Integrable.bdd_mul integrable_condExp hgT.aestronglyMeasurable (ae_of_all _ hC_nn))

/-- Bounded-estimator corollary of `condExp_eq_of_withDensity_comp`: for a finite base measure
$\mu_0$ and integrable density $g \circ T$, every bounded measurable estimator $\delta$ has
parameter-free conditional expectation $\mu_0[\delta \mid \sigma(T)]$. -/
theorem condExp_eq_of_withDensity_comp_of_bdd_estimator {Ω S : Type*} [m₀ : MeasurableSpace Ω]
    [mS : MeasurableSpace S] {μ₀ : Measure Ω} [IsFiniteMeasure μ₀]
    {T : Ω → S} (hT : Measurable T)
    {g : S → ℝ} (hg : Measurable g) (hg_nn : ∀ s, 0 ≤ g s)
    (hg_int : Integrable (fun ω ↦ g (T ω)) μ₀)
    {δ : Ω → ℝ} (hδ_meas : AEStronglyMeasurable δ μ₀) {C : ℝ} (hδ_bdd : ∀ ω, ‖δ ω‖ ≤ C) :
    (μ₀.withDensity (fun ω ↦ ENNReal.ofReal (g (T ω))))[δ | MeasurableSpace.comap T mS] =ᵐ[
      μ₀.withDensity (fun ω ↦ ENNReal.ofReal (g (T ω)))]
      μ₀[δ | MeasurableSpace.comap T mS] := by
  have hm : MeasurableSpace.comap T mS ≤ m₀ := hT.comap_le
  have hgT : Measurable (fun ω ↦ g (T ω)) := hg.comp hT
  have := isFiniteMeasure_withDensity_ofReal (fun ω ↦ hg_nn (T ω)) hg_int
  have hδ_μ₀ : Integrable δ μ₀ := Integrable.of_bound hδ_meas C (ae_of_all _ hδ_bdd)
  have hδ_μ : Integrable δ (μ₀.withDensity (fun ω ↦ ENNReal.ofReal (g (T ω)))) := by
    rw [integrable_withDensity_ofReal_iff hgT (fun ω ↦ hg_nn (T ω))]
    have hcomm : (fun ω ↦ g (T ω) * δ ω) = fun ω ↦ δ ω * g (T ω) := by ext ω; ring
    rw [hcomm]; exact Integrable.bdd_mul hg_int hδ_meas (ae_of_all _ hδ_bdd)
  have hg_cond : Integrable (fun ω ↦ g (T ω) * μ₀[δ | MeasurableSpace.comap T mS] ω) μ₀ := by
    have hcomm : (fun ω ↦ g (T ω) * μ₀[δ | MeasurableSpace.comap T mS] ω) =
        fun ω ↦ μ₀[δ | MeasurableSpace.comap T mS] ω * g (T ω) := by ext ω; ring
    rw [hcomm]
    exact Integrable.bdd_mul hg_int (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable
      (norm_condExp_le_of_bdd hm hδ_μ₀ hδ_bdd)
  exact condExp_eq_of_withDensity_comp hT hg hg_nn hδ_μ₀ hδ_μ hg_cond

/-- **Neyman–Fisher Factorization (Factorized-Density Form)**: if $P_\theta$ has density
$(g_\theta \circ T) \cdot h$ with respect to $\nu$ and $\mu_0 = \nu.\mathrm{withDensity}
(\mathrm{ofReal} \circ h)$, then $\mathbb{E}_{P_\theta}[\delta \mid \sigma(T)] =
\mathbb{E}_{\mu_0}[\delta \mid \sigma(T)]$ $P_\theta$-almost everywhere. -/
theorem condExp_eq_of_factorized {Θ Ω S : Type*} [m₀ : MeasurableSpace Ω]
    [mS : MeasurableSpace S] {ν : Measure Ω} {P : Θ → Measure Ω} {T : Ω → S}
    (hT : Measurable T) {g : Θ → S → ℝ} {h : Ω → ℝ}
    (hg : ∀ θ, Measurable (g θ)) (hg_nn : ∀ θ s, 0 ≤ g θ s)
    (hh : Measurable h) (hh_nn : ∀ ω, 0 ≤ h ω)
    (hP : ∀ θ, P θ = ν.withDensity (fun ω ↦ ENNReal.ofReal (g θ (T ω) * h ω)))
    [SigmaFinite ((ν.withDensity (fun ω ↦ ENNReal.ofReal (h ω))).trim hT.comap_le)]
    [∀ θ, SigmaFinite ((P θ).trim hT.comap_le)]
    {δ : Ω → ℝ}
    (hδ_μ₀ : Integrable δ (ν.withDensity (fun ω ↦ ENNReal.ofReal (h ω))))
    (hδ_P : ∀ θ, Integrable δ (P θ))
    (hg_cond : ∀ θ, Integrable
      (fun ω ↦ g θ (T ω) * (ν.withDensity (fun ω ↦ ENNReal.ofReal (h ω)))[δ |
        MeasurableSpace.comap T mS] ω)
      (ν.withDensity (fun ω ↦ ENNReal.ofReal (h ω))))
    (θ : Θ) :
    (P θ)[δ | MeasurableSpace.comap T mS] =ᵐ[P θ]
      (ν.withDensity (fun ω ↦ ENNReal.ofReal (h ω)))[δ | MeasurableSpace.comap T mS] := by
  set μ₀ := ν.withDensity (fun ω ↦ ENNReal.ofReal (h ω))
  have hPθ : P θ = μ₀.withDensity (fun ω ↦ ENNReal.ofReal (g θ (T ω))) :=
    (hP θ).trans (withDensity_ofReal_mul ν ((hg θ).comp hT) hh hh_nn)
  have : SigmaFinite
      ((μ₀.withDensity (fun ω ↦ ENNReal.ofReal (g θ (T ω)))).trim hT.comap_le) := by
    rw [← hPθ]; infer_instance
  have hres := condExp_eq_of_withDensity_comp hT (hg θ) (hg_nn θ) hδ_μ₀
    (hPθ ▸ hδ_P θ) (hg_cond θ)
  rwa [← hPθ] at hres

/-- A factorized family whose base measure $\mu_0 = \nu.\mathrm{withDensity}(\mathrm{ofReal} \circ
h)$ is finite and whose factors $g_\theta$ are bounded (and dominate $\mu_0$ on measurable
integrable estimators) is conditional-expectation sufficient. -/
theorem isCondExpSufficient_of_factorized_of_bdd {Θ Ω S : Type*} [m₀ : MeasurableSpace Ω]
    [mS : MeasurableSpace S] {ν : Measure Ω} {P : Θ → Measure Ω} {T : Ω → S}
    (hT : Measurable T) {g : Θ → S → ℝ} {h : Ω → ℝ}
    (hg : ∀ θ, Measurable (g θ)) (hg_nn : ∀ θ s, 0 ≤ g θ s)
    (hg_bdd : ∀ θ, ∃ C : ℝ, ∀ s, g θ s ≤ C)
    (hh : Measurable h) (hh_nn : ∀ ω, 0 ≤ h ω)
    (hP : ∀ θ, P θ = ν.withDensity (fun ω ↦ ENNReal.ofReal (g θ (T ω) * h ω)))
    [IsFiniteMeasure (ν.withDensity (fun ω ↦ ENNReal.ofReal (h ω)))]
    (hdom : ∀ δ : Ω → ℝ, Measurable δ → (∀ θ, Integrable δ (P θ)) →
      Integrable δ (ν.withDensity (fun ω ↦ ENNReal.ofReal (h ω)))) :
    IsCondExpSufficient P T := by
  refine ⟨hT, fun δ hδ_meas hδ ↦ ?_⟩
  set μ₀ := ν.withDensity (fun ω ↦ ENNReal.ofReal (h ω))
  have hδ_μ₀ : Integrable δ μ₀ := hdom δ hδ_meas hδ
  have hsm : StronglyMeasurable[MeasurableSpace.comap T mS]
      (μ₀[δ | MeasurableSpace.comap T mS]) := stronglyMeasurable_condExp
  obtain ⟨k, hk_meas, hk_eq⟩ :=
    (MeasurableSpace.comap_le_comap_iff_exists_measurable_comp).mp hsm.measurable.comap_le
  refine ⟨k, hk_meas, fun θ ↦ ?_⟩
  obtain ⟨C, hC⟩ := hg_bdd θ
  have hPθ : P θ = μ₀.withDensity (fun ω ↦ ENNReal.ofReal (g θ (T ω))) :=
    (hP θ).trans (withDensity_ofReal_mul ν ((hg θ).comp hT) hh hh_nn)
  have hfin : IsFiniteMeasure (P θ) := by
    rw [hPθ]
    refine isFiniteMeasure_withDensity_ofReal (fun ω ↦ hg_nn θ (T ω)) ?_
    exact Integrable.of_bound ((hg θ).comp hT).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hg_nn θ (T ω))]; exact hC (T ω))
  have : SigmaFinite
      ((μ₀.withDensity (fun ω ↦ ENNReal.ofReal (g θ (T ω)))).trim hT.comap_le) := by
    rw [← hPθ]; infer_instance
  have hres := condExp_eq_of_withDensity_comp_of_bdd_density hT (hg θ) (hg_nn θ) hC hδ_μ₀
  rwa [← hPθ, hk_eq] at hres

/-- **Neyman–Fisher Factorization (Converse Direction — Density Equality)**: if a dominated
family $P_\theta = \mu_0.\mathrm{withDensity}(\mathrm{ofReal} \circ p_\theta)$ over a finite
measure $\mu_0$ has parameter-free conditional expectations of indicator functions given
$\sigma(T)$ agreeing with those under $\mu_0$, then each density $p_\theta$ equals
$\mathbb{E}_{\mu_0}[p_\theta \mid \sigma(T)]$ $\mu_0$-almost everywhere. -/
theorem density_ae_eq_condExp_of_condExp_indicator_eq {Θ Ω S : Type*} [m₀ : MeasurableSpace Ω]
    [mS : MeasurableSpace S] {μ₀ : Measure Ω} [IsFiniteMeasure μ₀]
    {P : Θ → Measure Ω} {T : Ω → S} (hT : Measurable T)
    {p : Θ → Ω → ℝ} (hp_meas : ∀ θ, Measurable (p θ)) (hp_nn : ∀ θ ω, 0 ≤ p θ ω)
    (hp_int : ∀ θ, Integrable (p θ) μ₀)
    (hP : ∀ θ, P θ = μ₀.withDensity (fun ω ↦ ENNReal.ofReal (p θ ω)))
    (hsuff : ∀ θ (A : Set Ω), MeasurableSet A →
      (P θ)[A.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap T mS] =ᵐ[P θ]
        μ₀[A.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap T mS])
    (θ : Θ) :
    p θ =ᵐ[μ₀] μ₀[p θ | MeasurableSpace.comap T mS] := by
  have hm : MeasurableSpace.comap T mS ≤ m₀ := hT.comap_le
  have : IsFiniteMeasure (P θ) :=
    (hP θ).symm ▸ isFiniteMeasure_withDensity_ofReal (hp_nn θ) (hp_int θ)
  refine Integrable.ae_eq_of_forall_setIntegral_eq (p θ)
    (μ₀[p θ | MeasurableSpace.comap T mS]) (hp_int θ) integrable_condExp fun A hA _ ↦ ?_
  set f : Ω → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  have hf_meas : Measurable f := measurable_const.indicator hA
  have hf_bdd : ∀ ω, ‖f ω‖ ≤ 1 := fun ω ↦ by by_cases hω : ω ∈ A <;> simp [f, hω]
  have hf_int : Integrable f μ₀ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ hf_bdd)
  have hcf_sm : StronglyMeasurable[MeasurableSpace.comap T mS]
      (μ₀[f | MeasurableSpace.comap T mS]) := stronglyMeasurable_condExp
  have hcp_sm : StronglyMeasurable[MeasurableSpace.comap T mS]
      (μ₀[p θ | MeasurableSpace.comap T mS]) := stronglyMeasurable_condExp
  have hint_cf_p : Integrable (μ₀[f | MeasurableSpace.comap T mS] * p θ) μ₀ :=
    Integrable.bdd_mul (hp_int θ) (hcf_sm.mono hm).aestronglyMeasurable
      (norm_condExp_le_of_bdd hm hf_int hf_bdd)
  have hint_cp_f : Integrable (μ₀[p θ | MeasurableSpace.comap T mS] * f) μ₀ := by
    have heq : μ₀[p θ | MeasurableSpace.comap T mS] * f =
        f * μ₀[p θ | MeasurableSpace.comap T mS] := by ext ω; simp [mul_comm]
    rw [heq]; exact Integrable.bdd_mul integrable_condExp hf_meas.aestronglyMeasurable
      (ae_of_all _ hf_bdd)
  have hpull1 : μ₀[μ₀[f | MeasurableSpace.comap T mS] * p θ | MeasurableSpace.comap T mS] =ᵐ[μ₀]
      μ₀[f | MeasurableSpace.comap T mS] * μ₀[p θ | MeasurableSpace.comap T mS] :=
    condExp_mul_of_stronglyMeasurable_left hcf_sm hint_cf_p (hp_int θ)
  have hpull2 : μ₀[μ₀[p θ | MeasurableSpace.comap T mS] * f | MeasurableSpace.comap T mS] =ᵐ[μ₀]
      μ₀[p θ | MeasurableSpace.comap T mS] * μ₀[f | MeasurableSpace.comap T mS] :=
    condExp_mul_of_stronglyMeasurable_left hcp_sm hint_cp_f hf_int
  calc ∫ ω in A, p θ ω ∂μ₀
      = ∫ ω, f ω ∂(P θ) := by
          rw [hP θ, integral_withDensity_ofReal (hp_meas θ) (hp_nn θ), ← integral_indicator hA]
          exact integral_congr_ae (ae_of_all _ fun ω ↦ by by_cases hω : ω ∈ A <;> simp [f, hω])
    _ = ∫ ω, μ₀[f | MeasurableSpace.comap T mS] ω ∂(P θ) := by
          rw [← integral_condExp hm]; exact integral_congr_ae (hsuff θ A hA)
    _ = ∫ ω, (μ₀[f | MeasurableSpace.comap T mS] * p θ) ω ∂μ₀ := by
          rw [hP θ, integral_withDensity_ofReal (hp_meas θ) (hp_nn θ)]
          exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [mul_comm])
    _ = ∫ ω, (μ₀[f | MeasurableSpace.comap T mS] *
          μ₀[p θ | MeasurableSpace.comap T mS]) ω ∂μ₀ := by
          rw [← integral_condExp hm]; exact integral_congr_ae hpull1
    _ = ∫ ω, (μ₀[p θ | MeasurableSpace.comap T mS] *
          μ₀[f | MeasurableSpace.comap T mS]) ω ∂μ₀ :=
          integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm _ _)
    _ = ∫ ω, (μ₀[p θ | MeasurableSpace.comap T mS] * f) ω ∂μ₀ := by
          rw [← integral_congr_ae hpull2, integral_condExp hm]
    _ = ∫ ω in A, μ₀[p θ | MeasurableSpace.comap T mS] ω ∂μ₀ := by
          rw [← integral_indicator hA]
          exact integral_congr_ae (ae_of_all _ fun ω ↦ by by_cases hω : ω ∈ A <;> simp [f, hω])

/-- **Neyman–Fisher Factorization (Converse Direction)**: under the hypotheses of
`density_ae_eq_condExp_of_condExp_indicator_eq`, each measure $P_\theta$ has the
$\sigma(T)$-measurable density $\mathbb{E}_{\mu_0}[p_\theta \mid \sigma(T)]$ with respect to
$\mu_0$. -/
theorem factorized_of_condExp_indicator_eq {Θ Ω S : Type*} [m₀ : MeasurableSpace Ω]
    [mS : MeasurableSpace S] {μ₀ : Measure Ω} [IsFiniteMeasure μ₀]
    {P : Θ → Measure Ω} {T : Ω → S} (hT : Measurable T)
    {p : Θ → Ω → ℝ} (hp_meas : ∀ θ, Measurable (p θ)) (hp_nn : ∀ θ ω, 0 ≤ p θ ω)
    (hp_int : ∀ θ, Integrable (p θ) μ₀)
    (hP : ∀ θ, P θ = μ₀.withDensity (fun ω ↦ ENNReal.ofReal (p θ ω)))
    (hsuff : ∀ θ (A : Set Ω), MeasurableSet A →
      (P θ)[A.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap T mS] =ᵐ[P θ]
        μ₀[A.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap T mS])
    (θ : Θ) :
    p θ =ᵐ[μ₀] μ₀[p θ | MeasurableSpace.comap T mS] ∧
      P θ = μ₀.withDensity
        (fun ω ↦ ENNReal.ofReal (μ₀[p θ | MeasurableSpace.comap T mS] ω)) := by
  have hae := density_ae_eq_condExp_of_condExp_indicator_eq hT hp_meas hp_nn hp_int hP hsuff θ
  exact ⟨hae, (hP θ).trans (withDensity_congr_ae (by filter_upwards [hae] with ω hω; rw [hω]))⟩

/-- **Neyman–Fisher Factorization (Converse Direction to `IsFactorizedFamily`)**: combining
`factorized_of_condExp_indicator_eq` with Doob–Dynkin factorization produces explicit nonnegative
measurable functions $g_\theta : S \to \mathbb{R}$ witnessing `IsFactorizedFamily μ₀ P T`. -/
theorem isFactorizedFamily_of_condExp_indicator_eq {Θ Ω S : Type*} [m₀ : MeasurableSpace Ω]
    [mS : MeasurableSpace S] {μ₀ : Measure Ω} [IsFiniteMeasure μ₀]
    {P : Θ → Measure Ω} {T : Ω → S} (hT : Measurable T)
    {p : Θ → Ω → ℝ} (hp_meas : ∀ θ, Measurable (p θ)) (hp_nn : ∀ θ ω, 0 ≤ p θ ω)
    (hp_int : ∀ θ, Integrable (p θ) μ₀)
    (hP : ∀ θ, P θ = μ₀.withDensity (fun ω ↦ ENNReal.ofReal (p θ ω)))
    (hsuff : ∀ θ (A : Set Ω), MeasurableSet A →
      (P θ)[A.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap T mS] =ᵐ[P θ]
        μ₀[A.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap T mS]) :
    IsFactorizedFamily μ₀ P T := by
  classical
  have hex : ∀ θ, ∃ gθ : S → ℝ, Measurable gθ ∧ (∀ s, 0 ≤ gθ s) ∧
      P θ = μ₀.withDensity (fun ω ↦ ENNReal.ofReal (gθ (T ω) * 1)) := fun θ ↦ by
    have hfac := factorized_of_condExp_indicator_eq hT hp_meas hp_nn hp_int hP hsuff θ
    have hsm : StronglyMeasurable[MeasurableSpace.comap T mS]
        (μ₀[p θ | MeasurableSpace.comap T mS]) := stronglyMeasurable_condExp
    obtain ⟨k, hk_meas, hk_eq⟩ :=
      (MeasurableSpace.comap_le_comap_iff_exists_measurable_comp).mp hsm.measurable.comap_le
    refine ⟨fun s ↦ max (k s) 0, hk_meas.max measurable_const, fun s ↦ le_max_right _ _, ?_⟩
    rw [hfac.2]
    refine withDensity_congr_ae ?_
    filter_upwards [hfac.1] with ω hω
    have hkω : k (T ω) = μ₀[p θ | MeasurableSpace.comap T mS] ω := congrFun hk_eq.symm ω
    have hnonneg : 0 ≤ μ₀[p θ | MeasurableSpace.comap T mS] ω := hω ▸ hp_nn θ ω
    simp only [mul_one, hkω, max_eq_left hnonneg]
  choose g hg_meas hg_nn hg_eq using hex
  exact ⟨g, fun _ ↦ 1, hg_meas, hg_nn, measurable_const, fun _ ↦ zero_le_one, hg_eq⟩

/-- The identity statistic is conditional-expectation sufficient for every family of finite
measures. -/
theorem isCondExpSufficient_id {Θ Ω : Type*} [m₀ : MeasurableSpace Ω]
    {P : Θ → Measure Ω} [∀ θ, IsFiniteMeasure (P θ)] :
    IsCondExpSufficient P (id : Ω → Ω) := by
  refine ⟨measurable_id, fun δ hδ_meas hδ ↦ ⟨δ, hδ_meas, fun θ ↦ ?_⟩⟩
  rw [MeasurableSpace.comap_id,
    condExp_of_stronglyMeasurable le_rfl hδ_meas.stronglyMeasurable (hδ θ)]
  rfl

/-- **Bridge from `ProbabilityTheory.IsSufficientStatistic` (Fiber-Concentrated Kernel)**:
if a Markov kernel $\kappa : \mathrm{Kernel}\,S\,\Omega$ reconstructs $P_\theta =
\kappa \circ_m ((P_\theta).\mathrm{map}\,T)$ and is concentrated on fibers of $T$ in the sense
that $\kappa(s)(T^{-1}(A)) = \mathbf{1}_A(s)$ for all $s \in S$ and measurable $A \subseteq S$,
then $T$ is conditional-expectation sufficient for $P$ with version
$g(s) = \int \delta\,d\kappa(s)$. -/
theorem isCondExpSufficient_of_fiber_kernel {Θ Ω S : Type*} [m₀ : MeasurableSpace Ω]
    [mS : MeasurableSpace S] {P : Θ → Measure Ω} [∀ θ, IsFiniteMeasure (P θ)]
    {T : Ω → S} (hT : Measurable T)
    (κ : Kernel S Ω) [IsMarkovKernel κ]
    (hcomp : ∀ θ, κ ∘ₘ ((P θ).map T) = P θ)
    (hfiber : ∀ (s : S) (A : Set S), MeasurableSet A →
      κ s (T ⁻¹' A) = A.indicator (fun _ ↦ (1 : ℝ≥0∞)) s) :
    IsCondExpSufficient P T := by
  refine ⟨hT, fun δ hδ_meas hδ ↦ ?_⟩
  set g : S → ℝ := fun s ↦ ∫ ω, δ ω ∂(κ s)
  have hg_sm : StronglyMeasurable g := hδ_meas.stronglyMeasurable.integral_kernel
  refine ⟨g, hg_sm.measurable, fun θ ↦ ?_⟩
  have hm : MeasurableSpace.comap T mS ≤ m₀ := hT.comap_le
  have hδ_bind : Integrable δ (((P θ).map T).bind κ) := by rw [hcomp θ]; exact hδ θ
  have hg_int : Integrable (g ∘ T) (P θ) :=
    (integrable_map_measure hg_sm.aestronglyMeasurable hT.aemeasurable).mp
      (Measure.integrable_integral_bind κ.measurable hδ_bind)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (hδ θ)
    (fun _ _ _ ↦ hg_int.integrableOn) (fun B hB _ ↦ ?_)
    (stronglyMeasurable_comap_comp hg_sm.measurable).aestronglyMeasurable).symm
  obtain ⟨A, hA, rfl⟩ := hB
  have hTA : MeasurableSet (T ⁻¹' A) := hT hA
  have hlhs : ∫ ω in T ⁻¹' A, g (T ω) ∂(P θ) = ∫ s in A, g s ∂((P θ).map T) :=
    (setIntegral_map hA hg_sm.aestronglyMeasurable hT.aemeasurable).symm
  have hrhs : ∫ ω in T ⁻¹' A, δ ω ∂(P θ) = ∫ s in A, g s ∂((P θ).map T) := by
    rw [← integral_indicator hTA, ← hcomp θ]
    have hind_int : Integrable ((T ⁻¹' A).indicator δ) (κ ∘ₘ ((P θ).map T)) :=
      (hcomp θ ▸ hδ θ).indicator hTA
    rw [Measure.integral_bind (E := ℝ) (K := fun s ↦ κ s) (f := (T ⁻¹' A).indicator δ)
      κ.measurable.aemeasurable hind_int, hcomp θ, ← integral_indicator hA (f := g)]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    by_cases hs : s ∈ A
    · have hmeas_one : κ s (T ⁻¹' A) = 1 := by simpa [hs] using hfiber s A hA
      have hcompl : κ s (T ⁻¹' A)ᶜ = 0 := by
        rw [measure_compl hTA (measure_ne_top (κ s) _), measure_univ, hmeas_one, tsub_self]
      have hae_mem : ∀ᵐ ω ∂(κ s), ω ∈ T ⁻¹' A := by rwa [ae_iff]
      simp only [Set.indicator_of_mem hs, g]
      exact integral_congr_ae (by filter_upwards [hae_mem] with ω hω; simp [hω])
    · have hmeas_zero : κ s (T ⁻¹' A) = 0 := by simpa [hs] using hfiber s A hA
      have hae_nmem : ∀ᵐ ω ∂(κ s), ω ∉ T ⁻¹' A := by
        rw [ae_iff]; simpa only [Classical.not_not, Set.ofPred_mem_eq] using hmeas_zero
      simp only [Set.indicator_of_notMem hs]
      exact integral_eq_zero_of_ae (by filter_upwards [hae_nmem] with ω hω; simp [hω])
  exact hlhs.trans hrhs.symm

/-- Corollary of `isCondExpSufficient_of_fiber_kernel` when the Markov reconstruction kernel
satisfies $T(\omega) = s$ $\kappa(s)$-almost everywhere for every $s \in S$. -/
theorem isCondExpSufficient_of_ae_fiber_kernel {Θ Ω S : Type*} [m₀ : MeasurableSpace Ω]
    [mS : MeasurableSpace S] {P : Θ → Measure Ω} [∀ θ, IsFiniteMeasure (P θ)]
    {T : Ω → S} (hT : Measurable T)
    (κ : Kernel S Ω) [IsMarkovKernel κ]
    (hcomp : ∀ θ, κ ∘ₘ ((P θ).map T) = P θ)
    (hae_fiber : ∀ s : S, ∀ᵐ ω ∂(κ s), T ω = s) :
    IsCondExpSufficient P T := by
  refine isCondExpSufficient_of_fiber_kernel hT κ hcomp fun s A hA ↦ ?_
  by_cases hs : s ∈ A
  · simp only [Set.indicator_of_mem hs]
    have hae_mem : ∀ᵐ ω ∂(κ s), ω ∈ T ⁻¹' A := by
      filter_upwards [hae_fiber s] with ω hω; simpa [hω] using hs
    have hcompl : κ s (T ⁻¹' A)ᶜ = 0 := ae_iff.mp hae_mem
    have htot := measure_add_measure_compl (μ := κ s) (hT hA)
    rw [measure_univ, hcompl, add_zero] at htot; exact htot
  · simp only [Set.indicator_of_notMem hs]
    have hae_nmem : ∀ᵐ ω ∂(κ s), ω ∉ T ⁻¹' A := by
      filter_upwards [hae_fiber s] with ω hω; simpa [hω] using hs
    simpa only [Classical.not_not, Set.ofPred_mem_eq] using ae_iff.mp hae_nmem

end Factorization

/-! ### Section 2: Risk, unbiasedness, strict convex Rao–Blackwell, and variance drop -/

section RaoBlackwell

/-- The frequentist risk of an estimator $\delta : \Omega \to E$ at parameter $\theta \in \Theta$
under loss $L : \Theta \to E \to \mathbb{R}$, defined as $R(\theta, \delta) =
\int L(\theta, \delta(\omega))\,dP_\theta(\omega)$. -/
def estimatorRisk {Θ Ω E : Type*} [MeasurableSpace Ω]
    (P : Θ → Measure Ω) (L : Θ → E → ℝ) (δ : Ω → E) (θ : Θ) : ℝ :=
  ∫ ω, L θ (δ ω) ∂(P θ)

/-- Definitional unfolding of `Statistics.Estim.estimatorRisk`. -/
theorem estimatorRisk_def {Θ Ω E : Type*} [MeasurableSpace Ω]
    (P : Θ → Measure Ω) (L : Θ → E → ℝ) (δ : Ω → E) :
    estimatorRisk P L δ = fun θ ↦ ∫ ω, L θ (δ ω) ∂(P θ) := by
  unfold estimatorRisk; rfl

/-- Evaluation of `Statistics.Estim.estimatorRisk` at a parameter value $\theta$. -/
@[simp, grind =]
theorem estimatorRisk_apply {Θ Ω E : Type*} [MeasurableSpace Ω]
    (P : Θ → Measure Ω) (L : Θ → E → ℝ) (δ : Ω → E) (θ : Θ) :
    estimatorRisk P L δ θ = ∫ ω, L θ (δ ω) ∂(P θ) := by
  unfold estimatorRisk; rfl

/-- An estimator $\delta : \Omega \to E$ is **unbiased** for an estimand $\gamma : \Theta \to E$
under $P : \Theta \to \mathrm{Measure}\,\Omega$ if $\int \delta\,dP_\theta = \gamma(\theta)$
for every $\theta \in \Theta$. -/
def IsUnbiasedFor {Θ Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Θ → Measure Ω) (γ : Θ → E) (δ : Ω → E) : Prop :=
  ∀ θ, ∫ ω, δ ω ∂(P θ) = γ θ

/-- Definitional unfolding of `Statistics.Estim.IsUnbiasedFor`. -/
theorem isUnbiasedFor_def {Θ Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Θ → Measure Ω) (γ : Θ → E) (δ : Ω → E) :
    IsUnbiasedFor P γ δ = (∀ θ, ∫ ω, δ ω ∂(P θ) = γ θ) := by
  unfold IsUnbiasedFor; rfl

/-- Characterization of `Statistics.Estim.IsUnbiasedFor`. -/
@[simp, grind =]
theorem isUnbiasedFor_iff {Θ Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Θ → Measure Ω} {γ : Θ → E} {δ : Ω → E} :
    IsUnbiasedFor P γ δ ↔ ∀ θ, ∫ ω, δ ω ∂(P θ) = γ θ :=
  Iff.rfl

/-- Conditioning an unbiased estimator on a sub-$\sigma$-algebra preserves unbiasedness by the
tower property. -/
theorem IsUnbiasedFor.condExp {Θ Ω E : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Θ → Measure Ω} (hm : m ≤ m₀) [∀ θ, SigmaFinite ((P θ).trim hm)]
    {γ : Θ → E} {δ δ_rb : Ω → E} (hunb : IsUnbiasedFor P γ δ)
    (hrb : ∀ θ, δ_rb =ᵐ[P θ] (P θ)[δ | m]) :
    IsUnbiasedFor P γ δ_rb := fun θ ↦ by
  rw [integral_congr_ae (hrb θ), ProbabilityTheory.integral_condExp_eq hm δ, hunb θ]

/-- **Rao–Blackwell Theorem (Banach-Space Lower-Semicontinuous Convex Loss)**: conditioning an
estimator $\delta : \Omega \to E$ on a measurable statistic $T : \Omega \to S$ preserves
unbiasedness and weakly reduces risk for every lower-semicontinuous convex loss $L(\theta, \cdot)$
at every $\theta \in \Theta$. -/
theorem rao_blackwell_convex_loss {Θ Ω S E : Type*} [m₀ : MeasurableSpace Ω]
    [mS : MeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Θ → Measure Ω} {T : Ω → S} (hT : Measurable T)
    [∀ θ, SigmaFinite ((P θ).trim hT.comap_le)]
    {γ : Θ → E} {L : Θ → E → ℝ}
    (hcvx : ∀ θ, ConvexOn ℝ Set.univ (L θ)) (hlsc : ∀ θ, LowerSemicontinuous (L θ))
    {δ δ_rb : Ω → E} (hδ : ∀ θ, Integrable δ (P θ))
    (hLδ : ∀ θ, Integrable (L θ ∘ δ) (P θ)) (hLrb : ∀ θ, Integrable (L θ ∘ δ_rb) (P θ))
    (hrb : ∀ θ, δ_rb =ᵐ[P θ] (P θ)[δ | MeasurableSpace.comap T mS]) :
    (IsUnbiasedFor P γ δ → IsUnbiasedFor P γ δ_rb) ∧
      ∀ θ, estimatorRisk P L δ_rb θ ≤ estimatorRisk P L δ θ := by
  refine ⟨fun hunb ↦ hunb.condExp hT.comap_le hrb, fun θ ↦ ?_⟩
  have hcond_eq : estimatorRisk P L δ_rb θ =
      ∫ ω, L θ ((P θ)[δ | MeasurableSpace.comap T mS] ω) ∂(P θ) := by
    rw [estimatorRisk_apply]
    exact integral_congr_ae (by filter_upwards [hrb θ] with ω hω; rw [hω])
  have hLcond : Integrable (L θ ∘ (P θ)[δ | MeasurableSpace.comap T mS]) (P θ) :=
    (hLrb θ).congr (by filter_upwards [hrb θ] with ω hω; simp only [Function.comp_apply, hω])
  rw [hcond_eq, estimatorRisk_apply]
  exact ProbabilityTheory.integral_comp_condExp_le hT.comap_le (hδ θ) (hcvx θ) (hlsc θ)
    (hLδ θ) hLcond

/-- **Rao–Blackwell Theorem (Banach-Space Continuous Convex Loss)**: specialization of
`rao_blackwell_convex_loss` to continuous convex losses. -/
theorem rao_blackwell_continuous_convex_loss {Θ Ω S E : Type*} [m₀ : MeasurableSpace Ω]
    [mS : MeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Θ → Measure Ω} {T : Ω → S} (hT : Measurable T)
    [∀ θ, SigmaFinite ((P θ).trim hT.comap_le)]
    {γ : Θ → E} {L : Θ → E → ℝ}
    (hcvx : ∀ θ, ConvexOn ℝ Set.univ (L θ)) (hcont : ∀ θ, Continuous (L θ))
    {δ δ_rb : Ω → E} (hδ : ∀ θ, Integrable δ (P θ))
    (hLδ : ∀ θ, Integrable (L θ ∘ δ) (P θ)) (hLrb : ∀ θ, Integrable (L θ ∘ δ_rb) (P θ))
    (hrb : ∀ θ, δ_rb =ᵐ[P θ] (P θ)[δ | MeasurableSpace.comap T mS]) :
    (IsUnbiasedFor P γ δ → IsUnbiasedFor P γ δ_rb) ∧
      ∀ θ, estimatorRisk P L δ_rb θ ≤ estimatorRisk P L δ θ :=
  rao_blackwell_convex_loss hT hcvx (fun θ ↦ (hcont θ).lowerSemicontinuous) hδ hLδ hLrb hrb

/-- Right derivative of a convex function $L : \mathbb{R} \to \mathbb{R}$ as the infimum of
right-hand difference quotients. -/
private def rightSlope (L : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf ((fun y ↦ (L y - L x) / (y - x)) '' Set.Ioi x)

private lemma rightSlope_bddBelow {L : ℝ → ℝ} (hL : StrictConvexOn ℝ Set.univ L) (x : ℝ) :
    BddBelow ((fun y ↦ (L y - L x) / (y - x)) '' Set.Ioi x) := by
  refine ⟨(L (x - 1) - L x) / ((x - 1) - x), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (hL.secant_strict_mono (mem_univ x) (mem_univ (x - 1)) (mem_univ y)
    (by linarith) (ne_of_gt (mem_Ioi.mp hy)) (by linarith [mem_Ioi.mp hy])).le

private lemma rightSlope_lt_secant_right {L : ℝ → ℝ} (hL : StrictConvexOn ℝ Set.univ L)
    {x y : ℝ} (hxy : x < y) :
    rightSlope L x < (L y - L x) / (y - x) :=
  lt_of_le_of_lt
    (csInf_le (rightSlope_bddBelow hL x) ⟨(x + y) / 2, mem_Ioi.mpr (by linarith), rfl⟩)
    (hL.secant_strict_mono (mem_univ x) (mem_univ ((x + y) / 2)) (mem_univ y)
      (ne_of_gt (by linarith : x < (x + y) / 2)) (ne_of_gt hxy) (by linarith))

private lemma secant_left_lt_rightSlope {L : ℝ → ℝ} (hL : StrictConvexOn ℝ Set.univ L)
    {x y : ℝ} (hyx : y < x) :
    (L y - L x) / (y - x) < rightSlope L x := by
  refine lt_of_lt_of_le
    (hL.secant_strict_mono (mem_univ x) (mem_univ y) (mem_univ ((y + x) / 2))
      (ne_of_lt hyx) (ne_of_lt (by linarith)) (by linarith))
    (le_csInf ⟨(L (x + 1) - L x) / ((x + 1) - x), x + 1, by simp, rfl⟩ ?_)
  rintro _ ⟨z, hz, rfl⟩
  have hxz : x < z := mem_Ioi.mp hz
  exact (hL.secant_strict_mono (mem_univ x) (mem_univ ((y + x) / 2)) (mem_univ z)
    (ne_of_lt (by linarith)) (ne_of_gt hxz) (by linarith)).le

private lemma rightSlope_strictMono {L : ℝ → ℝ} (hL : StrictConvexOn ℝ Set.univ L) :
    StrictMono (rightSlope L) := fun x₁ x₂ h12 ↦ by
  have h1 := rightSlope_lt_secant_right hL h12
  have h2 := secant_left_lt_rightSlope hL h12
  have hsym : (L x₂ - L x₁) / (x₂ - x₁) = (L x₁ - L x₂) / (x₁ - x₂) := by
    field_simp [sub_ne_zero.mpr (ne_of_gt h12), sub_ne_zero.mpr (ne_of_lt h12)]; ring
  linarith

private lemma strict_supporting_line {L : ℝ → ℝ} (hL : StrictConvexOn ℝ Set.univ L)
    (x y : ℝ) :
    L x + rightSlope L x * (y - x) ≤ L y ∧
      (y ≠ x → L x + rightSlope L x * (y - x) < L y) := by
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · have hneg : y - x < 0 := sub_neg.mpr hyx
    have hmul := mul_lt_mul_of_neg_right (secant_left_lt_rightSlope hL hyx) hneg
    rw [div_mul_cancel₀ _ (ne_of_lt hneg)] at hmul
    exact ⟨by linarith, fun _ ↦ by linarith⟩
  · exact ⟨by simp, fun h ↦ absurd rfl h⟩
  · have hpos : 0 < y - x := sub_pos.mpr hxy
    have hmul := mul_lt_mul_of_pos_right (rightSlope_lt_secant_right hL hxy) hpos
    rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at hmul
    exact ⟨by linarith, fun _ ↦ by linarith⟩

/-- **Strict Conditional Jensen Equality Characterization**: for any strictly convex real function
$L : \mathbb{R} \to \mathbb{R}$ (with no extra differentiability or boundedness assumptions),
equality $\int L(\mathbb{E}_\mu[\delta \mid m])\,d\mu = \int L(\delta)\,d\mu$ holds if and only
if $\delta = \mathbb{E}_\mu[\delta \mid m]$ $\mu$-almost everywhere. -/
theorem integral_comp_condExp_eq_iff_of_strictConvexOn {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {δ : Ω → ℝ} (hδ : Integrable δ μ) {L : ℝ → ℝ} (hL : StrictConvexOn ℝ Set.univ L)
    (hLδ : Integrable (L ∘ δ) μ) (hLcond : Integrable (L ∘ μ[δ | m]) μ) :
    ∫ ω, L (μ[δ | m] ω) ∂μ = ∫ ω, L (δ ω) ∂μ ↔ δ =ᵐ[μ] μ[δ | m] := by
  constructor
  · intro heq
    have hL_cont : Continuous L := by
      have h := hL.convexOn.continuousOn_interior; rw [interior_univ] at h
      exact continuousOn_univ.mp h
    have hs_mono : Monotone (rightSlope L) := (rightSlope_strictMono hL).monotone
    have hs_meas : Measurable (rightSlope L) := hs_mono.measurable
    set Y : Ω → ℝ := μ[δ | m]
    set D : Ω → ℝ := fun ω ↦ L (δ ω) - L (Y ω) - rightSlope L (Y ω) * (δ ω - Y ω)
    have hY_sm : StronglyMeasurable[m] Y := stronglyMeasurable_condExp
    have hY_int : Integrable Y μ := integrable_condExp
    have hD_nn : ∀ ω, 0 ≤ D ω := fun ω ↦ by
      have := (strict_supporting_line hL (Y ω) (δ ω)).1; dsimp only [D]; linarith
    have hD_zero_iff : ∀ ω, D ω = 0 ↔ δ ω = Y ω := fun ω ↦
      ⟨fun h0 ↦ by_contra fun hne ↦ by
          have := (strict_supporting_line hL (Y ω) (δ ω)).2 hne; dsimp only [D] at h0; linarith,
       fun hxy ↦ by dsimp only [D]; rw [hxy]; ring⟩
    have hjensen : L ∘ Y ≤ᵐ[μ] μ[L ∘ δ | m] :=
      ProbabilityTheory.map_condExp_le_ae hm hδ hL.convexOn hL_cont.lowerSemicontinuous hLδ
    have hae_n : ∀ n : ℕ, ∀ᵐ ω ∂μ, |Y ω| ≤ (n : ℝ) → D ω = 0 := fun n ↦ by
      set A : Set Ω := {ω | |Y ω| ≤ (n : ℝ)}
      have hA_m : MeasurableSet[m] A :=
        measurableSet_le (continuous_abs.measurable.comp hY_sm.measurable) measurable_const
      have hA₀ : MeasurableSet[m₀] A := hm A hA_m
      set φ : Ω → ℝ := A.indicator (rightSlope L ∘ Y)
      have hφ_sm : StronglyMeasurable[m] φ :=
        (hs_meas.comp hY_sm.measurable).stronglyMeasurable.indicator hA_m
      set C : ℝ := max |rightSlope L (-(n : ℝ))| |rightSlope L (n : ℝ)|
      have hφ_bdd : ∀ ω, ‖φ ω‖ ≤ C := fun ω ↦ by
        by_cases hω : ω ∈ A
        · simp only [φ, Set.indicator_of_mem hω, Function.comp_apply, Real.norm_eq_abs, abs_le]
          exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans
              (hs_mono (abs_le.mp hω).1)),
            (hs_mono (abs_le.mp hω).2).trans ((le_abs_self _).trans (le_max_right _ _))⟩
        · simp only [φ, Set.indicator_of_notMem hω, norm_zero]
          exact le_trans (abs_nonneg _) (le_max_left _ _)
      have hφδ_int : Integrable (φ * δ) μ :=
        Integrable.bdd_mul hδ (hφ_sm.mono hm).aestronglyMeasurable (ae_of_all _ hφ_bdd)
      have hφY_int : Integrable (φ * Y) μ :=
        Integrable.bdd_mul hY_int (hφ_sm.mono hm).aestronglyMeasurable (ae_of_all _ hφ_bdd)
      have hpull : μ[φ * δ | m] =ᵐ[μ] φ * Y :=
        condExp_mul_of_stronglyMeasurable_left hφ_sm hφδ_int hδ
      have hlin_zero : ∫ ω in A, rightSlope L (Y ω) * (δ ω - Y ω) ∂μ = 0 := by
        have h1 : ∫ ω in A, rightSlope L (Y ω) * (δ ω - Y ω) ∂μ =
            ∫ ω, ((φ * δ) ω - (φ * Y) ω) ∂μ := by
          rw [← integral_indicator hA₀]
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          by_cases hω : ω ∈ A
          · simp only [Set.indicator_of_mem hω, φ, Pi.mul_apply, Function.comp_apply]; ring
          · simp only [Set.indicator_of_notMem hω, φ, Pi.mul_apply]; ring
        rw [h1, integral_sub hφδ_int hφY_int]
        exact sub_eq_zero.mpr (by rw [← integral_condExp hm]; exact integral_congr_ae hpull)
      have h1_int : IntegrableOn (fun ω ↦ L (δ ω) - L (Y ω)) A μ :=
        (hLδ.sub hLcond).integrableOn
      have h2_int : IntegrableOn (fun ω ↦ rightSlope L (Y ω) * (δ ω - Y ω)) A μ :=
        (hφδ_int.sub hφY_int).integrableOn.congr_fun (fun ω hω ↦ by
          simp only [Pi.sub_apply, Pi.mul_apply, φ, Set.indicator_of_mem hω,
            Function.comp_apply]; ring) hA₀
      have hD_eq_A : ∫ ω in A, D ω ∂μ = ∫ ω in A, (L (δ ω) - L (Y ω)) ∂μ := by
        change ∫ ω in A, ((L (δ ω) - L (Y ω)) - rightSlope L (Y ω) * (δ ω - Y ω)) ∂μ = _
        rw [integral_sub h1_int h2_int, hlin_zero, sub_zero]
      have hA_nonneg : 0 ≤ ∫ ω in A, (L (δ ω) - L (Y ω)) ∂μ :=
        hD_eq_A ▸ setIntegral_nonneg hA₀ fun ω _ ↦ hD_nn ω
      have hAc_nonneg : 0 ≤ ∫ ω in Aᶜ, (L (δ ω) - L (Y ω)) ∂μ := by
        have hle : ∫ ω in Aᶜ, L (Y ω) ∂μ ≤ ∫ ω in Aᶜ, μ[L ∘ δ | m] ω ∂μ :=
          setIntegral_mono_ae_restrict hLcond.integrableOn integrable_condExp.integrableOn
            (ae_restrict_of_ae hjensen)
        rw [setIntegral_condExp hm hLδ hA_m.compl] at hle
        change 0 ≤ ∫ ω in Aᶜ, ((L ∘ δ) ω - (L ∘ Y) ω) ∂μ
        rw [integral_sub hLδ.integrableOn hLcond.integrableOn]
        simp only [Function.comp_apply] at hle ⊢; linarith
      have hsum_zero : ∫ ω in A, (L (δ ω) - L (Y ω)) ∂μ +
          ∫ ω in Aᶜ, (L (δ ω) - L (Y ω)) ∂μ = 0 := by
        change ∫ ω in A, (L ∘ δ - L ∘ Y) ω ∂μ + ∫ ω in Aᶜ, (L ∘ δ - L ∘ Y) ω ∂μ = 0
        rw [integral_add_compl hA₀ (hLδ.sub hLcond)]
        change ∫ ω, ((L ∘ δ) ω - (L ∘ Y) ω) ∂μ = 0
        rw [integral_sub hLδ hLcond]; simp only [Function.comp_apply]; linarith
      exact (ae_restrict_iff' hA₀).mp
        ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hD_nn) (h1_int.sub h2_int)).mp
          (by rw [hD_eq_A]; linarith))
    filter_upwards [ae_all_iff.mpr hae_n] with ω hω
    obtain ⟨n, hn⟩ := exists_nat_ge |Y ω|
    exact (hD_zero_iff ω).mp (hω n hn)
  · intro hae; exact integral_congr_ae (by filter_upwards [hae] with ω hω; rw [hω])

/-- Necessary and sufficient condition for risk equality in real-valued Rao–Blackwellization under
any strictly convex loss $L(\theta, \cdot)$. -/
theorem rao_blackwell_strict_convex_eq_iff {Θ Ω S : Type*} [m₀ : MeasurableSpace Ω]
    [mS : MeasurableSpace S] {P : Θ → Measure Ω} {T : Ω → S} (hT : Measurable T)
    [∀ θ, SigmaFinite ((P θ).trim hT.comap_le)]
    {L : Θ → ℝ → ℝ} (hL : ∀ θ, StrictConvexOn ℝ Set.univ (L θ))
    {δ δ_rb : Ω → ℝ} (hδ : ∀ θ, Integrable δ (P θ))
    (hLδ : ∀ θ, Integrable (L θ ∘ δ) (P θ)) (hLrb : ∀ θ, Integrable (L θ ∘ δ_rb) (P θ))
    (hrb : ∀ θ, δ_rb =ᵐ[P θ] (P θ)[δ | MeasurableSpace.comap T mS]) (θ : Θ) :
    estimatorRisk P L δ_rb θ = estimatorRisk P L δ θ ↔ δ =ᵐ[P θ] δ_rb := by
  have hcond_eq : estimatorRisk P L δ_rb θ =
      ∫ ω, L θ ((P θ)[δ | MeasurableSpace.comap T mS] ω) ∂(P θ) := by
    rw [estimatorRisk_apply]
    exact integral_congr_ae (by filter_upwards [hrb θ] with ω hω; rw [hω])
  have hLcond : Integrable (L θ ∘ (P θ)[δ | MeasurableSpace.comap T mS]) (P θ) :=
    (hLrb θ).congr (by filter_upwards [hrb θ] with ω hω; simp only [Function.comp_apply, hω])
  rw [hcond_eq, estimatorRisk_apply,
    integral_comp_condExp_eq_iff_of_strictConvexOn hT.comap_le (hδ θ) (hL θ) (hLδ θ) hLcond]
  exact ⟨fun h ↦ h.trans (hrb θ).symm, fun h ↦ h.trans (hrb θ)⟩

/-- **Strict Convex-Loss Rao–Blackwell Theorem**: for any strictly convex real loss
$L(\theta, \cdot)$, Rao–Blackwellization weakly reduces risk at every $\theta \in \Theta$ and
**strictly** reduces risk whenever $\delta$ does not already agree with its conditional expectation
$P(\theta)$-almost everywhere. -/
theorem rao_blackwell_strict_convex_loss {Θ Ω S : Type*} [m₀ : MeasurableSpace Ω]
    [mS : MeasurableSpace S] {P : Θ → Measure Ω} {T : Ω → S} (hT : Measurable T)
    [∀ θ, SigmaFinite ((P θ).trim hT.comap_le)]
    {γ : Θ → ℝ} {L : Θ → ℝ → ℝ} (hL : ∀ θ, StrictConvexOn ℝ Set.univ (L θ))
    {δ δ_rb : Ω → ℝ} (hδ : ∀ θ, Integrable δ (P θ))
    (hLδ : ∀ θ, Integrable (L θ ∘ δ) (P θ)) (hLrb : ∀ θ, Integrable (L θ ∘ δ_rb) (P θ))
    (hrb : ∀ θ, δ_rb =ᵐ[P θ] (P θ)[δ | MeasurableSpace.comap T mS]) :
    (IsUnbiasedFor P γ δ → IsUnbiasedFor P γ δ_rb) ∧
      (∀ θ, estimatorRisk P L δ_rb θ ≤ estimatorRisk P L δ θ) ∧
      (∀ θ, ¬ (δ =ᵐ[P θ] δ_rb) → estimatorRisk P L δ_rb θ < estimatorRisk P L δ θ) := by
  have hcont : ∀ θ, Continuous (L θ) := fun θ ↦ by
    have h := (hL θ).convexOn.continuousOn_interior; rw [interior_univ] at h
    exact continuousOn_univ.mp h
  have hrb_base := rao_blackwell_continuous_convex_loss (γ := γ) hT
    (fun θ ↦ (hL θ).convexOn) hcont hδ hLδ hLrb hrb
  refine ⟨hrb_base.1, hrb_base.2, fun θ hne ↦ lt_of_le_of_ne (hrb_base.2 θ) fun heq ↦
    hne ((rao_blackwell_strict_convex_eq_iff hT hL hδ hLδ hLrb hrb θ).mp heq)⟩

/-- **Rao–Blackwell Variance / MSE Drop**: for a square-integrable real estimator $\delta$ and its
Rao–Blackwellization $\delta_{\mathrm{rb}} = \mathbb{E}_{P(\theta)}[\delta \mid \sigma(T)]$,
the variance satisfies the exact Pythagorean decomposition
$\mathrm{Var}_{P(\theta)}(\delta) = \mathrm{Var}_{P(\theta)}(\delta_{\mathrm{rb}}) +
\int (\delta - \delta_{\mathrm{rb}})^2\,dP_\theta$, hence
$\mathrm{Var}_{P(\theta)}(\delta_{\mathrm{rb}}) \le \mathrm{Var}_{P(\theta)}(\delta)$ with strict
drop if and only if $\neg(\delta = \delta_{\mathrm{rb}}\text{ }P(\theta)\text{-a.e.})$. -/
theorem rao_blackwell_variance_drop {Θ Ω S : Type*} [m₀ : MeasurableSpace Ω]
    [mS : MeasurableSpace S] {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {T : Ω → S} (hT : Measurable T)
    {δ δ_rb : Ω → ℝ} (hδ : ∀ θ, MemLp δ 2 (P θ))
    (hrb : ∀ θ, δ_rb =ᵐ[P θ] (P θ)[δ | MeasurableSpace.comap T mS]) (θ : Θ) :
    ProbabilityTheory.variance δ (P θ) =
      ProbabilityTheory.variance δ_rb (P θ) + ∫ ω, (δ ω - δ_rb ω) ^ 2 ∂(P θ) ∧
    ProbabilityTheory.variance δ_rb (P θ) ≤ ProbabilityTheory.variance δ (P θ) ∧
    (ProbabilityTheory.variance δ_rb (P θ) < ProbabilityTheory.variance δ (P θ) ↔
      ¬ (δ =ᵐ[P θ] δ_rb)) := by
  have hm : MeasurableSpace.comap T mS ≤ m₀ := hT.comap_le
  have hmean_rb : ∫ ω, δ_rb ω ∂(P θ) = ∫ ω, δ ω ∂(P θ) := by
    rw [integral_congr_ae (hrb θ), ProbabilityTheory.integral_condExp_eq hm δ]
  have hvar_δ : ProbabilityTheory.variance δ (P θ) =
      ∫ ω, ‖δ ω - ∫ x, δ x ∂(P θ)‖ ^ 2 ∂(P θ) := by
    rw [ProbabilityTheory.variance_eq_integral (hδ θ).aestronglyMeasurable.aemeasurable]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hvar_rb : ProbabilityTheory.variance δ_rb (P θ) =
      ∫ ω, ‖(P θ)[δ | MeasurableSpace.comap T mS] ω - ∫ x, δ x ∂(P θ)‖ ^ 2 ∂(P θ) := by
    rw [ProbabilityTheory.variance_eq_integral
      ((stronglyMeasurable_condExp.mono hm).aestronglyMeasurable.congr (hrb θ).symm).aemeasurable,
      hmean_rb]
    exact integral_congr_ae (by filter_upwards [hrb θ] with ω hω; rw [hω, Real.norm_eq_abs, sq_abs])
  have hdiff_eq : ∫ ω, (δ ω - δ_rb ω) ^ 2 ∂(P θ) =
      ∫ ω, ‖δ ω - (P θ)[δ | MeasurableSpace.comap T mS] ω‖ ^ 2 ∂(P θ) :=
    integral_congr_ae (by filter_upwards [hrb θ] with ω hω; rw [hω, Real.norm_eq_abs, sq_abs])
  have hle : ProbabilityTheory.variance δ_rb (P θ) ≤ ProbabilityTheory.variance δ (P θ) := by
    rw [hvar_δ, hvar_rb]
    exact ProbabilityTheory.integral_norm_condExp_sub_sq_le hm (hδ θ) (∫ x, δ x ∂(P θ))
  have heq_iff : ProbabilityTheory.variance δ_rb (P θ) = ProbabilityTheory.variance δ (P θ) ↔
      δ =ᵐ[P θ] δ_rb := by
    rw [hvar_δ, hvar_rb, ProbabilityTheory.integral_norm_condExp_sub_sq_eq_iff hm (hδ θ)]
    exact ⟨fun h ↦ h.trans (hrb θ).symm, fun h ↦ h.trans (hrb θ)⟩
  refine ⟨by rw [hvar_δ, hvar_rb, hdiff_eq]; exact
    ProbabilityTheory.integral_norm_sub_sq_eq_add_condExp hm (hδ θ) (∫ x, δ x ∂(P θ)),
    hle, ⟨fun hlt hae ↦ (ne_of_lt hlt) (heq_iff.mpr hae),
      fun hne ↦ lt_of_le_of_ne hle (fun heq ↦ hne (heq_iff.mp heq))⟩⟩

end RaoBlackwell

/-! ### Section 3: Completeness and Lehmann–Scheffé UMVUE theorem -/

section LehmannScheffe

/-- A statistic $T : \Omega \to S$ is **complete** for a family $P : \Theta \to \mathrm{Measure}\,
\Omega$ if the induced pushforward family $\theta \mapsto (P_\theta)_* T$ is complete in the sense
of `ProbabilityTheory.IsCompleteFamily`. -/
def IsCompleteStatistic {Θ Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Θ → Measure Ω) (T : Ω → S) : Prop :=
  ProbabilityTheory.IsCompleteFamily (fun θ ↦ (P θ).map T)

/-- Definitional unfolding of `Statistics.Estim.IsCompleteStatistic`. -/
theorem isCompleteStatistic_def {Θ Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Θ → Measure Ω) (T : Ω → S) :
    IsCompleteStatistic P T = ProbabilityTheory.IsCompleteFamily (fun θ ↦ (P θ).map T) := by
  unfold IsCompleteStatistic; rfl

/-- Characterization of `Statistics.Estim.IsCompleteStatistic`. -/
@[simp, grind =]
theorem isCompleteStatistic_iff {Θ Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Θ → Measure Ω} {T : Ω → S} :
    IsCompleteStatistic P T ↔
      ∀ g : S → ℝ, (∀ θ, Integrable g ((P θ).map T)) →
        (∀ θ, ∫ s, g s ∂((P θ).map T) = 0) → ∀ θ, g =ᵐ[(P θ).map T] 0 := by
  rw [isCompleteStatistic_def, ProbabilityTheory.isCompleteFamily_iff]

/-- Equivalence between `Statistics.Estim.IsCompleteStatistic` and
`ProbabilityTheory.IsCompleteFamily` on the pushforward family. -/
theorem isCompleteStatistic_iff_isCompleteFamily {Θ Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P : Θ → Measure Ω} {T : Ω → S} :
    IsCompleteStatistic P T ↔ ProbabilityTheory.IsCompleteFamily (fun θ ↦ (P θ).map T) :=
  Iff.rfl

/-- Elimination rule for a complete statistic: any integrable zero-mean function of $T$ vanishes
almost everywhere under $(P_\theta)_* T$. -/
theorem IsCompleteStatistic.ae_eq_zero {Θ Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Θ → Measure Ω} {T : Ω → S} (hcomp : IsCompleteStatistic P T) {g : S → ℝ}
    (hint : ∀ θ, Integrable g ((P θ).map T)) (hzero : ∀ θ, ∫ s, g s ∂((P θ).map T) = 0)
    (θ : Θ) : g =ᵐ[(P θ).map T] 0 :=
  ProbabilityTheory.IsCompleteFamily.ae_eq_zero hcomp hint hzero θ

/-- Uniqueness of unbiased functions of a complete statistic. -/
theorem IsCompleteStatistic.unique_unbiased {Θ Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P : Θ → Measure Ω} {T : Ω → S} (hT : Measurable T)
    (hcomp : IsCompleteStatistic P T) {γ : Θ → ℝ} {g₁ g₂ : S → ℝ}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hint₁ : ∀ θ, Integrable (g₁ ∘ T) (P θ)) (hint₂ : ∀ θ, Integrable (g₂ ∘ T) (P θ))
    (hunb₁ : IsUnbiasedFor P γ (g₁ ∘ T)) (hunb₂ : IsUnbiasedFor P γ (g₂ ∘ T)) :
    ∀ θ, g₁ ∘ T =ᵐ[P θ] g₂ ∘ T :=
  ProbabilityTheory.lehmann_scheffe_unique hT hcomp hg₁ hg₂ hint₁ hint₂
    (fun θ ↦ (hunb₁ θ).trans (hunb₂ θ).symm)

/-- Completeness of a statistic is preserved under post-composition by a measurable equivalence. -/
theorem IsCompleteStatistic.comp_measurableEquiv {Θ Ω S S' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace S'] {P : Θ → Measure Ω} {T : Ω → S}
    (hT : Measurable T) (hcomp : IsCompleteStatistic P T) (e : S ≃ᵐ S') :
    IsCompleteStatistic P (e ∘ T) := by
  have hmap : (fun θ ↦ (P θ).map (e ∘ T)) = fun θ ↦ ((P θ).map T).map e :=
    funext fun θ ↦ (Measure.map_map e.measurable hT).symm
  rw [isCompleteStatistic_iff_isCompleteFamily, hmap]
  exact hcomp.map_measurableEquiv e

/-- **Lehmann–Scheffé UMVUE Theorem (Explicit-Version Form)**: if $T$ is a complete measurable
statistic, $g_0 \circ T$ is an integrable unbiased estimator of $\gamma$, and $\delta$ is any
integrable unbiased estimator of $\gamma$ admitting a parameter-free measurable version of
$\mathbb{E}_{P(\theta)}[\delta \mid \sigma(T)]$, then:
1. $g_0 \circ T = \mathbb{E}_{P(\theta)}[\delta \mid \sigma(T)]$ $P(\theta)$-a.e. for all $\theta$,
2. $g_0 \circ T$ achieves minimum risk among all unbiased estimators simultaneously for every
   continuous convex loss $L(\theta, \cdot)$, and
3. for every **strictly convex** loss $L(\theta, \cdot)$, risk equality holds at $\theta$ if and
   only if $\delta = g_0 \circ T$ $P(\theta)$-almost everywhere. -/
theorem lehmann_scheffe_umvue_of_version {Θ Ω S : Type*} [m₀ : MeasurableSpace Ω]
    [mS : MeasurableSpace S] {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {T : Ω → S} (hT : Measurable T) (hcomp : IsCompleteStatistic P T)
    {γ : Θ → ℝ} {g₀ : S → ℝ} (hg₀ : Measurable g₀)
    (hint₀ : ∀ θ, Integrable (g₀ ∘ T) (P θ)) (hunb₀ : IsUnbiasedFor P γ (g₀ ∘ T))
    {δ : Ω → ℝ} (hint : ∀ θ, Integrable δ (P θ)) (hunb : IsUnbiasedFor P γ δ)
    (hsuff : ∃ g : S → ℝ, Measurable g ∧
      ∀ θ, (P θ)[δ | MeasurableSpace.comap T mS] =ᵐ[P θ] g ∘ T) :
    (∀ θ, g₀ ∘ T =ᵐ[P θ] (P θ)[δ | MeasurableSpace.comap T mS]) ∧
    (∀ L : Θ → ℝ → ℝ, (∀ θ, ConvexOn ℝ Set.univ (L θ)) → (∀ θ, Continuous (L θ)) →
      (∀ θ, Integrable (L θ ∘ δ) (P θ)) → (∀ θ, Integrable (L θ ∘ (g₀ ∘ T)) (P θ)) →
      ∀ θ, estimatorRisk P L (g₀ ∘ T) θ ≤ estimatorRisk P L δ θ) ∧
    (∀ L : Θ → ℝ → ℝ, (∀ θ, StrictConvexOn ℝ Set.univ (L θ)) →
      (∀ θ, Integrable (L θ ∘ δ) (P θ)) → (∀ θ, Integrable (L θ ∘ (g₀ ∘ T)) (P θ)) →
      (∀ θ, estimatorRisk P L (g₀ ∘ T) θ ≤ estimatorRisk P L δ θ) ∧
      (∀ θ, estimatorRisk P L (g₀ ∘ T) θ = estimatorRisk P L δ θ ↔ δ =ᵐ[P θ] g₀ ∘ T)) := by
  obtain ⟨g, hg, hcond⟩ := hsuff
  have hm : MeasurableSpace.comap T mS ≤ m₀ := hT.comap_le
  have : ∀ θ, SigmaFinite ((P θ).trim hm) := fun θ ↦ inferInstance
  have hg_int : ∀ θ, Integrable (g ∘ T) (P θ) := fun θ ↦ integrable_condExp.congr (hcond θ)
  have hg_unb : IsUnbiasedFor P γ (g ∘ T) := fun θ ↦ by
    rw [← integral_congr_ae (hcond θ), ProbabilityTheory.integral_condExp_eq hm δ, hunb θ]
  have hae_cond : ∀ θ, g₀ ∘ T =ᵐ[P θ] (P θ)[δ | MeasurableSpace.comap T mS] := fun θ ↦
    (hcomp.unique_unbiased hT hg₀ hg hint₀ hg_int hunb₀ hg_unb θ).trans (hcond θ).symm
  exact ⟨hae_cond,
    fun L hcvx hcont hLδ hL₀ ↦
      (rao_blackwell_continuous_convex_loss (γ := γ) hT hcvx hcont hint hLδ hL₀ hae_cond).2,
    fun L hscvx hLδ hL₀ ↦
      ⟨(rao_blackwell_strict_convex_loss (γ := γ) hT hscvx hint hLδ hL₀ hae_cond).2.1,
        fun θ ↦ rao_blackwell_strict_convex_eq_iff hT hscvx hint hLδ hL₀ hae_cond θ⟩⟩

/-- **Lehmann–Scheffé UMVUE Theorem**: for a complete, conditional-expectation sufficient statistic
$T : \Omega \to S$, any integrable unbiased estimator $g_0 \circ T$ uniquely minimizes risk among
all measurable integrable unbiased estimators $\delta$ simultaneously for every continuous convex
and strictly convex loss function. -/
theorem lehmann_scheffe_umvue {Θ Ω S : Type*} [m₀ : MeasurableSpace Ω]
    [mS : MeasurableSpace S] {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {T : Ω → S} (hcomp : IsCompleteStatistic P T) (hsuff : IsCondExpSufficient P T)
    {γ : Θ → ℝ} {g₀ : S → ℝ} (hg₀ : Measurable g₀)
    (hint₀ : ∀ θ, Integrable (g₀ ∘ T) (P θ)) (hunb₀ : IsUnbiasedFor P γ (g₀ ∘ T))
    {δ : Ω → ℝ} (hδ_meas : Measurable δ)
    (hint : ∀ θ, Integrable δ (P θ)) (hunb : IsUnbiasedFor P γ δ) :
    (∀ θ, g₀ ∘ T =ᵐ[P θ] (P θ)[δ | MeasurableSpace.comap T mS]) ∧
    (∀ L : Θ → ℝ → ℝ, (∀ θ, ConvexOn ℝ Set.univ (L θ)) → (∀ θ, Continuous (L θ)) →
      (∀ θ, Integrable (L θ ∘ δ) (P θ)) → (∀ θ, Integrable (L θ ∘ (g₀ ∘ T)) (P θ)) →
      ∀ θ, estimatorRisk P L (g₀ ∘ T) θ ≤ estimatorRisk P L δ θ) ∧
    (∀ L : Θ → ℝ → ℝ, (∀ θ, StrictConvexOn ℝ Set.univ (L θ)) →
      (∀ θ, Integrable (L θ ∘ δ) (P θ)) → (∀ θ, Integrable (L θ ∘ (g₀ ∘ T)) (P θ)) →
      (∀ θ, estimatorRisk P L (g₀ ∘ T) θ ≤ estimatorRisk P L δ θ) ∧
      (∀ θ, estimatorRisk P L (g₀ ∘ T) θ = estimatorRisk P L δ θ ↔ δ =ᵐ[P θ] g₀ ∘ T)) :=
  lehmann_scheffe_umvue_of_version hsuff.measurable hcomp hg₀ hint₀ hunb₀ hint hunb
    (hsuff.exists_version hδ_meas hint)

/-- **Lehmann–Scheffé UMVUE in Variance / MSE**: specializing `lehmann_scheffe_umvue` to squared
error loss $L(\theta, x) = (x - \gamma(\theta))^2$, the estimator $g_0 \circ T$ achieves minimum
variance (and minimum MSE) uniformly in $\theta$, with equality at $\theta$ if and only if
$\delta = g_0 \circ T$ $P(\theta)$-almost everywhere. -/
theorem lehmann_scheffe_umvue_variance {Θ Ω S : Type*} [m₀ : MeasurableSpace Ω]
    [mS : MeasurableSpace S] {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {T : Ω → S} (hcomp : IsCompleteStatistic P T) (hsuff : IsCondExpSufficient P T)
    {γ : Θ → ℝ} {g₀ : S → ℝ} (hg₀ : Measurable g₀)
    (hmem₀ : ∀ θ, MemLp (g₀ ∘ T) 2 (P θ)) (hunb₀ : IsUnbiasedFor P γ (g₀ ∘ T))
    {δ : Ω → ℝ} (hδ_meas : Measurable δ)
    (hmem : ∀ θ, MemLp δ 2 (P θ)) (hunb : IsUnbiasedFor P γ δ) :
    (∀ θ, g₀ ∘ T =ᵐ[P θ] (P θ)[δ | MeasurableSpace.comap T mS]) ∧
    (∀ θ, ProbabilityTheory.variance (g₀ ∘ T) (P θ) ≤ ProbabilityTheory.variance δ (P θ)) ∧
    (∀ θ, ProbabilityTheory.variance (g₀ ∘ T) (P θ) = ProbabilityTheory.variance δ (P θ) ↔
      δ =ᵐ[P θ] g₀ ∘ T) := by
  have hae := (lehmann_scheffe_umvue hcomp hsuff hg₀ (fun θ ↦ (hmem₀ θ).integrable one_le_two)
    hunb₀ hδ_meas (fun θ ↦ (hmem θ).integrable one_le_two) hunb).1
  refine ⟨hae, fun θ ↦ (rao_blackwell_variance_drop hsuff.measurable hmem hae θ).2.1, fun θ ↦ ?_⟩
  have hv := rao_blackwell_variance_drop hsuff.measurable hmem hae θ
  exact ⟨fun heq ↦ by_contra fun hne ↦ by linarith [hv.2.2.mpr hne],
    fun hδeq ↦ by_contra fun hne ↦ hv.2.2.mp (lt_of_le_of_ne hv.2.1 hne) hδeq⟩

end LehmannScheffe

/-! ### Section 4: Concrete non-vacuity witnesses -/

section Witnesses

/-- The $n$-fold i.i.d. $\mathrm{Bernoulli}(p)$ product measure on $\mathrm{Fin}\,n \to
\mathrm{Bool}$ parametrized by $p \in (0, 1)$. -/
def bernoulliPi (n : ℕ) (p : {p : ℝ // 0 < p ∧ p < 1}) : Measure (Fin n → Bool) :=
  Measure.pi fun _ : Fin n ↦ Ber(true, false, ⟨p.1, p.2.1.le, p.2.2.le⟩)

/-- Definitional unfolding of `Statistics.Estim.bernoulliPi`. -/
theorem bernoulliPi_def (n : ℕ) :
    bernoulliPi n = fun p : {p : ℝ // 0 < p ∧ p < 1} ↦
      Measure.pi fun _ : Fin n ↦ Ber(true, false, ⟨p.1, p.2.1.le, p.2.2.le⟩) := by
  unfold bernoulliPi; rfl

/-- Evaluation of `Statistics.Estim.bernoulliPi` at a parameter $p \in (0, 1)$. -/
@[simp, grind =]
theorem bernoulliPi_apply (n : ℕ) (p : {p : ℝ // 0 < p ∧ p < 1}) :
    bernoulliPi n p = Measure.pi fun _ : Fin n ↦ Ber(true, false, ⟨p.1, p.2.1.le, p.2.2.le⟩) := by
  unfold bernoulliPi; rfl

/-- The success-count statistic $T(x) = \#\{i \in \mathrm{Fin}\,n : x_i = \mathrm{true}\}$ taking
values in $\mathrm{Fin}(n + 1)$. -/
def bernoulliCount (n : ℕ) (x : Fin n → Bool) : Fin (n + 1) :=
  ⟨(Finset.univ.filter fun i : Fin n ↦ x i = true).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩

/-- Definitional unfolding of `Statistics.Estim.bernoulliCount`. -/
theorem bernoulliCount_def (n : ℕ) :
    bernoulliCount n = fun x : Fin n → Bool ↦
      ⟨(Finset.univ.filter fun i : Fin n ↦ x i = true).card,
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩ := by
  unfold bernoulliCount; rfl

/-- Evaluation of the underlying natural number of `Statistics.Estim.bernoulliCount`. -/
@[simp, grind =]
theorem bernoulliCount_val (n : ℕ) (x : Fin n → Bool) :
    (bernoulliCount n x : ℕ) = (Finset.univ.filter fun i : Fin n ↦ x i = true).card := by
  unfold bernoulliCount; rfl

private lemma bernoulliPi_isProb (n : ℕ) (p : {p : ℝ // 0 < p ∧ p < 1}) :
    IsProbabilityMeasure (bernoulliPi n p) := by
  rw [bernoulliPi_apply]; infer_instance

private lemma bernoulliPi_singleton (n : ℕ) (p : {p : ℝ // 0 < p ∧ p < 1}) (x : Fin n → Bool) :
    bernoulliPi n p {x} =
      ENNReal.ofReal (p.1 ^ (bernoulliCount n x : ℕ) *
        (1 - p.1) ^ (n - (bernoulliCount n x : ℕ))) := by
  classical
  set q : unitInterval := ⟨p.1, p.2.1.le, p.2.2.le⟩
  rw [bernoulliPi_apply, Measure.pi_singleton]
  set S₁ : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = true
  set S₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = false
  have hdisj : Disjoint S₁ S₀ := Finset.disjoint_left.mpr fun i h1 h0 ↦ by
    have := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h0).2; cases this
  have hunion : S₁ ∪ S₀ = Finset.univ := by
    ext i; simp only [S₁, S₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    cases x i <;> simp
  have hcard₀ : S₀.card = n - (bernoulliCount n x : ℕ) := by
    have htot : S₁.card + S₀.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    rw [bernoulliCount_val]
    exact Nat.eq_sub_of_add_eq' htot
  rw [← hunion, Finset.prod_union hdisj]
  have hp1 : ∏ i ∈ S₁, Ber(true, false, q) {x i} = ENNReal.ofReal (p.1 ^ S₁.card) := by
    have hc : ∀ i ∈ S₁, Ber(true, false, q) {x i} = ENNReal.ofReal p.1 := fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2,
        bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp)]
      rw [ENNReal.ofReal]; congr 1; ext
      simp [q, unitInterval.toNNReal, Real.coe_toNNReal _ p.2.1.le]; rfl
    rw [Finset.prod_congr rfl hc, Finset.prod_const, ← ENNReal.ofReal_pow p.2.1.le]
  have hp0 : ∏ i ∈ S₀, Ber(true, false, q) {x i} =
      ENNReal.ofReal ((1 - p.1) ^ (n - (bernoulliCount n x : ℕ))) := by
    have hc : ∀ i ∈ S₀, Ber(true, false, q) {x i} = ENNReal.ofReal (1 - p.1) := fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2,
        bernoulliMeasure_apply_of_notMem_of_mem q (measurableSet_singleton false) (by simp) rfl]
      rw [ENNReal.ofReal]; congr 1; ext
      simp [q, unitInterval.toNNReal, unitInterval.symm,
        Real.coe_toNNReal _ (sub_nonneg.mpr p.2.2.le)]; rfl
    rw [Finset.prod_congr rfl hc, Finset.prod_const, hcard₀,
      ← ENNReal.ofReal_pow (sub_nonneg.mpr p.2.2.le)]
  rw [hp1, hp0, ← ENNReal.ofReal_mul (pow_nonneg p.2.1.le _), bernoulliCount_val]

private lemma bernoulliPi_eq_withDensity (n : ℕ) (p : {p : ℝ // 0 < p ∧ p < 1}) :
    bernoulliPi n p = Measure.count.withDensity
      (fun x : Fin n → Bool ↦ ENNReal.ofReal
        ((p.1 ^ (bernoulliCount n x : ℕ) * (1 - p.1) ^ (n - (bernoulliCount n x : ℕ))) * 1)) := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [bernoulliPi_singleton, withDensity_apply _ (measurableSet_singleton x),
    lintegral_singleton, Measure.count_singleton x, mul_one, mul_one]

/-- Positive witness (factorization): $n$ i.i.d. $\mathrm{Bernoulli}(p)$ trials form a factorized
family with respect to counting measure and the success-count statistic. -/
theorem isFactorizedFamily_bernoulliPi (n : ℕ) :
    IsFactorizedFamily Measure.count (bernoulliPi n) (bernoulliCount n) :=
  ⟨fun p k ↦ p.1 ^ (k : ℕ) * (1 - p.1) ^ (n - (k : ℕ)), fun _ ↦ 1,
    fun _ ↦ measurable_of_countable _,
    fun p _ ↦ mul_nonneg (pow_nonneg p.2.1.le _) (pow_nonneg (sub_nonneg.mpr p.2.2.le) _),
    measurable_const, fun _ ↦ zero_le_one, bernoulliPi_eq_withDensity n⟩

/-- Positive witness (sufficiency): the success-count statistic is conditional-expectation
sufficient for $n$ i.i.d. $\mathrm{Bernoulli}(p)$ trials. -/
theorem isCondExpSufficient_bernoulliPi (n : ℕ) :
    IsCondExpSufficient (bernoulliPi n) (bernoulliCount n) := by
  have hbase : Measure.count.withDensity (fun _ : Fin n → Bool ↦ ENNReal.ofReal 1) =
      (Measure.count : Measure (Fin n → Bool)) := by simp
  have : IsFiniteMeasure (Measure.count.withDensity (fun _ : Fin n → Bool ↦ ENNReal.ofReal 1)) := by
    rw [hbase]; infer_instance
  refine isCondExpSufficient_of_factorized_of_bdd (measurable_of_countable _)
    (g := fun p k ↦ p.1 ^ (k : ℕ) * (1 - p.1) ^ (n - (k : ℕ))) (h := fun _ ↦ 1)
    (fun _ ↦ measurable_of_countable _)
    (fun p _ ↦ mul_nonneg (pow_nonneg p.2.1.le _) (pow_nonneg (sub_nonneg.mpr p.2.2.le) _))
    (fun p ↦ ⟨1, fun k ↦ (mul_le_mul (pow_le_one₀ p.2.1.le p.2.2.le)
      (pow_le_one₀ (sub_nonneg.mpr p.2.2.le) (by linarith [p.2.1]))
      (pow_nonneg (sub_nonneg.mpr p.2.2.le) _) zero_le_one).trans_eq (one_mul 1)⟩)
    measurable_const (fun _ ↦ zero_le_one) (bernoulliPi_eq_withDensity n)
    (fun _ _ _ ↦ Integrable.of_finite)

private lemma card_bernoulliCount_fiber (n : ℕ) (k : Fin (n + 1)) :
    (Finset.univ.filter fun x : Fin n → Bool ↦ bernoulliCount n x = k).card = n.choose k := by
  classical
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun x ↦ Finset.univ.filter fun i ↦ x i = true
      invFun := fun s i ↦ decide (i ∈ s)
      left_inv := fun x ↦ by
        funext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases x i <;> rfl
      right_inv := fun s ↦ by ext i; simp }
  have hcard := Finset.card_map e.toEmbedding
    (s := Finset.univ.filter fun x : Fin n → Bool ↦ bernoulliCount n x = k)
  have hmap : (Finset.univ.filter fun x : Fin n → Bool ↦ bernoulliCount n x = k).map
      e.toEmbedding = Finset.powersetCard (k : ℕ) (Finset.univ : Finset (Fin n)) := by
    ext s
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      change (Finset.univ.filter fun i ↦ x i = true).card = k
      rw [← bernoulliCount_val, hx]
    · intro hsc
      refine ⟨fun i ↦ decide (i ∈ s), ?_, by ext i; simp [e]⟩
      apply Fin.ext; rw [bernoulliCount_val]
      convert hsc using 2; ext i; simp
  rw [hmap, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard.symm

/-- Positive witness (completeness): the success-count statistic is complete for $n$ i.i.d.
$\mathrm{Bernoulli}(p)$ trials with $p \in (0, 1)$, proved via polynomial root uniqueness on
$(0, \infty)$. -/
theorem isCompleteStatistic_bernoulliPi (n : ℕ) :
    IsCompleteStatistic (bernoulliPi n) (bernoulliCount n) := by
  classical
  rw [isCompleteStatistic_iff]
  intro g _ hzero p
  have hsum : ∀ q : {q : ℝ // 0 < q ∧ q < 1},
      ∑ k : Fin (n + 1), g k * (n.choose k : ℝ) *
        (q.1 ^ (k : ℕ) * (1 - q.1) ^ (n - (k : ℕ))) = 0 := by
    intro q
    have := bernoulliPi_isProb n q
    have h0 := hzero q
    rw [integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable,
      integral_fintype Integrable.of_finite] at h0
    have hrew : ∑ x : Fin n → Bool, (bernoulliPi n q).real {x} • g (bernoulliCount n x) =
        ∑ k : Fin (n + 1), g k * (n.choose k : ℝ) *
          (q.1 ^ (k : ℕ) * (1 - q.1) ^ (n - (k : ℕ))) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := bernoulliCount n)
        (t := (Finset.univ : Finset (Fin (n + 1)))) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hterm : ∀ x ∈ Finset.univ.filter fun x : Fin n → Bool ↦ bernoulliCount n x = k,
          (bernoulliPi n q).real {x} • g (bernoulliCount n x) =
            g k * (q.1 ^ (k : ℕ) * (1 - q.1) ^ (n - (k : ℕ))) := fun x hx ↦ by
        have hxk : bernoulliCount n x = k := (Finset.mem_filter.mp hx).2
        rw [Measure.real, bernoulliPi_singleton, hxk,
          ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg q.2.1.le _)
            (pow_nonneg (sub_nonneg.mpr q.2.2.le) _)), smul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_bernoulliCount_fiber, nsmul_eq_mul]
      ring
    linarith
  set Q : Polynomial ℝ := ∑ k : Fin (n + 1),
    Polynomial.C (g k * (n.choose k : ℝ)) * Polynomial.X ^ (k : ℕ)
  have hQ_eval : ∀ t : ℝ, 0 < t → Polynomial.eval t Q = 0 := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith
    set q : {q : ℝ // 0 < q ∧ q < 1} :=
      ⟨t / (1 + t), div_pos ht h1t, (div_lt_one h1t).mpr (by linarith)⟩
    have h1q : 1 - q.1 = 1 / (1 + t) := by
      change 1 - t / (1 + t) = 1 / (1 + t); field_simp [ne_of_gt h1t]; ring
    have h1q_pos : 0 < 1 - q.1 := sub_pos.mpr q.2.2
    have hqt : q.1 / (1 - q.1) = t := by
      rw [h1q]; change (t / (1 + t)) / (1 / (1 + t)) = t; field_simp [ne_of_gt h1t]
    have hev : (1 - q.1) ^ n * Polynomial.eval t Q = 0 := by
      change (1 - q.1) ^ n * Polynomial.evalRingHom t Q = 0
      rw [map_sum, Finset.mul_sum]
      convert hsum q using 2 with k
      change (1 - q.1) ^ n *
          Polynomial.eval t (Polynomial.C (g k * (n.choose k : ℝ)) * Polynomial.X ^ (k : ℕ)) = _
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ← hqt,
        div_pow]
      have hpow : (1 - q.1) ^ n = (1 - q.1) ^ (k : ℕ) * (1 - q.1) ^ (n - (k : ℕ)) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.2)]
      rw [hpow]; field_simp [ne_of_gt (pow_pos h1q_pos (k : ℕ))]
    exact (mul_eq_zero.mp hev).resolve_left (ne_of_gt (pow_pos h1q_pos n))
  have hQ0 : Q = 0 := by
    by_contra hne
    obtain ⟨t, ht_pos, ht_nmem⟩ :=
      (Set.Ioi_infinite (0 : ℝ)).exists_notMem_finset Q.roots.toFinset
    exact ht_nmem ((Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hne).mpr (hQ_eval t ht_pos))))
  have hg0 : ∀ k : Fin (n + 1), g k = 0 := fun k ↦ by
    have hcoeff : Polynomial.lcoeff ℝ (k : ℕ) Q = 0 := by
      change Q.coeff (k : ℕ) = 0; rw [hQ0, Polynomial.coeff_zero]
    rw [map_sum] at hcoeff
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
    rw [Finset.sum_eq_single k
        (fun j _ hjk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.val_ne_of_ne hjk).symm)
        (fun h ↦ absurd (Finset.mem_univ k) h),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hcoeff
    have hpos : (0 : ℝ) < (n.choose k : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.2))
    exact (mul_eq_zero.mp hcoeff).resolve_right (ne_of_gt hpos)
  exact ae_of_all _ fun k ↦ hg0 k

private lemma bernoulliPi_coord_integral (n : ℕ) (p : {p : ℝ // 0 < p ∧ p < 1}) (i : Fin n) :
    ∫ x : Fin n → Bool, (if x i = true then (1 : ℝ) else 0) ∂(bernoulliPi n p) = p.1 := by
  have := bernoulliPi_isProb n p
  have heval : (bernoulliPi n p).map (fun x : Fin n → Bool ↦ x i) =
      Ber(true, false, ⟨p.1, p.2.1.le, p.2.2.le⟩) := by
    rw [bernoulliPi_apply]
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦
      Ber(true, false, ⟨p.1, p.2.1.le, p.2.2.le⟩)) i).map_eq
  have h1 : ∫ x : Fin n → Bool, (if x i = true then (1 : ℝ) else 0) ∂(bernoulliPi n p) =
      ∫ b : Bool, (if b = true then (1 : ℝ) else 0)
        ∂(Ber(true, false, ⟨p.1, p.2.1.le, p.2.2.le⟩)) := by
    rw [← heval, integral_map (measurable_pi_apply i).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  rw [h1, integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, smul_eq_mul, mul_one, mul_zero,
    add_zero, Measure.real]
  rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
  simp [unitInterval.toNNReal]; rfl

/-- Positive witness (Lehmann–Scheffé UMVUE): for $n \ge 1$ i.i.d. $\mathrm{Bernoulli}(p)$ trials,
the sample mean $g_0(k) = k / n$ is unbiased for $p$ and is the unique UMVUE simultaneously for
every continuous convex and strictly convex loss function. -/
theorem bernoulliSampleMean_umvue {n : ℕ} (hn : 0 < n) {δ : (Fin n → Bool) → ℝ}
    (hunb : IsUnbiasedFor (bernoulliPi n) (fun p ↦ p.1) δ) :
    (∀ p, (fun x ↦ (bernoulliCount n x : ℝ) / n) =ᵐ[bernoulliPi n p]
      (bernoulliPi n p)[δ | MeasurableSpace.comap (bernoulliCount n) inferInstance]) ∧
    (∀ L : {p : ℝ // 0 < p ∧ p < 1} → ℝ → ℝ,
      (∀ p, ConvexOn ℝ Set.univ (L p)) → (∀ p, Continuous (L p)) →
      ∀ p, estimatorRisk (bernoulliPi n) L (fun x ↦ (bernoulliCount n x : ℝ) / n) p ≤
        estimatorRisk (bernoulliPi n) L δ p) ∧
    (∀ L : {p : ℝ // 0 < p ∧ p < 1} → ℝ → ℝ,
      (∀ p, StrictConvexOn ℝ Set.univ (L p)) →
      (∀ p, estimatorRisk (bernoulliPi n) L (fun x ↦ (bernoulliCount n x : ℝ) / n) p ≤
        estimatorRisk (bernoulliPi n) L δ p) ∧
      (∀ p, estimatorRisk (bernoulliPi n) L (fun x ↦ (bernoulliCount n x : ℝ) / n) p =
        estimatorRisk (bernoulliPi n) L δ p ↔
        δ =ᵐ[bernoulliPi n p] fun x ↦ (bernoulliCount n x : ℝ) / n)) := by
  have : ∀ p, IsProbabilityMeasure (bernoulliPi n p) := bernoulliPi_isProb n
  set g₀ : Fin (n + 1) → ℝ := fun k ↦ (k : ℝ) / (n : ℝ)
  have hunb₀ : IsUnbiasedFor (bernoulliPi n) (fun p ↦ p.1) (g₀ ∘ bernoulliCount n) := fun p ↦ by
    have hsum : ∀ x : Fin n → Bool, (g₀ ∘ bernoulliCount n) x =
        (∑ i : Fin n, if x i = true then (1 : ℝ) else 0) / (n : ℝ) := fun x ↦ by
      simp only [Function.comp_apply, g₀, bernoulliCount_val, Finset.sum_boole]
    simp_rw [hsum, integral_div]
    have hlin : ∫ x, (∑ i : Fin n, if x i = true then (1 : ℝ) else 0) ∂(bernoulliPi n p) =
        ∑ i : Fin n, ∫ x, (if x i = true then (1 : ℝ) else 0) ∂(bernoulliPi n p) := by
      rw [integral_fintype Integrable.of_finite]
      simp_rw [integral_fintype Integrable.of_finite, Finset.smul_sum]
      exact Finset.sum_comm
    rw [hlin]
    simp_rw [bernoulliPi_coord_integral]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))]
  have hls := lehmann_scheffe_umvue (isCompleteStatistic_bernoulliPi n)
    (isCondExpSufficient_bernoulliPi n) (measurable_of_countable g₀)
    (fun _ ↦ Integrable.of_finite) hunb₀ (measurable_of_countable δ)
    (fun _ ↦ Integrable.of_finite) hunb
  exact ⟨hls.1, fun L hcvx hcont ↦ hls.2.1 L hcvx hcont (fun _ ↦ Integrable.of_finite)
    (fun _ ↦ Integrable.of_finite),
    fun L hscvx ↦ hls.2.2 L hscvx (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)⟩

/-- Positive witness (strict variance drop at $n = 2$): for two i.i.d. $\mathrm{Bernoulli}(p)$
trials with $p \in (0, 1)$, the sample mean $(x_0 + x_1)/2$ achieves strictly smaller variance
than the single-coordinate unbiased estimator $\delta(x) = \mathbf{1}_{x_0 = \mathrm{true}}$. -/
theorem bernoulliSampleMean_two_strict_variance_drop (p : {p : ℝ // 0 < p ∧ p < 1}) :
    ProbabilityTheory.variance (fun x : Fin 2 → Bool ↦ (bernoulliCount 2 x : ℝ) / 2)
        (bernoulliPi 2 p) <
      ProbabilityTheory.variance (fun x : Fin 2 → Bool ↦ if x 0 = true then (1 : ℝ) else 0)
        (bernoulliPi 2 p) := by
  have : ∀ q, IsProbabilityMeasure (bernoulliPi 2 q) := bernoulliPi_isProb 2
  set δ : (Fin 2 → Bool) → ℝ := fun x ↦ if x 0 = true then 1 else 0
  have hunb : IsUnbiasedFor (bernoulliPi 2) (fun q ↦ q.1) δ := fun q ↦
    bernoulliPi_coord_integral 2 q 0
  have hmem : ∀ q, MemLp δ 2 (bernoulliPi 2 q) := fun q ↦
    (memLp_top_of_bound (measurable_of_countable δ).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by dsimp only [δ]; split_ifs <;> norm_num)).mono_exponent le_top
  have hrb := (bernoulliSampleMean_umvue (n := 2) (by decide) hunb).1
  refine (rao_blackwell_variance_drop (measurable_of_countable (bernoulliCount 2))
    hmem hrb p).2.2.mpr fun hae ↦ ?_
  set x₀ : Fin 2 → Bool := ![true, false]
  have hpos : bernoulliPi 2 p {x₀} ≠ 0 := by
    rw [bernoulliPi_singleton]
    exact (ENNReal.ofReal_pos.mpr
      (mul_pos (pow_pos p.2.1 _) (pow_pos (sub_pos.mpr p.2.2) _))).ne'
  have hmem0 : δ x₀ = (bernoulliCount 2 x₀ : ℝ) / 2 := by
    by_contra hne
    exact hpos (measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp hae))
  have hcnt : (bernoulliCount 2 x₀ : ℕ) = 1 := by decide
  have hδ0 : δ x₀ = 1 := by simp [δ, x₀]
  rw [hδ0, hcnt] at hmem0; norm_num at hmem0

/-- Negative witness: the centered Gaussian scale family $\{N(0, \sigma^2) : \sigma > 0\}$ is not
complete for the identity statistic. -/
theorem not_isCompleteStatistic_gaussianReal_zero :
    ¬ IsCompleteStatistic
      (fun σ : {σ : ℝ // 0 < σ} ↦ gaussianReal 0 ⟨σ.1 ^ 2, sq_nonneg σ.1⟩) (id : ℝ → ℝ) := by
  rw [isCompleteStatistic_iff_isCompleteFamily]
  simpa only [Measure.map_id] using ProbabilityTheory.not_isCompleteFamily_gaussianReal_zero

end Witnesses

end Statistics.Estim
