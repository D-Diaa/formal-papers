module

public import PaperLib.Statistics.Confidence.AnytimeValid.SubgaussianConfidenceSequences
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Binomial.Tail

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.Probability.Distributions.Binomial.Cdf

/-!
# Neyman Inversion, UMA Confidence Sets, Clopper–Pearson, Sub-Gaussian Bands, and Ville CS

This module develops finite-sample and anytime-valid confidence constructions on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers, proved under standard Lean axioms:

1. **Neyman inversion equivalence, UMA confidence sets, and Karlin–Rubin optimality**:
   `PaperLib.ProbabilityTheory.neymanInversionEquiv`,
   `PaperLib.ProbabilityTheory.IsUMAConfidenceSet`,
   `PaperLib.ProbabilityTheory.isUMAConfidenceSet_of_ump`, and
   `PaperLib.ProbabilityTheory.isUMAConfidenceSet_of_mlr`.
2. **Clopper–Pearson confidence intervals and Neyman-inversion characterization**:
   `PaperLib.Statistics.clopperPearsonInterval`, monotonicity in $\alpha$, complementarity symmetry,
   and exact Neyman-inversion equality `PaperLib.Statistics.clopperPearson_eq_neymanInversion` via
   `TauCeti.inverseRegularizedIncompleteBeta` and `ProbabilityTheory.binomial`.
3. **Sub-Gaussian mean intervals and simultaneous finite-grid empirical CDF bands**:
   `PaperLib.ProbabilityTheory.subgaussianConfidenceRadius`,
   `PaperLib.ProbabilityTheory.subgaussian_mean_confidenceInterval_valid`, and
   `PaperLib.ProbabilityTheory.hoeffding_simultaneous_cdfBand_valid`.
4. **Anytime-valid confidence sequences from test supermartingales**:
   `PaperLib.ProbabilityTheory.villeSupermartingale_anytimeConfidenceSeq`, bundling time-uniform
   coverage, simultaneous positive-time coverage, and optional-stopping validity on
   `ProbabilityTheory.IsTestSupermartingale` and `ProbabilityTheory.eProcessConfidenceSeq`.
5. **Non-degenerate zero-axiom witnesses** for UMA vs. non-UMA confidence sets, Clopper–Pearson
   intervals at $n = 2$, sub-Gaussian mean intervals and simultaneous CDF bands, and Ville
   test-supermartingale confidence sequences.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Section 1: Neyman Inversion Equivalence, UMA Confidence Sets, and Karlin–Rubin Optimality -/

namespace PaperLib.ProbabilityTheory

section NeymanInversionAndUMA

/-- Canonical bijection between acceptance families on $\Theta_0$ and $\Theta_0$-valued confidence
sets $C : X \to \mathcal{P}(\Theta)$ with $C(x) \subseteq \Theta_0$. -/
def neymanInversionEquiv {Θ X : Type*} (Θ₀ : Set Θ) :
    (Θ₀ → Set X) ≃ {C : X → Set Θ // ∀ x, C x ⊆ Θ₀} where
  toFun A := ⟨fun x ↦ {θ | ∃ hθ : θ ∈ Θ₀, x ∈ A ⟨θ, hθ⟩}, fun _ _ ⟨h, _⟩ ↦ h⟩
  invFun C θ := {x | θ.1 ∈ C.1 x}
  left_inv A := by
    funext ⟨θ, hθ⟩; ext x
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hθ, hx⟩⟩
  right_inv C := by
    apply Subtype.ext; ext x θ
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨C.2 x hx, hx⟩⟩

/-- Forward membership action of `neymanInversionEquiv`. -/
@[simp, grind =] theorem mem_neymanInversionEquiv_apply {Θ X : Type*} {Θ₀ : Set Θ}
    (A : Θ₀ → Set X) {x : X} {θ : Θ} :
    θ ∈ (neymanInversionEquiv Θ₀ A).1 x ↔ ∃ hθ : θ ∈ Θ₀, x ∈ A ⟨θ, hθ⟩ := by rfl

/-- Inverse action of `neymanInversionEquiv`. -/
@[simp, grind =] theorem neymanInversionEquiv_symm_apply {Θ X : Type*} {Θ₀ : Set Θ}
    (C : {C : X → Set Θ // ∀ x, C x ⊆ Θ₀}) (θ : Θ₀) :
    (neymanInversionEquiv Θ₀).symm C θ = {x | θ.1 ∈ C.1 x} := by rfl

/-- A measurable $(1 - \alpha)$-confidence set $C$ on $\Theta_0$ is *uniformly most accurate*
($\mathrm{UMA}$) against false alternatives $(\Theta_1(\theta))_{\theta \in \Theta_0}$ if
$C(x) \subseteq \Theta_0$ for all $x$, $1 - \alpha \le (P_\theta)^{\mathrm{r}}(\{x \mid \theta \in
C(x)\})$ for all $\theta \in \Theta_0$, every fiber $\{x \mid \theta \in C(x)\}$ is measurable,
and $C$ minimizes $(P_{\theta'})^{\mathrm{r}}(\{x \mid \theta \in C(x)\})$ uniformly over
$\theta \in \Theta_0$ and $\theta' \in \Theta_1(\theta)$ among all measurable $(1 - \alpha)$-level
confidence sets on $\Theta_0$. -/
def IsUMAConfidenceSet {Θ X : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) (Θ₀ : Set Θ) (Θ₁ : Θ → Set Θ) (C : X → Set Θ) (α : ℝ) : Prop :=
  (∀ x, C x ⊆ Θ₀) ∧ (∀ θ ∈ Θ₀, 1 - α ≤ (P θ).real {x : X | θ ∈ C x}) ∧
    (∀ θ ∈ Θ₀, MeasurableSet {x : X | θ ∈ C x}) ∧
    ∀ C' : X → Set Θ, (∀ x, C' x ⊆ Θ₀) →
      (∀ θ ∈ Θ₀, 1 - α ≤ (P θ).real {x : X | θ ∈ C' x}) →
      (∀ θ ∈ Θ₀, MeasurableSet {x : X | θ ∈ C' x}) →
      ∀ θ ∈ Θ₀, ∀ θ' ∈ Θ₁ θ, (P θ').real {x : X | θ ∈ C x} ≤ (P θ').real {x : X | θ ∈ C' x}

/-- Definitional expansion of `IsUMAConfidenceSet`. -/
theorem isUMAConfidenceSet_def {Θ X : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) (Θ₀ : Set Θ) (Θ₁ : Θ → Set Θ) (C : X → Set Θ) (α : ℝ) :
    IsUMAConfidenceSet P Θ₀ Θ₁ C α =
      ((∀ x, C x ⊆ Θ₀) ∧ (∀ θ ∈ Θ₀, 1 - α ≤ (P θ).real {x : X | θ ∈ C x}) ∧
        (∀ θ ∈ Θ₀, MeasurableSet {x : X | θ ∈ C x}) ∧
        ∀ C' : X → Set Θ, (∀ x, C' x ⊆ Θ₀) →
          (∀ θ ∈ Θ₀, 1 - α ≤ (P θ).real {x : X | θ ∈ C' x}) →
          (∀ θ ∈ Θ₀, MeasurableSet {x : X | θ ∈ C' x}) →
          ∀ θ ∈ Θ₀, ∀ θ' ∈ Θ₁ θ,
            (P θ').real {x : X | θ ∈ C x} ≤ (P θ').real {x : X | θ ∈ C' x}) := by rfl

/-- Equivalence characterization of `IsUMAConfidenceSet`. -/
@[grind =] theorem isUMAConfidenceSet_iff {Θ X : Type*} [MeasurableSpace X]
    {P : Θ → Measure X} {Θ₀ : Set Θ} {Θ₁ : Θ → Set Θ} {C : X → Set Θ} {α : ℝ} :
    IsUMAConfidenceSet P Θ₀ Θ₁ C α ↔
      (∀ x, C x ⊆ Θ₀) ∧ (∀ θ ∈ Θ₀, 1 - α ≤ (P θ).real {x : X | θ ∈ C x}) ∧
        (∀ θ ∈ Θ₀, MeasurableSet {x : X | θ ∈ C x}) ∧
        ∀ C' : X → Set Θ, (∀ x, C' x ⊆ Θ₀) →
          (∀ θ ∈ Θ₀, 1 - α ≤ (P θ).real {x : X | θ ∈ C' x}) →
          (∀ θ ∈ Θ₀, MeasurableSet {x : X | θ ∈ C' x}) →
          ∀ θ ∈ Θ₀, ∀ θ' ∈ Θ₁ θ,
            (P θ').real {x : X | θ ∈ C x} ≤ (P θ').real {x : X | θ ∈ C' x} := by rfl

/-- **UMP–UMA Duality Theorem**: inverting a family of measurable acceptance sets $A(\theta)$ whose
rejection indicators $1 - \mathbf{1}_{A(\theta)}$ are level-$\alpha$ uniformly most powerful for
testing $\{\theta\}$ against $\Theta_1(\theta)$ over all measurable $[0, 1]$-valued randomized
tests yields a UMA $(1 - \alpha)$-confidence set on $\Theta_0$ against $\Theta_1$. -/
theorem isUMAConfidenceSet_of_ump {Θ X : Type*} [MeasurableSpace X]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {Θ₀ : Set Θ} {Θ₁ : Θ → Set Θ} {A : Θ → Set X} {α : ℝ}
    (hA : ∀ θ ∈ Θ₀, MeasurableSet (A θ))
    (hsize : ∀ θ ∈ Θ₀, (P θ).real (A θ)ᶜ ≤ α)
    (hUMP : ∀ θ ∈ Θ₀, ∀ ψ : X → ℝ, Measurable ψ → (∀ x, ψ x ∈ Icc (0 : ℝ) 1) →
      ∫ x, ψ x ∂(P θ) ≤ α → ∀ θ' ∈ Θ₁ θ, ∫ x, ψ x ∂(P θ') ≤ (P θ').real (A θ)ᶜ) :
    IsUMAConfidenceSet P Θ₀ Θ₁ (fun x ↦ {θ ∈ Θ₀ | x ∈ A θ}) α := by
  have hfiber : ∀ θ ∈ Θ₀, {x : X | θ ∈ {θ' ∈ Θ₀ | x ∈ A θ'}} = A θ := fun θ hθ ↦ by
    ext x; simp [hθ]
  refine ⟨fun _ _ h ↦ h.1, fun θ hθ ↦ ?_, fun θ hθ ↦ (hfiber θ hθ) ▸ hA θ hθ,
    fun C' _ hC'_cov hC'_meas θ hθ θ' hθ' ↦ ?_⟩
  · rw [hfiber θ hθ]
    linarith [probReal_compl_eq_one_sub (μ := P θ) (hA θ hθ), hsize θ hθ]
  · let A' : Set X := {x : X | θ ∈ C' x}
    have hA'_meas : MeasurableSet A' := hC'_meas θ hθ
    let ψ : X → ℝ := A'ᶜ.indicator 1
    have hψ_meas : Measurable ψ := measurable_const.indicator hA'_meas.compl
    have hψ_Icc : ∀ x, ψ x ∈ Icc (0 : ℝ) 1 := fun x ↦ by
      by_cases hx : x ∈ A'ᶜ <;> simp [ψ, hx]
    have hψ_size : ∫ x, ψ x ∂(P θ) ≤ α := by
      rw [integral_indicator_one hA'_meas.compl, probReal_compl_eq_one_sub hA'_meas]
      linarith [hC'_cov θ hθ]
    have hpow := hUMP θ hθ ψ hψ_meas hψ_Icc hψ_size θ' hθ'
    rw [integral_indicator_one hA'_meas.compl, probReal_compl_eq_one_sub hA'_meas,
      probReal_compl_eq_one_sub (hA θ hθ)] at hpow
    rw [hfiber θ hθ]; linarith

private lemma integrable_bounded_mul_density {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {φ f : X → ℝ} (hφ_meas : Measurable φ) (hφ_Icc : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f μ) :
    Integrable (fun x ↦ φ x * f x) μ := by
  refine hf_int.mono' (hφ_meas.aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_Icc x).1, abs_of_nonneg (hf_nn x)]
  exact mul_le_of_le_one_left (hf_nn x) (hφ_Icc x).2

private lemma threshold_excess_power_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X → ℝ} (hT : Measurable T) {P₀ P₁ : Measure X} {f₀ f₁ : X → ℝ}
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₀_int : Integrable f₀ μ) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₁_int : Integrable f₁ μ)
    (hrep₀ : ∀ ψ : X → ℝ, Measurable ψ → (∀ x, ψ x ∈ Icc (0 : ℝ) 1) →
      ∫ x, ψ x ∂P₀ = ∫ x, ψ x * f₀ x ∂μ)
    (hrep₁ : ∀ ψ : X → ℝ, Measurable ψ → (∀ x, ψ x ∈ Icc (0 : ℝ) 1) →
      ∫ x, ψ x ∂P₁ = ∫ x, ψ x * f₁ x ∂μ)
    {g : ℝ → ℝ} (hg_mono : Monotone g) (hg_ae : f₁ =ᵐ[μ] fun x ↦ g (T x) * f₀ x)
    (t : ℝ) {φ : X → ℝ} (hφ_meas : Measurable φ) (hφ_Icc : ∀ x, φ x ∈ Icc (0 : ℝ) 1) :
    let ψ : X → ℝ := ({x : X | T x ≤ t}ᶜ).indicator 1
    g t * ((∫ x, ψ x ∂P₀) - (∫ x, φ x ∂P₀)) ≤ (∫ x, ψ x ∂P₁) - (∫ x, φ x ∂P₁) := by
  intro ψ
  have hmeas_lt : MeasurableSet ({x : X | T x ≤ t}ᶜ) := (measurableSet_le hT measurable_const).compl
  have hψ_meas : Measurable ψ := measurable_const.indicator hmeas_lt
  have hψ_Icc : ∀ x, ψ x ∈ Icc (0 : ℝ) 1 := fun x ↦ by
    by_cases hx : x ∈ {x | T x ≤ t}ᶜ <;> simp [ψ, hx]
  have hi_ψ0 := integrable_bounded_mul_density hψ_meas hψ_Icc hf₀_nn hf₀_int
  have hi_φ0 := integrable_bounded_mul_density hφ_meas hφ_Icc hf₀_nn hf₀_int
  have hi_ψ1 := integrable_bounded_mul_density hψ_meas hψ_Icc hf₁_nn hf₁_int
  have hi_φ1 := integrable_bounded_mul_density hφ_meas hφ_Icc hf₁_nn hf₁_int
  have hae_nn : ∀ᵐ x ∂μ,
      0 ≤ (ψ x * f₁ x - φ x * f₁ x) - g t * (ψ x * f₀ x - φ x * f₀ x) := by
    filter_upwards [hg_ae] with x hx
    rw [show (ψ x * f₁ x - φ x * f₁ x) - g t * (ψ x * f₀ x - φ x * f₀ x) =
        (ψ x - φ x) * (g (T x) - g t) * f₀ x by rw [hx]; ring]
    refine mul_nonneg ?_ (hf₀_nn x)
    by_cases hgt : t < T x
    · rw [show ψ x = 1 by simp [ψ, not_le.mpr hgt]]
      exact mul_nonneg (sub_nonneg.mpr (hφ_Icc x).2) (sub_nonneg.mpr (hg_mono hgt.le))
    · have hle : T x ≤ t := not_lt.mp hgt
      rw [show ψ x = 0 by simp [ψ, hle]]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(hφ_Icc x).1])
        (sub_nonpos.mpr (hg_mono hle))
  have hint_nn := integral_nonneg_of_ae hae_nn
  have hi_sub1 : Integrable (fun x ↦ ψ x * f₁ x - φ x * f₁ x) μ := hi_ψ1.sub hi_φ1
  have hi_sub0 : Integrable (fun x ↦ ψ x * f₀ x - φ x * f₀ x) μ := hi_ψ0.sub hi_φ0
  have hint_eq : ∫ x, ((ψ x * f₁ x - φ x * f₁ x) - g t * (ψ x * f₀ x - φ x * f₀ x)) ∂μ =
      ((∫ x, ψ x ∂P₁) - (∫ x, φ x ∂P₁)) - g t * ((∫ x, ψ x ∂P₀) - (∫ x, φ x ∂P₀)) := by
    rw [integral_sub hi_sub1 (hi_sub0.const_mul (g t)), integral_sub hi_ψ1 hi_φ1,
      integral_const_mul, integral_sub hi_ψ0 hi_φ0, ← hrep₁ ψ hψ_meas hψ_Icc,
      ← hrep₁ φ hφ_meas hφ_Icc, ← hrep₀ ψ hψ_meas hψ_Icc, ← hrep₀ φ hφ_meas hφ_Icc]
  rw [hint_eq] at hint_nn; linarith

/-- **Karlin–Rubin MLR One-Sided UMA Confidence Set Theorem**: under monotone likelihood ratio in
a measurable statistic $T$, inverting nonrandomized threshold acceptance regions
$A(\theta) = \{x \mid T(x) \le t(\theta)\}$ of exact size $\alpha$ yields a UMA
$(1 - \alpha)$-confidence set on $\Theta_0$ against upper alternatives
$\Theta_1(\theta) = \{\theta' \mid \theta < \theta'\}$. -/
theorem isUMAConfidenceSet_of_mlr {Θ X : Type*} [Preorder Θ] [MeasurableSpace X]
    {μ : Measure X} {T : X → ℝ} (hT : Measurable T)
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {f : Θ → X → ℝ} (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int : ∀ θ, Integrable (f θ) μ)
    (hrep : ∀ θ (ψ : X → ℝ), Measurable ψ → (∀ x, ψ x ∈ Icc (0 : ℝ) 1) →
      ∫ x, ψ x ∂(P θ) = ∫ x, ψ x * f θ x ∂μ)
    (hmlr : ∀ ⦃θ₀ θ₁ : Θ⦄, θ₀ ≤ θ₁ →
      ∃ g : ℝ → ℝ, Monotone g ∧ (∀ u, 0 ≤ g u) ∧ f θ₁ =ᵐ[μ] fun x ↦ g (T x) * f θ₀ x)
    {Θ₀ : Set Θ} {t : Θ → ℝ} {α : ℝ}
    (hsize : ∀ θ ∈ Θ₀, (P θ).real {x : X | t θ < T x} = α) :
    IsUMAConfidenceSet P Θ₀ (fun θ ↦ {θ' | θ < θ'})
      (fun x ↦ {θ ∈ Θ₀ | T x ≤ t θ}) α := by
  have hA_meas : ∀ θ ∈ Θ₀, MeasurableSet {x : X | T x ≤ t θ} := fun _ _ ↦
    measurableSet_le hT measurable_const
  have hcompl_eq : ∀ θ, ({x : X | T x ≤ t θ}ᶜ) = {x : X | t θ < T x} := fun θ ↦ by
    ext x; simp [not_le]
  refine isUMAConfidenceSet_of_ump hA_meas (fun θ hθ ↦ by rw [hcompl_eq, hsize θ hθ])
    fun θ hθ φ hφ_meas hφ_Icc hφ_size θ₁ hθ₁ ↦ ?_
  obtain ⟨g, hg_mono, hg_nn, hg_ae⟩ := hmlr hθ₁.le
  have hex := threshold_excess_power_le hT (hf_nn θ) (hf_int θ) (hf_nn θ₁) (hf_int θ₁)
    (hrep θ) (hrep θ₁) hg_mono hg_ae (t θ) hφ_meas hφ_Icc
  have hpow₀ : ∫ x, ({x : X | T x ≤ t θ}ᶜ).indicator (1 : X → ℝ) x ∂(P θ) = α := by
    rw [integral_indicator_one (hA_meas θ hθ).compl, hcompl_eq, hsize θ hθ]
  have hpow₁ : ∫ x, ({x : X | T x ≤ t θ}ᶜ).indicator (1 : X → ℝ) x ∂(P θ₁) =
      (P θ₁).real ({x : X | T x ≤ t θ}ᶜ) := integral_indicator_one (hA_meas θ hθ).compl
  dsimp only at hex
  rw [hpow₀, hpow₁] at hex
  linarith [mul_nonneg (hg_nn (t θ)) (sub_nonneg.mpr hφ_size)]

end NeymanInversionAndUMA

end PaperLib.ProbabilityTheory

/-! ### Section 2: Clopper–Pearson Confidence Interval and Neyman-Inversion Characterization -/

namespace PaperLib.Statistics

section ClopperPearsonInterval

private noncomputable def cpLower (k n : ℕ) (α : ℝ) : ℝ :=
  if 0 < k then
    if k ≤ n then TauCeti.inverseRegularizedIncompleteBeta (k : ℝ) ((n : ℝ) - k + 1) α else 1
  else 0

private noncomputable def cpUpper (k n : ℕ) (α : ℝ) : ℝ :=
  if k < n then TauCeti.inverseRegularizedIncompleteBeta ((k : ℝ) + 1) ((n : ℝ) - k) (1 - α) else 1

private lemma cpLower_mem_Icc (k n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    cpLower k n α ∈ Icc (0 : ℝ) 1 := by
  dsimp only [cpLower]
  split_ifs with hk0 hkn
  · have hmem := TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo (a := (k : ℝ))
      (b := (n : ℝ) - k + 1) (Nat.cast_pos.mpr hk0)
      (by linarith [Nat.cast_le (α := ℝ).mpr hkn]) hα.1 hα.2
    exact ⟨hmem.1.le, hmem.2.le⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma cpUpper_mem_Icc (k n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    cpUpper k n α ∈ Icc (0 : ℝ) 1 := by
  dsimp only [cpUpper]
  split_ifs with hkn
  · have hmem := TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo (a := (k : ℝ) + 1)
      (b := (n : ℝ) - k) (by positivity)
      (sub_pos.mpr (Nat.cast_lt.mpr hkn)) (sub_pos.mpr hα.2) (by linarith [hα.1])
    exact ⟨hmem.1.le, hmem.2.le⟩
  · exact ⟨zero_le_one, le_rfl⟩

private lemma cpLower_le_iff {k n : ℕ} (hk0 : 0 < k) (hkn : k ≤ n)
    (p : unitInterval) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    cpLower k n α ≤ (p : ℝ) ↔ α ≤ (ProbabilityTheory.binomial n p).real (Ici k) := by
  have htail := TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta (n := n) (m := k) p
  change cpLower k n α ≤ (p : ℝ) ↔ α ≤ (ProbabilityTheory.binomial n p).real {j | k ≤ j}
  rw [htail]; simp only [cpLower, hk0, hkn, ↓reduceIte]
  exact TauCeti.inverseRegularizedIncompleteBeta_le_iff (Nat.cast_pos.mpr hk0)
    (by linarith [Nat.cast_le (α := ℝ).mpr hkn]) hα.1 hα.2

private lemma cpUpper_lt_iff {k n : ℕ} (hkn : k < n)
    (p : unitInterval) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    cpUpper k n α < (p : ℝ) ↔ (ProbabilityTheory.binomial n p).real (Iic k) < α := by
  have ha : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hkn)
  have hcum := TauCeti.Probability.binomial_cumulative_eq_regularizedIncompleteBeta hkn.le p
  change cpUpper k n α < (p : ℝ) ↔ (ProbabilityTheory.binomial n p).real {j | j ≤ k} < α
  rw [hcum]; simp only [cpUpper, hkn, ↓reduceIte]
  have hsym := TauCeti.regularizedIncompleteBeta_symm ha hb (p : ℝ)
  set u := TauCeti.inverseRegularizedIncompleteBeta ((k : ℝ) + 1) ((n : ℝ) - k) (1 - α)
  have hu_mem := TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo ha hb
    (sub_pos.mpr hα.2) (by linarith [hα.1])
  have hu_inv := TauCeti.regularizedIncompleteBeta_inverse ha hb (sub_pos.mpr hα.2)
    (by linarith [hα.1])
  have hstrict := TauCeti.strictMonoOn_regularizedIncompleteBeta ha hb
  have hiff : u < (p : ℝ) ↔
      TauCeti.regularizedIncompleteBeta ((k : ℝ) + 1) ((n : ℝ) - k) u <
        TauCeti.regularizedIncompleteBeta ((k : ℝ) + 1) ((n : ℝ) - k) (p : ℝ) :=
    ⟨fun h ↦ hstrict ⟨hu_mem.1.le, hu_mem.2.le⟩ p.2 h,
      fun h ↦ lt_of_not_ge fun hge ↦
        (hstrict.monotoneOn p.2 ⟨hu_mem.1.le, hu_mem.2.le⟩ hge).not_gt h⟩
  rw [hiff, hu_inv]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma cpLower_eq_one_sub_cpUpper {k n : ℕ} (hkn : k ≤ n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    cpLower k n α = 1 - cpUpper (n - k) n α := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp [cpLower, cpUpper]
  · have hlt : n - k < n := Nat.sub_lt (lt_of_lt_of_le hk0 hkn) hk0
    simp only [cpLower, cpUpper, hk0, hkn, hlt, ↓reduceIte]
    have ha : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
    have hb : (0 : ℝ) < (n : ℝ) - k + 1 := by linarith [Nat.cast_le (α := ℝ).mpr hkn]
    rw [Nat.cast_sub hkn, show (n : ℝ) - ((n : ℝ) - k) = k by ring]
    set u := TauCeti.inverseRegularizedIncompleteBeta ((n : ℝ) - k + 1) (k : ℝ) (1 - α)
    have hu_mem := TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo hb ha
      (sub_pos.mpr hα.2) (by linarith [hα.1])
    have hval : TauCeti.regularizedIncompleteBeta (k : ℝ) ((n : ℝ) - k + 1) (1 - u) = α := by
      rw [TauCeti.regularizedIncompleteBeta_symm ha hb (1 - u), sub_sub_cancel,
        TauCeti.regularizedIncompleteBeta_inverse hb ha (sub_pos.mpr hα.2) (by linarith [hα.1])]
      ring
    rw [← hval]
    exact TauCeti.inverseRegularizedIncompleteBeta_regularizedIncompleteBeta ha hb
      (sub_pos.mpr hu_mem.2) (by linarith [hu_mem.1])

/-- Equal-tailed $(1 - \alpha)$ Clopper–Pearson binomial confidence interval via
`TauCeti.inverseRegularizedIncompleteBeta`. -/
noncomputable def clopperPearsonInterval (k n : ℕ) (α : ℝ) : Set ℝ :=
  Icc
    (if 0 < k then
      if k ≤ n then
        TauCeti.inverseRegularizedIncompleteBeta (k : ℝ) ((n : ℝ) - k + 1) (α / 2)
      else 1
    else 0)
    (if k < n then
      TauCeti.inverseRegularizedIncompleteBeta ((k : ℝ) + 1) ((n : ℝ) - k) (1 - α / 2)
    else 1)

/-- Definitional formula for `clopperPearsonInterval`. -/
theorem clopperPearsonInterval_def (k n : ℕ) (α : ℝ) :
    clopperPearsonInterval k n α =
      Icc
        (if 0 < k then
          if k ≤ n then
            TauCeti.inverseRegularizedIncompleteBeta (k : ℝ) ((n : ℝ) - k + 1) (α / 2)
          else 1
        else 0)
        (if k < n then
          TauCeti.inverseRegularizedIncompleteBeta ((k : ℝ) + 1) ((n : ℝ) - k) (1 - α / 2)
        else 1) := by rfl

/-- Membership characterization of `clopperPearsonInterval`. -/
@[simp, grind =] theorem mem_clopperPearsonInterval_iff {k n : ℕ} {α p : ℝ} :
    p ∈ clopperPearsonInterval k n α ↔
      (if 0 < k then
        if k ≤ n then
          TauCeti.inverseRegularizedIncompleteBeta (k : ℝ) ((n : ℝ) - k + 1) (α / 2)
        else 1
      else 0) ≤ p ∧
      p ≤
        (if k < n then
          TauCeti.inverseRegularizedIncompleteBeta ((k : ℝ) + 1) ((n : ℝ) - k) (1 - α / 2)
        else 1) := by rfl

/-- Antitonicity of `clopperPearsonInterval` in the nominal error level $\alpha \in (0, 1)$. -/
theorem clopperPearsonInterval_antitone_alpha (k n : ℕ) {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Ioo (0 : ℝ) 1) (hle : α₁ ≤ α₂) :
    clopperPearsonInterval k n α₂ ⊆ clopperPearsonInterval k n α₁ := by
  have h1 : α₁ / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα₁.1], by linarith [hα₁.2]⟩
  have h2 : α₂ / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα₂.1], by linarith [hα₂.2]⟩
  rw [clopperPearsonInterval_def, clopperPearsonInterval_def]
  refine Icc_subset_Icc ?_ ?_
  · split_ifs with hk0 hkn
    · exact (TauCeti.strictMonoOn_inverseRegularizedIncompleteBeta (Nat.cast_pos.mpr hk0)
        (by linarith [Nat.cast_le (α := ℝ).mpr hkn])).monotoneOn h1 h2 (by linarith)
    · exact le_rfl
    · exact le_rfl
  · split_ifs with hkn
    · exact (TauCeti.strictMonoOn_inverseRegularizedIncompleteBeta (by positivity)
        (sub_pos.mpr (Nat.cast_lt.mpr hkn))).monotoneOn
        ⟨sub_pos.mpr h2.2, by linarith [h2.1]⟩ ⟨sub_pos.mpr h1.2, by linarith [h1.1]⟩ (by linarith)
    · exact le_rfl

/-- Complementarity symmetry: $p \in \mathrm{CP}(k, n, \alpha) \iff
1 - p \in \mathrm{CP}(n - k, n, \alpha)$ for $k \le n$ and $\alpha \in (0, 1)$. -/
theorem clopperPearsonInterval_symm {k n : ℕ} (hkn : k ≤ n) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (p : ℝ) :
    p ∈ clopperPearsonInterval k n α ↔ 1 - p ∈ clopperPearsonInterval (n - k) n α := by
  have hα2 : α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hL := cpLower_eq_one_sub_cpUpper hkn hα2
  have hU : cpUpper k n (α / 2) = 1 - cpLower (n - k) n (α / 2) := by
    have h := cpLower_eq_one_sub_cpUpper (Nat.sub_le n k) hα2
    rw [Nat.sub_sub_self hkn] at h; linarith
  change (cpLower k n (α / 2) ≤ p ∧ p ≤ cpUpper k n (α / 2)) ↔
    (cpLower (n - k) n (α / 2) ≤ 1 - p ∧ 1 - p ≤ cpUpper (n - k) n (α / 2))
  rw [hL, hU]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith [h2], by linarith [h1]⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith [h2], by linarith [h1]⟩⟩

/-- **Clopper–Pearson as Exact Neyman Test Inversion**: for $k \le n$ and $\alpha \in (0, 1)$,
`clopperPearsonInterval k n α` equals the set of parameters $p \in [0, 1]$ for which $k$ lies in
the two-sided binomial tail acceptance region at level $\alpha / 2$ per tail. -/
theorem clopperPearson_eq_neymanInversion {k n : ℕ} (hkn : k ≤ n) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    clopperPearsonInterval k n α =
      {p ∈ Icc (0 : ℝ) 1 |
        ∀ hp : p ∈ Icc (0 : ℝ) 1,
          (k = 0 ∨ α / 2 ≤ (ProbabilityTheory.binomial n ⟨p, hp⟩).real (Ici k)) ∧
          (k = n ∨ α / 2 ≤ (ProbabilityTheory.binomial n ⟨p, hp⟩).real (Iic k))} := by
  have hα2 : α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  ext p
  change (cpLower k n (α / 2) ≤ p ∧ p ≤ cpUpper k n (α / 2)) ↔ _
  constructor
  · rintro ⟨hL, hU⟩
    have hp : p ∈ Icc (0 : ℝ) 1 :=
      ⟨(cpLower_mem_Icc k n hα2).1.trans hL, hU.trans (cpUpper_mem_Icc k n hα2).2⟩
    refine ⟨hp, fun hp' ↦ ⟨?_, ?_⟩⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · left; rfl
      · right; exact (cpLower_le_iff hk0 hkn ⟨p, hp'⟩ hα2).mp hL
    · rcases eq_or_lt_of_le hkn with rfl | hklt
      · left; rfl
      · right
        have hnot : ¬ cpUpper k n (α / 2) < (⟨p, hp'⟩ : unitInterval) := not_lt.mpr hU
        exact not_lt.mp ((cpUpper_lt_iff hklt ⟨p, hp'⟩ hα2).not.mp hnot)
  · rintro ⟨hp, hacc⟩
    obtain ⟨h1, h2⟩ := hacc hp
    constructor
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simpa [cpLower] using hp.1
      · exact (cpLower_le_iff hk0 hkn ⟨p, hp⟩ hα2).mpr (h1.resolve_left hk0.ne')
    · rcases eq_or_lt_of_le hkn with rfl | hklt
      · simpa [cpUpper] using hp.2
      · exact not_lt.mp ((cpUpper_lt_iff hklt ⟨p, hp⟩ hα2).not.mpr
          (not_lt.mpr (h2.resolve_left hklt.ne)))

end ClopperPearsonInterval

end PaperLib.Statistics

/-! ### Section 3: Sub-Gaussian Mean Intervals and Simultaneous Finite-Grid Empirical CDF Bands -/

namespace PaperLib.ProbabilityTheory

section SubgaussianAndCDFBands

/-- Two-sided sub-Gaussian mean confidence radius $\sigma \sqrt{2 \log(2 / \alpha) / n}$. -/
noncomputable def subgaussianConfidenceRadius (σ : ℝ) (n : ℕ) (α : ℝ) : ℝ :=
  σ * Real.sqrt (2 * Real.log (2 / α) / (n : ℝ))

/-- Definitional formula for `subgaussianConfidenceRadius`. -/
theorem subgaussianConfidenceRadius_def (σ : ℝ) (n : ℕ) (α : ℝ) :
    subgaussianConfidenceRadius σ n α = σ * Real.sqrt (2 * Real.log (2 / α) / (n : ℝ)) := by rfl

/-- For sample size `0`, `subgaussianConfidenceRadius` simplifies to `0`. -/
@[simp, grind =] theorem subgaussianConfidenceRadius_zero_n (σ α : ℝ) :
    subgaussianConfidenceRadius σ 0 α = 0 := by simp [subgaussianConfidenceRadius]

/-- For zero variance proxy `σ = 0`, `subgaussianConfidenceRadius` equals `0`. -/
@[simp, grind =] theorem subgaussianConfidenceRadius_zero_sigma (n : ℕ) (α : ℝ) :
    subgaussianConfidenceRadius 0 n α = 0 := by simp [subgaussianConfidenceRadius]

/-- Nonnegativity of `subgaussianConfidenceRadius` for $0 \le \sigma$. -/
theorem subgaussianConfidenceRadius_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (n : ℕ) (α : ℝ) :
    0 ≤ subgaussianConfidenceRadius σ n α := mul_nonneg hσ (Real.sqrt_nonneg _)

/-- Antitonicity of `subgaussianConfidenceRadius` in $\alpha > 0$ for $0 \le \sigma$. -/
theorem subgaussianConfidenceRadius_antitone_alpha {σ : ℝ} (hσ : 0 ≤ σ) (n : ℕ)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hle : α₁ ≤ α₂) :
    subgaussianConfidenceRadius σ n α₂ ≤ subgaussianConfidenceRadius σ n α₁ := by
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hσ
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) (Nat.cast_nonneg n)
  exact Real.log_le_log (div_pos zero_lt_two (hα₁.trans_le hle))
    (div_le_div_of_nonneg_left zero_le_two hα₁ hle)

/-- Antitonicity of `subgaussianConfidenceRadius` in sample size $n \ge 1$. -/
theorem subgaussianConfidenceRadius_antitone_n {σ α : ℝ} (hσ : 0 ≤ σ) (hα0 : 0 < α) (hα2 : α ≤ 2)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hle : n₁ ≤ n₂) :
    subgaussianConfidenceRadius σ n₂ α ≤ subgaussianConfidenceRadius σ n₁ α := by
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hσ
  have hlog_nn : 0 ≤ Real.log (2 / α) := Real.log_nonneg ((one_le_div hα0).mpr hα2)
  exact div_le_div_of_nonneg_left (mul_nonneg zero_le_two hlog_nn) (by positivity)
    (Nat.cast_le.mpr hle)

private lemma nullMeasurableSet_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : AEMeasurable f P) (r : ℝ) : NullMeasurableSet {ω | |f ω| ≤ r} P :=
  (continuous_abs.measurable.comp_aemeasurable hf).nullMeasurable measurableSet_Iic

private lemma subgaussian_mean_miscoverage_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    {X : Fin n → Ω → ℝ} {μ σ α : ℝ} (hσ : 0 ≤ σ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hind : iIndepFun X P)
    (hsubG : ∀ i : Fin n, HasSubgaussianMGF (fun ω ↦ X i ω - μ) ⟨σ ^ 2, sq_nonneg σ⟩ P) :
    P.real {ω | subgaussianConfidenceRadius σ n α < |(∑ i : Fin n, X i ω) / (n : ℝ) - μ|} ≤
      α := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hsum_eq : ∀ ω, (∑ i : Fin n, X i ω) / (n : ℝ) - μ =
      (∑ i : Fin n, (X i ω - μ)) / (n : ℝ) := fun ω ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      sub_div, mul_div_cancel_left₀ μ hn_ne]
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · have hae_zero : ∀ i : Fin n, (fun ω ↦ X i ω - μ) =ᵐ[P] 0 := fun i ↦ by
      have hi := hsubG i
      have hc0 : (⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩ : ℝ≥0) = 0 := by ext; simp
      rw [hc0] at hi; exact hi.ae_eq_zero_of_hasSubgaussianMGF_zero
    have hae_all : ∀ᵐ ω ∂P, ∀ i : Fin n, X i ω - μ = 0 := ae_all_iff.mpr hae_zero
    have hzero : P {ω | subgaussianConfidenceRadius 0 n α <
        |(∑ i : Fin n, X i ω) / (n : ℝ) - μ|} = 0 := by
      refine measure_mono_null (t := {ω | ¬ ∀ i : Fin n, X i ω - μ = 0}) ?_ hae_all
      intro ω hω hall
      have h0 : (∑ i : Fin n, X i ω) / (n : ℝ) - μ = 0 := by
        rw [hsum_eq ω, Finset.sum_eq_zero (fun i _ ↦ hall i), zero_div]
      simp only [mem_ofPred_eq, subgaussianConfidenceRadius_zero_sigma, h0, abs_zero,
        lt_self_iff_false] at hω
    rw [measureReal_def, hzero]; simpa using hα0.le
  · let Y : Fin n → Ω → ℝ := fun i ω ↦ X i ω - μ
    have hindY : iIndepFun Y P :=
      hind.comp (fun _ x ↦ x - μ) (fun _ ↦ measurable_id.sub measurable_const)
    let c : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    have hS : HasSubgaussianMGF (fun ω ↦ ∑ i ∈ Finset.univ, Y i ω) (∑ _i : Fin n, c) P :=
      HasSubgaussianMGF.sum_of_iIndepFun hindY (fun i _ ↦ hsubG i)
    let r : ℝ := subgaussianConfidenceRadius σ n α
    let ε : ℝ := (n : ℝ) * r
    have hε_nn : 0 ≤ ε := mul_nonneg hn_pos.le (subgaussianConfidenceRadius_nonneg hσ_pos.le n α)
    have hsub : {ω | r < |(∑ i : Fin n, X i ω) / (n : ℝ) - μ|} ⊆
        {ω | ε ≤ ∑ i : Fin n, Y i ω} ∪ {ω | ε ≤ -∑ i : Fin n, Y i ω} := by
      intro ω hω
      simp only [mem_ofPred_eq, hsum_eq ω, abs_div, abs_of_pos hn_pos, lt_div_iff₀ hn_pos] at hω
      have hgt : ε < |∑ i : Fin n, Y i ω| := by simpa only [ε, mul_comm] using hω
      rcases le_or_gt 0 (∑ i : Fin n, Y i ω) with hS0 | hS0
      · left; exact (by rwa [abs_of_nonneg hS0] at hgt : ε < _).le
      · right; exact (by rwa [abs_of_neg hS0] at hgt : ε < _).le
    have hpos_tail := hS.measure_ge_le hε_nn
    have hneg_tail := hS.neg.measure_ge_le hε_nn
    have hlog_nn : 0 ≤ Real.log (2 / α) := Real.log_nonneg ((one_le_div hα0).mpr (by linarith))
    have hc_coe : ((∑ _i : Fin n, c : ℝ≥0) : ℝ) = (n : ℝ) * σ ^ 2 := by
      rw [NNReal.coe_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; rfl
    have hexp_eq : Real.exp (-ε ^ 2 / (2 * ((∑ _i : Fin n, c : ℝ≥0) : ℝ))) = α / 2 := by
      rw [hc_coe]
      have hsq : ε ^ 2 = 2 * (n : ℝ) * σ ^ 2 * Real.log (2 / α) := by
        dsimp only [ε, r, subgaussianConfidenceRadius]
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hn_ne]
      have harg : -ε ^ 2 / (2 * ((n : ℝ) * σ ^ 2)) = -Real.log (2 / α) := by
        rw [hsq]; field_simp [hn_ne, hσ_pos.ne']
      rw [harg, Real.exp_neg, Real.exp_log (div_pos zero_lt_two hα0), inv_div]
    rw [hexp_eq] at hpos_tail hneg_tail
    calc P.real {ω | r < |(∑ i : Fin n, X i ω) / (n : ℝ) - μ|}
        ≤ P.real ({ω | ε ≤ ∑ i : Fin n, Y i ω} ∪ {ω | ε ≤ -∑ i : Fin n, Y i ω}) :=
          measureReal_mono hsub (measure_ne_top P _)
      _ ≤ P.real {ω | ε ≤ ∑ i : Fin n, Y i ω} + P.real {ω | ε ≤ -∑ i : Fin n, Y i ω} :=
          measureReal_union_le _ _
      _ ≤ α / 2 + α / 2 := add_le_add hpos_tail hneg_tail
      _ = α := by ring

/-- **Two-Sided Sub-Gaussian Mean Confidence Interval**: for $n \ge 1$ independent random
variables with centered $\sigma^2$-sub-Gaussian MGF,
$P(|\bar{X}_n - \mu| \le \sigma\sqrt{2 \log(2/\alpha)/n}) \ge 1 - \alpha$. -/
theorem subgaussian_mean_confidenceInterval_valid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    {X : Fin n → Ω → ℝ} {μ σ α : ℝ} (hσ : 0 ≤ σ) (hα : 0 < α)
    (hind : iIndepFun X P)
    (hsubG : ∀ i : Fin n, HasSubgaussianMGF (fun ω ↦ X i ω - μ) ⟨σ ^ 2, sq_nonneg σ⟩ P) :
    1 - α ≤ P.real {ω | |(∑ i : Fin n, X i ω) / (n : ℝ) - μ| ≤
      subgaussianConfidenceRadius σ n α} := by
  by_cases hα1 : 1 ≤ α
  · exact (sub_nonpos.mpr hα1).trans measureReal_nonneg
  · have hα_le : α ≤ 1 := (lt_of_not_ge hα1).le
    have hmeas_X : ∀ i : Fin n, AEMeasurable (X i) P := fun i ↦ by
      simpa only [sub_add_cancel] using (hsubG i).aemeasurable.add_const μ
    have hmeas_avg : AEMeasurable (fun ω ↦ (∑ i : Fin n, X i ω) / (n : ℝ) - μ) P :=
      ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hmeas_X i).div_const (n : ℝ)).sub_const μ
    have hnull := nullMeasurableSet_abs_le hmeas_avg (subgaussianConfidenceRadius σ n α)
    have hcompl : ({ω | |(∑ i : Fin n, X i ω) / (n : ℝ) - μ| ≤
        subgaussianConfidenceRadius σ n α}ᶜ) =
        {ω | subgaussianConfidenceRadius σ n α < |(∑ i : Fin n, X i ω) / (n : ℝ) - μ|} := by
      ext ω; simp [not_le]
    have hmisc := subgaussian_mean_miscoverage_le hn hσ hα hα_le hind hsubG
    have hcomp_eq := probReal_compl_eq_one_sub₀ hnull
    rw [hcompl] at hcomp_eq; linarith

/-- **Simultaneous Finite-Grid Empirical CDF Confidence Band**: for $n \ge 1$ i.i.d. real random
variables and any finite grid $t_1, \dots, t_m$ ($m \ge 1$), the simultaneous band
$\max_{j} |\widehat{F}_n(t_j) - F(t_j)| \le \sqrt{\log(2m/\alpha)/(2n)}$ holds with probability
at least $1 - \alpha$. -/
theorem hoeffding_simultaneous_cdfBand_valid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {X : Fin n → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ i j : Fin n, IdentDistrib (X i) (X j) P P)
    (t : Fin m → ℝ) {α : ℝ} (hα : 0 < α) :
    1 - α ≤ P.real {ω | ∀ j : Fin m,
      |(∑ i : Fin n, (Iic (t j)).indicator (1 : ℝ → ℝ) (X i ω)) / (n : ℝ) -
        P.real {ω' | X ⟨0, hn⟩ ω' ≤ t j}| ≤
      Real.sqrt (Real.log (2 * (m : ℝ) / α) / (2 * (n : ℝ)))} := by
  by_cases hα1 : 1 ≤ α
  · exact (sub_nonpos.mpr hα1).trans measureReal_nonneg
  · have hα_le : α ≤ 1 := (lt_of_not_ge hα1).le
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hαm_pos : 0 < α / (m : ℝ) := div_pos hα hm_pos
    have hαm_le : α / (m : ℝ) ≤ 1 :=
      (div_le_one hm_pos).mpr (hα_le.trans (Nat.one_le_cast.mpr hm))
    let r : ℝ := Real.sqrt (Real.log (2 * (m : ℝ) / α) / (2 * (n : ℝ)))
    let Z : Fin m → Fin n → Ω → ℝ := fun j i ω ↦ (Iic (t j)).indicator (1 : ℝ → ℝ) (X i ω)
    let F : Fin m → ℝ := fun j ↦ P.real {ω' | X ⟨0, hn⟩ ω' ≤ t j}
    have hr_eq : r = subgaussianConfidenceRadius (1 / 2) n (α / (m : ℝ)) := by
      dsimp only [r]
      rw [subgaussianConfidenceRadius_def]
      have hq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← hq, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4), div_div_eq_mul_div]
      congr 1; ring
    have hmeas_X : ∀ i : Fin n, AEMeasurable (X i) P := fun i ↦ (hident i i).aemeasurable_fst
    have hmeas_ind (j : Fin m) : Measurable ((Iic (t j)).indicator (1 : ℝ → ℝ)) :=
      measurable_const.indicator measurableSet_Iic
    have hfail (j : Fin m) :
        P.real {ω | r < |(∑ i : Fin n, Z j i ω) / (n : ℝ) - F j|} ≤ α / (m : ℝ) := by
      have hindZ : iIndepFun (Z j) P :=
        hind.comp (fun _ x ↦ (Iic (t j)).indicator (1 : ℝ → ℝ) x) (fun _ ↦ hmeas_ind j)
      have hsubG : ∀ i : Fin n,
          HasSubgaussianMGF (fun ω ↦ Z j i ω - F j) ⟨(1 / 2 : ℝ) ^ 2, sq_nonneg _⟩ P := by
        intro i
        have hZ_meas : AEMeasurable (Z j i) P := (hmeas_ind j).comp_aemeasurable (hmeas_X i)
        have hZ_bnd : ∀ᵐ ω ∂P, Z j i ω ∈ Icc (0 : ℝ) 1 := Eventually.of_forall fun ω ↦ by
          by_cases h : X i ω ∈ Iic (t j) <;> simp [Z, h]
        have hZ_mean : ∫ ω, Z j i ω ∂P = F j := by
          have hid : ∫ ω, Z j i ω ∂P = ∫ ω, Z j ⟨0, hn⟩ ω ∂P :=
            ((hident i ⟨0, hn⟩).comp (hmeas_ind j)).integral_eq
          rw [hid]
          have hpre : (fun ω ↦ Z j ⟨0, hn⟩ ω) =
              (X ⟨0, hn⟩ ⁻¹' Iic (t j)).indicator (1 : Ω → ℝ) := by
            ext ω; by_cases h : X ⟨0, hn⟩ ω ∈ Iic (t j) <;> simp [Z, h]
          rw [hpre]
          obtain ⟨s, hs_meas, hs_ae⟩ :=
            (hmeas_X ⟨0, hn⟩).nullMeasurable (measurableSet_Iic (a := t j))
          have hAE : (X ⟨0, hn⟩ ⁻¹' Iic (t j)).indicator (1 : Ω → ℝ) =ᵐ[P] s.indicator 1 := by
            filter_upwards [hs_ae] with ω hω
            by_cases h : ω ∈ s
            · rw [indicator_of_mem (hω.mpr h), indicator_of_mem h]
            · rw [indicator_of_notMem (fun h' ↦ h (hω.mp h')), indicator_of_notMem h]
          rw [integral_congr_ae hAE, integral_indicator_one hs_meas]
          have hmeas_eq : P (X ⟨0, hn⟩ ⁻¹' Iic (t j)) = P s := measure_congr hs_ae
          simpa only [F, measureReal_def, Set.preimage, mem_Iic] using
            congrArg ENNReal.toReal hmeas_eq.symm
        have hi := hasSubgaussianMGF_of_mem_Icc hZ_meas hZ_bnd
        have hceq : (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 = (⟨(1 / 2 : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) := by
          apply NNReal.eq
          change (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) ^ 2
          rw [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs]
          norm_num
        rw [hZ_mean] at hi; exact hceq ▸ hi
      rw [hr_eq]
      exact subgaussian_mean_miscoverage_le hn (by norm_num) hαm_pos hαm_le hindZ hsubG
    have hnull_all : NullMeasurableSet
        {ω | ∀ j : Fin m, |(∑ i : Fin n, Z j i ω) / (n : ℝ) - F j| ≤ r} P := by
      have heq : {ω | ∀ j : Fin m, |(∑ i : Fin n, Z j i ω) / (n : ℝ) - F j| ≤ r} =
          ⋂ j : Fin m, {ω | |(∑ i : Fin n, Z j i ω) / (n : ℝ) - F j| ≤ r} := by ext ω; simp
      rw [heq]
      refine NullMeasurableSet.iInter fun j ↦ nullMeasurableSet_abs_le ?_ r
      exact ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        (hmeas_ind j).comp_aemeasurable (hmeas_X i)).div_const (n : ℝ)).sub_const (F j)
    have hcompl : ({ω | ∀ j : Fin m, |(∑ i : Fin n, Z j i ω) / (n : ℝ) - F j| ≤ r}ᶜ) =
        ⋃ j : Fin m, {ω | r < |(∑ i : Fin n, Z j i ω) / (n : ℝ) - F j|} := by ext ω; simp [not_le]
    have hunion : P.real (⋃ j : Fin m, {ω | r < |(∑ i : Fin n, Z j i ω) / (n : ℝ) - F j|}) ≤ α :=
      calc P.real (⋃ j : Fin m, {ω | r < |(∑ i : Fin n, Z j i ω) / (n : ℝ) - F j|})
          ≤ ∑ j : Fin m, P.real {ω | r < |(∑ i : Fin n, Z j i ω) / (n : ℝ) - F j|} :=
            measureReal_iUnion_fintype_le _
        _ ≤ ∑ _j : Fin m, (α / (m : ℝ)) := Finset.sum_le_sum fun j _ ↦ hfail j
        _ = α := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ α hm_pos.ne']
    have hcomp_eq := probReal_compl_eq_one_sub₀ hnull_all
    rw [hcompl] at hcomp_eq; linarith

end SubgaussianAndCDFBands

/-! ### Section 4: Anytime-Valid Confidence Sequence Bundled Theorem -/

section VilleAndAnytimeValid

open PaperLib.Statistics.Confidence.AnytimeValid

variable {Ω Θ : Type*} {mΩ : MeasurableSpace Ω}

/-- **Ville Test-Supermartingale Inversion for Anytime-Valid Confidence Sequences**: inverting a
family of test supermartingales $(M_\theta)$ at threshold $1 / \alpha$ yields a time-uniform
$(1 - \alpha)$-confidence sequence with simultaneous positive-time coverage and optional-stopping
validity at every $\mathcal{F}$-stopping time $\tau : \Omega \to \mathbb{N} \cup \{\infty\}$. -/
theorem villeSupermartingale_anytimeConfidenceSeq {ℱ : Filtration ℕ mΩ}
    {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {M : Θ → ℕ → Ω → ℝ} {α : ℝ} (hα : 0 < α)
    (hM : ∀ θ, IsTestSupermartingale (M θ) ℱ (P θ)) :
    IsConfidenceSequence ℱ P (eProcessConfidenceSeq M α) α ∧
      (∀ θ : Θ, 1 - α ≤ (P θ).real {ω | ∀ t ≥ 1, θ ∈ eProcessConfidenceSeq M α t ω}) ∧
      (∀ θ : Θ, ∀ τ : Ω → WithTop ℕ, IsStoppingTime ℱ τ →
        1 - α ≤ (P θ).real {ω | τ ω ≠ ⊤ → θ ∈ stoppedValue (eProcessConfidenceSeq M α) τ ω} ∧
        (P θ).real {ω | τ ω ≠ ⊤ ∧ θ ∉ stoppedValue (eProcessConfidenceSeq M α) τ ω} ≤ α) := by
  have hE : ∀ θ, IsEProcess (M θ) ℱ (P θ) := fun θ ↦ (hM θ).isEProcess
  have hCS := isConfidenceSequence_eProcessConfidenceSeq hα hE
  refine ⟨hCS,
    fun θ ↦ measureReal_forall_pos_mem_ge_of_isConfidenceSequence hCS θ,
    fun θ τ hτ ↦
      ⟨measureReal_stoppedValue_mem_ge_of_isConfidenceSequence hCS θ τ,
        measureReal_stoppedValue_notMem_eProcessConfidenceSeq_le hα (hE θ) hτ⟩⟩

end VilleAndAnytimeValid

/-! ### Section 5: Concrete Non-Degenerate Zero-Axiom Witnesses -/

section Witnesses

private noncomputable def mlrDensity : Bool → Bool → ℝ
  | false, false | true, true => 2 / 3
  | false, true | true, false => 1 / 3

private noncomputable abbrev mlrMeasure (θ : Bool) : Measure Bool :=
  Measure.count.withDensity (fun x ↦ ENNReal.ofReal (mlrDensity θ x))

private lemma mlrMeasure_apply (θ : Bool) (s : Set Bool) :
    mlrMeasure θ s = ∑' x : Bool, s.indicator (fun y ↦ ENNReal.ofReal (mlrDensity θ y)) x := by
  rw [mlrMeasure, withDensity_apply _ .of_discrete, ← lintegral_indicator .of_discrete,
    lintegral_count]

private lemma isProbabilityMeasure_mlrMeasure (θ : Bool) : IsProbabilityMeasure (mlrMeasure θ) := by
  refine ⟨?_⟩; rw [mlrMeasure_apply, tsum_fintype]
  cases θ <;> simp only [Fintype.sum_bool, indicator_univ, mlrDensity] <;>
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] <;> norm_num

private lemma mlrMeasure_real_singleton (θ x : Bool) :
    (mlrMeasure θ).real {x} = mlrDensity θ x := by
  have hnn : 0 ≤ mlrDensity θ x := by cases θ <;> cases x <;> norm_num [mlrDensity]
  rw [measureReal_def, mlrMeasure_apply, tsum_eq_single x (fun y hy ↦ by simp [hy]),
    indicator_of_mem (mem_singleton x), ENNReal.toReal_ofReal hnn]

private lemma mlrMeasure_real_univ (θ : Bool) : (mlrMeasure θ).real univ = 1 :=
  have := isProbabilityMeasure_mlrMeasure θ; probReal_univ

/-- **Concrete witness separating UMA and non-UMA confidence sets in a two-point MLR model**:
on `Θ = Bool`, `X = Bool`, the threshold-inverted confidence set `C_uma` is UMA at level
$1 - 1/3 = 2/3$ against `{θ' | θ < θ'}`, whereas the trivial valid confidence set `C_bad x = univ`
fails UMA optimality. -/
theorem exists_nontrivial_isUMAConfidenceSet_and_not :
    ∃ (P : Bool → Measure Bool) (C_uma C_bad : Bool → Set Bool),
      (∀ θ, IsProbabilityMeasure (P θ)) ∧ P false ≠ P true ∧ C_uma false ≠ C_uma true ∧
      IsUMAConfidenceSet P univ (fun θ ↦ {θ' | θ < θ'}) C_uma (1 / 3) ∧
      (∀ θ, 1 - (1 / 3 : ℝ) ≤ (P θ).real {x : Bool | θ ∈ C_bad x}) ∧
      ¬ IsUMAConfidenceSet P univ (fun θ ↦ {θ' | θ < θ'}) C_bad (1 / 3) := by
  let T : Bool → ℝ := fun x ↦ if x then 1 else 0
  let A_uma : Bool → Set Bool := fun θ ↦ if θ then univ else {false}
  let C_uma : Bool → Set Bool := fun x ↦ {θ ∈ univ | x ∈ A_uma θ}
  let C_bad : Bool → Set Bool := fun _ ↦ univ
  have : ∀ θ, IsProbabilityMeasure (mlrMeasure θ) := isProbabilityMeasure_mlrMeasure
  have hP_ne : mlrMeasure false ≠ mlrMeasure true := fun h ↦ by
    have h1 : (mlrMeasure false).real {false} = (mlrMeasure true).real {false} := by rw [h]
    rw [mlrMeasure_real_singleton, mlrMeasure_real_singleton] at h1; norm_num [mlrDensity] at h1
  have hC_ne : C_uma false ≠ C_uma true := fun h ↦ by
    have hmem : false ∈ C_uma false := by simp [C_uma, A_uma]
    rw [h] at hmem; simp [C_uma, A_uma] at hmem
  have hmlr : ∀ ⦃θ₀ θ₁ : Bool⦄, θ₀ ≤ θ₁ →
      ∃ g : ℝ → ℝ, Monotone g ∧ (∀ u, 0 ≤ g u) ∧
        mlrDensity θ₁ =ᵐ[(Measure.count : Measure Bool)] fun x ↦ g (T x) * mlrDensity θ₀ x := by
    intro θ₀ θ₁ hθ
    cases θ₀ <;> cases θ₁
    · exact ⟨fun _ ↦ 1, monotone_const, fun _ ↦ zero_le_one,
        Eventually.of_forall fun x ↦ by cases x <;> simp [mlrDensity]⟩
    · refine ⟨fun u ↦ if u ≤ 0 then 1 / 2 else 2, fun u v huv ↦ by
          by_cases hu : u ≤ 0 <;> by_cases hv : v ≤ 0 <;> simp [hu, hv] <;> linarith,
        fun u ↦ by dsimp only; split_ifs <;> norm_num,
        Eventually.of_forall fun x ↦ by cases x <;> norm_num [T, mlrDensity]⟩
    · exact absurd hθ (by decide)
    · exact ⟨fun _ ↦ 1, monotone_const, fun _ ↦ zero_le_one,
        Eventually.of_forall fun x ↦ by cases x <;> simp [mlrDensity]⟩
  have hrep : ∀ θ (ψ : Bool → ℝ), Measurable ψ → (∀ x, ψ x ∈ Icc (0 : ℝ) 1) →
      ∫ x, ψ x ∂(mlrMeasure θ) = ∫ x, ψ x * mlrDensity θ x ∂Measure.count := fun θ ψ _ _ ↦ by
    rw [mlrMeasure, integral_withDensity_eq_integral_toReal_smul
      (Measurable.of_discrete.ennreal_ofReal) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1 with x
    have hnn : 0 ≤ mlrDensity θ x := by cases θ <;> cases x <;> norm_num [mlrDensity]
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, mul_comm]
  have hKR : IsUMAConfidenceSet mlrMeasure {false} (fun θ ↦ {θ' | θ < θ'})
      (fun x ↦ {θ ∈ ({false} : Set Bool) | T x ≤ 0}) (1 / 3) := by
    refine isUMAConfidenceSet_of_mlr (μ := (Measure.count : Measure Bool))
      (T := T) .of_discrete (fun θ x ↦ by cases θ <;> cases x <;> norm_num [mlrDensity])
      (fun _ ↦ Integrable.of_finite) hrep hmlr (Θ₀ := {false}) (t := fun _ ↦ 0) (α := 1 / 3) ?_
    rintro θ rfl
    rw [show {x : Bool | (0 : ℝ) < T x} = {true} by ext x; cases x <;> norm_num [T]]
    exact mlrMeasure_real_singleton false true
  have hC_uma_cov : ∀ θ ∈ (univ : Set Bool), 1 - (1 / 3 : ℝ) ≤
      (mlrMeasure θ).real {x : Bool | θ ∈ C_uma x} := fun θ _ ↦ by
    rw [show {x : Bool | θ ∈ C_uma x} = A_uma θ by ext x; simp [C_uma]]
    cases θ
    · simp only [A_uma, Bool.false_eq_true, ↓reduceIte, mlrMeasure_real_singleton, mlrDensity]
      norm_num
    · simp only [A_uma, ↓reduceIte, mlrMeasure_real_univ]; norm_num
  have hUMA : IsUMAConfidenceSet mlrMeasure univ (fun θ ↦ {θ' | θ < θ'}) C_uma (1 / 3) := by
    refine ⟨fun _ ↦ subset_univ _, hC_uma_cov, fun _ _ ↦ .of_discrete,
      fun C' _ hC'_cov _ θ _ θ' hθ' ↦ ?_⟩
    cases θ
    · have hle := hKR.2.2.2 (fun x ↦ C' x ∩ {false}) (fun _ ↦ inter_subset_right)
        (fun _ h ↦ by subst h; simpa using hC'_cov false (mem_univ false))
        (fun _ _ ↦ .of_discrete) false (mem_singleton false) θ' hθ'
      have hf1 : {x : Bool | false ∈ C_uma x} =
          {x : Bool | false ∈ {θ ∈ ({false} : Set Bool) | T x ≤ 0}} := by
        ext x; cases x <;> simp [C_uma, A_uma, T]
      have hf2 : {x : Bool | false ∈ C' x ∩ {false}} = {x : Bool | false ∈ C' x} := by ext x; simp
      rwa [hf1, ← hf2]
    · exact absurd hθ' (by simp)
  have hC_bad_cov : ∀ θ : Bool, 1 - (1 / 3 : ℝ) ≤ (mlrMeasure θ).real {x : Bool | θ ∈ C_bad x} :=
    fun θ ↦ by simp only [C_bad, mem_univ, ofPred_true, mlrMeasure_real_univ]; norm_num
  have hnot_UMA : ¬ IsUMAConfidenceSet mlrMeasure univ (fun θ ↦ {θ' | θ < θ'}) C_bad (1 / 3) := by
    intro hbad
    have hle := hbad.2.2.2 C_uma (fun _ ↦ subset_univ _) hC_uma_cov (fun _ _ ↦ .of_discrete)
      false (mem_univ false) true (by decide)
    rw [show {x : Bool | false ∈ C_bad x} = univ by ext x; simp [C_bad],
      show {x : Bool | false ∈ C_uma x} = {false} by ext x; cases x <;> simp [C_uma, A_uma],
      mlrMeasure_real_univ, mlrMeasure_real_singleton] at hle
    norm_num [mlrDensity] at hle
  exact ⟨mlrMeasure, C_uma, C_bad, isProbabilityMeasure_mlrMeasure, hP_ne, hC_ne,
    hUMA, hC_bad_cov, hnot_UMA⟩

/-- **Concrete exact Clopper–Pearson witness at $n = 2$, $\alpha = 1 / 2$**: explicit closed-form
intervals $[0, 1/2]$ ($k = 0$) and $[1/2, 1]$ ($k = 2$), non-degeneracy, and exact coverage. -/
private theorem clopperPearsonInterval_two_half_witness :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    PaperLib.Statistics.clopperPearsonInterval 0 2 (1 / 2) = Icc (0 : ℝ) (1 / 2) ∧
    PaperLib.Statistics.clopperPearsonInterval 2 2 (1 / 2) = Icc (1 / 2 : ℝ) 1 ∧
    PaperLib.Statistics.clopperPearsonInterval 0 2 (1 / 2) ≠
      PaperLib.Statistics.clopperPearsonInterval 2 2 (1 / 2) ∧
    1 / 2 ≤ (ProbabilityTheory.binomial 2 p).real
      {k : ℕ | (p : ℝ) ∈ PaperLib.Statistics.clopperPearsonInterval k 2 (1 / 2)} := by
  intro p
  have hU0 : TauCeti.inverseRegularizedIncompleteBeta ((0 : ℕ) + 1 : ℝ) ((2 : ℕ) - (0 : ℕ) : ℝ)
      (1 - (1 / 2 : ℝ) / 2) = 1 / 2 := by
    have hval : TauCeti.regularizedIncompleteBeta ((0 : ℕ) + 1 : ℝ) ((2 : ℕ) - (0 : ℕ) : ℝ)
        (1 / 2) = 1 - (1 / 2 : ℝ) / 2 := by
      norm_num [TauCeti.regularizedIncompleteBeta_one_left (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    rw [← hval]
    exact TauCeti.inverseRegularizedIncompleteBeta_regularizedIncompleteBeta
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL2 : TauCeti.inverseRegularizedIncompleteBeta (2 : ℝ) ((2 : ℝ) - 2 + 1)
      ((1 / 2 : ℝ) / 2) = 1 / 2 := by
    have hval : TauCeti.regularizedIncompleteBeta (2 : ℝ) ((2 : ℝ) - 2 + 1) (1 / 2) =
        (1 / 2 : ℝ) / 2 := by
      norm_num [TauCeti.regularizedIncompleteBeta_one_right (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    rw [← hval]
    exact TauCeti.inverseRegularizedIncompleteBeta_regularizedIncompleteBeta
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h0 : PaperLib.Statistics.clopperPearsonInterval 0 2 (1 / 2) = Icc (0 : ℝ) (1 / 2) := by
    rw [PaperLib.Statistics.clopperPearsonInterval_def]
    simp only [lt_self_iff_false, ↓reduceIte, Nat.ofNat_pos, hU0]
  have h2 : PaperLib.Statistics.clopperPearsonInterval 2 2 (1 / 2) = Icc (1 / 2 : ℝ) 1 := by
    rw [PaperLib.Statistics.clopperPearsonInterval_def]
    simp only [Nat.ofNat_pos, le_refl, ↓reduceIte, lt_self_iff_false, Nat.cast_ofNat, hL2]
  have hne : PaperLib.Statistics.clopperPearsonInterval 0 2 (1 / 2) ≠
      PaperLib.Statistics.clopperPearsonInterval 2 2 (1 / 2) := by
    rw [h0, h2]; intro heq
    have hmem : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
    rw [heq] at hmem; norm_num at hmem
  have h1 : (p : ℝ) ∈ PaperLib.Statistics.clopperPearsonInterval 1 2 (1 / 2) := by
    rw [PaperLib.Statistics.clopperPearson_eq_neymanInversion (by decide : 1 ≤ 2)
      (α := 1 / 2) ⟨by norm_num, by norm_num⟩]
    refine ⟨p.2, fun hp ↦ ⟨Or.inr ?_, Or.inr ?_⟩⟩
    · have hp_eq : (⟨(p : ℝ), hp⟩ : unitInterval) = p := Subtype.ext rfl
      rw [hp_eq]
      change (1 / 2 : ℝ) / 2 ≤ (ProbabilityTheory.binomial 2 p).real {j : ℕ | 1 ≤ j}
      rw [TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta]
      norm_num [p, TauCeti.regularizedIncompleteBeta_one_left (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    · have hp_eq : (⟨(p : ℝ), hp⟩ : unitInterval) = p := Subtype.ext rfl
      rw [hp_eq]
      change (1 / 2 : ℝ) / 2 ≤ (ProbabilityTheory.binomial 2 p).real {j : ℕ | j ≤ 1}
      rw [TauCeti.Probability.binomial_cumulative_eq_regularizedIncompleteBeta (by decide : 1 ≤ 2)]
      norm_num [p, TauCeti.regularizedIncompleteBeta_one_left (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  have hsub : Iic 2 ⊆
      {k : ℕ | (p : ℝ) ∈ PaperLib.Statistics.clopperPearsonInterval k 2 (1 / 2)} := by
    intro k hk
    rw [mem_Iic] at hk
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [mem_ofPred_eq, h0]; norm_num [p]
    · exact h1
    · rw [mem_ofPred_eq, h2]; norm_num [p]
  have hcov : (1 / 2 : ℝ) ≤ (ProbabilityTheory.binomial 2 p).real
      {k : ℕ | (p : ℝ) ∈ PaperLib.Statistics.clopperPearsonInterval k 2 (1 / 2)} := by
    have hfull : (ProbabilityTheory.binomial 2 p).real (Iic 2) = 1 := by
      rw [TauCeti.Probability.binomial_real_Iic]; simp
    have hmono := measureReal_mono (μ := ProbabilityTheory.binomial 2 p) hsub (measure_ne_top _ _)
    linarith
  exact ⟨h0, h2, hne, hcov⟩

private noncomputable abbrev fairCoin : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

private lemma integral_fairCoin (g : Bool → ℝ) :
    ∫ b, g b ∂fairCoin = (1 / 2) * g true + (1 / 2) * g false := by
  simp only [fairCoin, integral_bernoulliMeasure, smul_eq_mul]; ring

/-- **Concrete non-degenerate sub-Gaussian mean and simultaneous CDF band witness**: two i.i.d.
fair Bernoulli indicators on `Fin 2 → Bool` satisfy both
`subgaussian_mean_confidenceInterval_valid` and `hoeffding_simultaneous_cdfBand_valid` at
$\alpha = 1 / 2$ with strictly positive radii and distinct grid thresholds. -/
private theorem exists_nontrivial_subgaussian_cdfBand_witness :
    ∃ (P : Measure (Fin 2 → Bool)) (X : Fin 2 → (Fin 2 → Bool) → ℝ) (t : Fin 2 → ℝ),
      IsProbabilityMeasure P ∧
      X 0 (fun _ ↦ true) ≠ X 0 (fun _ ↦ false) ∧
      t 0 ≠ t 1 ∧
      0 < subgaussianConfidenceRadius (1 / 2) 2 (1 / 2) ∧
      1 - (1 / 2 : ℝ) ≤ P.real {ω | |(∑ i : Fin 2, X i ω) / (2 : ℝ) - 1 / 2| ≤
        subgaussianConfidenceRadius (1 / 2) 2 (1 / 2)} ∧
      0 < Real.sqrt (Real.log (2 * (2 : ℝ) / (1 / 2)) / (2 * (2 : ℝ))) ∧
      1 - (1 / 2 : ℝ) ≤ P.real {ω | ∀ j : Fin 2,
        |(∑ i : Fin 2, (Iic (t j)).indicator (1 : ℝ → ℝ) (X i ω)) / (2 : ℝ) -
          P.real {ω' | X 0 ω' ≤ t j}| ≤
        Real.sqrt (Real.log (2 * (2 : ℝ) / (1 / 2)) / (2 * (2 : ℝ)))} := by
  let P : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ fairCoin)
  let g : Bool → ℝ := fun b ↦ if b then 1 else 0
  let X : Fin 2 → (Fin 2 → Bool) → ℝ := fun i ω ↦ g (ω i)
  let t : Fin 2 → ℝ := fun j ↦ (j : ℝ)
  have hind : iIndepFun X P :=
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ fairCoin) (X := fun _ ↦ g)
      (fun _ ↦ (measurable_of_finite g).aemeasurable)
  have hmean : ∀ i : Fin 2, ∫ ω, X i ω ∂P = 1 / 2 := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ fairCoin) i
    have hcomp : ∫ b, g b ∂fairCoin = ∫ ω, X i ω ∂P := by
      rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
        (measurable_of_finite g).aestronglyMeasurable]
    rw [← hcomp, integral_fairCoin]; norm_num [g]
  have hsubG : ∀ i : Fin 2,
      HasSubgaussianMGF (fun ω ↦ X i ω - 1 / 2) ⟨(1 / 2 : ℝ) ^ 2, sq_nonneg _⟩ P := fun i ↦ by
    have hi := hasSubgaussianMGF_of_mem_Icc
      (measurable_of_finite (X i)).aemeasurable
      (Eventually.of_forall fun ω ↦ by cases h : ω i <;> simp [X, g, h] :
        ∀ᵐ ω ∂P, X i ω ∈ Icc (0 : ℝ) 1)
    have hceq : (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 = (⟨(1 / 2 : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) := by
      apply NNReal.eq
      change (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) ^ 2
      rw [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs]
      norm_num
    rw [hmean i] at hi; exact hceq ▸ hi
  have hident : ∀ i j : Fin 2, IdentDistrib (X i) (X j) P P := fun i j ↦ by
    refine ⟨(measurable_of_finite (X i)).aemeasurable,
      (measurable_of_finite (X j)).aemeasurable, ?_⟩
    have hmap (k : Fin 2) : P.map (X k) = fairCoin.map g := by
      have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ fairCoin) k
      change P.map (g ∘ fun ω : Fin 2 → Bool ↦ ω k) = fairCoin.map g
      rw [← Measure.map_map (measurable_of_finite g) (measurable_pi_apply k), hmp.map_eq]
    rw [hmap i, hmap j]
  have hcov_mean := subgaussian_mean_confidenceInterval_valid (P := P) (n := 2) (by decide)
    (X := X) (μ := 1 / 2) (σ := 1 / 2) (α := 1 / 2) (by norm_num) (by norm_num) hind hsubG
  have hcov_cdf := hoeffding_simultaneous_cdfBand_valid (P := P) (n := 2) (m := 2)
    (by decide) (by decide) (X := X) hind hident t (α := 1 / 2) (by norm_num)
  have hrad_mean : 0 < subgaussianConfidenceRadius (1 / 2) 2 (1 / 2) := by
    rw [subgaussianConfidenceRadius_def]
    exact mul_pos (by norm_num)
      (Real.sqrt_pos.mpr (div_pos (mul_pos zero_lt_two (Real.log_pos (by norm_num))) (by norm_num)))
  have hrad_cdf : 0 < Real.sqrt (Real.log (2 * (2 : ℝ) / (1 / 2)) / (2 * (2 : ℝ))) :=
    Real.sqrt_pos.mpr (div_pos (Real.log_pos (by norm_num)) (by norm_num))
  exact ⟨P, X, t, inferInstance, by norm_num [X, g], by norm_num [t], hrad_mean,
    by simpa using hcov_mean, hrad_cdf, by simpa using hcov_cdf⟩

private def twoStepFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ _ => cases j <;> [omega; exact le_rfl]
  le' i := by cases i <;> [exact bot_le; exact le_rfl]

private noncomputable abbrev biasedCoin (θ : Bool) : Measure Bool :=
  bernoulliMeasure true false (if θ then ⟨3 / 4, by norm_num, by norm_num⟩
    else ⟨1 / 4, by norm_num, by norm_num⟩)

private lemma integral_biasedCoin (θ : Bool) (g : Bool → ℝ) :
    ∫ b, g b ∂(biasedCoin θ) =
      (if θ then (3 / 4 : ℝ) else 1 / 4) * g true +
      (if θ then (1 / 4 : ℝ) else 3 / 4) * g false := by
  cases θ <;> simp only [biasedCoin, Bool.false_eq_true, ↓reduceIte, integral_bernoulliMeasure,
    smul_eq_mul] <;> ring

private noncomputable def lrTwoStep (θ : Bool) : ℕ → Bool → ℝ
  | 0, _ => 1
  | _ + 1, b => if b = θ then 1 / 3 else 3

private lemma isTestSupermartingale_lrTwoStep (θ : Bool) :
    IsTestSupermartingale (lrTwoStep θ) twoStepFiltration (biasedCoin θ) := by
  have hadp : StronglyAdapted twoStepFiltration (lrTwoStep θ) := fun n ↦ by
    cases n with
    | zero => exact stronglyMeasurable_const
    | succ _ => exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
  have hsup : Supermartingale (lrTwoStep θ) twoStepFiltration (biasedCoin θ) := by
    refine supermartingale_of_setIntegral_succ_le hadp (fun _ ↦ Integrable.of_finite)
      fun i s hs ↦ ?_
    cases i with
    | zero =>
      change MeasurableSet[⊥] s at hs
      rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
      · simp
      · simp only [setIntegral_univ, lrTwoStep]
        rw [integral_biasedCoin, integral_const, probReal_univ, one_smul]; cases θ <;> norm_num
    | succ _ => exact le_rfl
  refine ⟨hsup, fun n ↦ Eventually.of_forall fun b ↦ ?_,
    by rw [integral_biasedCoin]; cases θ <;> norm_num [lrTwoStep]⟩
  cases n with
  | zero => norm_num [lrTwoStep]
  | succ _ => simp only [lrTwoStep]; split_ifs <;> norm_num

/-- **Concrete non-degenerate Ville test-supermartingale confidence sequence witness**: a two-point
biased Bernoulli family on `Bool` with likelihood-ratio test supermartingales yields a non-trivial
time-uniform $(1 - 1/2)$-confidence sequence with simultaneous coverage and optional-stopping
validity. -/
private theorem exists_nontrivial_villeSupermartingale_anytimeConfidenceSeq_witness :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (P : Bool → Measure Bool) (M : Bool → ℕ → Bool → ℝ),
      (∀ θ, IsProbabilityMeasure (P θ)) ∧ P false ≠ P true ∧
      eProcessConfidenceSeq M (1 / 2) 1 false ≠ eProcessConfidenceSeq M (1 / 2) 1 true ∧
      IsConfidenceSequence ℱ P (eProcessConfidenceSeq M (1 / 2)) (1 / 2) ∧
      (∀ θ : Bool, 1 - (1 / 2 : ℝ) ≤
        (P θ).real {ω | ∀ t ≥ 1, θ ∈ eProcessConfidenceSeq M (1 / 2) t ω}) ∧
      (∀ θ : Bool, ∀ τ : Bool → WithTop ℕ, IsStoppingTime ℱ τ →
        1 - (1 / 2 : ℝ) ≤
          (P θ).real {ω | τ ω ≠ ⊤ → θ ∈ stoppedValue (eProcessConfidenceSeq M (1 / 2)) τ ω} ∧
        (P θ).real {ω | τ ω ≠ ⊤ ∧ θ ∉ stoppedValue (eProcessConfidenceSeq M (1 / 2)) τ ω} ≤
          1 / 2) := by
  have hP_ne : biasedCoin false ≠ biasedCoin true := fun h ↦ by
    have h1 := congrArg (fun μ : Measure Bool ↦ ∫ b, (if b then (1 : ℝ) else 0) ∂μ) h
    rw [integral_biasedCoin, integral_biasedCoin] at h1; norm_num at h1
  have hC_ne : eProcessConfidenceSeq lrTwoStep (1 / 2) 1 false ≠
      eProcessConfidenceSeq lrTwoStep (1 / 2) 1 true := fun h ↦ by
    have hmem : false ∈ eProcessConfidenceSeq lrTwoStep (1 / 2) 1 false := by
      simp only [mem_eProcessConfidenceSeq_iff, lrTwoStep]; norm_num
    rw [h] at hmem; simp only [mem_eProcessConfidenceSeq_iff, lrTwoStep] at hmem; norm_num at hmem
  have hv := villeSupermartingale_anytimeConfidenceSeq
    (ℱ := twoStepFiltration) (P := biasedCoin) (M := lrTwoStep) (α := 1 / 2)
    (by norm_num) isTestSupermartingale_lrTwoStep
  exact ⟨twoStepFiltration, biasedCoin, lrTwoStep, fun _ ↦ inferInstance, hP_ne, hC_ne,
    hv.1, hv.2.1, hv.2.2⟩

end Witnesses

end PaperLib.ProbabilityTheory
