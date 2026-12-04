module

public import PaperLib.Statistics.GaussianProcess.SequentialKriging.Kernel
public import Mathlib.Probability.Martingale.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Conditionally Independent Gaussian Process Families and Disintegration

This module develops measure-theoretic disintegration and conditional Gaussian process family
foundations for sequential kriging:

1. **Measurable Evaluation and Complex Conditional Expectation Helpers**:
   `MeasureTheory.measurable_eval_continuous` (Carathéodory measurability for compositions with an
   `m`-measurable index map) and `MeasureTheory.condExp_complex_mul_of_stronglyMeasurable_left`
   (pulling out bounded `m`-strongly measurable complex factors).
2. **Conditional Characteristic Function Disintegration**:
   `ProbabilityTheory.map_restrict_eq_bind_of_condExp_charFun` and
   `ProbabilityTheory.condExp_comp_eq_integral_of_condExp_charFun`, identifying conditional
   pushforward laws and conditional expectations on separable Hilbert spaces from conditional
   characteristic functions against a Markov kernel.
3. **Conditionally Independent Gaussian Process Families**:
   `ProbabilityTheory.IsCondIndepGaussianFamily`, basic projections and conditional expectation
   identities (`ProbabilityTheory.IsCondIndepGaussianFamily.condExp_eq`), and the unconditional
   base case `ProbabilityTheory.isCondIndepGaussianFamily_bot` for mutually independent Gaussian
   processes.
4. **Measurable Evaluation and Degenerate Conditional Variance Collapse**:
   `ProbabilityTheory.IsCondIndepGaussianFamily.eval_measurable`,
   `ProbabilityTheory.IsCondIndepGaussianFamily.aemeasurable_eval_measurable`, and
   `ProbabilityTheory.IsCondIndepGaussianFamily.ae_eq_mean_of_condCov_eq_zero`.

## Main declarations

* `MeasureTheory.measurable_eval_continuous`,
  `MeasureTheory.condExp_complex_mul_of_stronglyMeasurable_left`: reusable Carathéodory
  measurability and complex conditional-expectation pull-out lemmas.
* `ProbabilityTheory.map_restrict_eq_bind_of_condExp_charFun`,
  `ProbabilityTheory.condExp_comp_eq_integral_of_condExp_charFun`: restricted disintegration and
  conditional expectation formulas from conditional characteristic functions.
* `ProbabilityTheory.IsCondIndepGaussianFamily`, `ProbabilityTheory.isCondIndepGaussianFamily_bot`,
  `ProbabilityTheory.IsCondIndepGaussianFamily.condExp_eq`: conditional independent Gaussian
  process family predicate, `⊥`-base case, and coordinate conditional expectations.
* `ProbabilityTheory.IsCondIndepGaussianFamily.eval_measurable`,
  `ProbabilityTheory.IsCondIndepGaussianFamily.aemeasurable_eval_measurable`,
  `ProbabilityTheory.IsCondIndepGaussianFamily.ae_eq_mean_of_condCov_eq_zero`: random evaluation
  point substitution and almost-sure collapse to the conditional mean when conditional variance
  vanishes.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped RealInnerProductSpace Topology

/-! ### 1. Measurable evaluation and complex conditional expectation helpers -/

namespace MeasureTheory

/-- **Carathéodory evaluation measurability**: if `g : Ω → S → ℝ` is `m`-measurable in `ω` for
every `t : S` and continuous in `t` for every `ω : Ω` on a second-countable pseudometric Borel
space `S`, and `Z : Ω → S` is `m`-measurable, then `ω ↦ g ω (Z ω)` is `m`-measurable. -/
theorem measurable_eval_continuous {Ω S : Type*} {m : MeasurableSpace Ω}
    [PseudoMetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {g : Ω → S → ℝ} (hg_meas : ∀ t, Measurable[m] (fun ω ↦ g ω t))
    (hg_cont : ∀ ω, Continuous (g ω)) {Z : Ω → S} (hZ : Measurable[m] Z) :
    Measurable[m] (fun ω ↦ g ω (Z ω)) := by
  let _ : MeasurableSpace Ω := m
  by_cases hΩ : IsEmpty Ω
  · exact Subsingleton.measurable
  obtain ⟨ω₀⟩ := not_isEmpty_iff.mp hΩ
  have _ : SeparableSpace (Set.univ : Set S) := inferInstance
  let sf (j : ℕ) : SimpleFunc Ω S :=
    SimpleFunc.approxOn Z hZ Set.univ (Z ω₀) (Set.mem_univ _) j
  refine measurable_of_tendsto_metrizable (f := fun j ω ↦ g ω (sf j ω)) (fun j ↦ ?_)
    (tendsto_pi_nhds.mpr fun ω ↦ ((hg_cont ω).tendsto (Z ω)).comp
      (SimpleFunc.tendsto_approxOn hZ (Set.mem_univ _) (by simp)))
  have hdecomp : (fun ω ↦ g ω (sf j ω)) =
      fun ω ↦ ∑ t ∈ (sf j).range, ((sf j) ⁻¹' {t}).indicator (fun ω ↦ g ω t) ω := by
    ext ω
    rw [Finset.sum_eq_single (sf j ω)]
    · simp
    · intro t _ ht
      rw [Set.indicator_of_notMem]
      simpa [Set.mem_preimage, Set.mem_singleton_iff] using ht.symm
    · intro hmem; exact absurd ((sf j).mem_range_self ω) hmem
  rw [hdecomp]
  exact Finset.measurable_sum (sf j).range fun t _ ↦
    (hg_meas t).indicator ((sf j).measurableSet_fiber t)

/-- **Pull-out for bounded complex conditional expectations**: if `m ≤ mΩ`, `P` is a finite
measure, `φ : Ω → ℂ` is `m`-strongly measurable and bounded by `C₁ ≥ 0`, and `ψ : Ω → ℂ` is
integrable and bounded by `C₂`, then `P[fun ω ↦ φ ω * ψ ω | m] =ᵐ[P] fun ω ↦ φ ω * P[ψ | m] ω`.
-/
theorem condExp_complex_mul_of_stronglyMeasurable_left {Ω : Type*}
    {m mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ} [IsFiniteMeasure P] (hm : m ≤ mΩ)
    {φ ψ : Ω → ℂ} (hφ : StronglyMeasurable[m] φ) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hφ_bound : ∀ ω, ‖φ ω‖ ≤ C₁) (hψ_int : Integrable ψ P) (hψ_bound : ∀ ω, ‖ψ ω‖ ≤ C₂) :
    P[fun ω ↦ φ ω * ψ ω | m] =ᵐ[P] fun ω ↦ φ ω * P[ψ | m] ω := by
  let _ : MeasurableSpace Ω := mΩ
  have hre_sm : StronglyMeasurable[m] (fun ω ↦ (φ ω).re) :=
    Complex.continuous_re.comp_stronglyMeasurable hφ
  have him_sm : StronglyMeasurable[m] (fun ω ↦ (φ ω).im) :=
    Complex.continuous_im.comp_stronglyMeasurable hφ
  have hre_int : Integrable ((fun ω ↦ (φ ω).re) • ψ) P :=
    Integrable.of_bound ((hre_sm.mono hm).aestronglyMeasurable.smul hψ_int.aestronglyMeasurable)
      (C₁ * C₂) (Eventually.of_forall fun ω ↦ by
        change ‖(φ ω).re • ψ ω‖ ≤ C₁ * C₂
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul ((Complex.abs_re_le_norm _).trans (hφ_bound ω)) (hψ_bound ω)
          (norm_nonneg _) hC₁)
  have him_int : Integrable ((fun ω ↦ (φ ω).im) • ψ) P :=
    Integrable.of_bound ((him_sm.mono hm).aestronglyMeasurable.smul hψ_int.aestronglyMeasurable)
      (C₁ * C₂) (Eventually.of_forall fun ω ↦ by
        change ‖(φ ω).im • ψ ω‖ ≤ C₁ * C₂
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul ((Complex.abs_im_le_norm _).trans (hφ_bound ω)) (hψ_bound ω)
          (norm_nonneg _) hC₁)
  have hdecomp : (fun ω ↦ φ ω * ψ ω) =
      ((fun ω ↦ (φ ω).re) • ψ) + Complex.I • ((fun ω ↦ (φ ω).im) • ψ) := by
    ext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      φ ω * ψ ω = ((φ ω).re + (φ ω).im * Complex.I) * ψ ω := by rw [Complex.re_add_im]
      _ = ↑(φ ω).re * ψ ω + Complex.I * (↑(φ ω).im * ψ ω) := by ring
  rw [hdecomp]
  have h1 := condExp_add hre_int (him_int.smul Complex.I) m
  have h2 := condExp_smul_of_aestronglyMeasurable_left hre_sm.aestronglyMeasurable hre_int hψ_int
  have h3 := condExp_smul Complex.I ((fun ω ↦ (φ ω).im) • ψ) m (μ := P)
  have h4 := condExp_smul_of_aestronglyMeasurable_left him_sm.aestronglyMeasurable him_int hψ_int
  filter_upwards [h1, h2, h3, h4] with ω e1 e2 e3 e4
  rw [e1, Pi.add_apply, e2, e3, Pi.smul_apply, e4]
  change (φ ω).re • P[ψ | m] ω + Complex.I • ((φ ω).im • P[ψ | m] ω) = φ ω * P[ψ | m] ω
  rw [Complex.real_smul, Complex.real_smul, smul_eq_mul]
  calc
    ↑(φ ω).re * P[ψ | m] ω + Complex.I * (↑(φ ω).im * P[ψ | m] ω)
      = ((φ ω).re + (φ ω).im * Complex.I) * P[ψ | m] ω := by ring
    _ = φ ω * P[ψ | m] ω := by rw [Complex.re_add_im]

end MeasureTheory

/-! ### 2. Disintegration and conditionally independent Gaussian process families -/

namespace ProbabilityTheory

section ConditionalDisintegration

/-- **Restricted measure disintegration from conditional characteristic functions**: if `ν` is a
Markov kernel on `(Ω, m)` (`m ≤ mΩ`) into a separable Hilbert space `E` and the `m`-conditional
characteristic function of `V : Ω → E` agrees `P`-almost everywhere with `charFun (ν ·) θ` at
every frequency `θ : E`, then for every `m`-measurable event `A` the pushforward
`(P.restrict A).map V` equals the mixture `(P.restrict A).bind ν`. -/
theorem map_restrict_eq_bind_of_condExp_charFun {Ω E : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : @Measure Ω mΩ} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {V : Ω → E} (hV : AEMeasurable V P)
    (ν : @Kernel Ω E m _) [@IsMarkovKernel Ω E m _ ν]
    (hcf : ∀ θ : E,
      P[fun ω ↦ Complex.exp (⟪V ω, θ⟫ * Complex.I) | m] =ᵐ[P] fun ω ↦ charFun (ν ω) θ)
    {A : Set Ω} (hA : MeasurableSet[m] A) :
    (P.restrict A).map V = (P.restrict A).bind ν := by
  have hA_mΩ : MeasurableSet A := hm A hA
  have hν_meas : @Measurable Ω (Measure E) mΩ _ ν := ν.measurable.mono hm le_rfl
  have _ : IsFiniteMeasure ((P.restrict A).map V) :=
    Measure.isFiniteMeasure_map (P.restrict A) V
  have _ : IsFiniteMeasure ((P.restrict A).bind ν) :=
    ⟨by
      rw [Measure.bind_apply MeasurableSet.univ hν_meas.aemeasurable]
      have h1 (ω : Ω) : ν ω Set.univ = 1 :=
        (@IsMarkovKernel.isProbabilityMeasure Ω E m _ ν _ ω).measure_univ
      simp_rw [h1, lintegral_one]
      exact measure_lt_top _ _⟩
  apply Measure.ext_of_charFun
  ext θ
  have hint_exp : Integrable (fun ω ↦ Complex.exp (⟪V ω, θ⟫ * Complex.I)) P := by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω ↦ ?_)
    · exact ((Continuous.measurable (by fun_prop : Continuous fun x : E ↦
        Complex.exp (⟪x, θ⟫ * Complex.I))).comp_aemeasurable hV).aestronglyMeasurable
    · simp [mul_comm]
  have hmap_cf : charFun ((P.restrict A).map V) θ =
      ∫ ω in A, Complex.exp (⟪V ω, θ⟫ * Complex.I) ∂P := by
    rw [charFun_apply, integral_map hV.restrict (by fun_prop)]
  have hbind_int : Integrable (fun x : E ↦ Complex.exp (⟪x, θ⟫ * Complex.I))
      ((P.restrict A).bind ν) :=
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
      (Eventually.of_forall fun _ ↦ by simp [mul_comm])
  have hbind_cf : charFun ((P.restrict A).bind ν) θ = ∫ ω in A, charFun (ν ω) θ ∂P := by
    rw [charFun_apply, Measure.integral_bind hν_meas.aemeasurable hbind_int]
    rfl
  rw [hmap_cf, hbind_cf, ← setIntegral_condExp hm hint_exp hA]
  exact setIntegral_congr_ae hA_mΩ ((hcf θ).mono fun ω hω _ ↦ hω)

/-- **Borel-function conditional expectation disintegration from conditional characteristic
functions**: under the hypotheses of `map_restrict_eq_bind_of_condExp_charFun`, for every bounded
strongly measurable map `g : E → F` into a Banach space `F`, `P[g ∘ V | m]` agrees `P`-almost
everywhere with `ω ↦ ∫ x, g x ∂(ν ω)`. -/
theorem condExp_comp_eq_integral_of_condExp_charFun {Ω E F : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : @Measure Ω mΩ} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {V : Ω → E} (hV : AEMeasurable V P)
    (ν : @Kernel Ω E m _) [@IsMarkovKernel Ω E m _ ν]
    (hcf : ∀ θ : E,
      P[fun ω ↦ Complex.exp (⟪V ω, θ⟫ * Complex.I) | m] =ᵐ[P] fun ω ↦ charFun (ν ω) θ)
    {g : E → F} (hg_meas : StronglyMeasurable g) {C : ℝ} (hg_bound : ∀ x, ‖g x‖ ≤ C) :
    P[g ∘ V | m] =ᵐ[P] fun ω ↦ ∫ x, g x ∂(ν ω) := by
  have hgV_int : Integrable (g ∘ V) P :=
    Integrable.of_bound (hg_meas.aestronglyMeasurable.comp_aemeasurable hV) C
      (Eventually.of_forall fun ω ↦ hg_bound (V ω))
  have hint_sm : StronglyMeasurable[m] (fun ω ↦ ∫ x, g x ∂(ν ω)) := hg_meas.integral_kernel
  have hint_bound (ω : Ω) : ‖∫ x, g x ∂(ν ω)‖ ≤ max C 0 := by
    have _ : IsProbabilityMeasure (ν ω) := IsMarkovKernel.isProbabilityMeasure ω
    calc
      ‖∫ x, g x ∂(ν ω)‖ ≤ ∫ x, ‖g x‖ ∂(ν ω) := norm_integral_le_integral_norm g
      _ ≤ ∫ _, max C 0 ∂(ν ω) :=
        integral_mono (Integrable.of_bound hg_meas.aestronglyMeasurable C
          (Eventually.of_forall hg_bound)).norm (integrable_const _)
          fun x ↦ (hg_bound x).trans (le_max_left _ _)
      _ = max C 0 := by simp
  have hint_int : Integrable (fun ω ↦ ∫ x, g x ∂(ν ω)) P :=
    Integrable.of_bound (hint_sm.mono hm).aestronglyMeasurable (max C 0)
      (Eventually.of_forall hint_bound)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hgV_int
    (fun s _ _ ↦ hint_int.integrableOn) (fun A hA _ ↦ ?_)
    hint_sm.aestronglyMeasurable).symm
  have hdis := map_restrict_eq_bind_of_condExp_charFun hm hV ν hcf hA
  have hν_meas : @Measurable Ω (Measure E) mΩ _ ν := ν.measurable.mono hm le_rfl
  have hg_bind_int : Integrable g ((P.restrict A).bind ν) := by
    rw [← hdis, integrable_map_measure hg_meas.aestronglyMeasurable hV.restrict]
    exact hgV_int.integrableOn
  calc
    ∫ ω in A, ∫ x, g x ∂(ν ω) ∂P
      = ∫ x, g x ∂((P.restrict A).bind ν) :=
        (Measure.integral_bind hν_meas.aemeasurable hg_bind_int).symm
    _ = ∫ x, g x ∂((P.restrict A).map V) := by rw [hdis]
    _ = ∫ ω in A, g (V ω) ∂P :=
        integral_map hV.restrict hg_meas.aestronglyMeasurable

/-- Conditional Gaussian process family structure with conditional independence across components
`k : α` given a sub-σ-algebra `m ≤ mΩ`: each component `f k : T k → Ω → ℝ` has `P`-a.e.
measurable coordinates, `m`-measurable conditional mean `μ_cond k : Ω → T k → ℝ` and conditional
covariance kernel `K_cond k : Ω → T k → T k → ℝ` (`IsCovarianceKernel (K_cond k ω)` for every
`ω`), and the `m`-conditional joint characteristic function of any finite query tuple across
`k : α` factors into the product of the corresponding conditional Gaussian characteristic
functions. -/
def IsCondIndepGaussianFamily {α Ω : Type*} [Fintype α] {T : α → Type*}
    {mΩ : MeasurableSpace Ω} (m : MeasurableSpace Ω)
    (f : ∀ k : α, T k → Ω → ℝ) (μ_cond : ∀ k : α, Ω → T k → ℝ)
    (K_cond : ∀ k : α, Ω → T k → T k → ℝ) (P : @Measure Ω mΩ) : Prop :=
  m ≤ mΩ ∧
  (∀ k t, AEMeasurable (f k t) P) ∧
  (∀ k t, Measurable[m] (fun ω ↦ μ_cond k ω t)) ∧
  (∀ k s t, Measurable[m] (fun ω ↦ K_cond k ω s t)) ∧
  (∀ ω k, IsCovarianceKernel (K_cond k ω)) ∧
  ∀ (n : α → ℕ) (u : ∀ k, Fin (n k) → T k) (θ : ∀ k, Fin (n k) → ℝ),
    P[fun ω ↦ Complex.exp
      ((∑ k, ∑ a, θ k a * f k (u k a) ω : ℝ) * Complex.I) | m] =ᵐ[P]
    fun ω ↦ ∏ k : α, Complex.exp
      ((∑ a, θ k a * μ_cond k ω (u k a) : ℝ) * Complex.I -
        ((∑ a, ∑ b, θ k a * K_cond k ω (u k a) (u k b) * θ k b : ℝ) : ℂ) / 2)

/-- Definitional expansion of `ProbabilityTheory.IsCondIndepGaussianFamily`. -/
theorem isCondIndepGaussianFamily_def {α Ω : Type*} [Fintype α] {T : α → Type*}
    {mΩ : MeasurableSpace Ω} (m : MeasurableSpace Ω)
    (f : ∀ k : α, T k → Ω → ℝ) (μ_cond : ∀ k : α, Ω → T k → ℝ)
    (K_cond : ∀ k : α, Ω → T k → T k → ℝ) (P : @Measure Ω mΩ) :
    @IsCondIndepGaussianFamily α Ω _ T mΩ m f μ_cond K_cond P =
      (m ≤ mΩ ∧
      (∀ k t, AEMeasurable (f k t) P) ∧
      (∀ k t, Measurable[m] (fun ω ↦ μ_cond k ω t)) ∧
      (∀ k s t, Measurable[m] (fun ω ↦ K_cond k ω s t)) ∧
      (∀ ω k, IsCovarianceKernel (K_cond k ω)) ∧
      ∀ (n : α → ℕ) (u : ∀ k, Fin (n k) → T k) (θ : ∀ k, Fin (n k) → ℝ),
        P[fun ω ↦ Complex.exp
          ((∑ k, ∑ a, θ k a * f k (u k a) ω : ℝ) * Complex.I) | m] =ᵐ[P]
        fun ω ↦ ∏ k : α, Complex.exp
          ((∑ a, θ k a * μ_cond k ω (u k a) : ℝ) * Complex.I -
            ((∑ a, ∑ b, θ k a * K_cond k ω (u k a) (u k b) * θ k b : ℝ) : ℂ) / 2)) := by rfl

/-- Equivalence characterization of `ProbabilityTheory.IsCondIndepGaussianFamily`. -/
@[simp, grind =]
theorem isCondIndepGaussianFamily_iff {α Ω : Type*} [Fintype α] {T : α → Type*}
    {mΩ m : MeasurableSpace Ω}
    {f : ∀ k : α, T k → Ω → ℝ} {μ_cond : ∀ k : α, Ω → T k → ℝ}
    {K_cond : ∀ k : α, Ω → T k → T k → ℝ} {P : @Measure Ω mΩ} :
    @IsCondIndepGaussianFamily α Ω _ T mΩ m f μ_cond K_cond P ↔
      m ≤ mΩ ∧
      (∀ k t, AEMeasurable (f k t) P) ∧
      (∀ k t, Measurable[m] (fun ω ↦ μ_cond k ω t)) ∧
      (∀ k s t, Measurable[m] (fun ω ↦ K_cond k ω s t)) ∧
      (∀ ω k, IsCovarianceKernel (K_cond k ω)) ∧
      ∀ (n : α → ℕ) (u : ∀ k, Fin (n k) → T k) (θ : ∀ k, Fin (n k) → ℝ),
        P[fun ω ↦ Complex.exp
          ((∑ k, ∑ a, θ k a * f k (u k a) ω : ℝ) * Complex.I) | m] =ᵐ[P]
        fun ω ↦ ∏ k : α, Complex.exp
          ((∑ a, θ k a * μ_cond k ω (u k a) : ℝ) * Complex.I -
            ((∑ a, ∑ b, θ k a * K_cond k ω (u k a) (u k b) * θ k b : ℝ) : ℂ) / 2) := Iff.rfl

namespace IsCondIndepGaussianFamily

variable {α Ω : Type*} [Fintype α] {T : α → Type*} {mΩ m : MeasurableSpace Ω}
  {f : ∀ k : α, T k → Ω → ℝ} {μ_cond : ∀ k : α, Ω → T k → ℝ}
  {K_cond : ∀ k : α, Ω → T k → T k → ℝ} {P : @Measure Ω mΩ}

/-- Sub-σ-algebra bound `m ≤ mΩ`. -/
theorem le (h : IsCondIndepGaussianFamily m f μ_cond K_cond P) : m ≤ mΩ := h.1

/-- `P`-almost-everywhere measurability of each coordinate `f k t`. -/
theorem aemeasurable (h : IsCondIndepGaussianFamily m f μ_cond K_cond P) (k : α) (t : T k) :
    AEMeasurable (f k t) P := h.2.1 k t

/-- `m`-measurability of each conditional mean evaluation `ω ↦ μ_cond k ω t`. -/
theorem measurable_mean (h : IsCondIndepGaussianFamily m f μ_cond K_cond P) (k : α) (t : T k) :
    Measurable[m] (fun ω ↦ μ_cond k ω t) := h.2.2.1 k t

/-- `m`-measurability of each conditional covariance evaluation `ω ↦ K_cond k ω s t`. -/
theorem measurable_cov (h : IsCondIndepGaussianFamily m f μ_cond K_cond P) (k : α) (s t : T k) :
    Measurable[m] (fun ω ↦ K_cond k ω s t) := h.2.2.2.1 k s t

/-- Pointwise covariance-kernel positive semidefiniteness `IsCovarianceKernel (K_cond k ω)`. -/
theorem isCovarianceKernel (h : IsCondIndepGaussianFamily m f μ_cond K_cond P) (ω : Ω) (k : α) :
    IsCovarianceKernel (K_cond k ω) := h.2.2.2.2.1 ω k

/-- Factored `m`-conditional characteristic function identity on `Fin (n k)` query tuples. -/
theorem condExp_charFun_eq (h : IsCondIndepGaussianFamily m f μ_cond K_cond P)
    (n : α → ℕ) (u : ∀ k, Fin (n k) → T k) (θ : ∀ k, Fin (n k) → ℝ) :
    P[fun ω ↦ Complex.exp
      ((∑ k, ∑ a, θ k a * f k (u k a) ω : ℝ) * Complex.I) | m] =ᵐ[P]
    fun ω ↦ ∏ k : α, Complex.exp
      ((∑ a, θ k a * μ_cond k ω (u k a) : ℝ) * Complex.I -
        ((∑ a, ∑ b, θ k a * K_cond k ω (u k a) (u k b) * θ k b : ℝ) : ℂ) / 2) :=
  h.2.2.2.2.2 n u θ

/-- Factored `m`-conditional characteristic function identity on arbitrary finite index types
`κ : α → Type*` (`[∀ k, Fintype (κ k)]`). -/
theorem condExp_charFun_fintype (h : IsCondIndepGaussianFamily m f μ_cond K_cond P)
    {κ : α → Type*} [∀ k, Fintype (κ k)] (u : ∀ k, κ k → T k) (θ : ∀ k, κ k → ℝ) :
    P[fun ω ↦ Complex.exp
      ((∑ k, ∑ a, θ k a * f k (u k a) ω : ℝ) * Complex.I) | m] =ᵐ[P]
    fun ω ↦ ∏ k : α, Complex.exp
      ((∑ a, θ k a * μ_cond k ω (u k a) : ℝ) * Complex.I -
        ((∑ a, ∑ b, θ k a * K_cond k ω (u k a) (u k b) * θ k b : ℝ) : ℂ) / 2) := by
  let e : ∀ k, Fin (Fintype.card (κ k)) ≃ κ k := fun k ↦ (Fintype.equivFin (κ k)).symm
  have hfin := h.condExp_charFun_eq (fun k ↦ Fintype.card (κ k))
    (fun k i ↦ u k (e k i)) (fun k i ↦ θ k (e k i))
  have hsum_lhs (ω : Ω) :
      (∑ k, ∑ i, θ k (e k i) * f k (u k (e k i)) ω) = ∑ k, ∑ a, θ k a * f k (u k a) ω :=
    Finset.sum_congr rfl fun k _ ↦ Equiv.sum_comp (e k) (fun a ↦ θ k a * f k (u k a) ω)
  have hsum_m (ω : Ω) (k : α) :
      (∑ i, θ k (e k i) * μ_cond k ω (u k (e k i))) = ∑ a, θ k a * μ_cond k ω (u k a) :=
    Equiv.sum_comp (e k) (fun a ↦ θ k a * μ_cond k ω (u k a))
  have hsum_K (ω : Ω) (k : α) :
      (∑ i, ∑ j, θ k (e k i) * K_cond k ω (u k (e k i)) (u k (e k j)) * θ k (e k j)) =
        ∑ a, ∑ b, θ k a * K_cond k ω (u k a) (u k b) * θ k b := by
    refine (Equiv.sum_comp (e k)
      (fun a ↦ ∑ j, θ k a * K_cond k ω (u k a) (u k (e k j)) * θ k (e k j))).trans ?_
    exact Finset.sum_congr rfl fun a _ ↦
      Equiv.sum_comp (e k) (fun b ↦ θ k a * K_cond k ω (u k a) (u k b) * θ k b)
  simp_rw [hsum_lhs, hsum_m, hsum_K] at hfin
  exact hfin

private noncomputable def jointGaussianMean {κ : α → Type*}
    (μ_cond : ∀ k : α, Ω → T k → ℝ) (u : ∀ k, κ k → T k) (ω : Ω) :
    EuclideanSpace ℝ (Σ k : α, κ k) :=
  WithLp.toLp 2 fun p ↦ μ_cond p.1 ω (u p.1 p.2)

private def jointGaussianCov [DecidableEq α] {κ : α → Type*}
    (K_cond : ∀ k : α, Ω → T k → T k → ℝ) (u : ∀ k, κ k → T k) (ω : Ω) :
    Matrix (Σ k : α, κ k) (Σ k : α, κ k) ℝ :=
  Matrix.of fun p q ↦
    if hkq : p.1 = q.1 then K_cond p.1 ω (u p.1 p.2) (u p.1 (hkq ▸ q.2)) else 0

private lemma jointGaussianCov_posSemidef [DecidableEq α] {κ : α → Type*}
    [∀ k, Finite (κ k)]
    (h : IsCondIndepGaussianFamily m f μ_cond K_cond P) (u : ∀ k, κ k → T k) (ω : Ω) :
    (jointGaussianCov K_cond u ω).PosSemidef := by
  let _ (k : α) : Fintype (κ k) := Fintype.ofFinite (κ k)
  have hsymm : (jointGaussianCov K_cond u ω).IsHermitian := by
    ext ⟨k₁, a⟩ ⟨k₂, b⟩
    simp only [jointGaussianCov, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    by_cases hkq : k₂ = k₁
    · subst hkq
      simp [(h.isCovarianceKernel ω k₂).symm (u k₂ b) (u k₂ a)]
    · have hpq : k₁ ≠ k₂ := Ne.symm hkq
      simp [hkq, hpq]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun x ↦ ?_⟩
  have hquad : star x ⬝ᵥ (jointGaussianCov K_cond u ω *ᵥ x) =
      ∑ k : α, (fun a : κ k ↦ x ⟨k, a⟩) ⬝ᵥ
        (kernelGramMatrix (K_cond k ω) (u k) *ᵥ fun b : κ k ↦ x ⟨k, b⟩) := by
    simp only [jointGaussianCov, dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial,
      Finset.mul_sum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp [kernelGramMatrix_apply]
    · intro k' _ hk'
      exact Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hk']
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hquad]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hpsd := (h.isCovarianceKernel ω k).posSemidef_kernelGramMatrix (u k)
  exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (fun a ↦ x ⟨k, a⟩)

private noncomputable def jointGaussianKernel [DecidableEq α] {κ : α → Type*}
    [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
    (h : IsCondIndepGaussianFamily m f μ_cond K_cond P) (u : ∀ k, κ k → T k) :
    @Kernel Ω (EuclideanSpace ℝ (Σ k : α, κ k)) m _ where
  toFun ω := multivariateGaussian (jointGaussianMean μ_cond u ω) (jointGaussianCov K_cond u ω)
  measurable' := by
    let _ : MeasurableSpace Ω := m
    have hμ_raw : Measurable (fun (ω : Ω) (p : Σ k : α, κ k) ↦ μ_cond p.1 ω (u p.1 p.2)) :=
      measurable_pi_iff.mpr fun ⟨k, a⟩ ↦ h.measurable_mean k (u k a)
    have hμ_meas : Measurable (jointGaussianMean μ_cond u) :=
      Measurable.comp
        (PiLp.continuous_toLp (p := 2) (β := fun _ : Σ k : α, κ k ↦ ℝ)).measurable
        hμ_raw
    have hS_meas : Measurable (jointGaussianCov K_cond u) := by
      refine Measurable.of_eval_matrix (jointGaussianCov K_cond u) fun ⟨k₁, a⟩ ⟨k₂, b⟩ ↦ ?_
      by_cases hkq : k₁ = k₂
      · subst hkq
        simpa [jointGaussianCov] using h.measurable_cov k₁ (u k₁ a) (u k₁ b)
      · simp [jointGaussianCov, hkq]
    exact measurable_multivariateGaussian.comp (hμ_meas.prodMk hS_meas)

private lemma jointGaussianKernel_apply [DecidableEq α] {κ : α → Type*}
    [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
    (h : IsCondIndepGaussianFamily m f μ_cond K_cond P) (u : ∀ k, κ k → T k) (ω : Ω) :
    h.jointGaussianKernel u ω =
      multivariateGaussian (jointGaussianMean μ_cond u ω) (jointGaussianCov K_cond u ω) := rfl

private instance instIsMarkovKernelJointGaussianKernel [DecidableEq α] {κ : α → Type*}
    [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
    (h : IsCondIndepGaussianFamily m f μ_cond K_cond P) (u : ∀ k, κ k → T k) :
    @IsMarkovKernel Ω (EuclideanSpace ℝ (Σ k : α, κ k)) m _ (h.jointGaussianKernel u) :=
  ⟨fun ω ↦ by rw [jointGaussianKernel_apply]; infer_instance⟩

private lemma condExp_charFun_jointGaussianKernel [DecidableEq α] {κ : α → Type*}
    [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
    (h : IsCondIndepGaussianFamily m f μ_cond K_cond P) (u : ∀ k, κ k → T k)
    (θ : EuclideanSpace ℝ (Σ k : α, κ k)) :
    P[fun ω ↦ Complex.exp
      (⟪(WithLp.toLp 2 fun p : Σ k : α, κ k ↦ f p.1 (u p.1 p.2) ω :
        EuclideanSpace ℝ (Σ k : α, κ k)), θ⟫ * Complex.I) | m] =ᵐ[P]
    fun ω ↦ charFun (h.jointGaussianKernel u ω) θ := by
  have h1 := h.condExp_charFun_fintype u (fun j a ↦ θ ⟨j, a⟩)
  have hlhs (ω : Ω) :
      ⟪(WithLp.toLp 2 fun p : Σ k : α, κ k ↦ f p.1 (u p.1 p.2) ω :
        EuclideanSpace ℝ (Σ k : α, κ k)), θ⟫ =
        ∑ j, ∑ a, θ ⟨j, a⟩ * f j (u j a) ω := by
    simp [PiLp.inner_apply, Fintype.sum_sigma, mul_comm]
  simp_rw [hlhs]
  refine h1.trans (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hpsd := h.jointGaussianCov_posSemidef u ω
  rw [jointGaussianKernel_apply, charFun_multivariateGaussian hpsd θ, ← Complex.exp_sum]
  congr 1
  have hm_in : ⟪θ, jointGaussianMean μ_cond u ω⟫ =
      ∑ j, ∑ a, θ ⟨j, a⟩ * μ_cond j ω (u j a) := by
    simp [jointGaussianMean, PiLp.inner_apply, Fintype.sum_sigma, mul_comm]
  have hS_in : θ.ofLp ⬝ᵥ (jointGaussianCov K_cond u ω *ᵥ θ.ofLp) =
      ∑ j, ∑ a, ∑ b, θ ⟨j, a⟩ * K_cond j ω (u j a) (u j b) * θ ⟨j, b⟩ := by
    simp only [jointGaussianCov, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum,
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun b _ ↦ by simp [mul_assoc]
    · intro j' _ hj'
      exact Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hj']
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hm_in, hS_in, Finset.sum_sub_distrib, ← Finset.sum_div, Complex.ofReal_sum,
    Complex.ofReal_sum, Finset.sum_mul]

/-- Coordinate conditional expectation `P[f k s | m] =ᵐ[P] fun ω ↦ μ_cond k ω s` for any
integrable coordinate `f k s`. -/
theorem condExp_eq [IsFiniteMeasure P]
    (h : IsCondIndepGaussianFamily m f μ_cond K_cond P) (k : α) (s : T k)
    (hf_int : Integrable (f k s) P) :
    P[f k s | m] =ᵐ[P] fun ω ↦ μ_cond k ω s := by
  classical
  let _ : MeasurableSpace Ω := mΩ
  let κ : α → Type := fun j ↦ if j = k then Unit else Empty
  let _ : ∀ j, Fintype (κ j) := fun j ↦ by dsimp [κ]; split_ifs <;> infer_instance
  let _ : ∀ j, DecidableEq (κ j) := fun j ↦ by dsimp [κ]; split_ifs <;> infer_instance
  let u : ∀ j, κ j → T j := fun j x ↦
    if hj : j = k then hj ▸ s else Empty.elim (by simpa [κ, hj] using x)
  let V (ω : Ω) : EuclideanSpace ℝ (Σ j : α, κ j) :=
    WithLp.toLp 2 fun p ↦ f p.1 (u p.1 p.2) ω
  have hV_meas : AEMeasurable V P := (@WithLp.measurable_toLp 2 _ _).comp_aemeasurable
    (AEMeasurable.of_eval fun p ↦ h.aemeasurable p.1 (u p.1 p.2))
  let p₀ : Σ j : α, κ j := ⟨k, cast (ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne).symm ()⟩
  let L_p₀ : EuclideanSpace ℝ (Σ j, κ j) →L[ℝ] ℝ := EuclideanSpace.proj p₀
  have hVp₀ (ω : Ω) : L_p₀ (V ω) = f k s ω := by simp [L_p₀, V, p₀, u]
  let B_set (N : ℕ) : Set Ω := {ω | |μ_cond k ω s| ≤ N}
  have hB_meas (N : ℕ) : MeasurableSet[m] (B_set N) :=
    measurableSet_le (continuous_abs.measurable.comp (h.measurable_mean k s)) measurable_const
  suffices h_ind : ∀ N : ℕ,
      (B_set N).indicator (P[f k s | m]) =ᵐ[P] (B_set N).indicator (fun ω ↦ μ_cond k ω s) by
    filter_upwards [ae_all_iff.mpr h_ind] with ω hω
    obtain ⟨N, hN⟩ := exists_nat_ge |μ_cond k ω s|
    have hmem : ω ∈ B_set N := hN
    have h1 := hω N
    rwa [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem] at h1
  intro N
  have hB_mΩ : MeasurableSet (B_set N) := h.le (B_set N) (hB_meas N)
  have hμ_int : Integrable ((B_set N).indicator fun ω ↦ μ_cond k ω s) P :=
    Integrable.of_bound
      (((h.measurable_mean k s).indicator (hB_meas N)).mono h.le le_rfl).aestronglyMeasurable N
      (Eventually.of_forall fun ω ↦ by
        by_cases hω : ω ∈ B_set N
        · rw [Set.indicator_of_mem hω, Real.norm_eq_abs]; exact hω
        · simp [Set.indicator_of_notMem hω])
  refine (condExp_indicator hf_int (hB_meas N)).symm.trans
    ((ae_eq_condExp_of_forall_setIntegral_eq h.le (hf_int.indicator hB_mΩ)
      (fun _ _ _ ↦ hμ_int.integrableOn) (fun A hA _ ↦ ?_)
      ((h.measurable_mean k s).indicator
        (hB_meas N)).stronglyMeasurable.aestronglyMeasurable).symm)
  have hdis := map_restrict_eq_bind_of_condExp_charFun h.le hV_meas (h.jointGaussianKernel u)
    (h.condExp_charFun_jointGaussianKernel u) (hA.inter (hB_meas N))
  have hν_meas : Measurable (h.jointGaussianKernel u) :=
    (h.jointGaussianKernel u).measurable.mono h.le le_rfl
  have hp₀_bind :
      Integrable L_p₀ ((P.restrict (A ∩ B_set N)).bind (h.jointGaussianKernel u)) := by
    rw [← hdis, integrable_map_measure L_p₀.continuous.stronglyMeasurable.aestronglyMeasurable
      hV_meas.restrict]
    have hcomp_eq : L_p₀ ∘ V = f k s := funext hVp₀
    rw [hcomp_eq]
    exact hf_int.integrableOn
  have hmean_ν (ω : Ω) : ∫ x, L_p₀ x ∂(h.jointGaussianKernel u ω) = μ_cond k ω s := by
    rw [jointGaussianKernel_apply]
    have hproj := L_p₀.integral_comp_comm
      (IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian
        (jointGaussianMean μ_cond u ω) (jointGaussianCov K_cond u ω))).integrable
    simp only [id_eq, integral_id_multivariateGaussian] at hproj
    rw [hproj]
    simp [L_p₀, jointGaussianMean, p₀, u]
  rw [setIntegral_indicator hB_mΩ, setIntegral_indicator hB_mΩ]
  simp_rw [← hmean_ν]
  rw [← Measure.integral_bind hν_meas.aemeasurable hp₀_bind, ← hdis,
    integral_map hV_meas.restrict L_p₀.continuous.stronglyMeasurable.aestronglyMeasurable]
  simp_rw [hVp₀]

end IsCondIndepGaussianFamily

/-- **Base case (`m = ⊥`) for independent Gaussian processes**: if `f : ∀ k : α, T k → Ω → ℝ` is a
mutually independent family (`iIndepFun (fun k ω t ↦ f k t ω) P`) of mean-covariance Gaussian
processes `IsMeanCovGaussianProcess (f k) (m₀ k) (K₀ k) P` under a probability measure `P`, then
`IsCondIndepGaussianFamily ⊥ f (fun k _ ↦ m₀ k) (fun k _ ↦ K₀ k) P` holds. -/
theorem isCondIndepGaussianFamily_bot {α Ω : Type*} [Fintype α] {T : α → Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ∀ k : α, T k → Ω → ℝ} {m₀ : ∀ k : α, T k → ℝ} {K₀ : ∀ k : α, T k → T k → ℝ}
    (hf : ∀ k, IsMeanCovGaussianProcess (f k) (m₀ k) (K₀ k) P)
    (hindep : iIndepFun (fun k ω t ↦ f k t ω) P) :
    IsCondIndepGaussianFamily ⊥ f (fun k _ ↦ m₀ k) (fun k _ ↦ K₀ k) P := by
  refine ⟨bot_le, fun k t ↦ (hf k).isGaussianProcess.aemeasurable t,
    fun _ _ ↦ measurable_const, fun _ _ _ ↦ measurable_const,
    fun _ k ↦ (hf k).isCovarianceKernel, fun n u θ ↦ ?_⟩
  rw [condExp_bot]
  refine Eventually.of_forall fun _ ↦ ?_
  let X (k : α) (ω : Ω) : Fin (n k) → ℝ := fun a ↦ f k (u k a) ω
  have hX_indep : iIndepFun X P :=
    hindep.comp (fun k g a ↦ g (u k a))
      (fun k ↦ measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (u k a))
  have hX_meas (k : α) : AEMeasurable (X k) P :=
    AEMeasurable.of_eval fun a ↦ (hf k).isGaussianProcess.aemeasurable (u k a)
  let φ (k : α) (v : Fin (n k) → ℝ) : ℂ :=
    Complex.exp ((∑ a : Fin (n k), θ k a * v a : ℝ) * Complex.I)
  have hφ_meas (k : α) : Continuous (φ k) := by dsimp [φ]; fun_prop
  have hprod_eq (ω : Ω) :
      Complex.exp ((∑ k, ∑ a, θ k a * f k (u k a) ω : ℝ) * Complex.I) =
        ∏ k : α, φ k (X k ω) := by
    rw [← Complex.exp_sum]
    congr 1
    simp [X, Complex.ofReal_sum, Finset.sum_mul]
  simp_rw [hprod_eq]
  rw [hX_indep.integral_fun_prod_comp hX_meas fun k ↦ (hφ_meas k).aestronglyMeasurable]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hlaw := (hf k).hasLaw_toLp (u k)
  let θ_lp : EuclideanSpace ℝ (Fin (n k)) := WithLp.toLp 2 (θ k)
  have hexp_eq (ω : Ω) :
      φ k (X k ω) =
        Complex.exp (⟪WithLp.toLp 2 (fun a ↦ f k (u k a) ω), θ_lp⟫ * Complex.I) := by
    dsimp [φ, X, θ_lp]
    simp [PiLp.inner_apply]
  simp_rw [hexp_eq]
  have hcf_map :
      ∫ ω, Complex.exp (⟪WithLp.toLp 2 (fun a ↦ f k (u k a) ω), θ_lp⟫ * Complex.I) ∂P =
        charFun (P.map (fun ω ↦ WithLp.toLp 2 fun a ↦ f k (u k a) ω)) θ_lp := by
    rw [charFun_apply, integral_map hlaw.aemeasurable (by fun_prop)]
  rw [hcf_map, hlaw.map_eq]
  have hpsd : (Matrix.of fun i j ↦ K₀ k (u k i) (u k j)).PosSemidef :=
    (hf k).isCovarianceKernel.posSemidef_kernelGramMatrix (u k)
  rw [charFun_multivariateGaussian hpsd θ_lp]
  congr 1
  have hm_eq : ⟪θ_lp, WithLp.toLp 2 (fun i ↦ m₀ k (u k i))⟫ =
      ∑ a, θ k a * m₀ k (u k a) := by
    simp [θ_lp, PiLp.inner_apply, mul_comm]
  have hK_eq : θ_lp.ofLp ⬝ᵥ ((Matrix.of fun i j ↦ K₀ k (u k i) (u k j)) *ᵥ θ_lp.ofLp) =
      ∑ a, ∑ b, θ k a * K₀ k (u k a) (u k b) * θ k b := by
    simp only [θ_lp, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hm_eq, hK_eq]

namespace IsCondIndepGaussianFamily

/-- **Substitution of an `m`-measurable random evaluation point**: if `T k₀` is a separable
pseudometric Borel space, the sample paths `f k₀ · ω`, conditional mean `μ_cond k₀ ω`, and
conditional covariance `Function.uncurry (K_cond k₀ ω)` are continuous for every `ω`, and
`Z : Ω → T k₀` is `m`-measurable, then appending `f k₀ (Z ω) ω` with frequency `η : ℝ` preserves
the factored `m`-conditional Gaussian characteristic function identity. -/
theorem eval_measurable {α Ω : Type*} [Fintype α] [DecidableEq α] {T : α → Type*}
    {mΩ m : MeasurableSpace Ω} {P : @Measure Ω mΩ} [IsFiniteMeasure P]
    {f : ∀ k : α, T k → Ω → ℝ} {μ_cond : ∀ k : α, Ω → T k → ℝ}
    {K_cond : ∀ k : α, Ω → T k → T k → ℝ}
    (h : IsCondIndepGaussianFamily m f μ_cond K_cond P)
    (k₀ : α) [PseudoMetricSpace (T k₀)] [SecondCountableTopology (T k₀)]
    [MeasurableSpace (T k₀)] [BorelSpace (T k₀)]
    (hf_cont : ∀ ω, Continuous (f k₀ · ω))
    (hμ_cont : ∀ ω, Continuous (μ_cond k₀ ω))
    (hK_cont : ∀ ω, Continuous (Function.uncurry (K_cond k₀ ω)))
    {Z : Ω → T k₀} (hZ : Measurable[m] Z)
    {κ : α → Type*} [∀ k, Fintype (κ k)] (u : ∀ k, κ k → T k) (θ : ∀ k, κ k → ℝ) (η : ℝ) :
    P[fun ω ↦ Complex.exp
      (((∑ k, ∑ a, θ k a * f k (u k a) ω) + η * f k₀ (Z ω) ω : ℝ) * Complex.I) | m] =ᵐ[P]
    fun ω ↦ (∏ k : α, if k = k₀ then 1 else Complex.exp
      ((∑ a, θ k a * μ_cond k ω (u k a) : ℝ) * Complex.I -
        ((∑ a, ∑ b, θ k a * K_cond k ω (u k a) (u k b) * θ k b : ℝ) : ℂ) / 2)) *
      Complex.exp
        (((∑ a, θ k₀ a * μ_cond k₀ ω (u k₀ a)) + η * μ_cond k₀ ω (Z ω) : ℝ) * Complex.I -
          (((∑ a, ∑ b, θ k₀ a * K_cond k₀ ω (u k₀ a) (u k₀ b) * θ k₀ b) +
            2 * ∑ a, θ k₀ a * K_cond k₀ ω (u k₀ a) (Z ω) * η +
            η * K_cond k₀ ω (Z ω) (Z ω) * η : ℝ) : ℂ) / 2) := by
  by_cases hΩ : IsEmpty Ω
  · exact Filter.Eventually.of_forall fun ω ↦ hΩ.elim ω
  obtain ⟨ω₀⟩ := not_isEmpty_iff.mp hΩ
  let t₀ : T k₀ := Z ω₀
  have _ : SeparableSpace (Set.univ : Set (T k₀)) := inferInstance
  obtain ⟨Z_fn, R_set, hZ_mem, hZ_fiber, hZ_tend⟩ :
      ∃ (Z_fn : ℕ → Ω → T k₀) (R_set : ℕ → Finset (T k₀)),
        (∀ j ω, Z_fn j ω ∈ R_set j) ∧
        (∀ j t, MeasurableSet[m] (Z_fn j ⁻¹' {t})) ∧
        (∀ ω, Tendsto (fun j ↦ Z_fn j ω) atTop (𝓝 (Z ω))) := by
    let _ : MeasurableSpace Ω := m
    let sf (j : ℕ) : SimpleFunc Ω (T k₀) :=
      SimpleFunc.approxOn Z hZ Set.univ t₀ (Set.mem_univ t₀) j
    exact ⟨fun j ω ↦ sf j ω, fun j ↦ (sf j).range, fun j ω ↦ (sf j).mem_range_self ω,
      fun j t ↦ (sf j).measurableSet_fiber t,
      fun ω ↦ SimpleFunc.tendsto_approxOn hZ (Set.mem_univ t₀) (by simp)⟩
  let _ : MeasurableSpace Ω := mΩ
  let Φ_pt (t : T k₀) (ω : Ω) : ℂ :=
    Complex.exp (((∑ k, ∑ a, θ k a * f k (u k a) ω) + η * f k₀ t ω : ℝ) * Complex.I)
  let Ψ_pt (t : T k₀) (ω : Ω) : ℂ :=
    (∏ k : α, if k = k₀ then 1 else Complex.exp
      ((∑ a, θ k a * μ_cond k ω (u k a) : ℝ) * Complex.I -
        ((∑ a, ∑ b, θ k a * K_cond k ω (u k a) (u k b) * θ k b : ℝ) : ℂ) / 2)) *
      Complex.exp
        (((∑ a, θ k₀ a * μ_cond k₀ ω (u k₀ a)) + η * μ_cond k₀ ω t : ℝ) * Complex.I -
          (((∑ a, ∑ b, θ k₀ a * K_cond k₀ ω (u k₀ a) (u k₀ b) * θ k₀ b) +
            2 * ∑ a, θ k₀ a * K_cond k₀ ω (u k₀ a) t * η +
            η * K_cond k₀ ω t t * η : ℝ) : ℂ) / 2)
  have hΦ_norm (t : T k₀) (ω : Ω) : ‖Φ_pt t ω‖ ≤ 1 := by
    dsimp [Φ_pt]
    rw [Complex.norm_exp_ofReal_mul_I]
  have hΦ_int (t : T k₀) : Integrable (Φ_pt t) P := by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall (hΦ_norm t))
    have hsum_meas :
        AEMeasurable (fun ω ↦ (∑ k, ∑ a, θ k a * f k (u k a) ω) + η * f k₀ t ω) P :=
      AEMeasurable.add
        (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
          Finset.aemeasurable_fun_sum Finset.univ fun a _ ↦
            (h.aemeasurable k (u k a)).const_mul (θ k a))
        ((h.aemeasurable k₀ t).const_mul η)
    exact ((Continuous.measurable (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp ((x : ℝ) * Complex.I))).comp_aemeasurable hsum_meas).aestronglyMeasurable
  classical
  let κ' (t : T k₀) (k : α) : Type _ := κ k ⊕ PLift (k = k₀)
  let u' (t : T k₀) (k : α) : κ' t k → T k := Sum.elim (u k) (fun hk ↦ hk.down ▸ t)
  let θ' (t : T k₀) (k : α) : κ' t k → ℝ := Sum.elim (θ k) (fun _ ↦ η)
  let θ_lp (t : T k₀) : EuclideanSpace ℝ (Σ k : α, κ' t k) :=
    WithLp.toLp 2 fun p ↦ θ' t p.1 p.2
  have hΨ_eq_cf (t : T k₀) (ω : Ω) :
      Ψ_pt t ω = charFun (h.jointGaussianKernel (u' t) ω) (θ_lp t) := by
    have hpsd := h.jointGaussianCov_posSemidef (u' t) ω
    rw [jointGaussianKernel_apply, charFun_multivariateGaussian hpsd (θ_lp t)]
    dsimp only [Ψ_pt]
    have h1 : (∏ k : α, if k = k₀ then (1 : ℂ) else Complex.exp
        ((∑ a, θ k a * μ_cond k ω (u k a) : ℝ) * Complex.I -
          ((∑ a, ∑ b, θ k a * K_cond k ω (u k a) (u k b) * θ k b : ℝ) : ℂ) / 2)) =
        Complex.exp (∑ k ∈ Finset.univ.erase k₀,
          ((∑ a, θ k a * μ_cond k ω (u k a) : ℝ) * Complex.I -
            ((∑ a, ∑ b, θ k a * K_cond k ω (u k a) (u k b) * θ k b : ℝ) : ℂ) / 2)) := by
      have hite := (Finset.prod_erase_mul Finset.univ
        (fun k ↦ if k = k₀ then (1 : ℂ) else Complex.exp
          ((∑ a, θ k a * μ_cond k ω (u k a) : ℝ) * Complex.I -
            ((∑ a, ∑ b, θ k a * K_cond k ω (u k a) (u k b) * θ k b : ℝ) : ℂ) / 2))
        (Finset.mem_univ k₀)).symm
      simp only [↓reduceIte, mul_one] at hite
      rw [hite, Complex.exp_sum]
      exact Finset.prod_congr rfl fun k hk ↦
        ite_eq_right_iff.mpr fun hk0 ↦ absurd hk0 (Finset.ne_of_mem_erase hk)
    rw [h1, ← Complex.exp_add]
    congr 1
    have huniv0 : (Finset.univ : Finset (PLift (k₀ = k₀))) = {PLift.up rfl} := by
      ext ⟨h'⟩; simp
    have hm_in : ⟪θ_lp t, jointGaussianMean μ_cond (u' t) ω⟫ =
        (∑ k ∈ Finset.univ.erase k₀, ∑ a, θ k a * μ_cond k ω (u k a)) +
          ((∑ a, θ k₀ a * μ_cond k₀ ω (u k₀ a)) + η * μ_cond k₀ ω t) := by
      have htot : ⟪θ_lp t, jointGaussianMean μ_cond (u' t) ω⟫ =
          ∑ k : α, ∑ a : κ' t k, θ' t k a * μ_cond k ω (u' t k a) := by
        simp [θ_lp, jointGaussianMean, PiLp.inner_apply, Fintype.sum_sigma, mul_comm]
      rw [htot, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hempty : IsEmpty (PLift (k = k₀)) :=
          ⟨fun h' ↦ Finset.ne_of_mem_erase hk h'.down⟩
        simp [κ', u', θ', Fintype.sum_sum_type]
      · simp [κ', u', θ', Fintype.sum_sum_type, huniv0]
    have hS_in : (θ_lp t).ofLp ⬝ᵥ (jointGaussianCov K_cond (u' t) ω *ᵥ (θ_lp t).ofLp) =
        (∑ k ∈ Finset.univ.erase k₀, ∑ a, ∑ b, θ k a * K_cond k ω (u k a) (u k b) * θ k b) +
          ((∑ a, ∑ b, θ k₀ a * K_cond k₀ ω (u k₀ a) (u k₀ b) * θ k₀ b) +
            2 * ∑ a, θ k₀ a * K_cond k₀ ω (u k₀ a) t * η +
            η * K_cond k₀ ω t t * η) := by
      have htot : (θ_lp t).ofLp ⬝ᵥ (jointGaussianCov K_cond (u' t) ω *ᵥ (θ_lp t).ofLp) =
          ∑ k : α, ∑ a : κ' t k, ∑ b : κ' t k,
            θ' t k a * K_cond k ω (u' t k a) (u' t k b) * θ' t k b := by
        simp only [θ_lp, jointGaussianCov, dotProduct, Matrix.mulVec, Matrix.of_apply,
          Finset.mul_sum, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single k]
        · refine Finset.sum_congr rfl fun b _ ↦ by simp [mul_assoc]
        · intro k' _ hk'; exact Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hk']
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [htot, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hempty : IsEmpty (PLift (k = k₀)) :=
          ⟨fun h' ↦ Finset.ne_of_mem_erase hk h'.down⟩
        simp [κ', u', θ', Fintype.sum_sum_type]
      · simp only [κ', u', θ', Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, huniv0,
          Finset.sum_singleton, Finset.sum_add_distrib, two_mul]
        have hsym : ∑ b : κ k₀, η * K_cond k₀ ω t (u k₀ b) * θ k₀ b =
            ∑ a : κ k₀, θ k₀ a * K_cond k₀ ω (u k₀ a) t * η := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [(h.isCovarianceKernel ω k₀).symm t (u k₀ a)]; ring
        linarith
    rw [hm_in, hS_in, Finset.sum_sub_distrib, ← Finset.sum_div]
    push_cast
    rw [← Finset.sum_mul]
    ring
  have hΨ_sm (t : T k₀) : StronglyMeasurable[m] (Ψ_pt t) := by
    have heq : Ψ_pt t = fun ω ↦
        ∫ x, BoundedContinuousFunction.innerProbChar (θ_lp t) x
          ∂(h.jointGaussianKernel (u' t) ω) := by
      ext ω
      rw [hΨ_eq_cf t ω, charFun_eq_integral_innerProbChar]
    rw [heq]
    exact (BoundedContinuousFunction.innerProbChar (θ_lp t)).continuous.stronglyMeasurable
      |>.integral_kernel
  have hΨ_norm_le (t : T k₀) (ω : Ω) : ‖Ψ_pt t ω‖ ≤ 1 := by
    rw [hΨ_eq_cf t ω, jointGaussianKernel_apply]
    exact norm_charFun_le_one _
  have hpt_ae (t : T k₀) : P[Φ_pt t | m] =ᵐ[P] Ψ_pt t := by
    have hcf' := h.condExp_charFun_jointGaussianKernel (u' t) (θ_lp t)
    have hlhs_eq (ω : Ω) :
        Complex.exp (⟪(WithLp.toLp 2 fun p : Σ k : α, κ' t k ↦ f p.1 (u' t p.1 p.2) ω :
          EuclideanSpace ℝ (Σ k : α, κ' t k)), θ_lp t⟫ * Complex.I) = Φ_pt t ω := by
      dsimp only [Φ_pt]
      have hin : ⟪(WithLp.toLp 2 fun p : Σ k : α, κ' t k ↦ f p.1 (u' t p.1 p.2) ω :
          EuclideanSpace ℝ (Σ k : α, κ' t k)), θ_lp t⟫ =
          (∑ k, ∑ a, θ k a * f k (u k a) ω) + η * f k₀ t ω := by
        have hsplit (k : α) :
            ∑ a : κ' t k, θ' t k a * f k (u' t k a) ω =
              (∑ a : κ k, θ k a * f k (u k a) ω) + if k = k₀ then η * f k₀ t ω else 0 := by
          simp only [κ', u', θ', Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
          congr 1
          by_cases hk : k = k₀
          · subst hk
            have huniv : (Finset.univ : Finset (PLift (k = k))) = {PLift.up rfl} := by
              ext ⟨h'⟩; simp
            simp [huniv]
          · have hempty : IsEmpty (PLift (k = k₀)) := ⟨fun h' ↦ hk h'.down⟩
            simp [hk]
        simp [θ_lp, PiLp.inner_apply, Fintype.sum_sigma, hsplit, Finset.sum_add_distrib]
      rw [hin]
    have hrhs_eq : (fun ω ↦ charFun (h.jointGaussianKernel (u' t) ω) (θ_lp t)) = Ψ_pt t :=
      funext fun ω ↦ (hΨ_eq_cf t ω).symm
    simpa only [hlhs_eq, hrhs_eq] using hcf'
  let fs (j : ℕ) (ω : Ω) : ℂ := Φ_pt (Z_fn j ω) ω
  let gs (j : ℕ) (ω : Ω) : ℂ := Ψ_pt (Z_fn j ω) ω
  let f_lim (ω : Ω) : ℂ := Φ_pt (Z ω) ω
  let g_lim (ω : Ω) : ℂ := Ψ_pt (Z ω) ω
  have hfs_decomp (j : ℕ) :
      fs j = ∑ t ∈ R_set j, (Z_fn j ⁻¹' {t}).indicator (Φ_pt t) := by
    ext ω
    rw [Finset.sum_apply, Finset.sum_eq_single (Z_fn j ω)]
    · simp [fs]
    · intro t _ ht
      rw [Set.indicator_of_notMem]
      simpa [Set.mem_preimage, Set.mem_singleton_iff] using ht.symm
    · intro hmem; exact absurd (hZ_mem j ω) hmem
  have hgs_decomp (j : ℕ) :
      gs j = ∑ t ∈ R_set j, (Z_fn j ⁻¹' {t}).indicator (Ψ_pt t) := by
    ext ω
    rw [Finset.sum_apply, Finset.sum_eq_single (Z_fn j ω)]
    · simp [gs]
    · intro t _ ht
      rw [Set.indicator_of_notMem]
      simpa [Set.mem_preimage, Set.mem_singleton_iff] using ht.symm
    · intro hmem; exact absurd (hZ_mem j ω) hmem
  have hfs_int (j : ℕ) : Integrable (fs j) P := by
    rw [hfs_decomp j]
    exact integrable_finsetSum' (R_set j) fun t _ ↦ (hΦ_int t).indicator (h.le _ (hZ_fiber j t))
  have hgs_sm (j : ℕ) : StronglyMeasurable[m] (gs j) := by
    rw [hgs_decomp j]
    exact Finset.stronglyMeasurable_sum _ fun t _ ↦ (hΨ_sm t).indicator (hZ_fiber j t)
  have hgs_int (j : ℕ) : Integrable (gs j) P :=
    Integrable.of_bound ((hgs_sm j).mono h.le).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ hΨ_norm_le (Z_fn j ω) ω)
  have hfg_ce (j : ℕ) : P[fs j | m] =ᵐ[P] P[gs j | m] := by
    rw [condExp_of_stronglyMeasurable h.le (hgs_sm j) (hgs_int j), hfs_decomp j, hgs_decomp j]
    refine (condExp_finsetSum (μ := P) (s := R_set j)
      (fun t _ ↦ (hΦ_int t).indicator (h.le _ (hZ_fiber j t))) m).trans ?_
    have hall : ∀ᵐ ω ∂P, ∀ t ∈ R_set j,
        P[(Z_fn j ⁻¹' {t}).indicator (Φ_pt t) | m] ω =
          (Z_fn j ⁻¹' {t}).indicator (Ψ_pt t) ω :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun t _ ↦
        (condExp_indicator (hΦ_int t) (hZ_fiber j t)).trans <| by
          filter_upwards [hpt_ae t] with ω hω
          by_cases hmem : ω ∈ Z_fn j ⁻¹' {t}
          · simp [Set.indicator_of_mem hmem, hω]
          · simp [Set.indicator_of_notMem hmem]
    filter_upwards [hall] with ω hω
    rw [Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun t ht ↦ hω t ht
  have hΨ_cont (ω : Ω) : Continuous (fun t : T k₀ ↦ Ψ_pt t ω) := by
    dsimp [Ψ_pt]
    have hm_c := hμ_cont ω
    have hK1 (a : κ k₀) : Continuous (fun t : T k₀ ↦ K_cond k₀ ω (u k₀ a) t) :=
      (hK_cont ω).comp (continuous_const.prodMk continuous_id)
    have hK2 : Continuous (fun t : T k₀ ↦ K_cond k₀ ω t t) :=
      (hK_cont ω).comp (continuous_id.prodMk continuous_id)
    fun_prop
  have hfs_tend : ∀ᵐ ω ∂P, Tendsto (fun j ↦ fs j ω) atTop (𝓝 (f_lim ω)) :=
    Eventually.of_forall fun ω ↦ by
      have hc := hf_cont ω
      exact ((by dsimp [Φ_pt]; fun_prop : Continuous fun t ↦ Φ_pt t ω).tendsto (Z ω)).comp
        (hZ_tend ω)
  have hgs_tend : ∀ᵐ ω ∂P, Tendsto (fun j ↦ gs j ω) atTop (𝓝 (g_lim ω)) :=
    Eventually.of_forall fun ω ↦ ((hΨ_cont ω).tendsto (Z ω)).comp (hZ_tend ω)
  have hg_lim_sm : StronglyMeasurable[m] g_lim :=
    stronglyMeasurable_of_tendsto atTop hgs_sm
      (tendsto_pi_nhds.mpr fun ω ↦ ((hΨ_cont ω).tendsto (Z ω)).comp (hZ_tend ω))
  have hg_lim_int : Integrable g_lim P :=
    Integrable.of_bound (hg_lim_sm.mono h.le).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ hΨ_norm_le (Z ω) ω)
  have hce_lim : P[f_lim | m] =ᵐ[P] P[g_lim | m] :=
    tendsto_condExp_unique fs gs f_lim g_lim hfs_int hgs_int hfs_tend hgs_tend
      (fun _ ↦ 1) (integrable_const 1) (fun _ ↦ 1) (integrable_const 1)
      (fun j ↦ Eventually.of_forall fun ω ↦ hΦ_norm (Z_fn j ω) ω)
      (fun j ↦ Eventually.of_forall fun ω ↦ hΨ_norm_le (Z_fn j ω) ω) hfg_ce
  rwa [condExp_of_stronglyMeasurable h.le hg_lim_sm hg_lim_int] at hce_lim

/-- **`P`-almost-everywhere measurability of evaluation at an `m`-measurable random point**: if
`f k₀ · ω` is continuous for every `ω` on a second-countable pseudometric Borel space `T k₀` and
`Z : Ω → T k₀` is `m`-measurable, then `ω ↦ f k₀ (Z ω) ω` is `P`-a.e. measurable. -/
theorem aemeasurable_eval_measurable {α Ω : Type*} [Fintype α] {T : α → Type*}
    {mΩ m : MeasurableSpace Ω} {P : @Measure Ω mΩ}
    {f : ∀ k : α, T k → Ω → ℝ} {μ_cond : ∀ k : α, Ω → T k → ℝ}
    {K_cond : ∀ k : α, Ω → T k → T k → ℝ}
    (h : IsCondIndepGaussianFamily m f μ_cond K_cond P)
    (k₀ : α) [PseudoMetricSpace (T k₀)] [SecondCountableTopology (T k₀)]
    [MeasurableSpace (T k₀)] [BorelSpace (T k₀)]
    (hf_cont : ∀ ω, Continuous (f k₀ · ω))
    {Z : Ω → T k₀} (hZ : Measurable[m] Z) :
    AEMeasurable (fun ω ↦ f k₀ (Z ω) ω) P := by
  let _ : MeasurableSpace Ω := mΩ
  by_cases hΩ : IsEmpty Ω
  · exact Subsingleton.measurable.aemeasurable
  obtain ⟨ω₀⟩ := not_isEmpty_iff.mp hΩ
  have hZ' : Measurable Z := hZ.mono h.le le_rfl
  have _ : SeparableSpace (Set.univ : Set (T k₀)) := inferInstance
  let sf (j : ℕ) : SimpleFunc Ω (T k₀) :=
    SimpleFunc.approxOn Z hZ' Set.univ (Z ω₀) (Set.mem_univ _) j
  refine aemeasurable_of_tendsto_metrizable_ae (f := fun j ω ↦ f k₀ (sf j ω) ω) atTop
    (fun j ↦ ?_) (Eventually.of_forall fun ω ↦
      ((hf_cont ω).tendsto (Z ω)).comp
        (SimpleFunc.tendsto_approxOn hZ' (Set.mem_univ _) (by simp)))
  have hdecomp : (fun ω ↦ f k₀ (sf j ω) ω) =
      fun ω ↦ ∑ t ∈ (sf j).range, ((sf j) ⁻¹' {t}).indicator (f k₀ t) ω := by
    ext ω
    rw [Finset.sum_eq_single (sf j ω)]
    · simp
    · intro t _ ht
      rw [Set.indicator_of_notMem]
      simpa [Set.mem_preimage, Set.mem_singleton_iff] using ht.symm
    · intro hmem; exact absurd ((sf j).mem_range_self ω) hmem
  rw [hdecomp]
  exact Finset.aemeasurable_fun_sum (sf j).range fun t _ ↦
    (h.aemeasurable k₀ t).indicator ((sf j).measurableSet_fiber t)

/-- **Degenerate conditional variance implies almost-sure agreement with the conditional mean**:
under the hypotheses of `eval_measurable`, `P`-almost everywhere, if
`K_cond k₀ ω (Z ω) (Z ω) = 0` then `f k₀ (Z ω) ω = μ_cond k₀ ω (Z ω)`. -/
theorem ae_eq_mean_of_condCov_eq_zero {α Ω : Type*} [Fintype α] {T : α → Type*}
    {mΩ m : MeasurableSpace Ω} {P : @Measure Ω mΩ} [IsFiniteMeasure P]
    {f : ∀ k : α, T k → Ω → ℝ} {μ_cond : ∀ k : α, Ω → T k → ℝ}
    {K_cond : ∀ k : α, Ω → T k → T k → ℝ}
    (h : IsCondIndepGaussianFamily m f μ_cond K_cond P)
    (k₀ : α) [PseudoMetricSpace (T k₀)] [SecondCountableTopology (T k₀)]
    [MeasurableSpace (T k₀)] [BorelSpace (T k₀)]
    (hf_cont : ∀ ω, Continuous (f k₀ · ω))
    (hμ_cont : ∀ ω, Continuous (μ_cond k₀ ω))
    (hK_cont : ∀ ω, Continuous (Function.uncurry (K_cond k₀ ω)))
    {Z : Ω → T k₀} (hZ : Measurable[m] Z) :
    ∀ᵐ ω ∂P, K_cond k₀ ω (Z ω) (Z ω) = 0 → f k₀ (Z ω) ω = μ_cond k₀ ω (Z ω) := by
  classical
  have hμZ_meas : Measurable[m] (fun ω ↦ μ_cond k₀ ω (Z ω)) :=
    measurable_eval_continuous (h.measurable_mean k₀) hμ_cont hZ
  have hKZ_meas : Measurable[m] (fun ω ↦ K_cond k₀ ω (Z ω) (Z ω)) :=
    measurable_eval_continuous (S := T k₀ × T k₀)
      (fun p ↦ h.measurable_cov k₀ p.1 p.2) hK_cont (hZ.prodMk hZ)
  let S₀ : Set Ω := {ω | K_cond k₀ ω (Z ω) (Z ω) = 0}
  have hS₀_meas : MeasurableSet[m] S₀ := hKZ_meas (measurableSet_singleton 0)
  have hν_meas_m : @Measurable Ω (Measure ℝ) m _
      (fun ω ↦ gaussianReal 0 (K_cond k₀ ω (Z ω) (Z ω)).toNNReal) := by
    let _ : MeasurableSpace Ω := m
    change Measurable (Function.uncurry gaussianReal ∘
      fun ω ↦ ((0 : ℝ), (K_cond k₀ ω (Z ω) (Z ω)).toNNReal))
    exact measurable_gaussianReal.comp
      (measurable_const.prodMk (measurable_real_toNNReal.comp hKZ_meas))
  let ν : @Kernel Ω ℝ m _ :=
    { toFun := fun ω ↦ gaussianReal 0 (K_cond k₀ ω (Z ω) (Z ω)).toNNReal
      measurable' := hν_meas_m }
  have hν_apply (ω : Ω) : ν ω = gaussianReal 0 (K_cond k₀ ω (Z ω) (Z ω)).toNNReal := rfl
  have _ : @IsMarkovKernel Ω ℝ m _ ν := ⟨fun ω ↦ by rw [hν_apply]; infer_instance⟩
  let _ : MeasurableSpace Ω := mΩ
  have hS₀_mΩ : MeasurableSet S₀ := h.le S₀ hS₀_meas
  let W (ω : Ω) : ℝ := f k₀ (Z ω) ω - μ_cond k₀ ω (Z ω)
  have hW_meas : AEMeasurable W P :=
    (h.aemeasurable_eval_measurable k₀ hf_cont hZ).sub
      (hμZ_meas.mono h.le le_rfl).aemeasurable
  have hcf_W (η : ℝ) :
      P[fun ω ↦ Complex.exp (⟪W ω, η⟫ * Complex.I) | m] =ᵐ[P] fun ω ↦ charFun (ν ω) η := by
    have heval := h.eval_measurable k₀ hf_cont hμ_cont hK_cont hZ
      (κ := fun _ ↦ Empty) (fun _ ↦ Empty.elim) (fun _ ↦ Empty.elim) η
    let φ (ω : Ω) : ℂ := Complex.exp ((-η * μ_cond k₀ ω (Z ω) : ℝ) * Complex.I)
    let ψ (ω : Ω) : ℂ := Complex.exp ((η * f k₀ (Z ω) ω : ℝ) * Complex.I)
    have hexp_split (ω : Ω) : Complex.exp (⟪W ω, η⟫ * Complex.I) = φ ω * ψ ω := by
      dsimp [φ, ψ, W]
      rw [← Complex.exp_add]
      congr 1; simp; ring
    simp_rw [hexp_split]
    have hψ_int : Integrable ψ P := by
      refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω ↦ ?_)
      · exact ((Continuous.measurable (by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp ((η * x : ℝ) * Complex.I))).comp_aemeasurable
          (h.aemeasurable_eval_measurable k₀ hf_cont hZ)).aestronglyMeasurable
      · dsimp [ψ]; rw [Complex.norm_exp_ofReal_mul_I]
    have hφ_sm : StronglyMeasurable[m] φ := by
      let _ : MeasurableSpace Ω := m
      exact ((Continuous.measurable (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp ((-η * x : ℝ) * Complex.I))).comp hμZ_meas).stronglyMeasurable
    have hpull := condExp_complex_mul_of_stronglyMeasurable_left h.le hφ_sm zero_le_one
      (fun ω ↦ by dsimp [φ]; rw [Complex.norm_exp_ofReal_mul_I])
      hψ_int (fun ω ↦ by dsimp [ψ]; rw [Complex.norm_exp_ofReal_mul_I])
    filter_upwards [hpull, heval] with ω h1 h5
    rw [h1]
    have hψ_val : P[ψ | m] ω =
        Complex.exp ((η * μ_cond k₀ ω (Z ω) : ℝ) * Complex.I -
          ((η * K_cond k₀ ω (Z ω) (Z ω) * η : ℝ) : ℂ) / 2) := by
      have h5' := h5
      simp only [Fintype.sum_empty, Finset.sum_const_zero, zero_add, mul_zero] at h5'
      have hp1 : (∏ x : α, if x = k₀ then (1 : ℂ) else 1) = 1 := by simp
      simpa [ψ, hp1] using h5'
    rw [hψ_val, hν_apply, charFun_gaussianReal]
    dsimp [φ]
    rw [← Complex.exp_add]
    congr 1
    have hmax : max (K_cond k₀ ω (Z ω) (Z ω)) 0 = K_cond k₀ ω (Z ω) (Z ω) :=
      max_eq_left ((h.isCovarianceKernel ω k₀).diag_nonneg (Z ω))
    simp only [hmax]
    push_cast
    ring
  have hdis := map_restrict_eq_bind_of_condExp_charFun h.le hW_meas ν hcf_W hS₀_meas
  have hν_meas : Measurable ν := ν.measurable.mono h.le le_rfl
  have hmap_ne : ((P.restrict S₀).map W) ({0}ᶜ) = 0 := by
    rw [hdis, Measure.bind_apply (measurableSet_singleton (0 : ℝ)).compl hν_meas.aemeasurable]
    refine setLIntegral_eq_zero hS₀_mΩ fun ω hω ↦ ?_
    have hK0 : K_cond k₀ ω (Z ω) (Z ω) = 0 := hω
    rw [hν_apply, hK0, Real.toNNReal_zero, gaussianReal_zero_var]
    simp
  rw [Measure.map_apply_of_aemeasurable hW_meas.restrict
    (measurableSet_singleton (0 : ℝ)).compl, Measure.restrict_apply' hS₀_mΩ] at hmap_ne
  have hae : ∀ᵐ ω ∂P, ω ∉ W ⁻¹' {0}ᶜ ∩ S₀ := measure_eq_zero_iff_ae_notMem.mp hmap_ne
  filter_upwards [hae] with ω hω hK0
  by_contra hne
  exact hω ⟨by simpa [W, sub_eq_zero] using hne, hK0⟩

end IsCondIndepGaussianFamily

end ConditionalDisintegration

end ProbabilityTheory
