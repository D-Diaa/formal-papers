module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Accessible Feature Information for Markov Kernels

This module develops Markov-kernel Accessible Feature Information (AFI), its score and
variational representations, sparse-dictionary captured-mass upper bounds, and one-shot
perturbation bounds for Kullback--Leibler divergence and total variation distance.

Given a prior probability measure $P_0$ on $\alpha$, a Markov kernel
$K : \alpha \rightsquigarrow \beta$, and a feature observable $h \in L^2(P_0)$ with centered part
$\bar{h}(x) = h(x) - \int h \, \mathrm{d}P_0$, the pushforward marginal is $Q_0 = K \circ P_0$ and
the signed outcome density is constructed via Radon--Nikodym derivatives of the positive and
negative parts of $\bar{h} \, P_0$ pushed forward through $K$, without requiring standard Borel
hypotheses. Its squared $L^2(Q_0)$ norm is the accessible feature information
`InformationTheory.accessibleFeatureInfo`.

## Main declarations

- `InformationTheory.kernelMarginal`, `InformationTheory.kernelPushMeasure`,
  `InformationTheory.kernelPosScore`, `InformationTheory.featureScore`,
  `InformationTheory.centerFn`: marginal, weighted kernel pushforward, and outcome feature score.
- `InformationTheory.integral_mul_featureScore`, `InformationTheory.memLp_featureScore`,
  `InformationTheory.integral_featureScore_centerFn`: adjoint pairing, $L^2$ contraction, and
  zero-mean property of the feature score.
- `InformationTheory.accessibleFeatureInfo`, `InformationTheory.accessibleFeatureInfo_le_variance`,
  `InformationTheory.accessibleFeatureInfo_eq_tsum`,
  `InformationTheory.accessibleFeatureInfo_eq_sSup`: AFI contraction, countable sum, and
  variational characterization.
- `InformationTheory.capturedMass`, `InformationTheory.IsSparseInDictionary`,
  `InformationTheory.IsCountableSparseInDictionary`,
  `InformationTheory.accessibleFeatureInfo_le_capturedMass`,
  `InformationTheory.accessibleFeatureInfo_le_capturedMass_of_countable`: sparse-dictionary
  captured-mass upper bounds and orthonormal coefficient evaluation.
- `InformationTheory.perturbMeasure`, `InformationTheory.klFun_one_add_le_sq`,
  `InformationTheory.klDiv_kernel_perturb_le`, `InformationTheory.etvDist_kernel_perturb_le`,
  `InformationTheory.tvDist_kernel_perturb_le`: one-shot KL and total-variation bounds under
  mean-zero perturbations.
- `InformationTheory.accessibleFeatureInfo_const`, `InformationTheory.accessibleFeatureInfo_id`,
  `InformationTheory.accessibleFeatureInfo_id_bernoulli`: base cases and sharpness witness.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology InnerProductSpace

noncomputable section

namespace InformationTheory

section PrivateHelpers

private def truncNat {α : Type*} (f : α → ℝ) (n : ℕ) (x : α) : ℝ :=
  if |f x| ≤ n then f x else 0

private lemma measurable_truncNat {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) (n : ℕ) : Measurable (truncNat f n) :=
  hf.ite (measurableSet_le (continuous_abs.measurable.comp hf) measurable_const) measurable_const

private lemma abs_truncNat_le_nat {α : Type*} (f : α → ℝ) (n : ℕ) (x : α) :
    |truncNat f n x| ≤ n := by
  dsimp [truncNat]; split_ifs with h <;> simp [*]

private lemma abs_truncNat_le {α : Type*} (f : α → ℝ) (n : ℕ) (x : α) :
    |truncNat f n x| ≤ |f x| := by
  dsimp [truncNat]; split_ifs <;> simp

private lemma truncNat_mul_self_eq_sq {α : Type*} (f : α → ℝ) (n : ℕ) (x : α) :
    truncNat f n x * f x = truncNat f n x ^ 2 := by
  dsimp [truncNat]; split_ifs <;> ring

private lemma monotone_truncNat_sq {α : Type*} (f : α → ℝ) :
    Monotone (fun n x ↦ truncNat f n x ^ 2) := by
  intro m n hmn x; dsimp [truncNat]; split_ifs with hm hn hn
  · exact le_rfl
  · exact False.elim (hn (hm.trans (Nat.cast_le.mpr hmn)))
  · simpa only [zero_pow two_ne_zero] using sq_nonneg _
  · exact le_rfl

private lemma tendsto_truncNat {α : Type*} (f : α → ℝ) (x : α) :
    Tendsto (fun n ↦ truncNat f n x) atTop (𝓝 (f x)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |f x|
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  dsimp [truncNat]
  rw [ite_eq_left_iff.mpr fun h' ↦ False.elim (h' (hN.trans (Nat.cast_le.mpr hn)))]

private lemma integrable_of_abs_le {γ : Type*} [MeasurableSpace γ] {μ : Measure γ}
    [IsFiniteMeasure μ] {g : γ → ℝ} (hg : Measurable g) {M : ℝ} (hgM : ∀ y, |g y| ≤ M) :
    Integrable g μ :=
  (integrable_const M).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hgM y))

private lemma integrable_truncNat_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) (n : ℕ) :
    Integrable (fun x ↦ truncNat f n x ^ 2) μ := by
  refine (integrable_const ((n : ℝ) ^ 2)).mono'
    ((measurable_truncNat hf n).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncNat_le_nat f n x) 2

private lemma tendsto_integral_truncNat_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf_meas : Measurable f) (hf_lp : MemLp f 2 μ) (hg_lp : MemLp g 2 μ) :
    Tendsto (fun n ↦ ∫ x, truncNat f n x * g x ∂μ) atTop (𝓝 (∫ x, f x * g x ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun x ↦ |f x * g x|)
    (fun n ↦ (measurable_truncNat hf_meas n).aestronglyMeasurable.mul hg_lp.aestronglyMeasurable)
    (hf_lp.integrable_mul hg_lp).abs
    (fun n ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_truncNat_le f n x) (abs_nonneg _))
    (ae_of_all _ fun x ↦ (tendsto_truncNat f x).mul tendsto_const_nhds)

private lemma lintegral_ofReal_max_ne_top {α : Type*} [MeasurableSpace α] {P₀ : Measure α}
    {h : α → ℝ} (hh : Integrable h P₀) : ∫⁻ x, ENNReal.ofReal (max (h x) 0) ∂P₀ ≠ ∞ := by
  refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hh.hasFiniteIntegral)
  rw [← ofReal_norm, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (max_le (le_abs_self _) (abs_nonneg _))

private lemma kernel_integral_abs_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (K : Kernel α β) [IsMarkovKernel K] {g : β → ℝ} (hg : Measurable g)
    {M : ℝ} (hgM : ∀ y, |g y| ≤ M) (x : α) : |∫ y, g y ∂K x| ≤ M :=
  abs_integral_le_integral_abs.trans <|
    (integral_mono (integrable_of_abs_le hg hgM).abs (integrable_const M) hgM).trans_eq (by simp)

private lemma kernel_sq_integral_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (K : Kernel α β) [IsMarkovKernel K] {g : β → ℝ} (hg : Measurable g)
    {M : ℝ} (hgM : ∀ y, |g y| ≤ M) (x : α) : (∫ y, g y ∂K x) ^ 2 ≤ ∫ y, g y ^ 2 ∂K x := by
  have hg_lp : MemLp g 2 (K x) := MemLp.of_bound hg.aestronglyMeasurable M
    (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hgM y))
  have hv := variance_nonneg g (K x); rw [variance_eq_sub hg_lp] at hv; exact sub_nonneg.mp hv

private lemma abs_indicator_one_le {β : Type*} (s : Set β) (z : β) :
    |s.indicator (fun _ ↦ (1 : ℝ)) z| ≤ 1 := by
  classical
  rw [Set.indicator_apply]; split_ifs <;> norm_num

private lemma kernel_real_le_one {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (K : Kernel α β) [IsMarkovKernel K] (s : Set β) (x : α) : (K x).real s ≤ 1 := by
  rw [Measure.real_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa only [ENNReal.ofReal_one] using prob_le_one)

private lemma integrable_kernel_real {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (K : Kernel α β) [IsMarkovKernel K] {P₀ : Measure α} [IsProbabilityMeasure P₀]
    {s : Set β} (hs : MeasurableSet s) : Integrable (fun x ↦ (K x).real s) P₀ :=
  (integrable_const 1).mono' (Kernel.measurable_coe K hs).ennreal_toReal.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      change |(K x).real s| ≤ 1
      rw [abs_of_nonneg measureReal_nonneg]; exact kernel_real_le_one K s x)

private lemma integrable_kernel_real_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (K : Kernel α β) [IsMarkovKernel K] {P₀ : Measure α}
    {s : Set β} (hs : MeasurableSet s) {f : α → ℝ} (hf : Integrable f P₀) :
    Integrable (fun x ↦ (K x).real s * f x) P₀ :=
  hf.abs.mono' ((Kernel.measurable_coe K hs).ennreal_toReal.aestronglyMeasurable.mul
    hf.aestronglyMeasurable) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
      exact mul_le_of_le_one_left (abs_nonneg _) (kernel_real_le_one K s x))

private lemma integral_indicator_one_mul {β : Type*} [MeasurableSpace β] {μ : Measure β}
    (f : β → ℝ) {s : Set β} (hs : MeasurableSet s) :
    ∫ y, s.indicator (fun _ ↦ (1 : ℝ)) y * f y ∂μ = ∫ y in s, f y ∂μ := by
  classical
  have h_eq : (fun y ↦ s.indicator (fun _ ↦ (1 : ℝ)) y * f y) = s.indicator f := by
    ext y; rw [Set.indicator_apply]; split_ifs with hy <;> simp [*]
  rw [h_eq, integral_indicator hs]

private lemma integral_mul_eq_inner_toLp {γ : Type*} [MeasurableSpace γ] {μ : Measure γ}
    {f g : γ → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, f x * g x ∂μ = ⟪hf.toLp f, hg.toLp g⟫_ℝ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hf, MemLp.coeFn_toLp hg] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma norm_toLp_sq_eq_integral {γ : Type*} [MeasurableSpace γ] {μ : Measure γ}
    {f : γ → ℝ} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [hf.norm_toLp_sq]; simp only [Real.norm_eq_abs, sq_abs]

private lemma integrable_ofReal_max_mul {α : Type*} [MeasurableSpace α] {P₀ : Measure α}
    {h : α → ℝ} (hh : Integrable h P₀) {φ : α → ℝ} (hφ : Measurable φ)
    {M : ℝ} (hφM : ∀ x, |φ x| ≤ M) :
    Integrable (fun x ↦ (ENNReal.ofReal (max (h x) 0)).toReal * φ x) P₀ := by
  refine (hh.abs.const_mul M).mono' (((hh.aestronglyMeasurable.aemeasurable.sup
    aemeasurable_const).ennreal_ofReal.ennreal_toReal.aestronglyMeasurable).mul
    hφ.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, ENNReal.toReal_ofReal (le_max_right _ _),
    abs_of_nonneg (le_max_right _ _), mul_comm M]
  exact mul_le_mul (max_le (le_abs_self _) (abs_nonneg _)) (hφM x) (abs_nonneg _) (abs_nonneg _)

end PrivateHelpers

section KernelMarginalAndScore

variable {α : Type*} {β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Pushforward marginal $K \circ P_0$ of a measure $P_0$ through a kernel $K$. -/
def kernelMarginal (K : Kernel α β) (P₀ : Measure α) : Measure β := K ∘ₘ P₀

/-- Definitional unfolding of `InformationTheory.kernelMarginal`. -/
lemma kernelMarginal_def (K : Kernel α β) (P₀ : Measure α) : kernelMarginal K P₀ = K ∘ₘ P₀ := rfl

/-- Evaluation of the kernel marginal on a measurable set. -/
@[simp]
theorem kernelMarginal_apply (K : Kernel α β) (P₀ : Measure α) {s : Set β}
    (hs : MeasurableSet s) : kernelMarginal K P₀ s = ∫⁻ x, K x s ∂P₀ :=
  Measure.bind_apply hs K.aemeasurable

/-- Pushing a probability measure through a Markov kernel yields a probability measure. -/
instance instIsProbabilityMeasureKernelMarginal (K : Kernel α β) [IsMarkovKernel K]
    (P₀ : Measure α) [IsProbabilityMeasure P₀] : IsProbabilityMeasure (kernelMarginal K P₀) := by
  rw [kernelMarginal_def]; infer_instance

/-- Pushing a finite measure through a finite kernel yields a finite measure. -/
instance instIsFiniteMeasureKernelMarginal (K : Kernel α β) [IsFiniteKernel K]
    (P₀ : Measure α) [IsFiniteMeasure P₀] : IsFiniteMeasure (kernelMarginal K P₀) := by
  rw [kernelMarginal_def]; infer_instance

/-- Pushing an $s$-finite measure through an $s$-finite kernel yields an $s$-finite measure. -/
instance instSFiniteKernelMarginal (K : Kernel α β) [IsSFiniteKernel K]
    (P₀ : Measure α) [SFinite P₀] : SFinite (kernelMarginal K P₀) := by
  rw [kernelMarginal_def]; infer_instance

private lemma real_kernelMarginal_eq_integral (K : Kernel α β) [IsFiniteKernel K]
    {P₀ : Measure α} [IsFiniteMeasure P₀] {s : Set β} (hs : MeasurableSet s) :
    (kernelMarginal K P₀).real s = ∫ x, (K x).real s ∂P₀ := by
  have hg_int : Integrable (s.indicator (1 : β → ℝ)) (K ∘ₘ P₀) :=
    integrable_of_abs_le (measurable_const.indicator hs) (abs_indicator_one_le s)
  rw [← integral_indicator_one hs, kernelMarginal_def, Measure.integral_bind K.aemeasurable hg_int]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ integral_indicator_one hs)

/-- Pushforward $K \circ (f \cdot P_0)$ of a weighted prior $P_0.\mathrm{withDensity}\;f$
through a kernel $K$. -/
def kernelPushMeasure (K : Kernel α β) (P₀ : Measure α) (f : α → ℝ≥0∞) : Measure β :=
  K ∘ₘ (P₀.withDensity f)

/-- Definitional unfolding of `InformationTheory.kernelPushMeasure`. -/
lemma kernelPushMeasure_def (K : Kernel α β) (P₀ : Measure α) (f : α → ℝ≥0∞) :
    kernelPushMeasure K P₀ f = K ∘ₘ (P₀.withDensity f) := rfl

/-- For every nonnegative weight $f$, the weighted pushforward measure is absolutely continuous
with respect to the kernel marginal $K \circ P_0$. -/
theorem kernelPushMeasure_ac (K : Kernel α β) (P₀ : Measure α) (f : α → ℝ≥0∞) :
    kernelPushMeasure K P₀ f ≪ kernelMarginal K P₀ :=
  (withDensity_absolutelyContinuous P₀ f).comp_right K

/-- Real-valued Radon--Nikodym derivative
$\frac{\mathrm{d}(K \circ (f \cdot P_0))}{\mathrm{d}(K \circ P_0)}(y)$ of a weighted kernel
pushforward with respect to the marginal $K \circ P_0$. -/
def kernelPosScore (K : Kernel α β) (P₀ : Measure α) (f : α → ℝ≥0∞) (y : β) : ℝ :=
  ((kernelPushMeasure K P₀ f).rnDeriv (kernelMarginal K P₀) y).toReal

/-- Definitional unfolding of `InformationTheory.kernelPosScore`. -/
lemma kernelPosScore_def (K : Kernel α β) (P₀ : Measure α) (f : α → ℝ≥0∞) (y : β) :
    kernelPosScore K P₀ f y =
      ((kernelPushMeasure K P₀ f).rnDeriv (kernelMarginal K P₀) y).toReal := rfl

/-- Outcome feature score $\mathbb{E}_{P_0}[h(X) \mid Y = y]$ represented as the difference of
Radon--Nikodym derivatives for the positive and negative parts $h^+$ and $h^-$ pushed forward
through $K$. -/
def featureScore (K : Kernel α β) (P₀ : Measure α) (h : α → ℝ) (y : β) : ℝ :=
  kernelPosScore K P₀ (fun x ↦ ENNReal.ofReal (max (h x) 0)) y -
    kernelPosScore K P₀ (fun x ↦ ENNReal.ofReal (max (-h x) 0)) y

/-- Definitional unfolding of `InformationTheory.featureScore`. -/
lemma featureScore_def (K : Kernel α β) (P₀ : Measure α) (h : α → ℝ) (y : β) :
    featureScore K P₀ h y =
      kernelPosScore K P₀ (fun x ↦ ENNReal.ofReal (max (h x) 0)) y -
        kernelPosScore K P₀ (fun x ↦ ENNReal.ofReal (max (-h x) 0)) y := rfl

/-- Mean-centered version $x \mapsto h(x) - \int h\,\mathrm{d}P_0$ of a real-valued function. -/
def centerFn (P₀ : Measure α) (h : α → ℝ) (x : α) : ℝ := h x - ∫ z, h z ∂P₀

/-- Definitional unfolding of `InformationTheory.centerFn`. -/
lemma centerFn_def (P₀ : Measure α) (h : α → ℝ) (x : α) :
    centerFn P₀ h x = h x - ∫ z, h z ∂P₀ := rfl

/-- A mean-zero function coincides with its centered version. -/
lemma centerFn_eq_self {P₀ : Measure α} {h : α → ℝ} (hh : ∫ x, h x ∂P₀ = 0) :
    centerFn P₀ h = h := by ext x; simp [centerFn_def, hh]

/-- Under a probability measure, `centerFn P₀ h` has integral zero whenever $h$ is integrable. -/
lemma integral_centerFn {P₀ : Measure α} [IsProbabilityMeasure P₀] {h : α → ℝ}
    (hh : Integrable h P₀) : ∫ x, centerFn P₀ h x ∂P₀ = 0 := by
  simp only [centerFn_def]
  rw [integral_sub hh (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul,
    sub_self]

/-- Centering preserves $L^p(P_0)$ membership for any finite measure $P_0$. -/
lemma memLp_centerFn {P₀ : Measure α} [IsFiniteMeasure P₀] {p : ℝ≥0∞} {h : α → ℝ}
    (hh : MemLp h p P₀) : MemLp (centerFn P₀ h) p P₀ := hh.sub (memLp_const _)

/-- The feature score `featureScore K P₀ h` is measurable on $\beta$ unconditionally. -/
lemma measurable_featureScore (K : Kernel α β) (P₀ : Measure α) (h : α → ℝ) :
    Measurable (featureScore K P₀ h) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal.sub
    (Measure.measurable_rnDeriv _ _).ennreal_toReal

/-- Almost-everywhere equal observables under $P_0$ induce identical feature scores. -/
lemma featureScore_congr_ae (K : Kernel α β) {P₀ : Measure α} {h₁ h₂ : α → ℝ}
    (hh : h₁ =ᵐ[P₀] h₂) : featureScore K P₀ h₁ = featureScore K P₀ h₂ := by
  have hp : P₀.withDensity (fun x ↦ ENNReal.ofReal (max (h₁ x) 0)) =
      P₀.withDensity (fun x ↦ ENNReal.ofReal (max (h₂ x) 0)) :=
    withDensity_congr_ae (hh.mono fun x hx ↦ by dsimp only; rw [hx])
  have hn : P₀.withDensity (fun x ↦ ENNReal.ofReal (max (-h₁ x) 0)) =
      P₀.withDensity (fun x ↦ ENNReal.ofReal (max (-h₂ x) 0)) :=
    withDensity_congr_ae (hh.mono fun x hx ↦ by dsimp only; rw [hx])
  ext y; simp only [featureScore_def, kernelPosScore_def, kernelPushMeasure_def, hp, hn]

private lemma isFiniteMeasure_kernelPushMeasure (K : Kernel α β) [IsFiniteKernel K]
    {P₀ : Measure α} {f : α → ℝ≥0∞} (hf : ∫⁻ x, f x ∂P₀ ≠ ∞) :
    IsFiniteMeasure (kernelPushMeasure K P₀ f) := by
  have : IsFiniteMeasure (P₀.withDensity f) := isFiniteMeasure_withDensity hf
  rw [kernelPushMeasure_def]; infer_instance

private lemma kernelPosScore_integrable_mul_of_bdd (K : Kernel α β) [IsFiniteKernel K]
    {P₀ : Measure α} [IsFiniteMeasure P₀] {f : α → ℝ≥0∞} (hf_int : ∫⁻ x, f x ∂P₀ ≠ ∞)
    {g : β → ℝ} (hg : Measurable g) {M : ℝ} (hgM : ∀ y, |g y| ≤ M) :
    Integrable (fun y ↦ g y * kernelPosScore K P₀ f y) (kernelMarginal K P₀) := by
  have := isFiniteMeasure_kernelPushMeasure K hf_int
  have hm := (integrable_toReal_rnDeriv_mul_iff (kernelPushMeasure_ac K P₀ f)).mpr
    (integrable_of_abs_le hg hgM)
  exact (integrable_congr (ae_of_all _ fun y ↦ by simp only [kernelPosScore_def, mul_comm])).mp hm

private lemma kernelPosScore_integral_mul_of_bdd (K : Kernel α β) [IsFiniteKernel K]
    {P₀ : Measure α} [IsFiniteMeasure P₀] {f : α → ℝ≥0∞}
    (hf_meas : AEMeasurable f P₀) (hf_top : ∀ᵐ x ∂P₀, f x < ∞)
    (hf_int : ∫⁻ x, f x ∂P₀ ≠ ∞) {g : β → ℝ} (hg : Measurable g)
    {M : ℝ} (hgM : ∀ y, |g y| ≤ M) :
    ∫ y, g y * kernelPosScore K P₀ f y ∂(kernelMarginal K P₀) =
      ∫ x, (f x).toReal * ∫ y, g y ∂K x ∂P₀ := by
  have := isFiniteMeasure_kernelPushMeasure K hf_int
  have : IsFiniteMeasure (P₀.withDensity f) := isFiniteMeasure_withDensity hf_int
  calc
    ∫ y, g y * kernelPosScore K P₀ f y ∂(kernelMarginal K P₀)
        = ∫ y, kernelPosScore K P₀ f y * g y ∂(kernelMarginal K P₀) := by simp_rw [mul_comm]
    _ = ∫ y, g y ∂(kernelPushMeasure K P₀ f) :=
          integral_toReal_rnDeriv_mul (kernelPushMeasure_ac K P₀ f)
    _ = ∫ x, ∫ y, g y ∂K x ∂(P₀.withDensity f) := by
          rw [kernelPushMeasure_def]
          exact Measure.integral_bind K.aemeasurable (integrable_of_abs_le hg hgM)
    _ = ∫ x, (f x).toReal * ∫ y, g y ∂K x ∂P₀ := by
          simpa only [smul_eq_mul] using
            integral_withDensity_eq_integral_toReal_smul₀ hf_meas hf_top (fun x ↦ ∫ y, g y ∂K x)

/-- Adjoint identity pairing a bounded measurable test function $g$ on $\beta$ against the
feature score of an integrable observable $h$ on $\alpha$. -/
theorem integral_mul_featureScore_of_bdd (K : Kernel α β) [IsMarkovKernel K]
    {P₀ : Measure α} [IsProbabilityMeasure P₀] {h : α → ℝ} (hh : Integrable h P₀)
    {g : β → ℝ} (hg : Measurable g) {M : ℝ} (hgM : ∀ y, |g y| ≤ M) :
    ∫ y, g y * featureScore K P₀ h y ∂(kernelMarginal K P₀) =
      ∫ x, (∫ y, g y ∂K x) * h x ∂P₀ := by
  let fp : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (max (h x) 0)
  let fn : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (max (-h x) 0)
  have hmeas_h : AEMeasurable h P₀ := hh.aestronglyMeasurable.aemeasurable
  have hfp_int : ∫⁻ x, fp x ∂P₀ ≠ ∞ := lintegral_ofReal_max_ne_top hh
  have hfn_int : ∫⁻ x, fn x ∂P₀ ≠ ∞ := lintegral_ofReal_max_ne_top hh.neg
  have hp_int := kernelPosScore_integrable_mul_of_bdd K hfp_int hg hgM
  have hn_int := kernelPosScore_integrable_mul_of_bdd K hfn_int hg hgM
  have hp_eq := kernelPosScore_integral_mul_of_bdd K (f := fp)
    (hmeas_h.sup aemeasurable_const).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) hfp_int hg hgM
  have hn_eq := kernelPosScore_integral_mul_of_bdd K (f := fn)
    (hmeas_h.neg.sup aemeasurable_const).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) hfn_int hg hgM
  have h_sub : (fun y ↦ g y * featureScore K P₀ h y) =
      fun y ↦ g y * kernelPosScore K P₀ fp y - g y * kernelPosScore K P₀ fn y := by
    ext y; simp only [featureScore_def]; ring
  rw [h_sub, integral_sub hp_int hn_int, hp_eq, hn_eq]
  have hKg_meas : Measurable (fun x ↦ ∫ y, g y ∂K x) :=
    (hg.stronglyMeasurable.integral_kernel (κ := K)).measurable
  have hKg_bdd := kernel_integral_abs_le K hg hgM
  have hp_int_x : Integrable (fun x ↦ (fp x).toReal * ∫ y, g y ∂K x) P₀ :=
    integrable_ofReal_max_mul hh hKg_meas hKg_bdd
  have hn_int_x : Integrable (fun x ↦ (fn x).toReal * ∫ y, g y ∂K x) P₀ :=
    integrable_ofReal_max_mul hh.neg hKg_meas hKg_bdd
  rw [← integral_sub hp_int_x hn_int_x]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [fp, fn]
  rw [ENNReal.toReal_ofReal (le_max_right _ _), ENNReal.toReal_ofReal (le_max_right _ _), ← sub_mul]
  have hsplit : max (h x) 0 - max (-h x) 0 = h x := by
    rcases le_total 0 (h x) with hx | hx <;> simp [hx]
  rw [hsplit, mul_comm]

/-- For an integrable observable $h \in L^1(P_0)$, the feature score is integrable under the
kernel marginal $K \circ P_0$. -/
lemma integrable_featureScore (K : Kernel α β) [IsFiniteKernel K]
    {P₀ : Measure α} [IsFiniteMeasure P₀] {h : α → ℝ} (hh : Integrable h P₀) :
    Integrable (featureScore K P₀ h) (kernelMarginal K P₀) := by
  have h_part : ∀ (f : α → ℝ≥0∞), ∫⁻ x, f x ∂P₀ ≠ ∞ →
      Integrable (kernelPosScore K P₀ f) (kernelMarginal K P₀) := fun f hf_int ↦ by
    have := isFiniteMeasure_kernelPushMeasure K hf_int
    have h_rn := (integrable_toReal_rnDeriv_mul_iff (kernelPushMeasure_ac K P₀ f)).mpr
      (integrable_const (1 : ℝ))
    exact (integrable_congr
      (ae_of_all _ fun y ↦ by simp only [kernelPosScore_def, mul_one])).mp h_rn
  exact (h_part _ (lintegral_ofReal_max_ne_top hh)).sub
    (h_part _ (lintegral_ofReal_max_ne_top hh.neg))

/-- $L^2$ contraction for the feature score: if $h \in L^2(P_0)$, then
$\mathrm{featureScore}\;K\;P_0\;h \in L^2(K \circ P_0)$ and
$\int (\mathrm{featureScore}\;K\;P_0\;h)^2 \, \mathrm{d}(K \circ P_0) \le
\int h^2 \, \mathrm{d}P_0$. -/
theorem memLp_featureScore (K : Kernel α β) [IsMarkovKernel K]
    {P₀ : Measure α} [IsProbabilityMeasure P₀] {h : α → ℝ} (hh : MemLp h 2 P₀) :
    MemLp (featureScore K P₀ h) 2 (kernelMarginal K P₀) ∧
      ∫ y, (featureScore K P₀ h y) ^ 2 ∂(kernelMarginal K P₀) ≤ ∫ x, h x ^ 2 ∂P₀ := by
  let Q₀ := kernelMarginal K P₀
  let R := featureScore K P₀ h
  have hR_meas : Measurable R := measurable_featureScore K P₀ h
  have hh_int : Integrable h P₀ := hh.integrable one_le_two
  have h_trunc_le : ∀ n : ℕ, ∫ y, truncNat R n y ^ 2 ∂Q₀ ≤ ∫ x, h x ^ 2 ∂P₀ := by
    intro n
    let gn := truncNat R n
    have hgn_meas : Measurable gn := measurable_truncNat hR_meas n
    have hgn_bdd : ∀ y, |gn y| ≤ (n : ℝ) := abs_truncNat_le_nat R n
    let Kgn : α → ℝ := fun x ↦ ∫ y, gn y ∂K x
    have hKgn_lp : MemLp Kgn 2 P₀ := MemLp.of_bound
      (hgn_meas.stronglyMeasurable.integral_kernel).measurable.aestronglyMeasurable n
      (ae_of_all _ fun x ↦
        (Real.norm_eq_abs _).trans_le (kernel_integral_abs_le K hgn_meas hgn_bdd x))
    have hadj : ∫ y, gn y ^ 2 ∂Q₀ = ∫ x, Kgn x * h x ∂P₀ := by
      dsimp only [Q₀, Kgn, gn, R]
      simp_rw [← truncNat_mul_self_eq_sq (featureScore K P₀ h) n]
      exact integral_mul_featureScore_of_bdd K hh_int hgn_meas hgn_bdd
    have hcs : (∫ x, Kgn x * h x ∂P₀) ^ 2 ≤ (∫ x, Kgn x ^ 2 ∂P₀) * ∫ x, h x ^ 2 ∂P₀ := by
      rw [integral_mul_eq_inner_toLp hKgn_lp hh, ← sq_abs ⟪hKgn_lp.toLp Kgn, hh.toLp h⟫_ℝ,
        ← norm_toLp_sq_eq_integral hKgn_lp, ← norm_toLp_sq_eq_integral hh, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    have hgn2_int : Integrable (fun y ↦ gn y ^ 2) Q₀ := integrable_truncNat_sq hR_meas n
    have hjensen : ∫ x, Kgn x ^ 2 ∂P₀ ≤ ∫ y, gn y ^ 2 ∂Q₀ := by
      dsimp only [Q₀, Kgn, gn]
      rw [kernelMarginal_def, Measure.integral_bind K.aemeasurable hgn2_int]
      exact integral_mono hKgn_lp.integrable_sq
        (Measure.integrable_integral_bind K.measurable hgn2_int)
        (kernel_sq_integral_le K hgn_meas hgn_bdd)
    have hsq_ineq : (∫ y, gn y ^ 2 ∂Q₀) ^ 2 ≤ (∫ y, gn y ^ 2 ∂Q₀) * ∫ x, h x ^ 2 ∂P₀ :=
      calc
        (∫ y, gn y ^ 2 ∂Q₀) ^ 2 = (∫ x, Kgn x * h x ∂P₀) ^ 2 := by rw [hadj]
        _ ≤ (∫ x, Kgn x ^ 2 ∂P₀) * ∫ x, h x ^ 2 ∂P₀ := hcs
        _ ≤ (∫ y, gn y ^ 2 ∂Q₀) * ∫ x, h x ^ 2 ∂P₀ :=
          mul_le_mul_of_nonneg_right hjensen (integral_nonneg fun _ ↦ sq_nonneg _)
    rcases eq_or_lt_of_le (integral_nonneg fun y ↦ sq_nonneg (gn y)) with h0 | hpos
    · rw [← h0]; exact integral_nonneg fun _ ↦ sq_nonneg _
    · exact le_of_mul_le_mul_left (by simpa only [sq] using hsq_ineq) hpos
  have hlin_tendsto :
      Tendsto (fun n ↦ ∫⁻ y, ENNReal.ofReal (truncNat R n y ^ 2) ∂Q₀) atTop
        (𝓝 (∫⁻ y, ENNReal.ofReal (R y ^ 2) ∂Q₀)) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ ((measurable_truncNat hR_meas n).pow_const 2).ennreal_ofReal.aemeasurable)
      (ae_of_all _ fun y _ _ hmn ↦ ENNReal.ofReal_le_ofReal (monotone_truncNat_sq R hmn y))
      (ae_of_all _ fun y ↦
        (ENNReal.continuous_ofReal.tendsto _).comp ((tendsto_truncNat R y).pow 2))
  have hlin_le : ∫⁻ y, ENNReal.ofReal (R y ^ 2) ∂Q₀ ≤ ENNReal.ofReal (∫ x, h x ^ 2 ∂P₀) := by
    refine le_of_tendsto hlin_tendsto (Eventually.of_forall fun n ↦ ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_truncNat_sq hR_meas n)
      (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (h_trunc_le n)
  have hR2_int : Integrable (fun y ↦ R y ^ 2) Q₀ := by
    rw [← lintegral_ofReal_ne_top_iff_integrable (hR_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ne_of_lt (lt_of_le_of_lt hlin_le ENNReal.ofReal_lt_top)
  refine ⟨(memLp_two_iff_integrable_sq hR_meas.aestronglyMeasurable).mpr hR2_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hR2_int (ae_of_all _ fun _ ↦ sq_nonneg _)] at hlin_le
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp hlin_le

private lemma memLp_integral_kernel (K : Kernel α β) [IsMarkovKernel K]
    {P₀ : Measure α} {g : β → ℝ} (hg_meas : Measurable g)
    (hg : MemLp g 2 (kernelMarginal K P₀)) : MemLp (fun x ↦ ∫ y, g y ∂K x) 2 P₀ := by
  have hKg_meas : Measurable (fun x ↦ ∫ y, g y ∂K x) :=
    (hg_meas.stronglyMeasurable.integral_kernel).measurable
  rw [memLp_two_iff_integrable_sq hKg_meas.aestronglyMeasurable]
  have hg_ae_lp : ∀ᵐ x ∂P₀, MemLp g 2 (K x) :=
    ((Measure.memLp_two_bind_iff K.measurable hg.aestronglyMeasurable).mp hg).1
  refine (Measure.integrable_integral_bind K.measurable hg.integrable_sq).mono'
    (hKg_meas.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hg_ae_lp] with x hx
  have hv := variance_nonneg g (K x)
  rw [variance_eq_sub hx] at hv
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sub_nonneg.mp hv

/-- General $L^2$ adjoint identity pairing $g \in L^2(K \circ P_0)$ against the feature score of
$h \in L^2(P_0)$: $\int g(y) \, \mathrm{featureScore}\;K\;P_0\;h(y) \, \mathrm{d}(K \circ P_0)(y)
= \int (\int g(y) \, K(\mathrm{d}y \mid x)) \, h(x) \, \mathrm{d}P_0(x)$. -/
theorem integral_mul_featureScore (K : Kernel α β) [IsMarkovKernel K]
    {P₀ : Measure α} [IsProbabilityMeasure P₀] {h : α → ℝ} (hh : MemLp h 2 P₀)
    {g : β → ℝ} (hg : MemLp g 2 (kernelMarginal K P₀)) :
    ∫ y, g y * featureScore K P₀ h y ∂(kernelMarginal K P₀) =
      ∫ x, (∫ y, g y ∂K x) * h x ∂P₀ := by
  let Q₀ := kernelMarginal K P₀
  let R := featureScore K P₀ h
  let g₀ : β → ℝ := hg.aestronglyMeasurable.mk g
  have hg₀_meas : Measurable g₀ := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_ae : g =ᵐ[Q₀] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  have hg₀_lp : MemLp g₀ 2 Q₀ := hg.ae_eq hg_ae
  have hKabs_lp : MemLp (fun x ↦ ∫ y, |g₀ y| ∂K x) 2 P₀ :=
    memLp_integral_kernel K (continuous_abs.measurable.comp hg₀_meas) hg₀_lp.abs
  have hg₀_int_ae : ∀ᵐ x ∂P₀, Integrable g₀ (K x) := by
    have h_bind : Integrable g₀ (P₀.bind K) := hg₀_lp.integrable one_le_two
    exact ((Measure.integrable_bind_iff K.measurable h_bind.aestronglyMeasurable).mp h_bind).1
  have hlim_lhs := tendsto_integral_truncNat_mul hg₀_meas hg₀_lp (memLp_featureScore K hh).1
  have h_eq_n : (fun n : ℕ ↦ ∫ y, truncNat g₀ n y * R y ∂Q₀) =
      fun n : ℕ ↦ ∫ x, (∫ y, truncNat g₀ n y ∂K x) * h x ∂P₀ :=
    funext fun n ↦ integral_mul_featureScore_of_bdd K (hh.integrable one_le_two)
      (measurable_truncNat hg₀_meas n) (abs_truncNat_le_nat g₀ n)
  have h_ae_int_eq : (fun x ↦ (∫ y, g y ∂K x) * h x) =ᵐ[P₀]
      fun x ↦ (∫ y, g₀ y ∂K x) * h x :=
    (Measure.ae_ae_of_ae_comp hg_ae).mono fun x hx ↦ by dsimp only; rw [integral_congr_ae hx]
  have h_trunc_ae : ∀ᵐ x ∂P₀,
      Tendsto (fun n ↦ (∫ y, truncNat g₀ n y ∂K x) * h x) atTop
        (𝓝 ((∫ y, g₀ y ∂K x) * h x)) :=
    hg₀_int_ae.mono fun x hx ↦
      (tendsto_integral_of_dominated_convergence (fun y ↦ |g₀ y|)
        (fun n ↦ (measurable_truncNat hg₀_meas n).aestronglyMeasurable) hx.abs
        (fun n ↦ ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (abs_truncNat_le g₀ n y))
        (ae_of_all _ fun y ↦ tendsto_truncNat g₀ y)).mul tendsto_const_nhds
  have h_bound : ∀ n : ℕ, ∀ᵐ x ∂P₀,
      ‖(∫ y, truncNat g₀ n y ∂K x) * h x‖ ≤ (∫ y, |g₀ y| ∂K x) * |h x| := fun n ↦
    hg₀_int_ae.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hgn_int_x := integrable_of_abs_le (μ := K x) (measurable_truncNat hg₀_meas n)
        (abs_truncNat_le_nat g₀ n)
      exact abs_integral_le_integral_abs.trans
        (integral_mono hgn_int_x.abs hx.abs (abs_truncNat_le g₀ n))
  have hlim_rhs :
      Tendsto (fun n ↦ ∫ x, (∫ y, truncNat g₀ n y ∂K x) * h x ∂P₀) atTop
        (𝓝 (∫ x, (∫ y, g₀ y ∂K x) * h x ∂P₀)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ (∫ y, |g₀ y| ∂K x) * |h x|)
      (fun n ↦ ((measurable_truncNat hg₀_meas n).stronglyMeasurable.integral_kernel
        (κ := K)).aestronglyMeasurable.mul hh.aestronglyMeasurable)
      (hKabs_lp.integrable_mul hh.abs) h_bound h_trunc_ae
  rw [h_eq_n] at hlim_lhs
  have heq_g₀ : ∫ y, g₀ y * R y ∂Q₀ = ∫ x, (∫ y, g₀ y ∂K x) * h x ∂P₀ :=
    tendsto_nhds_unique hlim_lhs hlim_rhs
  have h_lhs_eq : (fun y ↦ g y * R y) =ᵐ[Q₀] fun y ↦ g₀ y * R y :=
    hg_ae.mono fun y hy ↦ by dsimp only; rw [hy]
  rw [integral_congr_ae h_lhs_eq, heq_g₀]
  exact integral_congr_ae h_ae_int_eq.symm

/-- The marginal expectation of the feature score equals the prior expectation of $h$. -/
lemma integral_featureScore (K : Kernel α β) [IsMarkovKernel K]
    {P₀ : Measure α} [IsProbabilityMeasure P₀] {h : α → ℝ} (hh : Integrable h P₀) :
    ∫ y, featureScore K P₀ h y ∂(kernelMarginal K P₀) = ∫ x, h x ∂P₀ := by
  have h_eq := integral_mul_featureScore_of_bdd K hh (g := fun _ ↦ (1 : ℝ)) measurable_const
    (M := 1) (fun _ ↦ by norm_num)
  simpa only [one_mul, integral_const, probReal_univ, smul_eq_mul] using h_eq

/-- The feature score of a centered observable has mean zero under the kernel marginal. -/
lemma integral_featureScore_centerFn (K : Kernel α β) [IsMarkovKernel K]
    {P₀ : Measure α} [IsProbabilityMeasure P₀] {h : α → ℝ} (hh : Integrable h P₀) :
    ∫ y, featureScore K P₀ (centerFn P₀ h) y ∂(kernelMarginal K P₀) = 0 := by
  have hc_int : Integrable (centerFn P₀ h) P₀ := hh.sub (integrable_const _)
  rw [integral_featureScore K hc_int, integral_centerFn hh]

private lemma setIntegral_featureScore_eq (K : Kernel α β) [IsMarkovKernel K]
    {P₀ : Measure α} [IsProbabilityMeasure P₀] {h : α → ℝ} (hh : Integrable h P₀)
    {s : Set β} (hs : MeasurableSet s) :
    ∫ y in s, featureScore K P₀ h y ∂(kernelMarginal K P₀) =
      ∫ x, (K x).real s * h x ∂P₀ := by
  have h_eq := integral_mul_featureScore_of_bdd K hh (measurable_const.indicator hs)
    (abs_indicator_one_le s)
  rw [integral_indicator_one_mul _ hs] at h_eq
  have h_rhs : ∀ x, ∫ y, s.indicator (fun _ ↦ (1 : ℝ)) y ∂K x = (K x).real s :=
    fun x ↦ integral_indicator_one hs
  simpa only [h_rhs] using h_eq

/-- Pointwise quotient formula for the feature score at any atom of positive marginal mass. -/
lemma featureScore_eq_div_of_countable [MeasurableSingletonClass β] (K : Kernel α β)
    [IsMarkovKernel K] {P₀ : Measure α} [IsProbabilityMeasure P₀] {h : α → ℝ}
    (hh : Integrable h P₀) (y : β) (hy : 0 < (kernelMarginal K P₀).real {y}) :
    featureScore K P₀ h y =
      (∫ x, (K x).real {y} * h x ∂P₀) / (kernelMarginal K P₀).real {y} := by
  have h_eq := setIntegral_featureScore_eq K hh (measurableSet_singleton y)
  rw [Measure.restrict_singleton, integral_smul_measure,
    integral_dirac' _ y (measurable_featureScore K P₀ h).stronglyMeasurable,
    smul_eq_mul, ← Measure.real_def] at h_eq
  exact eq_div_of_mul_eq (ne_of_gt hy) (by rw [mul_comm]; exact h_eq)

end KernelMarginalAndScore

section AccessibleFeatureInfoSection

variable {α : Type*} {β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Accessible feature information (AFI) of a Markov kernel $K$ at prior $P_0$ with respect to
observable $h$: the squared $L^2(K \circ P_0)$ norm of the centered feature score. -/
def accessibleFeatureInfo (K : Kernel α β) (P₀ : Measure α) (h : α → ℝ) : ℝ :=
  ∫ y, (featureScore K P₀ (centerFn P₀ h) y) ^ 2 ∂(kernelMarginal K P₀)

/-- Definitional unfolding of `InformationTheory.accessibleFeatureInfo`. -/
lemma accessibleFeatureInfo_def (K : Kernel α β) (P₀ : Measure α) (h : α → ℝ) :
    accessibleFeatureInfo K P₀ h =
      ∫ y, (featureScore K P₀ (centerFn P₀ h) y) ^ 2 ∂(kernelMarginal K P₀) := rfl

/-- Almost-everywhere equal observables under $P_0$ have equal accessible feature information. -/
lemma accessibleFeatureInfo_congr_ae (K : Kernel α β) {P₀ : Measure α}
    {h₁ h₂ : α → ℝ} (hh : h₁ =ᵐ[P₀] h₂) :
    accessibleFeatureInfo K P₀ h₁ = accessibleFeatureInfo K P₀ h₂ := by
  have h_int : ∫ x, h₁ x ∂P₀ = ∫ x, h₂ x ∂P₀ := integral_congr_ae hh
  have h_center : centerFn P₀ h₁ =ᵐ[P₀] centerFn P₀ h₂ :=
    hh.mono fun x hx ↦ by simp only [centerFn_def, hx, h_int]
  simp only [accessibleFeatureInfo_def, featureScore_congr_ae K h_center]

/-- Accessible feature information is always nonnegative. -/
lemma accessibleFeatureInfo_nonneg (K : Kernel α β) (P₀ : Measure α) (h : α → ℝ) :
    0 ≤ accessibleFeatureInfo K P₀ h := integral_nonneg fun _ ↦ sq_nonneg _

/-- Data-processing contraction: accessible feature information is bounded above by the centered
second moment (variance) of $h$ under $P_0$. -/
theorem accessibleFeatureInfo_le_variance (K : Kernel α β) [IsMarkovKernel K]
    {P₀ : Measure α} [IsProbabilityMeasure P₀] {h : α → ℝ} (hh : MemLp h 2 P₀) :
    accessibleFeatureInfo K P₀ h ≤ ∫ x, (centerFn P₀ h x) ^ 2 ∂P₀ :=
  (memLp_featureScore K (memLp_centerFn hh)).2

/-- Accessible feature information is bounded above by `ProbabilityTheory.variance h P₀`. -/
theorem accessibleFeatureInfo_le_prob_variance (K : Kernel α β) [IsMarkovKernel K]
    {P₀ : Measure α} [IsProbabilityMeasure P₀] {h : α → ℝ} (hh : MemLp h 2 P₀) :
    accessibleFeatureInfo K P₀ h ≤ variance h P₀ := by
  have h_var : variance h P₀ = ∫ x, (centerFn P₀ h x) ^ 2 ∂P₀ := by
    rw [variance_eq_integral hh.aestronglyMeasurable.aemeasurable]; rfl
  rw [h_var]; exact accessibleFeatureInfo_le_variance K hh

/-- Countable-outcome representation of accessible feature information as a sum over atoms of
positive marginal probability. -/
theorem accessibleFeatureInfo_eq_tsum [Countable β] [MeasurableSingletonClass β]
    (K : Kernel α β) [IsMarkovKernel K] {P₀ : Measure α} [IsProbabilityMeasure P₀]
    {h : α → ℝ} (hh : MemLp h 2 P₀) :
    accessibleFeatureInfo K P₀ h =
      ∑' y : β, if (kernelMarginal K P₀).real {y} = 0 then 0
        else (∫ x, (K x).real {y} * centerFn P₀ h x ∂P₀) ^ 2 /
          (kernelMarginal K P₀).real {y} := by
  let Q₀ := kernelMarginal K P₀
  let R := featureScore K P₀ (centerFn P₀ h)
  have hR_sq : Integrable (fun y ↦ R y ^ 2) Q₀ :=
    (memLp_featureScore K (memLp_centerFn hh)).1.integrable_sq
  have hc_int : Integrable (centerFn P₀ h) P₀ := (memLp_centerFn hh).integrable one_le_two
  rw [accessibleFeatureInfo_def]; change ∫ y, R y ^ 2 ∂Q₀ = _; rw [integral_countable hR_sq]
  refine tsum_congr fun y ↦ ?_
  rw [smul_eq_mul]; split_ifs with hy
  · have hy' : Q₀.real {y} = 0 := hy; simp [hy']
  · have hy_pos : 0 < Q₀.real {y} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hy)
    have h_pt := featureScore_eq_div_of_countable K hc_int y hy_pos
    dsimp only [Q₀, R] at hy_pos h_pt ⊢; rw [h_pt]; field_simp [ne_of_gt hy_pos]

/-- Attainment of the variational supremum for accessible feature information by a unit-$L^2$
post-processing function (zero when AFI vanishes, normalized feature score otherwise). -/
theorem accessibleFeatureInfo_achieved (K : Kernel α β) [IsMarkovKernel K]
    {P₀ : Measure α} [IsProbabilityMeasure P₀] {h : α → ℝ} (hh : MemLp h 2 P₀) :
    ∃ g : β → ℝ, MemLp g 2 (kernelMarginal K P₀) ∧
      (∫ y, g y ^ 2 ∂(kernelMarginal K P₀) ≤ 1) ∧
      (∫ x, (∫ y, g y ∂K x) * centerFn P₀ h x ∂P₀) ^ 2 = accessibleFeatureInfo K P₀ h := by
  let Q₀ := kernelMarginal K P₀
  let R := featureScore K P₀ (centerFn P₀ h)
  let A := accessibleFeatureInfo K P₀ h
  have hR_lp : MemLp R 2 Q₀ := (memLp_featureScore K (memLp_centerFn hh)).1
  have hA_eq : A = ∫ y, R y ^ 2 ∂Q₀ := rfl
  by_cases hA : A = 0
  · refine ⟨fun _ ↦ 0, memLp_const (0 : ℝ), by simp, ?_⟩
    simp only [integral_zero, zero_mul, zero_pow two_ne_zero]; exact hA.symm
  · have hA_pos : 0 < A := lt_of_le_of_ne (accessibleFeatureInfo_nonneg K P₀ h) (Ne.symm hA)
    let c : ℝ := (Real.sqrt A)⁻¹
    let g : β → ℝ := fun y ↦ c * R y
    have hg_lp : MemLp g 2 Q₀ := hR_lp.const_mul c
    have hc2 : c ^ 2 * A = 1 := by
      dsimp [c]; rw [inv_pow, Real.sq_sqrt hA_pos.le, inv_mul_cancel₀ hA_pos.ne']
    have hg_sq : ∫ y, g y ^ 2 ∂Q₀ ≤ 1 := by
      have h_eq : (fun y ↦ g y ^ 2) = fun y ↦ c ^ 2 * R y ^ 2 := by ext y; dsimp [g]; ring
      rw [h_eq, integral_const_mul, ← hA_eq, hc2]
    refine ⟨g, hg_lp, hg_sq, ?_⟩
    rw [← integral_mul_featureScore K (memLp_centerFn hh) hg_lp]
    have h_prod : (fun y ↦ g y * R y) = fun y ↦ c * R y ^ 2 := by ext y; dsimp [g]; ring
    change (∫ y, g y * R y ∂Q₀) ^ 2 = A
    rw [h_prod, integral_const_mul, ← hA_eq, mul_pow, sq A, ← mul_assoc, hc2, one_mul]

/-- Variational characterization of accessible feature information as the supremum of squared
correlations over all $L^2(K \circ P_0)$ post-processings with second moment at most $1$. -/
theorem accessibleFeatureInfo_eq_sSup (K : Kernel α β) [IsMarkovKernel K]
    {P₀ : Measure α} [IsProbabilityMeasure P₀] {h : α → ℝ} (hh : MemLp h 2 P₀) :
    accessibleFeatureInfo K P₀ h =
      sSup {r : ℝ | ∃ g : β → ℝ, MemLp g 2 (kernelMarginal K P₀) ∧
        (∫ y, g y ^ 2 ∂(kernelMarginal K P₀) ≤ 1) ∧
        r = (∫ x, (∫ y, g y ∂K x) * centerFn P₀ h x ∂P₀) ^ 2} := by
  let Q₀ := kernelMarginal K P₀
  let R := featureScore K P₀ (centerFn P₀ h)
  let S : Set ℝ := {r : ℝ | ∃ g : β → ℝ, MemLp g 2 Q₀ ∧
    (∫ y, g y ^ 2 ∂Q₀ ≤ 1) ∧ r = (∫ x, (∫ y, g y ∂K x) * centerFn P₀ h x ∂P₀) ^ 2}
  have hR_lp : MemLp R 2 Q₀ := (memLp_featureScore K (memLp_centerFn hh)).1
  have h_le : ∀ r ∈ S, r ≤ accessibleFeatureInfo K P₀ h := by
    rintro r ⟨g, hg_lp, hg_sq, rfl⟩
    rw [← integral_mul_featureScore K (memLp_centerFn hh) hg_lp,
      integral_mul_eq_inner_toLp hg_lp hR_lp, ← sq_abs ⟪hg_lp.toLp g, hR_lp.toLp R⟫_ℝ]
    calc
      |⟪hg_lp.toLp g, hR_lp.toLp R⟫_ℝ| ^ 2 ≤ (‖hg_lp.toLp g‖ * ‖hR_lp.toLp R‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ = ‖hg_lp.toLp g‖ ^ 2 * ‖hR_lp.toLp R‖ ^ 2 := mul_pow _ _ 2
      _ = (∫ y, g y ^ 2 ∂Q₀) * accessibleFeatureInfo K P₀ h := by
        rw [norm_toLp_sq_eq_integral hg_lp, norm_toLp_sq_eq_integral hR_lp]; rfl
      _ ≤ 1 * accessibleFeatureInfo K P₀ h :=
        mul_le_mul_of_nonneg_right hg_sq (accessibleFeatureInfo_nonneg K P₀ h)
      _ = accessibleFeatureInfo K P₀ h := one_mul _
  obtain ⟨g, hg_lp, hg_sq, hg_eq⟩ := accessibleFeatureInfo_achieved K hh
  have h_mem : accessibleFeatureInfo K P₀ h ∈ S := ⟨g, hg_lp, hg_sq, hg_eq.symm⟩
  exact le_antisymm (le_csSup ⟨accessibleFeatureInfo K P₀ h, h_le⟩ h_mem) (csSup_le ⟨_, h_mem⟩ h_le)

end AccessibleFeatureInfoSection

section DictionaryAndSparseResponse

variable {α : Type*} {β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private lemma memLp_integral_kernel_of_memLp (K : Kernel α β) [IsMarkovKernel K]
    {P₀ : Measure α} {g : β → ℝ} (hg : MemLp g 2 (kernelMarginal K P₀)) :
    MemLp (fun x ↦ ∫ y, g y ∂K x) 2 P₀ := by
  let g₀ : β → ℝ := hg.aestronglyMeasurable.mk g
  have hg_ae : g =ᵐ[kernelMarginal K P₀] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  have h_ae : (fun x ↦ ∫ y, g₀ y ∂K x) =ᵐ[P₀] fun x ↦ ∫ y, g y ∂K x :=
    (Measure.ae_ae_of_ae_comp hg_ae).mono fun x hx ↦
      integral_congr_ae (hx.mono fun _ hy ↦ hy.symm)
  exact (memLp_integral_kernel K hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    (hg.ae_eq hg_ae)).ae_eq h_ae

private lemma integral_sq_integral_kernel_le (K : Kernel α β) [IsMarkovKernel K]
    {P₀ : Measure α} {g : β → ℝ} (hg : MemLp g 2 (kernelMarginal K P₀)) :
    ∫ x, (∫ y, g y ∂K x) ^ 2 ∂P₀ ≤ ∫ y, g y ^ 2 ∂(kernelMarginal K P₀) := by
  let Q₀ := kernelMarginal K P₀
  let g₀ : β → ℝ := hg.aestronglyMeasurable.mk g
  have hg₀_meas : Measurable g₀ := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_ae : g =ᵐ[Q₀] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  have hg₀_lp : MemLp g₀ 2 Q₀ := hg.ae_eq hg_ae
  have hKg_ae : (fun x ↦ (∫ y, g y ∂K x) ^ 2) =ᵐ[P₀] fun x ↦ (∫ y, g₀ y ∂K x) ^ 2 :=
    (Measure.ae_ae_of_ae_comp hg_ae).mono fun x hx ↦ by dsimp only; rw [integral_congr_ae hx]
  have hg_sq_ae : (fun y ↦ g y ^ 2) =ᵐ[Q₀] fun y ↦ g₀ y ^ 2 :=
    hg_ae.mono fun y hy ↦ by dsimp only; rw [hy]
  have hg₀_ae_lp : ∀ᵐ x ∂P₀, MemLp g₀ 2 (K x) :=
    ((Measure.memLp_two_bind_iff K.measurable hg₀_lp.aestronglyMeasurable).mp hg₀_lp).1
  rw [integral_congr_ae hKg_ae, integral_congr_ae hg_sq_ae]
  calc
    ∫ x, (∫ y, g₀ y ∂K x) ^ 2 ∂P₀ ≤ ∫ x, (∫ y, g₀ y ^ 2 ∂K x) ∂P₀ := by
      refine integral_mono_ae (memLp_integral_kernel K hg₀_meas hg₀_lp).integrable_sq
        (Measure.integrable_integral_bind K.measurable hg₀_lp.integrable_sq) ?_
      filter_upwards [hg₀_ae_lp] with x hx
      have hv := variance_nonneg g₀ (K x); rw [variance_eq_sub hx] at hv; exact sub_nonneg.mp hv
    _ = ∫ y, g₀ y ^ 2 ∂Q₀ := by
      dsimp only [Q₀]; rw [kernelMarginal_def]
      exact (Measure.integral_bind K.aemeasurable hg₀_lp.integrable_sq).symm

/-- Centered $L^2(P_0)$ embedding of a real-valued function (defaulting to $0$ outside
$L^2(P_0)$). -/
def centerL2 (P₀ : Measure α) [IsFiniteMeasure P₀] (f : α → ℝ) : Lp ℝ 2 P₀ := by
  classical
  exact if hf : MemLp f 2 P₀ then (memLp_centerFn hf).toLp (centerFn P₀ f) else 0

/-- On $L^2(P_0)$ functions, `centerL2 P₀ f` equals the $L^2$ class of `centerFn P₀ f`. -/
lemma centerL2_eq_toLp {P₀ : Measure α} [IsFiniteMeasure P₀] {f : α → ℝ} (hf : MemLp f 2 P₀) :
    centerL2 P₀ f = (memLp_centerFn hf).toLp (centerFn P₀ f) := by
  classical
  dsimp only [centerL2]; split_ifs with h
  · rfl
  · exact False.elim (h hf)

/-- Outside $L^2(P_0)$, `centerL2 P₀ f` defaults to $0$. -/
lemma centerL2_eq_zero {P₀ : Measure α} [IsFiniteMeasure P₀] {f : α → ℝ} (hf : ¬MemLp f 2 P₀) :
    centerL2 P₀ f = 0 := by
  classical
  dsimp only [centerL2]; split_ifs with h
  · exact False.elim (hf h)
  · rfl

private lemma centerL2_centerFn {P₀ : Measure α} [IsProbabilityMeasure P₀] {f : α → ℝ}
    (hf : MemLp f 2 P₀) : centerL2 P₀ (centerFn P₀ f) = centerL2 P₀ f := by
  rw [centerL2_eq_toLp (memLp_centerFn hf), centerL2_eq_toLp hf]
  refine Lp.ext ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_centerFn (memLp_centerFn hf)),
    MemLp.coeFn_toLp (memLp_centerFn hf)] with x h1 h2
  rw [h1, h2, centerFn_eq_self (integral_centerFn (hf.integrable one_le_two))]

/-- Subspace of $L^2(P_0)$ spanned by the centered dictionary elements indexed by $S$. -/
def dictSpan {ι : Type*} (P₀ : Measure α) [IsFiniteMeasure P₀] (D : ι → (α → ℝ))
    (S : Finset ι) : Submodule ℝ (Lp ℝ 2 P₀) :=
  Submodule.span ℝ ((fun i ↦ centerL2 P₀ (D i)) '' (S : Set ι))

/-- Definitional unfolding of `InformationTheory.dictSpan`. -/
lemma dictSpan_def {ι : Type*} (P₀ : Measure α) [IsFiniteMeasure P₀] (D : ι → (α → ℝ))
    (S : Finset ι) :
    dictSpan P₀ D S = Submodule.span ℝ ((fun i ↦ centerL2 P₀ (D i)) '' (S : Set ι)) := rfl

/-- Any finite dictionary subset spans a finite-dimensional subspace of $L^2(P_0)$. -/
instance instFiniteDimensionalDictSpan {ι : Type*} (P₀ : Measure α) [IsFiniteMeasure P₀]
    (D : ι → (α → ℝ)) (S : Finset ι) : FiniteDimensional ℝ (dictSpan P₀ D S) := by
  rw [dictSpan_def]; exact FiniteDimensional.span_of_finite ℝ (S.finite_toSet.image _)

/-- Any finite-dimensional dictionary span admits orthogonal projection in $L^2(P_0)$. -/
instance instHasOrthogonalProjectionDictSpan {ι : Type*} (P₀ : Measure α) [IsFiniteMeasure P₀]
    (D : ι → (α → ℝ)) (S : Finset ι) : (dictSpan P₀ D S).HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ (Lp ℝ 2 P₀) _ _ _ (dictSpan P₀ D S)
    (FiniteDimensional.completeSpace ℝ (dictSpan P₀ D S))

/-- $L$-sparse captured mass of $h$ in dictionary $D$ under $P_0$: the supremum of squared $L^2$
norms of orthogonal projections of `centerL2 P₀ h` onto spans of at most $L$ dictionary elements. -/
def capturedMass {ι : Type*} (P₀ : Measure α) [IsFiniteMeasure P₀] (D : ι → (α → ℝ))
    (L : ℕ) (h : α → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ S : Finset ι, S.card ≤ L ∧
    r = ‖(dictSpan P₀ D S).starProjection (centerL2 P₀ h)‖ ^ 2}

/-- Definitional unfolding of `InformationTheory.capturedMass`. -/
lemma capturedMass_def {ι : Type*} (P₀ : Measure α) [IsFiniteMeasure P₀] (D : ι → (α → ℝ))
    (L : ℕ) (h : α → ℝ) :
    capturedMass P₀ D L h = sSup {r : ℝ | ∃ S : Finset ι, S.card ≤ L ∧
      r = ‖(dictSpan P₀ D S).starProjection (centerL2 P₀ h)‖ ^ 2} := rfl

private lemma capturedMass_set_bddAbove {ι : Type*} (P₀ : Measure α) [IsFiniteMeasure P₀]
    (D : ι → (α → ℝ)) (L : ℕ) (h : α → ℝ) :
    BddAbove {r : ℝ | ∃ S : Finset ι, S.card ≤ L ∧
      r = ‖(dictSpan P₀ D S).starProjection (centerL2 P₀ h)‖ ^ 2} := by
  refine ⟨‖centerL2 P₀ h‖ ^ 2, ?_⟩; rintro r ⟨S, _, rfl⟩
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((dictSpan P₀ D S).norm_starProjection_apply_le (centerL2 P₀ h)) 2

/-- Captured mass is always nonnegative. -/
lemma capturedMass_nonneg {ι : Type*} (P₀ : Measure α) [IsFiniteMeasure P₀]
    (D : ι → (α → ℝ)) (L : ℕ) (h : α → ℝ) : 0 ≤ capturedMass P₀ D L h := by
  rw [capturedMass_def]
  exact le_trans (sq_nonneg ‖(dictSpan P₀ D ∅).starProjection (centerL2 P₀ h)‖)
    (le_csSup (capturedMass_set_bddAbove P₀ D L h) ⟨∅, Nat.zero_le L, rfl⟩)

/-- Captured mass never exceeds the variance $\int (\bar{h})^2\,\mathrm{d}P_0$. -/
lemma capturedMass_le_variance {ι : Type*} (P₀ : Measure α) [IsFiniteMeasure P₀]
    (D : ι → (α → ℝ)) (L : ℕ) {h : α → ℝ} (hh : MemLp h 2 P₀) :
    capturedMass P₀ D L h ≤ ∫ x, (centerFn P₀ h x) ^ 2 ∂P₀ := by
  rw [← norm_toLp_sq_eq_integral (memLp_centerFn hh), ← centerL2_eq_toLp hh, capturedMass_def]
  refine csSup_le ⟨_, ⟨∅, Nat.zero_le L, rfl⟩⟩ ?_; rintro r ⟨S, _, rfl⟩
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((dictSpan P₀ D S).norm_starProjection_apply_le (centerL2 P₀ h)) 2

/-- A Markov kernel $K$ is $L$-sparse in dictionary $D$ under $P_0$ if there exists a subset
$S$ of size at most $L$ whose centered span contains every centered kernel conditional
expectation $x \mapsto \int g(y)\,K(\mathrm{d}y \mid x)$ for $g \in L^2(K \circ P_0)$. -/
def IsSparseInDictionary {ι : Type*} (K : Kernel α β) (P₀ : Measure α)
    [IsFiniteMeasure P₀] (D : ι → (α → ℝ)) (L : ℕ) : Prop :=
  ∃ S : Finset ι, S.card ≤ L ∧
    ∀ g : β → ℝ, MemLp g 2 (kernelMarginal K P₀) →
      centerL2 P₀ (fun x ↦ ∫ y, g y ∂K x) ∈ dictSpan P₀ D S

/-- Definitional characterization of `InformationTheory.IsSparseInDictionary`. -/
lemma isSparseInDictionary_def {ι : Type*} (K : Kernel α β) (P₀ : Measure α)
    [IsFiniteMeasure P₀] (D : ι → (α → ℝ)) (L : ℕ) :
    IsSparseInDictionary K P₀ D L ↔
      ∃ S : Finset ι, S.card ≤ L ∧
        ∀ g : β → ℝ, MemLp g 2 (kernelMarginal K P₀) →
          centerL2 P₀ (fun x ↦ ∫ y, g y ∂K x) ∈ dictSpan P₀ D S := Iff.rfl

/-- Countable-outcome dictionary sparsity: every centered singleton response function
$x \mapsto K(x)(\{y\})$ lies in the span of a fixed subset $S$ of size at most $L$. -/
def IsCountableSparseInDictionary {ι : Type*} (K : Kernel α β) (P₀ : Measure α)
    [IsFiniteMeasure P₀] (D : ι → (α → ℝ)) (L : ℕ) : Prop :=
  ∃ S : Finset ι, S.card ≤ L ∧
    ∀ y : β, centerL2 P₀ (fun x ↦ (K x).real {y}) ∈ dictSpan P₀ D S

/-- Definitional characterization of `InformationTheory.IsCountableSparseInDictionary`. -/
lemma isCountableSparseInDictionary_def {ι : Type*} (K : Kernel α β) (P₀ : Measure α)
    [IsFiniteMeasure P₀] (D : ι → (α → ℝ)) (L : ℕ) :
    IsCountableSparseInDictionary K P₀ D L ↔
      ∃ S : Finset ι, S.card ≤ L ∧
        ∀ y : β, centerL2 P₀ (fun x ↦ (K x).real {y}) ∈ dictSpan P₀ D S := Iff.rfl

/-- General kernel $L$-sparsity implies countable-outcome $L$-sparsity when singletons are
measurable. -/
lemma IsSparseInDictionary.toCountable {ι : Type*} [MeasurableSingletonClass β]
    {K : Kernel α β} [IsMarkovKernel K] {P₀ : Measure α} [IsProbabilityMeasure P₀]
    {D : ι → (α → ℝ)} {L : ℕ} (h : IsSparseInDictionary K P₀ D L) :
    IsCountableSparseInDictionary K P₀ D L := by
  rcases h with ⟨S, hS_card, hS_mem⟩
  refine ⟨S, hS_card, fun y ↦ ?_⟩
  let g : β → ℝ := Set.indicator {y} (fun _ ↦ 1)
  have hg_lp : MemLp g 2 (kernelMarginal K P₀) :=
    MemLp.of_bound (measurable_const.indicator (measurableSet_singleton y)).aestronglyMeasurable
      1 (ae_of_all _ fun z ↦ by change |g z| ≤ 1; exact abs_indicator_one_le {y} z)
  have h_eq : (fun x ↦ ∫ z, g z ∂K x) = fun x ↦ (K x).real {y} := by
    ext x; exact integral_indicator_one (measurableSet_singleton y)
  simpa only [h_eq] using hS_mem g hg_lp

private lemma integral_centerL2_eq_zero {P₀ : Measure α} [IsProbabilityMeasure P₀]
    (f : α → ℝ) : ∫ x, (centerL2 P₀ f : α → ℝ) x ∂P₀ = 0 := by
  by_cases hf : MemLp f 2 P₀
  · rw [centerL2_eq_toLp hf, integral_congr_ae (MemLp.coeFn_toLp (memLp_centerFn hf))]
    exact integral_centerFn (hf.integrable one_le_two)
  · rw [centerL2_eq_zero hf, integral_congr_ae (Lp.coeFn_zero ℝ 2 P₀)]; exact integral_zero α ℝ

private lemma integral_mem_dictSpan_eq_zero {ι : Type*} {P₀ : Measure α}
    [IsProbabilityMeasure P₀] {D : ι → (α → ℝ)} {S : Finset ι} {u : Lp ℝ 2 P₀}
    (hu : u ∈ dictSpan P₀ D S) : ∫ x, (u : α → ℝ) x ∂P₀ = 0 := by
  rw [dictSpan_def] at hu
  induction hu using Submodule.span_induction with
  | mem v hv => rcases hv with ⟨i, _, rfl⟩; exact integral_centerL2_eq_zero (D i)
  | zero => rw [integral_congr_ae (Lp.coeFn_zero ℝ 2 P₀)]; exact integral_zero α ℝ
  | add x y _ _ hx hy =>
    have h_ae : (fun a ↦ ((x + y : Lp ℝ 2 P₀) : α → ℝ) a) =ᵐ[P₀]
        fun a ↦ (x : α → ℝ) a + (y : α → ℝ) a := Lp.coeFn_add x y
    rw [integral_congr_ae h_ae, integral_add ((Lp.memLp x).integrable one_le_two)
      ((Lp.memLp y).integrable one_le_two), hx, hy, add_zero]
  | smul c x _ hx =>
    have h_ae : (fun a ↦ ((c • x : Lp ℝ 2 P₀) : α → ℝ) a) =ᵐ[P₀]
        fun a ↦ c * (x : α → ℝ) a := Lp.coeFn_smul c x
    rw [integral_congr_ae h_ae, integral_const_mul, hx, mul_zero]

private lemma integral_mul_eq_inner_centerL2 {P₀ : Measure α} [IsProbabilityMeasure P₀]
    {f g : α → ℝ} (hf : MemLp f 2 P₀) (hg : MemLp g 2 P₀)
    (hg_mean : ∫ x, g x ∂P₀ = 0) :
    ∫ x, f x * g x ∂P₀ = ⟪centerL2 P₀ f, centerL2 P₀ g⟫_ℝ := by
  rw [centerL2_eq_toLp hf, centerL2_eq_toLp hg,
    ← integral_mul_eq_inner_toLp (memLp_centerFn hf) (memLp_centerFn hg)]
  have h_sub : (fun x ↦ centerFn P₀ f x * centerFn P₀ g x) =
      fun x ↦ (f * g) x - (∫ z, f z ∂P₀) * g x := by
    rw [centerFn_eq_self hg_mean]; ext x; simp only [centerFn_def, Pi.mul_apply]; ring
  rw [h_sub, integral_sub (hf.integrable_mul hg) ((hg.integrable one_le_two).const_mul _),
    integral_const_mul, hg_mean, mul_zero, sub_zero]
  rfl

/-- Accessible feature information of any $L$-sparse kernel in dictionary $D$ is bounded above by
the captured mass `capturedMass P₀ D L h`. -/
theorem accessibleFeatureInfo_le_capturedMass {ι : Type*} (K : Kernel α β) [IsMarkovKernel K]
    {P₀ : Measure α} [IsProbabilityMeasure P₀] (D : ι → (α → ℝ)) (L : ℕ)
    (hsp : IsSparseInDictionary K P₀ D L) {h : α → ℝ} (hh : MemLp h 2 P₀) :
    accessibleFeatureInfo K P₀ h ≤ capturedMass P₀ D L h := by
  rcases hsp with ⟨S, hS_card, hS_mem⟩
  obtain ⟨g, hg_lp, hg_sq, hg_eq⟩ := accessibleFeatureInfo_achieved K hh
  let Kg : α → ℝ := fun x ↦ ∫ y, g y ∂K x
  have hKg_lp : MemLp Kg 2 P₀ := memLp_integral_kernel_of_memLp K hg_lp
  have h_pair : ∫ x, Kg x * centerFn P₀ h x ∂P₀ =
      ⟪centerL2 P₀ Kg, (dictSpan P₀ D S).starProjection (centerL2 P₀ h)⟫_ℝ := by
    rw [integral_mul_eq_inner_centerL2 hKg_lp (memLp_centerFn hh)
      (integral_centerFn (hh.integrable one_le_two)), centerL2_centerFn hh]
    have h_ortho : ⟪centerL2 P₀ Kg,
        centerL2 P₀ h - (dictSpan P₀ D S).starProjection (centerL2 P₀ h)⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (dictSpan P₀ D S).starProjection_inner_eq_zero _ _ (hS_mem g hg_lp)
    rw [inner_sub_right] at h_ortho; exact sub_eq_zero.mp h_ortho
  have hKg_norm : ‖centerL2 P₀ Kg‖ ^ 2 ≤ 1 := by
    rw [centerL2_eq_toLp hKg_lp, norm_toLp_sq_eq_integral (memLp_centerFn hKg_lp)]
    have h_var : ∫ x, (centerFn P₀ Kg x) ^ 2 ∂P₀ = variance Kg P₀ := by
      rw [variance_eq_integral hKg_lp.aestronglyMeasurable.aemeasurable]; rfl
    rw [h_var]
    exact (variance_le_expectation_sq hKg_lp.aestronglyMeasurable).trans
      ((integral_sq_integral_kernel_le K hg_lp).trans hg_sq)
  have h_cs : accessibleFeatureInfo K P₀ h ≤
      ‖(dictSpan P₀ D S).starProjection (centerL2 P₀ h)‖ ^ 2 := by
    rw [← hg_eq]; change (∫ x, Kg x * centerFn P₀ h x ∂P₀) ^ 2 ≤ _
    rw [h_pair, ← sq_abs ⟪centerL2 P₀ Kg, (dictSpan P₀ D S).starProjection (centerL2 P₀ h)⟫_ℝ]
    have h1 := pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm (centerL2 P₀ Kg)
        ((dictSpan P₀ D S).starProjection (centerL2 P₀ h))) 2
    rw [mul_pow] at h1
    exact h1.trans <| (mul_le_mul_of_nonneg_right hKg_norm (sq_nonneg _)).trans_eq (one_mul _)
  exact h_cs.trans (le_csSup (capturedMass_set_bddAbove P₀ D L h) ⟨S, hS_card, rfl⟩)

/-- Countable-outcome analogue of `accessibleFeatureInfo_le_capturedMass`: if every singleton
response lies in the $L$-sparse dictionary span, then AFI is bounded by `capturedMass`. -/
theorem accessibleFeatureInfo_le_capturedMass_of_countable {ι : Type*} [Countable β]
    [MeasurableSingletonClass β] (K : Kernel α β) [IsMarkovKernel K] {P₀ : Measure α}
    [IsProbabilityMeasure P₀] (D : ι → (α → ℝ)) (L : ℕ)
    (hsp : IsCountableSparseInDictionary K P₀ D L) {h : α → ℝ} (hh : MemLp h 2 P₀) :
    accessibleFeatureInfo K P₀ h ≤ capturedMass P₀ D L h := by
  rcases hsp with ⟨S, hS_card, hS_mem⟩
  let u_proj : Lp ℝ 2 P₀ := (dictSpan P₀ D S).starProjection (centerL2 P₀ h)
  let h_proj : α → ℝ := (u_proj : α → ℝ)
  have hh_proj_lp : MemLp h_proj 2 P₀ := Lp.memLp u_proj
  have h_center_eq : centerFn P₀ h_proj = h_proj :=
    centerFn_eq_self (integral_mem_dictSpan_eq_zero (Submodule.starProjection_apply_mem _ _))
  have hu_eq_center : u_proj = centerL2 P₀ h_proj := by
    rw [centerL2_eq_toLp hh_proj_lp]
    exact Lp.ext ((MemLp.coeFn_toLp (memLp_centerFn hh_proj_lp)).mono fun x hx ↦
      (hx.trans (by rw [h_center_eq])).symm)
  have h_coeff_eq : ∀ y : β,
      ∫ x, (K x).real {y} * centerFn P₀ h x ∂P₀ =
        ∫ x, (K x).real {y} * centerFn P₀ h_proj x ∂P₀ := fun y ↦ by
    let fy : α → ℝ := fun x ↦ (K x).real {y}
    have hfy_lp : MemLp fy 2 P₀ := MemLp.of_bound
      (Kernel.measurable_coe K (measurableSet_singleton y)).ennreal_toReal.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by
        change |(K x).real {y}| ≤ 1
        rw [abs_of_nonneg measureReal_nonneg]; exact kernel_real_le_one K {y} x)
    rw [integral_mul_eq_inner_centerL2 hfy_lp (memLp_centerFn hh)
        (integral_centerFn (hh.integrable one_le_two)),
      integral_mul_eq_inner_centerL2 hfy_lp (memLp_centerFn hh_proj_lp)
        (integral_centerFn (hh_proj_lp.integrable one_le_two)),
      centerL2_centerFn hh, centerL2_centerFn hh_proj_lp, ← hu_eq_center]
    have h_ortho : ⟪centerL2 P₀ fy, centerL2 P₀ h - u_proj⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (dictSpan P₀ D S).starProjection_inner_eq_zero _ _ (hS_mem y)
    rw [inner_sub_right] at h_ortho; exact sub_eq_zero.mp h_ortho
  have h_afi_eq : accessibleFeatureInfo K P₀ h = accessibleFeatureInfo K P₀ h_proj := by
    rw [accessibleFeatureInfo_eq_tsum K hh, accessibleFeatureInfo_eq_tsum K hh_proj_lp]
    exact tsum_congr fun y ↦ by rw [h_coeff_eq y]
  have h_norm : ∫ x, h_proj x ^ 2 ∂P₀ = ‖u_proj‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq u_proj]; simp only [h_proj, Real.norm_eq_abs, sq_abs]
  exact h_afi_eq.trans_le <| (accessibleFeatureInfo_le_variance K hh_proj_lp).trans <|
    (by rw [h_center_eq, h_norm] : ∫ x, (centerFn P₀ h_proj x) ^ 2 ∂P₀ = ‖u_proj‖ ^ 2).trans_le
      (le_csSup (capturedMass_set_bddAbove P₀ D L h) ⟨S, hS_card, rfl⟩)

/-- Explicit evaluation of `capturedMass` for a finite linear combination in an orthonormal
dictionary: the supremum over $L$-subsets reduces to subsets $S \subseteq S_h$ of size at most
$L$, summing squared expansion coefficients. -/
theorem capturedMass_eq_sSup_of_orthonormal {ι : Type*} {P₀ : Measure α} [IsFiniteMeasure P₀]
    {D : ι → (α → ℝ)} (hD : Orthonormal ℝ (fun i ↦ centerL2 P₀ (D i)))
    {h : α → ℝ} {S_h : Finset ι} {c : ι → ℝ}
    (hc : centerL2 P₀ h = ∑ i ∈ S_h, c i • centerL2 P₀ (D i)) (L : ℕ) :
    capturedMass P₀ D L h =
      sSup {r : ℝ | ∃ S : Finset ι, S ⊆ S_h ∧ S.card ≤ L ∧ r = ∑ i ∈ S, c i ^ 2} := by
  classical
  let v : ι → Lp ℝ 2 P₀ := fun i ↦ centerL2 P₀ (D i)
  have h_proj : ∀ S : Finset ι,
      ‖(dictSpan P₀ D S).starProjection (centerL2 P₀ h)‖ ^ 2 = ∑ i ∈ S ∩ S_h, c i ^ 2 := by
    intro S
    let w : Lp ℝ 2 P₀ := ∑ i ∈ S ∩ S_h, c i • v i
    have hw_mem : w ∈ dictSpan P₀ D S := by
      rw [dictSpan_def]
      exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, (Finset.inter_subset_left hi : i ∈ S), rfl⟩)
    have hw_ortho : ∀ u ∈ dictSpan P₀ D S, ⟪centerL2 P₀ h - w, u⟫_ℝ = 0 := by
      intro u hu; rw [dictSpan_def] at hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨j, hj, rfl⟩; have hj' : j ∈ S := by simpa using hj
        have h_diff : centerL2 P₀ h - w = ∑ i ∈ S_h \ S, c i • v i := by
          rw [hc, ← Finset.sdiff_inter_self_right S_h S]
          exact (Finset.sum_sdiff_eq_sub Finset.inter_subset_right).symm
        rw [h_diff, sum_inner]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [real_inner_smul_left,
          hD.inner_eq_zero (fun (h_eq : i = j) ↦ (Finset.mem_sdiff.mp hi).2 (h_eq ▸ hj')),
          mul_zero]
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
      | smul a x _ hx => rw [real_inner_smul_right, hx, mul_zero]
    rw [(dictSpan P₀ D S).eq_starProjection_of_mem_of_inner_eq_zero hw_mem hw_ortho,
      ← real_inner_self_eq_norm_sq]
    dsimp only [w]; rw [hD.inner_sum c c (S ∩ S_h)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [conj_trivial, sq]
  rw [capturedMass_def]
  have h_set_eq :
      {r : ℝ | ∃ S : Finset ι, S.card ≤ L ∧
        r = ‖(dictSpan P₀ D S).starProjection (centerL2 P₀ h)‖ ^ 2} =
      {r : ℝ | ∃ S : Finset ι, S ⊆ S_h ∧ S.card ≤ L ∧ r = ∑ i ∈ S, c i ^ 2} := by
    ext r; constructor
    · rintro ⟨S, hS_card, rfl⟩
      exact ⟨S ∩ S_h, Finset.inter_subset_right,
        (Finset.card_le_card Finset.inter_subset_left).trans hS_card, h_proj S⟩
    · rintro ⟨S, hS_sub, hS_card, rfl⟩
      exact ⟨S, hS_card, by rw [h_proj S, Finset.inter_eq_left.mpr hS_sub]⟩
  rw [h_set_eq]

/-- Flat-spectrum upper bound on captured mass: if every coefficient in an orthonormal expansion
satisfies $c_i^2 \le B$ with $0 \le B$, then `capturedMass P₀ D L h ≤ L * B`. -/
theorem capturedMass_le_mul_of_orthonormal {ι : Type*} {P₀ : Measure α} [IsFiniteMeasure P₀]
    {D : ι → (α → ℝ)} (hD : Orthonormal ℝ (fun i ↦ centerL2 P₀ (D i)))
    {h : α → ℝ} {S_h : Finset ι} {c : ι → ℝ}
    (hc : centerL2 P₀ h = ∑ i ∈ S_h, c i • centerL2 P₀ (D i))
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ i ∈ S_h, c i ^ 2 ≤ B) (L : ℕ) :
    capturedMass P₀ D L h ≤ (L : ℝ) * B := by
  rw [capturedMass_eq_sSup_of_orthonormal hD hc L]
  refine csSup_le ⟨0, ⟨∅, Finset.empty_subset _, Nat.zero_le L, by simp⟩⟩ ?_
  rintro r ⟨S, hS_sub, hS_card, rfl⟩
  exact (Finset.sum_le_sum fun i hi ↦ hB i (hS_sub hi)).trans <| by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS_card) hB0

end DictionaryAndSparseResponse

section OneShotPerturbation

variable {α : Type*} {β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- One-shot tilted measure $(1 + \eta h)\,P_0$ formed via `Measure.withDensity`. -/
def perturbMeasure (P₀ : Measure α) (h : α → ℝ) (η : ℝ) : Measure α :=
  P₀.withDensity (fun x ↦ ENNReal.ofReal (1 + η * h x))

/-- Definitional unfolding of `InformationTheory.perturbMeasure`. -/
lemma perturbMeasure_def (P₀ : Measure α) (h : α → ℝ) (η : ℝ) :
    perturbMeasure P₀ h η = P₀.withDensity (fun x ↦ ENNReal.ofReal (1 + η * h x)) := rfl

/-- Evaluation of `perturbMeasure` on a measurable set. -/
@[simp]
theorem perturbMeasure_apply (P₀ : Measure α) (h : α → ℝ) (η : ℝ) {s : Set α}
    (hs : MeasurableSet s) :
    perturbMeasure P₀ h η s = ∫⁻ x in s, ENNReal.ofReal (1 + η * h x) ∂P₀ :=
  withDensity_apply (fun x ↦ ENNReal.ofReal (1 + η * h x)) hs

/-- When $h \in L^1(P_0)$ has mean zero and $1 + \eta h \ge 0$ $P_0$-almost everywhere,
`perturbMeasure P₀ h η` is a probability measure. -/
theorem isProbabilityMeasure_perturbMeasure {P₀ : Measure α} [IsProbabilityMeasure P₀]
    {h : α → ℝ} (hh_int : Integrable h P₀) (hh_mean : ∫ x, h x ∂P₀ = 0) {η : ℝ}
    (h_nonneg : ∀ᵐ x ∂P₀, 0 ≤ 1 + η * h x) :
    IsProbabilityMeasure (perturbMeasure P₀ h η) := by
  refine ⟨?_⟩
  rw [perturbMeasure_apply _ _ _ MeasurableSet.univ, setLIntegral_univ]
  have hf_int : Integrable (fun x ↦ 1 + η * h x) P₀ := (integrable_const 1).add (hh_int.const_mul η)
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int h_nonneg,
    integral_add (integrable_const 1) (hh_int.const_mul η), integral_const, probReal_univ,
    smul_eq_mul, mul_one, integral_const_mul, hh_mean, mul_zero, add_zero, ENNReal.ofReal_one]

/-- Elementary quadratic upper bound $\mathrm{klFun}(1 + u) \le u^2$ for all $u \ge -1$. -/
lemma klFun_one_add_le_sq {u : ℝ} (hu : -(1 : ℝ) ≤ u) : klFun (1 + u) ≤ u ^ 2 := by
  rcases eq_or_lt_of_le hu with rfl | hu_gt
  · norm_num [klFun_zero]
  · have hpos : 0 < 1 + u := by linarith
    rw [klFun_apply]
    have hlog : Real.log (1 + u) ≤ u := by
      simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos hpos
    have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
    linarith

private lemma setIntegral_one_add_mul_featureScore (K : Kernel α β) [IsMarkovKernel K]
    {P₀ : Measure α} [IsProbabilityMeasure P₀] {h : α → ℝ} (hh : Integrable h P₀) (η : ℝ)
    {s : Set β} (hs : MeasurableSet s) :
    ∫ y in s, (1 + η * featureScore K P₀ h y) ∂(kernelMarginal K P₀) =
      ∫ x, (K x).real s * (1 + η * h x) ∂P₀ := by
  rw [integral_add (integrable_const 1).integrableOn
      ((integrable_featureScore K hh).const_mul η).integrableOn,
    setIntegral_const, smul_eq_mul, mul_one, integral_const_mul,
    real_kernelMarginal_eq_integral K hs, setIntegral_featureScore_eq K hh hs,
    ← integral_const_mul, ← integral_add (integrable_kernel_real K hs)
      ((integrable_kernel_real_mul K hs hh).const_mul η)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

private lemma ae_nonneg_one_add_mul_featureScore (K : Kernel α β) [IsMarkovKernel K]
    {P₀ : Measure α} [IsProbabilityMeasure P₀] {h : α → ℝ} (hh : Integrable h P₀)
    {η : ℝ} (h_nonneg : ∀ᵐ x ∂P₀, 0 ≤ 1 + η * h x) :
    ∀ᵐ y ∂(kernelMarginal K P₀), 0 ≤ 1 + η * featureScore K P₀ h y := by
  have h_int : Integrable (fun y ↦ 1 + η * featureScore K P₀ h y) (kernelMarginal K P₀) :=
    (integrable_const 1).add ((integrable_featureScore K hh).const_mul η)
  refine ae_nonneg_of_forall_setIntegral_nonneg h_int fun s hs _ ↦ ?_
  rw [setIntegral_one_add_mul_featureScore K hh η hs]
  exact integral_nonneg_of_ae (h_nonneg.mono fun _ hx ↦ mul_nonneg measureReal_nonneg hx)

/-- Pushing a tilted prior `(1 + η h) P₀` through a Markov kernel `K` yields the tilted
marginal `(1 + η * featureScore K P₀ h) (kernelMarginal K P₀)`. -/
theorem kernelMarginal_perturbMeasure_eq_withDensity (K : Kernel α β) [IsMarkovKernel K]
    {P₀ : Measure α} [IsProbabilityMeasure P₀] {h : α → ℝ} (hh : Integrable h P₀)
    {η : ℝ} (h_nonneg : ∀ᵐ x ∂P₀, 0 ≤ 1 + η * h x) :
    kernelMarginal K (perturbMeasure P₀ h η) =
      (kernelMarginal K P₀).withDensity
        (fun y ↦ ENNReal.ofReal (1 + η * featureScore K P₀ h y)) := by
  let Q₀ := kernelMarginal K P₀
  let R := featureScore K P₀ h
  let q : β → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (1 + η * R y)
  have hf_int_real : Integrable (fun x ↦ 1 + η * h x) P₀ :=
    (integrable_const 1).add (hh.const_mul η)
  have hR_nonneg : ∀ᵐ y ∂Q₀, 0 ≤ 1 + η * R y := ae_nonneg_one_add_mul_featureScore K hh h_nonneg
  have hq_int_real : Integrable (fun y ↦ 1 + η * R y) Q₀ :=
    (integrable_const 1).add ((integrable_featureScore K hh).const_mul η)
  have : IsFiniteMeasure (perturbMeasure P₀ h η) := by
    rw [perturbMeasure_def]
    exact isFiniteMeasure_withDensity (by
      rw [← ofReal_integral_eq_lintegral_ofReal hf_int_real h_nonneg]; exact ENNReal.ofReal_ne_top)
  have : IsFiniteMeasure (kernelMarginal K (perturbMeasure P₀ h η)) := inferInstance
  have : IsFiniteMeasure (Q₀.withDensity q) := isFiniteMeasure_withDensity (by
    dsimp only [q]; rw [← ofReal_integral_eq_lintegral_ofReal hq_int_real hR_nonneg]
    exact ENNReal.ofReal_ne_top)
  refine Measure.ext fun s hs ↦ ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ s) (measure_ne_top _ s)]
  change (kernelMarginal K (perturbMeasure P₀ h η)).real s = (Q₀.withDensity q).real s
  have h_lhs_real : (kernelMarginal K (perturbMeasure P₀ h η)).real s =
      ∫ x, (K x).real s * (1 + η * h x) ∂P₀ := by
    rw [real_kernelMarginal_eq_integral K hs, perturbMeasure_def,
      integral_withDensity_eq_integral_toReal_smul₀
        hf_int_real.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (fun x ↦ (K x).real s)]
    exact integral_congr_ae (h_nonneg.mono fun x hx ↦ by
      dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal hx, mul_comm])
  have h_rhs_real : (Q₀.withDensity q).real s = ∫ x, (K x).real s * (1 + η * h x) ∂P₀ := by
    rw [Measure.real_def, withDensity_apply q hs]; dsimp only [q]
    rw [← ofReal_integral_eq_lintegral_ofReal hq_int_real.integrableOn
        (ae_restrict_of_ae hR_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hR_nonneg)),
      setIntegral_one_add_mul_featureScore K hh η hs]
  rw [h_lhs_real, h_rhs_real]

/-- One-shot KL divergence contraction under a mean-zero perturbation:
$D_{\mathrm{KL}}(K \circ P_\eta \,\|\, K \circ P_0) \le \eta^2 \mathsf{A}_K(h; P_0)$. -/
theorem klDiv_kernel_perturb_le (K : Kernel α β) [IsMarkovKernel K]
    {P₀ : Measure α} [IsProbabilityMeasure P₀] {h : α → ℝ} (hh_lp : MemLp h 2 P₀)
    (hh_mean : ∫ x, h x ∂P₀ = 0) {η : ℝ} (h_nonneg : ∀ᵐ x ∂P₀, 0 ≤ 1 + η * h x) :
    klDiv (kernelMarginal K (perturbMeasure P₀ h η)) (kernelMarginal K P₀) ≤
      ENNReal.ofReal (η ^ 2 * accessibleFeatureInfo K P₀ h) := by
  let Q₀ := kernelMarginal K P₀
  let R := featureScore K P₀ h
  have hh_int : Integrable h P₀ := hh_lp.integrable one_le_two
  have : IsProbabilityMeasure (perturbMeasure P₀ h η) :=
    isProbabilityMeasure_perturbMeasure hh_int hh_mean h_nonneg
  have hQ_eq := kernelMarginal_perturbMeasure_eq_withDensity K hh_int h_nonneg
  have h_ac : kernelMarginal K (perturbMeasure P₀ h η) ≪ Q₀ := by
    rw [hQ_eq]; exact withDensity_absolutelyContinuous Q₀ _
  have hR_nonneg : ∀ᵐ y ∂Q₀, 0 ≤ 1 + η * R y := ae_nonneg_one_add_mul_featureScore K hh_int h_nonneg
  have h_rn : (kernelMarginal K (perturbMeasure P₀ h η)).rnDeriv Q₀ =ᵐ[Q₀]
      fun y ↦ ENNReal.ofReal (1 + η * R y) := by
    rw [hQ_eq]
    have h_m : AEMeasurable (fun y ↦ ENNReal.ofReal (1 + η * R y)) Q₀ :=
      ((measurable_const.add
        ((measurable_featureScore K P₀ h).const_mul η)).ennreal_ofReal).aemeasurable
    exact Measure.rnDeriv_withDensity₀ Q₀ h_m
  rw [klDiv_eq_lintegral_klFun_of_ac h_ac]
  have h_kl_ae : (fun y ↦ ENNReal.ofReal
        (klFun ((kernelMarginal K (perturbMeasure P₀ h η)).rnDeriv Q₀ y).toReal)) =ᵐ[Q₀]
      fun y ↦ ENNReal.ofReal (klFun (1 + η * R y)) := by
    filter_upwards [h_rn, hR_nonneg] with y hy1 hy2; rw [hy1, ENNReal.toReal_ofReal hy2]
  have h_mono : ∀ᵐ y ∂Q₀,
      ENNReal.ofReal (klFun (1 + η * R y)) ≤ ENNReal.ofReal (η ^ 2 * R y ^ 2) :=
    hR_nonneg.mono fun y hy ↦ ENNReal.ofReal_le_ofReal
      ((klFun_one_add_le_sq (by linarith)).trans (by ring_nf; exact le_rfl))
  have hR_sq_int : Integrable (fun y ↦ η ^ 2 * R y ^ 2) Q₀ :=
    (memLp_featureScore K hh_lp).1.integrable_sq.const_mul (η ^ 2)
  have h_afi_eq : ∫ y, η ^ 2 * R y ^ 2 ∂Q₀ = η ^ 2 * accessibleFeatureInfo K P₀ h := by
    rw [integral_const_mul, accessibleFeatureInfo_def, centerFn_eq_self hh_mean]
  calc
    ∫⁻ y, ENNReal.ofReal
        (klFun ((kernelMarginal K (perturbMeasure P₀ h η)).rnDeriv Q₀ y).toReal) ∂Q₀
        = ∫⁻ y, ENNReal.ofReal (klFun (1 + η * R y)) ∂Q₀ := lintegral_congr_ae h_kl_ae
    _ ≤ ∫⁻ y, ENNReal.ofReal (η ^ 2 * R y ^ 2) ∂Q₀ := lintegral_mono_ae h_mono
    _ = ENNReal.ofReal (∫ y, η ^ 2 * R y ^ 2 ∂Q₀) :=
      (ofReal_integral_eq_lintegral_ofReal hR_sq_int
        (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))).symm
    _ = ENNReal.ofReal (η ^ 2 * accessibleFeatureInfo K P₀ h) := by rw [h_afi_eq]

/-- Squared extended total-variation bound under a one-shot mean-zero perturbation. -/
theorem etvDist_sq_kernel_perturb_le (K : Kernel α β) [IsMarkovKernel K]
    {P₀ : Measure α} [IsProbabilityMeasure P₀] {h : α → ℝ} (hh_lp : MemLp h 2 P₀)
    (hh_mean : ∫ x, h x ∂P₀ = 0) {η : ℝ} (h_nonneg : ∀ᵐ x ∂P₀, 0 ≤ 1 + η * h x) :
    etvDist (kernelMarginal K (perturbMeasure P₀ h η)) (kernelMarginal K P₀) ^ 2 ≤
      ENNReal.ofReal (2 * η ^ 2 * accessibleFeatureInfo K P₀ h) := by
  have : IsProbabilityMeasure (perturbMeasure P₀ h η) :=
    isProbabilityMeasure_perturbMeasure (hh_lp.integrable one_le_two) hh_mean h_nonneg
  calc
    etvDist (kernelMarginal K (perturbMeasure P₀ h η)) (kernelMarginal K P₀) ^ 2
        ≤ 2 * klDiv (kernelMarginal K (perturbMeasure P₀ h η)) (kernelMarginal K P₀) :=
      TauCeti.etvDist_sq_le_two_mul_klDiv
    _ ≤ 2 * ENNReal.ofReal (η ^ 2 * accessibleFeatureInfo K P₀ h) :=
      mul_le_mul_of_nonneg_left (klDiv_kernel_perturb_le K hh_lp hh_mean h_nonneg) (by simp)
    _ = ENNReal.ofReal (2 * η ^ 2 * accessibleFeatureInfo K P₀ h) := by
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [h2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]

/-- Real total-variation distance bound under a one-shot mean-zero perturbation. -/
theorem tvDist_kernel_perturb_le (K : Kernel α β) [IsMarkovKernel K]
    {P₀ : Measure α} [IsProbabilityMeasure P₀] {h : α → ℝ} (hh_lp : MemLp h 2 P₀)
    (hh_mean : ∫ x, h x ∂P₀ = 0) {η : ℝ} (h_nonneg : ∀ᵐ x ∂P₀, 0 ≤ 1 + η * h x) :
    tvDist (kernelMarginal K (perturbMeasure P₀ h η)) (kernelMarginal K P₀) ≤
      |η| * Real.sqrt (2 * accessibleFeatureInfo K P₀ h) := by
  have : IsProbabilityMeasure (perturbMeasure P₀ h η) :=
    isProbabilityMeasure_perturbMeasure (hh_lp.integrable one_le_two) hh_mean h_nonneg
  have h_sq := etvDist_sq_kernel_perturb_le K hh_lp hh_mean h_nonneg
  rw [← ofReal_tvDist, ← ENNReal.ofReal_pow tvDist_nonneg] at h_sq
  have h_le : tvDist (kernelMarginal K (perturbMeasure P₀ h η)) (kernelMarginal K P₀) ^ 2 ≤
      2 * η ^ 2 * accessibleFeatureInfo K P₀ h :=
    (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (accessibleFeatureInfo_nonneg K P₀ h))).mp h_sq
  have h_eq : (|η| * Real.sqrt (2 * accessibleFeatureInfo K P₀ h)) ^ 2 =
      2 * η ^ 2 * accessibleFeatureInfo K P₀ h := by
    rw [mul_pow, sq_abs, Real.sq_sqrt
      (mul_nonneg (by norm_num) (accessibleFeatureInfo_nonneg K P₀ h))]; ring
  simpa only [Real.sqrt_sq (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))] using
    Real.le_sqrt_of_sq_le (h_le.trans_eq h_eq.symm)

/-- Extended total-variation distance bound under a one-shot mean-zero perturbation. -/
theorem etvDist_kernel_perturb_le (K : Kernel α β) [IsMarkovKernel K]
    {P₀ : Measure α} [IsProbabilityMeasure P₀] {h : α → ℝ} (hh_lp : MemLp h 2 P₀)
    (hh_mean : ∫ x, h x ∂P₀ = 0) {η : ℝ} (h_nonneg : ∀ᵐ x ∂P₀, 0 ≤ 1 + η * h x) :
    etvDist (kernelMarginal K (perturbMeasure P₀ h η)) (kernelMarginal K P₀) ≤
      ENNReal.ofReal (|η| * Real.sqrt (2 * accessibleFeatureInfo K P₀ h)) := by
  have : IsProbabilityMeasure (perturbMeasure P₀ h η) :=
    isProbabilityMeasure_perturbMeasure (hh_lp.integrable one_le_two) hh_mean h_nonneg
  rw [← ofReal_tvDist]
  exact ENNReal.ofReal_le_ofReal (tvDist_kernel_perturb_le K hh_lp hh_mean h_nonneg)

/-- Symmetric total-variation bound between two opposite perturbations $(1 \pm \eta h)\,P_0$
pushed through a Markov kernel $K$. -/
theorem etvDist_kernel_perturb_pair_le (K : Kernel α β) [IsMarkovKernel K]
    {P₀ : Measure α} [IsProbabilityMeasure P₀] {h : α → ℝ} (hh_lp : MemLp h 2 P₀)
    (hh_mean : ∫ x, h x ∂P₀ = 0) {η : ℝ}
    (h_pos : ∀ᵐ x ∂P₀, 0 ≤ 1 + η * h x) (h_neg : ∀ᵐ x ∂P₀, 0 ≤ 1 - η * h x) :
    etvDist (kernelMarginal K (perturbMeasure P₀ h η))
        (kernelMarginal K (perturbMeasure P₀ h (-η))) ≤
      ENNReal.ofReal (2 * |η| * Real.sqrt (2 * accessibleFeatureInfo K P₀ h)) := by
  have h1 := etvDist_kernel_perturb_le K hh_lp hh_mean h_pos
  have h_neg' : ∀ᵐ x ∂P₀, 0 ≤ 1 + (-η) * h x := h_neg.mono fun _ hx ↦ by linarith
  have h2 := etvDist_kernel_perturb_le K hh_lp hh_mean h_neg'
  rw [abs_neg] at h2
  calc
    etvDist (kernelMarginal K (perturbMeasure P₀ h η))
        (kernelMarginal K (perturbMeasure P₀ h (-η)))
        ≤ etvDist (kernelMarginal K (perturbMeasure P₀ h η)) (kernelMarginal K P₀) +
            etvDist (kernelMarginal K (perturbMeasure P₀ h (-η))) (kernelMarginal K P₀) := by
      rw [etvDist_comm (kernelMarginal K (perturbMeasure P₀ h (-η)))]
      exact etvDist_triangle _ _ _
    _ ≤ ENNReal.ofReal (|η| * Real.sqrt (2 * accessibleFeatureInfo K P₀ h)) +
          ENNReal.ofReal (|η| * Real.sqrt (2 * accessibleFeatureInfo K P₀ h)) := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * |η| * Real.sqrt (2 * accessibleFeatureInfo K P₀ h)) := by
      rw [← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))]
      congr 1; ring

end OneShotPerturbation

section BaseCasesAndSharpness

variable {α : Type*} {β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A constant Markov kernel reveals zero accessible feature information about every integrable
observable. -/
theorem accessibleFeatureInfo_const (P₀ : Measure α) [IsProbabilityMeasure P₀]
    (P₁ : Measure β) [IsProbabilityMeasure P₁] {h : α → ℝ} (hh : Integrable h P₀) :
    accessibleFeatureInfo (Kernel.const α P₁) P₀ h = 0 := by
  let K := Kernel.const α P₁
  have hQ_eq : kernelMarginal K P₀ = P₁ := by
    rw [kernelMarginal_def, Measure.const_comp, measure_univ, one_smul]
  have hc_int : Integrable (centerFn P₀ h) P₀ := hh.sub (integrable_const _)
  have hs_int : Integrable (featureScore K P₀ (centerFn P₀ h)) P₁ := by
    have h0 := integrable_featureScore K hc_int; rwa [hQ_eq] at h0
  have h_ae_zero : featureScore K P₀ (centerFn P₀ h) =ᵐ[P₁] 0 := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hs_int (integrable_zero _ _ _)
      fun s hs _ ↦ ?_
    have h_eq := setIntegral_featureScore_eq K hc_int hs; rw [hQ_eq] at h_eq
    have h_const : ∀ x, (K x).real s = P₁.real s := fun x ↦ by
      dsimp only [K]; rw [Kernel.const_apply]
    simp_rw [h_const] at h_eq
    rw [h_eq, integral_const_mul, integral_centerFn hh, mul_zero]; simp
  rw [accessibleFeatureInfo_def, hQ_eq]
  have h_sq_ae : (fun y ↦ (featureScore K P₀ (centerFn P₀ h) y) ^ 2) =ᵐ[P₁] fun _ ↦ 0 :=
    h_ae_zero.mono fun y hy ↦ by simp [hy]
  rw [integral_congr_ae h_sq_ae, integral_zero]

/-- The identity kernel preserves all variance: accessible feature information under `Kernel.id`
equals $\int (h(x) - \int h\,\mathrm{d}P_0)^2\,\mathrm{d}P_0(x)$. -/
theorem accessibleFeatureInfo_id (P₀ : Measure α) [IsProbabilityMeasure P₀]
    {h : α → ℝ} (hh : Integrable h P₀) :
    accessibleFeatureInfo Kernel.id P₀ h = ∫ x, (centerFn P₀ h x) ^ 2 ∂P₀ := by
  have hQ_eq : kernelMarginal Kernel.id P₀ = P₀ := by rw [kernelMarginal_def, Measure.id_comp]
  have hc_int : Integrable (centerFn P₀ h) P₀ := hh.sub (integrable_const _)
  have hs_int : Integrable (featureScore Kernel.id P₀ (centerFn P₀ h)) P₀ := by
    have h0 := integrable_featureScore Kernel.id hc_int; rwa [hQ_eq] at h0
  have h_ae : featureScore Kernel.id P₀ (centerFn P₀ h) =ᵐ[P₀] centerFn P₀ h := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hs_int hc_int fun s hs _ ↦ ?_
    have h_eq := setIntegral_featureScore_eq Kernel.id hc_int hs; rw [hQ_eq] at h_eq
    rw [h_eq, ← integral_indicator hs]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ s <;>
      simp [Kernel.id_apply, Measure.real_def, Measure.dirac_apply' _ hs, hx]
  rw [accessibleFeatureInfo_def, hQ_eq]
  exact integral_congr_ae (h_ae.mono fun x hx ↦ by dsimp only; rw [hx])

/-- Sharpness witness on uniform `Bool` Bernoulli measure: the centered $\pm 1$ observable achieves
unit accessible feature information under `Kernel.id` and zero under a constant kernel. -/
theorem accessibleFeatureInfo_id_bernoulli :
    let P₀ : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)
    let h : Bool → ℝ := fun b ↦ if b then 1 else -1
    IsProbabilityMeasure P₀ ∧
      accessibleFeatureInfo Kernel.id P₀ h = 1 ∧
      accessibleFeatureInfo (Kernel.const Bool P₀) P₀ h = 0 := by
  intro P₀ h
  have hP₀ : IsProbabilityMeasure P₀ := by
    refine ⟨?_⟩; dsimp [P₀]
    rw [smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, ← two_mul,
      mul_one, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hh_lp : MemLp h 2 P₀ := by
    refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun b ↦ ?_)
    change |h b| ≤ 1; dsimp [h]; split_ifs <;> norm_num
  have hh_int : Integrable h P₀ := hh_lp.integrable one_le_two
  have h_real : ∀ b : Bool, P₀.real {b} = (2⁻¹ : ℝ) := fun b ↦ by
    dsimp [P₀]
    rw [Measure.real_def, smul_apply, add_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    cases b <;> simp [ENNReal.toReal_inv]
  have h_mean : ∫ b, h b ∂P₀ = 0 := by
    rw [integral_fintype hh_int, Fintype.sum_bool]; simp only [smul_eq_mul, h_real, h]; norm_num
  refine ⟨hP₀, ?_, accessibleFeatureInfo_const P₀ P₀ hh_int⟩
  rw [accessibleFeatureInfo_id P₀ hh_int, centerFn_eq_self h_mean,
    integral_fintype hh_lp.integrable_sq, Fintype.sum_bool]
  simp only [smul_eq_mul, h_real, h]; norm_num

end BaseCasesAndSharpness

end InformationTheory
