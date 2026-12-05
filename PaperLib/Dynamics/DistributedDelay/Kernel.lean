/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.DistributedDelay.ErlangChain
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.LaplaceTransform
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Distributed Delay Kernels, Mean-Delay Rescaling, and Laplace–Fourier Calculus

Domain-agnostic distributed-delay kernel theory on $[0, \infty)$:
1. Delay densities (`IsDelayDensity`, generalizing `Dynamics.IsTimeDelayKernel`), finite mean
   delay (`HasFiniteMeanDelay`, `meanDelay`, bridged to `Dynamics.delayKernelMean`), exponential
   moments (`HasExpMoment`), and mean-delay rescaling (`rescaledKernel`, `unrescaledKernel`).
2. Borel-measure and density Laplace/cosine/sine transforms (`measureLaplace`, `measureCos`,
   `measureSin`, `kernelLaplace`, `kernelCos`, `kernelSin`), Dirac evaluations, bounds,
   continuity/holomorphy, first-moment Lipschitz bound, and derivatives.
3. Canonical uniform (`uniformDelayKernel`, `normalizedUniformKernel`) and Erlang/gamma
   (`erlangDelayKernel`, `normalizedErlangKernel`, specializing `Dynamics.erlangKernel`) kernels
   and sharpness witnesses.

## Main declarations

`Dynamics.IsDelayDensity`, `Dynamics.IsTimeDelayKernel.isDelayDensity`,
`Dynamics.HasFiniteMeanDelay`, `Dynamics.meanDelay`, `Dynamics.meanDelay_eq_delayKernelMean`,
`Dynamics.HasExpMoment`, `Dynamics.rescaledKernel`, `Dynamics.unrescaledKernel`,
`Dynamics.measureLaplace`, `Dynamics.measureCos`, `Dynamics.measureSin`, `Dynamics.kernelLaplace`,
`Dynamics.kernelCos`, `Dynamics.kernelSin`, `Dynamics.norm_kernelLaplace_sub_one_le`,
`Dynamics.continuousOn_kernelLaplace`, `Dynamics.differentiableOn_kernelLaplace_re_pos`,
`Dynamics.hasDerivAt_kernelCos`, `Dynamics.hasDerivAt_kernelSin`,
`Dynamics.hasDerivAt_kernelLaplace_of_hasExpMoment`, `Dynamics.deriv_kernelLaplace_mul_I`,
`Dynamics.uniformDelayKernel`, `Dynamics.normalizedUniformKernel`, `Dynamics.erlangDelayKernel`,
`Dynamics.normalizedErlangKernel`, `Dynamics.erlangDelayKernel_eq_gammaPDFReal`,
`Dynamics.isDelayDensity_pareto_not_hasFiniteMeanDelay`,
`Dynamics.hasFiniteMeanDelay_pareto_not_hasExpMoment`.
-/

@[expose] public section

open MeasureTheory Filter Set Complex Real
open scoped Topology

namespace Dynamics

/-! ### 1. Delay Densities, Moments, and Mean-Delay Rescaling -/
section DelayDensitiesAndMoments

/-- A function $g : \mathbb{R} \to \mathbb{R}$ is a **delay density** on $[0, \infty)$ if it is
nonnegative on $[0, \infty)$, integrable on $[0, \infty)$, and integrates to $1$. -/
def IsDelayDensity (g : ℝ → ℝ) : Prop :=
  (∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ g s) ∧ IntegrableOn g (Set.Ici 0) ∧ ∫ s in Set.Ici (0 : ℝ), g s = 1

lemma isDelayDensity_def (g : ℝ → ℝ) : IsDelayDensity g = ((∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ g s) ∧
    IntegrableOn g (Set.Ici 0) ∧ ∫ s in Set.Ici (0 : ℝ), g s = 1) := rfl

@[simp, grind =] lemma isDelayDensity_iff (g : ℝ → ℝ) : IsDelayDensity g ↔
    (∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ g s) ∧ IntegrableOn g (Set.Ici 0) ∧
      ∫ s in Set.Ici (0 : ℝ), g s = 1 := Iff.rfl

lemma IsDelayDensity.nonneg {g : ℝ → ℝ} (hg : IsDelayDensity g) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ g s := hg.1 s hs

lemma IsDelayDensity.integrableOn {g : ℝ → ℝ} (hg : IsDelayDensity g) :
    IntegrableOn g (Set.Ici 0) := hg.2.1

lemma IsDelayDensity.aestronglyMeasurable {g : ℝ → ℝ} (hg : IsDelayDensity g) :
    AEStronglyMeasurable g (volume.restrict (Set.Ici 0)) := hg.2.1.aestronglyMeasurable

lemma IsDelayDensity.integral_eq_one {g : ℝ → ℝ} (hg : IsDelayDensity g) :
    ∫ s in Set.Ici (0 : ℝ), g s = 1 := hg.2.2

lemma IsDelayDensity.integral_Ioi_eq_one {g : ℝ → ℝ} (hg : IsDelayDensity g) :
    ∫ s in Set.Ioi (0 : ℝ), g s = 1 := by rw [← integral_Ici_eq_integral_Ioi, hg.integral_eq_one]

/-- Every `Dynamics.IsTimeDelayKernel` is a `Dynamics.IsDelayDensity`. -/
theorem IsTimeDelayKernel.isDelayDensity {K : ℝ → ℝ} (hK : IsTimeDelayKernel K) :
    IsDelayDensity K :=
  ⟨fun s hs ↦ hK.nonneg s hs,
    by rw [integrableOn_Ici_iff_integrableOn_Ioi]; exact hK.integrableOn_Ioi,
    by rw [integral_Ici_eq_integral_Ioi, hK.integral_Ioi_eq_one]⟩

/-- A delay density $g$ has **finite mean delay** if $s \mapsto s g(s)$ is integrable on
$[0, \infty)$. -/
def HasFiniteMeanDelay (g : ℝ → ℝ) : Prop :=
  IsDelayDensity g ∧ IntegrableOn (fun s ↦ s * g s) (Set.Ici 0)

lemma hasFiniteMeanDelay_def (g : ℝ → ℝ) : HasFiniteMeanDelay g =
    (IsDelayDensity g ∧ IntegrableOn (fun s ↦ s * g s) (Set.Ici 0)) := rfl

@[simp, grind =] lemma hasFiniteMeanDelay_iff (g : ℝ → ℝ) : HasFiniteMeanDelay g ↔
    IsDelayDensity g ∧ IntegrableOn (fun s ↦ s * g s) (Set.Ici 0) := Iff.rfl

lemma HasFiniteMeanDelay.isDelayDensity {g : ℝ → ℝ} (hg : HasFiniteMeanDelay g) :
    IsDelayDensity g := hg.1

lemma HasFiniteMeanDelay.integrableOn_mul {g : ℝ → ℝ} (hg : HasFiniteMeanDelay g) :
    IntegrableOn (fun s ↦ s * g s) (Set.Ici 0) := hg.2

/-- The **mean delay** $\int_0^\infty s\,g(s)\,ds$ of a delay kernel $g$. -/
noncomputable def meanDelay (g : ℝ → ℝ) : ℝ := ∫ s in Set.Ici (0 : ℝ), s * g s

lemma meanDelay_def (g : ℝ → ℝ) : meanDelay g = ∫ s in Set.Ici (0 : ℝ), s * g s := rfl

theorem meanDelay_eq_delayKernelMean (g : ℝ → ℝ) : meanDelay g = delayKernelMean g := by
  rw [meanDelay_def, delayKernelMean_def, integral_Ici_eq_integral_Ioi]

@[simp, grind =] lemma meanDelay_zero_fun : meanDelay (fun _ ↦ 0) = 0 := by simp [meanDelay_def]

/-- Nonnegativity and strict positivity of `meanDelay` for densities with finite mean delay. -/
theorem meanDelay_nonneg {g : ℝ → ℝ} (hg : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ g s) : 0 ≤ meanDelay g :=
  setIntegral_nonneg measurableSet_Ici fun s hs ↦ mul_nonneg hs (hg s hs)

theorem HasFiniteMeanDelay.meanDelay_pos {g : ℝ → ℝ} (hg : HasFiniteMeanDelay g) :
    0 < meanDelay g := by
  by_contra hle
  have h0 : meanDelay g = 0 := le_antisymm (not_lt.mp hle) (meanDelay_nonneg hg.isDelayDensity.1)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ici 0)] fun s ↦ s * g s :=
    ae_restrict_of_forall_mem measurableSet_Ici fun s hs ↦
      mul_nonneg hs (hg.isDelayDensity.nonneg hs)
  have hae : (fun s ↦ s * g s) =ᵐ[volume.restrict (Set.Ioi 0)] 0 := by
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hg.integrableOn_mul).mp h0
    rwa [← Measure.restrict_congr_set Ioi_ae_eq_Ici] at hz
  have hg0 : g =ᵐ[volume.restrict (Set.Ioi 0)] 0 := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with s hs_eq hs_pos
    exact (mul_eq_zero.mp hs_eq).resolve_left (ne_of_gt hs_pos)
  have hint0 : ∫ s in Set.Ioi (0 : ℝ), g s = 0 := by simp [integral_congr_ae hg0]
  linarith [hg.isDelayDensity.integral_Ioi_eq_one]

/-- Exponential moment of rate $\delta > 0$: $g$ is measurable on $[0, \infty)$ and
$e^{\delta s} |g(s)|$ is integrable on $[0, \infty)$. -/
def HasExpMoment (g : ℝ → ℝ) (δ : ℝ) : Prop :=
  0 < δ ∧ AEStronglyMeasurable g (volume.restrict (Set.Ici 0)) ∧
    IntegrableOn (fun s ↦ Real.exp (δ * s) * |g s|) (Set.Ici 0)

lemma hasExpMoment_def (g : ℝ → ℝ) (δ : ℝ) : HasExpMoment g δ = (0 < δ ∧
    AEStronglyMeasurable g (volume.restrict (Set.Ici 0)) ∧
      IntegrableOn (fun s ↦ Real.exp (δ * s) * |g s|) (Set.Ici 0)) := rfl

@[simp, grind =] lemma hasExpMoment_iff (g : ℝ → ℝ) (δ : ℝ) : HasExpMoment g δ ↔ (0 < δ ∧
    AEStronglyMeasurable g (volume.restrict (Set.Ici 0)) ∧
      IntegrableOn (fun s ↦ Real.exp (δ * s) * |g s|) (Set.Ici 0)) := Iff.rfl

lemma HasExpMoment.pos {g : ℝ → ℝ} {δ : ℝ} (h : HasExpMoment g δ) : 0 < δ := h.1

lemma HasExpMoment.aestronglyMeasurable {g : ℝ → ℝ} {δ : ℝ} (h : HasExpMoment g δ) :
    AEStronglyMeasurable g (volume.restrict (Set.Ici 0)) := h.2.1

lemma HasExpMoment.integrableOn {g : ℝ → ℝ} {δ : ℝ} (h : HasExpMoment g δ) :
    IntegrableOn (fun s ↦ Real.exp (δ * s) * |g s|) (Set.Ici 0) := h.2.2

/-- Exponential moments are monotone downward in $\delta > 0$, imply finite mean delay, and hold
for every $\delta > 0$ when $g$ is supported in $[0, R]$ ($R \ge 0$). -/
theorem HasExpMoment.mono {g : ℝ → ℝ} {δ δ' : ℝ} (h : HasExpMoment g δ)
    (hδ' : 0 < δ') (hle : δ' ≤ δ) : HasExpMoment g δ' := by
  refine ⟨hδ', h.aestronglyMeasurable, h.integrableOn.mono' ((Continuous.aestronglyMeasurable
    (by fun_prop)).mul (continuous_abs.comp_aestronglyMeasurable h.aestronglyMeasurable)) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s (hs : 0 ≤ s)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_abs]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle hs))
    (abs_nonneg _)

theorem hasFiniteMeanDelay_of_hasExpMoment {g : ℝ → ℝ} {δ : ℝ}
    (hg : IsDelayDensity g) (hexp : HasExpMoment g δ) : HasFiniteMeanDelay g := by
  refine ⟨hg, (hexp.integrableOn.const_mul δ⁻¹).mono'
    (continuous_id.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s (hs : 0 ≤ s)
  have hs_le : s ≤ δ⁻¹ * Real.exp (δ * s) := by
    have h := mul_le_mul_of_nonneg_left (show δ * s ≤ Real.exp (δ * s) by
      linarith [Real.add_one_le_exp (δ * s)]) (inv_pos.mpr hexp.pos).le
    rwa [← mul_assoc, inv_mul_cancel₀ hexp.pos.ne', one_mul] at h
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs]
  exact (mul_le_mul_of_nonneg_right hs_le (abs_nonneg _)).trans_eq (mul_assoc _ _ _)

theorem hasExpMoment_of_support_subset_Icc {g : ℝ → ℝ} {R δ : ℝ} (_hR : 0 ≤ R)
    (hg : IsDelayDensity g) (hsupp : ∀ s ∉ Set.Icc 0 R, g s = 0) (hδ : 0 < δ) :
    HasExpMoment g δ := by
  refine ⟨hδ, hg.aestronglyMeasurable, (hg.integrableOn.norm.const_mul (Real.exp (δ * R))).mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (continuous_abs.comp_aestronglyMeasurable hg.aestronglyMeasurable)) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s (hs : 0 ≤ s)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_abs, Real.norm_eq_abs]
  by_cases hsR : s ≤ R
  · exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsR hδ.le)) (abs_nonneg _)
  · simp [hsupp s fun hmem ↦ hsR hmem.2]

/-- Mean-delay rescaled kernel $\widehat{g}_\tau(s) = \tau g(\tau s)$ and inverse unrescaled kernel
$g_\tau(s) = \tau^{-1} \widehat{g}(s / \tau)$. -/
def rescaledKernel (τ : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ := τ * g (τ * s)

lemma rescaledKernel_def (τ : ℝ) (g : ℝ → ℝ) : rescaledKernel τ g = fun s ↦ τ * g (τ * s) := rfl

@[simp, grind =] lemma rescaledKernel_apply (τ : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    rescaledKernel τ g s = τ * g (τ * s) := rfl

/-- Inverse unrescaling map $g_\tau(s) = \tau^{-1} \widehat{g}(s / \tau)$ restoring mean delay
$\tau$ from a unit-mean normalized density $\widehat{g}$. -/
noncomputable def unrescaledKernel (τ : ℝ) (ĝ : ℝ → ℝ) (s : ℝ) : ℝ := τ⁻¹ * ĝ (s / τ)

lemma unrescaledKernel_def (τ : ℝ) (ĝ : ℝ → ℝ) :
    unrescaledKernel τ ĝ = fun s ↦ τ⁻¹ * ĝ (s / τ) := rfl

@[simp, grind =] lemma unrescaledKernel_apply (τ : ℝ) (ĝ : ℝ → ℝ) (s : ℝ) :
    unrescaledKernel τ ĝ s = τ⁻¹ * ĝ (s / τ) := rfl

private lemma integrableOn_Ici_comp_mul_left_iff {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun s ↦ f (τ * s)) (Set.Ici 0) ↔ IntegrableOn f (Set.Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi, integrableOn_Ici_iff_integrableOn_Ioi,
    integrableOn_Ioi_comp_mul_left_iff f 0 hτ, mul_zero]

private lemma integral_Ici_comp_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {τ : ℝ} (hτ : 0 < τ) :
    ∫ s in Set.Ici (0 : ℝ), f (τ * s) = τ⁻¹ • ∫ u in Set.Ici (0 : ℝ), f u := by
  rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi,
    integral_comp_mul_left_Ioi f 0 hτ, mul_zero]

/-- Positive rescaling preserves delay densities and finite mean delay, dividing `meanDelay` by
$\tau$. -/
theorem IsDelayDensity.rescaledKernel {g : ℝ → ℝ} (hg : IsDelayDensity g) {τ : ℝ} (hτ : 0 < τ) :
    IsDelayDensity (Dynamics.rescaledKernel τ g) := by
  refine ⟨fun s hs ↦ mul_nonneg hτ.le (hg.nonneg (mul_nonneg hτ.le hs)),
    ((integrableOn_Ici_comp_mul_left_iff g hτ).mpr hg.integrableOn).const_mul τ, ?_⟩
  simp only [rescaledKernel_apply, integral_const_mul, integral_Ici_comp_mul_left g hτ,
    smul_eq_mul, hg.integral_eq_one, mul_one, mul_inv_cancel₀ hτ.ne']

theorem HasFiniteMeanDelay.rescaledKernel {g : ℝ → ℝ} (hg : HasFiniteMeanDelay g)
    {τ : ℝ} (hτ : 0 < τ) : HasFiniteMeanDelay (Dynamics.rescaledKernel τ g) := by
  refine ⟨hg.isDelayDensity.rescaledKernel hτ, ?_⟩
  rw [show (fun s ↦ s * Dynamics.rescaledKernel τ g s) = fun s ↦ (τ * s) * g (τ * s) by
    ext s; simp only [rescaledKernel_apply]; ring]
  exact (integrableOn_Ici_comp_mul_left_iff (fun u ↦ u * g u) hτ).mpr hg.integrableOn_mul

theorem meanDelay_rescaledKernel {τ : ℝ} (hτ : 0 < τ) (g : ℝ → ℝ) :
    meanDelay (rescaledKernel τ g) = meanDelay g / τ := by
  rw [meanDelay_def, meanDelay_def, show (fun s ↦ s * rescaledKernel τ g s) =
    fun s ↦ (τ * s) * g (τ * s) by ext s; simp only [rescaledKernel_apply]; ring,
    integral_Ici_comp_mul_left (fun u ↦ u * g u) hτ, smul_eq_mul, div_eq_inv_mul]

theorem meanDelay_rescaledKernel_meanDelay {g : ℝ → ℝ} (hpos : 0 < meanDelay g) :
    meanDelay (rescaledKernel (meanDelay g) g) = 1 := by
  rw [meanDelay_rescaledKernel hpos, div_self hpos.ne']

private lemma unrescaledKernel_eq_rescaledKernel_inv {τ : ℝ} (ĝ : ℝ → ℝ) :
    unrescaledKernel τ ĝ = rescaledKernel τ⁻¹ ĝ := by
  ext s; simp only [unrescaledKernel_apply, rescaledKernel_apply, div_eq_inv_mul]

/-- Positive unrescaling preserves delay densities and finite mean delay, multiplying `meanDelay`
by $\tau$, and inverts `rescaledKernel`. -/
theorem IsDelayDensity.unrescaledKernel {ĝ : ℝ → ℝ} (hĝ : IsDelayDensity ĝ) {τ : ℝ} (hτ : 0 < τ) :
    IsDelayDensity (Dynamics.unrescaledKernel τ ĝ) := by
  rw [unrescaledKernel_eq_rescaledKernel_inv]; exact hĝ.rescaledKernel (inv_pos.mpr hτ)

theorem HasFiniteMeanDelay.unrescaledKernel {ĝ : ℝ → ℝ} (hĝ : HasFiniteMeanDelay ĝ)
    {τ : ℝ} (hτ : 0 < τ) : HasFiniteMeanDelay (Dynamics.unrescaledKernel τ ĝ) := by
  rw [unrescaledKernel_eq_rescaledKernel_inv]; exact hĝ.rescaledKernel (inv_pos.mpr hτ)

theorem meanDelay_unrescaledKernel {τ : ℝ} (hτ : 0 < τ) (ĝ : ℝ → ℝ) :
    meanDelay (unrescaledKernel τ ĝ) = τ * meanDelay ĝ := by
  rw [unrescaledKernel_eq_rescaledKernel_inv, meanDelay_rescaledKernel (inv_pos.mpr hτ),
    div_inv_eq_mul, mul_comm]

theorem meanDelay_unrescaledKernel_one {τ : ℝ} (hτ : 0 < τ) {ĝ : ℝ → ℝ}
    (hmean : meanDelay ĝ = 1) : meanDelay (unrescaledKernel τ ĝ) = τ := by
  rw [meanDelay_unrescaledKernel hτ, hmean, mul_one]

@[simp] theorem rescaledKernel_unrescaledKernel {τ : ℝ} (hτ : τ ≠ 0) (ĝ : ℝ → ℝ) :
    rescaledKernel τ (unrescaledKernel τ ĝ) = ĝ := by
  ext s; simp only [rescaledKernel_apply, unrescaledKernel_apply, mul_div_cancel_left₀ _ hτ,
    ← mul_assoc, mul_inv_cancel₀ hτ, one_mul]

@[simp] theorem unrescaledKernel_rescaledKernel {τ : ℝ} (hτ : τ ≠ 0) (g : ℝ → ℝ) :
    unrescaledKernel τ (rescaledKernel τ g) = g := by
  ext s; simp only [unrescaledKernel_apply, rescaledKernel_apply, mul_div_cancel₀ s hτ,
    ← mul_assoc, inv_mul_cancel₀ hτ, one_mul]

end DelayDensitiesAndMoments

/-! ### 2. Laplace, Cosine, and Sine Transforms -/
section LaplaceCosSinTransforms

/-- Laplace transform $\int_0^\infty e^{-zs}\,d\mu(s)$ of a Borel measure $\mu$ on $[0, \infty)$. -/
noncomputable def measureLaplace (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ s in Set.Ici (0 : ℝ), Complex.exp (-z * s) ∂μ

lemma measureLaplace_def (μ : Measure ℝ) (z : ℂ) :
    measureLaplace μ z = ∫ s in Set.Ici (0 : ℝ), Complex.exp (-z * s) ∂μ := rfl

/-- Cosine transform $\int_0^\infty \cos(\omega s)\,d\mu(s)$ of a Borel measure $\mu$ on
$[0, \infty)$. -/
noncomputable def measureCos (μ : Measure ℝ) (ω : ℝ) : ℝ :=
  ∫ s in Set.Ici (0 : ℝ), Real.cos (ω * s) ∂μ

lemma measureCos_def (μ : Measure ℝ) (ω : ℝ) :
    measureCos μ ω = ∫ s in Set.Ici (0 : ℝ), Real.cos (ω * s) ∂μ := rfl

/-- Sine transform $\int_0^\infty \sin(\omega s)\,d\mu(s)$ of a Borel measure $\mu$ on
$[0, \infty)$. -/
noncomputable def measureSin (μ : Measure ℝ) (ω : ℝ) : ℝ :=
  ∫ s in Set.Ici (0 : ℝ), Real.sin (ω * s) ∂μ

lemma measureSin_def (μ : Measure ℝ) (ω : ℝ) :
    measureSin μ ω = ∫ s in Set.Ici (0 : ℝ), Real.sin (ω * s) ∂μ := rfl

/-- Laplace, cosine, and sine transforms of Dirac point masses $\delta_\tau$ ($\tau \ge 0$). -/
@[simp, grind =] theorem measureLaplace_dirac {τ : ℝ} (hτ : 0 ≤ τ) (z : ℂ) :
    measureLaplace (Measure.dirac τ) z = Complex.exp (-z * τ) := by
  rw [measureLaplace_def, setIntegral_dirac _ τ (Set.Ici 0)]; simp [hτ]

@[grind =] theorem measureCos_dirac {τ : ℝ} (hτ : 0 ≤ τ) (ω : ℝ) :
    measureCos (Measure.dirac τ) ω = Real.cos (ω * τ) := by
  rw [measureCos_def, setIntegral_dirac _ τ (Set.Ici 0)]; simp [hτ]

@[grind =] theorem measureSin_dirac {τ : ℝ} (hτ : 0 ≤ τ) (ω : ℝ) :
    measureSin (Measure.dirac τ) ω = Real.sin (ω * τ) := by
  rw [measureSin_def, setIntegral_dirac _ τ (Set.Ici 0)]; simp [hτ]

@[simp, grind =] theorem measureCos_dirac_one (ω : ℝ) :
    measureCos (Measure.dirac 1) ω = Real.cos ω := by rw [measureCos_dirac zero_le_one, mul_one]

@[simp, grind =] theorem measureSin_dirac_one (ω : ℝ) :
    measureSin (Measure.dirac 1) ω = Real.sin ω := by rw [measureSin_dirac zero_le_one, mul_one]

/-- Laplace, cosine, and sine transforms of a delay kernel $g$ on $[0, \infty)$. -/
noncomputable def kernelLaplace (g : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ s in Set.Ici (0 : ℝ), Complex.exp (-z * s) * (g s : ℂ)

lemma kernelLaplace_def (g : ℝ → ℝ) (z : ℂ) :
    kernelLaplace g z = ∫ s in Set.Ici (0 : ℝ), Complex.exp (-z * s) * (g s : ℂ) := rfl

/-- Cosine transform $\int_0^\infty \cos(\omega s)\,g(s)\,ds$ of a delay kernel $g$ on
$[0, \infty)$. -/
noncomputable def kernelCos (g : ℝ → ℝ) (ω : ℝ) : ℝ :=
  ∫ s in Set.Ici (0 : ℝ), Real.cos (ω * s) * g s

lemma kernelCos_def (g : ℝ → ℝ) (ω : ℝ) :
    kernelCos g ω = ∫ s in Set.Ici (0 : ℝ), Real.cos (ω * s) * g s := rfl

/-- Sine transform $\int_0^\infty \sin(\omega s)\,g(s)\,ds$ of a delay kernel $g$ on
$[0, \infty)$. -/
noncomputable def kernelSin (g : ℝ → ℝ) (ω : ℝ) : ℝ :=
  ∫ s in Set.Ici (0 : ℝ), Real.sin (ω * s) * g s

lemma kernelSin_def (g : ℝ → ℝ) (ω : ℝ) :
    kernelSin g ω = ∫ s in Set.Ici (0 : ℝ), Real.sin (ω * s) * g s := rfl

/-- Rescaling a kernel by $\tau > 0$ rescales its Laplace, cosine, and sine arguments by
$\tau^{-1}$. -/
theorem kernelLaplace_rescaledKernel {τ : ℝ} (hτ : 0 < τ) (g : ℝ → ℝ) (z : ℂ) :
    kernelLaplace (rescaledKernel τ g) z = kernelLaplace g (z / τ) := by
  rw [kernelLaplace_def, kernelLaplace_def]
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hEq : (fun s : ℝ ↦ Complex.exp (-z * s) * (rescaledKernel τ g s : ℂ)) =
      fun s ↦ (τ : ℂ) * (Complex.exp (-(z / τ) * (τ * s : ℝ)) * (g (τ * s) : ℂ)) := by
    ext s; have hexp : -z * (s : ℂ) = -(z / (τ : ℂ)) * ((τ * s : ℝ) : ℂ) := by
      push_cast; field_simp [hτC]
    simp only [rescaledKernel_apply, Complex.ofReal_mul, hexp]; ring
  rw [hEq, integral_const_mul, integral_Ici_comp_mul_left (fun u : ℝ ↦
    Complex.exp (-(z / τ) * u) * (g u : ℂ)) hτ, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ hτ.ne', Complex.ofReal_one, one_mul]

private lemma kernelTrig_rescaledKernel (φ : ℝ → ℝ) {τ : ℝ} (hτ : 0 < τ) (g : ℝ → ℝ) (ω : ℝ) :
    (∫ s in Set.Ici (0 : ℝ), φ (ω * s) * rescaledKernel τ g s) =
      ∫ u in Set.Ici (0 : ℝ), φ (ω / τ * u) * g u := by
  have hEq : (fun s : ℝ ↦ φ (ω * s) * rescaledKernel τ g s) =
      fun s ↦ τ * (φ (ω / τ * (τ * s)) * g (τ * s)) := by
    ext s; simp only [rescaledKernel_apply]
    rw [show ω / τ * (τ * s) = ω * s by field_simp [hτ.ne']]; ring
  rw [hEq, integral_const_mul, integral_Ici_comp_mul_left (fun u ↦ φ (ω / τ * u) * g u) hτ,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]

theorem kernelCos_rescaledKernel {τ : ℝ} (hτ : 0 < τ) (g : ℝ → ℝ) (ω : ℝ) :
    kernelCos (rescaledKernel τ g) ω = kernelCos g (ω / τ) :=
  kernelTrig_rescaledKernel Real.cos hτ g ω

theorem kernelSin_rescaledKernel {τ : ℝ} (hτ : 0 < τ) (g : ℝ → ℝ) (ω : ℝ) :
    kernelSin (rescaledKernel τ g) ω = kernelSin g (ω / τ) :=
  kernelTrig_rescaledKernel Real.sin hτ g ω

/-- Normalization at $0$, parity, and conjugation symmetries. -/
@[grind =] theorem kernelLaplace_zero {g : ℝ → ℝ} (hg : IsDelayDensity g) :
    kernelLaplace g 0 = 1 := by
  rw [kernelLaplace_def]; simp only [neg_zero, zero_mul, Complex.exp_zero, one_mul]
  rw [integral_complex_ofReal, hg.integral_eq_one, Complex.ofReal_one]

@[grind =] theorem kernelCos_zero {g : ℝ → ℝ} (hg : IsDelayDensity g) :
    kernelCos g 0 = 1 := by simp only [kernelCos_def, zero_mul, Real.cos_zero, one_mul,
      hg.integral_eq_one]

@[simp, grind =] theorem kernelSin_zero (g : ℝ → ℝ) : kernelSin g 0 = 0 := by
  simp only [kernelSin_def, zero_mul, Real.sin_zero, integral_zero]

@[simp, grind =] theorem kernelCos_neg (g : ℝ → ℝ) (ω : ℝ) : kernelCos g (-ω) = kernelCos g ω := by
  simp only [kernelCos_def, neg_mul, Real.cos_neg]

@[simp, grind =] theorem kernelSin_neg (g : ℝ → ℝ) (ω : ℝ) : kernelSin g (-ω) = -kernelSin g ω := by
  simp only [kernelSin_def, neg_mul, Real.sin_neg, integral_neg]

@[grind =] theorem kernelLaplace_conj (g : ℝ → ℝ) (z : ℂ) :
    kernelLaplace g (star z) = star (kernelLaplace g z) := by
  rw [kernelLaplace_def, kernelLaplace_def]
  change _ = starRingEnd ℂ (∫ s in Set.Ici (0 : ℝ), Complex.exp (-z * s) * (g s : ℂ))
  rw [← integral_conj]; refine setIntegral_congr_fun measurableSet_Ici fun s _ ↦ ?_
  change Complex.exp (-(starRingEnd ℂ z) * (s : ℂ)) * (g s : ℂ) =
    starRingEnd ℂ (Complex.exp (-z * (s : ℂ)) * (g s : ℂ))
  rw [map_mul, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_ofReal]

@[simp] theorem kernelLaplace_starRingEnd (g : ℝ → ℝ) (z : ℂ) :
    kernelLaplace g (starRingEnd ℂ z) = starRingEnd ℂ (kernelLaplace g z) :=
  kernelLaplace_conj g z

/-- Integrability of the Laplace, cosine, and sine integrands for a delay density. -/
theorem integrableOn_kernelLaplace_integrand {g : ℝ → ℝ} (hg : IsDelayDensity g)
    {z : ℂ} (hz : 0 ≤ z.re) :
    IntegrableOn (fun s : ℝ ↦ Complex.exp (-z * s) * (g s : ℂ)) (Set.Ici 0) := by
  refine hg.integrableOn.norm.mono' (((TauCeti.aestronglyMeasurable_mul_cexp_neg_mul_iff
    (f := fun s ↦ (g s : ℂ)) z).mpr
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable)).congr
      (ae_of_all _ fun s ↦ mul_comm _ _)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s (hs : 0 ≤ s)
  rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))

private lemma integrableOn_kernelTrig_integrand {g : ℝ → ℝ} (hg : IsDelayDensity g)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφ_le : ∀ x, |φ x| ≤ 1) (ω : ℝ) :
    IntegrableOn (fun s : ℝ ↦ φ (ω * s) * g s) (Set.Ici 0) := by
  refine hg.integrableOn.norm.mono' ((hφ.comp (continuous_const.mul
    continuous_id)).aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s _
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (hφ_le _)

theorem integrableOn_kernelCos_integrand {g : ℝ → ℝ} (hg : IsDelayDensity g) (ω : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.cos (ω * s) * g s) (Set.Ici 0) :=
  integrableOn_kernelTrig_integrand hg Real.continuous_cos Real.abs_cos_le_one ω

theorem integrableOn_kernelSin_integrand {g : ℝ → ℝ} (hg : IsDelayDensity g) (ω : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.sin (ω * s) * g s) (Set.Ici 0) :=
  integrableOn_kernelTrig_integrand hg Real.continuous_sin Real.abs_sin_le_one ω

/-- Contraction bounds $|\mathcal{L}(g)(z)| \le 1$, $|\mathcal{C}(g)(\omega)| \le 1$, and
$|\mathcal{S}(g)(\omega)| \le 1$. -/
theorem norm_kernelLaplace_le_one {g : ℝ → ℝ} (hg : IsDelayDensity g)
    {z : ℂ} (hz : 0 ≤ z.re) : ‖kernelLaplace g z‖ ≤ 1 := by
  rw [kernelLaplace_def, ← hg.integral_eq_one]
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
    (integrableOn_kernelLaplace_integrand hg hz).norm hg.integrableOn measurableSet_Ici
    fun s (hs : 0 ≤ s) ↦ ?_)
  rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Complex.norm_real,
    Real.norm_of_nonneg (hg.nonneg hs)]
  exact mul_le_of_le_one_left (hg.nonneg hs) (Real.exp_le_one_iff.mpr (by nlinarith))

private lemma abs_kernelTrig_le_one {g : ℝ → ℝ} (hg : IsDelayDensity g) {φ : ℝ → ℝ} {ω : ℝ}
    (hint : IntegrableOn (fun s : ℝ ↦ φ (ω * s) * g s) (Set.Ici 0)) (hφ_le : ∀ x, |φ x| ≤ 1) :
    |∫ s in Set.Ici (0 : ℝ), φ (ω * s) * g s| ≤ 1 := by
  rw [← hg.integral_eq_one, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on hint.norm hg.integrableOn measurableSet_Ici fun s (hs : 0 ≤ s) ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg hs)]
  exact mul_le_of_le_one_left (hg.nonneg hs) (hφ_le _)

theorem abs_kernelCos_le_one {g : ℝ → ℝ} (hg : IsDelayDensity g) (ω : ℝ) : |kernelCos g ω| ≤ 1 :=
  abs_kernelTrig_le_one hg (integrableOn_kernelCos_integrand hg ω) Real.abs_cos_le_one

theorem abs_kernelSin_le_one {g : ℝ → ℝ} (hg : IsDelayDensity g) (ω : ℝ) : |kernelSin g ω| ≤ 1 :=
  abs_kernelTrig_le_one hg (integrableOn_kernelSin_integrand hg ω) Real.abs_sin_le_one

/-- Continuity of `kernelLaplace g` on $\{z \in \mathbb{C} \mid 0 \le \mathrm{Re}\,z\}$. -/
theorem continuousOn_kernelLaplace {g : ℝ → ℝ} (hg : IsDelayDensity g) :
    ContinuousOn (kernelLaplace g) {z : ℂ | 0 ≤ z.re} := by
  refine continuousOn_of_dominated (bound := fun s ↦ ‖g s‖)
    (fun z hz ↦ (integrableOn_kernelLaplace_integrand hg hz).aestronglyMeasurable)
    (fun z (hz : 0 ≤ z.re) ↦ ?_) hg.integrableOn.norm (ae_of_all _ fun s ↦
      (by fun_prop : Continuous fun z : ℂ ↦ Complex.exp (-z * s) * (g s : ℂ)).continuousOn)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s (hs : 0 ≤ s)
  rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))

private lemma hasDerivAt_kernelLaplace_of_exp_bound {g : ℝ → ℝ} {δ : ℝ} (_hδ : 0 ≤ δ)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ici 0)))
    (hg_int : IntegrableOn (fun s ↦ Real.exp (δ * s) * |g s|) (Set.Ici 0))
    {z₀ : ℂ} (hz₀ : -δ < z₀.re) : HasDerivAt (kernelLaplace g)
      (-∫ s in Set.Ici (0 : ℝ), (s : ℂ) * Complex.exp (-z₀ * s) * (g s : ℂ)) z₀ := by
  let ε : ℝ := (z₀.re + δ) / 2; have hε : 0 < ε := by dsimp [ε]; linarith
  let c : ℝ := z₀.re + δ - ε; have hc : 0 < c := by dsimp [c, ε]; linarith
  have hball : ∀ z ∈ Metric.ball z₀ ε, -δ + c ≤ z.re := fun z hz ↦ by
    have hd : |z.re - z₀.re| < ε := (Complex.abs_re_le_norm (z - z₀)).trans_lt
      (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
    dsimp only [c, ε] at *; linarith [(abs_lt.mp hd).1]
  have hint_z : ∀ z : ℂ, -δ < z.re →
      IntegrableOn (fun s : ℝ ↦ Complex.exp (-z * s) * (g s : ℂ)) (Set.Ici 0) := fun z hz ↦ by
    refine hg_int.mono' (((TauCeti.aestronglyMeasurable_mul_cexp_neg_mul_iff
      (f := fun s ↦ (g s : ℂ)) z).mpr (Complex.continuous_ofReal.comp_aestronglyMeasurable
      hg_meas)).congr (ae_of_all _ fun s ↦ mul_comm _ _)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with (s : ℝ) (hs : 0 ≤ s)
    rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hs)) (abs_nonneg _)
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable
      (fun s : ℝ ↦ Complex.exp (-z * s) * (g s : ℂ)) (volume.restrict (Set.Ici 0)) := by
    filter_upwards [Metric.ball_mem_nhds z₀ hε] with z hz
    exact (hint_z z (by linarith [hball z hz])).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (fun s : ℝ ↦ -(s : ℂ) * Complex.exp (-z₀ * s) * (g s : ℂ))
      (volume.restrict (Set.Ici 0)) := ((by fun_prop : Continuous fun s : ℝ ↦
    -(s : ℂ) * Complex.exp (-z₀ * s)).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hg_meas))
  have hbound : ∀ᵐ (s : ℝ) ∂(volume.restrict (Set.Ici 0)), ∀ z ∈ Metric.ball z₀ ε,
      ‖-(s : ℂ) * Complex.exp (-z * s) * (g s : ℂ)‖ ≤ c⁻¹ * (Real.exp (δ * s) * |g s|) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with (s : ℝ) (hs : 0 ≤ s) z hz
    have hs_exp : s * Real.exp (-c * s) ≤ c⁻¹ := by
      have hlin : c * s ≤ Real.exp (c * s) := by linarith [Real.add_one_le_exp (c * s)]
      rw [show s * Real.exp (-c * s) = c⁻¹ * ((c * s) * (Real.exp (c * s))⁻¹) by
        rw [← Real.exp_neg, neg_mul]; field_simp [hc.ne']]
      calc c⁻¹ * ((c * s) * (Real.exp (c * s))⁻¹) ≤ c⁻¹ * (Real.exp (c * s) *
            (Real.exp (c * s))⁻¹) := by gcongr
        _ = c⁻¹ := by rw [mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
    have hre : -z.re * s ≤ -(c - δ) * s := by nlinarith [hball z hz]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs,
      Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Complex.norm_real, Real.norm_eq_abs]
    calc s * Real.exp (-z.re * s) * |g s| ≤ s * Real.exp (-(c - δ) * s) * |g s| := by gcongr
      _ = (s * Real.exp (-c * s)) * (Real.exp (δ * s) * |g s|) := by
          rw [show -(c - δ) * s = -c * s + δ * s by ring, Real.exp_add]; ring
      _ ≤ c⁻¹ * (Real.exp (δ * s) * |g s|) :=
          mul_le_mul_of_nonneg_right hs_exp (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
  have hdiff : ∀ᵐ (s : ℝ) ∂(volume.restrict (Set.Ici 0)), ∀ z ∈ Metric.ball z₀ ε,
      HasDerivAt (fun w : ℂ ↦ Complex.exp (-w * s) * (g s : ℂ))
        (-(s : ℂ) * Complex.exp (-z * s) * (g s : ℂ)) z := ae_of_all _ fun s z _ ↦ by
    have h1 : HasDerivAt (fun w : ℂ ↦ -w * (s : ℂ)) (-(s : ℂ)) z := by
      simpa using (hasDerivAt_id' z).fun_neg.mul_const (s : ℂ)
    convert h1.cexp.mul_const (g s : ℂ) using 1; ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hε)
    hF_meas (hint_z z₀ hz₀) hF'_meas hbound (hg_int.const_mul c⁻¹) hdiff).2
  change HasDerivAt (fun w ↦ ∫ s in Set.Ici (0 : ℝ), Complex.exp (-w * s) * (g s : ℂ)) _ z₀
  convert hres using 1; rw [← integral_neg]
  exact setIntegral_congr_fun measurableSet_Ici fun s _ ↦ by ring

/-- Holomorphy of `kernelLaplace g` on $\{z \in \mathbb{C} \mid 0 < \mathrm{Re}\,z\}$. -/
theorem differentiableOn_kernelLaplace_re_pos {g : ℝ → ℝ} (hg : IsDelayDensity g) :
    DifferentiableOn ℂ (kernelLaplace g) {z : ℂ | 0 < z.re} := fun _ hz₀ ↦ by
  have hint : IntegrableOn (fun s ↦ Real.exp (0 * s) * |g s|) (Set.Ici 0) :=
    hg.integrableOn.norm.congr (ae_of_all _ fun s ↦ by simp [Real.norm_eq_abs])
  exact (hasDerivAt_kernelLaplace_of_exp_bound le_rfl hg.aestronglyMeasurable hint
    (by simpa using hz₀)).differentiableAt.differentiableWithinAt

/-- Imaginary-axis evaluation
$\mathcal{L}(g)(i\omega) = \mathcal{C}(g)(\omega) - i\mathcal{S}(g)(\omega)$. -/
theorem kernelLaplace_mul_I {g : ℝ → ℝ} (hg : IsDelayDensity g) (ω : ℝ) :
    kernelLaplace g (Complex.I * ω) = (kernelCos g ω : ℂ) - Complex.I * (kernelSin g ω : ℂ) := by
  have hcos : IntegrableOn (fun s : ℝ ↦ ((Real.cos (ω * s) * g s : ℝ) : ℂ)) (Set.Ici 0) :=
    (integrableOn_kernelCos_integrand hg ω).ofReal
  have hsin : IntegrableOn (fun s : ℝ ↦ Complex.I * ((Real.sin (ω * s) * g s : ℝ) : ℂ))
      (Set.Ici 0) := ((integrableOn_kernelSin_integrand hg ω).ofReal).const_mul Complex.I
  have hsplit : (fun s : ℝ ↦ Complex.exp (-(Complex.I * ω) * s) * (g s : ℂ)) = fun s ↦
      ((Real.cos (ω * s) * g s : ℝ) : ℂ) - Complex.I * ((Real.sin (ω * s) * g s : ℝ) : ℂ) := by
    ext s; rw [show -(Complex.I * (ω : ℂ)) * (s : ℂ) = ((-(ω * s) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]; push_cast; ring
  rw [kernelLaplace_def, hsplit, integral_sub hcos hsin, integral_const_mul,
    integral_complex_ofReal (f := fun s ↦ Real.cos (ω * s) * g s),
    integral_complex_ofReal (f := fun s ↦ Real.sin (ω * s) * g s), kernelCos_def, kernelSin_def]

private lemma norm_cexp_neg_sub_one_le (z : ℂ) (hz : 0 ≤ z.re) :
    ‖Complex.exp (-z) - 1‖ ≤ ‖z‖ := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ Complex.exp (-(t : ℂ) * z))
      (-z * Complex.exp (-(t : ℂ) * z)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t : ℂ) * z) (-z) t := by
      simpa using (hasDerivAt_id' t).ofReal_comp.fun_neg.mul_const z
    convert h1.cexp using 1; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t : ℝ ↦ -z * Complex.exp (-(t : ℂ) * z)).intervalIntegrable 0 1)
  simp only [Complex.ofReal_one, neg_mul, one_mul, Complex.ofReal_zero, neg_zero, zero_mul,
    Complex.exp_zero] at hftc
  rw [← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖z‖) fun t ht ↦ ?_).trans
    (by norm_num)
  rw [Set.uIoc_of_le zero_le_one] at ht
  rw [norm_neg, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.re_ofReal_mul]
  exact mul_le_of_le_one_right (norm_nonneg z) (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))

/-- First-moment Lipschitz bound $|\mathcal{L}(g)(z) - 1| \le \tau_{\mathrm{m}}(g)|z|$ for
$\mathrm{Re}\,z \ge 0$. -/
theorem norm_kernelLaplace_sub_one_le {g : ℝ → ℝ} (hg : HasFiniteMeanDelay g)
    {z : ℂ} (hz : 0 ≤ z.re) : ‖kernelLaplace g z - 1‖ ≤ meanDelay g * ‖z‖ := by
  have h1 : (1 : ℂ) = ∫ s in Set.Ici (0 : ℝ), (g s : ℂ) := by
    rw [integral_complex_ofReal (f := g), hg.isDelayDensity.integral_eq_one, Complex.ofReal_one]
  have hint_g : IntegrableOn (fun s ↦ (g s : ℂ)) (Set.Ici 0) :=
    hg.isDelayDensity.integrableOn.ofReal
  rw [kernelLaplace_def, h1, ← integral_sub (integrableOn_kernelLaplace_integrand hg.isDelayDensity
    hz) hint_g]
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
    ((integrableOn_kernelLaplace_integrand hg.isDelayDensity hz).sub hint_g).norm
    (hg.integrableOn_mul.const_mul ‖z‖) measurableSet_Ici fun s (hs : 0 ≤ s) ↦ ?_).trans_eq
    (by rw [integral_const_mul, meanDelay_def, mul_comm]))
  rw [Pi.sub_apply, ← sub_one_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (hg.isDelayDensity.nonneg hs), show (-z * (s : ℂ)) = -(z * (s : ℂ)) by ring]
  have hz_s : 0 ≤ (z * (s : ℂ)).re := by rw [Complex.re_mul_ofReal]; exact mul_nonneg hz hs
  calc ‖Complex.exp (-(z * (s : ℂ))) - 1‖ * g s ≤ ‖z * (s : ℂ)‖ * g s :=
        mul_le_mul_of_nonneg_right (norm_cexp_neg_sub_one_le (z * s) hz_s)
          (hg.isDelayDensity.nonneg hs)
    _ = ‖z‖ * (s * g s) := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]; ring

private lemma hasDerivAt_kernelTrig {g : ℝ → ℝ} (hg : HasFiniteMeanDelay g)
    {φ φ' : ℝ → ℝ} (hφ : Continuous φ) (hφ_le : ∀ x, |φ x| ≤ 1) (hφ'_cont : Continuous φ')
    (hφ'_le : ∀ x, |φ' x| ≤ 1) (hφ_deriv : ∀ x, HasDerivAt φ (φ' x) x) (ω : ℝ) :
    HasDerivAt (fun w : ℝ ↦ ∫ s in Set.Ici (0 : ℝ), φ (w * s) * g s)
      (∫ s in Set.Ici (0 : ℝ), s * φ' (ω * s) * g s) ω := by
  have hbound : ∀ᵐ (s : ℝ) ∂(volume.restrict (Set.Ici 0)), ∀ w ∈ (Set.univ : Set ℝ),
      ‖s * φ' (w * s) * g s‖ ≤ s * g s := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s (hs : 0 ≤ s) w _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hs,
      abs_of_nonneg (hg.isDelayDensity.nonneg hs)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hs (hφ'_le (w * s)))
      (hg.isDelayDensity.nonneg hs)
  have hdiff : ∀ᵐ (s : ℝ) ∂(volume.restrict (Set.Ici 0)), ∀ w ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun x : ℝ ↦ φ (x * s) * g s) (s * φ' (w * s) * g s) w := by
    refine ae_of_all _ fun s w _ ↦ ?_
    have h1 : HasDerivAt (fun x : ℝ ↦ x * s) s w := by simpa using (hasDerivAt_id' w).mul_const s
    have h2 : HasDerivAt (fun x : ℝ ↦ φ (x * s) * g s) (φ' (w * s) * s * g s) w := by
      simpa only [Function.comp_def] using ((hφ_deriv (w * s)).comp w h1).mul_const (g s)
    convert h2 using 1; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Eventually.of_forall fun w ↦ (integrableOn_kernelTrig_integrand hg.isDelayDensity hφ hφ_le
      w).aestronglyMeasurable) (integrableOn_kernelTrig_integrand hg.isDelayDensity hφ hφ_le ω)
    ((continuous_id.mul (hφ'_cont.comp (continuous_const.mul
      continuous_id))).aestronglyMeasurable.mul hg.isDelayDensity.aestronglyMeasurable)
    hbound hg.integrableOn_mul hdiff).2

/-- Frequency derivatives of `kernelCos` and `kernelSin` under finite mean delay. -/
theorem hasDerivAt_kernelCos {g : ℝ → ℝ} (hg : HasFiniteMeanDelay g) (ω : ℝ) :
    HasDerivAt (kernelCos g) (-∫ s in Set.Ici (0 : ℝ), s * Real.sin (ω * s) * g s) ω := by
  have h := hasDerivAt_kernelTrig hg Real.continuous_cos Real.abs_cos_le_one
    (by fun_prop : Continuous fun x ↦ -Real.sin x)
    (fun x ↦ by rw [abs_neg]; exact Real.abs_sin_le_one x) Real.hasDerivAt_cos ω
  change HasDerivAt (fun w ↦ ∫ s in Set.Ici (0 : ℝ), Real.cos (w * s) * g s) _ ω
  convert h using 1; rw [← integral_neg]
  exact setIntegral_congr_fun measurableSet_Ici fun s _ ↦ by ring

theorem hasDerivAt_kernelSin {g : ℝ → ℝ} (hg : HasFiniteMeanDelay g) (ω : ℝ) :
    HasDerivAt (kernelSin g) (∫ s in Set.Ici (0 : ℝ), s * Real.cos (ω * s) * g s) ω :=
  hasDerivAt_kernelTrig hg Real.continuous_sin Real.abs_sin_le_one
    Real.continuous_cos Real.abs_cos_le_one Real.hasDerivAt_sin ω

/-- Derivative and holomorphy of `kernelLaplace` on $\{-\delta < \mathrm{Re}\,z\}$ under an
exponential moment of rate $\delta > 0$. -/
theorem hasDerivAt_kernelLaplace_of_hasExpMoment {g : ℝ → ℝ} {δ : ℝ}
    (hexp : HasExpMoment g δ) {z : ℂ} (hz : -δ < z.re) : HasDerivAt (kernelLaplace g)
      (-∫ s in Set.Ici (0 : ℝ), (s : ℂ) * Complex.exp (-z * s) * (g s : ℂ)) z :=
  hasDerivAt_kernelLaplace_of_exp_bound hexp.pos.le hexp.aestronglyMeasurable hexp.integrableOn hz

theorem differentiableOn_kernelLaplace_of_hasExpMoment {g : ℝ → ℝ} {δ : ℝ}
    (hexp : HasExpMoment g δ) :
    DifferentiableOn ℂ (kernelLaplace g) {z : ℂ | -δ < z.re} := fun _ hz ↦
  (hasDerivAt_kernelLaplace_of_hasExpMoment hexp hz).differentiableAt.differentiableWithinAt

/-- Imaginary-axis derivative identity
$\mathcal{L}(g)'(i\omega) = -\mathcal{S}(g)'(\omega) - i\,\mathcal{C}(g)'(\omega)$. -/
theorem deriv_kernelLaplace_mul_I {g : ℝ → ℝ} {δ : ℝ} (hg : IsDelayDensity g)
    (hexp : HasExpMoment g δ) (ω : ℝ) : deriv (kernelLaplace g) (Complex.I * ω) =
      -((deriv (kernelSin g) ω : ℝ) : ℂ) - Complex.I * ((deriv (kernelCos g) ω : ℝ) : ℂ) := by
  have hfin := hasFiniteMeanDelay_of_hasExpMoment hg hexp
  have hre : -δ < (Complex.I * (ω : ℂ)).re := by
    simpa [Complex.I_mul, Complex.ofReal_re] using neg_lt_zero.mpr hexp.pos
  have hint_trig (φ : ℝ → ℝ) (hφ_cont : Continuous φ) (hφ_le : ∀ x, |φ x| ≤ 1) :
      IntegrableOn (fun s : ℝ ↦ ((s * φ (ω * s) * g s : ℝ) : ℂ)) (Set.Ici 0) := by
    refine (hfin.integrableOn_mul.mono' ((by fun_prop : Continuous fun s : ℝ ↦
      s * φ (ω * s)).aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_).ofReal
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s (hs : 0 ≤ s)
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hs,
      abs_of_nonneg (hg.nonneg hs)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hs (hφ_le _)) (hg.nonneg hs)
  have hsplit : (fun s : ℝ ↦ (s : ℂ) * Complex.exp (-(Complex.I * ω) * s) * (g s : ℂ)) =
      fun s ↦ ((s * Real.cos (ω * s) * g s : ℝ) : ℂ) -
        Complex.I * ((s * Real.sin (ω * s) * g s : ℝ) : ℂ) := by
    ext s; rw [show -(Complex.I * (ω : ℂ)) * (s : ℂ) = ((-(ω * s) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]; push_cast; ring
  rw [(hasDerivAt_kernelLaplace_of_hasExpMoment hexp hre).deriv,
    (hasDerivAt_kernelSin hfin ω).deriv, (hasDerivAt_kernelCos hfin ω).deriv, hsplit,
    integral_sub (hint_trig Real.cos Real.continuous_cos Real.abs_cos_le_one)
      ((hint_trig Real.sin Real.continuous_sin Real.abs_sin_le_one).const_mul Complex.I),
    integral_const_mul, integral_complex_ofReal (f := fun s ↦ s * Real.cos (ω * s) * g s),
    integral_complex_ofReal (f := fun s ↦ s * Real.sin (ω * s) * g s)]
  push_cast; ring

end LaplaceCosSinTransforms

/-! ### 3. Canonical Kernel Families and Sharpness Witnesses -/
section CanonicalKernels

/-- The uniform delay density on $[\tau(1 - \sigma/2), \tau(1 + \sigma/2)]$ and its normalized
unit-mean form on $[1 - \sigma/2, 1 + \sigma/2]$. -/
noncomputable def uniformDelayKernel (σ τ : ℝ) : ℝ → ℝ :=
  (Set.Icc (τ * (1 - σ / 2)) (τ * (1 + σ / 2))).indicator fun _ ↦ 1 / (σ * τ)

lemma uniformDelayKernel_def (σ τ : ℝ) : uniformDelayKernel σ τ =
    (Set.Icc (τ * (1 - σ / 2)) (τ * (1 + σ / 2))).indicator fun _ ↦ 1 / (σ * τ) := rfl

@[simp, grind =] lemma uniformDelayKernel_apply (σ τ s : ℝ) : uniformDelayKernel σ τ s =
    if τ * (1 - σ / 2) ≤ s ∧ s ≤ τ * (1 + σ / 2) then (σ * τ)⁻¹ else 0 := by
  simp only [uniformDelayKernel_def, Set.indicator_apply, Set.mem_Icc, one_div]

/-- Unit-mean normalized uniform delay density supported on $[1 - \sigma/2, 1 + \sigma/2]$. -/
noncomputable def normalizedUniformKernel (σ : ℝ) : ℝ → ℝ :=
  (Set.Icc (1 - σ / 2) (1 + σ / 2)).indicator fun _ ↦ 1 / σ

lemma normalizedUniformKernel_def (σ : ℝ) : normalizedUniformKernel σ =
    (Set.Icc (1 - σ / 2) (1 + σ / 2)).indicator fun _ ↦ 1 / σ := rfl

@[simp, grind =] lemma normalizedUniformKernel_apply (σ s : ℝ) : normalizedUniformKernel σ s =
    if 1 - σ / 2 ≤ s ∧ s ≤ 1 + σ / 2 then σ⁻¹ else 0 := by
  simp only [normalizedUniformKernel_def, Set.indicator_apply, Set.mem_Icc, one_div]

lemma normalizedUniformKernel_eq_uniformDelayKernel_one (σ : ℝ) :
    normalizedUniformKernel σ = uniformDelayKernel σ 1 := by ext s; simp

/-- Density, finite mean delay, mean delay $\tau$, and rescaling for `uniformDelayKernel`. -/
theorem isDelayDensity_uniformDelayKernel {σ τ : ℝ} (hσ₀ : 0 < σ) (hσ₂ : σ < 2) (hτ : 0 < τ) :
    IsDelayDensity (uniformDelayKernel σ τ) := by
  set a : ℝ := τ * (1 - σ / 2); set b : ℝ := τ * (1 + σ / 2)
  have ha : 0 < a := mul_pos hτ (by linarith); have hab : a ≤ b := by dsimp [a, b]; nlinarith
  have hsub : Set.Icc a b ⊆ Set.Ici 0 := fun _ hs ↦ le_trans ha.le hs.1
  refine ⟨fun s _ ↦ ?_, ((integrableOn_const (s := Set.Icc a b) (C := (σ * τ)⁻¹)
    (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc).integrableOn.congr_fun
      (fun s _ ↦ by simp only [uniformDelayKernel_def, one_div, a, b]) measurableSet_Ici, ?_⟩
  · simp only [uniformDelayKernel_apply]; split_ifs <;> positivity
  · rw [uniformDelayKernel_def, setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_right.mpr hsub, setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab,
      show b - a = σ * τ by dsimp [a, b]; ring, one_div, mul_inv_cancel₀ (mul_pos hσ₀ hτ).ne']

theorem hasFiniteMeanDelay_uniformDelayKernel {σ τ : ℝ} (hσ₀ : 0 < σ) (hσ₂ : σ < 2)
    (hτ : 0 < τ) : HasFiniteMeanDelay (uniformDelayKernel σ τ) := by
  have hd := isDelayDensity_uniformDelayKernel hσ₀ hσ₂ hτ
  refine hasFiniteMeanDelay_of_hasExpMoment hd (hasExpMoment_of_support_subset_Icc
    (R := τ * (1 + σ / 2)) (mul_nonneg hτ.le (by linarith)) hd (fun s hs ↦ ?_) one_pos)
  have hn : ¬ (τ * (1 - σ / 2) ≤ s ∧ s ≤ τ * (1 + σ / 2)) := fun h ↦
    hs ⟨le_trans (mul_nonneg hτ.le (by linarith)) h.1, h.2⟩
  simp [hn]

theorem meanDelay_uniformDelayKernel {σ τ : ℝ} (hσ₀ : 0 < σ) (hσ₂ : σ < 2) (hτ : 0 < τ) :
    meanDelay (uniformDelayKernel σ τ) = τ := by
  set a : ℝ := τ * (1 - σ / 2); set b : ℝ := τ * (1 + σ / 2)
  have ha : 0 < a := mul_pos hτ (by linarith); have hab : a ≤ b := by dsimp [a, b]; nlinarith
  have hsub : Set.Icc a b ⊆ Set.Ici 0 := fun _ hs ↦ le_trans ha.le hs.1
  have hEq : (fun s ↦ s * uniformDelayKernel σ τ s) =
      (Set.Icc a b).indicator (fun s ↦ (σ * τ)⁻¹ * s) := by
    ext s; simp only [uniformDelayKernel_apply, Set.indicator_apply, Set.mem_Icc, a, b]
    split_ifs <;> ring
  rw [meanDelay_def, hEq, setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const_mul, integral_id,
    show (b ^ 2 - a ^ 2) / 2 = σ * τ * τ by dsimp [a, b]; ring,
    ← mul_assoc, inv_mul_cancel₀ (mul_pos hσ₀ hτ).ne', one_mul]

@[simp] theorem rescaledKernel_uniformDelayKernel {σ τ : ℝ} (hτ : 0 < τ) :
    rescaledKernel τ (uniformDelayKernel σ τ) = normalizedUniformKernel σ := by
  ext s; simp only [rescaledKernel_apply, uniformDelayKernel_apply, normalizedUniformKernel_apply,
    mul_le_mul_iff_right₀ hτ]
  split_ifs
  · field_simp [hτ.ne']
  · rw [mul_zero]

/-- Properties and Laplace–Fourier transforms of `normalizedUniformKernel`. -/
theorem isDelayDensity_normalizedUniformKernel {σ : ℝ} (hσ₀ : 0 < σ) (hσ₂ : σ < 2) :
    IsDelayDensity (normalizedUniformKernel σ) := by
  rw [normalizedUniformKernel_eq_uniformDelayKernel_one]
  exact isDelayDensity_uniformDelayKernel hσ₀ hσ₂ one_pos

theorem hasFiniteMeanDelay_normalizedUniformKernel {σ : ℝ} (hσ₀ : 0 < σ) (hσ₂ : σ < 2) :
    HasFiniteMeanDelay (normalizedUniformKernel σ) := by
  rw [normalizedUniformKernel_eq_uniformDelayKernel_one]
  exact hasFiniteMeanDelay_uniformDelayKernel hσ₀ hσ₂ one_pos

theorem meanDelay_normalizedUniformKernel {σ : ℝ} (hσ₀ : 0 < σ) (hσ₂ : σ < 2) :
    meanDelay (normalizedUniformKernel σ) = 1 := by
  rw [normalizedUniformKernel_eq_uniformDelayKernel_one]
  exact meanDelay_uniformDelayKernel hσ₀ hσ₂ one_pos

theorem hasExpMoment_normalizedUniformKernel {σ δ : ℝ} (hσ₀ : 0 < σ) (hσ₂ : σ < 2)
    (hδ : 0 < δ) : HasExpMoment (normalizedUniformKernel σ) δ := by
  refine hasExpMoment_of_support_subset_Icc (R := 1 + σ / 2) (by linarith)
    (isDelayDensity_normalizedUniformKernel hσ₀ hσ₂) (fun s hs ↦ ?_) hδ
  have hn : ¬ (1 - σ / 2 ≤ s ∧ s ≤ 1 + σ / 2) := fun h ↦ hs ⟨by linarith, h.2⟩
  simp only [normalizedUniformKernel_apply, ite_eq_right_iff]; exact fun h ↦ absurd h hn

theorem kernelLaplace_normalizedUniformKernel {σ : ℝ} (hσ₀ : 0 < σ) (hσ₂ : σ < 2)
    {z : ℂ} (hz : z ≠ 0) : kernelLaplace (normalizedUniformKernel σ) z =
      2 * Complex.sinh (σ * z / 2) * Complex.exp (-z) / (σ * z) := by
  set a : ℝ := 1 - σ / 2; set b : ℝ := 1 + σ / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hsub : Set.Icc a b ⊆ Set.Ici 0 := fun _ hs ↦ le_trans ha.le hs.1
  have hEq : (fun s : ℝ ↦ Complex.exp (-z * s) * (normalizedUniformKernel σ s : ℂ)) =
      (Set.Icc a b).indicator (fun s ↦ (σ : ℂ)⁻¹ * Complex.exp (-z * s)) := by
    ext s; simp only [normalizedUniformKernel_apply, Set.indicator_apply, Set.mem_Icc, a, b]
    split_ifs <;> simp [mul_comm]
  have hderiv : ∀ s ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ ↦ Complex.exp (-z * t) / (-z))
      (Complex.exp (-z * s)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -z * (t : ℂ)) (-z) s := by
      simpa using (hasDerivAt_id' s).ofReal_comp.const_mul (-z)
    convert h1.cexp.div_const (-z) using 1; rw [mul_div_cancel_right₀ _ (neg_ne_zero.mpr hz)]
  rw [kernelLaplace_def, hEq, setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-z * t)).intervalIntegrable a b)]
  have hsinh : Complex.exp (-z * (a : ℂ)) - Complex.exp (-z * (b : ℂ)) =
      2 * Complex.sinh (σ * z / 2) * Complex.exp (-z) := by
    rw [Complex.sinh, show 2 * ((Complex.exp (σ * z / 2) - Complex.exp (-(σ * z / 2))) / 2) *
        Complex.exp (-z) = Complex.exp (σ * z / 2) * Complex.exp (-z) -
        Complex.exp (-(σ * z / 2)) * Complex.exp (-z) by ring,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> [dsimp [a]; dsimp [b]] <;> push_cast <;> ring
  have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ₀.ne'
  rw [show (σ : ℂ)⁻¹ * (Complex.exp (-z * (b : ℂ)) / (-z) - Complex.exp (-z * (a : ℂ)) / (-z)) =
    (Complex.exp (-z * (a : ℂ)) - Complex.exp (-z * (b : ℂ))) / (σ * z) by
      field_simp [hσC, hz]; ring, hsinh]

private lemma kernelLaplace_normalizedUniformKernel_mul_I {σ : ℝ} (hσ₀ : 0 < σ) (hσ₂ : σ < 2)
    {ω : ℝ} (hω : ω ≠ 0) : kernelLaplace (normalizedUniformKernel σ) (Complex.I * ω) =
      ((2 * Real.cos ω * Real.sin (σ * ω / 2) / (σ * ω) : ℝ) : ℂ) -
        Complex.I * ((2 * Real.sin ω * Real.sin (σ * ω / 2) / (σ * ω) : ℝ) : ℂ) := by
  rw [kernelLaplace_normalizedUniformKernel hσ₀ hσ₂
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω))]
  have hsinh : Complex.sinh ((σ : ℂ) * (Complex.I * (ω : ℂ)) / 2) =
      Complex.I * (Real.sin (σ * ω / 2) : ℂ) := by
    rw [show (σ : ℂ) * (Complex.I * (ω : ℂ)) / 2 = ((σ * ω / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.sinh_mul_I, Complex.ofReal_sin, mul_comm]
  have hexp : Complex.exp (-(Complex.I * (ω : ℂ))) =
      (Real.cos ω : ℂ) - Complex.I * (Real.sin ω : ℂ) := by
    rw [show -(Complex.I * (ω : ℂ)) = ((-ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hsinh, hexp]; push_cast
  have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ₀.ne'
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  field_simp [hσC, hωC, Complex.I_ne_zero]

theorem kernelCos_normalizedUniformKernel {σ : ℝ} (hσ₀ : 0 < σ) (hσ₂ : σ < 2)
    {ω : ℝ} (hω : ω ≠ 0) : kernelCos (normalizedUniformKernel σ) ω =
      2 * Real.cos ω * Real.sin (σ * ω / 2) / (σ * ω) := by
  have h := congrArg Complex.re (kernelLaplace_normalizedUniformKernel_mul_I hσ₀ hσ₂ hω)
  rw [kernelLaplace_mul_I (isDelayDensity_normalizedUniformKernel hσ₀ hσ₂) ω] at h
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, sub_zero, mul_zero] at h; exact h

theorem kernelSin_normalizedUniformKernel {σ : ℝ} (hσ₀ : 0 < σ) (hσ₂ : σ < 2)
    {ω : ℝ} (hω : ω ≠ 0) : kernelSin (normalizedUniformKernel σ) ω =
      2 * Real.sin ω * Real.sin (σ * ω / 2) / (σ * ω) := by
  have h := congrArg Complex.im (kernelLaplace_normalizedUniformKernel_mul_I hσ₀ hσ₂ hω)
  rw [kernelLaplace_mul_I (isDelayDensity_normalizedUniformKernel hσ₀ hσ₂) ω] at h
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_sub] at h; linarith

/-- The Erlang / gamma delay density of order $p \ge 1$ and rate $\gamma > 0$, specializing
`Dynamics.erlangKernel p (p / γ) p`. -/
noncomputable def erlangDelayKernel (p : ℕ) (γ : ℝ) : ℝ → ℝ :=
  erlangKernel p ((p : ℝ) / γ) p

lemma erlangDelayKernel_def (p : ℕ) (γ : ℝ) :
    erlangDelayKernel p γ = erlangKernel p ((p : ℝ) / γ) p := rfl

@[simp, grind =] lemma erlangDelayKernel_apply {p : ℕ} (hp : 1 ≤ p) {γ : ℝ} (hγ : γ ≠ 0)
    (s : ℝ) : erlangDelayKernel p γ s =
    if 0 ≤ s then γ ^ p * s ^ (p - 1) * Real.exp (-γ * s) / (p - 1).factorial else 0 := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_ne : ((p - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [erlangDelayKernel_def, erlangKernel_def]
  split_ifs with hs
  · rw [show -(p : ℝ) * s / ((p : ℝ) / γ) = -γ * s by field_simp [hp_ne, hγ], div_pow]
    field_simp [hp_ne, hγ, hfac_ne]
  · rfl

/-- Unit-mean normalized Erlang / gamma delay density of order $p \ge 1$, specializing
`Dynamics.erlangKernel p 1 p`. -/
noncomputable def normalizedErlangKernel (p : ℕ) : ℝ → ℝ :=
  erlangKernel p 1 p

lemma normalizedErlangKernel_def (p : ℕ) :
    normalizedErlangKernel p = erlangKernel p 1 p := rfl

@[simp, grind =] lemma normalizedErlangKernel_apply (p : ℕ) (s : ℝ) : normalizedErlangKernel p s =
    if 0 ≤ s then (p : ℝ) ^ p * s ^ (p - 1) * Real.exp (-(p : ℝ) * s) / (p - 1).factorial
    else 0 := by
  rw [normalizedErlangKernel_def, erlangKernel_def]
  split_ifs with hs
  · simp [div_eq_mul_inv]; ring
  · rfl

lemma normalizedErlangKernel_eq_erlangDelayKernel {p : ℕ} (hp : 1 ≤ p) :
    normalizedErlangKernel p = erlangDelayKernel p p := by
  rw [normalizedErlangKernel_def, erlangDelayKernel_def,
    div_self (Nat.cast_ne_zero.mpr (by omega))]

/-- Identification of `erlangDelayKernel p γ` with `ProbabilityTheory.gammaPDFReal p γ`. -/
theorem erlangDelayKernel_eq_gammaPDFReal {p : ℕ} (hp : 1 ≤ p) {γ : ℝ} (hγ : 0 < γ) (s : ℝ) :
    erlangDelayKernel p γ s = ProbabilityTheory.gammaPDFReal (p : ℝ) γ s := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [erlangDelayKernel_def, erlangKernel_eq_gammaPDFReal hp hp (div_pos (Nat.cast_pos.mpr hp) hγ)]
  congr 1; field_simp [hp_ne, hγ.ne']

private lemma erlang_integrableOn_and_integral (c r : ℝ) (n : ℕ) (hr : 0 < r) (f : ℝ → ℝ)
    (hcongr : Set.EqOn f (fun s ↦ c * (s ^ n * Real.exp (-(r * s)))) (Set.Ioi 0)) :
    IntegrableOn f (Set.Ici 0) ∧
      ∫ s in Set.Ici (0 : ℝ), f s = c * ((n.factorial : ℝ) / r ^ (n + 1)) :=
  ⟨by rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n hr).const_mul c).congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ (hcongr hs).symm),
   by rw [integral_Ici_eq_integral_Ioi, setIntegral_congr_fun measurableSet_Ioi hcongr,
        integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi n hr]⟩

private lemma erlang_mul_eqOn {p : ℕ} (hp : 1 ≤ p) {γ : ℝ} (hγ : γ ≠ 0) :
    Set.EqOn (fun s ↦ s * erlangDelayKernel p γ s)
      (fun s ↦ (γ ^ p / (p - 1).factorial) * (s ^ p * Real.exp (-(γ * s)))) (Set.Ioi 0) :=
  fun s hs ↦ by
    dsimp only; simp only [erlangDelayKernel_apply hp hγ, hs.le, ↓reduceIte, neg_mul]
    rw [show s * (γ ^ p * s ^ (p - 1) * Real.exp (-(γ * s)) / ↑(p - 1).factorial) =
      (γ ^ p / ↑(p - 1).factorial) * ((s * s ^ (p - 1)) * Real.exp (-(γ * s))) by ring,
      ← pow_succ', Nat.sub_add_cancel hp]

/-- Density, finite mean delay, mean delay $p / \gamma$, and rescaling for `erlangDelayKernel`. -/
theorem isDelayDensity_erlangDelayKernel {p : ℕ} (hp : 1 ≤ p) {γ : ℝ} (hγ : 0 < γ) :
    IsDelayDensity (erlangDelayKernel p γ) :=
  (isTimeDelayKernel_erlangKernel hp hp (div_pos (Nat.cast_pos.mpr hp) hγ)).isDelayDensity

theorem hasFiniteMeanDelay_erlangDelayKernel {p : ℕ} (hp : 1 ≤ p) {γ : ℝ} (hγ : 0 < γ) :
    HasFiniteMeanDelay (erlangDelayKernel p γ) :=
  ⟨isDelayDensity_erlangDelayKernel hp hγ, (erlang_integrableOn_and_integral
    (γ ^ p / (p - 1).factorial) γ p hγ _ (erlang_mul_eqOn hp hγ.ne')).1⟩

theorem meanDelay_erlangDelayKernel {p : ℕ} (hp : 1 ≤ p) {γ : ℝ} (hγ : 0 < γ) :
    meanDelay (erlangDelayKernel p γ) = (p : ℝ) / γ := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [erlangDelayKernel_def, meanDelay_eq_delayKernelMean,
    delayKernelMean_erlangKernel hp hp (div_pos (Nat.cast_pos.mpr hp) hγ)]
  field_simp [hp_ne, hγ.ne']

@[simp] theorem rescaledKernel_erlangDelayKernel {p : ℕ} (hp : 1 ≤ p) {γ : ℝ} (hγ : 0 < γ) :
    rescaledKernel ((p : ℝ) / γ) (erlangDelayKernel p γ) = normalizedErlangKernel p := by
  have hτ : 0 < (p : ℝ) / γ := div_pos (Nat.cast_pos.mpr hp) hγ
  ext s; simp only [rescaledKernel_apply, erlangDelayKernel_apply hp hγ.ne',
    normalizedErlangKernel_apply, mul_nonneg_iff_of_pos_left hτ]
  split_ifs
  · have hpow : ((p : ℝ) / γ) ^ p = ((p : ℝ) / γ) * ((p : ℝ) / γ) ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp]
    calc (p : ℝ) / γ * (γ ^ p * ((p : ℝ) / γ * s) ^ (p - 1) *
          Real.exp (-γ * ((p : ℝ) / γ * s)) / ↑(p - 1).factorial)
        = (((p : ℝ) / γ) * ((p : ℝ) / γ) ^ (p - 1) * γ ^ p) * s ^ (p - 1) *
            Real.exp (-(γ * ((p : ℝ) / γ) * s)) / ↑(p - 1).factorial := by
          rw [mul_pow, show -γ * ((p : ℝ) / γ * s) = -(γ * ((p : ℝ) / γ) * s) by ring]; ring
      _ = (p : ℝ) ^ p * s ^ (p - 1) * Real.exp (-(p : ℝ) * s) / ↑(p - 1).factorial := by
          rw [← hpow, div_pow, div_mul_cancel₀ _ (pow_ne_zero p hγ.ne'), mul_div_cancel₀ _ hγ.ne',
            neg_mul]
  · rw [mul_zero]

/-- Properties and exponential moment of `normalizedErlangKernel`. -/
theorem isDelayDensity_normalizedErlangKernel {p : ℕ} (hp : 1 ≤ p) :
    IsDelayDensity (normalizedErlangKernel p) := by
  rw [normalizedErlangKernel_eq_erlangDelayKernel hp]
  exact isDelayDensity_erlangDelayKernel hp (Nat.cast_pos.mpr hp)

theorem hasFiniteMeanDelay_normalizedErlangKernel {p : ℕ} (hp : 1 ≤ p) :
    HasFiniteMeanDelay (normalizedErlangKernel p) := by
  rw [normalizedErlangKernel_eq_erlangDelayKernel hp]
  exact hasFiniteMeanDelay_erlangDelayKernel hp (Nat.cast_pos.mpr hp)

theorem meanDelay_normalizedErlangKernel {p : ℕ} (hp : 1 ≤ p) :
    meanDelay (normalizedErlangKernel p) = 1 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  rw [normalizedErlangKernel_eq_erlangDelayKernel hp, meanDelay_erlangDelayKernel hp hp_pos,
    div_self hp_pos.ne']

theorem hasExpMoment_normalizedErlangKernel {p : ℕ} (hp : 1 ≤ p) :
    HasExpMoment (normalizedErlangKernel p) ((p : ℝ) / 2) := by
  have hhalf : 0 < (p : ℝ) / 2 := half_pos (Nat.cast_pos.mpr hp)
  have h := erlang_integrableOn_and_integral ((p : ℝ) ^ p / (p - 1).factorial) ((p : ℝ) / 2)
    (p - 1) hhalf (fun s ↦ Real.exp ((p : ℝ) / 2 * s) * |normalizedErlangKernel p s|)
    fun s hs ↦ by
      dsimp only; rw [abs_of_nonneg ((isDelayDensity_normalizedErlangKernel hp).nonneg hs.le)]
      simp only [normalizedErlangKernel_apply, hs.le, ↓reduceIte]
      have hexp : Real.exp ((p : ℝ) / 2 * s) * Real.exp (-(p : ℝ) * s) =
          Real.exp (-((p : ℝ) / 2 * s)) := by rw [← Real.exp_add]; congr 1; ring
      calc Real.exp ((p : ℝ) / 2 * s) *
            ((p : ℝ) ^ p * s ^ (p - 1) * Real.exp (-(p : ℝ) * s) / ↑(p - 1).factorial)
          = ((p : ℝ) ^ p / ↑(p - 1).factorial) *
              (s ^ (p - 1) * (Real.exp ((p : ℝ) / 2 * s) * Real.exp (-(p : ℝ) * s))) := by ring
        _ = _ := by rw [hexp]
  exact ⟨hhalf, (isDelayDensity_normalizedErlangKernel hp).aestronglyMeasurable, h.1⟩

private lemma integral_pow_mul_cexp_neg_mul_Ioi :
    ∀ (n : ℕ) {w : ℂ}, 0 < w.re →
      ∫ s in Set.Ioi (0 : ℝ), (s : ℂ) ^ n * Complex.exp (-w * s) = (n.factorial : ℂ) / w ^ (n + 1)
  | 0, w, hw => by
    have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
    simpa [hw0] using integral_exp_mul_complex_Ioi (a := -w) (by simpa using hw) 0
  | n + 1, w₀, hw₀ => by
    let r : ℝ := w₀.re / 2; have hr : 0 < r := half_pos hw₀
    let g : ℝ → ℝ := fun s ↦ s ^ n * Real.exp (-(r * s))
    have hg_int : IntegrableOn (fun s ↦ Real.exp ((r / 2) * s) * |g s|) (Set.Ici 0) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      refine (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n (half_pos hr)).congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_)
      dsimp only [g]; rw [abs_of_nonneg (mul_nonneg (pow_nonneg hs.le n) (Real.exp_pos _).le)]
      rw [show Real.exp (r / 2 * s) * (s ^ n * Real.exp (-(r * s))) =
          s ^ n * (Real.exp (r / 2 * s) * Real.exp (-(r * s))) by ring, ← Real.exp_add]
      congr 2; ring
    have hz₀ : -(r / 2) < (w₀ - (r : ℂ)).re := by
      rw [Complex.sub_re, Complex.ofReal_re]; dsimp only [r] at *; linarith
    have hF_deriv : HasDerivAt (fun w : ℂ ↦ kernelLaplace g (w - (r : ℂ)))
        ((-∫ s in Set.Ici (0 : ℝ), (s : ℂ) * Complex.exp (-(w₀ - (r : ℂ)) * s) *
          (g s : ℂ)) * 1) w₀ := by
      simpa only [Function.comp_def] using (hasDerivAt_kernelLaplace_of_exp_bound (half_pos hr).le
        (by fun_prop : Continuous g).aestronglyMeasurable hg_int hz₀).comp w₀
          ((hasDerivAt_id' w₀).sub_const (r : ℂ))
    have hcongr_val : ∀ w : ℂ, kernelLaplace g (w - (r : ℂ)) =
        ∫ s in Set.Ioi (0 : ℝ), (s : ℂ) ^ n * Complex.exp (-w * s) := fun w ↦ by
      rw [kernelLaplace_def, integral_Ici_eq_integral_Ioi]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      dsimp only [g]; push_cast
      rw [show Complex.exp (-(w - (r : ℂ)) * (s : ℂ)) * ((s : ℂ) ^ n *
          Complex.exp (-((r : ℂ) * (s : ℂ)))) = (s : ℂ) ^ n *
          (Complex.exp (-(w - (r : ℂ)) * (s : ℂ)) * Complex.exp (-((r : ℂ) * (s : ℂ)))) by ring,
        ← Complex.exp_add]; congr 2; ring
    have hEq : (fun w : ℂ ↦ kernelLaplace g (w - (r : ℂ))) =ᶠ[𝓝 w₀]
        fun w : ℂ ↦ (n.factorial : ℂ) / w ^ (n + 1) := by
      filter_upwards [Metric.ball_mem_nhds w₀ hr] with w hw
      have hwre : 0 < w.re := by
        have hd : |w.re - w₀.re| < r := (Complex.abs_re_le_norm (w - w₀)).trans_lt
          (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
        dsimp only [r] at *; linarith [(abs_lt.mp hd).1]
      rw [hcongr_val w, integral_pow_mul_cexp_neg_mul_Ioi n hwre]
    have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by simp [h0] at hw₀
    have hG_deriv : HasDerivAt (fun w : ℂ ↦ (n.factorial : ℂ) / w ^ (n + 1))
        (-(((n + 1).factorial : ℂ) / w₀ ^ (n + 2))) w₀ := by
      have hinv := ((hasDerivAt_pow (n + 1) w₀).fun_inv (pow_ne_zero (n + 1) hw₀_ne)).const_mul
        (n.factorial : ℂ)
      convert hinv using 1
      · ext w; rw [div_eq_mul_inv]
      · rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
          show (w₀ ^ (n + 1)) ^ 2 = w₀ ^ n * w₀ ^ (n + 2) by ring]; field_simp [hw₀_ne]
    have huniq := (hF_deriv.congr_of_eventuallyEq hEq.symm).unique hG_deriv
    have hIntEq : (-∫ s in Set.Ici (0 : ℝ), (s : ℂ) * Complex.exp (-(w₀ - (r : ℂ)) * s) *
        (g s : ℂ)) * 1 = -(∫ s in Set.Ioi (0 : ℝ), (s : ℂ) ^ (n + 1) * Complex.exp (-w₀ * s)) := by
      rw [mul_one, integral_Ici_eq_integral_Ioi]; congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      dsimp only [g]; push_cast
      rw [show (s : ℂ) * Complex.exp (-(w₀ - (r : ℂ)) * (s : ℂ)) * ((s : ℂ) ^ n *
          Complex.exp (-((r : ℂ) * (s : ℂ)))) = ((s : ℂ) * (s : ℂ) ^ n) *
          (Complex.exp (-(w₀ - (r : ℂ)) * (s : ℂ)) * Complex.exp (-((r : ℂ) * (s : ℂ)))) by ring,
        ← Complex.exp_add, ← pow_succ']; congr 2; ring
    rw [hIntEq] at huniq; exact neg_inj.mp huniq

/-- Closed-form Laplace transform of `normalizedErlangKernel p` on $\mathrm{Re}\,z > -p$. -/
theorem kernelLaplace_normalizedErlangKernel {p : ℕ} (hp : 1 ≤ p)
    {z : ℂ} (hz : -(p : ℝ) < z.re) :
    kernelLaplace (normalizedErlangKernel p) z = ((p : ℂ) / (z + (p : ℂ))) ^ p := by
  have hfac : ((p - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hw : 0 < (z + (p : ℂ)).re := by rw [Complex.add_re, Complex.natCast_re]; linarith
  have hcongr : Set.EqOn (fun s : ℝ ↦ Complex.exp (-z * s) * (normalizedErlangKernel p s : ℂ))
      (fun s : ℝ ↦ ((p : ℂ) ^ p / ((p - 1).factorial : ℂ)) *
        ((s : ℂ) ^ (p - 1) * Complex.exp (-(z + (p : ℂ)) * s))) (Set.Ioi 0) :=
    fun s (hs : 0 < s) ↦ by
      dsimp only; simp only [normalizedErlangKernel_apply, hs.le, ↓reduceIte]; push_cast
      have hexp : Complex.exp (-z * (s : ℂ)) * Complex.exp (-(p : ℂ) * (s : ℂ)) =
          Complex.exp (-(z + (p : ℂ)) * (s : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
      calc Complex.exp (-z * (s : ℂ)) * (((p : ℂ) ^ p * (s : ℂ) ^ (p - 1) *
            Complex.exp (-(p : ℂ) * (s : ℂ))) / ↑(p - 1).factorial)
          = ((p : ℂ) ^ p / ↑(p - 1).factorial) * ((s : ℂ) ^ (p - 1) *
              (Complex.exp (-z * (s : ℂ)) * Complex.exp (-(p : ℂ) * (s : ℂ)))) := by ring
        _ = _ := by rw [hexp]
  rw [kernelLaplace_def, integral_Ici_eq_integral_Ioi,
    setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_pow_mul_cexp_neg_mul_Ioi (p - 1) hw, Nat.sub_add_cancel hp, div_pow]
  field_simp [hfac]

private lemma kernelLaplace_normalizedErlangKernel_mul_I {p : ℕ} (hp : 1 ≤ p) (ω : ℝ) :
    kernelLaplace (normalizedErlangKernel p) (Complex.I * ω) =
      (((1 + ω ^ 2 / (p : ℝ) ^ 2) ^ (-(p : ℤ)) : ℝ) : ℂ) *
        (1 - Complex.I * (ω : ℂ) / (p : ℂ)) ^ p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hre : -(p : ℝ) < (Complex.I * (ω : ℂ)).re := by
    simpa [Complex.I_mul, Complex.ofReal_re] using hp_pos
  have hdenom : (1 + ω ^ 2 / (p : ℝ) ^ 2 : ℝ) ≠ 0 := by positivity
  have h2 : (Complex.I * (ω : ℂ) + (p : ℂ)) ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.I_mul, Complex.ofReal_re, Complex.ofReal_im, neg_zero,
      zero_add, Complex.natCast_re, Complex.zero_re] at this; linarith
  have h1 : (Complex.I * (ω : ℂ) + (p : ℂ)) * (1 - Complex.I * (ω : ℂ) / (p : ℂ)) =
      (p : ℂ) * ((1 + ω ^ 2 / (p : ℝ) ^ 2 : ℝ) : ℂ) := by
    push_cast; field_simp [hpC]; linear_combination -(ω : ℂ) ^ 2 * Complex.I_sq
  have h3 : ((1 + ω ^ 2 / (p : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdenom
  have hbase : (p : ℂ) / (Complex.I * (ω : ℂ) + (p : ℂ)) =
      (((1 + ω ^ 2 / (p : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * (1 - Complex.I * (ω : ℂ) / (p : ℂ)) := by
    rw [Complex.ofReal_inv, inv_mul_eq_div, div_eq_div_iff h2 h3]; linear_combination h1.symm
  rw [kernelLaplace_normalizedErlangKernel hp hre, hbase, mul_pow, ← Complex.ofReal_pow,
    zpow_neg, zpow_natCast, inv_pow]

/-- Trigonometric-polynomial cosine and sine formulas for `normalizedErlangKernel p`. -/
theorem kernelCos_normalizedErlangKernel {p : ℕ} (hp : 1 ≤ p) (ω : ℝ) :
    kernelCos (normalizedErlangKernel p) ω =
      (1 + ω ^ 2 / (p : ℝ) ^ 2) ^ (-(p : ℤ)) * ((1 - Complex.I * (ω : ℂ) / (p : ℂ)) ^ p).re := by
  have h := congrArg Complex.re (kernelLaplace_normalizedErlangKernel_mul_I hp ω)
  rw [kernelLaplace_mul_I (isDelayDensity_normalizedErlangKernel hp) ω] at h
  simpa only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, sub_zero, mul_zero, add_zero] using h

theorem kernelSin_normalizedErlangKernel {p : ℕ} (hp : 1 ≤ p) (ω : ℝ) :
    kernelSin (normalizedErlangKernel p) ω =
      -(1 + ω ^ 2 / (p : ℝ) ^ 2) ^ (-(p : ℤ)) * ((1 - Complex.I * (ω : ℂ) / (p : ℂ)) ^ p).im := by
  have h := congrArg Complex.im (kernelLaplace_normalizedErlangKernel_mul_I hp ω)
  rw [kernelLaplace_mul_I (isDelayDensity_normalizedErlangKernel hp) ω] at h
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, add_zero, zero_sub] at h; linarith

private lemma sum_range_even_add_odd {α : Type*} [AddCommMonoid α] {p : ℕ} (hp : 1 ≤ p)
    (f : ℕ → α) : ∑ k ∈ Finset.range (p + 1), f k =
      (∑ j ∈ Finset.range (p / 2 + 1), f (2 * j)) +
        ∑ j ∈ Finset.range ((p - 1) / 2 + 1), f (2 * j + 1) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (p + 1)) (fun k ↦ k % 2 = 0)]
  congr 1
  · refine Finset.sum_bij (fun k _ ↦ k / 2) (fun k hk ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_)
      (fun j hj ↦ ⟨2 * j, ?_, by omega⟩) (fun k hk ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_range] at hk; exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_filter] at ha₁ ha₂; omega
    · rw [Finset.mem_filter, Finset.mem_range]; rw [Finset.mem_range] at hj
      exact ⟨by omega, by omega⟩
    · rw [Finset.mem_filter] at hk; exact congrArg f (by omega)
  · refine Finset.sum_bij (fun k _ ↦ (k - 1) / 2) (fun k hk ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_)
      (fun j hj ↦ ⟨2 * j + 1, ?_, by omega⟩) (fun k hk ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_range] at hk; exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_filter] at ha₁ ha₂; omega
    · rw [Finset.mem_filter, Finset.mem_range]; rw [Finset.mem_range] at hj
      exact ⟨by omega, by omega⟩
    · rw [Finset.mem_filter] at hk; exact congrArg f (by omega)

private lemma neg_I_mul_ofReal_pow_even (x : ℝ) (j : ℕ) :
    (-Complex.I * (x : ℂ)) ^ (2 * j) = (((-1 : ℝ) ^ j * x ^ (2 * j) : ℝ) : ℂ) := by
  rw [mul_pow, pow_mul, neg_sq, Complex.I_sq, ← Complex.ofReal_pow]; push_cast; ring

private lemma neg_I_mul_ofReal_pow_odd (x : ℝ) (j : ℕ) : (-Complex.I * (x : ℂ)) ^ (2 * j + 1) =
    -((( (-1 : ℝ) ^ j * x ^ (2 * j + 1) : ℝ) : ℂ) * Complex.I) := by
  rw [pow_succ, neg_I_mul_ofReal_pow_even]; push_cast; ring

/-- Finite even and odd binomial sum expansions for `kernelCos` and `kernelSin` of
`normalizedErlangKernel p`. -/
theorem kernelCos_normalizedErlangKernel_sum {p : ℕ} (hp : 1 ≤ p) (ω : ℝ) :
    kernelCos (normalizedErlangKernel p) ω =
      (1 + ω ^ 2 / (p : ℝ) ^ 2) ^ (-(p : ℤ)) * ∑ j ∈ Finset.range (p / 2 + 1),
        (p.choose (2 * j) : ℝ) * (-1 : ℝ) ^ j * ω ^ (2 * j) / (p : ℝ) ^ (2 * j) := by
  rw [kernelCos_normalizedErlangKernel hp ω]; congr 1
  rw [show 1 - Complex.I * (ω : ℂ) / (p : ℂ) = (-Complex.I * ((ω / p : ℝ) : ℂ)) + 1 by
    push_cast; ring, add_pow]
  simp only [one_pow, mul_one, sum_range_even_add_odd hp, Complex.add_re, Complex.re_sum]
  have hodd : ∑ j ∈ Finset.range ((p - 1) / 2 + 1),
      ((-Complex.I * ((ω / p : ℝ) : ℂ)) ^ (2 * j + 1) * (p.choose (2 * j + 1) : ℂ)).re = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [neg_I_mul_ofReal_pow_odd]
      simp only [← Complex.ofReal_natCast, neg_mul, Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
        zero_mul, neg_zero]
  rw [hodd, add_zero]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [neg_I_mul_ofReal_pow_even]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re, div_pow]; ring

theorem kernelSin_normalizedErlangKernel_sum {p : ℕ} (hp : 1 ≤ p) (ω : ℝ) :
    kernelSin (normalizedErlangKernel p) ω =
      (1 + ω ^ 2 / (p : ℝ) ^ 2) ^ (-(p : ℤ)) * ∑ j ∈ Finset.range ((p - 1) / 2 + 1),
        (p.choose (2 * j + 1) : ℝ) * (-1 : ℝ) ^ j * ω ^ (2 * j + 1) / (p : ℝ) ^ (2 * j + 1) := by
  rw [kernelSin_normalizedErlangKernel hp ω, neg_mul]
  rw [show 1 - Complex.I * (ω : ℂ) / (p : ℂ) = (-Complex.I * ((ω / p : ℝ) : ℂ)) + 1 by
    push_cast; ring, add_pow]
  simp only [one_pow, mul_one, sum_range_even_add_odd hp, Complex.add_im, Complex.im_sum]
  have heven : ∑ j ∈ Finset.range (p / 2 + 1),
      ((-Complex.I * ((ω / p : ℝ) : ℂ)) ^ (2 * j) * (p.choose (2 * j) : ℂ)).im = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [neg_I_mul_ofReal_pow_even]
      simp [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_im]
  rw [heven, zero_add, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [neg_I_mul_ofReal_pow_odd]
  simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im, add_zero, mul_zero,
    neg_neg, div_pow]; ring

/-- Explicit rational cosine and sine transforms of `normalizedErlangKernel` for $p = 1, 2, 3$. -/
theorem kernelCos_normalizedErlangKernel_one (ω : ℝ) :
    kernelCos (normalizedErlangKernel 1) ω = 1 / (1 + ω ^ 2) := by
  rw [kernelCos_normalizedErlangKernel_sum (by norm_num) ω]
  norm_num [Finset.sum_range_one, zpow_neg, zpow_one]

theorem kernelSin_normalizedErlangKernel_one (ω : ℝ) :
    kernelSin (normalizedErlangKernel 1) ω = ω / (1 + ω ^ 2) := by
  rw [kernelSin_normalizedErlangKernel_sum (by norm_num) ω]
  norm_num [Finset.sum_range_one, zpow_neg, zpow_one]; ring

theorem kernelCos_normalizedErlangKernel_two (ω : ℝ) :
    kernelCos (normalizedErlangKernel 2) ω = (1 - ω ^ 2 / 4) / (1 + ω ^ 2 / 4) ^ 2 := by
  rw [kernelCos_normalizedErlangKernel_sum (by norm_num) ω]
  norm_num [Finset.sum_range_succ, zpow_neg]; ring

theorem kernelSin_normalizedErlangKernel_two (ω : ℝ) :
    kernelSin (normalizedErlangKernel 2) ω = ω / (1 + ω ^ 2 / 4) ^ 2 := by
  rw [kernelSin_normalizedErlangKernel_sum (by norm_num) ω]
  norm_num [Finset.sum_range_one, zpow_neg]; ring

theorem kernelCos_normalizedErlangKernel_three (ω : ℝ) :
    kernelCos (normalizedErlangKernel 3) ω = (1 - ω ^ 2 / 3) / (1 + ω ^ 2 / 9) ^ 3 := by
  rw [kernelCos_normalizedErlangKernel_sum (by norm_num) ω]
  norm_num [Finset.sum_range_succ, zpow_neg]; ring

theorem kernelSin_normalizedErlangKernel_three (ω : ℝ) :
    kernelSin (normalizedErlangKernel 3) ω = ω * (1 - ω ^ 2 / 27) / (1 + ω ^ 2 / 9) ^ 3 := by
  rw [kernelSin_normalizedErlangKernel_sum (by norm_num) ω]
  norm_num [Finset.sum_range_succ, zpow_neg]; ring

/-- Boundary sharpness witnesses: $\gamma = 0$ and $\sigma = 0$ fail `IsDelayDensity`. -/
theorem not_isDelayDensity_erlangDelayKernel_zero_rate {p : ℕ} (hp : 1 ≤ p) :
    ¬ IsDelayDensity (erlangDelayKernel p 0) := fun h ↦ by
  have hzero : ∀ s ∈ Set.Ici (0 : ℝ), erlangDelayKernel p 0 s = 0 := fun s _ ↦ by
    rw [erlangDelayKernel_def, div_zero, erlangKernel_def]; simp [zero_pow (by omega : p ≠ 0)]
  linarith [setIntegral_eq_zero_of_forall_eq_zero (μ := volume) hzero, h.integral_eq_one]

theorem not_isDelayDensity_uniformDelayKernel_zero_width (τ : ℝ) :
    ¬ IsDelayDensity (uniformDelayKernel 0 τ) := fun h ↦ by
  have hzero : ∀ s ∈ Set.Ici (0 : ℝ), uniformDelayKernel 0 τ s = 0 := fun s _ ↦ by
    simp only [uniformDelayKernel_apply, zero_mul, inv_zero, ite_self]
  linarith [setIntegral_eq_zero_of_forall_eq_zero (μ := volume) hzero, h.integral_eq_one]

private lemma integrableOn_and_integral_Ici_one_rpow (c q : ℝ) (hq : q < -1) :
    IntegrableOn ((Set.Ici (1 : ℝ)).indicator fun s ↦ c * s ^ q) (Set.Ici 0) ∧
      ∫ s in Set.Ici (0 : ℝ), (Set.Ici (1 : ℝ)).indicator (fun s ↦ c * s ^ q) s =
        -c / (q + 1) := by
  have hsub : Set.Ioi (1 : ℝ) ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi zero_le_one
  have hIoi : IntegrableOn (fun s : ℝ ↦ c * s ^ q) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt hq zero_lt_one).const_mul c
  have hne : ∀ᵐ s : ℝ, s ≠ 1 := ae_iff.mpr (by simp)
  have hae : (Set.Ici (1 : ℝ)).indicator (fun s ↦ c * s ^ q) =ᵐ[volume.restrict (Set.Ioi 0)]
      (Set.Ioi (1 : ℝ)).indicator (fun s ↦ c * s ^ q) := by
    filter_upwards [ae_restrict_of_ae hne] with s hs
    have hiff : 1 ≤ s ↔ 1 < s := ⟨fun hle ↦ lt_of_le_of_ne hle hs.symm, le_of_lt⟩
    simp only [Set.indicator_apply, Set.mem_Ici, Set.mem_Ioi, hiff]
  have hint_Ioi : IntegrableOn ((Set.Ioi (1 : ℝ)).indicator fun s : ℝ ↦ c * s ^ q) (Set.Ioi 0) := by
    rw [integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet, Set.inter_eq_left.mpr hsub]
    exact hIoi
  refine ⟨by rw [integrableOn_Ici_iff_integrableOn_Ioi]; exact hint_Ioi.congr hae.symm,
    by rw [integral_Ici_eq_integral_Ioi, integral_congr_ae hae,
         setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr hsub, integral_const_mul,
         integral_Ioi_rpow_of_lt hq zero_lt_one, Real.one_rpow]; ring⟩

/-- Separation witness: $\mathbf{1}_{[1, \infty)}(s)\,s^{-2}$ is a delay density without finite
mean delay. -/
theorem isDelayDensity_pareto_not_hasFiniteMeanDelay :
    let g : ℝ → ℝ := (Set.Ici (1 : ℝ)).indicator fun s ↦ s ^ (-2 : ℝ)
    IsDelayDensity g ∧ ¬ HasFiniteMeanDelay g := by
  intro g; have hp := integrableOn_and_integral_Ici_one_rpow 1 (-2) (by norm_num)
  have hdens : IsDelayDensity g := ⟨fun s _ ↦ by
    dsimp [g]; rw [Set.indicator_apply]; split_ifs with h
    · exact Real.rpow_nonneg (by linarith [Set.mem_Ici.mp h]) _
    · exact le_rfl,
    by simpa only [one_mul] using hp.1,
    by simpa only [one_mul] using hp.2.trans (by norm_num)⟩
  refine ⟨hdens, fun hfin ↦ ?_⟩
  have hrpow : IntegrableOn (fun s : ℝ ↦ s ^ (-1 : ℝ)) (Set.Ioi 1) := by
    refine (hfin.integrableOn_mul.mono (Ioi_subset_Ici zero_le_one) le_rfl).congr_fun
      (fun s (hs : 1 < s) ↦ ?_) measurableSet_Ioi
    dsimp only [g]; rw [Set.indicator_of_mem (Set.mem_Ici.mpr hs.le),
      show s * s ^ (-2 : ℝ) = s ^ (1 : ℝ) * s ^ (-2 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add (lt_trans zero_lt_one hs)]; norm_num
  rw [integrableOn_Ioi_rpow_iff zero_lt_one] at hrpow; norm_num at hrpow

/-- Separation witness: $2\,\mathbf{1}_{[1, \infty)}(s)\,s^{-3}$ has finite mean delay $2$, yet
fails `HasExpMoment` for every $\delta > 0$. -/
theorem hasFiniteMeanDelay_pareto_not_hasExpMoment :
    let g : ℝ → ℝ := (Set.Ici (1 : ℝ)).indicator fun s ↦ 2 * s ^ (-3 : ℝ)
    HasFiniteMeanDelay g ∧ meanDelay g = 2 ∧ ∀ δ > 0, ¬ HasExpMoment g δ := by
  intro g
  have hp3 := integrableOn_and_integral_Ici_one_rpow 2 (-3) (by norm_num)
  have hp2 := integrableOn_and_integral_Ici_one_rpow 2 (-2) (by norm_num)
  have hmul_eq : (fun s : ℝ ↦ s * g s) = (Set.Ici (1 : ℝ)).indicator fun s ↦ 2 * s ^ (-2 : ℝ) := by
    ext s; simp only [g, Set.indicator_apply, Set.mem_Ici]; split_ifs with h
    · rw [show s * (2 * s ^ (-3 : ℝ)) = 2 * (s ^ (1 : ℝ) * s ^ (-3 : ℝ)) by
        rw [Real.rpow_one]; ring, ← Real.rpow_add (lt_of_lt_of_le zero_lt_one h)]; norm_num
    · rw [mul_zero]
  have hdens : IsDelayDensity g := ⟨fun s _ ↦ by
    dsimp [g]; rw [Set.indicator_apply]; split_ifs with h
    · exact mul_nonneg zero_le_two (Real.rpow_nonneg (by linarith [Set.mem_Ici.mp h]) _)
    · exact le_rfl, hp3.1, by simpa only [g] using hp3.2.trans (by norm_num)⟩
  refine ⟨⟨hdens, by rw [hmul_eq]; exact hp2.1⟩,
    by rw [meanDelay_def, hmul_eq, hp2.2]; norm_num, fun δ hδ hexp ↦ ?_⟩
  have htend : Tendsto (fun s : ℝ ↦ Real.exp (δ * s) * (2 * s ^ (-3 : ℝ))) atTop atTop := by
    refine (((Real.tendsto_exp_div_pow_atTop 3).comp
      (tendsto_const_nhds.pos_mul_atTop hδ tendsto_id)).const_mul_atTop
        (by positivity : 0 < 2 * δ ^ 3)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    simp only [Function.comp_apply, id_eq, mul_pow]
    rw [Real.rpow_neg hs.le, ← div_eq_mul_inv, show s ^ (3 : ℝ) = s ^ (3 : ℕ) by norm_cast]
    field_simp [hδ.ne', hs.ne']
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (htend.eventually_ge_atTop 1)
  let M : ℝ := max 1 M₀; have hM1 : 1 ≤ M := le_max_left 1 M₀
  have hsub' : Set.Ici M ⊆ {s : ℝ | 1 ≤ Real.exp (δ * s) * |g s|} := fun s hs ↦ by
    change 1 ≤ Real.exp (δ * s) * |g s|
    have h1s : 1 ≤ s := le_trans hM1 hs
    rw [abs_of_nonneg (hdens.nonneg (le_trans zero_le_one h1s))]
    simpa only [g, Set.indicator_of_mem (Set.mem_Ici.mpr h1s)] using
      hM₀ s (le_trans (le_max_right 1 M₀) hs)
  have hfin_meas : (volume.restrict (Set.Ici 0)) (Set.Ici M) < ⊤ :=
    lt_of_le_of_lt (measure_mono hsub') (by
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_abs] using
        hexp.integrableOn.measure_ge_lt_top (ε := 1) one_pos)
  rw [Measure.restrict_apply measurableSet_Ici,
    Set.inter_eq_left.mpr (Ici_subset_Ici.mpr (le_trans zero_le_one hM1)), Real.volume_Ici]
    at hfin_meas
  exact absurd hfin_meas (lt_irrefl ⊤)

end CanonicalKernels

end Dynamics
