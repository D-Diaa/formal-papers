module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Data.Finsupp.Encodable
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Normed.Module.WeakDual.Basic
import TauCeti.Analysis.Normed.Module.WeakDual.Metric
import TauCeti.MeasureTheory.Function.L1Space.Dual
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Parameterized Radon Measure Families and Weak-Star Sequential Compactness

Let $(\Omega, \mu)$ be a finite measure space and $K$ be a compact topological space equipped
with a Borel $\sigma$-algebra. A parameterized family of nonnegative finite regular Borel
measures $\nu : \Omega \to \mathcal{M}_+(K)$ with uniformly bounded total mass
$\nu_\omega(K) \le M$ and measurable scalar pairings $\omega \mapsto \int_K \psi\,d\nu_\omega$
for each $\psi \in C(K, \mathbb{R})$ induces a continuous linear functional on the Bochner
integrable space $L^1(\Omega, \mu; C(K, \mathbb{R}))$ via
\[
  \Psi \longmapsto \int_\Omega \left(\int_K \Psi(\omega)(z)\,d\nu_\omega(z)\right) d\mu(\omega).
\]
When $L^1(\Omega, \mu)$ is separable and $K$ is compact metrizable, any sequence of
nonnegative fiberwise integrable densities $g_k : \Omega \to K \to \mathbb{R}$ against a
reference measure $\lambda$ on $K$ with $\int_K g_k(\omega, z)\,d\lambda(z) \le M$ admits a
subsequence converging in this parameterized weak-star sense to a parameterized Radon family
$\nu$, proved here under standard Lean axioms.

## Main declarations

- Parameterized Radon measure families:
  `MeasureTheory.IsParameterizedRadonFamily`, `MeasureTheory.isParameterizedRadonFamily_def`,
  `MeasureTheory.isParameterizedRadonFamily_iff`,
  `MeasureTheory.IsParameterizedRadonFamily.abs_integral_le_mul_norm`,
  `MeasureTheory.IsParameterizedRadonFamily.integrable_mul_integral`,
  `MeasureTheory.IsParameterizedRadonFamily.aestronglyMeasurable_bochner_pairing`,
  `MeasureTheory.IsParameterizedRadonFamily.integrable_bochner_pairing`,
  `MeasureTheory.IsParameterizedRadonFamily.abs_integral_bochner_pairing_le`.
- Parameterized weak-star convergence, mass bounds, and support localization:
  `MeasureTheory.TendstoParameterizedWeakStar`, `MeasureTheory.tendstoParameterizedWeakStar_def`,
  `MeasureTheory.tendstoParameterizedWeakStar_iff`,
  `MeasureTheory.TendstoParameterizedWeakStar.comp`,
  `MeasureTheory.TendstoParameterizedWeakStar.congr_ae`,
  `MeasureTheory.TendstoParameterizedWeakStar.tendsto_integral_mul`,
  `MeasureTheory.TendstoParameterizedWeakStar.tendsto_setIntegral_integral`,
  `MeasureTheory.TendstoParameterizedWeakStar.tendsto_integral_mul_mass`,
  `MeasureTheory.TendstoParameterizedWeakStar.tendsto_setIntegral_mass`,
  `MeasureTheory.TendstoParameterizedWeakStar.ae_le_real_univ`,
  `MeasureTheory.TendstoParameterizedWeakStar.ae_real_univ_le`,
  `MeasureTheory.TendstoParameterizedWeakStar.ae_real_univ_eq`,
  `MeasureTheory.ae_integral_eq_zero_of_tendstoParameterizedWeakStar`,
  `MeasureTheory.ae_measure_eq_zero_of_tendsto_zero`,
  `MeasureTheory.ae_support_subset_nonneg_of_tendstoParameterizedWeakStar`,
  `MeasureTheory.ae_support_subset_of_tendstoParameterizedWeakStar`.
- Sequential weak-star compactness:
  `MeasureTheory.exists_subseq_weakStar_Linfty`,
  `MeasureTheory.exists_subseq_tendstoParameterizedWeakStar`,
  `MeasureTheory.exists_subseq_tendstoParameterizedWeakStar_prob`.
- Concrete witnesses and sharpness:
  `MeasureTheory.tendstoParameterizedWeakStar_const`,
  `MeasureTheory.tendstoParameterizedWeakStar_concentrating_unitInterval`,
  `MeasureTheory.not_exists_subseq_tendstoParameterizedWeakStar_unbounded`.
-/

public section

universe u v

namespace MeasureTheory

noncomputable section

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Section 1: Parameterized Radon Measure Families -/

section RadonFamily

/-- A measurable family $\nu : \Omega \to \mathcal{M}_+(K)$ of regular finite Borel measures on
$K$ with uniform total mass bound $\nu_\omega(K) \le M$ and $\mu$-almost-everywhere strongly
measurable pairings against every continuous test function $\psi \in C(K, \mathbb{R})$. -/
def IsParameterizedRadonFamily {Ω : Type u} {K : Type v} [MeasurableSpace Ω] (μ : Measure Ω)
    [TopologicalSpace K] [MeasurableSpace K] (ν : Ω → Measure K) (M : ℝ) : Prop :=
  0 ≤ M ∧ (∀ ω, (ν ω).Regular) ∧ (∀ ω, IsFiniteMeasure (ν ω)) ∧
    (∀ ω, (ν ω).real Set.univ ≤ M) ∧
    ∀ ψ : C(K, ℝ), AEStronglyMeasurable (fun ω ↦ ∫ z, ψ z ∂(ν ω)) μ

theorem isParameterizedRadonFamily_def {Ω : Type u} {K : Type v} [MeasurableSpace Ω]
    (μ : Measure Ω) [TopologicalSpace K] [MeasurableSpace K] (ν : Ω → Measure K) (M : ℝ) :
    IsParameterizedRadonFamily μ ν M ↔
      0 ≤ M ∧ (∀ ω, (ν ω).Regular) ∧ (∀ ω, IsFiniteMeasure (ν ω)) ∧
        (∀ ω, (ν ω).real Set.univ ≤ M) ∧
        ∀ ψ : C(K, ℝ), AEStronglyMeasurable (fun ω ↦ ∫ z, ψ z ∂(ν ω)) μ :=
  Iff.rfl

theorem isParameterizedRadonFamily_iff {Ω : Type u} {K : Type v} [MeasurableSpace Ω]
    (μ : Measure Ω) [TopologicalSpace K] [MeasurableSpace K] (ν : Ω → Measure K) (M : ℝ) :
    IsParameterizedRadonFamily μ ν M ↔
      0 ≤ M ∧ (∀ ω, (ν ω).Regular) ∧ (∀ ω, IsFiniteMeasure (ν ω)) ∧
        (∀ ω, (ν ω).real Set.univ ≤ M) ∧
        ∀ ψ : C(K, ℝ), AEStronglyMeasurable (fun ω ↦ ∫ z, ψ z ∂(ν ω)) μ :=
  Iff.rfl

namespace IsParameterizedRadonFamily

section General

variable {Ω : Type u} {K : Type v} [MeasurableSpace Ω] {μ : Measure Ω}
  [TopologicalSpace K] [MeasurableSpace K] {ν : Ω → Measure K} {M : ℝ}

/-- The uniform mass bound $M$ of a parameterized Radon family is nonnegative. -/
theorem nonneg (h : IsParameterizedRadonFamily μ ν M) : 0 ≤ M := h.1

/-- Every fiber measure $\nu_\omega$ of a parameterized Radon family is regular. -/
theorem regular (h : IsParameterizedRadonFamily μ ν M) (ω : Ω) : (ν ω).Regular := h.2.1 ω

/-- Every fiber measure $\nu_\omega$ of a parameterized Radon family is finite. -/
theorem isFiniteMeasure (h : IsParameterizedRadonFamily μ ν M) (ω : Ω) :
    IsFiniteMeasure (ν ω) := h.2.2.1 ω

/-- Every fiber measure $\nu_\omega$ has real total mass bounded by $M$. -/
theorem real_univ_le (h : IsParameterizedRadonFamily μ ν M) (ω : Ω) :
    (ν ω).real Set.univ ≤ M := h.2.2.2.1 ω

/-- Pairing $\nu$ fiberwise against a fixed continuous function yields a $\mu$-a.e. strongly
measurable real-valued function on $\Omega$. -/
theorem aestronglyMeasurable_integral (h : IsParameterizedRadonFamily μ ν M) (ψ : C(K, ℝ)) :
    AEStronglyMeasurable (fun ω ↦ ∫ z, ψ z ∂(ν ω)) μ := h.2.2.2.2 ψ

/-- Monotonicity of `IsParameterizedRadonFamily` in the uniform mass bound $M$. -/
theorem mono {M' : ℝ} (h : IsParameterizedRadonFamily μ ν M) (hMM' : M ≤ M') :
    IsParameterizedRadonFamily μ ν M' :=
  ⟨h.nonneg.trans hMM', h.regular, h.isFiniteMeasure, fun ω ↦ (h.real_univ_le ω).trans hMM',
    h.aestronglyMeasurable_integral⟩

end General

section Compact

variable {Ω : Type u} {K : Type v} [MeasurableSpace Ω] {μ : Measure Ω}
  [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] {ν : Ω → Measure K} {M : ℝ}

/-- Fiberwise integral bound $|\int_K \psi\,d\nu_\omega| \le M \|\psi\|$ for any
$\psi \in C(K, \mathbb{R})$. -/
theorem abs_integral_le_mul_norm (h : IsParameterizedRadonFamily μ ν M) (ψ : C(K, ℝ))
    (ω : Ω) : |∫ z, ψ z ∂(ν ω)| ≤ M * ‖ψ‖ := by
  have : IsFiniteMeasure (ν ω) := h.isFiniteMeasure ω
  calc |∫ z, ψ z ∂(ν ω)| = ‖∫ z, ψ z ∂(ν ω)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖ψ‖ * (ν ω).real Set.univ := norm_integral_le_of_norm_le_const
        (Filter.Eventually.of_forall fun z ↦ ContinuousMap.norm_coe_le_norm ψ z)
    _ ≤ ‖ψ‖ * M := mul_le_mul_of_nonneg_left (h.real_univ_le ω) (norm_nonneg ψ)
    _ = M * ‖ψ‖ := mul_comm _ _

/-- For $f \in L^1(\Omega, \mu)$ and $\psi \in C(K, \mathbb{R})$, the product
$\omega \mapsto f(\omega) \int_K \psi\,d\nu_\omega$ is $\mu$-integrable. -/
theorem integrable_mul_integral (h : IsParameterizedRadonFamily μ ν M) {f : Ω → ℝ}
    (hf : Integrable f μ) (ψ : C(K, ℝ)) :
    Integrable (fun ω ↦ f ω * ∫ z, ψ z ∂(ν ω)) μ :=
  hf.mul_bdd (h.aestronglyMeasurable_integral ψ) (Filter.Eventually.of_forall fun ω ↦ by
    simpa [Real.norm_eq_abs] using h.abs_integral_le_mul_norm ψ ω)

private lemma integrable_fiber [OpensMeasurableSpace K] (h : IsParameterizedRadonFamily μ ν M)
    (ψ : C(K, ℝ)) (ω : Ω) : Integrable ψ (ν ω) := by
  have : IsFiniteMeasure (ν ω) := h.isFiniteMeasure ω
  exact Integrable.of_bound ψ.continuous.aestronglyMeasurable ‖ψ‖
    (Filter.Eventually.of_forall fun z ↦ ContinuousMap.norm_coe_le_norm ψ z)

private lemma continuous_fiber_integral [OpensMeasurableSpace K]
    (h : IsParameterizedRadonFamily μ ν M) (ω : Ω) :
    Continuous (fun ψ : C(K, ℝ) ↦ ∫ z, ψ z ∂(ν ω)) := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal M) fun ψ₁ ψ₂ ↦ ?_).continuous
  rw [Real.dist_eq, ← integral_sub (integrable_fiber h ψ₁ ω) (integrable_fiber h ψ₂ ω),
    Real.coe_toNNReal M h.nonneg, dist_eq_norm]
  exact h.abs_integral_le_mul_norm (ψ₁ - ψ₂) ω

private lemma aestronglyMeasurable_simpleFunc_pairing [OpensMeasurableSpace K]
    (h : IsParameterizedRadonFamily μ ν M) (Φ : SimpleFunc Ω C(K, ℝ)) :
    AEStronglyMeasurable (fun ω ↦ ∫ z, Φ ω z ∂(ν ω)) μ := by
  induction Φ using SimpleFunc.induction with
  | @const ψ s hs =>
    have heq : (fun ω ↦ ∫ z, (SimpleFunc.piecewise s hs (SimpleFunc.const Ω ψ)
        (SimpleFunc.const Ω 0) ω) z ∂(ν ω)) = s.indicator (fun ω ↦ ∫ z, ψ z ∂(ν ω)) := by
      ext ω; by_cases hω : ω ∈ s <;> simp [hω]
    exact heq ▸ (h.aestronglyMeasurable_integral ψ).indicator hs
  | @add Φ₁ Φ₂ _ h₁ h₂ =>
    have heq : (fun ω ↦ ∫ z, (Φ₁ + Φ₂) ω z ∂(ν ω)) =
        fun ω ↦ (∫ z, Φ₁ ω z ∂(ν ω)) + ∫ z, Φ₂ ω z ∂(ν ω) :=
      funext fun ω ↦ integral_add (integrable_fiber h (Φ₁ ω) ω) (integrable_fiber h (Φ₂ ω) ω)
    exact heq ▸ h₁.add h₂

/-- Pairing a $\mu$-a.e. strongly measurable Bochner map $\Psi : \Omega \to C(K, \mathbb{R})$
fiberwise with $\nu$ produces a $\mu$-a.e. strongly measurable scalar function on $\Omega$. -/
theorem aestronglyMeasurable_bochner_pairing [OpensMeasurableSpace K]
    (h : IsParameterizedRadonFamily μ ν M) {Ψ : Ω → C(K, ℝ)}
    (hΨ : AEStronglyMeasurable Ψ μ) :
    AEStronglyMeasurable (fun ω ↦ ∫ z, Ψ ω z ∂(ν ω)) μ := by
  set Ψ₀ := hΨ.mk Ψ
  have hΨ₀ : StronglyMeasurable Ψ₀ := hΨ.stronglyMeasurable_mk
  have hlim : AEStronglyMeasurable (fun ω ↦ ∫ z, Ψ₀ ω z ∂(ν ω)) μ :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun n ↦ aestronglyMeasurable_simpleFunc_pairing h (hΨ₀.approx n))
      (Filter.Eventually.of_forall fun ω ↦
        ((continuous_fiber_integral h ω).tendsto (Ψ₀ ω)).comp (hΨ₀.tendsto_approx ω))
  exact hlim.congr (hΨ.ae_eq_mk.symm.mono fun ω hω ↦ by dsimp only; rw [show Ψ₀ ω = Ψ ω from hω])

/-- If $\Psi \in L^1(\Omega, \mu; C(K, \mathbb{R}))$, then the fiberwise pairing
$\omega \mapsto \int_K \Psi(\omega)(z)\,d\nu_\omega(z)$ is $\mu$-integrable. -/
theorem integrable_bochner_pairing [OpensMeasurableSpace K]
    (h : IsParameterizedRadonFamily μ ν M) {Ψ : Ω → C(K, ℝ)} (hΨ : Integrable Ψ μ) :
    Integrable (fun ω ↦ ∫ z, Ψ ω z ∂(ν ω)) μ :=
  (hΨ.norm.const_mul M).mono'
    (h.aestronglyMeasurable_bochner_pairing hΨ.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using h.abs_integral_le_mul_norm (Ψ ω) ω)

/-- Norm bound $\left|\int_\Omega \int_K \Psi(\omega)\,d\nu_\omega\,d\mu\right| \le
M \int_\Omega \|\Psi(\omega)\|\,d\mu$ for Bochner integrable $\Psi$. -/
theorem abs_integral_bochner_pairing_le [OpensMeasurableSpace K]
    (h : IsParameterizedRadonFamily μ ν M) {Ψ : Ω → C(K, ℝ)} (hΨ : Integrable Ψ μ) :
    |∫ ω, (∫ z, Ψ ω z ∂(ν ω)) ∂μ| ≤ M * ∫ ω, ‖Ψ ω‖ ∂μ := by
  calc |∫ ω, (∫ z, Ψ ω z ∂(ν ω)) ∂μ|
      = ‖∫ ω, (∫ z, Ψ ω z ∂(ν ω)) ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, ‖∫ z, Ψ ω z ∂(ν ω)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, M * ‖Ψ ω‖ ∂μ := integral_mono (h.integrable_bochner_pairing hΨ).norm
        (hΨ.norm.const_mul M) fun ω ↦ by
          simpa [Real.norm_eq_abs] using h.abs_integral_le_mul_norm (Ψ ω) ω
    _ = M * ∫ ω, ‖Ψ ω‖ ∂μ := integral_const_mul M _

end Compact

end IsParameterizedRadonFamily

end RadonFamily

/-! ### Section 2: Parameterized Weak-Star Convergence, Mass Bounds, and Support Localization -/

section WeakStarConvergence

/-- Parameterized weak-star convergence of a sequence of densities $g_k : \Omega \to K \to
\mathbb{R}$ (with respect to a reference measure $\lambda$ on $K$) to a measure family
$\nu : \Omega \to \mathcal{M}(K)$, tested against all Bochner integrable maps
$\Psi \in L^1(\Omega, \mu; C(K, \mathbb{R}))$. -/
def TendstoParameterizedWeakStar {Ω : Type u} {K : Type v} [MeasurableSpace Ω] (μ : Measure Ω)
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] (lam : Measure K)
    (g : ℕ → Ω → K → ℝ) (ν : Ω → Measure K) : Prop :=
  ∀ Ψ : Ω → C(K, ℝ), Integrable Ψ μ →
    Filter.Tendsto (fun k ↦ ∫ ω, (∫ z, Ψ ω z * g k ω z ∂lam) ∂μ)
      Filter.atTop (nhds (∫ ω, (∫ z, Ψ ω z ∂(ν ω)) ∂μ))

theorem tendstoParameterizedWeakStar_def {Ω : Type u} {K : Type v} [MeasurableSpace Ω]
    (μ : Measure Ω) [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] (lam : Measure K)
    (g : ℕ → Ω → K → ℝ) (ν : Ω → Measure K) :
    TendstoParameterizedWeakStar μ lam g ν ↔
      ∀ Ψ : Ω → C(K, ℝ), Integrable Ψ μ →
        Filter.Tendsto (fun k ↦ ∫ ω, (∫ z, Ψ ω z * g k ω z ∂lam) ∂μ)
          Filter.atTop (nhds (∫ ω, (∫ z, Ψ ω z ∂(ν ω)) ∂μ)) :=
  Iff.rfl

theorem tendstoParameterizedWeakStar_iff {Ω : Type u} {K : Type v} [MeasurableSpace Ω]
    (μ : Measure Ω) [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] (lam : Measure K)
    (g : ℕ → Ω → K → ℝ) (ν : Ω → Measure K) :
    TendstoParameterizedWeakStar μ lam g ν ↔
      ∀ Ψ : Ω → C(K, ℝ), Integrable Ψ μ →
        Filter.Tendsto (fun k ↦ ∫ ω, (∫ z, Ψ ω z * g k ω z ∂lam) ∂μ)
          Filter.atTop (nhds (∫ ω, (∫ z, Ψ ω z ∂(ν ω)) ∂μ)) :=
  Iff.rfl

private lemma ae_le_of_forall_setIntegral_le {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {f₁ f₂ : Ω → ℝ} (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ)
    (h : ∀ s : Set Ω, MeasurableSet s → ∫ ω in s, f₁ ω ∂μ ≤ ∫ ω in s, f₂ ω ∂μ) :
    ∀ᵐ ω ∂μ, f₁ ω ≤ f₂ ω := by
  set d := (hf₁.sub hf₂).aestronglyMeasurable.mk (f₁ - f₂)
  have hd_ae : f₁ - f₂ =ᵐ[μ] d := (hf₁.sub hf₂).aestronglyMeasurable.ae_eq_mk
  have hS : MeasurableSet {ω | (0 : ℝ) < d ω} := measurableSet_lt measurable_const
    (hf₁.sub hf₂).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hnull : μ {ω | (0 : ℝ) < d ω} = 0 := by
    by_contra hne
    have hgt := setIntegral_gt_gt le_rfl ((hf₁.sub hf₂).congr hd_ae).integrableOn hne
    have hle : ∫ ω in {ω | (0 : ℝ) < d ω}, d ω ∂μ ≤ 0 := by
      rw [← setIntegral_congr_ae hS (hd_ae.mono fun _ hω _ ↦ hω), Pi.sub_def,
        integral_sub hf₁.integrableOn hf₂.integrableOn]
      linarith [h _ hS]
    linarith
  filter_upwards [hd_ae, measure_eq_zero_iff_ae_notMem.mp hnull] with ω hω hnot
  have hd_le : d ω ≤ 0 := not_lt.mp hnot
  linarith [Pi.sub_apply f₁ f₂ ω]

private lemma ae_eq_of_forall_setIntegral_eq {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {f₁ f₂ : Ω → ℝ} (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ)
    (h : ∀ s : Set Ω, MeasurableSet s → ∫ ω in s, f₁ ω ∂μ = ∫ ω in s, f₂ ω ∂μ) :
    f₁ =ᵐ[μ] f₂ := by
  filter_upwards [ae_le_of_forall_setIntegral_le hf₁ hf₂ fun s hs ↦ (h s hs).le,
    ae_le_of_forall_setIntegral_le hf₂ hf₁ fun s hs ↦ (h s hs).ge] with _ h₁ h₂
  exact le_antisymm h₁ h₂

namespace TendstoParameterizedWeakStar

variable {Ω : Type u} {K : Type v} [MeasurableSpace Ω] {μ : Measure Ω}
  [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] {lam : Measure K}
  {g : ℕ → Ω → K → ℝ} {ν : Ω → Measure K}

/-- Direct application of `TendstoParameterizedWeakStar` to an integrable Bochner test map. -/
theorem tendsto (h : TendstoParameterizedWeakStar μ lam g ν) {Ψ : Ω → C(K, ℝ)}
    (hΨ : Integrable Ψ μ) :
    Filter.Tendsto (fun k ↦ ∫ ω, (∫ z, Ψ ω z * g k ω z ∂lam) ∂μ)
      Filter.atTop (nhds (∫ ω, (∫ z, Ψ ω z ∂(ν ω)) ∂μ)) := h Ψ hΨ

/-- Stability of `TendstoParameterizedWeakStar` under index subsequences tending to $\infty$. -/
theorem comp (h : TendstoParameterizedWeakStar μ lam g ν) {φ : ℕ → ℕ}
    (hφ : Filter.Tendsto φ Filter.atTop Filter.atTop) :
    TendstoParameterizedWeakStar μ lam (g ∘ φ) ν :=
  fun Ψ hΨ ↦ (h Ψ hΨ).comp hφ

/-- Modifying the limit family $\nu$ on a $\mu$-null set preserves parameterized weak-star
convergence. -/
theorem congr_ae {ν' : Ω → Measure K} (h : TendstoParameterizedWeakStar μ lam g ν)
    (hν : ν =ᵐ[μ] ν') : TendstoParameterizedWeakStar μ lam g ν' := fun Ψ hΨ ↦ by
  have heq : ∫ ω, (∫ z, Ψ ω z ∂(ν ω)) ∂μ = ∫ ω, (∫ z, Ψ ω z ∂(ν' ω)) ∂μ :=
    integral_congr_ae (hν.mono fun _ hω ↦ by dsimp only; rw [hω])
  exact heq ▸ h Ψ hΨ

/-- Tensor-product test specialization $\Psi(\omega) = f(\omega) \cdot \psi$ for
$f \in L^1(\Omega, \mu)$ and $\psi \in C(K, \mathbb{R})$. -/
theorem tendsto_integral_mul (h : TendstoParameterizedWeakStar μ lam g ν) {f : Ω → ℝ}
    (hf : Integrable f μ) (ψ : C(K, ℝ)) :
    Filter.Tendsto (fun k ↦ ∫ ω, f ω * (∫ z, ψ z * g k ω z ∂lam) ∂μ)
      Filter.atTop (nhds (∫ ω, f ω * (∫ z, ψ z ∂(ν ω)) ∂μ)) := by
  have h1 : (fun k ↦ ∫ ω, (∫ z, (f ω • ψ) z * g k ω z ∂lam) ∂μ) =
      fun k ↦ ∫ ω, f ω * (∫ z, ψ z * g k ω z ∂lam) ∂μ := by
    ext k; refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp_rw [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  have h2 : ∫ ω, (∫ z, (f ω • ψ) z ∂(ν ω)) ∂μ = ∫ ω, f ω * (∫ z, ψ z ∂(ν ω)) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp_rw [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul]
  simpa only [h1, h2] using h (fun ω ↦ f ω • ψ) (hf.smul_const ψ)

/-- Set-integral specialization over any measurable $S \subseteq \Omega$ of finite $\mu$-measure
against $\psi \in C(K, \mathbb{R})$. -/
theorem tendsto_setIntegral_integral (h : TendstoParameterizedWeakStar μ lam g ν)
    {S : Set Ω} (hS : MeasurableSet S) (hμS : μ S ≠ ∞) (ψ : C(K, ℝ)) :
    Filter.Tendsto (fun k ↦ ∫ ω in S, (∫ z, ψ z * g k ω z ∂lam) ∂μ)
      Filter.atTop (nhds (∫ ω in S, (∫ z, ψ z ∂(ν ω)) ∂μ)) := by
  have hf : Integrable (S.indicator fun _ : Ω ↦ (1 : ℝ)) μ :=
    (integrableOn_const (hs := hμS)).integrable_indicator hS
  have h1 : (fun k ↦ ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω * (∫ z, ψ z * g k ω z ∂lam) ∂μ) =
      fun k ↦ ∫ ω in S, (∫ z, ψ z * g k ω z ∂lam) ∂μ := by
    ext k; rw [← integral_indicator hS]; congr 1 with ω; by_cases hω : ω ∈ S <;> simp [hω]
  have h2 : ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω * (∫ z, ψ z ∂(ν ω)) ∂μ =
      ∫ ω in S, (∫ z, ψ z ∂(ν ω)) ∂μ := by
    rw [← integral_indicator hS]; congr 1 with ω; by_cases hω : ω ∈ S <;> simp [hω]
  simpa only [h1, h2] using h.tendsto_integral_mul hf ψ

/-- Testing against $\psi = 1$ yields convergence of weighted fiberwise mass integrals. -/
theorem tendsto_integral_mul_mass (h : TendstoParameterizedWeakStar μ lam g ν) {f : Ω → ℝ}
    (hf : Integrable f μ) :
    Filter.Tendsto (fun k ↦ ∫ ω, f ω * (∫ z, g k ω z ∂lam) ∂μ)
      Filter.atTop (nhds (∫ ω, f ω * (ν ω).real Set.univ ∂μ)) := by
  simpa [integral_const] using h.tendsto_integral_mul hf 1

/-- Testing against $\mathbf{1}_S \otimes 1$ yields convergence of set integrals of total mass. -/
theorem tendsto_setIntegral_mass (h : TendstoParameterizedWeakStar μ lam g ν) {S : Set Ω}
    (hS : MeasurableSet S) (hμS : μ S ≠ ∞) :
    Filter.Tendsto (fun k ↦ ∫ ω in S, (∫ z, g k ω z ∂lam) ∂μ)
      Filter.atTop (nhds (∫ ω in S, (ν ω).real Set.univ ∂μ)) := by
  simpa [integral_const] using h.tendsto_setIntegral_integral hS hμS 1

/-- Almost-everywhere lower bound on fiberwise total mass preserved under parameterized weak-star
convergence. -/
theorem ae_le_real_univ [IsFiniteMeasure μ] {M m₀ : ℝ}
    (hν : IsParameterizedRadonFamily μ ν M) (h : TendstoParameterizedWeakStar μ lam g ν)
    (hg_int : ∀ k, Integrable (fun ω ↦ ∫ z, g k ω z ∂lam) μ)
    (hg_low : ∀ k, ∀ᵐ ω ∂μ, m₀ ≤ ∫ z, g k ω z ∂lam) :
    ∀ᵐ ω ∂μ, m₀ ≤ (ν ω).real Set.univ := by
  have hν_int : Integrable (fun ω ↦ (ν ω).real Set.univ) μ := by
    simpa [integral_const] using hν.integrable_mul_integral (integrable_const (1 : ℝ)) 1
  refine ae_le_of_forall_setIntegral_le (integrable_const m₀) hν_int fun S hS ↦ ?_
  refine ge_of_tendsto (h.tendsto_setIntegral_mass hS (measure_ne_top μ S))
    (Filter.Eventually.of_forall fun k ↦ ?_)
  exact setIntegral_mono_ae_restrict (integrable_const m₀).integrableOn (hg_int k).integrableOn
    (ae_restrict_of_ae (hg_low k))

/-- Almost-everywhere upper bound on fiberwise total mass preserved under parameterized weak-star
convergence. -/
theorem ae_real_univ_le [IsFiniteMeasure μ] {M m₁ : ℝ}
    (hν : IsParameterizedRadonFamily μ ν M) (h : TendstoParameterizedWeakStar μ lam g ν)
    (hg_int : ∀ k, Integrable (fun ω ↦ ∫ z, g k ω z ∂lam) μ)
    (hg_up : ∀ k, ∀ᵐ ω ∂μ, ∫ z, g k ω z ∂lam ≤ m₁) :
    ∀ᵐ ω ∂μ, (ν ω).real Set.univ ≤ m₁ := by
  have hν_int : Integrable (fun ω ↦ (ν ω).real Set.univ) μ := by
    simpa [integral_const] using hν.integrable_mul_integral (integrable_const (1 : ℝ)) 1
  refine ae_le_of_forall_setIntegral_le hν_int (integrable_const m₁) fun S hS ↦ ?_
  refine le_of_tendsto (h.tendsto_setIntegral_mass hS (measure_ne_top μ S))
    (Filter.Eventually.of_forall fun k ↦ ?_)
  exact setIntegral_mono_ae_restrict (hg_int k).integrableOn (integrable_const m₁).integrableOn
    (ae_restrict_of_ae (hg_up k))

/-- Almost-everywhere conservation of fiberwise total mass under parameterized weak-star
convergence when $\int_K g_k(\omega, z)\,d\lambda(z) = m$ almost everywhere. -/
theorem ae_real_univ_eq [IsFiniteMeasure μ] {M m : ℝ}
    (hν : IsParameterizedRadonFamily μ ν M) (h : TendstoParameterizedWeakStar μ lam g ν)
    (hg_eq : ∀ k, ∀ᵐ ω ∂μ, ∫ z, g k ω z ∂lam = m) :
    ∀ᵐ ω ∂μ, (ν ω).real Set.univ = m := by
  have hg_int : ∀ k, Integrable (fun ω ↦ ∫ z, g k ω z ∂lam) μ := fun k ↦
    (integrable_const m).congr ((hg_eq k).mono fun _ hω ↦ hω.symm)
  filter_upwards [h.ae_le_real_univ hν hg_int fun k ↦ (hg_eq k).mono fun _ hω ↦ hω.ge,
    h.ae_real_univ_le hν hg_int fun k ↦ (hg_eq k).mono fun _ hω ↦ hω.le] with _ h₁ h₂
  exact le_antisymm h₂ h₁

end TendstoParameterizedWeakStar

/-- If a nonnegative continuous test function $\chi \in C(K, \mathbb{R})$ has vanishing asymptotic
pairing over a measurable set $E \subseteq \Omega$ of finite $\mu$-measure, then
$\int_K \chi\,d\nu_\omega = 0$ for $\mu$-almost every $\omega \in E$. -/
theorem ae_integral_eq_zero_of_tendstoParameterizedWeakStar {Ω : Type u} {K : Type v}
    [MeasurableSpace Ω] {μ : Measure Ω} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] {lam : Measure K} {g : ℕ → Ω → K → ℝ} {ν : Ω → Measure K} {M : ℝ}
    (hν : IsParameterizedRadonFamily μ ν M) (htend : TendstoParameterizedWeakStar μ lam g ν)
    {χ : C(K, ℝ)} (hχ : ∀ z, 0 ≤ χ z) {E : Set Ω} (hE : MeasurableSet E) (hμE : μ E ≠ ∞)
    (hzero : Filter.Tendsto (fun k ↦ ∫ ω in E, (∫ z, χ z * g k ω z ∂lam) ∂μ)
      Filter.atTop (nhds 0)) :
    ∀ᵐ ω ∂μ, ω ∈ E → ∫ z, χ z ∂(ν ω) = 0 := by
  have hlim : ∫ ω in E, (∫ z, χ z ∂(ν ω)) ∂μ = 0 :=
    tendsto_nhds_unique (htend.tendsto_setIntegral_integral hE hμE χ) hzero
  have hint : IntegrableOn (fun ω ↦ ∫ z, χ z ∂(ν ω)) E μ := by
    have hprod := hν.integrable_mul_integral
      ((integrableOn_const (C := (1 : ℝ)) (hs := hμE)).integrable_indicator hE) χ
    rw [← integrable_indicator_iff hE]
    exact hprod.congr (Filter.Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ E <;> simp [hω])
  have hnn : 0 ≤ᵐ[μ.restrict E] fun ω ↦ ∫ z, χ z ∂(ν ω) :=
    Filter.Eventually.of_forall fun _ ↦ integral_nonneg hχ
  exact (ae_restrict_iff' hE).mp ((setIntegral_eq_zero_iff_of_nonneg_ae hnn hint).mp hlim)

/-- If every nonnegative continuous bump $\chi \in C(K, \mathbb{R})$ compactly supported inside an
open set $U \subseteq K$ has vanishing asymptotic pairing over $E \subseteq \Omega$, then
$\nu_\omega(U) = 0$ for $\mu$-almost every $\omega \in E$. -/
theorem ae_measure_eq_zero_of_tendsto_zero {Ω : Type u} {K : Type v} [MeasurableSpace Ω]
    {μ : Measure Ω} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [SecondCountableTopology K] [MeasurableSpace K] [OpensMeasurableSpace K]
    {lam : Measure K} {g : ℕ → Ω → K → ℝ} {ν : Ω → Measure K} {M : ℝ}
    (hν : IsParameterizedRadonFamily μ ν M) (htend : TendstoParameterizedWeakStar μ lam g ν)
    {U : Set K} (hU : IsOpen U) {E : Set Ω} (hE : MeasurableSet E) (hμE : μ E ≠ ∞)
    (hzero : ∀ χ : C(K, ℝ), (∀ z, 0 ≤ χ z) → tsupport χ ⊆ U →
      Filter.Tendsto (fun k ↦ ∫ ω in E, (∫ z, χ z * g k ω z ∂lam) ∂μ)
        Filter.atTop (nhds 0)) :
    ∀ᵐ ω ∂μ, ω ∈ E → (ν ω) U = 0 := by
  let ℬ := countableBasis K
  have hbasis : ∀ B : ↥ℬ, ∀ᵐ ω ∂μ, closure B.1 ⊆ U → ω ∈ E → (ν ω) B.1 = 0 := fun B ↦ by
    by_cases hBU : closure B.1 ⊆ U
    · obtain ⟨χ, hχ_one, _, hχ_supp, hχ_Icc⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen isClosed_closure.isCompact hU hBU
      filter_upwards [ae_integral_eq_zero_of_tendstoParameterizedWeakStar hν htend
        (fun z ↦ (hχ_Icc z).1) hE hμE (hzero χ (fun z ↦ (hχ_Icc z).1) hχ_supp)] with ω hω _ hωE
      have : IsFiniteMeasure (ν ω) := hν.isFiniteMeasure ω
      have hB_meas : MeasurableSet B.1 := (isOpen_of_mem_countableBasis B.2).measurableSet
      have hχ_int : Integrable χ (ν ω) := Integrable.of_bound χ.continuous.aestronglyMeasurable
        ‖χ‖ (Filter.Eventually.of_forall fun z ↦ ContinuousMap.norm_coe_le_norm χ z)
      have hle : (ν ω).real B.1 ≤ ∫ z, χ z ∂(ν ω) := by
        rw [← integral_indicator_one hB_meas]
        refine integral_mono (integrable_indicator_iff hB_meas |>.mpr integrableOn_const)
          hχ_int fun z ↦ ?_
        by_cases hz : z ∈ B.1
        · simp [hz, hχ_one (subset_closure hz)]
        · simp [hz, (hχ_Icc z).1]
      exact (measureReal_eq_zero_iff (μ := ν ω)).mp
        (le_antisymm (hle.trans_eq (hω hωE)) measureReal_nonneg)
    · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (hBU h)
  have hU_eq : U = ⋃ B ∈ ℬ, ⋃ (_ : closure B ⊆ U), B :=
    (isBasis_countableBasis K).open_eq_iUnion_of_closure_subset hU
  filter_upwards [ae_all_iff.mpr hbasis] with ω hω hωE
  rw [hU_eq, measure_biUnion_null_iff (countable_countableBasis K)]
  intro B hB
  simp only [measure_iUnion_null_iff]
  exact fun hBU ↦ hω ⟨B, hB⟩ hBU hωE

private lemma measurableSet_forall_le_of_secondCountable {Ω : Type u} {K : Type v}
    [MeasurableSpace Ω] [TopologicalSpace K] [SecondCountableTopology K]
    {u : Ω → K → ℝ} (hu_cont : ∀ ω, Continuous (u ω))
    (hu_meas : ∀ z, Measurable (fun ω ↦ u ω z)) (s : Set K) (c : ℝ) :
    MeasurableSet {ω : Ω | ∀ z ∈ s, u ω z ≤ c} := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have : Nonempty ↥s := hs.to_subtype
    let d := denseSeq ↥s
    have hd : DenseRange d := denseRange_denseSeq ↥s
    have heq : {ω : Ω | ∀ z ∈ s, u ω z ≤ c} = ⋂ i : ℕ, {ω : Ω | u ω (d i).1 ≤ c} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter]
      refine ⟨fun h i ↦ h (d i).1 (d i).2, fun h z hz ↦ ?_⟩
      exact hd.induction_on (p := fun x : ↥s ↦ u ω x.1 ≤ c) ⟨z, hz⟩
        (isClosed_le ((hu_cont ω).comp continuous_subtype_val) continuous_const) h
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (hu_meas (d i).1) measurable_const

/-- Countable-basis support localization: if $u : \Omega \to K \to \mathbb{R}$ is fiberwise
continuous in $K$ and measurable in $\Omega$, and asymptotic pairings against nonnegative test
functions $\chi \in C(K, \mathbb{R})$ vanish on measurable subsets of $\Omega$ where $u \le -\eta$
uniformly on $\mathrm{tsupport}(\chi)$, then $\mathrm{supp}(\nu_\omega) \subseteq \{z : u(\omega,
z) \ge 0\}$ for $\mu$-almost every $\omega$. -/
theorem ae_support_subset_nonneg_of_tendstoParameterizedWeakStar {Ω : Type u} {K : Type v}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
    [MeasurableSpace K] [OpensMeasurableSpace K] {lam : Measure K}
    {g : ℕ → Ω → K → ℝ} {ν : Ω → Measure K} {M : ℝ}
    (hν : IsParameterizedRadonFamily μ ν M) (htend : TendstoParameterizedWeakStar μ lam g ν)
    {u : Ω → K → ℝ} (hu_cont : ∀ ω, Continuous (u ω))
    (hu_meas : ∀ z, Measurable (fun ω ↦ u ω z))
    (hvanish : ∀ χ : C(K, ℝ), (∀ z, 0 ≤ χ z) → ∀ E : Set Ω, MeasurableSet E →
      ∀ η : ℝ, 0 < η → (∀ ω ∈ E, ∀ z ∈ tsupport χ, u ω z ≤ -η) →
      Filter.Tendsto (fun k ↦ ∫ ω in E, (∫ z, χ z * g k ω z ∂lam) ∂μ)
        Filter.atTop (nhds 0)) :
    ∀ᵐ ω ∂μ, (ν ω).support ⊆ {z : K | 0 ≤ u ω z} := by
  let ℬ := countableBasis K
  have hcell : ∀ p : ↥ℬ × ℕ, ∀ᵐ ω ∂μ,
      (∀ z ∈ p.1.1, u ω z ≤ -(1 / (p.2 + 1 : ℝ))) → (ν ω) p.1.1 = 0 := by
    rintro ⟨B, m⟩
    let η : ℝ := 1 / (m + 1 : ℝ)
    let E : Set Ω := {ω : Ω | ∀ z ∈ B.1, u ω z ≤ -η}
    have hE : MeasurableSet E :=
      measurableSet_forall_le_of_secondCountable hu_cont hu_meas B.1 (-η)
    exact ae_measure_eq_zero_of_tendsto_zero hν htend (isOpen_of_mem_countableBasis B.2)
      hE (measure_ne_top μ E) fun χ hχ hsupp ↦
        hvanish χ hχ E hE η (by positivity) fun ω hω z hz ↦ hω z (hsupp hz)
  filter_upwards [ae_all_iff.mpr hcell] with ω hω z₀ hz₀
  by_contra hnot
  have hlt : u ω z₀ < 0 := not_le.mp hnot
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (neg_pos.mpr hlt)
  have hV_open : IsOpen {z : K | u ω z < -(1 / (m + 1 : ℝ))} :=
    isOpen_lt (hu_cont ω) continuous_const
  have hz₀V : z₀ ∈ {z : K | u ω z < -(1 / (m + 1 : ℝ))} := by
    change u ω z₀ < -(1 / (m + 1 : ℝ)); linarith
  obtain ⟨B, hBℬ, hz₀B, hBV⟩ :=
    (isBasis_countableBasis K).exists_subset_of_mem_open hz₀V hV_open
  exact Measure.subset_compl_support_of_isOpen (isOpen_of_mem_countableBasis hBℬ)
    (hω (⟨B, hBℬ⟩, m) fun z hz ↦ (hBV hz).le) hz₀B hz₀

/-- Support localization to the zero set $\{z \in K : u(\omega, z) = 0\}$ when $u(\omega, \cdot)
\le 0$ for $\mu$-almost every $\omega$. -/
theorem ae_support_subset_of_tendstoParameterizedWeakStar {Ω : Type u} {K : Type v}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [TopologicalSpace K] [CompactSpace K] [MetrizableSpace K]
    [MeasurableSpace K] [BorelSpace K] {lam : Measure K}
    {g : ℕ → Ω → K → ℝ} {ν : Ω → Measure K} {M : ℝ}
    (hν : IsParameterizedRadonFamily μ ν M) (htend : TendstoParameterizedWeakStar μ lam g ν)
    {u : Ω → K → ℝ} (hu_cont : ∀ ω, Continuous (u ω))
    (hu_meas : ∀ z, Measurable (fun ω ↦ u ω z))
    (hu_nonpos : ∀ᵐ ω ∂μ, ∀ z, u ω z ≤ 0)
    (hvanish : ∀ χ : C(K, ℝ), (∀ z, 0 ≤ χ z) → ∀ E : Set Ω, MeasurableSet E →
      ∀ η : ℝ, 0 < η → (∀ ω ∈ E, ∀ z ∈ tsupport χ, u ω z ≤ -η) →
      Filter.Tendsto (fun k ↦ ∫ ω in E, (∫ z, χ z * g k ω z ∂lam) ∂μ)
        Filter.atTop (nhds 0)) :
    ∀ᵐ ω ∂μ, (ν ω).support ⊆ {z : K | u ω z = 0} := by
  filter_upwards [ae_support_subset_nonneg_of_tendstoParameterizedWeakStar hν htend hu_cont
    hu_meas hvanish, hu_nonpos] with ω hsupp hle z hz
  exact le_antisymm (hle z) (hsupp hz)

end WeakStarConvergence

/-! ### Section 3: Sequential Weak-Star Compactness -/

section Compactness

/-- Sequential weak-star compactness of uniformly essentially bounded scalar sequences in
$L^\infty(\Omega, \mu) \simeq (L^1(\Omega, \mu))^*$ when $L^1(\Omega, \mu)$ is separable. -/
theorem exists_subseq_weakStar_Linfty {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] [SeparableSpace (Lp ℝ 1 μ)] {F : ℕ → Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hF_meas : ∀ k, AEStronglyMeasurable (F k) μ)
    (hF_bdd : ∀ k, ∀ᵐ ω ∂μ, |F k ω| ≤ B) :
    ∃ (φ : ℕ → ℕ) (ℓ : Ω → ℝ), StrictMono φ ∧ AEStronglyMeasurable ℓ μ ∧
      (∀ᵐ ω ∂μ, |ℓ ω| ≤ B) ∧
      ∀ f : Ω → ℝ, Integrable f μ →
        Filter.Tendsto (fun k ↦ ∫ ω, f ω * F (φ k) ω ∂μ)
          Filter.atTop (nhds (∫ ω, f ω * ℓ ω ∂μ)) := by
  have hF_lp : ∀ k, MemLp (F k) ∞ μ := fun k ↦
    memLp_top_of_bound (hF_meas k) B (by simpa [Real.norm_eq_abs] using hF_bdd k)
  let Λ : ℕ → StrongDual ℝ (Lp ℝ 1 μ) := fun k ↦ Lp.dualOneEquiv ℝ μ ((hF_lp k).toLp (F k))
  let S : Set (WeakDual ℝ (Lp ℝ 1 μ)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (Lp ℝ 1 μ)) B
  have hΛ_mem : ∀ k, StrongDual.toWeakDual (Λ k) ∈ S := fun k ↦ by
    rw [mem_preimage, StrongDual.toStrongDual_toWeakDual, mem_closedBall_zero_iff]
    calc ‖Λ k‖ = ‖(hF_lp k).toLp (F k)‖ := LinearIsometryEquiv.norm_map _ _
      _ = (eLpNorm (F k) ∞ μ).toReal := Lp.norm_toLp _ _
      _ ≤ (ENNReal.ofReal B).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top <| by
          simpa using eLpNorm_le_of_ae_bound (p := ∞) (hF_meas k)
            (by simpa [Real.norm_eq_abs] using hF_bdd k)
      _ = B := ENNReal.toReal_ofReal hB
  let x : ℕ → ↥S := fun k ↦ ⟨StrongDual.toWeakDual (Λ k), hΛ_mem k⟩
  have : Nonempty (Metric.closedBall (0 : Lp ℝ 1 μ) 1) := ⟨⟨0, by simp [zero_le_one]⟩⟩
  have hS_first : FirstCountableTopology ↥S :=
    (WeakDual.isEmbedding_eval_denseSeq (WeakDual.isCompact_closedBall 0 B)
      (denseRange_denseSeq (Metric.closedBall (0 : Lp ℝ 1 μ) 1))).isInducing.firstCountableTopology
  obtain ⟨x_lim, _, φ, hφ, hx_tend⟩ := isCompact_univ.isSeqCompact fun k ↦ mem_univ (x k)
  let Λ_lim : StrongDual ℝ (Lp ℝ 1 μ) := WeakDual.toStrongDual x_lim.1
  let L_lim : Lp ℝ ∞ μ := (Lp.dualOneEquiv ℝ μ).symm Λ_lim
  let ℓ : Ω → ℝ := ⇑L_lim
  have hconv : ∀ f : Ω → ℝ, Integrable f μ →
      Filter.Tendsto (fun k ↦ ∫ ω, f ω * F (φ k) ω ∂μ)
        Filter.atTop (nhds (∫ ω, f ω * ℓ ω ∂μ)) := by
    intro f hf
    let f_lp : Lp ℝ 1 μ := (memLp_one_iff_integrable.mpr hf).toLp f
    have heval : Filter.Tendsto (fun k ↦ (x (φ k)).1 f_lp) Filter.atTop (nhds (x_lim.1 f_lp)) :=
      (((WeakDual.eval_continuous f_lp).comp continuous_subtype_val).tendsto x_lim).comp hx_tend
    have h1 : (fun k ↦ (x (φ k)).1 f_lp) = fun k ↦ ∫ ω, f ω * F (φ k) ω ∂μ := by
      ext k
      change Λ (φ k) f_lp = _
      have hΛ_apply : Λ (φ k) f_lp = ∫ ω, ((hF_lp (φ k)).toLp (F (φ k))) ω * f_lp ω ∂μ := by
        simp [Λ]
      rw [hΛ_apply]
      refine integral_congr_ae ?_
      filter_upwards [(hF_lp (φ k)).coeFn_toLp, (memLp_one_iff_integrable.mpr hf).coeFn_toLp]
        with ω hω₁ hω₂
      rw [hω₁, hω₂, mul_comm]
    have h2 : x_lim.1 f_lp = ∫ ω, f ω * ℓ ω ∂μ := by
      change Λ_lim f_lp = _
      rw [← Lp.integral_dualOneEquiv_symm_mul Λ_lim f_lp]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_one_iff_integrable.mpr hf).coeFn_toLp] with ω hω
      rw [hω, mul_comm]
    simpa only [h1, h2] using heval
  have hℓ_int : Integrable ℓ μ := (Lp.memLp L_lim).integrable le_top
  have h_set : ∀ s : Set Ω, MeasurableSet s →
      Filter.Tendsto (fun k ↦ ∫ ω in s, F (φ k) ω ∂μ) Filter.atTop (nhds (∫ ω in s, ℓ ω ∂μ)) := by
    intro s hs
    have ht := hconv _
      ((integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top μ s)).integrable_indicator hs)
    have h_lhs : (fun k ↦ ∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω * F (φ k) ω ∂μ) =
        fun k ↦ ∫ ω in s, F (φ k) ω ∂μ := by
      ext k; rw [← integral_indicator hs]; congr 1 with ω; by_cases hω : ω ∈ s <;> simp [hω]
    have h_rhs : ∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω * ℓ ω ∂μ = ∫ ω in s, ℓ ω ∂μ := by
      rw [← integral_indicator hs]; congr 1 with ω; by_cases hω : ω ∈ s <;> simp [hω]
    simpa only [h_lhs, h_rhs] using ht
  have hF_int : ∀ k, Integrable (F k) μ := fun k ↦ (hF_lp k).integrable le_top
  have h_up : ∀ᵐ ω ∂μ, ℓ ω ≤ B :=
    ae_le_of_forall_setIntegral_le hℓ_int (integrable_const B) fun s hs ↦
      le_of_tendsto (h_set s hs) (Filter.Eventually.of_forall fun k ↦
        setIntegral_mono_ae_restrict (hF_int (φ k)).integrableOn (integrable_const B).integrableOn
          (ae_restrict_of_ae ((hF_bdd (φ k)).mono fun _ hω ↦ (abs_le.mp hω).2)))
  have h_low : ∀ᵐ ω ∂μ, -B ≤ ℓ ω :=
    ae_le_of_forall_setIntegral_le (integrable_const (-B)) hℓ_int fun s hs ↦
      ge_of_tendsto (h_set s hs) (Filter.Eventually.of_forall fun k ↦
        setIntegral_mono_ae_restrict (integrable_const (-B)).integrableOn
          (hF_int (φ k)).integrableOn
          (ae_restrict_of_ae ((hF_bdd (φ k)).mono fun _ hω ↦ (abs_le.mp hω).1)))
  exact ⟨φ, ℓ, hφ, Lp.aestronglyMeasurable L_lim,
    by filter_upwards [h_low, h_up] with _ h₁ h₂ using abs_le.mpr ⟨h₁, h₂⟩, hconv⟩

private lemma exists_countable_dense_rat_submodule (K : Type v) [TopologicalSpace K]
    [CompactSpace K] [MetrizableSpace K] :
    ∃ D : Submodule ℚ C(K, ℝ), (1 : C(K, ℝ)) ∈ D ∧ Dense (D : Set C(K, ℝ)) ∧ Countable ↥D := by
  let e₀ : ℕ → C(K, ℝ) := fun n ↦ Nat.casesOn n 1 (denseSeq C(K, ℝ))
  let Φ : (ℕ →₀ ℚ) →ₗ[ℚ] C(K, ℝ) := Finsupp.linearCombination ℚ e₀
  refine ⟨LinearMap.range Φ, ⟨Finsupp.single 0 1, by simp [Φ, e₀]⟩, ?_,
    (Set.countable_range Φ).to_subtype⟩
  refine (denseRange_denseSeq C(K, ℝ)).mono ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨Finsupp.single (n + 1) 1, by simp [Φ, e₀]⟩

private lemma exists_diag_weakStar_Linfty {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] [SeparableSpace (Lp ℝ 1 μ)] {ι : Type v} [Countable ι] [Nonempty ι]
    {F : ι → ℕ → Ω → ℝ} {B : ι → ℝ} (hB : ∀ i, 0 ≤ B i)
    (hF_meas : ∀ i k, AEStronglyMeasurable (F i k) μ)
    (hF_bdd : ∀ i k, ∀ᵐ ω ∂μ, |F i k ω| ≤ B i) :
    ∃ (φ : ℕ → ℕ) (ℓ : ι → Ω → ℝ), StrictMono φ ∧
      (∀ i, AEStronglyMeasurable (ℓ i) μ) ∧ (∀ i, ∀ᵐ ω ∂μ, |ℓ i ω| ≤ B i) ∧
      ∀ (i : ι) (f : Ω → ℝ), Integrable f μ →
        Filter.Tendsto (fun k ↦ ∫ ω, f ω * F i (φ k) ω ∂μ)
          Filter.atTop (nhds (∫ ω, f ω * ℓ i ω ∂μ)) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  let step (n : ℕ) (σ : ℕ → ℕ) :=
    exists_subseq_weakStar_Linfty μ (hB (e n)) (fun k ↦ hF_meas (e n) (σ k))
      (fun k ↦ hF_bdd (e n) (σ k))
  let seq : ℕ → {σ : ℕ → ℕ // StrictMono σ} := fun n ↦
    Nat.rec ⟨Classical.choose (step 0 id),
        (Classical.choose_spec (Classical.choose_spec (step 0 id))).1⟩
      (fun m prev ↦ ⟨prev.1 ∘ Classical.choose (step (m + 1) prev.1),
        prev.2.comp (Classical.choose_spec (Classical.choose_spec (step (m + 1) prev.1))).1⟩) n
  let ℓ_nat : ℕ → Ω → ℝ := fun n ↦
    Nat.casesOn n (Classical.choose (Classical.choose_spec (step 0 id)))
      (fun m ↦ Classical.choose (Classical.choose_spec (step (m + 1) (seq m).1)))
  have hseq_prop : ∀ n, AEStronglyMeasurable (ℓ_nat n) μ ∧
      (∀ᵐ ω ∂μ, |ℓ_nat n ω| ≤ B (e n)) ∧
      ∀ f : Ω → ℝ, Integrable f μ →
        Filter.Tendsto (fun k ↦ ∫ ω, f ω * F (e n) ((seq n).1 k) ω ∂μ)
          Filter.atTop (nhds (∫ ω, f ω * ℓ_nat n ω ∂μ)) := fun n ↦ by
    cases n with
    | zero =>
      have h := Classical.choose_spec (Classical.choose_spec (step 0 id))
      exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
    | succ m =>
      have h := Classical.choose_spec (Classical.choose_spec (step (m + 1) (seq m).1))
      exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  let d : ℕ → ℕ := fun k ↦ (seq k).1 k
  have hd_mono : StrictMono d := strictMono_nat_of_lt_succ fun k ↦ by
    have hψ : StrictMono (Classical.choose (step (k + 1) (seq k).1)) :=
      (Classical.choose_spec (Classical.choose_spec (step (k + 1) (seq k).1))).1
    exact (seq k).2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (hψ.id_le (k + 1)))
  have hfac : ∀ n m : ℕ, ∃ τ : ℕ → ℕ, StrictMono τ ∧ (seq (n + m)).1 = (seq n).1 ∘ τ := by
    intro n m
    induction m with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ m ih =>
      obtain ⟨τ, hτ, hτ_eq⟩ := ih
      have hψ : StrictMono (Classical.choose (step (n + m + 1) (seq (n + m)).1)) :=
        (Classical.choose_spec (Classical.choose_spec (step (n + m + 1) (seq (n + m)).1))).1
      refine ⟨τ ∘ Classical.choose (step (n + m + 1) (seq (n + m)).1), hτ.comp hψ, ?_⟩
      ext j
      change (seq (n + m)).1 (Classical.choose (step (n + m + 1) (seq (n + m)).1) j) = _
      rw [hτ_eq]; rfl
  have hd_conv : ∀ (n : ℕ) (f : Ω → ℝ), Integrable f μ →
      Filter.Tendsto (fun k ↦ ∫ ω, f ω * F (e n) (d k) ω ∂μ)
        Filter.atTop (nhds (∫ ω, f ω * ℓ_nat n ω ∂μ)) := by
    intro n f hf
    let ρ : ℕ → ℕ := fun m ↦ Classical.choose (hfac n m) (n + m)
    have hρ_eq : ∀ m, (seq n).1 (ρ m) = d (n + m) := fun m ↦
      (congr_fun (Classical.choose_spec (hfac n m)).2 (n + m)).symm
    have hρ_mono : StrictMono ρ := fun m₁ m₂ hm ↦ by
      by_contra hnot
      have hseq_le : (seq n).1 (ρ m₂) ≤ (seq n).1 (ρ m₁) := (seq n).2.monotone (not_lt.mp hnot)
      rw [hρ_eq m₂, hρ_eq m₁] at hseq_le
      exact hseq_le.not_gt (hd_mono (Nat.add_lt_add_left hm n))
    rw [← Filter.tendsto_add_atTop_iff_nat n]
    simpa only [Function.comp_def, hρ_eq, add_comm] using
      ((hseq_prop n).2.2 f hf).comp hρ_mono.tendsto_atTop
  let idx : ι → ℕ := Function.surjInv he
  have hidx : ∀ i, e (idx i) = i := Function.surjInv_eq he
  refine ⟨d, fun i ↦ ℓ_nat (idx i), hd_mono, fun i ↦ (hseq_prop (idx i)).1,
    fun i ↦ ?_, fun i f hf ↦ ?_⟩
  · simpa only [hidx i] using (hseq_prop (idx i)).2.1
  · simpa only [hidx i] using hd_conv (idx i) f hf

private lemma extend_rat_linear_positive {K : Type v} [TopologicalSpace K] [CompactSpace K]
    {D : Submodule ℚ C(K, ℝ)} (h1D : (1 : C(K, ℝ)) ∈ D) (hD : Dense (D : Set C(K, ℝ)))
    {M : ℝ} (hM : 0 ≤ M) {u : ↥D → ℝ}
    (hu_lin : ∀ (p q : ℚ) (ψ₁ ψ₂ : ↥D), u (p • ψ₁ + q • ψ₂) = (p : ℝ) * u ψ₁ + (q : ℝ) * u ψ₂)
    (hu_pos : ∀ ψ : ↥D, (∀ z, 0 ≤ ψ.1 z) → 0 ≤ u ψ)
    (hu_bdd : ∀ ψ : ↥D, |u ψ| ≤ M * ‖ψ.1‖) :
    ∃ L : C(K, ℝ) →ₗ[ℝ] ℝ, (∀ φ : C(K, ℝ), 0 ≤ φ → 0 ≤ L φ) ∧
      (∀ φ : C(K, ℝ), |L φ| ≤ M * ‖φ‖) ∧ ∀ ψ : ↥D, L ψ.1 = u ψ := by
  have hu_uc : UniformContinuous u := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal M) fun ψ₁ ψ₂ ↦ ?_).uniformContinuous
    have hsub : u ψ₁ - u ψ₂ = u (ψ₁ - ψ₂) := by
      have h := hu_lin 1 (-1) ψ₁ ψ₂
      rw [one_smul, neg_one_smul, ← sub_eq_add_neg] at h
      push_cast at h; linarith
    rw [Real.dist_eq, hsub, Real.coe_toNNReal M hM]
    exact (hu_bdd (ψ₁ - ψ₂)).trans_eq (by rw [AddSubgroupClass.coe_sub, dist_eq_norm]; rfl)
  let L_fun : C(K, ℝ) → ℝ := hD.extend u
  have hL_cont : Continuous L_fun := (hD.uniformContinuous_extend hu_uc).continuous
  have hL_on : ∀ ψ : ↥D, L_fun ψ.1 = u ψ := hD.extend_of_ind hu_uc
  have hDR : DenseRange ((↑) : ↥D → C(K, ℝ)) := by rwa [DenseRange, Subtype.range_coe]
  have hL_add : ∀ φ₁ φ₂ : C(K, ℝ), L_fun (φ₁ + φ₂) = L_fun φ₁ + L_fun φ₂ :=
    hDR.induction_on₂ (isClosed_eq (hL_cont.comp continuous_add)
      ((hL_cont.comp continuous_fst).add (hL_cont.comp continuous_snd))) fun ψ₁ ψ₂ ↦ by
      change L_fun (ψ₁ + ψ₂ : ↥D).1 = L_fun ψ₁.1 + L_fun ψ₂.1
      rw [hL_on, hL_on, hL_on]; simpa using hu_lin 1 1 ψ₁ ψ₂
  have hL_rat : ∀ (q : ℚ) (φ : C(K, ℝ)), L_fun ((q : ℝ) • φ) = (q : ℝ) * L_fun φ := fun q φ ↦
    hDR.induction_on φ (isClosed_eq (hL_cont.comp (continuous_const_smul _))
      (continuous_const.mul hL_cont)) fun ψ ↦ by
      have hq_coe : (q : ℝ) • ψ.1 = (q • ψ : ↥D).1 := by ext z; simp [Rat.smul_def]
      have h0 : u 0 = 0 := by simpa using hu_lin 0 0 0 0
      rw [hq_coe, hL_on, hL_on]; simpa [h0] using hu_lin q 0 ψ 0
  have hL_smul : ∀ (c : ℝ) (φ : C(K, ℝ)), L_fun (c • φ) = c * L_fun φ := fun c φ ↦
    Rat.denseRange_cast.induction_on c
      (isClosed_eq (hL_cont.comp (continuous_id.smul continuous_const))
        (continuous_id.mul continuous_const)) fun q ↦ hL_rat q φ
  have hL_bdd : ∀ φ : C(K, ℝ), |L_fun φ| ≤ M * ‖φ‖ := fun φ ↦
    hDR.induction_on φ (isClosed_le hL_cont.abs (continuous_const.mul continuous_norm))
      fun ψ ↦ by rw [hL_on]; exact hu_bdd ψ
  have hL_pos : ∀ φ : C(K, ℝ), 0 ≤ φ → 0 ≤ L_fun φ := by
    intro φ hφ
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hden : 0 < 2 * M + 1 := by positivity
    obtain ⟨q, hq_pos, hq_lt⟩ := exists_pos_rat_lt (div_pos hε hden)
    have hqR_pos : (0 : ℝ) < q := Rat.cast_pos.mpr hq_pos
    obtain ⟨ψ_val, hψD, hdist⟩ := Metric.mem_closure_iff.mp (hD φ) (q : ℝ) hqR_pos
    let ψ : ↥D := ⟨ψ_val, hψD⟩
    let ψ' : ↥D := ψ + q • ⟨1, h1D⟩
    have hψ'_nn : ∀ z, 0 ≤ ψ'.1 z := fun z ↦ by
      have hφz : 0 ≤ φ z := hφ z
      have h1 : φ z - ψ.1 z ≤ (q : ℝ) := (le_abs_self _).trans <|
        (ContinuousMap.norm_coe_le_norm (φ - ψ.1) z).trans (dist_eq_norm φ ψ.1 ▸ hdist.le)
      have h2 : ψ'.1 z = ψ.1 z + (q : ℝ) := by simp [ψ', Rat.smul_def]
      linarith
    have h0_le : 0 ≤ L_fun ψ'.1 := hL_on ψ' ▸ hu_pos ψ' hψ'_nn
    have h1_norm : ‖(1 : C(K, ℝ))‖ ≤ 1 :=
      (ContinuousMap.norm_le (1 : C(K, ℝ)) zero_le_one).mpr fun _ ↦ by simp
    have hdiff_eq : L_fun ψ'.1 - L_fun φ = L_fun (ψ'.1 - φ) := by
      have h := hL_add (ψ'.1 - φ) φ
      rw [sub_add_cancel] at h
      linarith
    have herr : |L_fun ψ'.1 - L_fun φ| ≤ 2 * M * (q : ℝ) := by
      rw [hdiff_eq]
      calc |L_fun (ψ'.1 - φ)| ≤ M * ‖ψ'.1 - φ‖ := hL_bdd _
        _ ≤ M * (‖ψ.1 - φ‖ + ‖(q : ℝ) • (1 : C(K, ℝ))‖) := by
            gcongr
            have : ψ'.1 - φ = (ψ.1 - φ) + (q : ℝ) • (1 : C(K, ℝ)) := by
              ext z; simp [ψ', Rat.smul_def]; ring
            exact this ▸ norm_add_le _ _
        _ ≤ M * ((q : ℝ) + (q : ℝ) * 1) := by
            gcongr
            · exact dist_eq_norm ψ.1 φ ▸ dist_comm φ ψ.1 ▸ hdist.le
            · rw [norm_smul, Real.norm_of_nonneg hqR_pos.le]
              exact mul_le_mul_of_nonneg_left h1_norm hqR_pos.le
        _ = 2 * M * (q : ℝ) := by ring
    have hmul : (q : ℝ) * (2 * M + 1) < ε := (lt_div_iff₀ hden).mp hq_lt
    have hexp : (q : ℝ) * (2 * M + 1) = 2 * M * (q : ℝ) + (q : ℝ) := by ring
    linarith [(abs_le.mp herr).2]
  exact ⟨{ toFun := L_fun, map_add' := hL_add, map_smul' := hL_smul }, hL_pos, hL_bdd, hL_on⟩

private lemma isClosed_setOf_tendsto_of_lipschitz {E : Type*} [PseudoMetricSpace E]
    {T : ℕ → E → ℝ} {T_lim : E → ℝ} {C : ℝ≥0}
    (hT : ∀ k, LipschitzWith C (T k)) (hT_lim : LipschitzWith C T_lim) :
    IsClosed {x : E | Filter.Tendsto (fun k ↦ T k x) Filter.atTop (nhds (T_lim x))} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hu_tend
  change Filter.Tendsto (fun k ↦ T k x) Filter.atTop (nhds (T_lim x))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hC1 : (0 : ℝ) < (C : ℝ) + 1 := by positivity
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp hu_tend) (ε / (3 * ((C : ℝ) + 1))) (by positivity)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hu m)) (ε / 3) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  have h1 : dist (T k x) (T k (u m)) < ε / 3 := by
    calc dist (T k x) (T k (u m)) ≤ (C : ℝ) * dist x (u m) := (hT k).dist_le_mul x (u m)
      _ ≤ ((C : ℝ) + 1) * dist (u m) x := by
          rw [dist_comm]
          have hd : 0 ≤ dist (u m) x := dist_nonneg
          linarith
      _ < ((C : ℝ) + 1) * (ε / (3 * ((C : ℝ) + 1))) := by gcongr; exact hm m le_rfl
      _ = ε / 3 := by field_simp
  have h3 : dist (T_lim (u m)) (T_lim x) < ε / 3 := by
    calc dist (T_lim (u m)) (T_lim x) ≤ (C : ℝ) * dist (u m) x := hT_lim.dist_le_mul (u m) x
      _ ≤ ((C : ℝ) + 1) * dist (u m) x := by
          have hd : 0 ≤ dist (u m) x := dist_nonneg
          linarith
      _ < ((C : ℝ) + 1) * (ε / (3 * ((C : ℝ) + 1))) := by gcongr; exact hm m le_rfl
      _ = ε / 3 := by field_simp
  linarith [dist_triangle4 (T k x) (T k (u m)) (T_lim (u m)) (T_lim x), hN k hk]

private lemma integrable_bochner_density_pairing {Ω : Type u} {K : Type v}
    [MeasurableSpace Ω] {μ : Measure Ω} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] {lam : Measure K}
    {gk : Ω → K → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hgk_int : ∀ᵐ ω ∂μ, Integrable (gk ω) lam)
    (hgk_meas : ∀ ψ : C(K, ℝ), AEStronglyMeasurable (fun ω ↦ ∫ z, ψ z * gk ω z ∂lam) μ)
    (hgk_nn : ∀ᵐ ω ∂μ, ∀ᵐ z ∂lam, 0 ≤ gk ω z)
    (hgk_bdd : ∀ᵐ ω ∂μ, ∫ z, gk ω z ∂lam ≤ M)
    {Ψ : Ω → C(K, ℝ)} (hΨ : Integrable Ψ μ) :
    Integrable (fun ω ↦ ∫ z, Ψ ω z * gk ω z ∂lam) μ ∧
      (∀ᵐ ω ∂μ, |∫ z, Ψ ω z * gk ω z ∂lam| ≤ M * ‖Ψ ω‖) ∧
      |∫ ω, (∫ z, Ψ ω z * gk ω z ∂lam) ∂μ| ≤ M * ∫ ω, ‖Ψ ω‖ ∂μ := by
  have hpoint : ∀ᵐ ω ∂μ, ∀ ψ : C(K, ℝ), Integrable (fun z ↦ ψ z * gk ω z) lam ∧
      |∫ z, ψ z * gk ω z ∂lam| ≤ M * ‖ψ‖ := by
    filter_upwards [hgk_int, hgk_nn, hgk_bdd] with ω h_int h_nn h_bdd ψ
    have hint_ψ := h_int.bdd_mul ψ.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ContinuousMap.norm_coe_le_norm ψ z)
    refine ⟨hint_ψ, ?_⟩
    calc |∫ z, ψ z * gk ω z ∂lam| ≤ ∫ z, ‖ψ z * gk ω z‖ ∂lam := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ z, ‖ψ‖ * gk ω z ∂lam := integral_mono_ae hint_ψ.norm (h_int.const_mul ‖ψ‖) <|
          h_nn.mono fun z hz ↦ by
            dsimp only
            rw [norm_mul, Real.norm_of_nonneg hz]
            exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm ψ z) hz
      _ ≤ M * ‖ψ‖ := by
          rw [integral_const_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right h_bdd (norm_nonneg ψ)
  have hsimple : ∀ Φ : SimpleFunc Ω C(K, ℝ),
      AEStronglyMeasurable (fun ω ↦ ∫ z, Φ ω z * gk ω z ∂lam) μ := by
    intro Φ
    induction Φ using SimpleFunc.induction with
    | @const ψ s hs =>
      have heq : (fun ω ↦ ∫ z, (SimpleFunc.piecewise s hs (SimpleFunc.const Ω ψ)
          (SimpleFunc.const Ω 0) ω) z * gk ω z ∂lam) =
          s.indicator (fun ω ↦ ∫ z, ψ z * gk ω z ∂lam) := by
        ext ω; by_cases hω : ω ∈ s <;> simp [hω]
      exact heq ▸ (hgk_meas ψ).indicator hs
    | @add Φ₁ Φ₂ _ h₁ h₂ =>
      refine (h₁.add h₂).congr (hpoint.mono fun ω hω ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [← integral_add (hω (Φ₁ ω)).1 (hω (Φ₂ ω)).1]
      congr 1 with z
      exact (add_mul (Φ₁ ω z) (Φ₂ ω z) (gk ω z)).symm
  set Ψ₀ := hΨ.aestronglyMeasurable.mk Ψ
  have hΨ₀ : StronglyMeasurable Ψ₀ := hΨ.aestronglyMeasurable.stronglyMeasurable_mk
  have hmeas₀ : AEStronglyMeasurable (fun ω ↦ ∫ z, Ψ₀ ω z * gk ω z ∂lam) μ := by
    refine aestronglyMeasurable_of_tendsto_ae Filter.atTop (fun n ↦ hsimple (hΨ₀.approx n)) ?_
    filter_upwards [hpoint] with ω hω
    have hcont : Continuous (fun ψ : C(K, ℝ) ↦ ∫ z, ψ z * gk ω z ∂lam) := by
      refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal M) fun ψ₁ ψ₂ ↦ ?_).continuous
      rw [Real.dist_eq, ← integral_sub (hω ψ₁).1 (hω ψ₂).1, Real.coe_toNNReal M hM, dist_eq_norm]
      have hsub : (fun z ↦ ψ₁ z * gk ω z - ψ₂ z * gk ω z) =
          fun z ↦ (ψ₁ - ψ₂ : C(K, ℝ)) z * gk ω z := by ext z; simp [sub_mul]
      exact hsub ▸ (hω (ψ₁ - ψ₂)).2
    exact (hcont.tendsto (Ψ₀ ω)).comp (hΨ₀.tendsto_approx ω)
  have hmeas : AEStronglyMeasurable (fun ω ↦ ∫ z, Ψ ω z * gk ω z ∂lam) μ :=
    hmeas₀.congr (hΨ.aestronglyMeasurable.ae_eq_mk.symm.mono fun ω hω ↦ by
      dsimp only; rw [show Ψ₀ ω = Ψ ω from hω])
  have hbdd : ∀ᵐ ω ∂μ, |∫ z, Ψ ω z * gk ω z ∂lam| ≤ M * ‖Ψ ω‖ :=
    hpoint.mono fun ω hω ↦ (hω (Ψ ω)).2
  have hint : Integrable (fun ω ↦ ∫ z, Ψ ω z * gk ω z ∂lam) μ :=
    (hΨ.norm.const_mul M).mono' hmeas
      (hbdd.mono fun _ hω ↦ by simpa only [Real.norm_eq_abs] using hω)
  refine ⟨hint, hbdd, ?_⟩
  calc |∫ ω, (∫ z, Ψ ω z * gk ω z ∂lam) ∂μ|
      ≤ ∫ ω, ‖∫ z, Ψ ω z * gk ω z ∂lam‖ ∂μ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ ω, M * ‖Ψ ω‖ ∂μ := integral_mono_ae hint.norm (hΨ.norm.const_mul M)
        (hbdd.mono fun _ hω ↦ by simpa only [Real.norm_eq_abs] using hω)
    _ = M * ∫ ω, ‖Ψ ω‖ ∂μ := integral_const_mul M _

/-- **Sequential Weak-Star Compactness for Parameterized Radon Measures.**
Given a finite measure space $(\Omega, \mu)$ with separable $L^1(\Omega, \mu)$ and a compact
metrizable Borel space $K$ with reference measure $\lambda$, any sequence of fiberwise
nonnegative integrable densities $g_k : \Omega \to K \to \mathbb{R}$ with uniformly bounded
fiberwise mass $\int_K g_k(\omega, z)\,d\lambda(z) \le M$ admits a subsequence converging in
`TendstoParameterizedWeakStar` to a `IsParameterizedRadonFamily` $\nu : \Omega \to
\mathcal{M}_+(K)$. -/
theorem exists_subseq_tendstoParameterizedWeakStar {Ω : Type u} {K : Type v}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] [SeparableSpace (Lp ℝ 1 μ)]
    [TopologicalSpace K] [CompactSpace K] [MetrizableSpace K]
    [MeasurableSpace K] [BorelSpace K] (lam : Measure K)
    {g : ℕ → Ω → K → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg_int : ∀ k, ∀ᵐ ω ∂μ, Integrable (g k ω) lam)
    (hg_meas : ∀ k (ψ : C(K, ℝ)), AEStronglyMeasurable (fun ω ↦ ∫ z, ψ z * g k ω z ∂lam) μ)
    (hg_nn : ∀ k, ∀ᵐ ω ∂μ, ∀ᵐ z ∂lam, 0 ≤ g k ω z)
    (hg_bdd : ∀ k, ∀ᵐ ω ∂μ, ∫ z, g k ω z ∂lam ≤ M) :
    ∃ (φ : ℕ → ℕ) (ν : Ω → Measure K), StrictMono φ ∧
      IsParameterizedRadonFamily μ ν M ∧
      TendstoParameterizedWeakStar μ lam (g ∘ φ) ν := by
  classical
  obtain ⟨D, h1D, hD_dense, _⟩ := exists_countable_dense_rat_submodule K
  have : Nonempty ↥D := ⟨⟨1, h1D⟩⟩
  let F : ↥D → ℕ → Ω → ℝ := fun ψ k ω ↦ ∫ z, ψ.1 z * g k ω z ∂lam
  have hF_bdd : ∀ (ψ : ↥D) (k : ℕ), ∀ᵐ ω ∂μ, |F ψ k ω| ≤ M * ‖ψ.1‖ := fun ψ k ↦
    (integrable_bochner_density_pairing hM (hg_int k) (hg_meas k) (hg_nn k) (hg_bdd k)
      (integrable_const ψ.1)).2.1
  obtain ⟨φ, ℓ, hφ, hℓ_meas, hℓ_bdd, hℓ_conv⟩ := exists_diag_weakStar_Linfty μ
    (fun ψ : ↥D ↦ mul_nonneg hM (norm_nonneg ψ.1)) (fun ψ k ↦ hg_meas k ψ.1) hF_bdd
  have hℓ_int : ∀ ψ : ↥D, Integrable (ℓ ψ) μ := fun ψ ↦
    (integrable_const (M * ‖ψ.1‖)).mono' (hℓ_meas ψ)
      ((hℓ_bdd ψ).mono fun _ hω ↦ by simpa only [Real.norm_eq_abs] using hω)
  have hset_conv : ∀ (ψ : ↥D) (s : Set Ω), MeasurableSet s →
      Filter.Tendsto (fun k ↦ ∫ ω in s, F ψ (φ k) ω ∂μ)
        Filter.atTop (nhds (∫ ω in s, ℓ ψ ω ∂μ)) := by
    intro ψ s hs
    have ht := hℓ_conv ψ _
      ((integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top μ s)).integrable_indicator hs)
    have h1 : (fun k ↦ ∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω * F ψ (φ k) ω ∂μ) =
        fun k ↦ ∫ ω in s, F ψ (φ k) ω ∂μ := by
      ext k; rw [← integral_indicator hs]; congr 1 with ω; by_cases hω : ω ∈ s <;> simp [hω]
    have h2 : ∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω * ℓ ψ ω ∂μ = ∫ ω in s, ℓ ψ ω ∂μ := by
      rw [← integral_indicator hs]; congr 1 with ω; by_cases hω : ω ∈ s <;> simp [hω]
    rw [← h1, ← h2]; exact ht
  have hae_lin : ∀ t : ℚ × ℚ × ↥D × ↥D, ∀ᵐ ω ∂μ,
      ℓ (t.1 • t.2.2.1 + t.2.1 • t.2.2.2) ω =
        (t.1 : ℝ) * ℓ t.2.2.1 ω + (t.2.1 : ℝ) * ℓ t.2.2.2 ω := by
    rintro ⟨p, q, ψ₁, ψ₂⟩
    refine ae_eq_of_forall_setIntegral_eq (hℓ_int _)
      (((hℓ_int ψ₁).const_mul (p : ℝ)).add ((hℓ_int ψ₂).const_mul (q : ℝ))) fun s hs ↦ ?_
    have hrhs_tend : Filter.Tendsto
        (fun k ↦ (p : ℝ) * (∫ ω in s, F ψ₁ (φ k) ω ∂μ) + (q : ℝ) * ∫ ω in s, F ψ₂ (φ k) ω ∂μ)
        Filter.atTop (nhds (∫ ω in s, ((p : ℝ) * ℓ ψ₁ ω + (q : ℝ) * ℓ ψ₂ ω) ∂μ)) := by
      rw [integral_add ((hℓ_int ψ₁).const_mul _).integrableOn
        ((hℓ_int ψ₂).const_mul _).integrableOn, integral_const_mul, integral_const_mul]
      exact ((hset_conv ψ₁ s hs).const_mul _).add ((hset_conv ψ₂ s hs).const_mul _)
    refine tendsto_nhds_unique (hset_conv _ s hs) (hrhs_tend.congr fun k ↦ ?_)
    have hF1 := (integrable_bochner_density_pairing hM (hg_int (φ k)) (hg_meas (φ k))
      (hg_nn (φ k)) (hg_bdd (φ k)) (integrable_const ψ₁.1)).1.integrableOn (s := s)
    have hF2 := (integrable_bochner_density_pairing hM (hg_int (φ k)) (hg_meas (φ k))
      (hg_nn (φ k)) (hg_bdd (φ k)) (integrable_const ψ₂.1)).1.integrableOn (s := s)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hF1.const_mul _) (hF2.const_mul _)]
    refine setIntegral_congr_ae hs ((hg_int (φ k)).mono fun ω h_int _ ↦ ?_)
    have hi₁ := h_int.bdd_mul ψ₁.1.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ContinuousMap.norm_coe_le_norm ψ₁.1 z)
    have hi₂ := h_int.bdd_mul ψ₂.1.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ContinuousMap.norm_coe_le_norm ψ₂.1 z)
    change (p : ℝ) * ∫ z, ψ₁.1 z * g (φ k) ω z ∂lam +
        (q : ℝ) * ∫ z, ψ₂.1 z * g (φ k) ω z ∂lam =
      ∫ z, (p • ψ₁ + q • ψ₂).1 z * g (φ k) ω z ∂lam
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi₁.const_mul _) (hi₂.const_mul _)]
    congr 1 with z; simp [Rat.smul_def, add_mul, mul_assoc]
  have hae_pos : ∀ ψ : ↥D, ∀ᵐ ω ∂μ, (∀ z, 0 ≤ ψ.1 z) → 0 ≤ ℓ ψ ω := fun ψ ↦ by
    by_cases hψ : ∀ z, 0 ≤ ψ.1 z
    · refine (ae_le_of_forall_setIntegral_le (integrable_const (0 : ℝ)) (hℓ_int ψ) fun s hs ↦ ?_
        ).mono fun _ hω _ ↦ hω
      rw [setIntegral_const, smul_zero]
      refine ge_of_tendsto (hset_conv ψ s hs) (Filter.Eventually.of_forall fun k ↦ ?_)
      exact setIntegral_nonneg_ae hs ((hg_nn (φ k)).mono fun ω h_nn _ ↦
        integral_nonneg_of_ae (h_nn.mono fun z hz ↦ mul_nonneg (hψ z) hz))
    · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (hψ h)
  let Good : Ω → Prop := fun ω ↦
    (∀ (p q : ℚ) (ψ₁ ψ₂ : ↥D), ℓ (p • ψ₁ + q • ψ₂) ω = (p : ℝ) * ℓ ψ₁ ω + (q : ℝ) * ℓ ψ₂ ω) ∧
    (∀ ψ : ↥D, (∀ z, 0 ≤ ψ.1 z) → 0 ≤ ℓ ψ ω) ∧ (∀ ψ : ↥D, |ℓ ψ ω| ≤ M * ‖ψ.1‖)
  have hGood_ae : ∀ᵐ ω ∂μ, Good ω := by
    filter_upwards [ae_all_iff.mpr hae_lin, ae_all_iff.mpr hae_pos, ae_all_iff.mpr hℓ_bdd]
      with ω h₁ h₂ h₃ using ⟨fun p q ψ₁ ψ₂ ↦ h₁ (p, q, ψ₁, ψ₂), h₂, h₃⟩
  have hL_ex : ∀ ω : Ω, ∃ L : C(K, ℝ) →ₗ[ℝ] ℝ,
      (∀ φ_fn : C(K, ℝ), 0 ≤ φ_fn → 0 ≤ L φ_fn) ∧ (∀ φ_fn : C(K, ℝ), |L φ_fn| ≤ M * ‖φ_fn‖) ∧
      (Good ω → ∀ ψ : ↥D, L ψ.1 = ℓ ψ ω) := fun ω ↦ by
    by_cases hω : Good ω
    · obtain ⟨L, hpos, hbdd, hon⟩ := extend_rat_linear_positive h1D hD_dense hM hω.1 hω.2.1 hω.2.2
      exact ⟨L, hpos, hbdd, fun _ ↦ hon⟩
    · exact ⟨0, fun _ _ ↦ le_rfl, fun φ_fn ↦ by simp [mul_nonneg hM (norm_nonneg φ_fn)],
        fun h ↦ False.elim (hω h)⟩
  let L : Ω → C(K, ℝ) →ₗ[ℝ] ℝ := fun ω ↦ Classical.choose (hL_ex ω)
  have hL_spec := fun ω ↦ Classical.choose_spec (hL_ex ω)
  let ν : Ω → Measure K := fun ω ↦
    Classical.choose (LinearMap.exists_regular_integral_eq (L ω) (hL_spec ω).1)
  have hν_spec := fun ω ↦
    Classical.choose_spec (LinearMap.exists_regular_integral_eq (L ω) (hL_spec ω).1)
  have hν_fin : ∀ ω, IsFiniteMeasure (ν ω) := fun ω ↦ by
    have : (ν ω).Regular := (hν_spec ω).1; exact ⟨isCompact_univ.measure_lt_top⟩
  have hν_mass : ∀ ω, (ν ω).real Set.univ ≤ M := fun ω ↦ by
    have h1_int : (ν ω).real Set.univ = L ω 1 := by simpa [integral_const] using (hν_spec ω).2 1
    have h1_norm : ‖(1 : C(K, ℝ))‖ ≤ 1 :=
      (ContinuousMap.norm_le (1 : C(K, ℝ)) zero_le_one).mpr fun _ ↦ by simp
    exact h1_int ▸ (le_abs_self _).trans (((hL_spec ω).2.1 1).trans
      (mul_le_of_le_one_right hM h1_norm))
  have hDR : DenseRange ((↑) : ↥D → C(K, ℝ)) := by rwa [DenseRange, Subtype.range_coe]
  have hν_meas : ∀ ψ : C(K, ℝ), AEStronglyMeasurable (fun ω ↦ ∫ z, ψ z ∂(ν ω)) μ := fun ψ ↦ by
    have hex_seq : ∀ n : ℕ, ∃ q : ↥D, dist ψ q.1 < 1 / (n + 1 : ℝ) := fun n ↦ by
      obtain ⟨qv, hqD, hd⟩ :=
        Metric.mem_closure_iff.mp (hD_dense ψ) (1 / (n + 1 : ℝ)) (by positivity)
      exact ⟨⟨qv, hqD⟩, hd⟩
    let qseq : ℕ → ↥D := fun n ↦ Classical.choose (hex_seq n)
    have hq_tend : Filter.Tendsto (fun n ↦ (qseq n).1) Filter.atTop (nhds ψ) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_comm]
      exact (Classical.choose_spec (hex_seq n)).trans <|
        ((one_div_le_one_div (by positivity) (by positivity)).mpr
          (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN
    have hq_meas : ∀ n, AEStronglyMeasurable (fun ω ↦ ∫ z, (qseq n).1 z ∂(ν ω)) μ := fun n ↦
      (hℓ_meas (qseq n)).congr <| hGood_ae.mono fun ω hω ↦ by
        dsimp only
        rw [(hν_spec ω).2 (qseq n).1, (hL_spec ω).2.2 hω (qseq n)]
    refine aestronglyMeasurable_of_tendsto_ae Filter.atTop hq_meas
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hL_cont : Continuous (L ω) :=
      (LipschitzWith.of_dist_le_mul (K := Real.toNNReal M) fun φ₁ φ₂ ↦ by
        rw [Real.dist_eq, ← map_sub, Real.coe_toNNReal M hM, dist_eq_norm]
        exact (hL_spec ω).2.1 (φ₁ - φ₂)).continuous
    rw [(hν_spec ω).2 ψ]
    exact ((hL_cont.tendsto ψ).comp hq_tend).congr fun n ↦ ((hν_spec ω).2 (qseq n).1).symm
  have hν_radon : IsParameterizedRadonFamily μ ν M :=
    ⟨hM, fun ω ↦ (hν_spec ω).1, hν_fin, hν_mass, hν_meas⟩
  have hind_conv : ∀ (ψ : C(K, ℝ)) (s : Set Ω), MeasurableSet s →
      Filter.Tendsto (fun k ↦ ∫ ω, (∫ z, (s.indicator (fun _ ↦ ψ) ω) z * g (φ k) ω z ∂lam) ∂μ)
        Filter.atTop (nhds (∫ ω, (∫ z, (s.indicator (fun _ ↦ ψ) ω) z ∂(ν ω)) ∂μ)) := by
    intro ψ s hs
    have hC_nn : 0 ≤ M * μ.real s := mul_nonneg hM measureReal_nonneg
    have hclosed : IsClosed {ψ' : C(K, ℝ) |
        Filter.Tendsto (fun k ↦ ∫ ω, (∫ z, (s.indicator (fun _ ↦ ψ') ω) z * g (φ k) ω z ∂lam) ∂μ)
          Filter.atTop (nhds (∫ ω, (∫ z, (s.indicator (fun _ ↦ ψ') ω) z ∂(ν ω)) ∂μ))} := by
      refine isClosed_setOf_tendsto_of_lipschitz (C := Real.toNNReal (M * μ.real s))
        (fun k ↦ LipschitzWith.of_dist_le_mul fun ψ₁ ψ₂ ↦ ?_)
        (LipschitzWith.of_dist_le_mul fun ψ₁ ψ₂ ↦ ?_)
      · have hi1 := integrable_bochner_density_pairing hM (hg_int (φ k)) (hg_meas (φ k))
          (hg_nn (φ k)) (hg_bdd (φ k)) ((integrable_const ψ₁).indicator hs)
        have hi2 := integrable_bochner_density_pairing hM (hg_int (φ k)) (hg_meas (φ k))
          (hg_nn (φ k)) (hg_bdd (φ k)) ((integrable_const ψ₂).indicator hs)
        have hisub := integrable_bochner_density_pairing hM (hg_int (φ k)) (hg_meas (φ k))
          (hg_nn (φ k)) (hg_bdd (φ k)) ((integrable_const (ψ₁ - ψ₂)).indicator hs)
        rw [Real.dist_eq, ← integral_sub hi1.1 hi2.1, Real.coe_toNNReal _ hC_nn, dist_eq_norm]
        have hcongr : ∫ ω, ((∫ z, (s.indicator (fun _ ↦ ψ₁) ω) z * g (φ k) ω z ∂lam) -
            ∫ z, (s.indicator (fun _ ↦ ψ₂) ω) z * g (φ k) ω z ∂lam) ∂μ =
            ∫ ω, (∫ z, (s.indicator (fun _ ↦ ψ₁ - ψ₂) ω) z * g (φ k) ω z ∂lam) ∂μ := by
          refine integral_congr_ae ((hg_int (φ k)).mono fun ω h_int ↦ ?_)
          dsimp only
          by_cases hω : ω ∈ s
          · simp only [hω, indicator_of_mem]
            rw [← integral_sub
              (h_int.bdd_mul ψ₁.continuous.aestronglyMeasurable
                (Filter.Eventually.of_forall fun z ↦ ContinuousMap.norm_coe_le_norm ψ₁ z))
              (h_int.bdd_mul ψ₂.continuous.aestronglyMeasurable
                (Filter.Eventually.of_forall fun z ↦ ContinuousMap.norm_coe_le_norm ψ₂ z))]
            congr 1 with z; simp [sub_mul]
          · simp [hω]
        rw [hcongr]
        refine hisub.2.2.trans_eq ?_
        have hnorm_ind : (fun ω ↦ ‖s.indicator (fun _ ↦ ψ₁ - ψ₂) ω‖) =
            s.indicator (fun _ ↦ ‖ψ₁ - ψ₂‖) := by
          ext ω; by_cases hω : ω ∈ s <;> simp [hω]
        rw [hnorm_ind, integral_indicator_const _ hs, smul_eq_mul]; ring
      · have hi1 := hν_radon.integrable_bochner_pairing ((integrable_const ψ₁).indicator hs)
        have hi2 := hν_radon.integrable_bochner_pairing ((integrable_const ψ₂).indicator hs)
        rw [Real.dist_eq, ← integral_sub hi1 hi2, Real.coe_toNNReal _ hC_nn, dist_eq_norm]
        have hcongr : (fun ω ↦ (∫ z, (s.indicator (fun _ ↦ ψ₁) ω) z ∂(ν ω)) -
            ∫ z, (s.indicator (fun _ ↦ ψ₂) ω) z ∂(ν ω)) =
            fun ω ↦ ∫ z, (s.indicator (fun _ ↦ ψ₁ - ψ₂) ω) z ∂(ν ω) := by
          ext ω
          by_cases hω : ω ∈ s
          · simp only [hω, indicator_of_mem]
            have : IsFiniteMeasure (ν ω) := hν_radon.isFiniteMeasure ω
            exact (integral_sub
              (Integrable.of_bound ψ₁.continuous.aestronglyMeasurable ‖ψ₁‖
                (Filter.Eventually.of_forall fun z ↦ ContinuousMap.norm_coe_le_norm ψ₁ z))
              (Integrable.of_bound ψ₂.continuous.aestronglyMeasurable ‖ψ₂‖
                (Filter.Eventually.of_forall fun z ↦ ContinuousMap.norm_coe_le_norm ψ₂ z))).symm
          · simp [hω]
        rw [hcongr]
        refine (hν_radon.abs_integral_bochner_pairing_le
          ((integrable_const (ψ₁ - ψ₂)).indicator hs)).trans_eq ?_
        have hnorm_ind : (fun ω ↦ ‖s.indicator (fun _ ↦ ψ₁ - ψ₂) ω‖) =
            s.indicator (fun _ ↦ ‖ψ₁ - ψ₂‖) := by
          ext ω; by_cases hω : ω ∈ s <;> simp [hω]
        rw [hnorm_ind, integral_indicator_const _ hs, smul_eq_mul]; ring
    refine hDR.induction_on ψ hclosed fun q ↦ ?_
    have h1 : (fun k ↦ ∫ ω, (∫ z, (s.indicator (fun _ ↦ q.1) ω) z * g (φ k) ω z ∂lam) ∂μ) =
        fun k ↦ ∫ ω in s, F q (φ k) ω ∂μ := by
      ext k; rw [← integral_indicator hs]; congr 1 with ω; by_cases hω : ω ∈ s <;> simp [hω, F]
    have h2 : ∫ ω, (∫ z, (s.indicator (fun _ ↦ q.1) ω) z ∂(ν ω)) ∂μ = ∫ ω in s, ℓ q ω ∂μ := by
      have hind_eq : ∫ ω, (∫ z, (s.indicator (fun _ ↦ q.1) ω) z ∂(ν ω)) ∂μ =
          ∫ ω in s, (∫ z, q.1 z ∂(ν ω)) ∂μ := by
        rw [← integral_indicator hs]; congr 1 with ω; by_cases hω : ω ∈ s <;> simp [hω]
      rw [hind_eq]
      refine setIntegral_congr_ae hs (hGood_ae.mono fun ω hω _ ↦ ?_)
      rw [(hν_spec ω).2 q.1, (hL_spec ω).2.2 hω q]
    rw [h1, h2]; exact hset_conv q s hs
  refine ⟨φ, ν, hφ, hν_radon, fun Ψ hΨ ↦ ?_⟩
  refine Integrable.induction
    (P := fun Ψ : Ω → C(K, ℝ) ↦
      Filter.Tendsto (fun k ↦ ∫ ω, (∫ z, Ψ ω z * g (φ k) ω z ∂lam) ∂μ)
        Filter.atTop (nhds (∫ ω, (∫ z, Ψ ω z ∂(ν ω)) ∂μ)))
    (fun c s hs _ ↦ hind_conv c s hs) (fun f₁ f₂ hdisj hf₁ hf₂ hp₁ hp₂ ↦ ?_) ?_
    (fun f₁ f₂ hae _ hp₁ ↦ ?_) hΨ
  · have h_lhs : (fun k ↦ ∫ ω, (∫ z, (f₁ + f₂) ω z * g (φ k) ω z ∂lam) ∂μ) =
        fun k ↦ (∫ ω, (∫ z, f₁ ω z * g (φ k) ω z ∂lam) ∂μ) +
          ∫ ω, (∫ z, f₂ ω z * g (φ k) ω z ∂lam) ∂μ := by
      ext k
      rw [← integral_add
        (integrable_bochner_density_pairing hM (hg_int (φ k)) (hg_meas (φ k)) (hg_nn (φ k))
          (hg_bdd (φ k)) hf₁).1
        (integrable_bochner_density_pairing hM (hg_int (φ k)) (hg_meas (φ k)) (hg_nn (φ k))
          (hg_bdd (φ k)) hf₂).1]
      congr 1 with ω
      by_cases h0 : f₁ ω = 0
      · simp [Pi.add_apply, h0]
      · have h2 : f₂ ω = 0 := Function.notMem_support.mp (hdisj.notMem_of_mem_left h0)
        simp [Pi.add_apply, h2]
    have h_rhs : ∫ ω, (∫ z, (f₁ + f₂) ω z ∂(ν ω)) ∂μ =
        (∫ ω, (∫ z, f₁ ω z ∂(ν ω)) ∂μ) + ∫ ω, (∫ z, f₂ ω z ∂(ν ω)) ∂μ := by
      rw [← integral_add (hν_radon.integrable_bochner_pairing hf₁)
        (hν_radon.integrable_bochner_pairing hf₂)]
      congr 1 with ω
      by_cases h0 : f₁ ω = 0
      · simp [Pi.add_apply, h0]
      · have h2 : f₂ ω = 0 := Function.notMem_support.mp (hdisj.notMem_of_mem_left h0)
        simp [Pi.add_apply, h2]
    rw [h_lhs, h_rhs]; exact hp₁.add hp₂
  · refine isClosed_setOf_tendsto_of_lipschitz (C := Real.toNNReal M)
      (fun k ↦ LipschitzWith.of_dist_le_mul fun F₁ F₂ ↦ ?_)
      (LipschitzWith.of_dist_le_mul fun F₁ F₂ ↦ ?_)
    · have hi1 := integrable_bochner_density_pairing hM (hg_int (φ k)) (hg_meas (φ k))
        (hg_nn (φ k)) (hg_bdd (φ k)) (L1.integrable_coeFn F₁)
      have hi2 := integrable_bochner_density_pairing hM (hg_int (φ k)) (hg_meas (φ k))
        (hg_nn (φ k)) (hg_bdd (φ k)) (L1.integrable_coeFn F₂)
      have hisub := integrable_bochner_density_pairing hM (hg_int (φ k)) (hg_meas (φ k))
        (hg_nn (φ k)) (hg_bdd (φ k)) ((L1.integrable_coeFn F₁).sub (L1.integrable_coeFn F₂))
      rw [Real.dist_eq, ← integral_sub hi1.1 hi2.1, Real.coe_toNNReal M hM,
        L1.dist_eq_integral_dist]
      have hcongr : ∫ ω, ((∫ z, F₁ ω z * g (φ k) ω z ∂lam) -
          ∫ z, F₂ ω z * g (φ k) ω z ∂lam) ∂μ =
          ∫ ω, (∫ z, (F₁ ω - F₂ ω) z * g (φ k) ω z ∂lam) ∂μ := by
        refine integral_congr_ae ((hg_int (φ k)).mono fun ω h_int ↦ ?_)
        dsimp only
        rw [← integral_sub
          (h_int.bdd_mul (F₁ ω).continuous.aestronglyMeasurable
            (Filter.Eventually.of_forall fun z ↦ ContinuousMap.norm_coe_le_norm (F₁ ω) z))
          (h_int.bdd_mul (F₂ ω).continuous.aestronglyMeasurable
            (Filter.Eventually.of_forall fun z ↦ ContinuousMap.norm_coe_le_norm (F₂ ω) z))]
        congr 1 with z; simp [sub_mul]
      rw [hcongr]
      simpa only [dist_eq_norm, Pi.sub_apply] using hisub.2.2
    · have hi1 := hν_radon.integrable_bochner_pairing (L1.integrable_coeFn F₁)
      have hi2 := hν_radon.integrable_bochner_pairing (L1.integrable_coeFn F₂)
      rw [Real.dist_eq, ← integral_sub hi1 hi2, Real.coe_toNNReal M hM, L1.dist_eq_integral_dist]
      have hcongr : (fun ω ↦ (∫ z, F₁ ω z ∂(ν ω)) - ∫ z, F₂ ω z ∂(ν ω)) =
          fun ω ↦ ∫ z, (F₁ ω - F₂ ω) z ∂(ν ω) := funext fun ω ↦ by
        have : IsFiniteMeasure (ν ω) := hν_radon.isFiniteMeasure ω
        exact (integral_sub
          (Integrable.of_bound (F₁ ω).continuous.aestronglyMeasurable ‖F₁ ω‖
            (Filter.Eventually.of_forall fun z ↦ ContinuousMap.norm_coe_le_norm (F₁ ω) z))
          (Integrable.of_bound (F₂ ω).continuous.aestronglyMeasurable ‖F₂ ω‖
            (Filter.Eventually.of_forall fun z ↦ ContinuousMap.norm_coe_le_norm (F₂ ω) z))).symm
      rw [hcongr]
      simpa only [dist_eq_norm, Pi.sub_apply] using
        hν_radon.abs_integral_bochner_pairing_le
          ((L1.integrable_coeFn F₁).sub (L1.integrable_coeFn F₂))
  · have h1 : (fun k ↦ ∫ ω, (∫ z, f₁ ω z * g (φ k) ω z ∂lam) ∂μ) =
        fun k ↦ ∫ ω, (∫ z, f₂ ω z * g (φ k) ω z ∂lam) ∂μ :=
      funext fun _ ↦ integral_congr_ae (hae.mono fun _ hω ↦ by dsimp only; rw [hω])
    have h2 : ∫ ω, (∫ z, f₁ ω z ∂(ν ω)) ∂μ = ∫ ω, (∫ z, f₂ ω z ∂(ν ω)) ∂μ :=
      integral_congr_ae (hae.mono fun _ hω ↦ by dsimp only; rw [hω])
    simpa only [h1, h2] using hp₁

/-- **Probability-Measure Sequential Weak-Star Compactness.**
When $K$ is nonempty and $\int_K g_k(\omega, z)\,d\lambda(z) = 1$ almost everywhere, the
subsequential limit family $\nu$ can be chosen so that $\nu_\omega$ is a regular Borel
probability measure on $K$ for *every* $\omega \in \Omega$. -/
theorem exists_subseq_tendstoParameterizedWeakStar_prob {Ω : Type u} {K : Type v}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] [SeparableSpace (Lp ℝ 1 μ)]
    [TopologicalSpace K] [CompactSpace K] [MetrizableSpace K] [Nonempty K]
    [MeasurableSpace K] [BorelSpace K] (lam : Measure K)
    {g : ℕ → Ω → K → ℝ}
    (hg_int : ∀ k, ∀ᵐ ω ∂μ, Integrable (g k ω) lam)
    (hg_meas : ∀ k (ψ : C(K, ℝ)), AEStronglyMeasurable (fun ω ↦ ∫ z, ψ z * g k ω z ∂lam) μ)
    (hg_nn : ∀ k, ∀ᵐ ω ∂μ, ∀ᵐ z ∂lam, 0 ≤ g k ω z)
    (hg_mass : ∀ k, ∀ᵐ ω ∂μ, ∫ z, g k ω z ∂lam = 1) :
    ∃ (φ : ℕ → ℕ) (ν : Ω → Measure K), StrictMono φ ∧
      IsParameterizedRadonFamily μ ν 1 ∧
      (∀ ω, IsProbabilityMeasure (ν ω)) ∧
      TendstoParameterizedWeakStar μ lam (g ∘ φ) ν := by
  classical
  obtain ⟨φ, ν₀, hφ, hν₀, htend₀⟩ := exists_subseq_tendstoParameterizedWeakStar μ lam zero_le_one
    hg_int hg_meas hg_nn fun k ↦ (hg_mass k).mono fun _ hω ↦ hω.le
  have hae_one : ∀ᵐ ω ∂μ, (ν₀ ω).real Set.univ = 1 :=
    htend₀.ae_real_univ_eq hν₀ fun k ↦ hg_mass (φ k)
  let z₀ : K := Classical.arbitrary K
  let eval_z₀ : C(K, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun ψ ↦ ψ z₀, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  obtain ⟨δ₀, hδ₀_reg, hδ₀_int⟩ := LinearMap.exists_regular_integral_eq eval_z₀ fun _ h ↦ h z₀
  have : IsFiniteMeasure δ₀ := ⟨isCompact_univ.measure_lt_top⟩
  have hδ₀_prob : IsProbabilityMeasure δ₀ := by
    have h1 : (δ₀ Set.univ).toReal = 1 := by
      rw [← measureReal_def]; simpa [eval_z₀, integral_const] using hδ₀_int 1
    exact ⟨(ENNReal.toReal_eq_one_iff (δ₀ Set.univ)).mp h1⟩
  let ν : Ω → Measure K := fun ω ↦ if (ν₀ ω).real Set.univ = 1 then ν₀ ω else δ₀
  have hν_ae : ν₀ =ᵐ[μ] ν := hae_one.mono fun ω hω ↦ by simp [ν, hω]
  have hν_prob : ∀ ω, IsProbabilityMeasure (ν ω) := fun ω ↦ by
    by_cases hω : (ν₀ ω).real Set.univ = 1
    · simp only [ν, hω, ↓reduceIte]
      have : IsFiniteMeasure (ν₀ ω) := hν₀.isFiniteMeasure ω
      rw [measureReal_def] at hω
      exact ⟨(ENNReal.toReal_eq_one_iff ((ν₀ ω) Set.univ)).mp hω⟩
    · simp [ν, hω, hδ₀_prob]
  have hν_radon : IsParameterizedRadonFamily μ ν 1 :=
    ⟨zero_le_one, fun ω ↦ by by_cases hω : (ν₀ ω).real Set.univ = 1 <;>
        simp [ν, hω, hν₀.regular ω, hδ₀_reg],
      fun ω ↦ by have := hν_prob ω; infer_instance,
      fun ω ↦ by have := hν_prob ω; simp,
      fun ψ ↦ (hν₀.aestronglyMeasurable_integral ψ).congr
        (hν_ae.mono fun _ hω ↦ by dsimp only; rw [hω])⟩
  exact ⟨φ, ν, hφ, hν_radon, hν_prob, htend₀.congr_ae hν_ae⟩

end Compactness

/-! ### Section 4: Concrete Witnesses and Hypothesis Sharpness -/

section Witnesses

/-- Stationary benchmark: a constant sequence of $\lambda$-integrable nonnegative densities
$g_k = g_0$ converges in `TendstoParameterizedWeakStar` to the density-weighted family
$\omega \mapsto \lambda.\mathrm{withDensity}(z \mapsto \mathrm{ofReal}(g_0(\omega, z)))$. -/
theorem tendstoParameterizedWeakStar_const {Ω : Type u} {K : Type v}
    [MeasurableSpace Ω] (μ : Measure Ω) [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] (lam : Measure K)
    {g₀ : Ω → K → ℝ} (hg₀_int : ∀ᵐ ω ∂μ, Integrable (g₀ ω) lam)
    (hg₀_nn : ∀ᵐ ω ∂μ, ∀ᵐ z ∂lam, 0 ≤ g₀ ω z) :
    TendstoParameterizedWeakStar μ lam (fun _ ↦ g₀)
      (fun ω ↦ lam.withDensity fun z ↦ ENNReal.ofReal (g₀ ω z)) := by
  intro Ψ _
  have heq : ∫ ω, (∫ z, Ψ ω z * g₀ ω z ∂lam) ∂μ =
      ∫ ω, (∫ z, Ψ ω z ∂(lam.withDensity fun z ↦ ENNReal.ofReal (g₀ ω z))) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hg₀_int, hg₀_nn] with ω h_int h_nn
    rw [integral_withDensity_eq_integral_toReal_smul₀ h_int.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (h_nn.mono fun z hz ↦ by simp [ENNReal.toReal_ofReal hz, mul_comm])
  exact heq ▸ tendsto_const_nhds

/-- Singular-concentration benchmark: on the compact unit interval $K = [0, 1]$, the sequence of
shrinking-window probability densities $g_k(\omega, z) = (k + 1)\mathbf{1}_{[0, 1/(k + 1)]}(z)$
with respect to subspace Lebesgue measure converges in `TendstoParameterizedWeakStar` to the
Dirac family $\omega \mapsto \delta_0$. -/
theorem tendstoParameterizedWeakStar_concentrating_unitInterval {Ω : Type u}
    [MeasurableSpace Ω] (μ : Measure Ω) :
    TendstoParameterizedWeakStar μ
      (Measure.comap Subtype.val (volume : Measure ℝ) : Measure (Set.Icc (0 : ℝ) 1))
      (fun k _ z ↦ if (z : ℝ) ≤ 1 / (k + 1 : ℝ) then (k + 1 : ℝ) else 0)
      (fun _ ↦ Measure.dirac ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) := by
  let z₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let lam : Measure (Set.Icc (0 : ℝ) 1) := Measure.comap Subtype.val (volume : Measure ℝ)
  let gk : ℕ → Set.Icc (0 : ℝ) 1 → ℝ := fun k z ↦
    if (z : ℝ) ≤ 1 / (k + 1 : ℝ) then (k + 1 : ℝ) else 0
  have hsub_emb : MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have : IsFiniteMeasure lam := ⟨by
    rw [MeasurableEmbedding.comap_apply hsub_emb, Set.image_univ, Subtype.range_coe,
      Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  have hg_int : ∀ k, Integrable (gk k) lam := fun k ↦ by
    have hmeas : MeasurableSet {z : Set.Icc (0 : ℝ) 1 | (z : ℝ) ≤ 1 / (k + 1 : ℝ)} :=
      measurableSet_le measurable_subtype_coe measurable_const
    have heq : gk k = {z : Set.Icc (0 : ℝ) 1 | (z : ℝ) ≤ 1 / (k + 1 : ℝ)}.indicator
        (fun _ ↦ (k + 1 : ℝ)) := by
      ext z
      by_cases hz : (z : ℝ) ≤ 1 / (k + 1 : ℝ)
      · rw [Set.indicator_of_mem hz]; simp only [gk, hz, ↓reduceIte]
      · rw [Set.indicator_of_notMem hz]; simp only [gk, hz, ↓reduceIte]
    exact heq ▸ (integrableOn_const (C := (k + 1 : ℝ))
      (hs := measure_ne_top lam _)).integrable_indicator hmeas
  have hmass : ∀ k, ∫ z, gk k z ∂lam = 1 := fun k ↦ by
    have hk_le : 1 / (k + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hk_pos : (0 : ℝ) ≤ 1 / (k + 1 : ℝ) := by positivity
    let fk : ℝ → ℝ := fun x ↦ if x ≤ 1 / (k + 1 : ℝ) then (k + 1 : ℝ) else 0
    change ∫ z, fk (Subtype.val z) ∂(Measure.comap Subtype.val (volume : Measure ℝ)) = 1
    rw [← hsub_emb.integral_map, hsub_emb.map_comap, Subtype.range_coe]
    have hsub : Set.Icc (0 : ℝ) (1 / (k + 1 : ℝ)) ⊆ Set.Icc 0 1 :=
      Set.Icc_subset_Icc_right hk_le
    have heq : ∫ x in Set.Icc (0 : ℝ) 1, fk x =
        ∫ x in Set.Icc (0 : ℝ) (1 / (k + 1 : ℝ)), (k + 1 : ℝ) := by
      rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
      congr 1 with x
      by_cases hx1 : x ∈ Set.Icc (0 : ℝ) (1 / (k + 1 : ℝ))
      · rw [Set.indicator_of_mem (hsub hx1), Set.indicator_of_mem hx1]
        simp only [fk, hx1.2, ↓reduceIte]
      · rw [Set.indicator_of_notMem hx1]
        by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
        · rw [Set.indicator_of_mem hx]
          have hle : ¬ x ≤ 1 / (k + 1 : ℝ) := fun h ↦ hx1 ⟨hx.1, h⟩
          simp only [fk, hle, ↓reduceIte]
        · rw [Set.indicator_of_notMem hx]
    rw [heq, setIntegral_const, Real.volume_real_Icc_of_le hk_pos, sub_zero, smul_eq_mul,
      one_div_mul_cancel (by positivity)]
  intro Ψ hΨ
  have hp := fun k ↦ integrable_bochner_density_pairing zero_le_one
    (Filter.Eventually.of_forall fun (_ : Ω) ↦ hg_int k)
    (fun _ ↦ aestronglyMeasurable_const)
    (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun z ↦ by
      dsimp [gk]; split_ifs <;> positivity)
    (Filter.Eventually.of_forall fun _ ↦ (hmass k).le) hΨ
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖Ψ ω‖)
    (fun k ↦ (hp k).1.aestronglyMeasurable) hΨ.norm
    (fun k ↦ (hp k).2.1.mono fun ω hω ↦ by simpa only [Real.norm_eq_abs, one_mul] using hω)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [integral_dirac, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (Ψ ω).continuous.continuousAt (ε / 2)
    (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
  refine ⟨N, fun k hk ↦ ?_⟩
  have hi := (hg_int k).bdd_mul (Ψ ω).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ContinuousMap.norm_coe_le_norm (Ψ ω) z)
  have hconst : Ψ ω z₀ = ∫ z, Ψ ω z₀ * gk k z ∂lam := by
    rw [integral_const_mul, hmass k, mul_one]
  rw [Real.dist_eq, hconst, ← integral_sub hi ((hg_int k).const_mul _)]
  have hk_lt : 1 / (k + 1 : ℝ) < δ :=
    ((one_div_le_one_div (by positivity) (by positivity)).mpr
      (by exact_mod_cast Nat.succ_le_succ hk)).trans_lt hN
  have hdiff_cont : Continuous (fun z : Set.Icc (0 : ℝ) 1 ↦ |Ψ ω z - Ψ ω z₀|) :=
    ((Ψ ω).continuous.sub continuous_const).abs
  have hdiff_int : Integrable (fun z ↦ |Ψ ω z - Ψ ω z₀| * gk k z) lam :=
    (hg_int k).bdd_mul hdiff_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (add_le_add (ContinuousMap.norm_coe_le_norm (Ψ ω) z)
          (ContinuousMap.norm_coe_le_norm (Ψ ω) z₀)))
  calc |∫ z, (Ψ ω z * gk k z - Ψ ω z₀ * gk k z) ∂lam|
      ≤ ∫ z, |Ψ ω z - Ψ ω z₀| * gk k z ∂lam := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans <|
          integral_mono (hi.sub ((hg_int k).const_mul _)).norm hdiff_int fun z ↦ ?_
        have hnn : 0 ≤ gk k z := by dsimp [gk]; split_ifs <;> positivity
        rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hnn]
    _ ≤ ∫ z, (ε / 2) * gk k z ∂lam := by
        refine integral_mono hdiff_int ((hg_int k).const_mul _) fun z ↦ ?_
        dsimp [gk]; split_ifs with hz
        · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hdz : dist z z₀ < δ := by
            rw [Subtype.dist_eq, Real.dist_eq, show (z₀ : ℝ) = 0 from rfl, sub_zero,
              abs_of_nonneg z.2.1]
            exact hz.trans_lt hk_lt
          exact (Real.dist_eq (Ψ ω z) (Ψ ω z₀) ▸ hδ hdz).le
        · simp
    _ = ε / 2 := by rw [integral_const_mul, hmass k, mul_one]
    _ < ε := half_lt_self hε

/-- Sharpness of the uniform mass bound: without $\int_K g_k(\omega, z)\,d\lambda(z) \le M$, the
sequence of nonnegative densities $g_k(\omega, z) = k$ on a one-point probability space admits no
subsequence converging in `TendstoParameterizedWeakStar` to a finite measure family. -/
theorem not_exists_subseq_tendstoParameterizedWeakStar_unbounded :
    ¬ ∃ (φ : ℕ → ℕ) (ν : PUnit → Measure PUnit), StrictMono φ ∧
      IsFiniteMeasure (ν PUnit.unit) ∧
      TendstoParameterizedWeakStar (Measure.dirac PUnit.unit) (Measure.dirac PUnit.unit)
        ((fun (k : ℕ) (_ : PUnit) (_ : PUnit) ↦ (k : ℝ)) ∘ φ) ν := by
  rintro ⟨φ, ν, hφ, _, htend⟩
  have h1 := htend.tendsto_integral_mul_mass (integrable_const (1 : ℝ))
  simp only [Function.comp_def, integral_dirac, one_mul] at h1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h1 1 zero_lt_one
  obtain ⟨m, hm⟩ := exists_nat_gt (|(ν PUnit.unit).real Set.univ| + 1)
  let k := max N m
  have hlt := hN k (le_max_left N m)
  rw [Real.dist_eq] at hlt
  have hge : (m : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast (le_max_right N m).trans (hφ.id_le k)
  linarith [le_abs_self ((ν PUnit.unit).real Set.univ), (abs_lt.mp hlt).1, (abs_lt.mp hlt).2]

end Witnesses

end

end MeasureTheory
