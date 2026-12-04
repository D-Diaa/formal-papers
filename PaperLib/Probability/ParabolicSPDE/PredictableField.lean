module

public import PaperLib.Probability.ParabolicSPDE.PredictableApprox

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.Semigroup

/-!
# Elementary Predictable Approximation of Stopped Bessel-Lifted Noise

This module proves `ℱ t`-strong measurability of stopped space-time pairings of the Bessel-lifted
noise `G_δ σ` against heat kernels, and constructs bounded, adapted `spatialElemField`
approximations converging to the stopped field `1_{(0, τ]}(r) G_δ σ(r, ω, k, x)` in
`L^p((0, T] × Ω × ℝ^d; ℓ²)`.

## Main Results
1. `exists_stronglyMeasurable_ae_eq_setIntegral_besselPotential_mul_heatConv`: `ℱ t`-strong
   measurability of stopped pairings against `K_ε ⋆ ρ` for compactly supported smooth `ρ`.
2. `exists_stronglyMeasurable_ae_eq_setIntegral_besselPotential_mul_heatKernel`: `ℱ t`-strong
   measurability of stopped pairings against `K_ε(x₀ - ·)`.
3. `tendsto_lintegral_heatKernel_conv_sub_prod`, `tendsto_lintegral_shiftedTimeAvg_sub_prod`,
   `tendsto_lintegral_spatialBox_approx_prod`: product-space `L^p` approximation building blocks.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Topology TauCeti
open scoped Real ENNReal NNReal Convolution Laplacian

namespace ProbabilityTheory

/-! ### Section 1: `ℱ t`-strong measurability of stopped heat-kernel pairings -/

section HeatKernelAdaptedness

variable {d : ℕ} {Ω : Type*}

private lemma lsmul_enorm_le_one :
    ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ₑ ≤ 1 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_)
  simp [norm_mul]

private lemma eLpNorm_heatKernel_conv_le {ε : ℝ} (hε : 0 < ε) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (heatKernel ε ⋆ f) q volume ≤ eLpNorm f q volume := by
  have hK_int := integrable_heatKernel (E := EuclideanSpace ℝ (Fin d)) hε
  have hK_l1 : eLpNorm (heatKernel ε : EuclideanSpace ℝ (Fin d) → ℝ) 1 volume = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm hK_int.aestronglyMeasurable]
    have h1 := integral_heatKernel (E := EuclideanSpace ℝ (Fin d)) hε
    rw [← ENNReal.ofReal_one, ← h1,
      ofReal_integral_eq_lintegral_ofReal hK_int (.of_forall fun x => (heatKernel_pos hε x).le)]
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal (heatKernel_pos hε x).le]
  refine (MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ)
    hK_int.aestronglyMeasurable hf hq).trans ?_
  rw [hK_l1, mul_one]
  exact mul_le_of_le_one_left' lsmul_enorm_le_one

private lemma lintegral_enorm_heatKernel_conv_rpow_le {ε p : ℝ} (hε : 0 < ε) (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEStronglyMeasurable f volume) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖(heatKernel ε ⋆ f) x‖ₑ ^ p ≤
      ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖f x‖ₑ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : 1 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal hp
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hconv_sm : AEStronglyMeasurable (heatKernel ε ⋆ f) volume :=
    (integrable_heatKernel hε).aestronglyMeasurable.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf
  have hle := eLpNorm_heatKernel_conv_le hε hq1 hf
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hconv_sm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp0.le] at hle
  have hrpow := ENNReal.rpow_le_rpow hle hp0.le
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
    ENNReal.rpow_one, ENNReal.rpow_one] at hrpow

private lemma stopped_besselPotential_properties {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ} {T : ℝ≥0} {p δ : ℝ} (hp : 2 ≤ p)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0))) (hτT : ∀ ω, τ ω ≤ T)
    {σ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_joint : ∀ k, AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => besselPotentialOp δ (σ q.1 q.2.1 k) q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hG_sec : ∀ r ω k, AEStronglyMeasurable (besselPotentialOp δ (σ r ω k)) volume)
    (hG_fin : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) (τ ω),
      ∫⁻ x, (∑' k : ℕ, ‖besselPotentialOp δ (σ r ω k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
        ∂volume ∂nnvolume ∂P < ⊤)
    (k : ℕ) :
    let F : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun r ω x =>
      (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator (fun r => besselPotentialOp δ (σ r ω k) x) r
    AEStronglyMeasurable (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2)
        (nnvolume.prod (P.prod volume)) ∧
      (∀ r ω, AEStronglyMeasurable (F r ω) volume) ∧
      ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
        ∫⁻ x, ‖F r ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P < ⊤ := by
  intro F
  have hp0 : 0 < p := by linarith
  have hτ_meas : Measurable τ := measurable_of_Iic fun c => by
    have hset : τ ⁻¹' Set.Iic c = {ω | (τ ω : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0)} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, WithTop.coe_le_coe]
    rw [hset]; exact ℱ.le c _ (hτ c)
  have hF_joint : AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2)
      (nnvolume.prod (P.prod volume)) := by
    have hset : MeasurableSet
        {q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) | q.1 ∈ Set.Ioc (0 : ℝ≥0) (τ q.2.1)} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst (hτ_meas.comp (measurable_fst.comp measurable_snd)))
    have heq : (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2) =
        {q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) | q.1 ∈ Set.Ioc (0 : ℝ≥0) (τ q.2.1)}.indicator
          (fun q => besselPotentialOp δ (σ q.1 q.2.1 k) q.2.2) := by
      ext q
      by_cases hq : q.1 ∈ Set.Ioc (0 : ℝ≥0) (τ q.2.1)
      · have hq' : q ∈
            {q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) | q.1 ∈ Set.Ioc (0 : ℝ≥0) (τ q.2.1)} := hq
        simp only [F, Set.indicator_of_mem hq, Set.indicator_of_mem hq']
      · have hq' : q ∉
            {q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) | q.1 ∈ Set.Ioc (0 : ℝ≥0) (τ q.2.1)} := hq
        simp only [F, Set.indicator_of_notMem hq, Set.indicator_of_notMem hq']
    rw [heq]; exact (hG_joint k).indicator hset
  have hF_sec (r : ℝ≥0) (ω : Ω) : AEStronglyMeasurable (F r ω) volume := by
    by_cases hr : r ∈ Set.Ioc (0 : ℝ≥0) (τ ω)
    · simpa only [F, Set.indicator_of_mem hr] using hG_sec r ω k
    · simpa only [F, Set.indicator_of_notMem hr] using aestronglyMeasurable_const
  have hF_fin : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ x, ‖F r ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P < ⊤ := by
    refine lt_of_le_of_lt ?_ hG_fin
    refine lintegral_mono fun ω => ?_
    have hsub : Set.Ioc (0 : ℝ≥0) (τ ω) ⊆ Set.Ioc (0 : ℝ≥0) T := Set.Ioc_subset_Ioc_right (hτT ω)
    have hr_eq : (∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x, ‖F r ω x‖ₑ ^ p ∂volume ∂nnvolume) =
        ∫⁻ r in Set.Ioc (0 : ℝ≥0) (τ ω),
          ∫⁻ x, ‖besselPotentialOp δ (σ r ω k) x‖ₑ ^ p ∂volume ∂nnvolume := by
      have hind : (fun r => ∫⁻ x, ‖F r ω x‖ₑ ^ p ∂volume) =
          (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator
            (fun r => ∫⁻ x, ‖besselPotentialOp δ (σ r ω k) x‖ₑ ^ p ∂volume) := by
        ext r
        by_cases hr : r ∈ Set.Ioc (0 : ℝ≥0) (τ ω)
        · simp [F, Set.indicator_of_mem hr]
        · simp [F, Set.indicator_of_notMem hr, ENNReal.zero_rpow_of_pos hp0]
      rw [hind, lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_self_of_subset_left hsub]
    rw [hr_eq]
    refine lintegral_mono fun r => lintegral_mono fun x => ?_
    have hpow : ‖besselPotentialOp δ (σ r ω k) x‖ₑ ^ p =
        (‖besselPotentialOp δ (σ r ω k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
      rw [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring]
    rw [hpow]
    exact ENNReal.rpow_le_rpow
      (le_tsum (f := fun j : ℕ => ‖besselPotentialOp δ (σ r ω j) x‖ₑ ^ (2 : ℝ)) k)
      (by positivity)
  exact ⟨hF_joint, hF_sec, hF_fin⟩

/-- `ℱ t`-strong measurability of stopped Bessel-potential pairings against `heatKernel ε ⋆ ρ`
for compactly supported smooth `ρ`. -/
theorem exists_stronglyMeasurable_ae_eq_setIntegral_besselPotential_mul_heatConv
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ}
    {T s t : ℝ≥0} (hT : 0 < T) (hst : s ≤ t) (htT : t ≤ T)
    {p δ ε : ℝ} (hp : 2 ≤ p) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0))) (hτT : ∀ ω, τ ω ≤ T)
    {β : ℕ → ℝ≥0 → Ω → ℝ} (hβ : IsCylindricalPreBrownian ℱ β P)
    (hβ_cont : ∀ k ω, Continuous (fun r => β k r ω))
    {σ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ}
    (hI : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      IsCylindricalWienerIntegral ℱ P T β (fun r ω k => ∫ x, σ r ω k x * φ x) (I φ))
    (hσ_loc : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∀ r ≤ T, ∀ ω, ∀ k : ℕ, Integrable (fun x => σ r ω k x * φ x) volume)
    (hG_joint : ∀ k, AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => besselPotentialOp δ (σ q.1 q.2.1 k) q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hG_sec : ∀ r ω k, AEStronglyMeasurable (besselPotentialOp δ (σ r ω k)) volume)
    (hG_fin : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) (τ ω),
      ∫⁻ x, (∑' k : ℕ, ‖besselPotentialOp δ (σ r ω k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
        ∂volume ∂nnvolume ∂P < ⊤)
    (hσ_ae : ∀ᵐ ω ∂P, ∀ᵐ r ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))),
      ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, ∀ k : ℕ,
        Integrable (fun y => besselKernel δ (x - y) * σ r ω k y) volume)
    (k : ℕ) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hcρ : HasCompactSupport ρ) :
    ∃ g : Ω → ℝ, StronglyMeasurable[ℱ t] g ∧
      g =ᵐ[P] fun ω => ∫ r in Set.Ioc s t, ∫ x,
        (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator
          (fun r => besselPotentialOp δ (σ r ω k) x) r * (heatKernel ε ⋆ ρ) x
            ∂volume ∂nnvolume := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hp1 : 1 < p := by linarith
  set q : ℝ := p / (p - 1)
  have hq1 : 1 ≤ q := by dsimp only [q]; rw [one_le_div (by linarith)]; linarith
  have hq_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1
  obtain ⟨hF_joint, hF_sec, hF_fin⟩ :=
    stopped_besselPotential_properties hp hτ hτT hG_joint hG_sec hG_fin k
  obtain ⟨φ, hφ_test, hφ_lim⟩ :=
    exists_compactSmooth_tendsto_besselDualityKernel_conv hδ0 (by linarith) hε hq1 hρ hcρ
  let ψ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n =>
    besselDualityKernel δ ⋆ fun y => 2 * φ n y - Δ (φ n) y
  have hR_int := integrable_besselDualityKernel (E := EuclideanSpace ℝ (Fin d)) hδ0 (by linarith)
  have hψ_mem (n : ℕ) : MemLp (ψ n) (ENNReal.ofReal q) volume := by
    have hφ2 : ContDiff ℝ 2 (φ n) := (hφ_test n).1.of_le (by simp)
    have h2 : Continuous (fun y => 2 * φ n y - Δ (φ n) y) ∧
        HasCompactSupport (fun y => 2 * φ n y - Δ (φ n) y) :=
      ⟨(continuous_const.mul (hφ_test n).1.continuous).sub hφ2.continuous_laplacian,
        (hφ_test n).2.mul_left.sub (hφ_test n).2.laplacian⟩
    have hmem2 := h2.1.memLp_of_hasCompactSupport (μ := volume) (p := ENNReal.ofReal q) h2.2
    have hy := MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ)
      hR_int.aestronglyMeasurable hmem2.aestronglyMeasurable hq_ge1
    refine hy.trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top ?_) hmem2.eLpNorm_lt_top)
    rw [eLpNorm_one_eq_lintegral_eNorm hR_int.aestronglyMeasurable]
    exact hR_int.hasFiniteIntegral
  have hη_mem : MemLp (heatKernel ε ⋆ ρ) (ENNReal.ofReal q) volume := by
    have hρ_mem := hρ.continuous.memLp_of_hasCompactSupport
      (μ := volume) (p := ENNReal.ofReal q) hcρ
    exact (eLpNorm_heatKernel_conv_le hε hq_ge1 hρ_mem.aestronglyMeasurable).trans_lt
      hρ_mem.eLpNorm_lt_top
  have hrep (n : ℕ) : ∃ g : Ω → ℝ, StronglyMeasurable[ℱ t] g ∧
      g =ᵐ[P] fun ω => ∫ r in Set.Ioc s t, ∫ x,
        (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator
          (fun r => besselPotentialOp δ (σ r ω k) x) r * ψ n x ∂volume ∂nnvolume := by
    obtain ⟨gn, hgn_sm, hgn_ae⟩ := exists_stronglyMeasurable_ae_eq_setIntegral_mode_stopped
      (hI (φ n) (hφ_test n).1 (hφ_test n).2) hβ hβ_cont hτ hτT k hst htT
    refine ⟨gn, hgn_sm, ?_⟩
    filter_upwards [hgn_ae, hσ_ae] with ω hω_g hω_σ
    rw [hω_g]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hr_ae : ∀ᵐ r ∂nnvolume, r ∈ Set.Ioc (0 : ℝ≥0) (τ ω) →
        ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, ∀ j : ℕ,
          Integrable (fun y => besselKernel δ (x - y) * σ r ω j y) volume :=
      (ae_restrict_iff' measurableSet_Ioc).mp hω_σ
    filter_upwards [hr_ae] with r hr_int _
    by_cases hmem : r ∈ Set.Ioc (0 : ℝ≥0) (τ ω)
    · simp only [Set.indicator_of_mem hmem]
      have hrT : r ≤ T := hmem.2.trans (hτT ω)
      exact (integral_besselPotentialOp_mul_besselDualityKernel_conv hδ0 (by linarith)
        (fun φ' hφ' hc' => hσ_loc φ' hφ' hc' r hrT ω k)
        ((hr_int hmem).mono fun x hx => hx k) (hφ_test n).1 (hφ_test n).2).2.symm
    · simp [Set.indicator_of_notMem hmem]
  exact exists_stronglyMeasurable_ae_eq_setIntegral_mul_of_tendsto_Lq hT htT hp1
    hF_joint hF_sec hF_fin hψ_mem hη_mem hφ_lim hrep

/-- `ℱ t`-strong measurability of stopped Bessel-potential pairings against `heatKernel ε (x₀ - ·)`.
-/
theorem exists_stronglyMeasurable_ae_eq_setIntegral_besselPotential_mul_heatKernel
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ}
    {T s t : ℝ≥0} (hT : 0 < T) (hst : s ≤ t) (htT : t ≤ T)
    {p δ ε : ℝ} (hp : 2 ≤ p) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0))) (hτT : ∀ ω, τ ω ≤ T)
    {β : ℕ → ℝ≥0 → Ω → ℝ} (hβ : IsCylindricalPreBrownian ℱ β P)
    (hβ_cont : ∀ k ω, Continuous (fun r => β k r ω))
    {σ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ}
    (hI : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      IsCylindricalWienerIntegral ℱ P T β (fun r ω k => ∫ x, σ r ω k x * φ x) (I φ))
    (hσ_loc : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∀ r ≤ T, ∀ ω, ∀ k : ℕ, Integrable (fun x => σ r ω k x * φ x) volume)
    (hG_joint : ∀ k, AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => besselPotentialOp δ (σ q.1 q.2.1 k) q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hG_sec : ∀ r ω k, AEStronglyMeasurable (besselPotentialOp δ (σ r ω k)) volume)
    (hG_fin : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) (τ ω),
      ∫⁻ x, (∑' k : ℕ, ‖besselPotentialOp δ (σ r ω k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
        ∂volume ∂nnvolume ∂P < ⊤)
    (hσ_ae : ∀ᵐ ω ∂P, ∀ᵐ r ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))),
      ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, ∀ k : ℕ,
        Integrable (fun y => besselKernel δ (x - y) * σ r ω k y) volume)
    (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ g : Ω → ℝ, StronglyMeasurable[ℱ t] g ∧
      g =ᵐ[P] fun ω => ∫ r in Set.Ioc s t, ∫ x,
        (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator
          (fun r => besselPotentialOp δ (σ r ω k) x) r * heatKernel ε (x₀ - x)
            ∂volume ∂nnvolume := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hε2 : 0 < ε / 2 := half_pos hε
  set q : ℝ := p / (p - 1)
  have hq0 : 0 < q := by dsimp only [q]; exact div_pos hp0 (by linarith)
  have hq1 : 1 ≤ q := by dsimp only [q]; rw [one_le_div (by linarith)]; linarith
  have hq_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  obtain ⟨hF_joint, hF_sec, hF_fin⟩ :=
    stopped_besselPotential_properties hp hτ hτT hG_joint hG_sec hG_fin k
  let h₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun w => heatKernel (ε / 2) (x₀ - w)
  have hconv_eq (y : EuclideanSpace ℝ (Fin d)) :
      (heatKernel (ε / 2) ⋆ h₀) y = heatKernel ε (x₀ - y) := by
    have hsemi := congrFun (heatKernel_convolution_heatKernel (E := EuclideanSpace ℝ (Fin d))
      hε2 hε2) (x₀ - y)
    rw [add_halves] at hsemi
    rw [← hsemi, convolution_def, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, h₀]
    rw [← integral_neg_eq_self (f := fun z : EuclideanSpace ℝ (Fin d) =>
      heatKernel (ε / 2) z * heatKernel (ε / 2) (x₀ - y - z))]
    refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only
    rw [heatKernel_neg, show x₀ - (y - z) = x₀ - y - -z by abel]
  let bump (m : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨(m : ℝ) + 1, (m : ℝ) + 2, by positivity, by linarith⟩
  let ρ (m : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ := fun w => bump m w * h₀ w
  have hρ_cd (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ρ m) :=
    (bump m).contDiff.mul ((contDiff_heatKernel (ε / 2)).comp (contDiff_const.sub contDiff_id))
  have hρ_cs (m : ℕ) : HasCompactSupport (ρ m) := (bump m).hasCompactSupport.mul_right
  have hK_int := integrable_heatKernel (E := EuclideanSpace ℝ (Fin d)) hε2
  have hh₀_mem : MemLp h₀ (ENNReal.ofReal q) volume :=
    (memLp_heatKernel (E := EuclideanSpace ℝ (Fin d)) hε2).comp_measurePreserving
      (Measure.measurePreserving_sub_left volume x₀)
  have hη_mem : MemLp (fun y => heatKernel ε (x₀ - y)) (ENNReal.ofReal q) volume :=
    (memLp_heatKernel (E := EuclideanSpace ℝ (Fin d)) hε).comp_measurePreserving
      (Measure.measurePreserving_sub_left volume x₀)
  have hψ_mem (m : ℕ) : MemLp (heatKernel (ε / 2) ⋆ ρ m) (ENNReal.ofReal q) volume := by
    have hρm := (hρ_cd m).continuous.memLp_of_hasCompactSupport
      (μ := volume) (p := ENNReal.ofReal q) (hρ_cs m)
    exact (eLpNorm_heatKernel_conv_le hε2 hq_ge1 hρm.aestronglyMeasurable).trans_lt
      hρm.eLpNorm_lt_top
  have hh₀_bd : ∃ M : ℝ, ∀ w, |h₀ w| ≤ M := by
    refine ⟨(4 * π * (ε / 2)) ^
      (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2), fun w => ?_⟩
    rw [abs_of_nonneg (heatKernel_pos hε2 _).le, heatKernel_apply]
    refine mul_le_of_le_one_right (by positivity) ?_
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  have hρ_tend : Tendsto (fun m =>
      eLpNorm (fun w => ρ m w - h₀ w) (ENNReal.ofReal q) volume) atTop (𝓝 0) := by
    have hlint : Tendsto (fun m => ∫⁻ w, ‖ρ m w - h₀ w‖ₑ ^ q ∂volume) atTop (𝓝 0) := by
      have hdom_fin : ∫⁻ w, ‖h₀ w‖ₑ ^ q ∂volume ≠ ⊤ := by
        have h := hh₀_mem.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 ENNReal.ofReal_ne_top
          hh₀_mem.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le] at h
        exact ((ENNReal.rpow_lt_top_iff_of_pos (by positivity : 0 < 1 / q)).mp h).ne
      have hmeas_m (m : ℕ) : Measurable (fun w => ‖ρ m w - h₀ w‖ₑ ^ q) :=
        ((hρ_cd m).continuous.sub ((contDiff_heatKernel (k := ⊤) (ε / 2)).continuous.comp
          (continuous_const.sub continuous_id))).measurable.eNorm.pow_const q
      simpa only [lintegral_zero] using tendsto_lintegral_of_dominated_convergence
        (f := fun _ => (0 : ℝ≥0∞)) (fun w => ‖h₀ w‖ₑ ^ q) hmeas_m
        (fun m => .of_forall fun w => by
          refine ENNReal.rpow_le_rpow ?_ hq0.le
          have h1 : |ρ m w - h₀ w| ≤ |h₀ w| := by
            have h01 := (bump m).nonneg (x := w)
            have hle1 := (bump m).le_one (x := w)
            have heq : ρ m w - h₀ w = -(1 - bump m w) * h₀ w := by dsimp only [ρ]; ring
            rw [heq, abs_mul, abs_neg, abs_of_nonneg (by linarith)]
            exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
          simpa only [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal h1)
        hdom_fin
        (.of_forall fun w => by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop (Nat.ceil ‖w‖)] with m hm
          have hmem : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) + 1) := by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact (Nat.le_ceil ‖w‖).trans (by exact_mod_cast (by omega : Nat.ceil ‖w‖ ≤ m + 1))
          have h1 : bump m w = 1 := (bump m).one_of_mem_closedBall hmem
          simp [ρ, h1, ENNReal.zero_rpow_of_pos hq0])
    have hpow := (ENNReal.continuous_rpow_const (y := 1 / q)).continuousAt.tendsto.comp hlint
    simp only [Function.comp_def, ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / q)] at hpow
    refine hpow.congr fun m => ?_
    have hsm : AEStronglyMeasurable (fun w => ρ m w - h₀ w) volume :=
      (hρ_cd m).continuous.aestronglyMeasurable.sub hh₀_mem.aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 ENNReal.ofReal_ne_top hsm,
      ENNReal.toReal_ofReal hq0.le]
  have hconv_tend : Tendsto (fun m =>
      eLpNorm (fun y => (heatKernel (ε / 2) ⋆ ρ m) y - heatKernel ε (x₀ - y))
        (ENNReal.ofReal q) volume) atTop (𝓝 0) := by
    obtain ⟨M, hM⟩ := hh₀_bd
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hρ_tend
      (fun _ => bot_le) (fun m => ?_)
    have hsub_eq : (fun y => (heatKernel (ε / 2) ⋆ ρ m) y - heatKernel ε (x₀ - y)) =
        heatKernel (ε / 2) ⋆ (fun w => ρ m w - h₀ w) := by
      ext y
      rw [← hconv_eq y, convolution_def, convolution_def, convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      have hint_h0 : Integrable (fun z => heatKernel (ε / 2) z * h₀ (y - z)) volume :=
        (hK_int.bdd_mul (hh₀_mem.aestronglyMeasurable.comp_measurePreserving
          (Measure.measurePreserving_sub_left volume y))
          (.of_forall fun z => by
            dsimp only [Function.comp_def]; simpa [Real.norm_eq_abs] using hM (y - z))).congr
          (.of_forall fun z => mul_comm _ _)
      have hint_ρ : Integrable (fun z => heatKernel (ε / 2) z * ρ m (y - z)) volume :=
        (hK_int.bdd_mul ((hρ_cd m).continuous.aestronglyMeasurable.comp_measurePreserving
          (Measure.measurePreserving_sub_left volume y))
          (.of_forall fun z => by
            dsimp only [Function.comp_def, ρ]
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bump m).nonneg]
            exact (mul_le_of_le_one_left (abs_nonneg _) (bump m).le_one).trans (hM (y - z)))).congr
          (.of_forall fun z => mul_comm _ _)
      rw [← integral_sub hint_ρ hint_h0]
      exact integral_congr_ae (.of_forall fun z => by ring)
    rw [hsub_eq]
    exact eLpNorm_heatKernel_conv_le hε2 hq_ge1
      ((hρ_cd m).continuous.aestronglyMeasurable.sub hh₀_mem.aestronglyMeasurable)
  exact exists_stronglyMeasurable_ae_eq_setIntegral_mul_of_tendsto_Lq hT htT hp1
    hF_joint hF_sec hF_fin hψ_mem hη_mem hconv_tend
    (fun m => exists_stronglyMeasurable_ae_eq_setIntegral_besselPotential_mul_heatConv
      hT hst htT hp hδ0 hδ1 hε2 hτ hτT hβ hβ_cont hI hσ_loc hG_joint hG_sec hG_fin hσ_ae
      k (hρ_cd m) (hρ_cs m))

end HeatKernelAdaptedness

/-! ### Section 2: `L^p(ℓ²)` approximation of stopped Bessel-lifted noise -/

section ElementaryFieldApprox

variable {d : ℕ} {Ω : Type*}

/-- Dominated convergence for `lintegral` with `AEMeasurable` integrands and zero limit. -/
theorem tendsto_lintegral_of_dominated_convergence_ae {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → ℝ≥0∞} {bound : α → ℝ≥0∞}
    (hF_am : ∀ n, AEMeasurable (F n) μ)
    (hbound : ∀ n, F n ≤ᵐ[μ] bound) (hbound_fin : ∫⁻ a, bound a ∂μ ≠ ⊤)
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun n => F n a) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ a, F n a ∂μ) atTop (𝓝 0) := by
  let G : ℕ → α → ℝ≥0∞ := fun n => (hF_am n).mk (F n)
  have hG_eq : ∀ n, ∫⁻ a, F n a ∂μ = ∫⁻ a, G n a ∂μ :=
    fun n => lintegral_congr_ae (hF_am n).ae_eq_mk
  have hG_bd : ∀ n, G n ≤ᵐ[μ] bound := fun n => by
    filter_upwards [(hF_am n).ae_eq_mk, hbound n] with a h1 h2
    exact h1.symm.le.trans h2
  have hG_lim : ∀ᵐ a ∂μ, Tendsto (fun n => G n a) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr fun n => (hF_am n).ae_eq_mk, hlim] with a heq hconv
    exact hconv.congr fun n => heq n
  have hconv := tendsto_lintegral_of_dominated_convergence (f := fun _ => (0 : ℝ≥0∞)) bound
    (fun n => (hF_am n).measurable_mk) hG_bd hbound_fin hG_lim
  simp only [lintegral_zero] at hconv
  exact hconv.congr fun n => (hG_eq n).symm

/-- Elementary `ℝ≥0∞` power inequality `(a + b) ^ r ≤ 2 ^ r * (a ^ r + b ^ r)`. -/
theorem add_rpow_le_two_rpow {r : ℝ} (hr : 0 ≤ r) (a b : ℝ≥0∞) :
    (a + b) ^ r ≤ ENNReal.ofReal ((2 : ℝ) ^ r) * (a ^ r + b ^ r) := by
  have h2 : (a + b) ≤ (2 : ℝ≥0∞) * max a b := by
    rw [two_mul]; exact add_le_add (le_max_left a b) (le_max_right a b)
  calc (a + b) ^ r
      ≤ ((2 : ℝ≥0∞) * max a b) ^ r := ENNReal.rpow_le_rpow h2 hr
    _ = (2 : ℝ≥0∞) ^ r * (max a b) ^ r := ENNReal.mul_rpow_of_nonneg _ _ hr
    _ = ENNReal.ofReal ((2 : ℝ) ^ r) * (max a b) ^ r := by
          rw [← ENNReal.ofReal_ofNat (n := 2),
            ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hr]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ r) * (a ^ r + b ^ r) := by
          refine mul_le_mul_right ?_ _
          rcases le_total a b with h | h
          · rw [max_eq_right h]; exact le_add_left le_rfl
          · rw [max_eq_left h]; exact le_add_right le_rfl

/-- Elementary enorm difference power inequality `‖x - y‖ₑ ^ r ≤ 2 ^ r * (‖x‖ₑ ^ r + ‖y‖ₑ ^ r)`. -/
theorem enorm_sub_rpow_le_two_rpow {r : ℝ} (hr : 0 ≤ r) (x y : ℝ) :
    ‖x - y‖ₑ ^ r ≤ ENNReal.ofReal ((2 : ℝ) ^ r) * (‖x‖ₑ ^ r + ‖y‖ₑ ^ r) := by
  have htri : ‖x - y‖ₑ ≤ ‖x‖ₑ + ‖y‖ₑ := by
    calc ‖x - y‖ₑ = ‖x + (-y)‖ₑ := by rw [sub_eq_add_neg]
      _ ≤ ‖x‖ₑ + ‖-y‖ₑ := eNorm_add_le x (-y)
      _ = ‖x‖ₑ + ‖y‖ₑ := by rw [eNorm_neg]
  exact (ENNReal.rpow_le_rpow htri hr).trans (add_rpow_le_two_rpow hr ‖x‖ₑ ‖y‖ₑ)

/-- Finite-sum `ℝ≥0∞` power inequality `(∑ i ∈ s, f i) ^ r ≤ (#s) ^ r * ∑ i ∈ s, f i ^ r`. -/
theorem finset_sum_rpow_le_card_rpow {ι : Type*} {r : ℝ} (hr : 0 < r) (s : Finset ι)
    (f : ι → ℝ≥0∞) :
    (∑ i ∈ s, f i) ^ r ≤ ENNReal.ofReal ((s.card : ℝ) ^ r) * ∑ i ∈ s, f i ^ r := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [ENNReal.zero_rpow_of_pos hr]
  · obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image f hne
    have hsum : ∑ i ∈ s, f i ≤ (s.card : ℝ≥0∞) * f i₀ := by
      calc ∑ i ∈ s, f i ≤ ∑ _i ∈ s, f i₀ := Finset.sum_le_sum fun i hi => hmax i hi
        _ = (s.card : ℝ≥0∞) * f i₀ := by simp
    calc (∑ i ∈ s, f i) ^ r
        ≤ ((s.card : ℝ≥0∞) * f i₀) ^ r := ENNReal.rpow_le_rpow hsum hr.le
      _ = (s.card : ℝ≥0∞) ^ r * f i₀ ^ r := ENNReal.mul_rpow_of_nonneg _ _ hr.le
      _ = ENNReal.ofReal ((s.card : ℝ) ^ r) * f i₀ ^ r := by
            rw [← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hr.le]
      _ ≤ ENNReal.ofReal ((s.card : ℝ) ^ r) * ∑ i ∈ s, f i ^ r := by
            have hle : f i₀ ^ r ≤ ∑ i ∈ s, f i ^ r :=
              Finset.single_le_sum (f := fun i => f i ^ r) (fun _ _ => bot_le) hi₀
            exact mul_le_mul_right hle _

/-- Joint a.e. strong measurability of spatial heat-kernel smoothing `(r, ω, x) ↦ (K_ε ⋆ F r ω) x`.
-/
theorem aestronglyMeasurable_heatKernel_conv_joint [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ≥0} (ε : ℝ)
    {F : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_joint : AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2)
      (nnvolume.prod (P.prod volume))) :
    AEStronglyMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => (heatKernel ε ⋆ F z.1.2 z.1.1) z.2)
      ((P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume) := by
  let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
  have heq : (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => (heatKernel ε ⋆ F z.1.2 z.1.1) z.2) =
      fun z => ∫ y : EuclideanSpace ℝ (Fin d), heatKernel ε (z.2 - y) * F z.1.2 z.1.1 y := by
    ext z; rw [convolution_lsmul_swap]; simp only [smul_eq_mul]
  rw [heq]
  have hqm1 : QuasiMeasurePreserving
      (Prod.map (Prod.fst : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) → Ω × ℝ≥0)
        (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
      (((P.prod μT).prod volume).prod volume) ((P.prod μT).prod volume) :=
    Measure.quasiMeasurePreserving_fst.prodMap (QuasiMeasurePreserving.id volume)
  have hqm : QuasiMeasurePreserving
      (fun p : ((Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) =>
        (p.1.1.2, (p.1.1.1, p.2)))
      (((P.prod μT).prod volume).prod volume) (nnvolume.prod (P.prod volume)) :=
    (quasiMeasurePreserving_swap_assoc Measure.restrict_le_self).comp hqm1
  have hK : AEStronglyMeasurable
      (fun p : ((Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) =>
        heatKernel ε (p.1.2 - p.2))
      (((P.prod μT).prod volume).prod volume) :=
    ((contDiff_heatKernel (k := ⊤) ε).continuous.measurable.comp
      ((measurable_snd.comp measurable_fst).sub measurable_snd)).aestronglyMeasurable
  have hF' : AEStronglyMeasurable
      (fun p : ((Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) =>
        F p.1.1.2 p.1.1.1 p.2)
      (((P.prod μT).prod volume).prod volume) :=
    hF_joint.comp_quasiMeasurePreserving hqm
  exact (hK.mul hF').integral_prod_right'

/-- Product-space `L^p` convergence of spatial heat-kernel smoothing `K_{1/(n+1)} ⋆ F → F`. -/
theorem tendsto_lintegral_heatKernel_conv_sub_prod [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ≥0} {p : ℝ} (hp1 : 1 ≤ p)
    {F : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_joint : AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hF_sec : ∀ r ω, AEStronglyMeasurable (F r ω) volume)
    (hF_fin : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ x, ‖F r ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P < ⊤) :
    Tendsto (fun n : ℕ => ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ x, ‖(heatKernel (1 / ((n : ℝ) + 1)) ⋆ F r ω) x - F r ω x‖ₑ ^ p
        ∂volume ∂nnvolume ∂P) atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hε_lim : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall fun n => hε_pos n)
  have hF_sw : AEStronglyMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => F z.1.2 z.1.1 z.2)
      ((P.prod μT).prod volume) :=
    hF_joint.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_swap_assoc Measure.restrict_le_self)
  let I : ℕ → Ω × ℝ≥0 → ℝ≥0∞ := fun n z =>
    ∫⁻ x, ‖(heatKernel (ε n) ⋆ F z.2 z.1) x - F z.2 z.1 x‖ₑ ^ p ∂volume
  let B : Ω × ℝ≥0 → ℝ≥0∞ := fun z => ∫⁻ x, ‖F z.2 z.1 x‖ₑ ^ p ∂volume
  have hB_am : AEMeasurable B (P.prod μT) := (hF_sw.eNorm.pow_const p).lintegral_prod_right'
  have hB_fin : ∫⁻ z, B z ∂(P.prod μT) < ⊤ := by
    rw [lintegral_prod B hB_am]; exact hF_fin
  have hI_am (n : ℕ) : AEMeasurable (I n) (P.prod μT) := by
    have hsm : AEStronglyMeasurable
        (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
          (heatKernel (ε n) ⋆ F z.1.2 z.1.1) z.2 - F z.1.2 z.1.1 z.2)
        ((P.prod μT).prod volume) :=
      (aestronglyMeasurable_heatKernel_conv_joint (ε n) hF_joint).sub hF_sw
    exact (hsm.eNorm.pow_const p).lintegral_prod_right'
  have hI_eq (n : ℕ) : ∫⁻ z, I n z ∂(P.prod μT) =
      ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
        ∫⁻ x, ‖(heatKernel (ε n) ⋆ F r ω) x - F r ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P :=
    lintegral_prod (I n) (hI_am n)
  let bound : Ω × ℝ≥0 → ℝ≥0∞ := fun z => ENNReal.ofReal ((2 : ℝ) ^ p) * (2 * B z)
  have hbound_fin : ∫⁻ z, bound z ∂(P.prod μT) ≠ ⊤ := by
    have heq : ∫⁻ z, bound z ∂(P.prod μT) =
        ENNReal.ofReal ((2 : ℝ) ^ p) * (2 * ∫⁻ z, B z ∂(P.prod μT)) := by
      simp only [bound, lintegral_const_mul'' _ (hB_am.const_mul 2), lintegral_const_mul'' _ hB_am]
    rw [heq]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hB_fin)).ne
  have hI_bd (n : ℕ) : I n ≤ᵐ[P.prod μT] bound := .of_forall fun z => by
    have hconv_sm : AEStronglyMeasurable (heatKernel (ε n) ⋆ F z.2 z.1) volume :=
      (integrable_heatKernel (hε_pos n)).aestronglyMeasurable.convolution
        (ContinuousLinearMap.lsmul ℝ ℝ) (hF_sec z.2 z.1)
    have hsum_am : AEMeasurable
        (fun x => ‖(heatKernel (ε n) ⋆ F z.2 z.1) x‖ₑ ^ p + ‖F z.2 z.1 x‖ₑ ^ p) volume :=
      (hconv_sm.eNorm.pow_const p).add ((hF_sec z.2 z.1).eNorm.pow_const p)
    calc I n z
        ≤ ∫⁻ x, ENNReal.ofReal ((2 : ℝ) ^ p) *
            (‖(heatKernel (ε n) ⋆ F z.2 z.1) x‖ₑ ^ p + ‖F z.2 z.1 x‖ₑ ^ p) ∂volume :=
          lintegral_mono fun x => enorm_sub_rpow_le_two_rpow hp0.le _ _
      _ = ENNReal.ofReal ((2 : ℝ) ^ p) *
            ((∫⁻ x, ‖(heatKernel (ε n) ⋆ F z.2 z.1) x‖ₑ ^ p ∂volume) + B z) := by
          rw [lintegral_const_mul'' _ hsum_am,
            lintegral_add_left' (hconv_sm.eNorm.pow_const p)]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) * (B z + B z) :=
          mul_le_mul_right (add_le_add
            (lintegral_enorm_heatKernel_conv_rpow_le (hε_pos n) hp1 (hF_sec z.2 z.1)) le_rfl) _
      _ = bound z := by dsimp only [bound]; rw [two_mul]
  have hI_lim : ∀ᵐ z ∂(P.prod μT), Tendsto (fun n => I n z) atTop (𝓝 0) := by
    filter_upwards [ae_lt_top' hB_am hB_fin.ne] with z hz
    have hmem : MemLp (F z.2 z.1) q volume := by
      rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top (hF_sec z.2 z.1),
        ENNReal.toReal_ofReal hp0.le]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hz.ne
    have hlim_norm := (tendsto_eLpNorm_heatKernel_conv_sub hp1 hmem).comp hε_lim
    have hpow := (ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp hlim_norm
    simp only [Function.comp_def, ENNReal.zero_rpow_of_pos hp0] at hpow
    refine hpow.congr fun n => ?_
    have hsub_sm : AEStronglyMeasurable
        (fun x => (heatKernel (ε n) ⋆ F z.2 z.1) x - F z.2 z.1 x) volume :=
      ((integrable_heatKernel (hε_pos n)).aestronglyMeasurable.convolution
        (ContinuousLinearMap.lsmul ℝ ℝ) (hF_sec z.2 z.1)).sub (hF_sec z.2 z.1)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hsub_sm,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
  exact (tendsto_lintegral_of_dominated_convergence_ae hI_am hI_bd hbound_fin hI_lim).congr hI_eq

private def reorderSpaceTimeEquiv (Ω E : Type*) [MeasurableSpace Ω] [MeasurableSpace E] :
    (Ω × E) × ℝ≥0 ≃ᵐ (Ω × ℝ≥0) × E :=
  (MeasurableEquiv.prodAssoc).trans
    (((MeasurableEquiv.refl Ω).prodCongr MeasurableEquiv.prodComm).trans
      MeasurableEquiv.prodAssoc.symm)

private lemma measurePreserving_reorderSpaceTime [MeasurableSpace Ω] (P : Measure Ω)
    [SFinite P] (μT : Measure ℝ≥0) [SFinite μT] :
    MeasurePreserving (reorderSpaceTimeEquiv Ω (EuclideanSpace ℝ (Fin d)))
      ((P.prod (volume : Measure (EuclideanSpace ℝ (Fin d)))).prod μT)
      ((P.prod μT).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  have h1 := measurePreserving_prodAssoc (μa := P)
    (μb := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (μc := μT)
  have h2 := (MeasurePreserving.id P).prod
    (Measure.measurePreserving_swap
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (ν := μT))
  have h3 := (measurePreserving_prodAssoc (μa := P) (μb := μT)
    (μc := (volume : Measure (EuclideanSpace ℝ (Fin d))))).symm
  exact h3.comp (h2.comp h1)

private lemma indicator_apply_comp {α β : Type*} (s : Set β) (f : α → β) (g : α → ℝ) :
    (fun a => s.indicator (fun _ => g a) (f a)) = (f ⁻¹' s).indicator g := by
  ext a
  by_cases ha : f a ∈ s
  · simp only [Set.indicator_of_mem ha, Set.indicator_of_mem (Set.mem_preimage.mpr ha)]
  · simp only [Set.indicator_of_notMem ha, Set.indicator_of_notMem (mt Set.mem_preimage.mp ha)]

private lemma aestronglyMeasurable_shiftedTimeAvg_re [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℝ≥0} (m : ℕ)
    {H : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_re : AEStronglyMeasurable
      (fun z : (Ω × EuclideanSpace ℝ (Fin d)) × ℝ≥0 => H z.2 z.1.1 z.1.2)
      ((P.prod volume).prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)))) :
    AEStronglyMeasurable
      (fun z : (Ω × EuclideanSpace ℝ (Fin d)) × ℝ≥0 =>
        shiftedTimeAvg T m (fun s => H s z.1.1 z.1.2) z.2)
      ((P.prod volume).prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))) := by
  let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
  let u := dyadicTimeGrid T m
  have heq : (fun z : (Ω × EuclideanSpace ℝ (Fin d)) × ℝ≥0 =>
        shiftedTimeAvg T m (fun s => H s z.1.1 z.1.2) z.2) =
      fun z => ∑ j ∈ range (2 ^ m - 1),
        (Set.Ioc (u (j + 1)) (u (j + 2))).indicator
          (fun _ => ((2 : ℝ) ^ m / (T : ℝ)) *
            ∫ s in Set.Ioc (u j) (u (j + 1)), H s z.1.1 z.1.2 ∂nnvolume) z.2 := by
    ext z; rfl
  rw [heq]
  refine Finset.aestronglyMeasurable_fun_sum _ fun j hj => ?_
  have hj_lt : j < 2 ^ m - 1 := Finset.mem_range.mp hj
  rw [indicator_apply_comp (Set.Ioc (u (j + 1)) (u (j + 2))) Prod.snd]
  refine (AEStronglyMeasurable.const_mul ?_ _).indicator (measurableSet_Ioc.preimage measurable_snd)
  have hj_sub : Set.Ioc (u j) (u (j + 1)) ⊆ Set.Ioc (0 : ℝ≥0) T :=
    Set.Ioc_subset_Ioc zero_le (dyadicTimeGrid_le_T T m (by omega))
  have hqm_j : QuasiMeasurePreserving
      (id : (Ω × EuclideanSpace ℝ (Fin d)) × ℝ≥0 → (Ω × EuclideanSpace ℝ (Fin d)) × ℝ≥0)
      ((P.prod volume).prod (nnvolume.restrict (Set.Ioc (u j) (u (j + 1)))))
      ((P.prod volume).prod μT) :=
    (QuasiMeasurePreserving.id _).mono
      (Measure.prod_mono le_rfl (Measure.restrict_mono hj_sub le_rfl)).absolutelyContinuous
      Measure.AbsolutelyContinuous.rfl
  exact ((hH_re.comp_quasiMeasurePreserving hqm_j).integral_prod_right').comp_fst

private lemma lintegral_reorderSpaceTime [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {T : ℝ≥0} {g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hg : AEMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => g z.1.2 z.1.1 z.2)
      ((P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume)) :
    ∫⁻ w : Ω × EuclideanSpace ℝ (Fin d),
        (∫⁻ r in Set.Ioc (0 : ℝ≥0) T, g r w.1 w.2 ∂nnvolume) ∂(P.prod volume) =
      ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x, g r ω x ∂volume ∂nnvolume ∂P := by
  let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
  let e := reorderSpaceTimeEquiv Ω (EuclideanSpace ℝ (Fin d))
  have hmp_re := measurePreserving_reorderSpaceTime (d := d) P μT
  have hg_re : AEMeasurable
      (fun z : (Ω × EuclideanSpace ℝ (Fin d)) × ℝ≥0 => g z.2 z.1.1 z.1.2)
      ((P.prod volume).prod μT) :=
    hg.comp_quasiMeasurePreserving hmp_re.quasiMeasurePreserving
  have h1 : ∫⁻ w : Ω × EuclideanSpace ℝ (Fin d),
        (∫⁻ r in Set.Ioc (0 : ℝ≥0) T, g r w.1 w.2 ∂nnvolume) ∂(P.prod volume) =
      ∫⁻ z, g z.2 z.1.1 z.1.2 ∂((P.prod volume).prod μT) :=
    (lintegral_prod (fun z : (Ω × EuclideanSpace ℝ (Fin d)) × ℝ≥0 => g z.2 z.1.1 z.1.2)
      hg_re).symm
  have h2 : ∫⁻ z, g z.2 z.1.1 z.1.2 ∂((P.prod volume).prod μT) =
      ∫⁻ z, g z.1.2 z.1.1 z.2 ∂((P.prod μT).prod volume) :=
    hmp_re.lintegral_comp_emb e.measurableEmbedding
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => g z.1.2 z.1.1 z.2)
  rw [h1, h2, lintegral_prod _ hg, lintegral_prod _ hg.lintegral_prod_right']

private lemma lintegral_shiftedTimeAvg_rpow_prod_le [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ≥0} (hT : 0 < T) {p : ℝ} (hp1 : 1 ≤ p) (m : ℕ)
    {H : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_joint : AEStronglyMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => H z.1.2 z.1.1 z.2)
      ((P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume)) :
    ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
        ∫⁻ x, ‖shiftedTimeAvg T m (fun s => H s ω x) r‖ₑ ^ p ∂volume ∂nnvolume ∂P ≤
      ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x, ‖H r ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P := by
  let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
  let e := reorderSpaceTimeEquiv Ω (EuclideanSpace ℝ (Fin d))
  have hmp_re := measurePreserving_reorderSpaceTime (d := d) P μT
  have hH_re := hH_joint.comp_measurePreserving hmp_re
  have hS_re := aestronglyMeasurable_shiftedTimeAvg_re m hH_re
  have hS_joint : AEStronglyMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
        shiftedTimeAvg T m (fun s => H s z.1.1 z.2) z.1.2)
      ((P.prod μT).prod volume) :=
    hS_re.comp_measurePreserving (hmp_re.symm e)
  rw [← lintegral_reorderSpaceTime
      (g := fun r ω x => ‖shiftedTimeAvg T m (fun s => H s ω x) r‖ₑ ^ p)
      (hS_joint.eNorm.pow_const p),
    ← lintegral_reorderSpaceTime (g := fun r ω x => ‖H r ω x‖ₑ ^ p)
      (hH_joint.eNorm.pow_const p)]
  refine lintegral_mono_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hH_re.ae_eq_mk] with w hw
  have hsec : AEStronglyMeasurable (fun r => H r w.1 w.2) μT :=
    ⟨fun r => hH_re.mk _ (w, r),
      hH_re.stronglyMeasurable_mk.comp_measurable (measurable_const.prodMk measurable_id), hw⟩
  exact lintegral_enorm_shiftedTimeAvg_rpow_le hT hp1 m hsec

/-- Product-space `L^p` convergence of shifted dyadic time-averaging. -/
theorem tendsto_lintegral_shiftedTimeAvg_sub_prod [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ≥0} (hT : 0 < T) {p : ℝ} (hp1 : 1 ≤ p)
    {H : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_joint : AEStronglyMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => H z.1.2 z.1.1 z.2)
      ((P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume))
    (hH_fin : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ x, ‖H r ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P < ⊤) :
    Tendsto (fun m : ℕ => ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ x, ‖shiftedTimeAvg T m (fun s => H s ω x) r - H r ω x‖ₑ ^ p
        ∂volume ∂nnvolume ∂P) atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
  let e := reorderSpaceTimeEquiv Ω (EuclideanSpace ℝ (Fin d))
  have hmp_re := measurePreserving_reorderSpaceTime (d := d) P μT
  have hH_re := hH_joint.comp_measurePreserving hmp_re
  have hS_re (m : ℕ) := aestronglyMeasurable_shiftedTimeAvg_re m hH_re
  let I : ℕ → Ω × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun m w =>
    ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
      ‖shiftedTimeAvg T m (fun s => H s w.1 w.2) r - H r w.1 w.2‖ₑ ^ p ∂nnvolume
  let B : Ω × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun w =>
    ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ‖H r w.1 w.2‖ₑ ^ p ∂nnvolume
  have hB_am : AEMeasurable B (P.prod volume) := (hH_re.eNorm.pow_const p).lintegral_prod_right'
  have hI_am (m : ℕ) : AEMeasurable (I m) (P.prod volume) :=
    (((hS_re m).sub hH_re).eNorm.pow_const p).lintegral_prod_right'
  have hB_fin : ∫⁻ w, B w ∂(P.prod volume) < ⊤ := by
    dsimp only [B]
    rw [lintegral_reorderSpaceTime (g := fun r ω x => ‖H r ω x‖ₑ ^ p)
      (hH_joint.eNorm.pow_const p)]
    exact hH_fin
  have hI_eq (m : ℕ) : ∫⁻ w, I m w ∂(P.prod volume) =
      ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
        ∫⁻ x, ‖shiftedTimeAvg T m (fun s => H s ω x) r - H r ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P := by
    have hdiff_j : AEStronglyMeasurable
        (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
          shiftedTimeAvg T m (fun s => H s z.1.1 z.2) z.1.2 - H z.1.2 z.1.1 z.2)
        ((P.prod μT).prod volume) :=
      ((hS_re m).sub hH_re).comp_measurePreserving (hmp_re.symm e)
    exact lintegral_reorderSpaceTime
      (g := fun r ω x => ‖shiftedTimeAvg T m (fun s => H s ω x) r - H r ω x‖ₑ ^ p)
      (hdiff_j.eNorm.pow_const p)
  have hH_sec_ae : ∀ᵐ w : Ω × EuclideanSpace ℝ (Fin d) ∂(P.prod volume),
      AEStronglyMeasurable (fun r => H r w.1 w.2) μT := by
    filter_upwards [Measure.ae_ae_of_ae_prod hH_re.ae_eq_mk] with w hw
    exact ⟨fun r => hH_re.mk _ (w, r),
      hH_re.stronglyMeasurable_mk.comp_measurable (measurable_const.prodMk measurable_id), hw⟩
  let bound : Ω × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun w => ENNReal.ofReal ((2 : ℝ) ^ p) * (2 * B w)
  have hbound_fin : ∫⁻ w, bound w ∂(P.prod volume) ≠ ⊤ := by
    have heq : ∫⁻ w, bound w ∂(P.prod volume) =
        ENNReal.ofReal ((2 : ℝ) ^ p) * (2 * ∫⁻ w, B w ∂(P.prod volume)) := by
      simp only [bound, lintegral_const_mul'' _ (hB_am.const_mul 2), lintegral_const_mul'' _ hB_am]
    rw [heq]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hB_fin)).ne
  have hI_bd (m : ℕ) : I m ≤ᵐ[P.prod volume] bound := by
    filter_upwards [hH_sec_ae] with w hw
    have hS_sm : AEStronglyMeasurable (shiftedTimeAvg T m (fun s => H s w.1 w.2)) μT := by
      refine Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
        aestronglyMeasurable_const.indicator measurableSet_Ioc
    have hsum_am : AEMeasurable
        (fun r => ‖shiftedTimeAvg T m (fun s => H s w.1 w.2) r‖ₑ ^ p + ‖H r w.1 w.2‖ₑ ^ p) μT :=
      (hS_sm.eNorm.pow_const p).add (hw.eNorm.pow_const p)
    calc I m w
        ≤ ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ENNReal.ofReal ((2 : ℝ) ^ p) *
            (‖shiftedTimeAvg T m (fun s => H s w.1 w.2) r‖ₑ ^ p + ‖H r w.1 w.2‖ₑ ^ p) ∂nnvolume :=
          lintegral_mono fun r => enorm_sub_rpow_le_two_rpow hp0.le _ _
      _ = ENNReal.ofReal ((2 : ℝ) ^ p) *
            ((∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
              ‖shiftedTimeAvg T m (fun s => H s w.1 w.2) r‖ₑ ^ p ∂nnvolume) + B w) := by
          rw [lintegral_const_mul'' _ hsum_am,
            lintegral_add_left' (hS_sm.eNorm.pow_const p)]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) * (B w + B w) :=
          mul_le_mul_right (add_le_add
            (lintegral_enorm_shiftedTimeAvg_rpow_le hT hp1 m hw) le_rfl) _
      _ = bound w := by dsimp only [bound]; rw [two_mul]
  have hI_lim : ∀ᵐ w ∂(P.prod volume), Tendsto (fun m => I m w) atTop (𝓝 0) := by
    filter_upwards [hH_sec_ae, ae_lt_top' hB_am hB_fin.ne] with w hw hB_w
    have hmem : MemLp (fun r => H r w.1 w.2) q μT := by
      rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hw,
        ENNReal.toReal_ofReal hp0.le]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hB_w.ne
    exact tendsto_lintegral_shiftedTimeAvg_sub hT hp1 hmem
  exact (tendsto_lintegral_of_dominated_convergence_ae hI_am hI_bd hbound_fin hI_lim).congr hI_eq

private lemma heatKernel_le_const {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin d)) :
    heatKernel ε x ≤ (4 * π * ε) ^ (-(d : ℝ) / 2) := by
  rw [heatKernel_apply]
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = (d : ℝ) := by simp
  rw [hfin]
  refine mul_le_of_le_one_right (by positivity) ?_
  exact Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

private lemma mul_le_add_rpow {p M a b : ℝ} (hp1 : 1 ≤ p) (ha0 : 0 ≤ a) (haM : a ≤ M)
    (hb0 : 0 ≤ b) :
    a * b ≤ a + M * b ^ p := by
  have hM0 : 0 ≤ M := ha0.trans haM
  by_cases hb1 : b ≤ 1
  · calc a * b ≤ a * 1 := mul_le_mul_of_nonneg_left hb1 ha0
      _ = a := mul_one a
      _ ≤ a + M * b ^ p := le_add_of_nonneg_right (mul_nonneg hM0 (Real.rpow_nonneg hb0 p))
  · have hb1' : 1 < b := not_le.mp hb1
    have hbp : b ≤ b ^ p := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hb1'.le hp1
    calc a * b ≤ M * b ^ p := mul_le_mul haM hbp hb0 hM0
      _ ≤ a + M * b ^ p := le_add_of_nonneg_left ha0

private lemma norm_heatKernel_mul_le {p ε R : ℝ} (hp1 : 1 ≤ p) (hε : 0 < ε)
    {x₀ x y : EuclideanSpace ℝ (Fin d)} (hR : ‖x₀ - x‖ ≤ R) (v : ℝ) :
    ‖heatKernel ε (x - y) * v‖ ≤
      ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (R ^ 2 / (4 * ε))) *
        (heatKernel (2 * ε) (x₀ - y) + (4 * π * (2 * ε)) ^ (-(d : ℝ) / 2) * ‖v‖ ^ p) := by
  have h2ε : 0 < 2 * ε := by positivity
  rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos hε _).le]
  calc heatKernel ε (x - y) * ‖v‖
      ≤ ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (R ^ 2 / (4 * ε)) *
          heatKernel (2 * ε) (x₀ - y)) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (heatKernel_shift_le_double hε hR y) (norm_nonneg _)
    _ = ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (R ^ 2 / (4 * ε))) *
          (heatKernel (2 * ε) (x₀ - y) * ‖v‖) := by ring
    _ ≤ ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (R ^ 2 / (4 * ε))) *
          (heatKernel (2 * ε) (x₀ - y) + (4 * π * (2 * ε)) ^ (-(d : ℝ) / 2) * ‖v‖ ^ p) :=
        mul_le_mul_of_nonneg_left
          (mul_le_add_rpow hp1 (heatKernel_pos h2ε _).le (heatKernel_le_const h2ε _)
            (norm_nonneg _)) (by positivity)

private lemma sum_spatialBox_indicator_eq_of_mem {h : ℝ} (hh : 0 < h)
    {S : Finset (Fin d → ℤ)} {g : (Fin d → ℤ) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {α₀ : Fin d → ℤ} (hα₀ : α₀ ∈ S) (hx : x ∈ spatialBox h α₀) :
    ∑ α ∈ S, (spatialBox h α).indicator (fun _ => g α) x = g α₀ := by
  rw [Finset.sum_eq_single α₀]
  · exact Set.indicator_of_mem hx _
  · intro β _ hβα
    exact Set.indicator_of_notMem
      (Set.disjoint_right.mp (pairwise_disjoint_spatialBox hh hβα) hx) _
  · intro hnot; exact absurd hα₀ hnot

private lemma spatialBox_approx_good_path {T : ℝ≥0} {p ε : ℝ} (hp1 : 1 ≤ p) (hε : 0 < ε)
    (m : ℕ) {F : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_sm : AEStronglyMeasurable
      (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => F q.1 q.2)
      ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)).prod volume))
    (hB_fin : ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y, ‖F r y‖ₑ ^ p ∂volume ∂nnvolume < ⊤) :
    let H₁ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ := fun r x => (heatKernel ε ⋆ F r) x
    let H₂ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ := fun r x =>
      shiftedTimeAvg T m (fun s => H₁ s x) r
    let A₂ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ := fun r x =>
      shiftedTimeAvg T m (fun s => (heatKernel (2 * ε) ⋆ (fun y => ‖F s y‖)) x) r
    let H₃ : ℕ → ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ := fun l r x =>
      ∑ α ∈ spatialBoxGrid d (l + 1) l,
        (spatialBox ((2 : ℝ)⁻¹ ^ l) α).indicator
          (fun _ => H₂ r (spatialBoxPoint ((2 : ℝ)⁻¹ ^ l) α)) x
    (∀ r, Continuous (H₂ r)) ∧
    (∀ l r x, ‖H₃ l r x‖ ≤
      ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp ((Real.sqrt d) ^ 2 / (4 * ε))) * A₂ r x) := by
  intro H₁ H₂ A₂ H₃
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have h2ε : 0 < 2 * ε := by positivity
  let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
  let u := dyadicTimeGrid T m
  set M₀ : ℝ := (4 * π * (2 * ε)) ^ (-(d : ℝ) / 2)
  set C₁ : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp ((1 : ℝ) ^ 2 / (4 * ε))
  set Cd : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp ((Real.sqrt d) ^ 2 / (4 * ε))
  have hCd_nn : 0 ≤ Cd := by dsimp only [Cd]; positivity
  have hqm_j (j : ℕ) (hj : j < 2 ^ m - 1) : QuasiMeasurePreserving
      (id : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ≥0 × EuclideanSpace ℝ (Fin d))
      ((nnvolume.restrict (Set.Ioc (u j) (u (j + 1)))).prod volume) (μT.prod volume) :=
    (QuasiMeasurePreserving.id _).mono
      (Measure.prod_mono (Measure.restrict_mono
        (Set.Ioc_subset_Ioc zero_le (dyadicTimeGrid_le_T T m (by omega))) le_rfl)
        le_rfl).absolutelyContinuous Measure.AbsolutelyContinuous.rfl
  have hdom_int (j : ℕ) (hj : j < 2 ^ m - 1) (x₀ : EuclideanSpace ℝ (Fin d)) :
      Integrable
        (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
          heatKernel (2 * ε) (x₀ - q.2) + M₀ * ‖F q.1 q.2‖ ^ p)
        ((nnvolume.restrict (Set.Ioc (u j) (u (j + 1)))).prod volume) := by
    let μj : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (u j) (u (j + 1)))
    have hj_sub : Set.Ioc (u j) (u (j + 1)) ⊆ Set.Ioc (0 : ℝ≥0) T :=
      Set.Ioc_subset_Ioc zero_le (dyadicTimeGrid_le_T T m (by omega))
    have hμj_fin : μj Set.univ < ⊤ := by
      rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top
    have hK_sm : AEStronglyMeasurable
        (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => heatKernel (2 * ε) (x₀ - q.2))
        (μj.prod volume) :=
      ((contDiff_heatKernel (k := ⊤) (2 * ε)).continuous.measurable.comp
        (measurable_const.sub measurable_snd)).aestronglyMeasurable
    have hK_int : Integrable
        (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => heatKernel (2 * ε) (x₀ - q.2))
        (μj.prod volume) := by
      refine ⟨hK_sm, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod _ hK_sm.eNorm]
      dsimp only
      rw [lintegral_const]
      exact ENNReal.mul_lt_top
        ((integrable_heatKernel (E := EuclideanSpace ℝ (Fin d)) h2ε).comp_sub_left
          x₀).hasFiniteIntegral hμj_fin
    have hF_j : AEStronglyMeasurable
        (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => F q.1 q.2) (μj.prod volume) :=
      hF_sm.comp_quasiMeasurePreserving (hqm_j j hj)
    have hFp_int : Integrable
        (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => ‖F q.1 q.2‖ ^ p) (μj.prod volume) := by
      refine ⟨(hF_j.norm.aemeasurable.pow_const p).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have heq_en : (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => ‖‖F q.1 q.2‖ ^ p‖ₑ) =
          fun q => ‖F q.1 q.2‖ₑ ^ p := by
        ext q
        rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) p),
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
      rw [heq_en, lintegral_prod _ (hF_j.eNorm.pow_const p)]
      exact (lintegral_mono_set hj_sub).trans_lt hB_fin
    exact hK_int.add (hFp_int.const_mul M₀)
  have hKF_int (j : ℕ) (hj : j < 2 ^ m - 1) (x₀ x : EuclideanSpace ℝ (Fin d)) {R : ℝ}
      (hR : ‖x₀ - x‖ ≤ R) :
      Integrable
        (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => heatKernel ε (x - q.2) * F q.1 q.2)
        ((nnvolume.restrict (Set.Ioc (u j) (u (j + 1)))).prod volume) := by
    let μj : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (u j) (u (j + 1)))
    have hsm : AEStronglyMeasurable
        (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => heatKernel ε (x - q.2) * F q.1 q.2)
        (μj.prod volume) :=
      (((contDiff_heatKernel (k := ⊤) ε).continuous.measurable.comp
        (measurable_const.sub measurable_snd)).aestronglyMeasurable).mul
        (hF_sm.comp_quasiMeasurePreserving (hqm_j j hj))
    set CR : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (R ^ 2 / (4 * ε))
    refine ((hdom_int j hj x₀).const_mul CR).mono' hsm (.of_forall fun q => ?_)
    exact norm_heatKernel_mul_le hp1 hε hR (F q.1 q.2)
  constructor
  · have hterm_cont (j : ℕ) (hj : j < 2 ^ m - 1) :
        Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
          ∫ s in Set.Ioc (u j) (u (j + 1)), H₁ s x ∂nnvolume) := by
      rw [continuous_iff_continuousAt]
      intro x₀
      let μj : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (u j) (u (j + 1)))
      have hball (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ Metric.closedBall x₀ 1) :
          ‖x₀ - x‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hx
      have hcontOn : ContinuousOn
          (fun x : EuclideanSpace ℝ (Fin d) =>
            ∫ q : ℝ≥0 × EuclideanSpace ℝ (Fin d),
              heatKernel ε (x - q.2) * F q.1 q.2 ∂(μj.prod volume))
          (Metric.closedBall x₀ 1) := by
        refine continuousOn_of_dominated
          (bound := fun q => C₁ * (heatKernel (2 * ε) (x₀ - q.2) + M₀ * ‖F q.1 q.2‖ ^ p))
          (fun x hx => (hKF_int j hj x₀ x (hball x hx)).aestronglyMeasurable)
          (fun x hx => .of_forall fun q => norm_heatKernel_mul_le hp1 hε (hball x hx) _)
          ((hdom_int j hj x₀).const_mul C₁)
          (.of_forall fun q =>
            (((contDiff_heatKernel (k := ⊤) ε).continuous.comp
              (continuous_id.sub continuous_const)).mul continuous_const).continuousOn)
      have heq_ball : Set.EqOn
          (fun x : EuclideanSpace ℝ (Fin d) =>
            ∫ q : ℝ≥0 × EuclideanSpace ℝ (Fin d),
              heatKernel ε (x - q.2) * F q.1 q.2 ∂(μj.prod volume))
          (fun x => ∫ s in Set.Ioc (u j) (u (j + 1)), H₁ s x ∂nnvolume)
          (Metric.closedBall x₀ 1) := by
        intro x hx
        dsimp only
        rw [integral_prod _ (hKF_int j hj x₀ x (hball x hx))]
        refine integral_congr_ae (.of_forall fun s => ?_)
        dsimp only [H₁]; rw [convolution_lsmul_swap]; simp only [smul_eq_mul]
      exact (hcontOn.congr (fun x hx => (heq_ball hx).symm)).continuousAt
        (Metric.closedBall_mem_nhds x₀ zero_lt_one)
    intro r
    have hcont_sum : ∀ s : Finset ℕ, (∀ j ∈ s, j < 2 ^ m - 1) →
        Continuous (fun x => ∑ j ∈ s,
          (Set.Ioc (u (j + 1)) (u (j + 2))).indicator
            (fun _ => ((2 : ℝ) ^ m / (T : ℝ)) *
              ∫ s in Set.Ioc (u j) (u (j + 1)), H₁ s x ∂nnvolume) r) := by
      intro s
      refine Finset.induction_on s (fun _ => by simpa using continuous_const)
        fun a s ha ih hs => ?_
      simp only [Finset.sum_insert ha]
      refine Continuous.add ?_ (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
      by_cases hr : r ∈ Set.Ioc (u (a + 1)) (u (a + 2))
      · simp only [Set.indicator_of_mem hr]
        exact continuous_const.mul (hterm_cont a (hs a (Finset.mem_insert_self a s)))
      · simp only [Set.indicator_of_notMem hr]; exact continuous_const
    exact hcont_sum (range (2 ^ m - 1)) fun j hj => Finset.mem_range.mp hj
  · let A : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ := fun s x =>
      (heatKernel (2 * ε) ⋆ (fun y => ‖F s y‖)) x
    have hA_nn (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ A s x := by
      dsimp only [A]; rw [convolution_lsmul_swap]; simp only [smul_eq_mul]
      exact integral_nonneg fun y => mul_nonneg (heatKernel_pos h2ε _).le (norm_nonneg _)
    have hA₂_nn (r : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ A₂ r x := by
      refine Finset.sum_nonneg fun j _ => ?_
      dsimp only [u]
      by_cases hr : r ∈ Set.Ioc (dyadicTimeGrid T m (j + 1)) (dyadicTimeGrid T m (j + 2))
      · rw [Set.indicator_of_mem hr]
        exact mul_nonneg (by positivity) (integral_nonneg fun s => hA_nn s x)
      · rw [Set.indicator_of_notMem hr]
    have hH₂_le (r : ℝ≥0) (x y₀ : EuclideanSpace ℝ (Fin d)) (hxy : ‖x - y₀‖ ≤ Real.sqrt d) :
        ‖H₂ r y₀‖ ≤ Cd * A₂ r x := by
      have hterm_le (j : ℕ) (hj : j < 2 ^ m - 1) :
          ‖∫ s in Set.Ioc (u j) (u (j + 1)), H₁ s y₀ ∂nnvolume‖ ≤
            Cd * ∫ s in Set.Ioc (u j) (u (j + 1)), A s x ∂nnvolume := by
        let μj : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (u j) (u (j + 1)))
        have hK2F_sm : AEStronglyMeasurable
            (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
              heatKernel (2 * ε) (x - q.2) * ‖F q.1 q.2‖) (μj.prod volume) :=
          (((contDiff_heatKernel (k := ⊤) (2 * ε)).continuous.measurable.comp
            (measurable_const.sub measurable_snd)).aestronglyMeasurable).mul
            (hF_sm.comp_quasiMeasurePreserving (hqm_j j hj)).norm
        have hK2F_int : Integrable
            (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
              heatKernel (2 * ε) (x - q.2) * ‖F q.1 q.2‖) (μj.prod volume) :=
          (hdom_int j hj x).mono' hK2F_sm (.of_forall fun q => by
            rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_pos h2ε _).le (norm_nonneg _))]
            exact mul_le_add_rpow hp1 (heatKernel_pos h2ε _).le (heatKernel_le_const h2ε _)
              (norm_nonneg _))
        have h1 : ∫ s in Set.Ioc (u j) (u (j + 1)), H₁ s y₀ ∂nnvolume =
            ∫ q : ℝ≥0 × EuclideanSpace ℝ (Fin d),
              heatKernel ε (y₀ - q.2) * F q.1 q.2 ∂(μj.prod volume) := by
          rw [integral_prod _ (hKF_int j hj x y₀ hxy)]
          refine integral_congr_ae (.of_forall fun s => ?_)
          dsimp only [H₁]; rw [convolution_lsmul_swap]; simp only [smul_eq_mul]
        have h2 : ∫ s in Set.Ioc (u j) (u (j + 1)), A s x ∂nnvolume =
            ∫ q : ℝ≥0 × EuclideanSpace ℝ (Fin d),
              heatKernel (2 * ε) (x - q.2) * ‖F q.1 q.2‖ ∂(μj.prod volume) := by
          rw [integral_prod _ hK2F_int]
          refine integral_congr_ae (.of_forall fun s => ?_)
          dsimp only [A]; rw [convolution_lsmul_swap]; simp only [smul_eq_mul]
        rw [h1, h2, ← integral_const_mul]
        calc ‖∫ q, heatKernel ε (y₀ - q.2) * F q.1 q.2 ∂(μj.prod volume)‖
            ≤ ∫ q, ‖heatKernel ε (y₀ - q.2) * F q.1 q.2‖ ∂(μj.prod volume) :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ q, Cd * (heatKernel (2 * ε) (x - q.2) * ‖F q.1 q.2‖) ∂(μj.prod volume) := by
              refine integral_mono (hKF_int j hj x y₀ hxy).norm (hK2F_int.const_mul Cd) ?_
              intro q
              dsimp only
              rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos hε _).le, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right (heatKernel_shift_le_double hε hxy q.2)
                (norm_nonneg _)
      calc ‖H₂ r y₀‖
          ≤ ∑ j ∈ range (2 ^ m - 1),
              ‖(Set.Ioc (u (j + 1)) (u (j + 2))).indicator
                (fun _ => ((2 : ℝ) ^ m / (T : ℝ)) *
                  ∫ s in Set.Ioc (u j) (u (j + 1)), H₁ s y₀ ∂nnvolume) r‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ range (2 ^ m - 1),
              Cd * (Set.Ioc (u (j + 1)) (u (j + 2))).indicator
                (fun _ => ((2 : ℝ) ^ m / (T : ℝ)) *
                  ∫ s in Set.Ioc (u j) (u (j + 1)), A s x ∂nnvolume) r := by
            refine Finset.sum_le_sum fun j hj => ?_
            by_cases hr : r ∈ Set.Ioc (u (j + 1)) (u (j + 2))
            · simp only [Set.indicator_of_mem hr, norm_mul,
                Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m / (T : ℝ))]
              calc ((2 : ℝ) ^ m / (T : ℝ)) *
                    ‖∫ s in Set.Ioc (u j) (u (j + 1)), H₁ s y₀ ∂nnvolume‖
                  ≤ ((2 : ℝ) ^ m / (T : ℝ)) *
                    (Cd * ∫ s in Set.Ioc (u j) (u (j + 1)), A s x ∂nnvolume) :=
                    mul_le_mul_of_nonneg_left (hterm_le j (Finset.mem_range.mp hj))
                      (by positivity)
                _ = Cd * (((2 : ℝ) ^ m / (T : ℝ)) *
                    ∫ s in Set.Ioc (u j) (u (j + 1)), A s x ∂nnvolume) := by ring
            · simp only [Set.indicator_of_notMem hr, norm_zero, mul_zero, le_rfl]
        _ = Cd * A₂ r x := (Finset.mul_sum _ _ _).symm
    intro l r x
    set h : ℝ := (2 : ℝ)⁻¹ ^ l
    have hh_pos : 0 < h := by dsimp only [h]; positivity
    have hh_le1 : h ≤ 1 := by
      dsimp only [h]; exact pow_le_one₀ (by norm_num) (by norm_num)
    by_cases hex : ∃ α ∈ spatialBoxGrid d (l + 1) l, x ∈ spatialBox h α
    · obtain ⟨α₀, hα₀_mem, hxα₀⟩ := hex
      rw [show H₃ l r x = H₂ r (spatialBoxPoint h α₀) from
        sum_spatialBox_indicator_eq_of_mem hh_pos hα₀_mem hxα₀]
      have hdist : ‖x - spatialBoxPoint h α₀‖ ≤ Real.sqrt d :=
        (norm_sub_spatialBoxPoint_le hh_pos hxα₀).trans
          (mul_le_of_le_one_right (Real.sqrt_nonneg _) hh_le1)
      exact hH₂_le r x (spatialBoxPoint h α₀) hdist
    · have hex' : ∀ α ∈ spatialBoxGrid d (l + 1) l, x ∉ spatialBox h α := by
        simpa only [not_exists, not_and] using hex
      have hH₃_eq : H₃ l r x = 0 :=
        Finset.sum_eq_zero fun α hα => Set.indicator_of_notMem (hex' α hα) _
      rw [hH₃_eq, norm_zero]
      exact mul_nonneg hCd_nn (hA₂_nn r x)

/-- Joint strong measurability of dyadic spatial-box discretization of time-averaged
heat-smoothed fields on `(Ω × ℝ≥0) × E`. -/
private lemma aestronglyMeasurable_spatialBox_shiftedTimeAvg [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℝ≥0} (ε : ℝ) (m l : ℕ)
    {F : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_ω : AEStronglyMeasurable
      (fun q : Ω × (ℝ≥0 × EuclideanSpace ℝ (Fin d)) => F q.2.1 q.1 q.2.2)
      (P.prod ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)).prod volume))) :
    AEStronglyMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
        ∑ α ∈ spatialBoxGrid d (l + 1) l,
          (spatialBox ((2 : ℝ)⁻¹ ^ l) α).indicator
            (fun _ => shiftedTimeAvg T m
              (fun s => (heatKernel ε ⋆ F s z.1.1) (spatialBoxPoint ((2 : ℝ)⁻¹ ^ l) α)) z.1.2)
            z.2)
      ((P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume) := by
  let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
  let u := dyadicTimeGrid T m
  refine Finset.aestronglyMeasurable_fun_sum _ fun α _ => ?_
  set x₀ : EuclideanSpace ℝ (Fin d) := spatialBoxPoint ((2 : ℝ)⁻¹ ^ l) α
  rw [indicator_apply_comp (spatialBox ((2 : ℝ)⁻¹ ^ l) α) Prod.snd]
  refine AEStronglyMeasurable.indicator ?_
    ((measurableSet_spatialBox _ _).preimage measurable_snd)
  change AEStronglyMeasurable
    (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
      ∑ j ∈ range (2 ^ m - 1),
        (Set.Ioc (dyadicTimeGrid T m (j + 1)) (dyadicTimeGrid T m (j + 2))).indicator
          (fun _ => ((2 : ℝ) ^ m / (T : ℝ)) *
            ∫ s in Set.Ioc (dyadicTimeGrid T m j) (dyadicTimeGrid T m (j + 1)),
              (heatKernel ε ⋆ F s z.1.1) x₀ ∂nnvolume) z.1.2) _
  refine Finset.aestronglyMeasurable_fun_sum _ fun j hj => ?_
  have hj_lt : j < 2 ^ m - 1 := Finset.mem_range.mp hj
  rw [indicator_apply_comp (Set.Ioc (dyadicTimeGrid T m (j + 1)) (dyadicTimeGrid T m (j + 2)))
    (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => z.1.2)]
  refine (AEStronglyMeasurable.const_mul ?_ _).indicator
    (measurableSet_Ioc.preimage (measurable_snd.comp measurable_fst))
  have hcoeff_sm : AEStronglyMeasurable
      (fun ω : Ω =>
        ∫ s in Set.Ioc (u j) (u (j + 1)), (heatKernel ε ⋆ F s ω) x₀ ∂nnvolume) P := by
    let μj : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (u j) (u (j + 1)))
    have hj_sub : Set.Ioc (u j) (u (j + 1)) ⊆ Set.Ioc (0 : ℝ≥0) T :=
      Set.Ioc_subset_Ioc zero_le (dyadicTimeGrid_le_T T m (by omega))
    have hqm_j : QuasiMeasurePreserving
        (id : Ω × (ℝ≥0 × EuclideanSpace ℝ (Fin d)) → Ω × (ℝ≥0 × EuclideanSpace ℝ (Fin d)))
        (P.prod (μj.prod volume)) (P.prod (μT.prod volume)) :=
      (QuasiMeasurePreserving.id _).mono
        (Measure.prod_mono le_rfl (Measure.prod_mono
          (Measure.restrict_mono hj_sub le_rfl) le_rfl)).absolutelyContinuous
        Measure.AbsolutelyContinuous.rfl
    have hprod_sm : AEStronglyMeasurable
        (fun p : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
          heatKernel ε (x₀ - p.2) * F p.1.2 p.1.1 p.2)
        ((P.prod μj).prod volume) := by
      have hK : AEStronglyMeasurable
          (fun p : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => heatKernel ε (x₀ - p.2))
          ((P.prod μj).prod volume) :=
        ((contDiff_heatKernel (k := ⊤) ε).continuous.measurable.comp
          (measurable_const.sub measurable_snd)).aestronglyMeasurable
      have hF' : AEStronglyMeasurable
          (fun p : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => F p.1.2 p.1.1 p.2)
          ((P.prod μj).prod volume) :=
        (hF_ω.comp_quasiMeasurePreserving hqm_j).comp_measurePreserving
          (measurePreserving_prodAssoc (μa := P) (μb := μj) (μc := volume))
      exact hK.mul hF'
    have hH₁_x₀ : AEStronglyMeasurable
        (fun q : Ω × ℝ≥0 => (heatKernel ε ⋆ F q.2 q.1) x₀) (P.prod μj) := by
      have heq : (fun q : Ω × ℝ≥0 => (heatKernel ε ⋆ F q.2 q.1) x₀) =
          fun q => ∫ y, heatKernel ε (x₀ - y) * F q.2 q.1 y := by
        ext q; rw [convolution_lsmul_swap]; simp only [smul_eq_mul]
      rw [heq]; exact hprod_sm.integral_prod_right'
    exact hH₁_x₀.integral_prod_right'
  exact hcoeff_sm.comp_fst.comp_fst

/-- Pointwise convergence of dyadic spatial-box approximations of any continuous function on
`EuclideanSpace ℝ (Fin d)`. -/
private lemma tendsto_spatialBox_approx_of_continuous {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Continuous g) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto
      (fun l : ℕ =>
        (∑ α ∈ spatialBoxGrid d (l + 1) l,
          (spatialBox ((2 : ℝ)⁻¹ ^ l) α).indicator
            (fun _ => g (spatialBoxPoint ((2 : ℝ)⁻¹ ^ l) α)) x) - g x)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨δ₀, hδ₀, hcont_δ⟩ := Metric.continuousAt_iff.mp hg.continuousAt η hη
  have hscale : Tendsto (fun l : ℕ => Real.sqrt d * ((2 : ℝ)⁻¹ ^ l)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul
      (Real.sqrt d)
  obtain ⟨L₁, hL₁⟩ := (hscale.eventually (gt_mem_nhds hδ₀)).exists_forall_of_atTop
  refine ⟨max L₁ (Nat.ceil ‖x‖), fun l hl => ?_⟩
  have hl1 : L₁ ≤ l := (le_max_left _ _).trans hl
  have hl2 : Nat.ceil ‖x‖ ≤ l := (le_max_right _ _).trans hl
  have hbox_cov : ∀ i : Fin d, -((l + 1 : ℕ) : ℝ) ≤ x i ∧ x i < ((l + 1 : ℕ) : ℝ) := by
    intro i
    have hi : |x i| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have hlt : ‖x‖ < ((l + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil ‖x‖).trans_lt (by exact_mod_cast (by omega : Nat.ceil ‖x‖ < l + 1))
    rw [abs_le] at hi
    exact ⟨by linarith, by linarith⟩
  obtain ⟨α₀, hα₀_mem, hxα₀⟩ := exists_unique_mem_spatialBoxGrid hbox_cov
  have hh_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ l := by positivity
  rw [sum_spatialBox_indicator_eq_of_mem hh_pos hα₀_mem hxα₀,
    Real.dist_eq, sub_zero, ← Real.dist_eq]
  refine hcont_δ ?_
  rw [dist_eq_norm, norm_sub_rev]
  exact (norm_sub_spatialBoxPoint_le hh_pos hxα₀).trans_lt (hL₁ l hl1)

/-- Finiteness of the product `L^p` norm of shifted time-averages of heat-smoothed fields. -/
private lemma lintegral_shiftedTimeAvg_heatKernel_rpow_lt_top [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ≥0} (hT : 0 < T) {p ε : ℝ} (hp1 : 1 ≤ p) (hε : 0 < ε)
    (m : ℕ) {F : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_joint : AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hF_sec : ∀ r ω, AEStronglyMeasurable (F r ω) volume)
    (hF_fin : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ x, ‖F r ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P < ⊤) :
    ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ x, ‖shiftedTimeAvg T m (fun s => (heatKernel ε ⋆ F s ω) x) r‖ₑ ^ p
        ∂volume ∂nnvolume ∂P < ⊤ := by
  have hH₁_joint := aestronglyMeasurable_heatKernel_conv_joint (T := T) ε hF_joint
  calc ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
        ∫⁻ x, ‖shiftedTimeAvg T m (fun s => (heatKernel ε ⋆ F s ω) x) r‖ₑ ^ p
          ∂volume ∂nnvolume ∂P
      ≤ ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
          ∫⁻ x, ‖(heatKernel ε ⋆ F r ω) x‖ₑ ^ p ∂volume ∂nnvolume ∂P :=
        lintegral_shiftedTimeAvg_rpow_prod_le hT hp1 m hH₁_joint
    _ ≤ ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
          ∫⁻ x, ‖F r ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P :=
        lintegral_mono fun ω => lintegral_mono fun r =>
          lintegral_enorm_heatKernel_conv_rpow_le hε hp1 (hF_sec r ω)
    _ < ⊤ := hF_fin

/-- Joint strong measurability of shifted dyadic time-averaging on `(Ω × ℝ≥0) × E`. -/
private lemma aestronglyMeasurable_shiftedTimeAvg_joint [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ≥0} (m : ℕ)
    {H : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_joint : AEStronglyMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => H z.1.2 z.1.1 z.2)
      ((P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume)) :
    AEStronglyMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
        shiftedTimeAvg T m (fun s => H s z.1.1 z.2) z.1.2)
      ((P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume) := by
  let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
  let e := reorderSpaceTimeEquiv Ω (EuclideanSpace ℝ (Fin d))
  have hmp_re := measurePreserving_reorderSpaceTime (d := d) P μT
  exact (aestronglyMeasurable_shiftedTimeAvg_re m
    (hH_joint.comp_measurePreserving hmp_re)).comp_measurePreserving (hmp_re.symm e)

/-- Product-space `L^p` convergence of dyadic spatial-box discretization of time-averaged
heat-smoothed fields. -/
theorem tendsto_lintegral_spatialBox_approx_prod [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ≥0} (hT : 0 < T) {p ε : ℝ} (hp1 : 1 ≤ p) (hε : 0 < ε)
    (m : ℕ) {F : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_joint : AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hF_sec : ∀ r ω, AEStronglyMeasurable (F r ω) volume)
    (hF_fin : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ x, ‖F r ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P < ⊤) :
    let H₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun r ω x => (heatKernel ε ⋆ F r ω) x
    let H₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun r ω x =>
      shiftedTimeAvg T m (fun s => H₁ s ω x) r
    let H₃ : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun l r ω x =>
      ∑ α ∈ spatialBoxGrid d (l + 1) l,
        (spatialBox ((2 : ℝ)⁻¹ ^ l) α).indicator
          (fun _ => H₂ r ω (spatialBoxPoint ((2 : ℝ)⁻¹ ^ l) α)) x
    Tendsto (fun l : ℕ => ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ x, ‖H₃ l r ω x - H₂ r ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P) atTop (𝓝 0) := by
  intro H₁ H₂ H₃
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have h2ε : 0 < 2 * ε := by positivity
  let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
  have hH₁_joint : AEStronglyMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => H₁ z.1.2 z.1.1 z.2)
      ((P.prod μT).prod volume) :=
    aestronglyMeasurable_heatKernel_conv_joint ε hF_joint
  have hH₂_joint : AEStronglyMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => H₂ z.1.2 z.1.1 z.2)
      ((P.prod μT).prod volume) :=
    aestronglyMeasurable_shiftedTimeAvg_joint m hH₁_joint
  have hmp_ω : MeasurePreserving
      (fun q : Ω × (ℝ≥0 × EuclideanSpace ℝ (Fin d)) => (q.2.1, (q.1, q.2.2)))
      (P.prod (μT.prod volume)) (μT.prod (P.prod volume)) := by
    have h1 := (measurePreserving_prodAssoc (μa := P) (μb := μT)
      (μc := (volume : Measure (EuclideanSpace ℝ (Fin d))))).symm
    have h2 := (Measure.measurePreserving_swap (μ := P) (ν := μT)).prod
      (MeasurePreserving.id (volume : Measure (EuclideanSpace ℝ (Fin d))))
    have h3 := measurePreserving_prodAssoc (μa := μT) (μb := P)
      (μc := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    exact h3.comp (h2.comp h1)
  have hF_ω : AEStronglyMeasurable
      (fun q : Ω × (ℝ≥0 × EuclideanSpace ℝ (Fin d)) => F q.2.1 q.1 q.2.2)
      (P.prod (μT.prod volume)) :=
    hF_joint.comp_quasiMeasurePreserving
      (hmp_ω.quasiMeasurePreserving.mono Measure.AbsolutelyContinuous.rfl
        (Measure.prod_mono Measure.restrict_le_self le_rfl).absolutelyContinuous)
  have hH₃_joint (l : ℕ) : AEStronglyMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => H₃ l z.1.2 z.1.1 z.2)
      ((P.prod μT).prod volume) :=
    aestronglyMeasurable_spatialBox_shiftedTimeAvg ε m l hF_ω
  let A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun s ω x =>
    (heatKernel (2 * ε) ⋆ (fun y => ‖F s ω y‖)) x
  let A₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun r ω x =>
    shiftedTimeAvg T m (fun s => A s ω x) r
  have hA_joint : AEStronglyMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => A z.1.2 z.1.1 z.2)
      ((P.prod μT).prod volume) :=
    aestronglyMeasurable_heatKernel_conv_joint (2 * ε) (F := fun s ω y => ‖F s ω y‖) hF_joint.norm
  have hA₂_joint : AEStronglyMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => A₂ z.1.2 z.1.1 z.2)
      ((P.prod μT).prod volume) :=
    aestronglyMeasurable_shiftedTimeAvg_joint m hA_joint
  have hH₂_fin : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ x, ‖H₂ r ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P < ⊤ :=
    lintegral_shiftedTimeAvg_heatKernel_rpow_lt_top hT hp1 hε m hF_joint hF_sec hF_fin
  have hA₂_fin : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ x, ‖A₂ r ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P < ⊤ :=
    lintegral_shiftedTimeAvg_heatKernel_rpow_lt_top hT hp1 h2ε m
      (F := fun s ω y => ‖F s ω y‖) hF_joint.norm (fun r ω => (hF_sec r ω).norm)
      (by simpa only [eNorm_norm] using hF_fin)
  have hF_ω_sec : ∀ᵐ ω ∂P,
      AEStronglyMeasurable (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => F q.1 ω q.2)
        (μT.prod volume) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hF_ω.ae_eq_mk] with ω hω
    exact ⟨fun q => hF_ω.mk _ (ω, q),
      hF_ω.stronglyMeasurable_mk.comp_measurable (measurable_const.prodMk measurable_id), hω⟩
  have hBω_fin_ae : ∀ᵐ ω ∂P,
      ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y, ‖F r ω y‖ₑ ^ p ∂volume ∂nnvolume < ⊤ := by
    have hBω_am : AEMeasurable
        (fun ω => ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y, ‖F r ω y‖ₑ ^ p ∂volume ∂nnvolume) P := by
      refine ((hF_ω.eNorm.pow_const p).lintegral_prod_right').congr ?_
      filter_upwards [hF_ω_sec] with ω hω
      exact lintegral_prod (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => ‖F q.1 ω q.2‖ₑ ^ p)
        (hω.eNorm.pow_const p)
    exact ae_lt_top' hBω_am hF_fin.ne
  set Cd : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp ((Real.sqrt d) ^ 2 / (4 * ε))
  have hCd_nn : 0 ≤ Cd := by dsimp only [Cd]; positivity
  have hgood_ω : ∀ᵐ ω ∂P,
      (∀ r, Continuous (H₂ r ω)) ∧ (∀ l r x, ‖H₃ l r ω x‖ ≤ Cd * A₂ r ω x) := by
    filter_upwards [hF_ω_sec, hBω_fin_ae] with ω hFω_sm hBω
    exact spatialBox_approx_good_path hp1 hε m hFω_sm hBω
  let μ := (P.prod μT).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hF_am (l : ℕ) : AEMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
        ‖H₃ l z.1.2 z.1.1 z.2 - H₂ z.1.2 z.1.1 z.2‖ₑ ^ p) μ :=
    ((hH₃_joint l).sub hH₂_joint).eNorm.pow_const p
  have hF_eq (l : ℕ) :
      ∫⁻ z, ‖H₃ l z.1.2 z.1.1 z.2 - H₂ z.1.2 z.1.1 z.2‖ₑ ^ p ∂μ =
        ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
          ∫⁻ x, ‖H₃ l r ω x - H₂ r ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P := by
    rw [lintegral_prod _ (hF_am l), lintegral_prod _ (hF_am l).lintegral_prod_right']
  have hbound_fin : ∫⁻ z, ENNReal.ofReal ((2 : ℝ) ^ p) *
      (ENNReal.ofReal (Cd ^ p) * ‖A₂ z.1.2 z.1.1 z.2‖ₑ ^ p + ‖H₂ z.1.2 z.1.1 z.2‖ₑ ^ p) ∂μ ≠ ⊤ := by
    have hA_am := (hA₂_joint.eNorm.pow_const p).const_mul (ENNReal.ofReal (Cd ^ p))
    have hH_am := hH₂_joint.eNorm.pow_const p
    have hA_int : ∫⁻ z, ‖A₂ z.1.2 z.1.1 z.2‖ₑ ^ p ∂μ < ⊤ := by
      rw [lintegral_prod _ (hA₂_joint.eNorm.pow_const p),
        lintegral_prod _ (hA₂_joint.eNorm.pow_const p).lintegral_prod_right']
      exact hA₂_fin
    have hH_int : ∫⁻ z, ‖H₂ z.1.2 z.1.1 z.2‖ₑ ^ p ∂μ < ⊤ := by
      rw [lintegral_prod _ hH_am, lintegral_prod _ hH_am.lintegral_prod_right']
      exact hH₂_fin
    have hsum_am : AEMeasurable
        (fun z => ENNReal.ofReal (Cd ^ p) * ‖A₂ z.1.2 z.1.1 z.2‖ₑ ^ p +
          ‖H₂ z.1.2 z.1.1 z.2‖ₑ ^ p) μ := hA_am.add hH_am
    rw [lintegral_const_mul'' _ hsum_am, lintegral_add_left' hA_am,
      lintegral_const_mul'' _ (hA₂_joint.eNorm.pow_const p)]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA_int, hH_int⟩)).ne
  have hgood_z : ∀ᵐ z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) ∂μ,
      (∀ r, Continuous (H₂ r z.1.1)) ∧ (∀ l r x, ‖H₃ l r z.1.1 x‖ ≤ Cd * A₂ r z.1.1 x) :=
    (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst).ae hgood_ω
  have hF_bd (l : ℕ) :
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
        ‖H₃ l z.1.2 z.1.1 z.2 - H₂ z.1.2 z.1.1 z.2‖ₑ ^ p) ≤ᵐ[μ]
        (fun z => ENNReal.ofReal ((2 : ℝ) ^ p) *
          (ENNReal.ofReal (Cd ^ p) * ‖A₂ z.1.2 z.1.1 z.2‖ₑ ^ p + ‖H₂ z.1.2 z.1.1 z.2‖ₑ ^ p)) := by
    filter_upwards [hgood_z] with z ⟨_, hdom⟩
    have hle_en : ‖H₃ l z.1.2 z.1.1 z.2‖ₑ ^ p ≤
        ENNReal.ofReal (Cd ^ p) * ‖A₂ z.1.2 z.1.1 z.2‖ₑ ^ p := by
      have h1 : ‖H₃ l z.1.2 z.1.1 z.2‖ₑ ≤ ENNReal.ofReal Cd * ‖A₂ z.1.2 z.1.1 z.2‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hCd_nn]
        exact ENNReal.ofReal_le_ofReal
          ((hdom l z.1.2 z.2).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hCd_nn))
      calc ‖H₃ l z.1.2 z.1.1 z.2‖ₑ ^ p
          ≤ (ENNReal.ofReal Cd * ‖A₂ z.1.2 z.1.1 z.2‖ₑ) ^ p := ENNReal.rpow_le_rpow h1 hp0.le
        _ = ENNReal.ofReal Cd ^ p * ‖A₂ z.1.2 z.1.1 z.2‖ₑ ^ p :=
            ENNReal.mul_rpow_of_nonneg _ _ hp0.le
        _ = ENNReal.ofReal (Cd ^ p) * ‖A₂ z.1.2 z.1.1 z.2‖ₑ ^ p := by
            rw [← ENNReal.ofReal_rpow_of_nonneg hCd_nn hp0.le]
    exact (enorm_sub_rpow_le_two_rpow hp0.le _ _).trans
      (mul_le_mul_right (add_le_add hle_en le_rfl) _)
  have hF_lim : ∀ᵐ z ∂μ,
      Tendsto (fun l => ‖H₃ l z.1.2 z.1.1 z.2 - H₂ z.1.2 z.1.1 z.2‖ₑ ^ p) atTop (𝓝 0) := by
    filter_upwards [hgood_z] with z ⟨hcont, _⟩
    have hlim_en : Tendsto (fun l => ‖H₃ l z.1.2 z.1.1 z.2 - H₂ z.1.2 z.1.1 z.2‖ₑ) atTop (𝓝 0) := by
      simpa only [Function.comp_def, eNorm_zero] using (continuous_eNorm.continuousAt.tendsto.comp
        (tendsto_spatialBox_approx_of_continuous (hcont z.1.2) z.2))
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hp0] using
      (ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp hlim_en
  exact (tendsto_lintegral_of_dominated_convergence_ae hF_am hF_bd hbound_fin hF_lim).congr hF_eq

end ElementaryFieldApprox

end ProbabilityTheory
