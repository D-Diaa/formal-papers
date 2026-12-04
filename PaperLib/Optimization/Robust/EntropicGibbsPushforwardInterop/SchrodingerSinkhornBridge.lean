/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Data.Matrix.Sinkhorn.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Entropic.SinkhornDivergence

import PaperLib.MeasureTheory.OptimalTransport.EntropicPushforward
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.Real.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Order.Bounds.Basic
import Mathlib.Topology.Order.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Data.EReal.Operations
import TauCeti.Data.Matrix.Sinkhorn.Rate
import TauCeti.MeasureTheory.OptimalTransport.Entropic.ZeroTemperature

/-!
# Interoperability Bridge: Schrödinger Duality, Gibbs Kernels, Pushforwards, and Sinkhorn

Cross-stack interoperability layer unifying measure-theoretic entropic optimal transport
(`TauCeti.entropicTransportCost`, `TauCeti.schroedingerValue`, `TauCeti.entropicDualValue`,
`TauCeti.entropicGibbsFactor`, `TauCeti.entropicGibbsKernel`, `TauCeti.sinkhornDivergence`),
pushforward and Lipschitz invariance (`MeasureTheory.entropicTransportCost_map_le`,
`MeasureTheory.entropicTransportCost_map_eq`, `MeasureTheory.sinkhornDivergence_map_eq`),
regularization monotonicity and zero-temperature convergence, and discrete matrix Gibbs–Sinkhorn
Birkhoff contraction (`Matrix.sinkhornStep`, `Matrix.sinkhornPlan`, `Matrix.relEntropyDual`).

## Main declarations

1. **Gibbs factor gauge invariance & Fenchel–KL duality**:
   - `entropicGibbsFactor_shiftInvariance`, `entropicGibbsFactor_add_add_of_add_eq_zero`
   - `entropicDualValue_shiftInvariance`, `entropicDualValue_add_add_of_add_eq_zero`,
     `entropicDualValue_zero_potentials`
   - `entropicDualValue_le_entropicTransportCost`,
     `entropicDualValue_le_toReal_entropicTransportCost_of_lintegral_ne_top`,
     `entropicDualValue_eq_toReal_entropicTransportCost_of_eq_withDensity`,
     `sSup_entropicDualValue_eq_toReal_entropicTransportCost`,
     `exists_ae_eq_add_const_entropicDualValue_maximizers`
2. **Regularization monotonicity, optimal-plan entropy/cost, and zero-temperature limit**:
   - `entropicCost_monotone_in_regularization`,
     `entropicTransportCost_le_add_sub_mul_klDiv`,
     `klDiv_antitone_of_entropicOptimal`, `lintegral_monotone_of_entropicOptimal`,
     `entropicGibbsKernel_monotone_in_regularization`,
     `entropicTransportCost_tendsto_zeroTemperature_of_continuous`
3. **Schrödinger data processing & pushforward / isometry invariance**:
   - `schroedingerValue_dataProcessing_le`, `schroedingerValue_map_measurableEquiv`,
     `entropicTransportCost_map_measurableEquiv`,
     `entropicTransportCost_pushforward_isometry_eq`,
     `sinkhornDivergence_pushforward_isometryInv`,
     `sinkhornDivergence_dist_sq_pushforward_isometryInv`,
     `sinkhornDivergence_map_isometryEquiv`
4. **Discrete Gibbs–Sinkhorn contraction & Fenchel–KL duality gap bridge**:
   - `gibbsKernelMatrix`, `gibbsKernelMatrix_def`, `gibbsKernelMatrix_apply`,
     `gibbsKernelMatrix_pos`, `gibbsKernelMatrix_projectiveDiameter_le`,
     `gibbsKernelMatrix_sinkhorn_contraction`, `gibbsKernelMatrix_sinkhorn_dualityGap_le`,
     `discreteWeightedMeasure`, `discreteWeightedMeasure_def`,
     `relEntropyDual_eq_entropicDualValue_discreteWeightedMeasure`
5. **Non-vacuity witness**:
   - `entropicGibbsPushforward_finTwo_witness`
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Optimization.EntropicGibbsPushforwardInterop

/-! ### 1. Gibbs Kernel Gauge Invariance and Fenchel–KL Duality -/

section DualityAndGauge

variable {X Y : Type*}

/-- Additive potential gauge shift `(φ + a, ψ - a)` leaves `TauCeti.entropicGibbsFactor`
invariant. -/
theorem entropicGibbsFactor_shiftInvariance (c : X × Y → ℝ≥0∞) (ε : ℝ≥0)
    (φ : X → ℝ) (ψ : Y → ℝ) (a : ℝ) :
    TauCeti.entropicGibbsFactor c ε (fun x ↦ φ x + a) (fun y ↦ ψ y - a) =
      TauCeti.entropicGibbsFactor c ε φ ψ :=
  TauCeti.entropicGibbsFactor_add_const_sub_const a

/-- Any zero-sum additive shift `(φ + a, ψ + b)` with `a + b = 0` leaves
`TauCeti.entropicGibbsFactor` invariant. -/
theorem entropicGibbsFactor_add_add_of_add_eq_zero (c : X × Y → ℝ≥0∞) (ε : ℝ≥0)
    (φ : X → ℝ) (ψ : Y → ℝ) {a b : ℝ} (hab : a + b = 0) :
    TauCeti.entropicGibbsFactor c ε (fun x ↦ φ x + a) (fun y ↦ ψ y + b) =
      TauCeti.entropicGibbsFactor c ε φ ψ := by
  have hb : b = -a := eq_neg_of_add_eq_zero_right hab
  subst hb
  simpa only [sub_eq_add_neg] using entropicGibbsFactor_shiftInvariance c ε φ ψ a

/-- Additive potential gauge shift `(φ + a, ψ - a)` leaves `TauCeti.entropicDualValue` invariant
when the marginals are finite and have equal total mass. -/
theorem entropicDualValue_shiftInvariance [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ]
    {c : X × Y → ℝ≥0∞} {ε : ℝ≥0} {φ : X → ℝ} {ψ : Y → ℝ}
    (hφ : Integrable φ μ) (hψ : Integrable ψ ν) (hmass : μ Set.univ = ν Set.univ) (a : ℝ) :
    TauCeti.entropicDualValue c ε μ ν (fun x ↦ φ x + a) (fun y ↦ ψ y - a) =
      TauCeti.entropicDualValue c ε μ ν φ ψ :=
  TauCeti.entropicDualValue_add_const_sub_const hφ hψ hmass a

/-- Zero-sum additive shift `(φ + a, ψ + b)` with `a + b = 0` leaves `TauCeti.entropicDualValue`
invariant when the marginals are finite and have equal total mass. -/
theorem entropicDualValue_add_add_of_add_eq_zero [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ]
    {c : X × Y → ℝ≥0∞} {ε : ℝ≥0} {φ : X → ℝ} {ψ : Y → ℝ}
    (hφ : Integrable φ μ) (hψ : Integrable ψ ν) (hmass : μ Set.univ = ν Set.univ)
    {a b : ℝ} (hab : a + b = 0) :
    TauCeti.entropicDualValue c ε μ ν (fun x ↦ φ x + a) (fun y ↦ ψ y + b) =
      TauCeti.entropicDualValue c ε μ ν φ ψ := by
  have hb : b = -a := eq_neg_of_add_eq_zero_right hab
  subst hb
  simpa only [sub_eq_add_neg] using entropicDualValue_shiftInvariance hφ hψ hmass a

/-- At zero potentials, `TauCeti.entropicDualValue` reduces to the Gibbs-kernel normalization
deficit `-ε * ∫ (k - 1) d(μ ⊗ ν)`. -/
theorem entropicDualValue_zero_potentials [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ≥0∞) (ε : ℝ≥0) (μ : Measure X) (ν : Measure Y) :
    TauCeti.entropicDualValue c ε μ ν 0 0 =
      -(ε : ℝ) * ∫ z, (TauCeti.entropicGibbsKernel c ε z.1 z.2 - 1) ∂μ.prod ν := by
  have hk : ∀ z : X × Y, TauCeti.entropicGibbsFactor c ε 0 0 z =
      TauCeti.entropicGibbsKernel c ε z.1 z.2 :=
    fun z ↦ (TauCeti.entropicGibbsKernel_def z.1 z.2).symm
  simp only [TauCeti.entropicDualValue_def, TauCeti.kantorovichDualValue_def, Pi.zero_apply,
    integral_zero, add_zero, zero_sub, hk]
  ring

/-- **Weak Fenchel–KL duality for entropic optimal transport (unconditional `EReal` form)**:
for a finite source measure, an almost everywhere measurable cost, positive regularization `ε ≠ 0`,
and integrable potentials with integrable Gibbs factor, `entropicDualValue` never exceeds
`entropicTransportCost`. -/
theorem entropicDualValue_le_entropicTransportCost [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ]
    {c : X × Y → ℝ≥0∞} (hc : AEMeasurable c (μ.prod ν)) {ε : ℝ≥0} (hε : ε ≠ 0)
    {φ : X → ℝ} {ψ : Y → ℝ} (hφ : Integrable φ μ) (hψ : Integrable ψ ν)
    (hexp : Integrable (TauCeti.entropicGibbsFactor c ε φ ψ) (μ.prod ν)) :
    (TauCeti.entropicDualValue c ε μ ν φ ψ : EReal) ≤
      (TauCeti.entropicTransportCost c ε μ ν : ℝ≥0∞) :=
  EReal.coe_le_coe_ennreal_of_ofReal_le
    (TauCeti.ofReal_entropicDualValue_le_entropicTransportCost hc hε hφ hψ hexp)

/-- **Weak Fenchel–KL duality in real form under finite product-coupling cost**: whenever the cost
has finite integral against `μ ⊗ ν`, `entropicTransportCost` is finite and `entropicDualValue`
is bounded above by `(entropicTransportCost c ε μ ν).toReal`. -/
theorem entropicDualValue_le_toReal_entropicTransportCost_of_lintegral_ne_top
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : X × Y → ℝ≥0∞} (hc : AEMeasurable c (μ.prod ν))
    (hc_int : ∫⁻ z, c z ∂μ.prod ν ≠ ∞) {ε : ℝ≥0} (hε : ε ≠ 0)
    {φ : X → ℝ} {ψ : Y → ℝ} (hφ : Integrable φ μ) (hψ : Integrable ψ ν)
    (hexp : Integrable (TauCeti.entropicGibbsFactor c ε φ ψ) (μ.prod ν)) :
    TauCeti.entropicTransportCost c ε μ ν ≠ ∞ ∧
      TauCeti.entropicDualValue c ε μ ν φ ψ ≤
        (TauCeti.entropicTransportCost c ε μ ν).toReal :=
  let hfin := TauCeti.entropicTransportCost_ne_top_of_lintegral_ne_top hc_int ε
  ⟨hfin, TauCeti.entropicDualValue_le_toReal_entropicTransportCost hfin hc hε hφ hψ hexp⟩

/-- **Strong Fenchel–KL duality certificate from a Gibbs coupling**: if a coupling `π` of
probability measures `μ` and `ν` has density `entropicGibbsFactor c ε φ ψ` against `μ ⊗ ν`,
with `c` finite `μ ⊗ ν`-almost everywhere and `φ ∈ L¹(μ)`, `ψ ∈ L¹(ν)`, `G ∈ L¹(μ ⊗ ν)`, then
strong duality holds with zero duality gap and equals `kantorovichDualValue μ ν φ ψ`. -/
theorem entropicDualValue_eq_toReal_entropicTransportCost_of_eq_withDensity
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] {π : Measure (X × Y)} (hπ : TauCeti.IsCoupling π μ ν)
    {c : X × Y → ℝ≥0∞} (hc : AEMeasurable c (μ.prod ν))
    (hc_top : ∀ᵐ z ∂μ.prod ν, c z ≠ ∞) {ε : ℝ≥0} (hε : ε ≠ 0)
    {φ : X → ℝ} {ψ : Y → ℝ}
    (hπeq : π = (μ.prod ν).withDensity fun z ↦
      ENNReal.ofReal (TauCeti.entropicGibbsFactor c ε φ ψ z))
    (hφ : Integrable φ μ) (hψ : Integrable ψ ν)
    (hexp : Integrable (TauCeti.entropicGibbsFactor c ε φ ψ) (μ.prod ν)) :
    TauCeti.entropicDualValue c ε μ ν φ ψ =
        (TauCeti.entropicTransportCost c ε μ ν).toReal ∧
      TauCeti.entropicDualValue c ε μ ν φ ψ = TauCeti.kantorovichDualValue μ ν φ ψ := by
  have hdual : TauCeti.entropicDualValue c ε μ ν φ ψ = TauCeti.kantorovichDualValue μ ν φ ψ :=
    hπ.entropicDualValue_eq_of_eq_withDensity hπeq hexp
  have hπc : π = (μ.prod ν).withDensity fun z ↦
      ENNReal.ofReal (Real.exp ((φ z.1 + ψ z.2 - (c z).toReal) / ε)) := by
    refine hπeq.trans (withDensity_congr_ae ?_)
    filter_upwards [hc_top] with z hz
    rw [TauCeti.entropicGibbsFactor_of_ne_top hz]
  have hcost := TauCeti.entropicTransportCost_eq_ofReal_of_eq_withDensity hπ hc hc_top hε hπc hφ hψ
  have hk_nn : 0 ≤ TauCeti.kantorovichDualValue μ ν φ ψ := by
    have hopt := hπ.lintegral_add_mul_klDiv_eq_entropicTransportCost_of_eq_withDensity
      hc hc_top hε hπc hφ hψ
    have hfin : (∫⁻ z, c z ∂π + ε * klDiv π (μ.prod ν)) ≠ ∞ := by
      rw [hopt, hcost]
      exact ENNReal.ofReal_ne_top
    have h1 := (hπ.entropicDualValue_eq_toReal_lintegral_add_mul_klDiv_iff hc hε hφ hψ hexp
      hfin).2 hπeq
    rw [hdual] at h1
    rw [h1]
    exact ENNReal.toReal_nonneg
  refine ⟨?_, hdual⟩
  rw [hdual, hcost, ENNReal.toReal_ofReal hk_nn]

/-- **Variational `sSup` strong duality for bounded measurable costs**: the supremum of
`entropicDualValue` over all integrable potential pairs with integrable Gibbs factor equals
`(entropicTransportCost c ε μ ν).toReal`. -/
theorem sSup_entropicDualValue_eq_toReal_entropicTransportCost
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : X × Y → ℝ≥0∞} {B ε : ℝ≥0} (hc : Measurable c) (hcB : ∀ z, c z ≤ B) (hε : ε ≠ 0) :
    sSup {r : ℝ | ∃ (φ : X → ℝ) (ψ : Y → ℝ), Integrable φ μ ∧ Integrable ψ ν ∧
        Integrable (TauCeti.entropicGibbsFactor c ε φ ψ) (μ.prod ν) ∧
        TauCeti.entropicDualValue c ε μ ν φ ψ = r} =
      (TauCeti.entropicTransportCost c ε μ ν).toReal :=
  (TauCeti.isGreatest_entropicDualValue_integrable hc hcB hε).csSup_eq

/-- **Gauge uniqueness of bounded-cost dual maximizers**: any two integrable potential pairs
attaining the strong-duality supremum differ `μ`- and `ν`-almost everywhere by a constant gauge
shift `(a, -a)`. -/
theorem exists_ae_eq_add_const_entropicDualValue_maximizers
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : X × Y → ℝ≥0∞} {B ε : ℝ≥0} (hc : Measurable c) (hcB : ∀ z, c z ≤ B) (hε : ε ≠ 0)
    {φ φ' : X → ℝ} {ψ ψ' : Y → ℝ}
    (hφ : Integrable φ μ) (hψ : Integrable ψ ν)
    (hexp : Integrable (TauCeti.entropicGibbsFactor c ε φ ψ) (μ.prod ν))
    (h : TauCeti.entropicDualValue c ε μ ν φ ψ =
      (TauCeti.entropicTransportCost c ε μ ν).toReal)
    (hφ' : Integrable φ' μ) (hψ' : Integrable ψ' ν)
    (hexp' : Integrable (TauCeti.entropicGibbsFactor c ε φ' ψ') (μ.prod ν))
    (h' : TauCeti.entropicDualValue c ε μ ν φ' ψ' =
      (TauCeti.entropicTransportCost c ε μ ν).toReal) :
    ∃ a : ℝ, (φ =ᵐ[μ] fun x ↦ φ' x + a) ∧ (ψ =ᵐ[ν] fun y ↦ ψ' y - a) :=
  TauCeti.exists_ae_eq_add_const_of_entropicDualValue_eq_toReal_entropicTransportCost
    hc hcB hε hφ hψ hexp h hφ' hψ' hexp' h'

end DualityAndGauge

/-! ### 2. Regularization Monotonicity, Optimal-Plan Monotonicity, and Zero-Temperature Limit -/

section RegularizationMonotonicity

variable {X Y : Type*}

/-- **Monotonicity of entropic transport cost in the regularization parameter `ε`**. -/
theorem entropicCost_monotone_in_regularization [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) :
    Monotone (fun ε : ℝ≥0 ↦ TauCeti.entropicTransportCost c ε μ ν) :=
  fun _ _ hε ↦ TauCeti.entropicTransportCost_mono le_rfl hε

/-- **Quantitative regularization increment bound**: if `π` attains `entropicTransportCost c ε₁ μ ν`
and `ε₁ ≤ ε₂`, then increasing `ε₁` to `ε₂` increases the regularized cost by at most
`(ε₂ - ε₁) * klDiv π (μ ⊗ ν)`. -/
theorem entropicTransportCost_le_add_sub_mul_klDiv [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
    (hπ : TauCeti.IsCoupling π μ ν) {ε₁ ε₂ : ℝ≥0} (hε : ε₁ ≤ ε₂)
    (hopt : ∫⁻ z, c z ∂π + ε₁ * klDiv π (μ.prod ν) =
      TauCeti.entropicTransportCost c ε₁ μ ν) :
    TauCeti.entropicTransportCost c ε₂ μ ν ≤
      TauCeti.entropicTransportCost c ε₁ μ ν + ((ε₂ - ε₁ : ℝ≥0) : ℝ≥0∞) * klDiv π (μ.prod ν) := by
  refine (TauCeti.entropicTransportCost_le hπ c ε₂).trans_eq ?_
  rw [← hopt, add_assoc, ← add_mul, ← ENNReal.coe_add, add_tsub_cancel_of_le hε]

/-- **Entropy of optimal plans decreases as regularization `ε` increases**: for `0 < ε₁ < ε₂`,
if `π₁` is optimal at `ε₁`, `π₂` is optimal at `ε₂`, and the value at `ε₂` is finite, then
`klDiv π₂ (μ ⊗ ν) ≤ klDiv π₁ (μ ⊗ ν)`. -/
theorem klDiv_antitone_of_entropicOptimal [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {μ : Measure X} {ν : Measure Y} {π₁ π₂ : Measure (X × Y)}
    (hπ₁ : TauCeti.IsCoupling π₁ μ ν) (hπ₂ : TauCeti.IsCoupling π₂ μ ν)
    {ε₁ ε₂ : ℝ≥0} (hε₁ : 0 < ε₁) (hε : ε₁ < ε₂)
    (hopt₁ : ∫⁻ z, c z ∂π₁ + ε₁ * klDiv π₁ (μ.prod ν) =
      TauCeti.entropicTransportCost c ε₁ μ ν)
    (hopt₂ : ∫⁻ z, c z ∂π₂ + ε₂ * klDiv π₂ (μ.prod ν) =
      TauCeti.entropicTransportCost c ε₂ μ ν)
    (hfin₂ : TauCeti.entropicTransportCost c ε₂ μ ν ≠ ∞) :
    klDiv π₂ (μ.prod ν) ≤ klDiv π₁ (μ.prod ν) := by
  have hfin₁ : TauCeti.entropicTransportCost c ε₁ μ ν ≠ ∞ :=
    ne_top_of_le_ne_top hfin₂ (entropicCost_monotone_in_regularization c μ ν hε.le)
  have hsum₁ : (∫⁻ z, c z ∂π₁ + ε₁ * klDiv π₁ (μ.prod ν)) ≠ ∞ := hopt₁ ▸ hfin₁
  have hsum₂ : (∫⁻ z, c z ∂π₂ + ε₂ * klDiv π₂ (μ.prod ν)) ≠ ∞ := hopt₂ ▸ hfin₂
  obtain ⟨hc₁, hεH₁⟩ := ENNReal.add_ne_top.1 hsum₁
  obtain ⟨hc₂, hεH₂⟩ := ENNReal.add_ne_top.1 hsum₂
  have hH₁ : klDiv π₁ (μ.prod ν) ≠ ∞ := fun h ↦
    hεH₁ (by rw [h, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hε₁.ne')])
  have hH₂ : klDiv π₂ (μ.prod ν) ≠ ∞ := fun h ↦
    hεH₂ (by rw [h, ENNReal.mul_top (ENNReal.coe_ne_zero.2 (hε₁.trans hε).ne')])
  have hle₁ : ∫⁻ z, c z ∂π₁ + ε₁ * klDiv π₁ (μ.prod ν) ≤
      ∫⁻ z, c z ∂π₂ + ε₁ * klDiv π₂ (μ.prod ν) := by
    rw [hopt₁]; exact TauCeti.entropicTransportCost_le hπ₂ c ε₁
  have hle₂ : ∫⁻ z, c z ∂π₂ + ε₂ * klDiv π₂ (μ.prod ν) ≤
      ∫⁻ z, c z ∂π₁ + ε₂ * klDiv π₁ (μ.prod ν) := by
    rw [hopt₂]; exact TauCeti.entropicTransportCost_le hπ₁ c ε₂
  have hle₁_r := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨hc₂, ENNReal.mul_ne_top ENNReal.coe_ne_top hH₂⟩) hle₁
  have hle₂_r := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨hc₁, ENNReal.mul_ne_top ENNReal.coe_ne_top hH₁⟩) hle₂
  rw [ENNReal.toReal_add hc₁ hεH₁, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_add hc₂ (ENNReal.mul_ne_top ENNReal.coe_ne_top hH₂),
    ENNReal.toReal_mul, ENNReal.coe_toReal] at hle₁_r
  rw [ENNReal.toReal_add hc₂ hεH₂, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_add hc₁ (ENNReal.mul_ne_top ENNReal.coe_ne_top hH₁),
    ENNReal.toReal_mul, ENNReal.coe_toReal] at hle₂_r
  have hdiff : 0 < (ε₂ : ℝ) - (ε₁ : ℝ) := sub_pos.2 (NNReal.coe_lt_coe.2 hε)
  have hmul : ((ε₂ : ℝ) - (ε₁ : ℝ)) *
      ((klDiv π₂ (μ.prod ν)).toReal - (klDiv π₁ (μ.prod ν)).toReal) ≤ 0 := by nlinarith
  have hreal : (klDiv π₂ (μ.prod ν)).toReal ≤ (klDiv π₁ (μ.prod ν)).toReal :=
    sub_nonpos.1 (nonpos_of_mul_nonpos_right hmul hdiff)
  exact (ENNReal.toReal_le_toReal hH₂ hH₁).1 hreal

/-- **Unregularized transport cost of optimal plans increases with `ε`**: under the hypotheses
of `klDiv_antitone_of_entropicOptimal`, `∫⁻ z, c z ∂π₁ ≤ ∫⁻ z, c z ∂π₂`. -/
theorem lintegral_monotone_of_entropicOptimal [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {μ : Measure X} {ν : Measure Y} {π₁ π₂ : Measure (X × Y)}
    (hπ₁ : TauCeti.IsCoupling π₁ μ ν) (hπ₂ : TauCeti.IsCoupling π₂ μ ν)
    {ε₁ ε₂ : ℝ≥0} (hε₁ : 0 < ε₁) (hε : ε₁ < ε₂)
    (hopt₁ : ∫⁻ z, c z ∂π₁ + ε₁ * klDiv π₁ (μ.prod ν) =
      TauCeti.entropicTransportCost c ε₁ μ ν)
    (hopt₂ : ∫⁻ z, c z ∂π₂ + ε₂ * klDiv π₂ (μ.prod ν) =
      TauCeti.entropicTransportCost c ε₂ μ ν)
    (hfin₂ : TauCeti.entropicTransportCost c ε₂ μ ν ≠ ∞) :
    ∫⁻ z, c z ∂π₁ ≤ ∫⁻ z, c z ∂π₂ := by
  have hfin₁ : TauCeti.entropicTransportCost c ε₁ μ ν ≠ ∞ :=
    ne_top_of_le_ne_top hfin₂ (entropicCost_monotone_in_regularization c μ ν hε.le)
  obtain ⟨hc₁, hεH₁⟩ := ENNReal.add_ne_top.1 (hopt₁ ▸ hfin₁)
  obtain ⟨hc₂, hεH₂⟩ := ENNReal.add_ne_top.1 (hopt₂ ▸ hfin₂)
  have hH₁ : klDiv π₁ (μ.prod ν) ≠ ∞ := fun h ↦
    hεH₁ (by rw [h, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hε₁.ne')])
  have hH₂ : klDiv π₂ (μ.prod ν) ≠ ∞ := fun h ↦
    hεH₂ (by rw [h, ENNReal.mul_top (ENNReal.coe_ne_zero.2 (hε₁.trans hε).ne')])
  have hle₁ : ∫⁻ z, c z ∂π₁ + ε₁ * klDiv π₁ (μ.prod ν) ≤
      ∫⁻ z, c z ∂π₂ + ε₁ * klDiv π₂ (μ.prod ν) := by
    rw [hopt₁]; exact TauCeti.entropicTransportCost_le hπ₂ c ε₁
  have hKL := klDiv_antitone_of_entropicOptimal hπ₁ hπ₂ hε₁ hε hopt₁ hopt₂ hfin₂
  have hKL_r : (klDiv π₂ (μ.prod ν)).toReal ≤ (klDiv π₁ (μ.prod ν)).toReal :=
    ENNReal.toReal_mono hH₁ hKL
  have hle₁_r := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨hc₂, ENNReal.mul_ne_top ENNReal.coe_ne_top hH₂⟩) hle₁
  rw [ENNReal.toReal_add hc₁ hεH₁, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_add hc₂ (ENNReal.mul_ne_top ENNReal.coe_ne_top hH₂),
    ENNReal.toReal_mul, ENNReal.coe_toReal] at hle₁_r
  have hreal : (∫⁻ z, c z ∂π₁).toReal ≤ (∫⁻ z, c z ∂π₂).toReal := by
    nlinarith [NNReal.coe_nonneg ε₁]
  exact (ENNReal.toReal_le_toReal hc₁ hc₂).1 hreal

/-- Monotonicity of `TauCeti.entropicGibbsKernel` in the positive temperature parameter
`0 < ε₁ ≤ ε₂`. -/
theorem entropicGibbsKernel_monotone_in_regularization (c : X × Y → ℝ≥0∞)
    {ε₁ ε₂ : ℝ≥0} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) (x : X) (y : Y) :
    TauCeti.entropicGibbsKernel c ε₁ x y ≤ TauCeti.entropicGibbsKernel c ε₂ x y := by
  by_cases hz : c (x, y) = ∞
  · simp [hz]
  · rw [TauCeti.entropicGibbsKernel_of_ne_top hz, TauCeti.entropicGibbsKernel_of_ne_top hz,
      Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left ENNReal.toReal_nonneg
      (NNReal.coe_pos.2 hε₁) (NNReal.coe_le_coe.2 hε)

/-- **Zero-temperature convergence on compact pseudometric spaces**: for a continuous nonnegative
real cost on compact pseudometric spaces, `entropicTransportCost` converges to `transportCost`
as `ε → 0⁺`. -/
theorem entropicTransportCost_tendsto_zeroTemperature_of_continuous
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [CompactSpace Y]
    {c : X × Y → ℝ≥0} (hc : Continuous c) (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) :
    Tendsto (fun ε : ℝ≥0 ↦ TauCeti.entropicTransportCost (fun z ↦ (c z : ℝ≥0∞)) ε μ ν)
      (𝓝[>] 0) (𝓝 (TauCeti.transportCost (fun z ↦ (c z : ℝ≥0∞)) μ ν)) :=
  TauCeti.tendsto_entropicTransportCost_transportCost_of_continuous hc μ ν

end RegularizationMonotonicity

/-! ### 3. Schrödinger Data Processing and Pushforward / Isometry Invariance -/

section DataProcessingAndPushforward

variable {X Y X' Y' : Type*}

/-- **Data-processing inequality for the static Schrödinger problem**: pushing forward both
marginals and the reference measure along measurable maps `f` and `g` never increases
`TauCeti.schroedingerValue`. -/
theorem schroedingerValue_dataProcessing_le [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y'] {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] (R : Measure (X × Y)) [IsFiniteMeasure R]
    {f : X → X'} (hf : Measurable f) {g : Y → Y'} (hg : Measurable g) :
    TauCeti.schroedingerValue (R.map (Prod.map f g)) (μ.map f) (ν.map g) ≤
      TauCeti.schroedingerValue R μ ν := by
  refine TauCeti.le_schroedingerValue fun π hπ ↦ ?_
  have : IsFiniteMeasure π := hπ.isFiniteMeasure
  exact (TauCeti.schroedingerValue_le_klDiv (hπ.map hf hg) (R.map (Prod.map f g))).trans
    (klDiv_map_le π R (hf.prodMap hg))

/-- **Exact invariance of `TauCeti.schroedingerValue` under measurable equivalences**. -/
theorem schroedingerValue_map_measurableEquiv [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y'] {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] (R : Measure (X × Y)) [IsFiniteMeasure R]
    (e₁ : X ≃ᵐ X') (e₂ : Y ≃ᵐ Y') :
    TauCeti.schroedingerValue (R.map (Prod.map e₁ e₂)) (μ.map e₁) (ν.map e₂) =
      TauCeti.schroedingerValue R μ ν := by
  have : IsFiniteMeasure (μ.map e₁) := Measure.isFiniteMeasure_map μ e₁
  have : IsFiniteMeasure (R.map (Prod.map e₁ e₂)) :=
    Measure.isFiniteMeasure_map R (Prod.map e₁ e₂)
  refine le_antisymm
    (schroedingerValue_dataProcessing_le R e₁.measurable e₂.measurable) ?_
  have hle := schroedingerValue_dataProcessing_le
    (R.map (Prod.map e₁ e₂)) e₁.symm.measurable e₂.symm.measurable
    (μ := μ.map e₁) (ν := ν.map e₂)
  have hcomp : Prod.map (e₁.symm : X' → X) (e₂.symm : Y' → Y) ∘ Prod.map e₁ e₂ = id := by
    ext x <;> simp
  have hR : (R.map (Prod.map e₁ e₂)).map (Prod.map e₁.symm e₂.symm) = R := by
    rw [Measure.map_map (e₁.symm.measurable.prodMap e₂.symm.measurable)
      (e₁.measurable.prodMap e₂.measurable), hcomp, Measure.map_id]
  have hμ : (μ.map e₁).map e₁.symm = μ := by
    rw [Measure.map_map e₁.symm.measurable e₁.measurable, e₁.symm_comp_self, Measure.map_id]
  have hν : (ν.map e₂).map e₂.symm = ν := by
    rw [Measure.map_map e₂.symm.measurable e₂.measurable, e₂.symm_comp_self, Measure.map_id]
  rwa [hR, hμ, hν] at hle

/-- **Pullback invariance of `TauCeti.entropicTransportCost` under measurable equivalences**
for every temperature `ε : ℝ≥0` (including `ε = 0`). -/
theorem entropicTransportCost_map_measurableEquiv [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y'] {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (c : X' × Y' → ℝ≥0∞) (ε : ℝ≥0)
    (e₁ : X ≃ᵐ X') (e₂ : Y ≃ᵐ Y') :
    TauCeti.entropicTransportCost c ε (μ.map e₁) (ν.map e₂) =
      TauCeti.entropicTransportCost (fun p ↦ c (e₁ p.1, e₂ p.2)) ε μ ν := by
  have : IsFiniteMeasure (μ.map e₁) := Measure.isFiniteMeasure_map μ e₁
  have : IsFiniteMeasure (ν.map e₂) := Measure.isFiniteMeasure_map ν e₂
  refine le_antisymm (entropicTransportCost_map_le (ε := ε) e₁.measurable e₂.measurable) ?_
  have hle := entropicTransportCost_map_le (μ := μ.map e₁) (ν := ν.map e₂)
    (c := fun p : X × Y ↦ c (e₁ p.1, e₂ p.2)) (ε := ε) e₁.symm.measurable e₂.symm.measurable
  have hμ : (μ.map e₁).map e₁.symm = μ := by
    rw [Measure.map_map e₁.symm.measurable e₁.measurable, e₁.symm_comp_self, Measure.map_id]
  have hν : (ν.map e₂).map e₂.symm = ν := by
    rw [Measure.map_map e₂.symm.measurable e₂.measurable, e₂.symm_comp_self, Measure.map_id]
  have hc : (fun p : X' × Y' ↦ c (e₁ (e₁.symm p.1), e₂ (e₂.symm p.2))) = c := by
    ext ⟨x', y'⟩; simp
  rwa [hμ, hν, hc] at hle

/-- **Isometry invariance of `edist ^ p` entropic transport cost at `ε ≠ 0`**. -/
theorem entropicTransportCost_pushforward_isometry_eq
    [MeasurableSpace X] [PseudoEMetricSpace X]
    [MeasurableSpace Y] [PseudoEMetricSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p : ℝ} {ε : ℝ≥0} (hε : ε ≠ 0) {T : X → Y} (hT_meas : Measurable T) (hT_iso : Isometry T) :
    TauCeti.entropicTransportCost (fun z : Y × Y ↦ edist z.1 z.2 ^ p) ε (μ.map T) (ν.map T) =
      TauCeti.entropicTransportCost (fun z : X × X ↦ edist z.1 z.2 ^ p) ε μ ν := by
  have hc : Measurable (fun z : Y × Y ↦ edist z.1 z.2 ^ p) :=
    (measurable_edist (α := Y)).pow_const p
  rw [entropicTransportCost_map_eq hc hε hT_meas hT_meas]
  simp_rw [hT_iso.edist_eq]

/-- **Isometry invariance of the `edist ^ p` Sinkhorn divergence at positive temperature**
`ε ≠ 0`. -/
theorem sinkhornDivergence_pushforward_isometryInv
    [MeasurableSpace X] [PseudoEMetricSpace X]
    [MeasurableSpace Y] [PseudoEMetricSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p : ℝ} {ε : ℝ≥0} (hε : ε ≠ 0) {T : X → Y} (hT_meas : Measurable T) (hT_iso : Isometry T) :
    TauCeti.sinkhornDivergence (fun z : Y × Y ↦ edist z.1 z.2 ^ p) ε (μ.map T) (ν.map T) =
      TauCeti.sinkhornDivergence (fun z : X × X ↦ edist z.1 z.2 ^ p) ε μ ν := by
  have hc : Measurable (fun z : Y × Y ↦ edist z.1 z.2 ^ p) :=
    (measurable_edist (α := Y)).pow_const p
  rw [sinkhornDivergence_map_eq hc hε hT_meas]
  simp_rw [hT_iso.edist_eq]

/-- **Isometry invariance of the quadratic metric Sinkhorn divergence at `ε ≠ 0`**. -/
theorem sinkhornDivergence_dist_sq_pushforward_isometryInv
    [MeasurableSpace X] [PseudoMetricSpace X]
    [MeasurableSpace Y] [PseudoMetricSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {ε : ℝ≥0} (hε : ε ≠ 0) {T : X → Y} (hT_meas : Measurable T) (hT_iso : Isometry T) :
    TauCeti.sinkhornDivergence (fun z : Y × Y ↦ ENNReal.ofReal (dist z.1 z.2 ^ 2)) ε
        (μ.map T) (ν.map T) =
      TauCeti.sinkhornDivergence (fun z : X × X ↦ ENNReal.ofReal (dist z.1 z.2 ^ 2)) ε μ ν := by
  have hc : Measurable (fun z : Y × Y ↦ ENNReal.ofReal (dist z.1 z.2 ^ 2)) := by fun_prop
  rw [sinkhornDivergence_map_eq hc hε hT_meas]
  simp_rw [hT_iso.dist_eq]

/-- **Isometric equivalence invariance of `TauCeti.sinkhornDivergence`** for all `ε : ℝ≥0`
(including `ε = 0`) on Borel spaces. -/
theorem sinkhornDivergence_map_isometryEquiv
    [MeasurableSpace X] [PseudoEMetricSpace X] [BorelSpace X]
    [MeasurableSpace Y] [PseudoEMetricSpace Y] [BorelSpace Y]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (p : ℝ) (ε : ℝ≥0) (e : X ≃ᵢ Y) :
    TauCeti.sinkhornDivergence (fun z : Y × Y ↦ edist z.1 z.2 ^ p) ε (μ.map e) (ν.map e) =
      TauCeti.sinkhornDivergence (fun z : X × X ↦ edist z.1 z.2 ^ p) ε μ ν := by
  let em : X ≃ᵐ Y := e.toHomeomorph.toMeasurableEquiv
  change TauCeti.sinkhornDivergence (fun z : Y × Y ↦ edist z.1 z.2 ^ p) ε
      (μ.map em) (ν.map em) = _
  simp only [TauCeti.sinkhornDivergence_def, entropicTransportCost_map_measurableEquiv]
  have heq : (fun z : X × X ↦ edist (em z.1) (em z.2) ^ p) =
      fun z : X × X ↦ edist z.1 z.2 ^ p := by
    ext ⟨x₁, x₂⟩
    simp [em, e.edist_eq]
  simp only [heq]

end DataProcessingAndPushforward

/-! ### 4. Discrete Gibbs–Sinkhorn Contraction and Fenchel–KL Dual Convergence -/

section GibbsSinkhornBridge

variable {ι κ : Type*}

/-- The finite Gibbs kernel matrix associated with a real cost matrix `C` at temperature `ε`,
defined via `TauCeti.entropicGibbsKernel` on `ENNReal.ofReal (C i j)` for `ε > 0` and by its
`ε → 0⁺` limit `1_{C i j ≤ 0}` at `ε = 0`. -/
@[expose] def gibbsKernelMatrix (C : Matrix ι κ ℝ) (ε : ℝ≥0) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦
    ({t : ℝ≥0 | t ≠ 0}.indicator (fun t ↦
      TauCeti.entropicGibbsKernel (fun q : ι × κ ↦ ENNReal.ofReal (C q.1 q.2)) t i j) ε) +
    ({t : ℝ≥0 | t = 0}.indicator
      (fun _ ↦ ({p : ι × κ | C p.1 p.2 ≤ 0}.indicator (fun _ ↦ (1 : ℝ)) (i, j))) ε)

/-- Definitional unfolding of `gibbsKernelMatrix`. -/
theorem gibbsKernelMatrix_def (C : Matrix ι κ ℝ) (ε : ℝ≥0) :
    gibbsKernelMatrix C ε =
      Matrix.of fun i j ↦
        ({t : ℝ≥0 | t ≠ 0}.indicator (fun t ↦
          TauCeti.entropicGibbsKernel (fun q : ι × κ ↦ ENNReal.ofReal (C q.1 q.2)) t i j) ε) +
        ({t : ℝ≥0 | t = 0}.indicator
          (fun _ ↦ ({p : ι × κ | C p.1 p.2 ≤ 0}.indicator (fun _ ↦ (1 : ℝ)) (i, j))) ε) := rfl

/-- Entrywise formula for `gibbsKernelMatrix` on nonnegative costs at positive temperature
`ε > 0`. -/
@[simp, grind =]
theorem gibbsKernelMatrix_apply {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j) {ε : ℝ≥0}
    (hε : 0 < ε) (i : ι) (j : κ) :
    gibbsKernelMatrix C ε i j = Real.exp (-C i j / ε) := by
  rw [gibbsKernelMatrix_def, Matrix.of_apply,
    Set.indicator_of_mem (hε.ne' : ε ∈ {t : ℝ≥0 | t ≠ 0}),
    Set.indicator_of_notMem (hε.ne' : ε ∉ {t : ℝ≥0 | t = 0}), add_zero,
    TauCeti.entropicGibbsKernel_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (hC i j)]

/-- Every entry of `gibbsKernelMatrix` is strictly positive at positive temperature `ε > 0`. -/
theorem gibbsKernelMatrix_pos (C : Matrix ι κ ℝ) {ε : ℝ≥0} (hε : 0 < ε) (i : ι) (j : κ) :
    0 < gibbsKernelMatrix C ε i j := by
  rw [gibbsKernelMatrix_def, Matrix.of_apply,
    Set.indicator_of_mem (hε.ne' : ε ∈ {t : ℝ≥0 | t ≠ 0}),
    Set.indicator_of_notMem (hε.ne' : ε ∉ {t : ℝ≥0 | t = 0}), add_zero,
    TauCeti.entropicGibbsKernel_of_ne_top ENNReal.ofReal_ne_top]
  exact Real.exp_pos _

/-- **Hilbert projective diameter bound for the Gibbs kernel**: when `0 ≤ m ≤ C i j ≤ M` and
`ε > 0`, the projective diameter satisfies `Δ(K_ε) ≤ 2 * (M - m) / ε`. -/
theorem gibbsKernelMatrix_projectiveDiameter_le
    {C : Matrix ι κ ℝ} {m M : ℝ} (hm0 : 0 ≤ m) (hmM : m ≤ M) (hmC : ∀ i j, m ≤ C i j)
    (hCM : ∀ i j, C i j ≤ M) {ε : ℝ≥0} (hε : 0 < ε) :
    (gibbsKernelMatrix C ε).projectiveDiameter ≤ 2 * (M - m) / (ε : ℝ) := by
  have hC0 : ∀ i j, 0 ≤ C i j := fun i j ↦ hm0.trans (hmC i j)
  have hεpos : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
  refine Matrix.projectiveDiameter_le (fun i i' j j' ↦ ?_)
    (div_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 hmM)) hεpos.le)
  rw [gibbsKernelMatrix_apply hC0 hε, gibbsKernelMatrix_apply hC0 hε,
    gibbsKernelMatrix_apply hC0 hε, gibbsKernelMatrix_apply hC0 hε,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub, Real.log_exp]
  have h1 : C i j' - C i j ≤ M - m := sub_le_sub (hCM i j') (hmC i j)
  have h2 : C i' j - C i' j' ≤ M - m := sub_le_sub (hCM i' j) (hmC i' j')
  have hnum : (-C i j / (ε : ℝ) + -C i' j' / (ε : ℝ)) -
      (-C i j' / (ε : ℝ) + -C i' j / (ε : ℝ)) =
      ((C i j' - C i j) + (C i' j - C i' j')) / (ε : ℝ) := by ring
  rw [hnum]
  exact div_le_div_of_nonneg_right (by linarith) hεpos.le

/-- **Exponential contraction of Sinkhorn potentials for the Gibbs kernel**: for `0 ≤ m ≤ C i j ≤ M`
and `ε > 0`, the Birkhoff contraction factor satisfies
`tanh (Δ(K_ε) / 4) ≤ tanh ((M - m) / (2 * ε)) < 1`, and the Sinkhorn row iterates converge
geometrically to any exact positive Sinkhorn scaling `u` in Hilbert's projective metric. -/
theorem gibbsKernelMatrix_sinkhorn_contraction [Fintype ι] [Fintype κ]
    {C : Matrix ι κ ℝ} {m M : ℝ} (hm0 : 0 ≤ m) (hmM : m ≤ M) (hmC : ∀ i j, m ≤ C i j)
    (hCM : ∀ i j, C i j ≤ M) {ε : ℝ≥0} (hε : 0 < ε)
    {P : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ} {a : ι → ℝ} {b : κ → ℝ}
    (hP : Matrix.IsDiagonalScaling P (gibbsKernelMatrix C ε) u v)
    (hPm : Matrix.HasMarginals P a b) (ha : ∀ i, 0 < a i) (hv : ∀ j, 0 < v j)
    {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) (n : ℕ) :
    Real.tanh ((gibbsKernelMatrix C ε).projectiveDiameter / 4) ≤
        Real.tanh ((M - m) / (2 * (ε : ℝ))) ∧
      Real.tanh ((M - m) / (2 * (ε : ℝ))) < 1 ∧
      TauCeti.hilbertProjectiveDist
          (((gibbsKernelMatrix C ε).sinkhornStep a b)^[n + 1] u₀) u ≤
        Real.tanh ((M - m) / (2 * (ε : ℝ))) ^ (2 * n + 1) * (2 * (M - m) / (ε : ℝ)) := by
  have hΔ := gibbsKernelMatrix_projectiveDiameter_le hm0 hmM hmC hCM hε
  have hΔ4 : (gibbsKernelMatrix C ε).projectiveDiameter / 4 ≤ (M - m) / (2 * (ε : ℝ)) := by
    calc (gibbsKernelMatrix C ε).projectiveDiameter / 4
        ≤ (2 * (M - m) / (ε : ℝ)) / 4 := div_le_div_of_nonneg_right hΔ (by norm_num)
      _ = (M - m) / (2 * (ε : ℝ)) := by ring
  have htanh_mono : Real.tanh ((gibbsKernelMatrix C ε).projectiveDiameter / 4) ≤
      Real.tanh ((M - m) / (2 * (ε : ℝ))) := Real.tanh_strictMono.monotone hΔ4
  have htanh_lt : Real.tanh ((M - m) / (2 * (ε : ℝ))) < 1 := Real.tanh_lt_one _
  have hrate := hP.hilbertProjectiveDist_sinkhornStep_iterate_succ_le_mul_projectiveDiameter
    hPm (gibbsKernelMatrix_pos C hε) ha hv hu₀ n
  have hq0 : 0 ≤ Real.tanh ((gibbsKernelMatrix C ε).projectiveDiameter / 4) :=
    (gibbsKernelMatrix C ε).tanh_projectiveDiameter_div_four_nonneg
  have hbd : Real.tanh ((gibbsKernelMatrix C ε).projectiveDiameter / 4) ^ (2 * n + 1) *
      (gibbsKernelMatrix C ε).projectiveDiameter ≤
      Real.tanh ((M - m) / (2 * (ε : ℝ))) ^ (2 * n + 1) * (2 * (M - m) / (ε : ℝ)) :=
    mul_le_mul (pow_le_pow_left₀ hq0 htanh_mono _) hΔ
      ((gibbsKernelMatrix C ε).projectiveDiameter_nonneg)
      (pow_nonneg (hq0.trans htanh_mono) _)
  exact ⟨htanh_mono, htanh_lt, hrate.trans hbd⟩

/-- **Exponential decay of the Sinkhorn Fenchel–KL duality gap for the Gibbs kernel**:
`relEntropy P K_ε - K_ε.relEntropyDual a b (log u_{n+1}) (log v_n)` vanishes geometrically with
rate `tanh ((M - m) / (2 * ε)) ^ (2 * n)`. -/
theorem gibbsKernelMatrix_sinkhorn_dualityGap_le [Fintype ι] [Fintype κ]
    {C : Matrix ι κ ℝ} {m M : ℝ} (hm0 : 0 ≤ m) (hmM : m ≤ M) (hmC : ∀ i j, m ≤ C i j)
    (hCM : ∀ i j, C i j ≤ M) {ε : ℝ≥0} (hε : 0 < ε)
    {P : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ} {a : ι → ℝ} {b : κ → ℝ}
    (hP : Matrix.IsDiagonalScaling P (gibbsKernelMatrix C ε) u v)
    (hPm : Matrix.HasMarginals P a b) (ha : ∀ i, 0 < a i) (hv : ∀ j, 0 < v j)
    {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) (n : ℕ) :
    let K := gibbsKernelMatrix C ε
    Matrix.relEntropy P K - K.relEntropyDual a b
        (fun i ↦ Real.log (K.sinkhornStep a b ((K.sinkhornStep a b)^[n] u₀) i))
        (fun j ↦ Real.log ((Matrix.transpose K).sinkhornUpdate b ((K.sinkhornStep a b)^[n] u₀) j)) ≤
      (∑ i, a i) *
        (Real.tanh ((M - m) / (2 * (ε : ℝ))) ^ (2 * n) * (2 * (M - m) / (ε : ℝ))) := by
  intro K
  have hΔ := gibbsKernelMatrix_projectiveDiameter_le hm0 hmM hmC hCM hε
  have hΔ4 : K.projectiveDiameter / 4 ≤ (M - m) / (2 * (ε : ℝ)) := by
    calc K.projectiveDiameter / 4 ≤ (2 * (M - m) / (ε : ℝ)) / 4 :=
          div_le_div_of_nonneg_right hΔ (by norm_num)
      _ = (M - m) / (2 * (ε : ℝ)) := by ring
  have htanh_mono : Real.tanh (K.projectiveDiameter / 4) ≤ Real.tanh ((M - m) / (2 * (ε : ℝ))) :=
    Real.tanh_strictMono.monotone hΔ4
  have hq0 : 0 ≤ Real.tanh (K.projectiveDiameter / 4) := K.tanh_projectiveDiameter_div_four_nonneg
  have ha0 : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ ↦ (ha i).le
  have hgap := hP.relEntropy_sub_relEntropyDual_iterate_le hPm (gibbsKernelMatrix_pos C hε)
    ha hv hu₀ n
  refine hgap.trans (mul_le_mul_of_nonneg_left ?_ ha0)
  exact mul_le_mul (pow_le_pow_left₀ hq0 htanh_mono _) hΔ K.projectiveDiameter_nonneg
    (pow_nonneg (hq0.trans htanh_mono) _)

private lemma finset_sum_measure_apply {α β : Type*} [MeasurableSpace α]
    (s : Finset β) (μ : β → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

private lemma isFiniteMeasure_finset_sum {α β : Type*} [MeasurableSpace α]
    (s : Finset β) (μ : β → Measure α) (hμ : ∀ i ∈ s, IsFiniteMeasure (μ i)) :
    IsFiniteMeasure (∑ i ∈ s, μ i) := by
  classical
  refine ⟨?_⟩
  rw [finset_sum_measure_apply]
  exact ENNReal.sum_lt_top.2 fun i hi ↦ (hμ i hi).measure_univ_lt_top

private lemma integrable_finset_sum_measure {α β : Type*} [MeasurableSpace α]
    (s : Finset β) (μ : β → Measure α) (f : α → ℝ)
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add_measure
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_measure {α β : Type*} [MeasurableSpace α]
    (s : Finset β) (μ : β → Measure α) (f : α → ℝ)
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      integral_add_measure (hf i (Finset.mem_insert_self i s))
        (integrable_finset_sum_measure s μ f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Finite atomic measure with nonnegative weights `a : ι → ℝ` on a finite type `ι`. -/
@[expose] def discreteWeightedMeasure [Fintype ι] [MeasurableSpace ι] (a : ι → ℝ) :
    Measure ι :=
  ∑ i : ι, ENNReal.ofReal (a i) • Measure.dirac i

/-- Definitional unfolding of `discreteWeightedMeasure`. -/
theorem discreteWeightedMeasure_def [Fintype ι] [MeasurableSpace ι] (a : ι → ℝ) :
    discreteWeightedMeasure a = ∑ i : ι, ENNReal.ofReal (a i) • Measure.dirac i := rfl

/-- Total mass of `discreteWeightedMeasure a` for nonnegative weights. -/
@[simp, grind =]
theorem discreteWeightedMeasure_univ [Fintype ι] [MeasurableSpace ι] {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    discreteWeightedMeasure a Set.univ = ENNReal.ofReal (∑ i, a i) := by
  classical
  rw [discreteWeightedMeasure_def, finset_sum_measure_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one,
    ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ ha i)]

/-- `discreteWeightedMeasure a` is always a finite measure. -/
instance instIsFiniteMeasureDiscreteWeightedMeasure [Fintype ι] [MeasurableSpace ι]
    (a : ι → ℝ) : IsFiniteMeasure (discreteWeightedMeasure a) := by
  rw [discreteWeightedMeasure_def]
  exact isFiniteMeasure_finset_sum Finset.univ _ fun _ _ ↦ ⟨by simp⟩

/-- When `a` is a probability vector (`∀ i, 0 ≤ a i` and `∑ i, a i = 1`),
`discreteWeightedMeasure a` is a probability measure. -/
theorem isProbabilityMeasure_discreteWeightedMeasure [Fintype ι] [MeasurableSpace ι]
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1) :
    IsProbabilityMeasure (discreteWeightedMeasure a) :=
  ⟨by rw [discreteWeightedMeasure_univ ha, hsum, ENNReal.ofReal_one]⟩

/-- Bochner integral against `discreteWeightedMeasure a` equals `∑ i, a i * f i`. -/
theorem integral_discreteWeightedMeasure [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (f : ι → ℝ) :
    ∫ i, f i ∂discreteWeightedMeasure a = ∑ i, a i * f i := by
  rw [discreteWeightedMeasure_def, integral_finset_sum_measure Finset.univ _ f (fun i _ ↦
    Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, integral_dirac f i, ENNReal.toReal_ofReal (ha i), smul_eq_mul]

/-- **Bridge between `Matrix.relEntropyDual` and `TauCeti.entropicDualValue`**: for nonnegative
weights `a, b` and nonnegative cost matrix `C` at temperature `ε > 0`, evaluating
`TauCeti.entropicDualValue` on the scaled potentials `(ε * f, ε * g)` equals `ε` times the
Fenchel–KL matrix dual `relEntropyDual` (plus the marginal mass term when `∑ j, b j ≠ 1`). -/
theorem relEntropyDual_eq_entropicDualValue_discreteWeightedMeasure
    [Fintype ι] [Fintype κ] [MeasurableSpace ι] [MeasurableSpace κ]
    [MeasurableSingletonClass ι] [MeasurableSingletonClass κ]
    {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j) {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) {ε : ℝ≥0} (hε : ε ≠ 0)
    (f : ι → ℝ) (g : κ → ℝ) :
    let c : ι × κ → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (C q.1 q.2)
    let K_ab : Matrix ι κ ℝ := Matrix.of fun i j ↦ a i * b j * Real.exp (-C i j / (ε : ℝ))
    TauCeti.entropicDualValue c ε (discreteWeightedMeasure a) (discreteWeightedMeasure b)
        (fun i ↦ (ε : ℝ) * f i) (fun j ↦ (ε : ℝ) * g j) =
      (ε : ℝ) * (K_ab.relEntropyDual a b f g + (∑ i, a i) * ((∑ j, b j) - 1)) := by
  intro c K_ab
  set μ := discreteWeightedMeasure a
  set ν := discreteWeightedMeasure b
  have hε0 : (ε : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hε
  have hK_val : TauCeti.kantorovichDualValue μ ν (fun i ↦ (ε : ℝ) * f i) (fun j ↦ (ε : ℝ) * g j) =
      (ε : ℝ) * (∑ i, a i * f i + ∑ j, b j * g j) := by
    rw [TauCeti.kantorovichDualValue_def, integral_discreteWeightedMeasure ha,
      integral_discreteWeightedMeasure hb, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hG_int : Integrable (fun z : ι × κ ↦
      TauCeti.entropicGibbsFactor c ε (fun i ↦ (ε : ℝ) * f i) (fun j ↦ (ε : ℝ) * g j) z - 1)
      (μ.prod ν) := by
    have hb_meas : Measurable fun z : ι × κ ↦
        TauCeti.entropicGibbsFactor c ε (fun i ↦ (ε : ℝ) * f i) (fun j ↦ (ε : ℝ) * g j) z - 1 :=
      measurable_of_finite _
    obtain ⟨B, hB⟩ := Finite.exists_le (fun z : ι × κ ↦
      ‖TauCeti.entropicGibbsFactor c ε (fun i ↦ (ε : ℝ) * f i) (fun j ↦ (ε : ℝ) * g j) z - 1‖)
    exact Integrable.of_bound hb_meas.aestronglyMeasurable B (ae_of_all _ hB)
  have hprod_int : ∫ z, (TauCeti.entropicGibbsFactor c ε
      (fun i ↦ (ε : ℝ) * f i) (fun j ↦ (ε : ℝ) * g j) z - 1) ∂μ.prod ν =
      (∑ i, ∑ j, Real.exp (f i) * K_ab i j * Real.exp (g j)) - (∑ i, a i) * (∑ j, b j) := by
    rw [integral_prod _ hG_int]
    have hinner : ∀ i : ι, ∫ j : κ, (TauCeti.entropicGibbsFactor c ε
        (fun i ↦ (ε : ℝ) * f i) (fun j ↦ (ε : ℝ) * g j) (i, j) - 1) ∂ν =
        ∑ j, b j * (Real.exp (f i) * Real.exp (-C i j / (ε : ℝ)) * Real.exp (g j) - 1) := by
      intro i
      rw [integral_discreteWeightedMeasure hb]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [TauCeti.entropicGibbsFactor_of_ne_top (c := c) ENNReal.ofReal_ne_top]
      dsimp only [c]
      rw [ENNReal.toReal_ofReal (hC i j)]
      have hexp : ((ε : ℝ) * f i + (ε : ℝ) * g j - C i j) / (ε : ℝ) =
          f i + (-C i j / (ε : ℝ)) + g j := by field_simp [hε0]; ring
      rw [hexp, Real.exp_add, Real.exp_add]
    simp_rw [hinner]
    rw [integral_discreteWeightedMeasure ha]
    have hsplit : ∑ i : ι, a i * ∑ j : κ,
          b j * (Real.exp (f i) * Real.exp (-C i j / (ε : ℝ)) * Real.exp (g j) - 1) =
        ∑ i : ι, ∑ j : κ, Real.exp (f i) * K_ab i j * Real.exp (g j) -
          (∑ i, a i) * (∑ j, b j) := by
      calc ∑ i : ι, a i * ∑ j : κ,
              b j * (Real.exp (f i) * Real.exp (-C i j / (ε : ℝ)) * Real.exp (g j) - 1)
          = ∑ i : ι, ∑ j : κ,
              (Real.exp (f i) * K_ab i j * Real.exp (g j) - a i * b j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp only [K_ab]; rw [Matrix.of_apply]; ring
        _ = (∑ i : ι, ∑ j : κ, Real.exp (f i) * K_ab i j * Real.exp (g j)) -
              ∑ i : ι, ∑ j : κ, a i * b j := by
            simp only [Finset.sum_sub_distrib]
        _ = (∑ i, ∑ j, Real.exp (f i) * K_ab i j * Real.exp (g j)) -
              (∑ i, a i) * (∑ j, b j) := by
            congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    exact hsplit
  rw [TauCeti.entropicDualValue_def, hK_val, hprod_int, Matrix.relEntropyDual_def]
  ring

end GibbsSinkhornBridge

/-! ### 5. Non-Vacuity Witness on `Fin 2` -/

section Witness

/-- Concrete `Fin 2` witness certifying non-vacuous strict Sinkhorn contraction, additive
potential gauge invariance, and weak entropic duality. -/
theorem entropicGibbsPushforward_finTwo_witness :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let c : Fin 2 × Fin 2 → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (C q.1 q.2)
    let a : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let μ : Measure (Fin 2) := discreteWeightedMeasure a
    IsProbabilityMeasure μ ∧
      (∀ i j, 0 < gibbsKernelMatrix C 1 i j) ∧
      (gibbsKernelMatrix C 1).projectiveDiameter ≤ 2 ∧
      Real.tanh ((gibbsKernelMatrix C 1).projectiveDiameter / 4) < 1 ∧
      TauCeti.entropicDualValue c 1 μ μ (fun _ ↦ 0) (fun _ ↦ 0) =
        TauCeti.entropicDualValue c 1 μ μ (fun _ ↦ 3) (fun _ ↦ -3) ∧
      (TauCeti.entropicDualValue c 1 μ μ (fun _ ↦ 0) (fun _ ↦ 0) : EReal) ≤
        (TauCeti.entropicTransportCost c 1 μ μ : ℝ≥0∞) := by
  intro C c a μ
  have ha : ∀ i, 0 ≤ a i := fun _ ↦ by norm_num
  have hsum : ∑ i : Fin 2, a i = 1 := by simp [a]
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_discreteWeightedMeasure ha hsum
  have hC0 : ∀ i j, 0 ≤ C i j := fun i j ↦ by dsimp [C]; split_ifs <;> norm_num
  have hC1 : ∀ i j, C i j ≤ 1 := fun i j ↦ by dsimp [C]; split_ifs <;> norm_num
  have hΔ := gibbsKernelMatrix_projectiveDiameter_le (C := C) (m := 0) (M := 1)
    le_rfl zero_le_one hC0 hC1 zero_lt_one
  norm_num at hΔ
  have htanh : Real.tanh ((gibbsKernelMatrix C 1).projectiveDiameter / 4) < 1 :=
    Real.tanh_lt_one _
  have hgauge : TauCeti.entropicDualValue c 1 μ μ (fun _ ↦ 0) (fun _ ↦ 0) =
      TauCeti.entropicDualValue c 1 μ μ (fun _ ↦ 3) (fun _ ↦ -3) := by
    have h := entropicDualValue_shiftInvariance (c := c) (ε := 1) (μ := μ) (ν := μ)
      (integrable_const (0 : ℝ)) (integrable_const (0 : ℝ)) rfl 3
    simpa using h.symm
  have hweak := entropicDualValue_le_entropicTransportCost (c := c) (μ := μ) (ν := μ)
    (measurable_of_finite c).aemeasurable one_ne_zero (integrable_const (0 : ℝ))
    (integrable_const (0 : ℝ)) (Integrable.of_finite)
  exact ⟨hprob, gibbsKernelMatrix_pos C zero_lt_one, hΔ, htanh, hgauge, hweak⟩

end Witness

end Optimization.EntropicGibbsPushforwardInterop

