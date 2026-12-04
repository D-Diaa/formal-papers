/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_1_1P1.Approximation
public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_1_1P1.BrislawnTrace
public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_1_1P1.WeightedIsometry

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weighted Brislawn Trace Formulas for Subordinate Density Measures

This module extends the unweighted Brislawn trace theory from
`BrislawnTrace` to subordinate weighted measures `ν = μ.withDensity (fun x ↦ ENNReal.ofReal (f x))`
on a locally compact, second-countable topological group `G` equipped with a
left-invariant locally finite measure `μ` and a $D'$-sequence `U : DPrimeSequence G μ`.

1. **Canonical weighted kernel smoothening**: `MeasureTheory.weightedKernelSmoothening` transfers
   `K : Lp ℂ 2 (ν.prod ν)` isometrically to
   `K' = withDensityKernelL2 μ hf_meas hf_nn K ∈ L²(μ ⊗ μ)`, applies `U.prodSelf.smoothening`,
   and divides by `√(f x) * √(f y)` on `{f > 0} × {f > 0}`.
2. **General subordinate density trace formulas**: for any `AEMeasurable` nonnegative density `f`,
   the diagonal of `K'` vanishes `μ`-almost everywhere on `{f ≤ 0}`, the diagonal weighted
   smoothening is `ν`-integrable with `L¹` norm bounded by `T.nuclearENorm.toReal`,
   `T.operatorTrace = ∫ x, weightedKernelSmoothening ... (x, x) ∂ν`, and for every `ρ : Lp ℂ ∞ ν`,
   `(Lp.mulOp ρ ∘L T).operatorTrace = ∫ x, ρ x * weightedKernelSmoothening ... (x, x) ∂ν`,
   alongside continuous left-multiplier commutation and compactly supported test-function
   identities.
3. **Strictly positive continuous density specialization**: when `f` is continuous and strictly
   positive (covering Hardy–Sobolev weights on locally compact abelian groups), `μ`-almost every
   diagonal point `(x, x)` is directly $D'$-regular for `K` along `U.prodSelf`, and the direct
   `U.prodSelf.smoothening K (x, x)` satisfies all Brislawn trace and multiplier identities.
4. **Continuous-kernel specialization for arbitrary subordinate Radon measures**: for any locally
   integrable nonnegative density `f` (possibly discontinuous and vanishing on sets of positive
   measure), if `K` has a continuous representative `k₀`, then the diagonal weighted smoothening
   equals `k₀ (x, x)` `ν`-almost everywhere and `T.operatorTrace = ∫ x, k₀ (x, x) ∂ν` (and
   similarly with any `L∞(ν)` multiplier `ρ`).

## Main declarations

* `MeasureTheory.weightedKernelSmoothening`, `MeasureTheory.weightedKernelSmoothening_def`,
  `MeasureTheory.weightedKernelSmoothening_diag`,
  `MeasureTheory.weightedKernelSmoothening_diag_mul_ofReal`,
  `MeasureTheory.measurable_diag_weightedKernelSmoothening`,
  `MeasureTheory.aestronglyMeasurable_diag_weightedKernelSmoothening`,
  `MeasureTheory.weightedKernelSmoothening_ae_eq_self`.
* `MeasureTheory.ae_dPrimeSmoothening_withDensityKernelL2_diag_eq_zero_of_nonpos`,
  `MeasureTheory.integrable_diag_weightedKernelSmoothening`,
  `MeasureTheory.integral_norm_diag_weightedKernelSmoothening_le`,
  `MeasureTheory.operatorTrace_eq_integral_diag_weightedKernelSmoothening`,
  `MeasureTheory.operatorTrace_mulOp_eq_integral_diag_weightedKernelSmoothening`,
  `MeasureTheory.weightedKernelSmoothening_mulLeftKernel_of_continuous`,
  `MeasureTheory.weightedKernelSmoothening_diag_mulLeftKernel_ae_eq_of_continuous`,
  `MeasureTheory.operatorTrace_mulOp_ccRealToLpInfty_eq_integral_diag_weightedKernelSmoothening`.
* `MeasureTheory.ae_isDPrimeRegularPoint_diag_of_withDensity_continuous_pos`,
  `MeasureTheory.dPrimeSmoothening_diag_ae_eq_weightedKernelSmoothening`,
  `MeasureTheory.integrable_diag_dPrimeSmoothening_withDensity_of_continuous_pos`,
  `MeasureTheory.integral_norm_diag_dPrimeSmoothening_withDensity_le_of_continuous_pos`,
* `MeasureTheory.operatorTrace_eq_integral_diag_dPrimeSmoothening_withDensity_of_continuous_pos`,
  and its `Lp.mulOp` multiplier version
  `operatorTrace_mulOp_eq_integral_diag_dPrimeSmoothening_withDensity_of_continuous_pos`.
* `MeasureTheory.weightedKernelSmoothening_diag_ae_eq_of_continuous`,
  `MeasureTheory.integrable_diag_of_continuous_kernel_withDensity`,
  `MeasureTheory.integral_norm_diag_le_of_continuous_kernel_withDensity`,
  `MeasureTheory.operatorTrace_eq_integral_diag_of_continuous_kernel_withDensity`,
  `MeasureTheory.operatorTrace_mulOp_eq_integral_diag_of_continuous_kernel_withDensity`.

## Source correspondence

Formalizes weighted Brislawn diagonal smoothening and trace formulas on subordinate Radon
measures `ν = f · μ` over locally compact second-countable groups with $D'$-sequences.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Measure Set Topology InnerProductSpace
open scoped ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

/-! ### 1. Canonical weighted kernel smoothening -/

section WeightedSmoothening

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G} [SFinite μ]

/-- Canonical smoothening of an `L²(ν ⊗ ν)` kernel `K` for a subordinate weighted measure
`ν = μ.withDensity (fun x ↦ ENNReal.ofReal (f x))` along a $D'$-sequence `U : DPrimeSequence G μ`:
transfer `K` isometrically to `K' = withDensityKernelL2 μ hf_meas hf_nn K ∈ L²(μ ⊗ μ)`, form its
$D'$-smoothening along `U.prodSelf`, and normalize by `(√(f p.1) * √(f p.2))⁻¹` wherever
`0 < f p.1 ∧ 0 < f p.2` (vanishing elsewhere). -/
def weightedKernelSmoothening (U : DPrimeSequence G μ) {f : G → ℝ}
    (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))))
    (p : G × G) : ℂ :=
  if 0 < f p.1 ∧ 0 < f p.2 then
    ((Real.sqrt (f p.1) * Real.sqrt (f p.2) : ℝ) : ℂ)⁻¹ *
      U.prodSelf.smoothening (withDensityKernelL2 μ hf_meas hf_nn K : G × G → ℂ) p
  else 0

/-- Definitional unfolding of `MeasureTheory.weightedKernelSmoothening`. -/
theorem weightedKernelSmoothening_def (U : DPrimeSequence G μ) {f : G → ℝ}
    (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))))
    (p : G × G) :
    weightedKernelSmoothening U hf_meas hf_nn K p =
      if 0 < f p.1 ∧ 0 < f p.2 then
        ((Real.sqrt (f p.1) * Real.sqrt (f p.2) : ℝ) : ℂ)⁻¹ *
          U.prodSelf.smoothening (withDensityKernelL2 μ hf_meas hf_nn K : G × G → ℂ) p
      else 0 := by
  rfl

/-- Diagonal evaluation of `MeasureTheory.weightedKernelSmoothening`: on `{x | 0 < f x}`, it equals
`(f x : ℂ)⁻¹ * U.prodSelf.smoothening (withDensityKernelL2 μ hf_meas hf_nn K) (x, x)`, and
`0` elsewhere. -/
theorem weightedKernelSmoothening_diag (U : DPrimeSequence G μ) {f : G → ℝ}
    (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))))
    (x : G) :
    weightedKernelSmoothening U hf_meas hf_nn K (x, x) =
      if 0 < f x then
        (f x : ℂ)⁻¹ *
          U.prodSelf.smoothening (withDensityKernelL2 μ hf_meas hf_nn K : G × G → ℂ) (x, x)
      else 0 := by
  by_cases hx : 0 < f x
  · simp [weightedKernelSmoothening, hx, Real.mul_self_sqrt hx.le]
  · simp [weightedKernelSmoothening, hx]

/-- On `{x | 0 < f x}`, multiplying the diagonal weighted smoothening by `(f x : ℂ)` recovers the
diagonal $D'$-smoothening of `withDensityKernelL2 μ hf_meas hf_nn K`. -/
theorem weightedKernelSmoothening_diag_mul_ofReal (U : DPrimeSequence G μ) {f : G → ℝ}
    (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))))
    {x : G} (hx : 0 < f x) :
    (f x : ℂ) * weightedKernelSmoothening U hf_meas hf_nn K (x, x) =
      U.prodSelf.smoothening (withDensityKernelL2 μ hf_meas hf_nn K : G × G → ℂ) (x, x) := by
  rw [weightedKernelSmoothening_diag, ite_eq_left hx,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hx.ne')]

/-- Borel measurability of the diagonal restriction of `MeasureTheory.weightedKernelSmoothening`
when `f` is Borel measurable. -/
@[fun_prop]
theorem measurable_diag_weightedKernelSmoothening [MeasurableMul₂ G] [μ.IsMulLeftInvariant]
    (U : DPrimeSequence G μ) {f : G → ℝ} (hf : Measurable f) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))) :
    Measurable fun x : G ↦ weightedKernelSmoothening U hf.aemeasurable hf_nn K (x, x) := by
  have heq : (fun x : G ↦ weightedKernelSmoothening U hf.aemeasurable hf_nn K (x, x)) =
      fun x : G ↦ if 0 < f x then
        (f x : ℂ)⁻¹ *
          U.prodSelf.smoothening
            (withDensityKernelL2 μ hf.aemeasurable hf_nn K : G × G → ℂ) (x, x)
      else 0 :=
    funext fun x ↦ weightedKernelSmoothening_diag U hf.aemeasurable hf_nn K x
  rw [heq]
  have hs : MeasurableSet {x : G | 0 < f x} := measurableSet_lt measurable_const hf
  have hdiag : Measurable fun x : G ↦
      U.prodSelf.smoothening
        (withDensityKernelL2 μ hf.aemeasurable hf_nn K : G × G → ℂ) (x, x) :=
    measurable_diag_dPrimeSmoothening U (Lp.aestronglyMeasurable _)
  exact Measurable.ite hs
    ((measurable_inv.comp (Complex.continuous_ofReal.measurable.comp hf)).mul hdiag)
    measurable_const

/-- Almost-everywhere strong measurability of the diagonal restriction of
`MeasureTheory.weightedKernelSmoothening` with respect to both `μ` and the weighted measure
`μ.withDensity (fun x ↦ ENNReal.ofReal (f x))`. -/
theorem aestronglyMeasurable_diag_weightedKernelSmoothening [MeasurableMul₂ G]
    [μ.IsMulLeftInvariant] (U : DPrimeSequence G μ) {f : G → ℝ}
    (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))) :
    AEStronglyMeasurable (fun x : G ↦ weightedKernelSmoothening U hf_meas hf_nn K (x, x)) μ ∧
    AEStronglyMeasurable (fun x : G ↦ weightedKernelSmoothening U hf_meas hf_nn K (x, x))
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  let f₀ : G → ℝ := hf_meas.mk f
  have hf₀ : Measurable f₀ := hf_meas.measurable_mk
  have hs : MeasurableSet {x : G | 0 < f₀ x} := measurableSet_lt measurable_const hf₀
  have hdiag : Measurable fun x : G ↦
      U.prodSelf.smoothening (withDensityKernelL2 μ hf_meas hf_nn K : G × G → ℂ) (x, x) :=
    measurable_diag_dPrimeSmoothening U (Lp.aestronglyMeasurable _)
  have hg_meas : Measurable fun x : G ↦
      if 0 < f₀ x then
        (f₀ x : ℂ)⁻¹ *
          U.prodSelf.smoothening (withDensityKernelL2 μ hf_meas hf_nn K : G × G → ℂ) (x, x)
      else 0 :=
    Measurable.ite hs
      ((measurable_inv.comp (Complex.continuous_ofReal.measurable.comp hf₀)).mul hdiag)
      measurable_const
  have hae : (fun x : G ↦
      if 0 < f₀ x then
        (f₀ x : ℂ)⁻¹ *
          U.prodSelf.smoothening (withDensityKernelL2 μ hf_meas hf_nn K : G × G → ℂ) (x, x)
      else 0) =ᵐ[μ] fun x : G ↦ weightedKernelSmoothening U hf_meas hf_nn K (x, x) := by
    filter_upwards [hf_meas.ae_eq_mk] with x hx
    have hfx : f₀ x = f x := hx.symm
    rw [weightedKernelSmoothening_diag, hfx]
  have hμ : AEStronglyMeasurable
      (fun x : G ↦ weightedKernelSmoothening U hf_meas hf_nn K (x, x)) μ :=
    hg_meas.aestronglyMeasurable.congr hae
  exact ⟨hμ, hμ.mono_ac (withDensity_absolutelyContinuous μ _)⟩

end WeightedSmoothening

/-! ### 2. Weighted Brislawn trace formulas for subordinate density measures -/

private lemma aemeasurable_prod_ofReal {G : Type*} [MeasurableSpace G] {μ : Measure G}
    {f : G → ℝ} (hf_meas : AEMeasurable f μ) :
    AEMeasurable (fun p : G × G ↦ ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2))
      (μ.prod μ) :=
  (hf_meas.ennreal_ofReal.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
    (hf_meas.ennreal_ofReal.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)

section WeightedBrislawn

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsLocallyFiniteMeasure μ] [μ.IsMulLeftInvariant]

/-- Almost-everywhere agreement of `MeasureTheory.weightedKernelSmoothening` with the original
kernel `K` on `(G × G, ν ⊗ ν)`. -/
theorem weightedKernelSmoothening_ae_eq_self (U : DPrimeSequence G μ) {f : G → ℝ}
    (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))) :
    weightedKernelSmoothening U hf_meas hf_nn K =ᵐ[(μ.withDensity
        (fun x ↦ ENNReal.ofReal (f x))).prod
          (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))] K := by
  let K' := withDensityKernelL2 μ hf_meas hf_nn K
  let Kf : G × G → ℂ := K
  have hdiff : U.prodSelf.smoothening (K' : G × G → ℂ) =ᵐ[μ.prod μ] K' :=
    dPrimeSmoothening_ae_eq_self U.prodSelf ((Lp.memLp K').locallyIntegrable (by norm_num))
  have hprod : (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) =
      (μ.prod μ).withDensity
        (fun p : G × G ↦ ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2)) :=
    prod_withDensity₀ hf_meas.ennreal_ofReal hf_meas.ennreal_ofReal
  have hae : ∀ᵐ p ∂(μ.prod μ).withDensity
      (fun p : G × G ↦ ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2)),
      weightedKernelSmoothening U hf_meas hf_nn K p = Kf p := by
    rw [ae_withDensity_iff' (aemeasurable_prod_ofReal hf_meas)]
    filter_upwards [hdiff, coeFn_withDensityKernelL2 hf_meas hf_nn K] with p hp_diff hp_K' hp_ne
    have h1 : ENNReal.ofReal (f p.1) ≠ 0 := left_ne_zero_of_mul hp_ne
    have h2 : ENNReal.ofReal (f p.2) ≠ 0 := right_ne_zero_of_mul hp_ne
    have hf1 : 0 < f p.1 := ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 h1)
    have hf2 : 0 < f p.2 := ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 h2)
    have hs1 : (Real.sqrt (f p.1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hf1).ne'
    have hs2 : (Real.sqrt (f p.2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hf2).ne'
    rw [weightedKernelSmoothening, ite_eq_left ⟨hf1, hf2⟩, hp_diff, hp_K', Complex.ofReal_mul]
    dsimp only [Kf]
    field_simp [hs1, hs2]
  change ∀ᵐ p ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))),
      weightedKernelSmoothening U hf_meas hf_nn K p = Kf p
  exact hprod.symm ▸ hae

/-- The diagonal $D'$-smoothening of the isometrically transferred kernel
`withDensityKernelL2 μ hf_meas hf_nn K` vanishes `μ`-almost everywhere on `{x | f x ≤ 0}`. -/
theorem ae_dPrimeSmoothening_withDensityKernelL2_diag_eq_zero_of_nonpos
    (U : DPrimeSequence G μ) {f : G → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    {T : Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) →L[ℂ]
      Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))}
    (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))}
    (hK : hilbertSchmidtIntegralCLM K = T) :
    ∀ᵐ x ∂μ, f x ≤ 0 →
      U.prodSelf.smoothening
        (withDensityKernelL2 μ hf_meas hf_nn K : G × G → ℂ) (x, x) = 0 := by
  let V := withDensityL2Isometry μ hf_meas hf_nn
  let T' : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
    V.toContinuousLinearMap ∘L T ∘L ContinuousLinearMap.adjoint V.toContinuousLinearMap
  let K' : Lp ℂ 2 (μ.prod μ) := withDensityKernelL2 μ hf_meas hf_nn K
  have hT'_nuc : T'.nuclearENorm ≠ ∞ := by
    simpa only [T', ContinuousLinearMap.nuclearENorm_conj_linearIsometry] using hT
  have hK' : hilbertSchmidtIntegralCLM K' = T' := by
    rw [hilbertSchmidtIntegralCLM_withDensityKernelL2, hK]
  let d' : G → ℂ := fun x ↦ U.prodSelf.smoothening (K' : G × G → ℂ) (x, x)
  have hd'_meas : Measurable d' :=
    measurable_diag_dPrimeSmoothening U (Lp.aestronglyMeasurable K')
  have hd'_int : Integrable d' μ :=
    integrable_diag_dPrimeSmoothening_of_nuclearENorm_ne_top U hT'_nuc hK'
  let f₀ : G → ℝ := hf_meas.mk f
  have hf₀ : Measurable f₀ := hf_meas.measurable_mk
  let S₀ : Set G := {x : G | f₀ x ≤ 0}
  have hS₀ : MeasurableSet S₀ := measurableSet_le hf₀ measurable_const
  let ψ₀ : G → ℂ := fun x ↦
    if x ∈ S₀ ∧ d' x ≠ 0 then starRingEnd ℂ (d' x) / (‖d' x‖ : ℂ) else 0
  have hψ₀_meas : Measurable ψ₀ := by
    have hset : MeasurableSet {x : G | x ∈ S₀ ∧ d' x ≠ 0} :=
      hS₀.inter (hd'_meas isOpen_ne.measurableSet)
    exact Measurable.ite hset
      ((Complex.continuous_conj.measurable.comp hd'_meas).div
        (Complex.continuous_ofReal.measurable.comp hd'_meas.norm))
      measurable_const
  have hψ₀_le (x : G) : ‖ψ₀ x‖ ≤ 1 := by
    dsimp only [ψ₀]
    split_ifs with hx
    · have hpos : 0 < ‖d' x‖ := norm_pos_iff.2 hx.2
      rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        div_self hpos.ne']
    · simp
  have hψ₀_mem : MemLp ψ₀ ∞ μ := memLp_top_of_bound hψ₀_meas.aestronglyMeasurable 1
    (.of_forall hψ₀_le)
  let ψ : Lp ℂ ∞ μ := hψ₀_mem.toLp ψ₀
  have hψV : Lp.mulOp (E := ℂ) (p := 2) ψ ∘L V.toContinuousLinearMap = 0 := by
    ext u
    filter_upwards [Lp.coeFn_mulOp ψ (V u), coeFn_withDensityL2Isometry hf_meas hf_nn u,
      hψ₀_mem.coeFn_toLp, hf_meas.ae_eq_mk, Lp.coeFn_zero ℂ 2 μ] with x hmul hVu hψx hfx hz
    rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      zero_apply, hmul, smul_eq_mul, hVu, hψx, hz, Pi.zero_apply]
    by_cases hx : x ∈ S₀ ∧ d' x ≠ 0
    · have hle : f x ≤ 0 := by
        have hxS : f₀ x ≤ 0 := hx.1
        dsimp only [f₀] at hxS
        rwa [hfx]
      simp [Real.sqrt_eq_zero_of_nonpos hle]
    · simp [ψ₀, hx]
  have hψT' : Lp.mulOp (E := ℂ) (p := 2) ψ ∘L T' = 0 := by
    have hassoc : Lp.mulOp (E := ℂ) (p := 2) ψ ∘L T' =
        (Lp.mulOp (E := ℂ) (p := 2) ψ ∘L V.toContinuousLinearMap) ∘L
          (T ∘L ContinuousLinearMap.adjoint V.toContinuousLinearMap) := by
      ext u; rfl
    rw [hassoc, hψV, ContinuousLinearMap.zero_comp]
  have htr0 : (Lp.mulOp (E := ℂ) (p := 2) ψ ∘L T').operatorTrace = 0 := by
    rw [hψT', ContinuousLinearMap.operatorTrace_zero]
  have hint0 : ∫ x : G, ψ x * d' x ∂μ = 0 :=
    ((operatorTrace_mulOp_eq_integral_diag_dPrimeSmoothening U hT'_nuc hK' ψ).2).symm.trans htr0
  have hint_norm : ∫ x : G, (S₀.indicator (fun y ↦ (‖d' y‖ : ℂ))) x ∂μ = 0 := by
    rw [← hint0]
    refine integral_congr_ae ?_
    filter_upwards [hψ₀_mem.coeFn_toLp] with x hψx
    rw [hψx]
    dsimp only [ψ₀]
    by_cases hxS : x ∈ S₀
    · rw [Set.indicator_of_mem hxS]
      by_cases hdx : d' x = 0
      · simp [hxS, hdx]
      · rw [ite_eq_left ⟨hxS, hdx⟩, div_mul_eq_mul_div, Complex.conj_mul',
          show (‖d' x‖ : ℂ) ^ 2 / (‖d' x‖ : ℂ) = (‖d' x‖ : ℂ) by
            have hne : (‖d' x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hdx)
            field_simp [hne]]
    · simp [hxS]
  have hint_real : ∫ x in S₀, ‖d' x‖ ∂μ = 0 := by
    have hre := congrArg Complex.re hint_norm
    rw [Complex.zero_re, integral_indicator hS₀,
      show (∫ x in S₀, (‖d' x‖ : ℂ) ∂μ) = ((∫ x in S₀, ‖d' x‖ ∂μ : ℝ) : ℂ) from integral_ofReal,
      Complex.ofReal_re] at hre
    exact hre
  have hae_S₀ : ∀ᵐ x ∂μ.restrict S₀, ‖d' x‖ = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
      hd'_int.norm.integrableOn).1 hint_real
  filter_upwards [(ae_restrict_iff' hS₀).1 hae_S₀, hf_meas.ae_eq_mk] with x hx hfx hle
  have hxS : x ∈ S₀ := by
    change f₀ x ≤ 0
    dsimp only [f₀]
    rwa [← hfx]
  exact norm_eq_zero.1 (hx hxS)

/-- Internal core engine assembling weighted Brislawn diagonal integrability, trace-norm bound,
trace formula, and `L∞`-multiplier trace formula from a single isometric reduction to `(G, μ)`. -/
private theorem weighted_brislawn_core (U : DPrimeSequence G μ) {f : G → ℝ}
    (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    {T : Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) →L[ℂ]
      Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))}
    (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))}
    (hK : hilbertSchmidtIntegralCLM K = T) :
    let ν := μ.withDensity (fun x ↦ ENNReal.ofReal (f x))
    Integrable (fun x : G ↦ weightedKernelSmoothening U hf_meas hf_nn K (x, x)) ν ∧
    (∫ x : G, ‖weightedKernelSmoothening U hf_meas hf_nn K (x, x)‖ ∂ν ≤ T.nuclearENorm.toReal) ∧
    (T.operatorTrace = ∫ x : G, weightedKernelSmoothening U hf_meas hf_nn K (x, x) ∂ν) ∧
    (∀ ρ : Lp ℂ ∞ ν,
      Integrable (fun x : G ↦ ρ x * weightedKernelSmoothening U hf_meas hf_nn K (x, x)) ν ∧
      (Lp.mulOp ρ ∘L T).operatorTrace =
        ∫ x : G, ρ x * weightedKernelSmoothening U hf_meas hf_nn K (x, x) ∂ν) := by
  let ν := μ.withDensity (fun x ↦ ENNReal.ofReal (f x))
  let V := withDensityL2Isometry μ hf_meas hf_nn
  let T' : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
    V.toContinuousLinearMap ∘L T ∘L ContinuousLinearMap.adjoint V.toContinuousLinearMap
  let K' : Lp ℂ 2 (μ.prod μ) := withDensityKernelL2 μ hf_meas hf_nn K
  have hT'_nuc_eq : T'.nuclearENorm = T.nuclearENorm :=
    ContinuousLinearMap.nuclearENorm_conj_linearIsometry V T
  have hT'_nuc : T'.nuclearENorm ≠ ∞ := hT'_nuc_eq ▸ hT
  have hK' : hilbertSchmidtIntegralCLM K' = T' := by
    rw [hilbertSchmidtIntegralCLM_withDensityKernelL2, hK]
  let d' : G → ℂ := fun x ↦ U.prodSelf.smoothening (K' : G × G → ℂ) (x, x)
  let dw : G → ℂ := fun x ↦ weightedKernelSmoothening U hf_meas hf_nn K (x, x)
  have hdw_meas : AEStronglyMeasurable dw ν :=
    (aestronglyMeasurable_diag_weightedKernelSmoothening U hf_meas hf_nn K).2
  have hd'_int : Integrable d' μ :=
    integrable_diag_dPrimeSmoothening_of_nuclearENorm_ne_top U hT'_nuc hK'
  have hd'_norm_le : ∫ x : G, ‖d' x‖ ∂μ ≤ T.nuclearENorm.toReal := by
    simpa only [hT'_nuc_eq] using integral_norm_diag_dPrimeSmoothening_le U hT'_nuc hK'
  have hd'_zero : ∀ᵐ x ∂μ, f x ≤ 0 → d' x = 0 :=
    ae_dPrimeSmoothening_withDensityKernelL2_diag_eq_zero_of_nonpos U hf_meas hf_nn hT hK
  have hlint_eq : ∫⁻ x : G, ‖dw x‖ₑ ∂ν = ∫⁻ x : G, ‖d' x‖ₑ ∂μ := by
    rw [lintegral_withDensity_eq_lintegral_mul₀' hf_meas.ennreal_ofReal hdw_meas.eNorm]
    refine lintegral_congr_ae ?_
    filter_upwards [hd'_zero] with x hx0
    change ENNReal.ofReal (f x) * ‖weightedKernelSmoothening U hf_meas hf_nn K (x, x)‖ₑ = ‖d' x‖ₑ
    rw [weightedKernelSmoothening_diag]
    by_cases hpos : 0 < f x
    · rw [ite_eq_left hpos, eNorm_mul, ← ofReal_norm ((f x : ℂ)⁻¹), norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hpos.le, ← mul_assoc, ← ENNReal.ofReal_mul hpos.le,
        mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_mul]
    · rw [ite_eq_right hpos, eNorm_zero, mul_zero, hx0 (not_lt.1 hpos), eNorm_zero]
  have hdw_int : Integrable dw ν := by
    refine ⟨hdw_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, hlint_eq]
    exact hd'_int.2
  have hdw_norm_le : ∫ x : G, ‖dw x‖ ∂ν ≤ T.nuclearENorm.toReal := by
    have hnorm_eq : ∫ x : G, ‖dw x‖ ∂ν = ∫ x : G, ‖d' x‖ ∂μ := by
      have h1 := ofReal_integral_norm_eq_lintegral_eNorm hdw_int
      have h2 := ofReal_integral_norm_eq_lintegral_eNorm hd'_int
      have h3 : ENNReal.ofReal (∫ x : G, ‖dw x‖ ∂ν) = ENNReal.ofReal (∫ x : G, ‖d' x‖ ∂μ) := by
        rw [h1, h2, hlint_eq]
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)
        (integral_nonneg fun _ ↦ norm_nonneg _)).1 h3
    exact hnorm_eq.le.trans hd'_norm_le
  have hmul_formula : ∀ ρ : Lp ℂ ∞ ν,
      Integrable (fun x : G ↦ ρ x * dw x) ν ∧
      (Lp.mulOp ρ ∘L T).operatorTrace = ∫ x : G, ρ x * dw x ∂ν := by
    intro ρ
    have hρ_int : Integrable (fun x : G ↦ ρ x * dw x) ν := by
      refine (hdw_int.norm.const_mul ‖ρ‖).mono' ((Lp.aestronglyMeasurable ρ).mul hdw_meas) ?_
      filter_upwards [Lp.ae_norm_le_norm_top ρ] with x hρ
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hρ (norm_nonneg _)
    refine ⟨hρ_int, ?_⟩
    let ρ' : Lp ℂ ∞ μ := withDensityMulOpLift μ hf_meas ρ
    have hρT_lt : (Lp.mulOp ρ ∘L T).nuclearENorm < ∞ := by
      have hsub := (ContinuousLinearMap.nuclearENorm_comp_comp_le (Lp.mulOp (E := ℂ) (p := 2) ρ)
        T (ContinuousLinearMap.id ℂ _)).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top (lt_top_iff_ne_top.2 hT)) eNorm_lt_top)
      simpa only [ContinuousLinearMap.comp_id] using hsub
    have htr_conj : (Lp.mulOp ρ ∘L T).operatorTrace = (Lp.mulOp ρ' ∘L T').operatorTrace := by
      rw [← ContinuousLinearMap.operatorTrace_conj_linearIsometry V hρT_lt,
        conj_withDensityL2Isometry_mulOp_comp hf_meas hf_nn ρ T]
    rw [htr_conj, (operatorTrace_mulOp_eq_integral_diag_dPrimeSmoothening U hT'_nuc hK' ρ').2,
      integral_withDensity_eq_integral_toReal_smul₀ hf_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_withDensityMulOpLift hf_meas ρ] with x hlift
    rw [hlift]
    by_cases hpos : 0 < f x
    · rw [ite_eq_left hpos, ENNReal.toReal_ofReal hpos.le, Complex.real_smul,
        show (f x : ℂ) * (ρ x * dw x) = ρ x * ((f x : ℂ) * dw x) by ring,
        weightedKernelSmoothening_diag_mul_ofReal U hf_meas hf_nn K hpos]
    · rw [ite_eq_right hpos, zero_mul, ENNReal.ofReal_of_nonpos (not_lt.1 hpos),
        ENNReal.toReal_zero, zero_smul]
  have htr_eq : T.operatorTrace = ∫ x : G, dw x ∂ν := by
    have h1 := (hmul_formula (1 : Lp ℂ ∞ ν)).2
    rw [Lp.mulOp_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] at h1
    refine h1.trans (integral_congr_ae ?_)
    filter_upwards [Lp.coeFn_one (E := ℂ) (μ := ν)] with x hx
    rw [hx, Pi.one_apply, one_mul]
  exact ⟨hdw_int, hdw_norm_le, htr_eq, hmul_formula⟩

/-- **Weighted Brislawn diagonal integrability**: for any trace-class integral operator
`T = hilbertSchmidtIntegralCLM K` on `Lp ℂ 2 (μ.withDensity (ofReal ∘ f))`, the diagonal
weighted smoothening `x ↦ weightedKernelSmoothening U hf_meas hf_nn K (x, x)` is integrable
with respect to `μ.withDensity (fun x ↦ ENNReal.ofReal (f x))`. -/
theorem integrable_diag_weightedKernelSmoothening (U : DPrimeSequence G μ) {f : G → ℝ}
    (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    {T : Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) →L[ℂ]
      Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))}
    (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))}
    (hK : hilbertSchmidtIntegralCLM K = T) :
    Integrable (fun x : G ↦ weightedKernelSmoothening U hf_meas hf_nn K (x, x))
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) :=
  (weighted_brislawn_core U hf_meas hf_nn hT hK).1

/-- **Sharp weighted `L¹` trace-norm bound**:
`∫ x, ‖weightedKernelSmoothening U hf_meas hf_nn K (x, x)‖ ∂ν ≤ T.nuclearENorm.toReal`. -/
theorem integral_norm_diag_weightedKernelSmoothening_le (U : DPrimeSequence G μ) {f : G → ℝ}
    (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    {T : Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) →L[ℂ]
      Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))}
    (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))}
    (hK : hilbertSchmidtIntegralCLM K = T) :
    ∫ x : G, ‖weightedKernelSmoothening U hf_meas hf_nn K (x, x)‖
        ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) ≤
      T.nuclearENorm.toReal :=
  (weighted_brislawn_core U hf_meas hf_nn hT hK).2.1

/-- **Weighted Brislawn trace formula**: for any trace-class integral operator
`T = hilbertSchmidtIntegralCLM K` on `Lp ℂ 2 (μ.withDensity (ofReal ∘ f))`,
`T.operatorTrace = ∫ x, weightedKernelSmoothening U hf_meas hf_nn K (x, x) ∂ν`. -/
theorem operatorTrace_eq_integral_diag_weightedKernelSmoothening (U : DPrimeSequence G μ)
    {f : G → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    {T : Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) →L[ℂ]
      Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))}
    (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))}
    (hK : hilbertSchmidtIntegralCLM K = T) :
    T.operatorTrace =
      ∫ x : G, weightedKernelSmoothening U hf_meas hf_nn K (x, x)
        ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) :=
  (weighted_brislawn_core U hf_meas hf_nn hT hK).2.2.1

/-- **Weighted Brislawn `L∞`-multiplier trace formula**: for any trace-class integral operator
`T = hilbertSchmidtIntegralCLM K` on `Lp ℂ 2 (μ.withDensity (ofReal ∘ f))` and any
`ρ : Lp ℂ ∞ (μ.withDensity (ofReal ∘ f))`, the product
`x ↦ ρ x * weightedKernelSmoothening U hf_meas hf_nn K (x, x)` is integrable and
`(Lp.mulOp ρ ∘L T).operatorTrace` equals its diagonal integral against `ν`. -/
theorem operatorTrace_mulOp_eq_integral_diag_weightedKernelSmoothening (U : DPrimeSequence G μ)
    {f : G → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    {T : Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) →L[ℂ]
      Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))}
    (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))}
    (hK : hilbertSchmidtIntegralCLM K = T)
    (ρ : Lp ℂ ∞ (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))) :
    Integrable (fun x : G ↦ ρ x * weightedKernelSmoothening U hf_meas hf_nn K (x, x))
        (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) ∧
    (Lp.mulOp ρ ∘L T).operatorTrace =
      ∫ x : G, ρ x * weightedKernelSmoothening U hf_meas hf_nn K (x, x)
        ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) :=
  (weighted_brislawn_core U hf_meas hf_nn hT hK).2.2.2 ρ

omit [LocallyCompactSpace G] in
/-- Weighted continuous left-multiplier commutation: for a continuous function `ρ : G → ℂ`
admitting `Lp ℂ ∞` classes `ρ_ν` and `ρ_μ`, `weightedKernelSmoothening` commutes with
`mulLeftKernel` at every point `p = (x, y)` where the transferred kernel has finite product
maximal function. -/
theorem weightedKernelSmoothening_mulLeftKernel_of_continuous (U : DPrimeSequence G μ) {f : G → ℝ}
    (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))))
    {ρ : G → ℂ} (hρ_cont : Continuous ρ)
    {ρ_ν : Lp ℂ ∞ (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))}
    (hρ_ν : (ρ_ν : G → ℂ) =ᵐ[μ.withDensity (fun x ↦ ENNReal.ofReal (f x))] ρ)
    {ρ_μ : Lp ℂ ∞ μ} (hρ_μ : (ρ_μ : G → ℂ) =ᵐ[μ] ρ) {p : G × G}
    (hM : dSequenceMaximalFunction U.prodSelf.toDSequence
      (withDensityKernelL2 μ hf_meas hf_nn K : G × G → ℂ) p < ⊤) :
    weightedKernelSmoothening U hf_meas hf_nn (mulLeftKernel ρ_ν K) p =
      ρ p.1 * weightedKernelSmoothening U hf_meas hf_nn K p := by
  have hker_eq : withDensityKernelL2 μ hf_meas hf_nn (mulLeftKernel ρ_ν K) =
      mulLeftKernel ρ_μ (withDensityKernelL2 μ hf_meas hf_nn K) := by
    apply Lp.ext
    have hprod : (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
        (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) =
        (μ.prod μ).withDensity
          (fun q : G × G ↦ ENNReal.ofReal (f q.1) * ENNReal.ofReal (f q.2)) :=
      prod_withDensity₀ hf_meas.ennreal_ofReal hf_meas.ennreal_ofReal
    let Mf : G × G → ℂ := mulLeftKernel ρ_ν K
    let Kf : G × G → ℂ := K
    have hml_prod : ∀ᵐ q ∂(μ.prod μ).withDensity
        (fun q : G × G ↦ ENNReal.ofReal (f q.1) * ENNReal.ofReal (f q.2)),
        Mf q = ρ_ν q.1 * Kf q := hprod ▸ coeFn_mulLeftKernel ρ_ν K
    have hml_ae := (ae_withDensity_iff' (aemeasurable_prod_ofReal hf_meas)).1 hml_prod
    have hρ_ae := (Measure.quasiMeasurePreserving_fst (α := G) (β := G) (μ := μ)
        (ν := μ)).ae ((ae_withDensity_iff' hf_meas.ennreal_ofReal).1 hρ_ν)
    filter_upwards [coeFn_withDensityKernelL2 hf_meas hf_nn (mulLeftKernel ρ_ν K),
      coeFn_mulLeftKernel ρ_μ (withDensityKernelL2 μ hf_meas hf_nn K),
      coeFn_withDensityKernelL2 hf_meas hf_nn K,
      Measure.quasiMeasurePreserving_fst.ae hρ_μ, hml_ae, hρ_ae]
      with q h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, h4]
    by_cases hf1 : 0 < f q.1
    · by_cases hf2 : 0 < f q.2
      · have hne1 : ENNReal.ofReal (f q.1) ≠ 0 := (ENNReal.ofReal_pos.2 hf1).ne'
        have hne2 : ENNReal.ofReal (f q.2) ≠ 0 := (ENNReal.ofReal_pos.2 hf2).ne'
        have h5' : (mulLeftKernel ρ_ν K : G × G → ℂ) q = ρ_ν q.1 * K q :=
          h5 (mul_ne_zero hne1 hne2)
        rw [h5', h6 hne1]
        ring
      · simp [Real.sqrt_eq_zero_of_nonpos (not_lt.1 hf2)]
    · simp [Real.sqrt_eq_zero_of_nonpos (not_lt.1 hf1)]
  dsimp only [weightedKernelSmoothening]
  split_ifs with hp
  · rw [hker_eq, dPrimeSmoothening_mulLeftKernel_of_continuous U hρ_cont hρ_μ _ hM]
    ring
  · rw [mul_zero]

/-- Almost-everywhere diagonal commutation of `weightedKernelSmoothening` with continuous left
multiplication for trace-class operators on `Lp ℂ 2 (μ.withDensity (ofReal ∘ f))`. -/
theorem weightedKernelSmoothening_diag_mulLeftKernel_ae_eq_of_continuous
    (U : DPrimeSequence G μ) {f : G → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    {T : Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) →L[ℂ]
      Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))}
    (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))}
    (hK : hilbertSchmidtIntegralCLM K = T)
    {ρ : G → ℂ} (hρ_cont : Continuous ρ)
    {ρ_ν : Lp ℂ ∞ (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))}
    (hρ_ν : (ρ_ν : G → ℂ) =ᵐ[μ.withDensity (fun x ↦ ENNReal.ofReal (f x))] ρ)
    {ρ_μ : Lp ℂ ∞ μ} (hρ_μ : (ρ_μ : G → ℂ) =ᵐ[μ] ρ) :
    (fun x : G ↦ weightedKernelSmoothening U hf_meas hf_nn (mulLeftKernel ρ_ν K) (x, x))
      =ᵐ[μ.withDensity (fun x ↦ ENNReal.ofReal (f x))]
      fun x : G ↦ ρ x * weightedKernelSmoothening U hf_meas hf_nn K (x, x) := by
  let V := withDensityL2Isometry μ hf_meas hf_nn
  let T' : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
    V.toContinuousLinearMap ∘L T ∘L ContinuousLinearMap.adjoint V.toContinuousLinearMap
  have hT'_nuc : T'.nuclearENorm ≠ ∞ := by
    simpa only [T', ContinuousLinearMap.nuclearENorm_conj_linearIsometry] using hT
  have hK' : hilbertSchmidtIntegralCLM (withDensityKernelL2 μ hf_meas hf_nn K) = T' := by
    rw [hilbertSchmidtIntegralCLM_withDensityKernelL2, hK]
  have hM := ae_dSequenceMaximalFunction_diag_lt_top_of_nuclearENorm_ne_top U hT'_nuc hK'
  exact (withDensity_absolutelyContinuous μ _).ae_eq
    (hM.mono fun _ hx ↦ weightedKernelSmoothening_mulLeftKernel_of_continuous U hf_meas hf_nn K
      hρ_cont hρ_ν hρ_μ hx)

/-- Compactly supported continuous multiplier trace identity on
`Lp ℂ 2 (μ.withDensity (ofReal ∘ f))`: for every continuous compactly supported `φ : G → ℝ`,
the trace of `Lp.mulOp (ccRealToLpInfty ν hφ hsupp) ∘L T` equals the diagonal integral of
`(φ x : ℂ) * weightedKernelSmoothening U hf_meas hf_nn K (x, x)` against `ν`. -/
theorem operatorTrace_mulOp_ccRealToLpInfty_eq_integral_diag_weightedKernelSmoothening
    (U : DPrimeSequence G μ) {f : G → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    {T : Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) →L[ℂ]
      Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))}
    (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))}
    (hK : hilbertSchmidtIntegralCLM K = T)
    {φ : G → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    (Lp.mulOp (ccRealToLpInfty (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) hφ hsupp) ∘L
        T).operatorTrace =
      ∫ x : G, (φ x : ℂ) * weightedKernelSmoothening U hf_meas hf_nn K (x, x)
        ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  have h := (operatorTrace_mulOp_eq_integral_diag_weightedKernelSmoothening U hf_meas hf_nn hT hK
    (ccRealToLpInfty _ hφ hsupp)).2
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [coeFn_ccRealToLpInfty (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) hφ hsupp]
    with x hx
  rw [hx]

end WeightedBrislawn

/-! ### 3. Strictly positive continuous density specialization -/

section ContinuousPositiveDensity

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsLocallyFiniteMeasure μ] [μ.IsMulLeftInvariant]

private lemma invSqrt_local_relation (U : DPrimeSequence G μ) {f : G → ℝ}
    (hf_cont : Continuous f) (hf_pos : ∀ x, 0 < f x)
    (K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))))
    {p : G × G}
    (hM : dSequenceMaximalFunction U.prodSelf.toDSequence
      (withDensityKernelL2 μ hf_cont.aemeasurable (.of_forall fun x ↦ (hf_pos x).le) K :
        G × G → ℂ) p < ⊤) :
    (IsDPrimeRegularPoint U.prodSelf (K : G × G → ℂ) p ↔
      IsDPrimeRegularPoint U.prodSelf
        (withDensityKernelL2 μ hf_cont.aemeasurable (.of_forall fun x ↦ (hf_pos x).le) K :
          G × G → ℂ) p) ∧
    U.prodSelf.smoothening (K : G × G → ℂ) p =
      weightedKernelSmoothening U hf_cont.aemeasurable (.of_forall fun x ↦ (hf_pos x).le) K p := by
  have hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x := .of_forall fun x ↦ (hf_pos x).le
  let K' := withDensityKernelL2 μ hf_cont.aemeasurable hf_nn K
  let invSqrt : G × G → ℂ := fun q ↦ ((Real.sqrt (f q.1) * Real.sqrt (f q.2) : ℝ) : ℂ)⁻¹
  have hinv_cont : Continuous invSqrt := by
    have hprod_cont : Continuous fun q : G × G ↦
        ((Real.sqrt (f q.1) * Real.sqrt (f q.2) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        ((Real.continuous_sqrt.comp (hf_cont.comp continuous_fst)).mul
          (Real.continuous_sqrt.comp (hf_cont.comp continuous_snd)))
    refine hprod_cont.inv₀ fun q ↦ Complex.ofReal_ne_zero.2 ?_
    exact mul_ne_zero (Real.sqrt_pos.2 (hf_pos q.1)).ne' (Real.sqrt_pos.2 (hf_pos q.2)).ne'
  have hinv_ne (q : G × G) : invSqrt q ≠ 0 := by
    refine inv_ne_zero (Complex.ofReal_ne_zero.2 ?_)
    exact mul_ne_zero (Real.sqrt_pos.2 (hf_pos q.1)).ne' (Real.sqrt_pos.2 (hf_pos q.2)).ne'
  obtain ⟨C, hCc, hCmem⟩ := exists_compact_mem_nhds p
  obtain ⟨V, hVC, hVo, hpV⟩ := mem_nhds_iff.1 hCmem
  have hV_nhds : V ∈ 𝓝 p := hVo.mem_nhds hpV
  obtain ⟨M, hM_bound⟩ := hCc.exists_bound_of_continuousOn hinv_cont.continuousOn
  let M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  let g : G × G → ℂ := V.indicator invSqrt
  have hg_ev : g =ᶠ[𝓝 p] invSqrt :=
    Filter.eventually_of_mem hV_nhds fun q hq ↦ Set.indicator_of_mem hq invSqrt
  have hg_contAt : ContinuousAt g p := hinv_cont.continuousAt.congr hg_ev.symm
  have hg_p : g p = invSqrt p := Set.indicator_of_mem hpV invSqrt
  have hg_ne : g p ≠ 0 := hg_p ▸ hinv_ne p
  have hg_meas : Measurable g := hinv_cont.measurable.indicator hVo.measurableSet
  have hg_bound (q : G × G) : ‖g q‖ ≤ M₀ := by
    by_cases hq : q ∈ V
    · rw [show g q = invSqrt q from Set.indicator_of_mem hq invSqrt]
      exact (hM_bound q (hVC hq)).trans (le_max_left M 0)
    · rw [show g q = 0 from Set.indicator_of_notMem hq invSqrt, norm_zero]
      exact hM₀_nn
  have hK_ae : (K : G × G → ℂ) =ᵐ[(μ.prod μ).restrict V] g • (K' : G × G → ℂ) := by
    filter_upwards [ae_restrict_of_ae (coeFn_withDensityKernelL2 hf_cont.aemeasurable hf_nn K),
      ae_restrict_mem hVo.measurableSet] with q hK'q hqV
    change K q = g q * K' q
    dsimp only [g, K']
    rw [hK'q, Set.indicator_of_mem hqV]
    dsimp only [invSqrt]
    have hs1 : (Real.sqrt (f q.1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hf_pos q.1)).ne'
    have hs2 : (Real.sqrt (f q.2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hf_pos q.2)).ne'
    rw [Complex.ofReal_mul]
    field_simp [hs1, hs2]
  have hM_gK' : dSequenceMaximalFunction U.prodSelf.toDSequence (g • (K' : G × G → ℂ)) p < ⊤ := by
    have hle : dSequenceMaximalFunction U.prodSelf.toDSequence (g • (K' : G × G → ℂ)) p ≤
        ENNReal.ofReal M₀ * dSequenceMaximalFunction U.prodSelf.toDSequence (K' : G × G → ℂ) p := by
      calc dSequenceMaximalFunction U.prodSelf.toDSequence (g • (K' : G × G → ℂ)) p
          ≤ dSequenceMaximalFunction U.prodSelf.toDSequence (M₀ • (K' : G × G → ℂ)) p := by
            refine dSequenceMaximalFunction_mono_ae (.of_forall fun q ↦ ?_)
            change ‖g q * K' q‖ₑ ≤ ‖M₀ • K' q‖ₑ
            rw [eNorm_mul, eNorm_smul, ← ofReal_norm (g q), ← ofReal_norm M₀,
              Real.norm_of_nonneg hM₀_nn]
            exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hg_bound q)) _
        _ = ENNReal.ofReal M₀ *
              dSequenceMaximalFunction U.prodSelf.toDSequence (K' : G × G → ℂ) p := by
            rw [dSequenceMaximalFunction_const_smul, ← ofReal_norm M₀, Real.norm_of_nonneg hM₀_nn]
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM)
  have hK'_int : IntegrableAtFilter (K' : G × G → ℂ) (𝓝 p) (μ.prod μ) :=
    (Lp.memLp K').locallyIntegrable (by norm_num) p
  have hgK'_int : IntegrableAtFilter (g • (K' : G × G → ℂ)) (𝓝 p) (μ.prod μ) := by
    obtain ⟨W, hW_nhds, hW_int⟩ := hK'_int
    exact ⟨W, hW_nhds, hW_int.bdd_smul M₀ hg_meas.aestronglyMeasurable.restrict
      (.of_forall hg_bound)⟩
  have hreg_iff : IsDPrimeRegularPoint U.prodSelf (K : G × G → ℂ) p ↔
      IsDPrimeRegularPoint U.prodSelf (K' : G × G → ℂ) p := by
    rw [isDPrimeRegularPoint_congr_nhds U.prodSelf hV_nhds hK_ae]
    exact isDPrimeRegularPoint_smul_iff_of_continuousAt U.prodSelf hg_contAt hg_ne
      hg_meas.stronglyMeasurable.stronglyMeasurableAtFilter
      (measurable_inv.comp hg_meas).stronglyMeasurable.stronglyMeasurableAtFilter
      hK'_int hgK'_int hM hM_gK'
  refine ⟨hreg_iff, ?_⟩
  rw [dPrimeSmoothening_congr_nhds U.prodSelf hV_nhds hK_ae, weightedKernelSmoothening,
    ite_eq_left ⟨hf_pos p.1, hf_pos p.2⟩]
  by_cases hreg : IsDPrimeRegularPoint U.prodSelf (K' : G × G → ℂ) p
  · rw [dPrimeSmoothening_smul_of_continuousAt hreg hg_contAt
      hg_meas.stronglyMeasurable.stronglyMeasurableAtFilter hK'_int hM, hg_p]
    rfl
  · have hnot : ¬ IsDPrimeRegularPoint U.prodSelf (g • (K' : G × G → ℂ)) p := by
      intro hg_reg
      exact hreg (hreg_iff.1 ((isDPrimeRegularPoint_congr_nhds U.prodSelf hV_nhds hK_ae).2 hg_reg))
    rw [dPrimeSmoothening_of_not_isDPrimeRegularPoint hnot,
      dPrimeSmoothening_of_not_isDPrimeRegularPoint hreg, mul_zero]

/-- For a strictly positive continuous density `f : G → ℝ`, `μ`-almost every diagonal point `(x, x)`
is directly a $D'$-regular point of `K` along `U.prodSelf`. -/
theorem ae_isDPrimeRegularPoint_diag_of_withDensity_continuous_pos
    (U : DPrimeSequence G μ) {f : G → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ x, 0 < f x)
    {T : Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) →L[ℂ]
      Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))}
    (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))}
    (hK : hilbertSchmidtIntegralCLM K = T) :
    ∀ᵐ x ∂μ, IsDPrimeRegularPoint U.prodSelf (K : G × G → ℂ) (x, x) := by
  have hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x := .of_forall fun x ↦ (hf_pos x).le
  let V := withDensityL2Isometry μ hf_cont.aemeasurable hf_nn
  let T' : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
    V.toContinuousLinearMap ∘L T ∘L ContinuousLinearMap.adjoint V.toContinuousLinearMap
  have hT'_nuc : T'.nuclearENorm ≠ ∞ := by
    simpa only [T', ContinuousLinearMap.nuclearENorm_conj_linearIsometry] using hT
  have hK' :
      hilbertSchmidtIntegralCLM (withDensityKernelL2 μ hf_cont.aemeasurable hf_nn K) = T' := by
    rw [hilbertSchmidtIntegralCLM_withDensityKernelL2, hK]
  filter_upwards [ae_dSequenceMaximalFunction_diag_lt_top_of_nuclearENorm_ne_top U hT'_nuc hK',
    ae_isDPrimeRegularPoint_diag_of_nuclearENorm_ne_top U hT'_nuc hK'] with x hM hreg
  exact (invSqrt_local_relation U hf_cont hf_pos K hM).1.2 hreg

/-- For a strictly positive continuous density `f : G → ℝ`, the direct diagonal $D'$-smoothening
`U.prodSelf.smoothening K (x, x)` agrees `μ`-almost everywhere (and hence `ν`-almost
everywhere) with `weightedKernelSmoothening`. -/
theorem dPrimeSmoothening_diag_ae_eq_weightedKernelSmoothening
    (U : DPrimeSequence G μ) {f : G → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ x, 0 < f x)
    {T : Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) →L[ℂ]
      Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))}
    (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))}
    (hK : hilbertSchmidtIntegralCLM K = T) :
    (fun x : G ↦ U.prodSelf.smoothening (K : G × G → ℂ) (x, x)) =ᵐ[μ]
      fun x : G ↦ weightedKernelSmoothening U hf_cont.aemeasurable
        (.of_forall fun y ↦ (hf_pos y).le) K (x, x) := by
  have hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x := .of_forall fun x ↦ (hf_pos x).le
  let V := withDensityL2Isometry μ hf_cont.aemeasurable hf_nn
  let T' : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
    V.toContinuousLinearMap ∘L T ∘L ContinuousLinearMap.adjoint V.toContinuousLinearMap
  have hT'_nuc : T'.nuclearENorm ≠ ∞ := by
    simpa only [T', ContinuousLinearMap.nuclearENorm_conj_linearIsometry] using hT
  have hK' :
      hilbertSchmidtIntegralCLM (withDensityKernelL2 μ hf_cont.aemeasurable hf_nn K) = T' := by
    rw [hilbertSchmidtIntegralCLM_withDensityKernelL2, hK]
  exact (ae_dSequenceMaximalFunction_diag_lt_top_of_nuclearENorm_ne_top U hT'_nuc hK').mono
    fun _ hM ↦ (invSqrt_local_relation U hf_cont hf_pos K hM).2

/-- Direct diagonal `L¹(ν)` integrability for strictly positive continuous densities `f : G → ℝ`. -/
theorem integrable_diag_dPrimeSmoothening_withDensity_of_continuous_pos
    (U : DPrimeSequence G μ) {f : G → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ x, 0 < f x)
    {T : Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) →L[ℂ]
      Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))}
    (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))}
    (hK : hilbertSchmidtIntegralCLM K = T) :
    Integrable (fun x : G ↦ U.prodSelf.smoothening (K : G × G → ℂ) (x, x))
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  have hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x := .of_forall fun x ↦ (hf_pos x).le
  have hae := (withDensity_absolutelyContinuous μ (fun x ↦ ENNReal.ofReal (f x))).ae_eq
    (dPrimeSmoothening_diag_ae_eq_weightedKernelSmoothening U hf_cont hf_pos hT hK)
  exact (integrable_diag_weightedKernelSmoothening U hf_cont.aemeasurable hf_nn hT hK).congr
    hae.symm

/-- Direct diagonal `L¹(ν)` trace-norm bound for strictly positive continuous densities `f`. -/
theorem integral_norm_diag_dPrimeSmoothening_withDensity_le_of_continuous_pos
    (U : DPrimeSequence G μ) {f : G → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ x, 0 < f x)
    {T : Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) →L[ℂ]
      Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))}
    (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))}
    (hK : hilbertSchmidtIntegralCLM K = T) :
    ∫ x : G, ‖U.prodSelf.smoothening (K : G × G → ℂ) (x, x)‖
        ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) ≤
      T.nuclearENorm.toReal := by
  have hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x := .of_forall fun x ↦ (hf_pos x).le
  have hae := (withDensity_absolutelyContinuous μ (fun x ↦ ENNReal.ofReal (f x))).ae_eq
    (dPrimeSmoothening_diag_ae_eq_weightedKernelSmoothening U hf_cont hf_pos hT hK)
  have heq : ∫ x : G, ‖U.prodSelf.smoothening (K : G × G → ℂ) (x, x)‖
        ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) =
      ∫ x : G, ‖weightedKernelSmoothening U hf_cont.aemeasurable hf_nn K (x, x)‖
        ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) :=
    integral_congr_ae (hae.mono fun _ hx ↦ congrArg (‖·‖) hx)
  rw [heq]
  exact integral_norm_diag_weightedKernelSmoothening_le U hf_cont.aemeasurable hf_nn hT hK

/-- **Direct weighted Brislawn trace formula** for strictly positive continuous densities `f`:
`T.operatorTrace = ∫ x, U.prodSelf.smoothening K (x, x) ∂(μ.withDensity (ofReal ∘ f))`. -/
theorem operatorTrace_eq_integral_diag_dPrimeSmoothening_withDensity_of_continuous_pos
    (U : DPrimeSequence G μ) {f : G → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ x, 0 < f x)
    {T : Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) →L[ℂ]
      Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))}
    (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))}
    (hK : hilbertSchmidtIntegralCLM K = T) :
    T.operatorTrace =
      ∫ x : G, U.prodSelf.smoothening (K : G × G → ℂ) (x, x)
        ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  have hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x := .of_forall fun x ↦ (hf_pos x).le
  have hae := (withDensity_absolutelyContinuous μ (fun x ↦ ENNReal.ofReal (f x))).ae_eq
    (dPrimeSmoothening_diag_ae_eq_weightedKernelSmoothening U hf_cont hf_pos hT hK)
  rw [operatorTrace_eq_integral_diag_weightedKernelSmoothening U hf_cont.aemeasurable hf_nn hT hK]
  exact integral_congr_ae hae.symm

/-- **Direct weighted Brislawn `L∞`-multiplier trace formula** for strictly positive continuous
densities `f`: for every `ρ : Lp ℂ ∞ (μ.withDensity (ofReal ∘ f))`,
`(Lp.mulOp ρ ∘L T).operatorTrace = ∫ x, ρ x * U.prodSelf.smoothening K (x, x) ∂ν`. -/
theorem operatorTrace_mulOp_eq_integral_diag_dPrimeSmoothening_withDensity_of_continuous_pos
    (U : DPrimeSequence G μ) {f : G → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ x, 0 < f x)
    {T : Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) →L[ℂ]
      Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))}
    (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))}
    (hK : hilbertSchmidtIntegralCLM K = T)
    (ρ : Lp ℂ ∞ (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))) :
    Integrable (fun x : G ↦ ρ x * U.prodSelf.smoothening (K : G × G → ℂ) (x, x))
        (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) ∧
    (Lp.mulOp ρ ∘L T).operatorTrace =
      ∫ x : G, ρ x * U.prodSelf.smoothening (K : G × G → ℂ) (x, x)
        ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  have hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x := .of_forall fun x ↦ (hf_pos x).le
  have hae := (withDensity_absolutelyContinuous μ (fun x ↦ ENNReal.ofReal (f x))).ae_eq
    (dPrimeSmoothening_diag_ae_eq_weightedKernelSmoothening U hf_cont hf_pos hT hK)
  have hmul := operatorTrace_mulOp_eq_integral_diag_weightedKernelSmoothening U
    hf_cont.aemeasurable hf_nn hT hK ρ
  have hae_mul : (fun x : G ↦ ρ x * weightedKernelSmoothening U hf_cont.aemeasurable hf_nn K (x, x))
      =ᵐ[μ.withDensity (fun x ↦ ENNReal.ofReal (f x))]
      fun x : G ↦ ρ x * U.prodSelf.smoothening (K : G × G → ℂ) (x, x) :=
    hae.symm.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx]
  exact ⟨hmul.1.congr hae_mul, hmul.2.trans (integral_congr_ae hae_mul)⟩

end ContinuousPositiveDensity

/-! ### 4. Continuous-kernel specialization for arbitrary subordinate Radon measures -/

private lemma smul_prodSelf_sets_eq {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {μ : Measure G} [SFinite μ] (U : DPrimeSequence G μ) (x y : G) (k : ℕ) :
    (x, y) • U.prodSelf.sets k = (x • U.sets k) ×ˢ (y • U.sets k) := by
  rw [DPrimeSequence.prodSelf_sets]
  ext ⟨a, b⟩
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, hab⟩; cases hab; exact ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
  · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩; exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩

section ContinuousKernelWithDensity

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsLocallyFiniteMeasure μ] [μ.IsMulLeftInvariant]

/-- If an `L²(ν ⊗ ν)` kernel `K` on a subordinate Radon measure `ν = μ.withDensity (ofReal ∘ f)`
(`f ∈ L¹_loc(μ)`, `f ≥ 0` a.e.) agrees `(ν ⊗ ν)`-almost everywhere with a continuous function
`k₀ : G × G → ℂ`, then `weightedKernelSmoothening` agrees `ν`-almost everywhere on the diagonal
with `x ↦ k₀ (x, x)`. -/
theorem weightedKernelSmoothening_diag_ae_eq_of_continuous (U : DPrimeSequence G μ) {f : G → ℝ}
    (hf_loc : LocallyIntegrable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    {K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))}
    {k₀ : G × G → ℂ} (hk₀_cont : Continuous k₀)
    (hk₀_ae : (K : G × G → ℂ) =ᵐ[(μ.withDensity
        (fun x ↦ ENNReal.ofReal (f x))).prod
          (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))] k₀) :
    (fun x : G ↦ weightedKernelSmoothening U hf_loc.aestronglyMeasurable.aemeasurable
        hf_nn K (x, x)) =ᵐ[μ.withDensity (fun x ↦ ENNReal.ofReal (f x))]
      fun x : G ↦ k₀ (x, x) := by
  have hf_meas : AEMeasurable f μ := hf_loc.aestronglyMeasurable.aemeasurable
  let K' := withDensityKernelL2 μ hf_meas hf_nn K
  let s : G → ℂ := fun x ↦ (Real.sqrt (f x) : ℂ)
  have hs_aem : AEStronglyMeasurable s μ :=
    ((Complex.continuous_ofReal.measurable.comp Real.continuous_sqrt.measurable).comp_aemeasurable
      hf_meas).aestronglyMeasurable
  obtain ⟨u, hu_open, hu_univ, hu_int⟩ := hf_loc.exists_nat_integrableOn
  let sn : ℕ → G → ℂ := fun n ↦ (u n).indicator s
  have hsn_memLp (n : ℕ) : MemLp (sn n) 2 μ := by
    have hsm : AEStronglyMeasurable (sn n) μ := hs_aem.indicator (hu_open n).measurableSet
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hsm]
    simp only [ENNReal.toReal_ofNat]
    have hle : ∫⁻ x, ‖sn n x‖ₑ ^ (2 : ℝ) ∂μ ≤ ∫⁻ x in u n, ‖f x‖ₑ ∂μ := by
      rw [← lintegral_indicator (hu_open n).measurableSet]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ u n
      · rw [Set.indicator_of_mem hx, show sn n x = (Real.sqrt (f x) : ℂ) from
          Set.indicator_of_mem hx s]
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← ofReal_norm,
          Real.norm_eq_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hfx : 0 ≤ f x
        · rw [Real.sq_sqrt hfx]; exact le_abs_self (f x)
        · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hfx), zero_pow two_ne_zero]
          exact abs_nonneg _
      · rw [Set.indicator_of_notMem hx, show sn n x = 0 from Set.indicator_of_notMem hx s,
          eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
    have hfin : (∫⁻ x in u n, ‖f x‖ₑ ∂μ) ^ (1 / (2 : ℝ)) < ∞ :=
      ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hu_int n).2.ne
    exact (ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_lt hfin
  have hsn_max : ∀ᵐ x ∂μ, ∀ n : ℕ, dSequenceMaximalFunction U.toDSequence (sn n) x < ⊤ :=
    ae_all_iff.2 fun n ↦ ae_dSequenceMaximalFunction_lt_top_of_memLp U.toDSequence
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (hsn_memLp n)
  have hsn_diff : ∀ᵐ x ∂μ, ∀ n : ℕ,
      Tendsto (fun k : ℕ ↦ ⨍ y in x • U.sets k, sn n y ∂μ) atTop (𝓝 (sn n x)) :=
    ae_all_iff.2 fun n ↦ ae_tendsto_setAverage_dPrimeSequence U
      ((hsn_memLp n).locallyIntegrable (by norm_num))
  have hK'_eq : (K' : G × G → ℂ) =ᵐ[μ.prod μ] fun p : G × G ↦ k₀ p * (s p.1 * s p.2) := by
    have hprod : (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
        (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) =
        (μ.prod μ).withDensity
          (fun p : G × G ↦ ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2)) :=
      prod_withDensity₀ hf_meas.ennreal_ofReal hf_meas.ennreal_ofReal
    let Kf : G × G → ℂ := K
    have hk₀_prod : ∀ᵐ p ∂(μ.prod μ).withDensity
        (fun p : G × G ↦ ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2)),
        Kf p = k₀ p := hprod ▸ hk₀_ae
    have hk₀_μ := (ae_withDensity_iff' (aemeasurable_prod_ofReal hf_meas)).1 hk₀_prod
    filter_upwards [coeFn_withDensityKernelL2 hf_meas hf_nn K, hk₀_μ] with p hK'p hkp
    rw [hK'p]
    by_cases hf1 : 0 < f p.1
    · by_cases hf2 : 0 < f p.2
      · have hkp' : K p = k₀ p :=
          hkp (mul_ne_zero (ENNReal.ofReal_pos.2 hf1).ne' (ENNReal.ofReal_pos.2 hf2).ne')
        rw [hkp']
        dsimp only [s]; ring
      · simp [s, Real.sqrt_eq_zero_of_nonpos (not_lt.1 hf2)]
    · simp [s, Real.sqrt_eq_zero_of_nonpos (not_lt.1 hf1)]
  rw [EventuallyEq, ae_withDensity_iff' hf_meas.ennreal_ofReal]
  filter_upwards [hf_nn, hsn_max, hsn_diff] with x hfx_nn hx_max hx_diff hfx_ne
  have hfx_pos : 0 < f x := ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hfx_ne)
  obtain ⟨n, hxn⟩ : ∃ n, x ∈ u n := by simpa only [← hu_univ, mem_iUnion] using mem_univ x
  let V : Set (G × G) := u n ×ˢ u n
  have hV_nhds : V ∈ 𝓝 (x, x) := ((hu_open n).prod (hu_open n)).mem_nhds ⟨hxn, hxn⟩
  let gn : G × G → ℂ := fun p ↦ sn n p.1 * sn n p.2
  have hK'_V : (K' : G × G → ℂ) =ᵐ[(μ.prod μ).restrict V] k₀ • gn := by
    filter_upwards [ae_restrict_of_ae hK'_eq,
      ae_restrict_mem ((hu_open n).measurableSet.prod (hu_open n).measurableSet)] with p hp hpV
    rw [hp]
    change k₀ p * (s p.1 * s p.2) = k₀ p * (sn n p.1 * sn n p.2)
    rw [show sn n p.1 = s p.1 from Set.indicator_of_mem hpV.1 s,
      show sn n p.2 = s p.2 from Set.indicator_of_mem hpV.2 s]
  have hgn_lim : Tendsto (fun k : ℕ ↦ ⨍ p in (x, x) • U.prodSelf.sets k, gn p ∂(μ.prod μ))
      atTop (𝓝 (f x : ℂ)) := by
    have hprod_lim : Tendsto
        (fun k : ℕ ↦ (⨍ a in x • U.sets k, sn n a ∂μ) * (⨍ b in x • U.sets k, sn n b ∂μ))
        atTop (𝓝 (sn n x * sn n x)) :=
      (hx_diff n).mul (hx_diff n)
    have hval : sn n x * sn n x = (f x : ℂ) := by
      rw [show sn n x = (Real.sqrt (f x) : ℂ) from Set.indicator_of_mem hxn s,
        ← Complex.ofReal_mul, Real.mul_self_sqrt hfx_nn]
    rw [hval] at hprod_lim
    refine hprod_lim.congr fun k ↦ ?_
    rw [smul_prodSelf_sets_eq]
    simp only [setAverage_eq]
    change ((μ.real (x • U.sets k))⁻¹ • ∫ a in x • U.sets k, sn n a ∂μ) *
        ((μ.real (x • U.sets k))⁻¹ • ∫ b in x • U.sets k, sn n b ∂μ) =
      ((μ.prod μ).real ((x • U.sets k) ×ˢ (x • U.sets k)))⁻¹ •
        ∫ p in (x • U.sets k) ×ˢ (x • U.sets k), sn n p.1 * sn n p.2 ∂μ.prod μ
    rw [setIntegral_prod_mul (sn n) (sn n)]
    simp only [measureReal_def, Complex.real_smul, Measure.prod_prod, ENNReal.toReal_mul]
    push_cast
    ring
  have hgn_max : dSequenceMaximalFunction U.prodSelf.toDSequence gn (x, x) < ⊤ := by
    have hle : dSequenceMaximalFunction U.prodSelf.toDSequence gn (x, x) ≤
        dSequenceMaximalFunction U.toDSequence (sn n) x *
          dSequenceMaximalFunction U.toDSequence (sn n) x := by
      refine dSequenceMaximalFunction_le fun k ↦ ?_
      change ⨍⁻ p in (x, x) • U.prodSelf.sets k, ‖sn n p.1 * sn n p.2‖ₑ ∂(μ.prod μ) ≤ _
      rw [smul_prodSelf_sets_eq, setLAverage_eq, Measure.prod_prod, ← Measure.prod_restrict]
      have hmul_en : (fun p : G × G ↦ ‖sn n p.1 * sn n p.2‖ₑ) =
          fun p ↦ ‖sn n p.1‖ₑ * ‖sn n p.2‖ₑ := funext fun p ↦ eNorm_mul _ _
      rw [hmul_en, lintegral_prod_mul (hsn_memLp n).aestronglyMeasurable.restrict.eNorm
          (hsn_memLp n).aestronglyMeasurable.restrict.eNorm,
        ENNReal.div_eq_inv_mul, ENNReal.mul_inv
          (Or.inl (by rw [U.measure_smul x k]; exact U.measure_ne_zero k))
          (Or.inl (by rw [U.measure_smul x k]; exact U.measure_ne_top k))]
      calc ((μ (x • U.sets k))⁻¹ * (μ (x • U.sets k))⁻¹) *
              ((∫⁻ a in x • U.sets k, ‖sn n a‖ₑ ∂μ) * ∫⁻ b in x • U.sets k, ‖sn n b‖ₑ ∂μ)
          = ((∫⁻ a in x • U.sets k, ‖sn n a‖ₑ ∂μ) / μ (x • U.sets k)) *
              ((∫⁻ b in x • U.sets k, ‖sn n b‖ₑ ∂μ) / μ (x • U.sets k)) := by
            rw [ENNReal.div_eq_inv_mul]
            ring
        _ = (⨍⁻ a in x • U.sets k, ‖sn n a‖ₑ ∂μ) * (⨍⁻ b in x • U.sets k, ‖sn n b‖ₑ ∂μ) := by
            rw [setLAverage_eq]
        _ ≤ dSequenceMaximalFunction U.toDSequence (sn n) x *
              dSequenceMaximalFunction U.toDSequence (sn n) x :=
            mul_le_mul' (setLAverage_le_dSequenceMaximalFunction U.toDSequence (sn n) x k)
              (setLAverage_le_dSequenceMaximalFunction U.toDSequence (sn n) x k)
    exact hle.trans_lt (ENNReal.mul_lt_top (hx_max n) (hx_max n))
  have hgn_int : IntegrableAtFilter gn (𝓝 (x, x)) (μ.prod μ) :=
    ((hsn_memLp n).mul_prod (hsn_memLp n)).locallyIntegrable (by norm_num) (x, x)
  have hsm_eq : U.prodSelf.smoothening (K' : G × G → ℂ) (x, x) = k₀ (x, x) * (f x : ℂ) := by
    rw [dPrimeSmoothening_congr_nhds U.prodSelf hV_nhds hK'_V,
      dPrimeSmoothening_smul_of_continuousAt hgn_lim.isDPrimeRegularPoint hk₀_cont.continuousAt
        hk₀_cont.stronglyMeasurable.stronglyMeasurableAtFilter hgn_int hgn_max,
      hgn_lim.dPrimeSmoothening_eq, smul_eq_mul]
  rw [weightedKernelSmoothening_diag, ite_eq_left hfx_pos, hsm_eq, mul_comm (k₀ (x, x)),
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hfx_pos.ne')]

/-- Continuous-kernel diagonal integrability for an arbitrary subordinate Radon measure
`ν = μ.withDensity (fun x ↦ ENNReal.ofReal (f x))`. -/
theorem integrable_diag_of_continuous_kernel_withDensity (U : DPrimeSequence G μ) {f : G → ℝ}
    (hf_loc : LocallyIntegrable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    {T : Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) →L[ℂ]
      Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))}
    (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))}
    (hK : hilbertSchmidtIntegralCLM K = T)
    {k₀ : G × G → ℂ} (hk₀_cont : Continuous k₀)
    (hk₀_ae : (K : G × G → ℂ) =ᵐ[(μ.withDensity
        (fun x ↦ ENNReal.ofReal (f x))).prod
          (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))] k₀) :
    Integrable (fun x : G ↦ k₀ (x, x)) (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) :=
  (integrable_diag_weightedKernelSmoothening U hf_loc.aestronglyMeasurable.aemeasurable
    hf_nn hT hK).congr
    (weightedKernelSmoothening_diag_ae_eq_of_continuous U hf_loc hf_nn hk₀_cont hk₀_ae)

/-- Sharp `L¹(ν)` trace-norm bound for a continuous kernel on an arbitrary subordinate Radon
measure `ν = μ.withDensity (fun x ↦ ENNReal.ofReal (f x))`. -/
theorem integral_norm_diag_le_of_continuous_kernel_withDensity (U : DPrimeSequence G μ)
    {f : G → ℝ} (hf_loc : LocallyIntegrable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    {T : Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) →L[ℂ]
      Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))}
    (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))}
    (hK : hilbertSchmidtIntegralCLM K = T)
    {k₀ : G × G → ℂ} (hk₀_cont : Continuous k₀)
    (hk₀_ae : (K : G × G → ℂ) =ᵐ[(μ.withDensity
        (fun x ↦ ENNReal.ofReal (f x))).prod
          (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))] k₀) :
    ∫ x : G, ‖k₀ (x, x)‖ ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) ≤
      T.nuclearENorm.toReal := by
  have hae := weightedKernelSmoothening_diag_ae_eq_of_continuous U hf_loc hf_nn hk₀_cont hk₀_ae
  have heq : ∫ x : G, ‖k₀ (x, x)‖ ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) =
      ∫ x : G, ‖weightedKernelSmoothening U hf_loc.aestronglyMeasurable.aemeasurable hf_nn K (x, x)‖
        ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) :=
    integral_congr_ae (hae.symm.mono fun _ hx ↦ congrArg (‖·‖) hx)
  rw [heq]
  exact integral_norm_diag_weightedKernelSmoothening_le U
    hf_loc.aestronglyMeasurable.aemeasurable hf_nn hT hK

/-- **Continuous-kernel trace formula for subordinate Radon measures**:
`T.operatorTrace = ∫ x, k₀ (x, x) ∂(μ.withDensity (ofReal ∘ f))`. -/
theorem operatorTrace_eq_integral_diag_of_continuous_kernel_withDensity (U : DPrimeSequence G μ)
    {f : G → ℝ} (hf_loc : LocallyIntegrable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    {T : Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) →L[ℂ]
      Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))}
    (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))}
    (hK : hilbertSchmidtIntegralCLM K = T)
    {k₀ : G × G → ℂ} (hk₀_cont : Continuous k₀)
    (hk₀_ae : (K : G × G → ℂ) =ᵐ[(μ.withDensity
        (fun x ↦ ENNReal.ofReal (f x))).prod
          (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))] k₀) :
    T.operatorTrace =
      ∫ x : G, k₀ (x, x) ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  have hae := weightedKernelSmoothening_diag_ae_eq_of_continuous U hf_loc hf_nn hk₀_cont hk₀_ae
  rw [operatorTrace_eq_integral_diag_weightedKernelSmoothening U
    hf_loc.aestronglyMeasurable.aemeasurable hf_nn hT hK]
  exact integral_congr_ae hae

/-- **Continuous-kernel `L∞`-multiplier trace formula for subordinate Radon measures**:
for every `ρ : Lp ℂ ∞ (μ.withDensity (ofReal ∘ f))`,
`(Lp.mulOp ρ ∘L T).operatorTrace = ∫ x, ρ x * k₀ (x, x) ∂(μ.withDensity (ofReal ∘ f))`. -/
theorem operatorTrace_mulOp_eq_integral_diag_of_continuous_kernel_withDensity
    (U : DPrimeSequence G μ) {f : G → ℝ} (hf_loc : LocallyIntegrable f μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    {T : Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) →L[ℂ]
      Lp ℂ 2 (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))}
    (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 ((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))}
    (hK : hilbertSchmidtIntegralCLM K = T)
    {k₀ : G × G → ℂ} (hk₀_cont : Continuous k₀)
    (hk₀_ae : (K : G × G → ℂ) =ᵐ[(μ.withDensity
        (fun x ↦ ENNReal.ofReal (f x))).prod
          (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))] k₀)
    (ρ : Lp ℂ ∞ (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))) :
    Integrable (fun x : G ↦ ρ x * k₀ (x, x)) (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) ∧
    (Lp.mulOp ρ ∘L T).operatorTrace =
      ∫ x : G, ρ x * k₀ (x, x) ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  have hae := weightedKernelSmoothening_diag_ae_eq_of_continuous U hf_loc hf_nn hk₀_cont hk₀_ae
  have hmul := operatorTrace_mulOp_eq_integral_diag_weightedKernelSmoothening U
    hf_loc.aestronglyMeasurable.aemeasurable hf_nn hT hK ρ
  have hae_mul : (fun x : G ↦
      ρ x * weightedKernelSmoothening U hf_loc.aestronglyMeasurable.aemeasurable
        hf_nn K (x, x)) =ᵐ[μ.withDensity (fun x ↦ ENNReal.ofReal (f x))]
      fun x : G ↦ ρ x * k₀ (x, x) :=
    hae.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx]
  exact ⟨hmul.1.congr hae_mul, hmul.2.trans (integral_congr_ae hae_mul)⟩

end ContinuousKernelWithDensity

end MeasureTheory
