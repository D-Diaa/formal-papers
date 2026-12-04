module

public import PaperLib.Probability.FiltrationEnlargement.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Time-Changed Lévy Random Measures, Jump-Diffusion `L²` Spaces, and Information Flows

Foundational measure-theoretic and `L²` Hilbert-space structures for time-changed Lévy martingale
random measures on `[0, T] × ℝ` driven by absolutely continuous random time changes
`(lamB, lamH)`:

1. **Jump-diffusion spatial Hilbert space**: `ProbabilityTheory.jumpDiffusionMeasure`
   (`ν₀ = δ₀ + ν|_{{0}ᶜ}`) and `ProbabilityTheory.JumpDiffusionSpace ν` (`Lp ℝ 2 ν₀`), together
   with the inner-product decomposition `ProbabilityTheory.inner_jumpDiffusionSpace_eq` and
   Riesz gradient `ProbabilityTheory.jumpDiffusionRieszGrad`.
2. **Time-change random measure kernel and product measure**: `ProbabilityTheory.timeChangeKernelB`,
   `ProbabilityTheory.timeChangeKernelH`, `ProbabilityTheory.timeChangeKernel`, and
   `ProbabilityTheory.timeChangeProdMeasure`, plus Fubini–Tonelli integral decompositions.
3. **Time-change and enlarged filtrations and predictable `L²` spaces**:
   `ProbabilityTheory.timeChangeSigmaAlgebra`, `ProbabilityTheory.rawRandomMeasureFiltration`,
   `ProbabilityTheory.elementaryPredictableSet`, and `ProbabilityTheory.predictableL2Submodule`.
4. **Time-changed Lévy martingale random measures**: `ProbabilityTheory.IsTimeChangedLevyMeasure`
   characterized by adaptedness, horizon support, finite additivity, and conditional
   Lévy–Khintchine characteristic functional given `ℱ^Λ`.

## Main declarations

* `ProbabilityTheory.jumpDiffusionMeasure`, `ProbabilityTheory.sigmaFinite_jumpDiffusionMeasure`,
  `ProbabilityTheory.JumpDiffusionSpace`, `ProbabilityTheory.integral_jumpDiffusionMeasure`,
  `ProbabilityTheory.inner_jumpDiffusionSpace_eq`, `ProbabilityTheory.jumpDiffusionRieszGrad`,
  `ProbabilityTheory.jumpDiffusionRieszGrad_apply`
* `ProbabilityTheory.timeChangeKernelWeight`, `ProbabilityTheory.timeChangeKernelB`,
  `ProbabilityTheory.timeChangeKernelH`, `ProbabilityTheory.timeChangeKernel`,
  `ProbabilityTheory.timeChangeProdMeasure`, `ProbabilityTheory.timeChangeKernel_eq_add`,
  `ProbabilityTheory.timeChangeProdMeasure_apply_prod`
* `ProbabilityTheory.timeChangeSigmaAlgebra`, `ProbabilityTheory.rawRandomMeasureFiltration`,
  `ProbabilityTheory.timeChangeSigmaAlgebra_le`,
  `ProbabilityTheory.timeChangeSigmaAlgebra_le_initiallyEnlarged`,
  `ProbabilityTheory.elementaryPredictableSet`, `ProbabilityTheory.predictableL2Submodule`
* `ProbabilityTheory.IsTimeChangedLevyMeasure`, `ProbabilityTheory.isTimeChangedLevyMeasure_iff`
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasurableSpace MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Jump-diffusion spatial measure and Hilbert space -/

section JumpDiffusionSpace

/-- The jump-diffusion spatial measure `ν₀ = δ₀ + ν|_{{0}ᶜ}` on `ℝ` combining unit point mass
at `0` (the continuous Brownian component) with the Lévy jump measure `ν` restricted to
`{0}ᶜ`. -/
def jumpDiffusionMeasure (ν : Measure ℝ) : Measure ℝ :=
  Measure.dirac 0 + ν.restrict ({(0 : ℝ)}ᶜ)

theorem jumpDiffusionMeasure_def (ν : Measure ℝ) :
    jumpDiffusionMeasure ν = Measure.dirac 0 + ν.restrict ({(0 : ℝ)}ᶜ) := rfl

/-- If `ν` is `σ`-finite on `ℝ`, then `jumpDiffusionMeasure ν` is `σ`-finite. -/
theorem sigmaFinite_jumpDiffusionMeasure (ν : Measure ℝ) [SigmaFinite ν] :
    SigmaFinite (jumpDiffusionMeasure ν) := by
  rw [jumpDiffusionMeasure_def]
  infer_instance

/-- The jump-diffusion spatial Hilbert space `ℒ = L²(ℝ, δ₀ + ν|_{{0}ᶜ})`. -/
abbrev JumpDiffusionSpace (ν : Measure ℝ) : Type :=
  Lp ℝ 2 (jumpDiffusionMeasure ν)

/-- Restricting `jumpDiffusionMeasure ν` to `{0}` yields `Measure.dirac 0`. -/
theorem jumpDiffusionMeasure_restrict_singleton_zero (ν : Measure ℝ) :
    (jumpDiffusionMeasure ν).restrict ({(0 : ℝ)}) = Measure.dirac 0 := by
  ext s hs
  simp [jumpDiffusionMeasure_def]

/-- Restricting `jumpDiffusionMeasure ν` to `{0}ᶜ` yields `ν.restrict {0}ᶜ`. -/
theorem jumpDiffusionMeasure_restrict_compl_zero (ν : Measure ℝ) :
    (jumpDiffusionMeasure ν).restrict ({(0 : ℝ)}ᶜ) = ν.restrict ({(0 : ℝ)}ᶜ) := by
  ext s hs
  simp [jumpDiffusionMeasure_def, Measure.restrict_apply hs]

/-- Integral decomposition against `jumpDiffusionMeasure ν` into the atom at `0` and the jump
integral over `{0}ᶜ`. -/
theorem integral_jumpDiffusionMeasure {ν : Measure ℝ} {f : ℝ → ℝ}
    (hf : Integrable f (jumpDiffusionMeasure ν)) :
    ∫ z, f z ∂(jumpDiffusionMeasure ν) = f 0 + ∫ z in ({(0 : ℝ)}ᶜ), f z ∂ν := by
  have h0 : MeasurableSet ({(0 : ℝ)}) := measurableSet_singleton 0
  rw [← integral_add_compl h0 hf, jumpDiffusionMeasure_restrict_singleton_zero,
    jumpDiffusionMeasure_restrict_compl_zero, integral_dirac]

private lemma lp_two_inner_eq {μ : Measure ℝ} (φ ψ : Lp ℝ 2 μ) :
    ⟪φ, ψ⟫_ℝ = ∫ z, φ z * ψ z ∂μ := by
  rw [L2.inner_def]
  simp [mul_comm]

/-- Inner product splitting on `JumpDiffusionSpace ν` into the diffusion coordinate at `0` and
the `L²(ν|_{{0}ᶜ})` jump inner product. -/
theorem inner_jumpDiffusionSpace_eq {ν : Measure ℝ}
    (φ ψ : JumpDiffusionSpace ν) :
    ⟪φ, ψ⟫_ℝ = φ 0 * ψ 0 + ∫ z in ({(0 : ℝ)}ᶜ), φ z * ψ z ∂ν := by
  rw [lp_two_inner_eq φ ψ]
  have hint : Integrable (fun z ↦ (φ : ℝ → ℝ) z * (ψ : ℝ → ℝ) z) (jumpDiffusionMeasure ν) :=
    (Lp.memLp φ).integrable_mul (Lp.memLp ψ)
  exact integral_jumpDiffusionMeasure hint

/-- Riesz gradient `∇_ℒ L ∈ JumpDiffusionSpace ν` representing a continuous linear functional
`L : JumpDiffusionSpace ν →L[ℝ] ℝ`. -/
def jumpDiffusionRieszGrad {ν : Measure ℝ} [SigmaFinite ν]
    (L : JumpDiffusionSpace ν →L[ℝ] ℝ) : JumpDiffusionSpace ν :=
  have : SigmaFinite (jumpDiffusionMeasure ν) := sigmaFinite_jumpDiffusionMeasure ν
  (InnerProductSpace.toDual ℝ (JumpDiffusionSpace ν)).symm L

/-- Riesz representation identity expanding `L φ` along the diffusion coordinate at `0` and the
jump integral over `{0}ᶜ`. -/
theorem jumpDiffusionRieszGrad_apply {ν : Measure ℝ} [SigmaFinite ν]
    (L : JumpDiffusionSpace ν →L[ℝ] ℝ) (φ : JumpDiffusionSpace ν) :
    L φ = (jumpDiffusionRieszGrad L) 0 * φ 0 +
      ∫ z in ({(0 : ℝ)}ᶜ), (jumpDiffusionRieszGrad L) z * φ z ∂ν := by
  have : SigmaFinite (jumpDiffusionMeasure ν) := sigmaFinite_jumpDiffusionMeasure ν
  have hdual : ⟪jumpDiffusionRieszGrad L, φ⟫_ℝ = L φ := by
    simp [jumpDiffusionRieszGrad, InnerProductSpace.toDual_symm_apply]
  rw [← hdual, inner_jumpDiffusionSpace_eq]

end JumpDiffusionSpace

/-! ### 2. Time-change random measure kernel and product measure -/

section TimeChangeKernel

variable {Ω : Type*}

/-- Extended-nonnegative Radon–Nikodym weight `w_λ(ω, (t, z))` equal to `lamB(t, ω)` on `z = 0`
and `lamH(t, ω)` on `z ≠ 0`. -/
def timeChangeKernelWeight (lamB lamH : ℝ → Ω → ℝ) (p : Ω × (ℝ × ℝ)) : ℝ≥0∞ :=
  if p.2.2 = 0 then ENNReal.ofReal (lamB p.2.1 p.1) else ENNReal.ofReal (lamH p.2.1 p.1)

theorem timeChangeKernelWeight_def (lamB lamH : ℝ → Ω → ℝ) (p : Ω × (ℝ × ℝ)) :
    timeChangeKernelWeight lamB lamH p =
      if p.2.2 = 0 then ENNReal.ofReal (lamB p.2.1 p.1) else ENNReal.ofReal (lamH p.2.1 p.1) := rfl

@[simp, grind =]
theorem timeChangeKernelWeight_zero (lamB lamH : ℝ → Ω → ℝ) (ω : Ω) (t : ℝ) :
    timeChangeKernelWeight lamB lamH (ω, (t, 0)) = ENNReal.ofReal (lamB t ω) := by
  simp [timeChangeKernelWeight]

@[simp, grind =]
theorem timeChangeKernelWeight_of_ne_zero (lamB lamH : ℝ → Ω → ℝ) (ω : Ω) (t : ℝ) {z : ℝ}
    (hz : z ≠ 0) :
    timeChangeKernelWeight lamB lamH (ω, (t, z)) = ENNReal.ofReal (lamH t ω) := by
  simp [timeChangeKernelWeight, hz]

theorem timeChangeKernelWeight_ne_top (lamB lamH : ℝ → Ω → ℝ) (p : Ω × (ℝ × ℝ)) :
    timeChangeKernelWeight lamB lamH p ≠ ⊤ := by
  by_cases hz : p.2.2 = 0 <;> simp [timeChangeKernelWeight, hz]

theorem timeChangeKernelWeight_eq_coe_nnreal (lamB lamH : ℝ → Ω → ℝ) :
    timeChangeKernelWeight lamB lamH = fun p ↦
      ((if p.2.2 = 0 then (lamB p.2.1 p.1).toNNReal else (lamH p.2.1 p.1).toNNReal : ℝ≥0) :
        ℝ≥0∞) := by
  ext p
  by_cases hz : p.2.2 = 0 <;> simp [timeChangeKernelWeight, hz] <;> rfl

/-- Diffusion (`z = 0`) component `Λ_B(ω)` of the time-change random measure kernel on
`(0, T] × ℝ`. -/
def timeChangeKernelB (T : ℝ) (lamB : ℝ → Ω → ℝ) (ω : Ω) : Measure (ℝ × ℝ) :=
  ((volume.restrict (Ioc 0 T)).withDensity (fun t ↦ ENNReal.ofReal (lamB t ω))).prod
    (Measure.dirac 0)

theorem timeChangeKernelB_def (T : ℝ) (lamB : ℝ → Ω → ℝ) (ω : Ω) :
    timeChangeKernelB T lamB ω =
      ((volume.restrict (Ioc 0 T)).withDensity (fun t ↦ ENNReal.ofReal (lamB t ω))).prod
        (Measure.dirac 0) := rfl

/-- Jump (`z ≠ 0`) component `Λ_H(ω)` of the time-change random measure kernel on
`(0, T] × ℝ`. -/
def timeChangeKernelH (T : ℝ) (lamH : ℝ → Ω → ℝ) (ν : Measure ℝ) (ω : Ω) : Measure (ℝ × ℝ) :=
  ((volume.restrict (Ioc 0 T)).withDensity (fun t ↦ ENNReal.ofReal (lamH t ω))).prod
    (ν.restrict ({(0 : ℝ)}ᶜ))

theorem timeChangeKernelH_def (T : ℝ) (lamH : ℝ → Ω → ℝ) (ν : Measure ℝ) (ω : Ω) :
    timeChangeKernelH T lamH ν ω =
      ((volume.restrict (Ioc 0 T)).withDensity (fun t ↦ ENNReal.ofReal (lamH t ω))).prod
        (ν.restrict ({(0 : ℝ)}ᶜ)) := rfl

/-- Full time-change random measure kernel `Λ(ω)` on `ℝ × ℝ`, defined as the density-weighted
measure `((volume.restrict (Ioc 0 T)).prod (jumpDiffusionMeasure ν)).withDensity (w_λ ω)`. -/
def timeChangeKernel (T : ℝ) (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ) (ω : Ω) : Measure (ℝ × ℝ) :=
  ((volume.restrict (Ioc 0 T)).prod (jumpDiffusionMeasure ν)).withDensity
    (fun tz ↦ timeChangeKernelWeight lamB lamH (ω, tz))

theorem timeChangeKernel_def (T : ℝ) (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ) (ω : Ω) :
    timeChangeKernel T lamB lamH ν ω =
      ((volume.restrict (Ioc 0 T)).prod (jumpDiffusionMeasure ν)).withDensity
        (fun tz ↦ timeChangeKernelWeight lamB lamH (ω, tz)) := rfl

/-- Joint `s`-finite product measure `P ⊗ Λ` on `Ω × (ℝ × ℝ)` induced by the time-change
random measure kernel. -/
def timeChangeProdMeasure {mΩ : MeasurableSpace Ω} (P : Measure Ω) (T : ℝ)
    (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ) : Measure (Ω × (ℝ × ℝ)) :=
  (P.prod ((volume.restrict (Ioc 0 T)).prod (jumpDiffusionMeasure ν))).withDensity
    (timeChangeKernelWeight lamB lamH)

theorem timeChangeProdMeasure_def {mΩ : MeasurableSpace Ω} (P : Measure Ω) (T : ℝ)
    (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ) :
    timeChangeProdMeasure P T lamB lamH ν =
      (P.prod ((volume.restrict (Ioc 0 T)).prod (jumpDiffusionMeasure ν))).withDensity
        (timeChangeKernelWeight lamB lamH) := rfl

/-- `timeChangeProdMeasure` is `σ`-finite whenever `P` and `ν` are `σ`-finite. -/
theorem sigmaFinite_timeChangeProdMeasure {mΩ : MeasurableSpace Ω} (P : Measure Ω) [SigmaFinite P]
    (T : ℝ) (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ) [SigmaFinite ν] :
    SigmaFinite (timeChangeProdMeasure P T lamB lamH ν) := by
  have : SigmaFinite (jumpDiffusionMeasure ν) := sigmaFinite_jumpDiffusionMeasure ν
  rw [timeChangeProdMeasure_def, timeChangeKernelWeight_eq_coe_nnreal]
  infer_instance

/-- Splitting `timeChangeKernel` into its diffusion (`timeChangeKernelB`) and jump
(`timeChangeKernelH`) components. -/
theorem timeChangeKernel_eq_add {T : ℝ} {lamB lamH : ℝ → Ω → ℝ} {ν : Measure ℝ} [SigmaFinite ν]
    {ω : Ω} (hlamB : Measurable (fun t ↦ lamB t ω)) (hlamH : Measurable (fun t ↦ lamH t ω)) :
    timeChangeKernel T lamB lamH ν ω =
      timeChangeKernelB T lamB ω + timeChangeKernelH T lamH ν ω := by
  have : SigmaFinite (jumpDiffusionMeasure ν) := sigmaFinite_jumpDiffusionMeasure ν
  ext s hs
  rw [timeChangeKernel, withDensity_apply _ hs, ← lintegral_indicator hs,
    add_apply, timeChangeKernelB, timeChangeKernelH]
  have hw_meas : Measurable (fun tz : ℝ × ℝ ↦ timeChangeKernelWeight lamB lamH (ω, tz)) := by
    refine Measurable.ite (measurable_snd (measurableSet_singleton 0)) ?_ ?_
    · exact ENNReal.measurable_ofReal.comp (hlamB.comp measurable_fst)
    · exact ENNReal.measurable_ofReal.comp (hlamH.comp measurable_fst)
  have hprod (μ_t : Measure ℝ) (μ_z : Measure ℝ) [SigmaFinite μ_z] :
      (μ_t.prod μ_z) s = ∫⁻ x, ∫⁻ y, s.indicator 1 (x, y) ∂μ_z ∂μ_t := by
    rw [Measure.prod_apply hs]
    refine lintegral_congr fun x ↦ ?_
    rw [← lintegral_indicator_one (hs.preimage measurable_prodMk_left)]
    rfl
  have hlamB' : Measurable (fun t ↦ ENNReal.ofReal (lamB t ω)) :=
    ENNReal.measurable_ofReal.comp hlamB
  have hlamH' : Measurable (fun t ↦ ENNReal.ofReal (lamH t ω)) :=
    ENNReal.measurable_ofReal.comp hlamH
  have hgB : Measurable (fun x : ℝ ↦ ∫⁻ y, s.indicator 1 (x, y) ∂Measure.dirac 0) :=
    Measurable.lintegral_prod_right' (measurable_indicator_const_iff 1 |>.mpr hs)
  have hgH : Measurable (fun x : ℝ ↦ ∫⁻ y, s.indicator 1 (x, y) ∂ν.restrict ({(0 : ℝ)}ᶜ)) :=
    Measurable.lintegral_prod_right' (measurable_indicator_const_iff 1 |>.mpr hs)
  rw [lintegral_prod _ (hw_meas.indicator hs).aemeasurable,
    hprod _ (Measure.dirac 0), hprod _ (ν.restrict ({(0 : ℝ)}ᶜ)),
    lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioc 0 T)) hlamB' hgB,
    lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioc 0 T)) hlamH' hgH]
  rw [← lintegral_add_left]
  · refine lintegral_congr fun t ↦ ?_
    have h0 : MeasurableSet ({(0 : ℝ)}) := measurableSet_singleton 0
    rw [← lintegral_add_compl _ h0, jumpDiffusionMeasure_restrict_singleton_zero,
      jumpDiffusionMeasure_restrict_compl_zero, lintegral_dirac]
    congr 1
    · by_cases ht : (t, (0 : ℝ)) ∈ s <;> simp [ht, timeChangeKernelWeight]
    · dsimp only [Pi.mul_apply]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem h0.compl] with z hz
      have hz' : z ≠ 0 := hz
      by_cases htz : (t, z) ∈ s <;> simp [htz, hz', timeChangeKernelWeight]
  · exact hlamB'.mul
      (Measurable.lintegral_prod_right' (measurable_indicator_const_iff 1 |>.mpr hs))

/-- Tonelli disintegration of `timeChangeProdMeasure` over measurable rectangles `F ×ˢ Δ`. -/
theorem timeChangeProdMeasure_apply_prod {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    {T : ℝ} {lamB lamH : ℝ → Ω → ℝ} {ν : Measure ℝ} [SigmaFinite ν]
    (hlamB : Measurable (Function.uncurry lamB)) (hlamH : Measurable (Function.uncurry lamH))
    {F : Set Ω} (hF : MeasurableSet F) {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ) :
    timeChangeProdMeasure P T lamB lamH ν (F ×ˢ Δ) =
      ∫⁻ ω in F, timeChangeKernel T lamB lamH ν ω Δ ∂P := by
  have : SigmaFinite (jumpDiffusionMeasure ν) := sigmaFinite_jumpDiffusionMeasure ν
  have hw : Measurable (timeChangeKernelWeight lamB lamH) := by
    refine Measurable.ite
      ((measurable_snd.comp measurable_snd) (measurableSet_singleton 0)) ?_ ?_
    · exact ENNReal.measurable_ofReal.comp
        (hlamB.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst))
    · exact ENNReal.measurable_ofReal.comp
        (hlamH.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst))
  rw [timeChangeProdMeasure_def, withDensity_apply _ (hF.prod hΔ),
    ← lintegral_indicator (hF.prod hΔ),
    lintegral_prod _ (hw.indicator (hF.prod hΔ)).aemeasurable,
    ← lintegral_indicator hF]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : ω ∈ F
  · simp only [Set.indicator_of_mem hω]
    rw [timeChangeKernel, withDensity_apply _ hΔ, ← lintegral_indicator hΔ]
    refine lintegral_congr fun tz ↦ ?_
    by_cases htz : tz ∈ Δ <;> simp [hω, htz]
  · simp [hω]

end TimeChangeKernel

/-! ### 3. Filtrations and predictable `L²` subspaces -/

section FiltrationsAndPredictable

variable {Ω : Type*}

/-- The time-change `σ`-algebra `ℱ^Λ` generated by all set evaluations `ω ↦ Λ(ω, Δ).toReal`
over Borel sets `Δ ⊆ ℝ × ℝ`, intersected with the ambient `σ`-algebra `mΩ`. -/
@[instance_reducible]
def timeChangeSigmaAlgebra (mΩ : MeasurableSpace Ω) (T : ℝ) (lamB lamH : ℝ → Ω → ℝ)
    (ν : Measure ℝ) : MeasurableSpace Ω :=
  mΩ ⊓ ⨆ (Δ : Set (ℝ × ℝ)) (_ : MeasurableSet Δ),
    MeasurableSpace.comap (fun ω ↦ (timeChangeKernel T lamB lamH ν ω Δ).toReal) inferInstance

theorem timeChangeSigmaAlgebra_def (mΩ : MeasurableSpace Ω) (T : ℝ) (lamB lamH : ℝ → Ω → ℝ)
    (ν : Measure ℝ) :
    timeChangeSigmaAlgebra mΩ T lamB lamH ν =
      mΩ ⊓ ⨆ (Δ : Set (ℝ × ℝ)) (_ : MeasurableSet Δ),
        MeasurableSpace.comap (fun ω ↦ (timeChangeKernel T lamB lamH ν ω Δ).toReal)
          inferInstance := rfl

/-- `timeChangeSigmaAlgebra` is a sub-`σ`-algebra of `mΩ`. -/
theorem timeChangeSigmaAlgebra_le (mΩ : MeasurableSpace Ω) (T : ℝ) (lamB lamH : ℝ → Ω → ℝ)
    (ν : Measure ℝ) : timeChangeSigmaAlgebra mΩ T lamB lamH ν ≤ mΩ :=
  inf_le_left

/-- The raw noise filtration `ℱ^μ_t` generated by `μ(Δ)` over Borel subsets
`Δ ⊆ [0, min t T] × ℝ`, intersected with `mΩ`. -/
def rawRandomMeasureFiltration (mΩ : MeasurableSpace Ω) (T : ℝ)
    (μ : Set (ℝ × ℝ) → Ω → ℝ) : Filtration ℝ mΩ where
  seq t := mΩ ⊓ ⨆ (Δ : Set (ℝ × ℝ)) (_ : MeasurableSet Δ) (_ : Δ ⊆ Icc 0 (min t T) ×ˢ univ),
    MeasurableSpace.comap (μ Δ) inferInstance
  mono' _ _ hst := inf_le_inf_left mΩ <|
    iSup₂_mono fun _ _ ↦ iSup_mono' fun hsub ↦
      ⟨hsub.trans (Set.prod_mono (Icc_subset_Icc_right (min_le_min_right T hst)) Subset.rfl),
        le_rfl⟩
  le' _ := inf_le_left

theorem rawRandomMeasureFiltration_apply (mΩ : MeasurableSpace Ω) (T : ℝ)
    (μ : Set (ℝ × ℝ) → Ω → ℝ) (t : ℝ) :
    rawRandomMeasureFiltration mΩ T μ t =
      mΩ ⊓ ⨆ (Δ : Set (ℝ × ℝ)) (_ : MeasurableSet Δ) (_ : Δ ⊆ Icc 0 (min t T) ×ˢ univ),
        MeasurableSpace.comap (μ Δ) inferInstance := rfl

/-- Constant filtration equal to `timeChangeSigmaAlgebra` at every time `t`. -/
def timeChangeConstFiltration (mΩ : MeasurableSpace Ω) (T : ℝ) (lamB lamH : ℝ → Ω → ℝ)
    (ν : Measure ℝ) : Filtration ℝ mΩ where
  seq _ := timeChangeSigmaAlgebra mΩ T lamB lamH ν
  mono' _ _ _ := le_rfl
  le' _ := timeChangeSigmaAlgebra_le mΩ T lamB lamH ν

/-- The initially enlarged filtration `𝒢_t = ((ℱ^μ ⊔ ℱ^Λ)_+)_t`. -/
def initiallyEnlargedMeasureFiltration (mΩ : MeasurableSpace Ω) (T : ℝ)
    (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ) (μ : Set (ℝ × ℝ) → Ω → ℝ) : Filtration ℝ mΩ :=
  (rawRandomMeasureFiltration mΩ T μ).rightContJoin₂
    (timeChangeConstFiltration mΩ T lamB lamH ν)

theorem initiallyEnlargedMeasureFiltration_def (mΩ : MeasurableSpace Ω) (T : ℝ)
    (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ) (μ : Set (ℝ × ℝ) → Ω → ℝ) :
    initiallyEnlargedMeasureFiltration mΩ T lamB lamH ν μ =
      (rawRandomMeasureFiltration mΩ T μ).rightContJoin₂
        (timeChangeConstFiltration mΩ T lamB lamH ν) := rfl

/-- Every event in `timeChangeSigmaAlgebra` belongs to `initiallyEnlargedMeasureFiltration` at
every time `t`. -/
theorem timeChangeSigmaAlgebra_le_initiallyEnlarged (mΩ : MeasurableSpace Ω) (T : ℝ)
    (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ) (μ : Set (ℝ × ℝ) → Ω → ℝ) (t : ℝ) :
    timeChangeSigmaAlgebra mΩ T lamB lamH ν ≤
      initiallyEnlargedMeasureFiltration mΩ T lamB lamH ν μ t := by
  have h1 : timeChangeSigmaAlgebra mΩ T lamB lamH ν ≤
      ((rawRandomMeasureFiltration mΩ T μ).join₂
        (timeChangeConstFiltration mΩ T lamB lamH ν)) t :=
    le_sup_right (a := rawRandomMeasureFiltration mΩ T μ t)
      (b := timeChangeConstFiltration mΩ T lamB lamH ν t)
  exact h1.trans (((rawRandomMeasureFiltration mΩ T μ).join₂
    (timeChangeConstFiltration mΩ T lamB lamH ν)).le_rightCont t)

/-- Elementary `ℱ`-predictable space-time rectangle `F ×ˢ Ioc a b ×ˢ A` with `0 ≤ a < b ≤ T`,
`MeasurableSet[ℱ a] F`, `MeasurableSet A`, and finite expected `Λ`-measure. -/
def elementaryPredictableSet {mΩ : MeasurableSpace Ω} (P : Measure Ω) (ℱ : Filtration ℝ mΩ)
    (T : ℝ) (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ) (S : Set (Ω × (ℝ × ℝ))) : Prop :=
  ∃ (a b : ℝ) (F : Set Ω) (A : Set ℝ),
    0 ≤ a ∧ a < b ∧ b ≤ T ∧ MeasurableSet[ℱ a] F ∧ MeasurableSet A ∧
      timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ (Ioc a b ×ˢ A)) < ⊤ ∧
      S = F ×ˢ (Ioc a b ×ˢ A)

/-- Closed `L²(P ⊗ Λ)` submodule `ℐ^ℱ` generated by indicator functions of elementary
`ℱ`-predictable rectangles. -/
def predictableL2Submodule {mΩ : MeasurableSpace Ω} (P : Measure Ω) (ℱ : Filtration ℝ mΩ)
    (T : ℝ) (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ) :
    Submodule ℝ (Lp ℝ 2 (timeChangeProdMeasure P T lamB lamH ν)) :=
  Submodule.topologicalClosure <| Submodule.span ℝ
    {f : Lp ℝ 2 (timeChangeProdMeasure P T lamB lamH ν) |
      ∃ S : Set (Ω × (ℝ × ℝ)), elementaryPredictableSet P ℱ T lamB lamH ν S ∧
        ∀ᵐ p ∂(timeChangeProdMeasure P T lamB lamH ν), f p = S.indicator (fun _ ↦ (1 : ℝ)) p}

end FiltrationsAndPredictable

/-! ### 4. Time-changed Lévy martingale random measure -/

section TimeChangedLevyMeasure

variable {Ω : Type*}

/-- A random set function `μ : Set (ℝ × ℝ) → Ω → ℝ` is a *time-changed Lévy martingale random
measure* with time-change kernel `Λ = timeChangeKernel T lamB lamH ν` if:
1. For every Borel set `Δ ⊆ [0, t] × ℝ` of finite expected `Λ`-measure, `μ Δ` is
   `ℱ^μ_t`-measurable and supported on `[0, T] × ℝ` (`μ Δ =ᵐ[P] μ (Δ ∩ ([0, T] × ℝ))`).
2. `μ` is finitely additive `P`-almost surely on disjoint Borel sets of finite expected
   `Λ`-measure.
3. Conditional on `ℱ^Λ = timeChangeSigmaAlgebra mΩ T lamB lamH ν`, finite disjoint families
   `Δ₁, ..., Δₙ` satisfy the conditional Lévy–Khintchine characteristic functional identity. -/
class IsTimeChangedLevyMeasure {mΩ : MeasurableSpace Ω} (P : Measure Ω) (T : ℝ)
    (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ) (μ : Set (ℝ × ℝ) → Ω → ℝ) : Prop where
  measurable_of_subset_Icc :
    ∀ {t : ℝ} {Δ : Set (ℝ × ℝ)}, MeasurableSet Δ → Δ ⊆ Icc 0 t ×ˢ univ →
      timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ Δ) < ⊤ →
      Measurable[rawRandomMeasureFiltration mΩ T μ t] (μ Δ)
  ae_eq_restrict_horizon :
    ∀ {Δ : Set (ℝ × ℝ)}, MeasurableSet Δ →
      timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ Δ) < ⊤ →
      μ Δ =ᵐ[P] μ (Δ ∩ (Icc 0 T ×ˢ univ))
  ae_add_of_disjoint :
    ∀ {Δ₁ Δ₂ : Set (ℝ × ℝ)}, MeasurableSet Δ₁ → MeasurableSet Δ₂ → Disjoint Δ₁ Δ₂ →
      timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ Δ₁) < ⊤ →
      timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ Δ₂) < ⊤ →
      μ (Δ₁ ∪ Δ₂) =ᵐ[P] fun ω ↦ μ Δ₁ ω + μ Δ₂ ω
  condCharFun_eq :
    ∀ {n : ℕ} (Δ : Fin n → Set (ℝ × ℝ)),
      (∀ k, MeasurableSet (Δ k)) →
      (∀ k, timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ Δ k) < ⊤) →
      Pairwise (Disjoint on Δ) →
      ∀ (u : Fin n → ℝ),
        P[fun ω ↦ Complex.exp (Complex.I * ∑ k, (u k : ℂ) * (μ (Δ k) ω : ℂ)) |
            timeChangeSigmaAlgebra mΩ T lamB lamH ν] =ᵐ[P]
          fun ω ↦ Complex.exp (∑ k,
            (-(1 / 2 : ℂ) * (u k : ℂ) ^ 2 *
                ((timeChangeKernelB T lamB ω (Δ k)).toReal : ℂ) +
              (Complex.exp (Complex.I * (u k : ℂ)) - 1 - Complex.I * (u k : ℂ)) *
                ((timeChangeKernelH T lamH ν ω (Δ k)).toReal : ℂ)))

theorem isTimeChangedLevyMeasure_iff {mΩ : MeasurableSpace Ω} (P : Measure Ω) (T : ℝ)
    (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ) (μ : Set (ℝ × ℝ) → Ω → ℝ) :
    IsTimeChangedLevyMeasure P T lamB lamH ν μ ↔
      (∀ {t : ℝ} {Δ : Set (ℝ × ℝ)}, MeasurableSet Δ → Δ ⊆ Icc 0 t ×ˢ univ →
        timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ Δ) < ⊤ →
        Measurable[rawRandomMeasureFiltration mΩ T μ t] (μ Δ)) ∧
      (∀ {Δ : Set (ℝ × ℝ)}, MeasurableSet Δ →
        timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ Δ) < ⊤ →
        μ Δ =ᵐ[P] μ (Δ ∩ (Icc 0 T ×ˢ univ))) ∧
      (∀ {Δ₁ Δ₂ : Set (ℝ × ℝ)}, MeasurableSet Δ₁ → MeasurableSet Δ₂ → Disjoint Δ₁ Δ₂ →
        timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ Δ₁) < ⊤ →
        timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ Δ₂) < ⊤ →
        μ (Δ₁ ∪ Δ₂) =ᵐ[P] fun ω ↦ μ Δ₁ ω + μ Δ₂ ω) ∧
      (∀ {n : ℕ} (Δ : Fin n → Set (ℝ × ℝ)),
        (∀ k, MeasurableSet (Δ k)) →
        (∀ k, timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ Δ k) < ⊤) →
        Pairwise (Disjoint on Δ) →
        ∀ (u : Fin n → ℝ),
          P[fun ω ↦ Complex.exp (Complex.I * ∑ k, (u k : ℂ) * (μ (Δ k) ω : ℂ)) |
              timeChangeSigmaAlgebra mΩ T lamB lamH ν] =ᵐ[P]
            fun ω ↦ Complex.exp (∑ k,
              (-(1 / 2 : ℂ) * (u k : ℂ) ^ 2 *
                  ((timeChangeKernelB T lamB ω (Δ k)).toReal : ℂ) +
                (Complex.exp (Complex.I * (u k : ℂ)) - 1 - Complex.I * (u k : ℂ)) *
                  ((timeChangeKernelH T lamH ν ω (Δ k)).toReal : ℂ)))) :=
  ⟨fun h ↦ ⟨h.measurable_of_subset_Icc, h.ae_eq_restrict_horizon,
    h.ae_add_of_disjoint, h.condCharFun_eq⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

end TimeChangedLevyMeasure

end ProbabilityTheory
