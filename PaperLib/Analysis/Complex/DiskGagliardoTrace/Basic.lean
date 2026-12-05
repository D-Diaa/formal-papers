/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.CircleFractionalSobolev.Basic
public import PaperLib.Analysis.Complex.DiskPoissonIntegral
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import PaperLib.MeasureTheory.Geometric.CurveArcLength
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Function.AreaFormula.Curve

/-!
# Foundations for Gagliardo's Trace Extension Theorem on the Unit Disk

This module sets up the core definitions, the circle arc-length Hausdorff measure bridge,
real/imaginary splitting of the `p`-Douglas integral, and the Cartesian Poisson kernel gradient
formula with uniform interior and singular boundary-collar bounds for Gagliardo's trace extension
theorem on `𝔻 = Metric.ball (0 : ℂ) 1`.

## Main definitions

* `PaperLib.Complex.unitDisk`: the open unit disk `𝔻 = Metric.ball (0 : ℂ) 1` as `Opens ℂ`.
* `PaperLib.Complex.douglasIntegral`: the `p`-Douglas integral `ℐ_p(φ)` on `∂𝔻` with respect to
  1-dimensional Hausdorff measure `μH[1]`.
* `PaperLib.Complex.complexDiskPoissonIntegral`: the complex Poisson extension `P_ℂ[φ]`.
* `PaperLib.Complex.MemDiskW1p`: membership in the first-order complex Sobolev space
  `W^{1,p}(𝔻; ℂ)` via real and imaginary `W^{1,p}(𝔻; ℝ)` components.
* `PaperLib.Complex.cartesianPoissonKernel`, `PaperLib.Complex.cartesianPoissonKernelGrad`:
  Cartesian Poisson kernel `K(z, ζ)` and its spatial gradient `∇_z K(z, ζ)`.

## Main results

* `PaperLib.Complex.memDiskW1p_iff_exists_w1p`, `PaperLib.Complex.memDiskW1p_iff_hasWeakFDerivOn`:
  characterizations of `W^{1,p}(𝔻; ℂ)` via `TauCeti.W1p` and weak Fréchet derivatives.
* `PaperLib.Complex.map_toCircle_volume_eq_hausdorffMeasure_sphere`,
  `PaperLib.Complex.douglasIntegral_eq_gagliardoCircleESeminorm`: arc-length Hausdorff measure
  bridge between `∂𝔻` and `AddCircle (2 * Real.pi)` and real/imaginary splitting.
* `PaperLib.Complex.hasFDerivAt_cartesianPoissonKernel`,
  `PaperLib.Complex.norm_cartesianPoissonKernelGrad_le`,
  `PaperLib.Complex.norm_cartesianPoissonKernelGrad_le_of_norm_lt_half`,
  `PaperLib.Complex.norm_cartesianPoissonKernelGrad_polar_le`: Poisson kernel gradient formula and
  uniform/singular bounds.

## References

* E. Gagliardo, "Caratterizzazioni delle tracce sulla frontiera relative ad alcune classi di
  funzioni in $n$ variabili", *Rend. Sem. Mat. Univ. Padova* **27** (1957), 284–305.
* E. Di Nezza, G. Palatucci, and E. Valdinoci, "Hitchhiker's guide to the fractional Sobolev
  spaces", *Bull. Sci. Math.* **136** (2012), no. 5, 521–573,
  DOI `10.1016/j.bulsci.2011.12.004`.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010,
  Chapter 2 & Chapter 5, ISBN 978-0-8218-4974-3.
* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press, 2003,
  ISBN 978-0-12-044143-3.
-/

public section

open MeasureTheory InnerProductSpace Metric _root_.AddCircle Topology
open scoped ENNReal NNReal Real

namespace PaperLib.Complex

local instance instFactTwoPiPosDGT : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

noncomputable section

/-! ### Part 1: Ambient Disk, Douglas Integral, Complex Poisson Integral, and `W^{1,p}(𝔻; ℂ)` -/

section Definitions

/-- The open unit disk `𝔻 = {z : ℂ | ‖z‖ < 1}` as an open subset of `ℂ`. -/
@[expose] def unitDisk : TopologicalSpace.Opens ℂ := ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩

@[simp] theorem coe_unitDisk : (unitDisk : Set ℂ) = Metric.ball (0 : ℂ) 1 := rfl

/-- The `p`-Douglas integral `ℐ_p(φ) = ∫_{∂𝔻} ∫_{∂𝔻} ‖φ x - φ y‖^p / ‖x - y‖^p dℋ¹(x) dℋ¹(y)`
in `ℝ≥0∞` on the unit circle `∂𝔻 = Metric.sphere (0 : ℂ) 1` (with `0 / 0 = 0`). -/
def douglasIntegral {F : Type*} [NormedAddCommGroup F] (p : ℝ) (φ : ℂ → F) : ℝ≥0∞ :=
  ∫⁻ x in Metric.sphere (0 : ℂ) 1, ∫⁻ y in Metric.sphere (0 : ℂ) 1,
    ‖φ x - φ y‖ₑ ^ p / ‖x - y‖ₑ ^ p ∂(μH[1] : Measure ℂ) ∂(μH[1] : Measure ℂ)

/-- Definitional formula for `PaperLib.Complex.douglasIntegral`. -/
theorem douglasIntegral_def {F : Type*} [NormedAddCommGroup F] (p : ℝ) (φ : ℂ → F) :
    douglasIntegral p φ =
      ∫⁻ x in Metric.sphere (0 : ℂ) 1, ∫⁻ y in Metric.sphere (0 : ℂ) 1,
        ‖φ x - φ y‖ₑ ^ p / ‖x - y‖ₑ ^ p ∂(μH[1] : Measure ℂ) ∂(μH[1] : Measure ℂ) := by
  unfold douglasIntegral; rfl

/-- Complex Poisson extension `P_ℂ[φ](z) = P[Re(φ ∘ e^{i·})](z) + i P[Im(φ ∘ e^{i·})](z)`
of a boundary map `φ : ℂ → ℂ`. -/
def complexDiskPoissonIntegral (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (diskPoissonIntegral (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).re) z : ℂ) +
    _root_.Complex.I *
      (diskPoissonIntegral
        (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).im) z : ℂ)

/-- Definitional formula for `PaperLib.Complex.complexDiskPoissonIntegral`. -/
theorem complexDiskPoissonIntegral_def (φ : ℂ → ℂ) (z : ℂ) :
    complexDiskPoissonIntegral φ z =
      (diskPoissonIntegral
          (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).re) z : ℂ) +
        _root_.Complex.I *
          (diskPoissonIntegral
            (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).im) z : ℂ) := by
  unfold complexDiskPoissonIntegral; rfl

/-- Membership in the first-order complex Sobolev space `W^{1,p}(𝔻; ℂ)`: both real and imaginary
parts `u₁ = Re ∘ u` and `u₂ = Im ∘ u` belong to `L^p(𝔻; ℝ)` and admit weak gradients
`g₁, g₂ ∈ L^p(𝔻; ℂ)` satisfying integration by parts against all smooth compactly supported
test functions on `𝔻`. -/
def MemDiskW1p (p : ℝ) (u : ℂ → ℂ) : Prop :=
  MemLp (fun z : ℂ ↦ (u z).re) (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : ℂ) 1)) ∧
  MemLp (fun z : ℂ ↦ (u z).im) (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : ℂ) 1)) ∧
  (∃ g₁ : ℂ → ℂ,
    MemLp g₁ (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : ℂ) 1)) ∧
    TauCeti.HasWeakFDerivOn volume unitDisk (fun z ↦ (u z).re)
      (fun z ↦ innerSL ℝ (g₁ z))) ∧
  (∃ g₂ : ℂ → ℂ,
    MemLp g₂ (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : ℂ) 1)) ∧
    TauCeti.HasWeakFDerivOn volume unitDisk (fun z ↦ (u z).im)
      (fun z ↦ innerSL ℝ (g₂ z)))

private lemma hasWeakLineDerivOn_congr_deriv_ae {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : TopologicalSpace.Opens E}
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {u u' v' : E → F} {v : E}
    [CompleteSpace F]
    (hu : LocallyIntegrableOn u (Ω : Set E) μ) (hu' : LocallyIntegrableOn u' (Ω : Set E) μ)
    (hv' : LocallyIntegrableOn v' (Ω : Set E) μ)
    (h : TauCeti.HasWeakLineDerivOn μ Ω u u' v) (huv : u' =ᵐ[μ.restrict Ω] v') :
    TauCeti.HasWeakLineDerivOn μ Ω u v' v := by
  rw [TauCeti.hasWeakLineDerivOn_iff hu hv']
  rw [TauCeti.hasWeakLineDerivOn_iff hu hu'] at h
  intro φ hφ hsupp htsupp
  rw [h φ hφ hsupp htsupp]
  congr 1
  refine integral_congr_ae ?_
  have hae : ∀ᵐ x ∂μ, x ∈ (Ω : Set E) → u' x = v' x :=
    (ae_restrict_iff' Ω.isOpen.measurableSet).mp huv
  filter_upwards [hae] with x hx
  by_cases hxΩ : x ∈ (Ω : Set E)
  · rw [hx hxΩ]
  · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun ht ↦ hxΩ (htsupp ht))
    simp [hφ0]

private lemma integrableOn_ball_of_memLp {F : Type*} [NormedAddCommGroup F] {p : ℝ}
    (hp : 1 ≤ ENNReal.ofReal p) {f : ℂ → F}
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : ℂ) 1))) :
    IntegrableOn f (Metric.ball (0 : ℂ) 1) volume := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact (hf.mono_exponent hp).integrable le_rfl

private lemma integrable_smul_of_compact_support {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℂ → ℝ} {g : ℂ → F}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (htsupp : tsupport f ⊆ (unitDisk : Set ℂ))
    (hg : LocallyIntegrableOn g (unitDisk : Set ℂ) volume) :
    Integrable (fun x ↦ f x • g x) volume := by
  have hg_k : IntegrableOn g (tsupport f) volume :=
    hg.integrableOn_compact_subset htsupp hf_supp.isCompact
  obtain ⟨C, hC⟩ := hf_supp.isCompact.exists_bound_of_continuousOn hf_cont.continuousOn
  have hon : IntegrableOn (fun x ↦ f x • g x) (tsupport f) volume := by
    refine (hg_k.norm.const_mul C).mono' ?_ ?_
    · exact (hf_cont.aestronglyMeasurable.restrict).smul hg_k.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hf_supp.isCompact.measurableSet] with x hx
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp hon
  intro x hx
  exact subset_tsupport f fun h0 ↦ hx (by simp [h0])

/-- Characterization of `MemDiskW1p p u` (`1 ≤ p`) via `TauCeti.W1p` components. -/
theorem memDiskW1p_iff_exists_w1p {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (u : ℂ → ℂ) :
    MemDiskW1p p u ↔
      (∃ w₁ : TauCeti.W1p (volume : Measure ℂ) unitDisk (ENNReal.ofReal p),
        (TauCeti.W1p.value w₁ : ℂ → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : ℂ) 1)]
          fun z ↦ (u z).re) ∧
      (∃ w₂ : TauCeti.W1p (volume : Measure ℂ) unitDisk (ENNReal.ofReal p),
        (TauCeti.W1p.value w₂ : ℂ → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : ℂ) 1)]
          fun z ↦ (u z).im) := by
  constructor
  · rintro ⟨hu₁, hu₂, ⟨g₁, hg₁, hD₁⟩, ⟨g₂, hg₂, hD₂⟩⟩
    have hhelper : ∀ (f : ℂ → ℝ) (g : ℂ → ℂ)
        (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (unitDisk : Set ℂ)))
        (hg : MemLp g (ENNReal.ofReal p) (volume.restrict (unitDisk : Set ℂ)))
        (hD : TauCeti.HasWeakFDerivOn volume unitDisk f (fun z ↦ innerSL ℝ (g z))),
        ∃ w : TauCeti.W1p (volume : Measure ℂ) unitDisk (ENNReal.ofReal p),
          (TauCeti.W1p.value w : ℂ → ℝ) =ᵐ[volume.restrict (unitDisk : Set ℂ)] f := by
      intro f g hf hg hD
      have hw_deriv : TauCeti.HasWeakFDerivOn volume unitDisk (hf.toLp f : ℂ → ℝ)
          (fun z ↦ innerSL ℝ ((hg.toLp g : ℂ → ℂ) z)) := by
        rw [TauCeti.hasWeakFDerivOn_iff]
        intro v
        have hv := (hD.congr_ae hf.coeFn_toLp.symm).hasWeakLineDerivOn v
        have hif : LocallyIntegrableOn (hf.toLp f : ℂ → ℝ) (unitDisk : Set ℂ) volume :=
          IntegrableOn.locallyIntegrableOn (integrableOn_ball_of_memLp Fact.out (Lp.memLp _))
        have hig : IntegrableOn g (unitDisk : Set ℂ) volume :=
          integrableOn_ball_of_memLp Fact.out hg
        have hig' : IntegrableOn (hg.toLp g : ℂ → ℂ) (unitDisk : Set ℂ) volume :=
          integrableOn_ball_of_memLp Fact.out (Lp.memLp _)
        have hli1 : LocallyIntegrableOn (fun x ↦ innerSL ℝ (g x) v) (unitDisk : Set ℂ) volume :=
          IntegrableOn.locallyIntegrableOn
            (ContinuousLinearMap.integrable_comp ((innerSL ℝ (E := ℂ)).flip v) hig)
        have hli2 : LocallyIntegrableOn
            (fun x ↦ innerSL ℝ ((hg.toLp g : ℂ → ℂ) x) v) (unitDisk : Set ℂ) volume :=
          IntegrableOn.locallyIntegrableOn
            (ContinuousLinearMap.integrable_comp ((innerSL ℝ (E := ℂ)).flip v) hig')
        refine hasWeakLineDerivOn_congr_deriv_ae hif hli1 hli2 hv ?_
        filter_upwards [hg.coeFn_toLp] with x hx
        rw [hx]
      refine ⟨TauCeti.W1p.mk (hf.toLp f) (hg.toLp g) hw_deriv, ?_⟩
      rw [TauCeti.W1p.value_mk]
      exact hf.coeFn_toLp
    exact ⟨hhelper _ _ hu₁ hg₁ hD₁, hhelper _ _ hu₂ hg₂ hD₂⟩
  · rintro ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
    exact ⟨(Lp.memLp (TauCeti.W1p.value w₁)).ae_eq hw₁,
      (Lp.memLp (TauCeti.W1p.value w₂)).ae_eq hw₂,
      ⟨TauCeti.W1p.gradient w₁, Lp.memLp _, (TauCeti.W1p.hasWeakFDerivOn w₁).congr_ae hw₁⟩,
      ⟨TauCeti.W1p.gradient w₂, Lp.memLp _, (TauCeti.W1p.hasWeakFDerivOn w₂).congr_ae hw₂⟩⟩

private lemma continuous_lineDeriv_test {φ : ℂ → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (v : ℂ) :
    Continuous (fun z ↦ lineDeriv ℝ φ z v) := by
  have h : (fun z ↦ lineDeriv ℝ φ z v) = (fun z ↦ fderiv ℝ φ z v) := by
    ext z; exact (hφ.differentiable (by simp) z).lineDeriv_eq_fderiv
  rw [h]
  exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma hasCompactSupport_lineDeriv_test {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hsupp : HasCompactSupport φ) (v : ℂ) :
    HasCompactSupport (fun z ↦ lineDeriv ℝ φ z v) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun z hz ↦ ?_
  by_contra hznot
  have hloc : φ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hznot
  exact hz (by
    change lineDeriv ℝ φ z v = 0
    rw [(hφ.differentiable (by simp) z).lineDeriv_eq_fderiv, hloc.fderiv_eq]
    simp)

private lemma tsupport_lineDeriv_subset {φ : ℂ → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (htsupp : tsupport φ ⊆ (unitDisk : Set ℂ)) (v : ℂ) :
    tsupport (fun z ↦ lineDeriv ℝ φ z v) ⊆ (unitDisk : Set ℂ) := by
  have hsub : Function.support (fun z ↦ lineDeriv ℝ φ z v) ⊆ tsupport φ := fun z hz ↦ by
    by_contra hnot
    have hloc : φ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    exact hz (by
      change lineDeriv ℝ φ z v = 0
      rw [(hφ.differentiable (by simp) z).lineDeriv_eq_fderiv, hloc.fderiv_eq]
      simp)
  exact (closure_minimal hsub isClosed_closure).trans htsupp

/-- Equivalence between `MemDiskW1p p u` and admitting an `L^p(𝔻)` weak `ℝ`-linear Fréchet
derivative `Du : ℂ → (ℂ →L[ℝ] ℂ)` (when `1 ≤ p`). -/
theorem memDiskW1p_iff_hasWeakFDerivOn {p : ℝ} (hp : 1 ≤ ENNReal.ofReal p) (u : ℂ → ℂ) :
    MemDiskW1p p u ↔
      MemLp u (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : ℂ) 1)) ∧
      ∃ Du : ℂ → (ℂ →L[ℝ] ℂ),
        MemLp Du (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : ℂ) 1)) ∧
        TauCeti.HasWeakFDerivOn volume unitDisk u Du := by
  let Lre : (ℂ →L[ℝ] ℝ) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
    ContinuousLinearMap.compL ℝ ℂ ℝ ℂ _root_.Complex.ofRealCLM
  let Lim : (ℂ →L[ℝ] ℝ) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
    ContinuousLinearMap.compL ℝ ℂ ℝ ℂ (_root_.Complex.ofRealCLM.smulRight _root_.Complex.I)
  constructor
  · rintro ⟨hu₁, hu₂, ⟨g₁, hg₁, hD₁⟩, ⟨g₂, hg₂, hD₂⟩⟩
    have hu_eq : u = (fun z ↦ _root_.Complex.ofRealCLM ((u z).re)) +
        (fun z ↦ (_root_.Complex.ofRealCLM.smulRight _root_.Complex.I) ((u z).im)) := by
      ext z; simp
    have hu_mem : MemLp u (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
      rw [hu_eq]
      exact (_root_.Complex.ofRealCLM.comp_memLp' hu₁).add
        ((_root_.Complex.ofRealCLM.smulRight _root_.Complex.I).comp_memLp' hu₂)
    let D₁ : ℂ → (ℂ →L[ℝ] ℂ) := fun z ↦ Lre (innerSL ℝ (g₁ z))
    let D₂ : ℂ → (ℂ →L[ℝ] ℂ) := fun z ↦ Lim (innerSL ℝ (g₂ z))
    have hD_mem : MemLp (D₁ + D₂) (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
      (Lre.comp_memLp' ((innerSL ℝ (E := ℂ)).comp_memLp' hg₁)).add
        (Lim.comp_memLp' ((innerSL ℝ (E := ℂ)).comp_memLp' hg₂))
    refine ⟨hu_mem, D₁ + D₂, hD_mem, ?_⟩
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hi_u : LocallyIntegrableOn u (unitDisk : Set ℂ) volume :=
      IntegrableOn.locallyIntegrableOn (integrableOn_ball_of_memLp hp hu_mem)
    have hi_u1 : LocallyIntegrableOn (fun z ↦ (u z).re) (unitDisk : Set ℂ) volume :=
      IntegrableOn.locallyIntegrableOn (integrableOn_ball_of_memLp hp hu₁)
    have hi_u2 : LocallyIntegrableOn (fun z ↦ (u z).im) (unitDisk : Set ℂ) volume :=
      IntegrableOn.locallyIntegrableOn (integrableOn_ball_of_memLp hp hu₂)
    have hi_g1 : LocallyIntegrableOn (fun z ↦ innerSL ℝ (g₁ z) v) (unitDisk : Set ℂ) volume :=
      IntegrableOn.locallyIntegrableOn
        (ContinuousLinearMap.integrable_comp ((innerSL ℝ (E := ℂ)).flip v)
          (integrableOn_ball_of_memLp hp hg₁))
    have hi_g2 : LocallyIntegrableOn (fun z ↦ innerSL ℝ (g₂ z) v) (unitDisk : Set ℂ) volume :=
      IntegrableOn.locallyIntegrableOn
        (ContinuousLinearMap.integrable_comp ((innerSL ℝ (E := ℂ)).flip v)
          (integrableOn_ball_of_memLp hp hg₂))
    have hi_Du : LocallyIntegrableOn (fun z ↦ (D₁ + D₂) z v) (unitDisk : Set ℂ) volume :=
      IntegrableOn.locallyIntegrableOn
        (ContinuousLinearMap.integrable_comp (ContinuousLinearMap.apply ℝ ℂ v)
          (integrableOn_ball_of_memLp hp hD_mem))
    rw [TauCeti.hasWeakLineDerivOn_iff hi_u hi_Du]
    have hv1 := (TauCeti.hasWeakLineDerivOn_iff hi_u1 hi_g1).mp (hD₁.hasWeakLineDerivOn v)
    have hv2 := (TauCeti.hasWeakLineDerivOn_iff hi_u2 hi_g2).mp (hD₂.hasWeakLineDerivOn v)
    intro φ hφ hsupp htsupp
    have h1 := congrArg (_root_.Complex.ofRealCLM : ℝ → ℂ) (hv1 φ hφ hsupp htsupp)
    have h2 := congrArg (_root_.Complex.ofRealCLM.smulRight _root_.Complex.I : ℝ → ℂ)
      (hv2 φ hφ hsupp htsupp)
    have hi_l1 := integrable_smul_of_compact_support
      (continuous_lineDeriv_test hφ v) (hasCompactSupport_lineDeriv_test hφ hsupp v)
      (tsupport_lineDeriv_subset hφ htsupp v) hi_u1
    have hi_l2 := integrable_smul_of_compact_support
      (continuous_lineDeriv_test hφ v) (hasCompactSupport_lineDeriv_test hφ hsupp v)
      (tsupport_lineDeriv_subset hφ htsupp v) hi_u2
    have hi_r1 := integrable_smul_of_compact_support hφ.continuous hsupp htsupp hi_g1
    have hi_r2 := integrable_smul_of_compact_support hφ.continuous hsupp htsupp hi_g2
    rw [← _root_.Complex.ofRealCLM.integral_comp_comm hi_l1, map_neg,
      ← _root_.Complex.ofRealCLM.integral_comp_comm hi_r1] at h1
    rw [← (_root_.Complex.ofRealCLM.smulRight _root_.Complex.I).integral_comp_comm hi_l2,
      map_neg, ← (_root_.Complex.ofRealCLM.smulRight _root_.Complex.I).integral_comp_comm hi_r2]
      at h2
    have hsum := congrArg₂ (· + ·) h1 h2
    rw [← integral_add (_root_.Complex.ofRealCLM.integrable_comp hi_l1)
        ((_root_.Complex.ofRealCLM.smulRight _root_.Complex.I).integrable_comp hi_l2),
      ← neg_add, ← integral_add (_root_.Complex.ofRealCLM.integrable_comp hi_r1)
        ((_root_.Complex.ofRealCLM.smulRight _root_.Complex.I).integrable_comp hi_r2)] at hsum
    have hL : ∫ x : ℂ, lineDeriv ℝ φ x v • u x =
        ∫ x : ℂ, (_root_.Complex.ofRealCLM (lineDeriv ℝ φ x v • (u x).re) +
          (_root_.Complex.ofRealCLM.smulRight _root_.Complex.I)
            (lineDeriv ℝ φ x v • (u x).im)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      apply _root_.Complex.ext <;> simp
    have hR : ∫ x : ℂ, φ x • (D₁ + D₂) x v =
        ∫ x : ℂ, (_root_.Complex.ofRealCLM (φ x • innerSL ℝ (g₁ x) v) +
          (_root_.Complex.ofRealCLM.smulRight _root_.Complex.I)
            (φ x • innerSL ℝ (g₂ x) v)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [D₁, D₂, Lre, Lim, Pi.add_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.comp_apply]
      rw [add_apply]
      apply _root_.Complex.ext <;> simp
      ring
    rw [hL, hsum, hR]
  · rintro ⟨hu_mem, ⟨Du, hDu_mem, hDu⟩⟩
    refine ⟨_root_.Complex.reCLM.comp_memLp' hu_mem, _root_.Complex.imCLM.comp_memLp' hu_mem, ?_⟩
    have hpart : ∀ (P : ℂ →L[ℝ] ℝ),
        ∃ g : ℂ → ℂ, MemLp g (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : ℂ) 1)) ∧
          TauCeti.HasWeakFDerivOn volume unitDisk (fun z ↦ P (u z)) (fun z ↦ innerSL ℝ (g z)) := by
      intro P
      let Ψ : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
        ((InnerProductSpace.toDual ℝ ℂ).symm.toContinuousLinearMap).comp
          (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ P)
      refine ⟨fun z ↦ Ψ (Du z), Ψ.comp_memLp' hDu_mem, ?_⟩
      have hinner_eq : ∀ z v, innerSL ℝ (Ψ (Du z)) v = P (Du z v) := fun z v ↦ by
        have h : innerSL ℝ (Ψ (Du z)) v =
            (InnerProductSpace.toDual ℝ ℂ (Ψ (Du z))) v := rfl
        rw [h]
        change (InnerProductSpace.toDual ℝ ℂ
          ((InnerProductSpace.toDual ℝ ℂ).symm (P.comp (Du z)))) v = P (Du z v)
        rw [LinearIsometryEquiv.apply_symm_apply]
        rfl
      rw [TauCeti.hasWeakFDerivOn_iff]
      intro v
      have hv := hDu.hasWeakLineDerivOn v
      have hi_u : LocallyIntegrableOn u (unitDisk : Set ℂ) volume :=
        IntegrableOn.locallyIntegrableOn (integrableOn_ball_of_memLp hp hu_mem)
      have hi_Du : LocallyIntegrableOn (fun z ↦ Du z v) (unitDisk : Set ℂ) volume :=
        IntegrableOn.locallyIntegrableOn
          (ContinuousLinearMap.integrable_comp (ContinuousLinearMap.apply ℝ ℂ v)
            (integrableOn_ball_of_memLp hp hDu_mem))
      have hi_Pu : LocallyIntegrableOn (fun z ↦ P (u z)) (unitDisk : Set ℂ) volume :=
        IntegrableOn.locallyIntegrableOn
          (P.integrable_comp (integrableOn_ball_of_memLp hp hu_mem))
      have hi_g : LocallyIntegrableOn (fun z ↦ innerSL ℝ (Ψ (Du z)) v)
          (unitDisk : Set ℂ) volume := by
        have hcomp : IntegrableOn (fun z ↦ P (Du z v)) (unitDisk : Set ℂ) volume :=
          P.integrable_comp (ContinuousLinearMap.integrable_comp
            (ContinuousLinearMap.apply ℝ ℂ v) (integrableOn_ball_of_memLp hp hDu_mem))
        simp_rw [← hinner_eq] at hcomp
        exact hcomp.locallyIntegrableOn
      rw [TauCeti.hasWeakLineDerivOn_iff hi_Pu hi_g]
      rw [TauCeti.hasWeakLineDerivOn_iff hi_u hi_Du] at hv
      intro φ hφ hsupp htsupp
      have hP := congrArg P (hv φ hφ hsupp htsupp)
      have hi_lu := integrable_smul_of_compact_support
        (continuous_lineDeriv_test hφ v) (hasCompactSupport_lineDeriv_test hφ hsupp v)
        (tsupport_lineDeriv_subset hφ htsupp v) hi_u
      have hi_rD := integrable_smul_of_compact_support hφ.continuous hsupp htsupp hi_Du
      rw [← P.integral_comp_comm hi_lu, map_neg, ← P.integral_comp_comm hi_rD] at hP
      refine (integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)).symm.trans
        (hP.trans (congrArg Neg.neg (integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_))))
      · exact map_smul P (lineDeriv ℝ φ z v) (u z)
      · dsimp only
        exact (map_smul P (φ z) (Du z v)).trans (by rw [hinner_eq z v])
    exact ⟨hpart _root_.Complex.reCLM, hpart _root_.Complex.imCLM⟩

end Definitions

/-! ### Part 2: Arc-Length Bridge and Real/Imaginary Splitting -/

section CircleBridge

private lemma toCircle_coe_eq_exp (θ : ℝ) :
    ((AddCircle.toCircle (θ : AddCircle (2 * Real.pi)) : Circle) : ℂ) =
      _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I) := by
  rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp,
    mul_comm]

private lemma circleMap_Ioo_eq_sphere_sdiff_one :
    circleMap (0 : ℂ) 1 '' Set.Ioo 0 (2 * Real.pi) = Metric.sphere (0 : ℂ) 1 \ {1} := by
  ext z
  simp only [Set.mem_image, Set.mem_Ioo, Set.mem_sdiff, Metric.mem_sphere, dist_zero_right,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨θ, ⟨hθ0, hθ2⟩, rfl⟩
    refine ⟨by simp [circleMap, _root_.Complex.norm_exp_ofReal_mul_I], fun h1 ↦ ?_⟩
    simp only [circleMap_zero, _root_.Complex.ofReal_one, one_mul] at h1
    rw [_root_.Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hkr : θ = (k : ℝ) * (2 * Real.pi) := by
      have := congrArg _root_.Complex.re (congrArg (· / _root_.Complex.I) hk)
      simpa [mul_assoc, mul_comm, mul_left_comm] using this
    rcases le_or_gt k 0 with hk0 | hk1
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      nlinarith [Real.two_pi_pos]
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      nlinarith [Real.two_pi_pos]
  · rintro ⟨hz, hz1⟩
    set α := _root_.Complex.arg z
    have hα_range : α ∈ Set.Ioc (-Real.pi) Real.pi := _root_.Complex.arg_mem_Ioc z
    have hexp : _root_.Complex.exp ((α : ℂ) * _root_.Complex.I) = z := by
      have h := _root_.Complex.norm_mul_exp_arg_mul_I z
      simpa [hz, α] using h
    by_cases hα0 : 0 < α
    · refine ⟨α, ⟨hα0, hα_range.2.trans_lt (by linarith [Real.pi_pos])⟩, ?_⟩
      simpa [circleMap, mul_comm] using hexp
    · have hα_ne : α ≠ 0 := by
        intro h0
        apply hz1
        rw [← hexp, h0, _root_.Complex.ofReal_zero, zero_mul, _root_.Complex.exp_zero]
      have hα_lt : α < 0 := lt_of_le_of_ne (not_lt.mp hα0) hα_ne
      refine ⟨α + 2 * Real.pi, ⟨by linarith [hα_range.1, Real.pi_pos], by linarith⟩, ?_⟩
      simp only [circleMap_zero, _root_.Complex.ofReal_one, one_mul, _root_.Complex.ofReal_add]
      have h2pi : _root_.Complex.exp (((2 * Real.pi : ℝ) : ℂ) * _root_.Complex.I) = 1 := by
        simp [_root_.Complex.ofReal_mul]
      rw [add_mul, _root_.Complex.exp_add, h2pi, mul_one, hexp]

/-- Pushforward of Lebesgue measure on `AddCircle (2 * Real.pi)` along `AddCircle.toCircle`
equals the 1-dimensional Hausdorff measure `(μH[1] : Measure ℂ)` restricted to `∂𝔻`. -/
theorem map_toCircle_volume_eq_hausdorffMeasure_sphere :
    Measure.map (fun θ : AddCircle (2 * Real.pi) ↦ (AddCircle.toCircle θ : ℂ)) volume =
      (μH[1] : Measure ℂ).restrict (Metric.sphere (0 : ℂ) 1) := by
  have hcont_coe : Continuous (fun θ : AddCircle (2 * Real.pi) ↦ (AddCircle.toCircle θ : ℂ)) :=
    continuous_subtype_val.comp AddCircle.continuous_toCircle
  ext s hs
  rw [Measure.map_apply hcont_coe.measurable hs, Measure.restrict_apply hs]
  have hmp := AddCircle.measurePreserving_mk (2 * Real.pi) 0
  rw [zero_add] at hmp
  have hpre : (volume : Measure (AddCircle (2 * Real.pi)))
      ((fun θ ↦ (AddCircle.toCircle θ : ℂ)) ⁻¹' s) =
      volume (Set.Ioo 0 (2 * Real.pi) ∩ circleMap 0 1 ⁻¹' s) := by
    have hs_pre :
        MeasurableSet ((fun θ : AddCircle (2 * Real.pi) ↦ (AddCircle.toCircle θ : ℂ)) ⁻¹' s) :=
      hs.preimage hcont_coe.measurable
    have h1 := (hmp.measure_preimage hs_pre.nullMeasurableSet).symm
    have hset : (QuotientAddGroup.mk ⁻¹' ((fun θ : AddCircle (2 * Real.pi) ↦
        (AddCircle.toCircle θ : ℂ)) ⁻¹' s)) = circleMap 0 1 ⁻¹' s := by
      ext x
      simp [circleMap, toCircle_coe_eq_exp, mul_comm]
    rw [h1, hset, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      Measure.restrict_apply' measurableSet_Ioo, Set.inter_comm]
  rw [hpre]
  have := Measure.nullSingletonClass_hausdorff ℂ zero_lt_one
  have hnull1 : (μH[1] : Measure ℂ) {1} = 0 := measure_singleton 1
  have hdiff : (μH[1] : Measure ℂ) (s ∩ Metric.sphere (0 : ℂ) 1) =
      (μH[1] : Measure ℂ) (s ∩ (Metric.sphere (0 : ℂ) 1 \ {1})) := by
    have hsub : s ∩ (Metric.sphere (0 : ℂ) 1 \ {1}) ⊆ s ∩ Metric.sphere (0 : ℂ) 1 :=
      Set.inter_subset_inter_right s Set.sdiff_subset
    have hsup : s ∩ Metric.sphere (0 : ℂ) 1 ⊆
        (s ∩ (Metric.sphere (0 : ℂ) 1 \ {1})) ∪ {1} := by
      intro x ⟨hxs, hxsp⟩
      by_cases hx1 : x = 1
      · exact Or.inr hx1
      · exact Or.inl ⟨hxs, hxsp, hx1⟩
    exact le_antisymm
      ((measure_mono hsup).trans ((measure_union_le _ _).trans (by rw [hnull1, add_zero])))
      (measure_mono hsub)
  rw [hdiff]
  have hγ : LipschitzOnWith 1 (circleMap (0 : ℂ) 1) (Set.Icc 0 (2 * Real.pi)) := by
    intro x _ y _
    simp only [ENNReal.coe_one, one_mul, edist_dist, dist_eq_norm]
    have hderiv : ∀ t ∈ Set.uIcc y x, HasDerivAt (circleMap (0 : ℂ) 1)
        (circleMap (0 : ℂ) 1 t * _root_.Complex.I) t := fun t _ ↦ hasDerivAt_circleMap 0 1 t
    have hcont : ContinuousOn (fun t ↦ circleMap (0 : ℂ) 1 t * _root_.Complex.I)
        (Set.uIcc y x) := by fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    rw [← hftc]
    have hbd : ∀ t ∈ Set.uIoc y x, ‖circleMap (0 : ℂ) 1 t * _root_.Complex.I‖ ≤ 1 := fun t _ ↦ by
      rw [norm_mul, _root_.Complex.norm_I, mul_one, norm_circleMap_zero, abs_one]
    exact ENNReal.ofReal_le_ofReal
      ((intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans_eq
        (by rw [one_mul, Real.norm_eq_abs, abs_sub_comm]))
  have hinj : Set.InjOn (circleMap (0 : ℂ) 1) (Set.Ioo 0 (2 * Real.pi)) :=
    (injOn_circleMap_of_abs_sub_le' one_ne_zero (by linarith)).mono Set.Ioo_subset_Ico_self
  let A : Set ℝ := Set.Ioo 0 (2 * Real.pi) ∩ circleMap 0 1 ⁻¹' s
  have hA_meas : MeasurableSet A :=
    measurableSet_Ioo.inter (hs.preimage (continuous_circleMap 0 1).measurable)
  have harea := hγ.lintegral_enorm_deriv_mul_eq_lintegral_tsum
    (g := A.indicator (1 : ℝ → ℝ≥0∞)) (measurable_const.indicator hA_meas)
  rw [Measure.euclideanHausdorffMeasure_one] at harea
  have hlhs : ∫⁻ t in Set.Icc 0 (2 * Real.pi),
        ‖deriv (circleMap (0 : ℂ) 1) t‖ₑ * A.indicator (1 : ℝ → ℝ≥0∞) t =
      volume A := by
    have hnorm : ∀ t, ‖deriv (circleMap (0 : ℂ) 1) t‖ₑ = 1 := fun t ↦ by
      rw [deriv_circleMap, ← ofReal_norm, norm_mul, _root_.Complex.norm_I, mul_one,
        norm_circleMap_zero, abs_one, ENNReal.ofReal_one]
    simp_rw [hnorm, one_mul]
    rw [← setLIntegral_congr Ioo_ae_eq_Icc, setLIntegral_indicator hA_meas,
      show A ∩ Set.Ioo 0 (2 * Real.pi) = A from Set.inter_eq_left.mpr Set.inter_subset_left]
    simp
  let T : Set ℂ := s ∩ (Metric.sphere (0 : ℂ) 1 \ {1})
  have hT_meas : MeasurableSet T :=
    hs.inter (MeasurableSet.diff
      (isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) 1)).measurableSet
      (MeasurableSet.singleton 1))
  have hnull_ep : (μH[1] : Measure ℂ)
      ({circleMap 0 1 0, circleMap 0 1 (2 * Real.pi)} : Set ℂ) = 0 :=
    (Set.toFinite _).measure_zero μH[1]
  have hrhs : (∫⁻ y : ℂ, ∑' t : ↥(Set.Icc 0 (2 * Real.pi) ∩ circleMap 0 1 ⁻¹' {y}),
        A.indicator (1 : ℝ → ℝ≥0∞) t.1 ∂μH[1]) = (μH[1] : Measure ℂ) T := by
    have hae : (fun y : ℂ ↦ ∑' t : ↥(Set.Icc 0 (2 * Real.pi) ∩ circleMap 0 1 ⁻¹' {y}),
          A.indicator (1 : ℝ → ℝ≥0∞) t.1) =ᵐ[μH[1]] T.indicator (1 : ℂ → ℝ≥0∞) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull_ep] with y hy
      by_cases hyT : y ∈ T
      · obtain ⟨t₀, ht₀, hyt₀⟩ := circleMap_Ioo_eq_sphere_sdiff_one.symm ▸ hyT.2
        have hsub_Ioo : ∀ t ∈ Set.Icc 0 (2 * Real.pi) ∩ circleMap 0 1 ⁻¹' {y},
            t ∈ Set.Ioo 0 (2 * Real.pi) := fun t ht ↦ by
          refine ⟨ht.1.1.lt_of_ne ?_, ht.1.2.lt_of_ne ?_⟩ <;> rintro rfl
          · exact hy (Or.inl ht.2.symm)
          · exact hy (Or.inr ht.2.symm)
        have ht₀_mem : t₀ ∈ Set.Icc 0 (2 * Real.pi) ∩ circleMap 0 1 ⁻¹' {y} :=
          ⟨Set.Ioo_subset_Icc_self ht₀, hyt₀⟩
        have huniq : ∀ t ∈ Set.Icc 0 (2 * Real.pi) ∩ circleMap 0 1 ⁻¹' {y}, t = t₀ := fun t ht ↦
          hinj (hsub_Ioo t ht) ht₀ (ht.2.trans hyt₀.symm)
        have ht₀A : t₀ ∈ A := ⟨ht₀, by simpa [hyt₀] using hyT.1⟩
        rw [tsum_eq_single
            (⟨t₀, ht₀_mem⟩ : ↥(Set.Icc 0 (2 * Real.pi) ∩ circleMap 0 1 ⁻¹' {y}))
            (fun t ht ↦ absurd (Subtype.ext (huniq t.1 t.2)) ht),
          Set.indicator_of_mem ht₀A, Set.indicator_of_mem hyT]
        rfl
      · have hzero : ∀ t : ↥(Set.Icc 0 (2 * Real.pi) ∩ circleMap 0 1 ⁻¹' {y}),
            A.indicator (1 : ℝ → ℝ≥0∞) t.1 = 0 := fun t ↦ by
          rw [Set.indicator_of_notMem]
          intro htA
          apply hyT
          have hyt : circleMap 0 1 t.1 = y := t.2.2
          have hmem : circleMap 0 1 t.1 ∈ Metric.sphere (0 : ℂ) 1 \ {1} :=
            circleMap_Ioo_eq_sphere_sdiff_one ▸ ⟨t.1, htA.1, rfl⟩
          exact ⟨by rw [← hyt]; exact htA.2, by rw [← hyt]; exact hmem⟩
        simp_rw [hzero, tsum_zero, Set.indicator_of_notMem hyT]
    rw [lintegral_congr_ae hae, lintegral_indicator_one hT_meas]
  exact hlhs.symm.trans (harea.trans hrhs)

/-- Arc-length Lebesgue integral formula on the planar unit circle `∂𝔻`:
`∫⁻ x in sphere 0 1, g x ∂μH[1] = ∫⁻ θ : AddCircle (2 * Real.pi), g (AddCircle.toCircle θ)`. -/
theorem lintegral_sphere_eq_lintegral_addCircle {g : ℂ → ℝ≥0∞}
    (hg : AEMeasurable g ((μH[1] : Measure ℂ).restrict (Metric.sphere (0 : ℂ) 1))) :
    ∫⁻ x in Metric.sphere (0 : ℂ) 1, g x ∂(μH[1] : Measure ℂ) =
      ∫⁻ θ : AddCircle (2 * Real.pi), g (AddCircle.toCircle θ) := by
  have hcont : Continuous (fun θ : AddCircle (2 * Real.pi) ↦ (AddCircle.toCircle θ : ℂ)) :=
    continuous_subtype_val.comp AddCircle.continuous_toCircle
  rw [← map_toCircle_volume_eq_hausdorffMeasure_sphere] at hg ⊢
  exact lintegral_map' hg hcont.measurable.aemeasurable

/-- Bochner integral bridge on the planar unit circle `∂𝔻`. -/
theorem integral_sphere_eq_integral_addCircle {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℂ → F}
    (hg : AEStronglyMeasurable g ((μH[1] : Measure ℂ).restrict (Metric.sphere (0 : ℂ) 1))) :
    ∫ x in Metric.sphere (0 : ℂ) 1, g x ∂(μH[1] : Measure ℂ) =
      ∫ θ : AddCircle (2 * Real.pi), g (AddCircle.toCircle θ) := by
  have hcont : Continuous (fun θ : AddCircle (2 * Real.pi) ↦ (AddCircle.toCircle θ : ℂ)) :=
    continuous_subtype_val.comp AddCircle.continuous_toCircle
  rw [← map_toCircle_volume_eq_hausdorffMeasure_sphere] at hg ⊢
  exact integral_map hcont.measurable.aemeasurable hg

/-- Arc-length `L^p(∂𝔻)` Bochner integral identity for `re ∘ φ`. -/
theorem integral_sphere_re_rpow_eq_addCircle {p : ℝ} {φ : ℂ → ℂ}
    (hφ : AEStronglyMeasurable φ ((μH[1] : Measure ℂ).restrict (Metric.sphere (0 : ℂ) 1))) :
    ∫ x in Metric.sphere (0 : ℂ) 1, |(φ x).re| ^ p ∂(μH[1] : Measure ℂ) =
      ∫ θ : AddCircle (2 * Real.pi), |(φ (AddCircle.toCircle θ)).re| ^ p :=
  integral_sphere_eq_integral_addCircle
    (((continuous_abs.comp _root_.Complex.continuous_re).comp_aestronglyMeasurable
      hφ).aemeasurable.pow_const p).aestronglyMeasurable

/-- Arc-length `L^p(∂𝔻)` Bochner integral identity for `im ∘ φ`. -/
theorem integral_sphere_im_rpow_eq_addCircle {p : ℝ} {φ : ℂ → ℂ}
    (hφ : AEStronglyMeasurable φ ((μH[1] : Measure ℂ).restrict (Metric.sphere (0 : ℂ) 1))) :
    ∫ x in Metric.sphere (0 : ℂ) 1, |(φ x).im| ^ p ∂(μH[1] : Measure ℂ) =
      ∫ θ : AddCircle (2 * Real.pi), |(φ (AddCircle.toCircle θ)).im| ^ p :=
  integral_sphere_eq_integral_addCircle
    (((continuous_abs.comp _root_.Complex.continuous_im).comp_aestronglyMeasurable
      hφ).aemeasurable.pow_const p).aestronglyMeasurable

/-- Equivalence between `douglasIntegral p φ` on `∂𝔻` and the `W^{1 - 1/p, p}(\mathbb{T}_{2\pi})`
Gagliardo energy of `θ ↦ φ (AddCircle.toCircle θ)` (`p ≠ 0`). -/
theorem douglasIntegral_eq_gagliardoCircleESeminorm {F : Type*} [NormedAddCommGroup F]
    {p : ℝ} (hp : p ≠ 0) {φ : ℂ → F}
    (hφ : AEStronglyMeasurable φ ((μH[1] : Measure ℂ).restrict (Metric.sphere (0 : ℂ) 1))) :
    douglasIntegral p φ =
      _root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p
        (fun θ : AddCircle (2 * Real.pi) ↦ φ (AddCircle.toCircle θ)) := by
  have hexp : 1 + (1 - 1 / p) * p = p := by field_simp; ring
  have hcont : Continuous (fun θ : AddCircle (2 * Real.pi) ↦ (AddCircle.toCircle θ : ℂ)) :=
    continuous_subtype_val.comp AddCircle.continuous_toCircle
  let ν : Measure ℂ := (μH[1] : Measure ℂ).restrict (Metric.sphere (0 : ℂ) 1)
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    change (μH[1] : Measure ℂ).restrict (Metric.sphere (0 : ℂ) 1) Set.univ < ⊤
    rw [← map_toCircle_volume_eq_hausdorffMeasure_sphere,
      Measure.map_apply hcont.measurable MeasurableSet.univ]
    exact measure_lt_top _ _
  have hφ_circ : AEStronglyMeasurable
      (fun θ : AddCircle (2 * Real.pi) ↦ φ (AddCircle.toCircle θ)) volume := by
    change AEStronglyMeasurable φ ν at hφ
    rw [show ν = Measure.map (fun θ : AddCircle (2 * Real.pi) ↦
        (AddCircle.toCircle θ : ℂ)) volume from
      map_toCircle_volume_eq_hausdorffMeasure_sphere.symm] at hφ
    exact hφ.comp_measurable hcont.measurable
  rw [douglasIntegral_def, _root_.Complex.gagliardoCircleESeminorm_def, hexp]
  have hinner : ∀ x : ℂ,
      (∫⁻ y in Metric.sphere (0 : ℂ) 1, ‖φ x - φ y‖ₑ ^ p / ‖x - y‖ₑ ^ p ∂(μH[1] : Measure ℂ)) =
        ∫⁻ σ : AddCircle (2 * Real.pi),
          ‖φ x - φ (AddCircle.toCircle σ)‖ₑ ^ p / ‖x - (AddCircle.toCircle σ : ℂ)‖ₑ ^ p := by
    intro x
    refine lintegral_sphere_eq_lintegral_addCircle ?_
    exact (((aestronglyMeasurable_const.sub hφ).eNorm.pow_const p).div
      (((continuous_const.sub continuous_id).eNorm.aemeasurable).pow_const p))
  simp_rw [hinner]
  refine lintegral_sphere_eq_lintegral_addCircle ?_
  have hprod_meas : AEMeasurable
      (fun q : ℂ × AddCircle (2 * Real.pi) ↦
        ‖φ q.1 - φ (AddCircle.toCircle q.2)‖ₑ ^ p /
          ‖q.1 - (AddCircle.toCircle q.2 : ℂ)‖ₑ ^ p)
      (ν.prod volume) := by
    have h1 : AEStronglyMeasurable
        (fun q : ℂ × AddCircle (2 * Real.pi) ↦ φ q.1) (ν.prod volume) :=
      hφ.comp_fst
    have h2 : AEStronglyMeasurable
        (fun q : ℂ × AddCircle (2 * Real.pi) ↦ φ (AddCircle.toCircle q.2)) (ν.prod volume) :=
      hφ_circ.comp_snd
    exact (((h1.sub h2).eNorm.pow_const p).div
      ((((continuous_fst.sub (hcont.comp continuous_snd)).eNorm.aemeasurable).pow_const p)))
  exact hprod_meas.lintegral_prod_right'

/-- Real-part circle Gagliardo energy is dominated by the `p`-Douglas integral (`0 < p`). -/
theorem gagliardoCircleESeminorm_re_le_douglasIntegral {p : ℝ} (hp : 0 < p) {φ : ℂ → ℂ}
    (hφ : AEStronglyMeasurable φ ((μH[1] : Measure ℂ).restrict (Metric.sphere (0 : ℂ) 1))) :
    _root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p
        (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).re) ≤
      douglasIntegral p φ := by
  rw [douglasIntegral_eq_gagliardoCircleESeminorm hp.ne' hφ]
  exact _root_.Complex.gagliardoCircleESeminorm_re_le (1 - 1 / p) hp.le
    (fun θ : AddCircle (2 * Real.pi) ↦ φ (AddCircle.toCircle θ))

/-- Imaginary-part circle Gagliardo energy is dominated by the `p`-Douglas integral (`0 < p`). -/
theorem gagliardoCircleESeminorm_im_le_douglasIntegral {p : ℝ} (hp : 0 < p) {φ : ℂ → ℂ}
    (hφ : AEStronglyMeasurable φ ((μH[1] : Measure ℂ).restrict (Metric.sphere (0 : ℂ) 1))) :
    _root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p
        (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).im) ≤
      douglasIntegral p φ := by
  rw [douglasIntegral_eq_gagliardoCircleESeminorm hp.ne' hφ]
  exact _root_.Complex.gagliardoCircleESeminorm_im_le (1 - 1 / p) hp.le
    (fun θ : AddCircle (2 * Real.pi) ↦ φ (AddCircle.toCircle θ))

/-- Continuity of `θ ↦ (φ (toCircle θ)).re` from `ContinuousOn φ (sphere 0 1)`. -/
theorem continuous_re_comp_toCircle {φ : ℂ → ℂ}
    (hφ : ContinuousOn φ (Metric.sphere (0 : ℂ) 1)) :
    Continuous (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).re) := by
  refine _root_.Complex.continuous_re.comp (hφ.comp_continuous
    (continuous_subtype_val.comp AddCircle.continuous_toCircle) fun θ ↦ ?_)
  simp [Circle.norm_coe]

/-- Continuity of `θ ↦ (φ (toCircle θ)).im` from `ContinuousOn φ (sphere 0 1)`. -/
theorem continuous_im_comp_toCircle {φ : ℂ → ℂ}
    (hφ : ContinuousOn φ (Metric.sphere (0 : ℂ) 1)) :
    Continuous (fun θ : AddCircle (2 * Real.pi) ↦ (φ (AddCircle.toCircle θ)).im) := by
  refine _root_.Complex.continuous_im.comp (hφ.comp_continuous
    (continuous_subtype_val.comp AddCircle.continuous_toCircle) fun θ ↦ ?_)
  simp [Circle.norm_coe]

end CircleBridge

/-! ### Part 3: Poisson Kernel Gradient Formula and Uniform/Singular Bounds -/

section KernelGradient

/-- Cartesian Poisson kernel `K(z, ζ) = (1 - ‖z‖²) / ‖ζ - z‖²` for `z, ζ ∈ ℂ`. -/
def cartesianPoissonKernel (z ζ : ℂ) : ℝ :=
  (1 - ‖z‖ ^ 2) / ‖ζ - z‖ ^ 2

/-- Definitional formula for `PaperLib.Complex.cartesianPoissonKernel`. -/
theorem cartesianPoissonKernel_def (z ζ : ℂ) :
    cartesianPoissonKernel z ζ = (1 - ‖z‖ ^ 2) / ‖ζ - z‖ ^ 2 := by
  unfold cartesianPoissonKernel; rfl

/-- Spatial gradient `∇_z K(z, ζ) = (2(1 - |z|²)(ζ - z) - 2|ζ - z|² z) / |ζ - z|⁴`. -/
def cartesianPoissonKernelGrad (z ζ : ℂ) : ℂ :=
  ((‖ζ - z‖ ^ 4)⁻¹ : ℝ) •
    ((2 * (1 - ‖z‖ ^ 2) : ℝ) • (ζ - z) - (2 * ‖ζ - z‖ ^ 2 : ℝ) • z)

/-- Definitional formula for `PaperLib.Complex.cartesianPoissonKernelGrad`. -/
theorem cartesianPoissonKernelGrad_def (z ζ : ℂ) :
    cartesianPoissonKernelGrad z ζ =
      ((‖ζ - z‖ ^ 4)⁻¹ : ℝ) •
        ((2 * (1 - ‖z‖ ^ 2) : ℝ) • (ζ - z) - (2 * ‖ζ - z‖ ^ 2 : ℝ) • z) := by
  unfold cartesianPoissonKernelGrad; rfl

private lemma norm_sub_pos_of_mem_ball {z ζ : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) : 0 < ‖ζ - z‖ := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [Metric.mem_sphere, dist_zero_right] at hζ
  have hrev := norm_sub_norm_le ζ z
  rw [hζ] at hrev
  linarith

private lemma norm_sq_eq_re_sq_add_im_sq (w : ℂ) : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
  rw [_root_.Complex.norm_def, Real.sq_sqrt (_root_.Complex.normSq_nonneg w),
    _root_.Complex.normSq_apply]

/-- Real Fréchet derivative of `z ↦ K(z, ζ)` at any `z ∈ 𝔻` (`ζ ∈ ∂𝔻`). -/
theorem hasFDerivAt_cartesianPoissonKernel {z ζ : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) :
    HasFDerivAt (fun w : ℂ ↦ cartesianPoissonKernel w ζ)
      (innerSL ℝ (cartesianPoissonKernelGrad z ζ)) z := by
  have hne : ‖ζ - z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_sub_pos_of_mem_ball hz hζ).ne'
  have hre_sub : HasFDerivAt (fun w : ℂ ↦ ζ.re - w.re) (-_root_.Complex.reCLM) z := by
    refine ((hasFDerivAt_const ζ.re z).sub (_root_.Complex.reCLM.hasFDerivAt (x := z))).congr_fderiv
      ?_
    ext v; simp
  have him_sub : HasFDerivAt (fun w : ℂ ↦ ζ.im - w.im) (-_root_.Complex.imCLM) z := by
    refine ((hasFDerivAt_const ζ.im z).sub (_root_.Complex.imCLM.hasFDerivAt (x := z))).congr_fderiv
      ?_
    ext v; simp
  have hN_sq : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2) (2 • innerSL ℝ z) z := by
    have hre := _root_.Complex.reCLM.hasFDerivAt (x := z)
    have him := _root_.Complex.imCLM.hasFDerivAt (x := z)
    have hsum : HasFDerivAt (fun w : ℂ ↦ w.re * w.re + w.im * w.im) (2 • innerSL ℝ z) z := by
      refine ((hre.mul hre).add (him.mul him)).congr_fderiv ?_
      ext v; simp; ring
    simpa only [← norm_sq_eq_re_sq_add_im_sq] using hsum
  have hN : HasFDerivAt (fun w : ℂ ↦ 1 - ‖w‖ ^ 2) (-(2 • innerSL ℝ z)) z := by
    refine ((hasFDerivAt_const (1 : ℝ) z).sub hN_sq).congr_fderiv ?_
    ext v; simp
  have hD : HasFDerivAt (fun w : ℂ ↦ ‖ζ - w‖ ^ 2) (-(2 • innerSL ℝ (ζ - z))) z := by
    have hsum : HasFDerivAt (fun w : ℂ ↦ (ζ.re - w.re) * (ζ.re - w.re) +
          (ζ.im - w.im) * (ζ.im - w.im)) (-(2 • innerSL ℝ (ζ - z))) z := by
      refine ((hre_sub.mul hre_sub).add (him_sub.mul him_sub)).congr_fderiv ?_
      ext v; simp; ring
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
    simpa only [_root_.Complex.sub_re, _root_.Complex.sub_im] using
      norm_sq_eq_re_sq_add_im_sq (ζ - w)
  have hD_inv := (hasDerivAt_inv hne).comp_hasFDerivAt z hD
  have hquot : HasFDerivAt (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) * (‖ζ - w‖ ^ 2)⁻¹)
      (innerSL ℝ (cartesianPoissonKernelGrad z ζ)) z := by
    refine (hN.mul hD_inv).congr_fderiv ?_
    ext v
    dsimp only [cartesianPoissonKernelGrad]
    simp only [Function.comp_apply, add_apply, sub_apply, smul_apply, neg_apply,
      map_smul, map_sub, smul_eq_mul]
    have hdz : ‖ζ - z‖ ≠ 0 := (norm_sub_pos_of_mem_ball hz hζ).ne'
    field_simp [hdz]
    ring
  simpa only [cartesianPoissonKernel, div_eq_mul_inv] using hquot

/-- Exact operator-norm identity `‖D_z K(z, ζ)‖_op = ‖∇_z K(z, ζ)‖`. -/
theorem opNorm_fderiv_cartesianPoissonKernel {z ζ : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) :
    ‖fderiv ℝ (fun w : ℂ ↦ cartesianPoissonKernel w ζ) z‖ =
      ‖cartesianPoissonKernelGrad z ζ‖ := by
  rw [(hasFDerivAt_cartesianPoissonKernel hz hζ).fderiv]
  change ‖InnerProductSpace.toDual ℝ ℂ (cartesianPoissonKernelGrad z ζ)‖ = _
  exact LinearIsometryEquiv.norm_map _ _

/-- Continuous differentiability of `z ↦ K(z, ζ)` on `𝔻` for fixed `ζ ∈ ∂𝔻`. -/
theorem contDiffOn_cartesianPoissonKernel {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1)
    (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (fun z : ℂ ↦ cartesianPoissonKernel z ζ) (Metric.ball (0 : ℂ) 1) := by
  have hN : ContDiff ℝ n (fun z : ℂ ↦ 1 - ‖z‖ ^ 2) := by
    have hfun : (fun z : ℂ ↦ 1 - ‖z‖ ^ 2) = fun z : ℂ ↦ 1 - (z.re * z.re + z.im * z.im) := by
      ext z; rw [norm_sq_eq_re_sq_add_im_sq]
    rw [hfun]
    exact contDiff_const.sub ((_root_.Complex.reCLM.contDiff.mul _root_.Complex.reCLM.contDiff).add
      (_root_.Complex.imCLM.contDiff.mul _root_.Complex.imCLM.contDiff))
  have hD : ContDiff ℝ n (fun z : ℂ ↦ ‖ζ - z‖ ^ 2) := by
    have hfun : (fun z : ℂ ↦ ‖ζ - z‖ ^ 2) =
        fun z : ℂ ↦ (ζ.re - z.re) * (ζ.re - z.re) + (ζ.im - z.im) * (ζ.im - z.im) := by
      ext z; rw [norm_sq_eq_re_sq_add_im_sq]; simp
    rw [hfun]
    have hre : ContDiff ℝ n (fun z : ℂ ↦ ζ.re - z.re) :=
      contDiff_const.sub _root_.Complex.reCLM.contDiff
    have him : ContDiff ℝ n (fun z : ℂ ↦ ζ.im - z.im) :=
      contDiff_const.sub _root_.Complex.imCLM.contDiff
    exact (hre.mul hre).add (him.mul him)
  refine (hN.contDiffOn).div hD.contDiffOn fun z hz ↦ ?_
  exact pow_ne_zero 2 (norm_sub_pos_of_mem_ball hz hζ).ne'

/-- General singular gradient bound `‖∇_z K(z, ζ)‖ ≤ 6 / ‖ζ - z‖²` for `z ∈ 𝔻, ζ ∈ ∂𝔻`. -/
theorem norm_cartesianPoissonKernelGrad_le {z ζ : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) :
    ‖cartesianPoissonKernelGrad z ζ‖ ≤ 6 / ‖ζ - z‖ ^ 2 := by
  have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hζ_eq : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
  have hd_pos : 0 < ‖ζ - z‖ := norm_sub_pos_of_mem_ball hz hζ
  have h1z : 1 - ‖z‖ ≤ ‖ζ - z‖ := by
    have := norm_sub_norm_le ζ z
    linarith
  have h1z2 : 1 - ‖z‖ ^ 2 ≤ 2 * ‖ζ - z‖ := by
    nlinarith [norm_nonneg z]
  have hnum : ‖(2 * (1 - ‖z‖ ^ 2) : ℝ) • (ζ - z) - (2 * ‖ζ - z‖ ^ 2 : ℝ) • z‖ ≤
      6 * ‖ζ - z‖ ^ 2 := by
    calc ‖(2 * (1 - ‖z‖ ^ 2) : ℝ) • (ζ - z) - (2 * ‖ζ - z‖ ^ 2 : ℝ) • z‖
        ≤ ‖(2 * (1 - ‖z‖ ^ 2) : ℝ) • (ζ - z)‖ + ‖(2 * ‖ζ - z‖ ^ 2 : ℝ) • z‖ :=
          norm_sub_le _ _
      _ = |2 * (1 - ‖z‖ ^ 2)| * ‖ζ - z‖ + |2 * ‖ζ - z‖ ^ 2| * ‖z‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
      _ = 2 * (1 - ‖z‖ ^ 2) * ‖ζ - z‖ + 2 * ‖ζ - z‖ ^ 2 * ‖z‖ := by
          rw [abs_of_nonneg (by nlinarith [norm_nonneg z]),
            abs_of_nonneg (by positivity)]
      _ ≤ 2 * (2 * ‖ζ - z‖) * ‖ζ - z‖ + 2 * ‖ζ - z‖ ^ 2 * 1 := by
          gcongr
      _ = 6 * ‖ζ - z‖ ^ 2 := by ring
  rw [cartesianPoissonKernelGrad_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  calc (‖ζ - z‖ ^ 4)⁻¹ *
        ‖(2 * (1 - ‖z‖ ^ 2) : ℝ) • (ζ - z) - (2 * ‖ζ - z‖ ^ 2 : ℝ) • z‖
      ≤ (‖ζ - z‖ ^ 4)⁻¹ * (6 * ‖ζ - z‖ ^ 2) := by gcongr
    _ = 6 / ‖ζ - z‖ ^ 2 := by field_simp

/-- Uniform interior gradient bound `‖∇_z K(z, ζ)‖ ≤ 24` for `‖z‖ < 1/2` and `ζ ∈ ∂𝔻`. -/
theorem norm_cartesianPoissonKernelGrad_le_of_norm_lt_half {z ζ : ℂ}
    (hz : ‖z‖ < 1 / 2) (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) :
    ‖cartesianPoissonKernelGrad z ζ‖ ≤ 24 := by
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hζ_eq : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
  have hd : 1 / 2 < ‖ζ - z‖ := by
    have := norm_sub_norm_le ζ z
    linarith
  have hd2 : 1 / 4 < ‖ζ - z‖ ^ 2 := by nlinarith
  calc ‖cartesianPoissonKernelGrad z ζ‖
      ≤ 6 / ‖ζ - z‖ ^ 2 := norm_cartesianPoissonKernelGrad_le hz_ball hζ
    _ ≤ 6 / (1 / 4) := by gcongr
    _ = 24 := by norm_num

/-- Polar kernel denominator identity and lower bound for `1/2 ≤ r < 1` (`δ = 1 - r`):
`‖e^{i(θ-t)} - r e^{iθ}‖² = δ² + r‖e^{it} - 1‖²`. -/
theorem norm_exp_sub_mul_exp_sq (r θ t : ℝ) :
    ‖_root_.Complex.exp (((θ - t : ℝ) : ℂ) * _root_.Complex.I) -
        (r : ℂ) * _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I)‖ ^ 2 =
      (1 - r) ^ 2 + r * ‖_root_.Complex.exp ((t : ℂ) * _root_.Complex.I) - 1‖ ^ 2 := by
  have hfact : _root_.Complex.exp (((θ - t : ℝ) : ℂ) * _root_.Complex.I) -
        (r : ℂ) * _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I) =
      _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I) *
        (_root_.Complex.exp ((-(t : ℂ)) * _root_.Complex.I) - (r : ℂ)) := by
    rw [_root_.Complex.ofReal_sub, sub_mul, mul_sub_left_distrib, ← _root_.Complex.exp_add,
      mul_comm (r : ℂ) _]
    congr 2
    ring
  rw [hfact, norm_mul, _root_.Complex.norm_exp_ofReal_mul_I, one_mul]
  have hconj : ‖_root_.Complex.exp ((-(t : ℂ)) * _root_.Complex.I) - (r : ℂ)‖ =
      ‖_root_.Complex.exp ((t : ℂ) * _root_.Complex.I) - (r : ℂ)‖ := by
    have h := _root_.Complex.norm_conj
      (_root_.Complex.exp ((t : ℂ) * _root_.Complex.I) - (r : ℂ))
    rw [← h, map_sub, _root_.Complex.conj_ofReal, ← _root_.Complex.exp_conj, map_mul,
      _root_.Complex.conj_ofReal, _root_.Complex.conj_I, mul_neg, neg_mul]
  rw [hconj]
  set w := _root_.Complex.exp ((t : ℂ) * _root_.Complex.I)
  have hw_sq : w.re * w.re + w.im * w.im = 1 := by
    rw [← norm_sq_eq_re_sq_add_im_sq, _root_.Complex.norm_exp_ofReal_mul_I, one_pow]
  have h1 : ‖w - 1‖ ^ 2 = 2 - 2 * w.re := by
    rw [norm_sq_eq_re_sq_add_im_sq]
    simp only [_root_.Complex.sub_re, _root_.Complex.one_re, _root_.Complex.sub_im,
      _root_.Complex.one_im, sub_zero]
    linarith
  have h2 : ‖w - (r : ℂ)‖ ^ 2 = 1 - 2 * r * w.re + r ^ 2 := by
    rw [norm_sq_eq_re_sq_add_im_sq]
    simp only [_root_.Complex.sub_re, _root_.Complex.ofReal_re, _root_.Complex.sub_im,
      _root_.Complex.ofReal_im, sub_zero]
    linarith
  nlinarith

/-- Bilipschitz lower bound `(2/π²)(δ² + ‖t‖_{\mathbb{T}_{2π}}²) ≤ ‖e^{i(θ-t)} - r e^{iθ}‖²`
for `1/2 ≤ r` (`δ = 1 - r`). -/
theorem two_div_pi_sq_mul_sq_add_norm_sq_le {r : ℝ} (hr : 1 / 2 ≤ r) (θ t : ℝ) :
    2 / Real.pi ^ 2 * ((1 - r) ^ 2 + ‖(t : AddCircle (2 * Real.pi))‖ ^ 2) ≤
      ‖_root_.Complex.exp (((θ - t : ℝ) : ℂ) * _root_.Complex.I) -
          (r : ℂ) * _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I)‖ ^ 2 := by
  rw [norm_exp_sub_mul_exp_sq r θ t]
  have hchord : 2 / Real.pi * ‖(t : AddCircle (2 * Real.pi))‖ ≤
      ‖_root_.Complex.exp ((t : ℂ) * _root_.Complex.I) - 1‖ := by
    have h := _root_.Complex.two_div_pi_mul_norm_sub_le_circleChordDist
      (t : AddCircle (2 * Real.pi)) 0
    rw [sub_zero, _root_.Complex.circleChordDist_def, AddCircle.toCircle_zero,
      Circle.coe_one, toCircle_coe_eq_exp] at h
    exact h
  have hchord_sq : 4 / Real.pi ^ 2 * ‖(t : AddCircle (2 * Real.pi))‖ ^ 2 ≤
      ‖_root_.Complex.exp ((t : ℂ) * _root_.Complex.I) - 1‖ ^ 2 := by
    calc 4 / Real.pi ^ 2 * ‖(t : AddCircle (2 * Real.pi))‖ ^ 2
        = (2 / Real.pi * ‖(t : AddCircle (2 * Real.pi))‖) ^ 2 := by ring
      _ ≤ ‖_root_.Complex.exp ((t : ℂ) * _root_.Complex.I) - 1‖ ^ 2 := by
          gcongr
  have hpi2 : 2 / Real.pi ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos Real.pi_pos)]
    nlinarith [Real.two_le_pi]
  calc 2 / Real.pi ^ 2 * ((1 - r) ^ 2 + ‖(t : AddCircle (2 * Real.pi))‖ ^ 2)
      = 2 / Real.pi ^ 2 * (1 - r) ^ 2 +
          (1 / 2) * (4 / Real.pi ^ 2 * ‖(t : AddCircle (2 * Real.pi))‖ ^ 2) := by ring
    _ ≤ 1 * (1 - r) ^ 2 + r * ‖_root_.Complex.exp ((t : ℂ) * _root_.Complex.I) - 1‖ ^ 2 := by
        gcongr
    _ = (1 - r) ^ 2 + r * ‖_root_.Complex.exp ((t : ℂ) * _root_.Complex.I) - 1‖ ^ 2 := by ring

/-- Singular boundary-collar gradient bound for `1/2 ≤ r < 1` (`δ = 1 - r`):
`‖∇_z K(r e^{iθ}, e^{i(θ-t)})‖ ≤ 3π² / (δ² + ‖t‖_{\mathbb{T}_{2π}}²)`. -/
theorem norm_cartesianPoissonKernelGrad_polar_le {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r < 1)
    (θ t : ℝ) :
    ‖cartesianPoissonKernelGrad
        ((r : ℂ) * _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I))
        (_root_.Complex.exp (((θ - t : ℝ) : ℂ) * _root_.Complex.I))‖ ≤
      3 * Real.pi ^ 2 / ((1 - r) ^ 2 + ‖(t : AddCircle (2 * Real.pi))‖ ^ 2) := by
  have hz_ball : (r : ℂ) * _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I) ∈
      Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, _root_.Complex.norm_real, Real.norm_eq_abs,
      _root_.Complex.norm_exp_ofReal_mul_I, mul_one, abs_of_nonneg (by linarith)]
    exact hr1
  have hζ_sph : _root_.Complex.exp (((θ - t : ℝ) : ℂ) * _root_.Complex.I) ∈
      Metric.sphere (0 : ℂ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, _root_.Complex.norm_exp_ofReal_mul_I]
  have hpos : 0 < (1 - r) ^ 2 + ‖(t : AddCircle (2 * Real.pi))‖ ^ 2 := by
    have : 0 < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr1)
    positivity
  have hlow := two_div_pi_sq_mul_sq_add_norm_sq_le hr0 θ t
  have hmain := norm_cartesianPoissonKernelGrad_le hz_ball hζ_sph
  calc ‖cartesianPoissonKernelGrad
          ((r : ℂ) * _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I))
          (_root_.Complex.exp (((θ - t : ℝ) : ℂ) * _root_.Complex.I))‖
      ≤ 6 / ‖_root_.Complex.exp (((θ - t : ℝ) : ℂ) * _root_.Complex.I) -
          (r : ℂ) * _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I)‖ ^ 2 := hmain
    _ ≤ 6 / (2 / Real.pi ^ 2 * ((1 - r) ^ 2 + ‖(t : AddCircle (2 * Real.pi))‖ ^ 2)) := by
        gcongr
    _ = 3 * Real.pi ^ 2 / ((1 - r) ^ 2 + ‖(t : AddCircle (2 * Real.pi))‖ ^ 2) := by
        field_simp; norm_num

end KernelGradient

end

end PaperLib.Complex
