/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import TauCeti.Analysis.Sobolev.Wkp.CompactSupport

/-!
# Sobolev–Schwartz Bridges on Whole Euclidean Spaces

This module provides continuous linear bridges between real test functions `𝓓(⊤, ℝ)`,
complex-valued Schwartz functions `𝓢(E, ℂ)`, whole-space `L^p` spaces, and first-order
Sobolev jets `Sobolev1JetLp` under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.Sobolev.gradEntryC`: continuous real-linear functional extracting
  `(⟪v, ·⟫_ℝ : ℂ)`.
* `PaperLib.Analysis.Sobolev.hessEntryC`: continuous real-linear functional extracting
  `(⟪w, · v⟫_ℝ : ℂ)`.
* `PaperLib.Analysis.Sobolev.lpOfTopL`: continuous real-linear identification from
  `Lp F p (volume.restrict ((⊤ : Opens E) : Set E))` to `Lp F p (volume : Measure E)`.
* `PaperLib.Analysis.Sobolev.testFunToSchwartzC`: embedding of real test functions `𝓓(⊤, ℝ)` into
  complex Schwartz functions `𝓢(E, ℂ)`.

## Main results

* `PaperLib.Analysis.Sobolev.gradEntryC_apply`,
  `PaperLib.Analysis.Sobolev.hessEntryC_apply`: pointwise formulas for `gradEntryC` and
  `hessEntryC`.
* `PaperLib.Analysis.Sobolev.lpOfTopL_apply`,
  `PaperLib.Analysis.Sobolev.coeFn_lpOfTopL`: explicit `toLp` formula and almost-everywhere
  coercion identity for `lpOfTopL`.
* `PaperLib.Analysis.Sobolev.testFunToSchwartzC_apply`,
  `PaperLib.Analysis.Sobolev.lineDerivOp_testFunToSchwartzC`,
  `PaperLib.Analysis.Sobolev.secondLineDerivOp_testFunToSchwartzC`,
  `PaperLib.Analysis.Sobolev.laplacian_testFunToSchwartzC`: pointwise value, first and second
  directional derivatives, and Laplacian of `testFunToSchwartzC φ` in terms of
  `iteratedGradientTestFunction`.
* `PaperLib.Analysis.Sobolev.w1p_value_ae_eq_zero_to_jet`: compact-support vanishing of `W1p.value`
  transfers to vanishing of the full first-order jet `Sobolev1JetLp` outside the compact set.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics **19**,
  AMS, 2010, ISBN 978-0-8218-4974-3, Chapter 5.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer, 2001, ISBN 978-3-540-41160-4, Chapter 7.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics **249**,
  Springer, 2014, ISBN 978-1-4939-1193-6, Chapter 2.
-/

public section

noncomputable section

namespace PaperLib.Analysis.Sobolev

open Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Laplacian LineDeriv NNReal Real
  SchwartzMap Topology

/-- Continuous real-linear extraction of the directional derivative entry `⟪v, x⟫_ℝ` viewed in
`ℂ`. -/
def gradEntryC {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : E) :
    E →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (innerSL ℝ v)

@[simp]
theorem gradEntryC_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v x : E) : gradEntryC v x = (⟪v, x⟫_ℝ : ℂ) := by
  unfold gradEntryC; rfl

/-- Continuous real-linear extraction of the Hessian entry `⟪w, A v⟫_ℝ` viewed in `ℂ`. -/
def hessEntryC {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v w : E) :
    (E →L[ℝ] E) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ E v))

@[simp]
theorem hessEntryC_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v w : E) (A : E →L[ℝ] E) : hessEntryC v w A = (⟪w, A v⟫_ℝ : ℂ) := by
  unfold hessEntryC; rfl

/-- Continuous real-linear identification from `L^p(volume|_{⊤})` to `L^p(volume)`. -/
def lpOfTopL (E F : Type*) [TopologicalSpace E] [MeasureSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp F p (volume.restrict ((⊤ : Opens E) : Set E)) →L[ℝ] Lp F p (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ((Lp.memLp u).mono_measure (by rw [Opens.coe_top, Measure.restrict_univ])).toLp u
      map_add' := fun u v ↦ by
        apply Lp.ext
        have hu : MemLp (u : E → F) p volume :=
          (Lp.memLp u).mono_measure (by rw [Opens.coe_top, Measure.restrict_univ])
        have hv : MemLp (v : E → F) p volume :=
          (Lp.memLp v).mono_measure (by rw [Opens.coe_top, Measure.restrict_univ])
        have huv : MemLp ((u + v : Lp F p (volume.restrict ((⊤ : Opens E) : Set E))) : E → F)
            p volume :=
          (Lp.memLp (u + v)).mono_measure (by rw [Opens.coe_top, Measure.restrict_univ])
        have hadd : ((u + v : Lp F p (volume.restrict ((⊤ : Opens E) : Set E))) : E → F) =ᵐ[volume]
            (u : E → F) + (v : E → F) :=
          (Lp.coeFn_add u v).filter_mono (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
        filter_upwards [huv.coeFn_toLp, hu.coeFn_toLp, hv.coeFn_toLp,
          Lp.coeFn_add (hu.toLp u) (hv.toLp v), hadd] with x h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply]
      map_smul' := fun c u ↦ by
        apply Lp.ext
        have hu : MemLp (u : E → F) p volume :=
          (Lp.memLp u).mono_measure (by rw [Opens.coe_top, Measure.restrict_univ])
        have hcu : MemLp ((c • u : Lp F p (volume.restrict ((⊤ : Opens E) : Set E))) : E → F)
            p volume :=
          (Lp.memLp (c • u)).mono_measure (by rw [Opens.coe_top, Measure.restrict_univ])
        have hsmul :
            ((c • u : Lp F p (volume.restrict ((⊤ : Opens E) : Set E))) : E → F) =ᵐ[volume]
              c • (u : E → F) :=
          (Lp.coeFn_smul c u).filter_mono (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
        filter_upwards [hcu.coeFn_toLp, hu.coeFn_toLp, Lp.coeFn_smul c (hu.toLp u), hsmul]
          with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, h4, Pi.smul_apply] }
    1 (fun u ↦ by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      have hu : MemLp (u : E → F) p volume :=
        (Lp.memLp u).mono_measure (by rw [Opens.coe_top, Measure.restrict_univ])
      have heq : eLpNorm ((hu.toLp u : Lp F p (volume : Measure E)) : E → F) p
          (volume : Measure E) =
          eLpNorm (u : E → F) p (volume.restrict ((⊤ : Opens E) : Set E)) := by
        rw [eLpNorm_congr_ae hu.coeFn_toLp]
        exact le_antisymm
          (eLpNorm_mono_measure _ (by rw [Opens.coe_top, Measure.restrict_univ]))
          (eLpNorm_mono_measure _ (by rw [Opens.coe_top, Measure.restrict_univ]))
      exact congrArg ENNReal.toReal heq ▸ le_rfl)

/-- Explicit `toLp` representation of `lpOfTopL E F p u`. -/
theorem lpOfTopL_apply (E F : Type*) [TopologicalSpace E] [MeasureSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : Lp F p (volume.restrict ((⊤ : Opens E) : Set E))) :
    (lpOfTopL E F p u : Lp F p (volume : Measure E)) =
      ((Lp.memLp u).mono_measure (by rw [Opens.coe_top, Measure.restrict_univ])).toLp u := by
  unfold lpOfTopL; rfl

/-- Almost-everywhere equality between the function representative of `lpOfTopL E F p u` and `u`. -/
theorem coeFn_lpOfTopL {E F : Type*} [TopologicalSpace E] [MeasureSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Lp F p (volume.restrict ((⊤ : Opens E) : Set E))) :
    (lpOfTopL E F p u : E → F) =ᵐ[volume] (u : E → F) := by
  unfold lpOfTopL
  exact ((Lp.memLp u).mono_measure (by rw [Opens.coe_top, Measure.restrict_univ])).coeFn_toLp

/-- Embed a real-valued test function on `⊤ : Opens E` as a complex-valued Schwartz function on
`E`. -/
def testFunToSchwartzC {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : 𝓓((⊤ : Opens E), ℝ)) : 𝓢(E, ℂ) :=
  (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)

@[simp]
theorem testFunToSchwartzC_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : 𝓓((⊤ : Opens E), ℝ)) (x : E) :
    testFunToSchwartzC φ x = (φ x : ℂ) := by
  unfold testFunToSchwartzC; rfl

/-- First directional derivative of `testFunToSchwartzC φ` expressed via `gradEntryC` and
`iteratedGradientTestFunction φ 0`. -/
theorem lineDerivOp_testFunToSchwartzC {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (φ : 𝓓((⊤ : Opens E), ℝ)) (v x : E) :
    (∂_{v} (testFunToSchwartzC φ)) x = gradEntryC v (iteratedGradientTestFunction φ 0 x) := by
  have hfun : (testFunToSchwartzC φ : E → ℂ) = Complex.ofRealCLM ∘ (φ : E → ℝ) :=
    funext fun y ↦ testFunToSchwartzC_apply φ y
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hfun,
    (Complex.ofRealCLM.hasFDerivAt.comp x
      ((φ.contDiff.differentiable (by simp)) x).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, gradEntryC_apply,
    iteratedGradientTestFunction_zero]
  rw [real_inner_comm, inner_gradient_left]

/-- Second directional derivative of `testFunToSchwartzC φ` expressed via `hessEntryC` and
`iteratedGradientTestFunction φ 1`. -/
theorem secondLineDerivOp_testFunToSchwartzC {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (φ : 𝓓((⊤ : Opens E), ℝ)) (v w x : E) :
    (∂_{v} (∂_{w} (testFunToSchwartzC φ))) x =
      hessEntryC v w (iteratedGradientTestFunction φ 1 x) := by
  let g : 𝓢(E, ℂ) := ∂_{w} (testFunToSchwartzC φ)
  have hfun : (g : E → ℂ) = gradEntryC w ∘ iteratedGradientTestFunction φ 0 :=
    funext fun y ↦ lineDerivOp_testFunToSchwartzC φ w y
  have hg_diff : DifferentiableAt ℝ (iteratedGradientTestFunction φ 0) x :=
    (contDiff_iteratedGradientTestFunction φ 0).differentiable (by simp) x
  change (∂_{v} g) x = _
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hfun,
    ((gradEntryC w).hasFDerivAt.comp x hg_diff.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, gradEntryC_apply, hessEntryC_apply,
    iteratedGradientTestFunction_succ]

/-- Laplacian of `testFunToSchwartzC φ` expanded over a finite orthonormal basis via
`hessEntryC` and `iteratedGradientTestFunction φ 1`. -/
theorem laplacian_testFunToSchwartzC {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (φ : 𝓓((⊤ : Opens E), ℝ)) (x : E) :
    (Δ (testFunToSchwartzC φ)) x =
      ∑ k : ι, hessEntryC (b k) (b k) (iteratedGradientTestFunction φ 1 x) := by
  rw [SchwartzMap.laplacian_eq_sum b, sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ secondLineDerivOp_testFunToSchwartzC φ (b k) (b k) x

/-- If the value component of `u : W1p volume ⊤ p` vanishes `volume`-almost everywhere outside a
compact set `K`, then the entire Sobolev `1`-jet `(u : Sobolev1JetLp volume ⊤ p)` vanishes
`volume.restrict ⊤`-almost everywhere outside `K`. -/
theorem w1p_value_ae_eq_zero_to_jet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p (volume : Measure E) ⊤ p)
    {K : Set E} (hK : IsCompact K)
    (hu : ∀ᵐ x ∂(volume : Measure E), x ∉ K → W1p.value u x = 0) :
    ∀ᵐ x ∂(volume.restrict ((⊤ : Opens E) : Set E)), x ∉ K →
      (u : Sobolev1JetLp (volume : Measure E) ⊤ p) x = 0 := by
  let V : Opens E := ⟨Kᶜ, hK.isClosed.isOpen_compl⟩
  have hvalV : ∀ᵐ x ∂volume.restrict (V : Set E), W1p.value u x = 0 := by
    rw [ae_restrict_iff' V.isOpen.measurableSet]
    filter_upwards [hu] with x hx hxV
    exact hx hxV
  have hjetV := (ae_restrict_iff' V.isOpen.measurableSet).1
    (W1p.coe_ae_eq_zero_of_value_ae_eq_zero le_top hvalV)
  exact ae_restrict_of_ae (by simpa [V] using hjetV)

end PaperLib.Analysis.Sobolev
