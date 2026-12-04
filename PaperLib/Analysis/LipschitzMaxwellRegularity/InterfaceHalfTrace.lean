/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.InterfaceChartMeasure
public import TauCeti.Analysis.Sobolev.Trace.IntegrationByParts
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
public import TauCeti.Analysis.Sobolev.W1p.Multiplication

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Half-space traces on `Euclid3` and bilinear Gauss–Green

This file transports `TauCeti.W1p.hyperplaneTrace`, `TauCeti.W1p.halfSpaceTrace`, and
`TauCeti.W1p.setIntegral_fderiv_mul_value_add_mul_inner_gradient` through `nsSplit3Equiv`
and `euclid3SplitNegEquiv` to define `hyperplaneTrace3`, `halfSpaceTrace3`, and
`lowerHalfSpaceTrace3`, together with the bilinear Gauss–Green identity
`setIntegral_upperHalfSpace3_inner_e2_add` pairing `G ∈ H¹(ℝ³₊)` against
`v ∈ H¹(ℝ³)` and the cutoff trace formula `halfSpaceTrace3_contDiffSMul_ae`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace Metric
open scoped ContDiff Distributions Gradient ENNReal InnerProductSpace

namespace MeasureTheory

/-! ### Half-spaces and traces on `Euclid3` -/

section HalfSpaceTraces

/-- Open upper half-space $\{y \in \mathbb{R}^3 : y_2 > 0\}$. -/
def nsUpperHalf3 : Opens Euclid3 :=
  ⟨{y : Euclid3 | 0 < y 2},
    isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous⟩

/-- Function-level unfolding of `nsUpperHalf3`. -/
theorem upperHalfSpace3_def :
    (nsUpperHalf3 : Set Euclid3) = {y : Euclid3 | 0 < y 2} := by rfl

@[simp] theorem mem_uHalfSpace3_ns {y : Euclid3} :
    y ∈ nsUpperHalf3 ↔ 0 < y 2 := by rfl

/-- Open lower half-space $\{y \in \mathbb{R}^3 : y_2 < 0\}$. -/
def nsLowerHalf3 : Opens Euclid3 :=
  ⟨{y : Euclid3 | y 2 < 0},
    isOpen_lt (EuclideanSpace.proj (2 : Fin 3)).continuous continuous_const⟩

/-- Function-level unfolding of `nsLowerHalf3`. -/
theorem lowerHalfSpace3_def :
    (nsLowerHalf3 : Set Euclid3) = {y : Euclid3 | y 2 < 0} := by rfl

@[simp] theorem mem_lHalfSpace3_ns {y : Euclid3} :
    y ∈ nsLowerHalf3 ↔ y 2 < 0 := by rfl

/-- Linear isometry $\mathbb{R}^3 \simeq \mathbb{R} \times \mathbb{R}^2$ sending
$y \mapsto (-y_2, y')$, mapping `nsLowerHalf3` onto `TauCeti.normalHalfSpace 0`. -/
def euclid3SplitNegEquiv : Euclid3 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × NsEuc2) :=
  nsSplit3Equiv.trans (TauCeti.normalLinearReflection NsEuc2)

@[simp] theorem euclid3SplitNegEquiv_apply (y : Euclid3) :
    euclid3SplitNegEquiv y = WithLp.toLp 2 (-y 2, tangentialCoord y) := by
  simp [euclid3SplitNegEquiv]

@[simp] theorem euclid3SplitNegEquiv_symm_apply (p : WithLp 2 (ℝ × NsEuc2)) :
    euclid3SplitNegEquiv.symm p =
      nsSplit3Equiv.symm (WithLp.toLp 2 (-p.fst, p.snd)) := by
  simp [euclid3SplitNegEquiv, LinearIsometryEquiv.symm_trans]

theorem euclid3SplitEquiv_symm_coord_two (p : WithLp 2 (ℝ × NsEuc2)) :
    nsSplit3Equiv.symm p 2 = p.fst := by
  have h := congrArg (fun q : WithLp 2 (ℝ × NsEuc2) ↦ q.fst)
    (nsSplit3Equiv.apply_symm_apply p)
  simpa only [euclid3SplitEquiv_apply, WithLp.toLp_fst] using h

theorem tangentialCoord_euclid3SplitEquiv_symm (p : WithLp 2 (ℝ × NsEuc2)) :
    tangentialCoord (nsSplit3Equiv.symm p) = p.snd := by
  have h := congrArg (fun q : WithLp 2 (ℝ × NsEuc2) ↦ q.snd)
    (nsSplit3Equiv.apply_symm_apply p)
  simpa only [euclid3SplitEquiv_apply, WithLp.toLp_snd] using h

theorem euclid3SplitEquiv_e2Vec :
    nsSplit3Equiv e2V = WithLp.toLp 2 (1, (0 : NsEuc2)) := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · simp
  · simp

theorem euclid3SplitEquiv_symm_one_zero :
    nsSplit3Equiv.symm (WithLp.toLp 2 (1, (0 : NsEuc2))) = e2V := by
  rw [← euclid3SplitEquiv_e2Vec, LinearIsometryEquiv.symm_apply_apply]

/-- Preimage of the whole space under `nsSplit3Equiv.symm`. -/
theorem preimage_euclid3SplitEquiv_symm_top :
    ((⊤ : Opens (WithLp 2 (ℝ × NsEuc2))) : Set (WithLp 2 (ℝ × NsEuc2))) =
      nsSplit3Equiv.symm.toAffineIsometryEquiv ⁻¹'
        ((⊤ : Opens Euclid3) : Set Euclid3) := by
  ext p; simp

/-- Preimage of `nsUpperHalf3` under `nsSplit3Equiv.symm` is `normalHalfSpace 0`. -/
theorem preimage_euclid3SplitEquiv_symm_upper :
    (TauCeti.normalHalfSpace (E := NsEuc2) 0 : Set (WithLp 2 (ℝ × NsEuc2))) =
      nsSplit3Equiv.symm.toAffineIsometryEquiv ⁻¹' (nsUpperHalf3 : Set Euclid3) := by
  ext p
  simp [TauCeti.mem_normalHalfSpace]

/-- Preimage of `nsLowerHalf3` under `euclid3SplitNegEquiv.symm` is `normalHalfSpace 0`. -/
theorem preimage_euclid3SplitNegEquiv_symm_lower :
    (TauCeti.normalHalfSpace (E := NsEuc2) 0 : Set (WithLp 2 (ℝ × NsEuc2))) =
      euclid3SplitNegEquiv.symm.toAffineIsometryEquiv ⁻¹' (nsLowerHalf3 : Set Euclid3) := by
  ext p
  simp [TauCeti.mem_normalHalfSpace]

/-- Whole-space $H^1(\mathbb{R}^3) \to L^2(\mathbb{R}^2)$ trace onto $\{y_2 = 0\}$. -/
def hyperplaneTrace3 :
    TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 →L[ℝ] Lp ℝ 2 (volume : Measure NsEuc2) :=
  (TauCeti.W1p.hyperplaneTrace (E := NsEuc2) (p := 2) ENNReal.ofNat_ne_top 0).comp
    (TauCeti.W1p.compAffineIsometryEquivL nsSplit3Equiv.symm.toAffineIsometryEquiv
      preimage_euclid3SplitEquiv_symm_top)

/-- Function-level unfolding of `hyperplaneTrace3`. -/
theorem hyperplaneTrace3_apply (u : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2) :
    hyperplaneTrace3 u =
      TauCeti.W1p.hyperplaneTrace (E := NsEuc2) (p := 2) ENNReal.ofNat_ne_top 0
        (TauCeti.W1p.compAffineIsometryEquivL nsSplit3Equiv.symm.toAffineIsometryEquiv
          preimage_euclid3SplitEquiv_symm_top u) := by rfl

/-- Upper half-space $H^1(\mathbb{R}^3_+) \to L^2(\mathbb{R}^2)$ trace onto $\{y_2 = 0\}$. -/
def halfSpaceTrace3 :
    TauCeti.W1p (volume : Measure Euclid3) nsUpperHalf3 2 →L[ℝ]
      Lp ℝ 2 (volume : Measure NsEuc2) :=
  (TauCeti.W1p.halfSpaceTrace (E := NsEuc2) (p := 2) ENNReal.ofNat_ne_top 0).comp
    (TauCeti.W1p.compAffineIsometryEquivL nsSplit3Equiv.symm.toAffineIsometryEquiv
      preimage_euclid3SplitEquiv_symm_upper)

/-- Function-level unfolding of `halfSpaceTrace3`. -/
theorem halfSpaceTrace3_apply (u : TauCeti.W1p (volume : Measure Euclid3) nsUpperHalf3 2) :
    halfSpaceTrace3 u =
      TauCeti.W1p.halfSpaceTrace (E := NsEuc2) (p := 2) ENNReal.ofNat_ne_top 0
        (TauCeti.W1p.compAffineIsometryEquivL nsSplit3Equiv.symm.toAffineIsometryEquiv
          preimage_euclid3SplitEquiv_symm_upper u) := by rfl

/-- Lower half-space $H^1(\mathbb{R}^3_-) \to L^2(\mathbb{R}^2)$ trace onto $\{y_2 = 0\}$. -/
def lowerHalfSpaceTrace3 :
    TauCeti.W1p (volume : Measure Euclid3) nsLowerHalf3 2 →L[ℝ]
      Lp ℝ 2 (volume : Measure NsEuc2) :=
  (TauCeti.W1p.halfSpaceTrace (E := NsEuc2) (p := 2) ENNReal.ofNat_ne_top 0).comp
    (TauCeti.W1p.compAffineIsometryEquivL euclid3SplitNegEquiv.symm.toAffineIsometryEquiv
      preimage_euclid3SplitNegEquiv_symm_lower)

/-- Function-level unfolding of `lowerHalfSpaceTrace3`. -/
theorem lowerHalfSpaceTrace3_apply (u : TauCeti.W1p (volume : Measure Euclid3) nsLowerHalf3 2) :
    lowerHalfSpaceTrace3 u =
      TauCeti.W1p.halfSpaceTrace (E := NsEuc2) (p := 2) ENNReal.ofNat_ne_top 0
        (TauCeti.W1p.compAffineIsometryEquivL euclid3SplitNegEquiv.symm.toAffineIsometryEquiv
          preimage_euclid3SplitNegEquiv_symm_lower u) := by rfl

/-- The upper half-space trace does not increase the $H^1$ norm. -/
theorem norm_halfSpaceTrace3_le (u : TauCeti.W1p (volume : Measure Euclid3) nsUpperHalf3 2) :
    ‖halfSpaceTrace3 u‖ ≤ ‖u‖ :=
  (TauCeti.W1p.norm_halfSpaceTrace_le_norm 0 _).trans
    (TauCeti.W1p.norm_compAffineIsometryEquivL_le _ _ u)

/-- The lower half-space trace does not increase the $H^1$ norm. -/
theorem norm_lowerHalfSpaceTrace3_le
    (u : TauCeti.W1p (volume : Measure Euclid3) nsLowerHalf3 2) :
    ‖lowerHalfSpaceTrace3 u‖ ≤ ‖u‖ :=
  (TauCeti.W1p.norm_halfSpaceTrace_le_norm 0 _).trans
    (TauCeti.W1p.norm_compAffineIsometryEquivL_le _ _ u)

/-- The hyperplane trace is controlled by the upper half-space norm. -/
theorem norm_hyperplaneTrace3_le_norm (u : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2) :
    ‖hyperplaneTrace3 u‖ ≤ ‖u‖ :=
  (TauCeti.W1p.norm_hyperplaneTrace_le_norm_restrictL 0 _).trans
    ((TauCeti.W1p.norm_restrictL_le _ _).trans
      (TauCeti.W1p.norm_compAffineIsometryEquivL_le _ _ u))

/-- Restricting a whole-space $H^1(\mathbb{R}^3)$ function to `nsUpperHalf3` preserves its
trace on $\{y_2 = 0\}$. -/
theorem halfSpaceTrace3_restrictL (u : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2) :
    halfSpaceTrace3 (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) u) =
      hyperplaneTrace3 u := by
  rw [halfSpaceTrace3_apply, hyperplaneTrace3_apply,
    ← TauCeti.W1p.halfSpaceTrace_restrictL (p := 2) ENNReal.ofNat_ne_top 0]
  congr 1
  refine TauCeti.W1p.ext_value (Lp.ext ?_)
  have hmp : MeasurePreserving nsSplit3Equiv.symm.toAffineIsometryEquiv
      (volume.restrict (TauCeti.normalHalfSpace (E := NsEuc2) 0 : Set _))
      (volume.restrict (nsUpperHalf3 : Set Euclid3)) := by
    refine ⟨nsSplit3Equiv.symm.continuous.measurable, ?_⟩
    rw [preimage_euclid3SplitEquiv_symm_upper]
    change Measure.map nsSplit3Equiv.symm
        (volume.restrict (nsSplit3Equiv.symm ⁻¹' (nsUpperHalf3 : Set Euclid3))) =
      volume.restrict (nsUpperHalf3 : Set Euclid3)
    rw [← Measure.restrict_map nsSplit3Equiv.symm.continuous.measurable
      nsUpperHalf3.isOpen.measurableSet, nsSplit3Equiv.symm.measurePreserving.map_eq]
  filter_upwards [
    TauCeti.W1p.value_compAffineIsometryEquivL_ae nsSplit3Equiv.symm.toAffineIsometryEquiv
      preimage_euclid3SplitEquiv_symm_upper
      (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) u),
    TauCeti.W1p.value_restrictL_ae (le_top : TauCeti.normalHalfSpace (E := NsEuc2) 0 ≤ ⊤)
      (TauCeti.W1p.compAffineIsometryEquivL nsSplit3Equiv.symm.toAffineIsometryEquiv
        preimage_euclid3SplitEquiv_symm_top u),
    ae_restrict_of_ae_restrict_of_subset (subset_univ _)
      (TauCeti.W1p.value_compAffineIsometryEquivL_ae nsSplit3Equiv.symm.toAffineIsometryEquiv
        preimage_euclid3SplitEquiv_symm_top u),
    hmp.quasiMeasurePreserving.ae
      (TauCeti.W1p.value_restrictL_ae (le_top : nsUpperHalf3 ≤ ⊤) u)]
    with p h1 h2 h3 h4
  exact h1.trans (h4.trans (h2.trans h3).symm)

/-- On whole-space test functions, `hyperplaneTrace3` agrees a.e. with restriction to
$\{y_2 = 0\}$. -/
theorem hyperplaneTrace3_ofTestFunction_ae (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) :
    hyperplaneTrace3 (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) =ᵐ[volume]
      fun y' : NsEuc2 ↦ φ (nsSplit3Equiv.symm (WithLp.toLp 2 (0, y'))) := by
  let ψ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × NsEuc2))), ℝ) :=
    TestFunction.mk (fun p ↦ φ (nsSplit3Equiv.symm p))
      (φ.contDiff.comp nsSplit3Equiv.symm.contDiff)
      (φ.hasCompactSupport.comp_isClosedEmbedding
        nsSplit3Equiv.symm.toHomeomorph.isClosedEmbedding)
      (subset_univ _)
  have hcomp : TauCeti.W1p.compAffineIsometryEquivL nsSplit3Equiv.symm.toAffineIsometryEquiv
      preimage_euclid3SplitEquiv_symm_top (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
      TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 ψ := by
    refine TauCeti.W1p.ext_value (Lp.ext ?_)
    have hφae := TauCeti.testFunctionLp_apply_ae (mu := (volume : Measure Euclid3)) 2 φ
    simp only [Opens.coe_top, Measure.restrict_univ] at hφae
    have hψae := TauCeti.testFunctionLp_apply_ae
      (mu := (volume : Measure (WithLp 2 (ℝ × NsEuc2)))) 2 ψ
    simp only [Opens.coe_top, Measure.restrict_univ] at hψae
    have hmp := nsSplit3Equiv.symm.measurePreserving
    filter_upwards [
      TauCeti.W1p.value_compAffineIsometryEquivL_ae nsSplit3Equiv.symm.toAffineIsometryEquiv
        preimage_euclid3SplitEquiv_symm_top (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ),
      ae_restrict_of_ae (hmp.quasiMeasurePreserving.ae hφae),
      ae_restrict_of_ae hψae] with p h1 h2 h3
    rw [h1, TauCeti.W1p.value_ofTestFunctionₗ, TauCeti.W1p.value_ofTestFunctionₗ, h3]
    change TauCeti.testFunctionLp 2 φ (nsSplit3Equiv.symm p) = φ (nsSplit3Equiv.symm p)
    exact h2
  rw [hyperplaneTrace3_apply, hcomp]
  exact TauCeti.W1p.hyperplaneTrace_ofTestFunction_apply_ae (p := 2) ENNReal.ofNat_ne_top 0 ψ

private lemma compNeg_restrictL_ofTestFunction (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) :
    TauCeti.W1p.compAffineIsometryEquivL euclid3SplitNegEquiv.symm.toAffineIsometryEquiv
      preimage_euclid3SplitNegEquiv_symm_lower
      (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) =
      TauCeti.W1p.restrictL (le_top : TauCeti.normalHalfSpace (E := NsEuc2) 0 ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2
          (TestFunction.mk (fun p ↦ φ (euclid3SplitNegEquiv.symm p))
            (φ.contDiff.comp euclid3SplitNegEquiv.symm.contDiff)
            (φ.hasCompactSupport.comp_isClosedEmbedding
              euclid3SplitNegEquiv.symm.toHomeomorph.isClosedEmbedding)
            (subset_univ _))) := by
  let ψ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × NsEuc2))), ℝ) :=
    TestFunction.mk (fun p ↦ φ (euclid3SplitNegEquiv.symm p))
      (φ.contDiff.comp euclid3SplitNegEquiv.symm.contDiff)
      (φ.hasCompactSupport.comp_isClosedEmbedding
        euclid3SplitNegEquiv.symm.toHomeomorph.isClosedEmbedding)
      (subset_univ _)
  refine TauCeti.W1p.ext_value (Lp.ext ?_)
  have hφae := TauCeti.testFunctionLp_apply_ae (mu := (volume : Measure Euclid3)) 2 φ
  simp only [Opens.coe_top, Measure.restrict_univ] at hφae
  have hψae := TauCeti.testFunctionLp_apply_ae
    (mu := (volume : Measure (WithLp 2 (ℝ × NsEuc2)))) 2 ψ
  simp only [Opens.coe_top, Measure.restrict_univ] at hψae
  have hmp : MeasurePreserving euclid3SplitNegEquiv.symm.toAffineIsometryEquiv
      (volume.restrict (TauCeti.normalHalfSpace (E := NsEuc2) 0 : Set _))
      (volume.restrict (nsLowerHalf3 : Set Euclid3)) := by
    refine ⟨euclid3SplitNegEquiv.symm.continuous.measurable, ?_⟩
    rw [preimage_euclid3SplitNegEquiv_symm_lower]
    change Measure.map euclid3SplitNegEquiv.symm
        (volume.restrict (euclid3SplitNegEquiv.symm ⁻¹' (nsLowerHalf3 : Set Euclid3))) =
      volume.restrict (nsLowerHalf3 : Set Euclid3)
    rw [← Measure.restrict_map euclid3SplitNegEquiv.symm.continuous.measurable
      nsLowerHalf3.isOpen.measurableSet, euclid3SplitNegEquiv.symm.measurePreserving.map_eq]
  filter_upwards [
    TauCeti.W1p.value_compAffineIsometryEquivL_ae euclid3SplitNegEquiv.symm.toAffineIsometryEquiv
      preimage_euclid3SplitNegEquiv_symm_lower
      (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)),
    TauCeti.W1p.value_restrictL_ae (le_top : TauCeti.normalHalfSpace (E := NsEuc2) 0 ≤ ⊤)
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 ψ),
    hmp.quasiMeasurePreserving.ae
      (TauCeti.W1p.value_restrictL_ae (le_top : nsLowerHalf3 ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)),
    ae_restrict_of_ae (euclid3SplitNegEquiv.symm.measurePreserving.quasiMeasurePreserving.ae
      hφae),
    ae_restrict_of_ae hψae] with p h1 h2 h3 h4 h5
  rw [h1, h3, TauCeti.W1p.value_ofTestFunctionₗ, h2, TauCeti.W1p.value_ofTestFunctionₗ, h5]
  change TauCeti.testFunctionLp 2 φ (euclid3SplitNegEquiv.symm p) =
    φ (euclid3SplitNegEquiv.symm p)
  exact h4

private lemma lowerHalfSpaceTrace3_restrictL_ofTestFunction
    (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) :
    lowerHalfSpaceTrace3 (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) =
      hyperplaneTrace3 (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) := by
  let ψ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × NsEuc2))), ℝ) :=
    TestFunction.mk (fun p ↦ φ (euclid3SplitNegEquiv.symm p))
      (φ.contDiff.comp euclid3SplitNegEquiv.symm.contDiff)
      (φ.hasCompactSupport.comp_isClosedEmbedding
        euclid3SplitNegEquiv.symm.toHomeomorph.isClosedEmbedding)
      (subset_univ _)
  rw [lowerHalfSpaceTrace3_apply, compNeg_restrictL_ofTestFunction φ,
    TauCeti.W1p.halfSpaceTrace_restrictL (p := 2) ENNReal.ofNat_ne_top 0]
  refine Lp.ext ?_
  filter_upwards [TauCeti.W1p.hyperplaneTrace_ofTestFunction_apply_ae (p := 2)
      ENNReal.ofNat_ne_top 0 ψ,
    hyperplaneTrace3_ofTestFunction_ae φ] with y' h1 h2
  rw [h1, h2]
  change φ (euclid3SplitNegEquiv.symm (WithLp.toLp 2 (0, y'))) = _
  simp

/-- Restricting a whole-space $H^1(\mathbb{R}^3)$ function to `nsLowerHalf3` also preserves its
trace on $\{y_2 = 0\}$. -/
theorem lowerHalfSpaceTrace3_restrictL (u : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2) :
    lowerHalfSpaceTrace3 (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) u) =
      hyperplaneTrace3 u := by
  have hcL : Continuous fun w : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 ↦
      lowerHalfSpaceTrace3 (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) w) :=
    lowerHalfSpaceTrace3.continuous.comp (TauCeti.W1p.restrictL _).continuous
  exact (TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure Euclid3)) (p := 2)
    ENNReal.ofNat_ne_top).induction_on u (isClosed_eq hcL hyperplaneTrace3.continuous)
    lowerHalfSpaceTrace3_restrictL_ofTestFunction

/-- **Gauss–Green formula on `nsUpperHalf3` against a compactly supported `C¹` function.**
For `G ∈ H¹(ℝ³₊)` and compactly supported `χ ∈ C¹(ℝ³)`:
$$\int_{\mathbb{R}^3_+} \bigl(\partial_2 \chi \cdot G + \chi \cdot \partial_2 G\bigr)\,dy
  = -\int_{\mathbb{R}^2} (\mathrm{Tr}\, G)(y')\,\chi(y', 0)\,dy'.$$ -/
theorem setIntegral_upperHalfSpace3_fderiv_e2_add
    (G : TauCeti.W1p (volume : Measure Euclid3) nsUpperHalf3 2)
    {χ : Euclid3 → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) :
    ∫ y in nsUpperHalf3,
        (fderiv ℝ χ y e2V * TauCeti.W1p.value G y +
          χ y * ⟪e2V, TauCeti.W1p.gradient G y⟫_ℝ) =
      -(∫ y' : NsEuc2,
        halfSpaceTrace3 G y' * χ (nsSplit3Equiv.symm (WithLp.toLp 2 (0, y')))) := by
  let e := nsSplit3Equiv.symm
  let G' := TauCeti.W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv
    preimage_euclid3SplitEquiv_symm_upper G
  let χ' : WithLp 2 (ℝ × NsEuc2) → ℝ := fun p ↦ χ (e p)
  have hχ' : ContDiff ℝ 1 χ' := hχ.comp e.contDiff
  have hχ'c : HasCompactSupport χ' :=
    hχc.comp_isClosedEmbedding e.toHomeomorph.isClosedEmbedding
  let v : WithLp 2 (ℝ × NsEuc2) := WithLp.toLp 2 (1, (0 : NsEuc2))
  have hgg := TauCeti.W1p.setIntegral_fderiv_mul_value_add_mul_inner_gradient
    (E := NsEuc2) (p := 2) ENNReal.ofNat_ne_top 0 G' hχ' hχ'c v
  have hv_fst : v.fst = 1 := rfl
  rw [hv_fst, one_mul] at hgg
  have hev : e v = e2V := euclid3SplitEquiv_symm_one_zero
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  have hpre := hmp.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
    (fun y ↦ fderiv ℝ χ y e2V * TauCeti.W1p.value G y +
      χ y * ⟪e2V, TauCeti.W1p.gradient G y⟫_ℝ) (nsUpperHalf3 : Set Euclid3)
  have hpre_set : e ⁻¹' (nsUpperHalf3 : Set Euclid3) =
      (TauCeti.normalHalfSpace (E := NsEuc2) 0 : Set (WithLp 2 (ℝ × NsEuc2))) :=
    preimage_euclid3SplitEquiv_symm_upper.symm
  rw [hpre_set] at hpre
  rw [halfSpaceTrace3_apply, ← hpre]
  have hrhs : -(∫ y' : NsEuc2,
        TauCeti.W1p.halfSpaceTrace (E := NsEuc2) (p := 2) ENNReal.ofNat_ne_top 0
          (TauCeti.W1p.compAffineIsometryEquivL nsSplit3Equiv.symm.toAffineIsometryEquiv
            preimage_euclid3SplitEquiv_symm_upper G) y' *
          χ (nsSplit3Equiv.symm (WithLp.toLp 2 (0, y')))) =
      ∫ p in TauCeti.normalHalfSpace (E := NsEuc2) 0,
        (fderiv ℝ χ' p v * TauCeti.W1p.value G' p +
          χ' p * ⟪v, TauCeti.W1p.gradient G' p⟫_ℝ) := hgg.symm
  rw [hrhs]
  refine integral_congr_ae ?_
  filter_upwards [
    TauCeti.W1p.value_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv
      preimage_euclid3SplitEquiv_symm_upper G,
    TauCeti.W1p.gradient_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv
      preimage_euclid3SplitEquiv_symm_upper G] with p hval hgrad
  have hdf : fderiv ℝ χ' p v = fderiv ℝ χ (e p) e2V := by
    have hcomp : HasFDerivAt χ' ((fderiv ℝ χ (e p)).comp (e : _ →L[ℝ] Euclid3)) p :=
      (hχ.differentiable one_ne_zero (e p)).hasFDerivAt.comp p
        e.toContinuousLinearEquiv.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ χ (e p) (e v) = fderiv ℝ χ (e p) e2V
    rw [hev]
  have hginn : ⟪v, TauCeti.W1p.gradient G' p⟫_ℝ =
      ⟪e2V, TauCeti.W1p.gradient G (e p)⟫_ℝ := by
    rw [hgrad]
    change ⟪v, e.symm (TauCeti.W1p.gradient G (e p))⟫_ℝ = _
    rw [← e.inner_map_map, LinearIsometryEquiv.apply_symm_apply, hev]
  rw [hdf, hval, hginn]
  rfl

private lemma continuous_upperHalfSpace3_inner_e2_add
    (G : TauCeti.W1p (volume : Measure Euclid3) nsUpperHalf3 2) :
    Continuous fun w : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 ↦
      ∫ y in nsUpperHalf3,
        (⟪e2V, TauCeti.W1p.gradient w y⟫_ℝ * TauCeti.W1p.value G y +
          TauCeti.W1p.value w y * ⟪e2V, TauCeti.W1p.gradient G y⟫_ℝ) := by
  let e2G_lp : Lp Euclid3 2 ((volume : Measure Euclid3).restrict nsUpperHalf3) :=
    (ContinuousLinearMap.toSpanSingleton ℝ e2V).compLpL 2
      ((volume : Measure Euclid3).restrict nsUpperHalf3) (TauCeti.W1p.value G)
  let e2dG_lp : Lp ℝ 2 ((volume : Measure Euclid3).restrict nsUpperHalf3) :=
    (innerSL ℝ e2V).compLpL 2
      ((volume : Measure Euclid3).restrict nsUpperHalf3) (TauCeti.W1p.gradient G)
  let L1 : Lp Euclid3 2 ((volume : Measure Euclid3).restrict nsUpperHalf3) →L[ℝ] ℝ :=
    (innerSL ℝ).lpPairing ((volume : Measure Euclid3).restrict nsUpperHalf3) 2 2 e2G_lp
  let L2 : Lp ℝ 2 ((volume : Measure Euclid3).restrict nsUpperHalf3) →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing
      ((volume : Measure Euclid3).restrict nsUpperHalf3) 2 2 e2dG_lp
  let R := TauCeti.W1p.restrictL (mu := (volume : Measure Euclid3)) (p := 2)
    (le_top : nsUpperHalf3 ≤ ⊤)
  let gL := TauCeti.W1p.gradientL (mu := (volume : Measure Euclid3)) (Omega := nsUpperHalf3)
    (p := 2)
  let vL := TauCeti.W1p.valueL (mu := (volume : Measure Euclid3)) (Omega := nsUpperHalf3)
    (p := 2)
  have hLHS (w : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2) :
      ∫ y in nsUpperHalf3,
          (⟪e2V, TauCeti.W1p.gradient w y⟫_ℝ * TauCeti.W1p.value G y +
            TauCeti.W1p.value w y * ⟪e2V, TauCeti.W1p.gradient G y⟫_ℝ) =
        L1 (gL (R w)) + L2 (vL (R w)) := by
    simp only [L1, L2, ContinuousLinearMap.lpPairing_eq_integral]
    rw [← integral_add
      (memLp_one_iff_integrable.mp <| (innerSL ℝ).memLp_of_bilin 1
        (Lp.memLp e2G_lp) (Lp.memLp (gL (R w))))
      (memLp_one_iff_integrable.mp <| (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1
        (Lp.memLp e2dG_lp) (Lp.memLp (vL (R w))))]
    refine integral_congr_ae ?_
    filter_upwards [
      ContinuousLinearMap.coeFn_compLpL (p := 2)
        (μ := (volume : Measure Euclid3).restrict nsUpperHalf3)
        (ContinuousLinearMap.toSpanSingleton ℝ e2V) (TauCeti.W1p.value G),
      ContinuousLinearMap.coeFn_compLpL (p := 2)
        (μ := (volume : Measure Euclid3).restrict nsUpperHalf3)
        (innerSL ℝ e2V) (TauCeti.W1p.gradient G),
      TauCeti.W1p.value_restrictL_ae (le_top : nsUpperHalf3 ≤ ⊤) w,
      TauCeti.W1p.gradient_restrictL_ae (le_top : nsUpperHalf3 ≤ ⊤) w] with y h1 h2 h3 h4
    change _ = ⟪e2G_lp y, gL (R w) y⟫_ℝ + e2dG_lp y * vL (R w) y
    simp only [gL, vL, TauCeti.W1p.gradientL_apply, TauCeti.W1p.valueL_apply]
    change _ = ⟪((ContinuousLinearMap.toSpanSingleton ℝ e2V).compLpL 2 _
        (TauCeti.W1p.value G)) y, TauCeti.W1p.gradient (TauCeti.W1p.restrictL _ w) y⟫_ℝ +
      ((innerSL ℝ e2V).compLpL 2 _ (TauCeti.W1p.gradient G)) y *
        TauCeti.W1p.value (TauCeti.W1p.restrictL _ w) y
    rw [h1, h2, h3, h4, ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply,
      real_inner_smul_left]
    ring
  simp_rw [hLHS]
  exact (L1.continuous.comp (gL.continuous.comp R.continuous)).add
    (L2.continuous.comp (vL.continuous.comp R.continuous))

/-- **Bilinear Gauss–Green identity on `nsUpperHalf3`.** For every `G ∈ H¹(ℝ³₊)` and
`v ∈ H¹(ℝ³)`,
$$\int_{\mathbb{R}^3_+} \bigl(\langle e_2, \nabla v\rangle G + v \langle e_2, \nabla G\rangle\bigr)
  = -\int_{\mathbb{R}^2} (\mathrm{Tr}_+ G)(y')\,(\mathrm{Tr}\, v)(y')\,dy'.$$ -/
theorem setIntegral_upperHalfSpace3_inner_e2_add
    (G : TauCeti.W1p (volume : Measure Euclid3) nsUpperHalf3 2)
    (v : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2) :
    ∫ y in nsUpperHalf3,
        (⟪e2V, TauCeti.W1p.gradient v y⟫_ℝ * TauCeti.W1p.value G y +
          TauCeti.W1p.value v y * ⟪e2V, TauCeti.W1p.gradient G y⟫_ℝ) =
      -(∫ y' : NsEuc2, halfSpaceTrace3 G y' * hyperplaneTrace3 v y') := by
  let Ltr : Lp ℝ 2 (volume : Measure NsEuc2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing volume 2 2 (halfSpaceTrace3 G)
  have hRHS (w : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2) :
      -(∫ y' : NsEuc2, halfSpaceTrace3 G y' * hyperplaneTrace3 w y') =
        -Ltr (hyperplaneTrace3 w) := by
    simp only [Ltr, ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.mul_apply']
  have hcL := continuous_upperHalfSpace3_inner_e2_add G
  have hcR : Continuous fun w : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 ↦
      -(∫ y' : NsEuc2, halfSpaceTrace3 G y' * hyperplaneTrace3 w y') := by
    simp_rw [hRHS]
    exact (Ltr.continuous.comp hyperplaneTrace3.continuous).neg
  refine (TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure Euclid3)) (p := 2)
    ENNReal.ofNat_ne_top).induction_on v (isClosed_eq hcL hcR) fun φ ↦ ?_
  have hφ1 : ContDiff ℝ 1 (φ : Euclid3 → ℝ) := φ.contDiff.of_le (by simp)
  have hv_ae := TauCeti.testFunctionLp_apply_ae (mu := (volume : Measure Euclid3)) 2 φ
  have hg_ae := TauCeti.gradientTestFunctionLp_apply_ae (mu := (volume : Measure Euclid3)) 2 φ
  simp only [Opens.coe_top, Measure.restrict_univ] at hv_ae hg_ae
  calc ∫ y in nsUpperHalf3,
        (⟪e2V, TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) y⟫_ℝ *
            TauCeti.W1p.value G y +
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) y *
            ⟪e2V, TauCeti.W1p.gradient G y⟫_ℝ)
      = ∫ y in nsUpperHalf3,
          (fderiv ℝ (φ : Euclid3 → ℝ) y e2V * TauCeti.W1p.value G y +
            φ y * ⟪e2V, TauCeti.W1p.gradient G y⟫_ℝ) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae hv_ae, ae_restrict_of_ae hg_ae] with y hy1 hy2
        rw [TauCeti.W1p.value_ofTestFunctionₗ, TauCeti.W1p.gradient_ofTestFunctionₗ,
          hy1, hy2, real_inner_comm (∇ (φ : Euclid3 → ℝ) y) e2V, inner_gradient_left]
    _ = -(∫ y' : NsEuc2,
          halfSpaceTrace3 G y' * φ (nsSplit3Equiv.symm (WithLp.toLp 2 (0, y')))) :=
        setIntegral_upperHalfSpace3_fderiv_e2_add G hφ1 φ.hasCompactSupport
    _ = -(∫ y' : NsEuc2,
          halfSpaceTrace3 G y' *
            hyperplaneTrace3 (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) y') := by
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [hyperplaneTrace3_ofTestFunction_ae φ] with y' hy'
        rw [hy']

/-- Product of a compactly supported function of the tangential coordinates and a compactly
supported function of the vertical coordinate has compact support on `Euclid3`. -/
theorem hasCompactSupport_tangential_mul_vertical {θ : NsEuc2 → ℝ} {ζ : ℝ → ℝ}
    (hθc : HasCompactSupport θ) (hζc : HasCompactSupport ζ) :
    HasCompactSupport (fun y : Euclid3 ↦ θ (tangentialCoord y) * ζ (y 2)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (K := nsSplit3Equiv.symm '' ((WithLp.homeomorphProd 2 ℝ NsEuc2).symm ''
      (tsupport ζ ×ˢ tsupport θ))) ?_ ?_
  · exact (hζc.isCompact.prod hθc.isCompact).image
      (WithLp.homeomorphProd 2 ℝ NsEuc2).symm.continuous |>.image
        nsSplit3Equiv.symm.continuous
  · intro y hy
    simp only [Function.mem_support, mul_ne_zero_iff] at hy
    refine ⟨nsSplit3Equiv y,
      ⟨(y 2, tangentialCoord y), ⟨subset_tsupport ζ hy.2, subset_tsupport θ hy.1⟩, rfl⟩,
      nsSplit3Equiv.symm_apply_apply y⟩

/-- Multiplying `G ∈ H¹(ℝ³₊)` by a smooth bounded cutoff `ψ` multiplies its trace by the
restriction of `ψ` to $\{y_2 = 0\}$. -/
theorem halfSpaceTrace3_contDiffSMul_ae {ψ : Euclid3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ y ∈ (nsUpperHalf3 : Set Euclid3), |ψ y| ≤ M)
    (hgradM : ∀ y ∈ (nsUpperHalf3 : Set Euclid3), ‖∇ ψ y‖ ≤ M)
    (G : TauCeti.W1p (volume : Measure Euclid3) nsUpperHalf3 2) :
    halfSpaceTrace3 (TauCeti.W1p.contDiffSMul ψ hψ hM hψM hgradM G) =ᵐ[volume]
      fun y' : NsEuc2 ↦
        ψ (nsSplit3Equiv.symm (WithLp.toLp 2 (0, y'))) * halfSpaceTrace3 G y' := by
  let Gψ := TauCeti.W1p.contDiffSMul ψ hψ hM hψM hgradM G
  have hloc1 : LocallyIntegrable (halfSpaceTrace3 Gψ : NsEuc2 → ℝ) volume :=
    (Lp.memLp (halfSpaceTrace3 Gψ)).locallyIntegrable (by norm_num)
  have hψ0_bd : ∀ y' : NsEuc2, |ψ (nsSplit3Equiv.symm (WithLp.toLp 2 (0, y')))| ≤ M := by
    intro y'
    have hcont : Continuous fun t : ℝ ↦
        |ψ (nsSplit3Equiv.symm (WithLp.toLp 2 (t, y')))| :=
      (hψ.continuous.comp (nsSplit3Equiv.symm.continuous.comp
        ((WithLp.homeomorphProd 2 ℝ NsEuc2).symm.continuous.comp
          (continuous_id.prodMk continuous_const)))).abs
    have hlim : Tendsto (fun t : ℝ ↦ |ψ (nsSplit3Equiv.symm (WithLp.toLp 2 (t, y')))|)
        (nhdsWithin 0 (Ioi 0)) (nhds |ψ (nsSplit3Equiv.symm (WithLp.toLp 2 (0, y')))|) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact hψM _ (by simp [ht])
  have hprod_lp : MemLp
      (fun y' : NsEuc2 ↦ ψ (nsSplit3Equiv.symm (WithLp.toLp 2 (0, y'))) *
        halfSpaceTrace3 G y') 2 volume := by
    refine ((Lp.memLp (halfSpaceTrace3 G)).const_mul M).mono
      (((hψ.continuous.comp (nsSplit3Equiv.symm.continuous.comp
        ((WithLp.homeomorphProd 2 ℝ NsEuc2).symm.continuous.comp
          (continuous_const.prodMk continuous_id)))).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable _)) ?_
    filter_upwards with y'
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (hψ0_bd y') (abs_nonneg _)
  have hloc2 : LocallyIntegrable
      (fun y' : NsEuc2 ↦ ψ (nsSplit3Equiv.symm (WithLp.toLp 2 (0, y'))) *
        halfSpaceTrace3 G y') volume := hprod_lp.locallyIntegrable (by norm_num)
  refine ae_eq_of_integral_contDiff_smul_eq hloc1 hloc2 fun θ hθ hθc ↦ ?_
  let ζb : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let χ : Euclid3 → ℝ := fun y ↦ θ (tangentialCoord y) * ζb (y 2)
  have hχ : ContDiff ℝ 1 χ :=
    ((hθ.comp tangentialCoordL.contDiff).mul
      (ζb.contDiff.comp (EuclideanSpace.proj (2 : Fin 3)).contDiff)).of_le (by simp)
  have hχc : HasCompactSupport χ :=
    hasCompactSupport_tangential_mul_vertical hθc ζb.hasCompactSupport
  have hχ0 (y' : NsEuc2) : χ (nsSplit3Equiv.symm (WithLp.toLp 2 (0, y'))) = θ y' := by
    have hζ0 : ζb (0 : ℝ) = 1 := ζb.one_of_mem_closedBall (mem_closedBall_self ζb.rIn_pos.le)
    simp [χ, hζ0]
  have h1 := setIntegral_upperHalfSpace3_fderiv_e2_add Gψ hχ hχc
  have h2 := setIntegral_upperHalfSpace3_fderiv_e2_add G
    ((hψ.of_le (by simp)).mul hχ) hχc.mul_left
  have hbulk :
      ∫ y in nsUpperHalf3,
          (fderiv ℝ χ y e2V * TauCeti.W1p.value Gψ y +
            χ y * ⟪e2V, TauCeti.W1p.gradient Gψ y⟫_ℝ) =
        ∫ y in nsUpperHalf3,
          (fderiv ℝ (fun z ↦ ψ z * χ z) y e2V * TauCeti.W1p.value G y +
            (ψ y * χ y) * ⟪e2V, TauCeti.W1p.gradient G y⟫_ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_contDiffSMul_ae hψ hM hψM hgradM G,
      TauCeti.W1p.gradient_contDiffSMul_ae hψ hM hψM hgradM G] with y hv hg
    rw [hv, hg, smul_eq_mul, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      fderiv_fun_mul (hψ.differentiable (by simp) y) (hχ.differentiable one_ne_zero y),
      real_inner_comm (∇ ψ y) e2V, inner_gradient_left]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hbulk, h2] at h1
  have hneg := (neg_inj.mp h1).symm
  calc ∫ y' : NsEuc2, θ y' • halfSpaceTrace3 Gψ y'
      = ∫ y' : NsEuc2, halfSpaceTrace3 Gψ y' *
          χ (nsSplit3Equiv.symm (WithLp.toLp 2 (0, y'))) := by
        refine integral_congr_ae (Eventually.of_forall fun y' ↦ ?_)
        dsimp only
        rw [hχ0, smul_eq_mul, mul_comm]
    _ = ∫ y' : NsEuc2, halfSpaceTrace3 G y' *
          (ψ (nsSplit3Equiv.symm (WithLp.toLp 2 (0, y'))) *
            χ (nsSplit3Equiv.symm (WithLp.toLp 2 (0, y')))) := hneg
    _ = ∫ y' : NsEuc2, θ y' •
          (ψ (nsSplit3Equiv.symm (WithLp.toLp 2 (0, y'))) * halfSpaceTrace3 G y') := by
        refine integral_congr_ae (Eventually.of_forall fun y' ↦ ?_)
        dsimp only
        rw [hχ0, smul_eq_mul]
        ring

end HalfSpaceTraces

end MeasureTheory
