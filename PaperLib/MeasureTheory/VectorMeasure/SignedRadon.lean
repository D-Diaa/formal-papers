/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Signed Radon Measures and Schwartz Distributional Order

Develops the theory of signed Radon measures on topological measurable spaces—pairs of mutually
singular locally finite nonnegative measures representing the positive and negative Jordan parts of
a locally finite signed measure without assuming finite total variation—together with their
integration theory and canonical embedding into real-valued Schwartz distributions on open subsets
of normed spaces (Folland, *Real Analysis*, §7.3). All results are proved unconditionally under
standard Lean axioms.

## Main definitions

- `PaperLib.MeasureTheory.SignedRadonMeasure`: mutually singular pair of locally finite measures
  `(posPart, negPart)` on a topological measurable space, with `Zero`, `Inhabited`,
  `InvolutiveNeg`, `SMul ℝ≥0`, and `SMul ℝ` instances.
- `PaperLib.MeasureTheory.SignedRadonMeasure.totalVariation`: total variation measure `ν⁺ + ν⁻`,
  with `IsLocallyFiniteMeasure` instance.
- `PaperLib.MeasureTheory.SignedRadonMeasure.restrict`: restriction to an arbitrary subset.
- `PaperLib.MeasureTheory.SignedRadonMeasure.ofMeasure`, `ofNegMeasure`, `ofJordanDecomposition`,
  `withSignedDensity`, `addOfMutuallySingular`: canonical constructors and mutually singular sum.
- `PaperLib.MeasureTheory.SignedRadonMeasure.IsNonpos`, `IsNonneg`, `IsNonposOn`, `IsNonnegOn`:
  global and subset sign predicates.
- `PaperLib.MeasureTheory.SignedRadonMeasure.Integrable`, `integral`: Bochner integrability and
  signed integral `∫ F dν⁺ - ∫ F dν⁻`.
- `PaperLib.MeasureTheory.SignedRadonMeasure.toDistribution`: canonical embedding into real-valued
  Schwartz distributions `𝓓'(Ω, ℝ)` on open subsets `Ω`.

## Main results

- `PaperLib.MeasureTheory.SignedRadonMeasure.integrable_iff_totalVariation`,
  `integrable_of_hasCompactSupport`: total-variation and compactly-supported continuous
  integrability criteria.
- `PaperLib.MeasureTheory.SignedRadonMeasure.integrable_withSignedDensity_iff`,
  `integral_withSignedDensity`: integrability and integral formula for signed densities.
- `PaperLib.MeasureTheory.SignedRadonMeasure.integral_addOfMutuallySingular`,
  `integral_nonpos_of_isNonpos`: additivity across mutually singular sums and sign preservation.
- `PaperLib.MeasureTheory.SignedRadonMeasure.toDistribution_apply`: evaluation of `toDistribution`
  on smooth compactly supported test functions.
- `PaperLib.MeasureTheory.SignedRadonMeasure.eqOn_open_of_toDistribution_eq`: distributional
  uniqueness of signed Radon measures restricted to an open set in finite dimensions.
- `PaperLib.MeasureTheory.SignedRadonMeasure.isNonposOn_open_iff_toDistribution_nonpos`:
  equivalence between measure-theoretic nonpositivity on an open set and distributional
  nonpositivity.
- `PaperLib.MeasureTheory.SignedRadonMeasure.exists_infinite_posPart_signedRadonMeasure_real`:
  witness on `ℝ` with infinite positive mass, a negative Dirac atom, and local nonpositivity.

## References

* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed., John Wiley &
  Sons, 1999, §7.3.
* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987, ISBN 0-07-100276-6.
* V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007,
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* L. Schwartz, *Théorie des distributions*, Hermann, Paris, 1966.
-/

public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Manifold NNReal Topology

namespace PaperLib.MeasureTheory

/-- A signed Radon measure on a topological measurable space `X`, represented directly by its
mutually singular locally finite positive and negative Jordan components `posPart` and `negPart`.
Unlike `MeasureTheory.SignedMeasure` and `MeasureTheory.JordanDecomposition`, neither Jordan
component is required to have finite total mass on `X`. -/
@[ext]
structure SignedRadonMeasure (X : Type*) [TopologicalSpace X] [MeasurableSpace X] where
  /-- Positive Jordan component of the signed Radon measure. -/
  posPart : Measure X
  /-- Negative Jordan component of the signed Radon measure. -/
  negPart : Measure X
  [posPart_locallyFinite : IsLocallyFiniteMeasure posPart]
  [negPart_locallyFinite : IsLocallyFiniteMeasure negPart]
  /-- Mutual singularity of the positive and negative Jordan components. -/
  mutuallySingular : posPart ⟂ₘ negPart

attribute [instance] SignedRadonMeasure.posPart_locallyFinite
attribute [instance] SignedRadonMeasure.negPart_locallyFinite

namespace SignedRadonMeasure

private lemma mutuallySingular_withDensity_ofReal_pos_neg {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f : α → ℝ} (hf_meas : AEMeasurable f μ) :
    (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) ⟂ₘ
      (μ.withDensity fun x ↦ ENNReal.ofReal (-f x)) := by
  let g := hf_meas.mk f
  have hg_meas : Measurable g := hf_meas.measurable_mk
  let S : Set α := {x | g x ≤ 0}
  have hS : MeasurableSet S := hg_meas measurableSet_Iic
  have hf_neg : AEMeasurable (fun x ↦ -f x) μ := hf_meas.neg
  refine ⟨S, hS, ?_, ?_⟩
  · rw [withDensity_apply _ hS]
    refine (lintegral_eq_zero_iff' hf_meas.ennreal_ofReal.restrict).mpr ?_
    filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae hf_meas.ae_eq_mk] with x hx hfg
    exact ENNReal.ofReal_eq_zero.mpr (hfg.trans_le hx)
  · rw [withDensity_apply _ hS.compl]
    refine (lintegral_eq_zero_iff' hf_neg.ennreal_ofReal.restrict).mpr ?_
    filter_upwards [ae_restrict_mem hS.compl, ae_restrict_of_ae hf_meas.ae_eq_mk] with x hx hfg
    have hpos : 0 < f x := by
      rw [hfg]
      exact not_le.mp hx
    exact ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hpos.le)

section TopologicalMeasurable

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- The zero signed Radon measure, with vanishing positive and negative Jordan parts. -/
instance instZero : Zero (SignedRadonMeasure X) where
  zero := ⟨0, 0, Measure.MutuallySingular.zero_right⟩

/-- Default inhabited instance via the zero signed Radon measure. -/
instance instInhabited : Inhabited (SignedRadonMeasure X) where
  default := 0

/-- Negation of a signed Radon measure swaps its positive and negative Jordan components. -/
instance instInvolutiveNeg : InvolutiveNeg (SignedRadonMeasure X) where
  neg ν := ⟨ν.negPart, ν.posPart, ν.mutuallySingular.symm⟩
  neg_neg _ := SignedRadonMeasure.ext rfl rfl

/-- Nonnegative scalar multiplication scales both Jordan components simultaneously. -/
noncomputable instance instSMulNNReal : SMul ℝ≥0 (SignedRadonMeasure X) where
  smul r ν :=
    ⟨r • ν.posPart, r • ν.negPart,
      Measure.MutuallySingular.smul _
        (Measure.MutuallySingular.smul _ ν.mutuallySingular.symm).symm⟩

/-- Real scalar multiplication scales Jordan components and swaps them for negative scalars. -/
noncomputable instance instSMulReal : SMul ℝ (SignedRadonMeasure X) where
  smul r ν := if 0 ≤ r then r.toNNReal • ν else -((-r).toNNReal • ν)

@[simp]
theorem zero_posPart : (0 : SignedRadonMeasure X).posPart = 0 := by rfl

@[simp]
theorem zero_negPart : (0 : SignedRadonMeasure X).negPart = 0 := by rfl

@[simp]
theorem neg_posPart (ν : SignedRadonMeasure X) : (-ν).posPart = ν.negPart := by rfl

@[simp]
theorem neg_negPart (ν : SignedRadonMeasure X) : (-ν).negPart = ν.posPart := by rfl

@[simp]
theorem smul_posPart (r : ℝ≥0) (ν : SignedRadonMeasure X) : (r • ν).posPart = r • ν.posPart := by
  rfl

@[simp]
theorem smul_negPart (r : ℝ≥0) (ν : SignedRadonMeasure X) : (r • ν).negPart = r • ν.negPart := by
  rfl

/-- Explicit piecewise formula for real scalar multiplication on signed Radon measures. -/
theorem real_smul_def (r : ℝ) (ν : SignedRadonMeasure X) :
    r • ν = if 0 ≤ r then r.toNNReal • ν else -((-r).toNNReal • ν) := by rfl

/-- Real scalar multiplication by a nonnegative scalar agrees with `NNReal` scalar action. -/
@[simp, norm_cast]
theorem coe_smul (r : ℝ≥0) (ν : SignedRadonMeasure X) : (r : ℝ) • ν = r • ν := by
  simp [real_smul_def, r.coe_nonneg]

@[simp]
theorem real_smul_posPart_nonneg {r : ℝ} (hr : 0 ≤ r) (ν : SignedRadonMeasure X) :
    (r • ν).posPart = r.toNNReal • ν.posPart := by
  simp [real_smul_def, hr]

@[simp]
theorem real_smul_negPart_nonneg {r : ℝ} (hr : 0 ≤ r) (ν : SignedRadonMeasure X) :
    (r • ν).negPart = r.toNNReal • ν.negPart := by
  simp [real_smul_def, hr]

@[simp]
theorem real_smul_posPart_neg {r : ℝ} (hr : r < 0) (ν : SignedRadonMeasure X) :
    (r • ν).posPart = (-r).toNNReal • ν.negPart := by
  simp [real_smul_def, hr.not_ge]

@[simp]
theorem real_smul_negPart_neg {r : ℝ} (hr : r < 0) (ν : SignedRadonMeasure X) :
    (r • ν).negPart = (-r).toNNReal • ν.posPart := by
  simp [real_smul_def, hr.not_ge]

/-- Total variation measure `|ν| = ν⁺ + ν⁻` of a signed Radon measure `ν`. -/
noncomputable def totalVariation (ν : SignedRadonMeasure X) : Measure X :=
  ν.posPart + ν.negPart

/-- Unfolding equation for `SignedRadonMeasure.totalVariation`. -/
theorem totalVariation_def (ν : SignedRadonMeasure X) :
    ν.totalVariation = ν.posPart + ν.negPart := by rfl

@[simp]
theorem totalVariation_zero : (0 : SignedRadonMeasure X).totalVariation = 0 := by
  simp [totalVariation_def]

@[simp]
theorem totalVariation_neg (ν : SignedRadonMeasure X) : (-ν).totalVariation = ν.totalVariation := by
  simp [totalVariation_def, add_comm]

private lemma isLocallyFiniteMeasure_add {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (μ₁ μ₂ : Measure α) [IsLocallyFiniteMeasure μ₁] [IsLocallyFiniteMeasure μ₂] :
    IsLocallyFiniteMeasure (μ₁ + μ₂) where
  finiteAtNhds x := by
    obtain ⟨u₁, hu₁, hf₁⟩ := μ₁.finiteAt_nhds x
    obtain ⟨u₂, hu₂, hf₂⟩ := μ₂.finiteAt_nhds x
    exact ⟨u₁ ∩ u₂, inter_mem hu₁ hu₂, ENNReal.add_lt_top.mpr
      ⟨(measure_mono inter_subset_left).trans_lt hf₁,
       (measure_mono inter_subset_right).trans_lt hf₂⟩⟩

/-- The total variation of a signed Radon measure is locally finite. -/
instance instIsLocallyFiniteMeasureTotalVariation (ν : SignedRadonMeasure X) :
    IsLocallyFiniteMeasure ν.totalVariation := by
  rw [totalVariation_def]
  exact isLocallyFiniteMeasure_add ν.posPart ν.negPart

/-- Restriction of a signed Radon measure to an arbitrary subset `s ⊆ X`. -/
noncomputable def restrict (ν : SignedRadonMeasure X) (s : Set X) : SignedRadonMeasure X where
  posPart := ν.posPart.restrict s
  negPart := ν.negPart.restrict s
  mutuallySingular := ((ν.mutuallySingular.restrict s).symm.restrict s).symm

@[simp]
theorem restrict_posPart (ν : SignedRadonMeasure X) (s : Set X) :
    (ν.restrict s).posPart = ν.posPart.restrict s := by rfl

@[simp]
theorem restrict_negPart (ν : SignedRadonMeasure X) (s : Set X) :
    (ν.restrict s).negPart = ν.negPart.restrict s := by rfl

@[simp]
theorem restrict_totalVariation (ν : SignedRadonMeasure X) (s : Set X) :
    (ν.restrict s).totalVariation = ν.totalVariation.restrict s := by
  rw [totalVariation_def, restrict_posPart, restrict_negPart, totalVariation_def,
    Measure.restrict_add]

/-- Embeds a locally finite nonnegative measure `μ` as a nonnegative signed Radon measure. -/
def ofMeasure (μ : Measure X) [IsLocallyFiniteMeasure μ] : SignedRadonMeasure X where
  posPart := μ
  negPart := 0
  mutuallySingular := Measure.MutuallySingular.zero_right

/-- Embeds a locally finite nonnegative measure `μ` as the nonpositive signed Radon measure `-μ`. -/
def ofNegMeasure (μ : Measure X) [IsLocallyFiniteMeasure μ] : SignedRadonMeasure X where
  posPart := 0
  negPart := μ
  mutuallySingular := Measure.MutuallySingular.zero_left

@[simp]
theorem ofMeasure_posPart (μ : Measure X) [IsLocallyFiniteMeasure μ] :
    (ofMeasure μ).posPart = μ := by rfl

@[simp]
theorem ofMeasure_negPart (μ : Measure X) [IsLocallyFiniteMeasure μ] :
    (ofMeasure μ).negPart = 0 := by rfl

@[simp]
theorem ofNegMeasure_posPart (μ : Measure X) [IsLocallyFiniteMeasure μ] :
    (ofNegMeasure μ).posPart = 0 := by rfl

@[simp]
theorem ofNegMeasure_negPart (μ : Measure X) [IsLocallyFiniteMeasure μ] :
    (ofNegMeasure μ).negPart = μ := by rfl

@[simp]
theorem neg_ofMeasure (μ : Measure X) [IsLocallyFiniteMeasure μ] :
    -(ofMeasure μ) = ofNegMeasure μ := by rfl

@[simp]
theorem neg_ofNegMeasure (μ : Measure X) [IsLocallyFiniteMeasure μ] :
    -(ofNegMeasure μ) = ofMeasure μ := by rfl

@[simp]
theorem totalVariation_ofMeasure (μ : Measure X) [IsLocallyFiniteMeasure μ] :
    (ofMeasure μ).totalVariation = μ := by
  simp [totalVariation_def]

@[simp]
theorem totalVariation_ofNegMeasure (μ : Measure X) [IsLocallyFiniteMeasure μ] :
    (ofNegMeasure μ).totalVariation = μ := by
  simp [totalVariation_def]

/-- Embeds a finite `JordanDecomposition` into `SignedRadonMeasure`. -/
def ofJordanDecomposition (j : JordanDecomposition X) : SignedRadonMeasure X where
  posPart := j.posPart
  negPart := j.negPart
  mutuallySingular := j.mutuallySingular

@[simp]
theorem ofJordanDecomposition_posPart (j : JordanDecomposition X) :
    (ofJordanDecomposition j).posPart = j.posPart := by rfl

@[simp]
theorem ofJordanDecomposition_negPart (j : JordanDecomposition X) :
    (ofJordanDecomposition j).negPart = j.negPart := by rfl

private lemma isLocallyFiniteMeasure_withDensity_ofReal (μ : Measure X) [IsLocallyFiniteMeasure μ]
    {f : X → ℝ} (hf_loc : LocallyIntegrable f μ) :
    IsLocallyFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) where
  finiteAtNhds x := by
    obtain ⟨v, hv_nhds, hv_lt⟩ := μ.finiteAt_nhds x
    obtain ⟨w, hw_nhds, hw_int⟩ := hf_loc x
    let u := v ∩ w
    have hu_nhds : u ∈ 𝓝 x := inter_mem hv_nhds hw_nhds
    have hu_lt : μ u < (⊤ : ℝ≥0∞) := (measure_mono inter_subset_left).trans_lt hv_lt
    have hu_int : IntegrableOn f u μ := hw_int.mono_set inter_subset_right
    refine ⟨toMeasurable μ u, mem_of_superset hu_nhds (subset_toMeasurable μ u), ?_⟩
    rw [withDensity_apply _ (measurableSet_toMeasurable μ u),
      Measure.restrict_toMeasurable hu_lt.ne]
    refine (lintegral_mono fun y ↦ ?_).trans_lt hu_int.hasFiniteIntegral
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- Signed Radon measure `f · μ` induced by a locally integrable `μ`-almost everywhere measurable
real density `f : X → ℝ` against a locally finite measure `μ`. -/
noncomputable def withSignedDensity (μ : Measure X) [IsLocallyFiniteMeasure μ] (f : X → ℝ)
    (hf_meas : AEMeasurable f μ) (hf_loc : LocallyIntegrable f μ) : SignedRadonMeasure X where
  posPart := μ.withDensity fun x ↦ ENNReal.ofReal (f x)
  negPart := μ.withDensity fun x ↦ ENNReal.ofReal (-f x)
  posPart_locallyFinite := isLocallyFiniteMeasure_withDensity_ofReal μ hf_loc
  negPart_locallyFinite := isLocallyFiniteMeasure_withDensity_ofReal μ hf_loc.neg
  mutuallySingular := mutuallySingular_withDensity_ofReal_pos_neg μ hf_meas

@[simp]
theorem withSignedDensity_posPart (μ : Measure X) [IsLocallyFiniteMeasure μ] (f : X → ℝ)
    (hf_meas : AEMeasurable f μ) (hf_loc : LocallyIntegrable f μ) :
    (withSignedDensity μ f hf_meas hf_loc).posPart =
      μ.withDensity fun x ↦ ENNReal.ofReal (f x) := by rfl

@[simp]
theorem withSignedDensity_negPart (μ : Measure X) [IsLocallyFiniteMeasure μ] (f : X → ℝ)
    (hf_meas : AEMeasurable f μ) (hf_loc : LocallyIntegrable f μ) :
    (withSignedDensity μ f hf_meas hf_loc).negPart =
      μ.withDensity fun x ↦ ENNReal.ofReal (-f x) := by rfl

/-- When `f ≥ 0` everywhere, `withSignedDensity μ f` has zero negative Jordan part. -/
theorem withSignedDensity_negPart_eq_zero_of_nonneg (μ : Measure X) [IsLocallyFiniteMeasure μ]
    (f : X → ℝ) (hf_meas : AEMeasurable f μ) (hf_loc : LocallyIntegrable f μ)
    (hf_nonneg : ∀ x, 0 ≤ f x) :
    (withSignedDensity μ f hf_meas hf_loc).negPart = 0 := by
  rw [withSignedDensity_negPart]
  ext s hs
  rw [withDensity_apply _ hs, FunLike.coe_zero, Pi.zero_apply]
  have hz : ∀ x, ENNReal.ofReal (-f x) = 0 :=
    fun x ↦ ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (hf_nonneg x))
  simp_rw [hz, lintegral_zero]

/-- When `f ≤ 0` everywhere, `withSignedDensity μ f` has zero positive Jordan part. -/
theorem withSignedDensity_posPart_eq_zero_of_nonpos (μ : Measure X) [IsLocallyFiniteMeasure μ]
    (f : X → ℝ) (hf_meas : AEMeasurable f μ) (hf_loc : LocallyIntegrable f μ)
    (hf_nonpos : ∀ x, f x ≤ 0) :
    (withSignedDensity μ f hf_meas hf_loc).posPart = 0 := by
  rw [withSignedDensity_posPart]
  ext s hs
  rw [withDensity_apply _ hs, FunLike.coe_zero, Pi.zero_apply]
  have hz : ∀ x, ENNReal.ofReal (f x) = 0 :=
    fun x ↦ ENNReal.ofReal_eq_zero.mpr (hf_nonpos x)
  simp_rw [hz, lintegral_zero]

private lemma mutuallySingular_add_of_totalVariation {ν₁ ν₂ : SignedRadonMeasure X}
    (h : ν₁.totalVariation ⟂ₘ ν₂.totalVariation) :
    (ν₁.posPart + ν₂.posPart) ⟂ₘ (ν₁.negPart + ν₂.negPart) := by
  rw [totalVariation_def, totalVariation_def, Measure.MutuallySingular.add_left_iff,
    Measure.MutuallySingular.add_right_iff, Measure.MutuallySingular.add_right_iff] at h
  exact Measure.MutuallySingular.add_left
    (Measure.MutuallySingular.add_right ν₁.mutuallySingular h.1.2)
    (Measure.MutuallySingular.add_right h.2.1.symm ν₂.mutuallySingular)

/-- Sum of two mutually singular signed Radon measures, adding their positive and negative Jordan
components directly without cancellation. -/
noncomputable def addOfMutuallySingular (ν₁ ν₂ : SignedRadonMeasure X)
    (h : ν₁.totalVariation ⟂ₘ ν₂.totalVariation) : SignedRadonMeasure X where
  posPart := ν₁.posPart + ν₂.posPart
  negPart := ν₁.negPart + ν₂.negPart
  posPart_locallyFinite := isLocallyFiniteMeasure_add ν₁.posPart ν₂.posPart
  negPart_locallyFinite := isLocallyFiniteMeasure_add ν₁.negPart ν₂.negPart
  mutuallySingular := mutuallySingular_add_of_totalVariation h

@[simp]
theorem addOfMutuallySingular_posPart (ν₁ ν₂ : SignedRadonMeasure X)
    (h : ν₁.totalVariation ⟂ₘ ν₂.totalVariation) :
    (addOfMutuallySingular ν₁ ν₂ h).posPart = ν₁.posPart + ν₂.posPart := by rfl

@[simp]
theorem addOfMutuallySingular_negPart (ν₁ ν₂ : SignedRadonMeasure X)
    (h : ν₁.totalVariation ⟂ₘ ν₂.totalVariation) :
    (addOfMutuallySingular ν₁ ν₂ h).negPart = ν₁.negPart + ν₂.negPart := by rfl

@[simp]
theorem addOfMutuallySingular_totalVariation (ν₁ ν₂ : SignedRadonMeasure X)
    (h : ν₁.totalVariation ⟂ₘ ν₂.totalVariation) :
    (addOfMutuallySingular ν₁ ν₂ h).totalVariation = ν₁.totalVariation + ν₂.totalVariation := by
  simp only [totalVariation_def, addOfMutuallySingular_posPart, addOfMutuallySingular_negPart]
  ac_rfl

/-- A signed Radon measure is nonpositive (`ν ≤ 0`) when its positive Jordan part vanishes. -/
def IsNonpos (ν : SignedRadonMeasure X) : Prop :=
  ν.posPart = 0

/-- Characterization of `IsNonpos` in terms of `posPart`. -/
@[simp, grind =]
theorem isNonpos_iff {ν : SignedRadonMeasure X} : ν.IsNonpos ↔ ν.posPart = 0 := Iff.rfl

/-- A signed Radon measure is nonnegative (`ν ≥ 0`) when its negative Jordan part vanishes. -/
def IsNonneg (ν : SignedRadonMeasure X) : Prop :=
  ν.negPart = 0

/-- Characterization of `IsNonneg` in terms of `negPart`. -/
@[simp, grind =]
theorem isNonneg_iff {ν : SignedRadonMeasure X} : ν.IsNonneg ↔ ν.negPart = 0 := Iff.rfl

/-- A signed Radon measure is nonpositive on `s ⊆ X` when `ν.posPart s = 0`. -/
def IsNonposOn (ν : SignedRadonMeasure X) (s : Set X) : Prop :=
  ν.posPart s = 0

/-- Characterization of `IsNonposOn` in terms of `posPart`. -/
@[simp, grind =]
theorem isNonposOn_iff {ν : SignedRadonMeasure X} {s : Set X} :
    ν.IsNonposOn s ↔ ν.posPart s = 0 := Iff.rfl

/-- A signed Radon measure is nonnegative on `s ⊆ X` when `ν.negPart s = 0`. -/
def IsNonnegOn (ν : SignedRadonMeasure X) (s : Set X) : Prop :=
  ν.negPart s = 0

/-- Characterization of `IsNonnegOn` in terms of `negPart`. -/
@[simp, grind =]
theorem isNonnegOn_iff {ν : SignedRadonMeasure X} {s : Set X} :
    ν.IsNonnegOn s ↔ ν.negPart s = 0 := Iff.rfl

/-- A real-valued function `F` is integrable with respect to `ν` if it is integrable with respect
to both Jordan components `ν.posPart` and `ν.negPart`. -/
def Integrable (ν : SignedRadonMeasure X) (F : X → ℝ) : Prop :=
  MeasureTheory.Integrable F ν.posPart ∧ MeasureTheory.Integrable F ν.negPart

/-- Characterization of `SignedRadonMeasure.Integrable` on both Jordan components. -/
@[grind =]
theorem integrable_iff {ν : SignedRadonMeasure X} {F : X → ℝ} :
    ν.Integrable F ↔
      MeasureTheory.Integrable F ν.posPart ∧ MeasureTheory.Integrable F ν.negPart := Iff.rfl

/-- Integrability against `ν` is equivalent to integrability against `ν.totalVariation`. -/
theorem integrable_iff_totalVariation {ν : SignedRadonMeasure X} {F : X → ℝ} :
    ν.Integrable F ↔ MeasureTheory.Integrable F ν.totalVariation := by
  rw [integrable_iff, totalVariation_def, integrable_add_measure]

/-- Every continuous compactly supported real function is integrable against any signed Radon
measure on a space with measurable open sets. -/
theorem integrable_of_hasCompactSupport [OpensMeasurableSpace X] (ν : SignedRadonMeasure X)
    {F : X → ℝ} (hF_cont : Continuous F) (hF_supp : HasCompactSupport F) :
    ν.Integrable F :=
  ⟨hF_cont.integrable_of_hasCompactSupport hF_supp,
   hF_cont.integrable_of_hasCompactSupport hF_supp⟩

/-- Integral of `F : X → ℝ` against a signed Radon measure `ν`, defined as the difference of the
Bochner integrals against `ν.posPart` and `ν.negPart`. -/
noncomputable def integral (ν : SignedRadonMeasure X) (F : X → ℝ) : ℝ :=
  (∫ x, F x ∂ν.posPart) - (∫ x, F x ∂ν.negPart)

/-- Function-level unfolding equation for `SignedRadonMeasure.integral`. -/
theorem integral_def (ν : SignedRadonMeasure X) :
    ν.integral = fun F ↦ (∫ x, F x ∂ν.posPart) - (∫ x, F x ∂ν.negPart) := by rfl

/-- Evaluation formula for `SignedRadonMeasure.integral`. -/
@[grind =]
theorem integral_apply (ν : SignedRadonMeasure X) (F : X → ℝ) :
    ν.integral F = (∫ x, F x ∂ν.posPart) - (∫ x, F x ∂ν.negPart) := by rfl

/-- Integrating against the zero signed Radon measure yields `0`. -/
@[simp]
theorem integral_zero_measure (F : X → ℝ) : (0 : SignedRadonMeasure X).integral F = 0 := by
  simp [integral_apply]

/-- Integrating against `-ν` negates the integral against `ν`. -/
@[simp]
theorem integral_neg_measure (ν : SignedRadonMeasure X) (F : X → ℝ) :
    (-ν).integral F = -ν.integral F := by
  simp [integral_apply, neg_sub]

/-- Integrating against `ofMeasure μ` recovers the Bochner integral against `μ`. -/
@[simp]
theorem integral_ofMeasure (μ : Measure X) [IsLocallyFiniteMeasure μ] (F : X → ℝ) :
    (ofMeasure μ).integral F = ∫ x, F x ∂μ := by
  simp [integral_apply]

/-- Integrating against `ofNegMeasure μ` recovers minus the Bochner integral against `μ`. -/
@[simp]
theorem integral_ofNegMeasure (μ : Measure X) [IsLocallyFiniteMeasure μ] (F : X → ℝ) :
    (ofNegMeasure μ).integral F = -∫ x, F x ∂μ := by
  simp [integral_apply]

private lemma toReal_ofReal_sub_neg (r s : ℝ) :
    (ENNReal.ofReal r).toReal * s - (ENNReal.ofReal (-r)).toReal * s = s * r := by
  have hmax : (ENNReal.ofReal r).toReal - (ENNReal.ofReal (-r)).toReal = r := by
    rcases le_or_gt 0 r with hr | hr
    · rw [ENNReal.toReal_ofReal hr, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hr),
        ENNReal.toReal_zero, sub_zero]
    · rw [ENNReal.ofReal_eq_zero.mpr hr.le, ENNReal.toReal_zero,
        ENNReal.toReal_ofReal (neg_nonneg.mpr hr.le), zero_sub, neg_neg]
  calc
    (ENNReal.ofReal r).toReal * s - (ENNReal.ofReal (-r)).toReal * s
      = ((ENNReal.ofReal r).toReal - (ENNReal.ofReal (-r)).toReal) * s := by ring
    _ = s * r := by rw [hmax, mul_comm]

/-- Integrability of `F` against `withSignedDensity μ f` is equivalent to `μ`-integrability of the
pointwise product `x ↦ F x * f x`. -/
theorem integrable_withSignedDensity_iff (μ : Measure X) [IsLocallyFiniteMeasure μ] (f : X → ℝ)
    (hf_meas : AEMeasurable f μ) (hf_loc : LocallyIntegrable f μ) (F : X → ℝ) :
    (withSignedDensity μ f hf_meas hf_loc).Integrable F ↔
      MeasureTheory.Integrable (fun x ↦ F x * f x) μ := by
  have hf_neg : AEMeasurable (fun x ↦ -f x) μ := hf_meas.neg
  rw [integrable_iff, withSignedDensity_posPart, withSignedDensity_negPart,
    integrable_withDensity_iff_integrable_smul₀' hf_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integrable_withDensity_iff_integrable_smul₀' hf_neg.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul]
  constructor
  · rintro ⟨hpos, hneg⟩
    refine (hpos.sub hneg).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    exact toReal_ofReal_sub_neg (f x) (F x)
  · intro hFf
    let S : Set X := {x | 0 ≤ hf_meas.mk f x}
    have hS : MeasurableSet S := hf_meas.measurable_mk measurableSet_Ici
    constructor
    · refine (hFf.indicator hS).congr ?_
      filter_upwards [hf_meas.ae_eq_mk] with x hfg
      by_cases hx : x ∈ S
      · have hfx : 0 ≤ f x := hfg.symm ▸ hx
        rw [Set.indicator_of_mem hx, ENNReal.toReal_ofReal hfx, mul_comm]
      · have hfx : f x ≤ 0 := hfg.symm ▸ (not_le.mp hx).le
        rw [Set.indicator_of_notMem hx, ENNReal.ofReal_eq_zero.mpr hfx, ENNReal.toReal_zero,
          zero_mul]
    · refine (hFf.neg.indicator hS.compl).congr ?_
      filter_upwards [hf_meas.ae_eq_mk] with x hfg
      by_cases hx : x ∈ S
      · have hfx : 0 ≤ f x := hfg.symm ▸ hx
        have hnc : x ∉ Sᶜ := fun hc ↦ hc hx
        rw [Set.indicator_of_notMem hnc, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hfx),
          ENNReal.toReal_zero, zero_mul]
      · have hfx : f x < 0 := hfg.symm ▸ not_le.mp hx
        have hc : x ∈ Sᶜ := hx
        rw [Set.indicator_of_mem hc, Pi.neg_apply,
          ENNReal.toReal_ofReal (neg_nonneg.mpr hfx.le)]
        ring

/-- Integrating an integrable function `F` against `withSignedDensity μ f` equals `∫ F * f ∂μ`. -/
theorem integral_withSignedDensity (μ : Measure X) [IsLocallyFiniteMeasure μ] (f : X → ℝ)
    (hf_meas : AEMeasurable f μ) (hf_loc : LocallyIntegrable f μ) {F : X → ℝ}
    (hF : (withSignedDensity μ f hf_meas hf_loc).Integrable F) :
    (withSignedDensity μ f hf_meas hf_loc).integral F = ∫ x, F x * f x ∂μ := by
  have hf_neg : AEMeasurable (fun x ↦ -f x) μ := hf_meas.neg
  rcases hF with ⟨hpos, hneg⟩
  rw [withSignedDensity_posPart] at hpos
  rw [withSignedDensity_negPart] at hneg
  have hpos' : MeasureTheory.Integrable (fun x ↦ (ENNReal.ofReal (f x)).toReal • F x) μ :=
    (integrable_withDensity_iff_integrable_smul₀' hf_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hpos
  have hneg' : MeasureTheory.Integrable (fun x ↦ (ENNReal.ofReal (-f x)).toReal • F x) μ :=
    (integrable_withDensity_iff_integrable_smul₀' hf_neg.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hneg
  rw [integral_apply, withSignedDensity_posPart, withSignedDensity_negPart,
    integral_withDensity_eq_integral_toReal_smul₀ hf_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀ hf_neg.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_sub hpos' hneg']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul]
  exact toReal_ofReal_sub_neg (f x) (F x)

/-- Linearity of `SignedRadonMeasure.integral` across mutually singular sums. -/
theorem integral_addOfMutuallySingular {ν₁ ν₂ : SignedRadonMeasure X}
    (h : ν₁.totalVariation ⟂ₘ ν₂.totalVariation) {F : X → ℝ}
    (hF₁ : ν₁.Integrable F) (hF₂ : ν₂.Integrable F) :
    (addOfMutuallySingular ν₁ ν₂ h).integral F = ν₁.integral F + ν₂.integral F := by
  rw [integral_apply, addOfMutuallySingular_posPart, addOfMutuallySingular_negPart,
    integral_add_measure hF₁.1 hF₂.1, integral_add_measure hF₁.2 hF₂.2,
    integral_apply, integral_apply]
  ring

/-- Integrating a pointwise nonnegative function against a nonpositive signed Radon measure yields
a nonpositive real number. -/
theorem integral_nonpos_of_isNonpos {ν : SignedRadonMeasure X} (hν : ν.IsNonpos) {F : X → ℝ}
    (hF : ∀ x, 0 ≤ F x) : ν.integral F ≤ 0 := by
  rw [integral_apply, isNonpos_iff.mp hν, MeasureTheory.integral_zero_measure, zero_sub,
    neg_nonpos]
  exact integral_nonneg hF

end TopologicalMeasurable

section Distribution

private lemma tendsto_testFunction_approx_compact
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [MeasurableSpace E₀] [OpensMeasurableSpace E₀] {Ω : Opens E₀}
    {K : Set E₀} (hK : IsCompact K) (hK_sub : K ⊆ (Ω : Set E₀)) :
    ∃ φ : ℕ → 𝓓(Ω, ℝ), (∀ n x, 0 ≤ φ n x) ∧
      ∀ μ : Measure E₀, [IsLocallyFiniteMeasure μ] →
        Tendsto (fun n ↦ ∫ x, φ n x ∂μ) atTop (𝓝 (μ.real K)) := by
  -- Step 1: Choose a compact `δ`-thickening of `K` inside `Ω` and decreasing scales `u n → 0`.
  obtain ⟨δ₁, hδ₁_pos, hδ₁_cpt⟩ := hK.exists_isCompact_cthickening
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := hK.exists_cthickening_subset_open Ω.isOpen hK_sub
  let δ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  have hK₀_cpt : IsCompact (cthickening δ K) :=
    hδ₁_cpt.of_isClosed_subset isClosed_cthickening
      (cthickening_mono (min_le_left δ₁ δ₂) K)
  have hK₀_sub : cthickening δ K ⊆ (Ω : Set E₀) :=
    (cthickening_mono (min_le_right δ₁ δ₂) K).trans hδ₂_sub
  obtain ⟨u, -, u_pos, u_lim⟩ := exists_seq_strictAnti_tendsto' hδ_pos
  -- Step 2: Construct smooth nonnegative cutoffs `φ n ∈ 𝓓(Ω, ℝ)` equal to `1` on `K`.
  have hex : ∀ n, ∃ g : E₀ → ℝ, support g = thickening (u n) K ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧
      Set.range g ⊆ Set.Icc 0 1 ∧ ∀ x ∈ K, g x = 1 := by
    intro n
    rcases exists_contMDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) 𝓘(ℝ, E₀)
        isOpen_thickening hK.isClosed (self_subset_thickening (u_pos n).1 K) with
      ⟨g, hg_sm, hg_rg, hg_supp, hg_one⟩
    exact ⟨g, hg_supp, contMDiff_iff_contDiff.mp hg_sm, hg_rg,
      fun x hx ↦ (hg_one x).1 hx⟩
  choose g hg_supp hg_diff hg_range hg_one using hex
  let φ : ℕ → 𝓓(Ω, ℝ) := fun n ↦
    have htsupp : tsupport (g n) ⊆ cthickening δ K := by
      rw [tsupport, hg_supp n]
      exact (closure_minimal (thickening_subset_cthickening (u n) K) isClosed_cthickening).trans
        (cthickening_mono (u_pos n).2.le K)
    ⟨g n, hg_diff n, HasCompactSupport.of_support_subset_isCompact hK₀_cpt
      ((subset_tsupport (g n)).trans htsupp), htsupp.trans hK₀_sub⟩
  refine ⟨φ, fun n x ↦ (hg_range n (mem_range_self x)).1, fun μ _ ↦ ?_⟩
  -- Step 3: Pass to the limit via dominated convergence with majorant `1_{cthickening δ K}`.
  have hreal : μ.real K = ∫ x, K.indicator (1 : E₀ → ℝ) x ∂μ := by
    rw [integral_indicator_one hK.measurableSet]
  rw [hreal]
  let bound : E₀ → ℝ := (cthickening δ K).indicator 1
  have hA : ∀ n, AEStronglyMeasurable (fun x ↦ φ n x) μ :=
    fun n ↦ (φ n).continuous.aestronglyMeasurable
  have hB : MeasureTheory.Integrable bound μ := by
    rw [integrable_indicator_iff isClosed_cthickening.measurableSet]
    exact integrableOn_const hK₀_cpt.measure_ne_top
  have hC : ∀ n, ∀ᵐ x ∂μ, ‖φ n x‖ ≤ bound x := by
    intro n
    filter_upwards with x
    refine le_indicator_apply (fun _ ↦ ?_) (fun hxK₀ ↦ ?_)
    · have hmem := hg_range n (mem_range_self x)
      change ‖g n x‖ ≤ 1
      rw [Real.norm_of_nonneg hmem.1]
      exact hmem.2
    · have hzero : g n x = 0 := by
        rw [← notMem_support, hg_supp n]
        intro hmem
        exact hxK₀ ((thickening_subset_cthickening_of_le (u_pos n).2.le K) hmem)
      change ‖g n x‖ ≤ 0
      simp [hzero]
  have hD : ∀ᵐ x ∂μ, Tendsto (fun n ↦ φ n x) atTop (𝓝 (K.indicator (1 : E₀ → ℝ) x)) := by
    filter_upwards with x
    by_cases hxK : x ∈ K
    · simp [φ, hg_one _ x hxK, indicator_of_mem hxK]
    · simp_rw [indicator_of_notMem hxK]
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨ε, hε_pos, hε⟩ : ∃ ε, 0 < ε ∧ x ∉ thickening ε K := by
        rw [← hK.isClosed.closure_eq, closure_eq_iInter_thickening K] at hxK
        simpa using hxK
      filter_upwards [(tendsto_order.1 u_lim).2 _ hε_pos] with n hn
      have hzero : g n x = 0 := by
        rw [← notMem_support, hg_supp n]
        intro hmem
        exact hε (thickening_mono hn.le K hmem)
      exact hzero.symm
  exact tendsto_integral_of_dominated_convergence bound hA hB hC hD

private lemma eq_of_mutuallySingular_of_add_eq {α : Type*} [MeasurableSpace α]
    {μ₁ τ₁ μ₂ τ₂ : Measure α} (h₁ : μ₁ ⟂ₘ τ₁) (h₂ : μ₂ ⟂ₘ τ₂)
    (heq : μ₁ + τ₂ = μ₂ + τ₁) : μ₁ = μ₂ ∧ τ₁ = τ₂ := by
  have aux : ∀ {a₁ b₁ a₂ b₂ : Measure α}, a₁ ⟂ₘ b₁ → a₂ ⟂ₘ b₂ → a₁ + b₂ = a₂ + b₁ → a₁ = a₂ := by
    intro a₁ b₁ a₂ b₂ ha₁ ha₂ hsum
    let S₁ := ha₁.nullSet
    let S₂ := ha₂.nullSet
    have hS₁ : MeasurableSet S₁ := ha₁.measurableSet_nullSet
    have hS₂ : MeasurableSet S₂ := ha₂.measurableSet_nullSet
    ext A _
    have hpart : ∀ m : Measure α,
        m A = m (A ∩ S₁ ∩ S₂) + m (A ∩ S₁ ∩ S₂ᶜ) + m (A ∩ S₁ᶜ ∩ S₂) + m (A ∩ S₁ᶜ ∩ S₂ᶜ) := by
      intro m
      have p₁ := measure_inter_add_sdiff (μ := m) A hS₁
      have p₂ := measure_inter_add_sdiff (μ := m) (A ∩ S₁) hS₂
      have p₃ := measure_inter_add_sdiff (μ := m) (A ∩ S₁ᶜ) hS₂
      simp only [Set.sdiff_eq] at p₁ p₂ p₃
      rw [← p₁, ← p₂, ← p₃]
      ac_rfl
    have ha₁_S₁ : ∀ B, B ⊆ S₁ → a₁ B = 0 := fun B hB ↦ measure_mono_null hB ha₁.measure_nullSet
    have hb₁_S₁c : ∀ B, B ⊆ S₁ᶜ → b₁ B = 0 :=
      fun B hB ↦ measure_mono_null hB ha₁.measure_compl_nullSet
    have ha₂_S₂ : ∀ B, B ⊆ S₂ → a₂ B = 0 := fun B hB ↦ measure_mono_null hB ha₂.measure_nullSet
    have hb₂_S₂c : ∀ B, B ⊆ S₂ᶜ → b₂ B = 0 :=
      fun B hB ↦ measure_mono_null hB ha₂.measure_compl_nullSet
    have q₁_l : a₁ (A ∩ S₁ ∩ S₂) = 0 := ha₁_S₁ _ (inter_subset_left.trans inter_subset_right)
    have q₁_r : a₂ (A ∩ S₁ ∩ S₂) = 0 := ha₂_S₂ _ inter_subset_right
    have q₂_l : a₁ (A ∩ S₁ ∩ S₂ᶜ) = 0 := ha₁_S₁ _ (inter_subset_left.trans inter_subset_right)
    have q₂_r : a₂ (A ∩ S₁ ∩ S₂ᶜ) = 0 := by
      have h_eval := (congr_arg (fun m : Measure α ↦ m (A ∩ S₁ ∩ S₂ᶜ)) hsum).symm
      simp only [add_apply, q₂_l, hb₂_S₂c _ inter_subset_right, add_zero, add_eq_zero] at h_eval
      exact h_eval.1
    have q₃_r : a₂ (A ∩ S₁ᶜ ∩ S₂) = 0 := ha₂_S₂ _ inter_subset_right
    have q₃_l : a₁ (A ∩ S₁ᶜ ∩ S₂) = 0 := by
      have h_eval := congr_arg (fun m : Measure α ↦ m (A ∩ S₁ᶜ ∩ S₂)) hsum
      simp only [add_apply, q₃_r,
        hb₁_S₁c _ (inter_subset_left.trans inter_subset_right), add_zero, add_eq_zero] at h_eval
      exact h_eval.1
    have q₄ : a₁ (A ∩ S₁ᶜ ∩ S₂ᶜ) = a₂ (A ∩ S₁ᶜ ∩ S₂ᶜ) := by
      have h_eval := congr_arg (fun m : Measure α ↦ m (A ∩ S₁ᶜ ∩ S₂ᶜ)) hsum
      simpa only [add_apply, hb₂_S₂c _ inter_subset_right,
        hb₁_S₁c _ (inter_subset_left.trans inter_subset_right), add_zero] using h_eval
    rw [hpart a₁, hpart a₂, q₁_l, q₁_r, q₂_l, q₂_r, q₃_l, q₃_r, q₄]
  refine ⟨aux h₁ h₂ heq, aux h₁.symm h₂.symm ?_⟩
  rw [add_comm τ₁, add_comm τ₂, heq.symm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Canonical real Schwartz distribution on `Ω : Opens E` induced by a signed Radon measure `ν`. -/
noncomputable def toDistribution (ν : SignedRadonMeasure E) (Ω : Opens E) : 𝓓'(Ω, ℝ) :=
  Distribution.ofFun Ω (1 : E → ℝ) ν.posPart ⊤ - Distribution.ofFun Ω (1 : E → ℝ) ν.negPart ⊤

/-- Unfolding equation for `SignedRadonMeasure.toDistribution`. -/
theorem toDistribution_def (ν : SignedRadonMeasure E) (Ω : Opens E) :
    ν.toDistribution Ω =
      Distribution.ofFun Ω (1 : E → ℝ) ν.posPart ⊤ -
        Distribution.ofFun Ω (1 : E → ℝ) ν.negPart ⊤ := by rfl

/-- Evaluation of `ν.toDistribution Ω` on a smooth compactly supported test function `φ`. -/
@[simp]
theorem toDistribution_apply (ν : SignedRadonMeasure E) (Ω : Opens E) (φ : 𝓓(Ω, ℝ)) :
    ν.toDistribution Ω φ = (∫ x, φ x ∂ν.posPart) - (∫ x, φ x ∂ν.negPart) := by
  have hpos : LocallyIntegrableOn (1 : E → ℝ) Ω ν.posPart := locallyIntegrableOn_const 1
  have hneg : LocallyIntegrableOn (1 : E → ℝ) Ω ν.negPart := locallyIntegrableOn_const 1
  rw [toDistribution_def, sub_apply,
    Distribution.ofFun_apply hpos, Distribution.ofFun_apply hneg]
  simp

/-- Two signed Radon measures on a finite-dimensional real normed space whose induced Schwartz
distributions agree on an open set `Ω` have identical restrictions (both positive and negative
Jordan components) to `Ω`. -/
theorem eqOn_open_of_toDistribution_eq [FiniteDimensional ℝ E]
    (ν₁ ν₂ : SignedRadonMeasure E) (Ω : Opens E)
    (h : ν₁.toDistribution Ω = ν₂.toDistribution Ω) :
    ν₁.restrict (Ω : Set E) = ν₂.restrict (Ω : Set E) := by
  -- Step 1: Compare `μL = ν₁⁺ + ν₂⁻` and `μR = ν₂⁺ + ν₁⁻` on compact subsets of `Ω`.
  let μL : Measure E := ν₁.posPart + ν₂.negPart
  let μR : Measure E := ν₂.posPart + ν₁.negPart
  have hμL_loc : IsLocallyFiniteMeasure μL :=
    isLocallyFiniteMeasure_add ν₁.posPart ν₂.negPart
  have hμR_loc : IsLocallyFiniteMeasure μR :=
    isLocallyFiniteMeasure_add ν₂.posPart ν₁.negPart
  have h_cpt : ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) → μL K = μR K := by
    intro K hK hK_sub
    obtain ⟨φ, -, hφ_lim⟩ := tendsto_testFunction_approx_compact hK hK_sub
    have hL := hφ_lim μL
    have hR := hφ_lim μR
    have heq_n : ∀ n, ∫ x, φ n x ∂μL = ∫ x, φ n x ∂μR := by
      intro n
      have h_dist := congr_arg (fun T : 𝓓'(Ω, ℝ) ↦ T (φ n)) h
      simp only [toDistribution_apply, sub_eq_sub_iff_add_eq_add] at h_dist
      have hi₁ := (φ n).continuous.integrable_of_hasCompactSupport (φ n).hasCompactSupport
        (μ := ν₁.posPart)
      have hi₂ := (φ n).continuous.integrable_of_hasCompactSupport (φ n).hasCompactSupport
        (μ := ν₂.negPart)
      have hi₃ := (φ n).continuous.integrable_of_hasCompactSupport (φ n).hasCompactSupport
        (μ := ν₂.posPart)
      have hi₄ := (φ n).continuous.integrable_of_hasCompactSupport (φ n).hasCompactSupport
        (μ := ν₁.negPart)
      rw [integral_add_measure hi₁ hi₂, integral_add_measure hi₃ hi₄, h_dist]
    have hreal_eq : μL.real K = μR.real K :=
      tendsto_nhds_unique hL (by simpa only [heq_n] using hR)
    exact (ENNReal.toReal_eq_toReal_iff' hK.measure_ne_top hK.measure_ne_top).mp hreal_eq
  -- Step 2: Upgrade compact equality to equality of restrictions on `Ω` via inner regularity.
  have h_restr_eq : μL.restrict (Ω : Set E) = μR.restrict (Ω : Set E) := by
    ext A hA
    have hAΩ : MeasurableSet (A ∩ (Ω : Set E)) := hA.inter Ω.isOpen.measurableSet
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
      hAΩ.measure_eq_iSup_isCompact μL, hAΩ.measure_eq_iSup_isCompact μR]
    refine iSup_congr fun K ↦ iSup_congr fun hK_sub ↦ iSup_congr fun hK ↦ ?_
    exact h_cpt K hK (hK_sub.trans inter_subset_right)
  -- Step 3: Cancel via mutual singularity of `(νᵢ|Ω)⁺` and `(νᵢ|Ω)⁻`.
  rw [Measure.restrict_add, Measure.restrict_add] at h_restr_eq
  have hpair := eq_of_mutuallySingular_of_add_eq
    (ν₁.restrict (Ω : Set E)).mutuallySingular
    (ν₂.restrict (Ω : Set E)).mutuallySingular h_restr_eq
  exact SignedRadonMeasure.ext hpair.1 hpair.2

/-- On a finite-dimensional real normed space, a signed Radon measure `ν` is nonpositive on an
open set `Ω` (`ν.posPart Ω = 0`) if and only if its induced Schwartz distribution
`ν.toDistribution Ω` is nonpositive on every nonnegative smooth compactly supported test function
`φ ∈ 𝓓(Ω, ℝ)`. -/
theorem isNonposOn_open_iff_toDistribution_nonpos [FiniteDimensional ℝ E]
    (ν : SignedRadonMeasure E) (Ω : Opens E) :
    ν.IsNonposOn (Ω : Set E) ↔
      ∀ φ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ φ x) → ν.toDistribution Ω φ ≤ 0 := by
  constructor
  · intro hν φ hφ
    rw [toDistribution_apply]
    have hpos_zero : ∫ x, φ x ∂ν.posPart = 0 := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set E))
        (fun x hx ↦ φ.zero_on_compl hx),
        Measure.restrict_eq_zero.mpr (isNonposOn_iff.mp hν),
        MeasureTheory.integral_zero_measure]
    rw [hpos_zero, zero_sub, neg_nonpos]
    exact integral_nonneg hφ
  · intro h
    -- Step 1: Isolate a Jordan null set `S` with `ν.posPart S = 0` and `ν.negPart Sᶜ = 0`.
    rw [isNonposOn_iff]
    let S := ν.mutuallySingular.nullSet
    have hS : MeasurableSet S := ν.mutuallySingular.measurableSet_nullSet
    have hΩSc_meas : MeasurableSet ((Ω : Set E) ∩ Sᶜ) := Ω.isOpen.measurableSet.inter hS.compl
    -- Step 2: Show `ν.posPart K = 0` on every compact `K ⊆ Ω ∩ Sᶜ` using smooth cutoffs.
    have h_cpt : ∀ K : Set E, K ⊆ (Ω : Set E) ∩ Sᶜ → IsCompact K → ν.posPart K = 0 := by
      intro K hK_sub hK
      obtain ⟨φ, hφ_nonneg, hφ_lim⟩ :=
        tendsto_testFunction_approx_compact hK (hK_sub.trans inter_subset_left)
      have hpos_lim := hφ_lim ν.posPart
      have hneg_lim := hφ_lim ν.negPart
      have hneg_zero : ν.negPart.real K = 0 := by
        have hK_neg : ν.negPart K = 0 :=
          measure_mono_null (hK_sub.trans inter_subset_right)
            ν.mutuallySingular.measure_compl_nullSet
        simp [Measure.real, hK_neg]
      rw [hneg_zero] at hneg_lim
      have hdist_lim : Tendsto (fun n ↦ ν.toDistribution Ω (φ n)) atTop (𝓝 (ν.posPart.real K)) := by
        simpa only [toDistribution_apply, sub_zero] using hpos_lim.sub hneg_lim
      have hreal_nonpos : ν.posPart.real K ≤ 0 :=
        le_of_tendsto' hdist_lim fun n ↦ h (φ n) (hφ_nonneg n)
      have hreal_zero : (ν.posPart K).toReal = 0 :=
        le_antisymm hreal_nonpos ENNReal.toReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff (ν.posPart K)).mp hreal_zero |>.resolve_right
        hK.measure_ne_top
    -- Step 3: Conclude `ν.posPart Ω = 0` by compact inner regularity on `Ω ∩ Sᶜ`.
    have hΩSc_zero : ν.posPart ((Ω : Set E) ∩ Sᶜ) = 0 := by
      rw [hΩSc_meas.measure_eq_iSup_isCompact ν.posPart]
      exact ENNReal.iSup_eq_zero.mpr fun K ↦
        ENNReal.iSup_eq_zero.mpr fun hK_sub ↦ ENNReal.iSup_eq_zero.mpr (h_cpt K hK_sub)
    have hΩ_sub : (Ω : Set E) ⊆ ((Ω : Set E) ∩ Sᶜ) ∪ S := fun x hx ↦ by
      by_cases hxS : x ∈ S
      · exact Or.inr hxS
      · exact Or.inl ⟨hx, hxS⟩
    exact measure_mono_null hΩ_sub
      (measure_union_null hΩSc_zero ν.mutuallySingular.measure_nullSet)

/-- Non-vacuity witness on `ℝ`: there exists a signed Radon measure on `ℝ` combining an infinite
positive Lebesgue-density component on `[1, ∞)`, a negative Lebesgue-density component on
`(-1, 0)`, and a negative Dirac atom at `0`, such that `ν.posPart univ = ⊤` (so `ν` is not a finite
signed measure), `¬ ν.IsNonposOn univ`, `ν.negPart {0} = 1`, and `ν` is nonpositive both measure-
theoretically and distributionally on `(-1, 0)`. -/
theorem exists_infinite_posPart_signedRadonMeasure_real :
    ∃ ν : SignedRadonMeasure ℝ,
      ν.posPart Set.univ = ⊤ ∧
      ν.negPart {0} = 1 ∧
      ¬ ν.IsNonposOn Set.univ ∧
      ν.IsNonposOn (Set.Ioo (-1 : ℝ) 0) ∧
      ∀ φ : 𝓓(⟨Set.Ioo (-1 : ℝ) 0, isOpen_Ioo⟩, ℝ), (∀ x, 0 ≤ φ x) →
        ν.toDistribution ⟨Set.Ioo (-1 : ℝ) 0, isOpen_Ioo⟩ φ ≤ 0 := by
  let f : ℝ → ℝ :=
    (Set.Ici (1 : ℝ)).indicator (1 : ℝ → ℝ) - (Set.Ioo (-1 : ℝ) 0).indicator (1 : ℝ → ℝ)
  have hf_meas : Measurable f :=
    (measurable_const.indicator measurableSet_Ici).sub
      (measurable_const.indicator measurableSet_Ioo)
  have hf_loc : LocallyIntegrable f volume := by
    refine ((locallyIntegrable_const (1 : ℝ)).indicator measurableSet_Ici).sub ?_
    exact (locallyIntegrable_const (1 : ℝ)).indicator measurableSet_Ioo
  let ν₁ : SignedRadonMeasure ℝ := withSignedDensity volume f hf_meas.aemeasurable hf_loc
  let ν₂ : SignedRadonMeasure ℝ := ofNegMeasure (Measure.dirac (0 : ℝ))
  have hsing : ν₁.totalVariation ⟂ₘ ν₂.totalVariation := by
    refine ⟨{(0 : ℝ)}, measurableSet_singleton 0, ?_, ?_⟩
    · rw [totalVariation_def, add_apply, withSignedDensity_posPart,
        withSignedDensity_negPart, withDensity_apply _ (measurableSet_singleton 0),
        withDensity_apply _ (measurableSet_singleton 0)]
      have hvol0 : (volume : Measure ℝ) {(0 : ℝ)} = 0 := Real.volume_singleton
      simp [Measure.restrict_eq_zero.mpr hvol0]
    · rw [totalVariation_ofNegMeasure, Measure.dirac_apply' 0 (measurableSet_singleton 0).compl]
      simp
  let ν : SignedRadonMeasure ℝ := addOfMutuallySingular ν₁ ν₂ hsing
  have hpos_univ : ν.posPart Set.univ = ⊤ := by
    rw [eq_top_iff, ← Real.volume_Ici (a := (1 : ℝ))]
    calc
      volume (Set.Ici (1 : ℝ))
        = ∫⁻ x in Set.Ici (1 : ℝ), ENNReal.ofReal (f x) ∂volume := by
            rw [← setLIntegral_one (Set.Ici (1 : ℝ))]
            refine setLIntegral_congr_fun measurableSet_Ici fun x hx ↦ ?_
            have hx_not : x ∉ Set.Ioo (-1 : ℝ) 0 := fun h ↦ by linarith [mem_Ici.mp hx, h.2]
            simp [f, indicator_of_mem hx, indicator_of_notMem hx_not]
      _ = ν₁.posPart (Set.Ici (1 : ℝ)) :=
            (withDensity_apply _ measurableSet_Ici).symm
      _ ≤ ν₁.posPart Set.univ := measure_mono (subset_univ _)
      _ ≤ ν.posPart Set.univ := by
            rw [addOfMutuallySingular_posPart, add_apply]
            exact le_self_add
  have hneg_zero : ν.negPart {0} = 1 := by
    rw [addOfMutuallySingular_negPart, add_apply, withSignedDensity_negPart,
      ofNegMeasure_negPart, withDensity_apply _ (measurableSet_singleton 0),
      Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure, zero_add,
      Measure.dirac_apply' 0 (measurableSet_singleton 0)]
    simp
  have hnonpos_Ioo : ν.IsNonposOn (Set.Ioo (-1 : ℝ) 0) := by
    rw [isNonposOn_iff, addOfMutuallySingular_posPart, add_apply,
      ofNegMeasure_posPart, FunLike.coe_zero, Pi.zero_apply, add_zero,
      withSignedDensity_posPart, withDensity_apply _ measurableSet_Ioo]
    refine (lintegral_eq_zero_iff' hf_meas.ennreal_ofReal.aemeasurable.restrict).mpr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx_not : x ∉ Set.Ici (1 : ℝ) := fun h ↦ by linarith [mem_Ici.mp h, hx.2]
    have hfx : f x = -1 := by simp [f, indicator_of_notMem hx_not, indicator_of_mem hx]
    simp [hfx]
  refine ⟨ν, hpos_univ, hneg_zero, ?_, hnonpos_Ioo,
    (isNonposOn_open_iff_toDistribution_nonpos ν ⟨Set.Ioo (-1 : ℝ) 0, isOpen_Ioo⟩).mp hnonpos_Ioo⟩
  rw [isNonposOn_iff, hpos_univ]
  exact ENNReal.top_ne_zero

end Distribution

end SignedRadonMeasure

end PaperLib.MeasureTheory
