/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.FreeLaplacian.Basic

import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding

/-!
# Homogeneous Second-Order Sobolev Space `\dot{H}^2(E)` and Sobolev Identification

Develops the embedding `TemperedDistribution.boundedContToTemperedDistribution` of bounded
continuous functions `C_b(E, ℂ)` into tempered distributions `𝓢'(E, ℂ)`, defines the homogeneous
second-order Sobolev space `MeasureTheory.IsHomogeneousH2` (`\dot{H}^2(E)`) and its `L²`-valued
Laplacian `MeasureTheory.homogLaplacian`, establishes the Sobolev identification
`H²(E) = \dot{H}^2(E) ∩ L²(E)` for `dim E < 4` (with quantitative `L^∞` Sobolev bound), and
provides positive and negative witnesses on `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

* `TemperedDistribution.boundedContToTemperedDistribution`,
  `TemperedDistribution.boundedContToTemperedDistribution_def`,
  `TemperedDistribution.boundedContToTemperedDistribution_apply`,
  `TemperedDistribution.boundedContToTemperedDistribution_eq_toTemperedDistribution_toLp`:
  canonical tempered distribution of a bounded continuous function `u : E → ℂ`.
* `MeasureTheory.IsHomogeneousH2`, `MeasureTheory.isHomogeneousH2_def`,
  `MeasureTheory.isHomogeneousH2_iff`, `MeasureTheory.homogLaplacian`,
  `MeasureTheory.homogLaplacian_def`, `MeasureTheory.toTemperedDistribution_homogLaplacian`,
  `MeasureTheory.homogLaplacian_eq_freeLaplacian`: homogeneous second-order Sobolev predicate,
  unique `L²` Laplacian, linearity, and compatibility with `freeLaplacian`.
* `MeasureTheory.memSobolev_two_of_isHomogeneousH2_of_memLp`,
  `MeasureTheory.toLp_mem_freeLaplacian_domain_of_isHomogeneousH2`,
  `MeasureTheory.freeLaplacian_toLp_eq_homogLaplacian`: inclusion `\dot{H}^2(E) ∩ L²(E) ⊆ H²(E)`.
* `MeasureTheory.existsUnique_zeroAtInfty_isHomogeneousH2_of_mem_freeLaplacian_domain`,
  `MeasureTheory.existsUnique_isHomogeneousH2_rep_of_mem_freeLaplacian_domain`,
  `MeasureTheory.exists_sobolev_linfty_bound_freeLaplacian`,
  `MeasureTheory.mem_freeLaplacian_domain_iff_exists_isHomogeneousH2`,
  `MeasureTheory.isHomogeneousH2_and_memLp_iff_mem_freeLaplacian_domain`: Sobolev identification
  `H²(E) = \dot{H}^2(E) ∩ L²(E)` and quantitative `L^∞` bound for `dim E < 4`.
* `MeasureTheory.exists_nontrivial_mem_freeLaplacian_domain_fin3`,
  `MeasureTheory.isHomogeneousH2_const_one_fin3`, `MeasureTheory.homogLaplacian_const_one_fin3`,
  `MeasureTheory.not_memLp_const_one_fin3`,
  `MeasureTheory.exists_boundedCont_not_isHomogeneousH2_fin3`: positive and separation witnesses on
  `EuclideanSpace ℝ (Fin 3)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology FourierTransform
open scoped ENNReal InnerProductSpace SchwartzMap Laplacian LineDeriv Real
  BoundedContinuousFunction ZeroAtInfty

/-! ### Bounded Continuous Functions as Tempered Distributions -/

namespace TemperedDistribution

section BoundedCont

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Embed a bounded continuous function `u : E → ℂ` into tempered distributions `𝓢'(E, ℂ)` via
`BoundedContinuousFunction.memLp_top` and `Lp.toTemperedDistributionCLM`. -/
def boundedContToTemperedDistribution (u : E → ℂ)
    (hu : Continuous u ∧ ∃ C : ℝ, ∀ x : E, ‖u x‖ ≤ C) : 𝓢'(E, ℂ) :=
  let f : E →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup u hu.1 hu.2.choose hu.2.choose_spec
  Lp.toTemperedDistributionCLM ℂ (volume : Measure E) ∞
    ((f.memLp_top (μ := (volume : Measure E))).toLp f)

/-- Definitional unfolding of `TemperedDistribution.boundedContToTemperedDistribution`. -/
theorem boundedContToTemperedDistribution_def (u : E → ℂ)
    (hu : Continuous u ∧ ∃ C : ℝ, ∀ x : E, ‖u x‖ ≤ C) :
    boundedContToTemperedDistribution u hu =
      let f : E →ᵇ ℂ :=
        BoundedContinuousFunction.ofNormedAddCommGroup u hu.1 hu.2.choose hu.2.choose_spec
      Lp.toTemperedDistributionCLM ℂ (volume : Measure E) ∞
        ((f.memLp_top (μ := (volume : Measure E))).toLp f) :=
  rfl

/-- Pairing `boundedContToTemperedDistribution u hu` against a Schwartz function `φ : 𝓢(E, ℂ)`
computes the Lebesgue integral `∫ x, φ x * u x`. -/
@[simp, grind =]
theorem boundedContToTemperedDistribution_apply (u : E → ℂ)
    (hu : Continuous u ∧ ∃ C : ℝ, ∀ x : E, ‖u x‖ ≤ C) (φ : 𝓢(E, ℂ)) :
    boundedContToTemperedDistribution u hu φ = ∫ x : E, φ x * u x := by
  let f : E →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup u hu.1 hu.2.choose hu.2.choose_spec
  have hmem : MemLp f ∞ (volume : Measure E) := f.memLp_top (μ := (volume : Measure E))
  change Lp.toTemperedDistributionCLM ℂ (volume : Measure E) ∞ (hmem.toLp f) φ = _
  rw [Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [hmem.coeFn_toLp] with x hx
  rw [hx, smul_eq_mul]
  rfl

/-- A bounded continuous function that also lies in `Lᵖ` defines the same tempered distribution
as its `Lᵖ` class. -/
theorem boundedContToTemperedDistribution_eq_toTemperedDistribution_toLp {u : E → ℂ}
    (hu : Continuous u ∧ ∃ C : ℝ, ∀ x : E, ‖u x‖ ≤ C) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hup : MemLp u p (volume : Measure E)) :
    boundedContToTemperedDistribution u hu = (hup.toLp u : 𝓢'(E, ℂ)) := by
  ext φ
  rw [boundedContToTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [hup.coeFn_toLp] with x hx
  rw [hx, smul_eq_mul]

private lemma integrable_schwartz_mul_of_bounded {u : E → ℂ}
    (hu : Continuous u ∧ ∃ C : ℝ, ∀ x : E, ‖u x‖ ≤ C) (φ : 𝓢(E, ℂ)) :
    Integrable (fun x : E ↦ φ x * u x) volume := by
  obtain ⟨C, hC⟩ := hu.2
  refine (φ.integrable.norm.const_mul C).mono'
    (φ.continuous.aestronglyMeasurable.mul hu.1.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun x ↦ ?_
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg (φ x))

/-- `boundedContToTemperedDistribution` sends the zero function to `0`. -/
@[simp]
theorem boundedContToTemperedDistribution_zero
    (h0 : Continuous (0 : E → ℂ) ∧ ∃ C : ℝ, ∀ x : E, ‖(0 : E → ℂ) x‖ ≤ C) :
    boundedContToTemperedDistribution (0 : E → ℂ) h0 = 0 := by
  ext φ
  simp only [boundedContToTemperedDistribution_apply, Pi.zero_apply, mul_zero, integral_zero,
    zero_apply]

/-- `boundedContToTemperedDistribution` is additive. -/
theorem boundedContToTemperedDistribution_add {u v : E → ℂ}
    (hu : Continuous u ∧ ∃ C : ℝ, ∀ x : E, ‖u x‖ ≤ C)
    (hv : Continuous v ∧ ∃ C : ℝ, ∀ x : E, ‖v x‖ ≤ C)
    (huv : Continuous (u + v) ∧ ∃ C : ℝ, ∀ x : E, ‖(u + v) x‖ ≤ C) :
    boundedContToTemperedDistribution (u + v) huv =
      boundedContToTemperedDistribution u hu + boundedContToTemperedDistribution v hv := by
  ext φ
  simp only [boundedContToTemperedDistribution_apply, add_apply, Pi.add_apply, mul_add]
  exact integral_add (integrable_schwartz_mul_of_bounded hu φ)
    (integrable_schwartz_mul_of_bounded hv φ)

/-- `boundedContToTemperedDistribution` preserves negation. -/
theorem boundedContToTemperedDistribution_neg {u : E → ℂ}
    (hu : Continuous u ∧ ∃ C : ℝ, ∀ x : E, ‖u x‖ ≤ C)
    (hnu : Continuous (-u) ∧ ∃ C : ℝ, ∀ x : E, ‖(-u) x‖ ≤ C) :
    boundedContToTemperedDistribution (-u) hnu = -boundedContToTemperedDistribution u hu := by
  ext φ
  simp [boundedContToTemperedDistribution_apply, integral_neg]

/-- `boundedContToTemperedDistribution` preserves subtraction. -/
theorem boundedContToTemperedDistribution_sub {u v : E → ℂ}
    (hu : Continuous u ∧ ∃ C : ℝ, ∀ x : E, ‖u x‖ ≤ C)
    (hv : Continuous v ∧ ∃ C : ℝ, ∀ x : E, ‖v x‖ ≤ C)
    (huv : Continuous (u - v) ∧ ∃ C : ℝ, ∀ x : E, ‖(u - v) x‖ ≤ C) :
    boundedContToTemperedDistribution (u - v) huv =
      boundedContToTemperedDistribution u hu - boundedContToTemperedDistribution v hv := by
  ext φ
  simp only [boundedContToTemperedDistribution_apply, sub_apply, Pi.sub_apply, mul_sub]
  exact integral_sub (integrable_schwartz_mul_of_bounded hu φ)
    (integrable_schwartz_mul_of_bounded hv φ)

/-- `boundedContToTemperedDistribution` commutes with complex scalar multiplication. -/
theorem boundedContToTemperedDistribution_smul (c : ℂ) {u : E → ℂ}
    (hu : Continuous u ∧ ∃ C : ℝ, ∀ x : E, ‖u x‖ ≤ C)
    (hcu : Continuous (c • u) ∧ ∃ C : ℝ, ∀ x : E, ‖(c • u) x‖ ≤ C) :
    boundedContToTemperedDistribution (c • u) hcu =
      c • boundedContToTemperedDistribution u hu := by
  ext φ
  simp only [boundedContToTemperedDistribution_apply, smul_apply, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  ring

/-- A Schwartz function viewed through `boundedContToTemperedDistribution` coincides with its
canonical tempered distribution. -/
@[simp]
theorem boundedContToTemperedDistribution_eq_schwartz (φ : 𝓢(E, ℂ))
    (hφ : Continuous (φ : E → ℂ) ∧ ∃ C : ℝ, ∀ x : E, ‖φ x‖ ≤ C) :
    boundedContToTemperedDistribution (φ : E → ℂ) hφ = (φ : 𝓢'(E, ℂ)) := by
  ext ψ
  simp [boundedContToTemperedDistribution_apply]

end BoundedCont

end TemperedDistribution

/-! ### Homogeneous Second-Order Sobolev Space `\dot{H}^2(E)` and Sobolev Identification -/

namespace MeasureTheory

section HomogeneousH2

open TemperedDistribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A function `u : E → ℂ` lies in the **homogeneous second-order Sobolev space** `\dot{H}^2(E)` if
it is bounded and continuous (`u ∈ C_b(E)`), every distributional directional derivative
`∂_{v} u` lies in `L²(E)`, and its distributional Laplacian `Δ u` lies in `L²(E)`. -/
def IsHomogeneousH2 (u : E → ℂ) : Prop :=
  ∃ hu : Continuous u ∧ ∃ C : ℝ, ∀ x : E, ‖u x‖ ≤ C,
    (∀ v : E, ∃ g : Lp ℂ 2 (volume : Measure E),
      ∂_{v} (boundedContToTemperedDistribution u hu) = (g : 𝓢'(E, ℂ))) ∧
    (∃ h : Lp ℂ 2 (volume : Measure E),
      Δ (boundedContToTemperedDistribution u hu) = (h : 𝓢'(E, ℂ)))

/-- Definitional unfolding of `MeasureTheory.IsHomogeneousH2`. -/
theorem isHomogeneousH2_def (u : E → ℂ) :
    IsHomogeneousH2 u =
      (∃ hu : Continuous u ∧ ∃ C : ℝ, ∀ x : E, ‖u x‖ ≤ C,
        (∀ v : E, ∃ g : Lp ℂ 2 (volume : Measure E),
          ∂_{v} (boundedContToTemperedDistribution u hu) = (g : 𝓢'(E, ℂ))) ∧
        (∃ h : Lp ℂ 2 (volume : Measure E),
          Δ (boundedContToTemperedDistribution u hu) = (h : 𝓢'(E, ℂ)))) :=
  rfl

/-- Characterization of `MeasureTheory.IsHomogeneousH2`. -/
@[simp, grind =]
theorem isHomogeneousH2_iff (u : E → ℂ) :
    IsHomogeneousH2 u ↔
      ∃ hu : Continuous u ∧ ∃ C : ℝ, ∀ x : E, ‖u x‖ ≤ C,
        (∀ v : E, ∃ g : Lp ℂ 2 (volume : Measure E),
          ∂_{v} (boundedContToTemperedDistribution u hu) = (g : 𝓢'(E, ℂ))) ∧
        (∃ h : Lp ℂ 2 (volume : Measure E),
          Δ (boundedContToTemperedDistribution u hu) = (h : 𝓢'(E, ℂ))) :=
  Iff.rfl

/-- Boundedness and continuity witness extracted from `IsHomogeneousH2 u`. -/
theorem IsHomogeneousH2.boundedCont {u : E → ℂ} (hu : IsHomogeneousH2 u) :
    Continuous u ∧ ∃ C : ℝ, ∀ x : E, ‖u x‖ ≤ C :=
  let ⟨hcb, _⟩ := hu; hcb

/-- Continuity extracted from `IsHomogeneousH2 u`. -/
theorem IsHomogeneousH2.continuous {u : E → ℂ} (hu : IsHomogeneousH2 u) : Continuous u :=
  hu.boundedCont.1

/-- Uniform boundedness extracted from `IsHomogeneousH2 u`. -/
theorem IsHomogeneousH2.bounded {u : E → ℂ} (hu : IsHomogeneousH2 u) :
    ∃ C : ℝ, ∀ x : E, ‖u x‖ ≤ C :=
  hu.boundedCont.2

/-- Existence of the `L²` distributional directional derivative `∂_{v} u` for `u ∈ \dot{H}^2(E)`. -/
theorem IsHomogeneousH2.exists_lineDeriv {u : E → ℂ} (hu : IsHomogeneousH2 u) (v : E) :
    ∃ g : Lp ℂ 2 (volume : Measure E),
      ∂_{v} (boundedContToTemperedDistribution u hu.boundedCont) = (g : 𝓢'(E, ℂ)) :=
  let ⟨_, hg, _⟩ := hu; hg v

/-- Existence of the `L²` distributional Laplacian `Δ u` for `u ∈ \dot{H}^2(E)`. -/
theorem IsHomogeneousH2.exists_laplacian {u : E → ℂ} (hu : IsHomogeneousH2 u) :
    ∃ h : Lp ℂ 2 (volume : Measure E),
      Δ (boundedContToTemperedDistribution u hu.boundedCont) = (h : 𝓢'(E, ℂ)) :=
  let ⟨_, _, hh⟩ := hu; hh

/-- The unique `L²(E)` function representing the distributional Laplacian `Δ u` of
`u ∈ \dot{H}^2(E)`. -/
def homogLaplacian (u : E → ℂ) (hu : IsHomogeneousH2 u) : Lp ℂ 2 (volume : Measure E) :=
  hu.exists_laplacian.choose

/-- Definitional unfolding of `MeasureTheory.homogLaplacian`. -/
theorem homogLaplacian_def (u : E → ℂ) (hu : IsHomogeneousH2 u) :
    homogLaplacian u hu = hu.exists_laplacian.choose :=
  rfl

/-- As a tempered distribution, `homogLaplacian u hu` equals `Δ u`. -/
theorem toTemperedDistribution_homogLaplacian (u : E → ℂ) (hu : IsHomogeneousH2 u) :
    ((homogLaplacian u hu : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      Δ (boundedContToTemperedDistribution u hu.boundedCont) :=
  hu.exists_laplacian.choose_spec.symm

/-- Uniqueness of `homogLaplacian u hu`: any `h ∈ L²(E)` whose tempered distribution equals `Δ u`
coincides with `homogLaplacian u hu`. -/
theorem homogLaplacian_eq_of_toTemperedDistribution_eq {u : E → ℂ} (hu : IsHomogeneousH2 u)
    {h : Lp ℂ 2 (volume : Measure E)}
    (hh : Δ (boundedContToTemperedDistribution u hu.boundedCont) = (h : 𝓢'(E, ℂ))) :
    homogLaplacian u hu = h := by
  refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
    (μ := (volume : Measure E)) (p := 2)) ?_
  simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
  rw [toTemperedDistribution_homogLaplacian, hh]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma laplacian_tempered_add (T₁ T₂ : 𝓢'(E, ℂ)) : Δ (T₁ + T₂) = Δ T₁ + Δ T₂ := by
  simp only [← TemperedDistribution.laplacianCLM_apply (E := E) (F := ℂ), map_add]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma laplacian_tempered_neg (T : 𝓢'(E, ℂ)) : Δ (-T) = -Δ T := by
  simp only [← TemperedDistribution.laplacianCLM_apply (E := E) (F := ℂ), map_neg]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma laplacian_tempered_sub (T₁ T₂ : 𝓢'(E, ℂ)) : Δ (T₁ - T₂) = Δ T₁ - Δ T₂ := by
  simp only [← TemperedDistribution.laplacianCLM_apply (E := E) (F := ℂ), map_sub]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma laplacian_tempered_smul (c : ℂ) (T : 𝓢'(E, ℂ)) : Δ (c • T) = c • Δ T := by
  simp only [← TemperedDistribution.laplacianCLM_apply (E := E) (F := ℂ), map_smul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma lineDerivOp_tempered_zero (v : E) : ∂_{v} (0 : 𝓢'(E, ℂ)) = 0 := by
  ext φ
  simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma lineDerivOp_tempered_neg (v : E) (T : 𝓢'(E, ℂ)) : ∂_{v} (-T) = -∂_{v} T := by
  ext φ
  simp

/-- The zero function belongs to `\dot{H}^2(E)`. -/
theorem isHomogeneousH2_zero : IsHomogeneousH2 (0 : E → ℂ) := by
  refine ⟨⟨continuous_zero, 0, fun _ ↦ by simp⟩, fun v ↦ ⟨0, ?_⟩, ⟨0, ?_⟩⟩
  · rw [boundedContToTemperedDistribution_zero, lineDerivOp_tempered_zero,
      Lp.toTemperedDistribution_zero]
  · rw [boundedContToTemperedDistribution_zero,
      ← TemperedDistribution.laplacianCLM_apply (E := E) (F := ℂ), map_zero,
      Lp.toTemperedDistribution_zero]

/-- `homogLaplacian` vanishes on `0`. -/
@[simp]
theorem homogLaplacian_zero : homogLaplacian (0 : E → ℂ) isHomogeneousH2_zero = 0 :=
  homogLaplacian_eq_of_toTemperedDistribution_eq isHomogeneousH2_zero (by
    rw [boundedContToTemperedDistribution_zero,
      ← TemperedDistribution.laplacianCLM_apply (E := E) (F := ℂ), map_zero,
      Lp.toTemperedDistribution_zero])

/-- `\dot{H}^2(E)` is closed under addition. -/
theorem IsHomogeneousH2.add {u v : E → ℂ} (hu : IsHomogeneousH2 u) (hv : IsHomogeneousH2 v) :
    IsHomogeneousH2 (u + v) := by
  obtain ⟨Cu, hCu⟩ := hu.bounded
  obtain ⟨Cv, hCv⟩ := hv.bounded
  have huv : Continuous (u + v) ∧ ∃ C : ℝ, ∀ x : E, ‖(u + v) x‖ ≤ C :=
    ⟨hu.continuous.add hv.continuous, Cu + Cv, fun x ↦
      (norm_add_le (u x) (v x)).trans (add_le_add (hCu x) (hCv x))⟩
  refine ⟨huv, fun w ↦ ?_, ?_⟩
  · obtain ⟨gu, hgu⟩ := hu.exists_lineDeriv w
    obtain ⟨gv, hgv⟩ := hv.exists_lineDeriv w
    refine ⟨gu + gv, ?_⟩
    rw [boundedContToTemperedDistribution_add hu.boundedCont hv.boundedCont huv,
      LineDeriv.lineDerivOp_add, hgu, hgv, Lp.toTemperedDistribution_add]
  · obtain ⟨lu, hlu⟩ := hu.exists_laplacian
    obtain ⟨lv, hlv⟩ := hv.exists_laplacian
    refine ⟨lu + lv, ?_⟩
    rw [boundedContToTemperedDistribution_add hu.boundedCont hv.boundedCont huv,
      laplacian_tempered_add, hlu, hlv, Lp.toTemperedDistribution_add]

/-- `homogLaplacian` is additive. -/
theorem homogLaplacian_add {u v : E → ℂ} (hu : IsHomogeneousH2 u) (hv : IsHomogeneousH2 v) :
    homogLaplacian (u + v) (hu.add hv) = homogLaplacian u hu + homogLaplacian v hv :=
  homogLaplacian_eq_of_toTemperedDistribution_eq (hu.add hv) (by
    rw [boundedContToTemperedDistribution_add hu.boundedCont hv.boundedCont _,
      laplacian_tempered_add, Lp.toTemperedDistribution_add, toTemperedDistribution_homogLaplacian,
      toTemperedDistribution_homogLaplacian])

/-- `\dot{H}^2(E)` is closed under negation. -/
theorem IsHomogeneousH2.neg {u : E → ℂ} (hu : IsHomogeneousH2 u) : IsHomogeneousH2 (-u) := by
  obtain ⟨Cu, hCu⟩ := hu.bounded
  have hnu : Continuous (-u) ∧ ∃ C : ℝ, ∀ x : E, ‖(-u) x‖ ≤ C :=
    ⟨hu.continuous.neg, Cu, fun x ↦ by simpa only [Pi.neg_apply, norm_neg] using hCu x⟩
  refine ⟨hnu, fun w ↦ ?_, ?_⟩
  · obtain ⟨gu, hgu⟩ := hu.exists_lineDeriv w
    refine ⟨-gu, ?_⟩
    rw [boundedContToTemperedDistribution_neg hu.boundedCont hnu, lineDerivOp_tempered_neg, hgu,
      Lp.toTemperedDistribution_neg]
  · obtain ⟨lu, hlu⟩ := hu.exists_laplacian
    refine ⟨-lu, ?_⟩
    rw [boundedContToTemperedDistribution_neg hu.boundedCont hnu, laplacian_tempered_neg, hlu,
      Lp.toTemperedDistribution_neg]

/-- `homogLaplacian` commutes with negation. -/
theorem homogLaplacian_neg {u : E → ℂ} (hu : IsHomogeneousH2 u) :
    homogLaplacian (-u) hu.neg = -homogLaplacian u hu :=
  homogLaplacian_eq_of_toTemperedDistribution_eq hu.neg (by
    rw [boundedContToTemperedDistribution_neg hu.boundedCont _, laplacian_tempered_neg,
      Lp.toTemperedDistribution_neg, toTemperedDistribution_homogLaplacian])

/-- `\dot{H}^2(E)` is closed under subtraction. -/
theorem IsHomogeneousH2.sub {u v : E → ℂ} (hu : IsHomogeneousH2 u) (hv : IsHomogeneousH2 v) :
    IsHomogeneousH2 (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

/-- `homogLaplacian` commutes with subtraction. -/
theorem homogLaplacian_sub {u v : E → ℂ} (hu : IsHomogeneousH2 u) (hv : IsHomogeneousH2 v) :
    homogLaplacian (u - v) (hu.sub hv) = homogLaplacian u hu - homogLaplacian v hv :=
  homogLaplacian_eq_of_toTemperedDistribution_eq (hu.sub hv) (by
    rw [boundedContToTemperedDistribution_sub hu.boundedCont hv.boundedCont _,
      laplacian_tempered_sub, Lp.toTemperedDistribution_sub, toTemperedDistribution_homogLaplacian,
      toTemperedDistribution_homogLaplacian])

/-- `\dot{H}^2(E)` is closed under complex scalar multiplication. -/
theorem IsHomogeneousH2.smul (c : ℂ) {u : E → ℂ} (hu : IsHomogeneousH2 u) :
    IsHomogeneousH2 (c • u) := by
  obtain ⟨Cu, hCu⟩ := hu.bounded
  have hcu : Continuous (c • u) ∧ ∃ C : ℝ, ∀ x : E, ‖(c • u) x‖ ≤ C :=
    ⟨continuous_const.smul hu.continuous, ‖c‖ * Cu, fun x ↦ by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (hCu x) (norm_nonneg c)⟩
  refine ⟨hcu, fun w ↦ ?_, ?_⟩
  · obtain ⟨gu, hgu⟩ := hu.exists_lineDeriv w
    refine ⟨c • gu, ?_⟩
    rw [boundedContToTemperedDistribution_smul c hu.boundedCont hcu,
      LineDeriv.lineDerivOp_smul, hgu, Lp.toTemperedDistribution_smul]
  · obtain ⟨lu, hlu⟩ := hu.exists_laplacian
    refine ⟨c • lu, ?_⟩
    rw [boundedContToTemperedDistribution_smul c hu.boundedCont hcu,
      laplacian_tempered_smul, hlu, Lp.toTemperedDistribution_smul]

/-- `homogLaplacian` commutes with complex scalar multiplication. -/
theorem homogLaplacian_smul (c : ℂ) {u : E → ℂ} (hu : IsHomogeneousH2 u) :
    homogLaplacian (c • u) (hu.smul c) = c • homogLaplacian u hu :=
  homogLaplacian_eq_of_toTemperedDistribution_eq (hu.smul c) (by
    rw [boundedContToTemperedDistribution_smul c hu.boundedCont _, laplacian_tempered_smul,
      Lp.toTemperedDistribution_smul, toTemperedDistribution_homogLaplacian])

/-- If `u ∈ \dot{H}^2(E)` also lies in `L²(E)` and its `L²` class lies in
`(freeLaplacian E).domain`, then `homogLaplacian u hu = freeLaplacian E ⟨hu2.toLp u, hdom⟩`. -/
theorem homogLaplacian_eq_freeLaplacian {u : E → ℂ} (hu : IsHomogeneousH2 u)
    (hu2 : MemLp u 2 (volume : Measure E)) (hdom : hu2.toLp u ∈ (freeLaplacian E).domain) :
    homogLaplacian u hu = freeLaplacian E ⟨hu2.toLp u, hdom⟩ := by
  refine homogLaplacian_eq_of_toTemperedDistribution_eq hu ?_
  rw [boundedContToTemperedDistribution_eq_toTemperedDistribution_toLp hu.boundedCont hu2,
    toTemperedDistribution_freeLaplacian_apply]

/-- **Direction `\dot{H}^2(E) ∩ L²(E) ⊆ H²(E)`**: any `u ∈ \dot{H}^2(E)` satisfying `MemLp u 2`
defines a Sobolev function `MemSobolev 2 2 (hu2.toLp u : 𝓢'(E, ℂ))`. -/
theorem memSobolev_two_of_isHomogeneousH2_of_memLp {u : E → ℂ} (hu : IsHomogeneousH2 u)
    (hu2 : MemLp u 2 (volume : Measure E)) :
    TemperedDistribution.MemSobolev 2 2
      ((hu2.toLp u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
  refine ⟨hu2.toLp u - (((2 * Real.pi) ^ 2)⁻¹ : ℝ) • homogLaplacian u hu, ?_⟩
  rw [TemperedDistribution.besselPotential_two_eq_sub_laplacian,
    ← boundedContToTemperedDistribution_eq_toTemperedDistribution_toLp hu.boundedCont hu2,
    ← toTemperedDistribution_homogLaplacian u hu,
    boundedContToTemperedDistribution_eq_toTemperedDistribution_toLp hu.boundedCont hu2,
    ← Lp.toTemperedDistributionCLM_apply (μ := (volume : Measure E)) (p := 2)
      (hu2.toLp u - (((2 * Real.pi) ^ 2)⁻¹ : ℝ) • homogLaplacian u hu),
    map_sub, ContinuousLinearMap.map_smul_of_tower, Lp.toTemperedDistributionCLM_apply,
    Lp.toTemperedDistributionCLM_apply]

/-- Any `u ∈ \dot{H}^2(E) ∩ L²(E)` belongs to `(freeLaplacian E).domain`. -/
theorem toLp_mem_freeLaplacian_domain_of_isHomogeneousH2 {u : E → ℂ} (hu : IsHomogeneousH2 u)
    (hu2 : MemLp u 2 (volume : Measure E)) :
    hu2.toLp u ∈ (freeLaplacian E).domain :=
  (mem_freeLaplacian_domain_iff_memSobolev _).mpr
    (memSobolev_two_of_isHomogeneousH2_of_memLp hu hu2)

/-- For `u ∈ \dot{H}^2(E) ∩ L²(E)`, `freeLaplacian E` agrees with `homogLaplacian`. -/
theorem freeLaplacian_toLp_eq_homogLaplacian {u : E → ℂ} (hu : IsHomogeneousH2 u)
    (hu2 : MemLp u 2 (volume : Measure E)) :
    freeLaplacian E ⟨hu2.toLp u, toLp_mem_freeLaplacian_domain_of_isHomogeneousH2 hu hu2⟩ =
      homogLaplacian u hu :=
  (homogLaplacian_eq_freeLaplacian hu hu2
    (toLp_mem_freeLaplacian_domain_of_isHomogeneousH2 hu hu2)).symm

/-- Every Schwartz function belongs to `\dot{H}^2(E)`. -/
theorem isHomogeneousH2_of_schwartz (φ : 𝓢(E, ℂ)) : IsHomogeneousH2 (φ : E → ℂ) := by
  let g := φ.toZeroAtInfty
  have hcb : Continuous (φ : E → ℂ) ∧ ∃ C : ℝ, ∀ x : E, ‖φ x‖ ≤ C :=
    ⟨φ.continuous, ‖g‖, fun x ↦ by
      have hx : ‖φ x‖ = ‖g.toBCF x‖ := rfl
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := g), hx]
      exact BoundedContinuousFunction.norm_coe_le_norm g.toBCF x⟩
  refine ⟨hcb, fun v ↦ ⟨(∂_{v} φ).toLp 2, ?_⟩, ⟨(Δ φ).toLp 2, ?_⟩⟩
  · rw [boundedContToTemperedDistribution_eq_schwartz φ hcb,
      TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq,
      Lp.toTemperedDistribution_toLp_eq]
  · rw [boundedContToTemperedDistribution_eq_schwartz φ hcb,
      TemperedDistribution.laplacian_toTemperedDistributionCLM_eq,
      Lp.toTemperedDistribution_toLp_eq]

/-- **Direction `H²(E) ⊆ \dot{H}^2(E) ∩ L²(E)` (for `dim E < 4`)**: every
`f ∈ (freeLaplacian E).domain` admits a unique `C₀(E, ℂ)` representative `g` satisfying
`IsHomogeneousH2 g`, `MemLp g 2`, `f =ᵐ[volume] g`, and `homogLaplacian g _ = freeLaplacian E f`. -/
theorem existsUnique_zeroAtInfty_isHomogeneousH2_of_mem_freeLaplacian_domain
    (hdim : Module.finrank ℝ E < 4) (f : (freeLaplacian E).domain) :
    ∃! g : C₀(E, ℂ),
      IsHomogeneousH2 (g : E → ℂ) ∧
        MemLp (g : E → ℂ) 2 (volume : Measure E) ∧
        ((f : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume] g := by
  have hs : (Module.finrank ℝ E : ℝ) < 2 * (2 : ℝ) := by exact_mod_cast hdim
  have hf_sob : TemperedDistribution.MemSobolev 2 2
      ((f : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) :=
    (mem_freeLaplacian_domain_iff_memSobolev _).mp f.2
  obtain ⟨g, hg⟩ := hf_sob.exists_zeroAtInftyContinuousMap_ae_eq hs
  have hg_mem2 : MemLp (g : E → ℂ) 2 (volume : Measure E) :=
    (Lp.memLp (f : Lp ℂ 2 (volume : Measure E))).ae_eq hg
  have hcb : Continuous (g : E → ℂ) ∧ ∃ C : ℝ, ∀ x : E, ‖g x‖ ≤ C :=
    ⟨g.continuous, ‖g‖, fun x ↦ by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := g)]
      exact BoundedContinuousFunction.norm_coe_le_norm g.toBCF x⟩
  have hdist :
      boundedContToTemperedDistribution (g : E → ℂ) hcb =
        ((f : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    ext ψ
    rw [boundedContToTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    rw [hx, smul_eq_mul]
  have hg_h2 : IsHomogeneousH2 (g : E → ℂ) := by
    refine ⟨hcb, fun v ↦ ?_, ⟨freeLaplacian E f, ?_⟩⟩
    · have hdv : TemperedDistribution.MemSobolev 0 2
          (∂_{v} ((f : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ))) := by
        have h1 := hf_sob.lineDerivOp (m := v)
        rw [show (2 : ℝ) - 1 = 1 by norm_num] at h1
        exact h1.mono (by norm_num : (0 : ℝ) ≤ 1)
      obtain ⟨gv, hgv⟩ := TemperedDistribution.memSobolev_zero_iff.mp hdv
      exact ⟨gv, hdist ▸ hgv⟩
    · rw [hdist, toTemperedDistribution_freeLaplacian_apply]
  refine ⟨g, ⟨hg_h2, hg_mem2, hg⟩, fun g' ⟨_, _, hg'⟩ ↦ ?_⟩
  exact ZeroAtInftyContinuousMap.ext <| congrFun <|
    (Continuous.ae_eq_iff_eq (volume : Measure E) g'.continuous g.continuous).mp
      (hg'.symm.trans hg)

/-- Pointwise-function `∃!` form of the Sobolev representative in `\dot{H}^2(E) ∩ L²(E)` for
`dim E < 4`. -/
theorem existsUnique_isHomogeneousH2_rep_of_mem_freeLaplacian_domain
    (hdim : Module.finrank ℝ E < 4) (f : (freeLaplacian E).domain) :
    ∃! u : E → ℂ,
      IsHomogeneousH2 u ∧
        MemLp u 2 (volume : Measure E) ∧
        ((f : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume] u := by
  obtain ⟨g, ⟨hg_h2, hg_mem2, hg_ae⟩, -⟩ :=
    existsUnique_zeroAtInfty_isHomogeneousH2_of_mem_freeLaplacian_domain hdim f
  refine ⟨(g : E → ℂ), ⟨hg_h2, hg_mem2, hg_ae⟩, fun u ⟨hu_h2, _, hu_ae⟩ ↦ ?_⟩
  exact funext <| congrFun <|
    (Continuous.ae_eq_iff_eq (volume : Measure E) hu_h2.continuous g.continuous).mp
      (hu_ae.symm.trans hg_ae)

/-- **Quantitative `L^∞` Sobolev bound** for `dim E < 4`: there is a constant `C ≥ 0` depending
only on `E` such that every continuous representative `u` of `f ∈ (freeLaplacian E).domain`
satisfies `‖u x‖ ≤ C * (‖f‖ + ‖freeLaplacian E f‖)` at every point `x : E`. -/
theorem exists_sobolev_linfty_bound_freeLaplacian (hdim : Module.finrank ℝ E < 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : (freeLaplacian E).domain) {u : E → ℂ},
      Continuous u → ((f : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume] u →
        ∀ x : E, ‖u x‖ ≤ C * (‖(f : Lp ℂ 2 (volume : Measure E))‖ + ‖freeLaplacian E f‖) := by
  have hs : (Module.finrank ℝ E : ℝ) < 2 * (2 : ℝ) := by exact_mod_cast hdim
  obtain ⟨C, hC0, hC⟩ :=
    TemperedDistribution.exists_forall_ae_norm_le_mul_norm_toBesselPotentialSpace
      (E := E) (F := ℂ) hs
  refine ⟨C, hC0, fun f {u} hu_cont hae x ↦ ?_⟩
  have hf_sob : TemperedDistribution.MemSobolev 2 2
      ((f : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) :=
    (mem_freeLaplacian_domain_iff_memSobolev _).mp f.2
  have hlp_eq :
      hf_sob.toBesselPotentialSpace.toLp =
        (f : Lp ℂ 2 (volume : Measure E)) - (((2 * Real.pi) ^ 2)⁻¹ : ℝ) • freeLaplacian E f := by
    refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure E)) (p := 2)) ?_
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
    rw [← hf_sob.toBesselPotentialSpace.bessel_toDistr_eq_toLp,
      TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr,
      TemperedDistribution.besselPotential_two_eq_sub_laplacian,
      ← toTemperedDistribution_freeLaplacian_apply,
      ← Lp.toTemperedDistributionCLM_apply (μ := (volume : Measure E)) (p := 2)
        ((f : Lp ℂ 2 (volume : Measure E)) - (((2 * Real.pi) ^ 2)⁻¹ : ℝ) • freeLaplacian E f),
      map_sub, ContinuousLinearMap.map_smul_of_tower, Lp.toTemperedDistributionCLM_apply,
      Lp.toTemperedDistributionCLM_apply]
  have hnorm_le :
      ‖hf_sob.toBesselPotentialSpace‖ ≤
        ‖(f : Lp ℂ 2 (volume : Measure E))‖ + ‖freeLaplacian E f‖ := by
    rw [← BesselPotentialSpace.norm_toLp_eq, hlp_eq]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hinv_le : ((2 * Real.pi) ^ 2)⁻¹ ≤ 1 := by
      refine inv_le_one_of_one_le₀ ?_
      have : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      nlinarith
    exact mul_le_of_le_one_left (norm_nonneg _) hinv_le
  have hae_le : ∀ᵐ y ∂volume,
      ‖u y‖ ≤ C * (‖(f : Lp ℂ 2 (volume : Measure E))‖ + ‖freeLaplacian E f‖) := by
    filter_upwards [hae, hC hf_sob] with y hy1 hy2
    rw [← hy1]
    exact hy2.trans (mul_le_mul_of_nonneg_left hnorm_le hC0)
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen {y : E |
      C * (‖(f : Lp ℂ 2 (volume : Measure E))‖ + ‖freeLaplacian E f‖) < ‖u y‖} :=
    isOpen_lt continuous_const hu_cont.norm
  have hpos : (0 : ℝ≥0∞) < volume {y : E |
      C * (‖(f : Lp ℂ 2 (volume : Measure E))‖ + ‖freeLaplacian E f‖) < ‖u y‖} :=
    hopen.measure_pos volume ⟨x, hlt⟩
  have hzero : volume {y : E |
      C * (‖(f : Lp ℂ 2 (volume : Measure E))‖ + ‖freeLaplacian E f‖) < ‖u y‖} = 0 := by
    rw [ae_iff] at hae_le
    simpa [not_le] using hae_le
  exact hpos.ne' hzero

/-- **Sobolev identification on `L²(E)` for `dim E < 4`**: `f ∈ (freeLaplacian E).domain` (i.e.
`f ∈ H²(E)`) if and only if `f` has a continuous representative in `\dot{H}^2(E) ∩ L²(E)`. -/
theorem mem_freeLaplacian_domain_iff_exists_isHomogeneousH2 (hdim : Module.finrank ℝ E < 4)
    (f : Lp ℂ 2 (volume : Measure E)) :
    f ∈ (freeLaplacian E).domain ↔
      ∃ u : E → ℂ, IsHomogeneousH2 u ∧ MemLp u 2 (volume : Measure E) ∧
        (f : E → ℂ) =ᵐ[volume] u := by
  constructor
  · intro hf
    obtain ⟨u, hu, -⟩ := existsUnique_isHomogeneousH2_rep_of_mem_freeLaplacian_domain hdim ⟨f, hf⟩
    exact ⟨u, hu⟩
  · rintro ⟨u, hu_h2, hu2, hae⟩
    have hflp : f = hu2.toLp u := Lp.ext (hae.trans hu2.coeFn_toLp.symm)
    rw [hflp]
    exact toLp_mem_freeLaplacian_domain_of_isHomogeneousH2 hu_h2 hu2

/-- **Sobolev identification `H²(E) = \dot{H}^2(E) ∩ L²(E)` on continuous functions for
`dim E < 4`**. -/
theorem isHomogeneousH2_and_memLp_iff_mem_freeLaplacian_domain (hdim : Module.finrank ℝ E < 4)
    {u : E → ℂ} (hu_cont : Continuous u) :
    IsHomogeneousH2 u ∧ MemLp u 2 (volume : Measure E) ↔
      ∃ f : (freeLaplacian E).domain,
        ((f : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume] u := by
  constructor
  · rintro ⟨hu_h2, hu2⟩
    refine ⟨⟨hu2.toLp u, toLp_mem_freeLaplacian_domain_of_isHomogeneousH2 hu_h2 hu2⟩, ?_⟩
    exact hu2.coeFn_toLp
  · rintro ⟨f, hae⟩
    obtain ⟨v, ⟨hv_h2, hv2, hv_ae⟩, -⟩ :=
      existsUnique_isHomogeneousH2_rep_of_mem_freeLaplacian_domain hdim f
    have heq : u = v := funext <| congrFun <|
      (Continuous.ae_eq_iff_eq (volume : Measure E) hu_cont hv_h2.continuous).mp
        (hae.symm.trans hv_ae)
    rw [heq]
    exact ⟨hv_h2, hv2⟩

end HomogeneousH2

/-! ### Concrete Positive and Negative Witnesses on `EuclideanSpace ℝ (Fin 3)` -/

section Witnesses

open TemperedDistribution

private lemma integral_schwartz_lineDerivOp_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (φ : 𝓢(E, ℂ)) (v : E) :
    ∫ x : E, (∂_{v} φ) x = 0 := by
  have h0 : ∫ x : E, (∂_{v} φ) x = 𝓕 (⇑(∂_{v} φ : 𝓢(E, ℂ))) 0 := by
    rw [Real.fourier_eq]
    simp
  have h1 : 𝓕 (⇑(∂_{v} φ : 𝓢(E, ℂ))) 0 =
      ((2 * Real.pi * Complex.I) •
        SchwartzMap.smulLeftCLM ℂ (fun x : E ↦ inner ℝ x v) (𝓕 φ)) 0 := by
    rw [← SchwartzMap.fourier_coe (∂_{v} φ), SchwartzMap.fourier_lineDerivOp_eq]
  have htg : (fun x : E ↦ inner ℝ x v).HasTemperateGrowth := by fun_prop
  rw [h0, h1]
  simp [SchwartzMap.smulLeftCLM_apply_apply htg]

/-- **Positive witness on `ℝ³`**: the nontrivial Gaussian Schwartz function `x ↦ exp(-‖x‖²)` lies
in `(freeLaplacian (EuclideanSpace ℝ (Fin 3))).domain`, in `H²(ℝ³)`, and in
`\dot{H}^2(ℝ³) ∩ L²(ℝ³)`, with matching `freeLaplacian` and `homogLaplacian`. -/
theorem exists_nontrivial_mem_freeLaplacian_domain_fin3 :
    ∃ (u : EuclideanSpace ℝ (Fin 3) → ℂ)
      (f : (freeLaplacian (EuclideanSpace ℝ (Fin 3))).domain),
      (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) ≠ 0 ∧
      ((f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
        EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume] u ∧
      TemperedDistribution.MemSobolev 2 2
        ((f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
          𝓢'(EuclideanSpace ℝ (Fin 3), ℂ)) ∧
      ∃ (hu : IsHomogeneousH2 u),
        MemLp u 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ∧
        homogLaplacian u hu = freeLaplacian (EuclideanSpace ℝ (Fin 3)) f := by
  let E := EuclideanSpace ℝ (Fin 3)
  let φ : 𝓢(E, ℂ) := SchwartzMap.gaussian (V := E) (b := 1) (by norm_num)
  let fLp : Lp ℂ 2 (volume : Measure E) := φ.toLp 2 (volume : Measure E)
  have hf_dom : fLp ∈ (freeLaplacian E).domain := schwartz_mem_freeLaplacian_domain φ
  have hf_ne : fLp ≠ 0 := by
    intro h0
    have hae : (φ : E → ℂ) =ᵐ[volume] (0 : E → ℂ) := by
      filter_upwards [φ.coeFn_toLp 2 volume, Lp.coeFn_zero ℂ 2 (volume : Measure E),
        Lp.ext_iff.mp h0] with x h1 h2 h3
      rw [← h1, h3, h2]
    have hzero := congrFun
      ((Continuous.ae_eq_iff_eq (volume : Measure E) φ.continuous continuous_zero).mp hae) 0
    have hval : φ 0 = 1 := by simp [φ]
    rw [hval] at hzero
    exact one_ne_zero hzero
  have hu_h2 : IsHomogeneousH2 (φ : E → ℂ) := isHomogeneousH2_of_schwartz φ
  have hu_mem2 : MemLp (φ : E → ℂ) 2 (volume : Measure E) := φ.memLp 2 volume
  refine ⟨(φ : E → ℂ), ⟨fLp, hf_dom⟩, hf_ne, φ.coeFn_toLp 2 volume,
    (mem_freeLaplacian_domain_iff_memSobolev fLp).mp hf_dom, hu_h2, hu_mem2, ?_⟩
  exact homogLaplacian_eq_freeLaplacian hu_h2 hu_mem2 hf_dom

/-- **Separation witness on `ℝ³`**: the constant function `1` belongs to `\dot{H}^2(ℝ³)` (since
`1 ∈ C_b`, `∇ 1 = 0 ∈ L²`, and `Δ 1 = 0 ∈ L²`). -/
theorem isHomogeneousH2_const_one_fin3 :
    IsHomogeneousH2 (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℂ)) := by
  let E := EuclideanSpace ℝ (Fin 3)
  have hcb : Continuous (fun _ : E ↦ (1 : ℂ)) ∧ ∃ C : ℝ, ∀ x : E, ‖(1 : ℂ)‖ ≤ C :=
    ⟨continuous_const, 1, fun _ ↦ by simp⟩
  refine ⟨hcb, fun v ↦ ⟨0, ?_⟩, ⟨0, ?_⟩⟩
  · ext φ
    simp only [TemperedDistribution.lineDerivOp_apply_apply,
      boundedContToTemperedDistribution_apply, neg_apply, mul_one, integral_neg,
      integral_schwartz_lineDerivOp_eq_zero, neg_zero, Lp.toTemperedDistribution_zero, zero_apply]
  · ext φ
    simp only [TemperedDistribution.laplacian_apply_apply, boundedContToTemperedDistribution_apply,
      mul_one, Lp.toTemperedDistribution_zero, zero_apply]
    have hsum : Δ φ = ∑ i : Fin 3, ∂_{(EuclideanSpace.basisFun (Fin 3) ℝ i)}
        (∂_{(EuclideanSpace.basisFun (Fin 3) ℝ i)} φ) :=
      SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ) φ
    rw [hsum]
    simp only [sum_apply]
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ (∂_{(EuclideanSpace.basisFun (Fin 3) ℝ i)}
      (∂_{(EuclideanSpace.basisFun (Fin 3) ℝ i)} φ)).integrable]
    exact Finset.sum_eq_zero fun i _ ↦ integral_schwartz_lineDerivOp_eq_zero _ _

/-- On `EuclideanSpace ℝ (Fin 3)`, `homogLaplacian` sends the constant function `1` to `0`. -/
theorem homogLaplacian_const_one_fin3 :
    homogLaplacian (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℂ)) isHomogeneousH2_const_one_fin3 =
      0 := by
  refine homogLaplacian_eq_of_toTemperedDistribution_eq isHomogeneousH2_const_one_fin3 ?_
  ext φ
  simp only [TemperedDistribution.laplacian_apply_apply, boundedContToTemperedDistribution_apply,
    mul_one, Lp.toTemperedDistribution_zero, zero_apply]
  have hsum : Δ φ = ∑ i : Fin 3, ∂_{(EuclideanSpace.basisFun (Fin 3) ℝ i)}
      (∂_{(EuclideanSpace.basisFun (Fin 3) ℝ i)} φ) :=
    SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ) φ
  rw [hsum]
  simp only [sum_apply]
  rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
    (∂_{(EuclideanSpace.basisFun (Fin 3) ℝ i)}
      (∂_{(EuclideanSpace.basisFun (Fin 3) ℝ i)} φ)).integrable]
  exact Finset.sum_eq_zero fun i _ ↦ integral_schwartz_lineDerivOp_eq_zero _ _

/-- **Strict inclusion witness (`\dot{H}^2(ℝ³) ⊈ H²(ℝ³)`)**: the constant function `1` does not
belong to `L²(ℝ³)`. -/
theorem not_memLp_const_one_fin3 :
    ¬ MemLp (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℂ)) 2
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
  intro hmem
  rw [memLp_const_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)] at hmem
  rcases hmem with h0 | hfin
  · exact one_ne_zero h0
  · simp at hfin

/-- **Non-tautology witness (`C_b(ℝ³) ⊈ \dot{H}^2(ℝ³)`)**: the bounded continuous plane wave
`x ↦ exp(i ⟪x, e₀⟫)` does not belong to `\dot{H}^2(ℝ³)`. -/
theorem exists_boundedCont_not_isHomogeneousH2_fin3 :
    ∃ u : EuclideanSpace ℝ (Fin 3) → ℂ,
      (Continuous u ∧ ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), ‖u x‖ ≤ C) ∧
      ¬ IsHomogeneousH2 u := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let u : EuclideanSpace ℝ (Fin 3) → ℂ := fun x ↦ Complex.exp (Complex.I * (inner ℝ x e₀ : ℂ))
  have hnorm_u : ∀ x : EuclideanSpace ℝ (Fin 3), ‖u x‖ = 1 := fun x ↦ by
    dsimp only [u]
    rw [show Complex.I * (inner ℝ x e₀ : ℂ) = ((inner ℝ x e₀ : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I]
  have hcb : Continuous u ∧ ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), ‖u x‖ ≤ C :=
    ⟨by fun_prop, 1, fun x ↦ (hnorm_u x).le⟩
  refine ⟨u, hcb, fun hu ↦ ?_⟩
  obtain ⟨g, hg⟩ := hu.exists_lineDeriv e₀
  have hdu :
      ∀ φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
        (g : 𝓢'(EuclideanSpace ℝ (Fin 3), ℂ)) φ =
          ∫ x : EuclideanSpace ℝ (Fin 3), φ x * (Complex.I * u x) := fun φ ↦ by
    rw [← hg, TemperedDistribution.lineDerivOp_apply_apply, boundedContToTemperedDistribution_apply]
    simp only [neg_apply, neg_mul, integral_neg]
    have hline : ∀ x : EuclideanSpace ℝ (Fin 3), HasLineDerivAt ℝ u (Complex.I * u x) x e₀ :=
      fun x ↦ by
        have he₀ : inner ℝ e₀ e₀ = 1 := by
          rw [real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0,
            one_pow]
        have hlin : ∀ t : ℝ,
            Complex.I * (inner ℝ (x + t • e₀) e₀ : ℂ) =
              Complex.I * ((inner ℝ x e₀ : ℂ) + (t : ℂ)) := fun t ↦ by
          rw [inner_add_left, real_inner_smul_left, he₀, mul_one, Complex.ofReal_add]
        have hd0 :
            HasDerivAt (fun t : ℝ ↦ Complex.I * ((inner ℝ x e₀ : ℂ) + (t : ℂ))) Complex.I 0 := by
          have hd := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add
            (inner ℝ x e₀ : ℂ)).const_mul Complex.I
          simpa using hd
        have hexp := hd0.cexp
        change HasDerivAt (fun t : ℝ ↦ u (x + t • e₀)) (Complex.I * u x) 0
        dsimp only [u]
        simp_rw [hlin]
        simpa [mul_comm (Complex.exp _) Complex.I] using hexp
    have hi1 : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ (Complex.I * u x) * φ x) volume := by
      refine (φ.integrable.norm.const_mul 1).mono'
        ((continuous_const.mul hcb.1).aestronglyMeasurable.mul
          φ.continuous.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
      simp [hnorm_u x]
    have hi2 :
        Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ u x * (∂_{e₀} φ) x) volume := by
      refine ((∂_{e₀} φ).integrable.norm.const_mul 1).mono'
        (hcb.1.aestronglyMeasurable.mul
          (∂_{e₀} φ).continuous.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
      simp [hnorm_u x]
    have hi3 : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ u x * φ x) volume := by
      simpa only [mul_comm] using integrable_schwartz_mul_of_bounded hcb φ
    have hibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℂ) (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
      hi1 hi2 hi3 (fun x _ ↦ hline x)
      (fun x _ ↦ (φ.smooth 1).differentiable one_ne_zero x |>.hasFDerivAt.hasLineDerivAt e₀)
    change -∫ x : EuclideanSpace ℝ (Fin 3), (∂_{e₀} φ) x * u x = _
    simp_rw [mul_comm ((∂_{e₀} φ) _) (u _)]
    change -∫ x : EuclideanSpace ℝ (Fin 3), (ContinuousLinearMap.mul ℝ ℂ) (u x) ((∂_{e₀} φ) x) = _
    rw [hibp, neg_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change (ContinuousLinearMap.mul ℝ ℂ) (Complex.I * u x) (φ x) = _
    simp only [ContinuousLinearMap.mul_apply']
    ring
  have hloc : LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ Complex.I * u x) volume :=
    (continuous_const.mul hcb.1).locallyIntegrable
  have hae : (g : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin 3) ↦ Complex.I * u x := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq g hloc fun φ ↦ ?_
    rw [hdu φ]
    simp [smul_eq_mul]
  have hmem_iu : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ Complex.I * u x) 2 volume :=
    (Lp.memLp g).ae_eq hae
  have hmem_one : MemLp (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) 2 volume := by
    refine hmem_iu.norm.ae_eq (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Complex.norm_I, one_mul, hnorm_u x]
  rw [memLp_const_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)] at hmem_one
  rcases hmem_one with h0 | hfin
  · exact one_ne_zero h0
  · simp at hfin

end Witnesses

end MeasureTheory

