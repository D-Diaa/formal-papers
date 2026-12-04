module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Uniformly Local Lebesgue Spaces and Vanishing-at-Infinity Subspaces

This module defines Kato's uniformly local Lebesgue extended seminorm and membership class
(`PaperLib.MeasureTheory.eUlocLpNorm`, `PaperLib.MeasureTheory.MemUlocLp`,
`PaperLib.MeasureTheory.ulocLpSubmodule`) together with their vanishing-at-infinity counterparts
(`PaperLib.MeasureTheory.MemVanishingUlocLp`, `PaperLib.MeasureTheory.vanishingUlocLpSubmodule`)
on pseudometric measure spaces, and develops their algebraic, order, embedding, Hölder,
ball-covering, vanishing, and real-line witness API.

## Main declarations

* `PaperLib.MeasureTheory.eUlocLpNorm`, `PaperLib.MeasureTheory.MemUlocLp`,
  `PaperLib.MeasureTheory.MemVanishingUlocLp`, `PaperLib.MeasureTheory.ulocLpSubmodule`,
  `PaperLib.MeasureTheory.vanishingUlocLpSubmodule`: uniformly local extended `L^p` functional
  `⨆ x : X, eLpNorm f p (μ.restrict (closedBall x R))`, `L^p_uloc` and cocompactly vanishing
  `E̊_p` membership predicates, and `𝕜`-submodules, with `_def`, `le_eUlocLpNorm`,
  `eUlocLpNorm_le_iff`, `@[simp]` `_zero`, `_neg`, `_const_smul`, `_congr_ae`, `_mono_ae`,
  `_mono_radius`, `eUlocLpNorm_add_le`, and algebraic closure rules.
* `PaperLib.MeasureTheory.eUlocLpNorm_le_eLpNorm`, `PaperLib.MeasureTheory.MemUlocLp.of_memLp`,
  `PaperLib.MeasureTheory.eUlocLpNorm_top_eq_eLpNorm_top`,
  `PaperLib.MeasureTheory.MemUlocLp.locallyIntegrable`,
  `PaperLib.MeasureTheory.eUlocLpNorm_smul_le`, `PaperLib.MeasureTheory.eUlocLpNorm_mul_le`,
  `PaperLib.MeasureTheory.eUlocLpNorm_le_of_le_exponent`: global `L^p` and `L^1_loc` embeddings,
  separable `L^∞` coincidence, uniformly local Hölder inequalities, and exponent monotonicity.
* `PaperLib.MeasureTheory.eUlocLpNorm_le_of_ball_cover`,
  `PaperLib.MeasureTheory.MemUlocLp.of_ball_cover`,
  `PaperLib.MeasureTheory.MemVanishingUlocLp.of_ball_cover`,
  `PaperLib.MeasureTheory.exists_eUlocLpNorm_le_of_proper_normed`,
  `PaperLib.MeasureTheory.memUlocLp_iff_of_pos_radius`,
  `PaperLib.MeasureTheory.memVanishingUlocLp_iff_of_pos_radius`: finite ball-covering radius
  comparison for `1 ≤ p` and scale independence across positive radii on proper seminormed
  additive groups.
* `PaperLib.MeasureTheory.MemVanishingUlocLp.of_hasCompactSupport`,
  `PaperLib.MeasureTheory.MemVanishingUlocLp.of_memLp`: vanishing at infinity on proper
  pseudometric spaces for compactly supported `L^p` functions and global `L^p` functions
  (`0 < p < ⊤`).
* `PaperLib.MeasureTheory.memUlocLp_const_one_real`,
  `PaperLib.MeasureTheory.not_memLp_const_one_real`,
  `PaperLib.MeasureTheory.not_memVanishingUlocLp_const_one_real`,
  `PaperLib.MeasureTheory.memVanishingUlocLp_indicator_Icc_real`,
  `PaperLib.MeasureTheory.not_memUlocLp_inv_abs_one_real`: explicit separation and singularity
  witnesses on `ℝ`.
-/

public section

open Filter Metric Set TopologicalSpace _root_.MeasureTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Extended Seminorms, Function Classes, and Submodules
(`def:uloc-space`, `prop:uloc-basic`, `prop:uloc-minkowski`) -/

section Definitions

variable {X F F' : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [TopologicalSpace F] [ENorm F] [TopologicalSpace F'] [ENorm F']
  {μ : Measure X} {R R₁ R₂ : ℝ} {p : ℝ≥0∞} {f f₁ f₂ : X → F} {g : X → F'} {C : ℝ≥0∞}

/-- The *uniformly local extended `L^p` functional* of `f : X → F` at radius `R` with respect to
`μ`: the supremum of `eLpNorm f p (μ.restrict (Metric.closedBall x R))` over all centers `x : X`. -/
@[expose] noncomputable def eUlocLpNorm (μ : Measure X) (R : ℝ) (p : ℝ≥0∞) (f : X → F) :
    ℝ≥0∞ :=
  ⨆ x : X, eLpNorm f p (μ.restrict (Metric.closedBall x R))

/-- A map `f : X → F` *belongs to the uniformly local Lebesgue class* `L^p_uloc(X, F; μ, R)` if `f`
is `μ`-almost everywhere strongly measurable and `eUlocLpNorm μ R p f < ⊤`. -/
@[expose] def MemUlocLp (μ : Measure X) (R : ℝ) (p : ℝ≥0∞) (f : X → F) : Prop :=
  AEStronglyMeasurable f μ ∧ eUlocLpNorm μ R p f < ⊤

/-- A map `f : X → F` *belongs to the vanishing uniformly local Lebesgue class* `E̊_p(X, F; μ, R)`
if `MemUlocLp μ R p f` holds and `x ↦ eLpNorm f p (μ.restrict (Metric.closedBall x R))` converges
to `0` along `Filter.cocompact X`. -/
@[expose] def MemVanishingUlocLp (μ : Measure X) (R : ℝ) (p : ℝ≥0∞) (f : X → F) : Prop :=
  MemUlocLp μ R p f ∧
    Filter.Tendsto (fun x : X ↦ eLpNorm f p (μ.restrict (Metric.closedBall x R)))
      (Filter.cocompact X) (nhds 0)

theorem eUlocLpNorm_def (μ : Measure X) (R : ℝ) (p : ℝ≥0∞) (f : X → F) :
    eUlocLpNorm μ R p f = ⨆ x : X, eLpNorm f p (μ.restrict (closedBall x R)) := rfl

theorem memUlocLp_def (μ : Measure X) (R : ℝ) (p : ℝ≥0∞) (f : X → F) :
    MemUlocLp μ R p f = (AEStronglyMeasurable f μ ∧ eUlocLpNorm μ R p f < ⊤) := rfl

theorem memUlocLp_iff :
    MemUlocLp μ R p f ↔ AEStronglyMeasurable f μ ∧ eUlocLpNorm μ R p f < ⊤ := Iff.rfl

theorem memVanishingUlocLp_def (μ : Measure X) (R : ℝ) (p : ℝ≥0∞) (f : X → F) :
    MemVanishingUlocLp μ R p f = (MemUlocLp μ R p f ∧
      Tendsto (fun x : X ↦ eLpNorm f p (μ.restrict (closedBall x R))) (cocompact X) (𝓝 0)) := rfl

theorem memVanishingUlocLp_iff :
    MemVanishingUlocLp μ R p f ↔ MemUlocLp μ R p f ∧
      Tendsto (fun x : X ↦ eLpNorm f p (μ.restrict (closedBall x R))) (cocompact X) (𝓝 0) :=
  Iff.rfl

/-- Introduction bound for `eUlocLpNorm` on the closed ball centered at `x`. -/
theorem le_eUlocLpNorm (x : X) :
    eLpNorm f p (μ.restrict (closedBall x R)) ≤ eUlocLpNorm μ R p f :=
  le_iSup (fun y : X ↦ eLpNorm f p (μ.restrict (closedBall y R))) x

/-- Universal upper-bound characterization of `eUlocLpNorm`. -/
theorem eUlocLpNorm_le_iff :
    eUlocLpNorm μ R p f ≤ C ↔ ∀ x : X, eLpNorm f p (μ.restrict (closedBall x R)) ≤ C :=
  iSup_le_iff

/-- Extraction of `AEStronglyMeasurable` from `MemUlocLp`. -/
theorem MemUlocLp.aestronglyMeasurable (hf : MemUlocLp μ R p f) : AEStronglyMeasurable f μ := hf.1

/-- Extraction of finiteness of `eUlocLpNorm` from `MemUlocLp`. -/
theorem MemUlocLp.eUlocLpNorm_lt_top (hf : MemUlocLp μ R p f) : eUlocLpNorm μ R p f < ⊤ := hf.2

/-- Non-top form of `MemUlocLp.eUlocLpNorm_lt_top`. -/
theorem MemUlocLp.eUlocLpNorm_ne_top (hf : MemUlocLp μ R p f) : eUlocLpNorm μ R p f ≠ ⊤ := hf.2.ne

/-- Every `MemUlocLp μ R p f` map belongs to `MemLp` on each closed ball of radius `R`. -/
theorem MemUlocLp.memLp_closedBall (hf : MemUlocLp μ R p f) (x : X) :
    MemLp f p (μ.restrict (closedBall x R)) := (le_eUlocLpNorm x).trans_lt hf.2

/-- Extraction of `MemUlocLp` from `MemVanishingUlocLp`. -/
theorem MemVanishingUlocLp.memUlocLp (hf : MemVanishingUlocLp μ R p f) : MemUlocLp μ R p f := hf.1

/-- Extraction of cocompact vanishing from `MemVanishingUlocLp`. -/
theorem MemVanishingUlocLp.tendsto_cocompact (hf : MemVanishingUlocLp μ R p f) :
    Tendsto (fun x : X ↦ eLpNorm f p (μ.restrict (closedBall x R))) (cocompact X) (𝓝 0) := hf.2

@[simp, grind =]
theorem eUlocLpNorm_measure_zero (R : ℝ) (p : ℝ≥0∞) (f : X → F) :
    eUlocLpNorm (0 : Measure X) R p f = 0 := by simp [eUlocLpNorm_def]

@[simp]
theorem memUlocLp_measure_zero (R : ℝ) (p : ℝ≥0∞) (f : X → F) :
    MemUlocLp (0 : Measure X) R p f := ⟨aestronglyMeasurable_zero_measure f, by simp⟩

@[simp]
theorem memVanishingUlocLp_measure_zero (R : ℝ) (p : ℝ≥0∞) (f : X → F) :
    MemVanishingUlocLp (0 : Measure X) R p f :=
  ⟨memUlocLp_measure_zero R p f, by simp [tendsto_const_nhds]⟩

/-- Pointwise `μ`-a.e. extended-norm monotonicity of `eUlocLpNorm`. -/
theorem eUlocLpNorm_mono_ae (hf : AEStronglyMeasurable f μ) (h : ∀ᵐ y ∂μ, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    eUlocLpNorm μ R p f ≤ eUlocLpNorm μ R p g :=
  eUlocLpNorm_le_iff.mpr fun x ↦
    (eLpNorm_mono_eNorm_ae hf.restrict (ae_restrict_of_ae h)).trans (le_eUlocLpNorm x)

/-- Pointwise `μ`-a.e. domination preserves `MemUlocLp`. -/
theorem MemUlocLp.mono_ae (hg : MemUlocLp μ R p g) (hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ y ∂μ, ‖f y‖ₑ ≤ ‖g y‖ₑ) : MemUlocLp μ R p f :=
  ⟨hf, (eUlocLpNorm_mono_ae hf h).trans_lt hg.2⟩

/-- Pointwise `μ`-a.e. domination preserves `MemVanishingUlocLp`. -/
theorem MemVanishingUlocLp.mono_ae (hg : MemVanishingUlocLp μ R p g)
    (hf : AEStronglyMeasurable f μ) (h : ∀ᵐ y ∂μ, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    MemVanishingUlocLp μ R p f :=
  ⟨hg.1.mono_ae hf h, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg.2
    (fun _ ↦ zero_le) (fun _ ↦ eLpNorm_mono_eNorm_ae hf.restrict (ae_restrict_of_ae h))⟩

/-- `μ`-a.e. congruence of `eUlocLpNorm`. -/
theorem eUlocLpNorm_congr_ae (h : f₁ =ᵐ[μ] f₂) : eUlocLpNorm μ R p f₁ = eUlocLpNorm μ R p f₂ :=
  iSup_congr fun _ ↦ eLpNorm_congr_ae (ae_restrict_of_ae h)

/-- `μ`-a.e. congruence of `MemUlocLp`. -/
theorem MemUlocLp.congr_ae (hf₁ : MemUlocLp μ R p f₁) (h : f₁ =ᵐ[μ] f₂) : MemUlocLp μ R p f₂ :=
  ⟨hf₁.1.congr h, eUlocLpNorm_congr_ae h ▸ hf₁.2⟩

/-- `μ`-a.e. equivalence of `MemUlocLp`. -/
theorem memUlocLp_congr_ae (h : f₁ =ᵐ[μ] f₂) : MemUlocLp μ R p f₁ ↔ MemUlocLp μ R p f₂ :=
  ⟨fun hf ↦ hf.congr_ae h, fun hf ↦ hf.congr_ae h.symm⟩

/-- `μ`-a.e. congruence of `MemVanishingUlocLp`. -/
theorem MemVanishingUlocLp.congr_ae (hf₁ : MemVanishingUlocLp μ R p f₁) (h : f₁ =ᵐ[μ] f₂) :
    MemVanishingUlocLp μ R p f₂ :=
  ⟨hf₁.1.congr_ae h, hf₁.2.congr fun _ ↦ eLpNorm_congr_ae (ae_restrict_of_ae h)⟩

/-- `μ`-a.e. equivalence of `MemVanishingUlocLp`. -/
theorem memVanishingUlocLp_congr_ae (h : f₁ =ᵐ[μ] f₂) :
    MemVanishingUlocLp μ R p f₁ ↔ MemVanishingUlocLp μ R p f₂ :=
  ⟨fun hf ↦ hf.congr_ae h, fun hf ↦ hf.congr_ae h.symm⟩

/-- Radius monotonicity of `eUlocLpNorm` (`R₁ ≤ R₂`). -/
theorem eUlocLpNorm_mono_radius (hR : R₁ ≤ R₂) (μ : Measure X) (p : ℝ≥0∞) (f : X → F) :
    eUlocLpNorm μ R₁ p f ≤ eUlocLpNorm μ R₂ p f :=
  eUlocLpNorm_le_iff.mpr fun x ↦
    (eLpNorm_mono_measure f (Measure.restrict_mono (closedBall_subset_closedBall hR) le_rfl)).trans
      (le_eUlocLpNorm x)

/-- Decreasing the radius preserves `MemUlocLp`. -/
theorem MemUlocLp.mono_radius (hR : R₁ ≤ R₂) (hf : MemUlocLp μ R₂ p f) : MemUlocLp μ R₁ p f :=
  ⟨hf.1, (eUlocLpNorm_mono_radius hR μ p f).trans_lt hf.2⟩

/-- Decreasing the radius preserves `MemVanishingUlocLp`. -/
theorem MemVanishingUlocLp.mono_radius (hR : R₁ ≤ R₂) (hf : MemVanishingUlocLp μ R₂ p f) :
    MemVanishingUlocLp μ R₁ p f :=
  ⟨hf.1.mono_radius hR, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf.2
    (fun _ ↦ zero_le)
    (fun _ ↦ eLpNorm_mono_measure f
      (Measure.restrict_mono (closedBall_subset_closedBall hR) le_rfl))⟩

end Definitions

section AlgebraicStructure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {R : ℝ} {p : ℝ≥0∞}

section ESeminormedAddMonoid

variable {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G]

@[simp, grind =]
theorem eUlocLpNorm_zero (μ : Measure X) (R : ℝ) (p : ℝ≥0∞) :
    eUlocLpNorm μ R p (0 : X → G) = 0 := by simp [eUlocLpNorm_def]

@[simp]
theorem memUlocLp_zero (μ : Measure X) (R : ℝ) (p : ℝ≥0∞) :
    MemUlocLp μ R p (0 : X → G) := ⟨aestronglyMeasurable_zero, by simp⟩

@[simp]
theorem memVanishingUlocLp_zero (μ : Measure X) (R : ℝ) (p : ℝ≥0∞) :
    MemVanishingUlocLp μ R p (0 : X → G) := ⟨memUlocLp_zero μ R p, by simp [tendsto_const_nhds]⟩

section ContinuousAdd

variable [ContinuousAdd G]

/-- Minkowski triangle inequality for `eUlocLpNorm` (`1 ≤ p`). -/
theorem eUlocLpNorm_add_le (hp : 1 ≤ p) (μ : Measure X) (R : ℝ) (f g : X → G) :
    eUlocLpNorm μ R p (f + g) ≤ eUlocLpNorm μ R p f + eUlocLpNorm μ R p g :=
  eUlocLpNorm_le_iff.mpr fun x ↦
    (eLpNorm_add_le hp).trans (add_le_add (le_eUlocLpNorm x) (le_eUlocLpNorm x))

/-- Quasi-triangle inequality for `eUlocLpNorm` across all exponents `p : ℝ≥0∞`. -/
theorem eUlocLpNorm_add_le' (μ : Measure X) (R : ℝ) (p : ℝ≥0∞) (f g : X → G) :
    eUlocLpNorm μ R p (f + g) ≤
      ENNReal.LpAddConst p * (eUlocLpNorm μ R p f + eUlocLpNorm μ R p g) :=
  eUlocLpNorm_le_iff.mpr fun x ↦
    (eLpNorm_add_le' p).trans
      (mul_le_mul_right (add_le_add (le_eUlocLpNorm x) (le_eUlocLpNorm x)) _)

/-- Finite-sum Minkowski inequality for `eUlocLpNorm` (`1 ≤ p`). -/
theorem eUlocLpNorm_sum_le {H : Type*} [TopologicalSpace H] [ESeminormedAddCommMonoid H]
    [ContinuousAdd H] {ι : Type*} (hp : 1 ≤ p) (μ : Measure X) (R : ℝ) (s : Finset ι)
    (f : ι → X → H) :
    eUlocLpNorm μ R p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, eUlocLpNorm μ R p (f i) :=
  eUlocLpNorm_le_iff.mpr fun x ↦
    (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun _ _ ↦ le_eUlocLpNorm x)

/-- Closure of `MemUlocLp` under addition across all exponents `p : ℝ≥0∞`. -/
theorem MemUlocLp.add {f g : X → G} (hf : MemUlocLp μ R p f) (hg : MemUlocLp μ R p g) :
    MemUlocLp μ R p (f + g) :=
  ⟨hf.1.add hg.1, (eUlocLpNorm_add_le' μ R p f g).trans_lt
    (ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top p) (ENNReal.add_lt_top.mpr ⟨hf.2, hg.2⟩))⟩

/-- Closure of `MemVanishingUlocLp` under addition across all exponents `p : ℝ≥0∞`. -/
theorem MemVanishingUlocLp.add {f g : X → G} (hf : MemVanishingUlocLp μ R p f)
    (hg : MemVanishingUlocLp μ R p g) : MemVanishingUlocLp μ R p (f + g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  have hsum : Tendsto (fun x : X ↦ ENNReal.LpAddConst p *
      (eLpNorm f p (μ.restrict (closedBall x R)) +
        eLpNorm g p (μ.restrict (closedBall x R)))) (cocompact X) (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      ENNReal.Tendsto.const_mul (hf.2.add hg.2) (.inr (ENNReal.LpAddConst_lt_top p).ne)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) (fun _ ↦ eLpNorm_add_le' p)

end ContinuousAdd

end ESeminormedAddMonoid

section NormedGroup

variable {G : Type*} [NormedAddCommGroup G]

@[simp, grind =]
theorem eUlocLpNorm_neg (μ : Measure X) (R : ℝ) (p : ℝ≥0∞) (f : X → G) :
    eUlocLpNorm μ R p (-f) = eUlocLpNorm μ R p f := by simp [eUlocLpNorm_def]

/-- Closure of `MemUlocLp` under negation. -/
theorem MemUlocLp.neg {f : X → G} (hf : MemUlocLp μ R p f) : MemUlocLp μ R p (-f) :=
  ⟨hf.1.neg, by simpa using hf.2⟩

@[simp, grind =]
theorem memUlocLp_neg_iff {f : X → G} : MemUlocLp μ R p (-f) ↔ MemUlocLp μ R p f :=
  ⟨fun h ↦ neg_neg f ▸ h.neg, MemUlocLp.neg⟩

/-- Closure of `MemVanishingUlocLp` under negation. -/
theorem MemVanishingUlocLp.neg {f : X → G} (hf : MemVanishingUlocLp μ R p f) :
    MemVanishingUlocLp μ R p (-f) := ⟨hf.1.neg, by simpa only [eLpNorm_neg] using hf.2⟩

@[simp, grind =]
theorem memVanishingUlocLp_neg_iff {f : X → G} :
    MemVanishingUlocLp μ R p (-f) ↔ MemVanishingUlocLp μ R p f :=
  ⟨fun h ↦ neg_neg f ▸ h.neg, MemVanishingUlocLp.neg⟩

/-- Subadditivity of `eUlocLpNorm` under subtraction (`1 ≤ p`). -/
theorem eUlocLpNorm_sub_le (hp : 1 ≤ p) (μ : Measure X) (R : ℝ) (f g : X → G) :
    eUlocLpNorm μ R p (f - g) ≤ eUlocLpNorm μ R p f + eUlocLpNorm μ R p g := by
  simpa only [sub_eq_add_neg, eUlocLpNorm_neg] using eUlocLpNorm_add_le hp μ R f (-g)

/-- Closure of `MemUlocLp` under subtraction. -/
theorem MemUlocLp.sub {f g : X → G} (hf : MemUlocLp μ R p f) (hg : MemUlocLp μ R p g) :
    MemUlocLp μ R p (f - g) := by simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Closure of `MemVanishingUlocLp` under subtraction. -/
theorem MemVanishingUlocLp.sub {f g : X → G} (hf : MemVanishingUlocLp μ R p f)
    (hg : MemVanishingUlocLp μ R p g) : MemVanishingUlocLp μ R p (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Upper bound on `eUlocLpNorm` under bounded scalar multiplication. -/
theorem eUlocLpNorm_const_smul_le {𝕜 : Type*} [NormedRing 𝕜] [MulActionWithZero 𝕜 G]
    [IsBoundedSMul 𝕜 G] (μ : Measure X) (R : ℝ) (p : ℝ≥0∞) (c : 𝕜) (f : X → G) :
    eUlocLpNorm μ R p (c • f) ≤ ‖c‖ₑ * eUlocLpNorm μ R p f :=
  eUlocLpNorm_le_iff.mpr fun x ↦
    eLpNorm_const_smul_le.trans (mul_le_mul_right (le_eUlocLpNorm x) _)

/-- Exact positive homogeneity of `eUlocLpNorm` over a normed division ring. -/
@[simp, grind =]
theorem eUlocLpNorm_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 G] [NormSMulClass 𝕜 G]
    (μ : Measure X) (R : ℝ) (p : ℝ≥0∞) (c : 𝕜) (f : X → G) :
    eUlocLpNorm μ R p (c • f) = ‖c‖ₑ * eUlocLpNorm μ R p f := by
  simp_rw [eUlocLpNorm_def, eLpNorm_const_smul, ENNReal.mul_iSup]

/-- Closure of `MemUlocLp` under bounded scalar multiplication. -/
theorem MemUlocLp.const_smul {𝕜 : Type*} [NormedRing 𝕜] [MulActionWithZero 𝕜 G]
    [IsBoundedSMul 𝕜 G] {f : X → G} (hf : MemUlocLp μ R p f) (c : 𝕜) : MemUlocLp μ R p (c • f) :=
  ⟨hf.1.const_smul c,
    (eUlocLpNorm_const_smul_le μ R p c f).trans_lt (ENNReal.mul_lt_top eNorm_lt_top hf.2)⟩

/-- Closure of `MemVanishingUlocLp` under bounded scalar multiplication. -/
theorem MemVanishingUlocLp.const_smul {𝕜 : Type*} [NormedRing 𝕜] [MulActionWithZero 𝕜 G]
    [IsBoundedSMul 𝕜 G] {f : X → G} (hf : MemVanishingUlocLp μ R p f) (c : 𝕜) :
    MemVanishingUlocLp μ R p (c • f) := by
  refine ⟨hf.1.const_smul c, ?_⟩
  have hmul : Tendsto (fun x : X ↦ ‖c‖ₑ * eLpNorm f p (μ.restrict (closedBall x R)))
      (cocompact X) (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hf.2 (.inr eNorm_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
    (fun _ ↦ zero_le) (fun _ ↦ eLpNorm_const_smul_le)

/-- The uniformly local Lebesgue space `L^p_uloc(X, G; μ, R)` as a `𝕜`-submodule of `X → G`. -/
@[expose] def ulocLpSubmodule (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 G] [IsBoundedSMul 𝕜 G]
    (μ : Measure X) (R : ℝ) (p : ℝ≥0∞) : Submodule 𝕜 (X → G) where
  carrier := {f | MemUlocLp μ R p f}
  zero_mem' := memUlocLp_zero μ R p
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

@[simp, grind =]
theorem mem_ulocLpSubmodule_iff {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 G] [IsBoundedSMul 𝕜 G]
    (μ : Measure X) (R : ℝ) (p : ℝ≥0∞) {f : X → G} :
    f ∈ ulocLpSubmodule 𝕜 μ R p ↔ MemUlocLp μ R p f := Iff.rfl

/-- The vanishing uniformly local space `E̊_p(X, G; μ, R)` as a `𝕜`-submodule of `X → G`. -/
@[expose] def vanishingUlocLpSubmodule (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 G] [IsBoundedSMul 𝕜 G]
    (μ : Measure X) (R : ℝ) (p : ℝ≥0∞) : Submodule 𝕜 (X → G) where
  carrier := {f | MemVanishingUlocLp μ R p f}
  zero_mem' := memVanishingUlocLp_zero μ R p
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

@[simp, grind =]
theorem mem_vanishingUlocLpSubmodule_iff {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 G]
    [IsBoundedSMul 𝕜 G] (μ : Measure X) (R : ℝ) (p : ℝ≥0∞) {f : X → G} :
    f ∈ vanishingUlocLpSubmodule 𝕜 μ R p ↔ MemVanishingUlocLp μ R p f := Iff.rfl

end NormedGroup

end AlgebraicStructure

/-! ### 2. Global Embeddings, Hölder Inequality, and Exponent Monotonicity
(`prop:uloc-global-embedding`, `thm:uloc-holder`, `prop:uloc-exponent-mono`) -/

section EmbeddingsAndHolder

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {R : ℝ}

section GlobalEmbedding

variable {F : Type*} [TopologicalSpace F] [ENorm F] {p : ℝ≥0∞} {f : X → F}

/-- The uniformly local `L^p` functional is bounded above by the global `L^p` functional. -/
theorem eUlocLpNorm_le_eLpNorm (μ : Measure X) (R : ℝ) (p : ℝ≥0∞) (f : X → F) :
    eUlocLpNorm μ R p f ≤ eLpNorm f p μ :=
  eUlocLpNorm_le_iff.mpr fun _ ↦ eLpNorm_mono_measure f Measure.restrict_le_self

/-- Global `L^p` membership implies uniformly local `L^p` membership (`L^p ↪ L^p_uloc`). -/
theorem MemUlocLp.of_memLp (hf : MemLp f p μ) : MemUlocLp μ R p f :=
  ⟨hf.aestronglyMeasurable, (eUlocLpNorm_le_eLpNorm μ R p f).trans_lt hf.eLpNorm_lt_top⟩

/-- On a separable pseudometric space at any positive radius `0 < R`, the `p = ⊤` uniformly local
functional of a `μ`-a.e. strongly measurable map coincides with the global `L^∞` functional. -/
theorem eUlocLpNorm_top_eq_eLpNorm_top [SeparableSpace X] (hR : 0 < R)
    (hf : AEStronglyMeasurable f μ) : eUlocLpNorm μ R ⊤ f = eLpNorm f ⊤ μ := by
  refine le_antisymm (eUlocLpNorm_le_eLpNorm μ R ⊤ f) ?_
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [Subsingleton.elim μ 0]
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq X
  have hcover : (univ : Set X) = ⋃ n : ℕ, closedBall (u n) R := by
    ext y
    simp only [mem_univ, mem_iUnion, mem_closedBall, true_iff]
    obtain ⟨n, hn⟩ := Metric.mem_closure_range_iff.mp (hu.closure_eq ▸ mem_univ y) R hR
    exact ⟨n, hn.le⟩
  have hae : ∀ᵐ y ∂μ, ‖f y‖ₑ ≤ eUlocLpNorm μ R ⊤ f := by
    suffices ∀ᵐ y ∂μ.restrict (⋃ n : ℕ, closedBall (u n) R), ‖f y‖ₑ ≤ eUlocLpNorm μ R ⊤ f by
      rwa [← hcover, Measure.restrict_univ] at this
    rw [ae_restrict_iUnion_iff]
    exact fun n ↦ (eNorm_ae_le_eLpNormEssSup f _).mono fun _ hy ↦
      hy.trans (eLpNormEssSup_le_eLpNorm_top.trans (le_eUlocLpNorm (u n)))
  rw [eLpNorm_exponent_top hf]
  exact eLpNormEssSup_le_of_ae_eNorm_bound hae

/-- On a separable pseudometric space at any positive radius `0 < R`, `MemUlocLp μ R ⊤ f` is
equivalent to `MemLp f ⊤ μ`. -/
theorem memUlocLp_top_iff_memLp_top [SeparableSpace X] (hR : 0 < R) :
    MemUlocLp μ R ⊤ f ↔ MemLp f ⊤ μ :=
  ⟨fun hf ↦ memLp_iff.mpr (eUlocLpNorm_top_eq_eLpNorm_top hR hf.1 ▸ hf.2), MemUlocLp.of_memLp⟩

/-- Every function in `L^p_uloc(X, G; μ, R)` (`0 < R`, `1 ≤ p`) is locally integrable whenever
closed balls of radius `R` have finite `μ`-measure. -/
theorem MemUlocLp.locallyIntegrable {G : Type*} [TopologicalSpace G] [ContinuousENorm G]
    (hR : 0 < R) (hp : 1 ≤ p) (hμ : ∀ x : X, μ (closedBall x R) ≠ ⊤) {f : X → G}
    (hf : MemUlocLp μ R p f) : LocallyIntegrable f μ := fun x ↦ by
  have : Fact (μ (closedBall x R) < ⊤) := ⟨(hμ x).lt_top⟩
  exact ⟨closedBall x R, closedBall_mem_nhds x hR, (hf.memLp_closedBall x).integrable hp⟩

end GlobalEmbedding

section Holder

variable {𝕜 G : Type*} [NormedRing 𝕜] [NormedAddCommGroup G] [MulActionWithZero 𝕜 G]
  [IsBoundedSMul 𝕜 G] {p q r : ℝ≥0∞}

/-- **Uniformly local Hölder inequality (scalar action)**: for `1 / p + 1 / q = 1 / r`
(`ENNReal.HolderTriple p q r`) and `μ`-a.e. strongly measurable `φ : X → 𝕜` and `f : X → G`,
`eUlocLpNorm μ R r (φ • f) ≤ eUlocLpNorm μ R p φ * eUlocLpNorm μ R q f`. -/
theorem eUlocLpNorm_smul_le [ENNReal.HolderTriple p q r] {φ : X → 𝕜} {f : X → G}
    (hφ : AEStronglyMeasurable φ μ) (hf : AEStronglyMeasurable f μ) :
    eUlocLpNorm μ R r (φ • f) ≤ eUlocLpNorm μ R p φ * eUlocLpNorm μ R q f :=
  eUlocLpNorm_le_iff.mpr fun x ↦
    (eLpNorm_smul_le_mul_eLpNorm hφ.restrict hf.restrict).trans
      (mul_le_mul (le_eUlocLpNorm x) (le_eUlocLpNorm x) zero_le zero_le)

/-- **Uniformly local Hölder inequality (scalar action, `0 < r`)**: for `0 < r` and
`ENNReal.HolderTriple p q r`, no measurability assumptions on `φ` or `f` are needed. -/
theorem eUlocLpNorm_smul_le_of_pos (hr : 0 < r) [ENNReal.HolderTriple p q r]
    (φ : X → 𝕜) (f : X → G) :
    eUlocLpNorm μ R r (φ • f) ≤ eUlocLpNorm μ R p φ * eUlocLpNorm μ R q f :=
  eUlocLpNorm_le_iff.mpr fun x ↦
    (eLpNorm_smul_le_mul_eLpNorm_of_pos hr).trans
      (mul_le_mul (le_eUlocLpNorm x) (le_eUlocLpNorm x) zero_le zero_le)

/-- **Uniformly local Hölder inequality (ring product)**: for `1 / p + 1 / q = 1 / r`
(`ENNReal.HolderTriple p q r`) and `μ`-a.e. strongly measurable `f g : X → 𝕜`,
`eUlocLpNorm μ R r (f * g) ≤ eUlocLpNorm μ R p f * eUlocLpNorm μ R q g`. -/
theorem eUlocLpNorm_mul_le [ENNReal.HolderTriple p q r] {f g : X → 𝕜}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eUlocLpNorm μ R r (f * g) ≤ eUlocLpNorm μ R p f * eUlocLpNorm μ R q g :=
  eUlocLpNorm_smul_le hf hg

/-- **Uniformly local Hölder inequality (ring product, `0 < r`)**: for `0 < r` and
`ENNReal.HolderTriple p q r`, holds without measurability hypotheses on `f` or `g`. -/
theorem eUlocLpNorm_mul_le_of_pos (hr : 0 < r) [ENNReal.HolderTriple p q r] (f g : X → 𝕜) :
    eUlocLpNorm μ R r (f * g) ≤ eUlocLpNorm μ R p f * eUlocLpNorm μ R q g :=
  eUlocLpNorm_smul_le_of_pos hr f g

/-- Hölder closure of `MemUlocLp` under scalar multiplication (`1 / p + 1 / q = 1 / r`). -/
theorem MemUlocLp.smul [ENNReal.HolderTriple p q r] {φ : X → 𝕜} {f : X → G}
    (hφ : MemUlocLp μ R p φ) (hf : MemUlocLp μ R q f) : MemUlocLp μ R r (φ • f) :=
  ⟨hφ.1.smul hf.1, (eUlocLpNorm_smul_le hφ.1 hf.1).trans_lt (ENNReal.mul_lt_top hφ.2 hf.2)⟩

/-- Hölder closure of `MemUlocLp` under ring multiplication (`1 / p + 1 / q = 1 / r`). -/
theorem MemUlocLp.mul [ENNReal.HolderTriple p q r] {f g : X → 𝕜}
    (hf : MemUlocLp μ R p f) (hg : MemUlocLp μ R q g) : MemUlocLp μ R r (f * g) := hf.smul hg

/-- Left ideal-style action of `MemVanishingUlocLp` on `MemUlocLp` under Hölder exponents. -/
theorem MemVanishingUlocLp.smul_right [ENNReal.HolderTriple p q r] {φ : X → 𝕜} {f : X → G}
    (hφ : MemVanishingUlocLp μ R p φ) (hf : MemUlocLp μ R q f) :
    MemVanishingUlocLp μ R r (φ • f) := by
  refine ⟨hφ.1.smul hf, ?_⟩
  have hprod : Tendsto (fun x : X ↦ eLpNorm φ p (μ.restrict (closedBall x R)) *
      eUlocLpNorm μ R q f) (cocompact X) (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hφ.2 (.inr hf.2.ne)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod (fun _ ↦ zero_le)
    fun x ↦ (eLpNorm_smul_le_mul_eLpNorm hφ.1.1.restrict hf.1.restrict).trans
      (mul_le_mul_right (le_eUlocLpNorm x) _)

/-- Right module-ideal action of `MemUlocLp` on `MemVanishingUlocLp` under Hölder exponents. -/
theorem MemVanishingUlocLp.smul_left [ENNReal.HolderTriple p q r] {φ : X → 𝕜} {f : X → G}
    (hφ : MemUlocLp μ R p φ) (hf : MemVanishingUlocLp μ R q f) :
    MemVanishingUlocLp μ R r (φ • f) := by
  refine ⟨hφ.smul hf.1, ?_⟩
  have hprod : Tendsto (fun x : X ↦ eUlocLpNorm μ R p φ *
      eLpNorm f q (μ.restrict (closedBall x R))) (cocompact X) (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hf.2 (.inr hφ.2.ne)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod (fun _ ↦ zero_le)
    fun x ↦ (eLpNorm_smul_le_mul_eLpNorm hφ.1.restrict hf.1.1.restrict).trans
      (mul_le_mul_left (le_eUlocLpNorm x) _)

/-- Left ideal property `E̊_p · L^q_uloc ⊆ E̊_r` for ring products (`1 / p + 1 / q = 1 / r`). -/
theorem MemVanishingUlocLp.mul_right [ENNReal.HolderTriple p q r] {f g : X → 𝕜}
    (hf : MemVanishingUlocLp μ R p f) (hg : MemUlocLp μ R q g) :
    MemVanishingUlocLp μ R r (f * g) := hf.smul_right hg

/-- Right ideal property `L^p_uloc · E̊_q ⊆ E̊_r` for ring products (`1 / p + 1 / q = 1 / r`). -/
theorem MemVanishingUlocLp.mul_left [ENNReal.HolderTriple p q r] {f g : X → 𝕜}
    (hf : MemUlocLp μ R p f) (hg : MemVanishingUlocLp μ R q g) :
    MemVanishingUlocLp μ R r (f * g) := MemVanishingUlocLp.smul_left hf hg

end Holder

section ExponentMonotonicity

variable {F : Type*} [TopologicalSpace F] [ContinuousENorm F]

private lemma toReal_one_div_sub_eq {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p ≤ q) :
    (1 / p - 1 / q).toReal = 1 / p.toReal - 1 / q.toReal := by
  have hp_inv_top : 1 / p ≠ ⊤ := by simp [hp.ne']
  rw [ENNReal.toReal_sub_of_le (by gcongr) hp_inv_top]
  congr 1 <;> simp [one_div, ENNReal.toReal_inv]

private lemma eLpNorm_closedBall_le_of_le_exponent {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p ≤ q)
    {M : ℝ≥0∞} (hμ : ∀ x : X, μ (closedBall x R) ≤ M) (f : X → F) (x : X) :
    eLpNorm f p (μ.restrict (closedBall x R)) ≤
      eLpNorm f q (μ.restrict (closedBall x R)) * M ^ (1 / p - 1 / q).toReal := by
  calc eLpNorm f p (μ.restrict (closedBall x R))
    _ ≤ eLpNorm f q (μ.restrict (closedBall x R)) *
          (μ.restrict (closedBall x R) univ) ^ (1 / p.toReal - 1 / q.toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hpq hp
    _ = eLpNorm f q (μ.restrict (closedBall x R)) *
          μ (closedBall x R) ^ (1 / p - 1 / q).toReal := by
        rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, toReal_one_div_sub_eq hp hpq]
    _ ≤ eLpNorm f q (μ.restrict (closedBall x R)) * M ^ (1 / p - 1 / q).toReal :=
        mul_le_mul_right (ENNReal.rpow_le_rpow (hμ x) ENNReal.toReal_nonneg) _

/-- **Exponent monotonicity of `eUlocLpNorm`**: if `0 < p ≤ q` and every closed ball of radius `R`
has `μ`-measure at most `M`, then
`eUlocLpNorm μ R p f ≤ eUlocLpNorm μ R q f * M ^ (1 / p - 1 / q).toReal`. -/
theorem eUlocLpNorm_le_of_le_exponent {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p ≤ q) {M : ℝ≥0∞}
    (hμ : ∀ x : X, μ (closedBall x R) ≤ M) (f : X → F) :
    eUlocLpNorm μ R p f ≤ eUlocLpNorm μ R q f * M ^ (1 / p - 1 / q).toReal :=
  eUlocLpNorm_le_iff.mpr fun x ↦
    (eLpNorm_closedBall_le_of_le_exponent hp hpq hμ f x).trans
      (mul_le_mul_left (le_eUlocLpNorm x) _)

/-- Exponent monotonicity of `MemUlocLp` (`p ≤ q`) under a uniform finite bound on ball measures. -/
theorem MemUlocLp.mono_exponent {p q : ℝ≥0∞} (hpq : p ≤ q) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hμ : ∀ x : X, μ (closedBall x R) ≤ M) {f : X → F} (hf : MemUlocLp μ R q f) :
    MemUlocLp μ R p f := by
  rcases eq_zero_or_pos p with rfl | hp
  · have h0 : eUlocLpNorm μ R 0 f = 0 :=
      le_antisymm (eUlocLpNorm_le_iff.mpr fun _ ↦ (eLpNorm_exponent_zero hf.1.restrict).le) zero_le
    exact ⟨hf.1, by simp [h0]⟩
  · exact ⟨hf.1, (eUlocLpNorm_le_of_le_exponent hp hpq hμ f).trans_lt
      (ENNReal.mul_lt_top hf.2 (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hM))⟩

/-- Exponent monotonicity of `MemVanishingUlocLp` (`p ≤ q`) under a uniform finite bound on ball
measures. -/
theorem MemVanishingUlocLp.mono_exponent {p q : ℝ≥0∞} (hpq : p ≤ q) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hμ : ∀ x : X, μ (closedBall x R) ≤ M) {f : X → F} (hf : MemVanishingUlocLp μ R q f) :
    MemVanishingUlocLp μ R p f := by
  refine ⟨hf.1.mono_exponent hpq hM hμ, ?_⟩
  rcases eq_zero_or_pos p with rfl | hp
  · simpa [eLpNorm_exponent_zero hf.1.1.restrict] using tendsto_const_nhds
  · have hM_fin : M ^ (1 / p - 1 / q).toReal ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hM
    have hlim : Tendsto (fun x : X ↦ eLpNorm f q (μ.restrict (closedBall x R)) *
        M ^ (1 / p - 1 / q).toReal) (cocompact X) (𝓝 0) := by
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const hf.2 (.inr hM_fin)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      (eLpNorm_closedBall_le_of_le_exponent hp hpq hμ f)

end ExponentMonotonicity

end EmbeddingsAndHolder

/-! ### 3. Finite-Covering Radius Equivalence
(`thm:uloc-ball-cover`, `cor:uloc-scale-invariance`) -/

section BallCovering

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [TopologicalSpace F] [ENorm F] [PseudoMetrizableSpace F]

/-- Pointwise finite-ball-cover bound: if `closedBall x R₂` is covered by a finite set `t` of at
most `N` closed balls of radius `R₁` on each of which `eLpNorm f p ≤ C`, then for `1 ≤ p`,
`eLpNorm f p (μ.restrict (closedBall x R₂)) ≤ N * C`. -/
private lemma eLpNorm_closedBall_le_of_finset_cover {μ : Measure X} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {R₁ R₂ : ℝ} {x : X} {t : Finset X} {N : ℕ} (ht_card : t.card ≤ N)
    (ht_sub : closedBall x R₂ ⊆ ⋃ y ∈ t, closedBall y R₁) {f : X → F} {C : ℝ≥0∞}
    (hC : ∀ y ∈ t, eLpNorm f p (μ.restrict (closedBall y R₁)) ≤ C) :
    eLpNorm f p (μ.restrict (closedBall x R₂)) ≤ (N : ℝ≥0∞) * C := by
  rcases t.eq_empty_or_nonempty with rfl | ht_ne
  · simp [subset_empty_iff.mp (by simpa using ht_sub : closedBall x R₂ ⊆ ∅)]
  have hN_pos : 1 ≤ N := ht_ne.card_pos.trans_le ht_card
  have hN_ne : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hmeas : ∀ y ∈ t, AEStronglyMeasurable f (μ.restrict (closedBall y R₁))
  · have hf_union : AEStronglyMeasurable f (μ.restrict (⋃ y : t, closedBall y.1 R₁)) :=
      AEStronglyMeasurable.iUnion fun y ↦ hmeas y.1 y.2
    have hsub_iUnion : closedBall x R₂ ⊆ ⋃ y : t, closedBall y.1 R₁ := fun z hz ↦ by
      obtain ⟨y, hyt, hzy⟩ := mem_iUnion₂.mp (ht_sub hz)
      exact mem_iUnion.mpr ⟨⟨y, hyt⟩, hzy⟩
    have hfB : AEStronglyMeasurable f (μ.restrict (closedBall x R₂)) :=
      hf_union.mono_measure (Measure.restrict_mono hsub_iUnion le_rfl)
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · rw [eLpNorm_exponent_top hfB]
      have hae_u : ∀ᵐ z ∂μ.restrict (⋃ y ∈ t, closedBall y R₁), ‖f z‖ₑ ≤ C :=
        (ae_restrict_biUnion_finset_iff _ t _).mpr fun y hy ↦
          (eNorm_ae_le_eLpNormEssSup f _).mono fun _ hz ↦
            hz.trans (eLpNormEssSup_le_eLpNorm_top.trans (hC y hy))
      have hae : ∀ᵐ z ∂μ.restrict (closedBall x R₂), ‖f z‖ₑ ≤ C :=
        ae_mono (Measure.restrict_mono ht_sub le_rfl) hae_u
      calc eLpNormEssSup f (μ.restrict (closedBall x R₂))
        _ ≤ 1 * C := by rw [one_mul]; exact eLpNormEssSup_le_of_ae_eNorm_bound hae
        _ ≤ (N : ℝ≥0∞) * C := mul_le_mul_left (by exact_mod_cast hN_pos) _
    · have hq1 : 1 ≤ p.toReal := by
        rwa [← ENNReal.toReal_one, ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top]
      have hq_pos : 0 < p.toReal := zero_lt_one.trans_le hq1
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hfB]
      have h_lint : ∫⁻ z in closedBall x R₂, ‖f z‖ₑ ^ p.toReal ∂μ ≤
          (N : ℝ≥0∞) * C ^ p.toReal := by
        calc ∫⁻ z in closedBall x R₂, ‖f z‖ₑ ^ p.toReal ∂μ
          _ ≤ ∫⁻ z in ⋃ y : t, closedBall y.1 R₁, ‖f z‖ₑ ^ p.toReal ∂μ :=
              lintegral_mono_set hsub_iUnion
          _ ≤ ∑' y : t, ∫⁻ z in closedBall y.1 R₁, ‖f z‖ₑ ^ p.toReal ∂μ :=
              lintegral_iUnion_le _ _
          _ = ∑ y ∈ t, ∫⁻ z in closedBall y R₁, ‖f z‖ₑ ^ p.toReal ∂μ :=
              t.tsum_subtype fun y ↦ ∫⁻ z in closedBall y R₁, ‖f z‖ₑ ^ p.toReal ∂μ
          _ ≤ ∑ _y ∈ t, C ^ p.toReal := Finset.sum_le_sum fun y hy ↦ by
              have hy_eq := eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (hmeas y hy)
              have hy_le := ENNReal.rpow_le_rpow (hy_eq ▸ hC y hy) hq_pos.le
              rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at hy_le
          _ = (t.card : ℝ≥0∞) * C ^ p.toReal := by simp
          _ ≤ (N : ℝ≥0∞) * C ^ p.toReal := mul_le_mul_left (by exact_mod_cast ht_card) _
      have hN_pow : (N : ℝ≥0∞) ^ (1 / p.toReal) ≤ (N : ℝ≥0∞) := by
        have h1N : (1 : ℝ≥0∞) ≤ N := by exact_mod_cast hN_pos
        simpa using ENNReal.rpow_le_rpow_of_exponent_le h1N (div_le_one_of_le₀ hq1 hq_pos.le)
      calc (∫⁻ z in closedBall x R₂, ‖f z‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)
        _ ≤ ((N : ℝ≥0∞) * C ^ p.toReal) ^ (1 / p.toReal) :=
            ENNReal.rpow_le_rpow h_lint (by positivity)
        _ = (N : ℝ≥0∞) ^ (1 / p.toReal) * C := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
        _ ≤ (N : ℝ≥0∞) * C := mul_le_mul_left hN_pow _
  · push Not at hmeas
    obtain ⟨y, hy_mem, hy_not⟩ := hmeas
    have hC_top : C = ⊤ := top_unique ((eLpNorm_of_not_aestronglyMeasurable hy_not) ▸ hC y hy_mem)
    rw [hC_top, ENNReal.mul_top hN_ne]
    exact le_top

/-- **Finite-covering radius comparison**: if every closed ball of radius `R₂` can be covered by at
most `N` closed balls of radius `R₁`, then for every `1 ≤ p`,
`eUlocLpNorm μ R₂ p f ≤ N * eUlocLpNorm μ R₁ p f`. -/
theorem eUlocLpNorm_le_of_ball_cover {p : ℝ≥0∞} (hp : 1 ≤ p) {R₁ R₂ : ℝ} {N : ℕ}
    (hcov : ∀ x : X, ∃ t : Finset X, t.card ≤ N ∧ closedBall x R₂ ⊆ ⋃ y ∈ t, closedBall y R₁)
    (μ : Measure X) (f : X → F) :
    eUlocLpNorm μ R₂ p f ≤ (N : ℝ≥0∞) * eUlocLpNorm μ R₁ p f :=
  eUlocLpNorm_le_iff.mpr fun x ↦ by
    obtain ⟨t, ht_card, ht_sub⟩ := hcov x
    exact eLpNorm_closedBall_le_of_finset_cover hp ht_card ht_sub fun y _ ↦ le_eUlocLpNorm y

/-- Finite ball-covering comparison transfers `MemUlocLp` from radius `R₁` to radius `R₂`
(`1 ≤ p`). -/
theorem MemUlocLp.of_ball_cover {μ : Measure X} {p : ℝ≥0∞} (hp : 1 ≤ p) {R₁ R₂ : ℝ} {N : ℕ}
    (hcov : ∀ x : X, ∃ t : Finset X, t.card ≤ N ∧ closedBall x R₂ ⊆ ⋃ y ∈ t, closedBall y R₁)
    {f : X → F} (hf : MemUlocLp μ R₁ p f) : MemUlocLp μ R₂ p f :=
  ⟨hf.1, (eUlocLpNorm_le_of_ball_cover hp hcov μ f).trans_lt
    (ENNReal.mul_lt_top (ENNReal.natCast_ne_top N).lt_top hf.2)⟩

/-- On a proper pseudometric space, finite ball-covering comparison transfers `MemVanishingUlocLp`
from radius `R₁` to radius `R₂` (`1 ≤ p`). -/
theorem MemVanishingUlocLp.of_ball_cover [ProperSpace X] {μ : Measure X} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {R₁ R₂ : ℝ} {N : ℕ}
    (hcov : ∀ x : X, ∃ t : Finset X, t.card ≤ N ∧ closedBall x R₂ ⊆ ⋃ y ∈ t, closedBall y R₁)
    {f : X → F} (hf : MemVanishingUlocLp μ R₁ p f) : MemVanishingUlocLp μ R₂ p f := by
  classical
  refine ⟨hf.1.of_ball_cover hp hcov, ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hzero : ∀ x : X, eLpNorm f p (μ.restrict (closedBall x R₂)) = 0 := fun x ↦
      le_antisymm ((le_eUlocLpNorm x).trans
        ((eUlocLpNorm_le_of_ball_cover hp hcov μ f).trans_eq (by simp))) zero_le
    simpa only [hzero] using tendsto_const_nhds
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  have hN_ne0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hN_top : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  obtain ⟨K, hK_cpt, hK_sub⟩ := Filter.mem_cocompact.mp
    (ENNReal.tendsto_nhds_zero.mp hf.2 (ε / N) (ENNReal.div_pos hε.ne' hN_top))
  refine Filter.mem_cocompact.mpr
    ⟨cthickening (R₁ + R₂) K, hK_cpt.cthickening, fun x hx ↦ ?_⟩
  obtain ⟨t, ht_card, ht_sub⟩ := hcov x
  let t' : Finset X := {y ∈ t | (closedBall x R₂ ∩ closedBall y R₁).Nonempty}
  have ht'_card : t'.card ≤ N := (Finset.card_filter_le _ _).trans ht_card
  have ht'_sub : closedBall x R₂ ⊆ ⋃ y ∈ t', closedBall y R₁ := fun z hz ↦ by
    obtain ⟨y, hy_t, hz_y⟩ := mem_iUnion₂.mp (ht_sub hz)
    exact mem_iUnion₂.mpr ⟨y, Finset.mem_filter.mpr ⟨hy_t, ⟨z, hz, hz_y⟩⟩, hz_y⟩
  have hy_bound : ∀ y ∈ t', eLpNorm f p (μ.restrict (closedBall y R₁)) ≤ ε / N := fun y hy ↦ by
    obtain ⟨_, z, hz_x, hz_y⟩ := Finset.mem_filter.mp hy
    exact hK_sub fun hyK ↦ hx (mem_cthickening_of_dist_le x y (R₁ + R₂) K hyK
      ((dist_triangle x z y).trans
        (by linarith [dist_comm x z ▸ mem_closedBall.mp hz_x, mem_closedBall.mp hz_y])))
  exact (eLpNorm_closedBall_le_of_finset_cover hp ht'_card ht'_sub hy_bound).trans_eq
    (ENNReal.mul_div_cancel hN_ne0 hN_top)

section ProperNormedGroup

variable {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E]

variable (E) in
/-- On a proper seminormed additive group, closed balls of any radius `R₂` admit a translation-
uniform finite covering by closed balls of any positive radius `R₁ > 0`. -/
private lemma exists_uniform_ball_cover {R₁ : ℝ} (hR₁ : 0 < R₁) (R₂ : ℝ) :
    ∃ N : ℕ, ∀ x : E, ∃ t : Finset E, t.card ≤ N ∧
      closedBall x R₂ ⊆ ⋃ y ∈ t, closedBall y R₁ := by
  classical
  obtain ⟨t₀, ht₀⟩ := (isCompact_closedBall (0 : E) R₂).elim_finite_subcover
    (fun z : E ↦ ball z R₁) (fun _ ↦ isOpen_ball) (fun z _ ↦ mem_iUnion.mpr ⟨z, mem_ball_self hR₁⟩)
  refine ⟨t₀.card, fun x ↦ ⟨t₀.image (x + ·), Finset.card_image_le, fun w hw ↦ ?_⟩⟩
  have hw0 : w - x ∈ closedBall (0 : E) R₂ := by
    simpa [mem_closedBall, dist_eq_norm] using mem_closedBall.mp hw
  obtain ⟨z, hz_mem, hwz⟩ := mem_iUnion₂.mp (ht₀ hw0)
  refine mem_iUnion₂.mpr ⟨x + z, Finset.mem_image_of_mem _ hz_mem, ?_⟩
  rw [mem_closedBall, dist_eq_norm, show w - (x + z) = (w - x) - z by abel, ← dist_eq_norm]
  exact (mem_ball.mp hwz).le

variable [MeasurableSpace E]

variable (F) in
/-- **Scale comparison on proper seminormed additive groups**: for any `0 < R₁` and `R₂ : ℝ`, there
exists `N : ℕ` depending only on `(E, R₁, R₂)` such that
`eUlocLpNorm μ R₂ p f ≤ N * eUlocLpNorm μ R₁ p f` for every measure `μ`, exponent `1 ≤ p`, and
map `f : E → F`. -/
theorem exists_eUlocLpNorm_le_of_proper_normed {R₁ : ℝ} (hR₁ : 0 < R₁) (R₂ : ℝ) :
    ∃ N : ℕ, ∀ (μ : Measure E) {p : ℝ≥0∞}, 1 ≤ p → ∀ f : E → F,
      eUlocLpNorm μ R₂ p f ≤ (N : ℝ≥0∞) * eUlocLpNorm μ R₁ p f := by
  obtain ⟨N, hcov⟩ := exists_uniform_ball_cover E hR₁ R₂
  exact ⟨N, fun μ _ hp f ↦ eUlocLpNorm_le_of_ball_cover hp hcov μ f⟩

/-- **Scale independence of `MemUlocLp`** across all positive radii `0 < R₁, 0 < R₂` on a proper
seminormed additive group (`1 ≤ p`). -/
theorem memUlocLp_iff_of_pos_radius {μ : Measure E} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) {f : E → F} :
    MemUlocLp μ R₁ p f ↔ MemUlocLp μ R₂ p f := by
  obtain ⟨_, hcov₁₂⟩ := exists_uniform_ball_cover E hR₁ R₂
  obtain ⟨_, hcov₂₁⟩ := exists_uniform_ball_cover E hR₂ R₁
  exact ⟨fun h ↦ h.of_ball_cover hp hcov₁₂, fun h ↦ h.of_ball_cover hp hcov₂₁⟩

/-- **Scale independence of `MemVanishingUlocLp`** across all positive radii `0 < R₁, 0 < R₂` on a
proper seminormed additive group (`1 ≤ p`). -/
theorem memVanishingUlocLp_iff_of_pos_radius {μ : Measure E} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) {f : E → F} :
    MemVanishingUlocLp μ R₁ p f ↔ MemVanishingUlocLp μ R₂ p f := by
  obtain ⟨_, hcov₁₂⟩ := exists_uniform_ball_cover E hR₁ R₂
  obtain ⟨_, hcov₂₁⟩ := exists_uniform_ball_cover E hR₂ R₁
  exact ⟨fun h ↦ h.of_ball_cover hp hcov₁₂, fun h ↦ h.of_ball_cover hp hcov₂₁⟩

end ProperNormedGroup

end BallCovering

/-! ### 4. Vanishing at Infinity on Proper Spaces
(`prop:uloc-compact-support`, `thm:uloc-memlp-vanishing`) -/

section VanishingAtInfinity

variable {X : Type*} [PseudoMetricSpace X] [ProperSpace X] [MeasurableSpace X]
  {μ : Measure X} {R : ℝ} {p : ℝ≥0∞}

/-- **Compactly supported `L^p` functions vanish at infinity**: on a proper pseudometric space, any
`f ∈ L^p(X, G; μ)` with compact topological support belongs to `MemVanishingUlocLp μ R p` across
all radii `R : ℝ` and all exponents `p : ℝ≥0∞`. -/
theorem MemVanishingUlocLp.of_hasCompactSupport {G : Type*} [TopologicalSpace G]
    [ESeminormedAddMonoid G] {f : X → G} (hf : MemLp f p μ) (hsupp : HasCompactSupport f) :
    MemVanishingUlocLp μ R p f := by
  refine ⟨MemUlocLp.of_memLp hf, ?_⟩
  let g := hf.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  let Z : Set X := {y | ‖g y‖ₑ = 0}
  have hZ_meas : MeasurableSet Z :=
    hf.aestronglyMeasurable.stronglyMeasurable_mk.eNorm (measurableSet_singleton 0)
  let N : Set X := {y | f y ≠ g y}
  let M : Set X := toMeasurable μ N
  have hM_zero : μ M = 0 := by rw [measure_toMeasurable]; exact hfg
  have hvanish : ∀ᶠ x : X in cocompact X, eLpNorm f p (μ.restrict (closedBall x R)) = 0 := by
    filter_upwards [(hsupp.cthickening (r := R)).compl_mem_cocompact] with x hx
    have hball_zero : ∀ y ∈ closedBall x R, f y = 0 := fun y hy ↦ by
      by_contra hfy
      exact hx (mem_cthickening_of_dist_le x y R (tsupport f) (subset_tsupport f hfy)
        (dist_comm x y ▸ mem_closedBall.mp hy))
    have hsub : closedBall x R ⊆ M ∪ Z := fun y hy ↦ by
      by_cases hyN : y ∈ N
      · exact Or.inl (subset_toMeasurable μ N hyN)
      · exact Or.inr (by simp [Z, (not_ne_iff.mp hyN).symm.trans (hball_zero y hy)])
    have hZc_null : (μ.restrict (closedBall x R)) Zᶜ = 0 := by
      rw [Measure.restrict_apply hZ_meas.compl]
      refine le_antisymm ((measure_mono ?_).trans hM_zero.le) zero_le
      exact fun y hy ↦ (hsub hy.2).resolve_right hy.1
    have hae_f : ∀ᵐ y ∂μ.restrict (closedBall x R), ‖f y‖ₑ = 0 := by
      filter_upwards [ae_restrict_of_ae hfg, ae_iff.mpr hZc_null] with y hy_eq hy0
      rw [hy_eq, hy0]
    exact eLpNorm_zero_of_ae_eNorm_zero' hf.aestronglyMeasurable.restrict hae_f
  exact tendsto_const_nhds.congr' (hvanish.mono fun _ hx ↦ hx.symm)

/-- **Global finite-exponent `L^p` functions vanish at infinity**: on a proper pseudometric space
whose measurable sets include all open sets, for `0 < p` and `p ≠ ⊤`, every `f ∈ L^p(X, F; μ)`
belongs to `MemVanishingUlocLp μ R p`. -/
theorem MemVanishingUlocLp.of_memLp [OpensMeasurableSpace X] {F : Type*} [TopologicalSpace F]
    [ENorm F] (hp0 : 0 < p) (hp_top : p ≠ ⊤) {f : X → F} (hf : MemLp f p μ) :
    MemVanishingUlocLp μ R p f := by
  refine ⟨MemUlocLp.of_memLp hf, ?_⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [Filter.cocompact_eq_bot]
  obtain ⟨x₀⟩ := hX
  have hq_pos : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  have hint : ∫⁻ y, ‖f y‖ₑ ^ p.toReal ∂μ < ⊤ :=
    lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0.ne' hp_top hf
  let ν : Measure X := μ.withDensity fun y ↦ ‖f y‖ₑ ^ p.toReal
  let A : ℕ → Set X := fun k ↦ (closedBall x₀ (k : ℝ))ᶜ
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ isClosed_closedBall.measurableSet.compl
  have hA_anti : Antitone A := fun i j hij ↦
    compl_subset_compl.mpr (closedBall_subset_closedBall (by exact_mod_cast hij))
  have hA_inter : ⋂ k : ℕ, A k = ∅ := by
    ext y
    simp only [A, mem_iInter, mem_compl_iff, mem_closedBall, not_le, mem_empty_iff_false,
      iff_false, not_forall, not_lt]
    exact exists_nat_ge (dist y x₀)
  have hνA0 : ν (A 0) ≠ ⊤ := by
    refine ((measure_mono (subset_univ _)).trans_lt ?_).ne
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hν_tend : Tendsto (fun k : ℕ ↦ ν (A k)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (fun k ↦ (hA_meas k).nullMeasurableSet) hA_anti
      ⟨0, hνA0⟩
    rwa [hA_inter, measure_empty] at ht
  have hrpow_tend : Tendsto (fun k : ℕ ↦ ν (A k) ^ (1 / p.toReal)) atTop (𝓝 0) := by
    have hcont : Tendsto (fun z : ℝ≥0∞ ↦ z ^ (1 / p.toReal)) (𝓝 0) (𝓝 0) := by
      simpa only [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq_pos)] using
        (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0
    exact hcont.comp hν_tend
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.mp hrpow_tend ε hε).exists
  refine Filter.mem_cocompact.mpr
    ⟨closedBall x₀ ((k : ℝ) + max R 0), isCompact_closedBall _ _, fun x hx ↦ ?_⟩
  rw [Set.mem_ofPred_eq]
  have hx_gt : (k : ℝ) + max R 0 < dist x x₀ := not_le.mp (hx ∘ mem_closedBall.mpr)
  have hsub : closedBall x R ⊆ A k := fun y hy ↦ by
    simp only [A, mem_compl_iff, mem_closedBall, not_le]
    linarith [dist_triangle x y x₀,
      (dist_comm x y ▸ mem_closedBall.mp hy).trans (le_max_left R 0)]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0.ne' hp_top hf.aestronglyMeasurable.restrict]
  have hle_ν : ∫⁻ y in closedBall x R, ‖f y‖ₑ ^ p.toReal ∂μ ≤ ν (A k) :=
    (lintegral_mono_set hsub).trans_eq (withDensity_apply _ (hA_meas k)).symm
  exact (ENNReal.rpow_le_rpow hle_ν (by positivity)).trans hk

end VanishingAtInfinity

/-! ### 5. Non-Vacuity and Separation Witnesses on `ℝ` (`prop:uloc-real-witnesses`) -/

section RealWitnesses

/-- The constant function `1 : ℝ → ℝ` belongs to `MemUlocLp volume R p` across all radii `R : ℝ`
and all exponents `p : ℝ≥0∞`. -/
theorem memUlocLp_const_one_real (R : ℝ) (p : ℝ≥0∞) :
    MemUlocLp (volume : Measure ℝ) R p (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine ⟨aestronglyMeasurable_const, ?_⟩
  have hbound : eUlocLpNorm (volume : Measure ℝ) R p (fun _ : ℝ ↦ (1 : ℝ)) ≤
      ENNReal.ofReal (2 * R) ^ p.toReal⁻¹ := eUlocLpNorm_le_iff.mpr fun x ↦ by
    have h1 := eLpNorm_le_of_ae_bound (f := fun _ : ℝ ↦ (1 : ℝ))
      (μ := (volume : Measure ℝ).restrict (closedBall x R)) (p := p) (C := 1)
      aestronglyMeasurable_const (.of_forall fun _ ↦ by norm_num)
    simpa [Measure.restrict_apply MeasurableSet.univ, Real.volume_closedBall] using h1
  exact hbound.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)

/-- For every finite positive exponent `0 < p < ⊤`, the constant function `1 : ℝ → ℝ` does not
belong to global `MemLp _ p volume`, witnessing strictness of `L^p(ℝ) ⊂ L^p_uloc(ℝ)`. -/
theorem not_memLp_const_one_real {p : ℝ≥0∞} (hp0 : 0 < p) (hp_top : p ≠ ⊤) :
    ¬ MemLp (fun _ : ℝ ↦ (1 : ℝ)) p (volume : Measure ℝ) := by
  simp [memLp_const_iff hp0.ne' hp_top]

/-- For every positive radius `0 < R` and positive exponent `0 < p ≤ ⊤` (including `p = ⊤`), the
constant function `1 : ℝ → ℝ` does not belong to `MemVanishingUlocLp volume R p`, witnessing both
`E̊_p(ℝ) ⊂ L^p_uloc(ℝ)` and sharpness of `p ≠ ⊤` in `MemVanishingUlocLp.of_memLp`. -/
theorem not_memVanishingUlocLp_const_one_real {R : ℝ} (hR : 0 < R) {p : ℝ≥0∞} (hp0 : 0 < p) :
    ¬ MemVanishingUlocLp (volume : Measure ℝ) R p (fun _ : ℝ ↦ (1 : ℝ)) := by
  rintro ⟨_, htend⟩
  have h2R_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * R) := ENNReal.ofReal_pos.mpr (by positivity)
  let c : ℝ≥0∞ := ENNReal.ofReal (2 * R) ^ (1 / p.toReal)
  have hc_pos : 0 < c := ENNReal.rpow_pos h2R_pos ENNReal.ofReal_ne_top
  have heq : ∀ x : ℝ, eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) p (volume.restrict (closedBall x R)) = c :=
    fun x ↦ by
      have hμ_ne : (volume : Measure ℝ).restrict (closedBall x R) ≠ 0 := fun hzero ↦ by
        have hval : ((volume : Measure ℝ).restrict (closedBall x R)) univ = 0 := by simp [hzero]
        rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_closedBall] at hval
        exact h2R_pos.ne' hval
      simpa [c, Measure.restrict_apply MeasurableSet.univ, Real.volume_closedBall] using
        eLpNorm_const (1 : ℝ) hp0.ne' hμ_ne
  simp_rw [heq] at htend
  obtain ⟨K, hK_cpt, hK_sub⟩ := Filter.mem_cocompact.mp (htend.eventually (gt_mem_nhds hc_pos))
  obtain ⟨R₀, hR₀⟩ := hK_cpt.isBounded.subset_closedBall (0 : ℝ)
  refine lt_irrefl c (hK_sub (a := max R₀ 0 + 1) fun hmem ↦ ?_)
  have hle := mem_closedBall.mp (hR₀ hmem)
  rw [Real.dist_0_eq_abs, abs_of_pos (by positivity)] at hle
  linarith [le_max_left R₀ 0]

/-- Indicator witness: for any `a b R : ℝ` and `p : ℝ≥0∞`, `(Set.Icc a b).indicator 1` belongs to
`MemVanishingUlocLp volume R p`. -/
theorem memVanishingUlocLp_indicator_Icc_real (a b R : ℝ) (p : ℝ≥0∞) :
    MemVanishingUlocLp (volume : Measure ℝ) R p ((Icc a b).indicator fun _ : ℝ ↦ (1 : ℝ)) :=
  MemVanishingUlocLp.of_hasCompactSupport
    (memLp_indicator_const p measurableSet_Icc.nullMeasurableSet 1
      (.inr (by simp [Real.volume_Icc])))
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc support_indicator_subset)

/-- Singularity witness: for every positive radius `0 < R` and exponent `1 ≤ p ≤ ⊤`, the function
`x ↦ |x|⁻¹` on `ℝ` fails to belong to `MemUlocLp volume R p`. -/
theorem not_memUlocLp_inv_abs_one_real {R : ℝ} (hR : 0 < R) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ¬ MemUlocLp (volume : Measure ℝ) R p (fun x : ℝ ↦ |x|⁻¹) := by
  intro hf
  have hf1 : MemUlocLp (volume : Measure ℝ) R 1 (fun x : ℝ ↦ |x|⁻¹) :=
    hf.mono_exponent hp ENNReal.ofReal_ne_top fun x ↦ (Real.volume_closedBall x R).le
  have h_dyadic : ∀ K : ℕ, (K : ℝ≥0∞) / 2 ≤
      eUlocLpNorm (volume : Measure ℝ) R 1 (fun x : ℝ ↦ |x|⁻¹) := fun K ↦ by
    let I : ℕ → Set ℝ := fun k ↦ Ioc (R / (2 : ℝ) ^ (k + 1)) (R / (2 : ℝ) ^ k)
    have hlt_disj : ∀ {a b : ℕ}, a < b → Disjoint (I a) (I b) := fun {a b} hab ↦
      Set.disjoint_iff.mpr fun x ⟨hxa, hxb⟩ ↦ by
        have hle : R / (2 : ℝ) ^ b ≤ R / (2 : ℝ) ^ (a + 1) :=
          div_le_div_of_nonneg_left hR.le (by positivity)
            (pow_le_pow_right₀ (by norm_num) (by omega))
        linarith [hxa.1, hxb.2]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range K)) I := fun i _ j _ hij ↦ by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact hlt_disj hlt
      · exact (hij rfl).elim
      · exact (hlt_disj hgt).symm
    have hsub : ⋃ k ∈ Finset.range K, I k ⊆ closedBall (0 : ℝ) R :=
      iUnion₂_subset fun k _ x hx ↦ by
        have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx.1.le
        have hx_le : x ≤ R := hx.2.trans (div_le_self hR.le (one_le_pow₀ (by norm_num)))
        rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
        exact ⟨by linarith, hx_le⟩
    have hshell : ∀ k : ℕ, (1 : ℝ≥0∞) / 2 ≤ ∫⁻ x in I k, ‖(|x|⁻¹ : ℝ)‖ₑ ∂volume := fun k ↦ by
      have hpt : ∀ x ∈ I k, ENNReal.ofReal ((2 : ℝ) ^ k / R) ≤ ‖(|x|⁻¹ : ℝ)‖ₑ := fun x hx ↦ by
        have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx.1.le
        rw [Real.eNorm_eq_ofReal (by positivity)]
        exact ENNReal.ofReal_le_ofReal
          (by rw [abs_of_pos hx_pos, ← inv_div]; exact inv_anti₀ hx_pos hx.2)
      have hvol : (volume : Measure ℝ) (I k) = ENNReal.ofReal (R / (2 : ℝ) ^ (k + 1)) := by
        rw [Real.volume_Ioc]; congr 1; ring
      calc (1 : ℝ≥0∞) / 2
        _ = ENNReal.ofReal ((2 : ℝ) ^ k / R * (R / (2 : ℝ) ^ (k + 1))) := by
            have hcancel : (2 : ℝ) ^ k / R * (R / (2 : ℝ) ^ (k + 1)) = 1 / 2 := by
              have hR_ne : R ≠ 0 := hR.ne'; field_simp; ring
            rw [hcancel, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one,
              ENNReal.ofReal_ofNat]
        _ = ENNReal.ofReal ((2 : ℝ) ^ k / R) * (volume : Measure ℝ) (I k) := by
            rw [hvol, ENNReal.ofReal_mul (by positivity)]
        _ = ∫⁻ _ in I k, ENNReal.ofReal ((2 : ℝ) ^ k / R) ∂volume := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in I k, ‖(|x|⁻¹ : ℝ)‖ₑ ∂volume := setLIntegral_mono' measurableSet_Ioc hpt
    calc (K : ℝ≥0∞) / 2
      _ = ∑ _k ∈ Finset.range K, ((1 : ℝ≥0∞) / 2) := by simp [ENNReal.div_eq_inv_mul, mul_comm]
      _ ≤ ∑ k ∈ Finset.range K, ∫⁻ x in I k, ‖(|x|⁻¹ : ℝ)‖ₑ ∂volume :=
          Finset.sum_le_sum fun k _ ↦ hshell k
      _ = ∫⁻ x in ⋃ k ∈ Finset.range K, I k, ‖(|x|⁻¹ : ℝ)‖ₑ ∂volume :=
          (lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioc) _).symm
      _ ≤ ∫⁻ x in closedBall (0 : ℝ) R, ‖(|x|⁻¹ : ℝ)‖ₑ ∂volume := lintegral_mono_set hsub
      _ ≤ eLpNorm (fun x : ℝ ↦ |x|⁻¹) 1 (volume.restrict (closedBall 0 R)) :=
          lintegral_eNorm_le_eLpNorm_one
      _ ≤ eUlocLpNorm (volume : Measure ℝ) R 1 (fun x : ℝ ↦ |x|⁻¹) := le_eUlocLpNorm 0
  let M := eUlocLpNorm (volume : Measure ℝ) R 1 (fun x : ℝ ↦ |x|⁻¹)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * M.toReal)
  have hle : (K : ℝ≥0∞) ≤ 2 * M := by
    have h1 := mul_le_mul_right (h_dyadic K) 2
    rwa [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top] at h1
  have hle_real : (K : ℝ) ≤ 2 * M.toReal := by
    simpa [ENNReal.toReal_mul] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hf1.2.ne) hle
  linarith

end RealWitnesses

end PaperLib.MeasureTheory
