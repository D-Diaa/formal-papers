module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Generalized Grand Lebesgue Spaces

This module develops the measure-theoretic and functional-analytic theory of Umarkhadzhiev's
generalized grand Lebesgue spaces $L_a^{p)}(X, \mu)$ and their local counterparts
$(L_a^{p)}(X, \mu))_{\mathrm{loc}}$, together with the classical Iwaniec–Sbordone scale
`PaperLib.MeasureTheory.eClassicalGrandLebesgueNorm` for comparison.

## Main declarations

* `PaperLib.MeasureTheory.grandDensityMeasure`, `PaperLib.MeasureTheory.eGrandLebesgueNorm`,
  `PaperLib.MeasureTheory.MemGrandLebesgue`, `PaperLib.MeasureTheory.MemLocGrandLebesgue`,
  `PaperLib.MeasureTheory.eClassicalGrandLebesgueNorm`: weighted measures, generalized grand
  Lebesgue extended seminorm, global/local membership predicates, and classical comparison scale.
* `PaperLib.MeasureTheory.grandDensityMeasure_restrict`,
  `PaperLib.MeasureTheory.eGrandLebesgueNorm_indicator_eq_restrict`,
  `PaperLib.MeasureTheory.eGrandLebesgueNorm_eq_iSup_rat`,
  `PaperLib.MeasureTheory.measurable_eGrandLebesgueNorm_param`: indicator-restriction bridge,
  rational supremum reduction, and parametrized Borel measurability.
* `PaperLib.MeasureTheory.eGrandLebesgueNorm_add_le`, `PaperLib.MeasureTheory.IsAEPosMeasurable`,
  `PaperLib.MeasureTheory.eGrandLebesgueNorm_eq_zero_iff`,
  `PaperLib.MeasureTheory.eGrandLebesgueNorm_iSup`, `PaperLib.MeasureTheory.GrandLebesgueSpace`,
  `PaperLib.MeasureTheory.grandLebesgueSubmodule`: Minkowski inequality, definiteness,
  Beppo Levi convergence, submodules, and complete Banach space.
* `PaperLib.MeasureTheory.eLpNorm_grandDensityMeasure_le`,
  `PaperLib.MeasureTheory.eGrandLebesgueNorm_le_of_integrable`,
  `PaperLib.MeasureTheory.integrable_iff_exists_eGrandLebesgueNorm_le`,
  `PaperLib.MeasureTheory.eGrandLebesgueNorm_le_of_le_exponent`,
  `PaperLib.MeasureTheory.lintegral_grandDensity_le_interp`,
  `PaperLib.MeasureTheory.tendsto_iSup_Icc_grandDensity_zero`,
  `PaperLib.MeasureTheory.not_exists_eClassicalGrandLebesgueNorm_le`: embeddings, log-convexity
  interpolation, compact-window tail convergence, and classical non-equivalence.

## References

* T. Iwaniec, C. Sbordone, *On the integrability of the Jacobian under minimal hypotheses*,
  Arch. Rational Mech. Anal. 119 (1992), 129–143, DOI: `10.1007/bf00375119`.
* A. Fiorenza, G. E. Karadzhov, *Grand and small Lebesgue spaces and their analogs*,
  Z. Anal. Anwend. 23 (2004), 657–681, DOI: `10.4171/zaa/1215`.
* A. Fiorenza, B. Gupta, P. Jain, *The maximal theorem for weighted grand Lebesgue spaces*,
  Studia Math. 188 (2008), 123–133, DOI: `10.4064/sm188-2-2`.
* H. Triebel, *Theory of Function Spaces*, Springer, 1983, ISBN: `9783034604154`.
* D. E. Edmunds, W. D. Evans, *Hardy Operators, Function Spaces and Embeddings*, Springer, 2004,
  DOI: `10.1007/978-3-662-07731-3`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Core Definitions and Elementary API (`subsec:gl-spaces`, `def:gl-space`) -/

section Definitions

/-- The weighted measure `dμ_{p, a, ε}(x) = a(x)^{ε / p} dμ(x)` at parameter `ε`. -/
@[expose] noncomputable def grandDensityMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ) (a : X → ℝ) (ε : ℝ) : Measure X :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (a x) ^ (ε / p))

/-- The generalized grand Lebesgue extended functional of `f : X → F` with exponent `p` and
grandizer `a : X → ℝ` with respect to `μ`. -/
@[expose] noncomputable def eGrandLebesgueNorm {X F : Type*} [MeasurableSpace X]
    [TopologicalSpace F] [ENorm F] (μ : Measure X) (p : ℝ) (a : X → ℝ) (f : X → F) : ℝ≥0∞ :=
  ⨆ ε ∈ Set.Ioc (0 : ℝ) (p - 1),
    ENNReal.ofReal ε * eLpNorm f (ENNReal.ofReal (p - ε)) (grandDensityMeasure μ p a ε)

/-- Membership of `f : X → F` in the generalized grand Lebesgue class `L_a^{p)}(X, F; μ)`. -/
@[expose] def MemGrandLebesgue {X F : Type*} [MeasurableSpace X] [TopologicalSpace F] [ENorm F]
    (μ : Measure X) (p : ℝ) (a : X → ℝ) (f : X → F) : Prop :=
  AEStronglyMeasurable f μ ∧ eGrandLebesgueNorm μ p a f < ⊤

/-- Membership of `f : X → F` in the local generalized grand Lebesgue class
`(L_a^{p)}(X, F; μ))_loc`. -/
@[expose] def MemLocGrandLebesgue {X F : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [TopologicalSpace F] [ENorm F] (μ : Measure X) (p : ℝ) (a : X → ℝ) (f : X → F) : Prop :=
  AEStronglyMeasurable f μ ∧
    ∀ K : Set X, IsCompact K → eGrandLebesgueNorm (μ.restrict K) p a f < ⊤

/-- The classical Iwaniec–Sbordone / Umarkhadzhiev grand Lebesgue extended functional with weight
`a(x)^ε` and prefactor `ε ^ (θ / (p - ε))`. -/
@[expose] noncomputable def eClassicalGrandLebesgueNorm {X F : Type*} [MeasurableSpace X]
    [TopologicalSpace F] [ENorm F] (μ : Measure X) (p θ : ℝ) (a : X → ℝ) (f : X → F) : ℝ≥0∞ :=
  ⨆ ε ∈ Set.Ioc (0 : ℝ) (p - 1),
    ENNReal.ofReal (ε ^ (θ / (p - ε))) *
      eLpNorm f (ENNReal.ofReal (p - ε)) (μ.withDensity (fun x ↦ ENNReal.ofReal (a x) ^ ε))

variable {X F F' : Type*} [MeasurableSpace X] [TopologicalSpace F] [ENorm F]
  [TopologicalSpace F'] [ENorm F'] {μ ν : Measure X} {p θ ε : ℝ} {a b : X → ℝ}
  {f f₁ f₂ : X → F} {g : X → F'} {C : ℝ≥0∞}
theorem grandDensityMeasure_def (μ : Measure X) (p : ℝ) (a : X → ℝ) (ε : ℝ) :
    grandDensityMeasure μ p a ε = μ.withDensity (fun x ↦ ENNReal.ofReal (a x) ^ (ε / p)) := rfl
theorem eGrandLebesgueNorm_def (μ : Measure X) (p : ℝ) (a : X → ℝ) (f : X → F) :
    eGrandLebesgueNorm μ p a f = ⨆ ε ∈ Set.Ioc (0 : ℝ) (p - 1),
      ENNReal.ofReal ε * eLpNorm f (ENNReal.ofReal (p - ε)) (grandDensityMeasure μ p a ε) := rfl
theorem memGrandLebesgue_def (μ : Measure X) (p : ℝ) (a : X → ℝ) (f : X → F) :
    MemGrandLebesgue μ p a f = (AEStronglyMeasurable f μ ∧ eGrandLebesgueNorm μ p a f < ⊤) := rfl
theorem memGrandLebesgue_iff :
    MemGrandLebesgue μ p a f ↔ AEStronglyMeasurable f μ ∧ eGrandLebesgueNorm μ p a f < ⊤ := Iff.rfl
theorem memLocGrandLebesgue_def [TopologicalSpace X] (μ : Measure X) (p : ℝ) (a : X → ℝ)
    (f : X → F) : MemLocGrandLebesgue μ p a f = (AEStronglyMeasurable f μ ∧
      ∀ K : Set X, IsCompact K → eGrandLebesgueNorm (μ.restrict K) p a f < ⊤) := rfl
theorem memLocGrandLebesgue_iff [TopologicalSpace X] :
    MemLocGrandLebesgue μ p a f ↔ AEStronglyMeasurable f μ ∧
      ∀ K : Set X, IsCompact K → eGrandLebesgueNorm (μ.restrict K) p a f < ⊤ := Iff.rfl
theorem eClassicalGrandLebesgueNorm_def (μ : Measure X) (p θ : ℝ) (a : X → ℝ) (f : X → F) :
    eClassicalGrandLebesgueNorm μ p θ a f = ⨆ ε ∈ Set.Ioc (0 : ℝ) (p - 1),
      ENNReal.ofReal (ε ^ (θ / (p - ε))) *
        eLpNorm f (ENNReal.ofReal (p - ε)) (μ.withDensity (fun x ↦ ENNReal.ofReal (a x) ^ ε)) := rfl

/-- Introduction bound for `eGrandLebesgueNorm` at `ε ∈ Set.Ioc 0 (p - 1)`. -/
theorem mul_eLpNorm_le_eGrandLebesgueNorm (hε : ε ∈ Set.Ioc (0 : ℝ) (p - 1)) :
    ENNReal.ofReal ε * eLpNorm f (ENNReal.ofReal (p - ε)) (grandDensityMeasure μ p a ε) ≤
      eGrandLebesgueNorm μ p a f :=
  le_biSup (fun r ↦ ENNReal.ofReal r *
    eLpNorm f (ENNReal.ofReal (p - r)) (grandDensityMeasure μ p a r)) hε
/-- Universal upper-bound characterization of `eGrandLebesgueNorm`. -/
theorem eGrandLebesgueNorm_le_iff :
    eGrandLebesgueNorm μ p a f ≤ C ↔ ∀ ε ∈ Set.Ioc (0 : ℝ) (p - 1),
      ENNReal.ofReal ε * eLpNorm f (ENNReal.ofReal (p - ε)) (grandDensityMeasure μ p a ε) ≤ C :=
  iSup₂_le_iff
/-- Introduction bound for `eClassicalGrandLebesgueNorm` at `ε ∈ Set.Ioc 0 (p - 1)`. -/
theorem mul_eLpNorm_le_eClassicalGrandLebesgueNorm (hε : ε ∈ Set.Ioc (0 : ℝ) (p - 1)) :
    ENNReal.ofReal (ε ^ (θ / (p - ε))) *
        eLpNorm f (ENNReal.ofReal (p - ε)) (μ.withDensity (fun x ↦ ENNReal.ofReal (a x) ^ ε)) ≤
      eClassicalGrandLebesgueNorm μ p θ a f :=
  le_biSup (fun r ↦ ENNReal.ofReal (r ^ (θ / (p - r))) *
    eLpNorm f (ENNReal.ofReal (p - r)) (μ.withDensity (fun x ↦ ENNReal.ofReal (a x) ^ r))) hε
/-- Universal upper-bound characterization of `eClassicalGrandLebesgueNorm`. -/
theorem eClassicalGrandLebesgueNorm_le_iff :
    eClassicalGrandLebesgueNorm μ p θ a f ≤ C ↔ ∀ ε ∈ Set.Ioc (0 : ℝ) (p - 1),
      ENNReal.ofReal (ε ^ (θ / (p - ε))) *
        eLpNorm f (ENNReal.ofReal (p - ε)) (μ.withDensity (fun x ↦ ENNReal.ofReal (a x) ^ ε)) ≤ C :=
  iSup₂_le_iff
theorem MemGrandLebesgue.aestronglyMeasurable (hf : MemGrandLebesgue μ p a f) :
    AEStronglyMeasurable f μ := hf.1
theorem MemGrandLebesgue.eGrandLebesgueNorm_lt_top (hf : MemGrandLebesgue μ p a f) :
    eGrandLebesgueNorm μ p a f < ⊤ := hf.2
theorem MemGrandLebesgue.eGrandLebesgueNorm_ne_top (hf : MemGrandLebesgue μ p a f) :
    eGrandLebesgueNorm μ p a f ≠ ⊤ := hf.2.ne

@[simp, grind =] theorem grandDensityMeasure_measure_zero (p : ℝ) (a : X → ℝ) (ε : ℝ) :
    grandDensityMeasure (0 : Measure X) p a ε = 0 := by simp [grandDensityMeasure_def]
@[simp, grind =] theorem grandDensityMeasure_zero_eps (μ : Measure X) (p : ℝ) (a : X → ℝ) :
    grandDensityMeasure μ p a 0 = μ := by simp [grandDensityMeasure_def]
@[simp, grind =] theorem grandDensityMeasure_const_one (μ : Measure X) (p ε : ℝ) :
    grandDensityMeasure μ p (fun _ ↦ (1 : ℝ)) ε = μ := by simp [grandDensityMeasure_def]

/-- Every `grandDensityMeasure μ p a ε` is absolutely continuous with respect to `μ`. -/
theorem grandDensityMeasure_absolutelyContinuous (μ : Measure X) (p : ℝ) (a : X → ℝ) (ε : ℝ) :
    grandDensityMeasure μ p a ε ≪ μ := withDensity_absolutelyContinuous μ _

/-- Commutation of `grandDensityMeasure` with restriction to a measurable set `s`. -/
theorem grandDensityMeasure_restrict (μ : Measure X) (p : ℝ) (a : X → ℝ) (ε : ℝ)
    {s : Set X} (hs : MeasurableSet s) :
    grandDensityMeasure (μ.restrict s) p a ε = (grandDensityMeasure μ p a ε).restrict s :=
  (restrict_withDensity hs _).symm

@[simp, grind =] theorem eGrandLebesgueNorm_measure_zero (p : ℝ) (a : X → ℝ) (f : X → F) :
    eGrandLebesgueNorm (0 : Measure X) p a f = 0 := by simp [eGrandLebesgueNorm_def]

/-- When `p ≤ 1`, `Set.Ioc 0 (p - 1)` is empty and `eGrandLebesgueNorm` vanishes. -/
theorem eGrandLebesgueNorm_of_le_one (hp : p ≤ 1) (μ : Measure X) (a : X → ℝ) (f : X → F) :
    eGrandLebesgueNorm μ p a f = 0 := by
  simp [eGrandLebesgueNorm_def, Set.Ioc_eq_empty (by linarith : ¬ (0 : ℝ) < p - 1)]

@[simp, grind =] theorem eClassicalGrandLebesgueNorm_measure_zero (p θ : ℝ) (a : X → ℝ)
    (f : X → F) : eClassicalGrandLebesgueNorm (0 : Measure X) p θ a f = 0 := by
  simp [eClassicalGrandLebesgueNorm_def]

/-- `μ`-a.e. congruence of `eGrandLebesgueNorm`. -/
theorem eGrandLebesgueNorm_congr_ae (h : f₁ =ᵐ[μ] f₂) :
    eGrandLebesgueNorm μ p a f₁ = eGrandLebesgueNorm μ p a f₂ :=
  iSup_congr fun ε ↦ iSup_congr fun _ ↦ congrArg (ENNReal.ofReal ε * ·) <|
    eLpNorm_congr_ae ((grandDensityMeasure_absolutelyContinuous μ p a ε).ae_le h)

/-- `μ`-a.e. congruence of `MemGrandLebesgue`. -/
theorem MemGrandLebesgue.congr_ae (hf₁ : MemGrandLebesgue μ p a f₁) (h : f₁ =ᵐ[μ] f₂) :
    MemGrandLebesgue μ p a f₂ := ⟨hf₁.1.congr h, eGrandLebesgueNorm_congr_ae h ▸ hf₁.2⟩
theorem memGrandLebesgue_congr_ae (h : f₁ =ᵐ[μ] f₂) :
    MemGrandLebesgue μ p a f₁ ↔ MemGrandLebesgue μ p a f₂ :=
  ⟨fun hf ↦ hf.congr_ae h, fun hf ↦ hf.congr_ae h.symm⟩

/-- Pointwise `μ`-a.e. extended-norm monotonicity of `eGrandLebesgueNorm` (solidness). -/
theorem eGrandLebesgueNorm_mono_ae (hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    eGrandLebesgueNorm μ p a f ≤ eGrandLebesgueNorm μ p a g :=
  eGrandLebesgueNorm_le_iff.mpr fun ε hε ↦
    (mul_le_mul_right (eLpNorm_mono_eNorm_ae
      (hf.mono_ac (grandDensityMeasure_absolutelyContinuous μ p a ε))
      ((grandDensityMeasure_absolutelyContinuous μ p a ε).ae_le h)) _).trans
      (mul_eLpNorm_le_eGrandLebesgueNorm hε)

/-- Pointwise `μ`-a.e. domination preserves `MemGrandLebesgue`. -/
theorem MemGrandLebesgue.mono_ae (hg : MemGrandLebesgue μ p a g)
    (hf : AEStronglyMeasurable f μ) (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    MemGrandLebesgue μ p a f := ⟨hf, (eGrandLebesgueNorm_mono_ae hf h).trans_lt hg.2⟩

private lemma grandDensityMeasure_mono_measure (hμν : μ ≤ ν) (p : ℝ) (a : X → ℝ) (ε : ℝ) :
    grandDensityMeasure μ p a ε ≤ grandDensityMeasure ν p a ε := fun s ↦ by
  let w : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (a x) ^ (ε / p)
  let t := toMeasurable (ν.withDensity w) s
  calc μ.withDensity w s ≤ μ.withDensity w t := measure_mono (subset_toMeasurable _ s)
    _ ≤ ν.withDensity w t := by
      rw [withDensity_apply _ (measurableSet_toMeasurable _ s),
        withDensity_apply _ (measurableSet_toMeasurable _ s)]
      exact lintegral_mono' (Measure.restrict_mono Subset.rfl hμν) le_rfl
    _ = ν.withDensity w s := measure_toMeasurable s

/-- Measure monotonicity of `eGrandLebesgueNorm`. -/
theorem eGrandLebesgueNorm_mono_measure (hμν : μ ≤ ν) (p : ℝ) (a : X → ℝ) (f : X → F) :
    eGrandLebesgueNorm μ p a f ≤ eGrandLebesgueNorm ν p a f :=
  eGrandLebesgueNorm_le_iff.mpr fun ε hε ↦
    (mul_le_mul_right (eLpNorm_mono_measure f (grandDensityMeasure_mono_measure hμν p a ε)) _).trans
      (mul_eLpNorm_le_eGrandLebesgueNorm hε)
/-- Restriction of the ambient measure decreases `eGrandLebesgueNorm`. -/
theorem eGrandLebesgueNorm_restrict_le (μ : Measure X) (s : Set X) (p : ℝ) (a : X → ℝ)
    (f : X → F) : eGrandLebesgueNorm (μ.restrict s) p a f ≤ eGrandLebesgueNorm μ p a f :=
  eGrandLebesgueNorm_mono_measure Measure.restrict_le_self p a f
/-- Global `MemGrandLebesgue` membership implies local `MemLocGrandLebesgue` membership. -/
theorem MemGrandLebesgue.memLocGrandLebesgue [TopologicalSpace X]
    (hf : MemGrandLebesgue μ p a f) : MemLocGrandLebesgue μ p a f :=
  ⟨hf.1, fun K _ ↦ (eGrandLebesgueNorm_restrict_le μ K p a f).trans_lt hf.2⟩

/-- Monotonicity of `eGrandLebesgueNorm` in the grandizer weight `a ≤ᵐ[μ] b`. -/
theorem eGrandLebesgueNorm_mono_weight (hab : a ≤ᵐ[μ] b) (p : ℝ) (f : X → F) :
    eGrandLebesgueNorm μ p a f ≤ eGrandLebesgueNorm μ p b f := by
  rcases le_or_gt p 1 with hp | hp
  · simp [eGrandLebesgueNorm_of_le_one hp]
  refine eGrandLebesgueNorm_le_iff.mpr fun ε hε ↦ ?_
  have hw : grandDensityMeasure μ p a ε ≤ grandDensityMeasure μ p b ε :=
    withDensity_mono <| hab.mono fun _ hx ↦
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx) (div_nonneg hε.1.le (by linarith))
  exact (mul_le_mul_right (eLpNorm_mono_measure f hw) _).trans
    (mul_eLpNorm_le_eGrandLebesgueNorm hε)

@[simp] theorem eGrandLebesgueNorm_enorm {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    (μ : Measure X) (p : ℝ) (a : X → ℝ) {f : X → E} (hf : AEStronglyMeasurable f μ) :
    eGrandLebesgueNorm μ p a (fun x ↦ ‖f x‖ₑ) = eGrandLebesgueNorm μ p a f :=
  iSup_congr fun ε ↦ iSup_congr fun _ ↦ congrArg (ENNReal.ofReal ε * ·) <|
    eLpNorm_eNorm f (hf.mono_ac (grandDensityMeasure_absolutelyContinuous μ p a ε))

@[simp] theorem eGrandLebesgueNorm_const_mul_ennreal (μ : Measure X) (p : ℝ) (a : X → ℝ)
    (c : ℝ≥0∞) (h : X → ℝ≥0∞) :
    eGrandLebesgueNorm μ p a (fun x ↦ c * h x) = c * eGrandLebesgueNorm μ p a h := by
  rw [eGrandLebesgueNorm_def, eGrandLebesgueNorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun ε ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun hε ↦ ?_
  rw [eLpNorm_const_mul_ennreal_of_pos (ENNReal.ofReal_pos.mpr (by linarith [hε.2])), mul_left_comm]

end Definitions

/-! ### 2. Indicators, Countable-Supremum Reduction, and Algebraic Structure
(`def:gl-space`, `lem:gl-countable-sup`, `thm:gl-banach-lattice`) -/

section IndicatorAndAlgebra

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ} {a : X → ℝ}

section ESeminormedAddMonoid

variable {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G]

@[simp, grind =] theorem eGrandLebesgueNorm_zero (μ : Measure X) (p : ℝ) (a : X → ℝ) :
    eGrandLebesgueNorm μ p a (0 : X → G) = 0 := by simp [eGrandLebesgueNorm_def]
@[simp] theorem memGrandLebesgue_zero (μ : Measure X) (p : ℝ) (a : X → ℝ) :
    MemGrandLebesgue μ p a (0 : X → G) := ⟨aestronglyMeasurable_zero, by simp⟩
@[simp] theorem memLocGrandLebesgue_zero [TopologicalSpace X] (μ : Measure X) (p : ℝ)
    (a : X → ℝ) : MemLocGrandLebesgue μ p a (0 : X → G) :=
  ⟨aestronglyMeasurable_zero, fun _ _ ↦ by simp⟩
@[simp, grind =] theorem eClassicalGrandLebesgueNorm_zero (μ : Measure X) (p θ : ℝ) (a : X → ℝ) :
    eClassicalGrandLebesgueNorm μ p θ a (0 : X → G) = 0 := by simp [eClassicalGrandLebesgueNorm_def]

/-- Indicator-restriction bridge for `eGrandLebesgueNorm`, valid for both Banach spaces
(`[NormedAddCommGroup G]`) and `G = ℝ≥0∞`. -/
theorem eGrandLebesgueNorm_indicator_eq_restrict {s : Set X} (hs : MeasurableSet s)
    (μ : Measure X) (p : ℝ) (a : X → ℝ) (f : X → G) :
    eGrandLebesgueNorm μ p a (s.indicator f) = eGrandLebesgueNorm (μ.restrict s) p a f :=
  iSup_congr fun ε ↦ iSup_congr fun _ ↦ congrArg (ENNReal.ofReal ε * ·) <| by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
      grandDensityMeasure_restrict μ p a ε hs]

/-- Multiplying by the indicator of a measurable set decreases `eGrandLebesgueNorm`. -/
theorem eGrandLebesgueNorm_indicator_le {s : Set X} (hs : MeasurableSet s)
    (μ : Measure X) (p : ℝ) (a : X → ℝ) (f : X → G) :
    eGrandLebesgueNorm μ p a (s.indicator f) ≤ eGrandLebesgueNorm μ p a f :=
  (eGrandLebesgueNorm_indicator_eq_restrict hs μ p a f).trans_le
    (eGrandLebesgueNorm_restrict_le μ s p a f)
theorem memGrandLebesgue_indicator_iff_restrict {s : Set X} (hs : MeasurableSet s) {f : X → G} :
    MemGrandLebesgue μ p a (s.indicator f) ↔ MemGrandLebesgue (μ.restrict s) p a f := by
  rw [memGrandLebesgue_iff, memGrandLebesgue_iff, aestronglyMeasurable_indicator_iff hs,
    eGrandLebesgueNorm_indicator_eq_restrict hs]

/-- On a `T2Space` with open sets measurable, `MemLocGrandLebesgue` is equivalent to global
`MemGrandLebesgue` of `K.indicator f` for every compact set `K`. -/
theorem memLocGrandLebesgue_iff_indicator [TopologicalSpace X] [OpensMeasurableSpace X] [T2Space X]
    {f : X → G} :
    MemLocGrandLebesgue μ p a f ↔ AEStronglyMeasurable f μ ∧
      ∀ K : Set X, IsCompact K → MemGrandLebesgue μ p a (K.indicator f) :=
  and_congr_right fun hf ↦ forall₂_congr fun K hK ↦ by
    rw [memGrandLebesgue_indicator_iff_restrict hK.isClosed.measurableSet, memGrandLebesgue_iff,
      and_iff_right hf.restrict]

section ContinuousAdd

variable [ContinuousAdd G]

/-- Minkowski triangle inequality for `eGrandLebesgueNorm`, valid for Banach spaces and `ℝ≥0∞`. -/
theorem eGrandLebesgueNorm_add_le (μ : Measure X) (p : ℝ) (a : X → ℝ) (f g : X → G) :
    eGrandLebesgueNorm μ p a (f + g) ≤
      eGrandLebesgueNorm μ p a f + eGrandLebesgueNorm μ p a g := by
  refine eGrandLebesgueNorm_le_iff.mpr fun ε hε ↦ ?_
  have hp1 : 1 ≤ ENNReal.ofReal (p - ε) :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith [hε.2])
  refine (mul_le_mul_right (eLpNorm_add_le hp1) _).trans ?_
  rw [mul_add]
  exact add_le_add (mul_eLpNorm_le_eGrandLebesgueNorm hε) (mul_eLpNorm_le_eGrandLebesgueNorm hε)

/-- Finite-sum Minkowski inequality for `eGrandLebesgueNorm`. -/
theorem eGrandLebesgueNorm_sum_le {H : Type*} [TopologicalSpace H] [ESeminormedAddCommMonoid H]
    [ContinuousAdd H] {ι : Type*} (μ : Measure X) (p : ℝ) (a : X → ℝ) (s : Finset ι)
    (f : ι → X → H) :
    eGrandLebesgueNorm μ p a (∑ i ∈ s, f i) ≤ ∑ i ∈ s, eGrandLebesgueNorm μ p a (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (eGrandLebesgueNorm_add_le μ p a (f i) _).trans (add_le_add le_rfl ih)

/-- Closure of `MemGrandLebesgue` under addition. -/
theorem MemGrandLebesgue.add {f g : X → G} (hf : MemGrandLebesgue μ p a f)
    (hg : MemGrandLebesgue μ p a g) : MemGrandLebesgue μ p a (f + g) :=
  ⟨hf.1.add hg.1,
    (eGrandLebesgueNorm_add_le μ p a f g).trans_lt (ENNReal.add_lt_top.mpr ⟨hf.2, hg.2⟩)⟩

end ContinuousAdd

end ESeminormedAddMonoid

section NormedGroup

variable {G : Type*} [NormedAddCommGroup G]

@[simp] theorem eGrandLebesgueNorm_norm (μ : Measure X) (p : ℝ) (a : X → ℝ) {f : X → G}
    (hf : AEStronglyMeasurable f μ) :
    eGrandLebesgueNorm μ p a (fun x ↦ ‖f x‖) = eGrandLebesgueNorm μ p a f :=
  iSup_congr fun ε ↦ iSup_congr fun _ ↦ congrArg (ENNReal.ofReal ε * ·) <|
    eLpNorm_norm f (hf.mono_ac (grandDensityMeasure_absolutelyContinuous μ p a ε))

@[simp, grind =] theorem eGrandLebesgueNorm_neg (μ : Measure X) (p : ℝ) (a : X → ℝ) (f : X → G) :
    eGrandLebesgueNorm μ p a (-f) = eGrandLebesgueNorm μ p a f := by simp [eGrandLebesgueNorm_def]
theorem MemGrandLebesgue.neg {f : X → G} (hf : MemGrandLebesgue μ p a f) :
    MemGrandLebesgue μ p a (-f) := ⟨hf.1.neg, by simpa using hf.2⟩
@[simp, grind =] theorem memGrandLebesgue_neg_iff {f : X → G} :
    MemGrandLebesgue μ p a (-f) ↔ MemGrandLebesgue μ p a f :=
  ⟨fun h ↦ neg_neg f ▸ h.neg, MemGrandLebesgue.neg⟩

/-- Subadditivity of `eGrandLebesgueNorm` under subtraction. -/
theorem eGrandLebesgueNorm_sub_le (μ : Measure X) (p : ℝ) (a : X → ℝ) (f g : X → G) :
    eGrandLebesgueNorm μ p a (f - g) ≤
      eGrandLebesgueNorm μ p a f + eGrandLebesgueNorm μ p a g := by
  simpa only [sub_eq_add_neg, eGrandLebesgueNorm_neg] using eGrandLebesgueNorm_add_le μ p a f (-g)
theorem MemGrandLebesgue.sub {f g : X → G} (hf : MemGrandLebesgue μ p a f)
    (hg : MemGrandLebesgue μ p a g) : MemGrandLebesgue μ p a (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Upper bound on `eGrandLebesgueNorm` under bounded scalar multiplication. -/
theorem eGrandLebesgueNorm_const_smul_le {𝕜 : Type*} [NormedRing 𝕜] [MulActionWithZero 𝕜 G]
    [IsBoundedSMul 𝕜 G] (μ : Measure X) (p : ℝ) (a : X → ℝ) (c : 𝕜) (f : X → G) :
    eGrandLebesgueNorm μ p a (c • f) ≤ ‖c‖ₑ * eGrandLebesgueNorm μ p a f := by
  rw [eGrandLebesgueNorm_def, eGrandLebesgueNorm_def, ENNReal.mul_iSup]
  refine iSup_mono fun ε ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun _ ↦ ?_
  rw [mul_left_comm]; exact mul_le_mul_right eLpNorm_const_smul_le _

@[simp, grind =] theorem eGrandLebesgueNorm_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜]
    [Module 𝕜 G] [NormSMulClass 𝕜 G] (μ : Measure X) (p : ℝ) (a : X → ℝ) (c : 𝕜) (f : X → G) :
    eGrandLebesgueNorm μ p a (c • f) = ‖c‖ₑ * eGrandLebesgueNorm μ p a f := by
  rw [eGrandLebesgueNorm_def, eGrandLebesgueNorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun ε ↦ ?_
  rw [ENNReal.mul_iSup]
  exact iSup_congr fun _ ↦ by rw [eLpNorm_const_smul, mul_left_comm]
theorem MemGrandLebesgue.const_smul {𝕜 : Type*} [NormedRing 𝕜] [MulActionWithZero 𝕜 G]
    [IsBoundedSMul 𝕜 G] {f : X → G} (hf : MemGrandLebesgue μ p a f) (c : 𝕜) :
    MemGrandLebesgue μ p a (c • f) :=
  ⟨hf.1.const_smul c,
    (eGrandLebesgueNorm_const_smul_le μ p a c f).trans_lt (ENNReal.mul_lt_top eNorm_lt_top hf.2)⟩

/-- The generalized grand Lebesgue space `L_a^{p)}(X, G; μ)` as a `𝕜`-submodule of `X → G`. -/
@[expose] def grandLebesgueSubmodule (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 G] [IsBoundedSMul 𝕜 G]
    (μ : Measure X) (p : ℝ) (a : X → ℝ) : Submodule 𝕜 (X → G) where
  carrier := {f | MemGrandLebesgue μ p a f}
  zero_mem' := memGrandLebesgue_zero μ p a
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

@[simp, grind =] theorem mem_grandLebesgueSubmodule_iff {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 G]
    [IsBoundedSMul 𝕜 G] (μ : Measure X) (p : ℝ) (a : X → ℝ) {f : X → G} :
    f ∈ grandLebesgueSubmodule 𝕜 μ p a ↔ MemGrandLebesgue μ p a f := Iff.rfl

end NormedGroup

end IndicatorAndAlgebra

section CountableSupAndMeasurability

private lemma continuousAt_ennreal_const_rpow_of_pos (z : ℝ≥0∞) {s : ℝ} (hs : 0 < s) :
    ContinuousAt (fun r : ℝ ↦ z ^ r) s := by
  rcases eq_or_ne z 0 with rfl | hz0
  · refine (continuousAt_const (x := s) (y := (0 : ℝ≥0∞))).congr ?_
    filter_upwards [Ioi_mem_nhds hs] with r hr using (ENNReal.zero_rpow_of_pos hr).symm
  rcases eq_or_ne z ⊤ with rfl | hzt
  · refine (continuousAt_const (x := s) (y := (⊤ : ℝ≥0∞))).congr ?_
    filter_upwards [Ioi_mem_nhds hs] with r hr using (ENNReal.top_rpow_of_pos hr).symm
  lift z to ℝ≥0 using hzt
  have hz0' : z ≠ 0 := by simpa using hz0
  exact (ENNReal.continuous_coe.continuousAt.comp
    ((NNReal.continuousAt_rpow (x := z) (y := s) (.inl hz0')).comp
      (continuousAt_const.prodMk_nhds continuousAt_id))).congr
    (.of_forall fun r ↦ ENNReal.coe_rpow_of_ne_zero hz0' r)

private lemma eLpNorm_grandDensity_eq_lintegral {X F : Type*} [MeasurableSpace X]
    [TopologicalSpace F] [ENorm F] {μ : Measure X} {p ε : ℝ} {a : X → ℝ} {f : X → F}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (p - 1)) (ha : AEMeasurable a μ)
    (hf : AEStronglyMeasurable f μ) (hf_enorm : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) :
    eLpNorm f (ENNReal.ofReal (p - ε)) (grandDensityMeasure μ p a ε) =
      (∫⁻ x, ENNReal.ofReal (a x) ^ (ε / p) * ‖f x‖ₑ ^ (p - ε) ∂μ) ^ (1 / (p - ε)) := by
  have hpe : 0 < p - ε := by linarith [hε.2]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hpe).ne' ENNReal.ofReal_ne_top
    (hf.mono_ac (grandDensityMeasure_absolutelyContinuous μ p a ε)),
    ENNReal.toReal_ofReal hpe.le, grandDensityMeasure_def,
    lintegral_withDensity_eq_lintegral_mul₀ (ha.ennreal_ofReal.pow_const _) (hf_enorm.pow_const _)]
  rfl

/-- Countable rational supremum reduction of `eGrandLebesgueNorm` under explicit `AEMeasurable`
control on `‖f ·‖ₑ` (`1 < p`), without requiring `ContinuousENorm F`. -/
theorem eGrandLebesgueNorm_eq_iSup_rat_of_aemeasurable_enorm {X F : Type*} [MeasurableSpace X]
    [TopologicalSpace F] [ENorm F] {μ : Measure X} {p : ℝ} {a : X → ℝ} {f : X → F}
    (hp : 1 < p) (ha : AEMeasurable a μ) (hf : AEStronglyMeasurable f μ)
    (hf_enorm : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) :
    eGrandLebesgueNorm μ p a f =
      ⨆ q : {q : ℚ // (0 : ℝ) < q ∧ (q : ℝ) ≤ p - 1},
        ENNReal.ofReal (q : ℝ) *
          eLpNorm f (ENNReal.ofReal (p - q)) (grandDensityMeasure μ p a q) := by
  set R := ⨆ q : {q : ℚ // (0 : ℝ) < q ∧ (q : ℝ) ≤ p - 1},
    ENNReal.ofReal (q : ℝ) * eLpNorm f (ENNReal.ofReal (p - q)) (grandDensityMeasure μ p a q)
  refine le_antisymm ?_ (iSup_le fun q ↦ mul_eLpNorm_le_eGrandLebesgueNorm ⟨q.2.1, q.2.2⟩)
  rcases eq_or_ne R ⊤ with hR | hR
  · simp [hR]
  refine eGrandLebesgueNorm_le_iff.mpr fun ε hε ↦ ?_
  have hp0 : 0 < p := by linarith
  have hpe : 0 < p - ε := by linarith [hε.2]
  have hex : ∀ k : ℕ, ∃ q : ℚ, ε * (k + 1 : ℝ) / (k + 2 : ℝ) < q ∧ (q : ℝ) < ε := fun k ↦ by
    refine exists_rat_btwn ?_
    rw [div_lt_iff₀ (by positivity)]; nlinarith [hε.1]
  choose q hq_lo hq_hi using hex
  have hq_pos : ∀ k, (0 : ℝ) < q k := fun k ↦
    lt_trans (div_pos (mul_pos hε.1 (by positivity)) (by positivity)) (hq_lo k)
  have hq_mem : ∀ k, (q k : ℝ) ∈ Set.Ioc (0 : ℝ) (p - 1) := fun k ↦
    ⟨hq_pos k, (hq_hi k).le.trans hε.2⟩
  have hq_tendsto : Tendsto (fun k ↦ (q k : ℝ)) atTop (𝓝 ε) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun k ↦ (hq_lo k).le) (fun k ↦ (hq_hi k).le)
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
      rw [show (fun k : ℕ ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2)) =
        fun k : ℕ ↦ (1 : ℝ) - (1 : ℝ) / ((k : ℝ) + 2) from funext fun k ↦ by field_simp; ring]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    simpa [mul_div_assoc] using h1.const_mul ε
  have hpt : ∀ x : X, Tendsto
      (fun k ↦ ENNReal.ofReal (a x) ^ ((q k : ℝ) / p) * ‖f x‖ₑ ^ (p - (q k : ℝ)))
      atTop (𝓝 (ENNReal.ofReal (a x) ^ (ε / p) * ‖f x‖ₑ ^ (p - ε))) := fun x ↦ by
    rcases le_or_gt (a x) 0 with hax | hax
    · have hzero : ∀ r : ℝ, 0 < r →
          ENNReal.ofReal (a x) ^ (r / p) * ‖f x‖ₑ ^ (p - r) = 0 := fun r hr ↦ by
        rw [ENNReal.ofReal_of_nonpos hax, ENNReal.zero_rpow_of_pos (div_pos hr hp0), zero_mul]
      simp_rw [hzero _ (hq_pos _), hzero _ hε.1]; exact tendsto_const_nhds
    · exact ENNReal.Tendsto.mul
        ((continuousAt_ennreal_const_rpow_of_pos _ (div_pos hε.1 hp0)).tendsto.comp
          (hq_tendsto.div_const p))
        (.inl (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hax) ENNReal.ofReal_ne_top).ne')
        ((continuousAt_ennreal_const_rpow_of_pos _ hpe).tendsto.comp
          (tendsto_const_nhds.sub hq_tendsto))
        (.inr (ENNReal.rpow_ne_top_of_nonneg (div_nonneg hε.1.le hp0.le) ENNReal.ofReal_ne_top))
  let I : ℝ → ℝ≥0∞ := fun r ↦ ∫⁻ x, ENNReal.ofReal (a x) ^ (r / p) * ‖f x‖ₑ ^ (p - r) ∂μ
  have hI_le : ∀ k : ℕ, I (q k) ≤ ENNReal.ofReal ((R.toReal / (q k : ℝ)) ^ (p - (q k : ℝ))) := by
    intro k
    have hqk : ENNReal.ofReal (q k : ℝ) * I (q k) ^ (1 / (p - (q k : ℝ))) ≤ R := by
      rw [← eLpNorm_grandDensity_eq_lintegral (hq_mem k) ha hf hf_enorm]
      exact le_iSup (fun q' : {q : ℚ // (0 : ℝ) < q ∧ (q : ℝ) ≤ p - 1} ↦
        ENNReal.ofReal (q' : ℝ) *
          eLpNorm f (ENNReal.ofReal (p - q')) (grandDensityMeasure μ p a q'))
        ⟨q k, hq_pos k, (hq_mem k).2⟩
    have hpqk : 0 < p - (q k : ℝ) := by linarith [(hq_mem k).2]
    have hdiv : I (q k) ^ (1 / (p - (q k : ℝ))) ≤ ENNReal.ofReal (R.toReal / (q k : ℝ)) := by
      rw [ENNReal.ofReal_div_of_pos (hq_pos k), ENNReal.ofReal_toReal hR,
        ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr (hq_pos k)).ne')
          (.inl ENNReal.ofReal_ne_top), mul_comm]
      exact hqk
    have hrpow := ENNReal.rpow_le_rpow hdiv hpqk.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hpqk.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (div_nonneg ENNReal.toReal_nonneg (hq_pos k).le)
        hpqk.le] at hrpow
  have hFatou : I ε ≤ liminf (fun k ↦ I (q k)) atTop := by
    rw [show I ε = ∫⁻ x, liminf (fun k ↦
        ENNReal.ofReal (a x) ^ ((q k : ℝ) / p) * ‖f x‖ₑ ^ (p - (q k : ℝ))) atTop ∂μ from
      lintegral_congr fun x ↦ (hpt x).liminf_eq.symm]
    exact lintegral_liminf_le' fun k ↦ (ha.ennreal_ofReal.pow_const _).mul (hf_enorm.pow_const _)
  have hRHS_tendsto : Tendsto
      (fun k ↦ ENNReal.ofReal ((R.toReal / (q k : ℝ)) ^ (p - (q k : ℝ))))
      atTop (𝓝 (ENNReal.ofReal ((R.toReal / ε) ^ (p - ε)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp <|
      (tendsto_const_nhds.div hq_tendsto hε.1.ne').rpow
        (tendsto_const_nhds.sub hq_tendsto) (.inr hpe)
  have hIε_le : I ε ≤ ENNReal.ofReal ((R.toReal / ε) ^ (p - ε)) :=
    hFatou.trans <| (liminf_le_liminf (.of_forall hI_le)).trans_eq hRHS_tendsto.liminf_eq
  rw [eLpNorm_grandDensity_eq_lintegral hε ha hf hf_enorm]
  have hdiv_nn : 0 ≤ R.toReal / ε := div_nonneg ENNReal.toReal_nonneg hε.1.le
  have hpow := ENNReal.rpow_le_rpow hIε_le (one_div_nonneg.mpr hpe.le)
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hdiv_nn _) (one_div_nonneg.mpr hpe.le),
    ← Real.rpow_mul hdiv_nn, mul_one_div_cancel hpe.ne', Real.rpow_one] at hpow
  refine (mul_le_mul_right hpow _).trans ?_
  rw [← ENNReal.ofReal_mul hε.1.le, mul_div_cancel₀ _ hε.1.ne', ENNReal.ofReal_toReal hR]

/-- **Countable rational supremum reduction** (`lem:gl-countable-sup`): for `1 < p`, `AEMeasurable`
grandizer `a`, and `AEStronglyMeasurable` map `f` into a `ContinuousENorm` space, the uncountable
supremum defining `eGrandLebesgueNorm` agrees with the supremum over rationals `q ∈ (0, p - 1]`. -/
theorem eGrandLebesgueNorm_eq_iSup_rat {X F : Type*} [MeasurableSpace X]
    [TopologicalSpace F] [ContinuousENorm F] {μ : Measure X} {p : ℝ} {a : X → ℝ} {f : X → F}
    (hp : 1 < p) (ha : AEMeasurable a μ) (hf : AEStronglyMeasurable f μ) :
    eGrandLebesgueNorm μ p a f = ⨆ q : {q : ℚ // (0 : ℝ) < q ∧ (q : ℝ) ≤ p - 1},
      ENNReal.ofReal (q : ℝ) *
        eLpNorm f (ENNReal.ofReal (p - q)) (grandDensityMeasure μ p a q) :=
  eGrandLebesgueNorm_eq_iSup_rat_of_aemeasurable_enorm hp ha hf hf.eNorm

/-- **Borel measurability of parametrized grand Lebesgue norms** (`lem:gl-countable-sup`). -/
theorem measurable_eGrandLebesgueNorm_param {X Y F : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [TopologicalSpace F] [ENorm F] {μ : Measure X} [SFinite μ]
    {p : ℝ} {a : X → ℝ} {F_param : Y → X → F} (hp : 1 < p) (ha : Measurable a)
    (hF_meas : Measurable (Function.uncurry fun y x ↦ ‖F_param y x‖ₑ))
    (hF : ∀ y, AEStronglyMeasurable (F_param y) μ) :
    Measurable fun y ↦ eGrandLebesgueNorm μ p a (F_param y) := by
  have hfiber : ∀ y, AEMeasurable (fun x ↦ ‖F_param y x‖ₑ) μ := fun y ↦
    (hF_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have heq : (fun y ↦ eGrandLebesgueNorm μ p a (F_param y)) =
      fun y ↦ ⨆ q : {q : ℚ // (0 : ℝ) < q ∧ (q : ℝ) ≤ p - 1}, ENNReal.ofReal (q : ℝ) *
        (∫⁻ x, ENNReal.ofReal (a x) ^ ((q : ℝ) / p) * ‖F_param y x‖ₑ ^ (p - (q : ℝ)) ∂μ) ^
          (1 / (p - (q : ℝ))) := funext fun y ↦ by
    rw [eGrandLebesgueNorm_eq_iSup_rat_of_aemeasurable_enorm hp ha.aemeasurable (hF y) (hfiber y)]
    exact iSup_congr fun q ↦ congrArg (ENNReal.ofReal (q : ℝ) * ·) <|
      eLpNorm_grandDensity_eq_lintegral ⟨q.2.1, q.2.2⟩ ha.aemeasurable (hF y) (hfiber y)
  rw [heq]
  exact .iSup fun q ↦ ((((ha.ennreal_ofReal.pow_const _).comp measurable_snd).mul
    (hF_meas.pow_const _)).lintegral_prod_right.pow_const _).const_mul _

end CountableSupAndMeasurability

/-! ### 3. Definiteness, Beppo Levi Monotone Convergence, and Banach Space Structure
(`thm:gl-banach-lattice`) -/

section LatticeAndDefiniteness

/-- Mixin asserting that a grandizer weight `a : X → ℝ` is `μ`-a.e. measurable and strictly
positive `μ`-almost everywhere. -/
class IsAEPosMeasurable {X : Type*} [MeasurableSpace X] (μ : Measure X) (a : X → ℝ) : Prop where
  /-- Almost everywhere measurability of the grandizer weight `a`. -/
  aemeasurable : AEMeasurable a μ
  /-- Almost everywhere strict positivity of the grandizer weight `a`. -/
  ae_pos : ∀ᵐ x ∂μ, 0 < a x

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ} {a : X → ℝ}

/-- Every positive constant is an `IsAEPosMeasurable` grandizer. -/
theorem IsAEPosMeasurable.of_const (μ : Measure X) {c : ℝ} (hc : 0 < c) :
    IsAEPosMeasurable μ (fun _ ↦ c) := ⟨aemeasurable_const, .of_forall fun _ ↦ hc⟩
/-- The unit grandizer `a ≡ 1` is `IsAEPosMeasurable` for every measure `μ`. -/
instance instIsAEPosMeasurableConstOne (μ : Measure X) :
    IsAEPosMeasurable μ (fun _ ↦ (1 : ℝ)) := IsAEPosMeasurable.of_const μ one_pos
/-- Restriction of the measure preserves `IsAEPosMeasurable`. -/
instance instIsAEPosMeasurableRestrict [h : IsAEPosMeasurable μ a] (s : Set X) :
    IsAEPosMeasurable (μ.restrict s) a := ⟨h.aemeasurable.restrict, ae_restrict_of_ae h.ae_pos⟩

/-- Mutual absolute continuity of `grandDensityMeasure μ p a ε` and `μ`. -/
theorem grandDensityMeasure_ae_iff {P : X → Prop} {ε : ℝ}
    (ha : AEMeasurable a μ) (ha_pos : ∀ᵐ x ∂μ, 0 < a x) :
    (∀ᵐ x ∂grandDensityMeasure μ p a ε, P x) ↔ ∀ᵐ x ∂μ, P x := by
  rw [grandDensityMeasure_def, ae_withDensity_iff' (ha.ennreal_ofReal.pow_const _)]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono fun _ hx _ ↦ hx⟩
  filter_upwards [h, ha_pos] with x hx hax
  exact hx (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hax) ENNReal.ofReal_ne_top).ne'

private lemma ae_grandDensityMeasure {P : X → Prop} {ε : ℝ} (h : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ x ∂grandDensityMeasure μ p a ε, P x :=
  (grandDensityMeasure_absolutelyContinuous μ p a ε).ae_le h

/-- Vanishing of `‖f ·‖ₑ` `μ`-almost everywhere forces `eGrandLebesgueNorm μ p a f = 0`. -/
theorem eGrandLebesgueNorm_eq_zero_of_ae_enorm_zero {F : Type*} [TopologicalSpace F] [ENorm F]
    {f : X → F} (hf : AEStronglyMeasurable f μ) (hf0 : ∀ᵐ x ∂μ, ‖f x‖ₑ = 0) :
    eGrandLebesgueNorm μ p a f = 0 := by
  refine le_antisymm (eGrandLebesgueNorm_le_iff.mpr fun ε _ ↦ ?_) zero_le
  rw [eLpNorm_zero_of_ae_eNorm_zero'
    (hf.mono_ac (grandDensityMeasure_absolutelyContinuous μ p a ε))
    (ae_grandDensityMeasure (p := p) (a := a) (ε := ε) hf0), mul_zero]

/-- **Definiteness of `eGrandLebesgueNorm`** (`thm:gl-banach-lattice`): for `1 < p`, `AEMeasurable`
and `μ`-a.e. positive grandizer `a`, and `AEStronglyMeasurable` map `f` into a `ContinuousENorm`
space, `eGrandLebesgueNorm μ p a f = 0 ↔ ∀ᵐ x ∂μ, ‖f x‖ₑ = 0`. -/
theorem eGrandLebesgueNorm_eq_zero_iff {F : Type*} [TopologicalSpace F] [ContinuousENorm F]
    {f : X → F} (hp : 1 < p) (ha : AEMeasurable a μ) (ha_pos : ∀ᵐ x ∂μ, 0 < a x)
    (hf : AEStronglyMeasurable f μ) :
    eGrandLebesgueNorm μ p a f = 0 ↔ ∀ᵐ x ∂μ, ‖f x‖ₑ = 0 := by
  refine ⟨fun h0 ↦ ?_, eGrandLebesgueNorm_eq_zero_of_ae_enorm_zero hf⟩
  have hε : p - 1 ∈ Set.Ioc (0 : ℝ) (p - 1) := ⟨by linarith, le_rfl⟩
  have hac := hf.mono_ac (grandDensityMeasure_absolutelyContinuous μ p a (p - 1))
  have hmul := h0 ▸ mul_eLpNorm_le_eGrandLebesgueNorm (f := f) hε
  rw [nonpos_iff_eq_zero, mul_eq_zero,
    or_iff_right (ENNReal.ofReal_pos.mpr (by linarith)).ne', sub_sub_cancel, ENNReal.ofReal_one,
    eLpNorm_one_eq_lintegral_eNorm hac, lintegral_eq_zero_iff' hac.eNorm] at hmul
  exact (grandDensityMeasure_ae_iff ha ha_pos).mp hmul

/-- Normed-group definiteness of `eGrandLebesgueNorm` (`1 < p`, `[IsAEPosMeasurable μ a]`). -/
theorem eGrandLebesgueNorm_eq_zero_iff_ae_eq_zero {G : Type*} [NormedAddCommGroup G] {f : X → G}
    (hp : 1 < p) [IsAEPosMeasurable μ a] (hf : AEStronglyMeasurable f μ) :
    eGrandLebesgueNorm μ p a f = 0 ↔ f =ᵐ[μ] 0 :=
  (eGrandLebesgueNorm_eq_zero_iff hp IsAEPosMeasurable.aemeasurable
    IsAEPosMeasurable.ae_pos hf).trans (eventually_congr <| .of_forall fun _ ↦ eNorm_eq_zero)

/-- **Beppo Levi monotone convergence for `eGrandLebesgueNorm`** (`thm:gl-banach-lattice`),
`μ`-almost everywhere version (`∀ k, g k ≤ᵐ[μ] g (k + 1)`). -/
theorem eGrandLebesgueNorm_iSup_ae {g : ℕ → X → ℝ≥0∞} (hg : ∀ k, AEMeasurable (g k) μ)
    (hmono : ∀ k, g k ≤ᵐ[μ] g (k + 1)) :
    eGrandLebesgueNorm μ p a (fun x ↦ ⨆ k, g k x) = ⨆ k, eGrandLebesgueNorm μ p a (g k) := by
  rw [eGrandLebesgueNorm_def]
  have hinner : ∀ ε ∈ Set.Ioc (0 : ℝ) (p - 1),
      ENNReal.ofReal ε * eLpNorm (fun x ↦ ⨆ k, g k x) (ENNReal.ofReal (p - ε))
          (grandDensityMeasure μ p a ε) =
        ⨆ k, ENNReal.ofReal ε *
          eLpNorm (g k) (ENNReal.ofReal (p - ε)) (grandDensityMeasure μ p a ε) := fun ε hε ↦ by
    let ν := grandDensityMeasure μ p a ε
    have hpe : 0 < p - ε := by linarith [hε.2]
    have h0 : ENNReal.ofReal (p - ε) ≠ 0 := (ENNReal.ofReal_pos.mpr hpe).ne'
    have hgν : ∀ k, AEMeasurable (g k) ν := fun k ↦
      (hg k).mono_ac (grandDensityMeasure_absolutelyContinuous μ p a ε)
    have hmonoν : ∀ᵐ x ∂ν, Monotone (fun k ↦ (g k x) ^ (p - ε)) := by
      filter_upwards [ae_all_iff.mpr fun k ↦
        ae_grandDensityMeasure (p := p) (a := a) (ε := ε) (hmono k)] with x hx i j h
      exact ENNReal.rpow_le_rpow (monotone_nat_of_le_succ hx h) hpe.le
    let iso₁ := (ENNReal.strictMono_rpow_of_pos hpe).orderIsoOfSurjective _
      (ENNReal.rpow_left_bijective hpe.ne').2
    let iso₂ := (ENNReal.strictMono_rpow_of_pos (one_div_pos.mpr hpe)).orderIsoOfSurjective _
      (ENNReal.rpow_left_bijective (one_div_pos.mpr hpe).ne').2
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 ENNReal.ofReal_ne_top
      (AEMeasurable.iSup hgν).aestronglyMeasurable, ENNReal.toReal_ofReal hpe.le]
    have hpow : ∀ x, ‖⨆ k, g k x‖ₑ ^ (p - ε) = ⨆ k, ‖g k x‖ₑ ^ (p - ε) := fun x ↦ by
      simp only [eNorm_eq_self]; exact iso₁.map_iSup (fun k ↦ g k x)
    simp_rw [hpow]
    rw [lintegral_iSup' (fun k ↦ (hgν k).eNorm.pow_const _) (by simpa using hmonoν)]
    have hpow2 : (⨆ k, ∫⁻ x, ‖g k x‖ₑ ^ (p - ε) ∂ν) ^ (1 / (p - ε)) =
        ⨆ k, eLpNorm (g k) (ENNReal.ofReal (p - ε)) ν := by
      rw [show (⨆ k, ∫⁻ x, ‖g k x‖ₑ ^ (p - ε) ∂ν) ^ (1 / (p - ε)) =
        iso₂ (⨆ k, ∫⁻ x, ‖g k x‖ₑ ^ (p - ε) ∂ν) from rfl, iso₂.map_iSup]
      refine iSup_congr fun k ↦ ?_
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 ENNReal.ofReal_ne_top
        (hgν k).aestronglyMeasurable, ENNReal.toReal_ofReal hpe.le]; rfl
    rw [hpow2, ENNReal.mul_iSup]
  calc _ = ⨆ ε ∈ Set.Ioc (0 : ℝ) (p - 1), ⨆ k, ENNReal.ofReal ε *
          eLpNorm (g k) (ENNReal.ofReal (p - ε)) (grandDensityMeasure μ p a ε) :=
        iSup_congr fun ε ↦ iSup_congr fun hε ↦ hinner ε hε
    _ = ⨆ k, eGrandLebesgueNorm μ p a (g k) := by
        simp_rw [eGrandLebesgueNorm_def]; rw [iSup_comm]; exact iSup_congr fun _ ↦ iSup_comm

/-- **Beppo Levi monotone convergence for `eGrandLebesgueNorm`** (`thm:gl-banach-lattice`). -/
theorem eGrandLebesgueNorm_iSup {g : ℕ → X → ℝ≥0∞} (hg : ∀ k, AEMeasurable (g k) μ)
    (hmono : Monotone g) :
    eGrandLebesgueNorm μ p a (fun x ↦ ⨆ k, g k x) = ⨆ k, eGrandLebesgueNorm μ p a (g k) :=
  eGrandLebesgueNorm_iSup_ae hg fun k ↦ .of_forall (hmono (Nat.le_succ k))

end LatticeAndDefiniteness

noncomputable section BanachSpace

/-- The **generalized grand Lebesgue space** `L_a^{p)}(X, G; μ)` of `μ`-a.e. equivalence classes
`f : X →ₘ[μ] G` with `eGrandLebesgueNorm μ p a f < ⊤`, structured as an `AddSubgroup`. -/
@[expose] def GrandLebesgueSpace (G : Type*) [NormedAddCommGroup G] {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p : ℝ) (a : X → ℝ) : AddSubgroup (X →ₘ[μ] G) where
  carrier := {f | eGrandLebesgueNorm μ p a f < ⊤}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, eGrandLebesgueNorm_congr_ae AEEqFun.coeFn_zero, eGrandLebesgueNorm_zero]
    exact ENNReal.zero_lt_top
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, eGrandLebesgueNorm_congr_ae (AEEqFun.coeFn_add f g)]
    exact (eGrandLebesgueNorm_add_le μ p a f g).trans_lt (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)
  neg_mem' {f} hf := by
    rwa [Set.mem_ofPred_eq, eGrandLebesgueNorm_congr_ae (AEEqFun.coeFn_neg f),
      eGrandLebesgueNorm_neg]

variable {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G]
  {μ : Measure X} {p : ℝ} {a : X → ℝ}

@[simp] theorem eGrandLebesgueNorm_aeeqFun {f : X → G} (hf : AEStronglyMeasurable f μ) :
    eGrandLebesgueNorm μ p a (AEEqFun.mk f hf) = eGrandLebesgueNorm μ p a f :=
  eGrandLebesgueNorm_congr_ae (AEEqFun.coeFn_mk f hf)

/-- Projection of `f : X → G` satisfying `MemGrandLebesgue μ p a f` into `GrandLebesgueSpace`. -/
@[expose] def MemGrandLebesgue.toGrandLebesgue {f : X → G} (hf : MemGrandLebesgue μ p a f) :
    GrandLebesgueSpace G μ p a :=
  ⟨AEEqFun.mk f hf.aestronglyMeasurable, by
    change eGrandLebesgueNorm μ p a (AEEqFun.mk f hf.aestronglyMeasurable) < ⊤
    simpa using hf.eGrandLebesgueNorm_lt_top⟩

namespace GrandLebesgueSpace

/-- Coercion from `GrandLebesgueSpace G μ p a` to functions `X → G` via `AEEqFun`. -/
instance instCoeFun : CoeFun (GrandLebesgueSpace G μ p a) (fun _ ↦ X → G) :=
  ⟨fun f ↦ ((f : X →ₘ[μ] G) : X → G)⟩

@[ext] theorem ext {f g : GrandLebesgueSpace G μ p a} (h : (f : X → G) =ᵐ[μ] (g : X → G)) : f = g :=
  Subtype.ext (AEEqFun.ext h)
theorem mem_iff {f : X →ₘ[μ] G} :
    f ∈ GrandLebesgueSpace G μ p a ↔ eGrandLebesgueNorm μ p a f < ⊤ := Iff.rfl
theorem eGrandLebesgueNorm_lt_top (f : GrandLebesgueSpace G μ p a) :
    eGrandLebesgueNorm μ p a f < ⊤ := f.prop
theorem eGrandLebesgueNorm_ne_top (f : GrandLebesgueSpace G μ p a) :
    eGrandLebesgueNorm μ p a f ≠ ⊤ := f.prop.ne
protected theorem aestronglyMeasurable (f : GrandLebesgueSpace G μ p a) :
    AEStronglyMeasurable f μ := f.val.aestronglyMeasurable
protected theorem memGrandLebesgue (f : GrandLebesgueSpace G μ p a) :
    MemGrandLebesgue μ p a f := ⟨GrandLebesgueSpace.aestronglyMeasurable f, f.prop⟩
theorem coeFn_toGrandLebesgue {f : X → G} (hf : MemGrandLebesgue μ p a f) :
    (hf.toGrandLebesgue : X → G) =ᵐ[μ] f := AEEqFun.coeFn_mk f hf.aestronglyMeasurable

@[simp] theorem toGrandLebesgue_eq_iff {f g : X → G} (hf : MemGrandLebesgue μ p a f)
    (hg : MemGrandLebesgue μ p a g) : hf.toGrandLebesgue = hg.toGrandLebesgue ↔ f =ᵐ[μ] g :=
  ⟨fun h ↦ (coeFn_toGrandLebesgue hf).symm.trans (h ▸ coeFn_toGrandLebesgue hg),
    fun h ↦ ext ((coeFn_toGrandLebesgue hf).trans (h.trans (coeFn_toGrandLebesgue hg).symm))⟩
theorem coeFn_zero : ((0 : GrandLebesgueSpace G μ p a) : X → G) =ᵐ[μ] 0 := AEEqFun.coeFn_zero
theorem coeFn_neg (f : GrandLebesgueSpace G μ p a) :
    ((-f : GrandLebesgueSpace G μ p a) : X → G) =ᵐ[μ] -(f : X → G) := AEEqFun.coeFn_neg f.val
theorem coeFn_add (f g : GrandLebesgueSpace G μ p a) :
    ((f + g : GrandLebesgueSpace G μ p a) : X → G) =ᵐ[μ] (f : X → G) + (g : X → G) :=
  AEEqFun.coeFn_add f.val g.val
theorem coeFn_sub (f g : GrandLebesgueSpace G μ p a) :
    ((f - g : GrandLebesgueSpace G μ p a) : X → G) =ᵐ[μ] (f : X → G) - (g : X → G) :=
  AEEqFun.coeFn_sub f.val g.val
theorem eq_zero_iff_ae_eq_zero {f : GrandLebesgueSpace G μ p a} : f = 0 ↔ (f : X → G) =ᵐ[μ] 0 :=
  ⟨fun h ↦ h ▸ coeFn_zero, fun h ↦ ext (h.trans coeFn_zero.symm)⟩

/-- Norm on `GrandLebesgueSpace G μ p a` induced by `(eGrandLebesgueNorm μ p a f).toReal`. -/
instance instNorm : Norm (GrandLebesgueSpace G μ p a) where
  norm f := (eGrandLebesgueNorm μ p a f).toReal

/-- Nonnegative norm on `GrandLebesgueSpace G μ p a`. -/
instance instNNNorm : NNNorm (GrandLebesgueSpace G μ p a) where
  nnNorm f := ⟨‖f‖, ENNReal.toReal_nonneg⟩

/-- Metric distance on `GrandLebesgueSpace G μ p a`. -/
instance instDist : Dist (GrandLebesgueSpace G μ p a) where dist f g := ‖-f + g‖

/-- Extended metric distance on `GrandLebesgueSpace G μ p a`. -/
instance instEDist : EDist (GrandLebesgueSpace G μ p a) where
  edist f g := eGrandLebesgueNorm μ p a (-(f : X → G) + (g : X → G))
theorem norm_def (f : GrandLebesgueSpace G μ p a) :
    ‖f‖ = (eGrandLebesgueNorm μ p a f).toReal := rfl
theorem nnnorm_def (f : GrandLebesgueSpace G μ p a) :
    ‖f‖₊ = (eGrandLebesgueNorm μ p a f).toNNReal := rfl
@[simp] theorem norm_toGrandLebesgue {f : X → G} (hf : MemGrandLebesgue μ p a f) :
    ‖hf.toGrandLebesgue‖ = (eGrandLebesgueNorm μ p a f).toReal := by
  rw [norm_def, eGrandLebesgueNorm_congr_ae (coeFn_toGrandLebesgue hf)]
theorem dist_def (f g : GrandLebesgueSpace G μ p a) :
    dist f g = (eGrandLebesgueNorm μ p a ((f : X → G) - (g : X → G))).toReal := by
  change ‖-f + g‖ = _
  rw [norm_def, eGrandLebesgueNorm_congr_ae ((coeFn_add (-f) g).trans ((coeFn_neg f).add .rfl)),
    ← eGrandLebesgueNorm_neg]
  congr 2; ext x; simp [sub_eq_add_neg, add_comm]
theorem edist_def (f g : GrandLebesgueSpace G μ p a) :
    edist f g = eGrandLebesgueNorm μ p a ((f : X → G) - (g : X → G)) := by
  change eGrandLebesgueNorm μ p a (-(f : X → G) + (g : X → G)) = _
  rw [← eGrandLebesgueNorm_neg]; congr 1; ext x; simp [sub_eq_add_neg, add_comm]

protected theorem edist_dist (f g : GrandLebesgueSpace G μ p a) :
    edist f g = ENNReal.ofReal (dist f g) := by
  rw [edist_def, dist_def, ← eGrandLebesgueNorm_congr_ae (coeFn_sub f g),
    ENNReal.ofReal_toReal (eGrandLebesgueNorm_ne_top (f - g))]

/-- Seminormed additive commutative group structure on `GrandLebesgueSpace G μ p a`. -/
instance instSeminormedAddCommGroup :
    SeminormedAddCommGroup (GrandLebesgueSpace G μ p a) :=
  { AddGroupSeminorm.toSeminormedAddCommGroup
      { toFun := (norm : GrandLebesgueSpace G μ p a → ℝ)
        map_zero' := by
          rw [norm_def, eGrandLebesgueNorm_congr_ae coeFn_zero, eGrandLebesgueNorm_zero,
            ENNReal.toReal_zero]
        neg' := fun f ↦ by
          rw [norm_def, norm_def, eGrandLebesgueNorm_congr_ae (coeFn_neg f),
            eGrandLebesgueNorm_neg]
        add_le' := fun f g ↦ by
          rw [norm_def, norm_def, norm_def, ← ENNReal.toReal_add (eGrandLebesgueNorm_ne_top f)
            (eGrandLebesgueNorm_ne_top g)]
          exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨eGrandLebesgueNorm_ne_top f,
            eGrandLebesgueNorm_ne_top g⟩)
            ((eGrandLebesgueNorm_congr_ae (coeFn_add f g)).trans_le
              (eGrandLebesgueNorm_add_le μ p a f g)) } with
    edist := edist
    edist_dist := GrandLebesgueSpace.edist_dist }
theorem enorm_def (f : GrandLebesgueSpace G μ p a) :
    ‖f‖ₑ = eGrandLebesgueNorm μ p a f := ENNReal.coe_toNNReal (eGrandLebesgueNorm_ne_top f)

@[simp]
theorem enorm_toGrandLebesgue {f : X → G} (hf : MemGrandLebesgue μ p a f) :
    ‖hf.toGrandLebesgue‖ₑ = eGrandLebesgueNorm μ p a f := by
  rw [enorm_def, eGrandLebesgueNorm_congr_ae (coeFn_toGrandLebesgue hf)]

/-- Normed additive commutative group structure on `GrandLebesgueSpace G μ p a` when `1 < p` and
`[IsAEPosMeasurable μ a]`. -/
instance instNormedAddCommGroup [hp : Fact (1 < p)] [IsAEPosMeasurable μ a] :
    NormedAddCommGroup (GrandLebesgueSpace G μ p a) :=
  NormedAddCommGroup.ofSeparation fun f hf ↦ by
    rw [norm_def, ENNReal.toReal_eq_zero_iff, or_iff_left (eGrandLebesgueNorm_ne_top f),
      eGrandLebesgueNorm_eq_zero_iff_ae_eq_zero hp.out (GrandLebesgueSpace.aestronglyMeasurable f),
      ← eq_zero_iff_ae_eq_zero] at hf
    exact hf

section ModuleAndNormedSpace

variable {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 G] [IsBoundedSMul 𝕜 G]

theorem const_smul_mem (c : 𝕜) (f : GrandLebesgueSpace G μ p a) :
    c • (f : X →ₘ[μ] G) ∈ GrandLebesgueSpace G μ p a := by
  rw [mem_iff, eGrandLebesgueNorm_congr_ae (AEEqFun.coeFn_smul c f.val)]
  exact (eGrandLebesgueNorm_const_smul_le μ p a c f).trans_lt
    (ENNReal.mul_lt_top eNorm_lt_top f.prop)

/-- `GrandLebesgueSpace` bundled as a `𝕜`-submodule of `X →ₘ[μ] G`. -/
@[expose] def toSubmodule (μ : Measure X) (p : ℝ) (a : X → ℝ) : Submodule 𝕜 (X →ₘ[μ] G) :=
  { GrandLebesgueSpace G μ p a with smul_mem' := fun c f hf ↦ const_smul_mem c ⟨f, hf⟩ }

/-- `𝕜`-module instance on `GrandLebesgueSpace G μ p a`. -/
instance instModule : Module 𝕜 (GrandLebesgueSpace G μ p a) :=
  (toSubmodule (𝕜 := 𝕜) (G := G) μ p a).module
theorem coeFn_smul (c : 𝕜) (f : GrandLebesgueSpace G μ p a) :
    ((c • f : GrandLebesgueSpace G μ p a) : X → G) =ᵐ[μ] c • (f : X → G) :=
  AEEqFun.coeFn_smul c f.val

/-- Bounded scalar action on `GrandLebesgueSpace G μ p a`. -/
@[expose] instance instIsBoundedSMul : IsBoundedSMul 𝕜 (GrandLebesgueSpace G μ p a) :=
  IsBoundedSMul.of_eNorm_smul_le fun c f ↦ by
    rw [enorm_def, enorm_def, eGrandLebesgueNorm_congr_ae (coeFn_smul c f)]
    exact eGrandLebesgueNorm_const_smul_le μ p a c f

end ModuleAndNormedSpace

/-- `NormedSpace 𝕜` structure on `GrandLebesgueSpace G μ p a` (in particular for `ℝ` and `ℂ`). -/
instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 G] :
    NormedSpace 𝕜 (GrandLebesgueSpace G μ p a) where
  norm_smul_le c f := norm_smul_le c f

/-- **Completeness of `GrandLebesgueSpace G μ p a`** (`thm:gl-banach-lattice`). -/
instance instCompleteSpace [hp : Fact (1 < p)] [IsAEPosMeasurable μ a] [CompleteSpace G] :
    CompleteSpace (GrandLebesgueSpace G μ p a) := by
  let B : ℕ → ℝ := fun n ↦ ((1 : ℝ) / 2) ^ n
  have hB_pos : ∀ n, 0 < B n := fun n ↦ pow_pos (by norm_num) n
  refine Metric.complete_of_convergent_controlled_sequences B hB_pos fun f hf ↦ ?_
  have hp1 : 0 < p - 1 := sub_pos.mpr hp.out
  have hε₀ : p - 1 ∈ Set.Ioc (0 : ℝ) (p - 1) := ⟨hp1, le_rfl⟩
  let ν₀ := grandDensityMeasure μ p a (p - 1)
  have hcau_gl : ∀ N n m : ℕ, N ≤ n → N ≤ m →
      eGrandLebesgueNorm μ p a ((f n : X → G) - (f m : X → G)) < ENNReal.ofReal (B N) := by
    intro N n m hn hm
    have hd := hf N n m hn hm; rw [dist_def] at hd
    exact (ENNReal.lt_ofReal_iff_toReal_lt (eGrandLebesgueNorm_congr_ae (coeFn_sub (f n) (f m)) ▸
      eGrandLebesgueNorm_ne_top (f n - f m))).mpr hd
  let B' : ℕ → ℝ≥0∞ := fun n ↦ (ENNReal.ofReal (p - 1))⁻¹ * ENNReal.ofReal (B n)
  have hB'_ne_top : ∑' n, B' n ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hp1).ne') ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (hB_pos n).le) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  have hcau_L1 : ∀ N n m : ℕ, N ≤ n → N ≤ m →
      eLpNorm ((f n : X → G) - (f m : X → G)) 1 ν₀ < B' N := by
    intro N n m hn hm
    have hmul := (mul_eLpNorm_le_eGrandLebesgueNorm
      (f := (f n : X → G) - (f m : X → G)) hε₀).trans_lt (hcau_gl N n m hn hm)
    rw [sub_sub_cancel, ENNReal.ofReal_one] at hmul
    have hinv := ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hp1).ne') hmul
    rwa [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp1).ne'
      ENNReal.ofReal_ne_top, one_mul] at hinv
  have hae_ν₀ : ∀ᵐ x ∂ν₀, ∃ l : G, Tendsto (fun n ↦ f n x) atTop (𝓝 l) :=
    Lp.ae_tendsto_of_cauchy_eLpNorm
      (fun n ↦ (GrandLebesgueSpace.aestronglyMeasurable (f n)).mono_ac
        (grandDensityMeasure_absolutelyContinuous μ p a (p - 1)))
      le_rfl hB'_ne_top hcau_L1
  obtain ⟨f_lim, hf_lim_meas, h_lim⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae
    (fun n ↦ GrandLebesgueSpace.aestronglyMeasurable (f n))
    ((grandDensityMeasure_ae_iff IsAEPosMeasurable.aemeasurable IsAEPosMeasurable.ae_pos).mp hae_ν₀)
  have htail : ∀ n : ℕ,
      eGrandLebesgueNorm μ p a ((f n : X → G) - f_lim) ≤ ENNReal.ofReal (B n) := by
    intro n
    refine eGrandLebesgueNorm_le_iff.mpr fun ε hε ↦ ?_
    let ν := grandDensityMeasure μ p a ε
    have hfn := GrandLebesgueSpace.aestronglyMeasurable (f n)
    have hfatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal (p - ε))
      (fun m ↦ (hfn.sub (GrandLebesgueSpace.aestronglyMeasurable (f m))).mono_ac
        (grandDensityMeasure_absolutelyContinuous μ p a ε))
      ((f n : X → G) - f_lim)
      ((hfn.sub hf_lim_meas.aestronglyMeasurable).mono_ac
        (grandDensityMeasure_absolutelyContinuous μ p a ε))
      ((ae_grandDensityMeasure (p := p) (a := a) (ε := ε) h_lim).mono fun x hx ↦
        tendsto_const_nhds.sub hx)
    have hbd : ∀ᶠ m in atTop,
        eLpNorm ((f n : X → G) - (f m : X → G)) (ENNReal.ofReal (p - ε)) ν ≤
          (ENNReal.ofReal ε)⁻¹ * ENNReal.ofReal (B n) := by
      filter_upwards [eventually_ge_atTop n] with m hm
      have h1 := mul_le_mul_right ((mul_eLpNorm_le_eGrandLebesgueNorm hε).trans
        (hcau_gl n n m le_rfl hm).le) (ENNReal.ofReal ε)⁻¹
      rwa [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hε.1).ne'
        ENNReal.ofReal_ne_top, one_mul] at h1
    refine (mul_le_mul_right (hfatou.trans (liminf_le_of_frequently_le' hbd.frequently)) _).trans ?_
    rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hε.1).ne'
      ENNReal.ofReal_ne_top, one_mul]
  have hf_lim_mem : MemGrandLebesgue μ p a f_lim := by
    rw [show f_lim = (f 0 : X → G) - ((f 0 : X → G) - f_lim) from funext fun _ ↦ by simp]
    exact (GrandLebesgueSpace.memGrandLebesgue (f 0)).sub
      ⟨(GrandLebesgueSpace.aestronglyMeasurable (f 0)).sub hf_lim_meas.aestronglyMeasurable,
        (htail 0).trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hf_lim_mem.toGrandLebesgue, Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) δ hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_def, eGrandLebesgueNorm_congr_ae
    (EventuallyEq.rfl.sub (coeFn_toGrandLebesgue hf_lim_mem))]
  have hle : (eGrandLebesgueNorm μ p a ((f n : X → G) - f_lim)).toReal ≤ B n := by
    simpa [ENNReal.toReal_ofReal (hB_pos n).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (htail n)
  have hNn := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_pos (hB_pos n)] at hNn
  exact lt_of_le_of_lt hle hNn

end GrandLebesgueSpace

end BanachSpace

/-! ### 4. Embeddings, Log-Convexity Interpolation, and Non-Equivalence (`thm:gl-embeddings`) -/

section EmbeddingsAndInterpolation

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p ε : ℝ} {a : X → ℝ}

/-- **Lower weighted `L^{p-ε}` embedding** (`thm:gl-embeddings`): for every `0 < ε ≤ p - 1`,
`eLpNorm f (ENNReal.ofReal (p - ε)) (grandDensityMeasure μ p a ε)` is bounded by
`(ENNReal.ofReal ε)⁻¹ * eGrandLebesgueNorm μ p a f`. -/
theorem eLpNorm_grandDensityMeasure_le {F : Type*} [TopologicalSpace F] [ENorm F]
    (hε : ε ∈ Set.Ioc (0 : ℝ) (p - 1)) (f : X → F) :
    eLpNorm f (ENNReal.ofReal (p - ε)) (grandDensityMeasure μ p a ε) ≤
      (ENNReal.ofReal ε)⁻¹ * eGrandLebesgueNorm μ p a f := by
  have h := mul_le_mul_right (mul_eLpNorm_le_eGrandLebesgueNorm (μ := μ) (a := a) (f := f) hε)
    (ENNReal.ofReal ε)⁻¹
  rwa [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hε.1).ne'
    ENNReal.ofReal_ne_top, one_mul] at h

/-- Every `MemGrandLebesgue μ p a f` map belongs to `MemLp` with respect to
`grandDensityMeasure μ p a ε` at every `ε ∈ Set.Ioc 0 (p - 1)`. -/
theorem MemGrandLebesgue.memLp_grandDensityMeasure {F : Type*} [TopologicalSpace F] [ENorm F]
    {f : X → F} (hf : MemGrandLebesgue μ p a f) (hε : ε ∈ Set.Ioc (0 : ℝ) (p - 1)) :
    MemLp f (ENNReal.ofReal (p - ε)) (grandDensityMeasure μ p a ε) :=
  (eLpNorm_grandDensityMeasure_le hε f).trans_lt <|
    ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hε.1)) hf.2

/-- **Global `L^p(μ) ↪ L_a^{p)}(μ)` upper bound** (`thm:gl-embeddings`): when `1 < p` and the
grandizer `a` is `μ`-integrable, `eGrandLebesgueNorm μ p a f` is controlled by
`eLpNorm f (ENNReal.ofReal p) μ`. -/
theorem eGrandLebesgueNorm_le_of_integrable {F : Type*} [TopologicalSpace F] [ContinuousENorm F]
    (hp : 1 < p) (ha : Integrable a μ) (f : X → F) :
    eGrandLebesgueNorm μ p a f ≤
      ENNReal.ofReal ((p - 1) * max 1 ((∫ x, |a x| ∂μ) ^ ((p - 1) / p))) *
        eLpNorm f (ENNReal.ofReal p) μ := by
  by_cases hf : AEStronglyMeasurable f μ; swap
  · have hc_pos : 0 < (p - 1) * max 1 ((∫ x, |a x| ∂μ) ^ ((p - 1) / p)) :=
      mul_pos (by linarith) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    rw [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']
    exact le_top
  have hp0 : 0 < p := by linarith
  set A : ℝ := ∫ x, |a x| ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ abs_nonneg _
  refine eGrandLebesgueNorm_le_iff.mpr fun ε hε ↦ ?_
  have hpe : 0 < p - ε := by linarith [hε.2]
  have ht_pos : 0 < ε / (p * (p - ε)) := div_pos hε.1 (mul_pos hp0 hpe)
  rw [eLpNorm_grandDensity_eq_lintegral hε ha.aemeasurable hf hf.eNorm]
  have hpt : ∀ x, ENNReal.ofReal (a x) ^ (ε / p) * ‖f x‖ₑ ^ (p - ε) ≤
      ENNReal.ofReal |a x| ^ (ε / p) * (‖f x‖ₑ ^ p) ^ ((p - ε) / p) := fun x ↦ by
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp0.ne']
    exact mul_le_mul_left (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_abs_self _))
      (div_nonneg hε.1.le hp0.le)) _
  have hhold : ∫⁻ x, ENNReal.ofReal (a x) ^ (ε / p) * ‖f x‖ₑ ^ (p - ε) ∂μ ≤
      ENNReal.ofReal A ^ (ε / p) * (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ ((p - ε) / p) := by
    refine (lintegral_mono hpt).trans ?_
    have hh := ENNReal.lintegral_mul_norm_pow_le ha.abs.aemeasurable.ennreal_ofReal
      (hf.eNorm.pow_const p) (div_nonneg hε.1.le hp0.le) (div_nonneg hpe.le hp0.le)
      (by field_simp; ring)
    rwa [← ofReal_integral_eq_lintegral_ofReal ha.abs (.of_forall fun _ ↦ abs_nonneg _)] at hh
  have hrpow := ENNReal.rpow_le_rpow hhold (one_div_nonneg.mpr hpe.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hpe.le), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, show (p - ε) / p * (1 / (p - ε)) = 1 / p by field_simp,
    show ε / p * (1 / (p - ε)) = ε / (p * (p - ε)) by field_simp] at hrpow
  rw [show (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) = eLpNorm f (ENNReal.ofReal p) μ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp0.le],
    ENNReal.ofReal_rpow_of_nonneg hA_nn ht_pos.le] at hrpow
  refine (mul_le_mul_right hrpow _).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hε.1.le]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have ht_le : ε / (p * (p - ε)) ≤ (p - 1) / p := by
    rw [div_le_div_iff₀ (mul_pos hp0 hpe) hp0]
    have h1 : ε ≤ (p - 1) * (p - ε) :=
      hε.2.trans (le_mul_of_one_le_right (by linarith) (by linarith [hε.2]))
    exact (mul_le_mul_of_nonneg_right h1 hp0.le).trans_eq (by ring)
  have hAt : A ^ (ε / (p * (p - ε))) ≤ max 1 (A ^ ((p - 1) / p)) := by
    rcases eq_or_lt_of_le hA_nn with hA0 | _
    · simp [← hA0, Real.zero_rpow ht_pos.ne']
    rcases le_or_gt A 1 with hA1 | hA1
    · exact (Real.rpow_le_one hA_nn hA1 ht_pos.le).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_le hA1.le ht_le).trans (le_max_right _ _)
  exact mul_le_mul hε.2 hAt (Real.rpow_nonneg hA_nn _) (by linarith)

/-- Global `L^p(μ)` membership implies `MemGrandLebesgue μ p a f` (`1 < p`, `Integrable a μ`). -/
theorem MemGrandLebesgue.of_memLp {F : Type*} [TopologicalSpace F] [ContinuousENorm F]
    {f : X → F} (hp : 1 < p) (ha : Integrable a μ) (hf : MemLp f (ENNReal.ofReal p) μ) :
    MemGrandLebesgue μ p a f :=
  ⟨hf.aestronglyMeasurable, (eGrandLebesgueNorm_le_of_integrable hp ha f).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)⟩

/-- **Characterization of the global embedding `L^p(μ) ↪ L_a^{p)}(μ)`** (`thm:gl-embeddings`). -/
theorem integrable_iff_exists_eGrandLebesgueNorm_le [SigmaFinite μ] [IsAEPosMeasurable μ a]
    (hp : 1 < p) :
    Integrable a μ ↔
      ∃ C : ℝ≥0, ∀ f : X → ℝ, MemLp f (ENNReal.ofReal p) μ →
        eGrandLebesgueNorm μ p a f ≤ C * eLpNorm f (ENNReal.ofReal p) μ := by
  refine ⟨fun ha ↦ ⟨((p - 1) * max 1 ((∫ x, |a x| ∂μ) ^ ((p - 1) / p))).toNNReal,
    fun f _ ↦ eGrandLebesgueNorm_le_of_integrable hp ha f⟩, ?_⟩
  rintro ⟨C, hC⟩
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have ha_meas := IsAEPosMeasurable.aemeasurable (μ := μ) (a := a)
  let a' : X → ℝ := ha_meas.mk a
  have ha'_meas : Measurable a' := ha_meas.measurable_mk
  have ha_eq : a =ᵐ[μ] a' := ha_meas.ae_eq_mk
  let E : ℕ → Set X := fun k ↦ spanningSets μ k ∩ {x | a' x ≤ (k + 1 : ℝ)}
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
    (measurableSet_spanningSets μ k).inter (measurableSet_le ha'_meas measurable_const)
  have hE_fin : ∀ k, μ (E k) < ⊤ := fun k ↦
    (measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top μ k)
  let M : ℝ := max 1 (((C : ℝ) / (p - 1)) ^ (p / (p - 1)))
  have hIk_le : ∀ k : ℕ, ∫⁻ x in E k, ENNReal.ofReal (a' x) ∂μ ≤ ENNReal.ofReal M := fun k ↦ by
    set Ik : ℝ≥0∞ := ∫⁻ x in E k, ENNReal.ofReal (a' x) ∂μ
    have hIk_lt : Ik < ⊤ := by
      refine (setLIntegral_mono' (hE_meas k) fun x hx ↦ ENNReal.ofReal_le_ofReal hx.2).trans_lt ?_
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hE_fin k)
    let fk : X → ℝ := (E k).indicator fun x ↦ (max 0 (a' x)) ^ (1 / p)
    have hfk_meas : Measurable fk :=
      ((measurable_const.max ha'_meas).pow_const (1 / p)).indicator (hE_meas k)
    have hfk_p : ∀ x, ‖fk x‖ₑ ^ p = (E k).indicator (fun x ↦ ENNReal.ofReal (a' x)) x := fun x ↦ by
      by_cases hx : x ∈ E k
      · simp only [fk, hx, indicator_of_mem, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (Real.rpow_nonneg (le_max_left _ _) _)]
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (le_max_left _ _) _) hp0.le,
          ← Real.rpow_mul (le_max_left _ _), one_div_mul_cancel hp0.ne', Real.rpow_one]
        rcases le_or_gt (a' x) 0 with hle | hgt
        · simp [max_eq_left hle, ENNReal.ofReal_of_nonpos hle]
        · simp [max_eq_right hgt.le]
      · simp [fk, hx, ENNReal.zero_rpow_of_pos hp0]
    have hfk_Lp : eLpNorm fk (ENNReal.ofReal p) μ = Ik ^ (1 / p) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top hfk_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
      simp_rw [hfk_p]; rw [lintegral_indicator (hE_meas k)]
    have hfk_mem : MemLp fk (ENNReal.ofReal p) μ :=
      hfk_Lp.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by positivity) hIk_lt.ne)
    have hε₀ : p - 1 ∈ Set.Ioc (0 : ℝ) (p - 1) := ⟨hp1, le_rfl⟩
    have hfk_L1 : eLpNorm fk (ENNReal.ofReal (p - (p - 1)))
        (grandDensityMeasure μ p a (p - 1)) = Ik := by
      rw [eLpNorm_grandDensity_eq_lintegral hε₀ ha_meas hfk_meas.aestronglyMeasurable
        hfk_meas.eNorm.aemeasurable, sub_sub_cancel, div_one, ENNReal.rpow_one]
      have hae : ∀ᵐ x ∂μ, ENNReal.ofReal (a x) ^ ((p - 1) / p) * ‖fk x‖ₑ ^ (1 : ℝ) =
          (E k).indicator (fun x ↦ ENNReal.ofReal (a' x)) x := by
        filter_upwards [ha_eq] with x hx
        rw [hx, ENNReal.rpow_one]
        by_cases hxe : x ∈ E k
        · simp only [fk, hxe, indicator_of_mem, Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (Real.rpow_nonneg (le_max_left _ _) _)]
          rcases le_or_gt (a' x) 0 with hle | hgt
          · simp [max_eq_left hle, ENNReal.ofReal_of_nonpos hle,
              ENNReal.zero_rpow_of_pos (div_pos hp1 hp0)]
          · rw [max_eq_right hgt.le, ENNReal.ofReal_rpow_of_pos hgt,
              ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hgt,
              show (p - 1) / p + 1 / p = 1 by field_simp; ring, Real.rpow_one]
        · simp [fk, hxe]
      rw [lintegral_congr_ae hae, lintegral_indicator (hE_meas k)]
    have hbd : ENNReal.ofReal (p - 1) * Ik ≤ C * Ik ^ (1 / p) :=
      (hfk_L1 ▸ mul_eLpNorm_le_eGrandLebesgueNorm hε₀).trans (hfk_Lp ▸ hC fk hfk_mem)
    let r : ℝ := Ik.toReal
    have hIk_eq : Ik = ENNReal.ofReal r := (ENNReal.ofReal_toReal hIk_lt.ne).symm
    rcases le_or_gt r 1 with hr1 | hr1
    · rw [hIk_eq]; exact ENNReal.ofReal_le_ofReal (hr1.trans (le_max_left _ _))
    · have hr_pos : 0 < r := lt_trans zero_lt_one hr1
      rw [hIk_eq, ← ENNReal.ofReal_mul hp1.le, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_pos hr_pos, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at hbd
      have hdiv : r ^ ((p - 1) / p) ≤ (C : ℝ) / (p - 1) := by
        rw [show (p - 1) / p = 1 - 1 / p by field_simp, Real.rpow_sub hr_pos, Real.rpow_one,
          div_le_div_iff₀ (Real.rpow_pos_of_pos hr_pos _) hp1]; linarith
      have hrpow := Real.rpow_le_rpow (z := p / (p - 1)) (Real.rpow_nonneg hr_pos.le _) hdiv
        (div_nonneg hp0.le hp1.le)
      rw [← Real.rpow_mul hr_pos.le, show (p - 1) / p * (p / (p - 1)) = 1 by field_simp,
        Real.rpow_one] at hrpow
      rw [hIk_eq]; exact ENNReal.ofReal_le_ofReal (hrpow.trans (le_max_right _ _))
  have hmono_E : Monotone fun k x ↦ (E k).indicator (fun y ↦ ENNReal.ofReal (a' y)) x := by
    intro i j hij x
    have hij_r : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
    exact Set.indicator_le_indicator_of_subset (s := E i) (t := E j)
      (fun _ hy ↦ ⟨monotone_spanningSets μ hij hy.1, hy.2.trans hij_r⟩) (fun _ ↦ zero_le) x
  have hsup_E : ∀ x, ENNReal.ofReal (a' x) =
      ⨆ k, (E k).indicator (fun y ↦ ENNReal.ofReal (a' y)) x := fun x ↦ by
    refine le_antisymm ?_ (iSup_le fun k ↦ indicator_le_self _ _ x)
    obtain ⟨k₁, hk₁⟩ := mem_iUnion.mp (iUnion_spanningSets μ ▸ mem_univ x)
    obtain ⟨k₂, hk₂⟩ := exists_nat_ge (a' x)
    have hxk : x ∈ E (max k₁ k₂) := ⟨monotone_spanningSets μ (le_max_left _ _) hk₁,
      hk₂.trans (by exact_mod_cast (le_max_right k₁ k₂).trans (Nat.le_succ _))⟩
    exact le_iSup_of_le (max k₁ k₂) (by simp [hxk])
  have hfin : ∫⁻ x, ENNReal.ofReal (a' x) ∂μ ≤ ENNReal.ofReal M := by
    rw [lintegral_congr hsup_E,
      lintegral_iSup (fun k ↦ ha'_meas.ennreal_ofReal.indicator (hE_meas k)) hmono_E]
    exact iSup_le fun k ↦ by simpa [lintegral_indicator (hE_meas k)] using hIk_le k
  refine ⟨ha_meas.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  have hae_enorm : ∀ᵐ x ∂μ, ‖a x‖ₑ = ENNReal.ofReal (a' x) := by
    filter_upwards [ha_eq, IsAEPosMeasurable.ae_pos (μ := μ) (a := a)] with x hxeq hxpos
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos hxpos, hxeq]
  exact (lintegral_congr_ae hae_enorm).trans_lt (hfin.trans_lt ENNReal.ofReal_lt_top)

/-- **Finite-measure exponent monotonicity** (`thm:gl-embeddings`): for `1 < p₁ ≤ p₂` and
`μ Set.univ < ⊤`, `eGrandLebesgueNorm μ p₁ a f ≤ max 1 (μ Set.univ) * eGrandLebesgueNorm μ p₂ a f`.
-/
theorem eGrandLebesgueNorm_le_of_le_exponent {F : Type*} [TopologicalSpace F] [ContinuousENorm F]
    {p₁ p₂ : ℝ} (hp₁ : 1 < p₁) (hp₁₂ : p₁ ≤ p₂) (hμ : μ Set.univ < ⊤)
    (ha : AEMeasurable a μ) {f : X → F} (hf : AEStronglyMeasurable f μ) :
    eGrandLebesgueNorm μ p₁ a f ≤ max 1 (μ Set.univ) * eGrandLebesgueNorm μ p₂ a f := by
  refine eGrandLebesgueNorm_le_iff.mpr fun ε hε ↦ ?_
  have hp₁0 : 0 < p₁ := by linarith
  have hp₂0 : 0 < p₂ := by linarith
  have hp₁ε : 0 < p₁ - ε := by linarith [hε.2]
  set D : ℝ := p₁ ^ 2 + ε * (p₂ - p₁)
  have hD : 0 < D := by nlinarith [hε.1, hp₁0]
  set δ : ℝ := ε * p₂ ^ 2 / D
  have hδ_pos : 0 < δ := div_pos (mul_pos hε.1 (sq_pos_of_pos hp₂0)) hD
  have hδ_hi : δ ≤ p₂ - 1 := by
    rw [div_le_iff₀ hD]
    have hid : (p₂ - 1) * D - ε * p₂ ^ 2 =
        (p₁ - 1 - ε) * (p₁ * (p₂ - 1) + p₂) + (p₂ - p₁) := by dsimp [D]; ring
    have hnn : 0 ≤ (p₁ - 1 - ε) * (p₁ * (p₂ - 1) + p₂) :=
      mul_nonneg (by linarith [hε.2]) (by nlinarith)
    linarith [hid]
  have hδ_mem : δ ∈ Set.Ioc (0 : ℝ) (p₂ - 1) := ⟨hδ_pos, hδ_hi⟩
  have hε_le_δ : ε ≤ δ := by
    rw [le_div_iff₀ hD]
    have hid : ε * p₂ ^ 2 - ε * D = ε * (p₂ - p₁) * (p₂ + p₁ - ε) := by dsimp [D]; ring
    have hnn : 0 ≤ ε * (p₂ - p₁) * (p₂ + p₁ - ε) :=
      mul_nonneg (mul_nonneg hε.1.le (by linarith)) (by linarith [hε.2])
    linarith [hid]
  set r : ℝ := p₁ * p₂ / D
  have hr_ge : 1 ≤ r := (one_le_div hD).mpr (by
    have hid : p₁ * p₂ - D = (p₁ - ε) * (p₂ - p₁) := by dsimp [D]; ring
    nlinarith [hid])
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge
  have hp₂δ_eq : p₂ - δ = (p₁ - ε) * r := by
    have hD_sub : D - ε * p₂ = p₁ * (p₁ - ε) := by dsimp [D]; ring
    have hD_ne : D ≠ 0 := hD.ne'
    dsimp only [δ, r]
    calc p₂ - ε * p₂ ^ 2 / D = p₂ * (D - ε * p₂) / D := by field_simp
      _ = (p₁ - ε) * (p₁ * p₂ / D) := by rw [hD_sub]; ring
  have hwt_eq : δ / p₂ = ε / p₁ * r := by dsimp [δ, r]; field_simp
  let g₂ : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (a x) ^ (δ / p₂) * ‖f x‖ₑ ^ (p₂ - δ)
  have hpt : ∀ x, ENNReal.ofReal (a x) ^ (ε / p₁) * ‖f x‖ₑ ^ (p₁ - ε) =
      (1 : ℝ≥0∞) ^ (1 - 1 / r) * g₂ x ^ (1 / r) := fun x ↦ by
    dsimp [g₂]
    rw [ENNReal.one_rpow, one_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hwt_eq, hp₂δ_eq,
      mul_assoc _ r (1 / r), mul_assoc _ r (1 / r), mul_one_div_cancel hr_pos.ne', mul_one, mul_one]
  rw [eLpNorm_grandDensity_eq_lintegral hε ha hf hf.eNorm]
  have hhold : ∫⁻ x, ENNReal.ofReal (a x) ^ (ε / p₁) * ‖f x‖ₑ ^ (p₁ - ε) ∂μ ≤
      (μ Set.univ) ^ (1 - 1 / r) * (∫⁻ x, g₂ x ∂μ) ^ (1 / r) := by
    simp_rw [hpt]
    have hh := ENNReal.lintegral_mul_norm_pow_le (p := 1 - 1 / r) (q := 1 / r)
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
      ((ha.ennreal_ofReal.pow_const (δ / p₂)).mul (hf.eNorm.pow_const (p₂ - δ)))
      (sub_nonneg.mpr (div_le_one_of_le₀ hr_ge hr_pos.le)) (by positivity) (by ring)
    simpa [lintegral_one] using hh
  have hrpow := ENNReal.rpow_le_rpow hhold (one_div_nonneg.mpr hp₁ε.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp₁ε.le), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, show 1 / r * (1 / (p₁ - ε)) = 1 / (p₂ - δ) by rw [hp₂δ_eq]; field_simp,
    ← eLpNorm_grandDensity_eq_lintegral hδ_mem ha hf hf.eNorm] at hrpow
  set α : ℝ := (1 - 1 / r) * (1 / (p₁ - ε))
  have hα_nn : 0 ≤ α := mul_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hr_ge hr_pos.le))
    (by positivity)
  have hα_le : α ≤ 1 := by
    have h1r : 1 - 1 / r = (p₁ - ε) * (p₂ - p₁) / (p₁ * p₂) := by
      have hD_ne : D ≠ 0 := hD.ne'
      have hsub : p₁ * p₂ - D = (p₁ - ε) * (p₂ - p₁) := by dsimp [D]; ring
      dsimp only [r]
      calc 1 - 1 / (p₁ * p₂ / D) = (p₁ * p₂ - D) / (p₁ * p₂) := by field_simp [hD_ne]
        _ = (p₁ - ε) * (p₂ - p₁) / (p₁ * p₂) := by rw [hsub]
    have hα_eq : α = (p₂ - p₁) / (p₁ * p₂) := by dsimp only [α]; rw [h1r]; field_simp
    rw [hα_eq, div_le_one (by positivity)]; nlinarith
  have hμ_pow : (μ Set.univ) ^ α ≤ max 1 (μ Set.univ) := by
    rcases le_or_gt (μ Set.univ) 1 with hle1 | hgt1
    · exact (ENNReal.rpow_le_rpow hle1 hα_nn).trans (by simp)
    · lift μ Set.univ to ℝ≥0 using hμ.ne with m hm
      rw [← ENNReal.coe_rpow_of_nonneg _ hα_nn]
      have hm1 : (1 : ℝ≥0) ≤ m := by exact_mod_cast hgt1.le
      exact (ENNReal.coe_le_coe.mpr ((NNReal.rpow_le_rpow_of_exponent_le hm1 hα_le).trans_eq
        (NNReal.rpow_one m))).trans (le_max_right _ _)
  calc ENNReal.ofReal ε * (∫⁻ x, ENNReal.ofReal (a x) ^ (ε / p₁) * ‖f x‖ₑ ^ (p₁ - ε) ∂μ) ^
        (1 / (p₁ - ε))
      ≤ ENNReal.ofReal δ * ((μ Set.univ) ^ α *
          eLpNorm f (ENNReal.ofReal (p₂ - δ)) (grandDensityMeasure μ p₂ a δ)) :=
        mul_le_mul (ENNReal.ofReal_le_ofReal hε_le_δ) hrpow zero_le zero_le
    _ = (μ Set.univ) ^ α *
          (ENNReal.ofReal δ * eLpNorm f (ENNReal.ofReal (p₂ - δ)) (grandDensityMeasure μ p₂ a δ)) :=
        by ring
    _ ≤ max 1 (μ Set.univ) * eGrandLebesgueNorm μ p₂ a f :=
        mul_le_mul hμ_pow (mul_eLpNorm_le_eGrandLebesgueNorm hδ_mem) zero_le zero_le

/-- Finite-measure exponent monotonicity for `MemGrandLebesgue`. -/
theorem MemGrandLebesgue.of_le_exponent {F : Type*} [TopologicalSpace F] [ContinuousENorm F]
    {p₁ p₂ : ℝ} (hp₁ : 1 < p₁) (hp₁₂ : p₁ ≤ p₂) (hμ : μ Set.univ < ⊤)
    (ha : AEMeasurable a μ) {f : X → F} (hf : MemGrandLebesgue μ p₂ a f) :
    MemGrandLebesgue μ p₁ a f :=
  ⟨hf.1, (eGrandLebesgueNorm_le_of_le_exponent hp₁ hp₁₂ hμ ha hf.1).trans_lt
    (ENNReal.mul_lt_top (max_lt ENNReal.one_lt_top hμ) hf.2)⟩

/-- **Log-convexity Hölder interpolation across `[ε₀, ε₁]`** (`thm:gl-embeddings`). -/
theorem lintegral_grandDensity_le_interp {F : Type*} [TopologicalSpace F] [ContinuousENorm F]
    {ε₀ ε₁ t : ℝ} (hp : 0 < p) (hε₀ : 0 ≤ ε₀) (hε₀p : ε₀ ≤ p) (hε₁ : 0 ≤ ε₁) (hε₁p : ε₁ ≤ p)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (ha : AEMeasurable a μ) {f : X → F}
    (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖f x‖ₑ ^ (p - ((1 - t) * ε₀ + t * ε₁))
        ∂grandDensityMeasure μ p a ((1 - t) * ε₀ + t * ε₁) ≤
      (∫⁻ x, ‖f x‖ₑ ^ (p - ε₀) ∂grandDensityMeasure μ p a ε₀) ^ (1 - t) *
        (∫⁻ x, ‖f x‖ₑ ^ (p - ε₁) ∂grandDensityMeasure μ p a ε₁) ^ t := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rw [grandDensityMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
    (ha.ennreal_ofReal.pow_const _) (hf.eNorm.pow_const _),
    grandDensityMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
      (ha.ennreal_ofReal.pow_const _) (hf.eNorm.pow_const _),
    grandDensityMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
      (ha.ennreal_ofReal.pow_const _) (hf.eNorm.pow_const _)]
  have hpt : ∀ x, ENNReal.ofReal (a x) ^ (((1 - t) * ε₀ + t * ε₁) / p) *
      ‖f x‖ₑ ^ (p - ((1 - t) * ε₀ + t * ε₁)) =
      (ENNReal.ofReal (a x) ^ (ε₀ / p) * ‖f x‖ₑ ^ (p - ε₀)) ^ (1 - t) *
        (ENNReal.ofReal (a x) ^ (ε₁ / p) * ‖f x‖ₑ ^ (p - ε₁)) ^ t := fun x ↦ by
    rw [show ((1 - t) * ε₀ + t * ε₁) / p = (1 - t) * (ε₀ / p) + t * (ε₁ / p) by ring,
      show p - ((1 - t) * ε₀ + t * ε₁) = (1 - t) * (p - ε₀) + t * (p - ε₁) by ring,
      ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg ht1 (div_nonneg hε₀ hp.le))
        (mul_nonneg ht0 (div_nonneg hε₁ hp.le)),
      ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg ht1 (sub_nonneg.mpr hε₀p))
        (mul_nonneg ht0 (sub_nonneg.mpr hε₁p)),
      ENNReal.mul_rpow_of_nonneg _ _ ht1, ENNReal.mul_rpow_of_nonneg _ _ ht0,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_comm (ε₀ / p), mul_comm (p - ε₀), mul_comm (ε₁ / p), mul_comm (p - ε₁)]
    ring
  simp_rw [Pi.mul_apply, hpt]
  exact ENNReal.lintegral_mul_norm_pow_le
    ((ha.ennreal_ofReal.pow_const _).mul (hf.eNorm.pow_const _))
    ((ha.ennreal_ofReal.pow_const _).mul (hf.eNorm.pow_const _)) ht1 ht0 (by ring)

/-- **Uniform compact-window tail convergence** (`thm:gl-embeddings`): if `g_k` is `μ`-a.e.
dominated by `G` with `eGrandLebesgueNorm μ p a G < ⊤` and `‖g_k x‖ₑ → 0` `μ`-a.e., then on every
`[ε₀, ε₁] ⊆ Ioc 0 (p - 1)` the supremum over `[ε₀, ε₁]` converges to `0`. -/
theorem tendsto_iSup_Icc_grandDensity_zero {ι F F' : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    [TopologicalSpace F] [ContinuousENorm F] [TopologicalSpace F'] [ContinuousENorm F']
    {ε₀ ε₁ : ℝ} (hp : 1 < p) (hε₀ : 0 < ε₀) (hε₀₁ : ε₀ ≤ ε₁) (hε₁ : ε₁ ≤ p - 1)
    (ha : AEMeasurable a μ) {g : ι → X → F} {G : X → F'}
    (hg : ∀ k, AEStronglyMeasurable (g k) μ) (hG_meas : AEStronglyMeasurable G μ)
    (hG : eGrandLebesgueNorm μ p a G < ⊤) (hdom : ∀ k, ∀ᵐ x ∂μ, ‖g k x‖ₑ ≤ ‖G x‖ₑ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ ‖g k x‖ₑ) l (𝓝 0)) :
    Tendsto (fun k ↦ ⨆ ε ∈ Set.Icc ε₀ ε₁,
      ENNReal.ofReal ε * eLpNorm (g k) (ENNReal.ofReal (p - ε)) (grandDensityMeasure μ p a ε))
      l (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hdct : ∀ r ∈ Set.Ioc (0 : ℝ) (p - 1),
      Tendsto (fun k ↦ ∫⁻ x, ‖g k x‖ₑ ^ (p - r) ∂grandDensityMeasure μ p a r) l (𝓝 0) := by
    intro r hr
    let ν := grandDensityMeasure μ p a r
    have hpr : 0 < p - r := by linarith [hr.2]
    have hG_lp : MemLp G (ENNReal.ofReal (p - r)) ν :=
      MemGrandLebesgue.memLp_grandDensityMeasure ⟨hG_meas, hG⟩ hr
    have hG_int : ∫⁻ x, ‖G x‖ₑ ^ (p - r) ∂ν ≠ ⊤ := by
      have hlt : eLpNorm G (ENNReal.ofReal (p - r)) ν < ⊤ := hG_lp
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hpr).ne'
        ENNReal.ofReal_ne_top hG_lp.aestronglyMeasurable, ENNReal.toReal_ofReal hpr.le] at hlt
      intro htop
      rw [htop, one_div, ENNReal.top_rpow_of_pos (inv_pos.mpr hpr)] at hlt
      exact lt_irrefl _ hlt
    have hlim_r : ∀ᵐ x ∂ν, Tendsto (fun k ↦ ‖g k x‖ₑ ^ (p - r)) l (𝓝 ((fun _ ↦ (0 : ℝ≥0∞)) x)) := by
      filter_upwards [(grandDensityMeasure_absolutelyContinuous μ p a r).ae_le hlim] with x hx
      simpa [ENNReal.zero_rpow_of_pos hpr] using hx.ennrpow_const (p - r)
    simpa only [lintegral_const, zero_mul] using tendsto_lintegral_filter_of_dominated_convergence'
      (fun x ↦ ‖G x‖ₑ ^ (p - r))
      (.of_forall fun k ↦ ((hg k).mono_ac (grandDensityMeasure_absolutelyContinuous μ p a r)).eNorm
        |>.pow_const _)
      (.of_forall fun k ↦ (ae_grandDensityMeasure (p := p) (a := a) (ε := r) (hdom k)).mono
        fun _ hx ↦ ENNReal.rpow_le_rpow hx hpr.le)
      hG_int hlim_r
  let M : ι → ℝ≥0∞ := fun k ↦
    max (∫⁻ x, ‖g k x‖ₑ ^ (p - ε₀) ∂grandDensityMeasure μ p a ε₀)
      (∫⁻ x, ‖g k x‖ₑ ^ (p - ε₁) ∂grandDensityMeasure μ p a ε₁)
  have hM0 : Tendsto M l (𝓝 0) := by
    simpa using (hdct ε₀ ⟨hε₀, hε₀₁.trans hε₁⟩).max (hdct ε₁ ⟨hε₀.trans_le hε₀₁, hε₁⟩)
  have hbd_ev : ∀ᶠ k in l,
      (⨆ ε ∈ Set.Icc ε₀ ε₁,
        ENNReal.ofReal ε * eLpNorm (g k) (ENNReal.ofReal (p - ε)) (grandDensityMeasure μ p a ε)) ≤
      ENNReal.ofReal (p - 1) * M k ^ (1 / p) := by
    filter_upwards [hM0.eventually (Iic_mem_nhds zero_lt_one)] with k hkM
    refine iSup₂_le fun ε hε ↦ ?_
    have hε_ioc : ε ∈ Set.Ioc (0 : ℝ) (p - 1) := ⟨hε₀.trans_le hε.1, hε.2.trans hε₁⟩
    have hpe : 0 < p - ε := by linarith [hε_ioc.2]
    let t : ℝ := if ε₀ = ε₁ then 0 else (ε - ε₀) / (ε₁ - ε₀)
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp [t]; split_ifs with heq
      · exact ⟨le_rfl, zero_le_one⟩
      · have hlt : ε₀ < ε₁ := lt_of_le_of_ne hε₀₁ heq
        exact ⟨div_nonneg (sub_nonneg.mpr hε.1) (sub_pos.mpr hlt).le,
          div_le_one_of_le₀ (sub_le_sub_right hε.2 _) (sub_pos.mpr hlt).le⟩
    have hconv : (1 - t) * ε₀ + t * ε₁ = ε := by
      dsimp [t]; split_ifs with heq
      · linarith [hε.1, hε.2, heq]
      · have hne : ε₁ - ε₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm heq); field_simp; ring
    have hinterp := lintegral_grandDensity_le_interp hp0 hε₀.le (by linarith)
      (hε₀.le.trans hε₀₁) (by linarith) ht_mem ha (hg k)
    rw [hconv] at hinterp
    have hIk_le : ∫⁻ x, ‖g k x‖ₑ ^ (p - ε) ∂grandDensityMeasure μ p a ε ≤ M k := by
      refine hinterp.trans ((mul_le_mul
        (ENNReal.rpow_le_rpow (y := M k) (le_max_left _ _) (sub_nonneg.mpr ht_mem.2))
        (ENNReal.rpow_le_rpow (y := M k) (le_max_right _ _) ht_mem.1) zero_le zero_le).trans_eq ?_)
      rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr ht_mem.2) ht_mem.1,
        sub_add_cancel, ENNReal.rpow_one]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hpe).ne'
      ENNReal.ofReal_ne_top ((hg k).mono_ac (grandDensityMeasure_absolutelyContinuous μ p a ε)),
      ENNReal.toReal_ofReal hpe.le]
    have hMk_pow : (∫⁻ x, ‖g k x‖ₑ ^ (p - ε) ∂grandDensityMeasure μ p a ε) ^ (1 / (p - ε)) ≤
        M k ^ (1 / p) := by
      refine (ENNReal.rpow_le_rpow hIk_le (by positivity)).trans ?_
      have hexp : 1 / p ≤ 1 / (p - ε) := one_div_le_one_div_of_le hpe (by linarith [hε_ioc.1])
      rcases eq_or_ne (M k) 0 with h0 | h0
      · rw [h0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpe),
          ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0)]
      lift M k to ℝ≥0 using (lt_of_le_of_lt hkM ENNReal.one_lt_top).ne with m hm
      have hm1 : m ≤ 1 := by exact_mod_cast hkM
      rw [← ENNReal.coe_rpow_of_nonneg _ (by positivity),
        ← ENNReal.coe_rpow_of_nonneg _ (by positivity)]
      exact ENNReal.coe_le_coe.mpr (NNReal.rpow_le_rpow_of_exponent_ge
        (pos_iff_ne_zero.mpr (by simpa using h0)) hm1 hexp)
    exact mul_le_mul (ENNReal.ofReal_le_ofReal hε_ioc.2) hMk_pow zero_le zero_le
  have h0p : Tendsto (fun k ↦ M k ^ (1 / p)) l (𝓝 0) := by
    simpa only [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0)] using hM0.ennrpow_const (1 / p)
  have hRHS0 : Tendsto (fun k ↦ ENNReal.ofReal (p - 1) * M k ^ (1 / p)) l (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (p - 1)) h0p (.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRHS0
    (.of_forall fun _ ↦ zero_le) hbd_ev

/-- **Non-equivalence of the generalized and classical grand Lebesgue scales**
(`thm:gl-embeddings`): on `Ω = (0, 1)` with `p = 2`, `θ = 1`, and `a ≡ 1`, no finite constant `C`
satisfies `eClassicalGrandLebesgueNorm μ 2 1 a f ≤ C * eGrandLebesgueNorm μ 2 a f`. -/
theorem not_exists_eClassicalGrandLebesgueNorm_le :
    let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    let a : ℝ → ℝ := fun _ ↦ 1
    ¬ ∃ C : ℝ≥0, ∀ f : ℝ → ℝ, AEStronglyMeasurable f μ →
      eClassicalGrandLebesgueNorm μ 2 1 a f ≤ C * eGrandLebesgueNorm μ 2 a f := by
  intro μ a ⟨C, hC⟩
  let N0 : ℕ := Nat.floor (Real.exp 4 * (4 * (C : ℝ)) ^ 4) + 1
  let K : ℝ := ((max 3 N0 : ℕ) : ℝ)
  have hK_ge3 : (3 : ℝ) ≤ K := (Nat.ofNat_le_cast (n := max 3 N0)).mpr (le_max_left 3 N0)
  have hK_pos : 0 < K := by linarith
  let sk : Set ℝ := Set.Ioo (0 : ℝ) (Real.exp (-K))
  let fk : ℝ → ℝ := sk.indicator fun _ ↦ (1 : ℝ)
  have hsk_sub : sk ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right (Real.exp_le_one_iff.mpr (by linarith))
  have hμ_sk : μ sk = ENNReal.ofReal (Real.exp (-K)) := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left hsk_sub,
      Real.volume_Ioo, sub_zero]
  have heLp_fk : ∀ ε ∈ Set.Ioc (0 : ℝ) (2 - 1),
      eLpNorm fk (ENNReal.ofReal (2 - ε)) μ = ENNReal.ofReal (Real.exp (-K / (2 - ε))) := by
    intro ε hε
    have h2ε : 0 < 2 - ε := by linarith [hε.2]
    rw [eLpNorm_indicator_const measurableSet_Ioo.nullMeasurableSet
      (ENNReal.ofReal_pos.mpr h2ε).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal h2ε.le,
      hμ_sk, Real.eNorm_eq_ofReal_abs, abs_one, ENNReal.ofReal_one, one_mul,
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2; ring
  have hgl_le : eGrandLebesgueNorm μ 2 a fk ≤ ENNReal.ofReal (4 / K * Real.exp (-K / 2)) := by
    refine eGrandLebesgueNorm_le_iff.mpr fun ε hε ↦ ?_
    have h2ε : 0 < 2 - ε := by linarith [hε.2]
    rw [grandDensityMeasure_const_one, heLp_fk ε hε, ← ENNReal.ofReal_mul hε.1.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp_le : -K / (2 - ε) ≤ -K / 2 - K * ε / 4 := (div_le_iff₀ h2ε).mpr (by
      have hid : (-K / 2 - K * ε / 4) * (2 - ε) - (-K) = K * ε ^ 2 / 4 := by ring
      have hnn : 0 ≤ K * ε ^ 2 / 4 := by positivity
      linarith [hid])
    have hlin : K * ε / 4 ≤ Real.exp (K * ε / 4) :=
      (by linarith : K * ε / 4 ≤ K * ε / 4 + 1).trans (Real.add_one_le_exp _)
    have hε_exp : ε * Real.exp (-(K * ε / 4)) ≤ 4 / K := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hK_pos]; linarith
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hε.1.le).trans ?_
    rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc, mul_right_comm]
    exact mul_le_mul_of_nonneg_right hε_exp (Real.exp_pos _).le
  let εk : ℝ := 2 / K
  have hεk_mem : εk ∈ Set.Ioc (0 : ℝ) (2 - 1) := ⟨div_pos zero_lt_two hK_pos, by
    dsimp only [εk]; rw [show (2 : ℝ) - 1 = 1 by norm_num, div_le_one hK_pos]; linarith⟩
  have hcl_ge : ENNReal.ofReal (Real.exp (-1) * (1 / K) ^ (3 / 4 : ℝ) * Real.exp (-K / 2)) ≤
      eClassicalGrandLebesgueNorm μ 2 1 a fk := by
    refine le_trans ?_ (mul_eLpNorm_le_eClassicalGrandLebesgueNorm (μ := μ) (a := a) (f := fk)
      (θ := 1) hεk_mem)
    have hdens : μ.withDensity (fun _ ↦ ENNReal.ofReal (1 : ℝ) ^ εk) = μ := by simp
    rw [hdens, heLp_fk εk hεk_mem,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg zero_le_two hK_pos.le) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2εk : 4 / 3 ≤ 2 - εk := by
      dsimp [εk]; rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hK_pos]; linarith
    have hexp1 : 1 / (2 - εk) ≤ 3 / 4 := (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
      (by linarith)
    have hpow_ge : (1 / K) ^ (3 / 4 : ℝ) ≤ εk ^ (1 / (2 - εk)) :=
      (Real.rpow_le_rpow_of_exponent_ge (one_div_pos.mpr hK_pos)
        (div_le_one_of_le₀ (by linarith) hK_pos.le) hexp1).trans
        (Real.rpow_le_rpow (by positivity) (by dsimp [εk]; gcongr; norm_num) (by positivity))
    have hexp_ge : -K / 2 - 1 ≤ -K / (2 - εk) := (le_div_iff₀ (by linarith)).mpr (by
      have hid : (-K / 2 - 1) * (2 - 2 / K) + K = (2 - K) / K := by field_simp; ring
      have hneg : (2 - K) / K ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hK_pos.le
      dsimp only [εk]; linarith)
    have hrew : Real.exp (-1) * (1 / K) ^ (3 / 4 : ℝ) * Real.exp (-K / 2) =
        (1 / K) ^ (3 / 4 : ℝ) * Real.exp (-K / 2 - 1) := by
      rw [sub_eq_add_neg, Real.exp_add]; ring
    rw [hrew]
    exact mul_le_mul hpow_ge (Real.exp_le_exp.mpr hexp_ge) (Real.exp_pos _).le (by positivity)
  have hfk_meas : AEStronglyMeasurable fk μ :=
    (measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable
  have hineq := hcl_ge.trans ((hC fk hfk_meas).trans (mul_le_mul_right hgl_le C))
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hineq
  have hpow4 := pow_le_pow_left₀ (by positivity)
    (le_of_mul_le_mul_right (by linarith) (Real.exp_pos (-K / 2)) :
      Real.exp (-1) * (1 / K) ^ (3 / 4 : ℝ) ≤ (C : ℝ) * (4 / K)) 4
  rw [mul_pow, show ((1 / K) ^ (3 / 4 : ℝ)) ^ 4 = 1 / K ^ 3 by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity),
      show (3 / 4 : ℝ) * (4 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast, one_div_pow],
    show Real.exp (-1) ^ 4 = (Real.exp 4)⁻¹ by
      rw [← Real.exp_nat_mul, show (4 : ℕ) * (-1 : ℝ) = -4 by norm_num, Real.exp_neg]] at hpow4
  have hK_le : K ≤ Real.exp 4 * (4 * (C : ℝ)) ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_left hpow4
      (mul_nonneg (Real.exp_pos 4).le (pow_nonneg hK_pos.le 4))
    have hexp4_ne := (Real.exp_pos 4).ne'
    have hL : Real.exp 4 * K ^ 4 * ((Real.exp 4)⁻¹ * (1 / K ^ 3)) = K := by field_simp
    have hR : Real.exp 4 * K ^ 4 * ((C : ℝ) * (4 / K)) ^ 4 = Real.exp 4 * (4 * (C : ℝ)) ^ 4 := by
      field_simp
    linarith
  have hK_gt : Real.exp 4 * (4 * (C : ℝ)) ^ 4 < K := by
    refine (Nat.lt_floor_add_one (Real.exp 4 * (4 * (C : ℝ)) ^ 4)).trans_le ?_
    rw [show (Nat.floor (Real.exp 4 * (4 * (C : ℝ)) ^ 4) : ℝ) + 1 = (N0 : ℝ) by
      dsimp [N0]; push_cast; rfl]
    exact Nat.cast_le.mpr (le_max_right 3 N0)
  linarith

end EmbeddingsAndInterpolation

end PaperLib.MeasureTheory
