/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.PSeries
import PaperLib.Probability.Independence.BorelCantelli

/-!
# Quantitative Set-Mixing and Dynamical Borel–Cantelli Lemmas

This module develops quantitative set-valued $\phi$-mixing, $\Sigma$-mixing, super-polynomial
mixing, and observable $\phi$-mixing for measure-preserving dynamical systems `(T, μ)` inside
`namespace PaperLib.MeasureTheory`, together with observable-to-set transfer inequalities,
finite-horizon pair-correlation bounds, quantitative dynamical Borel–Cantelli laws, and positive and
negative examples on Bernoulli spaces.

## Main definitions

- `PaperLib.MeasureTheory.IsSetPhiMixing`: one-sided quantitative $\phi$-mixing on set families
  `(C₁, C₂, γ)` with decay rate `φ : ℕ → ℝ`.
- `PaperLib.MeasureTheory.IsSetSigmaMixing`: quantitative $\Sigma$-mixing (`Summable φ`).
- `PaperLib.MeasureTheory.IsSetSuperPolyMixing`: super-polynomial set mixing (`φ n * n ^ κ → 0`
  for all `κ : ℝ`).
- `PaperLib.MeasureTheory.IsAbsSetPhiMixing`: two-sided set $\phi$-mixing in real measure.
- `PaperLib.MeasureTheory.IsObservablePhiMixing`: quantitative observable $\phi$-mixing against
  observable norms `(norm₁, norm₂)`.

## Main results

- `PaperLib.MeasureTheory.IsSetPhiMixing.mono_families`,
  `PaperLib.MeasureTheory.IsSetSigmaMixing.mono_families`,
  `PaperLib.MeasureTheory.IsSetSuperPolyMixing.isSetSigmaMixing`,
  `PaperLib.MeasureTheory.IsAbsSetPhiMixing.isSetPhiMixing`,
  `PaperLib.MeasureTheory.IsObservablePhiMixing.isSetPhiMixing_of_indicator_bound`,
  `PaperLib.MeasureTheory.IsObservablePhiMixing.measureReal_inter_preimage_le_of_sandwiched`:
  monotonicity and observable-to-set / sandwich transfer bounds.
- `PaperLib.MeasureTheory.IsSetPhiMixing.sum_measureReal_inter_preimage_le`,
  `PaperLib.MeasureTheory.IsSetPhiMixing.one_sub_measureReal_biUnion_Icc_le`: finite-horizon
  pair-correlation and hitting-union bounds.
- `PaperLib.MeasureTheory.IsSetSigmaMixing.inv_le_measureReal_limsup_preimage_of_subset`,
  `PaperLib.MeasureTheory.IsSetSigmaMixing.inv_le_measureReal_limsup_preimage`,
  `PaperLib.MeasureTheory.IsSetSigmaMixing.measure_limsup_preimage_eq_one_of_subset`,
  `PaperLib.MeasureTheory.IsSetSigmaMixing.measure_limsup_preimage_eq_one`,
  `PaperLib.MeasureTheory.measure_limsup_preimage_eq_zero_of_summable`: Chung–Erdős quantitative
  dynamical Borel–Cantelli laws and zero–one laws for ergodic systems.
- `PaperLib.MeasureTheory.measurePreserving_shift_nat_bool`,
  `PaperLib.MeasureTheory.isSetSuperPolyMixing_shift_nat_bool`,
  `PaperLib.MeasureTheory.not_isSetPhiMixing_id_bool`,
  `PaperLib.MeasureTheory.exists_isSetSuperPolyMixing_shift_nat_bool`,
  `PaperLib.MeasureTheory.exists_not_isSetPhiMixing_id_bool`: concrete positive and negative
  Bernoulli examples and existential corollaries.

## References

- R. C. Bradley, *Basic Properties of Strong Mixing Conditions. A Survey and Some Open Questions*,
  *Probab. Surv.* **2** (2005), 107–144, doi:10.1214/154957805100000104.
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, Cham, 2021,
  doi:10.1007/978-3-030-61871-1.
- P. Walters, *An Introduction to Ergodic Theory*, Springer-Verlag, New York, 1982,
  doi:10.1007/978-1-4612-5775-2.

## Tags

ergodic theory, phi-mixing, Sigma-mixing, super-polynomial mixing, dynamical Borel-Cantelli
-/

public section

open Filter Set
open _root_.MeasureTheory
open scoped ENNReal MeasureTheory Topology

namespace PaperLib.MeasureTheory

/-! ### Quantitative Set-Mixing and Observable-Mixing Definitions -/

section MixingDefs

variable {X : Type*} [MeasurableSpace X]

/-- One-sided quantitative `(C₁, C₂, γ, φ)`-mixing for a dynamical system `(T, μ)`: `φ` is
non-increasing, nonneg, tends to `0`, `1 ≤ γ`, and for all `A ∈ C₁`, `B ∈ C₂`, `n : ℕ`,
`μ (A ∩ (T^[n]) ⁻¹' B) ≤ ENNReal.ofReal γ * μ A * μ B + ENNReal.ofReal (φ n) * μ B`. -/
@[expose] def IsSetPhiMixing (T : X → X) (μ : Measure X)
    (C₁ C₂ : Set (Set X)) (γ : ℝ) (φ : ℕ → ℝ) : Prop :=
  Antitone φ ∧ Tendsto φ atTop (𝓝 0) ∧ (∀ n : ℕ, 0 ≤ φ n) ∧ 1 ≤ γ ∧
    ∀ ⦃A B : Set X⦄, A ∈ C₁ → B ∈ C₂ → ∀ n : ℕ,
      μ (A ∩ (T^[n]) ⁻¹' B) ≤ ENNReal.ofReal γ * μ A * μ B + ENNReal.ofReal (φ n) * μ B

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsSetPhiMixing`. -/
theorem isSetPhiMixing_def (T : X → X) (μ : Measure X)
    (C₁ C₂ : Set (Set X)) (γ : ℝ) (φ : ℕ → ℝ) :
    IsSetPhiMixing T μ C₁ C₂ γ φ =
      (Antitone φ ∧ Tendsto φ atTop (𝓝 0) ∧ (∀ n : ℕ, 0 ≤ φ n) ∧ 1 ≤ γ ∧
        ∀ ⦃A B : Set X⦄, A ∈ C₁ → B ∈ C₂ → ∀ n : ℕ,
          μ (A ∩ (T^[n]) ⁻¹' B) ≤ ENNReal.ofReal γ * μ A * μ B + ENNReal.ofReal (φ n) * μ B) :=
  rfl

/-- Characterization of `PaperLib.MeasureTheory.IsSetPhiMixing`. -/
theorem isSetPhiMixing_iff {T : X → X} {μ : Measure X}
    {C₁ C₂ : Set (Set X)} {γ : ℝ} {φ : ℕ → ℝ} :
    IsSetPhiMixing T μ C₁ C₂ γ φ ↔
      Antitone φ ∧ Tendsto φ atTop (𝓝 0) ∧ (∀ n : ℕ, 0 ≤ φ n) ∧ 1 ≤ γ ∧
        ∀ ⦃A B : Set X⦄, A ∈ C₁ → B ∈ C₂ → ∀ n : ℕ,
          μ (A ∩ (T^[n]) ⁻¹' B) ≤ ENNReal.ofReal γ * μ A * μ B + ENNReal.ofReal (φ n) * μ B :=
  Iff.rfl

/-- Monotonicity of the decay rate `φ` in `IsSetPhiMixing`. -/
theorem IsSetPhiMixing.antitone {T : X → X} {μ : Measure X}
    {C₁ C₂ : Set (Set X)} {γ : ℝ} {φ : ℕ → ℝ}
    (hmix : IsSetPhiMixing T μ C₁ C₂ γ φ) : Antitone φ :=
  hmix.1

/-- Convergence `φ n → 0` of the decay rate in `IsSetPhiMixing`. -/
theorem IsSetPhiMixing.tendsto_zero {T : X → X} {μ : Measure X}
    {C₁ C₂ : Set (Set X)} {γ : ℝ} {φ : ℕ → ℝ}
    (hmix : IsSetPhiMixing T μ C₁ C₂ γ φ) : Tendsto φ atTop (𝓝 0) :=
  hmix.2.1

/-- Nonnegativity of the decay rate `φ` in `IsSetPhiMixing`. -/
theorem IsSetPhiMixing.nonneg {T : X → X} {μ : Measure X}
    {C₁ C₂ : Set (Set X)} {γ : ℝ} {φ : ℕ → ℝ}
    (hmix : IsSetPhiMixing T μ C₁ C₂ γ φ) (n : ℕ) : 0 ≤ φ n :=
  hmix.2.2.1 n

/-- Lower bound `1 ≤ γ` in `IsSetPhiMixing`. -/
theorem IsSetPhiMixing.one_le {T : X → X} {μ : Measure X}
    {C₁ C₂ : Set (Set X)} {γ : ℝ} {φ : ℕ → ℝ}
    (hmix : IsSetPhiMixing T μ C₁ C₂ γ φ) : 1 ≤ γ :=
  hmix.2.2.2.1

/-- Strict positivity `0 < γ` in `IsSetPhiMixing`. -/
theorem IsSetPhiMixing.pos {T : X → X} {μ : Measure X}
    {C₁ C₂ : Set (Set X)} {γ : ℝ} {φ : ℕ → ℝ}
    (hmix : IsSetPhiMixing T μ C₁ C₂ γ φ) : 0 < γ :=
  zero_lt_one.trans_le hmix.one_le

/-- Set-mixing correlation bound in `ℝ≥0∞` from `IsSetPhiMixing`. -/
theorem IsSetPhiMixing.measure_inter_preimage_le {T : X → X} {μ : Measure X}
    {C₁ C₂ : Set (Set X)} {γ : ℝ} {φ : ℕ → ℝ}
    (hmix : IsSetPhiMixing T μ C₁ C₂ γ φ) {A B : Set X} (hA : A ∈ C₁) (hB : B ∈ C₂) (n : ℕ) :
    μ (A ∩ (T^[n]) ⁻¹' B) ≤ ENNReal.ofReal γ * μ A * μ B + ENNReal.ofReal (φ n) * μ B :=
  hmix.2.2.2.2 hA hB n

/-- Set-mixing correlation bound in real measure `μ.real` on a finite measure space. -/
theorem IsSetPhiMixing.measureReal_inter_preimage_le {T : X → X} {μ : Measure X}
    [IsFiniteMeasure μ] {C₁ C₂ : Set (Set X)} {γ : ℝ} {φ : ℕ → ℝ}
    (hmix : IsSetPhiMixing T μ C₁ C₂ γ φ) {A B : Set X} (hA : A ∈ C₁) (hB : B ∈ C₂) (n : ℕ) :
    μ.real (A ∩ (T^[n]) ⁻¹' B) ≤ γ * μ.real A * μ.real B + φ n * μ.real B := by
  have hbd := hmix.measure_inter_preimage_le hA hB n
  have htop : ENNReal.ofReal γ * μ A * μ B + ENNReal.ofReal (φ n) * μ B ≠ ⊤ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ A))
        (measure_ne_top μ B),
       ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ B)⟩
  have hreal := ENNReal.toReal_mono htop hbd
  rw [ENNReal.toReal_add
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ A))
        (measure_ne_top μ B))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ B)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hmix.pos.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (hmix.nonneg n)] at hreal
  exact hreal

/-- Quantitative $\Sigma$-mixing with respect to `(C₁, C₂, γ)`: there exists a summable rate
`φ` satisfying `IsSetPhiMixing T μ C₁ C₂ γ φ`. -/
@[expose] def IsSetSigmaMixing (T : X → X) (μ : Measure X)
    (C₁ C₂ : Set (Set X)) (γ : ℝ) : Prop :=
  ∃ φ : ℕ → ℝ, IsSetPhiMixing T μ C₁ C₂ γ φ ∧ Summable φ

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsSetSigmaMixing`. -/
theorem isSetSigmaMixing_def (T : X → X) (μ : Measure X) (C₁ C₂ : Set (Set X)) (γ : ℝ) :
    IsSetSigmaMixing T μ C₁ C₂ γ =
      (∃ φ : ℕ → ℝ, IsSetPhiMixing T μ C₁ C₂ γ φ ∧ Summable φ) :=
  rfl

/-- Characterization of `PaperLib.MeasureTheory.IsSetSigmaMixing`. -/
theorem isSetSigmaMixing_iff {T : X → X} {μ : Measure X}
    {C₁ C₂ : Set (Set X)} {γ : ℝ} :
    IsSetSigmaMixing T μ C₁ C₂ γ ↔
      ∃ φ : ℕ → ℝ, IsSetPhiMixing T μ C₁ C₂ γ φ ∧ Summable φ :=
  Iff.rfl

/-- Quantitative `IsSetPhiMixing` with a summable rate yields `IsSetSigmaMixing`. -/
theorem IsSetPhiMixing.isSetSigmaMixing {T : X → X} {μ : Measure X}
    {C₁ C₂ : Set (Set X)} {γ : ℝ} {φ : ℕ → ℝ}
    (hmix : IsSetPhiMixing T μ C₁ C₂ γ φ) (hsum : Summable φ) :
    IsSetSigmaMixing T μ C₁ C₂ γ :=
  ⟨φ, hmix, hsum⟩

/-- Super-polynomial set mixing with respect to `(C₁, C₂, γ)`: there exists a rate `φ`
satisfying `IsSetPhiMixing T μ C₁ C₂ γ φ` such that `φ n * n ^ κ → 0` for every `κ : ℝ`. -/
@[expose] def IsSetSuperPolyMixing (T : X → X) (μ : Measure X)
    (C₁ C₂ : Set (Set X)) (γ : ℝ) : Prop :=
  ∃ φ : ℕ → ℝ, IsSetPhiMixing T μ C₁ C₂ γ φ ∧
    ∀ κ : ℝ, Tendsto (fun n : ℕ ↦ φ n * (n : ℝ) ^ κ) atTop (𝓝 0)

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsSetSuperPolyMixing`. -/
theorem isSetSuperPolyMixing_def (T : X → X) (μ : Measure X) (C₁ C₂ : Set (Set X)) (γ : ℝ) :
    IsSetSuperPolyMixing T μ C₁ C₂ γ =
      (∃ φ : ℕ → ℝ, IsSetPhiMixing T μ C₁ C₂ γ φ ∧
        ∀ κ : ℝ, Tendsto (fun n : ℕ ↦ φ n * (n : ℝ) ^ κ) atTop (𝓝 0)) :=
  rfl

/-- Characterization of `PaperLib.MeasureTheory.IsSetSuperPolyMixing`. -/
theorem isSetSuperPolyMixing_iff {T : X → X} {μ : Measure X}
    {C₁ C₂ : Set (Set X)} {γ : ℝ} :
    IsSetSuperPolyMixing T μ C₁ C₂ γ ↔
      ∃ φ : ℕ → ℝ, IsSetPhiMixing T μ C₁ C₂ γ φ ∧
        ∀ κ : ℝ, Tendsto (fun n : ℕ ↦ φ n * (n : ℝ) ^ κ) atTop (𝓝 0) :=
  Iff.rfl

/-- Two-sided set $\phi$-mixing on `(C₁, C₂)`:
`|μ.real (A ∩ (T^[n]) ⁻¹' B) - μ.real A * μ.real B| ≤ φ n * μ.real B`. -/
@[expose] def IsAbsSetPhiMixing (T : X → X) (μ : Measure X)
    (C₁ C₂ : Set (Set X)) (φ : ℕ → ℝ) : Prop :=
  Antitone φ ∧ Tendsto φ atTop (𝓝 0) ∧ (∀ n : ℕ, 0 ≤ φ n) ∧
    ∀ ⦃A B : Set X⦄, A ∈ C₁ → B ∈ C₂ → ∀ n : ℕ,
      |μ.real (A ∩ (T^[n]) ⁻¹' B) - μ.real A * μ.real B| ≤ φ n * μ.real B

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsAbsSetPhiMixing`. -/
theorem isAbsSetPhiMixing_def (T : X → X) (μ : Measure X)
    (C₁ C₂ : Set (Set X)) (φ : ℕ → ℝ) :
    IsAbsSetPhiMixing T μ C₁ C₂ φ =
      (Antitone φ ∧ Tendsto φ atTop (𝓝 0) ∧ (∀ n : ℕ, 0 ≤ φ n) ∧
        ∀ ⦃A B : Set X⦄, A ∈ C₁ → B ∈ C₂ → ∀ n : ℕ,
          |μ.real (A ∩ (T^[n]) ⁻¹' B) - μ.real A * μ.real B| ≤ φ n * μ.real B) :=
  rfl

/-- Characterization of `PaperLib.MeasureTheory.IsAbsSetPhiMixing`. -/
theorem isAbsSetPhiMixing_iff {T : X → X} {μ : Measure X}
    {C₁ C₂ : Set (Set X)} {φ : ℕ → ℝ} :
    IsAbsSetPhiMixing T μ C₁ C₂ φ ↔
      Antitone φ ∧ Tendsto φ atTop (𝓝 0) ∧ (∀ n : ℕ, 0 ≤ φ n) ∧
        ∀ ⦃A B : Set X⦄, A ∈ C₁ → B ∈ C₂ → ∀ n : ℕ,
          |μ.real (A ∩ (T^[n]) ⁻¹' B) - μ.real A * μ.real B| ≤ φ n * μ.real B :=
  Iff.rfl

/-- Monotonicity of the decay rate `φ` in `IsAbsSetPhiMixing`. -/
theorem IsAbsSetPhiMixing.antitone {T : X → X} {μ : Measure X}
    {C₁ C₂ : Set (Set X)} {φ : ℕ → ℝ}
    (hmix : IsAbsSetPhiMixing T μ C₁ C₂ φ) : Antitone φ :=
  hmix.1

/-- Convergence `φ n → 0` of the decay rate in `IsAbsSetPhiMixing`. -/
theorem IsAbsSetPhiMixing.tendsto_zero {T : X → X} {μ : Measure X}
    {C₁ C₂ : Set (Set X)} {φ : ℕ → ℝ}
    (hmix : IsAbsSetPhiMixing T μ C₁ C₂ φ) : Tendsto φ atTop (𝓝 0) :=
  hmix.2.1

/-- Nonnegativity of the decay rate `φ` in `IsAbsSetPhiMixing`. -/
theorem IsAbsSetPhiMixing.nonneg {T : X → X} {μ : Measure X}
    {C₁ C₂ : Set (Set X)} {φ : ℕ → ℝ}
    (hmix : IsAbsSetPhiMixing T μ C₁ C₂ φ) (n : ℕ) : 0 ≤ φ n :=
  hmix.2.2.1 n

/-- Two-sided correlation error bound in `IsAbsSetPhiMixing`. -/
theorem IsAbsSetPhiMixing.abs_sub_le {T : X → X} {μ : Measure X}
    {C₁ C₂ : Set (Set X)} {φ : ℕ → ℝ}
    (hmix : IsAbsSetPhiMixing T μ C₁ C₂ φ) {A B : Set X} (hA : A ∈ C₁) (hB : B ∈ C₂) (n : ℕ) :
    |μ.real (A ∩ (T^[n]) ⁻¹' B) - μ.real A * μ.real B| ≤ φ n * μ.real B :=
  hmix.2.2.2 hA hB n

/-- Quantitative observable $\phi$-mixing with respect to observable classes `(F₁, norm₁)` and
`(F₂, norm₂)`: `|(∫ f (T^[n] x) * g x ∂μ) - (∫ f ∂μ) * (∫ g ∂μ)| ≤ norm₁ f * norm₂ g * φ n`. -/
@[expose] def IsObservablePhiMixing (T : X → X) (μ : Measure X)
    (F₁ F₂ : Set (X → ℝ)) (norm₁ norm₂ : (X → ℝ) → ℝ) (φ : ℕ → ℝ) : Prop :=
  Antitone φ ∧ Tendsto φ atTop (𝓝 0) ∧ (∀ n : ℕ, 0 ≤ φ n) ∧
    ∀ ⦃f g : X → ℝ⦄, f ∈ F₁ → g ∈ F₂ → ∀ n : ℕ,
      |(∫ x, f (T^[n] x) * g x ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)| ≤
        norm₁ f * norm₂ g * φ n

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsObservablePhiMixing`. -/
theorem isObservablePhiMixing_def (T : X → X) (μ : Measure X)
    (F₁ F₂ : Set (X → ℝ)) (norm₁ norm₂ : (X → ℝ) → ℝ) (φ : ℕ → ℝ) :
    IsObservablePhiMixing T μ F₁ F₂ norm₁ norm₂ φ =
      (Antitone φ ∧ Tendsto φ atTop (𝓝 0) ∧ (∀ n : ℕ, 0 ≤ φ n) ∧
        ∀ ⦃f g : X → ℝ⦄, f ∈ F₁ → g ∈ F₂ → ∀ n : ℕ,
          |(∫ x, f (T^[n] x) * g x ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)| ≤
            norm₁ f * norm₂ g * φ n) :=
  rfl

/-- Characterization of `PaperLib.MeasureTheory.IsObservablePhiMixing`. -/
theorem isObservablePhiMixing_iff {T : X → X} {μ : Measure X}
    {F₁ F₂ : Set (X → ℝ)} {norm₁ norm₂ : (X → ℝ) → ℝ} {φ : ℕ → ℝ} :
    IsObservablePhiMixing T μ F₁ F₂ norm₁ norm₂ φ ↔
      Antitone φ ∧ Tendsto φ atTop (𝓝 0) ∧ (∀ n : ℕ, 0 ≤ φ n) ∧
        ∀ ⦃f g : X → ℝ⦄, f ∈ F₁ → g ∈ F₂ → ∀ n : ℕ,
          |(∫ x, f (T^[n] x) * g x ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)| ≤
            norm₁ f * norm₂ g * φ n :=
  Iff.rfl

/-- Monotonicity of the decay rate `φ` in `IsObservablePhiMixing`. -/
theorem IsObservablePhiMixing.antitone {T : X → X} {μ : Measure X}
    {F₁ F₂ : Set (X → ℝ)} {norm₁ norm₂ : (X → ℝ) → ℝ} {φ : ℕ → ℝ}
    (hmix : IsObservablePhiMixing T μ F₁ F₂ norm₁ norm₂ φ) : Antitone φ :=
  hmix.1

/-- Convergence `φ n → 0` of the decay rate in `IsObservablePhiMixing`. -/
theorem IsObservablePhiMixing.tendsto_zero {T : X → X} {μ : Measure X}
    {F₁ F₂ : Set (X → ℝ)} {norm₁ norm₂ : (X → ℝ) → ℝ} {φ : ℕ → ℝ}
    (hmix : IsObservablePhiMixing T μ F₁ F₂ norm₁ norm₂ φ) : Tendsto φ atTop (𝓝 0) :=
  hmix.2.1

/-- Nonnegativity of the decay rate `φ` in `IsObservablePhiMixing`. -/
theorem IsObservablePhiMixing.nonneg {T : X → X} {μ : Measure X}
    {F₁ F₂ : Set (X → ℝ)} {norm₁ norm₂ : (X → ℝ) → ℝ} {φ : ℕ → ℝ}
    (hmix : IsObservablePhiMixing T μ F₁ F₂ norm₁ norm₂ φ) (n : ℕ) : 0 ≤ φ n :=
  hmix.2.2.1 n

/-- Observable correlation error bound in `IsObservablePhiMixing`. -/
theorem IsObservablePhiMixing.abs_sub_le {T : X → X} {μ : Measure X}
    {F₁ F₂ : Set (X → ℝ)} {norm₁ norm₂ : (X → ℝ) → ℝ} {φ : ℕ → ℝ}
    (hmix : IsObservablePhiMixing T μ F₁ F₂ norm₁ norm₂ φ) {f g : X → ℝ}
    (hf : f ∈ F₁) (hg : g ∈ F₂) (n : ℕ) :
    |(∫ x, f (T^[n] x) * g x ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)| ≤
      norm₁ f * norm₂ g * φ n :=
  hmix.2.2.2 hf hg n

end MixingDefs

/-! ### Monotonicity and Observable-to-Set Transfer Lemmas -/

section MixingTransfers

variable {X : Type*} [MeasurableSpace X]

private lemma measure_inter_preimage_le_of_real {T : X → X} {μ : Measure X}
    [IsFiniteMeasure μ] {A B : Set X} {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hreal : μ.real (A ∩ (T^[n]) ⁻¹' B) ≤ 1 * μ.real A * μ.real B + r * μ.real B) :
    μ (A ∩ (T^[n]) ⁻¹' B) ≤ ENNReal.ofReal 1 * μ A * μ B + ENNReal.ofReal r * μ B := by
  rw [ENNReal.ofReal_one, one_mul, ← ofReal_measureReal (measure_ne_top μ (A ∩ (T^[n]) ⁻¹' B)),
    ← ofReal_measureReal (measure_ne_top μ A), ← ofReal_measureReal (measure_ne_top μ B),
    ← ENNReal.ofReal_mul measureReal_nonneg, ← ENNReal.ofReal_mul hr,
    ← ENNReal.ofReal_add (mul_nonneg measureReal_nonneg measureReal_nonneg)
      (mul_nonneg hr measureReal_nonneg)]
  exact ENNReal.ofReal_le_ofReal (by simpa [one_mul] using hreal)

private lemma integrable_of_nonneg_le_one {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) (hf_le : ∀ x, f x ≤ 1) :
    Integrable f μ :=
  Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (hf_nn x)]; exact hf_le x)

/-- Monotonicity of `IsSetPhiMixing` under shrinking the set families `C₁, C₂` and relaxing `γ`,
`φ`. -/
theorem IsSetPhiMixing.mono_families {T : X → X} {μ : Measure X}
    {C₁ C₁' C₂ C₂' : Set (Set X)} {γ γ' : ℝ} {φ φ' : ℕ → ℝ}
    (hmix : IsSetPhiMixing T μ C₁ C₂ γ φ) (hC₁ : C₁' ⊆ C₁) (hC₂ : C₂' ⊆ C₂)
    (hγ : γ ≤ γ') (hφ_anti : Antitone φ') (hφ_tend : Tendsto φ' atTop (𝓝 0))
    (hφ_le : ∀ n : ℕ, φ n ≤ φ' n) :
    IsSetPhiMixing T μ C₁' C₂' γ' φ' := by
  refine ⟨hφ_anti, hφ_tend, fun n ↦ (hmix.nonneg n).trans (hφ_le n), hmix.one_le.trans hγ,
    fun A B hA hB n ↦ ?_⟩
  refine (hmix.measure_inter_preimage_le (hC₁ hA) (hC₂ hB) n).trans ?_
  refine add_le_add ?_ ?_
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hγ) bot_le) bot_le
  · exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hφ_le n)) bot_le

/-- Monotonicity of `IsSetSigmaMixing` under shrinking `C₁, C₂` and increasing `γ`. -/
theorem IsSetSigmaMixing.mono_families {T : X → X} {μ : Measure X}
    {C₁ C₁' C₂ C₂' : Set (Set X)} {γ γ' : ℝ}
    (hmix : IsSetSigmaMixing T μ C₁ C₂ γ) (hC₁ : C₁' ⊆ C₁) (hC₂ : C₂' ⊆ C₂) (hγ : γ ≤ γ') :
    IsSetSigmaMixing T μ C₁' C₂' γ' := by
  obtain ⟨φ, hφ, hsum⟩ := hmix
  exact ⟨φ, hφ.mono_families hC₁ hC₂ hγ hφ.antitone hφ.tendsto_zero (fun _ ↦ le_rfl), hsum⟩

/-- Any super-polynomially mixing system is $\Sigma$-mixing. -/
theorem IsSetSuperPolyMixing.isSetSigmaMixing {T : X → X} {μ : Measure X}
    {C₁ C₂ : Set (Set X)} {γ : ℝ} (hmix : IsSetSuperPolyMixing T μ C₁ C₂ γ) :
    IsSetSigmaMixing T μ C₁ C₂ γ := by
  obtain ⟨φ, hφ, hpoly⟩ := hmix
  refine hφ.isSetSigmaMixing ?_
  have hev : ∀ᶠ n : ℕ in atTop, φ n * (n : ℝ) ^ (2 : ℝ) ≤ 1 :=
    (hpoly 2).eventually (ge_mem_nhds zero_lt_one)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 1))
  have hsum_inv : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) ^ (2 : ℝ))) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 2)
  refine (summable_nat_add_iff N).mp ?_
  refine Summable.of_nonneg_of_le (fun k ↦ hφ.nonneg (k + N)) (fun k ↦ ?_)
    (hsum_inv.comp_injective (add_left_injective N))
  obtain ⟨hle, hge⟩ := hN (k + N) (Nat.le_add_left N k)
  have hpos : (0 : ℝ) < ((k + N : ℕ) : ℝ) ^ (2 : ℝ) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hge)) 2
  exact (le_div_iff₀ hpos).mpr (by simpa using hle)

/-- Two-sided `IsAbsSetPhiMixing` on a finite measure space implies one-sided `IsSetPhiMixing`
with `γ = 1`. -/
theorem IsAbsSetPhiMixing.isSetPhiMixing {T : X → X} {μ : Measure X} [IsFiniteMeasure μ]
    {C₁ C₂ : Set (Set X)} {φ : ℕ → ℝ} (hmix : IsAbsSetPhiMixing T μ C₁ C₂ φ) :
    IsSetPhiMixing T μ C₁ C₂ 1 φ := by
  refine ⟨hmix.antitone, hmix.tendsto_zero, hmix.nonneg, le_rfl, fun A B hA hB n ↦ ?_⟩
  have hreal : μ.real (A ∩ (T^[n]) ⁻¹' B) ≤ 1 * μ.real A * μ.real B + φ n * μ.real B := by
    have hle := (le_abs_self _).trans (hmix.abs_sub_le hA hB n)
    linarith
  exact measure_inter_preimage_le_of_real (hmix.nonneg n) hreal

/-- Two-sided `IsAbsSetPhiMixing` with a summable rate on a finite measure space implies
`IsSetSigmaMixing` with `γ = 1`. -/
theorem IsAbsSetPhiMixing.isSetSigmaMixing {T : X → X} {μ : Measure X} [IsFiniteMeasure μ]
    {C₁ C₂ : Set (Set X)} {φ : ℕ → ℝ} (hmix : IsAbsSetPhiMixing T μ C₁ C₂ φ)
    (hsum : Summable φ) :
    IsSetSigmaMixing T μ C₁ C₂ 1 :=
  hmix.isSetPhiMixing.isSetSigmaMixing hsum

/-- Observable $\phi$-mixing transfers to set $\phi$-mixing whenever indicators of `C₂` lie in
`F₁` with `norm₁ (χ_B) ≤ c₁ * μ.real B` and indicators of `C₁` lie in `F₂` with bounded norm
`0 ≤ norm₂ (χ_A) ≤ c₂`. -/
theorem IsObservablePhiMixing.isSetPhiMixing_of_indicator_bound
    {T : X → X} {μ : Measure X} [IsFiniteMeasure μ]
    {F₁ F₂ : Set (X → ℝ)} {norm₁ norm₂ : (X → ℝ) → ℝ} {φ : ℕ → ℝ}
    (hmix : IsObservablePhiMixing T μ F₁ F₂ norm₁ norm₂ φ) (hT : Measurable T)
    {C₁ C₂ : Set (Set X)} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h₁ : ∀ ⦃B : Set X⦄, B ∈ C₂ → MeasurableSet B ∧ B.indicator (1 : X → ℝ) ∈ F₁ ∧
      norm₁ (B.indicator 1) ≤ c₁ * μ.real B)
    (h₂ : ∀ ⦃A : Set X⦄, A ∈ C₁ → MeasurableSet A ∧ A.indicator (1 : X → ℝ) ∈ F₂ ∧
      0 ≤ norm₂ (A.indicator 1) ∧ norm₂ (A.indicator 1) ≤ c₂) :
    IsSetPhiMixing T μ C₁ C₂ 1 (fun n ↦ (c₁ * c₂) * φ n) := by
  refine ⟨fun _ _ hmn ↦ mul_le_mul_of_nonneg_left (hmix.antitone hmn) (mul_nonneg hc₁ hc₂),
    by simpa using hmix.tendsto_zero.const_mul (c₁ * c₂),
    fun n ↦ mul_nonneg (mul_nonneg hc₁ hc₂) (hmix.nonneg n), le_rfl,
    fun A B hA hB n ↦ ?_⟩
  rcases h₁ hB with ⟨hBm, hBf, hBn⟩
  rcases h₂ hA with ⟨hAm, hAf, hAn0, hAn⟩
  have hmeas_inter : MeasurableSet (A ∩ (T^[n]) ⁻¹' B) :=
    hAm.inter ((hT.iterate n) hBm)
  have hinter : ∫ x, (B.indicator (1 : X → ℝ)) (T^[n] x) * (A.indicator (1 : X → ℝ)) x ∂μ =
      μ.real (A ∩ (T^[n]) ⁻¹' B) := by
    have hpt : ∀ x : X, (B.indicator (1 : X → ℝ)) (T^[n] x) * (A.indicator (1 : X → ℝ)) x =
        ((A ∩ (T^[n]) ⁻¹' B).indicator (1 : X → ℝ)) x := fun x ↦ by
      by_cases hxA : x ∈ A <;> by_cases hxB : T^[n] x ∈ B <;>
        simp [Set.indicator, hxA, hxB]
    simp_rw [hpt, integral_indicator_one hmeas_inter]
  have hnorm_le : norm₁ (B.indicator 1) * norm₂ (A.indicator 1) * φ n ≤
      ((c₁ * c₂) * φ n) * μ.real B := by
    calc norm₁ (B.indicator 1) * norm₂ (A.indicator 1) * φ n
        ≤ (c₁ * μ.real B) * norm₂ (A.indicator 1) * φ n :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hBn hAn0) (hmix.nonneg n)
      _ ≤ (c₁ * μ.real B) * c₂ * φ n :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hAn (mul_nonneg hc₁ measureReal_nonneg))
            (hmix.nonneg n)
      _ = ((c₁ * c₂) * φ n) * μ.real B := by ring
  have hreal : μ.real (A ∩ (T^[n]) ⁻¹' B) ≤
      1 * μ.real A * μ.real B + ((c₁ * c₂) * φ n) * μ.real B := by
    have hmix_pt := (le_abs_self _).trans (hmix.abs_sub_le hBf hAf n)
    rw [hinter, integral_indicator_one hBm, integral_indicator_one hAm] at hmix_pt
    linarith [hnorm_le]
  exact measure_inter_preimage_le_of_real (mul_nonneg (mul_nonneg hc₁ hc₂) (hmix.nonneg n)) hreal

/-- Sandwiched observable-to-set correlation bound: if `χ_A ≤ fA ≤ χ_U` (`fA ∈ F₁`) and
`χ_B ≤ fB ≤ χ_V` (`fB ∈ F₂`), then observable $\phi$-mixing controls
`μ.real (B ∩ (T^[n]) ⁻¹' A) ≤ μ.real U * μ.real V + norm₁ fA * norm₂ fB * φ n`. -/
theorem IsObservablePhiMixing.measureReal_inter_preimage_le_of_sandwiched
    {T : X → X} {μ : Measure X} [IsFiniteMeasure μ]
    {F₁ F₂ : Set (X → ℝ)} {norm₁ norm₂ : (X → ℝ) → ℝ} {φ : ℕ → ℝ}
    (hmix : IsObservablePhiMixing T μ F₁ F₂ norm₁ norm₂ φ) (hT : Measurable T)
    {A B U V : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hU : MeasurableSet U) (hV : MeasurableSet V)
    {fA fB : X → ℝ} (hfA_mem : fA ∈ F₁) (hfB_mem : fB ∈ F₂)
    (hfA_meas : Measurable fA) (hfB_meas : Measurable fB)
    (hA_low : ∀ x, A.indicator (1 : X → ℝ) x ≤ fA x)
    (hA_high : ∀ x, fA x ≤ U.indicator (1 : X → ℝ) x)
    (hB_low : ∀ x, B.indicator (1 : X → ℝ) x ≤ fB x)
    (hB_high : ∀ x, fB x ≤ V.indicator (1 : X → ℝ) x) (n : ℕ) :
    μ.real (B ∩ (T^[n]) ⁻¹' A) ≤ μ.real U * μ.real V + norm₁ fA * norm₂ fB * φ n := by
  -- Step 1: Establish `[0, 1]` bounds and integrability for `fA`, `fB`, and `(fA ∘ T^[n]) * fB`.
  have hfA_nn : ∀ x, 0 ≤ fA x := fun x ↦
    (indicator_nonneg (fun _ _ ↦ zero_le_one) x).trans (hA_low x)
  have hfB_nn : ∀ x, 0 ≤ fB x := fun x ↦
    (indicator_nonneg (fun _ _ ↦ zero_le_one) x).trans (hB_low x)
  have hfA_le1 : ∀ x, fA x ≤ 1 := fun x ↦
    (hA_high x).trans (indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) x)
  have hfB_le1 : ∀ x, fB x ≤ 1 := fun x ↦
    (hB_high x).trans (indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) x)
  have hfA_int : Integrable fA μ := integrable_of_nonneg_le_one hfA_meas hfA_nn hfA_le1
  have hfB_int : Integrable fB μ := integrable_of_nonneg_le_one hfB_meas hfB_nn hfB_le1
  have hprod_int : Integrable (fun x ↦ fA (T^[n] x) * fB x) μ :=
    integrable_of_nonneg_le_one ((hfA_meas.comp (hT.iterate n)).mul hfB_meas)
      (fun x ↦ mul_nonneg (hfA_nn (T^[n] x)) (hfB_nn x))
      (fun x ↦ (mul_le_mul (hfA_le1 (T^[n] x)) (hfB_le1 x) (hfB_nn x) zero_le_one).trans_eq
        (one_mul 1))
  -- Step 2: Compare `1_{B ∩ T⁻ⁿ(A)}` with `(fA ∘ T^[n]) * fB` and `fA, fB` with `1_U, 1_V`.
  have hle_prod : μ.real (B ∩ (T^[n]) ⁻¹' A) ≤ ∫ x, fA (T^[n] x) * fB x ∂μ := by
    rw [← integral_indicator_one (hB.inter ((hT.iterate n) hA))]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator (hB.inter ((hT.iterate n) hA)))
      hprod_int fun x ↦ ?_
    by_cases hxmem : x ∈ B ∩ (T^[n]) ⁻¹' A
    · rw [Set.indicator_of_mem hxmem, Pi.one_apply]
      have h1 : 1 ≤ fA (T^[n] x) := by
        simpa [Set.indicator_of_mem (Set.mem_preimage.mp hxmem.2)] using hA_low (T^[n] x)
      have h2 : 1 ≤ fB x := by
        simpa [Set.indicator_of_mem hxmem.1] using hB_low x
      exact one_le_mul_of_one_le_of_one_le h1 h2
    · rw [Set.indicator_of_notMem hxmem]
      exact mul_nonneg (hfA_nn (T^[n] x)) (hfB_nn x)
  have hmix_bd := (le_abs_self _).trans (hmix.abs_sub_le hfA_mem hfB_mem n)
  have hA_le_U : ∫ x, fA x ∂μ ≤ μ.real U := by
    rw [← integral_indicator_one hU]
    exact integral_mono hfA_int ((integrable_const (1 : ℝ)).indicator hU) hA_high
  have hB_le_V : ∫ x, fB x ∂μ ≤ μ.real V := by
    rw [← integral_indicator_one hV]
    exact integral_mono hfB_int ((integrable_const (1 : ℝ)).indicator hV) hB_high
  have hprod_le : (∫ x, fA x ∂μ) * (∫ x, fB x ∂μ) ≤ μ.real U * μ.real V :=
    mul_le_mul hA_le_U hB_le_V (integral_nonneg hfB_nn) measureReal_nonneg
  linarith

end MixingTransfers

/-! ### Pair-Correlation Bounds and Dynamical Borel–Cantelli Theorems -/

section DynamicalBorelCantelli

variable {X : Type*} [MeasurableSpace X]

private lemma sum_filter_lt_sub_le (s : Finset ℕ) (φ : ℕ → ℝ) (hφ_nn : ∀ k, 0 ≤ φ k)
    (j : ℕ) (hj : j ∈ s) :
    ∑ i ∈ s, (if i < j then φ (j - i) else 0) ≤ ∑ k ∈ Finset.Icc 1 (s.sup id), φ k := by
  classical
  rw [← Finset.sum_filter]
  have hinj : Set.InjOn (fun i : ℕ ↦ j - i) (s.filter (· < j)) := by
    intro a ha b hb hab
    dsimp only at hab
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
    omega
  have hsub : Finset.image (fun i ↦ j - i) (s.filter (· < j)) ⊆ Finset.Icc 1 (s.sup id) := by
    intro k hk
    rw [Finset.mem_image] at hk
    rcases hk with ⟨i, hi, rfl⟩
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_Icc]
    have hjsup : j ≤ s.sup id := Finset.le_sup (f := id) hj
    omega
  calc ∑ i ∈ s.filter (· < j), φ (j - i)
      = ∑ k ∈ Finset.image (fun i ↦ j - i) (s.filter (· < j)), φ k :=
        (Finset.sum_image (fun a ha b hb hab ↦ hinj ha hb hab)).symm
    _ ≤ ∑ k ∈ Finset.Icc 1 (s.sup id), φ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hφ_nn k

private lemma sum_ite_lt_mul_le (s : Finset ℕ) (φ : ℕ → ℝ) (hφ_nn : ∀ k, 0 ≤ φ k)
    (a : ℕ → ℝ) (ha_nn : ∀ k, 0 ≤ a k) :
    ∑ i ∈ s, ∑ j ∈ s, (if i < j then φ (j - i) * a j else 0) ≤
      (∑ k ∈ Finset.Icc 1 (s.sup id), φ k) * (∑ i ∈ s, a i) := by
  rw [Finset.sum_comm]
  have hfactor : ∑ j ∈ s, ∑ i ∈ s, (if i < j then φ (j - i) * a j else 0) =
      ∑ j ∈ s, (∑ i ∈ s, (if i < j then φ (j - i) else 0)) * a j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [hfactor, Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj ↦
    mul_le_mul_of_nonneg_right (sum_filter_lt_sub_le s φ hφ_nn j hj) (ha_nn j)

/-- Finite-horizon pair-correlation upper bound for hitting sets `(T^[n]) ⁻¹' (E n)` with
`E n ⊆ F n` under `IsSetPhiMixing` and measure preservation. -/
theorem IsSetPhiMixing.sum_measureReal_inter_preimage_le
    {T : X → X} {μ : Measure X} [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {C₁ C₂ : Set (Set X)} {γ : ℝ} {φ : ℕ → ℝ}
    (hmix : IsSetPhiMixing T μ C₁ C₂ γ φ)
    {E F : ℕ → Set X} (hEm : ∀ n, MeasurableSet (E n)) (hEF : ∀ n, E n ⊆ F n)
    (hFC₁ : ∀ n, F n ∈ C₁) (hFC₂ : ∀ n, F n ∈ C₂) (s : Finset ℕ) :
    ∑ i ∈ s, ∑ j ∈ s, μ.real ((T^[i]) ⁻¹' E i ∩ (T^[j]) ⁻¹' E j) ≤
      (1 + 2 * ∑ k ∈ Finset.Icc 1 (s.sup id), φ k) * (∑ i ∈ s, μ.real (F i)) +
        γ * (∑ i ∈ s, μ.real (F i)) ^ 2 := by
  classical
  let A : ℕ → Set X := fun n ↦ (T^[n]) ⁻¹' E n
  let a : ℕ → ℝ := fun n ↦ μ.real (F n)
  let Cφ : ℝ := ∑ k ∈ Finset.Icc 1 (s.sup id), φ k
  -- Step 1: Bound off-diagonal pairs `i < j` using `MeasurePreserving` and `IsSetPhiMixing`.
  have hpair : ∀ i j : ℕ, i < j →
      μ.real (A i ∩ A j) ≤ γ * a i * a j + φ (j - i) * a j := fun i j hij ↦ by
    have heq_pre : A i ∩ A j = (T^[i]) ⁻¹' (E i ∩ (T^[j - i]) ⁻¹' E j) := by
      ext x
      have hj_eq : (j - i) + i = j := Nat.sub_add_cancel hij.le
      have hiter : (T^[j]) x = (T^[j - i]) ((T^[i]) x) := by
        conv_lhs => rw [← hj_eq]
        rw [Function.iterate_add_apply]
      simp only [A, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, hiter ▸ h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, hiter.symm ▸ h2⟩
    have hmeas_int : MeasurableSet (E i ∩ (T^[j - i]) ⁻¹' E j) :=
      (hEm i).inter ((hT.measurable.iterate (j - i)) (hEm j))
    have hmeas_eq : μ.real (A i ∩ A j) = μ.real (E i ∩ (T^[j - i]) ⁻¹' E j) := by
      rw [measureReal_def, heq_pre, (hT.iterate i).measure_preimage hmeas_int.nullMeasurableSet,
        measureReal_def]
    have hsub_F : E i ∩ (T^[j - i]) ⁻¹' E j ⊆ F i ∩ (T^[j - i]) ⁻¹' F j :=
      inter_subset_inter (hEF i) (preimage_mono (hEF j))
    calc μ.real (A i ∩ A j)
        = μ.real (E i ∩ (T^[j - i]) ⁻¹' E j) := hmeas_eq
      _ ≤ μ.real (F i ∩ (T^[j - i]) ⁻¹' F j) := measureReal_mono hsub_F (measure_ne_top μ _)
      _ ≤ γ * a i * a j + φ (j - i) * a j :=
          hmix.measureReal_inter_preimage_le (hFC₁ i) (hFC₂ j) (j - i)
  -- Step 2: Assemble a symmetric pointwise bound for all `(i, j) ∈ s × s`.
  have hterm : ∀ i ∈ s, ∀ j ∈ s,
      μ.real (A i ∩ A j) ≤
        (if i = j then a i else 0) + γ * a i * a j +
          (if i < j then φ (j - i) * a j else 0) + (if j < i then φ (i - j) * a i else 0) := by
    intro i _ j _
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hp := hpair i j hij
      simp only [hij.ne, ↓reduceIte, hij, not_lt_of_gt hij, zero_add, add_zero]
      linarith
    · simp only [↓reduceIte, lt_irrefl, add_zero, inter_self]
      have hAi : μ.real (A i) ≤ a i := by
        have hpeq : μ (A i) = μ (E i) :=
          (hT.iterate i).measure_preimage (hEm i).nullMeasurableSet
        calc μ.real (A i) = μ.real (E i) := by simp [measureReal_def, hpeq]
          _ ≤ μ.real (F i) := measureReal_mono (hEF i) (measure_ne_top μ _)
      linarith [show 0 ≤ γ * a i * a i by have := hmix.pos; positivity]
    · have hswap := hpair j i hji
      rw [inter_comm] at hswap
      simp only [hji.ne', ↓reduceIte, not_lt_of_gt hji, hji, zero_add, add_zero]
      linarith [mul_comm (a i) (a j)]
  -- Step 3: Sum over `s × s` and bound both off-diagonal lag sums via `sum_ite_lt_mul_le`.
  calc ∑ i ∈ s, ∑ j ∈ s, μ.real (A i ∩ A j)
      ≤ ∑ i ∈ s, ∑ j ∈ s,
          ((if i = j then a i else 0) + γ * a i * a j +
            (if i < j then φ (j - i) * a j else 0) + (if j < i then φ (i - j) * a i else 0)) :=
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hterm i hi j hj
    _ = (∑ i ∈ s, ∑ j ∈ s, (if i = j then a i else 0)) +
          (∑ i ∈ s, ∑ j ∈ s, γ * a i * a j) +
          (∑ i ∈ s, ∑ j ∈ s, (if i < j then φ (j - i) * a j else 0)) +
          (∑ i ∈ s, ∑ j ∈ s, (if j < i then φ (i - j) * a i else 0)) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ (∑ i ∈ s, a i) + γ * (∑ i ∈ s, a i) ^ 2 + Cφ * (∑ i ∈ s, a i) + Cφ * (∑ i ∈ s, a i) := by
        refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
        · exact (Finset.sum_congr rfl fun i hi ↦ by simp [hi]).le
        · have hsq : ∑ i ∈ s, ∑ j ∈ s, γ * a i * a j = γ * (∑ i ∈ s, a i) ^ 2 := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [← Finset.mul_sum]; simp only [mul_assoc]
          exact hsq.le
        · exact sum_ite_lt_mul_le s φ hmix.nonneg a (fun _ ↦ measureReal_nonneg)
        · rw [Finset.sum_comm]
          exact sum_ite_lt_mul_le s φ hmix.nonneg a (fun _ ↦ measureReal_nonneg)
    _ = (1 + 2 * Cφ) * (∑ i ∈ s, a i) + γ * (∑ i ∈ s, a i) ^ 2 := by ring

/-- Finite-horizon hitting union estimate for a single set `B ∈ C₁ ∩ C₂` under `IsSetPhiMixing`
with `γ = 1`:
`1 - μ.real (⋃ i ∈ Finset.Icc 1 N, (T^[i]) ⁻¹' B) ≤ (1 + 2 * ∑ k ∈ Icc 1 N, φ k) / (N * μ.real B)`.
-/
theorem IsSetPhiMixing.one_sub_measureReal_biUnion_Icc_le
    {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) {C₁ C₂ : Set (Set X)} {φ : ℕ → ℝ}
    (hmix : IsSetPhiMixing T μ C₁ C₂ 1 φ)
    {B : Set X} (hBm : MeasurableSet B) (hBC₁ : B ∈ C₁) (hBC₂ : B ∈ C₂)
    {N : ℕ} (hN : 1 ≤ N) (hBpos : 0 < μ.real B) :
    1 - μ.real (⋃ i ∈ Finset.Icc 1 N, (T^[i]) ⁻¹' B) ≤
      (1 + 2 * ∑ k ∈ Finset.Icc 1 N, φ k) / ((N : ℝ) * μ.real B) := by
  let s : Finset ℕ := Finset.Icc 1 N
  let A : ℕ → Set X := fun i ↦ (T^[i]) ⁻¹' B
  have hAm : ∀ i ∈ s, MeasurableSet (A i) := fun i _ ↦ (hT.measurable.iterate i) hBm
  have hsup : s.sup id = N := le_antisymm
    (Finset.sup_le fun _ hi ↦ (Finset.mem_Icc.mp hi).2)
    (Finset.le_sup (f := id) (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩))
  let L : ℝ := 1 + 2 * ∑ k ∈ Finset.Icc 1 N, φ k
  have hL_pos : 0 < L := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 N, φ k :=
      Finset.sum_nonneg fun k _ ↦ hmix.nonneg k
    linarith
  have hcard : s.card = N := by simp [s]
  have hsum_eq : ∑ i ∈ s, μ.real (A i) = (N : ℝ) * μ.real B := by
    have hterm : ∀ i ∈ s, μ.real (A i) = μ.real B := fun i _ ↦ by
      have hpeq : μ (A i) = μ B := (hT.iterate i).measure_preimage hBm.nullMeasurableSet
      simp [measureReal_def, hpeq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
  have hF_sum : ∑ _i ∈ s, μ.real B = (N : ℝ) * μ.real B := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
  let S : ℝ := (N : ℝ) * μ.real B
  have hS_pos : 0 < S := mul_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)) hBpos
  have hcorr := hmix.sum_measureReal_inter_preimage_le hT (E := fun _ ↦ B) (F := fun _ ↦ B)
    (fun _ ↦ hBm) (fun _ ↦ Subset.rfl) (fun _ ↦ hBC₁) (fun _ ↦ hBC₂) s
  rw [hsup, hF_sum, one_mul] at hcorr
  have hce := ProbabilityTheory.sq_sum_measureReal_le_measureReal_biUnion_mul μ s A hAm
  rw [hsum_eq] at hce
  let u : ℝ := μ.real (⋃ i ∈ s, A i)
  have hu_nn : 0 ≤ u := measureReal_nonneg
  have hce' : S ^ 2 ≤ u * (L * S + S ^ 2) :=
    hce.trans (mul_le_mul_of_nonneg_left hcorr hu_nn)
  have hden_pos : 0 < L * S + S ^ 2 := by positivity
  have hu_ge : S ^ 2 / (L * S + S ^ 2) ≤ u := (div_le_iff₀ hden_pos).mpr hce'
  calc 1 - u ≤ 1 - S ^ 2 / (L * S + S ^ 2) := sub_le_sub_left hu_ge 1
    _ = L * S / (L * S + S ^ 2) := by
        rw [one_sub_div hden_pos.ne']
        congr 1; ring
    _ = L / (L + S) := by
        have hLS : L * S + S ^ 2 = (L + S) * S := by ring
        rw [hLS, mul_div_mul_right L (L + S) hS_pos.ne']
    _ ≤ L / S := div_le_div_of_nonneg_left hL_pos.le hS_pos (by linarith)

/-- Quantitative dynamical Borel–Cantelli lower bound for subsets `E n ⊆ F n` (`μ.real (F n) ≤
c * μ.real (E n)`) under `IsSetSigmaMixing`:
`(γ * c ^ 2)⁻¹ ≤ μ.real (limsup (fun n ↦ (T^[n]) ⁻¹' E n) atTop)`. -/
theorem IsSetSigmaMixing.inv_le_measureReal_limsup_preimage_of_subset
    {T : X → X} {μ : Measure X} [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {C₁ C₂ : Set (Set X)} {γ c : ℝ}
    (hmix : IsSetSigmaMixing T μ C₁ C₂ γ) (hc : 0 < c)
    {E F : ℕ → Set X} (hEm : ∀ n, MeasurableSet (E n)) (hEF : ∀ n, E n ⊆ F n)
    (hFC₁ : ∀ n, F n ∈ C₁) (hFC₂ : ∀ n, F n ∈ C₂)
    (hFc : ∀ n, μ.real (F n) ≤ c * μ.real (E n))
    (hdiv : ¬ Summable (fun n ↦ μ.real (E n))) :
    (γ * c ^ 2)⁻¹ ≤ μ.real (limsup (fun n ↦ (T^[n]) ⁻¹' E n) atTop) := by
  obtain ⟨φ, hφ, hφ_sum⟩ := hmix
  have hγ_pos : 0 < γ := hφ.pos
  let A : ℕ → Set X := fun n ↦ (T^[n]) ⁻¹' E n
  have hAm : ∀ n, MeasurableSet (A n) := fun n ↦ (hT.measurable.iterate n) (hEm n)
  have hA_eq : ∀ n, μ.real (A n) = μ.real (E n) := fun n ↦ by
    have hpeq : μ (A n) = μ (E n) :=
      (hT.iterate n).measure_preimage (hEm n).nullMeasurableSet
    simp [measureReal_def, hpeq]
  have h_tendsto : Tendsto (fun N ↦ ∑ i ∈ Finset.range N, μ.real (E i)) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ ↦ measureReal_nonneg).mp hdiv
  -- Step 1: For every `ε > 0`, absorb the linear term into `ε * S ^ 2` on large windows.
  have hforall : ∀ ε : ℝ, 0 < ε → (γ * c ^ 2 + ε)⁻¹ ≤ μ.real (limsup A atTop) := fun ε hε ↦ by
    refine ProbabilityTheory.inv_le_measureReal_limsup_of_frequently_correlation_le hAm
      (by positivity) fun m M ↦ ?_
    let Cφ : ℝ := ∑' k : ℕ, φ k
    have hCφ_nn : 0 ≤ Cφ := tsum_nonneg hφ.nonneg
    let K : ℝ := c * (1 + 2 * Cφ)
    let target : ℝ := max M (K / ε)
    rcases ((h_tendsto.eventually_ge_atTop ((∑ i ∈ Finset.range m, μ.real (E i)) + target)).and
      (eventually_ge_atTop m)).exists with ⟨N, hN_sum, hmN⟩
    have hS_eq : ∑ i ∈ Finset.Ico m N, μ.real (A i) = ∑ i ∈ Finset.Ico m N, μ.real (E i) :=
      Finset.sum_congr rfl fun i _ ↦ hA_eq i
    have hS_ge_target : target ≤ ∑ i ∈ Finset.Ico m N, μ.real (A i) := by
      rw [hS_eq]
      linarith [Finset.sum_range_add_sum_Ico (fun i ↦ μ.real (E i)) hmN]
    refine ⟨N, hmN, (le_max_left _ _).trans hS_ge_target, ?_⟩
    set S : ℝ := ∑ i ∈ Finset.Ico m N, μ.real (A i)
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
    have hK_le : K ≤ ε * S := (div_le_iff₀' hε).mp ((le_max_right _ _).trans hS_ge_target)
    have hKS_le : K * S ≤ S + ε * S ^ 2 := by
      have h1 : K * S ≤ (ε * S) * S := mul_le_mul_of_nonneg_right hK_le hS_nn
      nlinarith
    have hcorr_raw := hφ.sum_measureReal_inter_preimage_le hT hEm hEF hFC₁ hFC₂ (Finset.Ico m N)
    have hpart_le : ∑ k ∈ Finset.Icc 1 ((Finset.Ico m N).sup id), φ k ≤ Cφ :=
      hφ_sum.sum_le_tsum _ (fun k _ ↦ hφ.nonneg k)
    have hF_le : ∑ i ∈ Finset.Ico m N, μ.real (F i) ≤ c * S := by
      rw [hS_eq, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ hFc i
    have hF_nn : 0 ≤ ∑ i ∈ Finset.Ico m N, μ.real (F i) :=
      Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
    calc ∑ i ∈ Finset.Ico m N, ∑ j ∈ Finset.Ico m N, μ.real (A i ∩ A j)
        ≤ (1 + 2 * ∑ k ∈ Finset.Icc 1 ((Finset.Ico m N).sup id), φ k) *
            (∑ i ∈ Finset.Ico m N, μ.real (F i)) + γ * (∑ i ∈ Finset.Ico m N, μ.real (F i)) ^ 2 :=
          hcorr_raw
      _ ≤ (1 + 2 * Cφ) * (c * S) + γ * (c * S) ^ 2 := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul (by linarith) hF_le hF_nn (by positivity)
          · exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hF_le) hγ_pos.le
      _ = K * S + (γ * c ^ 2) * S ^ 2 := by ring
      _ ≤ (S + ε * S ^ 2) + (γ * c ^ 2) * S ^ 2 := add_le_add hKS_le le_rfl
      _ = S + (γ * c ^ 2 + ε) * S ^ 2 := by ring
  -- Step 2: Let `ε → 0⁺` to obtain `(γ * c ^ 2)⁻¹ ≤ μ.real (limsup A atTop)`.
  have htend : Tendsto (fun ε : ℝ ↦ (γ * c ^ 2 + ε)⁻¹) (𝓝[>] 0) (𝓝 (γ * c ^ 2)⁻¹) := by
    have hne : γ * c ^ 2 ≠ 0 := by positivity
    have hcont : ContinuousAt (fun ε : ℝ ↦ (γ * c ^ 2 + ε)⁻¹) 0 :=
      (continuousAt_const.add continuousAt_id).inv₀ (by simpa using hne)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε ↦ hforall ε hε)

/-- Quantitative dynamical Borel–Cantelli lower bound for `E n ∈ C₁ ∩ C₂` under `IsSetSigmaMixing`:
`γ⁻¹ ≤ μ.real (limsup (fun n ↦ (T^[n]) ⁻¹' E n) atTop)`. -/
theorem IsSetSigmaMixing.inv_le_measureReal_limsup_preimage
    {T : X → X} {μ : Measure X} [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {C₁ C₂ : Set (Set X)} {γ : ℝ}
    (hmix : IsSetSigmaMixing T μ C₁ C₂ γ)
    {E : ℕ → Set X} (hEm : ∀ n, MeasurableSet (E n)) (hEC₁ : ∀ n, E n ∈ C₁)
    (hEC₂ : ∀ n, E n ∈ C₂) (hdiv : ¬ Summable (fun n ↦ μ.real (E n))) :
    γ⁻¹ ≤ μ.real (limsup (fun n ↦ (T^[n]) ⁻¹' E n) atTop) := by
  simpa using hmix.inv_le_measureReal_limsup_preimage_of_subset hT zero_lt_one hEm
    (fun _ ↦ Subset.rfl) hEC₁ hEC₂ (fun n ↦ by simp) hdiv

/-- Zero–one dynamical Borel–Cantelli theorem for ergodic $\Sigma$-mixing systems and nested
targets `E (n + 1) ⊆ E n` sandwiched inside `F n ∈ C₁ ∩ C₂` with `μ.real (F n) ≤ c * μ.real (E n)`:
non-summability yields `μ (limsup (fun n ↦ (T^[n]) ⁻¹' E n) atTop) = 1`. -/
theorem IsSetSigmaMixing.measure_limsup_preimage_eq_one_of_subset
    {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) {C₁ C₂ : Set (Set X)} {γ c : ℝ}
    (hmix : IsSetSigmaMixing T μ C₁ C₂ γ) (hc : 0 < c)
    {E F : ℕ → Set X} (hEm : ∀ n, MeasurableSet (E n)) (hE_anti : Antitone E)
    (hEF : ∀ n, E n ⊆ F n) (hFC₁ : ∀ n, F n ∈ C₁) (hFC₂ : ∀ n, F n ∈ C₂)
    (hFc : ∀ n, μ.real (F n) ≤ c * μ.real (E n))
    (hdiv : ¬ Summable (fun n ↦ μ.real (E n))) :
    μ (limsup (fun n ↦ (T^[n]) ⁻¹' E n) atTop) = 1 := by
  obtain ⟨φ, hφ, hφ_sum⟩ := hmix
  have hγ_pos : 0 < γ := hφ.pos
  let A : ℕ → Set X := fun n ↦ (T^[n]) ⁻¹' E n
  let S : Set X := limsup A atTop
  have hinv_pos : 0 < (γ * c ^ 2)⁻¹ := inv_pos.mpr (by positivity)
  have hreal_pos : 0 < μ.real S :=
    hinv_pos.trans_le (IsSetSigmaMixing.inv_le_measureReal_limsup_preimage_of_subset
      hT.toMeasurePreserving (hφ.isSetSigmaMixing hφ_sum) hc hEm hEF hFC₁ hFC₂ hFc hdiv)
  have hS_pos : 0 < μ S := (ENNReal.toReal_pos_iff.mp hreal_pos).1
  have hS_meas : MeasurableSet S := by
    dsimp only [S]
    rw [limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun n ↦
      MeasurableSet.iUnion fun _ ↦ (hT.measurable.iterate n) (hEm n)
  have hsub : S ⊆ T ⁻¹' S := by
    intro x hx
    rw [Set.mem_preimage]
    dsimp only [S] at hx ⊢
    rw [limsup_eq_iInf_iSup_of_nat] at hx ⊢
    simp only [iInf_eq_iInter, iSup_eq_iUnion] at hx ⊢
    rw [mem_iInter] at hx ⊢
    intro N
    obtain ⟨m, hm_ge, hm⟩ := mem_iUnion₂.mp (hx (N + 1))
    have hm1 : 1 ≤ m := le_trans (by omega) hm_ge
    refine mem_iUnion₂.mpr ⟨m - 1, by omega, ?_⟩
    rw [Set.mem_preimage, ← Function.iterate_succ_apply T (m - 1) x, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hm1]
    exact hE_anti (Nat.sub_le m 1) hm
  rcases hT.ae_empty_or_univ_of_ae_le_preimage hS_meas.nullMeasurableSet
      (Eventually.of_forall hsub) with h0 | h1
  · have hzero : μ S = 0 := by simpa using measure_congr h0
    exact False.elim (hS_pos.ne' hzero)
  · calc μ S = μ univ := measure_congr h1
      _ = 1 := measure_univ

/-- Zero–one dynamical Borel–Cantelli theorem for an ergodic $\Sigma$-mixing system and antitone
targets `E n ∈ C₁ ∩ C₂`: divergence of `∑ n, μ.real (E n)` implies
`μ (limsup (fun n ↦ (T^[n]) ⁻¹' E n) atTop) = 1`. -/
theorem IsSetSigmaMixing.measure_limsup_preimage_eq_one
    {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) {C₁ C₂ : Set (Set X)} {γ : ℝ}
    (hmix : IsSetSigmaMixing T μ C₁ C₂ γ)
    {E : ℕ → Set X} (hEm : ∀ n, MeasurableSet (E n)) (hE_anti : Antitone E)
    (hEC₁ : ∀ n, E n ∈ C₁) (hEC₂ : ∀ n, E n ∈ C₂)
    (hdiv : ¬ Summable (fun n ↦ μ.real (E n))) :
    μ (limsup (fun n ↦ (T^[n]) ⁻¹' E n) atTop) = 1 :=
  hmix.measure_limsup_preimage_eq_one_of_subset hT zero_lt_one hEm hE_anti
    (fun _ ↦ Subset.rfl) hEC₁ hEC₂ (fun _ ↦ by simp) hdiv

/-- Convergence half of the dynamical Borel–Cantelli lemma: if `T` preserves a finite measure `μ`
and `Summable (fun n ↦ μ.real (E n))`, then `μ (limsup (fun n ↦ (T^[n]) ⁻¹' E n) atTop) = 0`. -/
theorem measure_limsup_preimage_eq_zero_of_summable
    {T : X → X} {μ : Measure X} [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {E : ℕ → Set X} (hEm : ∀ n, MeasurableSet (E n))
    (hsum : Summable (fun n ↦ μ.real (E n))) :
    μ (limsup (fun n ↦ (T^[n]) ⁻¹' E n) atTop) = 0 := by
  refine ProbabilityTheory.measure_limsup_eq_zero_of_summable_measureReal ?_
  have heq : (fun n ↦ μ.real ((T^[n]) ⁻¹' E n)) = fun n ↦ μ.real (E n) := funext fun n ↦ by
    have hpeq : μ ((T^[n]) ⁻¹' E n) = μ (E n) :=
      (hT.iterate n).measure_preimage (hEm n).nullMeasurableSet
    simp [measureReal_def, hpeq]
  rwa [heq]

end DynamicalBorelCantelli

/-! ### Positive and Negative Examples on Bernoulli Spaces -/

section Witnesses

private noncomputable abbrev fairBoolMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

private lemma fairBoolMeasure_real_true :
    fairBoolMeasure.real ({true} : Set Bool) = 1 / 2 :=
  ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem ⟨1 / 2, by norm_num⟩
    (measurableSet_singleton true) (Set.mem_singleton true) (by decide)

private lemma fairBoolMeasure_true :
    fairBoolMeasure ({true} : Set Bool) = ENNReal.ofReal (1 / 2) := by
  rw [← ofReal_measureReal (measure_ne_top fairBoolMeasure _), fairBoolMeasure_real_true]

private lemma fairBoolMeasure_false :
    fairBoolMeasure ({false} : Set Bool) = ENNReal.ofReal (1 / 2) := by
  have hcompl : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext x; cases x <;> simp
  rw [hcompl, prob_compl_eq_one_sub (measurableSet_singleton true), fairBoolMeasure_true,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]
  norm_num

private def natBoolShift (f : ℕ → Bool) (n : ℕ) : Bool := f (n + 1)

private lemma natBoolShift_iterate (n : ℕ) (f : ℕ → Bool) (k : ℕ) :
    (natBoolShift^[n]) f k = f (k + n) := by
  induction n generalizing f k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc natBoolShift ((natBoolShift^[n]) f) k
        = (natBoolShift^[n]) f (k + 1) := rfl
      _ = f (k + 1 + n) := ih f (k + 1)
      _ = f (k + (n + 1)) := by rw [add_assoc, add_comm 1 n]

private lemma measurable_natBoolShift : Measurable natBoolShift :=
  measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + 1)

/-- The unilateral shift `(fun f n ↦ f (n + 1))` on `ℕ → Bool` preserves the fair product
Bernoulli probability measure. -/
theorem measurePreserving_shift_nat_bool :
    MeasurePreserving (fun (f : ℕ → Bool) (n : ℕ) ↦ f (n + 1))
      (Measure.infinitePi fun _ : ℕ ↦
        ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
      (Measure.infinitePi fun _ : ℕ ↦
        ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩) := by
  change MeasurePreserving natBoolShift (Measure.infinitePi fun _ : ℕ ↦ fairBoolMeasure)
    (Measure.infinitePi fun _ : ℕ ↦ fairBoolMeasure)
  refine ⟨measurable_natBoolShift, ?_⟩
  refine Measure.eq_infinitePi (fun _ ↦ fairBoolMeasure) fun s t ht ↦ ?_
  rw [Measure.map_apply measurable_natBoolShift (.pi s.countable_toSet fun i _ ↦ ht i)]
  have hpre : natBoolShift ⁻¹' (Set.pi (↑s) t) =
      Set.pi (↑(s.image (· + 1))) (fun j ↦ t (j - 1)) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro hf j ⟨i, hi, rfl⟩
      simpa [natBoolShift] using hf i hi
    · intro hf i hi
      exact hf (i + 1) ⟨i, hi, rfl⟩
  rw [hpre, Measure.infinitePi_pi (fun _ ↦ fairBoolMeasure) (fun j _ ↦ ht (j - 1)),
    Finset.prod_image (fun a _ b _ hab ↦ Nat.succ.inj hab)]
  rfl

/-- The unilateral shift on `ℕ → Bool` equipped with the fair product Bernoulli probability
measure is super-polynomially mixing (with `γ = 1`) on the family of nonempty (hence measurable
and positive-measure) time-zero coordinate cylinders. -/
theorem isSetSuperPolyMixing_shift_nat_bool :
    IsSetSuperPolyMixing (fun (f : ℕ → Bool) (n : ℕ) ↦ f (n + 1))
      (Measure.infinitePi fun _ : ℕ ↦
        ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
      {A : Set (ℕ → Bool) | ∃ S : Set Bool, S.Nonempty ∧ A = (fun f : ℕ → Bool ↦ f 0) ⁻¹' S}
      {A : Set (ℕ → Bool) | ∃ S : Set Bool, S.Nonempty ∧ A = (fun f : ℕ → Bool ↦ f 0) ⁻¹' S}
      1 ∧
    ∀ A ∈ ({A : Set (ℕ → Bool) |
        ∃ S : Set Bool, S.Nonempty ∧ A = (fun f : ℕ → Bool ↦ f 0) ⁻¹' S} :
        Set (Set (ℕ → Bool))),
      MeasurableSet A ∧
        0 < Measure.infinitePi (fun _ : ℕ ↦
          ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩) A := by
  let φ : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0
  refine ⟨⟨φ, ⟨fun m n hmn ↦ ?_, ?_, fun n ↦ ?_, le_rfl, fun A B hA hB n ↦ ?_⟩, fun _ ↦ ?_⟩, ?_⟩
  · dsimp [φ]
    by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn]
    omega
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : n ≠ 0 := by omega
    simp [φ, hne]
  · dsimp [φ]; split_ifs <;> norm_num
  · rcases hA with ⟨S₁, _, rfl⟩
    rcases hB with ⟨S₂, _, rfl⟩
    by_cases hn0 : n = 0
    · subst hn0
      simp only [Function.iterate_zero, Set.preimage_id_eq, φ, ↓reduceIte, ENNReal.ofReal_one,
        one_mul]
      exact (measure_mono Set.inter_subset_right).trans le_add_self
    · have hA_eq : (fun f : ℕ → Bool ↦ f 0) ⁻¹' S₁ =
          Set.pi (↑({0} : Finset ℕ)) (fun _ ↦ S₁) := by
        ext f; simp
      have hB_eq : (fun f : ℕ → Bool ↦ f 0) ⁻¹' S₂ =
          Set.pi (↑({0} : Finset ℕ)) (fun _ ↦ S₂) := by
        ext f; simp
      have hAB_eq : ((fun f : ℕ → Bool ↦ f 0) ⁻¹' S₁) ∩
          ((fun (f : ℕ → Bool) (k : ℕ) ↦ f (k + 1))^[n]) ⁻¹'
            ((fun f : ℕ → Bool ↦ f 0) ⁻¹' S₂) =
          Set.pi (↑({0, n} : Finset ℕ)) (fun i ↦ if i = 0 then S₁ else S₂) := by
        change ((fun f : ℕ → Bool ↦ f 0) ⁻¹' S₁) ∩
            (natBoolShift^[n]) ⁻¹' ((fun f : ℕ → Bool ↦ f 0) ⁻¹' S₂) = _
        ext f
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Finset.mem_coe,
          Finset.mem_insert, Finset.mem_singleton]
        rw [natBoolShift_iterate]
        constructor
        · rintro ⟨hf0, hfn⟩ i (rfl | rfl)
          · simp [hf0]
          · simp only [zero_add] at hfn
            simp [hn0, hfn]
        · intro hf
          exact ⟨by simpa using hf 0 (by simp), by simpa [hn0] using hf n (by simp)⟩
      rw [hAB_eq, hA_eq, hB_eq]
      change Measure.infinitePi (fun _ : ℕ ↦ fairBoolMeasure)
          (Set.pi (↑({0, n} : Finset ℕ)) (fun i ↦ if i = 0 then S₁ else S₂)) ≤
        ENNReal.ofReal 1 *
          Measure.infinitePi (fun _ : ℕ ↦ fairBoolMeasure)
            (Set.pi (↑({0} : Finset ℕ)) (fun _ ↦ S₁)) *
          Measure.infinitePi (fun _ : ℕ ↦ fairBoolMeasure)
            (Set.pi (↑({0} : Finset ℕ)) (fun _ ↦ S₂)) +
        ENNReal.ofReal (φ n) *
          Measure.infinitePi (fun _ : ℕ ↦ fairBoolMeasure)
            (Set.pi (↑({0} : Finset ℕ)) (fun _ ↦ S₂))
      rw [Measure.infinitePi_pi (fun _ ↦ fairBoolMeasure)
          (fun i _ ↦ by split_ifs <;> exact MeasurableSet.of_discrete),
        Measure.infinitePi_pi (fun _ ↦ fairBoolMeasure) (fun _ _ ↦ MeasurableSet.of_discrete),
        Measure.infinitePi_pi (fun _ ↦ fairBoolMeasure) (fun _ _ ↦ MeasurableSet.of_discrete),
        Finset.prod_pair (Ne.symm hn0), Finset.prod_singleton, Finset.prod_singleton]
      simp only [↓reduceIte, hn0, ENNReal.ofReal_one, one_mul, φ, ENNReal.ofReal_zero, zero_mul,
        add_zero]
      rfl
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : n ≠ 0 := by omega
    simp [φ, hne]
  · rintro A ⟨S, ⟨b, hb⟩, rfl⟩
    refine ⟨MeasurableSet.of_discrete.preimage (measurable_pi_apply 0), ?_⟩
    have hA_eq : (fun f : ℕ → Bool ↦ f 0) ⁻¹' S =
        Set.pi (↑({0} : Finset ℕ)) (fun _ ↦ S) := by
      ext f; simp
    rw [hA_eq]
    change 0 < Measure.infinitePi (fun _ : ℕ ↦ fairBoolMeasure)
        (Set.pi (↑({0} : Finset ℕ)) (fun _ ↦ S))
    rw [Measure.infinitePi_pi (fun _ ↦ fairBoolMeasure) (fun _ _ ↦ MeasurableSet.of_discrete),
      Finset.prod_singleton]
    have hsub : fairBoolMeasure {b} ≤ fairBoolMeasure S :=
      measure_mono (Set.singleton_subset_iff.mpr hb)
    have hpos_b : 0 < fairBoolMeasure {b} := by
      cases b <;> [rw [fairBoolMeasure_false]; rw [fairBoolMeasure_true]] <;> positivity
    exact hpos_b.trans_le hsub

/-- The identity map on `Bool` with the fair Bernoulli probability measure is measure-preserving
yet fails `IsSetPhiMixing` on `{{true}}` with `γ = 1` for every rate `φ : ℕ → ℝ`. -/
theorem not_isSetPhiMixing_id_bool :
    MeasurePreserving (id : Bool → Bool)
      (ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
      (ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩) ∧
    ∀ φ : ℕ → ℝ, ¬ IsSetPhiMixing (id : Bool → Bool)
      (ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
      {({true} : Set Bool)} {({true} : Set Bool)} 1 φ := by
  refine ⟨MeasurePreserving.id fairBoolMeasure, fun φ hmix ↦ ?_⟩
  have hstep : ∀ n : ℕ, (1 / 2 : ℝ) ≤ φ n := fun n ↦ by
    have hbd := hmix.measureReal_inter_preimage_le (Set.mem_singleton ({true} : Set Bool))
      (Set.mem_singleton ({true} : Set Bool)) n
    simp only [Function.iterate_id, id_eq, Set.preimage_id_eq, Set.inter_self,
      fairBoolMeasure_real_true, one_mul] at hbd
    linarith
  obtain ⟨n, hn⟩ :=
    (hmix.tendsto_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  linarith [hstep n]

/-- Positive non-vacuity corollary under standard Lean axioms: there exist a nontrivial
probability space, a measure-preserving map, and a family of measurable sets containing an event of
strictly positive measure strictly less than `1` that is super-polynomially mixing (`γ = 1`). -/
theorem exists_isSetSuperPolyMixing_shift_nat_bool :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : Nontrivial X) (T : X → X) (μ : Measure X)
      (_ : IsProbabilityMeasure μ) (C : Set (Set X)),
      (∃ A ∈ C, 0 < μ A ∧ μ A < 1) ∧
      MeasurePreserving T μ μ ∧
      IsSetSuperPolyMixing T μ C C 1 ∧
      (∀ A ∈ C, MeasurableSet A ∧ 0 < μ A) := by
  let μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ fairBoolMeasure
  let C : Set (Set (ℕ → Bool)) :=
    {A : Set (ℕ → Bool) | ∃ S : Set Bool, S.Nonempty ∧ A = (fun f : ℕ → Bool ↦ f 0) ⁻¹' S}
  let A₀ : Set (ℕ → Bool) := (fun f : ℕ → Bool ↦ f 0) ⁻¹' ({true} : Set Bool)
  have hA₀_mem : A₀ ∈ C := ⟨{true}, Set.singleton_nonempty true, rfl⟩
  have hA₀_eq : A₀ = Set.pi (↑({0} : Finset ℕ)) (fun _ ↦ ({true} : Set Bool)) := by
    ext f; simp [A₀]
  have hA₀_val : μ A₀ = ENNReal.ofReal (1 / 2) := by
    rw [hA₀_eq]
    dsimp only [μ]
    rw [Measure.infinitePi_pi (fun _ ↦ fairBoolMeasure) (fun _ _ ↦ MeasurableSet.of_discrete),
      Finset.prod_singleton, fairBoolMeasure_true]
  refine ⟨ℕ → Bool, inferInstance, inferInstance, fun f n ↦ f (n + 1), μ, inferInstance, C,
    ⟨A₀, hA₀_mem, ?_, ?_⟩, measurePreserving_shift_nat_bool,
    isSetSuperPolyMixing_shift_nat_bool.1, isSetSuperPolyMixing_shift_nat_bool.2⟩
  · rw [hA₀_val]; positivity
  · rw [hA₀_val, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)

/-- Negative existential corollary under standard Lean axioms: there exist a nontrivial
probability space, a measure-preserving map, and a nonempty family of measurable sets failing
`IsSetPhiMixing` with `γ = 1` for every rate `φ : ℕ → ℝ`. -/
theorem exists_not_isSetPhiMixing_id_bool :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : Nontrivial X) (T : X → X) (μ : Measure X)
      (_ : IsProbabilityMeasure μ) (C : Set (Set X)),
      C.Nonempty ∧
      MeasurePreserving T μ μ ∧
      ∀ φ : ℕ → ℝ, ¬ IsSetPhiMixing T μ C C 1 φ :=
  ⟨Bool, inferInstance, inferInstance, id, fairBoolMeasure, inferInstance, {({true} : Set Bool)},
    Set.singleton_nonempty _, not_isSetPhiMixing_id_bool.1, not_isSetPhiMixing_id_bool.2⟩

end Witnesses

end PaperLib.MeasureTheory
