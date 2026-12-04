/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Ergodic.ActionInvariants
public import Mathlib.Probability.Kernel.Condexp

import TauCeti.MeasureTheory.Group.ErgodicExtreme
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Coding
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext
import TauCeti.Probability.Kernel.Invariant

/-!
# Ergodic Decomposition and Choquet Mixing Uniqueness for Countable Group Actions

This file proves the ergodic decomposition theorem, Giry measurability of $G$-ergodic laws, and
Choquet mixing uniqueness for countable measurable group actions on standard Borel spaces:

1. **Ergodic component kernel and mixing measure**: on a standard Borel space
   $(\Omega, \mathcal{B})$, regular conditional probability given
   `MeasurableSpace.smulInvariants G Ω` (resp. `vaddInvariants G`) defines the Markov kernel
   `ProbabilityTheory.ergodicSMulComponentKernel` (resp. `ergodicVAddComponentKernel`), bundled
   probability measure `ergodicSMulComponentProbMeasure`, and Giry mixing law
   `ergodicSMulMixingMeasure` on `ProbabilityMeasure Ω`. Fibers are strictly $G$-orbit invariant,
   disintegrate $\mu$, represent conditional expectations, and are $\mu$-almost everywhere
   $G$-invariant and $G$-ergodic.
2. **Giry measurability and Choquet uniqueness**: Giry measurability of the set of $G$-ergodic
   probability measures (`measurableSet_ergodicSMul_probabilityMeasure_of_countable`,
   `measurableSet_ergodicVAdd_probabilityMeasure`), Choquet uniqueness among all mixing measures
   with barycenter $\mu$ supported a.e. on $G$-ergodic laws
   (`eq_ergodicSMulMixingMeasure_of_bind_eq_of_ae_ergodicSMul`,
   `eq_ergodicVAddMixingMeasure_of_bind_eq_of_ae_ergodicVAdd`), and the Dirac characterization of
   ergodicity (`ergodicSMul_iff_ergodicSMulMixingMeasure_eq_dirac`).
3. **Concrete `ZMod 2` example**: on `ZMod 2` with its uniform probability measure,
   comparing the full regular action (ergodic, Dirac mixing measure) against the trivial subgroup
   `(⊥ : AddSubgroup (ZMod 2))` (non-ergodic, symmetric two-point mixing measure).

## Main declarations

* `ProbabilityTheory.ergodicSMulComponentKernel`,
  `ProbabilityTheory.ergodicSMulComponentProbMeasure`,
  `ProbabilityTheory.ergodicSMulMixingMeasure` (and `ergodicVAdd*` counterparts).
* `ProbabilityTheory.ae_smulInvariantMeasure_ergodicSMulComponentKernel`,
  `ProbabilityTheory.ae_ergodicSMul_ergodicSMulComponentKernel` (and `VAdd` counterparts).
* `ProbabilityTheory.measurableSet_ergodicSMul_probabilityMeasure_of_countable`,
  `ProbabilityTheory.smulInvariantMeasure_of_bind_eq_of_ae_ergodicSMul`,
  `ProbabilityTheory.eq_ergodicSMulMixingMeasure_of_bind_eq_of_ae_ergodicSMul`,
  `ProbabilityTheory.ergodicSMul_iff_ergodicSMulMixingMeasure_eq_dirac` (and `VAdd`
  counterparts).
* `ProbabilityTheory.exists_nontrivial_ergodicVAddMixingMeasure_dirac_and_not_dirac`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Pointwise Topology InnerProductSpace

namespace ProbabilityTheory

section GroupKernelDefinitions

variable (G : Type*) {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  (μ : Measure Ω) [IsFiniteMeasure μ]

/-- **Ergodic component kernel for a scalar group action.** Conditional probability kernel of a
finite measure $\mu$ given `MeasurableSpace.smulInvariants G Ω`, viewed as a Markov kernel on
$(\Omega, \mathcal{B})$. -/
def ergodicSMulComponentKernel [SMul G Ω] : Kernel Ω Ω :=
  (condExpKernel μ (MeasurableSpace.smulInvariants G Ω)).comap id
    (measurable_id'' (MeasurableSpace.smulInvariants_le G Ω))

/-- Definitional expansion of `ProbabilityTheory.ergodicSMulComponentKernel`. -/
theorem ergodicSMulComponentKernel_def [SMul G Ω] :
    ergodicSMulComponentKernel G μ =
      (condExpKernel μ (MeasurableSpace.smulInvariants G Ω)).comap id
        (measurable_id'' (MeasurableSpace.smulInvariants_le G Ω)) := rfl

/-- Fiberwise evaluation formula for `ergodicSMulComponentKernel`. -/
@[simp, grind =]
theorem ergodicSMulComponentKernel_apply [SMul G Ω] (ω : Ω) :
    ergodicSMulComponentKernel G μ ω =
      condExpKernel μ (MeasurableSpace.smulInvariants G Ω) ω := rfl

/-- `ergodicSMulComponentKernel` is a Markov kernel. -/
instance isMarkovKernel_ergodicSMulComponentKernel [SMul G Ω] :
    IsMarkovKernel (ergodicSMulComponentKernel G μ) :=
  ergodicSMulComponentKernel_def G μ ▸ inferInstance

/-- Measurability of `ergodicSMulComponentKernel` with respect to `smulInvariants G Ω`. -/
theorem measurable_ergodicSMulComponentKernel_smulInvariants [SMul G Ω] :
    Measurable[MeasurableSpace.smulInvariants G Ω] (ergodicSMulComponentKernel G μ) :=
  (condExpKernel μ (MeasurableSpace.smulInvariants G Ω)).measurable

/-- **Ergodic component probability measure for a scalar action.** Bundles
`ergodicSMulComponentKernel G μ ω` as a `MeasureTheory.ProbabilityMeasure Ω`. -/
def ergodicSMulComponentProbMeasure [SMul G Ω] (ω : Ω) : ProbabilityMeasure Ω :=
  ⟨ergodicSMulComponentKernel G μ ω, IsMarkovKernel.isProbabilityMeasure ω⟩

/-- Definitional expansion of `ergodicSMulComponentProbMeasure`. -/
theorem ergodicSMulComponentProbMeasure_def [SMul G Ω] (ω : Ω) :
    ergodicSMulComponentProbMeasure G μ ω =
      ⟨ergodicSMulComponentKernel G μ ω, IsMarkovKernel.isProbabilityMeasure ω⟩ := rfl

/-- Underlying measure of `ergodicSMulComponentProbMeasure`. -/
@[simp, grind =]
theorem coe_ergodicSMulComponentProbMeasure [SMul G Ω] (ω : Ω) :
    (ergodicSMulComponentProbMeasure G μ ω : Measure Ω) = ergodicSMulComponentKernel G μ ω := rfl

/-- Measurability of `ergodicSMulComponentProbMeasure` with respect to `smulInvariants G Ω`. -/
theorem measurable_ergodicSMulComponentProbMeasure_smulInvariants [SMul G Ω] :
    Measurable[MeasurableSpace.smulInvariants G Ω] (ergodicSMulComponentProbMeasure G μ) :=
  (measurable_ergodicSMulComponentKernel_smulInvariants G μ).subtype_mk

/-- Measurability of `ergodicSMulComponentProbMeasure` with respect to the ambient
$\sigma$-algebra. -/
theorem measurable_ergodicSMulComponentProbMeasure [SMul G Ω] :
    Measurable (ergodicSMulComponentProbMeasure G μ) :=
  (measurable_ergodicSMulComponentProbMeasure_smulInvariants G μ).mono
    (MeasurableSpace.smulInvariants_le G Ω) le_rfl

/-- **Ergodic mixing measure for a scalar group action.** Pushforward of $\mu$ along
`ergodicSMulComponentProbMeasure G μ` onto `ProbabilityMeasure Ω`. -/
def ergodicSMulMixingMeasure [SMul G Ω] : Measure (ProbabilityMeasure Ω) :=
  μ.map (ergodicSMulComponentProbMeasure G μ)

/-- Definitional expansion of `ergodicSMulMixingMeasure`. -/
theorem ergodicSMulMixingMeasure_def [SMul G Ω] :
    ergodicSMulMixingMeasure G μ = μ.map (ergodicSMulComponentProbMeasure G μ) := rfl

/-- `ergodicSMulMixingMeasure` is finite whenever $\mu$ is finite. -/
instance isFiniteMeasure_ergodicSMulMixingMeasure [SMul G Ω] :
    IsFiniteMeasure (ergodicSMulMixingMeasure G μ) :=
  ergodicSMulMixingMeasure_def G μ ▸ Measure.isFiniteMeasure_map _ _

/-- **Ergodic component kernel for an additive group action.** -/
def ergodicVAddComponentKernel [VAdd G Ω] : Kernel Ω Ω :=
  (condExpKernel μ (MeasurableSpace.vaddInvariants G)).comap id
    (measurable_id'' (MeasurableSpace.vaddInvariants_le G))

/-- Definitional expansion of `ergodicVAddComponentKernel`. -/
theorem ergodicVAddComponentKernel_def [VAdd G Ω] :
    ergodicVAddComponentKernel G μ =
      (condExpKernel μ (MeasurableSpace.vaddInvariants G)).comap id
        (measurable_id'' (MeasurableSpace.vaddInvariants_le G)) := rfl

/-- Fiberwise evaluation formula for `ergodicVAddComponentKernel`. -/
@[simp, grind =]
theorem ergodicVAddComponentKernel_apply [VAdd G Ω] (ω : Ω) :
    ergodicVAddComponentKernel G μ ω =
      condExpKernel μ (MeasurableSpace.vaddInvariants G) ω := rfl

/-- `ergodicVAddComponentKernel` equals `ergodicSMulComponentKernel (Multiplicative G) μ`. -/
theorem ergodicVAddComponentKernel_eq_smul [VAdd G Ω] :
    ergodicVAddComponentKernel G μ = ergodicSMulComponentKernel (Multiplicative G) μ := by
  let mΩ : MeasurableSpace Ω := ‹MeasurableSpace Ω›
  have aux : ∀ (m₁ m₂ : MeasurableSpace Ω) (h₁ : @LE.le (MeasurableSpace Ω) _ m₁ mΩ)
      (h₂ : @LE.le (MeasurableSpace Ω) _ m₂ mΩ), m₁ = m₂ →
      Kernel.comap (mα := m₁) (mβ := mΩ) (mγ := mΩ) (condExpKernel (mΩ := mΩ) μ m₁) id
          (measurable_id'' (m := m₁) (mα := mΩ) h₁) =
        Kernel.comap (mα := m₂) (mβ := mΩ) (mγ := mΩ) (condExpKernel (mΩ := mΩ) μ m₂) id
          (measurable_id'' (m := m₂) (mα := mΩ) h₂) := by
    rintro m _ h₁ h₂ rfl; rfl
  exact aux _ _ (MeasurableSpace.vaddInvariants_le G)
    (MeasurableSpace.smulInvariants_le (Multiplicative G) Ω)
    (MeasurableSpace.vaddInvariants_eq_smulInvariants_multiplicative G)

/-- `ergodicVAddComponentKernel` is a Markov kernel. -/
instance isMarkovKernel_ergodicVAddComponentKernel [VAdd G Ω] :
    IsMarkovKernel (ergodicVAddComponentKernel G μ) :=
  ergodicVAddComponentKernel_def G μ ▸ inferInstance

/-- Measurability of `ergodicVAddComponentKernel` with respect to `vaddInvariants G`. -/
theorem measurable_ergodicVAddComponentKernel_vaddInvariants [VAdd G Ω] :
    Measurable[MeasurableSpace.vaddInvariants G] (ergodicVAddComponentKernel G μ) :=
  (condExpKernel μ (MeasurableSpace.vaddInvariants G)).measurable

/-- **Ergodic component probability measure for an additive action.** -/
def ergodicVAddComponentProbMeasure [VAdd G Ω] (ω : Ω) : ProbabilityMeasure Ω :=
  ⟨ergodicVAddComponentKernel G μ ω, IsMarkovKernel.isProbabilityMeasure ω⟩

/-- Definitional expansion of `ergodicVAddComponentProbMeasure`. -/
theorem ergodicVAddComponentProbMeasure_def [VAdd G Ω] (ω : Ω) :
    ergodicVAddComponentProbMeasure G μ ω =
      ⟨ergodicVAddComponentKernel G μ ω, IsMarkovKernel.isProbabilityMeasure ω⟩ := rfl

/-- Underlying measure of `ergodicVAddComponentProbMeasure`. -/
@[simp, grind =]
theorem coe_ergodicVAddComponentProbMeasure [VAdd G Ω] (ω : Ω) :
    (ergodicVAddComponentProbMeasure G μ ω : Measure Ω) = ergodicVAddComponentKernel G μ ω := rfl

/-- `ergodicVAddComponentProbMeasure` equals
`ergodicSMulComponentProbMeasure (Multiplicative G) μ`. -/
theorem ergodicVAddComponentProbMeasure_eq_smul [VAdd G Ω] (ω : Ω) :
    ergodicVAddComponentProbMeasure G μ ω =
      ergodicSMulComponentProbMeasure (Multiplicative G) μ ω := by
  apply ProbabilityMeasure.toMeasure_injective; simp [ergodicVAddComponentKernel_eq_smul]

/-- Measurability of `ergodicVAddComponentProbMeasure` with respect to `vaddInvariants G`. -/
theorem measurable_ergodicVAddComponentProbMeasure_vaddInvariants [VAdd G Ω] :
    Measurable[MeasurableSpace.vaddInvariants G] (ergodicVAddComponentProbMeasure G μ) := by
  rw [MeasurableSpace.vaddInvariants_eq_smulInvariants_multiplicative]
  simpa only [show ergodicVAddComponentProbMeasure G μ =
      ergodicSMulComponentProbMeasure (Multiplicative G) μ from
        funext (ergodicVAddComponentProbMeasure_eq_smul G μ)] using
    measurable_ergodicSMulComponentProbMeasure_smulInvariants (Multiplicative G) μ

/-- Measurability of `ergodicVAddComponentProbMeasure` with respect to the ambient
$\sigma$-algebra. -/
theorem measurable_ergodicVAddComponentProbMeasure [VAdd G Ω] :
    Measurable (ergodicVAddComponentProbMeasure G μ) :=
  (measurable_ergodicVAddComponentProbMeasure_vaddInvariants G μ).mono
    (MeasurableSpace.vaddInvariants_le G) le_rfl

/-- **Ergodic mixing measure for an additive group action.** -/
def ergodicVAddMixingMeasure [VAdd G Ω] : Measure (ProbabilityMeasure Ω) :=
  μ.map (ergodicVAddComponentProbMeasure G μ)

/-- Definitional expansion of `ergodicVAddMixingMeasure`. -/
theorem ergodicVAddMixingMeasure_def [VAdd G Ω] :
    ergodicVAddMixingMeasure G μ = μ.map (ergodicVAddComponentProbMeasure G μ) := rfl

/-- `ergodicVAddMixingMeasure` equals `ergodicSMulMixingMeasure (Multiplicative G) μ`. -/
theorem ergodicVAddMixingMeasure_eq_smul [VAdd G Ω] :
    ergodicVAddMixingMeasure G μ = ergodicSMulMixingMeasure (Multiplicative G) μ := by
  rw [ergodicVAddMixingMeasure_def, ergodicSMulMixingMeasure_def]
  exact congrArg μ.map (funext (ergodicVAddComponentProbMeasure_eq_smul G μ))

/-- `ergodicVAddMixingMeasure` is finite whenever $\mu$ is finite. -/
instance isFiniteMeasure_ergodicVAddMixingMeasure [VAdd G Ω] :
    IsFiniteMeasure (ergodicVAddMixingMeasure G μ) :=
  ergodicVAddMixingMeasure_eq_smul G μ ▸ inferInstance

end GroupKernelDefinitions

section GroupKernelProbability

variable (G : Type*) {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- `ergodicSMulMixingMeasure` is a probability measure whenever $\mu$ is a probability
measure. -/
instance isProbabilityMeasure_ergodicSMulMixingMeasure [SMul G Ω] :
    IsProbabilityMeasure (ergodicSMulMixingMeasure G μ) :=
  ⟨by
    rw [ergodicSMulMixingMeasure_def,
      Measure.map_apply (measurable_ergodicSMulComponentProbMeasure G μ) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- `ergodicVAddMixingMeasure` is a probability measure whenever $\mu$ is a probability
measure. -/
instance isProbabilityMeasure_ergodicVAddMixingMeasure [VAdd G Ω] :
    IsProbabilityMeasure (ergodicVAddMixingMeasure G μ) :=
  ergodicVAddMixingMeasure_eq_smul G μ ▸ inferInstance

end GroupKernelProbability

section OrbitInvarianceAndDisintegration

variable {G Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] (μ : Measure Ω)
  [IsFiniteMeasure μ]

/-- **Pointwise $G$-orbit invariance of ergodic component fibers.** For every `g : G` and
`ω : Ω`, `ergodicSMulComponentProbMeasure G μ (g • ω) = ergodicSMulComponentProbMeasure G μ ω`. -/
theorem ergodicSMulComponentProbMeasure_smul_apply [SMul G Ω] (g : G) (ω : Ω) :
    ergodicSMulComponentProbMeasure G μ (g • ω) = ergodicSMulComponentProbMeasure G μ ω := by
  have hΨ : Measurable[MeasurableSpace.smulInvariants G Ω]
      (TauCeti.MeasureTheory.probabilityMeasureCode ∘
        ergodicSMulComponentProbMeasure G μ) :=
    TauCeti.MeasureTheory.measurable_probabilityMeasureCode.comp
      (measurable_ergodicSMulComponentProbMeasure_smulInvariants G μ)
  have hcode :
      TauCeti.MeasureTheory.probabilityMeasureCode (ergodicSMulComponentProbMeasure G μ (g • ω)) =
        TauCeti.MeasureTheory.probabilityMeasureCode (ergodicSMulComponentProbMeasure G μ ω) :=
    funext fun s ↦ by
      have hcoord : Measurable[MeasurableSpace.smulInvariants G Ω]
          (fun x ↦ TauCeti.MeasureTheory.probabilityMeasureCode
            (ergodicSMulComponentProbMeasure G μ x) s) :=
        (measurable_pi_apply s).comp hΨ
      exact MeasurableSpace.smul_eq_of_measurable_smulInvariants hcoord g ω
  exact TauCeti.MeasureTheory.probabilityMeasureCode_injective hcode

/-- **Pointwise $G$-orbit invariance of `ergodicSMulComponentKernel`.** -/
theorem ergodicSMulComponentKernel_smul_apply [SMul G Ω] (g : G) (ω : Ω) :
    ergodicSMulComponentKernel G μ (g • ω) = ergodicSMulComponentKernel G μ ω :=
  congrArg ProbabilityMeasure.toMeasure (ergodicSMulComponentProbMeasure_smul_apply μ g ω)

/-- **Disintegration of $\mu$ into ergodic component fibers.** -/
theorem ergodicSMulComponentKernel_comp_self [SMul G Ω] :
    ergodicSMulComponentKernel G μ ∘ₘ μ = μ := by
  have hm := MeasurableSpace.smulInvariants_le G Ω
  ext s hs; rw [Measure.bind_apply hs (ergodicSMulComponentKernel G μ).aemeasurable]
  change ∫⁻ ω, condExpKernel μ (MeasurableSpace.smulInvariants G Ω) ω s ∂μ = μ s
  rw [← lintegral_trim hm (measurable_condExpKernel hs),
    ← Measure.bind_apply hs (condExpKernel μ (MeasurableSpace.smulInvariants G Ω)).aemeasurable,
    condExpKernel_comp_trim hm]

/-- **Setwise barycenter identity.** -/
theorem lintegral_ergodicSMulComponentKernel_apply [SMul G Ω] {B : Set Ω} (hB : MeasurableSet B) :
    ∫⁻ ω, ergodicSMulComponentKernel G μ ω B ∂μ = μ B := by
  rw [← Measure.bind_apply hB (ergodicSMulComponentKernel G μ).aemeasurable,
    ergodicSMulComponentKernel_comp_self μ]

/-- **Barycenter reconstruction (`Measure.bind` form).** -/
theorem ergodicSMulMixingMeasure_bind [SMul G Ω] :
    (ergodicSMulMixingMeasure G μ).bind
      (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω)) = μ := by
  have hcoe : Measurable (ProbabilityMeasure.toMeasure : ProbabilityMeasure Ω → Measure Ω) :=
    measurable_subtype_coe
  ext B hB
  rw [ergodicSMulMixingMeasure_def, Measure.bind_apply hB hcoe.aemeasurable,
    lintegral_map (TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply hB)
      (measurable_ergodicSMulComponentProbMeasure G μ)]
  exact lintegral_ergodicSMulComponentKernel_apply μ hB

/-- **Conditional expectation representation.** -/
theorem condExp_smulInvariants_ae_eq_integral_ergodicSMulComponentKernel [SMul G Ω]
    {f : Ω → ℝ} (hf : Integrable f μ) :
    μ[f | MeasurableSpace.smulInvariants G Ω] =ᵐ[μ]
      fun ω ↦ ∫ y, f y ∂(ergodicSMulComponentKernel G μ ω) :=
  condExp_ae_eq_integral_condExpKernel (MeasurableSpace.smulInvariants_le G Ω) hf

/-- **Pointwise $G$-orbit invariance of additive ergodic component fibers.** -/
theorem ergodicVAddComponentProbMeasure_vadd_apply [VAdd G Ω] (g : G) (ω : Ω) :
    ergodicVAddComponentProbMeasure G μ (g +ᵥ ω) = ergodicVAddComponentProbMeasure G μ ω := by
  simp only [ergodicVAddComponentProbMeasure_eq_smul]
  exact ergodicSMulComponentProbMeasure_smul_apply μ (Multiplicative.ofAdd g) ω

/-- **Pointwise $G$-orbit invariance of `ergodicVAddComponentKernel`.** -/
theorem ergodicVAddComponentKernel_vadd_apply [VAdd G Ω] (g : G) (ω : Ω) :
    ergodicVAddComponentKernel G μ (g +ᵥ ω) = ergodicVAddComponentKernel G μ ω :=
  congrArg ProbabilityMeasure.toMeasure (ergodicVAddComponentProbMeasure_vadd_apply μ g ω)

/-- **Disintegration of $\mu$ into additive ergodic component fibers.** -/
theorem ergodicVAddComponentKernel_comp_self [VAdd G Ω] :
    ergodicVAddComponentKernel G μ ∘ₘ μ = μ :=
  ergodicVAddComponentKernel_eq_smul G μ ▸ ergodicSMulComponentKernel_comp_self μ

/-- **Setwise barycenter identity (additive version).** -/
theorem lintegral_ergodicVAddComponentKernel_apply [VAdd G Ω] {B : Set Ω} (hB : MeasurableSet B) :
    ∫⁻ ω, ergodicVAddComponentKernel G μ ω B ∂μ = μ B := by
  rw [ergodicVAddComponentKernel_eq_smul]; exact lintegral_ergodicSMulComponentKernel_apply μ hB

/-- **Barycenter reconstruction (additive `Measure.bind` form).** -/
theorem ergodicVAddMixingMeasure_bind [VAdd G Ω] :
    (ergodicVAddMixingMeasure G μ).bind
      (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω)) = μ :=
  ergodicVAddMixingMeasure_eq_smul G μ ▸ ergodicSMulMixingMeasure_bind μ

/-- **Conditional expectation representation (additive version).** -/
theorem condExp_vaddInvariants_ae_eq_integral_ergodicVAddComponentKernel [VAdd G Ω]
    {f : Ω → ℝ} (hf : Integrable f μ) :
    μ[f | MeasurableSpace.vaddInvariants G] =ᵐ[μ]
      fun ω ↦ ∫ y, f y ∂(ergodicVAddComponentKernel G μ ω) := by
  rw [MeasurableSpace.vaddInvariants_eq_smulInvariants_multiplicative]
  filter_upwards [condExp_smulInvariants_ae_eq_integral_ergodicSMulComponentKernel
    (G := Multiplicative G) μ hf] with ω hω
  simpa only [ergodicVAddComponentKernel_eq_smul] using hω

end OrbitInvarianceAndDisintegration

private def stdBorelGenAlg (Ω : Type*) [MeasurableSpace Ω] [StandardBorelSpace Ω] :
    Set (Set Ω) :=
  generateSetAlgebra (MeasurableSpace.countableGeneratingSet Ω)

private lemma stdBorelGenAlg_spec (Ω : Type*) [MeasurableSpace Ω] [StandardBorelSpace Ω] :
    IsSetAlgebra (stdBorelGenAlg Ω) ∧ (stdBorelGenAlg Ω).Countable ∧
      MeasurableSpace.generateFrom (stdBorelGenAlg Ω) = ‹MeasurableSpace Ω› ∧
      (∀ ⦃A : Set Ω⦄, A ∈ stdBorelGenAlg Ω → MeasurableSet A) :=
  let hgen : MeasurableSpace.generateFrom (stdBorelGenAlg Ω) = ‹MeasurableSpace Ω› :=
    generateFrom_generateSetAlgebra_eq.trans MeasurableSpace.generateFrom_countableGeneratingSet
  ⟨isSetAlgebra_generateSetAlgebra,
    countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet, hgen,
    fun _ hA ↦ hgen ▸ MeasurableSpace.measurableSet_generateFrom hA⟩

section FiberConstancy

variable {G Ω : Type*} [SMul G Ω] [MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω}

private lemma ae_fiber_const_smulInvariants [IsFiniteMeasure μ] {g : Ω → ℝ}
    (hg : Measurable[MeasurableSpace.smulInvariants G Ω] g) (hbdd : ∃ C : ℝ, ∀ ω, |g ω| ≤ C) :
    ∀ᵐ ω ∂μ, ∀ᵐ y ∂(ergodicSMulComponentKernel G μ ω), g y = g ω := by
  let κ : Kernel Ω Ω := ergodicSMulComponentKernel G μ
  obtain ⟨C, hC⟩ := hbdd
  have hg_meas : Measurable g := hg.mono (MeasurableSpace.smulInvariants_le G Ω) le_rfl
  have hint_sq_c : ∀ (ν : Measure Ω) [IsFiniteMeasure ν] (c : ℝ),
      Integrable (fun y ↦ (g y - c) ^ 2) ν := fun ν _ c ↦
    Integrable.of_bound ((hg_meas.sub measurable_const).pow_const 2).aestronglyMeasurable
      ((C + |c|) ^ 2) (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hd : |g y - c| ≤ C + |c| :=
          (abs_sub_le (g y) 0 c).trans (by rw [sub_zero, zero_sub, abs_neg]; linarith [hC y])
        exact sq_le_sq.mpr (by rw [abs_of_nonneg ((abs_nonneg _).trans hd)]; exact hd))
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable C (Eventually.of_forall hC)
  have hg2_int : Integrable (fun ω ↦ (g ω) ^ 2) μ := by simpa only [sub_zero] using hint_sq_c μ 0
  have hce1 : μ[g | MeasurableSpace.smulInvariants G Ω] =ᵐ[μ] g :=
    condExp_of_aestronglyMeasurable' (MeasurableSpace.smulInvariants_le G Ω)
      hg.stronglyMeasurable.aestronglyMeasurable hg_int
  have hce2 : μ[(fun ω ↦ (g ω) ^ 2) | MeasurableSpace.smulInvariants G Ω] =ᵐ[μ]
      fun ω ↦ (g ω) ^ 2 :=
    condExp_of_aestronglyMeasurable' (MeasurableSpace.smulInvariants_le G Ω)
      (hg.pow_const 2).stronglyMeasurable.aestronglyMeasurable hg2_int
  filter_upwards [hce1, hce2,
    condExp_smulInvariants_ae_eq_integral_ergodicSMulComponentKernel (G := G) μ hg_int,
    condExp_smulInvariants_ae_eq_integral_ergodicSMulComponentKernel (G := G) μ hg2_int]
    with ω hce1 hce2 hk1 hk2
  have hg_int_ω : Integrable g (κ ω) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable C (Eventually.of_forall hC)
  have hg2_int_ω : Integrable (fun y ↦ (g y) ^ 2) (κ ω) := by
    simpa only [sub_zero] using hint_sq_c (κ ω) 0
  have hint_sq_zero : ∫ y, (g y - g ω) ^ 2 ∂(κ ω) = 0 := by
    have hexp_pt : ∀ y, (g y - g ω) ^ 2 = (g y ^ 2 - 2 * g ω * g y) + (g ω) ^ 2 := fun y ↦ by ring
    have hint1 : ∫ y, (g y ^ 2 - 2 * g ω * g y) + (g ω) ^ 2 ∂(κ ω) =
        ∫ y, (g y ^ 2 - 2 * g ω * g y) ∂(κ ω) + ∫ _y, (g ω) ^ 2 ∂(κ ω) :=
      integral_add (hg2_int_ω.sub (hg_int_ω.const_mul (2 * g ω))) (integrable_const _)
    have hint2 : ∫ y, (g y ^ 2 - 2 * g ω * g y) ∂(κ ω) =
        ∫ y, g y ^ 2 ∂(κ ω) - ∫ y, 2 * g ω * g y ∂(κ ω) :=
      integral_sub hg2_int_ω (hg_int_ω.const_mul (2 * g ω))
    rw [integral_congr_ae (Eventually.of_forall hexp_pt), hint1, hint2,
      integral_const_mul, integral_const, probReal_univ, one_smul, hk1.symm.trans hce1,
      hk2.symm.trans hce2]
    ring
  have hae_zero : (fun y ↦ (g y - g ω) ^ 2) =ᵐ[κ ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun y ↦ sq_nonneg _)
      (hint_sq_c (κ ω) (g ω))).mp hint_sq_zero
  filter_upwards [hae_zero] with y hy using sub_eq_zero.mp (sq_eq_zero_iff.mp hy)

private lemma ae_fiber_probMeasure_eq [IsFiniteMeasure μ] :
    ∀ᵐ ω ∂μ, ∀ᵐ y ∂(ergodicSMulComponentKernel G μ ω),
      ergodicSMulComponentProbMeasure G μ y = ergodicSMulComponentProbMeasure G μ ω := by
  have hall : ∀ᵐ ω ∂μ, ∀ s : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex Ω,
      ∀ᵐ y ∂(ergodicSMulComponentKernel G μ ω),
        (ergodicSMulComponentProbMeasure G μ y : Measure Ω).real s.1 =
          (ergodicSMulComponentProbMeasure G μ ω : Measure Ω).real s.1 :=
    ae_all_iff.mpr fun s ↦ ae_fiber_const_smulInvariants
      ((TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply_toReal
        (TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s)).comp
        (measurable_ergodicSMulComponentProbMeasure_smulInvariants G μ))
      ⟨1, fun _ ↦ by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one⟩
  filter_upwards [hall] with ω hω
  filter_upwards [ae_all_iff.mpr hω] with y hy
  refine TauCeti.MeasureTheory.probabilityMeasureCode_injective (funext fun s ↦ ?_)
  rw [TauCeti.MeasureTheory.probabilityMeasureCode_apply,
    TauCeti.MeasureTheory.probabilityMeasureCode_apply,
    ← ENNReal.ofReal_toReal
      (measure_ne_top (ergodicSMulComponentProbMeasure G μ y : Measure Ω) s.1),
    ← ENNReal.ofReal_toReal
      (measure_ne_top (ergodicSMulComponentProbMeasure G μ ω : Measure Ω) s.1)]
  exact congrArg ENNReal.ofReal (hy s)

end FiberConstancy

private lemma starProjection_indicatorLp_ae_comp_smul {G Ω : Type*} [Group G] [MeasurableSpace Ω]
    [MulAction G Ω] [MeasurableConstSMul G Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    [SMulInvariantMeasure G Ω ν] {A : Set Ω} (hA : MeasurableSet A) (g : G) :
    let K := koopmanFixedSubmodule (G := G) ν
    let _ : K.HasOrthogonalProjection :=
      @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ (Lp ℝ 2 ν) _ _ _ K
        (isClosed_koopmanFixedSubmodule (G := G) ν).completeSpace_coe
    let w : Lp ℝ 2 ν := K.starProjection (indicatorLp ν hA)
    (fun y : Ω ↦ w (g • y)) =ᵐ[ν] w := by
  intro K _ w
  have h1 : Lp.compMeasurePreserving (fun y : Ω ↦ g • y) (measurePreserving_smul g ν) w = w :=
    (mem_koopmanFixedSubmodule_iff.mp (Submodule.starProjection_apply_mem K _)) g
  have h2 := Lp.coeFn_compMeasurePreserving w (measurePreserving_smul g ν)
  rw [h1] at h2
  exact h2.symm

section AeInvarianceAndErgodicity

variable {G Ω : Type*} [Group G] [Countable G] [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [MulAction G Ω] [MeasurableConstSMul G Ω] {μ : Measure Ω}

/-- **Almost-everywhere $G$-invariance of ergodic component fibers.** -/
theorem ae_smulInvariantMeasure_ergodicSMulComponentKernel [IsFiniteMeasure μ]
    [SMulInvariantMeasure G Ω μ] :
    ∀ᵐ ω ∂μ, SMulInvariantMeasure G Ω (ergodicSMulComponentKernel G μ ω) := by
  let κ : Kernel Ω Ω := ergodicSMulComponentKernel G μ
  have hfg : ∀ g : G, ∀ᵐ ω ∂μ, (κ ω).map (fun x : Ω ↦ g • x) = κ ω := fun g ↦
    (TauCeti.Probability.map_condExpKernel_ae_eq_of_invariant
      (m := MeasurableSpace.smulInvariants G Ω) (measurePreserving_smul g μ) fun s hs ↦ by
      rw [((MeasurableSpace.measurableSet_smulInvariants G).mp hs).2 g]).mono fun ω hω ↦ hω
  filter_upwards [ae_all_iff.mpr hfg] with ω hω
  exact ⟨fun g s hs ↦ by rw [← Measure.map_apply (measurable_const_smul g) hs, hω g]⟩

private lemma ae_starProjection_const_ergodicSMulComponentKernel [IsFiniteMeasure μ]
    {A : Set Ω} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂μ, ∀ (hinv : SMulInvariantMeasure G Ω (ergodicSMulComponentKernel G μ ω)),
      ∀ᵐ y ∂(ergodicSMulComponentKernel G μ ω),
        let _ := hinv
        let κ := ergodicSMulComponentKernel G μ
        let K := koopmanFixedSubmodule (G := G) (κ ω)
        let _ : K.HasOrthogonalProjection :=
          @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ (Lp ℝ 2 (κ ω)) _ _ _ K
            (isClosed_koopmanFixedSubmodule (G := G) (κ ω)).completeSpace_coe
        (K.starProjection (indicatorLp (κ ω) hA)) y = (κ ω).real A := by
  let κ := ergodicSMulComponentKernel G μ
  let κ_prob := ergodicSMulComponentProbMeasure G μ
  let φ : ℕ → Ω → ℝ := fun k y ↦ convexEval A (ratConvexSeq G (nearMinIdx G A k (κ_prob y))) y
  have hφ_meas : ∀ k : ℕ, Measurable (φ k) := fun k s hs ↦ by
    have hunion : φ k ⁻¹' s = ⋃ n : ℕ,
        (κ_prob ⁻¹' {P : ProbabilityMeasure Ω | nearMinIdx G A k P = n}) ∩
          (convexEval A (ratConvexSeq G n) ⁻¹' s) := by
      ext y; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, φ]
      exact ⟨fun hy ↦ ⟨nearMinIdx G A k (κ_prob y), rfl, hy⟩, fun ⟨n, hn, hy⟩ ↦ hn ▸ hy⟩
    rw [hunion]
    exact MeasurableSet.iUnion fun n ↦
      ((measurable_ergodicSMulComponentProbMeasure G μ)
        (measurableSet_nearMinIdx_eq G hA k n)).inter ((measurable_convexEval hA _) hs)
  let F_raw : Ω → ℝ := fun y ↦ (Filter.limsup (fun k : ℕ ↦ ((φ k y : ℝ) : EReal)) atTop).toReal
  have hF_raw_meas : Measurable F_raw := measurable_ereal_toReal.comp
    (Measurable.limsup fun k ↦ measurable_coe_real_ereal.comp (hφ_meas k))
  let hA_inv : Ω → ℝ := fun y ↦ (⨆ g : G, (F_raw (g • y) : EReal)).toReal
  have hhA_meas : Measurable hA_inv := measurable_ereal_toReal.comp (Measurable.iSup fun g ↦
    measurable_coe_real_ereal.comp (hF_raw_meas.comp (measurable_const_smul g)))
  have hhA_smul : ∀ (g₀ : G) (y : Ω), hA_inv (g₀ • y) = hA_inv y := fun g₀ y ↦ by
    dsimp only [hA_inv]; congr 1
    rw [show (fun g : G ↦ (F_raw (g • (g₀ • y)) : EReal)) =
        fun g : G ↦ (F_raw ((g * g₀) • y) : EReal) from funext fun g ↦ by rw [smul_smul]]
    exact (Equiv.mulRight g₀).iSup_congr fun _ ↦ rfl
  have hhA_smul_meas : Measurable[MeasurableSpace.smulInvariants G Ω] hA_inv := by
    rw [MeasurableSpace.measurable_smulInvariants_dom]
    exact ⟨hhA_meas, fun g s _ ↦ by ext y; simp [hhA_smul g y]⟩
  have hhA_bdd : ∀ y : Ω, |hA_inv y| ≤ 1 := fun y ↦ by
    have hF_bdd : ∀ z : Ω, 0 ≤ F_raw z ∧ F_raw z ≤ 1 := fun z ↦ by
      have h0 : (0 : EReal) ≤ limsup (fun k : ℕ ↦ ((φ k z : ℝ) : EReal)) atTop :=
        le_limsup_of_frequently_le (Frequently.of_forall fun k ↦
          EReal.coe_le_coe_iff.mpr (convexEval_nonneg_and_le_one A _ z).1)
      have h1 : limsup (fun k : ℕ ↦ ((φ k z : ℝ) : EReal)) atTop ≤ (1 : EReal) :=
        limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun k ↦
          EReal.coe_le_coe_iff.mpr (convexEval_nonneg_and_le_one A _ z).2)
      exact ⟨EReal.toReal_nonneg h0,
        (EReal.toReal_le_toReal h1 (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) h0))
          (EReal.coe_ne_top 1)).trans_eq EReal.toReal_one⟩
    have hsup0 : (0 : EReal) ≤ ⨆ g : G, (F_raw (g • y) : EReal) :=
      le_iSup_of_le (1 : G) (EReal.coe_le_coe_iff.mpr (hF_bdd _).1)
    have hsup1 : (⨆ g : G, (F_raw (g • y) : EReal)) ≤ (1 : EReal) :=
      iSup_le fun g ↦ EReal.coe_le_coe_iff.mpr (hF_bdd _).2
    rw [abs_of_nonneg (EReal.toReal_nonneg hsup0)]
    exact (EReal.toReal_le_toReal hsup1 (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hsup0))
      (EReal.coe_ne_top 1)).trans_eq EReal.toReal_one
  filter_upwards [ae_fiber_probMeasure_eq (G := G) (μ := μ),
    ae_fiber_const_smulInvariants (G := G) (μ := μ) hhA_smul_meas ⟨1, hhA_bdd⟩]
    with ω hω_prob hω_const hinv
  let _ : SMulInvariantMeasure G Ω (κ ω) := hinv
  let K := koopmanFixedSubmodule (G := G) (κ ω)
  let _ : K.HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ (Lp ℝ 2 (κ ω)) _ _ _ K
      (isClosed_koopmanFixedSubmodule (G := G) (κ ω)).completeSpace_coe
  let w : Lp ℝ 2 (κ ω) := K.starProjection (indicatorLp (κ ω) hA)
  have hw_inv : ∀ g : G, ∀ᵐ y ∂(κ ω), w (g • y) = w y :=
    starProjection_indicatorLp_ae_comp_smul (κ ω) hA
  have hconv_g : ∀ g : G, ∀ᵐ y ∂(κ ω),
      Tendsto (fun k : ℕ ↦ convexEval A (ratConvexSeq G (nearMinIdx G A k (κ_prob ω))) (g • y))
        atTop (𝓝 (w (g • y))) := fun g ↦
    ((measurePreserving_smul g (κ ω)).quasiMeasurePreserving.tendsto_ae).eventually
      (@ae_tendsto_nearMin_starProjection G Ω _ _ _ _ _ A hA (κ_prob ω) hinv)
  have hall_y : ∀ᵐ y ∂(κ ω), (∀ g : G, w (g • y) = w y) ∧ (∀ g : G, Tendsto (fun k : ℕ ↦
        convexEval A (ratConvexSeq G (nearMinIdx G A k (κ_prob ω))) (g • y))
        atTop (𝓝 (w (g • y)))) ∧ κ_prob y = κ_prob ω ∧ hA_inv y = hA_inv ω :=
    (ae_all_iff.mpr hw_inv).and ((ae_all_iff.mpr hconv_g).and (hω_prob.and hω_const))
  have hw_const : ∀ᵐ y ∂(κ ω), w y = hA_inv ω := by
    filter_upwards [hall_y] with y ⟨hy_w, hy_lim, hy_prob, hy_hA⟩
    have hF_eq : ∀ g : G, F_raw (g • y) = w y := fun g ↦ by
      have hprob_g : κ_prob (g • y) = κ_prob ω :=
        (ergodicSMulComponentProbMeasure_smul_apply μ g y).trans hy_prob
      have hlim_g :
          Tendsto (fun k : ℕ ↦ ((φ k (g • y) : ℝ) : EReal)) atTop (𝓝 ((w y : ℝ) : EReal)) := by
        simp only [φ, hprob_g]
        exact EReal.tendsto_coe.mpr (by simpa only [hy_w g] using hy_lim g)
      dsimp only [F_raw]; rw [hlim_g.limsup_eq, EReal.toReal_coe]
    have hhA_y : hA_inv y = w y := by
      dsimp only [hA_inv]
      rw [show (fun g : G ↦ (F_raw (g • y) : EReal)) = fun _ : G ↦ (w y : EReal) from
          funext fun g ↦ congrArg (fun r : ℝ ↦ (r : EReal)) (hF_eq g),
        iSup_const, EReal.toReal_coe]
    exact hhA_y.symm.trans hy_hA
  have hconst_val : hA_inv ω = (κ ω).real A := by
    have hint_c : ∫ y, w y ∂(κ ω) = hA_inv ω := by
      rw [integral_congr_ae hw_const, integral_const, probReal_univ, one_smul]
    exact hint_c.symm.trans (integral_starProjection_indicatorLp (G := G) (κ ω) hA)
  filter_upwards [hw_const] with y hy using hy.trans hconst_val

/-- **Almost-everywhere ergodicity of ergodic component fibers for countable group actions.** -/
theorem ae_ergodicSMul_ergodicSMulComponentKernel [IsFiniteMeasure μ]
    [SMulInvariantMeasure G Ω μ] :
    ∀ᵐ ω ∂μ, ErgodicSMul G Ω (ergodicSMulComponentKernel G μ ω) := by
  obtain ⟨h𝒜, h𝒜_count, h𝒜_gen, h𝒜_meas⟩ := stdBorelGenAlg_spec Ω
  filter_upwards [ae_smulInvariantMeasure_ergodicSMulComponentKernel (G := G) (μ := μ),
    (ae_ball_iff h𝒜_count).mpr fun A hA ↦
      ae_starProjection_const_ergodicSMulComponentKernel (G := G) (h𝒜_meas hA)]
    with ω hinv hconst
  exact ergodicSMul_of_forall_starProjection_const (G := G) h𝒜 h𝒜_gen fun A hA ↦ hconst A hA hinv

end AeInvarianceAndErgodicity

private lemma multCount {G : Type*} [Countable G] : Countable (Multiplicative G) :=
  Multiplicative.toAdd.injective.countable

private lemma multConstSMul {G Ω : Type*} [AddGroup G] [MeasurableSpace Ω] [AddAction G Ω]
    [MeasurableConstVAdd G Ω] : MeasurableConstSMul (Multiplicative G) Ω :=
  measurableConstSMul_multiplicative

section VAddAeInvarianceAndErgodicity

variable {G Ω : Type*} [AddGroup G] [Countable G] [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [AddAction G Ω] [MeasurableConstVAdd G Ω] {μ : Measure Ω}

/-- **Almost-everywhere additive $G$-invariance of ergodic component fibers.** -/
theorem ae_vaddInvariantMeasure_ergodicVAddComponentKernel [IsFiniteMeasure μ]
    [VAddInvariantMeasure G Ω μ] :
    ∀ᵐ ω ∂μ, VAddInvariantMeasure G Ω (ergodicVAddComponentKernel G μ ω) := by
  have _ := multCount (G := G); have _ := multConstSMul (G := G) (Ω := Ω)
  have _ : SMulInvariantMeasure (Multiplicative G) Ω μ :=
    smulInvariantMeasure_multiplicative_iff.mpr inferInstance
  filter_upwards [ae_smulInvariantMeasure_ergodicSMulComponentKernel
    (G := Multiplicative G) (μ := μ)] with ω hω
  rw [ergodicVAddComponentKernel_eq_smul]
  exact smulInvariantMeasure_multiplicative_iff.mp hω

/-- **Almost-everywhere ergodicity of ergodic component fibers for countable additive group
actions.** -/
theorem ae_ergodicVAdd_ergodicVAddComponentKernel [IsFiniteMeasure μ]
    [VAddInvariantMeasure G Ω μ] :
    ∀ᵐ ω ∂μ, ErgodicVAdd G Ω (ergodicVAddComponentKernel G μ ω) := by
  have _ := multCount (G := G); have _ := multConstSMul (G := G) (Ω := Ω)
  have _ : SMulInvariantMeasure (Multiplicative G) Ω μ :=
    smulInvariantMeasure_multiplicative_iff.mpr inferInstance
  filter_upwards [ae_ergodicSMul_ergodicSMulComponentKernel
    (G := Multiplicative G) (μ := μ)] with ω hω
  rw [ergodicVAddComponentKernel_eq_smul]
  exact ergodicSMul_multiplicative_iff.mp hω

end VAddAeInvarianceAndErgodicity

/-! ### Giry Measurability and Choquet Uniqueness -/

section GiryAndChoquet

variable {G Ω : Type*} [Group G] [Countable G] [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [MulAction G Ω] [MeasurableConstSMul G Ω]

/-- **Giry measurability of the set of $G$-ergodic probability measures.** For any countable
measurable group action on a standard Borel space $\Omega$, the set of $G$-ergodic probability
measures is measurable in the Giry $\sigma$-algebra on `ProbabilityMeasure Ω`. -/
theorem measurableSet_ergodicSMul_probabilityMeasure_of_countable :
    MeasurableSet {P : ProbabilityMeasure Ω | ErgodicSMul G Ω (P : Measure Ω)} := by
  obtain ⟨h𝒜, h𝒜_count, h𝒜_gen, h𝒜_meas⟩ := stdBorelGenAlg_spec Ω
  let 𝒜 := stdBorelGenAlg Ω
  let Inv : Set (ProbabilityMeasure Ω) := ⋂ g : G, ⋂ (A : Set Ω) (_ : A ∈ 𝒜),
    {P : ProbabilityMeasure Ω | (P : Measure Ω) ((g • ·) ⁻¹' A) = (P : Measure Ω) A}
  have hInv_meas : MeasurableSet Inv := MeasurableSet.iInter fun g ↦
    MeasurableSet.biInter h𝒜_count fun A hA ↦ measurableSet_eq_fun
      (TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply
        ((measurable_const_smul g) (h𝒜_meas hA)))
      (TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply (h𝒜_meas hA))
  have hInv_iff : ∀ P : ProbabilityMeasure Ω,
      P ∈ Inv ↔ SMulInvariantMeasure G Ω (P : Measure Ω) := fun P ↦ by
    simp only [Inv, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun hP ↦ ⟨fun g s hs ↦ ?_⟩, fun hP g A hA ↦ hP.measure_preimage_smul g (h𝒜_meas hA)⟩
    have hmap_eq : (P : Measure Ω).map (fun x : Ω ↦ g • x) = (P : Measure Ω) := by
      refine ext_of_generate_finite 𝒜 h𝒜_gen.symm h𝒜.isSetRing.isSetSemiring.isPiSystem
        (fun A hA ↦ ?_) (by simp)
      rw [Measure.map_apply (measurable_const_smul g) (h𝒜_meas hA)]
      exact hP g A hA
    rw [← Measure.map_apply (measurable_const_smul g) hs, hmap_eq]
  let ErgTest : Set (ProbabilityMeasure Ω) := ⋂ (A : Set Ω) (_ : A ∈ 𝒜),
    {P : ProbabilityMeasure Ω |
      infConvexEnergy G A P = ENNReal.ofReal (((P : Measure Ω).real A) ^ 2)}
  have hErgTest_meas : MeasurableSet ErgTest := MeasurableSet.biInter h𝒜_count fun A hA ↦
    measurableSet_eq_fun (measurable_infConvexEnergy G (h𝒜_meas hA))
      (ENNReal.measurable_ofReal.comp
        ((TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply_toReal
          (h𝒜_meas hA)).pow_const 2))
  have hset_eq : {P : ProbabilityMeasure Ω | ErgodicSMul G Ω (P : Measure Ω)} = Inv ∩ ErgTest := by
    ext P; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · intro hErg
      have hInvP : SMulInvariantMeasure G Ω (P : Measure Ω) := hErg.toSMulInvariantMeasure
      refine ⟨(hInv_iff P).mpr hInvP, ?_⟩
      simp only [ErgTest, Set.mem_iInter, Set.mem_ofPred_eq]
      intro A hA
      have hA_meas := h𝒜_meas hA
      rw [infConvexEnergy_eq_norm_sq_starProjection (G := G) hA_meas P]
      let K := koopmanFixedSubmodule (G := G) (P : Measure Ω)
      let _ : K.HasOrthogonalProjection :=
        @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ (Lp ℝ 2 (P : Measure Ω)) _ _ _ K
          (isClosed_koopmanFixedSubmodule (G := G) (P : Measure Ω)).completeSpace_coe
      let w : Lp ℝ 2 (P : Measure Ω) := K.starProjection (indicatorLp (P : Measure Ω) hA_meas)
      obtain ⟨c, hc⟩ := _root_.ErgodicSMul.ae_eq_const_of_forall_ae_eq_comp_smul₀
        (G := G) (μ := (P : Measure Ω)) (Lp.aestronglyMeasurable w).aemeasurable.nullMeasurable
        (starProjection_indicatorLp_ae_comp_smul (P : Measure Ω) hA_meas)
      have hc_eq : c = (P : Measure Ω).real A := by
        have hint_c : ∫ y, w y ∂(P : Measure Ω) = c := by
          change (w : Ω → ℝ) =ᵐ[(P : Measure Ω)] fun _ ↦ c at hc
          rw [integral_congr_ae hc, integral_const, probReal_univ, one_smul]
        exact hint_c.symm.trans
          (integral_starProjection_indicatorLp (G := G) (P : Measure Ω) hA_meas)
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hcongr : (fun y ↦ ⟪w y, w y⟫_ℝ) =ᵐ[(P : Measure Ω)]
          fun _ ↦ ((P : Measure Ω).real A) ^ 2 := by
        filter_upwards [hc] with y hy
        rw [hy, hc_eq, Function.const_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
    · rintro ⟨hInvP, hTestP⟩
      let _ : SMulInvariantMeasure G Ω (P : Measure Ω) := (hInv_iff P).mp hInvP
      refine ergodicSMul_of_forall_starProjection_const (G := G) h𝒜 h𝒜_gen fun A hA ↦ ?_
      have hA_meas := h𝒜_meas hA
      simp only [ErgTest, Set.mem_iInter, Set.mem_ofPred_eq] at hTestP
      have hEq := hTestP A hA
      let K := koopmanFixedSubmodule (G := G) (P : Measure Ω)
      let _ : K.HasOrthogonalProjection :=
        @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ (Lp ℝ 2 (P : Measure Ω)) _ _ _ K
          (isClosed_koopmanFixedSubmodule (G := G) (P : Measure Ω)).completeSpace_coe
      let w : Lp ℝ 2 (P : Measure Ω) := K.starProjection (indicatorLp (P : Measure Ω) hA_meas)
      rw [infConvexEnergy_eq_norm_sq_starProjection (G := G) hA_meas P] at hEq
      have hnorm_eq : ‖w‖ ^ 2 = ((P : Measure Ω).real A) ^ 2 :=
        (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp hEq
      let cLp : Lp ℝ 2 (P : Measure Ω) := Lp.const 2 (P : Measure Ω) ((P : Measure Ω).real A)
      have hwc_ortho : ⟪w - cLp, cLp⟫_ℝ = 0 := by
        rw [L2.inner_def]
        have hcongr : (fun y ↦ ⟪(w - cLp) y, cLp y⟫_ℝ) =ᵐ[(P : Measure Ω)]
            fun y ↦ (w y - (P : Measure Ω).real A) * (P : Measure Ω).real A := by
          filter_upwards [Lp.coeFn_sub w cLp,
            Lp.coeFn_const 2 (P : Measure Ω) ((P : Measure Ω).real A)] with y hsub hc
          rw [hsub, Pi.sub_apply, hc, RCLike.inner_apply, conj_trivial, Function.const_apply]
          ring
        rw [integral_congr_ae hcongr, integral_mul_const,
          integral_sub ((Lp.memLp w).integrable one_le_two) (integrable_const _),
          integral_const, probReal_univ, one_smul,
          integral_starProjection_indicatorLp (G := G) (P : Measure Ω) hA_meas, sub_self, zero_mul]
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (w - cLp) cLp hwc_ortho
      rw [sub_add_cancel] at hpyth
      have hc_norm : ‖cLp‖ ^ 2 = ((P : Measure Ω).real A) ^ 2 := by
        dsimp only [cLp]
        rw [Lp.norm_const 2 (P : Measure Ω) ((P : Measure Ω).real A) (by norm_num),
          probReal_univ, Real.one_rpow, mul_one, Real.norm_eq_abs, sq_abs]
      have hwc : w = cLp := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        have hpyth' : ‖w‖ ^ 2 = ‖w - cLp‖ ^ 2 + ‖cLp‖ ^ 2 := by simpa only [sq] using hpyth
        linarith)))
      filter_upwards [Lp.coeFn_const 2 (P : Measure Ω) ((P : Measure Ω).real A)] with y hy
      change (w : Ω → ℝ) y = (P : Measure Ω).real A
      rw [hwc, hy, Function.const_apply]
  rw [hset_eq]
  exact hInv_meas.inter hErgTest_meas

private lemma measure_eq_one_of_ae_mem {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {s : Set α} (hs : MeasurableSet s) (h : ∀ᵐ x ∂ν, x ∈ s) :
    ν s = 1 := by
  have h0 : ν sᶜ = 0 := ae_iff.mp h
  rw [← compl_compl s, measure_compl hs.compl (measure_ne_top ν sᶜ), h0, tsub_zero, measure_univ]

/-- **`ergodicSMulMixingMeasure` is supported almost everywhere on $G$-ergodic probability
measures.** -/
theorem ae_ergodicSMul_ergodicSMulMixingMeasure {μ : Measure Ω} [IsFiniteMeasure μ]
    [SMulInvariantMeasure G Ω μ] :
    ∀ᵐ P : ProbabilityMeasure Ω ∂(ergodicSMulMixingMeasure G μ),
      ErgodicSMul G Ω (P : Measure Ω) := by
  rw [ergodicSMulMixingMeasure_def, ae_map_iff
    (measurable_ergodicSMulComponentProbMeasure G μ).aemeasurable
    (measurableSet_ergodicSMul_probabilityMeasure_of_countable (G := G) (Ω := Ω))]
  exact ae_ergodicSMul_ergodicSMulComponentKernel

/-- For a $G$-invariant probability measure $\mu$, `ergodicSMulMixingMeasure G μ` assigns
measure $1$ to the Giry-measurable set of $G$-ergodic probability measures. -/
theorem ergodicSMulMixingMeasure_ergodic_eq_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    [SMulInvariantMeasure G Ω μ] :
    ergodicSMulMixingMeasure G μ {P : ProbabilityMeasure Ω | ErgodicSMul G Ω (P : Measure Ω)} = 1 :=
  measure_eq_one_of_ae_mem measurableSet_ergodicSMul_probabilityMeasure_of_countable
    ae_ergodicSMul_ergodicSMulMixingMeasure

end GiryAndChoquet

section BarycenterInvariance

/-- **Scalar $G$-invariance of the barycenter.** Any measure `μ` that is the barycenter of a
measure `π` on `ProbabilityMeasure Ω` supported almost everywhere on $G$-ergodic measures is
$G$-invariant. -/
theorem smulInvariantMeasure_of_bind_eq_of_ae_ergodicSMul {G Ω : Type*}
    [MeasurableSpace Ω] [SMul G Ω] [MeasurableConstSMul G Ω]
    {μ : Measure Ω} {π : Measure (ProbabilityMeasure Ω)}
    (hbind : π.bind (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω)) = μ)
    (herg : ∀ᵐ P : ProbabilityMeasure Ω ∂π, ErgodicSMul G Ω (P : Measure Ω)) :
    SMulInvariantMeasure G Ω μ :=
  ⟨fun g s hs ↦ by
    have hcoe : Measurable (ProbabilityMeasure.toMeasure : ProbabilityMeasure Ω → Measure Ω) :=
      measurable_subtype_coe
    rw [← hbind, Measure.bind_apply ((measurable_const_smul g) hs) hcoe.aemeasurable,
      Measure.bind_apply hs hcoe.aemeasurable]
    exact lintegral_congr_ae
      (herg.mono fun P hP ↦ hP.toSMulInvariantMeasure.measure_preimage_smul g hs)⟩

/-- **Additive $G$-invariance of the barycenter.** Any measure `μ` that is the barycenter of a
measure `π` on `ProbabilityMeasure Ω` supported almost everywhere on $G$-ergodic measures is
$G$-invariant. -/
theorem vaddInvariantMeasure_of_bind_eq_of_ae_ergodicVAdd {G Ω : Type*}
    [MeasurableSpace Ω] [VAdd G Ω] [MeasurableConstVAdd G Ω]
    {μ : Measure Ω} {π : Measure (ProbabilityMeasure Ω)}
    (hbind : π.bind (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω)) = μ)
    (herg : ∀ᵐ P : ProbabilityMeasure Ω ∂π, ErgodicVAdd G Ω (P : Measure Ω)) :
    VAddInvariantMeasure G Ω μ :=
  ⟨fun g s hs ↦ by
    have hcoe : Measurable (ProbabilityMeasure.toMeasure : ProbabilityMeasure Ω → Measure Ω) :=
      measurable_subtype_coe
    rw [← hbind, Measure.bind_apply ((measurable_const_vadd g) hs) hcoe.aemeasurable,
      Measure.bind_apply hs hcoe.aemeasurable]
    exact lintegral_congr_ae
      (herg.mono fun P hP ↦ hP.toVAddInvariantMeasure.measure_preimage_vadd g hs)⟩

end BarycenterInvariance

private lemma isFiniteMeasure_bind_restrict {Ω : Type*} [MeasurableSpace Ω]
    {π : Measure (ProbabilityMeasure Ω)} [IsFiniteMeasure π] (B : Set (ProbabilityMeasure Ω)) :
    IsFiniteMeasure ((π.restrict B).bind (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω))) := by
  refine ⟨?_⟩
  have hcoe : Measurable (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω)) := measurable_subtype_coe
  rw [Measure.bind_apply MeasurableSet.univ hcoe.aemeasurable]
  simp only [measure_univ, lintegral_const, one_mul, Measure.restrict_apply_univ]
  exact measure_lt_top π B

private lemma exists_smulInvariants_level_bounds {G Ω : Type*} [SMul G Ω] [MeasurableSpace Ω]
    {σ₁ σ₂ : Measure Ω} {f' : Ω → ℝ} (hf'_meas : Measurable[MeasurableSpace.smulInvariants G Ω] f')
    (hf'_enn : (fun y ↦ ENNReal.ofReal (f' y)) =ᵐ[σ₂] σ₁.rnDeriv σ₂)
    (hf_wd : σ₂.withDensity (σ₁.rnDeriv σ₂) = σ₁)
    (hpos_set : 0 < σ₂ {y : Ω | 0 < f' y}) {A : Set Ω} (hA : MeasurableSet A)
    {r : ℝ} (hr : 1 < r) :
    ∃ (n : ℤ) (D : Set Ω), MeasurableSet[MeasurableSpace.smulInvariants G Ω] D ∧ 0 < σ₂ D ∧
      σ₁ D ≤ ENNReal.ofReal (r ^ (n + 1)) * σ₂ D ∧
      ENNReal.ofReal (r ^ n) * σ₂ (D ∩ A) ≤ σ₁ (D ∩ A) := by
  let Dset : ℤ → Set Ω := fun n ↦ {y : Ω | r ^ n ≤ f' y ∧ f' y < r ^ (n + 1)}
  have hUnion : {y : Ω | 0 < f' y} = ⋃ n : ℤ, Dset n := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Dset]
    constructor
    · intro hy
      let n : ℤ := ⌊Real.log (f' y) / Real.log r⌋
      have hlog_pos : 0 < Real.log r := Real.log_pos hr
      have hr_pos : 0 < r := by positivity
      have h1 : (n : ℝ) * Real.log r ≤ Real.log (f' y) := (le_div_iff₀ hlog_pos).mp (Int.floor_le _)
      have h2 : Real.log (f' y) < ((n + 1 : ℤ) : ℝ) * Real.log r := by
        push_cast; exact (div_lt_iff₀ hlog_pos).mp (Int.lt_floor_add_one _)
      refine ⟨n, ?_, ?_⟩
      · calc r ^ n = Real.exp ((n : ℝ) * Real.log r) := by
              rw [← Real.rpow_intCast r n, Real.rpow_def_of_pos hr_pos, mul_comm]
          _ ≤ Real.exp (Real.log (f' y)) := Real.exp_le_exp.mpr h1
          _ = f' y := Real.exp_log hy
      · calc f' y = Real.exp (Real.log (f' y)) := (Real.exp_log hy).symm
          _ < Real.exp (((n + 1 : ℤ) : ℝ) * Real.log r) := Real.exp_lt_exp.mpr h2
          _ = r ^ (n + 1) := by
              rw [← Real.rpow_intCast r (n + 1), Real.rpow_def_of_pos hr_pos, mul_comm]
    · rintro ⟨n, hn1, _⟩; exact (zpow_pos (by linarith) n).trans_le hn1
  obtain ⟨n, hn_pos⟩ : ∃ n : ℤ, 0 < σ₂ (Dset n) := by
    by_contra hnone; push Not at hnone
    exact hpos_set.ne' (hUnion ▸ measure_iUnion_null fun n ↦ le_antisymm (hnone n) bot_le)
  let D : Set Ω := Dset n
  have hD_smul : MeasurableSet[MeasurableSpace.smulInvariants G Ω] D :=
    (hf'_meas measurableSet_Ici).inter (hf'_meas measurableSet_Iio)
  have hD_meas : MeasurableSet D := (MeasurableSpace.smulInvariants_le G Ω) _ hD_smul
  refine ⟨n, D, hD_smul, hn_pos, ?_, ?_⟩
  · rw [← hf_wd, withDensity_apply _ hD_meas]
    calc ∫⁻ y in D, σ₁.rnDeriv σ₂ y ∂σ₂ = ∫⁻ y in D, ENNReal.ofReal (f' y) ∂σ₂ :=
          lintegral_congr_ae (ae_restrict_of_ae hf'_enn.symm)
      _ ≤ ∫⁻ _y in D, ENNReal.ofReal (r ^ (n + 1)) ∂σ₂ :=
          setLIntegral_mono' hD_meas fun _ hy ↦ ENNReal.ofReal_le_ofReal hy.2.le
      _ = ENNReal.ofReal (r ^ (n + 1)) * σ₂ D := by rw [setLIntegral_const]
  · rw [← hf_wd, withDensity_apply _ (hD_meas.inter hA)]
    calc ENNReal.ofReal (r ^ n) * σ₂ (D ∩ A)
          = ∫⁻ _y in D ∩ A, ENNReal.ofReal (r ^ n) ∂σ₂ := by rw [setLIntegral_const]
      _ ≤ ∫⁻ y in D ∩ A, ENNReal.ofReal (f' y) ∂σ₂ :=
          setLIntegral_mono' (hD_meas.inter hA) fun _ hy ↦ ENNReal.ofReal_le_ofReal hy.1.1
      _ = ∫⁻ y in D ∩ A, σ₁.rnDeriv σ₂ y ∂σ₂ := lintegral_congr_ae (ae_restrict_of_ae hf'_enn)

section MutualSingularity

variable {G Ω : Type*} [Group G] [Countable G] [MeasurableSpace Ω]
  [MulAction G Ω] [MeasurableConstSMul G Ω]

private lemma restrict_iUnion_smul_ac_of_not_mutuallySingular {ν₁ ν₂ : Measure Ω}
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    [SMulInvariantMeasure G Ω ν₁] [SMulInvariantMeasure G Ω ν₂] (hnot : ¬ (ν₁ ⟂ₘ ν₂)) :
    ∃ S : Set Ω, MeasurableSet S ∧ (∀ g : G, (g • ·) ⁻¹' S = S) ∧
      0 < ν₁.restrict S Set.univ ∧ ν₁.restrict S ≪ ν₂.restrict S := by
  obtain ⟨ε, hε, E, hE, hE_pos, hE_le⟩ :=
    Measure.exists_positive_of_not_mutuallySingular ν₂ ν₁ (fun h ↦ hnot h.symm)
  let S : Set Ω := ⋃ g : G, (g • ·) ⁻¹' E
  have hS_inv : ∀ g : G, (g • ·) ⁻¹' S = S := fun g ↦ by
    ext x; simp only [S, Set.mem_preimage, Set.mem_iUnion]
    exact ⟨fun ⟨γ, hγ⟩ ↦ ⟨γ * g, by simpa only [smul_smul] using hγ⟩,
      fun ⟨γ, hγ⟩ ↦ ⟨γ * g⁻¹, by simpa only [smul_smul, inv_mul_cancel_right] using hγ⟩⟩
  refine ⟨S, MeasurableSet.iUnion fun g ↦ (measurable_const_smul g) hE, hS_inv, ?_,
      Measure.AbsolutelyContinuous.mk fun B hB hB2 ↦ ?_⟩
  · rw [Measure.restrict_apply_univ]
    exact hE_pos.trans_le (measure_mono (Set.subset_iUnion_of_subset (1 : G) (by simp)))
  · rw [Measure.restrict_apply hB] at hB2 ⊢
    have hBS : B ∩ S = ⋃ g : G, (g • ·) ⁻¹' (((g⁻¹ • ·) ⁻¹' B) ∩ E) := by
      ext x; simp only [S, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion]
      exact ⟨fun ⟨hxB, g, hxg⟩ ↦ ⟨g, by simpa only [smul_smul, inv_mul_cancel, one_smul] using hxB,
        hxg⟩, fun ⟨g, hxgB, hxgE⟩ ↦
        ⟨by simpa only [smul_smul, inv_mul_cancel, one_smul] using hxgB, g, hxgE⟩⟩
    have hnull_g : ∀ g : G, ν₁ ((g • ·) ⁻¹' (((g⁻¹ • ·) ⁻¹' B) ∩ E)) = 0 := fun g ↦ by
      rw [SMulInvariantMeasure.measure_preimage_smul (μ := ν₁) g
        (((measurable_const_smul g⁻¹) hB).inter hE)]
      have hle := hE_le ((g⁻¹ • ·) ⁻¹' B) ((measurable_const_smul g⁻¹) hB)
      have hν₂_zero : ν₂ (((g⁻¹ • ·) ⁻¹' B) ∩ E) = 0 := by
        rw [← SMulInvariantMeasure.measure_preimage_smul (μ := ν₂) g
          (((measurable_const_smul g⁻¹) hB).inter hE)]
        have hsub : (g • ·) ⁻¹' (((g⁻¹ • ·) ⁻¹' B) ∩ E) ⊆ B ∩ S := fun x ⟨hxB, hxE⟩ ↦
          ⟨by simpa only [Set.mem_preimage, smul_smul, inv_mul_cancel, one_smul] using hxB,
            Set.mem_iUnion.mpr ⟨g, hxE⟩⟩
        exact measure_mono_null hsub hB2
      rw [hν₂_zero] at hle
      exact (mul_eq_zero.mp (le_antisymm hle bot_le)).resolve_left (ENNReal.coe_ne_zero.mpr hε.ne')
    rw [hBS, measure_iUnion_null hnull_g]

private lemma exists_smulInvariants_rnDeriv_rep {σ₁ σ₂ : Measure Ω}
    [IsFiniteMeasure σ₁] [IsFiniteMeasure σ₂]
    [SMulInvariantMeasure G Ω σ₁] [SMulInvariantMeasure G Ω σ₂]
    (hσ₁_pos : 0 < σ₁ Set.univ) (hac : σ₁ ≪ σ₂) :
    ∃ f' : Ω → ℝ, Measurable[MeasurableSpace.smulInvariants G Ω] f' ∧
      (fun y ↦ ENNReal.ofReal (f' y)) =ᵐ[σ₂] σ₁.rnDeriv σ₂ ∧
      σ₂.withDensity (σ₁.rnDeriv σ₂) = σ₁ ∧
      0 < σ₂ {y : Ω | 0 < f' y} := by
  let f : Ω → ℝ≥0∞ := σ₁.rnDeriv σ₂
  have hf_meas : Measurable f := Measure.measurable_rnDeriv σ₁ σ₂
  have hf_wd : σ₂.withDensity f = σ₁ := Measure.withDensity_rnDeriv_eq σ₁ σ₂ hac
  have hf_inv : ∀ g : G, (fun y : Ω ↦ f (g • y)) =ᵐ[σ₂] f := fun g ↦ by
    have hwd_eq : σ₂.withDensity (fun y ↦ f (g • y)) = σ₂.withDensity f := by
      ext B hB; rw [withDensity_apply _ hB]
      have hcomp_eq : ∫⁻ y in B, f (g • y) ∂σ₂ = ∫⁻ z in (g⁻¹ • ·) ⁻¹' B, f z ∂σ₂ := by
        rw [← lintegral_indicator hB, ← lintegral_indicator ((measurable_const_smul g⁻¹) hB)]
        have hpre_fn : ((g⁻¹ • ·) ⁻¹' B).indicator f ∘ (fun y : Ω ↦ g • y) =
            B.indicator (fun y ↦ f (g • y)) := by
          ext y; by_cases hy : y ∈ B <;> simp [hy, inv_smul_smul]
        calc ∫⁻ y, B.indicator (fun y ↦ f (g • y)) y ∂σ₂
            = ∫⁻ y, ((g⁻¹ • ·) ⁻¹' B).indicator f (g • y) ∂σ₂ := by rw [← hpre_fn]; rfl
          _ = ∫⁻ z, ((g⁻¹ • ·) ⁻¹' B).indicator f z ∂(σ₂.map (fun y ↦ g • y)) :=
                (lintegral_map (hf_meas.indicator ((measurable_const_smul g⁻¹) hB))
                  (measurable_const_smul g)).symm
          _ = ∫⁻ z, ((g⁻¹ • ·) ⁻¹' B).indicator f z ∂σ₂ := by
                rw [(measurePreserving_smul g σ₂).map_eq]
      rw [hcomp_eq, ← withDensity_apply _ ((measurable_const_smul g⁻¹) hB), hf_wd,
        SMulInvariantMeasure.measure_preimage_smul (μ := σ₁) g⁻¹ hB, ← hf_wd,
        withDensity_apply _ hB]
    exact (withDensity_eq_iff_of_sigmaFinite (hf_meas.comp (measurable_const_smul g)).aemeasurable
      hf_meas.aemeasurable).mp hwd_eq
  let fReal : Ω → ℝ := fun y ↦ (f y).toReal
  have hfReal_asm : AEStronglyMeasurable[MeasurableSpace.smulInvariants G Ω] fReal σ₂ :=
    aestronglyMeasurable_smulInvariants_iff_forall_comp_ae_eq.mpr
      ⟨(ENNReal.measurable_toReal.comp hf_meas).aestronglyMeasurable,
        fun g ↦ (hf_inv g).mono fun y hy ↦ congrArg ENNReal.toReal hy⟩
  let f' : Ω → ℝ := hfReal_asm.mk fReal
  have hf'_eq : f' =ᵐ[σ₂] fReal := hfReal_asm.ae_eq_mk.symm
  have hf'_enn : (fun y ↦ ENNReal.ofReal (f' y)) =ᵐ[σ₂] f := by
    filter_upwards [hf'_eq, Measure.rnDeriv_lt_top σ₁ σ₂] with y hy1 hy2
    rw [hy1]; exact ENNReal.ofReal_toReal hy2.ne
  refine ⟨f', hfReal_asm.stronglyMeasurable_mk.measurable, hf'_enn, hf_wd, ?_⟩
  by_contra h0
  have hnull' : σ₂ {a : Ω | ¬ f' a ≤ 0} = 0 := by
    simpa only [not_le] using le_antisymm (not_lt.mp h0) bot_le
  have hf0 : f =ᵐ[σ₂] 0 :=
    hf'_enn.symm.trans ((ae_iff.mpr hnull').mono fun _ hy ↦ ENNReal.ofReal_of_nonpos hy)
  exact hσ₁_pos.ne' (by
    rw [← hf_wd, withDensity_apply _ MeasurableSet.univ,
      lintegral_congr_ae (ae_restrict_of_ae hf0)]
    simp)

private lemma bind_restrict_lt_inter_le {π : Measure (ProbabilityMeasure Ω)}
    (herg : ∀ᵐ P : ProbabilityMeasure Ω ∂π, ErgodicSMul G Ω (P : Measure Ω))
    {A D S : Set Ω} (hA : MeasurableSet A) (hD : MeasurableSet D) (hS : MeasurableSet S)
    (hDS_smul : MeasurableSet[MeasurableSpace.smulInvariants G Ω] (D ∩ S)) (a : ℝ) :
    let B₁ : Set (ProbabilityMeasure Ω) := {P | (P : Measure Ω).real A < a}
    ((π.restrict B₁).bind (fun P ↦ (P : Measure Ω))).restrict S (D ∩ A) ≤
      ENNReal.ofReal a * ((π.restrict B₁).bind (fun P ↦ (P : Measure Ω))).restrict S D := by
  intro B₁
  have hcoe : Measurable (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω)) := measurable_subtype_coe
  have hDS_meas : MeasurableSet (D ∩ S) := hD.inter hS
  rw [Measure.restrict_apply (hD.inter hA), Set.inter_right_comm D A S,
    Measure.bind_apply (hDS_meas.inter hA) hcoe.aemeasurable,
    Measure.restrict_apply hD, Measure.bind_apply hDS_meas hcoe.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae herg, ae_restrict_mem (measurableSet_lt
    (TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply_toReal hA)
    measurable_const)] with P hP_erg hPB1
  rcases (ErgodicSMul.iff_forall_measurableSet_smulInvariants_zero_or_one.mp hP_erg)
      (D ∩ S) hDS_smul with h0 | h1
  · rw [h0, measure_mono_null Set.inter_subset_left h0, mul_zero]
  · rw [h1, mul_one]
    exact (measure_mono Set.inter_subset_right).trans
      (by rw [← ENNReal.ofReal_toReal (measure_ne_top _ A)]; exact ENNReal.ofReal_le_ofReal hPB1.le)

private lemma bind_restrict_gt_inter_ge {π : Measure (ProbabilityMeasure Ω)}
    (herg : ∀ᵐ P : ProbabilityMeasure Ω ∂π, ErgodicSMul G Ω (P : Measure Ω))
    {A D S : Set Ω} (hA : MeasurableSet A) (hD : MeasurableSet D) (hS : MeasurableSet S)
    (hDS_smul : MeasurableSet[MeasurableSpace.smulInvariants G Ω] (D ∩ S)) (b : ℝ) :
    let B₂ : Set (ProbabilityMeasure Ω) := {P | b < (P : Measure Ω).real A}
    ENNReal.ofReal b * ((π.restrict B₂).bind (fun P ↦ (P : Measure Ω))).restrict S D ≤
      ((π.restrict B₂).bind (fun P ↦ (P : Measure Ω))).restrict S (D ∩ A) := by
  intro B₂
  have hcoe : Measurable (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω)) := measurable_subtype_coe
  have hDS_meas : MeasurableSet (D ∩ S) := hD.inter hS
  rw [Measure.restrict_apply (hD.inter hA), Set.inter_right_comm D A S,
    Measure.bind_apply (hDS_meas.inter hA) hcoe.aemeasurable,
    Measure.restrict_apply hD, Measure.bind_apply hDS_meas hcoe.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae herg, ae_restrict_mem (measurableSet_lt measurable_const
    (TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply_toReal hA))]
    with P hP_erg hPB2
  rcases (ErgodicSMul.iff_forall_measurableSet_smulInvariants_zero_or_one.mp hP_erg)
      (D ∩ S) hDS_smul with h0 | h1
  · rw [h0, mul_zero]; exact bot_le
  · have hcompl : (P : Measure Ω) ((D ∩ S)ᶜ) = 0 := by
      rw [measure_compl hDS_meas (measure_ne_top _ _), measure_univ, h1, tsub_self]
    have h_eq : (P : Measure Ω) ((D ∩ S) ∩ A) = (P : Measure Ω) A := by
      refine le_antisymm (measure_mono Set.inter_subset_right) ?_
      calc (P : Measure Ω) A ≤ (P : Measure Ω) (((D ∩ S) ∩ A) ∪ (D ∩ S)ᶜ) :=
            measure_mono fun x hxA ↦ by
              by_cases hx : x ∈ D ∩ S <;> [exact Or.inl ⟨hx, hxA⟩; exact Or.inr hx]
        _ ≤ (P : Measure Ω) ((D ∩ S) ∩ A) + (P : Measure Ω) ((D ∩ S)ᶜ) := measure_union_le _ _
        _ = (P : Measure Ω) ((D ∩ S) ∩ A) := by rw [hcompl, add_zero]
    rw [h1, mul_one, h_eq, ← ENNReal.ofReal_toReal (measure_ne_top _ A)]
    exact ENNReal.ofReal_le_ofReal hPB2.le

private lemma mutuallySingular_bind_lt_gt {π : Measure (ProbabilityMeasure Ω)}
    [IsFiniteMeasure π] (herg : ∀ᵐ P : ProbabilityMeasure Ω ∂π, ErgodicSMul G Ω (P : Measure Ω))
    {A : Set Ω} (hA : MeasurableSet A) {a b : ℝ} (hab : a < b) :
    let B₁ : Set (ProbabilityMeasure Ω) := {P | (P : Measure Ω).real A < a}
    let B₂ : Set (ProbabilityMeasure Ω) := {P | b < (P : Measure Ω).real A}
    (π.restrict B₁).bind (fun P ↦ (P : Measure Ω)) ⟂ₘ
      (π.restrict B₂).bind (fun P ↦ (P : Measure Ω)) := by
  intro B₁ B₂
  by_cases ha0 : a ≤ 0
  · have hB₁_empty : B₁ = ∅ := by
      ext P; simp only [B₁, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact ha0.trans measureReal_nonneg
    rw [hB₁_empty, Measure.restrict_empty, Measure.bind_zero_left]
    exact Measure.MutuallySingular.zero_left
  have ha_pos : 0 < a := lt_of_not_ge ha0
  let ν₁ : Measure Ω := (π.restrict B₁).bind (fun P ↦ (P : Measure Ω))
  let ν₂ : Measure Ω := (π.restrict B₂).bind (fun P ↦ (P : Measure Ω))
  have _ : IsFiniteMeasure ν₁ := isFiniteMeasure_bind_restrict B₁
  have _ : IsFiniteMeasure ν₂ := isFiniteMeasure_bind_restrict B₂
  have _ : SMulInvariantMeasure G Ω ν₁ :=
    smulInvariantMeasure_of_bind_eq_of_ae_ergodicSMul rfl (ae_restrict_of_ae herg)
  have _ : SMulInvariantMeasure G Ω ν₂ :=
    smulInvariantMeasure_of_bind_eq_of_ae_ergodicSMul rfl (ae_restrict_of_ae herg)
  by_contra hnot
  obtain ⟨S, hS_meas, hS_inv, hσ₁_pos, hac⟩ :=
    restrict_iUnion_smul_ac_of_not_mutuallySingular (G := G) hnot
  let σ₁ : Measure Ω := ν₁.restrict S
  let σ₂ : Measure Ω := ν₂.restrict S
  have hσ_inv : ∀ (ν : Measure Ω), SMulInvariantMeasure G Ω ν →
      SMulInvariantMeasure G Ω (ν.restrict S) := fun ν hν ↦
    ⟨fun g B hB ↦ by
      rw [Measure.restrict_apply ((measurable_const_smul g) hB), Measure.restrict_apply hB]
      conv_lhs => rw [← hS_inv g, ← Set.preimage_inter]
      exact hν.measure_preimage_smul g (hB.inter hS_meas)⟩
  have _ := hσ_inv ν₁ inferInstance; have _ := hσ_inv ν₂ inferInstance
  obtain ⟨f', hf'_meas, hf'_enn, hf_wd, hpos_set⟩ :=
    exists_smulInvariants_rnDeriv_rep (G := G) hσ₁_pos hac
  let r : ℝ := (a + b) / (2 * a)
  have hr_gt : 1 < r := by dsimp only [r]; rw [one_lt_div (by positivity)]; linarith
  have har_lt : a * r < b := by
    have : a * r = (a + b) / 2 := by dsimp only [r]; field_simp [ha_pos.ne']
    linarith
  obtain ⟨n, D, hD_smul, hn_pos, hσ1_D_le, hσ1_DA_ge⟩ :=
    exists_smulInvariants_level_bounds hf'_meas hf'_enn hf_wd hpos_set hA hr_gt
  have hD_meas : MeasurableSet D := (MeasurableSpace.smulInvariants_le G Ω) _ hD_smul
  have hDS_smul : MeasurableSet[MeasurableSpace.smulInvariants G Ω] (D ∩ S) :=
    (MeasurableSpace.measurableSet_smulInvariants G).mpr ⟨hD_meas.inter hS_meas, fun g ↦ by
      rw [Set.preimage_inter, ((MeasurableSpace.measurableSet_smulInvariants G).mp hD_smul).2 g,
        hS_inv g]⟩
  have hσ1_DA_le := bind_restrict_lt_inter_le herg hA hD_meas hS_meas hDS_smul a
  have hσ2_DA_ge := bind_restrict_gt_inter_ge herg hA hD_meas hS_meas hDS_smul b
  have hD_lt_top : σ₂ D < ⊤ := measure_lt_top σ₂ D
  have hchain : ENNReal.ofReal (r ^ n * b) * σ₂ D ≤ ENNReal.ofReal (a * r ^ (n + 1)) * σ₂ D := by
    calc ENNReal.ofReal (r ^ n * b) * σ₂ D
        = ENNReal.ofReal (r ^ n) * (ENNReal.ofReal b * σ₂ D) := by
          rw [ENNReal.ofReal_mul (zpow_nonneg (by linarith) n), mul_assoc]
      _ ≤ ENNReal.ofReal (r ^ n) * σ₂ (D ∩ A) := by gcongr
      _ ≤ σ₁ (D ∩ A) := hσ1_DA_ge
      _ ≤ ENNReal.ofReal a * σ₁ D := hσ1_DA_le
      _ ≤ ENNReal.ofReal a * (ENNReal.ofReal (r ^ (n + 1)) * σ₂ D) := by gcongr
      _ = ENNReal.ofReal (a * r ^ (n + 1)) * σ₂ D := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul ha_pos.le]
  have hreal_mul : (r ^ n * b) * (σ₂ D).toReal ≤ (a * r ^ (n + 1)) * (σ₂ D).toReal := by
    have htr := (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD_lt_top.ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD_lt_top.ne)).mpr hchain
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg (zpow_nonneg (by linarith) n) (by linarith)),
      ENNReal.toReal_ofReal (mul_nonneg ha_pos.le (zpow_nonneg (by linarith) (n + 1)))] at htr
  have hreal : r ^ n * b ≤ a * r ^ (n + 1) :=
    le_of_mul_le_mul_right hreal_mul (ENNReal.toReal_pos hn_pos.ne' hD_lt_top.ne)
  rw [zpow_add_one₀ (by linarith : r ≠ 0) n, mul_left_comm] at hreal
  have hb_le : b ≤ a * r := le_of_mul_le_mul_left hreal (zpow_pos (by linarith) n)
  linarith

end MutualSingularity

section ChoquetUniqueness

private lemma restrict_ergodicSMulMixingMeasure_bind {G Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [SMul G Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {B : Set (ProbabilityMeasure Ω)} (hB : MeasurableSet B)
    (hD : MeasurableSet[MeasurableSpace.smulInvariants G Ω]
      (ergodicSMulComponentProbMeasure G μ ⁻¹' B)) :
    ((ergodicSMulMixingMeasure G μ).restrict B).bind
        (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω)) =
      μ.restrict (ergodicSMulComponentProbMeasure G μ ⁻¹' B) := by
  let κ_prob := ergodicSMulComponentProbMeasure G μ
  let κ := ergodicSMulComponentKernel G μ
  let D : Set Ω := κ_prob ⁻¹' B
  have hcoe : Measurable (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω)) := measurable_subtype_coe
  have hD_meas : MeasurableSet D := (MeasurableSpace.smulInvariants_le G Ω) _ hD
  have hmap_prob : Measurable κ_prob := measurable_ergodicSMulComponentProbMeasure G μ
  ext E hE
  rw [Measure.bind_apply hE hcoe.aemeasurable, Measure.restrict_apply hE,
    ergodicSMulMixingMeasure_def, Measure.restrict_map hmap_prob hB,
    lintegral_map (TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply hE)
      hmap_prob, ← lintegral_indicator hD_meas]
  have hint_eq : ∫ ω in D, (κ ω).real E ∂μ = μ.real (E ∩ D) := by
    have hce1 : μ[E.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.smulInvariants G Ω] =ᵐ[μ]
        fun ω ↦ (κ ω).real E := by
      filter_upwards [condExp_smulInvariants_ae_eq_integral_ergodicSMulComponentKernel (G := G) μ
        ((integrable_const (1 : ℝ)).indicator hE)] with ω hω
      rw [hω, integral_indicator_const 1 hE, smul_eq_mul, mul_one]
    rw [← setIntegral_congr_ae hD_meas (hce1.mono fun _ h _ ↦ h),
      setIntegral_condExp (MeasurableSpace.smulInvariants_le G Ω)
        ((integrable_const (1 : ℝ)).indicator hE) hD,
      ← integral_indicator hD_meas, Set.indicator_indicator,
      integral_indicator (hD_meas.inter hE), setIntegral_const, smul_eq_mul, mul_one,
      Set.inter_comm]
  have hint_bdd : Integrable (fun ω ↦ (κ ω).real E) μ := Integrable.of_bound
    ((TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply_toReal hE).comp
      hmap_prob).aestronglyMeasurable 1 (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hofReal : ∫⁻ ω, D.indicator (fun x ↦ κ x E) ω ∂μ =
      ENNReal.ofReal (∫ ω in D, (κ ω).real E ∂μ) := by
    rw [← integral_indicator hD_meas,
      ofReal_integral_eq_lintegral_ofReal (hint_bdd.indicator hD_meas) (Eventually.of_forall
        fun ω ↦ by by_cases hω : ω ∈ D <;> simp [hω, measureReal_nonneg])]
    refine lintegral_congr fun ω ↦ by
      by_cases hω : ω ∈ D <;>
        simp [hω, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (κ ω) E)]
  change ∫⁻ ω, D.indicator (fun x ↦ κ x E) ω ∂μ = μ (E ∩ D)
  rw [hofReal, hint_eq, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]

private lemma ae_component_bind_disjoint_lt_gt {G Ω : Type*} [Group G] [Countable G]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MulAction G Ω] [MeasurableConstSMul G Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : Measure (ProbabilityMeasure Ω)} [IsProbabilityMeasure π]
    (hbind : π.bind (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω)) = μ)
    (herg : ∀ᵐ P : ProbabilityMeasure Ω ∂π, ErgodicSMul G Ω (P : Measure Ω))
    {A : Set Ω} (hA : MeasurableSet A) (q₁ q₂ : ℚ) (hq : (q₁ : ℝ) < q₂) :
    (∀ᵐ P : ProbabilityMeasure Ω ∂π, (P : Measure Ω).real A < q₁ →
      ∀ᵐ ω ∂(P : Measure Ω), (ergodicSMulComponentKernel G μ ω).real A ≤ q₂) ∧
    (∀ᵐ P : ProbabilityMeasure Ω ∂π, (q₂ : ℝ) < (P : Measure Ω).real A →
      ∀ᵐ ω ∂(P : Measure Ω), (q₁ : ℝ) ≤ (ergodicSMulComponentKernel G μ ω).real A) := by
  have hcoe : Measurable (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω)) := measurable_subtype_coe
  let _ : SMulInvariantMeasure G Ω μ :=
    smulInvariantMeasure_of_bind_eq_of_ae_ergodicSMul hbind herg
  let κ_prob := ergodicSMulComponentProbMeasure G μ
  let π' : Measure (ProbabilityMeasure Ω) := ergodicSMulMixingMeasure G μ
  let ρ : Measure (ProbabilityMeasure Ω) := π + π'
  have hρ_fin : IsFiniteMeasure ρ := inferInstance
  have hρ_erg : ∀ᵐ P : ProbabilityMeasure Ω ∂ρ, ErgodicSMul G Ω (P : Measure Ω) :=
    ae_add_measure_iff.mpr ⟨herg, ae_ergodicSMul_ergodicSMulMixingMeasure⟩
  let B₁ : Set (ProbabilityMeasure Ω) := {P | (P : Measure Ω).real A < (q₁ : ℝ)}
  let B₂ : Set (ProbabilityMeasure Ω) := {P | (q₂ : ℝ) < (P : Measure Ω).real A}
  have hB₁_meas : MeasurableSet B₁ := measurableSet_lt
    (TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply_toReal hA) measurable_const
  have hB₂_meas : MeasurableSet B₂ := measurableSet_lt measurable_const
    (TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply_toReal hA)
  have hsing_ρ := mutuallySingular_bind_lt_gt (G := G) (Ω := Ω) hρ_erg hA hq
  have h_le_l : ∀ (ν : Measure (ProbabilityMeasure Ω)) (B : Set (ProbabilityMeasure Ω)),
      ν ≤ ρ → (ν.restrict B).bind (fun P ↦ (P : Measure Ω)) ≤
        (ρ.restrict B).bind (fun P ↦ (P : Measure Ω)) := fun ν B hν ↦
    Measure.le_iff.mpr fun s hs ↦ by
      rw [Measure.bind_apply hs hcoe.aemeasurable, Measure.bind_apply hs hcoe.aemeasurable]
      exact lintegral_mono' (Measure.restrict_mono_measure hν B) le_rfl
  have h_bind_zero : ∀ {B_π B_π' : Set (ProbabilityMeasure Ω)},
      MeasurableSet B_π → MeasurableSet B_π' →
      ((π.restrict B_π).bind (fun P ↦ (P : Measure Ω)) ⟂ₘ
        (π'.restrict B_π').bind (fun P ↦ (P : Measure Ω))) →
      ∀ᵐ P : ProbabilityMeasure Ω ∂π, P ∈ B_π → ∀ᵐ ω ∂(P : Measure Ω), κ_prob ω ∉ B_π' := by
    intro B_π B_π' hBπ hBπ' hsing_pair
    let D : Set Ω := κ_prob ⁻¹' B_π'
    have hD_smul : MeasurableSet[MeasurableSpace.smulInvariants G Ω] D :=
      hBπ'.preimage (measurable_ergodicSMulComponentProbMeasure_smulInvariants G μ)
    have hD_meas : MeasurableSet D := (MeasurableSpace.smulInvariants_le G Ω) _ hD_smul
    have hbind_π_le : (π.restrict B_π).bind (fun P ↦ (P : Measure Ω)) ≤ μ :=
      Measure.le_iff.mpr fun s hs ↦ by
        rw [← hbind, Measure.bind_apply hs hcoe.aemeasurable,
          Measure.bind_apply hs hcoe.aemeasurable]
        exact lintegral_mono' Measure.restrict_le_self le_rfl
    have hD_zero : ((π.restrict B_π).bind (fun P ↦ (P : Measure Ω))) D = 0 := by
      have hres_sing : ((π.restrict B_π).bind (fun P ↦ (P : Measure Ω))).restrict D ⟂ₘ
          μ.restrict D := by
        rw [← restrict_ergodicSMulMixingMeasure_bind μ hBπ' hD_smul]
        exact hsing_pair.mono Measure.restrict_le_self le_rfl
      have hzero : ((π.restrict B_π).bind (fun P ↦ (P : Measure Ω))).restrict D = 0 :=
        disjoint_self.mp (hres_sing.disjoint.mono_right
          (Measure.restrict_mono Set.Subset.rfl hbind_π_le))
      rw [← Measure.restrict_apply_self, hzero]; rfl
    rw [Measure.bind_apply hD_meas hcoe.aemeasurable, lintegral_eq_zero_iff
        (TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply hD_meas)] at hD_zero
    filter_upwards [ae_restrict_iff' hBπ |>.mp hD_zero] with P hP hPB
    have h1 : (P : Measure Ω) D = 0 := by simpa only [Pi.zero_apply] using hP hPB
    rw [ae_iff]; simp only [not_not]; exact h1
  refine ⟨?_, ?_⟩
  · filter_upwards [h_bind_zero hB₁_meas hB₂_meas (hsing_ρ.mono
      (h_le_l π B₁ (Measure.le_add_right le_rfl)) (h_le_l π' B₂ (Measure.le_add_left le_rfl)))]
      with P hP hPB1
    filter_upwards [hP hPB1] with ω hω using not_lt.mp hω
  · filter_upwards [h_bind_zero hB₂_meas hB₁_meas ((hsing_ρ.mono
      (h_le_l π' B₁ (Measure.le_add_left le_rfl))
      (h_le_l π B₂ (Measure.le_add_right le_rfl))).symm)] with P hP hPB2
    filter_upwards [hP hPB2] with ω hω using not_lt.mp hω

variable {G Ω : Type*} [Group G] [Countable G] [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [MulAction G Ω] [MeasurableConstSMul G Ω]

/-- **Choquet uniqueness of the ergodic mixing measure for countable group actions.** Any
probability measure `π` on `ProbabilityMeasure Ω` supported almost everywhere on $G$-ergodic
measures with barycenter `π.bind (fun P ↦ (P : Measure Ω)) = μ` coincides with
`ergodicSMulMixingMeasure G μ`. -/
theorem eq_ergodicSMulMixingMeasure_of_bind_eq_of_ae_ergodicSMul {μ : Measure Ω}
    [IsProbabilityMeasure μ] {π : Measure (ProbabilityMeasure Ω)} [IsProbabilityMeasure π]
    (hbind : π.bind (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω)) = μ)
    (herg : ∀ᵐ P : ProbabilityMeasure Ω ∂π, ErgodicSMul G Ω (P : Measure Ω)) :
    π = ergodicSMulMixingMeasure G μ := by
  have hcoe : Measurable (ProbabilityMeasure.toMeasure : ProbabilityMeasure Ω → Measure Ω) :=
    measurable_subtype_coe
  let κ_prob := ergodicSMulComponentProbMeasure G μ
  let κ := ergodicSMulComponentKernel G μ
  obtain ⟨h𝒜, h𝒜_count, h𝒜_gen, h𝒜_meas⟩ := stdBorelGenAlg_spec Ω
  let 𝒜 := stdBorelGenAlg Ω
  have hall_pairs : ∀ᵐ P : ProbabilityMeasure Ω ∂π,
      ∀ A ∈ 𝒜, ∀ (q₁ q₂ : ℚ), (q₁ : ℝ) < q₂ →
        ((P : Measure Ω).real A < q₁ → ∀ᵐ ω ∂(P : Measure Ω), (κ ω).real A ≤ q₂) ∧
        ((q₂ : ℝ) < (P : Measure Ω).real A → ∀ᵐ ω ∂(P : Measure Ω), (q₁ : ℝ) ≤ (κ ω).real A) := by
    refine (ae_ball_iff h𝒜_count).mpr fun A hA ↦ ae_all_iff.mpr fun q₁ ↦ ae_all_iff.mpr fun q₂ ↦ ?_
    by_cases hq : (q₁ : ℝ) < q₂
    · exact (ae_component_bind_disjoint_lt_gt (G := G) hbind herg (h𝒜_meas hA) q₁ q₂ hq).1.and
        (ae_component_bind_disjoint_lt_gt (G := G) hbind herg (h𝒜_meas hA) q₁ q₂ hq).2 |>.mono
        fun _ hP _ ↦ hP
    · exact Eventually.of_forall fun _ h ↦ absurd h (by exact_mod_cast hq)
  have h_ae_eq : ∀ᵐ P : ProbabilityMeasure Ω ∂π, ∀ᵐ ω ∂(P : Measure Ω), κ_prob ω = P := by
    filter_upwards [hall_pairs] with P hP
    have h_each_A : ∀ A ∈ 𝒜, ∀ᵐ ω ∂(P : Measure Ω), (κ ω).real A = (P : Measure Ω).real A := by
      intro A hA
      have h_upper : ∀ᵐ ω ∂(P : Measure Ω), (κ ω).real A ≤ (P : Measure Ω).real A := by
        have hq : ∀ q : ℚ, ∀ᵐ ω ∂(P : Measure Ω),
            (P : Measure Ω).real A < q → (κ ω).real A ≤ q := fun q ↦ by
          by_cases hlt : (P : Measure Ω).real A < q
          · obtain ⟨q₁, hq1, hq2⟩ := exists_rat_btwn hlt
            filter_upwards [(hP A hA q₁ q hq2).1 hq1] with ω hω _ using hω
          · exact Eventually.of_forall fun _ h ↦ absurd h hlt
        filter_upwards [ae_all_iff.mpr hq] with ω hω
        refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right ((P : Measure Ω).real A) hε)
        exact lt_of_le_of_lt (hω q hq1) hq2
      have h_lower : ∀ᵐ ω ∂(P : Measure Ω), (P : Measure Ω).real A ≤ (κ ω).real A := by
        have hq : ∀ q : ℚ, ∀ᵐ ω ∂(P : Measure Ω),
            (q : ℝ) < (P : Measure Ω).real A → (q : ℝ) ≤ (κ ω).real A := fun q ↦ by
          by_cases hlt : (q : ℝ) < (P : Measure Ω).real A
          · obtain ⟨q₂, hq1, hq2⟩ := exists_rat_btwn hlt
            filter_upwards [(hP A hA q q₂ hq1).2 hq2] with ω hω _ using hω
          · exact Eventually.of_forall fun _ h ↦ absurd h hlt
        filter_upwards [ae_all_iff.mpr hq] with ω hω
        refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hx
        exact hq1.le.trans (hω q hq2)
      filter_upwards [h_upper, h_lower] with ω h1 h2 using le_antisymm h1 h2
    filter_upwards [(ae_ball_iff h𝒜_count).mpr h_each_A] with ω hω
    apply ProbabilityMeasure.toMeasure_injective
    refine ext_of_generate_finite 𝒜 h𝒜_gen.symm
      h𝒜.isSetRing.isSetSemiring.isPiSystem (fun A hA ↦ ?_) (by simp)
    rw [coe_ergodicSMulComponentProbMeasure, ← ENNReal.ofReal_toReal (measure_ne_top _ A),
      ← ENNReal.ofReal_toReal (measure_ne_top (P : Measure Ω) A)]
    exact congrArg ENNReal.ofReal (hω A hA)
  ext W hW
  have hmeas_W : MeasurableSet (κ_prob ⁻¹' W) := (measurable_ergodicSMulComponentProbMeasure G μ) hW
  have hcongr : (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω) (κ_prob ⁻¹' W)) =ᵐ[π]
      W.indicator 1 := by
    filter_upwards [h_ae_eq] with P hP
    by_cases hmem : P ∈ W
    · rw [measure_eq_one_of_ae_mem hmeas_W (hP.mono fun _ hω ↦ by simpa [hω] using hmem),
        Set.indicator_of_mem hmem, Pi.one_apply]
    · have hsub : κ_prob ⁻¹' W ⊆ {ω : Ω | κ_prob ω ≠ P} := fun ω hω heq ↦
        hmem (heq ▸ Set.mem_preimage.mp hω)
      rw [measure_mono_null hsub (ae_iff.mp hP), Set.indicator_of_notMem hmem]
  calc
    π W = ∫⁻ P : ProbabilityMeasure Ω, W.indicator 1 P ∂π := (lintegral_indicator_one hW).symm
    _ = ∫⁻ P : ProbabilityMeasure Ω, (P : Measure Ω) (κ_prob ⁻¹' W) ∂π :=
          lintegral_congr_ae hcongr.symm
    _ = (π.bind (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω))) (κ_prob ⁻¹' W) :=
          (Measure.bind_apply hmeas_W hcoe.aemeasurable).symm
    _ = μ (κ_prob ⁻¹' W) := by rw [hbind]
    _ = ergodicSMulMixingMeasure G μ W :=
          (Measure.map_apply (measurable_ergodicSMulComponentProbMeasure G μ) hW).symm

/-- **Dirac mixing-measure characterization of countable-group ergodicity.** -/
theorem ergodicSMul_iff_ergodicSMulMixingMeasure_eq_dirac {μ : Measure Ω} [IsProbabilityMeasure μ]
    [SMulInvariantMeasure G Ω μ] :
    ErgodicSMul G Ω μ ↔
      ergodicSMulMixingMeasure G μ =
        Measure.dirac (α := ProbabilityMeasure Ω) ⟨μ, inferInstance⟩ := by
  let P₀ : ProbabilityMeasure Ω := ⟨μ, inferInstance⟩
  constructor
  · intro hErg
    symm; change Measure.dirac P₀ = _
    refine eq_ergodicSMulMixingMeasure_of_bind_eq_of_ae_ergodicSMul
      (Measure.dirac_bind measurable_subtype_coe P₀) ?_
    exact (ae_dirac_iff
      (measurableSet_ergodicSMul_probabilityMeasure_of_countable (G := G) (Ω := Ω))).mpr hErg
  · intro hdirac
    have hone := ergodicSMulMixingMeasure_ergodic_eq_one (G := G) (μ := μ)
    rw [hdirac] at hone
    change Measure.dirac P₀ {P : ProbabilityMeasure Ω | ErgodicSMul G Ω (P : Measure Ω)} = 1 at hone
    rw [Measure.dirac_apply' P₀
      (measurableSet_ergodicSMul_probabilityMeasure_of_countable (G := G) (Ω := Ω))] at hone
    by_contra hnot; rw [Set.indicator_of_notMem hnot] at hone; exact zero_ne_one hone

end ChoquetUniqueness

section VAddGiryAndChoquet

variable {G Ω : Type*} [AddGroup G] [Countable G] [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [AddAction G Ω] [MeasurableConstVAdd G Ω]

/-- **Giry measurability of the set of additive $G$-ergodic probability measures.** -/
theorem measurableSet_ergodicVAdd_probabilityMeasure :
    MeasurableSet {P : ProbabilityMeasure Ω | ErgodicVAdd G Ω (P : Measure Ω)} := by
  have _ := multCount (G := G); have _ := multConstSMul (G := G) (Ω := Ω)
  simpa only [ergodicSMul_multiplicative_iff] using
    measurableSet_ergodicSMul_probabilityMeasure_of_countable (G := Multiplicative G) (Ω := Ω)

/-- **`ergodicVAddMixingMeasure` is supported almost everywhere on $G$-ergodic probability
measures.** -/
theorem ae_ergodicVAdd_ergodicVAddMixingMeasure {μ : Measure Ω} [IsFiniteMeasure μ]
    [VAddInvariantMeasure G Ω μ] :
    ∀ᵐ P : ProbabilityMeasure Ω ∂(ergodicVAddMixingMeasure G μ),
      ErgodicVAdd G Ω (P : Measure Ω) := by
  have _ := multCount (G := G); have _ := multConstSMul (G := G) (Ω := Ω)
  have _ : SMulInvariantMeasure (Multiplicative G) Ω μ :=
    smulInvariantMeasure_multiplicative_iff.mpr inferInstance
  rw [ergodicVAddMixingMeasure_eq_smul]
  exact (ae_ergodicSMul_ergodicSMulMixingMeasure (G := Multiplicative G) (μ := μ)).mono
    fun _ hP ↦ ergodicSMul_multiplicative_iff.mp hP

/-- For an additive $G$-invariant probability measure $\mu$, `ergodicVAddMixingMeasure G μ` assigns
measure $1$ to the Giry-measurable set of $G$-ergodic probability measures. -/
theorem ergodicVAddMixingMeasure_ergodic_eq_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    [VAddInvariantMeasure G Ω μ] :
    ergodicVAddMixingMeasure G μ {P : ProbabilityMeasure Ω | ErgodicVAdd G Ω (P : Measure Ω)} = 1 :=
  measure_eq_one_of_ae_mem measurableSet_ergodicVAdd_probabilityMeasure
    ae_ergodicVAdd_ergodicVAddMixingMeasure

/-- **Choquet uniqueness of the additive ergodic mixing measure.** -/
theorem eq_ergodicVAddMixingMeasure_of_bind_eq_of_ae_ergodicVAdd {μ : Measure Ω}
    [IsProbabilityMeasure μ] {π : Measure (ProbabilityMeasure Ω)} [IsProbabilityMeasure π]
    (hbind : π.bind (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω)) = μ)
    (herg : ∀ᵐ P : ProbabilityMeasure Ω ∂π, ErgodicVAdd G Ω (P : Measure Ω)) :
    π = ergodicVAddMixingMeasure G μ := by
  have _ := multCount (G := G); have _ := multConstSMul (G := G) (Ω := Ω)
  rw [ergodicVAddMixingMeasure_eq_smul]
  exact eq_ergodicSMulMixingMeasure_of_bind_eq_of_ae_ergodicSMul hbind
    (herg.mono fun _ hP ↦ ergodicSMul_multiplicative_iff.mpr hP)

/-- **Dirac mixing-measure characterization of countable additive-group ergodicity.** -/
theorem ergodicVAdd_iff_ergodicVAddMixingMeasure_eq_dirac {μ : Measure Ω} [IsProbabilityMeasure μ]
    [VAddInvariantMeasure G Ω μ] :
    ErgodicVAdd G Ω μ ↔
      ergodicVAddMixingMeasure G μ =
        Measure.dirac (α := ProbabilityMeasure Ω) ⟨μ, inferInstance⟩ := by
  have _ := multCount (G := G); have _ := multConstSMul (G := G) (Ω := Ω)
  have _ : SMulInvariantMeasure (Multiplicative G) Ω μ :=
    smulInvariantMeasure_multiplicative_iff.mpr inferInstance
  rw [← ergodicSMul_multiplicative_iff, ergodicVAddMixingMeasure_eq_smul]
  exact ergodicSMul_iff_ergodicSMulMixingMeasure_eq_dirac

end VAddGiryAndChoquet

section Witnesses

private def uniformZMod2Measure : Measure (ZMod 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

private lemma isProbabilityMeasure_uniformZMod2Measure :
    IsProbabilityMeasure uniformZMod2Measure :=
  ⟨by simp only [uniformZMod2Measure, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
    one_div]; exact ENNReal.inv_two_add_inv_two⟩

private lemma vaddInvariantMeasure_zmod2 :
    VAddInvariantMeasure (ZMod 2) (ZMod 2) uniformZMod2Measure := ⟨fun g s _ ↦ by
  rcases (by fin_cases g <;> [left; right] <;> rfl : g = 0 ∨ g = 1) with rfl | rfl
  · rw [show ((0 : ZMod 2) +ᵥ ·) ⁻¹' s = s from by ext x; simp]
  · classical
    have hm : ∀ a t, Measure.dirac (α := ZMod 2) a t = t.indicator (1 : ZMod 2 → ℝ≥0∞) a :=
      fun a t ↦ Measure.dirac_apply' _ .of_discrete
    simp only [uniformZMod2Measure, add_apply, smul_apply, smul_eq_mul, hm, Set.indicator_apply,
      Set.mem_preimage, vadd_eq_add, add_zero, show (1 : ZMod 2) + 1 = 0 from rfl, Pi.one_apply]
    by_cases h0 : (0 : ZMod 2) ∈ s <;> by_cases h1 : (1 : ZMod 2) ∈ s <;> simp [h0, h1, add_comm]⟩

private lemma ergodicVAdd_zmod2 : ErgodicVAdd (ZMod 2) (ZMod 2) uniformZMod2Measure := by
  let _ := isProbabilityMeasure_uniformZMod2Measure; let _ := vaddInvariantMeasure_zmod2
  rw [ErgodicVAdd.iff_forall_measurableSet_vaddInvariants_zero_or_one]; intro s hs
  have hinv := ((MeasurableSpace.measurableSet_vaddInvariants (ZMod 2)).mp hs).2 1
  by_cases h0 : (0 : ZMod 2) ∈ s
  · have h1 : (1 : ZMod 2) ∈ s := Set.mem_preimage.mp (hinv ▸ h0)
    right; simp [Set.eq_univ_of_forall fun x : ZMod 2 ↦ by fin_cases x <;> assumption]
  · have h1 : (1 : ZMod 2) ∉ s := fun hm ↦ h0 (by
      rw [← show (1 : ZMod 2) +ᵥ (1 : ZMod 2) = 0 from rfl]; exact Set.mem_preimage.mp (hinv ▸ hm))
    left; simp [Set.eq_empty_of_forall_notMem fun x : ZMod 2 ↦ by fin_cases x <;> assumption]

private lemma bot_zmod2_vadd (g : ↥(⊥ : AddSubgroup (ZMod 2))) (x : ZMod 2) : g +ᵥ x = x := by
  change (g : ZMod 2) + x = x; rw [AddSubgroup.mem_bot.mp g.2, zero_add]

private lemma vaddInvariantMeasure_bot_zmod2 :
    VAddInvariantMeasure (↥(⊥ : AddSubgroup (ZMod 2))) (ZMod 2) uniformZMod2Measure :=
  ⟨fun g s _ ↦ by rw [show (g +ᵥ ·) ⁻¹' s = s by ext x; simp [bot_zmod2_vadd g x]]⟩

private lemma not_ergodicVAdd_bot_zmod2 :
    ¬ ErgodicVAdd (↥(⊥ : AddSubgroup (ZMod 2))) (ZMod 2) uniformZMod2Measure := by
  intro hErg; let _ := isProbabilityMeasure_uniformZMod2Measure
  let _ := vaddInvariantMeasure_bot_zmod2
  have h01 := (ErgodicVAdd.iff_forall_measurableSet_vaddInvariants_zero_or_one.mp hErg) {0}
    ⟨MeasurableSet.singleton 0, fun g ↦ by ext x; simp [bot_zmod2_vadd g x]⟩
  rw [show uniformZMod2Measure ({0} : Set (ZMod 2)) = 1 / 2 by
    simp [uniformZMod2Measure, add_apply, smul_apply]] at h01
  rcases h01 with h0 | h1
  · simp at h0
  · have hr := congrArg ENNReal.toReal h1; norm_num at hr

/-- **`[Nontrivial]` separation witness for group ergodic decomposition.** On `ZMod 2` equipped
with its uniform probability measure, the full regular `ZMod 2`-action is ergodic with Dirac
mixing measure, whereas the trivial subgroup `(⊥ : AddSubgroup (ZMod 2))` is non-ergodic with
non-Dirac two-point mixing measure `(1/2) δ_{δ_0} + (1/2) δ_{δ_1}`. -/
theorem exists_nontrivial_ergodicVAddMixingMeasure_dirac_and_not_dirac :
    ∃ (μ : Measure (ZMod 2)) (_ : IsProbabilityMeasure μ)
      (_ : VAddInvariantMeasure (ZMod 2) (ZMod 2) μ)
      (_ : VAddInvariantMeasure (↥(⊥ : AddSubgroup (ZMod 2))) (ZMod 2) μ),
      ErgodicVAdd (ZMod 2) (ZMod 2) μ ∧
      ergodicVAddMixingMeasure (ZMod 2) μ =
        Measure.dirac (α := ProbabilityMeasure (ZMod 2)) ⟨μ, inferInstance⟩ ∧
      ¬ ErgodicVAdd (↥(⊥ : AddSubgroup (ZMod 2))) (ZMod 2) μ ∧
      ergodicVAddMixingMeasure (↥(⊥ : AddSubgroup (ZMod 2))) μ ≠
        Measure.dirac (α := ProbabilityMeasure (ZMod 2)) ⟨μ, inferInstance⟩ := by
  let _ := isProbabilityMeasure_uniformZMod2Measure
  let _ := vaddInvariantMeasure_zmod2; let _ := vaddInvariantMeasure_bot_zmod2
  exact ⟨uniformZMod2Measure, inferInstance, inferInstance, inferInstance,
    ergodicVAdd_zmod2, (ergodicVAdd_iff_ergodicVAddMixingMeasure_eq_dirac).mp ergodicVAdd_zmod2,
    not_ergodicVAdd_bot_zmod2, fun hdir ↦ not_ergodicVAdd_bot_zmod2
      ((ergodicVAdd_iff_ergodicVAddMixingMeasure_eq_dirac).mpr hdir)⟩

end Witnesses

end ProbabilityTheory
