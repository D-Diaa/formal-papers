/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Semigroups.Group.Unitary
public import PaperLib.Analysis.Semigroups.Observability.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Group.Basic
import TauCeti.Analysis.Semigroups.Group.ComplexLinear
import TauCeti.Analysis.Semigroups.Group.Generator
import TauCeti.Analysis.Semigroups.Group.Stone.Basic
import TauCeti.Analysis.Semigroups.Group.Stone.Unbounded
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import PaperLib.Analysis.Semigroups.C0GroupAccretiveInterop.StronglyContinuousGroupAccretiveStoneBridge

/-!
# Interoperability Between Unitary $C_0$-Groups, Stone Generators, and Admissible Observability

Bridges `TauCeti.Semigroups.StronglyContinuousGroup` (`IsUnitary`, `complexDomain`,
`complexGenerator`, `stoneGenerator`, `reflect`, `toSemigroup`) and
`SemigroupObservability` (`orbitInDomain`, `IsGraphBounded`, `IsAdmissibleObservationOperator`,
`IsInfiniteTimeAdmissibleObservationOperator`, `IsExactObservableFiniteTime`,
`IsExactObservableInfiniteTime`, `IsApproxObservableInfiniteTime`, `SatisfiesHautusTest`).

All declarations use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Domain invariance, equivalences, and two-sided unitary orbits:
  `unitaryGroup_map_mem_complexDomain`, `unitaryGroup_map_mem_complexGenerator_domain`,
  `unitaryGroup_map_mem_stoneGenerator_domain`, `stoneToComplexDomainEquiv`,
  `reflectDomainEquiv`, `reflectObs`, `stoneObs`, `unitaryOrbit`,
  `stoneGenerator_unitaryOrbit`, `complexGenerator_unitaryOrbit`.
* Graph-boundedness transport and bounded-observation admissibility:
  `isGraphBounded_stoneGenerator_iff`, `isGraphBounded_reflect_iff`,
  `isGraphBounded_unitaryOrbit_norm_le`, `boundedObs_intervalIntegral_le`,
  `boundedObs_isGraphBounded_admissible`.
* Unitary time-reversal symmetry for admissibility and observability:
  `unitaryGroup_reflect_intervalIntegral_eq`, `unitaryGroup_admissible_forall_pos_bound`,
  `unitaryGroup_admissibleObs_timeReversal`, `unitaryGroup_infiniteAdmissible_timeReversal`.
* Observation map, self-adjoint observability Gramian, coercivity equivalence, infinite-time
  admissibility no-go theorem, and Stone spectral decomposition:
  `unitaryObsMap`, `unitaryObsGramian`, `isSelfAdjoint_unitaryObsGramian`,
  `re_inner_unitaryObsGramian_reflect`, `exactObservable_unitaryGroup_gramianLower`,
  `unitaryGroup_not_infiniteTimeAdmissible_of_isExactObservableFiniteTime`,
  `norm_sq_sub_complexGenerator_eq`, `unitaryGroup_satisfiesHautusTest`.
* Concrete positive and negative witnesses:
  `phaseRotationGroup_stoneObs_witness`, `diagTwoUnitaryGroup_sumObs_exact_witness`,
  `diagTwoUnitaryGroup_fstObs_not_observable_witness`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Real Topology

namespace Analysis.C0GroupAccretiveInterop

open TauCeti.Semigroups SemigroupObservability

/-! ### 1. Domain Invariance, Domain Equivalences, and Two-Sided Unitary Orbits -/

section DomainAndOrbits

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- Every element of `U.complexDomain hU` remains in `U.complexDomain hU` under `U t`. -/
theorem unitaryGroup_map_mem_complexDomain (U : StronglyContinuousGroup X) (hU : U.IsUnitary)
    {x : X} (hx : x ∈ U.complexDomain hU) (t : ℝ) : U t x ∈ U.complexDomain hU := by
  rw [U.mem_complexDomain_iff hU] at hx ⊢; exact U.map_mem_domain ⟨x, hx⟩ t

/-- Every vector in `(U.toSemigroup.complexGenerator hU.isComplexLinear).domain` remains in the
domain under `U t` for all `t : ℝ`. -/
theorem unitaryGroup_map_mem_complexGenerator_domain (U : StronglyContinuousGroup X)
    (hU : U.IsUnitary) (x : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain)
    (t : ℝ) :
    U t (x : X) ∈ (U.toSemigroup.complexGenerator hU.isComplexLinear).domain := by
  have hx : (x : X) ∈ U.complexDomain hU := by
    rw [U.complexDomain_def hU,
      ← U.toSemigroup.complexGenerator_domain hU.isComplexLinear]; exact x.2
  have hmem := unitaryGroup_map_mem_complexDomain U hU hx t
  rw [U.complexDomain_def hU, ← U.toSemigroup.complexGenerator_domain hU.isComplexLinear] at hmem
  exact hmem

/-- Every vector in `(U.stoneGenerator hU).domain` remains in `(U.stoneGenerator hU).domain` under
`U t` for all `t : ℝ`. -/
theorem unitaryGroup_map_mem_stoneGenerator_domain (U : StronglyContinuousGroup X)
    (hU : U.IsUnitary) (x : (U.stoneGenerator hU).domain) (t : ℝ) :
    U t (x : X) ∈ (U.stoneGenerator hU).domain := by
  have hx : (x : X) ∈ U.complexDomain hU := by rw [← U.stoneGenerator_domain hU]; exact x.2
  exact (congrArg (U t (x : X) ∈ ·) (U.stoneGenerator_domain hU)).mpr
    (unitaryGroup_map_mem_complexDomain U hU hx t)

/-- Equality of `(U.stoneGenerator hU).domain` and
`(U.toSemigroup.complexGenerator hU.isComplexLinear).domain`. -/
theorem stoneGenerator_domain_eq_complexGenerator_domain (U : StronglyContinuousGroup X)
    (hU : U.IsUnitary) :
    (U.stoneGenerator hU).domain = (U.toSemigroup.complexGenerator hU.isComplexLinear).domain := by
  rw [U.stoneGenerator_domain hU, U.complexDomain_def hU,
    U.toSemigroup.complexGenerator_domain hU.isComplexLinear]

private lemma mem_reflect_domain_of_isUnitary (U : StronglyContinuousGroup X) (hU : U.IsUnitary)
    {x : X} (hx : x ∈ U.domain) : x ∈ U.reflect.domain := by
  rw [U.reflect.mem_domain_iff_tendsto]
  set z : X := U.generator ⟨x, by rw [U.generator_domain]; exact hx⟩
  refine ⟨-z, ?_⟩
  have hq : Tendsto (fun s : ℝ ↦ (1 / s) • (U s x - x)) (𝓝[>] (0 : ℝ)) (𝓝 z) :=
    U.generator_tendsto ⟨x, hx⟩
  have hneg : Tendsto (fun s : ℝ ↦ -s) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [neg_zero] using
      (continuous_neg.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have h0 : Tendsto (fun s : ℝ ↦ U (-s) z) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    simpa only [Function.comp_def, U.map_zero_apply] using
      ((U.continuous_orbit z).tendsto 0).comp hneg
  have hdiff :
      Tendsto (fun s : ℝ ↦ U (-s) ((1 / s) • (U s x - x)) - z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [(Metric.tendsto_nhds.mp hq) (ε / 2) (half_pos hε),
      (Metric.tendsto_nhds.mp (by simpa only [sub_self] using h0.sub_const z))
        (ε / 2) (half_pos hε)] with s hs1 hs2
    rw [dist_eq_norm] at hs1; rw [dist_zero_right] at hs2 ⊢
    calc
      ‖U (-s) ((1 / s) • (U s x - x)) - z‖
          = ‖U (-s) ((1 / s) • (U s x - x) - z) + (U (-s) z - z)‖ := by rw [map_sub]; abel_nf
      _ ≤ ‖U (-s) ((1 / s) • (U s x - x) - z)‖ + ‖U (-s) z - z‖ := norm_add_le _ _
      _ = ‖(1 / s) • (U s x - x) - z‖ + ‖U (-s) z - z‖ := by rw [hU.norm_map]
      _ < ε / 2 + ε / 2 := add_lt_add hs1 hs2
      _ = ε := add_halves ε
  have hUqs : Tendsto (fun s : ℝ ↦ U (-s) ((1 / s) • (U s x - x))) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    simpa only [sub_add_cancel, zero_add] using hdiff.add_const z
  refine hUqs.neg.congr' (Eventually.of_forall fun s ↦ ?_)
  dsimp only; rw [U.reflect_apply, map_smul, map_sub, U.map_neg_apply_map_apply, ← smul_neg,
    neg_sub]

/-- Equality of the complex generator domains of `U.reflect` and `U`. -/
theorem reflect_complexGenerator_domain_eq (U : StronglyContinuousGroup X) (hU : U.IsUnitary) :
    (U.reflect.toSemigroup.complexGenerator hU.reflect.isComplexLinear).domain =
      (U.toSemigroup.complexGenerator hU.isComplexLinear).domain := by
  ext x
  rw [U.reflect.toSemigroup.complexGenerator_domain hU.reflect.isComplexLinear,
    ← U.reflect.complexDomain_def hU.reflect, U.reflect.mem_complexDomain_iff hU.reflect,
    U.toSemigroup.complexGenerator_domain hU.isComplexLinear, ← U.complexDomain_def hU,
    U.mem_complexDomain_iff hU]
  refine ⟨fun hx ↦ ?_, mem_reflect_domain_of_isUnitary U hU⟩
  have hmem := mem_reflect_domain_of_isUnitary U.reflect hU.reflect hx
  rwa [U.reflect_reflect] at hmem

private lemma complexGenerator_domain_dense [CompleteSpace X] (U : StronglyContinuousGroup X)
    (hU : U.IsUnitary) :
    Dense ((U.toSemigroup.complexGenerator hU.isComplexLinear).domain : Set X) := by
  rw [U.toSemigroup.complexGenerator_domain hU.isComplexLinear, ← U.complexDomain_def hU]
  exact U.dense_complexDomain hU

section GroupScoped
variable (U : StronglyContinuousGroup X) (hU : U.IsUnitary)

/-- Canonical `ℂ`-linear equivalence identifying `(U.stoneGenerator hU).domain` with
`(U.toSemigroup.complexGenerator hU.isComplexLinear).domain`. -/
def stoneToComplexDomainEquiv :
    (U.stoneGenerator hU).domain ≃ₗ[ℂ]
      (U.toSemigroup.complexGenerator hU.isComplexLinear).domain :=
  LinearEquiv.ofEq _ _ (stoneGenerator_domain_eq_complexGenerator_domain U hU)

/-- Defining formula for `stoneToComplexDomainEquiv`. -/
theorem stoneToComplexDomainEquiv_def :
    stoneToComplexDomainEquiv U hU =
      LinearEquiv.ofEq _ _ (stoneGenerator_domain_eq_complexGenerator_domain U hU) := by
  rw [stoneToComplexDomainEquiv]

/-- `stoneToComplexDomainEquiv` preserves underlying Hilbert-space vectors. -/
@[simp, grind =]
theorem coe_stoneToComplexDomainEquiv (x : (U.stoneGenerator hU).domain) :
    (stoneToComplexDomainEquiv U hU x : X) = (x : X) := by
  rw [stoneToComplexDomainEquiv_def]; rfl

/-- The inverse of `stoneToComplexDomainEquiv` preserves underlying Hilbert-space vectors. -/
@[simp, grind =]
theorem coe_stoneToComplexDomainEquiv_symm
    (x : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain) :
    ((stoneToComplexDomainEquiv U hU).symm x : X) = (x : X) := by
  rw [stoneToComplexDomainEquiv_def]; rfl

/-- Canonical `ℂ`-linear equivalence identifying the complex generator domain of `U.reflect`
with that of `U`. -/
def reflectDomainEquiv :
    (U.reflect.toSemigroup.complexGenerator hU.reflect.isComplexLinear).domain ≃ₗ[ℂ]
      (U.toSemigroup.complexGenerator hU.isComplexLinear).domain :=
  LinearEquiv.ofEq _ _ (reflect_complexGenerator_domain_eq U hU)

/-- Defining formula for `reflectDomainEquiv`. -/
theorem reflectDomainEquiv_def :
    reflectDomainEquiv U hU = LinearEquiv.ofEq _ _ (reflect_complexGenerator_domain_eq U hU) := by
  rw [reflectDomainEquiv]

/-- `reflectDomainEquiv` preserves underlying Hilbert-space vectors. -/
@[simp, grind =]
theorem coe_reflectDomainEquiv
    (x : (U.reflect.toSemigroup.complexGenerator hU.reflect.isComplexLinear).domain) :
    (reflectDomainEquiv U hU x : X) = (x : X) := by rw [reflectDomainEquiv_def]; rfl

/-- The inverse of `reflectDomainEquiv` preserves underlying Hilbert-space vectors. -/
@[simp, grind =]
theorem coe_reflectDomainEquiv_symm
    (x : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain) :
    ((reflectDomainEquiv U hU).symm x : X) = (x : X) := by rw [reflectDomainEquiv_def]; rfl

/-- Transports an observation operator `C` on the complex generator domain of `U` to `U.reflect`. -/
def reflectObs (C : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →ₗ[ℂ] Y) :
    (U.reflect.toSemigroup.complexGenerator hU.reflect.isComplexLinear).domain →ₗ[ℂ] Y :=
  C.comp (reflectDomainEquiv U hU).toLinearMap

/-- Defining formula for `reflectObs`. -/
theorem reflectObs_def (C : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →ₗ[ℂ] Y) :
    reflectObs U hU C = C.comp (reflectDomainEquiv U hU).toLinearMap := by rw [reflectObs]

/-- Pointwise evaluation of `reflectObs`. -/
@[simp, grind =]
theorem reflectObs_apply (C : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →ₗ[ℂ] Y)
    (x : (U.reflect.toSemigroup.complexGenerator hU.reflect.isComplexLinear).domain) :
    reflectObs U hU C x = C (reflectDomainEquiv U hU x) := by rw [reflectObs_def]; rfl

/-- Transports `C` from `(U.toSemigroup.complexGenerator ...).domain` to
`(U.stoneGenerator hU).domain`. -/
def stoneObs (C : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →ₗ[ℂ] Y) :
    (U.stoneGenerator hU).domain →ₗ[ℂ] Y :=
  C.comp (stoneToComplexDomainEquiv U hU).toLinearMap

/-- Defining formula for `stoneObs`. -/
theorem stoneObs_def (C : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →ₗ[ℂ] Y) :
    stoneObs U hU C = C.comp (stoneToComplexDomainEquiv U hU).toLinearMap := by rw [stoneObs]

/-- Pointwise evaluation of `stoneObs`. -/
@[simp, grind =]
theorem stoneObs_apply (C : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →ₗ[ℂ] Y)
    (x : (U.stoneGenerator hU).domain) :
    stoneObs U hU C x = C (stoneToComplexDomainEquiv U hU x) := by rw [stoneObs_def]; rfl

/-- Two-sided unitary evolution `t ↦ U t x₀` (`t : ℝ`) bundled inside the complex generator
domain `(U.toSemigroup.complexGenerator hU.isComplexLinear).domain`. -/
def unitaryOrbit (x₀ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain) (t : ℝ) :
    (U.toSemigroup.complexGenerator hU.isComplexLinear).domain :=
  ⟨U t (x₀ : X), unitaryGroup_map_mem_complexGenerator_domain U hU x₀ t⟩

/-- Underlying vector coercion of `unitaryOrbit`. -/
@[simp, grind =]
theorem coe_unitaryOrbit (x₀ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain)
    (t : ℝ) : (unitaryOrbit U hU x₀ t : X) = U t (x₀ : X) := by rw [unitaryOrbit]

/-- Unapplied function unfolding of `unitaryOrbit`. -/
theorem unitaryOrbit_def (x₀ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain) :
    unitaryOrbit U hU x₀ = fun t ↦
      ⟨U t (x₀ : X), coe_unitaryOrbit U hU x₀ t ▸ (unitaryOrbit U hU x₀ t).property⟩ := by
  ext t; exact coe_unitaryOrbit U hU x₀ t

/-- At `t = 0`, `unitaryOrbit` returns `x₀`. -/
@[simp, grind =]
theorem unitaryOrbit_zero (x₀ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain) :
    unitaryOrbit U hU x₀ 0 = x₀ := by ext; simp

/-- Along `0`, `unitaryOrbit` vanishes for every `t : ℝ`. -/
@[simp, grind =]
theorem unitaryOrbit_zero_vec (t : ℝ) : unitaryOrbit U hU 0 t = 0 := by ext; simp

/-- Two-sided group law for `unitaryOrbit` (`s, t : ℝ`). -/
theorem unitaryOrbit_add (x₀ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain)
    (s t : ℝ) :
    unitaryOrbit U hU x₀ (s + t) = unitaryOrbit U hU (unitaryOrbit U hU x₀ t) s := by
  ext; rw [coe_unitaryOrbit, coe_unitaryOrbit, coe_unitaryOrbit, U.map_add_apply]

/-- Additivity of `unitaryOrbit` in the initial state. -/
theorem unitaryOrbit_add_vec
    (x₀ y₀ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain) (t : ℝ) :
    unitaryOrbit U hU (x₀ + y₀) t = unitaryOrbit U hU x₀ t + unitaryOrbit U hU y₀ t := by
  ext; simp [(U t).map_add]

/-- `ℂ`-linearity of `unitaryOrbit` in the initial state. -/
theorem unitaryOrbit_smul_vec (z : ℂ)
    (x₀ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain) (t : ℝ) :
    unitaryOrbit U hU (z • x₀) t = z • unitaryOrbit U hU x₀ t := by ext; simp [hU.map_smul]

/-- Every unitary orbit preserves norm for all `t : ℝ`. -/
theorem norm_unitaryOrbit (x₀ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain)
    (t : ℝ) : ‖(unitaryOrbit U hU x₀ t : X)‖ = ‖(x₀ : X)‖ := by simp [hU.norm_map]

/-- For `t ≥ 0`, `unitaryOrbit U hU x₀ t` agrees with `orbitInDomain` of `U.toSemigroup`. -/
theorem unitaryOrbit_eq_orbitInDomain_of_nonneg
    (x₀ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain) {t : ℝ} (ht : 0 ≤ t) :
    unitaryOrbit U hU x₀ t = orbitInDomain U.toSemigroup hU.isComplexLinear x₀ t := by
  ext; simp [U.toSemigroup_realOperator_of_nonneg ht]

/-- For `t ≥ 0`, the forward semigroup orbit of `U.reflect` evaluates `unitaryOrbit U hU x₀ (-t)`
on underlying vectors. -/
theorem reflect_orbitInDomain_coe_eq_unitaryOrbit_neg
    (x₀ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain) {t : ℝ} (ht : 0 ≤ t) :
    (orbitInDomain U.reflect.toSemigroup hU.reflect.isComplexLinear
      ((reflectDomainEquiv U hU).symm x₀) t : X) = (unitaryOrbit U hU x₀ (-t) : X) := by
  simp [U.reflect_toSemigroup_realOperator_of_nonneg ht]

/-- Commutation of `U.complexGenerator hU` with `unitaryOrbit` for all `t : ℝ`. -/
theorem complexGenerator_unitaryOrbit
    (x₀ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain) (t : ℝ) :
    U.complexGenerator hU
        ⟨(unitaryOrbit U hU x₀ t : X), by
          rw [U.complexGenerator_domain hU, U.complexDomain_def hU,
            ← U.toSemigroup.complexGenerator_domain hU.isComplexLinear]
          exact (unitaryOrbit U hU x₀ t).2⟩ =
      U t (U.complexGenerator hU
        ⟨(x₀ : X), by
          rw [U.complexGenerator_domain hU, U.complexDomain_def hU,
            ← U.toSemigroup.complexGenerator_domain hU.isComplexLinear]
          exact x₀.2⟩) := by
  have hx₀U : (x₀ : X) ∈ U.domain := by
    rw [← U.mem_complexDomain_iff hU, U.complexDomain_def hU,
      ← U.toSemigroup.complexGenerator_domain hU.isComplexLinear]; exact x₀.2
  rw [U.complexGenerator_apply hU, U.complexGenerator_apply hU]
  simpa only [coe_unitaryOrbit] using U.generator_map ⟨(x₀ : X), hx₀U⟩ t

/-- Commutation of the Stone generator `U.stoneGenerator hU` with `unitaryOrbit` for all
`t : ℝ`. -/
theorem stoneGenerator_unitaryOrbit
    (x₀ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain) (t : ℝ) :
    U.stoneGenerator hU
        ⟨(unitaryOrbit U hU x₀ t : X), by
          rw [stoneGenerator_domain_eq_complexGenerator_domain U hU]
          exact (unitaryOrbit U hU x₀ t).2⟩ =
      U t (U.stoneGenerator hU
        ⟨(x₀ : X), by
          rw [stoneGenerator_domain_eq_complexGenerator_domain U hU]; exact x₀.2⟩) := by
  rw [U.stoneGenerator_apply hU, U.stoneGenerator_apply hU,
    complexGenerator_unitaryOrbit U hU x₀ t, hU.map_smul]

/-- Invariance of `‖U.stoneGenerator hU (unitaryOrbit U hU x₀ t)‖` for all `t : ℝ`. -/
theorem norm_stoneGenerator_unitaryOrbit
    (x₀ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain) (t : ℝ) :
    ‖U.stoneGenerator hU
        ⟨(unitaryOrbit U hU x₀ t : X), by
          rw [stoneGenerator_domain_eq_complexGenerator_domain U hU]
          exact (unitaryOrbit U hU x₀ t).2⟩‖ =
      ‖U.stoneGenerator hU
        ⟨(x₀ : X), by
          rw [stoneGenerator_domain_eq_complexGenerator_domain U hU]; exact x₀.2⟩‖ := by
  rw [stoneGenerator_unitaryOrbit, hU.norm_map]

end GroupScoped

end DomainAndOrbits

/-! ### 2. Graph-Boundedness Transport and Bounded Observation Operators -/

section GraphBoundedAndBoundedObs

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

private lemma norm_complexGenerator_eq_norm_stoneGenerator (U : StronglyContinuousGroup X)
    (hU : U.IsUnitary) (x : (U.stoneGenerator hU).domain) :
    ‖(U.toSemigroup.complexGenerator hU.isComplexLinear) (stoneToComplexDomainEquiv U hU x)‖ =
      ‖U.stoneGenerator hU x‖ := by
  have hxC : (x : X) ∈ (U.complexGenerator hU).domain := by
    rw [U.complexGenerator_domain hU, ← U.stoneGenerator_domain hU]; exact x.2
  have hxS := (stoneToComplexDomainEquiv U hU x).2
  have h1 :
      (U.toSemigroup.complexGenerator hU.isComplexLinear) (stoneToComplexDomainEquiv U hU x) =
        U.complexGenerator hU ⟨(x : X), hxC⟩ := by
    rw [show stoneToComplexDomainEquiv U hU x = ⟨(x : X), hxS⟩ from
      Subtype.ext (coe_stoneToComplexDomainEquiv U hU x)]
    exact LinearPMap.congr_fun (U.complexGenerator_def hU).symm hxS hxC
  rw [h1, U.stoneGenerator_apply hU x, norm_smul, norm_neg, Complex.norm_I, one_mul]

/-- **Stone--complex graph-boundedness equivalence**: `stoneObs U hU C` is graph-bounded with
respect to `U.stoneGenerator hU` iff `C` is graph-bounded with respect to `U.complexGenerator`. -/
theorem isGraphBounded_stoneGenerator_iff (U : StronglyContinuousGroup X) (hU : U.IsUnitary)
    (C : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →ₗ[ℂ] Y) :
    IsGraphBounded (U.stoneGenerator hU) (stoneObs U hU C) ↔
      IsGraphBounded (U.toSemigroup.complexGenerator hU.isComplexLinear) C := by
  simp only [isGraphBounded_iff]
  refine exists_congr fun K ↦ and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx := h ((stoneToComplexDomainEquiv U hU).symm x)
    rw [stoneObs_apply, LinearEquiv.apply_symm_apply, coe_stoneToComplexDomainEquiv_symm,
      ← norm_complexGenerator_eq_norm_stoneGenerator U hU, LinearEquiv.apply_symm_apply] at hx
    exact hx
  · have hx := h (stoneToComplexDomainEquiv U hU x)
    rw [coe_stoneToComplexDomainEquiv, norm_complexGenerator_eq_norm_stoneGenerator U hU] at hx
    simpa only [stoneObs_apply] using hx

private lemma norm_reflect_complexGenerator_eq [CompleteSpace X] (U : StronglyContinuousGroup X)
    (hU : U.IsUnitary)
    (x : (U.reflect.toSemigroup.complexGenerator hU.reflect.isComplexLinear).domain) :
    ‖(U.reflect.toSemigroup.complexGenerator hU.reflect.isComplexLinear) x‖ =
      ‖(U.toSemigroup.complexGenerator hU.isComplexLinear) (reflectDomainEquiv U hU x)‖ := by
  have hx1 : (x : X) ∈ (U.reflect.complexGenerator hU.reflect).domain := by
    rw [U.reflect.complexGenerator_def hU.reflect]; exact x.2
  have hx2 : (x : X) ∈ (U.complexGenerator hU).domain := by
    rw [U.complexGenerator_def hU]; exact (reflectDomainEquiv U hU x).2
  have href_eq := LinearPMap.congr_fun (U.reflect.complexGenerator_def hU.reflect).symm x.2 hx1
  have hneg : U.reflect.complexGenerator hU.reflect = -U.complexGenerator hU := by
    rw [U.reflect.complexGenerator_def hU.reflect, U.complexGenerator_def hU]
    exact U.reflect_complexGenerator hU.isComplexLinear
  have hneg_app : U.reflect.complexGenerator hU.reflect ⟨(x : X), hx1⟩ =
      -(U.complexGenerator hU ⟨(x : X), hx2⟩) := by
    have hmem : (x : X) ∈ (-U.complexGenerator hU).domain := by
      rw [LinearPMap.neg_domain]; exact hx2
    rw [LinearPMap.congr_fun hneg hx1 hmem, LinearPMap.neg_apply]
  have hfwd_eq : (U.toSemigroup.complexGenerator hU.isComplexLinear) (reflectDomainEquiv U hU x) =
      U.complexGenerator hU ⟨(x : X), hx2⟩ := by
    rw [show reflectDomainEquiv U hU x = ⟨(x : X), (reflectDomainEquiv U hU x).2⟩ from
      Subtype.ext (coe_reflectDomainEquiv U hU x)]
    exact LinearPMap.congr_fun (U.complexGenerator_def hU).symm (reflectDomainEquiv U hU x).2 hx2
  rw [href_eq, hneg_app, hfwd_eq, norm_neg]

/-- **Time-reversal graph-boundedness equivalence**: `reflectObs U hU C` is graph-bounded for
`U.reflect` if and only if `C` is graph-bounded for `U`. -/
theorem isGraphBounded_reflect_iff [CompleteSpace X] (U : StronglyContinuousGroup X)
    (hU : U.IsUnitary)
    (C : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →ₗ[ℂ] Y) :
    IsGraphBounded
        (U.reflect.toSemigroup.complexGenerator hU.reflect.isComplexLinear) (reflectObs U hU C) ↔
      IsGraphBounded (U.toSemigroup.complexGenerator hU.isComplexLinear) C := by
  simp only [isGraphBounded_iff]
  refine exists_congr fun K ↦ and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx := h ((reflectDomainEquiv U hU).symm x)
    rw [reflectObs_apply, LinearEquiv.apply_symm_apply, coe_reflectDomainEquiv_symm,
      norm_reflect_complexGenerator_eq U hU, LinearEquiv.apply_symm_apply] at hx
    exact hx
  · have hx := h (reflectDomainEquiv U hU x)
    rw [coe_reflectDomainEquiv, ← norm_reflect_complexGenerator_eq U hU] at hx
    simpa only [reflectObs_apply] using hx

/-- Along any two-sided unitary orbit `unitaryOrbit U hU x₀ t`, a graph-bounded observation
satisfies the time-independent bound `‖C (unitaryOrbit U hU x₀ t)‖ ≤ K * (‖x₀‖ + ‖A_S x₀‖)`. -/
theorem isGraphBounded_unitaryOrbit_norm_le (U : StronglyContinuousGroup X) (hU : U.IsUnitary)
    {C : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →ₗ[ℂ] Y}
    {K : ℝ} (hK : ∀ x : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain,
      ‖C x‖ ≤ K * (‖(x : X)‖ + ‖U.toSemigroup.complexGenerator hU.isComplexLinear x‖))
    (x₀ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain) (t : ℝ) :
    ‖C (unitaryOrbit U hU x₀ t)‖ ≤
      K * (‖(x₀ : X)‖ + ‖U.stoneGenerator hU ⟨(x₀ : X), by
        rw [stoneGenerator_domain_eq_complexGenerator_domain U hU]; exact x₀.2⟩‖) := by
  have hstep := hK (unitaryOrbit U hU x₀ t)
  have h1 :
      U.toSemigroup.complexGenerator hU.isComplexLinear (unitaryOrbit U hU x₀ t) =
        U.toSemigroup.complexGenerator hU.isComplexLinear
          (stoneToComplexDomainEquiv U hU ⟨(unitaryOrbit U hU x₀ t : X), by
            rw [stoneGenerator_domain_eq_complexGenerator_domain U hU]
            exact (unitaryOrbit U hU x₀ t).2⟩) := by congr 1
  rw [h1, norm_complexGenerator_eq_norm_stoneGenerator U hU, norm_stoneGenerator_unitaryOrbit,
    norm_unitaryOrbit] at hstep
  exact hstep

/-- For any bounded operator `C₀ : X →L[ℂ] Y`, the induced domain observation satisfies the
explicit finite-horizon integral bound `∫ t in 0..t₀, ‖C (S(t) x₀)‖² ≤ t₀ * ‖C₀‖² * ‖x₀‖²`. -/
theorem boundedObs_intervalIntegral_le (U : StronglyContinuousGroup X) (hU : U.IsUnitary)
    (C₀ : X →L[ℂ] Y) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (x₀ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain) :
    let C : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →ₗ[ℂ] Y :=
      C₀.toLinearMap.comp (U.toSemigroup.complexGenerator hU.isComplexLinear).domain.subtype
    ∫ t in (0 : ℝ)..t₀, ‖C (orbitInDomain U.toSemigroup hU.isComplexLinear x₀ t)‖ ^ 2 ≤
      t₀ * ‖C₀‖ ^ 2 * ‖(x₀ : X)‖ ^ 2 := by
  intro C
  have hcongr : EqOn
      (fun t : ℝ ↦ ‖C (orbitInDomain U.toSemigroup hU.isComplexLinear x₀ t)‖ ^ 2)
      (fun t : ℝ ↦ ‖C₀ (U t (x₀ : X))‖ ^ 2) (uIcc 0 t₀) := fun t ht ↦ by
    rw [uIcc_of_le ht₀] at ht; dsimp only [C]
    rw [LinearMap.comp_apply, Submodule.coe_subtype, ContinuousLinearMap.coe_coe,
      coe_orbitInDomain, U.toSemigroup_realOperator_of_nonneg ht.1]
  have hcont : Continuous (fun t : ℝ ↦ ‖C₀ (U t (x₀ : X))‖ ^ 2) :=
    (C₀.continuous.comp (U.continuous_orbit (x₀ : X))).norm.pow 2
  have hmono : ∫ t in (0 : ℝ)..t₀, ‖C₀ (U t (x₀ : X))‖ ^ 2 ≤
      ∫ _ in (0 : ℝ)..t₀, (‖C₀‖ ^ 2 * ‖(x₀ : X)‖ ^ 2) := by
    refine intervalIntegral.integral_mono_on ht₀ (hcont.intervalIntegrable 0 t₀)
      intervalIntegrable_const fun t _ ↦ ?_
    have h1 := C₀.le_opNorm (U t (x₀ : X)); rw [hU.norm_map] at h1
    nlinarith [norm_nonneg (C₀ (U t (x₀ : X))), norm_nonneg C₀, norm_nonneg (x₀ : X)]
  rw [intervalIntegral.integral_congr hcongr]
  refine hmono.trans_eq ?_; simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

/-- **Bounded observation graph-boundedness and admissibility**: for any unitary $C_0$-group `U`
and bounded observation `C₀ : X →L[ℂ] Y`, the restricted operator `C` is graph-bounded (for both
`U.complexGenerator` and `U.stoneGenerator`) and finite-time admissible for both `U` and
`U.reflect`. -/
theorem boundedObs_isGraphBounded_admissible [CompleteSpace X]
    (U : StronglyContinuousGroup X) (hU : U.IsUnitary) (C₀ : X →L[ℂ] Y) :
    let C : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →ₗ[ℂ] Y :=
      C₀.toLinearMap.comp (U.toSemigroup.complexGenerator hU.isComplexLinear).domain.subtype
    IsGraphBounded (U.toSemigroup.complexGenerator hU.isComplexLinear) C ∧
      IsGraphBounded (U.stoneGenerator hU) (stoneObs U hU C) ∧
      IsAdmissibleObservationOperator U.toSemigroup hU.isComplexLinear C ∧
      IsAdmissibleObservationOperator
        U.reflect.toSemigroup hU.reflect.isComplexLinear (reflectObs U hU C) := by
  intro C
  have hgb := isGraphBounded_of_continuousLinearMap
    (U.toSemigroup.complexGenerator hU.isComplexLinear) C₀
  have hadm_fwd : IsAdmissibleObservationOperator U.toSemigroup hU.isComplexLinear C := by
    rw [isAdmissibleObservationOperator_iff_of_isGraphBounded hgb]
    refine ⟨1, one_pos, ‖C₀‖ ^ 2 + 1, by positivity, fun x₀ ↦ ?_⟩
    have hbd := boundedObs_intervalIntegral_le U hU C₀ zero_le_one x₀
    nlinarith [sq_nonneg ‖(x₀ : X)‖]
  have hadm_ref : IsAdmissibleObservationOperator
      U.reflect.toSemigroup hU.reflect.isComplexLinear (reflectObs U hU C) := by
    rw [isAdmissibleObservationOperator_iff_of_isGraphBounded
      ((isGraphBounded_reflect_iff U hU C).mpr hgb)]
    refine ⟨1, one_pos, ‖C₀‖ ^ 2 + 1, by positivity, fun x₀ ↦ ?_⟩
    let C' :
        (U.reflect.toSemigroup.complexGenerator hU.reflect.isComplexLinear).domain →ₗ[ℂ] Y :=
      C₀.toLinearMap.comp
        (U.reflect.toSemigroup.complexGenerator hU.reflect.isComplexLinear).domain.subtype
    rw [show reflectObs U hU C = C' from by ext y; simp [C, C']]
    have hbd := boundedObs_intervalIntegral_le U.reflect hU.reflect C₀ zero_le_one x₀
    nlinarith [sq_nonneg ‖(x₀ : X)‖]
  exact ⟨hgb, (isGraphBounded_stoneGenerator_iff U hU C).mpr hgb, hadm_fwd, hadm_ref⟩

end GraphBoundedAndBoundedObs

/-! ### 3. Unitary Time-Reversal Symmetry for Admissibility and Observability -/

section TimeReversal

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  (U : StronglyContinuousGroup X) (hU : U.IsUnitary)

private lemma reflect_orbitInDomain_sub_eq
    (x₀ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain) {t₀ s : ℝ}
    (hs0 : 0 ≤ s) (hst : s ≤ t₀) :
    reflectDomainEquiv U hU (orbitInDomain U.reflect.toSemigroup hU.reflect.isComplexLinear
        ((reflectDomainEquiv U hU).symm x₀) (t₀ - s)) =
      orbitInDomain U.toSemigroup hU.isComplexLinear (unitaryOrbit U hU x₀ (-t₀)) s := by
  ext
  rw [coe_reflectDomainEquiv, coe_orbitInDomain,
    U.reflect_toSemigroup_realOperator_of_nonneg (sub_nonneg.mpr hst),
    coe_reflectDomainEquiv_symm, coe_orbitInDomain,
    U.toSemigroup_realOperator_of_nonneg hs0, coe_unitaryOrbit, ← U.map_add_apply,
    show -(t₀ - s) = s + -t₀ by ring]

private lemma reflect_intervalIntegrable_iff
    (C : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →ₗ[ℂ] Y)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (x₀ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain) :
    IntervalIntegrable (fun t : ℝ ↦ ‖reflectObs U hU C (orbitInDomain U.reflect.toSemigroup
        hU.reflect.isComplexLinear ((reflectDomainEquiv U hU).symm x₀) t)‖ ^ 2) volume 0 t₀ ↔
      IntervalIntegrable (fun s : ℝ ↦ ‖C (orbitInDomain U.toSemigroup hU.isComplexLinear
        (unitaryOrbit U hU x₀ (-t₀)) s)‖ ^ 2) volume 0 t₀ := by
  let f : ℝ → ℝ := fun t ↦ ‖reflectObs U hU C (orbitInDomain U.reflect.toSemigroup
    hU.reflect.isComplexLinear ((reflectDomainEquiv U hU).symm x₀) t)‖ ^ 2
  let g : ℝ → ℝ := fun s ↦
    ‖C (orbitInDomain U.toSemigroup hU.isComplexLinear (unitaryOrbit U hU x₀ (-t₀)) s)‖ ^ 2
  have hcongr : EqOn (fun s : ℝ ↦ f (t₀ - s)) g (uIcc 0 t₀) := fun s hs ↦ by
    rw [uIcc_of_le ht₀] at hs; dsimp only [f, g]
    rw [reflectObs_apply, reflect_orbitInDomain_sub_eq U hU x₀ hs.1 hs.2]
  constructor
  · intro hf
    have hcomp := (hf.comp_sub_left t₀).symm
    rw [sub_zero, sub_self] at hcomp; exact hcomp.congr (hcongr.mono uIoc_subset_uIcc)
  · intro hg
    have hcomp := ((hg.congr (hcongr.symm.mono uIoc_subset_uIcc)).comp_sub_left t₀).symm
    rw [sub_zero, sub_self] at hcomp; simpa only [sub_sub_cancel] using hcomp

/-- **Time-reversal interval-integral identity**: for `t₀ ≥ 0`, integrating the reflected orbit of
`x₀` over `[0, t₀]` equals integrating the forward orbit of `U(-t₀) x₀` over `[0, t₀]`. -/
theorem unitaryGroup_reflect_intervalIntegral_eq
    (C : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →ₗ[ℂ] Y)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (x₀ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain) :
    ∫ t in (0 : ℝ)..t₀, ‖reflectObs U hU C (orbitInDomain U.reflect.toSemigroup
        hU.reflect.isComplexLinear ((reflectDomainEquiv U hU).symm x₀) t)‖ ^ 2 =
      ∫ s in (0 : ℝ)..t₀, ‖C (orbitInDomain U.toSemigroup hU.isComplexLinear
        (unitaryOrbit U hU x₀ (-t₀)) s)‖ ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ ‖reflectObs U hU C (orbitInDomain U.reflect.toSemigroup
    hU.reflect.isComplexLinear ((reflectDomainEquiv U hU).symm x₀) t)‖ ^ 2
  have h := (intervalIntegral.integral_comp_sub_left f t₀ (a := 0) (b := t₀)).symm
  rw [sub_zero, sub_self] at h; rw [h]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht₀] at hs; dsimp only [f]
  rw [reflectObs_apply, reflect_orbitInDomain_sub_eq U hU x₀ hs.1 hs.2]

private lemma orbitInDomain_shift_step
    (C : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →ₗ[ℂ] Y)
    (x₀ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (k : ℕ)
    (htail : IntervalIntegrable (fun s : ℝ ↦ ‖C (orbitInDomain U.toSemigroup hU.isComplexLinear
      (unitaryOrbit U hU x₀ ((k : ℝ) * t₀)) s)‖ ^ 2) volume 0 t₀) :
    IntervalIntegrable
        (fun t : ℝ ↦ ‖C (orbitInDomain U.toSemigroup hU.isComplexLinear x₀ t)‖ ^ 2)
        volume ((k : ℝ) * t₀) (((k + 1 : ℕ) : ℝ) * t₀) ∧
      ∫ t in ((k : ℝ) * t₀)..(((k + 1 : ℕ) : ℝ) * t₀),
          ‖C (orbitInDomain U.toSemigroup hU.isComplexLinear x₀ t)‖ ^ 2 =
        ∫ s in (0 : ℝ)..t₀, ‖C (orbitInDomain U.toSemigroup hU.isComplexLinear
          (unitaryOrbit U hU x₀ ((k : ℝ) * t₀)) s)‖ ^ 2 := by
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) * t₀ := by positivity
  let y₀ := unitaryOrbit U hU x₀ ((k : ℝ) * t₀)
  refine ⟨?_, ?_⟩
  · have hc := htail.comp_add_left (-((k : ℝ) * t₀))
    rw [show (0 : ℝ) - -((k : ℝ) * t₀) = (k : ℝ) * t₀ by ring,
      show t₀ - -((k : ℝ) * t₀) = ((k + 1 : ℕ) : ℝ) * t₀ by push_cast; ring] at hc
    refine hc.congr fun t ht ↦ ?_
    have ht' := uIoc_subset_uIcc ht; rw [uIcc_of_le (by push_cast; linarith)] at ht'
    have horb : orbitInDomain U.toSemigroup hU.isComplexLinear y₀ (-((k : ℝ) * t₀) + t) =
        orbitInDomain U.toSemigroup hU.isComplexLinear x₀ t := by
      ext; rw [coe_orbitInDomain, coe_orbitInDomain,
        U.toSemigroup_realOperator_of_nonneg (by linarith [ht'.1]),
        U.toSemigroup_realOperator_of_nonneg (hk_nn.trans ht'.1),
        coe_unitaryOrbit, ← U.map_add_apply, neg_add_cancel_comm]
    rw [horb]
  · have hcomp := intervalIntegral.integral_comp_add_left
      (fun s ↦ ‖C (orbitInDomain U.toSemigroup hU.isComplexLinear x₀ s)‖ ^ 2)
      ((k : ℝ) * t₀) (a := (0 : ℝ)) (b := t₀)
    rw [add_zero, show (k : ℝ) * t₀ + t₀ = ((k + 1 : ℕ) : ℝ) * t₀ by push_cast; ring] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht₀] at hs
    have horb : orbitInDomain U.toSemigroup hU.isComplexLinear x₀ ((k : ℝ) * t₀ + s) =
        orbitInDomain U.toSemigroup hU.isComplexLinear y₀ s := by
      ext; rw [coe_orbitInDomain, coe_orbitInDomain,
        U.toSemigroup_realOperator_of_nonneg (add_nonneg hk_nn hs.1),
        U.toSemigroup_realOperator_of_nonneg hs.1,
        coe_unitaryOrbit, add_comm ((k : ℝ) * t₀) s, U.map_add_apply]
    rw [horb]

/-- Propagates finite-time admissibility of a unitary $C_0$-group from one horizon `t₀ > 0` to
every positive horizon `T > 0`. -/
theorem unitaryGroup_admissible_forall_pos_bound
    {C : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →ₗ[ℂ] Y}
    (hadm : IsAdmissibleObservationOperator U.toSemigroup hU.isComplexLinear C)
    {T : ℝ} (hT : 0 < T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x₀ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain,
      IntervalIntegrable (fun t : ℝ ↦ ‖C (orbitInDomain U.toSemigroup hU.isComplexLinear x₀ t)‖ ^ 2)
        volume 0 T ∧
      ∫ t in (0 : ℝ)..T, ‖C (orbitInDomain U.toSemigroup hU.isComplexLinear x₀ t)‖ ^ 2 ≤
        K * ‖(x₀ : X)‖ ^ 2 := by
  obtain ⟨t₀, ht₀, m, _, hbd₀⟩ := (isAdmissibleObservationOperator_iff _ _ _).mp hadm
  obtain ⟨N, hN⟩ := exists_nat_gt (T / t₀)
  have hTN : T ≤ (N : ℝ) * t₀ := by
    have hmul := mul_lt_mul_of_pos_right hN ht₀
    rw [div_mul_cancel₀ _ ht₀.ne'] at hmul; exact hmul.le
  have hstep : ∀ (n : ℕ) (x₀ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain),
      IntervalIntegrable
          (fun t : ℝ ↦ ‖C (orbitInDomain U.toSemigroup hU.isComplexLinear x₀ t)‖ ^ 2)
          volume 0 ((n : ℝ) * t₀) ∧
        ∫ t in (0 : ℝ)..((n : ℝ) * t₀),
            ‖C (orbitInDomain U.toSemigroup hU.isComplexLinear x₀ t)‖ ^ 2 ≤
          (n : ℝ) * m * ‖(x₀ : X)‖ ^ 2 := by
    intro n; induction n with
    | zero => intro x₀; simp
    | succ k ih =>
        intro x₀
        let y₀ := unitaryOrbit U hU x₀ ((k : ℝ) * t₀)
        have htail := hbd₀ y₀
        have hsh := orbitInDomain_shift_step U hU C x₀ ht₀.le k htail.1
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (ih x₀).1 hsh.1
        have htail_bd := htail.2; rw [norm_unitaryOrbit] at htail_bd
        refine ⟨(ih x₀).1.trans hsh.1, ?_⟩
        rw [← hsplit, hsh.2]
        calc
          _ ≤ (k : ℝ) * m * ‖(x₀ : X)‖ ^ 2 + m * ‖(x₀ : X)‖ ^ 2 := add_le_add (ih x₀).2 htail_bd
          _ = ((k + 1 : ℕ) : ℝ) * m * ‖(x₀ : X)‖ ^ 2 := by push_cast; ring
  refine ⟨(N : ℝ) * m, by positivity, fun x₀ ↦ ?_⟩
  have hNstep := hstep N x₀
  have hsub : uIcc (0 : ℝ) T ⊆ uIcc 0 ((N : ℝ) * t₀) := by
    rw [uIcc_of_le hT.le, uIcc_of_le (by positivity)]; exact Icc_subset_Icc le_rfl hTN
  exact ⟨hNstep.1.mono_set hsub,
    (intervalIntegral.integral_mono_interval le_rfl hT.le hTN
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hNstep.1).trans hNstep.2⟩

/-- **Forward/backward observability symmetry under unitary time reversal**: for every unitary
$C_0$-group `U` and observation operator `C`, both finite-time admissibility and finite-time exact
observability are preserved identically by time reversal `U ↦ U.reflect`. -/
theorem unitaryGroup_admissibleObs_timeReversal
    (C : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →ₗ[ℂ] Y) :
    (IsAdmissibleObservationOperator
        U.reflect.toSemigroup hU.reflect.isComplexLinear (reflectObs U hU C) ↔
      IsAdmissibleObservationOperator U.toSemigroup hU.isComplexLinear C) ∧
      (IsExactObservableFiniteTime
        U.reflect.toSemigroup hU.reflect.isComplexLinear (reflectObs U hU C) ↔
      IsExactObservableFiniteTime U.toSemigroup hU.isComplexLinear C) := by
  constructor
  · simp only [isAdmissibleObservationOperator_iff]
    refine exists_congr fun t₀ ↦ and_congr_right fun ht₀ ↦
      exists_congr fun m ↦ and_congr_right fun _ ↦ ⟨fun h x₀ ↦ ?_, fun h x₀ ↦ ?_⟩
    · let y₀ := unitaryOrbit U hU x₀ t₀
      have hy_int := (h ((reflectDomainEquiv U hU).symm y₀)).1
      have hy_bd := (h ((reflectDomainEquiv U hU).symm y₀)).2
      rw [reflect_intervalIntegrable_iff U hU C ht₀.le y₀] at hy_int
      rw [unitaryGroup_reflect_intervalIntegral_eq U hU C ht₀.le y₀,
        coe_reflectDomainEquiv_symm, norm_unitaryOrbit] at hy_bd
      have hback : unitaryOrbit U hU y₀ (-t₀) = x₀ := by ext; simp [y₀, ← U.map_add_apply]
      rw [hback] at hy_int hy_bd; exact ⟨hy_int, hy_bd⟩
    · let x₀' := reflectDomainEquiv U hU x₀
      have hsub : ((reflectDomainEquiv U hU).symm x₀') = x₀ :=
        LinearEquiv.symm_apply_apply _ _
      have hy := h (unitaryOrbit U hU x₀' (-t₀))
      have hint := (reflect_intervalIntegrable_iff U hU C ht₀.le x₀').mpr hy.1
      have hbd := hy.2
      rw [← unitaryGroup_reflect_intervalIntegral_eq U hU C ht₀.le x₀',
        norm_unitaryOrbit, hsub, coe_reflectDomainEquiv] at hbd
      rw [hsub] at hint; exact ⟨hint, hbd⟩
  · simp only [isExactObservableFiniteTime_iff]
    refine exists_congr fun t₀ ↦ and_congr_right fun ht₀ ↦
      exists_congr fun δ ↦ and_congr_right fun _ ↦ ⟨fun h x₀ ↦ ?_, fun h x₀ ↦ ?_⟩
    · let y₀ := unitaryOrbit U hU x₀ t₀
      have hy := h ((reflectDomainEquiv U hU).symm y₀)
      rw [unitaryGroup_reflect_intervalIntegral_eq U hU C ht₀.le y₀,
        coe_reflectDomainEquiv_symm, norm_unitaryOrbit] at hy
      have hback : unitaryOrbit U hU y₀ (-t₀) = x₀ := by ext; simp [y₀, ← U.map_add_apply]
      rwa [hback] at hy
    · let x₀' := reflectDomainEquiv U hU x₀
      have hsub : ((reflectDomainEquiv U hU).symm x₀') = x₀ :=
        LinearEquiv.symm_apply_apply _ _
      have hy := h (unitaryOrbit U hU x₀' (-t₀))
      rw [← unitaryGroup_reflect_intervalIntegral_eq U hU C ht₀.le x₀',
        norm_unitaryOrbit, hsub, coe_reflectDomainEquiv] at hy
      exact hy

/-- **Time-reversal symmetry for infinite-time admissibility**: for a complete space `X` and a
graph-bounded observation `C`, infinite-time admissibility for `U.reflect` is equivalent to
infinite-time admissibility for `U`. -/
theorem unitaryGroup_infiniteAdmissible_timeReversal [CompleteSpace X]
    {C : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →ₗ[ℂ] Y}
    (hC : IsGraphBounded (U.toSemigroup.complexGenerator hU.isComplexLinear) C) :
    IsInfiniteTimeAdmissibleObservationOperator
        U.reflect.toSemigroup hU.reflect.isComplexLinear (reflectObs U hU C) ↔
      IsInfiniteTimeAdmissibleObservationOperator U.toSemigroup hU.isComplexLinear C := by
  have hC_ref := (isGraphBounded_reflect_iff U hU C).mpr hC
  rw [isInfiniteTimeAdmissibleObservationOperator_iff_forall_intervalIntegral_le hC_ref,
    isInfiniteTimeAdmissibleObservationOperator_iff_forall_intervalIntegral_le hC]
  refine exists_congr fun m ↦ and_congr_right fun _ ↦ ⟨fun h x₀ t₀ ht₀ ↦ ?_, fun h x₀ t₀ ht₀ ↦ ?_⟩
  · let y₀ := unitaryOrbit U hU x₀ t₀
    have hy := h ((reflectDomainEquiv U hU).symm y₀) t₀ ht₀
    rw [unitaryGroup_reflect_intervalIntegral_eq U hU C ht₀.le y₀,
      coe_reflectDomainEquiv_symm, norm_unitaryOrbit] at hy
    have hback : unitaryOrbit U hU y₀ (-t₀) = x₀ := by ext; simp [y₀, ← U.map_add_apply]
    rwa [hback] at hy
  · let x₀' := reflectDomainEquiv U hU x₀
    have hsub : ((reflectDomainEquiv U hU).symm x₀') = x₀ :=
      LinearEquiv.symm_apply_apply _ _
    have hy := h (unitaryOrbit U hU x₀' (-t₀)) t₀ ht₀
    rw [← unitaryGroup_reflect_intervalIntegral_eq U hU C ht₀.le x₀',
      norm_unitaryOrbit, hsub, coe_reflectDomainEquiv] at hy
    exact hy

end TimeReversal

/-! ### 4. Observation Map, Self-Adjoint Observability Gramian, and Spectral Bridge -/

section GramianAndSpectral

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

private lemma memLp_orbitInDomain_Ioc [CompleteSpace X] (U : StronglyContinuousGroup X)
    (hU : U.IsUnitary) (C : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →ₗ[ℂ] Y)
    (hC : IsGraphBounded (U.toSemigroup.complexGenerator hU.isComplexLinear) C) (T : ℝ)
    (x₀ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain) :
    MemLp (fun t : ℝ ↦ C (orbitInDomain U.toSemigroup hU.isComplexLinear x₀ t)) 2
      ((volume : Measure ℝ).restrict (Ioc 0 T)) := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 T)) := ⟨by simp⟩
  have hcont := hC.continuous_comp_orbitInDomain x₀
  exact MemLp.of_bound hcont.aestronglyMeasurable
    (sSup ((fun t ↦ ‖C (orbitInDomain U.toSemigroup hU.isComplexLinear x₀ t)‖) '' Icc 0 T))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
      le_csSup (isCompact_Icc.image hcont.norm).bddAbove ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩)

private lemma lp_norm_sq_eq_intervalIntegral [CompleteSpace X]
    (U : StronglyContinuousGroup X) (hU : U.IsUnitary)
    (C : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →ₗ[ℂ] Y)
    (hC : IsGraphBounded (U.toSemigroup.complexGenerator hU.isComplexLinear) C)
    {T : ℝ} (hT : 0 < T) (x₀ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain) :
    let f : ℝ → Y := fun t ↦ C (orbitInDomain U.toSemigroup hU.isComplexLinear x₀ t)
    ‖(memLp_orbitInDomain_Ioc U hU C hC T x₀).toLp f‖ ^ 2 = ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 := by
  intro f
  set μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioc 0 T)
  set hmem := memLp_orbitInDomain_Ioc U hU C hC T x₀
  have hnorm_sq : ‖hmem.toLp f‖ ^ 2 = ∫ t, ‖(hmem.toLp f : ℝ → Y) t‖ ^ 2 ∂μ := by
    have h1 : (‖hmem.toLp f‖ : ℂ) ^ 2 =
        ∫ t, ⟪(hmem.toLp f : ℝ → Y) t, (hmem.toLp f : ℝ → Y) t⟫_ℂ ∂μ := by
      rw [← L2.inner_def, inner_self_eq_norm_sq_to_K]; rfl
    have h2 : ‖hmem.toLp f‖ ^ 2 =
        RCLike.re (∫ t, ⟪(hmem.toLp f : ℝ → Y) t, (hmem.toLp f : ℝ → Y) t⟫_ℂ ∂μ) := by
      have hre := congrArg Complex.re h1
      rwa [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [h2, ← integral_re (L2.integrable_inner _ _)]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [inner_self_eq_norm_sq_to_K]
    change (Complex.ofReal (‖(hmem.toLp f : ℝ → Y) t‖) ^ 2).re = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hnorm_sq, intervalIntegral.integral_of_le hT.le]
  exact integral_congr_ae (hmem.coeFn_toLp.mono fun t ht ↦ by dsimp only; rw [ht])

section GramianCore

variable [CompleteSpace X] [CompleteSpace Y]
  (U : StronglyContinuousGroup X) (hU : U.IsUnitary)
  (C : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →ₗ[ℂ] Y)
  (hC : IsGraphBounded (U.toSemigroup.complexGenerator hU.isComplexLinear) C)
  (hadm : IsAdmissibleObservationOperator U.toSemigroup hU.isComplexLinear C)

/-- Continuous finite-time observation operator `Ψ_T : X →L[ℂ] L²((0, T]; Y)` extending
`x₀ ↦ (t ↦ C (U(t) x₀))` from the dense complex generator domain to all of `X`. -/
def unitaryObsMap (T : ℝ) (hT : 0 < T) :
    X →L[ℂ] Lp Y 2 ((volume : Measure ℝ).restrict (Ioc 0 T)) :=
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  let fdom : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain → ℝ → Y :=
    fun x₀ t ↦ C (orbitInDomain U.toSemigroup hU.isComplexLinear x₀ t)
  have hf_mem := memLp_orbitInDomain_Ioc U hU C hC T
  have hbd_ex := unitaryGroup_admissible_forall_pos_bound U hU hadm hT
  let K : ℝ := hbd_ex.choose
  have hK : 0 ≤ K ∧ ∀ x₀, ∫ t in (0 : ℝ)..T, ‖fdom x₀ t‖ ^ 2 ≤ K * ‖(x₀ : X)‖ ^ 2 :=
    ⟨hbd_ex.choose_spec.1, fun x₀ ↦ (hbd_ex.choose_spec.2 x₀).2⟩
  let φ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →ₗ[ℂ] Lp Y 2 μ :=
    { toFun := fun x₀ ↦ (hf_mem x₀).toLp (fdom x₀)
      map_add' := fun x₀ y₀ ↦ by
        apply Lp.ext
        filter_upwards [(hf_mem (x₀ + y₀)).coeFn_toLp,
          Lp.coeFn_add ((hf_mem x₀).toLp (fdom x₀)) ((hf_mem y₀).toLp (fdom y₀)),
          (hf_mem x₀).coeFn_toLp, (hf_mem y₀).coeFn_toLp] with t ht1 ht2 htx hty
        rw [ht1, ht2, Pi.add_apply, htx, hty]
        simp [orbitInDomain_add_vec, C.map_add]
      map_smul' := fun c x₀ ↦ by
        apply Lp.ext
        filter_upwards [(hf_mem (c • x₀)).coeFn_toLp,
          Lp.coeFn_smul c ((hf_mem x₀).toLp (fdom x₀)), (hf_mem x₀).coeFn_toLp] with t ht1 ht2 htx
        dsimp only [RingHom.id_apply]; rw [ht1, ht2, Pi.smul_apply, htx]
        simp [orbitInDomain_smul_vec, C.map_smul] }
  let φCLM : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →L[ℂ] Lp Y 2 μ :=
    φ.mkContinuous (Real.sqrt K) fun x₀ ↦ by
      have hsq : ‖φ x₀‖ ^ 2 ≤ K * ‖(x₀ : X)‖ ^ 2 := by
        have heq := lp_norm_sq_eq_intervalIntegral U hU C hC hT x₀
        dsimp only at heq
        exact (show ‖φ x₀‖ ^ 2 = ∫ t in (0 : ℝ)..T, ‖fdom x₀ t‖ ^ 2 from heq).trans_le (hK.2 x₀)
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
        (by rw [mul_pow, Real.sq_sqrt hK.1]; exact hsq)
  φCLM.extend (U.toSemigroup.complexGenerator hU.isComplexLinear).domain.subtypeL

/-- On the complex generator domain, `‖unitaryObsMap ... x₀‖^2` equals the `L²(0..T)` output
integral `∫ t in 0..T, ‖C (orbitInDomain U x₀ t)‖^2`. -/
theorem norm_sq_unitaryObsMap_domain (T : ℝ) (hT : 0 < T)
    (x₀ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain) :
    ‖unitaryObsMap U hU C hC hadm T hT (x₀ : X)‖ ^ 2 =
      ∫ t in (0 : ℝ)..T, ‖C (orbitInDomain U.toSemigroup hU.isComplexLinear x₀ t)‖ ^ 2 := by
  have hext : unitaryObsMap U hU C hC hadm T hT (x₀ : X) =
      (memLp_orbitInDomain_Ioc U hU C hC T x₀).toLp _ := by
    rw [unitaryObsMap]
    exact ContinuousLinearMap.extend_eq _ (complexGenerator_domain_dense U hU).denseRange_val
      isUniformEmbedding_subtype_val.isUniformInducing x₀
  rw [hext]; exact lp_norm_sq_eq_intervalIntegral U hU C hC hT x₀

/-- Finite-time **observability Gramian** `𝒢_T = Ψ_T^* ∘ Ψ_T : X →L[ℂ] X` associated with a
unitary $C_0$-group `U` and a graph-bounded admissible observation `C`. -/
def unitaryObsGramian (T : ℝ) (hT : 0 < T) : X →L[ℂ] X :=
  (unitaryObsMap U hU C hC hadm T hT).adjoint.comp (unitaryObsMap U hU C hC hadm T hT)

/-- Defining formula for `unitaryObsGramian`. -/
theorem unitaryObsGramian_def (T : ℝ) (hT : 0 < T) :
    unitaryObsGramian U hU C hC hadm T hT =
      (unitaryObsMap U hU C hC hadm T hT).adjoint.comp (unitaryObsMap U hU C hC hadm T hT) := by
  rw [unitaryObsGramian]

/-- `unitaryObsGramian` is a bounded self-adjoint operator on `X`. -/
theorem isSelfAdjoint_unitaryObsGramian (T : ℝ) (hT : 0 < T) :
    IsSelfAdjoint (unitaryObsGramian U hU C hC hadm T hT) := by
  rw [unitaryObsGramian_def, ContinuousLinearMap.isSelfAdjoint_iff']; simp

/-- Quadratic form identity `⟪x, 𝒢_T x⟫_ℂ = ‖Ψ_T x‖²` for `unitaryObsGramian`. -/
theorem inner_unitaryObsGramian_self (T : ℝ) (hT : 0 < T) (x : X) :
    ⟪x, unitaryObsGramian U hU C hC hadm T hT x⟫_ℂ =
      ((‖unitaryObsMap U hU C hC hadm T hT x‖ ^ 2 : ℝ) : ℂ) := by
  rw [unitaryObsGramian_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

/-- On the complex generator domain, `(⟪x₀, 𝒢_T x₀⟫_ℂ).re` equals `∫ t in 0..T, ‖C (U(t) x₀)‖²`. -/
theorem re_inner_unitaryObsGramian_self_domain (T : ℝ) (hT : 0 < T)
    (x₀ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain) :
    (⟪(x₀ : X), unitaryObsGramian U hU C hC hadm T hT (x₀ : X)⟫_ℂ).re =
      ∫ t in (0 : ℝ)..T, ‖C (orbitInDomain U.toSemigroup hU.isComplexLinear x₀ t)‖ ^ 2 := by
  rw [inner_unitaryObsGramian_self, Complex.ofReal_re, norm_sq_unitaryObsMap_domain]

/-- **Time-reversal conjugation of the observability Gramian**: for every `x : X`, the quadratic
form of the reflected Gramian `𝒢_T^{rev}` at `x` equals the quadratic form of `𝒢_T` at
`U (-T) x`. -/
theorem re_inner_unitaryObsGramian_reflect (T : ℝ) (hT : 0 < T) (x : X) :
    let hC_ref := (isGraphBounded_reflect_iff U hU C).mpr hC
    let hadm_ref := (unitaryGroup_admissibleObs_timeReversal U hU C).1.mpr hadm
    (⟪x, unitaryObsGramian U.reflect hU.reflect (reflectObs U hU C)
        hC_ref hadm_ref T hT x⟫_ℂ).re =
      (⟪U (-T) x, unitaryObsGramian U hU C hC hadm T hT (U (-T) x)⟫_ℂ).re := by
  intro hC_ref hadm_ref
  let G_ref := unitaryObsGramian U.reflect hU.reflect (reflectObs U hU C) hC_ref hadm_ref T hT
  let G_fwd := unitaryObsGramian U hU C hC hadm T hT
  have heq_dom : ∀ x₀ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain,
      (⟪(x₀ : X), G_ref (x₀ : X)⟫_ℂ).re =
        (⟪U (-T) (x₀ : X), G_fwd (U (-T) (x₀ : X))⟫_ℂ).re := fun x₀ ↦ by
    have h1 := re_inner_unitaryObsGramian_self_domain U.reflect hU.reflect (reflectObs U hU C)
      hC_ref hadm_ref T hT ((reflectDomainEquiv U hU).symm x₀)
    have h2 := re_inner_unitaryObsGramian_self_domain U hU C hC hadm T hT
      (unitaryOrbit U hU x₀ (-T))
    rw [coe_reflectDomainEquiv_symm] at h1; rw [coe_unitaryOrbit] at h2
    rw [h1, h2]; exact unitaryGroup_reflect_intervalIntegral_eq U hU C hT.le x₀
  have hcl : IsClosed
      {w : X | (⟪w, G_ref w⟫_ℂ).re = (⟪U (-T) w, G_fwd (U (-T) w)⟫_ℂ).re} :=
    isClosed_eq (Complex.continuous_re.comp (continuous_id.inner G_ref.continuous))
      (Complex.continuous_re.comp
        ((U (-T)).continuous.inner (G_fwd.continuous.comp (U (-T)).continuous)))
  exact closure_minimal (fun w hw ↦ heq_dom ⟨w, hw⟩) hcl (complexGenerator_domain_dense U hU x)

/-- **Gramian coercivity equivalence for exact observability of unitary groups**: for a unitary
$C_0$-group `U` and a graph-bounded admissible observation `C`, finite-time exact observability
holds iff there exist `T > 0` and `δ > 0` such that both `𝒢_T` and `𝒢_T^{rev}` satisfy
`δ * ‖x‖² ≤ re ⟪x, 𝒢_T x⟫`. -/
theorem exactObservable_unitaryGroup_gramianLower :
    let hC_ref := (isGraphBounded_reflect_iff U hU C).mpr hC
    let hadm_ref := (unitaryGroup_admissibleObs_timeReversal U hU C).1.mpr hadm
    IsExactObservableFiniteTime U.toSemigroup hU.isComplexLinear C ↔
      ∃ (T : ℝ) (hT : 0 < T) (δ : ℝ), 0 < δ ∧
        (∀ x : X, δ * ‖x‖ ^ 2 ≤ (⟪x, unitaryObsGramian U hU C hC hadm T hT x⟫_ℂ).re) ∧
        (∀ x : X,
          δ * ‖x‖ ^ 2 ≤
            (⟪x, unitaryObsGramian U.reflect hU.reflect (reflectObs U hU C)
              hC_ref hadm_ref T hT x⟫_ℂ).re) := by
  intro hC_ref hadm_ref
  constructor
  · intro hex
    obtain ⟨T, hT, δ, hδ, hbd⟩ := (isExactObservableFiniteTime_iff _ _ _).mp hex
    have hcl : IsClosed {w : X | δ * ‖w‖ ^ 2 ≤
        (⟪w, unitaryObsGramian U hU C hC hadm T hT w⟫_ℂ).re} :=
      isClosed_le (continuous_const.mul (continuous_norm.pow 2))
        (Complex.continuous_re.comp
          (continuous_id.inner (unitaryObsGramian U hU C hC hadm T hT).continuous))
    have hlow : ∀ w : X,
        δ * ‖w‖ ^ 2 ≤ (⟪w, unitaryObsGramian U hU C hC hadm T hT w⟫_ℂ).re := by
      refine fun w ↦ closure_minimal (fun u hu ↦ ?_) hcl (complexGenerator_domain_dense U hU w)
      have hdom := hbd ⟨u, hu⟩
      rwa [← re_inner_unitaryObsGramian_self_domain U hU C hC hadm T hT ⟨u, hu⟩] at hdom
    refine ⟨T, hT, δ, hδ, hlow, fun x ↦ ?_⟩
    rw [re_inner_unitaryObsGramian_reflect U hU C hC hadm T hT x]
    simpa only [hU.norm_map] using hlow (U (-T) x)
  · rintro ⟨T, hT, δ, hδ, hlow, _⟩
    rw [isExactObservableFiniteTime_iff]
    refine ⟨T, hT, δ, hδ, fun x₀ ↦ ?_⟩
    rw [← re_inner_unitaryObsGramian_self_domain U hU C hC hadm T hT x₀]; exact hlow (x₀ : X)

end GramianCore

/-- **Unitary infinite-time admissibility vs. finite-time exact observability dichotomy**: on any
nontrivial complex Hilbert space `X`, no unitary $C_0$-group `U` can be simultaneously finite-time
exactly observable and infinite-time admissible. -/
theorem unitaryGroup_not_infiniteTimeAdmissible_of_isExactObservableFiniteTime
    [CompleteSpace X] [Nontrivial X] (U : StronglyContinuousGroup X) (hU : U.IsUnitary)
    (C : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →ₗ[ℂ] Y)
    (hC : IsGraphBounded (U.toSemigroup.complexGenerator hU.isComplexLinear) C)
    (hex : IsExactObservableFiniteTime U.toSemigroup hU.isComplexLinear C) :
    ¬ IsInfiniteTimeAdmissibleObservationOperator U.toSemigroup hU.isComplexLinear C := by
  intro hadm_inf
  obtain ⟨t₀, ht₀, δ, hδ, hex_bd⟩ := (isExactObservableFiniteTime_iff _ _ _).mp hex
  obtain ⟨m, _, hinf_bd⟩ :=
    (isInfiniteTimeAdmissibleObservationOperator_iff_forall_intervalIntegral_le hC).mp hadm_inf
  have hex_dom : ∃ x₀ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain,
      (x₀ : X) ≠ 0 := by
    by_contra! hzero
    exact (exists_ne (0 : X)).elim fun y hy ↦ hy (closure_minimal
      (fun x hx ↦ hzero ⟨x, hx⟩) isClosed_singleton (complexGenerator_domain_dense U hU y))
  obtain ⟨x₀, hx₀⟩ := hex_dom
  have hnorm_pos : 0 < ‖(x₀ : X)‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx₀)
  have hlower_n : ∀ n : ℕ, (n : ℝ) * δ * ‖(x₀ : X)‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..((n : ℝ) * t₀),
        ‖C (orbitInDomain U.toSemigroup hU.isComplexLinear x₀ t)‖ ^ 2 := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
        let y₀ := unitaryOrbit U hU x₀ ((k : ℝ) * t₀)
        have hcont := hC.continuous_norm_sq_comp_orbitInDomain x₀
        have hsh := orbitInDomain_shift_step U hU C x₀ ht₀.le k
          (hC.intervalIntegrable_norm_sq_comp_orbitInDomain y₀ 0 t₀)
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (μ := volume) 0 ((k : ℝ) * t₀)) hsh.1
        have hy_bd := hex_bd y₀; rw [norm_unitaryOrbit] at hy_bd
        rw [← hsplit, hsh.2]
        calc
          ((k + 1 : ℕ) : ℝ) * δ * ‖(x₀ : X)‖ ^ 2
              = (k : ℝ) * δ * ‖(x₀ : X)‖ ^ 2 + δ * ‖(x₀ : X)‖ ^ 2 := by push_cast; ring
          _ ≤ _ := add_le_add ih hy_bd
  obtain ⟨N, hN⟩ := exists_nat_gt (m / δ)
  have hN_le : ((N + 1 : ℕ) : ℝ) * δ ≤ m := le_of_mul_le_mul_right
    ((hlower_n (N + 1)).trans (hinf_bd x₀ (((N + 1 : ℕ) : ℝ) * t₀) (by positivity))) hnorm_pos
  have hm_lt : m < (N : ℝ) * δ := by
    have := mul_lt_mul_of_pos_right hN hδ; rwa [div_mul_cancel₀ _ hδ.ne'] at this
  have hlt : (N : ℝ) * δ < ((N + 1 : ℕ) : ℝ) * δ := by
    nlinarith [show (N : ℝ) < ((N + 1 : ℕ) : ℝ) by exact_mod_cast Nat.lt_succ_self N]
  linarith

/-- On any nontrivial complex Hilbert space `X`, a unitary $C_0$-group is never strongly
stable. -/
theorem unitaryGroup_not_isStronglyStable [Nontrivial X] (U : StronglyContinuousGroup X)
    (hU : U.IsUnitary) : ¬ U.toSemigroup.IsStronglyStable := by
  intro hstab; obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hconst : (fun t : ℝ ↦ ‖U.toSemigroup.realOperator t x‖) =ᶠ[atTop] fun _ ↦ ‖x‖ :=
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
      dsimp only; rw [U.toSemigroup_realOperator_of_nonneg ht, hU.norm_map]
  have htend := (hstab x).norm
  rw [norm_zero] at htend
  exact hx (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds (htend.congr' hconst)))

/-- **Orthogonal Stone decomposition of the resolvent residual**: for every `s : ℂ` and
`x` in the complex generator domain of a unitary $C_0$-group `U`,
`‖s • x - A_C x‖² = (Re s)² ‖x‖² + ‖(Im s) • x - A_S x‖²`. -/
theorem norm_sq_sub_complexGenerator_eq [CompleteSpace X] (U : StronglyContinuousGroup X)
    (hU : U.IsUnitary) (s : ℂ)
    (x : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain) :
    ‖s • (x : X) - U.toSemigroup.complexGenerator hU.isComplexLinear x‖ ^ 2 =
      s.re ^ 2 * ‖(x : X)‖ ^ 2 +
        ‖s.im • (x : X) -
          U.stoneGenerator hU ((stoneToComplexDomainEquiv U hU).symm x)‖ ^ 2 := by
  let xS := (stoneToComplexDomainEquiv U hU).symm x
  let v : X := (s.im : ℂ) • (x : X) - U.stoneGenerator hU xS
  have hxC : (x : X) ∈ (U.complexGenerator hU).domain := by
    rw [U.complexGenerator_domain hU, U.complexDomain_def hU,
      ← U.toSemigroup.complexGenerator_domain hU.isComplexLinear]; exact x.2
  have hAC : U.toSemigroup.complexGenerator hU.isComplexLinear x =
      Complex.I • U.stoneGenerator hU xS := by
    have hcongr := LinearPMap.congr_fun (U.complexGenerator_def hU).symm x.2 hxC
    have hxS_C : (xS : X) ∈ (U.complexGenerator hU).domain := by
      rw [U.complexGenerator_domain hU, ← U.stoneGenerator_domain hU]; exact xS.2
    have hpt : U.complexGenerator hU ⟨(x : X), hxC⟩ = U.complexGenerator hU ⟨(xS : X), hxS_C⟩ :=
      congrArg (U.complexGenerator hU)
        (Subtype.ext (coe_stoneToComplexDomainEquiv_symm U hU x).symm)
    rw [hcongr, hpt, U.stoneGenerator_apply hU xS, smul_smul, mul_neg, Complex.I_mul_I, neg_neg,
      one_smul]
  have hs_split : s • (x : X) - U.toSemigroup.complexGenerator hU.isComplexLinear x =
      (s.re : ℂ) • (x : X) + Complex.I • v := by
    have hs_eq : s = (s.re : ℂ) + (s.im : ℂ) * Complex.I := (Complex.re_add_im s).symm
    rw [hAC]; conv_lhs => rw [hs_eq]
    dsimp only [v]; simp only [add_smul, smul_sub, smul_smul, mul_comm (s.im : ℂ) Complex.I]; abel
  have h_im_zero : (⟪(x : X), U.stoneGenerator hU xS⟫_ℂ).im = 0 :=
    stoneGenerator_inner_im_eq_zero U hU xS
  have hv_im_zero : (⟪(x : X), v⟫_ℂ).im = 0 := by
    dsimp only [v]
    have hxx : ⟪(x : X), (x : X)⟫_ℂ = ((‖(x : X)‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [inner_sub_right, inner_smul_right, hxx, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im, h_im_zero]
    ring
  have horth : (⟪(s.re : ℂ) • (x : X), Complex.I • v⟫_ℂ).re = 0 := by
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      hv_im_zero]
    ring
  rw [hs_split, norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex, horth, mul_zero, add_zero,
    norm_smul, norm_smul, Complex.norm_real, Complex.norm_I, one_mul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  rfl

/-- Every unitary $C_0$-group satisfies the left-half-plane `SatisfiesHautusTest` (and
`SatisfiesHalfPlaneHautusTest`) with `m = 1` for every observation operator `C`. -/
theorem unitaryGroup_satisfiesHautusTest [CompleteSpace X] (U : StronglyContinuousGroup X)
    (hU : U.IsUnitary)
    (C : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →ₗ[ℂ] Y) :
    SatisfiesHautusTest U.toSemigroup hU.isComplexLinear C ∧
      SatisfiesHalfPlaneHautusTest U.toSemigroup hU.isComplexLinear C := by
  have hh : SatisfiesHautusTest U.toSemigroup hU.isComplexLinear C := by
    rw [satisfiesHautusTest_iff]
    refine ⟨1, one_pos, fun s _ x ↦ ?_⟩
    rw [one_mul, norm_sq_sub_complexGenerator_eq U hU s x]
    linarith [sq_nonneg ‖s.im • (x : X) -
      U.stoneGenerator hU ((stoneToComplexDomainEquiv U hU).symm x)‖,
      mul_nonneg (abs_nonneg s.re) (sq_nonneg ‖C x‖)]
  exact ⟨hh, hh.satisfiesHalfPlaneHautusTest⟩

end GramianAndSpectral

/-! ### 5. Concrete $U(1)$ Phase-Rotation and $2$-Dimensional Unitary Witnesses -/

section Witnesses

/-- **Concrete $U(1)$ phase-rotation Stone observability witness**: on `ℂ`, the unitary group
`U(t) z = exp(i t) z` has Stone generator `id`, bounded-induced observation `C = id` that is
graph-bounded, finite-time admissible and exact observable for both `U` and `U.reflect`, satisfies
`𝒢₁ = id`, yet fails infinite-time admissibility. -/
theorem phaseRotationGroup_stoneObs_witness :
    ∃ (U : StronglyContinuousGroup ℂ) (hU : U.IsUnitary),
      (∀ (t : ℝ) (z : ℂ), U t z = Complex.exp ((t : ℂ) * Complex.I) * z) ∧
      U.stoneGenerator hU = (ContinuousLinearMap.id ℂ ℂ).toLinearMap.toPMap ⊤ ∧
      let C : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →ₗ[ℂ] ℂ :=
        (ContinuousLinearMap.id ℂ ℂ).toLinearMap.comp
          (U.toSemigroup.complexGenerator hU.isComplexLinear).domain.subtype
      ∃ (hC : IsGraphBounded (U.toSemigroup.complexGenerator hU.isComplexLinear) C)
        (hadm : IsAdmissibleObservationOperator U.toSemigroup hU.isComplexLinear C),
        IsAdmissibleObservationOperator
          U.reflect.toSemigroup hU.reflect.isComplexLinear (reflectObs U hU C) ∧
        IsExactObservableFiniteTime U.toSemigroup hU.isComplexLinear C ∧
        IsExactObservableFiniteTime
          U.reflect.toSemigroup hU.reflect.isComplexLinear (reflectObs U hU C) ∧
        IsExactObservableInfiniteTime U.toSemigroup hU.isComplexLinear C ∧
        IsApproxObservableInfiniteTime U.toSemigroup hU.isComplexLinear C ∧
        SatisfiesHautusTest U.toSemigroup hU.isComplexLinear C ∧
        ¬ IsInfiniteTimeAdmissibleObservationOperator U.toSemigroup hU.isComplexLinear C ∧
        (∀ x : ℂ, (⟪x, unitaryObsGramian U hU C hC hadm 1 one_pos x⟫_ℂ).re = ‖x‖ ^ 2) ∧
        U (Real.pi / 2) 1 = Complex.I := by
  let A : ℂ →L[ℂ] ℂ := ContinuousLinearMap.id ℂ ℂ
  let U := StronglyContinuousGroup.ofBoundedExp A
  have hU := StronglyContinuousGroup.isUnitary_ofBoundedExp A
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by simp [A])
  have hact : ∀ (t : ℝ) (z : ℂ), U t z = Complex.exp ((t : ℂ) * Complex.I) * z := by
    intro t z; rw [StronglyContinuousGroup.ofBoundedExp_apply]
    change (NormedSpace.exp ((t : ℂ) • (Complex.I • A))) z = _
    have hmul : ((t : ℂ) • (Complex.I • A)) = ((t : ℂ) * Complex.I) • A := by ext1; simp [A]
    rw [hmul, ContinuousLinearMap.exp_apply_of_apply_eq_smul _ (by simp [A] :
      (((t : ℂ) * Complex.I) • A) z = ((t : ℂ) * Complex.I) • z), Complex.exp_eq_exp_ℂ]; rfl
  have hstone_eq : U.stoneGenerator hU = A.toLinearMap.toPMap ⊤ := by
    have hgen : U.toSemigroup.generator =
        ((Complex.I • A).toLinearMap.toPMap ⊤).restrictScalars ℝ := by
      rw [← U.generator_def, StronglyContinuousGroup.ofBoundedExp_generator A]
      refine LinearPMap.ext (by simp) fun x hx hy ↦ ?_
      rw [LinearPMap.restrictScalars_apply]; rfl
    have hcomp : U.complexGenerator hU = (Complex.I • A).toLinearMap.toPMap ⊤ := by
      rw [U.complexGenerator_def hU]
      exact U.toSemigroup.complexGenerator_eq_of_generator_eq_restrictScalars
        hU.isComplexLinear hgen
    rw [U.stoneGenerator_def hU, hcomp]
    refine LinearPMap.ext (by simp) fun x hx hy ↦ ?_
    change (-Complex.I) • ((Complex.I • A) x) = A x
    simp only [A, smul_apply, ContinuousLinearMap.coe_id', id_eq, smul_eq_mul]
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  let C : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →ₗ[ℂ] ℂ :=
    A.toLinearMap.comp (U.toSemigroup.complexGenerator hU.isComplexLinear).domain.subtype
  have hgb_adm := boundedObs_isGraphBounded_admissible U hU A
  have hC := hgb_adm.1; have hadm := hgb_adm.2.2.1; have hadm_ref := hgb_adm.2.2.2
  have hint_eval : ∀ (T : ℝ), 0 ≤ T →
      ∀ x₀ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain,
      ∫ t in (0 : ℝ)..T, ‖C (orbitInDomain U.toSemigroup hU.isComplexLinear x₀ t)‖ ^ 2 =
        T * ‖(x₀ : ℂ)‖ ^ 2 := fun T hT x₀ ↦ by
    have hcongr : EqOn (fun t : ℝ ↦ ‖C (orbitInDomain U.toSemigroup hU.isComplexLinear x₀ t)‖ ^ 2)
        (fun _ : ℝ ↦ ‖(x₀ : ℂ)‖ ^ 2) (uIcc 0 T) := fun t ht ↦ by
      rw [uIcc_of_le hT] at ht; dsimp only [C]
      rw [LinearMap.comp_apply, Submodule.coe_subtype, ContinuousLinearMap.coe_coe,
        coe_orbitInDomain, U.toSemigroup_realOperator_of_nonneg ht.1]
      change ‖U t (x₀ : ℂ)‖ ^ 2 = _; rw [hU.norm_map]
    rw [intervalIntegral.integral_congr hcongr]; simp [sub_zero]
  have hex_fin : IsExactObservableFiniteTime U.toSemigroup hU.isComplexLinear C := by
    rw [isExactObservableFiniteTime_iff]
    exact ⟨1, one_pos, 1, one_pos, fun x₀ ↦ by rw [hint_eval 1 zero_le_one x₀, one_mul]⟩
  have hgram : ∀ x : ℂ, (⟪x, unitaryObsGramian U hU C hC hadm 1 one_pos x⟫_ℂ).re = ‖x‖ ^ 2 := by
    have hcl : IsClosed
        {w : ℂ | (⟪w, unitaryObsGramian U hU C hC hadm 1 one_pos w⟫_ℂ).re = ‖w‖ ^ 2} :=
      isClosed_eq (Complex.continuous_re.comp (continuous_id.inner
        (unitaryObsGramian U hU C hC hadm 1 one_pos).continuous)) (continuous_norm.pow 2)
    refine fun x ↦ closure_minimal (fun w hw ↦ ?_) hcl (complexGenerator_domain_dense U hU x)
    change (⟪w, unitaryObsGramian U hU C hC hadm 1 one_pos w⟫_ℂ).re = ‖w‖ ^ 2
    rw [re_inner_unitaryObsGramian_self_domain U hU C hC hadm 1 one_pos ⟨w, hw⟩,
      hint_eval 1 zero_le_one ⟨w, hw⟩, one_mul]
  have hpi2 : U (Real.pi / 2) 1 = Complex.I := by
    rw [hact, mul_one, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  exact ⟨U, hU, hact, hstone_eq, hC, hadm, hadm_ref, hex_fin,
    (unitaryGroup_admissibleObs_timeReversal U hU C).2.mpr hex_fin,
    hex_fin.isExactObservableInfiniteTime,
    hex_fin.isExactObservableInfiniteTime.isApproxObservableInfiniteTime,
    (unitaryGroup_satisfiesHautusTest U hU C).1,
    unitaryGroup_not_infiniteTimeAdmissible_of_isExactObservableFiniteTime U hU C hC hex_fin,
    hgram, hpi2⟩

private def diagTwoSelfAdjointCLM : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else x i)
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

private lemma isSelfAdjoint_diagTwoSelfAdjointCLM : IsSelfAdjoint diagTwoSelfAdjointCLM := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  change y 0 * star (0 : ℂ) + y 1 * star (x 1) = (0 : ℂ) * star (x 0) + y 1 * star (x 1); simp

private def sumTwoObs : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ x 0 + x 1
      map_add' := fun x y ↦ by simp; ring
      map_smul' := fun c x ↦ by simp; ring }

private def fstTwoObs : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ x 0
      map_add' := fun x y ↦ by simp
      map_smul' := fun c x ↦ by simp }

private lemma diagTwoUnitaryGroup_apply (t : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    StronglyContinuousGroup.ofBoundedExp diagTwoSelfAdjointCLM t x =
      WithLp.toLp 2 ![x 0, Complex.exp ((t : ℂ) * Complex.I) * x 1] := by
  let U := StronglyContinuousGroup.ofBoundedExp diagTwoSelfAdjointCLM
  have hx_e0 : (Complex.I • diagTwoSelfAdjointCLM) (WithLp.toLp 2 ![x 0, (0 : ℂ)]) = 0 := by
    ext i; fin_cases i <;> simp [diagTwoSelfAdjointCLM]
  have hx_e1 : ((t : ℂ) • (Complex.I • diagTwoSelfAdjointCLM)) (WithLp.toLp 2 ![(0 : ℂ), x 1]) =
      ((t : ℂ) * Complex.I) • (WithLp.toLp 2 ![(0 : ℂ), x 1]) := by
    ext i; fin_cases i <;> simp [diagTwoSelfAdjointCLM, smul_eq_mul]; ring
  have hx_split : x = WithLp.toLp 2 ![x 0, (0 : ℂ)] + WithLp.toLp 2 ![(0 : ℂ), x 1] := by
    ext i; fin_cases i <;> simp
  have h0 : U t (WithLp.toLp 2 ![x 0, (0 : ℂ)]) = WithLp.toLp 2 ![x 0, (0 : ℂ)] := by
    rw [StronglyContinuousGroup.ofBoundedExp_apply]
    change NormedSpace.exp ((t : ℂ) • (Complex.I • diagTwoSelfAdjointCLM)) _ = _
    have hz : ((t : ℂ) • (Complex.I • diagTwoSelfAdjointCLM)) (WithLp.toLp 2 ![x 0, (0 : ℂ)]) =
        (0 : ℂ) • (WithLp.toLp 2 ![x 0, (0 : ℂ)]) := by
      rw [smul_apply, hx_e0, smul_zero, zero_smul]
    rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul _ hz]; simp
  have h1 : U t (WithLp.toLp 2 ![(0 : ℂ), x 1]) =
      Complex.exp ((t : ℂ) * Complex.I) • (WithLp.toLp 2 ![(0 : ℂ), x 1]) := by
    rw [StronglyContinuousGroup.ofBoundedExp_apply]
    change NormedSpace.exp ((t : ℂ) • (Complex.I • diagTwoSelfAdjointCLM)) _ = _
    rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul _ hx_e1, Complex.exp_eq_exp_ℂ]
  calc
    U t x = U t (WithLp.toLp 2 ![x 0, (0 : ℂ)]) + U t (WithLp.toLp 2 ![(0 : ℂ), x 1]) := by
      conv_lhs => rw [hx_split]; exact (U t).map_add _ _
    _ = WithLp.toLp 2 ![x 0, Complex.exp ((t : ℂ) * Complex.I) * x 1] := by
      rw [h0, h1]; ext i; fin_cases i <;> simp [smul_eq_mul]

/-- **2D non-injective observation exact-observability witness**: on `EuclideanSpace ℂ (Fin 2)`,
`U(t)(z₀, z₁) = (z₀, e^{i t} z₁)` with observation `C_sum(z₀, z₁) = z₀ + z₁` has nontrivial
instantaneous kernel `C_sum(1, -1) = 0`, yet is finite-time exactly observable on `[0, 2π]` with
Gramian identity `re ⟪x, 𝒢_{2π} x⟫ = 2π ‖x‖²`. -/
theorem diagTwoUnitaryGroup_sumObs_exact_witness :
    ∃ (U : StronglyContinuousGroup (EuclideanSpace ℂ (Fin 2))) (hU : U.IsUnitary)
      (C₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ),
      (∀ (t : ℝ) (x : EuclideanSpace ℂ (Fin 2)),
        U t x = WithLp.toLp 2 ![x 0, Complex.exp ((t : ℂ) * Complex.I) * x 1]) ∧
      (∀ x : EuclideanSpace ℂ (Fin 2), C₀ x = x 0 + x 1) ∧
      C₀ (WithLp.toLp 2 ![(1 : ℂ), -1]) = 0 ∧
      let C : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →ₗ[ℂ] ℂ :=
        C₀.toLinearMap.comp (U.toSemigroup.complexGenerator hU.isComplexLinear).domain.subtype
      ∃ (hC : IsGraphBounded (U.toSemigroup.complexGenerator hU.isComplexLinear) C)
        (hadm : IsAdmissibleObservationOperator U.toSemigroup hU.isComplexLinear C),
        IsExactObservableFiniteTime U.toSemigroup hU.isComplexLinear C ∧
        ¬ IsInfiniteTimeAdmissibleObservationOperator U.toSemigroup hU.isComplexLinear C ∧
        ∀ x : EuclideanSpace ℂ (Fin 2),
          (⟪x, unitaryObsGramian U hU C hC hadm (2 * Real.pi) Real.two_pi_pos x⟫_ℂ).re =
            (2 * Real.pi) * ‖x‖ ^ 2 := by
  let U := StronglyContinuousGroup.ofBoundedExp diagTwoSelfAdjointCLM
  have hU := StronglyContinuousGroup.isUnitary_ofBoundedExp
    diagTwoSelfAdjointCLM isSelfAdjoint_diagTwoSelfAdjointCLM
  let C : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →ₗ[ℂ] ℂ :=
    sumTwoObs.toLinearMap.comp (U.toSemigroup.complexGenerator hU.isComplexLinear).domain.subtype
  have hker : sumTwoObs (WithLp.toLp 2 ![(1 : ℂ), -1]) = 0 := by
    change (1 : ℂ) + (-1 : ℂ) = 0; ring
  have hgb_adm := boundedObs_isGraphBounded_admissible U hU sumTwoObs
  have hC := hgb_adm.1; have hadm := hgb_adm.2.2.1
  have hint_2pi : ∀ x₀ : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain,
      ∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖C (orbitInDomain U.toSemigroup hU.isComplexLinear x₀ t)‖ ^ 2 =
        (2 * Real.pi) * ‖(x₀ : EuclideanSpace ℂ (Fin 2))‖ ^ 2 := by
    intro x₀
    let a : ℂ := (x₀ : EuclideanSpace ℂ (Fin 2)) 0
    let b : ℂ := (x₀ : EuclideanSpace ℂ (Fin 2)) 1
    let w : ℂ := a * star b
    have hcongr : EqOn (fun t : ℝ ↦ ‖C (orbitInDomain U.toSemigroup hU.isComplexLinear x₀ t)‖ ^ 2)
        (fun t : ℝ ↦ (‖a‖ ^ 2 + ‖b‖ ^ 2) + 2 * (w.re * Real.cos t + w.im * Real.sin t))
        (uIcc 0 (2 * Real.pi)) := fun t ht ↦ by
      rw [uIcc_of_le Real.two_pi_pos.le] at ht; dsimp only [C]
      rw [LinearMap.comp_apply, Submodule.coe_subtype, ContinuousLinearMap.coe_coe,
        coe_orbitInDomain, U.toSemigroup_realOperator_of_nonneg ht.1, diagTwoUnitaryGroup_apply]
      change ‖a + Complex.exp ((t : ℂ) * Complex.I) * b‖ ^ 2 = _
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
        Complex.normSq_mul, show Complex.normSq (Complex.exp ((t : ℂ) * Complex.I)) = 1 by
          rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow],
        one_mul, Complex.normSq_eq_norm_sq]
      have hst : star (Complex.exp ((t : ℂ) * Complex.I)) =
          (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
        rw [RCLike.star_def, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
          mul_neg, ← sub_eq_add_neg]
      have hre : (a * star (Complex.exp ((t : ℂ) * Complex.I) * b)).re =
          w.re * Real.cos t + w.im * Real.sin t := by
        rw [star_mul', hst, show a * ((↑(Real.cos t) - ↑(Real.sin t) * I) * star b) =
          w * ((Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I) by dsimp [w]; ring]
        simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      change ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * star (Complex.exp ((t : ℂ) * Complex.I) * b)).re = _
      rw [hre]
    have hcalc : ∫ t in (0 : ℝ)..(2 * Real.pi),
        ((‖a‖ ^ 2 + ‖b‖ ^ 2) + 2 * (w.re * Real.cos t + w.im * Real.sin t)) =
        (2 * Real.pi) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      have hi2 : IntervalIntegrable
          (fun t : ℝ ↦ 2 * (w.re * Real.cos t + w.im * Real.sin t)) volume 0 (2 * Real.pi) :=
        ((Real.continuous_cos.const_mul w.re).add
          (Real.continuous_sin.const_mul w.im)).const_mul 2 |>.intervalIntegrable 0 (2 * Real.pi)
      rw [intervalIntegral.integral_add intervalIntegrable_const hi2,
        intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (Real.continuous_cos.const_mul w.re |>.intervalIntegrable _ _)
          (Real.continuous_sin.const_mul w.im |>.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos, integral_sin]; simp [sub_zero, smul_eq_mul]
    have hx_norm : ‖(x₀ : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    rw [intervalIntegral.integral_congr hcongr, hcalc, hx_norm]
  have hex_fin : IsExactObservableFiniteTime U.toSemigroup hU.isComplexLinear C := by
    rw [isExactObservableFiniteTime_iff]
    exact ⟨2 * Real.pi, Real.two_pi_pos, 2 * Real.pi, Real.two_pi_pos, fun x₀ ↦ by rw [hint_2pi x₀]⟩
  have hgram : ∀ x : EuclideanSpace ℂ (Fin 2),
      (⟪x, unitaryObsGramian U hU C hC hadm (2 * Real.pi) Real.two_pi_pos x⟫_ℂ).re =
        (2 * Real.pi) * ‖x‖ ^ 2 := by
    have hcl : IsClosed {w : EuclideanSpace ℂ (Fin 2) |
        (⟪w, unitaryObsGramian U hU C hC hadm (2 * Real.pi) Real.two_pi_pos w⟫_ℂ).re =
          (2 * Real.pi) * ‖w‖ ^ 2} :=
      isClosed_eq (Complex.continuous_re.comp (continuous_id.inner
        (unitaryObsGramian U hU C hC hadm (2 * Real.pi) Real.two_pi_pos).continuous))
        (continuous_const.mul (continuous_norm.pow 2))
    refine fun x ↦ closure_minimal (fun w hw ↦ ?_) hcl (complexGenerator_domain_dense U hU x)
    change (⟪w, unitaryObsGramian U hU C hC hadm (2 * Real.pi) Real.two_pi_pos w⟫_ℂ).re =
      (2 * Real.pi) * ‖w‖ ^ 2
    rw [re_inner_unitaryObsGramian_self_domain U hU C hC hadm (2 * Real.pi) Real.two_pi_pos ⟨w, hw⟩,
      hint_2pi ⟨w, hw⟩]
  exact ⟨U, hU, sumTwoObs, diagTwoUnitaryGroup_apply, fun _ ↦ rfl, hker, hC, hadm, hex_fin,
    unitaryGroup_not_infiniteTimeAdmissible_of_isExactObservableFiniteTime U hU C hC hex_fin, hgram⟩

/-- **Negative observability witness**: for `U(t)(z₀, z₁) = (z₀, e^{i t} z₁)` on
`EuclideanSpace ℂ (Fin 2)` with first-coordinate observation `C_fst(z₀, z₁) = z₀`, `C_fst` is
graph-bounded and finite-time admissible, yet fails finite-time exact observability,
infinite-time exact observability, and infinite-time approximate observability. -/
theorem diagTwoUnitaryGroup_fstObs_not_observable_witness :
    ∃ (U : StronglyContinuousGroup (EuclideanSpace ℂ (Fin 2))) (hU : U.IsUnitary)
      (C₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ),
      (∀ (t : ℝ) (x : EuclideanSpace ℂ (Fin 2)),
        U t x = WithLp.toLp 2 ![x 0, Complex.exp ((t : ℂ) * Complex.I) * x 1]) ∧
      (∀ x : EuclideanSpace ℂ (Fin 2), C₀ x = x 0) ∧
      let C : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →ₗ[ℂ] ℂ :=
        C₀.toLinearMap.comp (U.toSemigroup.complexGenerator hU.isComplexLinear).domain.subtype
      IsGraphBounded (U.toSemigroup.complexGenerator hU.isComplexLinear) C ∧
        IsAdmissibleObservationOperator U.toSemigroup hU.isComplexLinear C ∧
        ¬ IsApproxObservableInfiniteTime U.toSemigroup hU.isComplexLinear C ∧
        ¬ IsExactObservableInfiniteTime U.toSemigroup hU.isComplexLinear C ∧
        ¬ IsExactObservableFiniteTime U.toSemigroup hU.isComplexLinear C := by
  let U := StronglyContinuousGroup.ofBoundedExp diagTwoSelfAdjointCLM
  have hU := StronglyContinuousGroup.isUnitary_ofBoundedExp
    diagTwoSelfAdjointCLM isSelfAdjoint_diagTwoSelfAdjointCLM
  let C : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain →ₗ[ℂ] ℂ :=
    fstTwoObs.toLinearMap.comp (U.toSemigroup.complexGenerator hU.isComplexLinear).domain.subtype
  have hgb_adm := boundedObs_isGraphBounded_admissible U hU fstTwoObs
  have he1_dom : WithLp.toLp 2 ![(0 : ℂ), 1] ∈
      (U.toSemigroup.complexGenerator hU.isComplexLinear).domain := by
    rw [U.toSemigroup.complexGenerator_domain hU.isComplexLinear, ← U.complexDomain_def hU,
      U.mem_complexDomain_iff hU, ← U.generator_domain,
      StronglyContinuousGroup.ofBoundedExp_generator]
    exact Submodule.mem_top
  let e1 : (U.toSemigroup.complexGenerator hU.isComplexLinear).domain :=
    ⟨WithLp.toLp 2 ![(0 : ℂ), 1], he1_dom⟩
  have he1_ne : (e1 : EuclideanSpace ℂ (Fin 2)) ≠ 0 := by
    intro h0; have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h0; simp [e1] at h1
  have hobs_zero : ∀ t : ℝ, 0 ≤ t →
      C (orbitInDomain U.toSemigroup hU.isComplexLinear e1 t) = 0 := fun t ht ↦ by
    dsimp only [C]
    rw [LinearMap.comp_apply, Submodule.coe_subtype, ContinuousLinearMap.coe_coe,
      coe_orbitInDomain, U.toSemigroup_realOperator_of_nonneg ht, diagTwoUnitaryGroup_apply]
    change (WithLp.toLp 2 ![(e1 : EuclideanSpace ℂ (Fin 2)) 0,
      Complex.exp ((t : ℂ) * Complex.I) * (e1 : EuclideanSpace ℂ (Fin 2)) 1] :
      EuclideanSpace ℂ (Fin 2)) 0 = 0
    simp [e1]
  have hnot_app : ¬ IsApproxObservableInfiniteTime U.toSemigroup hU.isComplexLinear C := by
    intro happ; have hpos := (isApproxObservableInfiniteTime_iff _ _ _).mp happ e1 he1_ne
    rw [setLIntegral_eq_zero measurableSet_Ioi fun t ht ↦ by simp [hobs_zero t ht.le]] at hpos
    exact lt_irrefl 0 hpos
  have hnot_inf := fun h ↦ hnot_app (IsExactObservableInfiniteTime.isApproxObservableInfiniteTime h)
  exact ⟨U, hU, fstTwoObs, diagTwoUnitaryGroup_apply, fun _ ↦ rfl,
    hgb_adm.1, hgb_adm.2.2.1, hnot_app, hnot_inf,
    fun h ↦ hnot_inf h.isExactObservableInfiniteTime⟩

end Witnesses

end Analysis.C0GroupAccretiveInterop

end
