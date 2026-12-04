module

public import PaperLib.Analysis.Semigroups.Feller
public import PaperLib.LinearAlgebra.LinearIndependent.LinearPMap.LinearEquiv
public import PaperLib.Topology.ContinuousMap.ExtremePoints
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
public import TauCeti.Analysis.Semigroups.Similarity

import PaperLib.Analysis.Semigroups.Approximation
import PaperLib.Analysis.Semigroups.Constructions
import Mathlib.Analysis.Convex.Cone.Basic
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Generator.Similarity
import TauCeti.Analysis.Semigroups.Resolvent.Identity
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Locally Compact `C₀`-Feller Semigroups and Hille–Yosida Generation

This module develops Feller semigroup theory on `C₀(E, ℝ)` for locally compact and general
topological state spaces `E`, extending `PaperLib.Analysis.Semigroups.Feller`, and exports a
self-contained `ProbabilityTheory.FellerSemigroup` interface with the Hille–Yosida generation
theorem under standard Lean axioms:

1. **Predicates & compact bridge**: `MeasureTheory.IsSubProbabilityMeasure`,
   `Semigroups.SatisfiesC0PositiveMaxPrinciple`, `Semigroups.IsC0PositiveSemigroup`, and
   `Semigroups.IsC0FellerGenerator`, with equivalence bridges to `C(K, ℝ)` for compact `K`.
2. **Feller–Hille–Yosida–Ray generation**: extremum attainment via `cocompact`, dissipativity,
   resolvent positivity and sub-Markov bounds `0 ≤ λ R(λ, A) g ≤ 1`, the iff generation theorem,
   resolvent identity, and Kolmogorov backward/forward equations.
3. **Public `ProbabilityTheory.FellerSemigroup` interface**:
   `ProbabilityTheory.IsPositiveMaxPrinciple`, `ProbabilityTheory.FellerSemigroup` with resolvent,
   closed/dense generator, Dynkin integral identity, positive maximum principle, and
   `ProbabilityTheory.FellerSemigroup.ofHilleYosida`.
-/

public section

noncomputable section

open Filter Set
open scoped ENNReal NNReal Topology ZeroAtInfty

/-! ### Sub-probability measures -/

namespace MeasureTheory

section SubProbability

variable {α : Type*} [MeasurableSpace α]

/-- A measure `μ` is a **sub-probability measure** if `μ Set.univ ≤ 1`. -/
def IsSubProbabilityMeasure (μ : Measure α) : Prop := μ Set.univ ≤ 1

/-- Definitional unfolding of `MeasureTheory.IsSubProbabilityMeasure`. -/
theorem isSubProbabilityMeasure_def (μ : Measure α) :
    IsSubProbabilityMeasure μ = (μ Set.univ ≤ 1) := by rw [IsSubProbabilityMeasure]

/-- Logical characterization of `MeasureTheory.IsSubProbabilityMeasure`. -/
@[simp, grind =]
theorem isSubProbabilityMeasure_iff {μ : Measure α} :
    IsSubProbabilityMeasure μ ↔ μ Set.univ ≤ 1 := by rw [IsSubProbabilityMeasure]

/-- Total mass of a sub-probability measure is at most `1`. -/
theorem IsSubProbabilityMeasure.measure_univ_le_one {μ : Measure α}
    (hμ : IsSubProbabilityMeasure μ) : μ Set.univ ≤ 1 := hμ

/-- Every set has measure at most `1` under a sub-probability measure. -/
theorem IsSubProbabilityMeasure.measure_le_one {μ : Measure α}
    (hμ : IsSubProbabilityMeasure μ) (s : Set α) : μ s ≤ 1 :=
  (measure_mono (subset_univ s)).trans hμ

/-- Every set has finite measure under a sub-probability measure. -/
theorem IsSubProbabilityMeasure.measure_lt_top {μ : Measure α}
    (hμ : IsSubProbabilityMeasure μ) (s : Set α) : μ s < ⊤ :=
  (hμ.measure_le_one s).trans_lt ENNReal.one_lt_top

/-- A sub-probability measure is a finite measure. -/
theorem IsSubProbabilityMeasure.isFiniteMeasure {μ : Measure α}
    (hμ : IsSubProbabilityMeasure μ) : IsFiniteMeasure μ := ⟨hμ.measure_lt_top Set.univ⟩

/-- Real-valued measure of every set under a sub-probability measure is at most `1`. -/
theorem IsSubProbabilityMeasure.measureReal_le_one {μ : Measure α}
    (hμ : IsSubProbabilityMeasure μ) (s : Set α) : μ.real s ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hμ.measure_le_one s)

/-- The zero measure is a sub-probability measure. -/
theorem isSubProbabilityMeasure_zero : IsSubProbabilityMeasure (0 : Measure α) := by simp

/-- A zero-or-probability measure is a sub-probability measure. -/
theorem IsZeroOrProbabilityMeasure.isSubProbabilityMeasure (μ : Measure α)
    [IsZeroOrProbabilityMeasure μ] : IsSubProbabilityMeasure μ := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hprob
  · exact isSubProbabilityMeasure_zero
  · rw [isSubProbabilityMeasure_iff, hprob.measure_univ]

/-- Scaling a sub-probability measure by `c ≤ 1` preserves sub-probability. -/
theorem IsSubProbabilityMeasure.smul_le_one {μ : Measure α}
    (hμ : IsSubProbabilityMeasure μ) {c : ℝ≥0∞} (hc : c ≤ 1) :
    IsSubProbabilityMeasure (c • μ) := by
  rw [isSubProbabilityMeasure_iff, smul_apply, smul_eq_mul]
  simpa using mul_le_mul' hc hμ

end SubProbability

end MeasureTheory

namespace Semigroups

open MeasureTheory TauCeti.Semigroups

/-! ### 1. Locally compact `C₀(E, ℝ)` predicates and compact `C(K, ℝ)` bridge -/

section C0PositiveMaxPrincipleBasic

variable {E : Type*} [TopologicalSpace E]

/-- An operator `A` on `C₀(E, ℝ)` satisfies the **positive maximum principle** if whenever
`f ∈ D(A)` attains a nonnegative global maximum at `x₀ ∈ E`, we have `A f x₀ ≤ 0`. -/
def SatisfiesC0PositiveMaxPrinciple (A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)) : Prop :=
  ∀ f : A.domain, ∀ x₀ : E, 0 ≤ (f : C₀(E, ℝ)) x₀ →
    (∀ x : E, (f : C₀(E, ℝ)) x ≤ (f : C₀(E, ℝ)) x₀) → A f x₀ ≤ 0

/-- Definitional unfolding of `Semigroups.SatisfiesC0PositiveMaxPrinciple`. -/
theorem satisfiesC0PositiveMaxPrinciple_def (A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)) :
    SatisfiesC0PositiveMaxPrinciple A =
      (∀ f : A.domain, ∀ x₀ : E, 0 ≤ (f : C₀(E, ℝ)) x₀ →
        (∀ x : E, (f : C₀(E, ℝ)) x ≤ (f : C₀(E, ℝ)) x₀) → A f x₀ ≤ 0) := by
  rw [SatisfiesC0PositiveMaxPrinciple]

/-- Logical characterization of `Semigroups.SatisfiesC0PositiveMaxPrinciple`. -/
@[simp, grind =]
theorem satisfiesC0PositiveMaxPrinciple_iff {A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)} :
    SatisfiesC0PositiveMaxPrinciple A ↔
      ∀ f : A.domain, ∀ x₀ : E, 0 ≤ (f : C₀(E, ℝ)) x₀ →
        (∀ x : E, (f : C₀(E, ℝ)) x ≤ (f : C₀(E, ℝ)) x₀) → A f x₀ ≤ 0 := by
  rw [SatisfiesC0PositiveMaxPrinciple]

/-- The `C₀` positive maximum principle passes to restrictions `A ≤ B`. -/
theorem SatisfiesC0PositiveMaxPrinciple.of_le {A B : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)}
    (hB : SatisfiesC0PositiveMaxPrinciple B) (hAB : A ≤ B) :
    SatisfiesC0PositiveMaxPrinciple A := by
  intro f x₀ hfx₀ hmax
  obtain ⟨g, hgcoe, hgval⟩ := LinearPMap.exists_of_le hAB f
  exact hgval ▸ hB g x₀ (hgcoe ▸ hfx₀) (fun x ↦ hgcoe ▸ hmax x)

/-- Nonnegative scalar multiples preserve the `C₀` positive maximum principle. -/
theorem SatisfiesC0PositiveMaxPrinciple.smul {A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)}
    (hA : SatisfiesC0PositiveMaxPrinciple A) {c : ℝ} (hc : 0 ≤ c) :
    SatisfiesC0PositiveMaxPrinciple (c • A) := fun f x₀ hfx₀ hmax ↦ by
  rw [LinearPMap.smul_apply, smul_apply, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos hc (hA f x₀ hfx₀ hmax)

/-- The zero operator on `C₀(E, ℝ)` satisfies the positive maximum principle. -/
theorem satisfiesC0PositiveMaxPrinciple_zero :
    SatisfiesC0PositiveMaxPrinciple (0 : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)) := fun _ _ _ _ ↦ by simp

end C0PositiveMaxPrincipleBasic

section C0FellerPredicates

variable {E : Type*} [TopologicalSpace E]

/-- A `C₀`-semigroup `S` on `C₀(E, ℝ)` is **positive** if `S(t) f ≥ 0` for all `f ≥ 0`,
`t ≥ 0`. -/
def IsC0PositiveSemigroup (S : StronglyContinuousSemigroup C₀(E, ℝ)) : Prop :=
  ∀ (t : ℝ≥0) (f : C₀(E, ℝ)), (∀ x : E, 0 ≤ f x) → ∀ x : E, 0 ≤ S t f x

/-- Definitional unfolding of `Semigroups.IsC0PositiveSemigroup`. -/
theorem isC0PositiveSemigroup_def (S : StronglyContinuousSemigroup C₀(E, ℝ)) :
    IsC0PositiveSemigroup S =
      (∀ (t : ℝ≥0) (f : C₀(E, ℝ)), (∀ x : E, 0 ≤ f x) → ∀ x : E, 0 ≤ S t f x) := by
  rw [IsC0PositiveSemigroup]

/-- Logical characterization of `Semigroups.IsC0PositiveSemigroup`. -/
@[simp, grind =]
theorem isC0PositiveSemigroup_iff {S : StronglyContinuousSemigroup C₀(E, ℝ)} :
    IsC0PositiveSemigroup S ↔
      ∀ (t : ℝ≥0) (f : C₀(E, ℝ)), (∀ x : E, 0 ≤ f x) → ∀ x : E, 0 ≤ S t f x := by
  rw [IsC0PositiveSemigroup]

/-- Pointwise evaluation form of `Semigroups.IsC0PositiveSemigroup`. -/
theorem IsC0PositiveSemigroup.apply_nonneg {S : StronglyContinuousSemigroup C₀(E, ℝ)}
    (hS : IsC0PositiveSemigroup S) (t : ℝ≥0) {f : C₀(E, ℝ)} (hf : ∀ x : E, 0 ≤ f x)
    (x : E) : 0 ≤ S t f x := hS t f hf x

/-- Positive semigroups on `C₀(E, ℝ)` are pointwise order-preserving. -/
theorem IsC0PositiveSemigroup.mono {S : StronglyContinuousSemigroup C₀(E, ℝ)}
    (hS : IsC0PositiveSemigroup S) (t : ℝ≥0) {f g : C₀(E, ℝ)}
    (hfg : ∀ x : E, f x ≤ g x) (x : E) : S t f x ≤ S t g x := by
  have hdiff : 0 ≤ S t (g - f) x := hS t (g - f) (fun y ↦ sub_nonneg.mpr (hfg y)) x
  rwa [map_sub, sub_apply, sub_nonneg] at hdiff

/-- Real-time characterization of positivity for a `C₀`-semigroup on `C₀(E, ℝ)`. -/
theorem isC0PositiveSemigroup_iff_realOperator {S : StronglyContinuousSemigroup C₀(E, ℝ)} :
    IsC0PositiveSemigroup S ↔
      ∀ (t : ℝ) (f : C₀(E, ℝ)), (∀ x : E, 0 ≤ f x) → ∀ x : E, 0 ≤ S.realOperator t f x :=
  ⟨fun hS t f hf x ↦ S.realOperator_def t ▸ hS t.toNNReal f hf x,
   fun hS t f hf x ↦ by simpa only [S.realOperator_coe] using hS (t : ℝ) f hf x⟩

/-- **Positive minimum principle** for generators of positive `C₀`-semigroups on `C₀(E, ℝ)`. -/
theorem IsC0PositiveSemigroup.generator_nonneg_of_eq_zero
    {S : StronglyContinuousSemigroup C₀(E, ℝ)} (hS : IsC0PositiveSemigroup S)
    (f : S.generator.domain) {x₀ : E} (hf : ∀ x : E, 0 ≤ (f : C₀(E, ℝ)) x)
    (hfx₀ : (f : C₀(E, ℝ)) x₀ = 0) : 0 ≤ S.generator f x₀ := by
  have hdom : (f : C₀(E, ℝ)) ∈ S.domain := by rw [← S.generator_domain]; exact f.2
  let ev : C₀(E, ℝ) →L[ℝ] ℝ := ZeroAtInftyContinuousMap.evalCLM ℝ x₀
  have hlim_ev := (ev.continuous.tendsto (S.generator f)).comp
    (S.generator_tendsto ⟨(f : C₀(E, ℝ)), hdom⟩)
  rw [ZeroAtInftyContinuousMap.evalCLM_apply] at hlim_ev
  have hlim : Tendsto
      (fun t : ℝ ↦ ((1 / t) • (S.realOperator t (f : C₀(E, ℝ)) - (f : C₀(E, ℝ)))) x₀)
      (𝓝[>] 0) (𝓝 (S.generator f x₀)) :=
    hlim_ev.congr fun _ ↦ ZeroAtInftyContinuousMap.evalCLM_apply ℝ x₀ _
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [smul_apply, smul_eq_mul, sub_apply, hfx₀, sub_zero]
  exact mul_nonneg (one_div_nonneg.mpr ht.le)
    ((isC0PositiveSemigroup_iff_realOperator.mp hS) t (f : C₀(E, ℝ)) hf x₀)

/-- An operator `A` on `C₀(E, ℝ)` is a **`C₀`-Feller generator** if it generates a positive
contraction `C₀`-semigroup on `C₀(E, ℝ)`. -/
def IsC0FellerGenerator (A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)) : Prop :=
  ∃ S : ContractionSemigroup C₀(E, ℝ),
    IsC0PositiveSemigroup S.toStronglyContinuousSemigroup ∧
      S.toStronglyContinuousSemigroup.generator = A

/-- Definitional unfolding of `Semigroups.IsC0FellerGenerator`. -/
theorem isC0FellerGenerator_def (A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)) :
    IsC0FellerGenerator A =
      (∃ S : ContractionSemigroup C₀(E, ℝ),
        IsC0PositiveSemigroup S.toStronglyContinuousSemigroup ∧
          S.toStronglyContinuousSemigroup.generator = A) := by rw [IsC0FellerGenerator]

/-- Logical characterization of `Semigroups.IsC0FellerGenerator`. -/
@[simp, grind =]
theorem isC0FellerGenerator_iff {A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)} :
    IsC0FellerGenerator A ↔
      ∃ S : ContractionSemigroup C₀(E, ℝ),
        IsC0PositiveSemigroup S.toStronglyContinuousSemigroup ∧
          S.toStronglyContinuousSemigroup.generator = A := by rw [IsC0FellerGenerator]

/-- Every `C₀`-Feller generator uniquely determines its positive contraction semigroup. -/
theorem IsC0FellerGenerator.existsUnique {A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)}
    (hA : IsC0FellerGenerator A) :
    ∃! S : ContractionSemigroup C₀(E, ℝ),
      IsC0PositiveSemigroup S.toStronglyContinuousSemigroup ∧
        S.toStronglyContinuousSemigroup.generator = A := by
  obtain ⟨S, hpos, hgen⟩ := hA
  exact ⟨S, ⟨hpos, hgen⟩,
    fun T ⟨_, hTgen⟩ ↦ ContractionSemigroup.eq_of_generator_eq (hTgen.trans hgen.symm)⟩

end C0FellerPredicates

section CompactBridge

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Under `C(K, ℝ) ≃ₗᵢ[ℝ] C₀(K, ℝ)` for compact `K`, `SatisfiesC0PositiveMaxPrinciple` for a
conjugated operator is equivalent to `SatisfiesPositiveMaxPrinciple`. -/
theorem satisfiesC0PositiveMaxPrinciple_conj_iff (A : C(K, ℝ) →ₗ.[ℝ] C(K, ℝ)) :
    SatisfiesC0PositiveMaxPrinciple
        (PaperLib.LinearPMap.conj
          (ContinuousMap.liftZeroAtInftyLinearIsometryEquiv K ℝ ℝ).toLinearEquiv A) ↔
      SatisfiesPositiveMaxPrinciple A := by
  let e : C(K, ℝ) ≃ₗᵢ[ℝ] C₀(K, ℝ) := ContinuousMap.liftZeroAtInftyLinearIsometryEquiv K ℝ ℝ
  constructor
  · intro hC0 f x₀ hfx₀ hmax
    have hmem : e.toLinearEquiv (f : C(K, ℝ)) ∈
        (PaperLib.LinearPMap.conj e.toLinearEquiv A).domain :=
      PaperLib.LinearPMap.map_mem_conj_domain e.toLinearEquiv A f
    have hval := hC0 ⟨e.toLinearEquiv f, hmem⟩ x₀
      (by simpa [LinearIsometryEquiv.coe_toLinearEquiv, e] using hfx₀)
      (fun x ↦ by simpa [LinearIsometryEquiv.coe_toLinearEquiv, e] using hmax x)
    rw [PaperLib.LinearPMap.conj_apply_map e.toLinearEquiv A f] at hval
    simpa [LinearIsometryEquiv.coe_toLinearEquiv, e] using hval
  · intro hK f x₀ hfx₀ hmax
    let g : A.domain :=
      ⟨e.toLinearEquiv.symm (f : C₀(K, ℝ)), PaperLib.LinearPMap.mem_conj_domain.mp f.2⟩
    have hg_eq : ∀ x : K, (g : C(K, ℝ)) x = (f : C₀(K, ℝ)) x := fun _ ↦ rfl
    have hval := hK g x₀ (by simpa [hg_eq] using hfx₀) (fun x ↦ by simpa [hg_eq] using hmax x)
    rw [PaperLib.LinearPMap.conj_apply]
    simpa [g, LinearIsometryEquiv.coe_toLinearEquiv, e] using hval

/-- Under `C(K, ℝ) ≃L[ℝ] C₀(K, ℝ)` for compact `K`, `IsC0PositiveSemigroup` for a conjugated
semigroup is equivalent to `IsPositiveSemigroup`. -/
theorem isC0PositiveSemigroup_similar_iff (S : StronglyContinuousSemigroup C(K, ℝ)) :
    IsC0PositiveSemigroup
        (S.similar
          (ContinuousMap.liftZeroAtInftyLinearIsometryEquiv K ℝ ℝ).toContinuousLinearEquiv) ↔
      IsPositiveSemigroup S := by
  let e : C(K, ℝ) ≃ₗᵢ[ℝ] C₀(K, ℝ) := ContinuousMap.liftZeroAtInftyLinearIsometryEquiv K ℝ ℝ
  constructor
  · intro hC0 t f hf x
    have h := hC0 t (e.toContinuousLinearEquiv f)
      (fun y ↦ by simpa [LinearIsometryEquiv.coe_toContinuousLinearEquiv, e] using hf y) x
    simpa [StronglyContinuousSemigroup.similar_apply_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, e] using h
  · intro hK t f hf x
    have h := hK t (e.toContinuousLinearEquiv.symm f)
      (fun y ↦ by simpa [LinearIsometryEquiv.coe_toContinuousLinearEquiv, e] using hf y) x
    simpa [StronglyContinuousSemigroup.similar_apply_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, e] using h

private theorem similarIsometry_generator_eq_conj
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : ContractionSemigroup X) (e : X ≃ₗᵢ[ℝ] Y) :
    (S.similarIsometry e).toStronglyContinuousSemigroup.generator =
      PaperLib.LinearPMap.conj e.toLinearEquiv S.toStronglyContinuousSemigroup.generator := by
  rw [ContractionSemigroup.similarIsometry_toStronglyContinuousSemigroup]
  refine LinearPMap.ext ?_ fun y hy₁ _ ↦ ?_
  · ext y
    rw [StronglyContinuousSemigroup.generator_domain,
      StronglyContinuousSemigroup.mem_similar_domain_iff, PaperLib.LinearPMap.mem_conj_domain,
      StronglyContinuousSemigroup.generator_domain]
    rfl
  · have hy_dom :
        y ∈ (S.toStronglyContinuousSemigroup.similar e.toContinuousLinearEquiv).domain :=
      by rwa [← StronglyContinuousSemigroup.generator_domain]
    rw [PaperLib.LinearPMap.conj_apply]
    exact S.toStronglyContinuousSemigroup.similar_generator_apply e.toContinuousLinearEquiv hy_dom

/-- Under `C(K, ℝ) ≃ₗᵢ[ℝ] C₀(K, ℝ)` for compact `K`, `IsC0FellerGenerator` for a conjugated
operator is equivalent to `IsFellerGenerator`. -/
theorem isC0FellerGenerator_conj_iff (A : C(K, ℝ) →ₗ.[ℝ] C(K, ℝ)) :
    IsC0FellerGenerator
        (PaperLib.LinearPMap.conj
          (ContinuousMap.liftZeroAtInftyLinearIsometryEquiv K ℝ ℝ).toLinearEquiv A) ↔
      IsFellerGenerator A := by
  let e : C(K, ℝ) ≃ₗᵢ[ℝ] C₀(K, ℝ) := ContinuousMap.liftZeroAtInftyLinearIsometryEquiv K ℝ ℝ
  have he_symm : e.symm.toLinearEquiv = e.toLinearEquiv.symm := by ext; rfl
  constructor
  · rintro ⟨S, hpos, hgen⟩
    refine ⟨S.similarIsometry e.symm, ?_, ?_⟩
    · intro t f hf x
      have h := hpos t (e f) (fun y ↦ by simpa [e] using hf y) x
      simpa [ContractionSemigroup.similarIsometry_apply_apply, e] using h
    · rw [similarIsometry_generator_eq_conj, hgen, he_symm, PaperLib.LinearPMap.conj_symm_conj]
  · rintro ⟨S, hpos, hgen⟩
    refine ⟨S.similarIsometry e, ?_, ?_⟩
    · rw [ContractionSemigroup.similarIsometry_toStronglyContinuousSemigroup]
      exact (isC0PositiveSemigroup_similar_iff S.toStronglyContinuousSemigroup).mpr hpos
    · rw [similarIsometry_generator_eq_conj, hgen]

end CompactBridge

/-! ### 2. Feller–Hille–Yosida–Ray generation on non-compact `C₀(E, ℝ)` -/

section C0FellerGeneration

variable {E : Type*} [TopologicalSpace E]

/-- **Global maximum attainment on `C₀(E, ℝ)`**: if `f ∈ C₀(E, ℝ)` is strictly positive somewhere,
it attains a strictly positive global maximum on `E` without compactness. -/
theorem exists_isMax_of_pos_c0 (f : C₀(E, ℝ)) (hpos : ∃ y : E, 0 < f y) :
    ∃ x₀ : E, 0 < f x₀ ∧ ∀ x : E, f x ≤ f x₀ := by
  obtain ⟨y, hy⟩ := hpos
  obtain ⟨K, hKc, hKsub⟩ :=
    mem_cocompact.mp ((zero_at_infty f) (Metric.ball_mem_nhds 0 (half_pos hy)))
  have hnorm_lt : ∀ x ∉ K, |f x| < f y / 2 := fun x hx ↦ by simpa [Real.dist_eq] using hKsub hx
  have hyK : y ∈ K := by by_contra hny; linarith [hnorm_lt y hny, le_abs_self (f y)]
  obtain ⟨x₀, -, hx₀max⟩ := hKc.exists_isMaxOn ⟨y, hyK⟩ f.continuous.continuousOn
  have hfy_le : f y ≤ f x₀ := hx₀max hyK
  refine ⟨x₀, lt_of_lt_of_le hy hfy_le, fun x ↦ ?_⟩
  by_cases hx : x ∈ K
  · exact hx₀max hx
  · exact (le_abs_self (f x)).trans (by linarith [hy, hfy_le, hnorm_lt x hx])

/-- **Norm-attaining point on `C₀(E, ℝ)`**: every nonzero `f ∈ C₀(E, ℝ)` attains
`‖f‖ = |f x₀|`. -/
theorem exists_isMax_abs_c0 (f : C₀(E, ℝ)) (hf : f ≠ 0) :
    ∃ x₀ : E, ‖f‖ = |f x₀| ∧ ∀ x : E, |f x| ≤ |f x₀| := by
  have hpos : ∃ y : E, 0 < |f y| := by
    by_contra hno; push Not at hno
    exact hf (ZeroAtInftyContinuousMap.ext fun y ↦ abs_nonpos_iff.mp (hno y))
  let af : C₀(E, ℝ) :=
    { toFun := fun x ↦ |f x|, continuous_toFun := f.continuous.abs
      zero_at_infty' := by simpa only [abs_zero] using (zero_at_infty f).abs }
  obtain ⟨x₀, _, hx₀max⟩ := exists_isMax_of_pos_c0 af hpos
  exact ⟨x₀, le_antisymm ((ZeroAtInftyContinuousMap.norm_le (abs_nonneg _)).mpr hx₀max)
    (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x₀), hx₀max⟩

private theorem SatisfiesC0PositiveMaxPrinciple.mul_apply_le_norm_smul_sub
    {A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)} (hA : SatisfiesC0PositiveMaxPrinciple A) {lam : ℝ}
    (f : A.domain) {x₀ : E} (hfx₀ : 0 ≤ (f : C₀(E, ℝ)) x₀)
    (hmax : ∀ x : E, (f : C₀(E, ℝ)) x ≤ (f : C₀(E, ℝ)) x₀) :
    lam * (f : C₀(E, ℝ)) x₀ ≤ ‖lam • (f : C₀(E, ℝ)) - A f‖ := by
  have hAf : A f x₀ ≤ 0 := hA f x₀ hfx₀ hmax
  calc lam * (f : C₀(E, ℝ)) x₀
      ≤ lam * (f : C₀(E, ℝ)) x₀ - A f x₀ := by linarith
    _ = (lam • (f : C₀(E, ℝ)) - A f) x₀ := by simp
    _ ≤ |(lam • (f : C₀(E, ℝ)) - A f) x₀| := le_abs_self _
    _ ≤ ‖lam • (f : C₀(E, ℝ)) - A f‖ := by
        simpa [Real.norm_eq_abs] using (lam • (f : C₀(E, ℝ)) - A f).norm_coe_le_norm x₀

/-- **Dissipativity from the `C₀` positive maximum principle**. -/
theorem SatisfiesC0PositiveMaxPrinciple.isDissipative {A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)}
    (hA : SatisfiesC0PositiveMaxPrinciple A) : IsDissipative A := by
  intro lam _ f
  by_cases hf0 : (f : C₀(E, ℝ)) = 0
  · rw [hf0, norm_zero, mul_zero]; exact norm_nonneg _
  · obtain ⟨x₀, hnorm, hx₀max⟩ := exists_isMax_abs_c0 (f : C₀(E, ℝ)) hf0
    rw [hnorm]
    rcases le_total 0 ((f : C₀(E, ℝ)) x₀) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      exact hA.mul_apply_le_norm_smul_sub f hpos fun x ↦
        (le_abs_self _).trans ((hx₀max x).trans_eq (abs_of_nonneg hpos))
    · rw [abs_of_nonpos hneg]
      have hstep := hA.mul_apply_le_norm_smul_sub (lam := lam) (-f)
        (by simpa using neg_nonneg.mpr hneg) (fun x ↦ by
          change -((f : C₀(E, ℝ)) x) ≤ -((f : C₀(E, ℝ)) x₀)
          exact (neg_le_abs _).trans ((hx₀max x).trans_eq (abs_of_nonpos hneg)))
      have hneg_eq : lam • ((-f : A.domain) : C₀(E, ℝ)) - A (-f) =
          -(lam • (f : C₀(E, ℝ)) - A f) := by
        rw [Submodule.coe_neg, LinearPMap.map_neg, smul_neg]
        abel
      rw [hneg_eq, norm_neg] at hstep; simpa using hstep

/-- **Positivity of shifted solutions on `C₀(E, ℝ)`**: `0 < lam` and `lam • f - A f ≥ 0` imply
`f ≥ 0` pointwise. -/
theorem SatisfiesC0PositiveMaxPrinciple.nonneg_of_smul_sub_nonneg
    {A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)} (hA : SatisfiesC0PositiveMaxPrinciple A) {lam : ℝ}
    (hlam : 0 < lam) {f : A.domain}
    (hfg : ∀ x : E, 0 ≤ (lam • (f : C₀(E, ℝ)) - A f) x) :
    ∀ x : E, 0 ≤ (f : C₀(E, ℝ)) x := by
  by_contra hnot; push Not at hnot
  obtain ⟨y, hy⟩ := hnot
  obtain ⟨x₀, hx₀pos, hmax⟩ := exists_isMax_of_pos_c0 (-(f : C₀(E, ℝ)))
    ⟨y, by simpa using neg_pos.mpr hy⟩
  have hpmp : A (-f) x₀ ≤ 0 := hA (-f) x₀ hx₀pos.le fun z ↦ by
    change (-(f : C₀(E, ℝ))) z ≤ (-(f : C₀(E, ℝ))) x₀; exact hmax z
  have hAf : 0 ≤ A f x₀ := by rwa [LinearPMap.map_neg, neg_apply, neg_nonpos] at hpmp
  have hfx₀_neg : (f : C₀(E, ℝ)) x₀ < 0 := by simpa using hx₀pos
  have hg₀ : 0 ≤ lam * (f : C₀(E, ℝ)) x₀ - A f x₀ := by simpa using hfg x₀
  nlinarith

/-- **Resolvent positivity from the `C₀` positive maximum principle**. -/
theorem SatisfiesC0PositiveMaxPrinciple.resolvent_nonneg {A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)}
    (hA : SatisfiesC0PositiveMaxPrinciple A) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : lam ∈ LinearPMap.resolventSet A) {g : C₀(E, ℝ)} (hg : ∀ x : E, 0 ≤ g x) :
    ∀ x : E, 0 ≤ LinearPMap.resolvent A lam g x := by
  let f : A.domain := ⟨LinearPMap.resolvent A lam g, LinearPMap.resolvent_mem_domain hlam g⟩
  refine hA.nonneg_of_smul_sub_nonneg hlam0 (f := f) fun x ↦ ?_
  rw [show lam • (f : C₀(E, ℝ)) - A f = g from LinearPMap.smul_sub_apply_resolvent hlam g]
  exact hg x

/-- **Resolvent monotonicity** under `SatisfiesC0PositiveMaxPrinciple`. -/
theorem SatisfiesC0PositiveMaxPrinciple.resolvent_mono {A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)}
    (hA : SatisfiesC0PositiveMaxPrinciple A) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : lam ∈ LinearPMap.resolventSet A) {g₁ g₂ : C₀(E, ℝ)}
    (hgg : ∀ x : E, g₁ x ≤ g₂ x) :
    ∀ x : E, LinearPMap.resolvent A lam g₁ x ≤ LinearPMap.resolvent A lam g₂ x := fun x ↦ by
  have hdiff := hA.resolvent_nonneg hlam0 hlam (g := g₂ - g₁)
    (fun y ↦ sub_nonneg.mpr (hgg y)) x
  rwa [map_sub, sub_apply, sub_nonneg] at hdiff

/-- **Sub-Markovian resolvent bound**: `0 ≤ g ≤ 1` implies `0 ≤ lam * R(lam, A) g x ≤ 1`. -/
theorem SatisfiesC0PositiveMaxPrinciple.smul_resolvent_le_one {A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)}
    (hA : SatisfiesC0PositiveMaxPrinciple A) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : lam ∈ LinearPMap.resolventSet A) {g : C₀(E, ℝ)}
    (hg : ∀ x : E, 0 ≤ g x ∧ g x ≤ 1) (x : E) :
    0 ≤ lam * LinearPMap.resolvent A lam g x ∧ lam * LinearPMap.resolvent A lam g x ≤ 1 := by
  refine ⟨mul_nonneg hlam0.le (hA.resolvent_nonneg hlam0 hlam (fun y ↦ (hg y).1) x), ?_⟩
  have hgnorm : ‖g‖ ≤ 1 := (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun y ↦ by
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(hg y).1], (hg y).2⟩
  have hRnorm : ‖LinearPMap.resolvent A lam‖ ≤ lam⁻¹ :=
    (LinearPMap.isResolventAt_resolvent hlam).norm_le_inv hlam0 (hA.isDissipative lam hlam0)
  have hpt : LinearPMap.resolvent A lam g x ≤ ‖LinearPMap.resolvent A lam g‖ :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using
      (LinearPMap.resolvent A lam g).norm_coe_le_norm x)
  calc lam * LinearPMap.resolvent A lam g x
      ≤ lam * ‖LinearPMap.resolvent A lam g‖ := mul_le_mul_of_nonneg_left hpt hlam0.le
    _ ≤ lam * (‖LinearPMap.resolvent A lam‖ * ‖g‖) :=
        mul_le_mul_of_nonneg_left ((LinearPMap.resolvent A lam).le_opNorm g) hlam0.le
    _ ≤ lam * (lam⁻¹ * 1) := mul_le_mul_of_nonneg_left
        (mul_le_mul hRnorm hgnorm (norm_nonneg g) (inv_nonneg.mpr hlam0.le)) hlam0.le
    _ = 1 := by field_simp [hlam0.ne']

/-- **m-dissipativity from the `C₀` positive maximum principle and a positive range
condition**. -/
theorem SatisfiesC0PositiveMaxPrinciple.isMDissipative_of_surjective
    {A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)} (hA : SatisfiesC0PositiveMaxPrinciple A)
    (hsurj : ∃ lam : ℝ, 0 < lam ∧
      Function.Surjective fun f : A.domain ↦ lam • (f : C₀(E, ℝ)) - A f) :
    IsMDissipative A := ⟨hA.isDissipative, hsurj⟩

/-- **Feller–Hille–Yosida–Ray generation theorem on `C₀(E, ℝ)`**. -/
theorem SatisfiesC0PositiveMaxPrinciple.isC0FellerGenerator_of_dense_surjective
    {A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)} (hA : SatisfiesC0PositiveMaxPrinciple A)
    (hdense : Dense (A.domain : Set C₀(E, ℝ)))
    (hsurj : ∃ lam : ℝ, 0 < lam ∧
      Function.Surjective fun f : A.domain ↦ lam • (f : C₀(E, ℝ)) - A f) :
    IsC0FellerGenerator A := by
  have hm : IsMDissipative A := hA.isMDissipative_of_surjective hsurj
  obtain ⟨S, hgen⟩ := hm.exists_contractionSemigroup_generator_eq hdense
  let P : ConvexCone ℝ C₀(E, ℝ) :=
    { carrier := {f : C₀(E, ℝ) | ∀ x : E, 0 ≤ f x}
      smul_mem' := fun _ hc _ hf x ↦ mul_nonneg hc.le (hf x)
      add_mem' := fun _ hf _ hg x ↦ add_nonneg (hf x) (hg x) }
  have hPclosed : IsClosed (P : Set C₀(E, ℝ)) := by
    have heq : (P : Set C₀(E, ℝ)) =
        ⋂ x : E, (ZeroAtInftyContinuousMap.evalCLM ℝ x) ⁻¹' Set.Ici (0 : ℝ) := by ext f; simp [P]
    rw [heq]
    exact isClosed_iInter fun x ↦
      isClosed_Ici.preimage (ZeroAtInftyContinuousMap.evalCLM ℝ x).continuous
  have hmaps : ∀ t : ℝ≥0, MapsTo (S.toStronglyContinuousSemigroup t) (P : Set C₀(E, ℝ)) P := by
    refine (S.toStronglyContinuousSemigroup.mapsTo_convexCone_iff_forall_gt_mapsTo_resolvent
      S.hasGrowthBound hPclosed).mpr fun mu hmu g hg ↦ ?_
    rw [hgen]
    exact hA.resolvent_nonneg hmu (hm.mem_resolventSet hmu) hg
  exact ⟨S, fun t f hf x ↦ hmaps t hf x, hgen⟩

/-- **Converse of the `C₀`-Feller generation theorem**: every `C₀`-Feller generator satisfies the
positive maximum principle without compactness of `E`. -/
theorem IsC0FellerGenerator.satisfiesC0PositiveMaxPrinciple {A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)}
    (hA : IsC0FellerGenerator A) : SatisfiesC0PositiveMaxPrinciple A := by
  obtain ⟨S, hpos, rfl⟩ := hA
  intro f x₀ hfx₀ hmax
  have hdom : (f : C₀(E, ℝ)) ∈ S.toStronglyContinuousSemigroup.domain := by
    rw [← S.toStronglyContinuousSemigroup.generator_domain]; exact f.2
  let ev : C₀(E, ℝ) →L[ℝ] ℝ := ZeroAtInftyContinuousMap.evalCLM ℝ x₀
  have hlim_ev := (ev.continuous.tendsto (S.toStronglyContinuousSemigroup.generator f)).comp
    (S.toStronglyContinuousSemigroup.generator_tendsto ⟨(f : C₀(E, ℝ)), hdom⟩)
  rw [ZeroAtInftyContinuousMap.evalCLM_apply] at hlim_ev
  have hlim : Tendsto
      (fun t : ℝ ↦ ((1 / t) •
        (S.toStronglyContinuousSemigroup.realOperator t (f : C₀(E, ℝ)) - (f : C₀(E, ℝ)))) x₀)
      (𝓝[>] 0) (𝓝 (S.toStronglyContinuousSemigroup.generator f x₀)) :=
    hlim_ev.congr fun _ ↦ ZeroAtInftyContinuousMap.evalCLM_apply ℝ x₀ _
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [smul_apply, smul_eq_mul, sub_apply]
  refine mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr ht.le) ?_
  let fpos : C₀(E, ℝ) :=
    { toFun := fun x ↦ max ((f : C₀(E, ℝ)) x) 0
      continuous_toFun := (map_continuous (f : C₀(E, ℝ))).max continuous_const
      zero_at_infty' :=
        ((continuous_id.max continuous_const : Continuous fun r : ℝ ↦ max r 0).tendsto' 0 0
          (max_self 0)).comp (zero_at_infty (f : C₀(E, ℝ))) }
  have hmono : S.toStronglyContinuousSemigroup.realOperator t (f : C₀(E, ℝ)) x₀ ≤
      S.toStronglyContinuousSemigroup.realOperator t fpos x₀ := by
    rw [S.toStronglyContinuousSemigroup.realOperator_def]
    exact hpos.mono t.toNNReal (fun x ↦ le_max_left _ _) x₀
  have hfnorm : ‖fpos‖ ≤ (f : C₀(E, ℝ)) x₀ :=
    (ZeroAtInftyContinuousMap.norm_le hfx₀).mpr fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]; exact max_le (hmax x) hfx₀
  have hle_norm : S.toStronglyContinuousSemigroup.realOperator t fpos x₀ ≤
      ‖S.toStronglyContinuousSemigroup.realOperator t fpos‖ :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using
      (S.toStronglyContinuousSemigroup.realOperator t fpos).norm_coe_le_norm x₀)
  have hbound : S.toStronglyContinuousSemigroup.realOperator t fpos x₀ ≤ (f : C₀(E, ℝ)) x₀ :=
    calc S.toStronglyContinuousSemigroup.realOperator t fpos x₀
        ≤ ‖S.toStronglyContinuousSemigroup.realOperator t fpos‖ := hle_norm
      _ ≤ ‖S.toStronglyContinuousSemigroup.realOperator t‖ * ‖fpos‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖fpos‖ := mul_le_mul_of_nonneg_right (S.contracting_real t) (norm_nonneg fpos)
      _ ≤ (f : C₀(E, ℝ)) x₀ := by simpa using hfnorm
  linarith

/-- **Full Feller–Hille–Yosida–Ray characterization on `C₀(E, ℝ)`**. -/
theorem isC0FellerGenerator_iff_dense_pmp_surjective (A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)) :
    IsC0FellerGenerator A ↔
      Dense (A.domain : Set C₀(E, ℝ)) ∧
        SatisfiesC0PositiveMaxPrinciple A ∧
        ∃ lam : ℝ, 0 < lam ∧
          Function.Surjective fun f : A.domain ↦ lam • (f : C₀(E, ℝ)) - A f := by
  refine ⟨fun hA ↦ ?_, fun ⟨hdense, hpmp, hsurj⟩ ↦
    hpmp.isC0FellerGenerator_of_dense_surjective hdense hsurj⟩
  have hpmp := hA.satisfiesC0PositiveMaxPrinciple
  obtain ⟨S, -, rfl⟩ := hA
  have hlp := (exists_contractionSemigroup_generator_eq_iff
    S.toStronglyContinuousSemigroup.generator).mp ⟨S, rfl⟩
  exact ⟨hlp.1, hpmp, hlp.2.exists_smul_sub_surjective⟩

/-- Every `lam > 0` belongs to the resolvent set of a `C₀`-Feller generator `A`. -/
theorem IsC0FellerGenerator.mem_resolventSet {A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)}
    (hA : IsC0FellerGenerator A) {lam : ℝ} (hlam : 0 < lam) :
    lam ∈ LinearPMap.resolventSet A := by
  obtain ⟨S, -, rfl⟩ := hA; exact S.mem_resolventSet_generator hlam

/-- **Resolvent identity** for a `C₀`-Feller generator `A`. -/
theorem IsC0FellerGenerator.resolvent_sub_resolvent {A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)}
    (hA : IsC0FellerGenerator A) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    LinearPMap.resolvent A lam - LinearPMap.resolvent A mu =
      (mu - lam) • (LinearPMap.resolvent A lam ∘L LinearPMap.resolvent A mu) :=
  LinearPMap.resolvent_sub_resolvent (hA.mem_resolventSet hlam) (hA.mem_resolventSet hmu)

/-- Resolvents of a `C₀`-Feller generator at positive parameters commute. -/
theorem IsC0FellerGenerator.resolvent_comm {A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)}
    (hA : IsC0FellerGenerator A) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    LinearPMap.resolvent A lam ∘L LinearPMap.resolvent A mu =
      LinearPMap.resolvent A mu ∘L LinearPMap.resolvent A lam :=
  LinearPMap.resolvent_comm (hA.mem_resolventSet hlam) (hA.mem_resolventSet hmu)

/-- Resolvent positivity for a `C₀`-Feller generator `A` at any `lam > 0`. -/
theorem IsC0FellerGenerator.resolvent_nonneg {A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)}
    (hA : IsC0FellerGenerator A) {lam : ℝ} (hlam : 0 < lam) {g : C₀(E, ℝ)}
    (hg : ∀ x : E, 0 ≤ g x) (x : E) : 0 ≤ LinearPMap.resolvent A lam g x :=
  hA.satisfiesC0PositiveMaxPrinciple.resolvent_nonneg hlam (hA.mem_resolventSet hlam) hg x

/-- Sub-Markovian resolvent bound for a `C₀`-Feller generator `A`. -/
theorem IsC0FellerGenerator.smul_resolvent_le_one {A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)}
    (hA : IsC0FellerGenerator A) {lam : ℝ} (hlam : 0 < lam) {g : C₀(E, ℝ)}
    (hg : ∀ x : E, 0 ≤ g x ∧ g x ≤ 1) (x : E) :
    0 ≤ lam * LinearPMap.resolvent A lam g x ∧ lam * LinearPMap.resolvent A lam g x ≤ 1 :=
  hA.satisfiesC0PositiveMaxPrinciple.smul_resolvent_le_one hlam (hA.mem_resolventSet hlam) hg x

/-- The generator resolvent of a contraction semigroup on `C₀(E, ℝ)` agrees with its Laplace
resolvent for every `lam > 0`. -/
theorem contractionSemigroup_c0_resolvent_eq_laplace (S : ContractionSemigroup C₀(E, ℝ))
    {lam : ℝ} (hlam : 0 < lam) :
    LinearPMap.resolvent S.toStronglyContinuousSemigroup.generator lam = S.resolvent lam hlam :=
  S.generator_resolvent_eq hlam

/-- Sub-Markovian bound for the Laplace-transform resolvent on `C₀(E, ℝ)`. -/
theorem IsC0PositiveSemigroup.smul_resolvent_le_one {S : ContractionSemigroup C₀(E, ℝ)}
    (hS : IsC0PositiveSemigroup S.toStronglyContinuousSemigroup) {lam : ℝ} (hlam : 0 < lam)
    {g : C₀(E, ℝ)} (hg : ∀ x : E, 0 ≤ g x ∧ g x ≤ 1) (x : E) :
    0 ≤ lam * S.resolvent lam hlam g x ∧ lam * S.resolvent lam hlam g x ≤ 1 := by
  have hgen : IsC0FellerGenerator S.toStronglyContinuousSemigroup.generator := ⟨S, hS, rfl⟩
  simpa [S.generator_resolvent_eq hlam] using hgen.smul_resolvent_le_one hlam hg x

/-- **Classical Cauchy problem on `C₀(E, ℝ)`**: every orbit `t ↦ S.realOperator t f` of
`f ∈ D(S.generator)` is a classical solution of `u' = A u`. -/
theorem isClassicalSolution_c0 (S : StronglyContinuousSemigroup C₀(E, ℝ))
    (f : S.generator.domain) :
    IsClassicalSolution S.generator (f : C₀(E, ℝ))
      (fun t ↦ S.realOperator t (f : C₀(E, ℝ))) :=
  S.isClassicalSolution_realOperator ⟨(f : C₀(E, ℝ)), by rw [← S.generator_domain]; exact f.2⟩

/-- **Mild Cauchy problem on `C₀(E, ℝ)`**: every orbit `t ↦ S.realOperator t g` is a mild
solution of `u' = A u` for every `g ∈ C₀(E, ℝ)`. -/
theorem isMildSolution_c0 (S : StronglyContinuousSemigroup C₀(E, ℝ)) (g : C₀(E, ℝ)) :
    IsMildSolution S.generator g (fun t ↦ S.realOperator t g) := S.isMildSolution_realOperator g

/-- **Pointwise Kolmogorov forward equation on `C₀(E, ℝ)`**. -/
theorem c0_hasDerivWithinAt_forward (S : StronglyContinuousSemigroup C₀(E, ℝ))
    (f : S.generator.domain) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    HasDerivWithinAt (fun s : ℝ ↦ S.realOperator s (f : C₀(E, ℝ)) x)
      (S.generator ⟨S.realOperator t (f : C₀(E, ℝ)),
        (isClassicalSolution_c0 S f).mem_domain ht⟩ x) (Set.Ici 0) t := by
  have hd := (ZeroAtInftyContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivWithinAt t
    ((isClassicalSolution_c0 S f).hasDerivWithinAt ht)
  simpa only [Function.comp_def, ZeroAtInftyContinuousMap.evalCLM_apply] using hd

/-- **Pointwise Kolmogorov backward equation on `C₀(E, ℝ)`**. -/
theorem c0_hasDerivWithinAt_backward (S : StronglyContinuousSemigroup C₀(E, ℝ))
    (f : S.generator.domain) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    HasDerivWithinAt (fun s : ℝ ↦ S.realOperator s (f : C₀(E, ℝ)) x)
      (S.realOperator t (S.generator f) x) (Set.Ici 0) t := by
  have hf_dom : (f : C₀(E, ℝ)) ∈ S.domain := by rw [← S.generator_domain]; exact f.2
  have hcomm := S.realOperator_generator_map ⟨(f : C₀(E, ℝ)), hf_dom⟩ (s := t)
  simpa only [Submodule.coe_mk, ← hcomm] using c0_hasDerivWithinAt_forward S f ht x

private lemma c0_realOperator_eval_continuous (S : StronglyContinuousSemigroup C₀(E, ℝ))
    (g : C₀(E, ℝ)) (x : E) : Continuous (fun u : ℝ ↦ S.realOperator u g x) := by
  simpa only [Function.comp_def, ZeroAtInftyContinuousMap.evalCLM_apply] using
    (ZeroAtInftyContinuousMap.evalCLM ℝ x).continuous.comp (S.continuous_realOperator_apply g)

/-- **Integrated Kolmogorov backward equation on `[0, t]`**. -/
theorem c0_realOperator_sub_eq_integral_backward (S : StronglyContinuousSemigroup C₀(E, ℝ))
    (f : S.generator.domain) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    S.realOperator t (f : C₀(E, ℝ)) x - (f : C₀(E, ℝ)) x =
      ∫ u in (0 : ℝ)..t, S.realOperator u (S.generator f) x := by
  have hcont :=
    (c0_realOperator_eval_continuous S (f : C₀(E, ℝ)) x).continuousOn (s := Set.Icc 0 t)
  have hderiv : ∀ u ∈ Set.Ioo 0 t,
      HasDerivWithinAt (fun s ↦ S.realOperator s (f : C₀(E, ℝ)) x)
        (S.realOperator u (S.generator f) x) (Set.Ioi u) u :=
    fun u hu ↦ (c0_hasDerivWithinAt_backward S f hu.1.le x).mono (Set.Ioi_subset_Ici hu.1.le)
  have hint :=
    (c0_realOperator_eval_continuous S (S.generator f) x).intervalIntegrable (μ := volume) 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hcont hderiv hint,
    S.realOperator_zero_apply]

/-- **Integrated Kolmogorov backward equation on `[s, t]`**. -/
theorem c0_realOperator_sub_eq_integral_Icc (S : StronglyContinuousSemigroup C₀(E, ℝ))
    (f : S.generator.domain) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : E) :
    S.realOperator t (f : C₀(E, ℝ)) x - S.realOperator s (f : C₀(E, ℝ)) x =
      ∫ u in s..t, S.realOperator u (S.generator f) x := by
  have hc := c0_realOperator_eval_continuous S (S.generator f) x
  have h0s := c0_realOperator_sub_eq_integral_backward S f hs x
  have h0t := c0_realOperator_sub_eq_integral_backward S f (hs.trans hst) x
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s t)
  linarith

end C0FellerGeneration

end Semigroups

/-! ### 3. Public `ProbabilityTheory.FellerSemigroup` interface & Hille–Yosida theorem -/

namespace ProbabilityTheory

open Semigroups TauCeti.Semigroups

section PositiveMaxPrinciple

variable {E : Type*} [TopologicalSpace E]

/-- **Positive maximum principle** for a linear operator `(D, A)` on `C₀(E, ℝ)`: whenever
`f ∈ D` attains a nonnegative global maximum at `x₀ ∈ E`, we have `A f x₀ ≤ 0`. -/
def IsPositiveMaxPrinciple (D : Submodule ℝ C₀(E, ℝ)) (A : D →ₗ[ℝ] C₀(E, ℝ)) : Prop :=
  ∀ (f : D) (x₀ : E), 0 ≤ (f : C₀(E, ℝ)) x₀ →
    (∀ x : E, (f : C₀(E, ℝ)) x ≤ (f : C₀(E, ℝ)) x₀) → A f x₀ ≤ 0

/-- Definitional unfolding of `ProbabilityTheory.IsPositiveMaxPrinciple`. -/
theorem isPositiveMaxPrinciple_def (D : Submodule ℝ C₀(E, ℝ)) (A : D →ₗ[ℝ] C₀(E, ℝ)) :
    IsPositiveMaxPrinciple D A =
      (∀ (f : D) (x₀ : E), 0 ≤ (f : C₀(E, ℝ)) x₀ →
        (∀ x : E, (f : C₀(E, ℝ)) x ≤ (f : C₀(E, ℝ)) x₀) → A f x₀ ≤ 0) := by
  rw [IsPositiveMaxPrinciple]

/-- Logical characterization of `ProbabilityTheory.IsPositiveMaxPrinciple`. -/
@[simp, grind =]
theorem isPositiveMaxPrinciple_iff {D : Submodule ℝ C₀(E, ℝ)} {A : D →ₗ[ℝ] C₀(E, ℝ)} :
    IsPositiveMaxPrinciple D A ↔
      ∀ (f : D) (x₀ : E), 0 ≤ (f : C₀(E, ℝ)) x₀ →
        (∀ x : E, (f : C₀(E, ℝ)) x ≤ (f : C₀(E, ℝ)) x₀) → A f x₀ ≤ 0 := by
  rw [IsPositiveMaxPrinciple]

/-- Equivalence between `ProbabilityTheory.IsPositiveMaxPrinciple` and
`Semigroups.SatisfiesC0PositiveMaxPrinciple` for `LinearPMap.mk D A`. -/
theorem isPositiveMaxPrinciple_iff_satisfiesC0PositiveMaxPrinciple
    (D : Submodule ℝ C₀(E, ℝ)) (A : D →ₗ[ℝ] C₀(E, ℝ)) :
    IsPositiveMaxPrinciple D A ↔ SatisfiesC0PositiveMaxPrinciple (LinearPMap.mk D A) := by
  rw [isPositiveMaxPrinciple_iff, satisfiesC0PositiveMaxPrinciple_iff]; rfl

/-- Equivalence between `Semigroups.SatisfiesC0PositiveMaxPrinciple` and
`ProbabilityTheory.IsPositiveMaxPrinciple`. -/
theorem satisfiesC0PositiveMaxPrinciple_iff_isPositiveMaxPrinciple
    (A : C₀(E, ℝ) →ₗ.[ℝ] C₀(E, ℝ)) :
    SatisfiesC0PositiveMaxPrinciple A ↔ IsPositiveMaxPrinciple A.domain A.toFun := by
  rw [satisfiesC0PositiveMaxPrinciple_iff, isPositiveMaxPrinciple_iff]; rfl

end PositiveMaxPrinciple

/-- A **Feller semigroup** on `C₀(E, ℝ)`: a strongly continuous contraction semigroup that
preserves pointwise nonnegativity. -/
structure FellerSemigroup (E : Type*) [TopologicalSpace E] where
  /-- Underlying strongly continuous contraction semigroup on `C₀(E, ℝ)`. -/
  toSemigroup : ContractionSemigroup C₀(E, ℝ)
  /-- Pointwise positivity of the semigroup operators. -/
  isPositive : IsC0PositiveSemigroup toSemigroup.toStronglyContinuousSemigroup

namespace FellerSemigroup

section Methods

variable {E : Type*} [TopologicalSpace E]

/-- Extensionality for `ProbabilityTheory.FellerSemigroup` via `toSemigroup`. -/
@[ext]
theorem ext {T₁ T₂ : FellerSemigroup E} (h : T₁.toSemigroup = T₂.toSemigroup) : T₁ = T₂ := by
  cases T₁; cases T₂; simp only at h; subst h; rfl

/-- Underlying strongly continuous semigroup on `C₀(E, ℝ)`. -/
def toStronglyContinuousSemigroup (T : FellerSemigroup E) :
    StronglyContinuousSemigroup C₀(E, ℝ) :=
  T.toSemigroup.toStronglyContinuousSemigroup

/-- Definitional unfolding of `FellerSemigroup.toStronglyContinuousSemigroup`. -/
theorem toStronglyContinuousSemigroup_def (T : FellerSemigroup E) :
    T.toStronglyContinuousSemigroup = T.toSemigroup.toStronglyContinuousSemigroup := by
  rw [toStronglyContinuousSemigroup]

/-- Action of a Feller semigroup `T` at time `t : ℝ≥0` on `f : C₀(E, ℝ)`. -/
def apply (T : FellerSemigroup E) (t : ℝ≥0) (f : C₀(E, ℝ)) : C₀(E, ℝ) :=
  T.toSemigroup t f

/-- Definitional unfolding of `FellerSemigroup.apply`. -/
theorem apply_def (T : FellerSemigroup E) :
    T.apply = fun t f ↦ T.toSemigroup t f := by
  funext t f; rw [apply]

/-- Pointwise evaluation equation for `FellerSemigroup.apply`. -/
theorem apply_eq (T : FellerSemigroup E) (t : ℝ≥0) (f : C₀(E, ℝ)) :
    T.apply t f = T.toSemigroup t f := by rw [apply]

/-- Semigroup identity at time `t = 0`. -/
@[simp]
theorem apply_zero (T : FellerSemigroup E) (f : C₀(E, ℝ)) : T.apply 0 f = f := by
  rw [apply_eq, ← ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    T.toSemigroup.toStronglyContinuousSemigroup.map_zero]; rfl

/-- Semigroup composition law `T(s + t) f = T(s)(T(t) f)`. -/
theorem apply_add (T : FellerSemigroup E) (s t : ℝ≥0) (f : C₀(E, ℝ)) :
    T.apply (s + t) f = T.apply s (T.apply t f) := by
  rw [apply_eq, apply_eq, apply_eq, ← ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    ← ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    ← ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    T.toSemigroup.toStronglyContinuousSemigroup.map_add]; rfl

/-- Positivity of `FellerSemigroup.apply`. -/
theorem apply_nonneg (T : FellerSemigroup E) (t : ℝ≥0) {f : C₀(E, ℝ)}
    (hf : ∀ x : E, 0 ≤ f x) (x : E) : 0 ≤ T.apply t f x := by
  rw [apply_eq]; exact T.isPositive t f hf x

/-- Order-preservation of `FellerSemigroup.apply`. -/
theorem apply_mono (T : FellerSemigroup E) (t : ℝ≥0) {f g : C₀(E, ℝ)}
    (hfg : ∀ x : E, f x ≤ g x) (x : E) : T.apply t f x ≤ T.apply t g x := by
  rw [apply_eq, apply_eq]; exact T.isPositive.mono t hfg x

/-- Additivity of `FellerSemigroup.apply t`. -/
protected theorem map_add (T : FellerSemigroup E) (t : ℝ≥0) (f g : C₀(E, ℝ)) :
    T.apply t (f + g) = T.apply t f + T.apply t g := by
  rw [apply_eq, apply_eq, apply_eq, _root_.map_add]

/-- Subtractivity of `FellerSemigroup.apply t`. -/
protected theorem map_sub (T : FellerSemigroup E) (t : ℝ≥0) (f g : C₀(E, ℝ)) :
    T.apply t (f - g) = T.apply t f - T.apply t g := by
  rw [apply_eq, apply_eq, apply_eq, _root_.map_sub]

/-- Scalar homogeneity of `FellerSemigroup.apply t`. -/
protected theorem map_smul (T : FellerSemigroup E) (t : ℝ≥0) (c : ℝ) (f : C₀(E, ℝ)) :
    T.apply t (c • f) = c • T.apply t f := by
  rw [apply_eq, apply_eq, _root_.map_smul]

/-- Operator norm contraction bound `‖T.toSemigroup t‖ ≤ 1`. -/
theorem norm_le_one (T : FellerSemigroup E) (t : ℝ≥0) : ‖T.toSemigroup t‖ ≤ 1 :=
  T.toSemigroup.contracting t

/-- Vector contraction bound `‖T.apply t f‖ ≤ ‖f‖`. -/
theorem norm_apply_le (T : FellerSemigroup E) (t : ℝ≥0) (f : C₀(E, ℝ)) :
    ‖T.apply t f‖ ≤ ‖f‖ := by
  rw [apply_eq]
  calc ‖T.toSemigroup t f‖ ≤ ‖T.toSemigroup t‖ * ‖f‖ := (T.toSemigroup t).le_opNorm f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right (T.norm_le_one t) (norm_nonneg f)
    _ = ‖f‖ := one_mul ‖f‖

/-- Strong continuity at `t = 0`: `T.apply t f → f` in `C₀(E, ℝ)` as `t → 0`. -/
theorem continuousAt_zero (T : FellerSemigroup E) (f : C₀(E, ℝ)) :
    ContinuousAt (fun t : ℝ≥0 ↦ T.apply t f) 0 := by
  simpa only [apply_def, ContractionSemigroup.toStronglyContinuousSemigroup_apply] using
    T.toSemigroup.toStronglyContinuousSemigroup.continuousAt_zero f

/-- Domain of the infinitesimal generator of `T`. -/
def generatorDomain (T : FellerSemigroup E) : Submodule ℝ C₀(E, ℝ) :=
  T.toStronglyContinuousSemigroup.generator.domain

/-- Definitional unfolding of `FellerSemigroup.generatorDomain`. -/
theorem generatorDomain_def (T : FellerSemigroup E) :
    T.generatorDomain = T.toStronglyContinuousSemigroup.generator.domain := by
  rw [generatorDomain]

/-- Characterization of membership in `FellerSemigroup.generatorDomain`. -/
theorem mem_generatorDomain_iff (T : FellerSemigroup E) (f : C₀(E, ℝ)) :
    f ∈ T.generatorDomain ↔ f ∈ T.toStronglyContinuousSemigroup.generator.domain := by
  rw [generatorDomain]

/-- Infinitesimal generator of `T` as a linear map on `T.generatorDomain`. -/
def generator (T : FellerSemigroup E) : T.generatorDomain →ₗ[ℝ] C₀(E, ℝ) :=
  T.toStronglyContinuousSemigroup.generator.toFun

/-- Definitional unfolding of `FellerSemigroup.generator` as a `LinearPMap` equality. -/
theorem linearPMap_generator (T : FellerSemigroup E) :
    LinearPMap.mk T.generatorDomain T.generator = T.toStronglyContinuousSemigroup.generator := by
  refine LinearPMap.ext T.generatorDomain_def fun x hx₁ hx₂ ↦ ?_
  rw [generator]; rfl

/-- Evaluation of `FellerSemigroup.generator` via the underlying semigroup generator. -/
theorem generator_apply_eq (T : FellerSemigroup E) (f : T.generatorDomain) :
    T.generator f =
      T.toStronglyContinuousSemigroup.generator ⟨(f : C₀(E, ℝ)),
        (T.mem_generatorDomain_iff (f : C₀(E, ℝ))).mp f.2⟩ := by
  rw [generator]; rfl

/-- Resolvent operator `R(lam, A)` of `T` at parameter `lam : ℝ`. -/
def resolvent (T : FellerSemigroup E) (lam : ℝ) : C₀(E, ℝ) →L[ℝ] C₀(E, ℝ) :=
  LinearPMap.resolvent T.toStronglyContinuousSemigroup.generator lam

/-- Definitional unfolding of `FellerSemigroup.resolvent`. -/
theorem resolvent_def (T : FellerSemigroup E) (lam : ℝ) :
    T.resolvent lam = LinearPMap.resolvent T.toStronglyContinuousSemigroup.generator lam := by
  rw [resolvent]

/-- Every `lam > 0` lies in the resolvent set of `T`'s generator. -/
theorem mem_resolventSet (T : FellerSemigroup E) {lam : ℝ} (hlam : 0 < lam) :
    lam ∈ LinearPMap.resolventSet T.toStronglyContinuousSemigroup.generator :=
  T.toSemigroup.mem_resolventSet_generator hlam

/-- For `lam > 0`, `T.resolvent lam` coincides with the Laplace-transform resolvent. -/
theorem resolvent_eq_laplace (T : FellerSemigroup E) {lam : ℝ} (hlam : 0 < lam) :
    T.resolvent lam = T.toSemigroup.resolvent lam hlam := by
  rw [resolvent_def, toStronglyContinuousSemigroup_def]
  exact T.toSemigroup.generator_resolvent_eq hlam

/-- Resolvent identity for `FellerSemigroup.resolvent`. -/
theorem resolvent_identity (T : FellerSemigroup E) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    T.resolvent lam - T.resolvent mu =
      (mu - lam) • (T.resolvent lam ∘L T.resolvent mu) := by
  rw [resolvent_def, resolvent_def]
  exact LinearPMap.resolvent_sub_resolvent (T.mem_resolventSet hlam) (T.mem_resolventSet hmu)

/-- Resolvent commutativity for `FellerSemigroup.resolvent`. -/
theorem resolvent_comm (T : FellerSemigroup E) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    T.resolvent lam ∘L T.resolvent mu = T.resolvent mu ∘L T.resolvent lam := by
  rw [resolvent_def, resolvent_def]
  exact LinearPMap.resolvent_comm (T.mem_resolventSet hlam) (T.mem_resolventSet hmu)

/-- Positivity of `FellerSemigroup.resolvent` at `lam > 0`. -/
theorem resolvent_nonneg (T : FellerSemigroup E) {lam : ℝ} (hlam : 0 < lam) {g : C₀(E, ℝ)}
    (hg : ∀ x : E, 0 ≤ g x) (x : E) : 0 ≤ T.resolvent lam g x := by
  have hgen : IsC0FellerGenerator T.toStronglyContinuousSemigroup.generator :=
    ⟨T.toSemigroup, T.isPositive, rfl⟩
  rw [resolvent_def]
  exact hgen.resolvent_nonneg hlam hg x

/-- Sub-Markovian bound for `FellerSemigroup.resolvent`: `0 ≤ g ≤ 1` implies
`0 ≤ lam * T.resolvent lam g x ≤ 1`. -/
theorem smul_resolvent_le_one (T : FellerSemigroup E) {lam : ℝ} (hlam : 0 < lam) {g : C₀(E, ℝ)}
    (hg : ∀ x : E, 0 ≤ g x ∧ g x ≤ 1) (x : E) :
    0 ≤ lam * T.resolvent lam g x ∧ lam * T.resolvent lam g x ≤ 1 := by
  have hgen : IsC0FellerGenerator T.toStronglyContinuousSemigroup.generator :=
    ⟨T.toSemigroup, T.isPositive, rfl⟩
  rw [resolvent_def]
  exact hgen.smul_resolvent_le_one hlam hg x

/-- The infinitesimal generator of a `FellerSemigroup` is closed. -/
theorem isClosed_generator (T : FellerSemigroup E) :
    T.toStronglyContinuousSemigroup.generator.IsClosed :=
  T.toStronglyContinuousSemigroup.isClosed_generator

/-- The generator domain of a `FellerSemigroup` is dense in `C₀(E, ℝ)`. -/
theorem dense_generatorDomain (T : FellerSemigroup E) :
    Dense (T.generatorDomain : Set C₀(E, ℝ)) := by
  rw [generatorDomain_def, T.toStronglyContinuousSemigroup.generator_domain]
  exact T.toStronglyContinuousSemigroup.dense_domain

/-- Combined closedness and domain density of the generator of a `FellerSemigroup`. -/
theorem resolvent_isClosed_dense (T : FellerSemigroup E) :
    T.toStronglyContinuousSemigroup.generator.IsClosed ∧
      Dense (T.generatorDomain : Set C₀(E, ℝ)) :=
  ⟨T.isClosed_generator, T.dense_generatorDomain⟩

/-- Integrated Kolmogorov backward / Dynkin integral identity on `[s, t]` for a
`FellerSemigroup`. -/
theorem dynkin_integral_eq (T : FellerSemigroup E) (f : T.generatorDomain)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : E) :
    T.toStronglyContinuousSemigroup.realOperator t (f : C₀(E, ℝ)) x -
        T.toStronglyContinuousSemigroup.realOperator s (f : C₀(E, ℝ)) x =
      ∫ u in s..t, T.toStronglyContinuousSemigroup.realOperator u (T.generator f) x := by
  rw [generator_apply_eq]
  exact c0_realOperator_sub_eq_integral_Icc T.toStronglyContinuousSemigroup
    ⟨(f : C₀(E, ℝ)), (T.mem_generatorDomain_iff (f : C₀(E, ℝ))).mp f.2⟩ hs hst x

/-- Nonnegative-time Dynkin integral identity on `[s, t]` in `ℝ≥0` for a `FellerSemigroup`. -/
theorem dynkin_integral_eq_nnreal (T : FellerSemigroup E) (f : T.generatorDomain)
    {s t : ℝ≥0} (hst : s ≤ t) (x : E) :
    T.apply t (f : C₀(E, ℝ)) x - T.apply s (f : C₀(E, ℝ)) x =
      ∫ u in (s : ℝ)..(t : ℝ),
        T.toStronglyContinuousSemigroup.realOperator u (T.generator f) x := by
  have h := T.dynkin_integral_eq f s.coe_nonneg (NNReal.coe_le_coe.mpr hst) x
  simpa only [apply_eq, toStronglyContinuousSemigroup_def,
    StronglyContinuousSemigroup.realOperator_coe,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply] using h

/-- Every `FellerSemigroup` generator satisfies the positive maximum principle. -/
theorem hasPositiveMaxPrinciple (T : FellerSemigroup E) :
    IsPositiveMaxPrinciple T.generatorDomain T.generator := by
  rw [isPositiveMaxPrinciple_iff_satisfiesC0PositiveMaxPrinciple, linearPMap_generator]
  have hgen : IsC0FellerGenerator T.toStronglyContinuousSemigroup.generator :=
    ⟨T.toSemigroup, T.isPositive, rfl⟩
  exact hgen.satisfiesC0PositiveMaxPrinciple

/-- Predicate expressing that `T : FellerSemigroup E` has generator `(D, A)`. -/
def MatchesGenerator (T : FellerSemigroup E) (D : Submodule ℝ C₀(E, ℝ))
    (A : D →ₗ[ℝ] C₀(E, ℝ)) : Prop :=
  T.toStronglyContinuousSemigroup.generator = LinearPMap.mk D A

/-- Definitional unfolding of `FellerSemigroup.MatchesGenerator`. -/
theorem matchesGenerator_def (T : FellerSemigroup E) (D : Submodule ℝ C₀(E, ℝ))
    (A : D →ₗ[ℝ] C₀(E, ℝ)) :
    T.MatchesGenerator D A =
      (T.toStronglyContinuousSemigroup.generator = LinearPMap.mk D A) := by
  rw [MatchesGenerator]

/-- Logical characterization of `FellerSemigroup.MatchesGenerator`. -/
@[simp, grind =]
theorem matchesGenerator_iff {T : FellerSemigroup E} {D : Submodule ℝ C₀(E, ℝ)}
    {A : D →ₗ[ℝ] C₀(E, ℝ)} :
    T.MatchesGenerator D A ↔
      T.toStronglyContinuousSemigroup.generator = LinearPMap.mk D A := by
  rw [MatchesGenerator]

/-- Every `FellerSemigroup` matches its own `(T.generatorDomain, T.generator)`. -/
theorem matchesGenerator_self (T : FellerSemigroup E) :
    T.MatchesGenerator T.generatorDomain T.generator := by
  rw [matchesGenerator_iff, linearPMap_generator]

/-- **Hille–Yosida generation for `FellerSemigroup` (surjective range form)**: a densely
defined linear operator `(D, A)` satisfying the positive maximum principle and a positive range
condition `lam • I - A : D → C₀(E, ℝ)` surjective for some `lam > 0` uniquely determines a
`FellerSemigroup`. -/
theorem ofHilleYosida_of_surjective
    (D : Submodule ℝ C₀(E, ℝ)) (A : D →ₗ[ℝ] C₀(E, ℝ))
    (hDense : Dense (D : Set C₀(E, ℝ)))
    (hPMP : IsPositiveMaxPrinciple D A)
    (hSurj : ∃ lam : ℝ, 0 < lam ∧
      Function.Surjective fun f : D ↦ lam • (f : C₀(E, ℝ)) - A f) :
    ∃! T : FellerSemigroup E, T.MatchesGenerator D A := by
  have hPMP' : SatisfiesC0PositiveMaxPrinciple (LinearPMap.mk D A) :=
    (isPositiveMaxPrinciple_iff_satisfiesC0PositiveMaxPrinciple D A).mp hPMP
  have hFeller : IsC0FellerGenerator (LinearPMap.mk D A) :=
    hPMP'.isC0FellerGenerator_of_dense_surjective hDense hSurj
  obtain ⟨S, ⟨hpos, hgen⟩, huniq⟩ := hFeller.existsUnique
  refine ⟨⟨S, hpos⟩, ?_, fun T hT ↦ ?_⟩
  · dsimp only; rw [matchesGenerator_iff]; exact hgen
  · dsimp only at hT; rw [matchesGenerator_iff] at hT
    exact FellerSemigroup.ext (huniq T.toSemigroup ⟨T.isPositive, hT⟩)

private theorem surjective_one_sub_of_isClosed_dense_pmp
    (D : Submodule ℝ C₀(E, ℝ)) (A : D →ₗ[ℝ] C₀(E, ℝ))
    (hClosed : (LinearPMap.mk D A).IsClosed)
    (hPMP : IsPositiveMaxPrinciple D A)
    (hRange : Dense (Set.range (fun f : D ↦ (f : C₀(E, ℝ)) - A f))) :
    Function.Surjective fun f : D ↦ (1 : ℝ) • (f : C₀(E, ℝ)) - A f := by
  have hPMP' : SatisfiesC0PositiveMaxPrinciple (LinearPMap.mk D A) :=
    (isPositiveMaxPrinciple_iff_satisfiesC0PositiveMaxPrinciple D A).mp hPMP
  have hDiss : IsDissipative (LinearPMap.mk D A) := hPMP'.isDissipative
  let R : Set C₀(E, ℝ) := Set.range (fun f : D ↦ (f : C₀(E, ℝ)) - A f)
  have hR_seqClosed : IsSeqClosed R := by
    intro u y hu huy
    choose f hf using hu
    have hf_cauchy : CauchySeq fun n ↦ (f n : C₀(E, ℝ)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp huy.cauchySeq ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hdiff := hDiss 1 one_pos (f m - f n)
      rw [one_mul] at hdiff
      have hsub_val :
          (1 : ℝ) • ((f m - f n : D) : C₀(E, ℝ)) - (LinearPMap.mk D A) (f m - f n) =
            u m - u n := by
        rw [one_smul, Submodule.coe_sub]
        change (f m : C₀(E, ℝ)) - (f n : C₀(E, ℝ)) - A (f m - f n) = u m - u n
        rw [_root_.map_sub, ← hf m, ← hf n]
        change ((f m : C₀(E, ℝ)) - (f n : C₀(E, ℝ))) - (A (f m) - A (f n)) =
          ((f m : C₀(E, ℝ)) - A (f m)) - ((f n : C₀(E, ℝ)) - A (f n))
        abel
      rw [hsub_val] at hdiff
      calc dist (f m : C₀(E, ℝ)) (f n : C₀(E, ℝ))
          = ‖(f m : C₀(E, ℝ)) - (f n : C₀(E, ℝ))‖ := dist_eq_norm _ _
        _ ≤ ‖u m - u n‖ := hdiff
        _ = dist (u m) (u n) := (dist_eq_norm _ _).symm
        _ < ε := hN m hm n hn
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hf_cauchy
    have hAx : Tendsto (fun n ↦ A (f n)) atTop (𝓝 (x - y)) := by
      have heq : (fun n ↦ A (f n)) = fun n ↦ (f n : C₀(E, ℝ)) - u n := funext fun n ↦ by
        have hfn : (f n : C₀(E, ℝ)) - A (f n) = u n := hf n
        rw [← hfn]; abel
      rw [heq]; exact hx.sub huy
    have hpair : Tendsto (fun n ↦ ((f n : C₀(E, ℝ)), A (f n))) atTop (𝓝 (x, x - y)) :=
      hx.prodMk_nhds hAx
    have hmem_graph : ∀ n, ((f n : C₀(E, ℝ)), A (f n)) ∈
        ((LinearPMap.mk D A).graph : Set (C₀(E, ℝ) × C₀(E, ℝ))) := fun n ↦
      (LinearPMap.mem_graph_iff (LinearPMap.mk D A)).mpr ⟨f n, rfl, rfl⟩
    have hlim_graph : (x, x - y) ∈ (LinearPMap.mk D A).graph :=
      (hClosed.isSeqClosed : IsSeqClosed ((LinearPMap.mk D A).graph : Set (C₀(E, ℝ) × C₀(E, ℝ))))
        hmem_graph hpair
    obtain ⟨g, hgx, hgA⟩ := (LinearPMap.mem_graph_iff (LinearPMap.mk D A)).mp hlim_graph
    refine ⟨g, ?_⟩
    dsimp only
    have hgA' : A g = (x, x - y).2 := hgA
    rw [hgx, hgA']; dsimp only; abel
  have hR_closed : IsClosed R := hR_seqClosed.isClosed
  have hR_univ : R = Set.univ := by rw [← hR_closed.closure_eq, hRange.closure_eq]
  intro y
  have hy : y ∈ R := hR_univ.symm ▸ Set.mem_univ y
  obtain ⟨f, hf⟩ := hy
  exact ⟨f, by simpa only [one_smul] using hf⟩

/-- **Hille–Yosida generation for `FellerSemigroup` (closed graph form)**: if `(D, A)` has a
closed graph, dense domain, satisfies the positive maximum principle, and `(I - A)(D)` is dense in
`C₀(E, ℝ)`, then `(D, A)` generates a unique `FellerSemigroup`. -/
theorem ofHilleYosida_of_isClosed
    (D : Submodule ℝ C₀(E, ℝ)) (A : D →ₗ[ℝ] C₀(E, ℝ))
    (hDense : Dense (D : Set C₀(E, ℝ)))
    (hClosed : (LinearPMap.mk D A).IsClosed)
    (hPMP : IsPositiveMaxPrinciple D A)
    (hRange : Dense (Set.range (fun f : D ↦ (f : C₀(E, ℝ)) - A f))) :
    ∃! T : FellerSemigroup E, T.MatchesGenerator D A :=
  ofHilleYosida_of_surjective D A hDense hPMP
    ⟨1, one_pos, surjective_one_sub_of_isClosed_dense_pmp D A hClosed hPMP hRange⟩

end Methods

/-- **Hille–Yosida–Ray theorem for `FellerSemigroup`**: a densely defined operator `(D, A)`
with closed graph (closed image of `f ↦ (f, A f)`), satisfying the positive maximum principle, and
with dense range `(I - A)(D)` generates a unique `FellerSemigroup`. -/
theorem ofHilleYosida {E : Type*} [TopologicalSpace E]
    (D : Submodule ℝ C₀(E, ℝ)) (A : D →ₗ[ℝ] C₀(E, ℝ))
    (hDense : Dense (D : Set C₀(E, ℝ)))
    (hClosed : IsClosedMap (fun f : D ↦ ((f : C₀(E, ℝ)), A f)))
    (hPMP : IsPositiveMaxPrinciple D A)
    (hRange : Dense (Set.range (fun f : D ↦ (f : C₀(E, ℝ)) - A f))) :
    ∃! T : FellerSemigroup E, T.MatchesGenerator D A := by
  have hClosed_graph : (LinearPMap.mk D A).IsClosed := by
    rw [LinearPMap.IsClosed]
    have hgraph_eq : ((LinearPMap.mk D A).graph : Set (C₀(E, ℝ) × C₀(E, ℝ))) =
        Set.range (fun f : D ↦ ((f : C₀(E, ℝ)), A f)) := by
      ext ⟨x, y⟩
      simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_range]
      exact ⟨fun ⟨f, hfx, hfy⟩ ↦ ⟨f, Prod.ext hfx hfy⟩,
        fun ⟨f, hf⟩ ↦ ⟨f, congrArg Prod.fst hf, congrArg Prod.snd hf⟩⟩
    rw [hgraph_eq]
    exact hClosed.isClosed_range
  exact ofHilleYosida_of_isClosed D A hDense hClosed_graph hPMP hRange

end FellerSemigroup

end ProbabilityTheory

end
