module

public import PaperLib.Analysis.Semigroups.C0Semigroup.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
public import TauCeti.Analysis.Semigroups.Generator.Basic
public import TauCeti.Analysis.Semigroups.Generator.Closed
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
public import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
public import TauCeti.Analysis.Semigroups.Resolvent.Basic
public import TauCeti.Analysis.Semigroups.Resolvent.Identity

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Semigroups.Generator.Invariance
import TauCeti.Analysis.Semigroups.Generator.Uniqueness

/-!
# Infinitesimal Generators and Laplace-Transform Resolvents of `C₀`-Semigroups

Infinitesimal generator theory for strongly continuous one-parameter operator semigroups
`OperatorSemigroup.C0Semigroup 𝕜 E` over an `RCLike` scalar field `𝕜`:

* Domain `T.genDomain : Submodule 𝕜 E`, linear generator `T.generator : T.genDomain →ₗ[𝕜] E`,
  and unbounded operator wrapper `T.generatorPMap : E →ₗ.[𝕜] E`, bridged cleanly to `TauCeti`'s
  real and complex semigroup generators.
* Explicit generator identifications for bounded generators (`generator_ofBounded`), identity
  semigroups (`generator_id`), exponential rescalings (`generator_rescale`), and imaginary-axis
  phase shifts (`generator_phaseShift`).
* Fundamental Banach-space theorems: domain invariance and commutation
  (`op_mem_genDomain`, `generator_op`), orbit differentiability (`hasDerivWithinAt_op`),
  Bochner integral identity (`intervalIntegral_op_mem_genDomain`,
  `generator_intervalIntegral_op`), density of the domain (`dense_genDomain`), and closedness
  of the generator graph (`isClosed_generatorPMap`, `isClosed_generator_graph`).
* Laplace-transform resolvent `T.resolvent hb lam hlam : E →L[𝕜] E` on the right half-plane
  `RCLike.re lam > ω`, with Hille--Yosida norm estimate `‖R(λ)‖ ≤ M / (Re λ - ω)`, two-sided
  inverse identities `(λ - A) R(λ) x = x` and `R(λ) (λ - A) x = x`, first resolvent identity,
  uniqueness of classical orbits from `x₀ ∈ D(A)`, and semigroup determination by its generator.

## Main declarations

* `OperatorSemigroup.C0Semigroup.genDomain`, `OperatorSemigroup.C0Semigroup.generator`,
  `OperatorSemigroup.C0Semigroup.generatorPMap`.
* `OperatorSemigroup.C0Semigroup.genDomain_ofBounded`,
  `OperatorSemigroup.C0Semigroup.generator_ofBounded`,
  `OperatorSemigroup.C0Semigroup.genDomain_rescale`,
  `OperatorSemigroup.C0Semigroup.generator_rescale`,
  `OperatorSemigroup.C0Semigroup.genDomain_phaseShift`,
  `OperatorSemigroup.C0Semigroup.generator_phaseShift`.
* `OperatorSemigroup.C0Semigroup.op_mem_genDomain`,
  `OperatorSemigroup.C0Semigroup.generator_op`,
  `OperatorSemigroup.C0Semigroup.hasDerivWithinAt_op`,
  `OperatorSemigroup.C0Semigroup.intervalIntegral_op_mem_genDomain`,
  `OperatorSemigroup.C0Semigroup.generator_intervalIntegral_op`.
* `OperatorSemigroup.C0Semigroup.dense_genDomain`,
  `OperatorSemigroup.C0Semigroup.isClosed_generatorPMap`,
  `OperatorSemigroup.C0Semigroup.isClosed_generator_graph`.
* `OperatorSemigroup.C0Semigroup.resolvent`, `OperatorSemigroup.C0Semigroup.resolvent_apply`,
  `OperatorSemigroup.C0Semigroup.norm_resolvent_le`,
  `OperatorSemigroup.C0Semigroup.resolvent_mem_genDomain`,
  `OperatorSemigroup.C0Semigroup.resolvent_right_inv`,
  `OperatorSemigroup.C0Semigroup.resolvent_left_inv`,
  `OperatorSemigroup.C0Semigroup.resolvent_sub_resolvent`,
  `OperatorSemigroup.C0Semigroup.eq_op_of_hasDerivWithinAt`,
  `OperatorSemigroup.C0Semigroup.eqOn_nonneg_of_generator_eq`.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Graduate Texts in Mathematics 194, Springer, 2000, Chapter II, Section 1.
* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Applied Mathematical Sciences 44, Springer, 1983, Chapter 1, Sections 1.2 and 1.5.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

universe u v

namespace OperatorSemigroup.C0Semigroup

/-! ### Infinitesimal Generator Domain and Linear Map -/

section Definition

variable {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The domain `D(A)` of the infinitesimal generator of a `C₀`-semigroup `T`: the `𝕜`-linear
subspace of vectors `x : E` for which `t⁻¹ • (T(t) x - x)` converges as `t → 0⁺`. -/
def genDomain (T : C0Semigroup 𝕜 E) : Submodule 𝕜 E where
  carrier := {x : E | ∃ y : E, Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : 𝕜) • (T.op t x - x))
    (𝓝[>] 0) (𝓝 y)}
  zero_mem' := ⟨0, by simp [sub_self, smul_zero]⟩
  add_mem' := by
    rintro x y ⟨ax, hax⟩ ⟨ay, hay⟩
    refine ⟨ax + ay, (hax.add hay).congr fun t ↦ ?_⟩
    rw [← smul_add, ← add_sub_add_comm, ← (T.op t).map_add]
  smul_mem' := by
    rintro c x ⟨ax, hax⟩
    refine ⟨c • ax, (hax.const_smul c).congr fun t ↦ ?_⟩
    rw [smul_comm, smul_sub, ← (T.op t).map_smul]

@[simp, grind =]
theorem mem_genDomain_iff (T : C0Semigroup 𝕜 E) (x : E) :
    x ∈ T.genDomain ↔
      ∃ y : E, Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : 𝕜) • (T.op t x - x)) (𝓝[>] 0) (𝓝 y) := by
  rw [genDomain]
  rfl

/-- Real-scalar form of membership in `T.genDomain` when `[NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]`
is available. -/
theorem mem_genDomain_iff_real [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (T : C0Semigroup 𝕜 E) (x : E) :
    x ∈ T.genDomain ↔
      ∃ y : E, Tendsto (fun t : ℝ ↦ t⁻¹ • (T.op t x - x)) (𝓝[>] 0) (𝓝 y) := by
  rw [mem_genDomain_iff]
  simp_rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]

/-- The infinitesimal generator `A : T.genDomain →ₗ[𝕜] E` of a `C₀`-semigroup `T`, sending
`x ∈ T.genDomain` to `lim_{t → 0⁺} t⁻¹ • (T(t) x - x)`. -/
def generator (T : C0Semigroup 𝕜 E) : T.genDomain →ₗ[𝕜] E where
  toFun x := Classical.choose ((T.mem_genDomain_iff x.1).mp x.2)
  map_add' x y := by
    have hx := Classical.choose_spec ((T.mem_genDomain_iff x.1).mp x.2)
    have hy := Classical.choose_spec ((T.mem_genDomain_iff y.1).mp y.2)
    have hxy := Classical.choose_spec ((T.mem_genDomain_iff (x + y).1).mp (x + y).2)
    have hsum : Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : 𝕜) • (T.op t (x.1 + y.1) - (x.1 + y.1)))
        (𝓝[>] 0) (𝓝 (Classical.choose ((T.mem_genDomain_iff x.1).mp x.2) +
          Classical.choose ((T.mem_genDomain_iff y.1).mp y.2))) := by
      refine (hx.add hy).congr fun t ↦ ?_
      rw [← smul_add, ← add_sub_add_comm, ← (T.op t).map_add]
    exact tendsto_nhds_unique hxy hsum
  map_smul' c x := by
    have hx := Classical.choose_spec ((T.mem_genDomain_iff x.1).mp x.2)
    have hcx := Classical.choose_spec ((T.mem_genDomain_iff (c • x).1).mp (c • x).2)
    have hsmul : Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : 𝕜) • (T.op t (c • x.1) - c • x.1))
        (𝓝[>] 0) (𝓝 (c • Classical.choose ((T.mem_genDomain_iff x.1).mp x.2))) := by
      refine (hx.const_smul c).congr fun t ↦ ?_
      rw [smul_comm, smul_sub, ← (T.op t).map_smul]
    exact tendsto_nhds_unique hcx hsmul

/-- Defining limit property of `T.generator`: `t⁻¹ • (T(t) x - x) → T.generator x` as `t → 0⁺`. -/
theorem generator_tendsto (T : C0Semigroup 𝕜 E) (x : T.genDomain) :
    Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : 𝕜) • (T.op t x - x)) (𝓝[>] 0) (𝓝 (T.generator x)) := by
  exact Classical.choose_spec ((T.mem_genDomain_iff x.1).mp x.2)

/-- Real-scalar form of `generator_tendsto`. -/
theorem generator_tendsto_real [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (T : C0Semigroup 𝕜 E) (x : T.genDomain) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (T.op t x - x)) (𝓝[>] 0) (𝓝 (T.generator x)) := by
  simpa only [RCLike.real_smul_eq_coe_smul (K := 𝕜)] using T.generator_tendsto x

/-- If `t⁻¹ • (T(t) x - x) → y` as `t → 0⁺`, then `x ∈ T.genDomain` and `T.generator ⟨x, _⟩ = y`. -/
theorem generator_eq_of_tendsto (T : C0Semigroup 𝕜 E) {x y : E}
    (h : Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : 𝕜) • (T.op t x - x)) (𝓝[>] 0) (𝓝 y)) :
    ∃ hx : x ∈ T.genDomain, T.generator ⟨x, hx⟩ = y := by
  have hx : x ∈ T.genDomain := (T.mem_genDomain_iff x).mpr ⟨y, h⟩
  exact ⟨hx, tendsto_nhds_unique (T.generator_tendsto ⟨x, hx⟩) h⟩

/-- Uniqueness of `T.generator` value from a known right-hand difference-quotient limit. -/
theorem generator_eq_of_tendsto_mem (T : C0Semigroup 𝕜 E) {x : E} (hx : x ∈ T.genDomain) {y : E}
    (h : Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : 𝕜) • (T.op t x - x)) (𝓝[>] 0) (𝓝 y)) :
    T.generator ⟨x, hx⟩ = y :=
  tendsto_nhds_unique (T.generator_tendsto ⟨x, hx⟩) h

/-- The infinitesimal generator packaged as a partially defined unbounded linear operator
`E →ₗ.[𝕜] E`. -/
def generatorPMap (T : C0Semigroup 𝕜 E) : E →ₗ.[𝕜] E :=
  ⟨T.genDomain, T.generator⟩

@[simp, grind =]
theorem generatorPMap_domain (T : C0Semigroup 𝕜 E) :
    T.generatorPMap.domain = T.genDomain := by
  rw [generatorPMap]

@[simp, grind =]
theorem generatorPMap_apply (T : C0Semigroup 𝕜 E) (x : T.generatorPMap.domain) :
    T.generatorPMap x = T.generator ⟨x.1, T.generatorPMap_domain ▸ x.2⟩ := by
  change T.generator ⟨x.1, _⟩ = T.generator ⟨x.1, _⟩
  rfl

end Definition

/-! ### Bridges to `TauCeti` Generators -/

section GeneratorBridges

variable {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Membership in `T.genDomain` coincides with membership in the `TauCeti` real generator
domain `T.toStronglyContinuousSemigroup.domain`. -/
theorem mem_genDomain_iff_toStronglyContinuousSemigroup [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (T : C0Semigroup 𝕜 E) (x : E) :
    x ∈ T.genDomain ↔ x ∈ T.toStronglyContinuousSemigroup.domain := by
  rw [T.mem_genDomain_iff_real x,
    TauCeti.Semigroups.StronglyContinuousSemigroup.mem_domain_iff_tendsto]
  refine exists_congr fun y ↦ tendsto_congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [one_div, T.toStronglyContinuousSemigroup_realOperator_apply (le_of_lt ht) x]

/-- The generator of `T` agrees pointwise with the generator of
`T.toStronglyContinuousSemigroup`. -/
theorem generator_eq_toStronglyContinuousSemigroup [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (T : C0Semigroup 𝕜 E) (x : T.genDomain) :
    T.generator x =
      T.toStronglyContinuousSemigroup.generator
        ⟨x.1, by
          rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
          exact (T.mem_genDomain_iff_toStronglyContinuousSemigroup x.1).mp x.2⟩ := by
  have hlim : Tendsto
      (fun t : ℝ ↦ (1 / t) • (T.toStronglyContinuousSemigroup.realOperator t x.1 - x.1))
      (𝓝[>] 0) (𝓝 (T.generator x)) := by
    refine (T.generator_tendsto_real x).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [one_div, T.toStronglyContinuousSemigroup_realOperator_apply (le_of_lt ht) x.1]
  exact (T.toStronglyContinuousSemigroup.generator_eq_of_tendsto
    ((T.mem_genDomain_iff_toStronglyContinuousSemigroup x.1).mp x.2) hlim).symm

/-- For `𝕜 = ℂ`, `T.generatorPMap` equals `TauCeti`'s `complexGenerator`. -/
theorem generatorPMap_eq_complexGenerator {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : C0Semigroup ℂ F) :
    T.generatorPMap =
      T.toStronglyContinuousSemigroup.complexGenerator
        T.toStronglyContinuousSemigroup_isComplexLinear := by
  apply LinearPMap.ext
  · ext x
    rw [generatorPMap_domain,
      TauCeti.Semigroups.StronglyContinuousSemigroup.complexGenerator_domain,
      TauCeti.Semigroups.StronglyContinuousSemigroup.mem_complexDomain_iff,
      T.mem_genDomain_iff_toStronglyContinuousSemigroup]
  · intro x hx hy
    rw [generatorPMap_apply,
      TauCeti.Semigroups.StronglyContinuousSemigroup.complexGenerator_apply,
      T.generator_eq_toStronglyContinuousSemigroup]

end GeneratorBridges

/-! ### Explicit Generators: Bounded Operators, Identity, Rescaling, Phase Shift -/

section ExplicitGenerators

variable {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma tendsto_inv_smul_exp_sub_id [CompleteSpace E] (A : E →L[𝕜] E) (x : E) :
    Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : 𝕜) • (NormedSpace.exp ((t : 𝕜) • A) x - x))
      (𝓝[>] 0) (𝓝 (A x)) := by
  have hderiv : HasDerivAt (fun z : 𝕜 ↦ NormedSpace.exp (z • A)) A 0 := by
    simpa [zero_smul, NormedSpace.exp_zero, one_mul] using hasDerivAt_exp_smul_const A (0 : 𝕜)
  have hderiv_x : HasDerivAt (fun z : 𝕜 ↦ NormedSpace.exp (z • A) x) (A x) 0 := by
    have h := hderiv.clm_apply (hasDerivAt_const (0 : 𝕜) x)
    rwa [ContinuousLinearMap.map_zero, add_zero] at h
  rw [hasDerivAt_iff_tendsto_slope] at hderiv_x
  have hcomp : Tendsto ((↑) : ℝ → 𝕜) (𝓝[>] 0) (𝓝[≠] (0 : 𝕜)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto ((↑) : ℝ → 𝕜) (𝓝 (0 : ℝ)) (𝓝 (0 : 𝕜)) := by
        simpa using ((RCLike.continuous_ofReal (K := 𝕜)).continuousAt (x := (0 : ℝ))).tendsto
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact RCLike.ofReal_ne_zero.mpr (ne_of_gt ht)
  refine (hderiv_x.comp hcomp).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [Function.comp_def, slope_def_module, sub_zero, zero_smul,
    NormedSpace.exp_zero, one_apply_eq_self, RCLike.ofReal_inv]

/-- Every vector belongs to the generator domain of `ofBounded A`. -/
theorem mem_genDomain_ofBounded [CompleteSpace E] (A : E →L[𝕜] E) (x : E) :
    x ∈ (ofBounded A).genDomain :=
  ((ofBounded A).mem_genDomain_iff x).mpr ⟨A x, by
    simpa [ofBounded_op_apply] using tendsto_inv_smul_exp_sub_id A x⟩

@[simp]
theorem genDomain_ofBounded [CompleteSpace E] (A : E →L[𝕜] E) :
    (ofBounded A).genDomain = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ mem_genDomain_ofBounded A x

/-- The infinitesimal generator of `ofBounded A` is `A` itself. -/
@[simp, grind =]
theorem generator_ofBounded [CompleteSpace E] (A : E →L[𝕜] E)
    (x : (ofBounded A).genDomain) :
    (ofBounded A).generator x = A x :=
  (ofBounded A).generator_eq_of_tendsto_mem x.2 (by
    simpa [ofBounded_op_apply] using tendsto_inv_smul_exp_sub_id A x.1)

@[simp]
theorem genDomain_id : (C0Semigroup.id 𝕜 E).genDomain = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  rw [mem_genDomain_iff]
  refine ⟨0, ?_⟩
  simp

@[simp, grind =]
theorem generator_id (x : (C0Semigroup.id 𝕜 E).genDomain) :
    (C0Semigroup.id 𝕜 E).generator x = 0 :=
  (C0Semigroup.id 𝕜 E).generator_eq_of_tendsto_mem x.2 (by simp)

private lemma tendsto_scalar_exp_slope (c : 𝕜) :
    Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : 𝕜) * (NormedSpace.exp ((t : 𝕜) * c) - 1))
      (𝓝[>] 0) (𝓝 c) := by
  have hderiv : HasDerivAt (fun z : 𝕜 ↦ NormedSpace.exp (z * c)) c 0 := by
    have h := hasDerivAt_exp_smul_const c (0 : 𝕜)
    simpa [smul_eq_mul, zero_mul, NormedSpace.exp_zero, one_mul] using h
  rw [hasDerivAt_iff_tendsto_slope] at hderiv
  have hcomp : Tendsto ((↑) : ℝ → 𝕜) (𝓝[>] 0) (𝓝[≠] (0 : 𝕜)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto ((↑) : ℝ → 𝕜) (𝓝 (0 : ℝ)) (𝓝 (0 : 𝕜)) := by
        simpa using ((RCLike.continuous_ofReal (K := 𝕜)).continuousAt (x := (0 : ℝ))).tendsto
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact RCLike.ofReal_ne_zero.mpr (ne_of_gt ht)
  refine (hderiv.comp hcomp).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [Function.comp_def, slope_def_field, sub_zero, zero_mul, NormedSpace.exp_zero,
    RCLike.ofReal_inv, div_eq_inv_mul]

private lemma tendsto_exp_mul_genQuot (T : C0Semigroup 𝕜 E) (c : 𝕜) (x y : E)
    (h : Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : 𝕜) • (T.op t x - x)) (𝓝[>] 0) (𝓝 y)) :
    Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : 𝕜) • (NormedSpace.exp ((t : 𝕜) * c) • T.op t x - x))
      (𝓝[>] 0) (𝓝 (y + c • x)) := by
  have hexp0 : Tendsto (fun t : ℝ ↦ NormedSpace.exp ((t : 𝕜) * c)) (𝓝[>] 0) (𝓝 (1 : 𝕜)) := by
    have hcont : Continuous fun t : ℝ ↦ NormedSpace.exp ((t : 𝕜) * c) :=
      (NormedSpace.exp_continuous (𝔸 := 𝕜)).comp
        (RCLike.continuous_ofReal.mul continuous_const)
    have h0 : Tendsto (fun t : ℝ ↦ NormedSpace.exp ((t : 𝕜) * c)) (𝓝 (0 : ℝ)) (𝓝 (1 : 𝕜)) := by
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  have h1 := hexp0.smul h
  rw [one_smul] at h1
  have h2 := (tendsto_scalar_exp_slope c).smul_const x
  refine (h1.add h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  have hdecomp :
      NormedSpace.exp ((t : 𝕜) * c) • T.op t x - x =
        NormedSpace.exp ((t : 𝕜) * c) • (T.op t x - x) +
          (NormedSpace.exp ((t : 𝕜) * c) - 1) • x := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [hdecomp, smul_add, smul_smul, smul_smul, smul_smul, mul_comm (NormedSpace.exp ((t : 𝕜) * c))]

/-- Rescaling preserves the generator domain: `D(A - ω I) = D(A)`. -/
@[simp]
theorem genDomain_rescale (T : C0Semigroup 𝕜 E) (ω : ℝ) :
    (T.rescale ω).genDomain = T.genDomain := by
  ext x
  constructor
  · intro hx
    have h := tendsto_exp_mul_genQuot (T.rescale ω) (ω : 𝕜) x ((T.rescale ω).generator ⟨x, hx⟩)
      ((T.rescale ω).generator_tendsto ⟨x, hx⟩)
    rw [T.mem_genDomain_iff]
    refine ⟨(T.rescale ω).generator ⟨x, hx⟩ + (ω : 𝕜) • x, ?_⟩
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [rescale_op_apply, smul_smul, ← RCLike.ofReal_mul, RCLike.exp_ofReal,
      ← Real.exp_add]
    have hzero : t * ω + -(ω * t) = 0 := by ring
    rw [hzero, Real.exp_zero, RCLike.ofReal_one, one_smul]
  · intro hx
    have h := tendsto_exp_mul_genQuot T (-(ω : 𝕜)) x (T.generator ⟨x, hx⟩)
      (T.generator_tendsto ⟨x, hx⟩)
    rw [(T.rescale ω).mem_genDomain_iff]
    refine ⟨T.generator ⟨x, hx⟩ + (-(ω : 𝕜)) • x, ?_⟩
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [rescale_op_apply, mul_neg, ← RCLike.ofReal_mul, ← RCLike.ofReal_neg,
      RCLike.exp_ofReal]
    have hmul : -(t * ω) = -(ω * t) := by ring
    rw [hmul]

/-- The generator of the rescaled semigroup `T.rescale ω` is `A - ω I`. -/
theorem generator_rescale (T : C0Semigroup 𝕜 E) (ω : ℝ) (x : (T.rescale ω).genDomain) :
    (T.rescale ω).generator x =
      T.generator ⟨x.1, (T.genDomain_rescale ω) ▸ x.2⟩ - (ω : 𝕜) • x.1 := by
  have hx : x.1 ∈ T.genDomain := (T.genDomain_rescale ω) ▸ x.2
  have h := tendsto_exp_mul_genQuot T (-(ω : 𝕜)) x.1 (T.generator ⟨x.1, hx⟩)
    (T.generator_tendsto ⟨x.1, hx⟩)
  have h' : Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : 𝕜) • ((T.rescale ω).op t x.1 - x.1))
      (𝓝[>] 0) (𝓝 (T.generator ⟨x.1, hx⟩ - (ω : 𝕜) • x.1)) := by
    have hsub : T.generator ⟨x.1, hx⟩ + (-(ω : 𝕜)) • x.1 =
        T.generator ⟨x.1, hx⟩ - (ω : 𝕜) • x.1 := by
      rw [neg_smul, sub_eq_add_neg]
    rw [← hsub]
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [rescale_op_apply, mul_neg, ← RCLike.ofReal_mul, ← RCLike.ofReal_neg,
      RCLike.exp_ofReal]
    have hmul : -(t * ω) = -(ω * t) := by ring
    rw [hmul]
  exact (T.rescale ω).generator_eq_of_tendsto_mem x.2 h'

/-- Phase shifting preserves the generator domain: `D(A - i b I) = D(A)`. -/
@[simp]
theorem genDomain_phaseShift (T : C0Semigroup 𝕜 E) (b : ℝ) :
    (T.phaseShift b).genDomain = T.genDomain := by
  ext x
  constructor
  · intro hx
    have h := tendsto_exp_mul_genQuot (T.phaseShift b) ((b : 𝕜) * RCLike.I) x
      ((T.phaseShift b).generator ⟨x, hx⟩) ((T.phaseShift b).generator_tendsto ⟨x, hx⟩)
    rw [T.mem_genDomain_iff]
    refine ⟨(T.phaseShift b).generator ⟨x, hx⟩ + ((b : 𝕜) * RCLike.I) • x, ?_⟩
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [phaseShift_op_apply, smul_smul]
    have hcomm : Commute ((t : 𝕜) * ((b : 𝕜) * RCLike.I))
        (((-(b * t) : ℝ) : 𝕜) * RCLike.I) := Commute.all _ _
    rw [← NormedSpace.exp_add_of_commute hcomm]
    have hzero : (t : 𝕜) * ((b : 𝕜) * RCLike.I) + ((-(b * t) : ℝ) : 𝕜) * RCLike.I = 0 := by
      push_cast
      ring
    rw [hzero, NormedSpace.exp_zero, one_smul]
  · intro hx
    have h := tendsto_exp_mul_genQuot T (-((b : 𝕜) * RCLike.I)) x (T.generator ⟨x, hx⟩)
      (T.generator_tendsto ⟨x, hx⟩)
    rw [(T.phaseShift b).mem_genDomain_iff]
    refine ⟨T.generator ⟨x, hx⟩ + (-((b : 𝕜) * RCLike.I)) • x, ?_⟩
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [phaseShift_op_apply]
    have heq : (t : 𝕜) * -((b : 𝕜) * RCLike.I) = ((-(b * t) : ℝ) : 𝕜) * RCLike.I := by
      push_cast
      ring
    rw [heq]

/-- The generator of the phase-shifted semigroup `T.phaseShift b` is `A - (b * I) • Id`. -/
theorem generator_phaseShift (T : C0Semigroup 𝕜 E) (b : ℝ) (x : (T.phaseShift b).genDomain) :
    (T.phaseShift b).generator x =
      T.generator ⟨x.1, by rw [← T.genDomain_phaseShift b]; exact x.2⟩ -
        ((b : 𝕜) * RCLike.I) • x.1 := by
  have hx : x.1 ∈ T.genDomain := by rw [← T.genDomain_phaseShift b]; exact x.2
  have h := tendsto_exp_mul_genQuot T (-((b : 𝕜) * RCLike.I)) x.1 (T.generator ⟨x.1, hx⟩)
    (T.generator_tendsto ⟨x.1, hx⟩)
  have h' : Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : 𝕜) • ((T.phaseShift b).op t x.1 - x.1))
      (𝓝[>] 0) (𝓝 (T.generator ⟨x.1, hx⟩ - ((b : 𝕜) * RCLike.I) • x.1)) := by
    have hsub : T.generator ⟨x.1, hx⟩ + (-((b : 𝕜) * RCLike.I)) • x.1 =
        T.generator ⟨x.1, hx⟩ - ((b : 𝕜) * RCLike.I) • x.1 := by
      rw [neg_smul, sub_eq_add_neg]
    rw [← hsub]
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [phaseShift_op_apply]
    have heq : (t : 𝕜) * -((b : 𝕜) * RCLike.I) = ((-(b * t) : ℝ) : 𝕜) * RCLike.I := by
      push_cast
      ring
    rw [heq]
  exact (T.phaseShift b).generator_eq_of_tendsto_mem x.2 h'

end ExplicitGenerators

/-! ### Invariance, Orbit Differentiability, Bochner Integral, Density, and Closedness -/

section CoreProperties

variable {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Domain invariance**: `T(t)` maps `T.genDomain` into itself for every `t ≥ 0`. -/
theorem op_mem_genDomain (T : C0Semigroup 𝕜 E) {t : ℝ} (ht : 0 ≤ t) {x : E}
    (hx : x ∈ T.genDomain) : T.op t x ∈ T.genDomain := by
  rw [T.mem_genDomain_iff]
  refine ⟨T.op t (T.generator ⟨x, hx⟩), ?_⟩
  have hcont := ((T.op t).continuous.tendsto (T.generator ⟨x, hx⟩)).comp
    (T.generator_tendsto ⟨x, hx⟩)
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  simp only [Function.comp_def, map_smul, map_sub]
  rw [T.op_comm_apply ht (le_of_lt hh)]

/-- **Commutation**: `A (T(t) x) = T(t) (A x)` for `t ≥ 0` and `x ∈ T.genDomain`. -/
theorem generator_op (T : C0Semigroup 𝕜 E) {t : ℝ} (ht : 0 ≤ t) (x : T.genDomain) :
    T.generator ⟨T.op t x, T.op_mem_genDomain ht x.2⟩ = T.op t (T.generator x) := by
  have hcont := ((T.op t).continuous.tendsto (T.generator x)).comp (T.generator_tendsto x)
  refine T.generator_eq_of_tendsto_mem (T.op_mem_genDomain ht x.2) ?_
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  simp only [Function.comp_def, map_smul, map_sub]
  rw [T.op_comm_apply ht (le_of_lt hh)]

/-- **Orbit differentiability**: for `x ∈ T.genDomain` on a Banach space, `s ↦ T(s) x` is
differentiable within `[0, ∞)` at every `t ≥ 0` with derivative `T(t) (A x)`. -/
theorem hasDerivWithinAt_op [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    (T : C0Semigroup 𝕜 E) (x : T.genDomain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ T.op s x) (T.op t (T.generator x)) (Ici 0) t := by
  let S := T.toStronglyContinuousSemigroup
  have hxS : x.1 ∈ S.domain := (T.mem_genDomain_iff_toStronglyContinuousSemigroup x.1).mp x.2
  have hS := S.realOperator_hasDerivWithinAt_Ici ⟨x.1, hxS⟩ ht
  have hEq : Set.EqOn (fun s ↦ T.op s x.1) (fun s ↦ S.realOperator s x.1) (Ici 0) :=
    fun s hs ↦ (T.toStronglyContinuousSemigroup_realOperator_apply hs x.1).symm
  have hderiv : S.generator ⟨S.realOperator t x.1, by
      rw [S.generator_domain]; exact S.realOperator_mem_domain hxS⟩ =
      T.op t (T.generator x) := by
    rw [S.realOperator_generator_map ⟨x.1, hxS⟩,
      T.toStronglyContinuousSemigroup_realOperator_apply ht,
      ← T.generator_eq_toStronglyContinuousSemigroup x]
  rw [hderiv] at hS
  exact hS.congr hEq (hEq ht)

/-- Equivalent form of `hasDerivWithinAt_op` with derivative written as `A (T(t) x)`. -/
theorem hasDerivWithinAt_op_generator [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    (T : C0Semigroup 𝕜 E) (x : T.genDomain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ T.op s x)
      (T.generator ⟨T.op t x, T.op_mem_genDomain ht x.2⟩) (Ici 0) t := by
  rw [T.generator_op ht x]
  exact T.hasDerivWithinAt_op x ht

/-- **Bochner integral into the domain**: `∫ s in 0..t, T(s) x ∈ T.genDomain` for every `x : E`
and `t ≥ 0` on a Banach space. -/
theorem intervalIntegral_op_mem_genDomain [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    [CompleteSpace E] (T : C0Semigroup 𝕜 E) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, T.op s x) ∈ T.genDomain := by
  rw [T.mem_genDomain_iff_toStronglyContinuousSemigroup,
    intervalIntegral.integral_of_le ht]
  have hEq : ∫ s in Ioc 0 t, T.op s x =
      ∫ s in Ioc 0 t, T.toStronglyContinuousSemigroup.realOperator s x := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    exact (T.toStronglyContinuousSemigroup_realOperator_apply (le_of_lt hs.1) x).symm
  rw [hEq]
  exact T.toStronglyContinuousSemigroup.integral_orbit_mem_domain x t

/-- **Fundamental integral identity**: `A (∫₀ᵗ T(s) x ds) = T(t) x - x` for all `x : E` and
`t ≥ 0`. -/
theorem generator_intervalIntegral_op [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    [CompleteSpace E] (T : C0Semigroup 𝕜 E) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    T.generator ⟨∫ s in (0 : ℝ)..t, T.op s x, T.intervalIntegral_op_mem_genDomain x ht⟩ =
      T.op t x - x := by
  rw [T.generator_eq_toStronglyContinuousSemigroup]
  have hEq : ∫ s in (0 : ℝ)..t, T.op s x =
      ∫ s in Ioc 0 t, T.toStronglyContinuousSemigroup.realOperator s x := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    exact (T.toStronglyContinuousSemigroup_realOperator_apply (le_of_lt hs.1) x).symm
  have hgen := T.toStronglyContinuousSemigroup.generator_integral_orbit x t
  rw [T.toStronglyContinuousSemigroup_realOperator_apply ht x] at hgen
  convert hgen using 2
  exact Subtype.ext hEq

/-- **Density of the generator domain**: `T.genDomain` is dense in `E` on any Banach space. -/
theorem dense_genDomain [CompleteSpace E] (T : C0Semigroup 𝕜 E) :
    Dense (T.genDomain : Set E) := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have _ : IsScalarTower ℝ 𝕜 E := RestrictScalars.isScalarTower ℝ 𝕜 E
  have hset : (T.genDomain : Set E) = (T.toStronglyContinuousSemigroup.domain : Set E) := by
    ext x
    exact T.mem_genDomain_iff_toStronglyContinuousSemigroup x
  rw [hset]
  exact T.toStronglyContinuousSemigroup.dense_domain

/-- **Closedness of the generator**: `T.generatorPMap` is a closed linear operator on any
Banach space. -/
theorem isClosed_generatorPMap [CompleteSpace E] (T : C0Semigroup 𝕜 E) :
    T.generatorPMap.IsClosed := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have _ : IsScalarTower ℝ 𝕜 E := RestrictScalars.isScalarTower ℝ 𝕜 E
  have hgraph : (T.generatorPMap.graph : Set (E × E)) =
      (T.toStronglyContinuousSemigroup.generator.graph : Set (E × E)) := by
    ext ⟨x, y⟩
    rw [SetLike.mem_coe, SetLike.mem_coe, LinearPMap.mem_graph_iff, LinearPMap.mem_graph_iff]
    constructor
    · rintro ⟨z, hz1, hz2⟩
      dsimp only at hz1 hz2
      have hdom : z.1 ∈ T.genDomain := by
        simpa [generatorPMap_domain] using z.2
      have hdomS : z.1 ∈ T.toStronglyContinuousSemigroup.generator.domain := by
        rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
        exact (T.mem_genDomain_iff_toStronglyContinuousSemigroup z.1).mp hdom
      refine ⟨⟨z.1, hdomS⟩, hz1, ?_⟩
      dsimp only
      rw [← hz2, generatorPMap_apply, T.generator_eq_toStronglyContinuousSemigroup]
    · rintro ⟨z, hz1, hz2⟩
      dsimp only at hz1 hz2
      have hdomS : z.1 ∈ T.toStronglyContinuousSemigroup.domain := by
        simpa [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain] using z.2
      have hdom : z.1 ∈ T.genDomain :=
        (T.mem_genDomain_iff_toStronglyContinuousSemigroup z.1).mpr hdomS
      have hdomP : z.1 ∈ T.generatorPMap.domain := by
        rwa [generatorPMap_domain]
      refine ⟨⟨z.1, hdomP⟩, hz1, ?_⟩
      dsimp only
      rw [← hz2, generatorPMap_apply, T.generator_eq_toStronglyContinuousSemigroup]
  change IsClosed (T.generatorPMap.graph : Set (E × E))
  rw [hgraph]
  exact T.toStronglyContinuousSemigroup.isClosed_generator

/-- **Closedness of the generator graph** expressed directly as a subset of `E × E`. -/
theorem isClosed_generator_graph [CompleteSpace E] (T : C0Semigroup 𝕜 E) :
    IsClosed {p : E × E | ∃ hx : p.1 ∈ T.genDomain, T.generator ⟨p.1, hx⟩ = p.2} := by
  have hset : {p : E × E | ∃ hx : p.1 ∈ T.genDomain, T.generator ⟨p.1, hx⟩ = p.2} =
      (T.generatorPMap.graph : Set (E × E)) := by
    ext ⟨x, y⟩
    rw [Set.mem_ofPred_eq, SetLike.mem_coe, LinearPMap.mem_graph_iff]
    constructor
    · rintro ⟨hx, hxy⟩
      dsimp only at hx hxy
      subst hxy
      have hxP : x ∈ T.generatorPMap.domain := by rwa [generatorPMap_domain]
      exact ⟨⟨x, hxP⟩, rfl, (T.generatorPMap_apply ⟨x, hxP⟩).symm⟩
    · rintro ⟨z, hz1, hz2⟩
      dsimp only at hz1 hz2
      subst hz1
      have hx : z.1 ∈ T.genDomain := by simpa [generatorPMap_domain] using z.2
      exact ⟨hx, by rw [← hz2, T.generatorPMap_apply]⟩
  rw [hset]
  exact T.isClosed_generatorPMap

end CoreProperties

/-! ### Laplace-Transform Resolvent and Uniqueness of Classical Orbits -/

section Resolvent

variable {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma exp_neg_mul_ofReal_eq (lam : 𝕜) (t : ℝ) :
    NormedSpace.exp (-(lam * (t : 𝕜))) =
      (Real.exp (-(RCLike.re lam * t)) : 𝕜) *
        NormedSpace.exp (((-(RCLike.im lam * t) : ℝ) : 𝕜) * (RCLike.I : 𝕜)) := by
  have hcomm : Commute (((-(RCLike.re lam * t) : ℝ) : 𝕜))
      (((-(RCLike.im lam * t) : ℝ) : 𝕜) * (RCLike.I : 𝕜)) := Commute.all _ _
  rw [← RCLike.exp_ofReal, ← NormedSpace.exp_add_of_commute hcomm]
  congr 1
  have hdecomp := (RCLike.re_add_im lam).symm
  calc
    -(lam * (t : 𝕜)) = -(((RCLike.re lam : 𝕜) + (RCLike.im lam : 𝕜) * RCLike.I) * (t : 𝕜)) := by
      rw [← hdecomp]
    _ = (((-(RCLike.re lam * t) : ℝ) : 𝕜)) +
        (((-(RCLike.im lam * t) : ℝ) : 𝕜) * (RCLike.I : 𝕜)) := by
      push_cast
      ring

private lemma exp_neg_mul_smul_op [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (T : C0Semigroup 𝕜 E) (lam : 𝕜) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    NormedSpace.exp (-(lam * (t : 𝕜))) • T.op t x =
      Real.exp (-(RCLike.re lam * t)) •
        (T.phaseShift (RCLike.im lam)).toStronglyContinuousSemigroup.realOperator t x := by
  rw [toStronglyContinuousSemigroup_realOperator_apply _ ht, phaseShift_op_apply,
    exp_neg_mul_ofReal_eq, mul_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜)]

/-- Integrability of the Laplace-transform resolvent integrand
`t ↦ exp (-λ t) • T(t) x` on `(0, ∞)` whenever `Re λ > ω`. -/
theorem integrableOn_resolvent_integrand [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    [CompleteSpace E] (T : C0Semigroup 𝕜 E) {M ω : ℝ} (hb : T.HasGrowthBound M ω)
    (lam : 𝕜) (hlam : ω < RCLike.re lam) (x : E) :
    IntegrableOn (fun t : ℝ ↦ NormedSpace.exp (-(lam * (t : 𝕜))) • T.op t x) (Ioi 0) := by
  let Tb := T.phaseShift (RCLike.im lam)
  have hb1 : Tb.toStronglyContinuousSemigroup.HasGrowthBound ω (max M 1) :=
    ((hb.mono (le_max_left M 1) le_rfl).phaseShift (RCLike.im lam)).toStronglyContinuousSemigroup
      (le_max_right M 1)
  have hint := Tb.toStronglyContinuousSemigroup.integrableOn_resolvent_integrand
    hb1 (RCLike.re lam) hlam x
  refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  exact (T.exp_neg_mul_smul_op lam (le_of_lt ht) x).symm

/-- The **Laplace-transform resolvent** `R(λ) : E →L[𝕜] E` of a `C₀`-semigroup `T` with growth
bound `(M, ω)` at any scalar `λ : 𝕜` with `RCLike.re λ > ω`, defined by
`R(λ) x = ∫ t in Set.Ioi 0, NormedSpace.exp (-(λ * t)) • T.op t x`. -/
def resolvent [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    (T : C0Semigroup 𝕜 E) {M ω : ℝ} (hb : T.HasGrowthBound M ω)
    (lam : 𝕜) (hlam : ω < RCLike.re lam) : E →L[𝕜] E :=
  let Tb := T.phaseShift (RCLike.im lam)
  have hb1 : Tb.toStronglyContinuousSemigroup.HasGrowthBound ω (max M 1) :=
    ((hb.mono (le_max_left M 1) le_rfl).phaseShift (RCLike.im lam)).toStronglyContinuousSemigroup
      (le_max_right M 1)
  let Rr : E →L[ℝ] E := Tb.toStronglyContinuousSemigroup.resolvent hb1 (RCLike.re lam) hlam
  { toFun := Rr
    map_add' := Rr.map_add
    map_smul' := fun c x ↦ by
      simp only [RingHom.id_apply]
      let Mc : E →L[ℝ] E := (c • ContinuousLinearMap.id 𝕜 E).restrictScalars ℝ
      have hcomm := Mc.integral_comp_comm
        (Tb.toStronglyContinuousSemigroup.integrableOn_resolvent_integrand
          hb1 (RCLike.re lam) hlam x)
      rw [TauCeti.Semigroups.StronglyContinuousSemigroup.resolvent_apply,
        TauCeti.Semigroups.StronglyContinuousSemigroup.resolvent_apply]
      have hcongr : (∫ t in Ioi (0 : ℝ),
          Real.exp (-(RCLike.re lam * t)) •
            Tb.toStronglyContinuousSemigroup.realOperator t (c • x)) =
          ∫ t in Ioi (0 : ℝ),
            Mc (Real.exp (-(RCLike.re lam * t)) •
              Tb.toStronglyContinuousSemigroup.realOperator t x) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        change Real.exp (-(RCLike.re lam * t)) •
            Tb.toStronglyContinuousSemigroup.realOperator t (c • x) =
          c • (Real.exp (-(RCLike.re lam * t)) •
            Tb.toStronglyContinuousSemigroup.realOperator t x)
        rw [Tb.toStronglyContinuousSemigroup_realOperator_apply (le_of_lt ht),
          Tb.toStronglyContinuousSemigroup_realOperator_apply (le_of_lt ht),
          map_smul, smul_comm]
      rw [hcongr, hcomm]
      rfl
    cont := Rr.continuous }

/-- Explicit Laplace-transform formula for `T.resolvent`. -/
theorem resolvent_apply [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    (T : C0Semigroup 𝕜 E) {M ω : ℝ} (hb : T.HasGrowthBound M ω)
    (lam : 𝕜) (hlam : ω < RCLike.re lam) (x : E) :
    T.resolvent hb lam hlam x =
      ∫ t in Ioi (0 : ℝ), NormedSpace.exp (-(lam * (t : 𝕜))) • T.op t x := by
  rw [resolvent]
  dsimp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.resolvent_apply]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  exact (T.exp_neg_mul_smul_op lam (le_of_lt ht) x).symm

/-- **Hille--Yosida resolvent norm bound**: `‖R(λ)‖ ≤ M / (Re λ - ω)` for `Re λ > ω`. -/
theorem norm_resolvent_le [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    (T : C0Semigroup 𝕜 E) {M ω : ℝ} (hb : T.HasGrowthBound M ω)
    (lam : 𝕜) (hlam : ω < RCLike.re lam) :
    ‖T.resolvent hb lam hlam‖ ≤ M / (RCLike.re lam - ω) := by
  have hpos : 0 < RCLike.re lam - ω := sub_pos.mpr hlam
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hb.nonneg_const (le_of_lt hpos))
    fun x ↦ ?_
  rw [T.resolvent_apply]
  have hdom : IntegrableOn (fun t : ℝ ↦ (M * ‖x‖) * Real.exp (-(RCLike.re lam - ω) * t))
      (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hpos) 0).const_mul (M * ‖x‖)
  have hle : ∀ t ∈ Ioi (0 : ℝ),
      ‖NormedSpace.exp (-(lam * (t : 𝕜))) • T.op t x‖ ≤
        (M * ‖x‖) * Real.exp (-(RCLike.re lam - ω) * t) := by
    intro t ht
    rw [T.exp_neg_mul_smul_op lam (le_of_lt ht) x, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _),
      toStronglyContinuousSemigroup_realOperator_apply _ (le_of_lt ht)]
    have htb := (hb.phaseShift (RCLike.im lam)).norm_op_apply_le (le_of_lt ht) x
    calc
      Real.exp (-(RCLike.re lam * t)) * ‖(T.phaseShift (RCLike.im lam)).op t x‖
          ≤ Real.exp (-(RCLike.re lam * t)) * (M * Real.exp (ω * t) * ‖x‖) :=
            mul_le_mul_of_nonneg_left htb (Real.exp_nonneg _)
      _ = (M * ‖x‖) * (Real.exp (-(RCLike.re lam * t)) * Real.exp (ω * t)) := by ring
      _ = (M * ‖x‖) * Real.exp (-(RCLike.re lam - ω) * t) := by
            rw [← Real.exp_add]
            congr 2
            ring
  calc
    ‖∫ t in Ioi (0 : ℝ), NormedSpace.exp (-(lam * (t : 𝕜))) • T.op t x‖
        ≤ ∫ t in Ioi (0 : ℝ), ‖NormedSpace.exp (-(lam * (t : 𝕜))) • T.op t x‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), (M * ‖x‖) * Real.exp (-(RCLike.re lam - ω) * t) :=
          setIntegral_mono_on (T.integrableOn_resolvent_integrand hb lam hlam x).norm hdom
            measurableSet_Ioi hle
    _ = (M * ‖x‖) * ∫ t in Ioi (0 : ℝ), Real.exp (-(RCLike.re lam - ω) * t) :=
          integral_const_mul _ _
    _ = (M * ‖x‖) * (-(Real.exp (-(RCLike.re lam - ω) * 0)) / -(RCLike.re lam - ω)) := by
          rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hpos) 0]
    _ = M / (RCLike.re lam - ω) * ‖x‖ := by
          simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
          ring

/-- The range of `T.resolvent hb lam hlam` lies inside `T.genDomain`. -/
theorem resolvent_mem_genDomain [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    (T : C0Semigroup 𝕜 E) {M ω : ℝ} (hb : T.HasGrowthBound M ω)
    (lam : 𝕜) (hlam : ω < RCLike.re lam) (x : E) :
    T.resolvent hb lam hlam x ∈ T.genDomain := by
  let Tb := T.phaseShift (RCLike.im lam)
  have hb1 : Tb.toStronglyContinuousSemigroup.HasGrowthBound ω (max M 1) :=
    ((hb.mono (le_max_left M 1) le_rfl).phaseShift (RCLike.im lam)).toStronglyContinuousSemigroup
      (le_max_right M 1)
  have hmem : Tb.toStronglyContinuousSemigroup.resolvent hb1 (RCLike.re lam) hlam x ∈
      Tb.toStronglyContinuousSemigroup.domain :=
    Tb.toStronglyContinuousSemigroup.resolvent_mem_domain hb1 (RCLike.re lam) hlam x
  rw [← T.genDomain_phaseShift (RCLike.im lam),
    Tb.mem_genDomain_iff_toStronglyContinuousSemigroup]
  exact hmem

/-- **Right inverse resolvent identity**: `(λ - A) R(λ) x = x` for all `x : E`. -/
theorem resolvent_right_inv [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    (T : C0Semigroup 𝕜 E) {M ω : ℝ} (hb : T.HasGrowthBound M ω)
    (lam : 𝕜) (hlam : ω < RCLike.re lam) (x : E) :
    lam • T.resolvent hb lam hlam x -
        T.generator ⟨T.resolvent hb lam hlam x, T.resolvent_mem_genDomain hb lam hlam x⟩ = x := by
  let Tb := T.phaseShift (RCLike.im lam)
  have hb1 : Tb.toStronglyContinuousSemigroup.HasGrowthBound ω (max M 1) :=
    ((hb.mono (le_max_left M 1) le_rfl).phaseShift (RCLike.im lam)).toStronglyContinuousSemigroup
      (le_max_right M 1)
  let r : E := T.resolvent hb lam hlam x
  have hval : Tb.toStronglyContinuousSemigroup.resolvent hb1 (RCLike.re lam) hlam x = r := rfl
  have hr := Tb.toStronglyContinuousSemigroup.resolventRightInv hb1 (RCLike.re lam) hlam x
  have hmem_b : r ∈ Tb.genDomain := by
    rw [T.genDomain_phaseShift]
    exact T.resolvent_mem_genDomain hb lam hlam x
  have hgen_eq :
      Tb.toStronglyContinuousSemigroup.generator
        ⟨Tb.toStronglyContinuousSemigroup.resolvent hb1 (RCLike.re lam) hlam x, by
          rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
          exact Tb.toStronglyContinuousSemigroup.resolvent_mem_domain
            hb1 (RCLike.re lam) hlam x⟩ =
        T.generator ⟨r, T.resolvent_mem_genDomain hb lam hlam x⟩ -
          ((RCLike.im lam : 𝕜) * RCLike.I) • r := by
    have h1 := Tb.generator_eq_toStronglyContinuousSemigroup ⟨r, hmem_b⟩
    have hsub : (⟨Tb.toStronglyContinuousSemigroup.resolvent hb1 (RCLike.re lam) hlam x, by
        rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
        exact Tb.toStronglyContinuousSemigroup.resolvent_mem_domain
          hb1 (RCLike.re lam) hlam x⟩ : Tb.toStronglyContinuousSemigroup.generator.domain) =
        ⟨r, by
          rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
          exact (Tb.mem_genDomain_iff_toStronglyContinuousSemigroup r).mp hmem_b⟩ :=
      Subtype.ext hval
    rw [hsub, ← h1]
    exact T.generator_phaseShift (RCLike.im lam) ⟨r, hmem_b⟩
  rw [hgen_eq, hval, RCLike.real_smul_eq_coe_smul (K := 𝕜)] at hr
  have hdecomp :
      (RCLike.re lam : 𝕜) • r -
          (T.generator ⟨r, T.resolvent_mem_genDomain hb lam hlam x⟩ -
            ((RCLike.im lam : 𝕜) * RCLike.I) • r) =
        lam • r - T.generator ⟨r, T.resolvent_mem_genDomain hb lam hlam x⟩ := by
    calc
      (RCLike.re lam : 𝕜) • r -
            (T.generator ⟨r, T.resolvent_mem_genDomain hb lam hlam x⟩ -
              ((RCLike.im lam : 𝕜) * RCLike.I) • r)
          = ((RCLike.re lam : 𝕜) + (RCLike.im lam : 𝕜) * RCLike.I) • r -
              T.generator ⟨r, T.resolvent_mem_genDomain hb lam hlam x⟩ := by
            rw [add_smul]; abel
      _ = lam • r - T.generator ⟨r, T.resolvent_mem_genDomain hb lam hlam x⟩ := by
            rw [RCLike.re_add_im]
  rwa [hdecomp] at hr

/-- **Left inverse resolvent identity**: `R(λ) (λ - A) x = x` for all `x ∈ T.genDomain`. -/
theorem resolvent_left_inv [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    (T : C0Semigroup 𝕜 E) {M ω : ℝ} (hb : T.HasGrowthBound M ω)
    (lam : 𝕜) (hlam : ω < RCLike.re lam) (x : T.genDomain) :
    T.resolvent hb lam hlam (lam • (x : E) - T.generator x) = x := by
  let Tb := T.phaseShift (RCLike.im lam)
  have hb1 : Tb.toStronglyContinuousSemigroup.HasGrowthBound ω (max M 1) :=
    ((hb.mono (le_max_left M 1) le_rfl).phaseShift (RCLike.im lam)).toStronglyContinuousSemigroup
      (le_max_right M 1)
  have hx_b : x.1 ∈ Tb.genDomain := by
    rw [T.genDomain_phaseShift]
    exact x.2
  have hxS : x.1 ∈ Tb.toStronglyContinuousSemigroup.domain :=
    (Tb.mem_genDomain_iff_toStronglyContinuousSemigroup x.1).mp hx_b
  have hl := Tb.toStronglyContinuousSemigroup.resolventLeftInv hb1 (RCLike.re lam) hlam ⟨x.1, hxS⟩
  have harg : RCLike.re lam • x.1 -
      Tb.toStronglyContinuousSemigroup.generator
        ⟨x.1, by
          rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
          exact hxS⟩ = lam • x.1 - T.generator x := by
    rw [← Tb.generator_eq_toStronglyContinuousSemigroup ⟨x.1, hx_b⟩,
      T.generator_phaseShift (RCLike.im lam) ⟨x.1, hx_b⟩,
      RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    calc
      (RCLike.re lam : 𝕜) • x.1 - (T.generator x - ((RCLike.im lam : 𝕜) * RCLike.I) • x.1)
          = ((RCLike.re lam : 𝕜) + (RCLike.im lam : 𝕜) * RCLike.I) • x.1 - T.generator x := by
            rw [add_smul]; abel
      _ = lam • x.1 - T.generator x := by
            rw [RCLike.re_add_im]
  rw [harg] at hl
  exact hl

/-- **First resolvent identity**: `R(λ) - R(μ) = (μ - λ) • (R(λ) ∘ R(μ))`. -/
theorem resolvent_sub_resolvent [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    (T : C0Semigroup 𝕜 E) {M ω : ℝ} (hb : T.HasGrowthBound M ω)
    {lam mu : 𝕜} (hlam : ω < RCLike.re lam) (hmu : ω < RCLike.re mu) :
    T.resolvent hb lam hlam - T.resolvent hb mu hmu =
      (mu - lam) • ((T.resolvent hb lam hlam).comp (T.resolvent hb mu hmu)) := by
  ext x
  let y : T.genDomain := ⟨T.resolvent hb mu hmu x, T.resolvent_mem_genDomain hb mu hmu x⟩
  have h1 := T.resolvent_left_inv hb lam hlam y
  have h2 := T.resolvent_right_inv hb mu hmu x
  have hT : T.generator y = mu • y.1 - x := by
    have : mu • y.1 - T.generator y = x := h2
    exact eq_sub_of_add_eq (by rw [← this]; abel)
  have hlin : lam • y.1 - T.generator y = x - (mu - lam) • y.1 := by
    rw [hT, sub_smul]
    abel
  rw [hlin, map_sub, map_smul] at h1
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply]
  change T.resolvent hb lam hlam x - y.1 = (mu - lam) • T.resolvent hb lam hlam y.1
  exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact eq_add_of_sub_eq h1)

/-- **Uniqueness of classical homogeneous orbits**: if `u : ℝ → E` satisfies `u 0 = x₀`,
`u t ∈ T.genDomain`, and `u'(t) = A u(t)` continuously within `[0, ∞)`, then `u t = T(t) x₀`
for all `t ≥ 0`. -/
theorem eq_op_of_hasDerivWithinAt [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    (T : C0Semigroup 𝕜 E) {x₀ : E} {u u' : ℝ → E} (h0 : u 0 = x₀)
    (hu' : ContinuousOn u' (Ici 0))
    (hdiff : ∀ t : ℝ, 0 ≤ t → ∃ ht : u t ∈ T.genDomain,
      HasDerivWithinAt u (u' t) (Ici 0) t ∧ u' t = T.generator ⟨u t, ht⟩)
    {t : ℝ} (ht : 0 ≤ t) : u t = T.op t x₀ := by
  let S := T.toStronglyContinuousSemigroup
  have hcl : TauCeti.Semigroups.IsClassicalSolution S.generator x₀ u := by
    rw [TauCeti.Semigroups.isClassicalSolution_iff]
    refine ⟨h0, u', hu', fun s hs ↦ ?_⟩
    obtain ⟨hdom, hder, heq⟩ := hdiff s hs
    have hdomS : u s ∈ S.generator.domain := by
      rw [S.generator_domain]
      exact (T.mem_genDomain_iff_toStronglyContinuousSemigroup (u s)).mp hdom
    refine ⟨hdomS, hder, ?_⟩
    rw [heq, T.generator_eq_toStronglyContinuousSemigroup ⟨u s, hdom⟩]
  rw [hcl.eq_realOperator ht, T.toStronglyContinuousSemigroup_realOperator_apply ht x₀]

/-- **Generator determination**: two `C₀`-semigroups on a Banach space with identical generator
domain and generator action agree on all nonnegative times `t ≥ 0`. -/
theorem eqOn_nonneg_of_generator_eq [CompleteSpace E] {S T : C0Semigroup 𝕜 E}
    (hdom : S.genDomain = T.genDomain)
    (hgen : ∀ (x : E) (hx : x ∈ S.genDomain),
      S.generator ⟨x, hx⟩ = T.generator ⟨x, hdom ▸ hx⟩)
    {t : ℝ} (ht : 0 ≤ t) : S.op t = T.op t := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have _ : IsScalarTower ℝ 𝕜 E := RestrictScalars.isScalarTower ℝ 𝕜 E
  have hSgen : S.toStronglyContinuousSemigroup.generator =
      T.toStronglyContinuousSemigroup.generator := by
    apply LinearPMap.ext
    · ext x
      rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain,
        TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain,
        ← S.mem_genDomain_iff_toStronglyContinuousSemigroup,
        ← T.mem_genDomain_iff_toStronglyContinuousSemigroup, hdom]
    · intro x hx₁ hx₂
      have hxS : x ∈ S.genDomain := by
        rw [S.mem_genDomain_iff_toStronglyContinuousSemigroup]
        simpa [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain] using hx₁
      have h1 := S.generator_eq_toStronglyContinuousSemigroup ⟨x, hxS⟩
      have h2 := T.generator_eq_toStronglyContinuousSemigroup ⟨x, hdom ▸ hxS⟩
      rw [← h1, hgen x hxS, h2]
  have hEq := TauCeti.Semigroups.StronglyContinuousSemigroup.eq_of_generator_eq hSgen
  ext x
  rw [← S.toStronglyContinuousSemigroup_realOperator_apply ht x,
    ← T.toStronglyContinuousSemigroup_realOperator_apply ht x, hEq]

end Resolvent

/-! ### Non-Degenerate Concrete Witness -/

section Witness

private lemma real_decay_hasGrowthBound :
    (ofBounded ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ)).HasGrowthBound 1 (-1) := by
  rw [hasGrowthBound_iff]
  intro t ht
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  rw [ofBounded_smul_id_op_apply (𝕜 := ℝ), RCLike.ofReal_real_eq_id, id_eq,
    mul_neg_one, ← Real.exp_eq_exp_ℝ, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _),
    one_mul, neg_one_mul]

/-- Concrete resolvent and generator verification on the scalar decay semigroup `e^{-t}` over `ℝ`:
for `λ > -1`, `R(λ) x = (λ + 1)⁻¹ * x`. -/
theorem witness_real_decay_resolvent {lam : ℝ} (hlam : (-1 : ℝ) < lam) (x : ℝ) :
    ∃ hb : (ofBounded ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ)).HasGrowthBound 1 (-1),
      (ofBounded ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ)).resolvent hb lam
        (by simpa using hlam) x = (lam + 1)⁻¹ * x := by
  refine ⟨real_decay_hasGrowthBound, ?_⟩
  let T := ofBounded ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
  have hne : lam + 1 ≠ 0 := by linarith
  have hright := T.resolvent_right_inv real_decay_hasGrowthBound lam (by simpa using hlam) x
  rw [generator_ofBounded] at hright
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, neg_mul, one_mul,
    sub_neg_eq_add] at hright
  have hmul : (lam + 1) * T.resolvent real_decay_hasGrowthBound lam
      (by simpa using hlam) x = x := by
    linarith
  exact (eq_inv_mul_iff_mul_eq₀ hne).mpr hmul

end Witness

end OperatorSemigroup.C0Semigroup
