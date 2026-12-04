module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.ExponentialShift
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
public import TauCeti.Analysis.Semigroups.GrowthBound

import Mathlib.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Strongly Continuous One-Parameter Operator Semigroups (`C₀`-Semigroups)

Canonical universe-polymorphic formalization of strongly continuous one-parameter operator
semigroups (`C₀`-semigroups) on normed and Banach spaces over an `RCLike` scalar field `𝕜`
(covering both `ℝ` and `ℂ`), together with exponential growth bounds, joint continuity,
exponential rescaling, phase shifts, bounded-generator operator exponentials, and bridges to
`TauCeti.Semigroups.StronglyContinuousSemigroup` and `TauCeti.Semigroups.ContractionSemigroup`.

## Main declarations

* `OperatorSemigroup.C0Semigroup`: strongly continuous one-parameter semigroup of bounded
  `𝕜`-linear operators `op : ℝ → (E →L[𝕜] E)` (acting on nonnegative times `t ≥ 0`).
* `OperatorSemigroup.C0Semigroup.IsContraction`: contraction predicate `∀ t ≥ 0, ‖T.op t‖ ≤ 1`.
* `OperatorSemigroup.C0Semigroup.HasGrowthBound`: exponential growth bound predicate
  `∀ t ≥ 0, ‖T.op t‖ ≤ M * Real.exp (ω * t)`.
* `OperatorSemigroup.C0Semigroup.toStronglyContinuousSemigroup`,
  `OperatorSemigroup.C0Semigroup.ofStronglyContinuousSemigroup`,
  `OperatorSemigroup.C0Semigroup.ofComplexLinear`,
  `OperatorSemigroup.C0Semigroup.toContractionSemigroup`,
  `OperatorSemigroup.C0Semigroup.ofContractionSemigroup`: bidirectional bridges with `TauCeti`'s
  real and complex-linear semigroup carriers.
* `OperatorSemigroup.C0Semigroup.exists_growthBound`: Banach--Steinhaus exponential growth bound
  (`∃ M ω, 1 ≤ M ∧ T.HasGrowthBound M ω`) on any Banach space.
* `OperatorSemigroup.C0Semigroup.continuousOn_orbit`,
  `OperatorSemigroup.C0Semigroup.continuousOn_apply`,
  `OperatorSemigroup.C0Semigroup.continuousOn_comp`: strong continuity of orbits and joint
  continuity of `(t, x) ↦ T.op t x` on `[0, ∞) × E`.
* `OperatorSemigroup.C0Semigroup.rescale`, `OperatorSemigroup.C0Semigroup.phaseShift`,
  `OperatorSemigroup.C0Semigroup.id`, `OperatorSemigroup.C0Semigroup.ofBounded`: exponential
  rescaling, imaginary-axis phase shift, identity semigroup, and uniformly continuous
  bounded-generator semigroup `t ↦ NormedSpace.exp ((t : 𝕜) • A)`.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Graduate Texts in Mathematics 194, Springer, 2000, Chapter I.
* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Applied Mathematical Sciences 44, Springer, 1983, Chapter 1.
-/

public section

noncomputable section

open Filter Set
open scoped NNReal Topology

universe u v

namespace OperatorSemigroup

/-- A strongly continuous one-parameter semigroup (`C₀`-semigroup) of bounded `𝕜`-linear operators
on a normed space `E` over an `RCLike` scalar field `𝕜`.

The family `op : ℝ → (E →L[𝕜] E)` satisfies the semigroup identity `op 0 = id`, the semigroup
law `op (s + t) = (op s).comp (op t)` for `s, t ≥ 0`, and strong right-continuity at `0`. -/
@[ext]
structure C0Semigroup (𝕜 : Type u) (E : Type v)
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] where
  /-- The semigroup operator at time `t : ℝ` (governed by the semigroup axioms on `t ≥ 0`). -/
  op : ℝ → (E →L[𝕜] E)
  /-- Identity law at time zero: `T(0) = I`. -/
  map_zero : op 0 = ContinuousLinearMap.id 𝕜 E
  /-- Semigroup composition law for nonnegative times: `T(s + t) = T(s) ∘ T(t)`. -/
  map_add : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → op (s + t) = (op s).comp (op t)
  /-- Strong right-continuity at time zero: `T(t) x → x` as `t → 0⁺`. -/
  tendsto_zero : ∀ x : E, Tendsto (fun t ↦ op t x) (𝓝[≥] 0) (𝓝 x)

namespace C0Semigroup

/-! ### Basic Algebraic API -/

section Basic

variable {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

@[simp, grind =]
theorem op_zero (T : C0Semigroup 𝕜 E) : T.op 0 = ContinuousLinearMap.id 𝕜 E :=
  T.map_zero

@[grind =]
theorem op_zero_apply (T : C0Semigroup 𝕜 E) (x : E) : T.op 0 x = x := by
  simp [T.map_zero]

/-- Composition law `T(s + t) = T(s) ∘ T(t)` for nonnegative times. -/
theorem op_add (T : C0Semigroup 𝕜 E) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    T.op (s + t) = (T.op s).comp (T.op t) :=
  T.map_add hs ht

/-- Pointwise composition law `T(s + t) x = T(s) (T(t) x)` for nonnegative times. -/
theorem op_add_apply (T : C0Semigroup 𝕜 E) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : E) :
    T.op (s + t) x = T.op s (T.op t x) := by
  rw [T.op_add hs ht, ContinuousLinearMap.comp_apply]

/-- Semigroup operators at nonnegative times commute. -/
theorem op_comm (T : C0Semigroup 𝕜 E) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (T.op s).comp (T.op t) = (T.op t).comp (T.op s) := by
  rw [← T.op_add hs ht, add_comm, T.op_add ht hs]

/-- Pointwise commutativity `T(s) (T(t) x) = T(t) (T(s) x)` for nonnegative times. -/
theorem op_comm_apply (T : C0Semigroup 𝕜 E) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : E) :
    T.op s (T.op t x) = T.op t (T.op s x) := by
  have h := congrArg (fun L : E →L[𝕜] E ↦ L x) (T.op_comm hs ht)
  simpa [ContinuousLinearMap.comp_apply] using h

/-- Submultiplicativity of operator norms along the semigroup. -/
theorem norm_op_add_le (T : C0Semigroup 𝕜 E) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖T.op (s + t)‖ ≤ ‖T.op s‖ * ‖T.op t‖ := by
  rw [T.op_add hs ht]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Natural-number time scaling corresponds to operator powers: `T(n t) = T(t)^n`. -/
theorem op_natCast_mul (T : C0Semigroup 𝕜 E) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    T.op ((n : ℝ) * t) = (T.op t) ^ n := by
  induction n with
  | zero =>
    simp [ContinuousLinearMap.one_def]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul,
      T.op_add (mul_nonneg (Nat.cast_nonneg n) ht) ht, ih, pow_succ,
      ContinuousLinearMap.mul_def]

/-- Norm bound for natural-number multiples of a nonnegative time. -/
theorem norm_op_natCast_mul_le (T : C0Semigroup 𝕜 E) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖T.op ((n : ℝ) * t)‖ ≤ ‖T.op t‖ ^ n := by
  induction n with
  | zero =>
    simp [ContinuousLinearMap.norm_id_le]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact le_trans (T.norm_op_add_le (mul_nonneg (Nat.cast_nonneg n) ht) ht)
      (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

/-! ### Contraction and Exponential Growth Bounds -/

/-- A `C₀`-semigroup `T` is a contraction semigroup if `‖T(t)‖ ≤ 1` for every `t ≥ 0`. -/
def IsContraction (T : C0Semigroup 𝕜 E) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ‖T.op t‖ ≤ 1

/-- Unfolding identity for `IsContraction`. -/
theorem isContraction_def (T : C0Semigroup 𝕜 E) :
    T.IsContraction = ∀ t : ℝ, 0 ≤ t → ‖T.op t‖ ≤ 1 := by
  rw [IsContraction]

@[simp, grind =]
theorem isContraction_iff (T : C0Semigroup 𝕜 E) :
    T.IsContraction ↔ ∀ t : ℝ, 0 ≤ t → ‖T.op t‖ ≤ 1 := by
  rw [IsContraction]

/-- A `C₀`-semigroup `T` satisfies the exponential growth bound `(M, ω)` if
`‖T(t)‖ ≤ M * Real.exp (ω * t)` for all `t ≥ 0`. -/
def HasGrowthBound (T : C0Semigroup 𝕜 E) (M ω : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ‖T.op t‖ ≤ M * Real.exp (ω * t)

/-- Unfolding identity for `HasGrowthBound`. -/
theorem hasGrowthBound_def (T : C0Semigroup 𝕜 E) (M ω : ℝ) :
    T.HasGrowthBound M ω = ∀ t : ℝ, 0 ≤ t → ‖T.op t‖ ≤ M * Real.exp (ω * t) := by
  rw [HasGrowthBound]

@[simp, grind =]
theorem hasGrowthBound_iff (T : C0Semigroup 𝕜 E) (M ω : ℝ) :
    T.HasGrowthBound M ω ↔ ∀ t : ℝ, 0 ≤ t → ‖T.op t‖ ≤ M * Real.exp (ω * t) := by
  rw [HasGrowthBound]

/-- Contraction operator norm bound. -/
theorem IsContraction.norm_op_le {T : C0Semigroup 𝕜 E} (hT : T.IsContraction)
    {t : ℝ} (ht : 0 ≤ t) : ‖T.op t‖ ≤ 1 :=
  hT t ht

/-- Pointwise norm contraction estimate `‖T(t) x‖ ≤ ‖x‖`. -/
theorem IsContraction.norm_op_apply_le {T : C0Semigroup 𝕜 E} (hT : T.IsContraction)
    {t : ℝ} (ht : 0 ≤ t) (x : E) : ‖T.op t x‖ ≤ ‖x‖ := by
  calc
    ‖T.op t x‖ ≤ ‖T.op t‖ * ‖x‖ := (T.op t).le_opNorm x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hT t ht) (norm_nonneg x)
    _ = ‖x‖ := one_mul _

/-- Every contraction semigroup has exponential growth bound `(1, 0)`. -/
theorem IsContraction.hasGrowthBound {T : C0Semigroup 𝕜 E} (hT : T.IsContraction) :
    T.HasGrowthBound 1 0 := by
  intro t ht
  simpa using hT t ht

/-- The growth constant `M` in `T.HasGrowthBound M ω` is necessarily nonnegative. -/
theorem HasGrowthBound.nonneg_const {T : C0Semigroup 𝕜 E} {M ω : ℝ}
    (hb : T.HasGrowthBound M ω) : 0 ≤ M := by
  have h0 := hb 0 le_rfl
  simp only [mul_zero, Real.exp_zero, mul_one] at h0
  exact le_trans (norm_nonneg _) h0

/-- Operator norm bound from `HasGrowthBound`. -/
theorem HasGrowthBound.norm_op_le {T : C0Semigroup 𝕜 E} {M ω : ℝ}
    (hb : T.HasGrowthBound M ω) {t : ℝ} (ht : 0 ≤ t) :
    ‖T.op t‖ ≤ M * Real.exp (ω * t) :=
  hb t ht

/-- Pointwise norm bound `‖T(t) x‖ ≤ M * exp (ω * t) * ‖x‖`. -/
theorem HasGrowthBound.norm_op_apply_le {T : C0Semigroup 𝕜 E} {M ω : ℝ}
    (hb : T.HasGrowthBound M ω) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    ‖T.op t x‖ ≤ M * Real.exp (ω * t) * ‖x‖ :=
  le_trans ((T.op t).le_opNorm x) (mul_le_mul_of_nonneg_right (hb t ht) (norm_nonneg x))

/-- Monotonicity of `HasGrowthBound` in both the prefactor `M` and growth rate `ω`. -/
theorem HasGrowthBound.mono {T : C0Semigroup 𝕜 E} {M ω M' ω' : ℝ}
    (hb : T.HasGrowthBound M ω) (hM : M ≤ M') (hω : ω ≤ ω') :
    T.HasGrowthBound M' ω' := by
  intro t ht
  have hexp : Real.exp (ω * t) ≤ Real.exp (ω' * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hω ht)
  calc
    ‖T.op t‖ ≤ M * Real.exp (ω * t) := hb t ht
    _ ≤ M' * Real.exp (ω * t) := mul_le_mul_of_nonneg_right hM (Real.exp_nonneg _)
    _ ≤ M' * Real.exp (ω' * t) :=
      mul_le_mul_of_nonneg_left hexp (le_trans hb.nonneg_const hM)

/-- Uniform operator-norm bound on `[0, τ]` deduced from an exponential growth bound. -/
theorem HasGrowthBound.norm_op_le_on_Icc {T : C0Semigroup 𝕜 E} {M ω τ : ℝ}
    (hb : T.HasGrowthBound M ω) {t : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) :
    ‖T.op t‖ ≤ M * Real.exp (max ω 0 * τ) := by
  have h1 : ω * t ≤ max ω 0 * t := mul_le_mul_of_nonneg_right (le_max_left ω 0) ht0
  have h2 : max ω 0 * t ≤ max ω 0 * τ := mul_le_mul_of_nonneg_left htτ (le_max_right ω 0)
  exact le_trans (hb t ht0)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_trans h1 h2)) hb.nonneg_const)

end Basic

/-! ### Bridges to `TauCeti.Semigroups.StronglyContinuousSemigroup` -/

section Bridges

variable {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Forget `𝕜`-linearity to `ℝ`-linearity and restrict time to `ℝ≥0`, converting an
`OperatorSemigroup.C0Semigroup 𝕜 E` into a `TauCeti.Semigroups.StronglyContinuousSemigroup E`. -/
def toStronglyContinuousSemigroup [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (T : C0Semigroup 𝕜 E) : TauCeti.Semigroups.StronglyContinuousSemigroup E where
  toFun t := (T.op t).restrictScalars ℝ
  map_zero' := by
    ext x
    simp
  map_add' s t := by
    ext x
    simp [T.op_add_apply s.coe_nonneg t.coe_nonneg]
  continuousAt_zero' x := by
    have hcont : Tendsto ((fun t : ℝ ↦ T.op t x) ∘ ((↑) : ℝ≥0 → ℝ)) (𝓝 (0 : ℝ≥0)) (𝓝 x) := by
      refine (T.tendsto_zero x).comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact NNReal.continuous_coe.continuousAt
      · exact Filter.Eventually.of_forall fun t : ℝ≥0 ↦ t.coe_nonneg
    simpa [ContinuousAt, Function.comp_def] using hcont

@[simp, grind =]
theorem toStronglyContinuousSemigroup_apply [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (T : C0Semigroup 𝕜 E) (t : ℝ≥0) (x : E) :
    T.toStronglyContinuousSemigroup t x = T.op t x := by
  rw [toStronglyContinuousSemigroup]
  rfl

/-- For nonnegative real times `t`, `realOperator` of the bridged `TauCeti` semigroup agrees
pointwise with `T.op t`. -/
theorem toStronglyContinuousSemigroup_realOperator_apply [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (T : C0Semigroup 𝕜 E) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    T.toStronglyContinuousSemigroup.realOperator t x = T.op t x := by
  have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
    toStronglyContinuousSemigroup_apply, hcoe]

/-- For nonnegative real times `t`, `realOperator` of the bridged `TauCeti` semigroup equals
`(T.op t).restrictScalars ℝ`. -/
theorem toStronglyContinuousSemigroup_realOperator [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (T : C0Semigroup 𝕜 E) {t : ℝ} (ht : 0 ≤ t) :
    T.toStronglyContinuousSemigroup.realOperator t = (T.op t).restrictScalars ℝ := by
  ext x
  exact T.toStronglyContinuousSemigroup_realOperator_apply ht x

/-- The operator norm is preserved by `toStronglyContinuousSemigroup`. -/
theorem norm_toStronglyContinuousSemigroup [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (T : C0Semigroup 𝕜 E) (t : ℝ≥0) :
    ‖T.toStronglyContinuousSemigroup t‖ = ‖T.op t‖ :=
  ContinuousLinearMap.norm_restrictScalars (T.op t)

/-- Transfer of exponential growth bounds to `TauCeti.Semigroups.StronglyContinuousSemigroup`
(note that `TauCeti` orders parameters `(ω, M)` with `1 ≤ M`). -/
theorem HasGrowthBound.toStronglyContinuousSemigroup [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    {T : C0Semigroup 𝕜 E} {M ω : ℝ} (hM : 1 ≤ M) (hb : T.HasGrowthBound M ω) :
    T.toStronglyContinuousSemigroup.HasGrowthBound ω M := by
  refine TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound hM ?_
  intro t ht
  rw [T.toStronglyContinuousSemigroup_realOperator ht, ContinuousLinearMap.norm_restrictScalars]
  exact hb t ht

/-- A complex `C0Semigroup ℂ E` yields a complex-linear `TauCeti` semigroup. -/
theorem toStronglyContinuousSemigroup_isComplexLinear {F : Type v} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (T : C0Semigroup ℂ F) :
    T.toStronglyContinuousSemigroup.IsComplexLinear := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t z x
  exact (T.op t).map_smul z x

/-- Convert a real `TauCeti.Semigroups.StronglyContinuousSemigroup E` into a
`C0Semigroup ℝ E`. -/
def ofStronglyContinuousSemigroup {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup F) : C0Semigroup ℝ F where
  op := S.realOperator
  map_zero := S.realOperator_zero
  map_add hs ht := S.realOperator_add _ _ hs ht
  tendsto_zero x := by
    have h := (S.realOperator_continuousAt_zero x).tendsto
    rw [S.realOperator_zero_apply] at h
    exact h.mono_left nhdsWithin_le_nhds

@[simp, grind =]
theorem ofStronglyContinuousSemigroup_op {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup F) (t : ℝ) :
    (ofStronglyContinuousSemigroup S).op t = S.realOperator t := by
  rw [ofStronglyContinuousSemigroup]

/-- Round-trip bridge from `TauCeti.Semigroups.StronglyContinuousSemigroup` through
`C0Semigroup ℝ E` recovers `S`. -/
@[simp]
theorem ofStronglyContinuousSemigroup_toStronglyContinuousSemigroup {F : Type v}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup F) :
    (ofStronglyContinuousSemigroup S).toStronglyContinuousSemigroup = S := by
  ext t x
  simp [ofStronglyContinuousSemigroup]

/-- Lift a complex-linear `TauCeti.Semigroups.StronglyContinuousSemigroup F` on a complex normed
space `F` into a `C0Semigroup ℂ F`. -/
def ofComplexLinear {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup F) (hS : S.IsComplexLinear) :
    C0Semigroup ℂ F where
  op t := S.complexLinearOperator hS t.toNNReal
  map_zero := by
    simp [S.complexLinearOperator_zero hS]
  map_add {s t} hs ht := by
    rw [Real.toNNReal_add hs ht, S.complexLinearOperator_add hS]
  tendsto_zero x := by
    have h := (S.realOperator_continuousAt_zero x).tendsto
    rw [S.realOperator_zero_apply] at h
    have h' : (fun t : ℝ ↦ S.complexLinearOperator hS t.toNNReal x) =
        fun t : ℝ ↦ S.realOperator t x := by
      funext t
      rw [S.complexLinearOperator_apply, S.realOperator_def]
    rw [h']
    exact h.mono_left nhdsWithin_le_nhds

@[simp, grind =]
theorem ofComplexLinear_op_apply {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup F) (hS : S.IsComplexLinear)
    (t : ℝ) (x : F) :
    (ofComplexLinear S hS).op t x = S.realOperator t x := by
  change S.complexLinearOperator hS t.toNNReal x = S.realOperator t x
  rw [S.complexLinearOperator_apply, S.realOperator_def]

/-- Round-trip bridge from a complex-linear `TauCeti` semigroup through `C0Semigroup ℂ F`
recovers `S`. -/
@[simp]
theorem ofComplexLinear_toStronglyContinuousSemigroup {F : Type v} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (S : TauCeti.Semigroups.StronglyContinuousSemigroup F)
    (hS : S.IsComplexLinear) :
    (ofComplexLinear S hS).toStronglyContinuousSemigroup = S := by
  ext t x
  simp [ofComplexLinear]

/-- Convert a contraction `C0Semigroup 𝕜 E` into a `TauCeti.Semigroups.ContractionSemigroup E`. -/
def toContractionSemigroup [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (T : C0Semigroup 𝕜 E) (hT : T.IsContraction) :
    TauCeti.Semigroups.ContractionSemigroup E where
  toStronglyContinuousSemigroup := T.toStronglyContinuousSemigroup
  contracting t := by
    change ‖T.toStronglyContinuousSemigroup t‖ ≤ 1
    rw [T.norm_toStronglyContinuousSemigroup t]
    exact hT t t.coe_nonneg

@[simp, grind =]
theorem toContractionSemigroup_apply [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (T : C0Semigroup 𝕜 E) (hT : T.IsContraction) (t : ℝ≥0) (x : E) :
    T.toContractionSemigroup hT t x = T.op t x := by
  rw [toContractionSemigroup]
  rfl

/-- Convert a `TauCeti.Semigroups.ContractionSemigroup F` into a contraction `C0Semigroup ℝ F`. -/
def ofContractionSemigroup {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : TauCeti.Semigroups.ContractionSemigroup F) : C0Semigroup ℝ F :=
  ofStronglyContinuousSemigroup S.toStronglyContinuousSemigroup

/-- `ofContractionSemigroup S` is a contraction semigroup. -/
theorem ofContractionSemigroup_isContraction {F : Type v} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (S : TauCeti.Semigroups.ContractionSemigroup F) :
    (ofContractionSemigroup S).IsContraction :=
  fun t _ ↦ S.contracting_real t

end Bridges

/-! ### Exponential Growth Bound and Joint Continuity on Banach Spaces -/

section BanachSpace

variable {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E]

/-- **Exponential growth bound theorem** (via Banach--Steinhaus uniform boundedness on `[0, 1]`
and submultiplicativity): every `C₀`-semigroup on a Banach space admits `M ≥ 1` and `ω : ℝ`
such that `‖T(t)‖ ≤ M * Real.exp (ω * t)` for all `t ≥ 0`. -/
theorem exists_growthBound (T : C0Semigroup 𝕜 E) :
    ∃ M ω : ℝ, 1 ≤ M ∧ T.HasGrowthBound M ω := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have _ : IsScalarTower ℝ 𝕜 E := RestrictScalars.isScalarTower ℝ 𝕜 E
  obtain ⟨ω, M, hb⟩ := T.toStronglyContinuousSemigroup.existsGrowthBound
  refine ⟨M, ω, hb.one_le, fun t ht ↦ ?_⟩
  have hnorm := hb.bound t ht
  rwa [T.toStronglyContinuousSemigroup_realOperator ht,
    ContinuousLinearMap.norm_restrictScalars] at hnorm

/-- Every orbit `t ↦ T(t) x` of a `C₀`-semigroup on a Banach space is continuous on `[0, ∞)`. -/
theorem continuousOn_orbit (T : C0Semigroup 𝕜 E) (x : E) :
    ContinuousOn (fun t ↦ T.op t x) (Ici 0) := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have _ : IsScalarTower ℝ 𝕜 E := RestrictScalars.isScalarTower ℝ 𝕜 E
  have h := T.toStronglyContinuousSemigroup.realOperator_continuousOn_Ici x
  exact h.congr fun t ht ↦ (T.toStronglyContinuousSemigroup_realOperator_apply ht x).symm

/-- **Joint continuity**: `(t, x) ↦ T(t) x` is jointly continuous on `[0, ∞) × E`. -/
theorem continuousOn_apply (T : C0Semigroup 𝕜 E) :
    ContinuousOn (fun p : ℝ × E ↦ T.op p.1 p.2) (Ici (0 : ℝ) ×ˢ (univ : Set E)) := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have _ : IsScalarTower ℝ 𝕜 E := RestrictScalars.isScalarTower ℝ 𝕜 E
  have h := T.toStronglyContinuousSemigroup.continuousOn_realOperator_apply
    (s := Ici (0 : ℝ) ×ˢ (univ : Set E)) continuousOn_fst continuousOn_snd
  exact h.congr fun p hp ↦ (T.toStronglyContinuousSemigroup_realOperator_apply hp.1 p.2).symm

/-- Continuity of `y ↦ T(f y) (g y)` along continuous curves `f : Y → [0, ∞)` and `g : Y → E`. -/
theorem continuousOn_comp (T : C0Semigroup 𝕜 E) {Y : Type*} [TopologicalSpace Y] {s : Set Y}
    {f : Y → ℝ} {g : Y → E} (hf : ContinuousOn f s) (hf0 : ∀ y ∈ s, 0 ≤ f y)
    (hg : ContinuousOn g s) :
    ContinuousOn (fun y ↦ T.op (f y) (g y)) s :=
  T.continuousOn_apply.comp (hf.prodMk hg) fun y hy ↦ ⟨hf0 y hy, mem_univ _⟩

end BanachSpace

/-! ### Exponential Rescaling and Imaginary-Axis Phase Shifts -/

section RescaleAndPhaseShift

variable {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma norm_exp_imag_mul_I (b : ℝ) :
    ‖NormedSpace.exp (((b : 𝕜) * (RCLike.I : 𝕜)))‖ = 1 := by
  have hskew : (b : 𝕜) * (RCLike.I : 𝕜) ∈ skewAdjoint 𝕜 := by
    rw [skewAdjoint.mem_iff, star_mul, RCLike.star_def, RCLike.conj_I, RCLike.conj_ofReal]
    ring
  have hunit : NormedSpace.exp ((b : 𝕜) * (RCLike.I : 𝕜)) ∈ unitary 𝕜 :=
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hskew
  have hsq : ‖NormedSpace.exp ((b : 𝕜) * (RCLike.I : 𝕜))‖ ^ 2 = 1 := by
    have hmul : star (NormedSpace.exp ((b : 𝕜) * (RCLike.I : 𝕜))) *
        NormedSpace.exp ((b : 𝕜) * (RCLike.I : 𝕜)) = 1 :=
      hunit.1
    calc
      ‖NormedSpace.exp ((b : 𝕜) * (RCLike.I : 𝕜))‖ ^ 2
          = ‖star (NormedSpace.exp ((b : 𝕜) * (RCLike.I : 𝕜)))‖ *
              ‖NormedSpace.exp ((b : 𝕜) * (RCLike.I : 𝕜))‖ := by
            rw [norm_star, sq]
      _ = ‖star (NormedSpace.exp ((b : 𝕜) * (RCLike.I : 𝕜))) *
            NormedSpace.exp ((b : 𝕜) * (RCLike.I : 𝕜))‖ := (norm_mul _ _).symm
      _ = 1 := by rw [hmul, norm_one]
  nlinarith [norm_nonneg (NormedSpace.exp ((b : 𝕜) * (RCLike.I : 𝕜)))]

/-- Exponentially rescaled `C₀`-semigroup `t ↦ e^{-ω t} T(t)`. -/
def rescale (T : C0Semigroup 𝕜 E) (ω : ℝ) : C0Semigroup 𝕜 E where
  op t := (Real.exp (-(ω * t)) : 𝕜) • T.op t
  map_zero := by simp
  map_add {s t} hs ht := by
    ext x
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      T.op_add_apply hs ht, map_smul, smul_smul, ← map_mul, ← Real.exp_add]
    have hexp : -(ω * (s + t)) = -(ω * t) + -(ω * s) := by ring
    rw [hexp]
  tendsto_zero x := by
    have hexp : Tendsto (fun t : ℝ ↦ (Real.exp (-(ω * t)) : 𝕜)) (𝓝[≥] 0) (𝓝 (1 : 𝕜)) := by
      have h1 : Continuous fun t : ℝ ↦ (Real.exp (-(ω * t)) : 𝕜) :=
        RCLike.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
      have h0 : Tendsto (fun t : ℝ ↦ (Real.exp (-(ω * t)) : 𝕜)) (𝓝 (0 : ℝ)) (𝓝 (1 : 𝕜)) := by
        simpa using (h1.continuousAt (x := (0 : ℝ))).tendsto
      exact h0.mono_left nhdsWithin_le_nhds
    simpa using hexp.smul (T.tendsto_zero x)

@[simp, grind =]
theorem rescale_op (T : C0Semigroup 𝕜 E) (ω t : ℝ) :
    (T.rescale ω).op t = (Real.exp (-(ω * t)) : 𝕜) • T.op t := by
  rw [rescale]

@[grind =]
theorem rescale_op_apply (T : C0Semigroup 𝕜 E) (ω t : ℝ) (x : E) :
    (T.rescale ω).op t x = (Real.exp (-(ω * t)) : 𝕜) • T.op t x := by
  rw [rescale_op, smul_apply]

@[simp]
theorem rescale_zero (T : C0Semigroup 𝕜 E) : T.rescale 0 = T := by
  ext t x
  simp

/-- Rescaling is additive in the shift parameter. -/
theorem rescale_rescale (T : C0Semigroup 𝕜 E) (ω₁ ω₂ : ℝ) :
    (T.rescale ω₁).rescale ω₂ = T.rescale (ω₁ + ω₂) := by
  ext t x
  simp only [rescale_op_apply, smul_smul, ← map_mul, ← Real.exp_add]
  have hexp : -(ω₂ * t) + -(ω₁ * t) = -((ω₁ + ω₂) * t) := by ring
  rw [hexp]

/-- Exponential rescaling shifts the growth exponent from `ω₀` to `ω₀ - ω`. -/
theorem HasGrowthBound.rescale {T : C0Semigroup 𝕜 E} {M ω₀ : ℝ}
    (hb : T.HasGrowthBound M ω₀) (ω : ℝ) :
    (T.rescale ω).HasGrowthBound M (ω₀ - ω) := by
  intro t ht
  rw [rescale_op, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (Real.exp_nonneg _)]
  calc
    Real.exp (-(ω * t)) * ‖T.op t‖
        ≤ Real.exp (-(ω * t)) * (M * Real.exp (ω₀ * t)) :=
          mul_le_mul_of_nonneg_left (hb t ht) (Real.exp_nonneg _)
    _ = M * Real.exp ((ω₀ - ω) * t) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring

/-- Rescaling a semigroup with growth bound `(1, ω)` by `ω` yields a contraction semigroup. -/
theorem HasGrowthBound.rescale_isContraction {T : C0Semigroup 𝕜 E} {ω : ℝ}
    (hb : T.HasGrowthBound 1 ω) : (T.rescale ω).IsContraction := by
  intro t ht
  have h := hb.rescale ω t ht
  simpa using h

/-- Rescaling commutes with the bridge to `TauCeti`'s `expShift`. -/
theorem rescale_toStronglyContinuousSemigroup [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (T : C0Semigroup 𝕜 E) (ω : ℝ) :
    (T.rescale ω).toStronglyContinuousSemigroup =
      T.toStronglyContinuousSemigroup.expShift ω := by
  ext t x
  simp only [toStronglyContinuousSemigroup_apply, rescale_op_apply,
    TauCeti.Semigroups.StronglyContinuousSemigroup.expShift_apply_apply]
  rw [← RCLike.real_smul_eq_coe_smul]

/-- Phase-shifted `C₀`-semigroup `t ↦ exp (-b t I) • T(t)`. Over `ℝ` (where `RCLike.I = 0`) this
is `T` itself; over `ℂ` it is the imaginary-axis shift `t ↦ e^{-i b t} T(t)`. -/
def phaseShift (T : C0Semigroup 𝕜 E) (b : ℝ) : C0Semigroup 𝕜 E where
  op t := NormedSpace.exp (((-(b * t) : ℝ) : 𝕜) * (RCLike.I : 𝕜)) • T.op t
  map_zero := by simp
  map_add {s t} hs ht := by
    ext x
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      T.op_add_apply hs ht, map_smul, smul_smul]
    congr 1
    have hcomm : Commute (((-(b * t) : ℝ) : 𝕜) * (RCLike.I : 𝕜))
        (((-(b * s) : ℝ) : 𝕜) * (RCLike.I : 𝕜)) :=
      Commute.all _ _
    rw [← NormedSpace.exp_add_of_commute hcomm]
    congr 1
    push_cast
    ring
  tendsto_zero x := by
    have hcont : Continuous fun t : ℝ ↦
        NormedSpace.exp (((-(b * t) : ℝ) : 𝕜) * (RCLike.I : 𝕜)) :=
      (NormedSpace.exp_continuous (𝔸 := 𝕜)).comp
        ((RCLike.continuous_ofReal.comp
          (continuous_const.mul continuous_id).neg).mul continuous_const)
    have h0 : Tendsto (fun t : ℝ ↦ NormedSpace.exp (((-(b * t) : ℝ) : 𝕜) * (RCLike.I : 𝕜)))
        (𝓝 (0 : ℝ)) (𝓝 (1 : 𝕜)) := by
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
    simpa using (h0.mono_left nhdsWithin_le_nhds).smul (T.tendsto_zero x)

@[simp, grind =]
theorem phaseShift_op (T : C0Semigroup 𝕜 E) (b t : ℝ) :
    (T.phaseShift b).op t =
      NormedSpace.exp (((-(b * t) : ℝ) : 𝕜) * (RCLike.I : 𝕜)) • T.op t := by
  rw [phaseShift]

@[grind =]
theorem phaseShift_op_apply (T : C0Semigroup 𝕜 E) (b t : ℝ) (x : E) :
    (T.phaseShift b).op t x =
      NormedSpace.exp (((-(b * t) : ℝ) : 𝕜) * (RCLike.I : 𝕜)) • T.op t x := by
  rw [phaseShift_op, smul_apply]

@[simp]
theorem phaseShift_zero (T : C0Semigroup 𝕜 E) : T.phaseShift 0 = T := by
  ext t x
  simp

/-- Phase shifting is isometric on operator norms. -/
theorem norm_phaseShift_op (T : C0Semigroup 𝕜 E) (b t : ℝ) :
    ‖(T.phaseShift b).op t‖ = ‖T.op t‖ := by
  rw [phaseShift_op, norm_smul, norm_exp_imag_mul_I, one_mul]

/-- Phase shifting preserves exponential growth bounds. -/
theorem HasGrowthBound.phaseShift {T : C0Semigroup 𝕜 E} {M ω : ℝ}
    (hb : T.HasGrowthBound M ω) (b : ℝ) :
    (T.phaseShift b).HasGrowthBound M ω := by
  intro t ht
  rw [T.norm_phaseShift_op b t]
  exact hb t ht

end RescaleAndPhaseShift

/-! ### Identity and Bounded-Generator Semigroups -/

section Id

/-- The trivial identity `C₀`-semigroup `T(t) = I`. -/
def id (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    C0Semigroup 𝕜 E where
  op _ := ContinuousLinearMap.id 𝕜 E
  map_zero := rfl
  map_add _ _ := by ext; rfl
  tendsto_zero x := tendsto_const_nhds

end Id

section Constructors

variable {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

@[simp, grind =]
theorem id_op (t : ℝ) : (C0Semigroup.id 𝕜 E).op t = ContinuousLinearMap.id 𝕜 E := by
  rw [id]

@[grind =]
theorem id_op_apply (t : ℝ) (x : E) : (C0Semigroup.id 𝕜 E).op t x = x := by
  rw [id_op, ContinuousLinearMap.id_apply]

/-- The identity semigroup is a contraction semigroup. -/
theorem id_isContraction : (C0Semigroup.id 𝕜 E).IsContraction := by
  intro _ _
  exact ContinuousLinearMap.norm_id_le

/-- The uniformly continuous `C₀`-semigroup `T(t) = exp (t • A)` generated by a bounded operator
`A : E →L[𝕜] E` on a Banach space `E`. -/
def ofBounded [CompleteSpace E] (A : E →L[𝕜] E) : C0Semigroup 𝕜 E where
  op t := NormedSpace.exp ((t : 𝕜) • A)
  map_zero := by
    simp [ContinuousLinearMap.one_def]
  map_add {s t} _ _ := by
    rw [RCLike.ofReal_add, ContinuousLinearMap.exp_add_smul]
  tendsto_zero x := by
    have hcont : Continuous fun t : ℝ ↦ NormedSpace.exp ((t : 𝕜) • A) x :=
      ((differentiable_exp_smul_const 𝕜 A).continuous.comp
        RCLike.continuous_ofReal).clm_apply continuous_const
    have h0 : Tendsto (fun t : ℝ ↦ NormedSpace.exp ((t : 𝕜) • A) x) (𝓝 (0 : ℝ)) (𝓝 x) := by
      simpa [ContinuousLinearMap.one_def] using (hcont.continuousAt (x := (0 : ℝ))).tendsto
    exact h0.mono_left nhdsWithin_le_nhds

@[simp, grind =]
theorem ofBounded_op [CompleteSpace E] (A : E →L[𝕜] E) (t : ℝ) :
    (ofBounded A).op t = NormedSpace.exp ((t : 𝕜) • A) := by
  rw [ofBounded]

@[grind =]
theorem ofBounded_op_apply [CompleteSpace E] (A : E →L[𝕜] E) (t : ℝ) (x : E) :
    (ofBounded A).op t x = NormedSpace.exp ((t : 𝕜) • A) x := by
  rw [ofBounded_op]

@[simp]
theorem ofBounded_zero [CompleteSpace E] :
    ofBounded (0 : E →L[𝕜] E) = C0Semigroup.id 𝕜 E := by
  ext t x
  simp [ContinuousLinearMap.one_def]

/-- The bounded-generator semigroup is uniformly (operator-norm) continuous in `t : ℝ`. -/
theorem ofBounded_continuous [CompleteSpace E] (A : E →L[𝕜] E) :
    Continuous (ofBounded A).op := by
  have h : (ofBounded A).op = fun t : ℝ ↦ NormedSpace.exp ((t : 𝕜) • A) := by
    funext t
    exact ofBounded_op A t
  rw [h]
  exact (differentiable_exp_smul_const 𝕜 A).continuous.comp RCLike.continuous_ofReal

/-- The bounded-generator semigroup `ofBounded A` satisfies the exponential growth bound
`(1, ‖A‖)`. -/
theorem ofBounded_hasGrowthBound [CompleteSpace E] (A : E →L[𝕜] E) :
    (ofBounded A).HasGrowthBound 1 ‖A‖ := by
  intro t ht
  rw [ofBounded_op, one_mul]
  simpa only [RCLike.norm_ofReal, abs_of_nonneg ht, mul_comm] using
    TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le A (t : 𝕜)

/-- Bridge identifying `ofBounded A` over `ℝ` with `TauCeti`'s bounded-generator semigroup. -/
theorem ofBounded_toStronglyContinuousSemigroup {F : Type v} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (A : F →L[ℝ] F) :
    (ofBounded A).toStronglyContinuousSemigroup =
      TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A := by
  ext t x
  simp

end Constructors

/-! ### Non-Degenerate Concrete Witnesses -/

section Witnesses

/-- Scalar exponential semigroup `t ↦ exp (t c)` on `𝕜` built from `ofBounded`. -/
theorem ofBounded_smul_id_op_apply {𝕜 : Type u} [RCLike 𝕜] (c : 𝕜) (t : ℝ) (x : 𝕜) :
    (ofBounded (c • ContinuousLinearMap.id 𝕜 𝕜)).op t x =
      NormedSpace.exp ((t : 𝕜) * c) * x := by
  rw [ofBounded_op_apply, smul_smul]
  simpa [smul_eq_mul] using
    ContinuousLinearMap.exp_apply_of_apply_eq_smul
      (((t : 𝕜) * c) • ContinuousLinearMap.id 𝕜 𝕜) (x := x) (μ := (t : 𝕜) * c)
      (by simp)

/-- Non-degenerate witness over `ℝ`: `ofBounded (-id)` is a contraction semigroup with strictly
decaying orbit `t ↦ Real.exp (-t) * x`. -/
theorem witness_real_decay_contraction :
    let T := ofBounded ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    T.IsContraction ∧ ∀ t x : ℝ, T.op t x = Real.exp (-t) * x := by
  refine ⟨fun t ht ↦ ?_, fun t x ↦ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [ofBounded_smul_id_op_apply (𝕜 := ℝ), one_mul, RCLike.ofReal_real_eq_id, id_eq,
      mul_neg_one, ← Real.exp_eq_exp_ℝ, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg x) (Real.exp_le_one_iff.mpr (by linarith))
  · rw [ofBounded_smul_id_op_apply (𝕜 := ℝ), RCLike.ofReal_real_eq_id, id_eq, mul_neg_one,
      ← Real.exp_eq_exp_ℝ]

/-- Non-degenerate witness over `ℂ`: `ofBounded (i • id)` is a unitary (contraction) semigroup
whose growth bound is `(1, 0)` and whose orbits rotate as `t ↦ Complex.exp (i * t) * z`. -/
theorem witness_complex_unitary_contraction :
    let T := ofBounded (Complex.I • ContinuousLinearMap.id ℂ ℂ)
    T.IsContraction ∧ T.HasGrowthBound 1 0 ∧
      ∀ t : ℝ, ∀ z : ℂ, T.op t z = Complex.exp (t * Complex.I) * z := by
  have happly : ∀ (t : ℝ) (z : ℂ),
      (ofBounded (Complex.I • ContinuousLinearMap.id ℂ ℂ)).op t z =
        Complex.exp (t * Complex.I) * z := by
    intro t z
    rw [ofBounded_smul_id_op_apply (𝕜 := ℂ)]
    simp [Complex.exp_eq_exp_ℂ]
  have hcontr : (ofBounded (Complex.I • ContinuousLinearMap.id ℂ ℂ)).IsContraction := by
    intro t _
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [happly, one_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact ⟨hcontr, hcontr.hasGrowthBound, happly⟩

end Witnesses

end C0Semigroup

end OperatorSemigroup
