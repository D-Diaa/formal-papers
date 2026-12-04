module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Periodic Continuous and Periodic Lipschitz (`W^{1,\infty}_T`) Curve Spaces

This module develops the Banach spaces of `T`-periodic continuous curves `C_T([0, T]; E)` and
`T`-periodic Lipschitz curves `W^{1,\infty}_T([0, T]; E)` valued in a real normed space `E`,
together with weak/classical differentiation, the mean-oscillation direct sum decomposition,
Arzelà–Ascoli compact embedding with norm lower semicontinuity, and sharp periodic oscillation
inequalities.

For any period `T : ℝ`, elements of `TauCeti.PeriodicContinuous T E` are continuous curves on
`Set.Icc (0 : ℝ) T` with `u 0 = u T` whenever `0 ≤ T`, under `‖u‖ = ‖u.toContinuousMap‖`.
Elements of `TauCeti.PeriodicLipschitz T E` are periodic Lipschitz curves under the exact norm
`‖u‖ = ‖u.toContinuousMap‖ + u.lipConst`, where `u.lipConst` is the optimal Lipschitz constant.
When `E` is finite-dimensional and `0 < T`, Rademacher's theorem identifies `deriv u.extend` as
the weak derivative on `(0, T)` with essential supremum norm `ENNReal.ofReal u.lipConst`.

## Main declarations

* `TauCeti.PeriodicContinuous`: Banach space `C_T([0, T]; E)` with `constL`, `norm_le_iff`, and
  `norm_apply_le`.
* `TauCeti.PeriodicLipschitz`: Banach space `W^{1,\infty}_T([0, T]; E)` with `lipConst`,
  `extend`, `ae_hasDerivAt_extend`, `hasWeakLineDerivOn_extend`, `integral_deriv_extend_eq_sub`,
  `eLpNorm_deriv_extend_eq_lipConst`, `norm_deriv_extend_ae_le`, and integration by parts
  `integral_inner_deriv_extend_eq_sub` / `integral_inner_deriv_extend_eq_sub_of_contDiff`.
* `TauCeti.PeriodicLipschitz.toPeriodicContinuousL`, `PeriodicLipschitz.meanL`,
  `PeriodicLipschitz.constL`, `PeriodicLipschitz.oscL`, `PeriodicLipschitz.constProjL`, and
  `PeriodicLipschitz.zeroMeanSubmodule` (`isCompl_range_constL_zeroMeanSubmodule`).
* Compact embedding and lower semicontinuity:
  `PeriodicLipschitz.isCompact_closure_image_toPeriodicContinuousL`,
  `PeriodicLipschitz.exists_periodicLipschitz_and_norm_le_liminf`,
  `PeriodicLipschitz.exists_subseq_tendsto_toPeriodicContinuousL`,
  `PeriodicLipschitz.isClosed_image_closedBall_toPeriodicContinuousL`.
* Sharp periodic oscillation and `L²`-derivative estimates:
  `PeriodicLipschitz.norm_sub_le_lipConst_mul_min`, `PeriodicLipschitz.integral_min_abs_sub_eq`,
  `PeriodicLipschitz.norm_oscL_toPeriodicContinuous_le`,
  `PeriodicLipschitz.norm_toPeriodicContinuous_ge_sub_one`,
  `PeriodicLipschitz.sq_norm_oscL_le_integral_sq_deriv`,
  `PeriodicLipschitz.norm_toPeriodicContinuous_le_of_meanL_eq_zero`,
  `PeriodicLipschitz.norm_apply_ge_of_lipConst_le_one`.
* Non-vacuity and sharpness witnesses on `[0, 1]`:
  `PeriodicLipschitz.sinWave` and `PeriodicContinuous.sqrtArc`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval NNReal

namespace TauCeti

/-! ### Periodic continuous curves `C_T([0, T]; E)` -/

/-- The space `C_T([0, T]; E)` of continuous curves on `[0, T]` with matching endpoints whenever
`0 ≤ T`. -/
structure PeriodicContinuous (T : ℝ) (E : Type*) [TopologicalSpace E] where
  /-- The underlying continuous map on `[0, T]`. -/
  toContinuousMap : C(Icc (0 : ℝ) T, E)
  /-- Matching endpoint condition `u(0) = u(T)` whenever `0 ≤ T`. -/
  endpoint_eq' :
    ∀ hT : 0 ≤ T, toContinuousMap ⟨0, le_rfl, hT⟩ = toContinuousMap ⟨T, hT, le_rfl⟩

namespace PeriodicContinuous

section Topological

variable {T : ℝ} {E : Type*} [TopologicalSpace E]

/-- Coercion of a periodic continuous curve to a function on `[0, T]`. -/
instance instFunLike : FunLike (PeriodicContinuous T E) (Icc (0 : ℝ) T) E where
  coe u := u.toContinuousMap
  coe_injective u v h := by cases u; cases v; congr; exact DFunLike.coe_injective h

@[simp] theorem toContinuousMap_apply (u : PeriodicContinuous T E) (t : Icc (0 : ℝ) T) :
    u.toContinuousMap t = u t := rfl

/-- Two periodic continuous curves are equal if they agree pointwise on `[0, T]`. -/
@[ext] theorem ext {u v : PeriodicContinuous T E} (h : ∀ t, u t = v t) : u = v :=
  DFunLike.ext u v h

/-- Injectivity of `PeriodicContinuous.toContinuousMap`. -/
theorem toContinuousMap_injective :
    Function.Injective (toContinuousMap : PeriodicContinuous T E → C(Icc (0 : ℝ) T, E)) :=
  fun _ _ h ↦ ext fun t ↦ DFunLike.congr_fun h t

/-- Periodic boundary condition `u(0) = u(T)` for `0 ≤ T`. -/
theorem endpoint_eq (u : PeriodicContinuous T E) (hT : 0 ≤ T) :
    u ⟨0, le_rfl, hT⟩ = u ⟨T, hT, le_rfl⟩ := u.endpoint_eq' hT

end Topological

section Normed

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E]

/-- Zero periodic continuous curve. -/
instance instZero : Zero (PeriodicContinuous T E) := ⟨⟨0, fun _ ↦ rfl⟩⟩
/-- Pointwise addition of periodic continuous curves. -/
instance instAdd : Add (PeriodicContinuous T E) :=
  ⟨fun u v ↦ ⟨u.toContinuousMap + v.toContinuousMap,
    fun hT ↦ by simp [u.endpoint_eq' hT, v.endpoint_eq' hT]⟩⟩
/-- Pointwise negation of periodic continuous curves. -/
instance instNeg : Neg (PeriodicContinuous T E) :=
  ⟨fun u ↦ ⟨-u.toContinuousMap, fun hT ↦ by simp [u.endpoint_eq' hT]⟩⟩
/-- Pointwise subtraction of periodic continuous curves. -/
instance instSub : Sub (PeriodicContinuous T E) :=
  ⟨fun u v ↦ ⟨u.toContinuousMap - v.toContinuousMap,
    fun hT ↦ by simp [u.endpoint_eq' hT, v.endpoint_eq' hT]⟩⟩
/-- Natural-number scalar multiplication on periodic continuous curves. -/
instance instNSMul : SMul ℕ (PeriodicContinuous T E) :=
  ⟨fun n u ↦ ⟨n • u.toContinuousMap, fun hT ↦ by simp [u.endpoint_eq' hT]⟩⟩
/-- Integer scalar multiplication on periodic continuous curves. -/
instance instZSMul : SMul ℤ (PeriodicContinuous T E) :=
  ⟨fun n u ↦ ⟨n • u.toContinuousMap, fun hT ↦ by simp [u.endpoint_eq' hT]⟩⟩

@[simp] theorem toContinuousMap_zero : (0 : PeriodicContinuous T E).toContinuousMap = 0 := rfl
@[simp] theorem toContinuousMap_add (u v : PeriodicContinuous T E) :
    (u + v).toContinuousMap = u.toContinuousMap + v.toContinuousMap := rfl
@[simp] theorem toContinuousMap_sub (u v : PeriodicContinuous T E) :
    (u - v).toContinuousMap = u.toContinuousMap - v.toContinuousMap := rfl
@[simp] theorem toContinuousMap_neg (u : PeriodicContinuous T E) :
    (-u).toContinuousMap = -u.toContinuousMap := rfl
@[simp] theorem zero_apply (t : Icc (0 : ℝ) T) : (0 : PeriodicContinuous T E) t = 0 := rfl
@[simp] theorem add_apply (u v : PeriodicContinuous T E) (t : Icc (0 : ℝ) T) :
    (u + v) t = u t + v t := rfl
@[simp] theorem sub_apply (u v : PeriodicContinuous T E) (t : Icc (0 : ℝ) T) :
    (u - v) t = u t - v t := rfl
@[simp] theorem neg_apply (u : PeriodicContinuous T E) (t : Icc (0 : ℝ) T) :
    (-u) t = -u t := rfl

/-- Abelian group structure on `PeriodicContinuous T E`, pulled back from `C(Icc 0 T, E)`. -/
instance instAddCommGroup : AddCommGroup (PeriodicContinuous T E) :=
  toContinuousMap_injective.addCommGroup toContinuousMap rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- The forgetful additive homomorphism to `C(Icc 0 T, E)`. -/
def toContinuousMapAddHom : PeriodicContinuous T E →+ C(Icc (0 : ℝ) T, E) where
  toFun := toContinuousMap; map_zero' := rfl; map_add' _ _ := rfl

/-- Banach-space norm on `PeriodicContinuous T E`, induced from `C(Icc 0 T, E)`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (PeriodicContinuous T E) :=
  NormedAddCommGroup.induced (PeriodicContinuous T E) C(Icc (0 : ℝ) T, E)
    toContinuousMapAddHom toContinuousMap_injective

/-- Norm identity `‖u‖ = ‖u.toContinuousMap‖`. -/
theorem norm_def (u : PeriodicContinuous T E) : ‖u‖ = ‖u.toContinuousMap‖ := rfl

/-- Pointwise evaluation is bounded by the supremum norm. -/
theorem norm_apply_le (u : PeriodicContinuous T E) (t : Icc (0 : ℝ) T) : ‖u t‖ ≤ ‖u‖ :=
  ContinuousMap.norm_coe_le_norm u.toContinuousMap t

/-- Characterization of the supremum norm bound on `PeriodicContinuous T E`. -/
theorem norm_le_iff {u : PeriodicContinuous T E} {C : ℝ} (hC : 0 ≤ C) :
    ‖u‖ ≤ C ↔ ∀ t : Icc (0 : ℝ) T, ‖u t‖ ≤ C := ContinuousMap.norm_le u.toContinuousMap hC

/-- The forgetful map to `C(Icc 0 T, E)` is an isometry. -/
theorem isometry_toContinuousMap :
    Isometry (toContinuousMap : PeriodicContinuous T E → C(Icc (0 : ℝ) T, E)) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- The periodic subspace is closed in `C(Icc 0 T, E)`. -/
theorem isClosed_range_toContinuousMap :
    IsClosed (range (toContinuousMap : PeriodicContinuous T E → C(Icc (0 : ℝ) T, E))) := by
  have hr : range (toContinuousMap : PeriodicContinuous T E → C(Icc (0 : ℝ) T, E)) =
      ⋂ hT : 0 ≤ T, {f : C(Icc (0 : ℝ) T, E) | f ⟨0, le_rfl, hT⟩ = f ⟨T, hT, le_rfl⟩} := by
    ext f; simp only [mem_range, mem_iInter, mem_ofPred_eq]
    exact ⟨fun ⟨u, hu⟩ hT ↦ hu ▸ u.endpoint_eq' hT, fun h ↦ ⟨⟨f, h⟩, rfl⟩⟩
  rw [hr]
  exact isClosed_iInter fun _ ↦ isClosed_eq (continuous_eval_const _) (continuous_eval_const _)

/-- `PeriodicContinuous T E` is a Banach space whenever `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (PeriodicContinuous T E) :=
  (completeSpace_iff_isComplete_range isometry_toContinuousMap.isUniformInducing).2
    isClosed_range_toContinuousMap.isComplete

section NormedSpace

variable [NormedSpace ℝ E]

/-- Real scalar multiplication on periodic continuous curves. -/
instance instSMul : SMul ℝ (PeriodicContinuous T E) :=
  ⟨fun c u ↦ ⟨c • u.toContinuousMap, fun hT ↦ by simp [u.endpoint_eq' hT]⟩⟩

@[simp] theorem toContinuousMap_smul (c : ℝ) (u : PeriodicContinuous T E) :
    (c • u).toContinuousMap = c • u.toContinuousMap := rfl
@[simp] theorem smul_apply (c : ℝ) (u : PeriodicContinuous T E) (t : Icc (0 : ℝ) T) :
    (c • u) t = c • u t := rfl

/-- Real module structure on `PeriodicContinuous T E`. -/
instance instModule : Module ℝ (PeriodicContinuous T E) :=
  toContinuousMap_injective.module ℝ toContinuousMapAddHom fun _ _ ↦ rfl

/-- Real normed vector space structure on `PeriodicContinuous T E`. -/
instance instNormedSpace : NormedSpace ℝ (PeriodicContinuous T E) where
  norm_smul_le c u := norm_smul_le c u.toContinuousMap

/-- The continuous linear inclusion of constant curves into `PeriodicContinuous T E`. -/
def constL : E →L[ℝ] PeriodicContinuous T E :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ⟨ContinuousMap.const _ ξ, fun _ ↦ rfl⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun ξ ↦ by rw [one_mul]; exact (norm_le_iff (norm_nonneg ξ)).2 fun _ ↦ le_rfl)

@[simp] theorem constL_apply (ξ : E) (t : Icc (0 : ℝ) T) : (constL (T := T) ξ) t = ξ := rfl

/-- The norm of a constant curve in `PeriodicContinuous T E` is at most `‖ξ‖`. -/
theorem norm_constL_le (ξ : E) : ‖constL (T := T) ξ‖ ≤ ‖ξ‖ :=
  (norm_le_iff (norm_nonneg ξ)).2 fun _ ↦ le_rfl

/-- For `0 ≤ T`, the constant-curve inclusion into `PeriodicContinuous T E` is isometric. -/
theorem norm_constL (hT : 0 ≤ T) (ξ : E) : ‖constL (T := T) ξ‖ = ‖ξ‖ :=
  le_antisymm (norm_constL_le ξ) (norm_apply_le (constL (T := T) ξ) ⟨0, le_rfl, hT⟩)

end NormedSpace

end Normed

end PeriodicContinuous

/-! ### Periodic Lipschitz curves `W^{1,\infty}_T([0, T]; E)` -/

/-- The space `W^{1,\infty}_T([0, T]; E)` of Lipschitz curves on `[0, T]` with matching endpoints
whenever `0 ≤ T`. -/
structure PeriodicLipschitz (T : ℝ) (E : Type*) [PseudoMetricSpace E] where
  /-- The underlying continuous map on `[0, T]`. -/
  toContinuousMap : C(Icc (0 : ℝ) T, E)
  /-- Matching endpoint condition `u(0) = u(T)` whenever `0 ≤ T`. -/
  endpoint_eq' :
    ∀ hT : 0 ≤ T, toContinuousMap ⟨0, le_rfl, hT⟩ = toContinuousMap ⟨T, hT, le_rfl⟩
  /-- Existence of a global Lipschitz constant on `[0, T]`. -/
  lipschitz : ∃ C : ℝ≥0, LipschitzWith C toContinuousMap

namespace PeriodicLipschitz

section PseudoMetric

variable {T : ℝ} {E : Type*} [PseudoMetricSpace E]

/-- Coercion of a periodic Lipschitz curve to a function on `[0, T]`. -/
instance instFunLike : FunLike (PeriodicLipschitz T E) (Icc (0 : ℝ) T) E where
  coe u := u.toContinuousMap
  coe_injective u v h := by cases u; cases v; congr; exact DFunLike.coe_injective h

@[simp] theorem toContinuousMap_apply (u : PeriodicLipschitz T E) (t : Icc (0 : ℝ) T) :
    u.toContinuousMap t = u t := rfl

/-- Two periodic Lipschitz curves are equal if they agree pointwise on `[0, T]`. -/
@[ext] theorem ext {u v : PeriodicLipschitz T E} (h : ∀ t, u t = v t) : u = v :=
  DFunLike.ext u v h

/-- Injectivity of `PeriodicLipschitz.toContinuousMap`. -/
theorem toContinuousMap_injective :
    Function.Injective (toContinuousMap : PeriodicLipschitz T E → C(Icc (0 : ℝ) T, E)) :=
  fun _ _ h ↦ ext fun t ↦ DFunLike.congr_fun h t

/-- Periodic boundary condition `u(0) = u(T)` for `0 ≤ T`. -/
theorem endpoint_eq (u : PeriodicLipschitz T E) (hT : 0 ≤ T) :
    u ⟨0, le_rfl, hT⟩ = u ⟨T, hT, le_rfl⟩ := u.endpoint_eq' hT

/-- Forget the Lipschitz property and view `u` in `PeriodicContinuous T E`. -/
def toPeriodicContinuous (u : PeriodicLipschitz T E) : PeriodicContinuous T E :=
  ⟨u.toContinuousMap, u.endpoint_eq'⟩

@[simp] theorem toPeriodicContinuous_apply (u : PeriodicLipschitz T E) (t : Icc (0 : ℝ) T) :
    u.toPeriodicContinuous t = u t := rfl
@[simp] theorem toPeriodicContinuous_toContinuousMap (u : PeriodicLipschitz T E) :
    u.toPeriodicContinuous.toContinuousMap = u.toContinuousMap := rfl

end PseudoMetric

section LipConst

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E]

/-- The optimal Lipschitz constant of a periodic Lipschitz curve `u` on `[0, T]`. -/
def lipConst (u : PeriodicLipschitz T E) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ s t : Icc (0 : ℝ) T, ‖u s - u t‖ ≤ C * |(s : ℝ) - t|}

/-- Definitional unfolding of `lipConst`. -/
theorem lipConst_def (u : PeriodicLipschitz T E) : u.lipConst =
    sInf {C : ℝ | 0 ≤ C ∧ ∀ s t : Icc (0 : ℝ) T, ‖u s - u t‖ ≤ C * |(s : ℝ) - t|} := rfl

/-- The optimal Lipschitz constant is nonnegative. -/
theorem lipConst_nonneg (u : PeriodicLipschitz T E) : 0 ≤ u.lipConst :=
  Real.sInf_nonneg fun _ hC ↦ hC.1

/-- Pointwise Lipschitz bound with the optimal constant `u.lipConst`. -/
theorem norm_sub_le_lipConst (u : PeriodicLipschitz T E) (s t : Icc (0 : ℝ) T) :
    ‖u s - u t‖ ≤ u.lipConst * |(s : ℝ) - t| := by
  by_cases hst : (s : ℝ) = t
  · simp [Subtype.ext hst]
  · have hpos : 0 < |(s : ℝ) - t| := abs_pos.2 (sub_ne_zero.2 hst)
    have hne : {C : ℝ | 0 ≤ C ∧
        ∀ a b : Icc (0 : ℝ) T, ‖u a - u b‖ ≤ C * |(a : ℝ) - b|}.Nonempty :=
      let ⟨C, hC⟩ := u.lipschitz
      ⟨C, C.2, fun a b ↦ by
        simpa [dist_eq_norm, Subtype.dist_eq, Real.dist_eq] using hC.dist_le_mul a b⟩
    exact (div_le_iff₀ hpos).1 (le_csInf hne fun C hC ↦ (div_le_iff₀ hpos).2 (hC.2 s t))

/-- Characterization of upper bounds on `u.lipConst`. -/
theorem lipConst_le_iff {u : PeriodicLipschitz T E} {C : ℝ} (hC : 0 ≤ C) :
    u.lipConst ≤ C ↔ ∀ s t : Icc (0 : ℝ) T, ‖u s - u t‖ ≤ C * |(s : ℝ) - t| :=
  ⟨fun h s t ↦ (norm_sub_le_lipConst u s t).trans (mul_le_mul_of_nonneg_right h (abs_nonneg _)),
   fun h ↦ csInf_le ⟨0, fun _ h' ↦ h'.1⟩ ⟨hC, h⟩⟩

/-- The underlying continuous map of `u` is Lipschitz with constant `u.lipConst`. -/
theorem lipschitzWith_lipConst (u : PeriodicLipschitz T E) :
    LipschitzWith ⟨u.lipConst, u.lipConst_nonneg⟩ u.toContinuousMap :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by
    rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq]; exact norm_sub_le_lipConst u s t

/-- Zero periodic Lipschitz curve. -/
instance instZero : Zero (PeriodicLipschitz T E) :=
  ⟨⟨0, fun _ ↦ rfl, ⟨0, LipschitzWith.const 0⟩⟩⟩
/-- Pointwise addition of periodic Lipschitz curves. -/
instance instAdd : Add (PeriodicLipschitz T E) :=
  ⟨fun u v ↦ ⟨u.toContinuousMap + v.toContinuousMap,
    fun hT ↦ by simp [u.endpoint_eq' hT, v.endpoint_eq' hT],
    ⟨_, u.lipschitzWith_lipConst.add v.lipschitzWith_lipConst⟩⟩⟩
/-- Pointwise negation of periodic Lipschitz curves. -/
instance instNeg : Neg (PeriodicLipschitz T E) :=
  ⟨fun u ↦ ⟨-u.toContinuousMap, fun hT ↦ by simp [u.endpoint_eq' hT],
    ⟨_, u.lipschitzWith_lipConst.neg⟩⟩⟩
/-- Pointwise subtraction of periodic Lipschitz curves. -/
instance instSub : Sub (PeriodicLipschitz T E) :=
  ⟨fun u v ↦ ⟨u.toContinuousMap - v.toContinuousMap,
    fun hT ↦ by simp [u.endpoint_eq' hT, v.endpoint_eq' hT],
    ⟨_, u.lipschitzWith_lipConst.sub v.lipschitzWith_lipConst⟩⟩⟩
/-- Natural-number scalar multiplication on periodic Lipschitz curves. -/
instance instNSMul : SMul ℕ (PeriodicLipschitz T E) :=
  ⟨fun n u ↦ ⟨n • u.toContinuousMap, fun hT ↦ by simp [u.endpoint_eq' hT],
    ⟨⟨(n : ℝ) * u.lipConst, mul_nonneg (Nat.cast_nonneg n) u.lipConst_nonneg⟩,
      LipschitzWith.of_dist_le_mul fun s t ↦ by
        rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq]
        change ‖n • u s - n • u t‖ ≤ ((n : ℝ) * u.lipConst) * |(s : ℝ) - t|
        rw [← smul_sub, mul_assoc]
        exact norm_nsmul_le.trans
          (mul_le_mul_of_nonneg_left (norm_sub_le_lipConst u s t) (Nat.cast_nonneg n))⟩⟩⟩
/-- Integer scalar multiplication on periodic Lipschitz curves. -/
instance instZSMul : SMul ℤ (PeriodicLipschitz T E) :=
  ⟨fun n u ↦ ⟨n • u.toContinuousMap, fun hT ↦ by simp [u.endpoint_eq' hT],
    ⟨⟨‖n‖ * u.lipConst, mul_nonneg (norm_nonneg n) u.lipConst_nonneg⟩,
      LipschitzWith.of_dist_le_mul fun s t ↦ by
        rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq]
        change ‖n • u s - n • u t‖ ≤ (‖n‖ * u.lipConst) * |(s : ℝ) - t|
        rw [← smul_sub, mul_assoc]
        exact (norm_zsmul_le n (u s - u t)).trans
          (mul_le_mul_of_nonneg_left (norm_sub_le_lipConst u s t) (norm_nonneg n))⟩⟩⟩

@[simp] theorem toContinuousMap_zero : (0 : PeriodicLipschitz T E).toContinuousMap = 0 := rfl
@[simp] theorem toContinuousMap_add (u v : PeriodicLipschitz T E) :
    (u + v).toContinuousMap = u.toContinuousMap + v.toContinuousMap := rfl
@[simp] theorem toContinuousMap_sub (u v : PeriodicLipschitz T E) :
    (u - v).toContinuousMap = u.toContinuousMap - v.toContinuousMap := rfl
@[simp] theorem toContinuousMap_neg (u : PeriodicLipschitz T E) :
    (-u).toContinuousMap = -u.toContinuousMap := rfl
@[simp] theorem zero_apply (t : Icc (0 : ℝ) T) : (0 : PeriodicLipschitz T E) t = 0 := rfl
@[simp] theorem add_apply (u v : PeriodicLipschitz T E) (t : Icc (0 : ℝ) T) :
    (u + v) t = u t + v t := rfl
@[simp] theorem sub_apply (u v : PeriodicLipschitz T E) (t : Icc (0 : ℝ) T) :
    (u - v) t = u t - v t := rfl
@[simp] theorem neg_apply (u : PeriodicLipschitz T E) (t : Icc (0 : ℝ) T) :
    (-u) t = -u t := rfl

/-- Abelian group structure on `PeriodicLipschitz T E`, pulled back from `C(Icc 0 T, E)`. -/
instance instAddCommGroup : AddCommGroup (PeriodicLipschitz T E) :=
  toContinuousMap_injective.addCommGroup toContinuousMap rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] theorem lipConst_zero : (0 : PeriodicLipschitz T E).lipConst = 0 :=
  le_antisymm ((lipConst_le_iff le_rfl).2 fun _ _ ↦ by simp) (lipConst_nonneg 0)
@[simp] theorem lipConst_neg (u : PeriodicLipschitz T E) : (-u).lipConst = u.lipConst := by
  refine le_antisymm
    ((lipConst_le_iff u.lipConst_nonneg).2 fun s t ↦ by
      rw [neg_apply, neg_apply, neg_sub_neg, norm_sub_rev]; exact norm_sub_le_lipConst u s t)
    ((lipConst_le_iff (-u).lipConst_nonneg).2 fun s t ↦ by
      have h := norm_sub_le_lipConst (-u) s t
      rwa [neg_apply, neg_apply, neg_sub_neg, norm_sub_rev] at h)

/-- Subadditivity of the optimal Lipschitz constant. -/
theorem lipConst_add_le (u v : PeriodicLipschitz T E) :
    (u + v).lipConst ≤ u.lipConst + v.lipConst := by
  refine (lipConst_le_iff (add_nonneg u.lipConst_nonneg v.lipConst_nonneg)).2 fun s t ↦ ?_
  rw [add_apply, add_apply]
  have htri : ‖(u s + v s) - (u t + v t)‖ ≤ ‖u s - u t‖ + ‖v s - v t‖ := by
    rw [show (u s + v s) - (u t + v t) = (u s - u t) + (v s - v t) by abel]; exact norm_add_le _ _
  linarith [norm_sub_le_lipConst u s t, norm_sub_le_lipConst v s t]

/-- Subadditivity of `lipConst` under subtraction. -/
theorem lipConst_sub_le (u v : PeriodicLipschitz T E) :
    (u - v).lipConst ≤ u.lipConst + v.lipConst := by
  rw [sub_eq_add_neg]; exact (lipConst_add_le u (-v)).trans (by rw [lipConst_neg])

/-- The `W^{1,\infty}_T` norm `‖u‖ = ‖u.toContinuousMap‖ + u.lipConst`. -/
instance instNorm : Norm (PeriodicLipschitz T E) := ⟨fun u ↦ ‖u.toContinuousMap‖ + u.lipConst⟩

/-- The exact `W^{1,\infty}_T` norm formula `‖u‖ = ‖u.toContinuousMap‖ + u.lipConst`. -/
theorem norm_def (u : PeriodicLipschitz T E) : ‖u‖ = ‖u.toContinuousMap‖ + u.lipConst := rfl

/-- The `W^{1,\infty}_T` normed abelian group structure on `PeriodicLipschitz T E`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (PeriodicLipschitz T E) where
  dist u v := ‖u - v‖
  dist_self u := by simp [norm_def]
  dist_comm u v := by
    rw [← neg_sub, norm_def, norm_def, toContinuousMap_neg, norm_neg, lipConst_neg]
  dist_triangle u v w := by
    rw [show u - w = (u - v) + (v - w) by abel, norm_def, norm_def, norm_def, toContinuousMap_add]
    linarith [norm_add_le (u - v).toContinuousMap (v - w).toContinuousMap,
      lipConst_add_le (u - v) (v - w)]
  edist_dist u v := by
    have hnn : 0 ≤ ‖u - v‖ := add_nonneg (norm_nonneg _) (u - v).lipConst_nonneg
    simp only [ENNReal.ofReal_eq_coe_nnreal hnn]
  eq_of_dist_eq_zero {u v} h := by
    have h0 : ‖(u - v).toContinuousMap‖ = 0 := by
      have : ‖(u - v).toContinuousMap‖ + (u - v).lipConst = 0 := h
      exact le_antisymm (by linarith [(u - v).lipConst_nonneg]) (norm_nonneg _)
    exact sub_eq_zero.1 (toContinuousMap_injective (norm_eq_zero.1 h0))
  dist_eq u v := by
    change ‖u - v‖ = ‖-u + v‖
    rw [show -u + v = -(u - v) by abel, norm_def, norm_def, toContinuousMap_neg, norm_neg,
      lipConst_neg]

/-- The optimal Lipschitz constant is bounded by the `W^{1,\infty}_T` norm. -/
theorem lipConst_le_norm (u : PeriodicLipschitz T E) : u.lipConst ≤ ‖u‖ := by
  rw [norm_def]; linarith [norm_nonneg u.toContinuousMap]

/-- The supremum norm is bounded by the `W^{1,\infty}_T` norm. -/
theorem norm_toContinuousMap_le_norm (u : PeriodicLipschitz T E) :
    ‖u.toContinuousMap‖ ≤ ‖u‖ := by rw [norm_def]; linarith [u.lipConst_nonneg]

/-- Pointwise evaluation is bounded by the `W^{1,\infty}_T` norm. -/
theorem norm_apply_le (u : PeriodicLipschitz T E) (t : Icc (0 : ℝ) T) : ‖u t‖ ≤ ‖u‖ :=
  (ContinuousMap.norm_coe_le_norm u.toContinuousMap t).trans u.norm_toContinuousMap_le_norm

/-- `PeriodicLipschitz T E` is a Banach space whenever `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (PeriodicLipschitz T E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchyC : CauchySeq (fun n ↦ (u n).toContinuousMap) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      exact norm_toContinuousMap_le_norm (x - y)).uniformContinuous.comp_cauchySeq hu
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hcauchyC
  have hpt : ∀ t : Icc (0 : ℝ) T, Tendsto (fun n ↦ u n t) atTop (𝓝 (f t)) := fun t ↦
    (continuous_eval_const t).continuousAt.tendsto.comp hf
  have hfend : ∀ hT : 0 ≤ T, f ⟨0, le_rfl, hT⟩ = f ⟨T, hT, le_rfl⟩ := fun hT ↦
    tendsto_nhds_unique (hpt ⟨0, le_rfl, hT⟩)
      ((hpt ⟨T, hT, le_rfl⟩).congr fun n ↦ ((u n).endpoint_eq hT).symm)
  have hdiff : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ s t : Icc (0 : ℝ) T,
      ‖(u m s - f s) - (u m t - f t)‖ ≤ ε * |(s : ℝ) - t| := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun m hm s t ↦ le_of_tendsto
      ((((tendsto_const_nhds (x := u m s)).sub (hpt s)).sub
        ((tendsto_const_nhds (x := u m t)).sub (hpt t))).norm) ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    have hmn : (u m - u n).lipConst ≤ ε :=
      (lipConst_le_norm _).trans (by simpa only [dist_eq_norm] using (hN m hm n hn).le)
    exact (norm_sub_le_lipConst (u m - u n) s t).trans
      (mul_le_mul_of_nonneg_right hmn (abs_nonneg _))
  obtain ⟨N₀, hN₀⟩ := hdiff 1 zero_lt_one
  let w : PeriodicLipschitz T E := ⟨f, hfend,
    ⟨⟨(u N₀).lipConst + 1, by linarith [(u N₀).lipConst_nonneg]⟩,
      LipschitzWith.of_dist_le_mul fun s t ↦ by
        rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq]
        change ‖f s - f t‖ ≤ ((u N₀).lipConst + 1) * |(s : ℝ) - t|
        have htri : ‖f s - f t‖ ≤
            ‖u N₀ s - u N₀ t‖ + ‖(u N₀ s - f s) - (u N₀ t - f t)‖ := by
          rw [show f s - f t =
            (u N₀ s - u N₀ t) - ((u N₀ s - f s) - (u N₀ t - f t)) by abel]
          exact norm_sub_le _ _
        have h2 : ‖(u N₀ s - f s) - (u N₀ t - f t)‖ ≤ |(s : ℝ) - t| := by
          simpa [one_mul] using hN₀ N₀ le_rfl s t
        linarith [norm_sub_le_lipConst (u N₀) s t]⟩⟩
  refine ⟨w, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hf (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hdiff (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hC : ‖(u n - w).toContinuousMap‖ < ε / 2 := by
    simpa [dist_eq_norm, w] using hN₁ n (le_of_max_le_left hn)
  have hL : (u n - w).lipConst ≤ ε / 2 :=
    (lipConst_le_iff (half_pos hε).le).2 fun s t ↦ hN₂ n (le_of_max_le_right hn) s t
  rw [dist_eq_norm, norm_def]; linarith

section NormedSpace

variable [NormedSpace ℝ E]

/-- Real scalar multiplication on `PeriodicLipschitz T E`. -/
instance instSMul : SMul ℝ (PeriodicLipschitz T E) where
  smul c u := ⟨c • u.toContinuousMap, fun hT ↦ by simp [u.endpoint_eq' hT],
    ⟨⟨|c| * u.lipConst, mul_nonneg (abs_nonneg c) u.lipConst_nonneg⟩,
      LipschitzWith.of_dist_le_mul fun s t ↦ by
        rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq]
        change ‖c • u s - c • u t‖ ≤ (|c| * u.lipConst) * |(s : ℝ) - t|
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left (norm_sub_le_lipConst u s t) (abs_nonneg c)⟩⟩

@[simp] theorem toContinuousMap_smul (c : ℝ) (u : PeriodicLipschitz T E) :
    (c • u).toContinuousMap = c • u.toContinuousMap := rfl
@[simp] theorem smul_apply (c : ℝ) (u : PeriodicLipschitz T E) (t : Icc (0 : ℝ) T) :
    (c • u) t = c • u t := rfl

/-- Real module structure on `PeriodicLipschitz T E`. -/
instance instModule : Module ℝ (PeriodicLipschitz T E) :=
  toContinuousMap_injective.module ℝ ⟨⟨toContinuousMap, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-- Real normed vector space structure on `PeriodicLipschitz T E`. -/
instance instNormedSpace : NormedSpace ℝ (PeriodicLipschitz T E) where
  norm_smul_le c u := by
    have hlip : (c • u).lipConst ≤ |c| * u.lipConst :=
      (lipConst_le_iff (mul_nonneg (abs_nonneg c) u.lipConst_nonneg)).2 fun s t ↦ by
        rw [smul_apply, smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left (norm_sub_le_lipConst u s t) (abs_nonneg c)
    rw [norm_def, norm_def, Real.norm_eq_abs, toContinuousMap_smul, norm_smul, Real.norm_eq_abs]
    linarith

@[simp] theorem lipConst_smul (c : ℝ) (u : PeriodicLipschitz T E) :
    (c • u).lipConst = |c| * u.lipConst := by
  have hle : ∀ (a : ℝ) (v : PeriodicLipschitz T E), (a • v).lipConst ≤ |a| * v.lipConst :=
    fun a v ↦ (lipConst_le_iff (mul_nonneg (abs_nonneg a) v.lipConst_nonneg)).2 fun s t ↦ by
      rw [smul_apply, smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_sub_le_lipConst v s t) (abs_nonneg a)
  by_cases hc : c = 0
  · subst hc; simp
  · refine le_antisymm (hle c u) ?_
    have hinv := hle c⁻¹ (c • u); rw [inv_smul_smul₀ hc, abs_inv] at hinv
    exact (le_inv_mul_iff₀ (abs_pos.2 hc)).1 hinv

end NormedSpace

end LipConst

/-! ### Clamped extension, weak derivative, FTC, `L^∞` derivative norm, and IBP -/

section Extend

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E]

/-- Clamped extension of `u` from `[0, T]` to `ℝ` (constant outside `[0, T]`, `0` if `T < 0`). -/
def extend (u : PeriodicLipschitz T E) (t : ℝ) : E :=
  if hT : 0 ≤ T then u ⟨max 0 (min T t), le_max_left _ _, max_le hT (min_le_left _ _)⟩ else 0

/-- Definitional unfolding of `extend`. -/
theorem extend_def (u : PeriodicLipschitz T E) (t : ℝ) : u.extend t =
    if hT : 0 ≤ T then u ⟨max 0 (min T t), le_max_left _ _, max_le hT (min_le_left _ _)⟩ else 0 :=
  rfl

/-- On `[0, T]`, `u.extend` agrees with `u`. -/
theorem extend_eq_apply (u : PeriodicLipschitz T E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    u.extend t = u ⟨t, ht⟩ := by
  rw [extend_def, dite_eq_left (ht.1.trans ht.2)]
  congr 1; apply Subtype.ext; change max 0 (min T t) = t
  rw [min_eq_right ht.2, max_eq_right ht.1]

/-- The clamped extension satisfies `u.extend 0 = u.extend T` for all `T : ℝ`. -/
theorem extend_zero_eq_extend_period (u : PeriodicLipschitz T E) : u.extend 0 = u.extend T := by
  by_cases hT : 0 ≤ T
  · rw [extend_eq_apply u ⟨le_rfl, hT⟩, extend_eq_apply u ⟨hT, le_rfl⟩, u.endpoint_eq hT]
  · simp [extend_def, hT]

/-- The clamped extension is globally Lipschitz on `ℝ` with constant `u.lipConst`. -/
theorem lipschitzWith_extend (u : PeriodicLipschitz T E) :
    LipschitzWith ⟨u.lipConst, u.lipConst_nonneg⟩ u.extend := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  change dist (u.extend s) (u.extend t) ≤ u.lipConst * dist s t
  by_cases hT : 0 ≤ T
  · rw [extend_def, extend_def, dite_eq_left hT, dite_eq_left hT, dist_eq_norm, Real.dist_eq]
    have hmin : LipschitzWith 1 (fun x : ℝ ↦ min T x) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [min_comm] using (LipschitzWith.id.min_const T).dist_le_mul x y
    have hmax : LipschitzWith 1 (fun x : ℝ ↦ max 0 (min T x)) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [max_comm] using (hmin.max_const (0 : ℝ)).dist_le_mul x y
    have hclamp : |max 0 (min T s) - max 0 (min T t)| ≤ |s - t| := by
      simpa [Real.dist_eq] using hmax.dist_le_mul s t
    exact (norm_sub_le_lipConst u _ _).trans (mul_le_mul_of_nonneg_left hclamp u.lipConst_nonneg)
  · rw [extend_def, extend_def, dite_eq_right hT, dite_eq_right hT, dist_self]
    exact mul_nonneg u.lipConst_nonneg dist_nonneg

/-- The clamped extension is continuous on `ℝ`. -/
theorem continuous_extend (u : PeriodicLipschitz T E) : Continuous u.extend :=
  u.lipschitzWith_extend.continuous

@[simp] theorem extend_zero : (0 : PeriodicLipschitz T E).extend = 0 := by
  ext t; by_cases hT : 0 ≤ T <;> simp [extend_def, hT]
@[simp] theorem extend_add (u v : PeriodicLipschitz T E) (t : ℝ) :
    (u + v).extend t = u.extend t + v.extend t := by by_cases hT : 0 ≤ T <;> simp [extend_def, hT]
@[simp] theorem extend_sub (u v : PeriodicLipschitz T E) (t : ℝ) :
    (u - v).extend t = u.extend t - v.extend t := by by_cases hT : 0 ≤ T <;> simp [extend_def, hT]
@[simp] theorem extend_neg (u : PeriodicLipschitz T E) (t : ℝ) :
    (-u).extend t = -u.extend t := by by_cases hT : 0 ≤ T <;> simp [extend_def, hT]
@[simp] theorem extend_smul [NormedSpace ℝ E] (c : ℝ) (u : PeriodicLipschitz T E) (t : ℝ) :
    (c • u).extend t = c • u.extend t := by by_cases hT : 0 ≤ T <;> simp [extend_def, hT]

/-- Pointwise bound `‖deriv u.extend t‖ ≤ u.lipConst` at every `t : ℝ`. -/
theorem norm_deriv_extend_le [NormedSpace ℝ E] (u : PeriodicLipschitz T E) (t : ℝ) :
    ‖deriv u.extend t‖ ≤ u.lipConst := norm_deriv_le_of_lipschitz u.lipschitzWith_extend

/-- Almost-everywhere bound `‖deriv u.extend t‖ ≤ u.lipConst` on `(0, T)`. -/
theorem norm_deriv_extend_ae_le [NormedSpace ℝ E] (u : PeriodicLipschitz T E) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ‖deriv u.extend t‖ ≤ u.lipConst :=
  Eventually.of_forall u.norm_deriv_extend_le

end Extend

section FiniteDimDeriv

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- By Rademacher's theorem, `u.extend` is differentiable almost everywhere on `ℝ`. -/
theorem ae_differentiableAt_extend (u : PeriodicLipschitz T E) :
    ∀ᵐ t ∂volume, DifferentiableAt ℝ u.extend t := by
  have hloc : LocallyLipschitzOn (univ : Set ℝ) u.extend :=
    u.lipschitzWith_extend.locallyLipschitz.locallyLipschitzOn
  filter_upwards [hloc.ae_differentiableAt_of_mem isOpen_univ] with t ht using ht (mem_univ t)

/-- Almost everywhere on `(0, T)`, `u.extend` has classical derivative `deriv u.extend t`. -/
theorem ae_hasDerivAt_extend (u : PeriodicLipschitz T E) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), HasDerivAt u.extend (deriv u.extend t) t := by
  filter_upwards [ae_restrict_of_ae u.ae_differentiableAt_extend] with t ht using ht.hasDerivAt

/-- `deriv u.extend` is the weak derivative of `u.extend` on `(0, T)`. -/
theorem hasWeakLineDerivOn_extend (u : PeriodicLipschitz T E) :
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ u.extend (deriv u.extend) 1 := by
  have hloc : LocallyLipschitzOn (Ioo (0 : ℝ) T) u.extend :=
    u.lipschitzWith_extend.locallyLipschitz.locallyLipschitzOn
  exact (hloc.hasWeakFDerivOn_fderiv (μ := volume)
    (Ω := ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩)).hasWeakLineDerivOn (1 : ℝ)

/-- `deriv u.extend` is integrable on `(0, T)`. -/
theorem integrableOn_deriv_extend (u : PeriodicLipschitz T E) :
    IntegrableOn (deriv u.extend) (Ioo 0 T) volume :=
  IntegrableOn.of_bound (measure_Ioo_lt_top (a := (0 : ℝ)) (b := T))
    u.hasWeakLineDerivOn_extend.locallyIntegrableOn_deriv.aestronglyMeasurable
    u.lipConst u.norm_deriv_extend_ae_le

/-- `deriv u.extend` is interval integrable on `[0, T]`. -/
theorem intervalIntegrable_deriv_extend (u : PeriodicLipschitz T E) :
    IntervalIntegrable (deriv u.extend) volume 0 T := by
  by_cases hT : 0 ≤ T
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).2 u.integrableOn_deriv_extend
  · have h0 : u.extend = fun _ ↦ (0 : E) := by ext t; simp [extend_def, hT]
    rw [h0, deriv_const' (0 : E)]; exact intervalIntegrable_const

/-- Fundamental theorem of calculus for `u.extend` on `[0, T]`. -/
theorem integral_deriv_extend_eq_sub (u : PeriodicLipschitz T E) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) :
    ∫ r in s..t, deriv u.extend r = u.extend t - u.extend s :=
  u.hasWeakLineDerivOn_extend.integral_eq_sub u.integrableOn_deriv_extend
    u.continuous_extend.continuousOn EventuallyEq.rfl hs ht

/-- The integral of `deriv u.extend` over a full period `[0, T]` vanishes. -/
theorem integral_deriv_extend_eq_zero (u : PeriodicLipschitz T E) :
    ∫ r in (0 : ℝ)..T, deriv u.extend r = 0 := by
  by_cases hT : 0 ≤ T
  · rw [u.integral_deriv_extend_eq_sub ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩,
      u.extend_zero_eq_extend_period, sub_self]
  · have h0 : u.extend = fun _ ↦ (0 : E) := by ext t; simp [extend_def, hT]
    simp [h0]

/-- For `0 < T` and finite-dimensional `E`, the essential supremum norm of `deriv u.extend` on
`(0, T)` equals `u.lipConst` exactly. -/
theorem eLpNorm_deriv_extend_eq_lipConst (u : PeriodicLipschitz T E) (hT : 0 < T) :
    eLpNorm (deriv u.extend) ∞ (volume.restrict (Ioo 0 T)) = ENNReal.ofReal u.lipConst := by
  have hsm : AEStronglyMeasurable (deriv u.extend) (volume.restrict (Ioo 0 T)) :=
    u.hasWeakLineDerivOn_extend.locallyIntegrableOn_deriv.aestronglyMeasurable
  have hle : eLpNorm (deriv u.extend) ∞ (volume.restrict (Ioo 0 T)) ≤ ENNReal.ofReal u.lipConst :=
    (eLpNorm_exponent_top hsm).trans_le (eLpNormEssSup_le_of_ae_bound u.norm_deriv_extend_ae_le)
  refine le_antisymm hle ?_
  set M := (eLpNorm (deriv u.extend) ∞ (volume.restrict (Ioo 0 T))).toReal
  have hfin : eLpNorm (deriv u.extend) ∞ (volume.restrict (Ioo 0 T)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hae : ∀ᵐ r ∂(volume.restrict (Ioo 0 T)), ‖deriv u.extend r‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := deriv u.extend)
      (μ := volume.restrict (Ioo 0 T))] with r hr
    rw [← eLpNorm_exponent_top hsm] at hr; exact ENNReal.toReal_mono hfin hr
  have hMle : u.lipConst ≤ M := (lipConst_le_iff ENNReal.toReal_nonneg).2 fun s t ↦ by
    have haux : ∀ a b : Icc (0 : ℝ) T, (a : ℝ) ≤ b → ‖u b - u a‖ ≤ M * ((b : ℝ) - a) :=
      fun a b hab ↦ by
        rw [← u.extend_eq_apply b.2, ← u.extend_eq_apply a.2,
          ← u.integral_deriv_extend_eq_sub a.2 b.2]
        have hae_ab : ∀ᵐ r ∂(volume.restrict (Icc (a : ℝ) b)), ‖deriv u.extend r‖ ≤ M := by
          rw [← restrict_Ioo_eq_restrict_Icc]
          exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo a.2.1 b.2.2) hae
        have hsub : [[(a : ℝ), b]] ⊆ [[(0 : ℝ), T]] :=
          uIcc_subset_uIcc (by rw [uIcc_of_le hT.le]; exact a.2)
            (by rw [uIcc_of_le hT.le]; exact b.2)
        calc ‖∫ r in (a : ℝ)..b, deriv u.extend r‖
            ≤ ∫ r in (a : ℝ)..b, ‖deriv u.extend r‖ := norm_integral_le_integral_norm hab
          _ ≤ ∫ _ in (a : ℝ)..b, M := integral_mono_ae_restrict hab
              (u.intervalIntegrable_deriv_extend.mono_set hsub).norm
              intervalIntegrable_const hae_ab
          _ = M * ((b : ℝ) - a) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rcases le_total (s : ℝ) t with hst | hts
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]; exact haux s t hst
    · rw [abs_of_nonneg (sub_nonneg.2 hts)]; exact haux t s hts
  rw [← ENNReal.ofReal_toReal hfin]; exact ENNReal.ofReal_le_ofReal hMle

end FiniteDimDeriv

section IntegrationByParts

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Integration by parts on `[0, T]` for `u.extend` against an absolutely continuous curve `g`
with almost-everywhere derivative `g'`. -/
theorem integral_inner_deriv_extend_eq_sub (u : PeriodicLipschitz T E) {g g' : ℝ → E}
    (hg : AbsolutelyContinuousOnInterval g 0 T)
    (hgg' : ∀ᵐ t, t ∈ uIoc 0 T → HasDerivAt g (g' t) t) :
    ∫ t in (0 : ℝ)..T, ⟪deriv u.extend t, g t⟫_ℝ =
      ⟪u.extend T, g T⟫_ℝ - ⟪u.extend 0, g 0⟫_ℝ -
        ∫ t in (0 : ℝ)..T, ⟪u.extend t, g' t⟫_ℝ := by
  have hprod : AbsolutelyContinuousOnInterval (fun t ↦ ⟪u.extend t, g t⟫_ℝ) 0 T :=
    (AbsolutelyContinuousOnInterval.prodMk
      u.lipschitzWith_extend.lipschitzOnWith.absolutelyContinuousOnInterval hg).comp_of_contDiffAt
      (φ := fun p : E × E ↦ ⟪p.1, p.2⟫_ℝ) fun _ _ ↦ (contDiff_inner (𝕜 := ℝ)).contDiffAt
  have hder : ∀ᵐ t, t ∈ uIoc 0 T →
      HasDerivAt (fun t ↦ ⟪u.extend t, g t⟫_ℝ)
        (⟪deriv u.extend t, g t⟫_ℝ + ⟪u.extend t, g' t⟫_ℝ) t := by
    filter_upwards [u.ae_differentiableAt_extend, hgg'] with t htu htg hmem
    exact (htu.hasDerivAt.inner ℝ (htg hmem)).congr_deriv (add_comm _ _)
  have hftc := hprod.integral_eq_sub_of_ae_hasDerivAt hder
  have hint1 : IntervalIntegrable (fun t ↦ ⟪deriv u.extend t, g t⟫_ℝ) volume 0 T := by
    by_cases hT : 0 ≤ T
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT]
      have hgIcc : ContinuousOn g (Icc 0 T) := by rw [← uIcc_of_le hT]; exact hg.continuousOn
      obtain ⟨M, hM⟩ :=
        (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hgIcc
      refine ((u.integrableOn_deriv_extend.norm).const_mul M).mono'
        ((continuous_inner (𝕜 := ℝ) (E := E)).comp_aestronglyMeasurable
          (u.integrableOn_deriv_extend.aestronglyMeasurable.prodMk
            ((hgIcc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (norm_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (hM t (Ioo_subset_Icc_self ht)) (norm_nonneg _)).trans_eq
          (mul_comm _ _))
    · have h0 : u.extend = fun _ ↦ (0 : E) := by ext t; simp [extend_def, hT]
      simp [h0]
  have hint2 : IntervalIntegrable (fun t ↦ ⟪u.extend t, g' t⟫_ℝ) volume 0 T := by
    have hgi := hg.intervalIntegrable_of_ae_hasDerivAt hgg'
    by_cases hT : 0 ≤ T
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT] at hgi ⊢
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
        u.continuous_extend.continuousOn
      refine ((hgi.norm).const_mul M).mono'
        ((continuous_inner (𝕜 := ℝ) (E := E)).comp_aestronglyMeasurable
          (u.continuous_extend.aestronglyMeasurable.prodMk hgi.aestronglyMeasurable)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hM t (Ioo_subset_Icc_self ht)) (norm_nonneg _))
    · have h0 : u.extend = fun _ ↦ (0 : E) := by ext t; simp [extend_def, hT]
      simp [h0]
  rw [intervalIntegral.integral_add hint1 hint2] at hftc; linarith

/-- Integration by parts on `[0, T]` for `u.extend` against a `C¹` curve `g : ℝ → E`. -/
theorem integral_inner_deriv_extend_eq_sub_of_contDiff (u : PeriodicLipschitz T E) {g : ℝ → E}
    (hg : ContDiff ℝ 1 g) :
    ∫ t in (0 : ℝ)..T, ⟪deriv u.extend t, g t⟫_ℝ =
      ⟪u.extend T, g T⟫_ℝ - ⟪u.extend 0, g 0⟫_ℝ -
        ∫ t in (0 : ℝ)..T, ⟪u.extend t, deriv g t⟫_ℝ := by
  obtain ⟨C, hC⟩ :=
    hg.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_uIcc 0 T) isCompact_uIcc
  exact u.integral_inner_deriv_extend_eq_sub hC.absolutelyContinuousOnInterval
    (Eventually.of_forall fun t _ ↦ (hg.differentiable one_ne_zero t).hasDerivAt)

end IntegrationByParts

/-! ### Canonical continuous linear operators and direct sum decomposition -/

section Operators

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical bounded linear embedding `W^{1,\infty}_T([0, T]; E) ↪ C_T([0, T]; E)`. -/
def toPeriodicContinuousL : PeriodicLipschitz T E →L[ℝ] PeriodicContinuous T E :=
  LinearMap.mkContinuous
    { toFun := toPeriodicContinuous, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun u ↦ by rw [one_mul]; exact u.norm_toContinuousMap_le_norm)

@[simp] theorem toPeriodicContinuousL_apply (u : PeriodicLipschitz T E) :
    toPeriodicContinuousL u = u.toPeriodicContinuous := rfl

/-- Injectivity of the canonical embedding into `PeriodicContinuous T E`. -/
theorem toPeriodicContinuousL_injective :
    Function.Injective (toPeriodicContinuousL (T := T) (E := E)) :=
  fun _ _ h ↦ ext fun t ↦ DFunLike.congr_fun h t

/-- Contraction bound `‖toPeriodicContinuousL u‖ ≤ ‖u‖`. -/
theorem norm_toPeriodicContinuousL_le (u : PeriodicLipschitz T E) :
    ‖toPeriodicContinuousL u‖ ≤ ‖u‖ := u.norm_toContinuousMap_le_norm

/-- Decomposition of the `W^{1,\infty}_T` norm as `‖toPeriodicContinuousL u‖ + u.lipConst`. -/
theorem norm_eq_add_lipConst (u : PeriodicLipschitz T E) :
    ‖u‖ = ‖toPeriodicContinuousL u‖ + u.lipConst := rfl

/-- The continuous linear inclusion of constant curves into `PeriodicLipschitz T E`. -/
def constL : E →L[ℝ] PeriodicLipschitz T E :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ⟨ContinuousMap.const _ ξ, fun _ ↦ rfl, ⟨0, LipschitzWith.const ξ⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun ξ ↦ by
      rw [one_mul]
      change ‖ContinuousMap.const (Icc (0 : ℝ) T) ξ‖ +
          (⟨ContinuousMap.const _ ξ, fun _ ↦ rfl,
            ⟨0, LipschitzWith.const ξ⟩⟩ : PeriodicLipschitz T E).lipConst ≤ ‖ξ‖
      have hlip : (⟨ContinuousMap.const _ ξ, fun _ ↦ rfl,
          ⟨0, LipschitzWith.const ξ⟩⟩ : PeriodicLipschitz T E).lipConst = 0 :=
        le_antisymm ((lipConst_le_iff le_rfl).2 fun _ _ ↦ by change ‖ξ - ξ‖ ≤ 0 * _; simp)
          (lipConst_nonneg _)
      have hC : ‖ContinuousMap.const (Icc (0 : ℝ) T) ξ‖ ≤ ‖ξ‖ :=
        (ContinuousMap.norm_le _ (norm_nonneg ξ)).2 fun _ ↦ le_rfl
      linarith)

@[simp] theorem constL_apply (ξ : E) (t : Icc (0 : ℝ) T) : (constL (T := T) ξ) t = ξ := rfl
@[simp] theorem lipConst_constL (ξ : E) : (constL (T := T) ξ).lipConst = 0 :=
  le_antisymm ((lipConst_le_iff le_rfl).2 fun _ _ ↦ by simp) (lipConst_nonneg _)

/-- The clamped extension of a constant curve equals that constant whenever `0 ≤ T`. -/
theorem extend_constL (hT : 0 ≤ T) (ξ : E) (t : ℝ) : (constL (T := T) ξ).extend t = ξ := by
  simp [extend_def, hT]

/-- The norm of a constant curve in `PeriodicLipschitz T E` is at most `‖ξ‖`. -/
theorem norm_constL_le (ξ : E) : ‖constL (T := T) ξ‖ ≤ ‖ξ‖ := by
  rw [norm_def, lipConst_constL, add_zero]
  exact (ContinuousMap.norm_le _ (norm_nonneg ξ)).2 fun _ ↦ le_rfl

/-- For `0 ≤ T`, the constant-curve inclusion into `PeriodicLipschitz T E` is isometric. -/
theorem norm_constL (hT : 0 ≤ T) (ξ : E) : ‖constL (T := T) ξ‖ = ‖ξ‖ :=
  le_antisymm (norm_constL_le ξ)
    (by simpa [constL_apply] using norm_apply_le (constL (T := T) ξ) ⟨0, le_rfl, hT⟩)

section MeanOsc

/-- The norm of the average `(1 / T) • ∫₀ᵀ u.extend(t) dt` is at most
`‖toPeriodicContinuousL u‖`. -/
theorem norm_avg_extend_le_toPeriodicContinuousL (hT : 0 < T) (u : PeriodicLipschitz T E) :
    ‖(1 / T) • ∫ t in (0 : ℝ)..T, u.extend t‖ ≤ ‖toPeriodicContinuousL u‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hT)]
  have hint : ‖∫ t in (0 : ℝ)..T, u.extend t‖ ≤ ‖toPeriodicContinuousL u‖ * |T - 0| :=
    norm_integral_le_of_norm_le_const fun t ht ↦ by
      have ht' : t ∈ Icc (0 : ℝ) T := Ioc_subset_Icc_self (uIoc_of_le hT.le ▸ ht)
      rw [u.extend_eq_apply ht']; exact (toPeriodicContinuousL u).norm_apply_le ⟨t, ht'⟩
  rw [sub_zero, abs_of_pos hT] at hint
  calc (1 / T) * ‖∫ t in (0 : ℝ)..T, u.extend t‖
      ≤ (1 / T) * (‖toPeriodicContinuousL u‖ * T) :=
        mul_le_mul_of_nonneg_left hint (one_div_pos.2 hT).le
    _ = ‖toPeriodicContinuousL u‖ := by field_simp

/-- The continuous linear mean-value functional `u ↦ (1 / T) • ∫₀ᵀ u(t) dt` for `0 < T`. -/
def meanL (hT : 0 < T) : PeriodicLipschitz T E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (1 / T) • ∫ t in (0 : ℝ)..T, u.extend t
      map_add' := fun u v ↦ by
        simp only [extend_add]
        rw [intervalIntegral.integral_add (u.continuous_extend.intervalIntegrable 0 T)
          (v.continuous_extend.intervalIntegrable 0 T), smul_add]
      map_smul' := fun c u ↦ by
        simp only [extend_smul, RingHom.id_apply]; rw [intervalIntegral.integral_smul, smul_comm] }
    1 (fun u ↦ by
      rw [one_mul]
      exact (norm_avg_extend_le_toPeriodicContinuousL hT u).trans u.norm_toPeriodicContinuousL_le)

/-- Definitional formula for `meanL`. -/
theorem meanL_def (hT : 0 < T) (u : PeriodicLipschitz T E) :
    meanL hT u = (1 / T) • ∫ t in (0 : ℝ)..T, u.extend t := rfl

/-- The norm of the mean is at most the supremum norm `‖toPeriodicContinuousL u‖`. -/
theorem norm_meanL_le_toPeriodicContinuousL (hT : 0 < T) (u : PeriodicLipschitz T E) :
    ‖meanL hT u‖ ≤ ‖toPeriodicContinuousL u‖ := norm_avg_extend_le_toPeriodicContinuousL hT u

/-- The norm of the mean is at most `‖u‖`. -/
theorem norm_meanL_le (hT : 0 < T) (u : PeriodicLipschitz T E) : ‖meanL hT u‖ ≤ ‖u‖ :=
  (norm_meanL_le_toPeriodicContinuousL hT u).trans u.norm_toPeriodicContinuousL_le

@[simp] theorem meanL_constL [CompleteSpace E] (hT : 0 < T) (ξ : E) :
    meanL hT (constL (T := T) ξ) = ξ := by
  rw [meanL_def, integral_congr fun t _ ↦ extend_constL hT.le ξ t,
    intervalIntegral.integral_const, sub_zero, smul_smul, one_div_mul_cancel hT.ne', one_smul]

/-- The continuous linear projection onto the constant-curve subspace. -/
def constProjL (hT : 0 < T) : PeriodicLipschitz T E →L[ℝ] PeriodicLipschitz T E :=
  constL.comp (meanL hT)

theorem constProjL_def (hT : 0 < T) :
    constProjL (T := T) (E := E) hT = constL.comp (meanL hT) := rfl
@[simp] theorem constProjL_apply (hT : 0 < T) (u : PeriodicLipschitz T E) :
    constProjL hT u = constL (meanL hT u) := rfl
/-- `constProjL` is idempotent when `E` is complete. -/
theorem constProjL_idem [CompleteSpace E] (hT : 0 < T) (u : PeriodicLipschitz T E) :
    constProjL hT (constProjL hT u) = constProjL hT u := by simp

/-- The zero-mean oscillation projection `u ↦ u - constL (meanL hT u)`. -/
def oscL (hT : 0 < T) : PeriodicLipschitz T E →L[ℝ] PeriodicLipschitz T E :=
  ContinuousLinearMap.id ℝ (PeriodicLipschitz T E) - constProjL hT

theorem oscL_def (hT : 0 < T) : oscL (T := T) (E := E) hT =
    ContinuousLinearMap.id ℝ (PeriodicLipschitz T E) - constProjL hT := rfl
theorem oscL_apply (hT : 0 < T) (u : PeriodicLipschitz T E) :
    oscL hT u = u - constL (meanL hT u) := rfl
@[simp] theorem oscL_eval (hT : 0 < T) (u : PeriodicLipschitz T E) (t : Icc (0 : ℝ) T) :
    (oscL hT u) t = u t - meanL hT u := rfl
@[simp] theorem meanL_oscL [CompleteSpace E] (hT : 0 < T) (u : PeriodicLipschitz T E) :
    meanL hT (oscL hT u) = 0 := by
  rw [oscL_apply, map_sub, meanL_constL, sub_self]
@[simp] theorem lipConst_oscL (hT : 0 < T) (u : PeriodicLipschitz T E) :
    (oscL hT u).lipConst = u.lipConst := by
  refine le_antisymm
    (by rw [oscL_apply]; exact (lipConst_sub_le u (constL (meanL hT u))).trans (by simp)) ?_
  have hadd : u = oscL hT u + constL (meanL hT u) := by rw [oscL_apply, sub_add_cancel]
  conv_lhs => rw [hadd]
  exact (lipConst_add_le (oscL hT u) (constL (meanL hT u))).trans (by simp)

/-- Subtracting the mean does not change the classical derivative of `u.extend`. -/
theorem deriv_extend_oscL (hT : 0 < T) (u : PeriodicLipschitz T E) (t : ℝ) :
    deriv (oscL hT u).extend t = deriv u.extend t := by
  have heq : (oscL hT u).extend = fun s ↦ u.extend s - meanL hT u := by
    ext s; rw [oscL_apply, extend_sub, extend_constL hT.le]
  rw [heq, deriv_sub_const]

/-- Almost-everywhere equality `deriv (oscL hT u).extend =ᵐ deriv u.extend` on `(0, T)`. -/
theorem deriv_extend_oscL_ae (hT : 0 < T) (u : PeriodicLipschitz T E) :
    deriv (oscL hT u).extend =ᵐ[volume.restrict (Ioo 0 T)] deriv u.extend :=
  EventuallyEq.of_eq (funext (deriv_extend_oscL hT u))

/-- Mean-oscillation decomposition `constL (meanL hT u) + oscL hT u = u`. -/
theorem constL_meanL_add_oscL (hT : 0 < T) (u : PeriodicLipschitz T E) :
    constL (meanL hT u) + oscL hT u = u := by rw [oscL_apply, add_sub_cancel]

/-- Projection decomposition `constProjL hT u + oscL hT u = u`. -/
theorem constProjL_add_oscL (hT : 0 < T) (u : PeriodicLipschitz T E) :
    constProjL hT u + oscL hT u = u := constL_meanL_add_oscL hT u

/-- The closed subspace `\widetilde{W}^{1,\infty}_T([0, T]; E)` of zero-mean periodic Lipschitz
curves. -/
def zeroMeanSubmodule (hT : 0 < T) : Submodule ℝ (PeriodicLipschitz T E) :=
  LinearMap.ker (meanL (T := T) (E := E) hT).toLinearMap

@[simp] theorem mem_zeroMeanSubmodule_iff (hT : 0 < T) {u : PeriodicLipschitz T E} :
    u ∈ zeroMeanSubmodule hT ↔ meanL hT u = 0 := Iff.rfl

/-- The kernel of `constProjL hT` is `zeroMeanSubmodule hT`. -/
theorem ker_constProjL_eq_zeroMeanSubmodule (hT : 0 < T) :
    LinearMap.ker (constProjL (T := T) (E := E) hT).toLinearMap = zeroMeanSubmodule hT := by
  ext u
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, constProjL_apply,
    mem_zeroMeanSubmodule_iff]
  exact ⟨fun h ↦ by simpa using congrArg (fun f : PeriodicLipschitz T E ↦ f ⟨0, le_rfl, hT.le⟩) h,
    fun h ↦ by simp [h]⟩

/-- The range of `constProjL hT` equals the range of `constL`. -/
theorem range_constProjL_eq_range_constL [CompleteSpace E] (hT : 0 < T) :
    range (constProjL (T := T) (E := E) hT) = range (constL (T := T) (E := E)) := by
  ext u; simp only [mem_range]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨meanL hT v, hv⟩,
    fun ⟨ξ, hξ⟩ ↦ ⟨constL ξ, by simpa [constProjL_apply, meanL_constL hT] using hξ⟩⟩

/-- Direct sum decomposition `W^{1,\infty}_T = E ⊕ \widetilde{W}^{1,\infty}_T`. -/
theorem isCompl_range_constL_zeroMeanSubmodule [CompleteSpace E] (hT : 0 < T) :
    IsCompl (LinearMap.range (constL (T := T) (E := E)).toLinearMap) (zeroMeanSubmodule hT) := by
  rw [isCompl_iff]
  refine ⟨disjoint_iff_inf_le.2 fun u ⟨⟨ξ, hξ⟩, hu0⟩ ↦ ?_,
    codisjoint_iff_le_sup.2 fun u _ ↦ ?_⟩
  · have hξ' : constL (T := T) ξ = u := hξ
    have h0 : ξ = 0 := by rw [← meanL_constL hT ξ, hξ']; exact hu0
    subst h0; simpa [Submodule.mem_bot] using hξ'.symm
  · rw [← constL_meanL_add_oscL hT u]
    exact Submodule.add_mem_sup ⟨meanL hT u, rfl⟩ (meanL_oscL hT u)

end MeanOsc

end Operators

/-! ### Compact embedding and lower semicontinuity -/

section CompactEmbedding

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bounded subsets of `PeriodicLipschitz T E` have compact closure in `PeriodicContinuous T E`
whenever `E` is a proper normed space (in particular, whenever `E` is finite-dimensional). -/
theorem isCompact_closure_image_toPeriodicContinuousL [ProperSpace E]
    {S : Set (PeriodicLipschitz T E)} (hS : Bornology.IsBounded S) :
    IsCompact (closure (toPeriodicContinuousL '' S)) := by
  obtain ⟨M, hM⟩ := hS.subset_closedBall (0 : PeriodicLipschitz T E)
  set M' : ℝ := max M 0
  have hbound : ∀ u ∈ S, ‖u‖ ≤ M' := fun u hu ↦
    (mem_closedBall_zero_iff.1 (hM hu)).trans (le_max_left _ _)
  let f : S → C(Icc (0 : ℝ) T, E) := fun u ↦ u.1.toContinuousMap
  have hequi : Equicontinuous fun u : S ↦ ⇑(f u) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun r : ℝ ↦ M' * r)
      (by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul M') _ fun s t u ↦ ?_
    have hle := (norm_sub_le_lipConst u.1 s t).trans
      (mul_le_mul_of_nonneg_right ((lipConst_le_norm u.1).trans (hbound u.1 u.2)) (abs_nonneg _))
    simpa [f, dist_eq_norm, Subtype.dist_eq, Real.dist_eq] using hle
  have hpt : ∀ t : Icc (0 : ℝ) T, ∃ Q : Set E, IsCompact Q ∧ ∀ u : S, f u t ∈ Q := fun t ↦
    ⟨closedBall (0 : E) M', isCompact_closedBall 0 M', fun u ↦
      mem_closedBall_zero_iff.2 ((u.1.norm_apply_le t).trans (hbound u.1 u.2))⟩
  have hemb : IsClosedEmbedding
      (PeriodicContinuous.toContinuousMap : PeriodicContinuous T E → C(Icc (0 : ℝ) T, E)) :=
    ⟨PeriodicContinuous.isometry_toContinuousMap.isEmbedding,
      PeriodicContinuous.isClosed_range_toContinuousMap⟩
  have himg : PeriodicContinuous.toContinuousMap '' (toPeriodicContinuousL '' S) = range f := by
    ext g; simp [f]
  have hcl : PeriodicContinuous.toContinuousMap '' closure (toPeriodicContinuousL '' S) =
      closure (range f) := by rw [← hemb.closure_image_eq, himg]
  rw [hemb.isCompact_iff, hcl]
  exact ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi hpt

/-- If a bounded sequence in `PeriodicLipschitz T E` converges uniformly in `PeriodicContinuous T E`
to `y`, then `y` lifts to a unique `w : PeriodicLipschitz T E` with lower semicontinuous Lipschitz
constant and `W^{1,\infty}_T` norm. -/
theorem exists_periodicLipschitz_and_norm_le_liminf {u : ℕ → PeriodicLipschitz T E}
    (hbd : ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M) {y : PeriodicContinuous T E}
    (htend : Tendsto (fun n ↦ toPeriodicContinuousL (u n)) atTop (𝓝 y)) :
    ∃! w : PeriodicLipschitz T E, toPeriodicContinuousL w = y ∧
      w.lipConst ≤ liminf (fun n ↦ (u n).lipConst) atTop ∧
      ‖w‖ ≤ liminf (fun n ↦ ‖u n‖) atTop := by
  obtain ⟨M, hM⟩ := hbd
  set L : ℝ := liminf (fun n ↦ (u n).lipConst) atTop
  have hcobL : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ (u n).lipConst) :=
    isCoboundedUnder_ge_of_le atTop fun n ↦ (lipConst_le_norm (u n)).trans (hM n)
  have hbdL : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ (u n).lipConst) :=
    isBoundedUnder_of ⟨0, fun n ↦ (u n).lipConst_nonneg⟩
  have hL0 : 0 ≤ L := le_liminf_of_le hcobL (Eventually.of_forall fun n ↦ (u n).lipConst_nonneg)
  have hpt : ∀ t : Icc (0 : ℝ) T, Tendsto (fun n ↦ u n t) atTop (𝓝 (y t)) := fun t ↦
    ((continuous_eval_const t).comp
      PeriodicContinuous.isometry_toContinuousMap.continuous).continuousAt.tendsto.comp htend
  have hyLip : ∀ s t : Icc (0 : ℝ) T, ‖y s - y t‖ ≤ L * |(s : ℝ) - t| := fun s t ↦
    le_of_forall_pos_le_add fun ε hε ↦ by
      by_cases hst : (s : ℝ) = t
      · simp [Subtype.ext hst, hε.le]
      · have hpos : 0 < |(s : ℝ) - t| := abs_pos.2 (sub_ne_zero.2 hst)
        set δ : ℝ := ε / |(s : ℝ) - t|
        have hfreq := frequently_lt_of_liminf_lt hcobL (lt_add_of_pos_right L (div_pos hε hpos))
        have hle : ‖y s - y t‖ ≤ (L + δ) * |(s : ℝ) - t| :=
          le_of_tendsto_of_frequently (((hpt s).sub (hpt t)).norm) (hfreq.mono fun n hn ↦
            (norm_sub_le_lipConst (u n) s t).trans
              (mul_le_mul_of_nonneg_right hn.le (abs_nonneg _)))
        have hrhs : (L + δ) * |(s : ℝ) - t| = L * |(s : ℝ) - t| + ε := by dsimp [δ]; field_simp
        linarith
  let w : PeriodicLipschitz T E := ⟨y.toContinuousMap, y.endpoint_eq',
    ⟨⟨L, hL0⟩, LipschitzWith.of_dist_le_mul fun s t ↦ by
      rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq]; exact hyLip s t⟩⟩
  have hw_eq : toPeriodicContinuousL w = y := PeriodicContinuous.ext fun _ ↦ rfl
  have hw_lip : w.lipConst ≤ L := (lipConst_le_iff hL0).2 hyLip
  have hw_norm : ‖w‖ ≤ liminf (fun n ↦ ‖u n‖) atTop := by
    have hsum : ‖y‖ + L ≤ liminf (fun n ↦ ‖u n‖) atTop := le_of_forall_pos_le_add fun ε hε ↦ by
      have h1 := htend.norm.eventually (Ioi_mem_nhds (by linarith : ‖y‖ - ε / 2 < ‖y‖))
      have h2 := eventually_lt_of_lt_liminf (by linarith : L - ε / 2 < L) hbdL
      have h3 : ∀ᶠ n in atTop, ‖y‖ + L - ε ≤ ‖u n‖ := by
        filter_upwards [h1, h2] with n hn1 hn2; rw [norm_eq_add_lipConst]; linarith
      linarith [le_liminf_of_le (isCoboundedUnder_ge_of_le atTop hM) h3]
    rw [norm_eq_add_lipConst, hw_eq]; linarith
  exact ⟨w, ⟨hw_eq, hw_lip, hw_norm⟩,
    fun _ hw' ↦ toPeriodicContinuousL_injective (hw'.1.trans hw_eq.symm)⟩

/-- Every bounded sequence in `PeriodicLipschitz T E` (with `E` proper) has a subsequence
converging in `PeriodicContinuous T E` to a limit in `PeriodicLipschitz T E`. -/
theorem exists_subseq_tendsto_toPeriodicContinuousL [ProperSpace E]
    {u : ℕ → PeriodicLipschitz T E} (hbd : ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (w : PeriodicLipschitz T E), StrictMono φ ∧
      Tendsto (fun n ↦ toPeriodicContinuousL (u (φ n))) atTop (𝓝 (toPeriodicContinuousL w)) := by
  obtain ⟨M, hM⟩ := hbd
  have hK := isCompact_closure_image_toPeriodicContinuousL
    (isBounded_iff_forall_norm_le.2 ⟨M, forall_mem_range.2 hM⟩)
  obtain ⟨y, -, φ, hφ, hlim⟩ :=
    hK.tendsto_subseq fun n ↦ subset_closure ⟨u n, mem_range_self n, rfl⟩
  obtain ⟨w, ⟨hw, -, -⟩, -⟩ :=
    exists_periodicLipschitz_and_norm_le_liminf (u := u ∘ φ) ⟨M, fun n ↦ hM (φ n)⟩ hlim
  exact ⟨φ, w, hφ, hw ▸ hlim⟩

/-- Closed balls in `PeriodicLipschitz T E` have closed image in `PeriodicContinuous T E`. -/
theorem isClosed_image_closedBall_toPeriodicContinuousL (r : ℝ) :
    IsClosed (toPeriodicContinuousL '' closedBall (0 : PeriodicLipschitz T E) r) := by
  refine isSeqClosed_iff_isClosed.1 fun yseq y hyseq htend ↦ ?_
  choose u hu_mem hu_eq using hyseq
  obtain ⟨w, ⟨hw_eq, -, hw_norm⟩, -⟩ := exists_periodicLipschitz_and_norm_le_liminf
    ⟨r, fun n ↦ mem_closedBall_zero_iff.1 (hu_mem n)⟩ (htend.congr fun n ↦ (hu_eq n).symm)
  refine ⟨w, mem_closedBall_zero_iff.2 (hw_norm.trans ?_), hw_eq⟩
  exact liminf_le_of_le (isBoundedUnder_of ⟨0, fun n ↦ norm_nonneg (u n)⟩)
    fun _ hb ↦ let ⟨n, hn⟩ := hb.exists; hn.trans (mem_closedBall_zero_iff.1 (hu_mem n))

end CompactEmbedding

/-! ### Sharp periodic oscillation and `L²`-derivative estimates -/

section BasicInequalities

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E]

/-- Circular Lipschitz bound using periodicity `u(0) = u(T)`:
`‖u s - u t‖ ≤ u.lipConst * min |s - t| (T - |s - t|)`. -/
theorem norm_sub_le_lipConst_mul_min (u : PeriodicLipschitz T E) (hT : 0 < T)
    (s t : Icc (0 : ℝ) T) :
    ‖u s - u t‖ ≤ u.lipConst * min |(s : ℝ) - t| (T - |(s : ℝ) - t|) := by
  rw [mul_min_of_nonneg _ _ u.lipConst_nonneg]
  refine le_min (norm_sub_le_lipConst u s t) ?_
  have haux : ∀ a b : Icc (0 : ℝ) T, (a : ℝ) ≤ b →
      ‖u a - u b‖ ≤ u.lipConst * (T - ((b : ℝ) - a)) := fun a b _ ↦ by
    let z0 : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
    let zT : Icc (0 : ℝ) T := ⟨T, hT.le, le_rfl⟩
    have hsplit : u a - u b = (u a - u z0) + (u zT - u b) := by rw [← u.endpoint_eq hT.le]; abel
    have h1 : ‖u a - u z0‖ ≤ u.lipConst * (a : ℝ) := by
      simpa [z0, abs_of_nonneg a.2.1] using norm_sub_le_lipConst u a z0
    have h2 : ‖u zT - u b‖ ≤ u.lipConst * (T - (b : ℝ)) := by
      simpa [zT, abs_of_nonneg (sub_nonneg.2 b.2.2)] using norm_sub_le_lipConst u zT b
    linarith [hsplit ▸ norm_add_le (u a - u z0) (u zT - u b)]
  rcases le_total (s : ℝ) t with hst | hts
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]; exact haux s t hst
  · rw [norm_sub_rev, abs_of_nonneg (sub_nonneg.2 hts)]; exact haux t s hts

private lemma integral_linear_sub (c a b : ℝ) :
    ∫ s in a..b, (c - s) = (c * b - b ^ 2 / 2) - (c * a - a ^ 2 / 2) :=
  integral_eq_sub_of_hasDerivAt (f := fun s ↦ c * s - s ^ 2 / 2) (fun s _ ↦
    (((hasDerivAt_id s).const_mul c).sub ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv (by ring))
    ((continuous_const.sub continuous_id).intervalIntegrable _ _)

private lemma integral_min_abs_sub_eq_of_le_half (hT : 0 < T) {t : ℝ} (ht0 : 0 ≤ t)
    (hthalf : t ≤ T / 2) :
    ∫ s in (0 : ℝ)..T, min |t - s| (T - |t - s|) = T ^ 2 / 4 := by
  set f : ℝ → ℝ := fun s ↦ min |t - s| (T - |t - s|)
  have hf_cont : Continuous f := by fun_prop
  have h1 : ∫ s in (0 : ℝ)..t, f s = t ^ 2 / 2 := by
    have hc : EqOn f (fun s ↦ t - s) (uIcc 0 t) := fun s hs ↦ by
      rw [uIcc_of_le ht0] at hs
      simp only [f, abs_of_nonneg (sub_nonneg.2 hs.2),
        min_eq_left (by linarith [hs.1] : t - s ≤ T - (t - s))]
    rw [integral_congr hc, integral_linear_sub]; ring
  have h2 : ∫ s in t..(t + T / 2), f s = T ^ 2 / 8 := by
    have hc : EqOn f (fun s ↦ -(t - s)) (uIcc t (t + T / 2)) := fun s hs ↦ by
      rw [uIcc_of_le (by linarith : t ≤ t + T / 2)] at hs
      rw [show f s = min |s - t| (T - |s - t|) by simp [f, abs_sub_comm],
        abs_of_nonneg (sub_nonneg.2 hs.1),
        min_eq_left (by linarith [hs.2] : s - t ≤ T - (s - t))]; ring
    rw [integral_congr hc, intervalIntegral.integral_neg, integral_linear_sub]; ring
  have h3 : ∫ s in (t + T / 2)..T, f s = T ^ 2 / 8 - t ^ 2 / 2 := by
    have hc : EqOn f (fun s ↦ (T + t) - s) (uIcc (t + T / 2) T) := fun s hs ↦ by
      rw [uIcc_of_le (by linarith : t + T / 2 ≤ T)] at hs
      rw [show f s = min |s - t| (T - |s - t|) by simp [f, abs_sub_comm],
        abs_of_nonneg (by linarith [hs.1] : 0 ≤ s - t),
        min_eq_right (by linarith [hs.1] : T - (s - t) ≤ s - t)]; ring
    rw [integral_congr hc, integral_linear_sub]; ring
  have hsum : ∫ s in (0 : ℝ)..T, f s =
      (∫ s in (0 : ℝ)..t, f s) + (∫ s in t..(t + T / 2), f s) + ∫ s in (t + T / 2)..T, f s := by
    rw [← integral_add_adjacent_intervals (hf_cont.intervalIntegrable (μ := volume) 0 (t + T / 2))
        (hf_cont.intervalIntegrable (μ := volume) (t + T / 2) T),
      ← integral_add_adjacent_intervals (hf_cont.intervalIntegrable (μ := volume) 0 t)
        (hf_cont.intervalIntegrable (μ := volume) t (t + T / 2))]
  rw [hsum, h1, h2, h3]; ring

/-- Exact circular distance integral: for `0 < T` and `t ∈ [0, T]`,
`∫ s in 0..T, min |t - s| (T - |t - s|) = T ^ 2 / 4`. -/
theorem integral_min_abs_sub_eq (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ∫ s in (0 : ℝ)..T, min |t - s| (T - |t - s|) = T ^ 2 / 4 := by
  rcases le_total t (T / 2) with hle | hge
  · exact integral_min_abs_sub_eq_of_le_half hT ht.1 hle
  · have hsub := integral_comp_sub_left (fun s ↦ min |(T - t) - s| (T - |(T - t) - s|)) T
      (a := (0 : ℝ)) (b := T)
    have hcongr : ∫ s in (0 : ℝ)..T, min |t - s| (T - |t - s|) =
        ∫ s in (0 : ℝ)..T, min |(T - t) - (T - s)| (T - |(T - t) - (T - s)|) :=
      integral_congr fun s _ ↦ by
        have habs : |(T - t) - (T - s)| = |t - s| := by
          rw [show (T - t) - (T - s) = -(t - s) by ring, abs_neg]
        rw [habs]
    rw [hcongr, hsub, sub_zero, sub_self]
    exact integral_min_abs_sub_eq_of_le_half hT (sub_nonneg.2 ht.2) (by linarith)

variable [NormedSpace ℝ E]

/-- Uniform oscillation bound `‖toPeriodicContinuousL (oscL hT u)‖ ≤ (T / 4) * u.lipConst`. -/
theorem norm_oscL_toPeriodicContinuous_le [CompleteSpace E] (u : PeriodicLipschitz T E)
    (hT : 0 < T) :
    ‖toPeriodicContinuousL (oscL hT u)‖ ≤ (T / 4) * u.lipConst := by
  refine (PeriodicContinuous.norm_le_iff
    (mul_nonneg (by positivity) u.lipConst_nonneg)).2 fun t ↦ ?_
  have hrep : (oscL hT u) t = (1 / T) • ∫ s in (0 : ℝ)..T, (u t - u.extend s) := by
    rw [oscL_eval, meanL_def, intervalIntegral.integral_sub intervalIntegrable_const
      (u.continuous_extend.intervalIntegrable 0 T), intervalIntegral.integral_const, sub_zero,
      smul_sub, smul_smul, one_div_mul_cancel hT.ne', one_smul]
  rw [toPeriodicContinuousL_apply, toPeriodicContinuous_apply, hrep, norm_smul,
    Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hT)]
  have hle : ∫ s in (0 : ℝ)..T, ‖u t - u.extend s‖ ≤
      ∫ s in (0 : ℝ)..T, u.lipConst * min |(t : ℝ) - s| (T - |(t : ℝ) - s|) :=
    integral_mono_on hT.le ((continuous_const.sub u.continuous_extend).norm.intervalIntegrable 0 T)
      ((by fun_prop : Continuous fun s : ℝ ↦
        u.lipConst * min |(t : ℝ) - s| (T - |(t : ℝ) - s|)).intervalIntegrable 0 T)
      fun s hs ↦ by rw [u.extend_eq_apply hs]; exact u.norm_sub_le_lipConst_mul_min hT t ⟨s, hs⟩
  calc (1 / T) * ‖∫ s in (0 : ℝ)..T, (u t - u.extend s)‖
      ≤ (1 / T) * ∫ s in (0 : ℝ)..T, ‖u t - u.extend s‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm hT.le) (one_div_pos.2 hT).le
    _ ≤ (1 / T) * ∫ s in (0 : ℝ)..T, u.lipConst * min |(t : ℝ) - s| (T - |(t : ℝ) - s|) :=
        mul_le_mul_of_nonneg_left hle (one_div_pos.2 hT).le
    _ = (1 / T) * (u.lipConst * (T ^ 2 / 4)) := by
        rw [intervalIntegral.integral_const_mul, integral_min_abs_sub_eq hT t.2]
    _ = (T / 4) * u.lipConst := by field_simp

/-- Pointwise oscillation bound `‖u t - meanL hT u‖ ≤ (T / 4) * u.lipConst`. -/
theorem norm_sub_meanL_le [CompleteSpace E] (u : PeriodicLipschitz T E) (hT : 0 < T)
    (t : Icc (0 : ℝ) T) : ‖u t - meanL hT u‖ ≤ (T / 4) * u.lipConst := by
  simpa using ((toPeriodicContinuousL (oscL hT u)).norm_apply_le t).trans
    (norm_oscL_toPeriodicContinuous_le u hT)

/-- Lower bound on the supremum norm when `u.lipConst ≤ 1`:
`‖u‖ - 1 ≤ ‖toPeriodicContinuousL u‖`. -/
theorem norm_toPeriodicContinuous_ge_sub_one (u : PeriodicLipschitz T E) (hu : u.lipConst ≤ 1) :
    ‖u‖ - 1 ≤ ‖toPeriodicContinuousL u‖ := by rw [norm_eq_add_lipConst]; linarith

/-- Sharp `L²`-derivative lower bound for the oscillation of a periodic Lipschitz curve:
`(2 / T) * ‖toPeriodicContinuousL (oscL hT u)‖ ^ 2 ≤ (1 / 2) * ∫₀ᵀ ‖deriv u.extend t‖ ^ 2`. -/
theorem sq_norm_oscL_le_integral_sq_deriv [FiniteDimensional ℝ E] (u : PeriodicLipschitz T E)
    (hT : 0 < T) :
    (2 / T) * ‖toPeriodicContinuousL (oscL hT u)‖ ^ 2 ≤
      (1 / 2) * ∫ t in (0 : ℝ)..T, ‖deriv u.extend t‖ ^ 2 := by
  set f : ℝ → ℝ := fun r ↦ ‖deriv u.extend r‖
  set L : ℝ := ∫ r in (0 : ℝ)..T, f r
  have hf_int : IntervalIntegrable f volume 0 T := u.intervalIntegrable_deriv_extend.norm
  have hf2_int : IntervalIntegrable (fun r ↦ f r ^ 2) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
    refine IntegrableOn.of_bound (measure_Ioo_lt_top (a := (0 : ℝ)) (b := T))
      (u.hasWeakLineDerivOn_extend.locallyIntegrableOn_deriv.aestronglyMeasurable.norm.pow 2)
      (u.lipConst ^ 2) ?_
    filter_upwards [u.norm_deriv_extend_ae_le] with r hr
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hr 2
  have hL_nonneg : 0 ≤ L := integral_nonneg hT.le fun _ _ ↦ norm_nonneg _
  have hchord : ∀ s t : Icc (0 : ℝ) T, ‖u t - u s‖ ≤ L / 2 := by
    have haux : ∀ a b : Icc (0 : ℝ) T, (a : ℝ) ≤ b → ‖u b - u a‖ ≤ L / 2 := fun a b hab ↦ by
      have h1 : ‖u b - u a‖ ≤ ∫ r in (a : ℝ)..b, f r := by
        rw [← u.extend_eq_apply b.2, ← u.extend_eq_apply a.2,
          ← u.integral_deriv_extend_eq_sub a.2 b.2]
        exact norm_integral_le_integral_norm hab
      have h2 : ‖u b - u a‖ ≤ (∫ r in (0 : ℝ)..a, f r) + ∫ r in (b : ℝ)..T, f r := by
        have hsplit : u b - u a =
            -(∫ r in (b : ℝ)..T, deriv u.extend r) + -(∫ r in (0 : ℝ)..a, deriv u.extend r) := by
          rw [u.integral_deriv_extend_eq_sub b.2 ⟨hT.le, le_rfl⟩,
            u.integral_deriv_extend_eq_sub ⟨le_rfl, hT.le⟩ a.2,
            u.extend_eq_apply b.2, u.extend_eq_apply a.2, u.extend_zero_eq_extend_period]; abel
        rw [hsplit]
        have htri := norm_add_le (-(∫ r in (b : ℝ)..T, deriv u.extend r))
          (-(∫ r in (0 : ℝ)..a, deriv u.extend r))
        rw [norm_neg, norm_neg] at htri
        have hbT : ‖∫ r in (b : ℝ)..T, deriv u.extend r‖ ≤ ∫ r in (b : ℝ)..T, f r :=
          norm_integral_le_integral_norm b.2.2
        have h0a : ‖∫ r in (0 : ℝ)..a, deriv u.extend r‖ ≤ ∫ r in (0 : ℝ)..a, f r :=
          norm_integral_le_integral_norm a.2.1
        linarith
      have hmem : ∀ x : Icc (0 : ℝ) T, (x : ℝ) ∈ [[(0 : ℝ), T]] := fun x ↦ by
        rw [uIcc_of_le hT.le]; exact x.2
      have hsum : (∫ r in (0 : ℝ)..a, f r) + (∫ r in (a : ℝ)..b, f r) +
          (∫ r in (b : ℝ)..T, f r) = L := by
        rw [integral_add_adjacent_intervals
            (hf_int.mono_set (uIcc_subset_uIcc (hmem ⟨0, le_rfl, hT.le⟩) (hmem a)))
            (hf_int.mono_set (uIcc_subset_uIcc (hmem a) (hmem b))),
          integral_add_adjacent_intervals
            (hf_int.mono_set (uIcc_subset_uIcc (hmem ⟨0, le_rfl, hT.le⟩) (hmem b)))
            (hf_int.mono_set (uIcc_subset_uIcc (hmem b) (hmem ⟨T, hT.le, le_rfl⟩)))]
      linarith
    intro s t; rcases le_total (s : ℝ) t with hst | hts
    · exact haux s t hst
    · rw [norm_sub_rev]; exact haux t s hts
  have hosc : ‖toPeriodicContinuousL (oscL hT u)‖ ≤ L / 2 :=
    (PeriodicContinuous.norm_le_iff (by linarith)).2 fun t ↦ by
      have hrep : (oscL hT u) t = (1 / T) • ∫ s in (0 : ℝ)..T, (u t - u.extend s) := by
        rw [oscL_eval, meanL_def, intervalIntegral.integral_sub intervalIntegrable_const
          (u.continuous_extend.intervalIntegrable 0 T), intervalIntegral.integral_const, sub_zero,
          smul_sub, smul_smul, one_div_mul_cancel hT.ne', one_smul]
      rw [toPeriodicContinuousL_apply, toPeriodicContinuous_apply, hrep, norm_smul,
        Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hT)]
      have hle : ∫ s in (0 : ℝ)..T, ‖u t - u.extend s‖ ≤ ∫ _ in (0 : ℝ)..T, (L / 2) :=
        integral_mono_on hT.le
          ((continuous_const.sub u.continuous_extend).norm.intervalIntegrable 0 T)
          intervalIntegrable_const fun s hs ↦ by rw [u.extend_eq_apply hs]; exact hchord ⟨s, hs⟩ t
      calc (1 / T) * ‖∫ s in (0 : ℝ)..T, (u t - u.extend s)‖
          ≤ (1 / T) * ∫ s in (0 : ℝ)..T, ‖u t - u.extend s‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm hT.le) (one_div_pos.2 hT).le
        _ ≤ (1 / T) * ∫ _ in (0 : ℝ)..T, (L / 2) :=
            mul_le_mul_of_nonneg_left hle (one_div_pos.2 hT).le
        _ = L / 2 := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp
  have hcs : L ^ 2 ≤ T * ∫ r in (0 : ℝ)..T, f r ^ 2 := by
    have hnn : 0 ≤ ∫ r in (0 : ℝ)..T, (T * f r - L) ^ 2 :=
      integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
    have hexpand : ∫ r in (0 : ℝ)..T, (T * f r - L) ^ 2 =
        T ^ 2 * (∫ r in (0 : ℝ)..T, f r ^ 2) - 2 * T * L * L + T * L ^ 2 := by
      rw [show (fun r ↦ (T * f r - L) ^ 2) =
            fun r ↦ (T ^ 2 * f r ^ 2 - (2 * T * L) * f r) + L ^ 2 by ext r; ring,
        intervalIntegral.integral_add
          ((hf2_int.const_mul (T ^ 2)).sub (hf_int.const_mul (2 * T * L)))
          intervalIntegrable_const,
        intervalIntegral.integral_sub (hf2_int.const_mul (T ^ 2)) (hf_int.const_mul (2 * T * L)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [hexpand] at hnn
    have hfac : 0 ≤ T * (T * (∫ r in (0 : ℝ)..T, f r ^ 2) - L ^ 2) := by nlinarith
    linarith [nonneg_of_mul_nonneg_right hfac hT]
  have hsq : 4 * ‖toPeriodicContinuousL (oscL hT u)‖ ^ 2 ≤ L ^ 2 := by
    nlinarith [norm_nonneg (toPeriodicContinuousL (oscL hT u))]
  have hdiv := div_le_div_of_nonneg_right (hsq.trans hcs) (by positivity : (0 : ℝ) ≤ 2 * T)
  have hlhs : 4 * ‖toPeriodicContinuousL (oscL hT u)‖ ^ 2 / (2 * T) =
      (2 / T) * ‖toPeriodicContinuousL (oscL hT u)‖ ^ 2 := by field_simp; ring
  have hrhs : T * (∫ r in (0 : ℝ)..T, f r ^ 2) / (2 * T) =
      (1 / 2) * ∫ r in (0 : ℝ)..T, f r ^ 2 := by field_simp
  linarith

/-- For a zero-mean periodic Lipschitz curve,
`‖toPeriodicContinuousL u‖ ≤ (T / (4 + T)) * ‖u‖`. -/
theorem norm_toPeriodicContinuous_le_of_meanL_eq_zero [CompleteSpace E]
    (u : PeriodicLipschitz T E) (hT : 0 < T) (hmean : meanL hT u = 0) :
    ‖toPeriodicContinuousL u‖ ≤ (T / (4 + T)) * ‖u‖ := by
  have h1 := norm_oscL_toPeriodicContinuous_le u hT
  have hosc : oscL hT u = u := by rw [oscL_apply, hmean, map_zero, sub_zero]
  rw [hosc] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 4 + T), mul_comm, norm_eq_add_lipConst]
  linarith

/-- Pointwise lower bound when `u.lipConst ≤ 1`:
`‖u‖ - 1 - T / 2 ≤ ‖u t‖` for all `t ∈ [0, T]`. -/
theorem norm_apply_ge_of_lipConst_le_one [CompleteSpace E] (u : PeriodicLipschitz T E)
    (hT : 0 < T) (hu : u.lipConst ≤ 1) (t : Icc (0 : ℝ) T) : ‖u‖ - 1 - T / 2 ≤ ‖u t‖ := by
  have hosc_pt : ∀ s : Icc (0 : ℝ) T, ‖u s - meanL hT u‖ ≤ T / 4 := fun s ↦
    (norm_sub_meanL_le u hT s).trans
      ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (mul_one _))
  have hsup : ‖toPeriodicContinuousL u‖ ≤ ‖meanL hT u‖ + T / 4 :=
    (PeriodicContinuous.norm_le_iff (by linarith [norm_nonneg (meanL hT u)])).2 fun s ↦ by
      have hdecomp : (toPeriodicContinuousL u) s = meanL hT u + (u s - meanL hT u) := by
        simp [add_sub_cancel]
      rw [hdecomp]; linarith [norm_add_le (meanL hT u) (u s - meanL hT u), hosc_pt s]
  have htri : ‖meanL hT u‖ - ‖u t - meanL hT u‖ ≤ ‖u t‖ := by
    have hsub := norm_sub_le (u t) (u t - meanL hT u); rw [sub_sub_cancel] at hsub; linarith
  linarith [norm_toPeriodicContinuous_ge_sub_one u hu, hosc_pt t]

end BasicInequalities

end PeriodicLipschitz

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- The canonical nonzero zero-mean `1`-periodic Lipschitz curve `t ↦ sin (2π t)` on `[0, 1]`. -/
def PeriodicLipschitz.sinWave : PeriodicLipschitz 1 ℝ where
  toContinuousMap := ⟨fun t ↦ Real.sin (2 * Real.pi * (t : ℝ)), by fun_prop⟩
  endpoint_eq' := fun _ ↦ by simp [Real.sin_two_pi]
  lipschitz := ⟨⟨2 * Real.pi, by positivity⟩, LipschitzWith.of_dist_le_mul fun s t ↦ by
    rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs]
    have hsin := Real.abs_sin_sub_sin_le (2 * Real.pi * (s : ℝ)) (2 * Real.pi * (t : ℝ))
    have hfac : |2 * Real.pi * (s : ℝ) - 2 * Real.pi * (t : ℝ)| =
        (2 * Real.pi) * |(s : ℝ) - t| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    exact hsin.trans_eq hfac⟩

@[simp] theorem PeriodicLipschitz.sinWave_apply (t : Icc (0 : ℝ) 1) :
    PeriodicLipschitz.sinWave t = Real.sin (2 * Real.pi * (t : ℝ)) := rfl

/-- `sinWave` is a nonzero element of `PeriodicLipschitz 1 ℝ`. -/
theorem PeriodicLipschitz.sinWave_ne_zero : PeriodicLipschitz.sinWave ≠ 0 := by
  intro h
  have hval := congrArg (fun u : PeriodicLipschitz 1 ℝ ↦ u ⟨1 / 4, by norm_num, by norm_num⟩) h
  simp only [sinWave_apply, zero_apply] at hval
  rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two] at hval
  norm_num at hval

/-- The optimal Lipschitz constant of `t ↦ sin (2π t)` on `[0, 1]` is `2π`. -/
theorem PeriodicLipschitz.lipConst_sinWave : PeriodicLipschitz.sinWave.lipConst = 2 * Real.pi := by
  refine le_antisymm ((PeriodicLipschitz.lipConst_le_iff (by positivity)).2 fun s t ↦ by
    have hsin := Real.abs_sin_sub_sin_le (2 * Real.pi * (s : ℝ)) (2 * Real.pi * (t : ℝ))
    have hfac : |2 * Real.pi * (s : ℝ) - 2 * Real.pi * (t : ℝ)| = (2 * Real.pi) * |(s : ℝ) - t| :=
      by rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    simpa [Real.norm_eq_abs, hfac] using hsin) ?_
  have hev : PeriodicLipschitz.sinWave.extend =ᶠ[𝓝 (1 / 2 : ℝ)]
      fun r ↦ Real.sin (2 * Real.pi * r) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
    exact PeriodicLipschitz.sinWave.extend_eq_apply (Ioo_subset_Icc_self hr)
  have hsin : HasDerivAt (fun r : ℝ ↦ Real.sin (2 * Real.pi * r)) (-2 * Real.pi) (1 / 2) := by
    refine (((hasDerivAt_id (1 / 2 : ℝ)).const_mul (2 * Real.pi)).sin).congr_deriv ?_
    simp only [id_eq]; rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]; ring
  have hle := PeriodicLipschitz.sinWave.norm_deriv_extend_le (1 / 2)
  rw [(hsin.congr_of_eventuallyEq hev).deriv, Real.norm_eq_abs,
    show (-2 : ℝ) * Real.pi = -(2 * Real.pi) by ring, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hle
  exact hle

/-- The mean value of `t ↦ sin (2π t)` on `[0, 1]` is `0`. -/
theorem PeriodicLipschitz.meanL_sinWave :
    PeriodicLipschitz.meanL (zero_lt_one : (0 : ℝ) < 1) PeriodicLipschitz.sinWave = 0 := by
  rw [PeriodicLipschitz.meanL_def]
  have hcongr : ∫ t in (0 : ℝ)..1, PeriodicLipschitz.sinWave.extend t =
      ∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * t) :=
    integral_congr fun t ht ↦ PeriodicLipschitz.sinWave.extend_eq_apply
      (by rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht; exact ht)
  rw [hcongr]
  have hFTC : ∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * t) =
      (-Real.cos (2 * Real.pi * 1) / (2 * Real.pi)) -
        (-Real.cos (2 * Real.pi * 0) / (2 * Real.pi)) := by
    refine integral_eq_sub_of_hasDerivAt (f := fun t ↦ -Real.cos (2 * Real.pi * t) / (2 * Real.pi))
      (fun t _ ↦ ?_)
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.sin (2 * Real.pi * t)).intervalIntegrable _ _)
    refine ((((hasDerivAt_id t).const_mul (2 * Real.pi)).cos.neg).div_const
      (2 * Real.pi)).congr_deriv ?_
    simp only [id_eq]; field_simp [Real.pi_ne_zero]
  rw [hFTC, mul_one, mul_zero, Real.cos_two_pi, Real.cos_zero, sub_self, smul_zero]

/-- Negative witness: the `1`-periodic continuous curve `t ↦ √(t (1 - t))` on `[0, 1]` is not
Lipschitz near the endpoints. -/
def PeriodicContinuous.sqrtArc : PeriodicContinuous 1 ℝ where
  toContinuousMap := ⟨fun t ↦ Real.sqrt ((t : ℝ) * (1 - (t : ℝ))), by fun_prop⟩
  endpoint_eq' := fun _ ↦ by simp

@[simp] theorem PeriodicContinuous.sqrtArc_apply (t : Icc (0 : ℝ) 1) :
    PeriodicContinuous.sqrtArc t = Real.sqrt ((t : ℝ) * (1 - (t : ℝ))) := rfl

/-- `sqrtArc` lies in `PeriodicContinuous 1 ℝ` but not in the image of
`PeriodicLipschitz 1 ℝ`. -/
theorem PeriodicLipschitz.not_mem_range_toPeriodicContinuousL_sqrtArc :
    ¬ ∃ u : PeriodicLipschitz 1 ℝ, PeriodicLipschitz.toPeriodicContinuousL u =
      PeriodicContinuous.sqrtArc := by
  rintro ⟨u, hu⟩
  set C : ℝ := u.lipConst
  set t : ℝ := 1 / (4 * (C + 1) ^ 2)
  have hden : 0 < 4 * (C + 1) ^ 2 := by have := u.lipConst_nonneg; positivity
  have ht0 : 0 < t := one_div_pos.2 hden
  have ht_le : t ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by have := u.lipConst_nonneg; nlinarith)
  have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht_le.trans (by norm_num)⟩
  have hlip := u.norm_sub_le_lipConst ⟨t, htIcc⟩ ⟨0, le_rfl, zero_le_one⟩
  have hu_t : u ⟨t, htIcc⟩ = Real.sqrt (t * (1 - t)) := by
    simpa using DFunLike.congr_fun hu ⟨t, htIcc⟩
  have hu_0 : u ⟨0, le_rfl, zero_le_one⟩ = 0 := by
    simpa using DFunLike.congr_fun hu ⟨0, le_rfl, zero_le_one⟩
  rw [hu_t, hu_0, sub_zero, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    sub_zero, abs_of_pos ht0] at hlip
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlip 2
  rw [Real.sq_sqrt (mul_nonneg ht0.le (by linarith))] at hsq
  have hmul : C ^ 2 * t < 1 / 2 := by
    rw [show C ^ 2 * t = C ^ 2 / (4 * (C + 1) ^ 2) by dsimp [t]; ring, div_lt_iff₀ hden]
    have := u.lipConst_nonneg; nlinarith
  have : (C * t) ^ 2 = (C ^ 2 * t) * t := by ring
  nlinarith

end Witnesses

end TauCeti
