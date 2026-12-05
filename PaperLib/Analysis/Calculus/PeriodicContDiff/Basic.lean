module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Periodic Continuous Function Spaces and Superposition Operators

Canonical Banach space `C_T^0(ℝ, E)` (`PaperLib.PeriodicContDiff.PeriodicC0Space T E`) of
`T`-periodic bounded continuous maps `ℝ → E` endowed with the uniform supremum norm inherited from
`ℝ →ᵇ E`, complete with bounded linear operators (evaluations, constant embedding, postcomposition,
isometric translations and reflection, period integral and mean, Hilbert $L^2$ pairing, pointwise
bilinear and family evaluation pairings) and differentiability / $C^n$ regularity of Nemytskii
superposition operators.

## Main declarations

* `PaperLib.PeriodicContDiff.periodicC0Submodule`,
  `PaperLib.PeriodicContDiff.isClosed_periodicC0Submodule`: closed `ℝ`-submodule of `T`-periodic
  functions in `ℝ →ᵇ E`.
* `PaperLib.PeriodicContDiff.PeriodicC0Space`: `T`-periodic continuous Banach space with exact
  uniform norm, `BoundedContinuousFunction` inclusion, and `AddCircle T` isometric equivalence
  `toAddCircleCLE`.
* `PeriodicC0Space.evalCLM`, `constL`, `compLeftL`, `phaseShiftL`, `reflectL`, `periodIntegralL`,
  `periodMeanL`, `l2InnerCLM`, `bilinearComp`, `applyFamilyCLM`: structural continuous linear
  and bilinear operators on `C_T^0`.
* `PeriodicC0Space.superposition`, `continuousAt_superposition`, `hasStrictFDerivAt_superposition`,
  `contDiffOn_superposition_of_uniform`, `contDiff_superposition`: Nemytskii superposition
  operators on `C_T^0`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction InnerProductSpace

namespace PaperLib.PeriodicContDiff

/-! ### 1. The Closed Periodic Submodule in `ℝ →ᵇ E` -/

section PeriodicSubmodule

variable (T : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `ℝ`-submodule of `T`-periodic functions inside `ℝ →ᵇ E`. -/
def periodicC0Submodule : Submodule ℝ (ℝ →ᵇ E) where
  carrier := {f | Function.Periodic f T}
  zero_mem' t := by simp
  add_mem' hf hg t := by simp [hf t, hg t]
  smul_mem' c f hf t := by simp [hf t]

variable {T E} in
@[grind =]
theorem mem_periodicC0Submodule_iff {f : ℝ →ᵇ E} :
    f ∈ periodicC0Submodule T E ↔ ∀ t : ℝ, f (t + T) = f t :=
  Iff.rfl

/-- `periodicC0Submodule T E` is closed in `ℝ →ᵇ E`. -/
theorem isClosed_periodicC0Submodule :
    IsClosed (periodicC0Submodule T E : Set (ℝ →ᵇ E)) := by
  have h : (periodicC0Submodule T E : Set (ℝ →ᵇ E)) =
      ⋂ t : ℝ, ((BoundedContinuousFunction.evalCLM ℝ (t + T) -
        BoundedContinuousFunction.evalCLM ℝ t : (ℝ →ᵇ E) →L[ℝ] E)) ⁻¹' {0} := by
    ext f
    simp [mem_periodicC0Submodule_iff, sub_eq_zero]
  rw [h]
  exact isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (ContinuousLinearMap.continuous _)

/-- The periodic `C^0` submodule is complete whenever `E` is complete. -/
instance instCompleteSpace_periodicC0Submodule [CompleteSpace E] :
    CompleteSpace (periodicC0Submodule T E) :=
  (isClosed_periodicC0Submodule T E).completeSpace_coe

end PeriodicSubmodule

/-! ### 2. The Banach Space `PeriodicC0Space` (`C_T^0(ℝ, E)`) -/

/-- The Banach space `C_T^0(ℝ, E)` of `T`-periodic bounded continuous maps `ℝ → E` equipped with
the uniform supremum norm `‖u‖ = ‖u.toBoundedContinuousFunction‖`. -/
structure PeriodicC0Space (T : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying element of the closed periodic submodule `periodicC0Submodule T E`. -/
  toSubmodule : periodicC0Submodule T E

namespace PeriodicC0Space

section Basic

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The underlying bounded continuous function `ℝ →ᵇ E`. -/
@[expose]
def toBoundedContinuousFunction (u : PeriodicC0Space T E) : ℝ →ᵇ E := u.toSubmodule.1

/-- Construct a `PeriodicC0Space` element from a `T`-periodic bounded continuous map. -/
def ofBoundedContinuousFunction (f : ℝ →ᵇ E) (hp : Function.Periodic f T) :
    PeriodicC0Space T E :=
  ⟨⟨f, mem_periodicC0Submodule_iff.mpr hp⟩⟩

omit [NormedSpace ℝ E] in
private theorem norm_periodic_le_of_Icc {f : ℝ → E} {T M : ℝ} (hT : 0 < T)
    (hp : Function.Periodic f T) (hM : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖f s‖ ≤ M) (t : ℝ) :
    ‖f t‖ ≤ M := by
  set k : ℤ := ⌊t / T⌋
  set s : ℝ := t - (k : ℝ) * T
  have hs0 : 0 ≤ s := by linarith [(le_div_iff₀ hT).mp (Int.floor_le (t / T))]
  have hs1 : s ≤ T := by linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))]
  have hper := hp.int_mul k s
  rw [show s + (k : ℝ) * T = t by ring] at hper
  rw [hper]
  exact hM s ⟨hs0, hs1⟩

/-- Construct a `PeriodicC0Space` element from any continuous `T`-periodic map when `0 < T`. -/
def ofPeriodicContinuous (hT : 0 < T) (f : ℝ → E) (hfc : Continuous f)
    (hp : Function.Periodic f T) : PeriodicC0Space T E :=
  have hex : ∃ s ∈ Set.Icc (0 : ℝ) T, IsMaxOn (fun t ↦ ‖f t‖) (Set.Icc (0 : ℝ) T) s :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT.le⟩ hfc.norm.continuousOn
  let M : ℝ := ‖f hex.choose‖
  ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup f hfc M fun t ↦
      norm_periodic_le_of_Icc hT hp (fun _ hs ↦ hex.choose_spec.2 hs) t)
    fun t ↦ hp t

instance : FunLike (PeriodicC0Space T E) ℝ E where
  coe u := u.toBoundedContinuousFunction
  coe_injective u v h := by
    cases u; cases v
    congr 1
    exact Subtype.ext (BoundedContinuousFunction.ext fun t ↦ congrFun h t)

/-- Extensionality by pointwise equality on `ℝ`. -/
@[ext]
theorem ext {u v : PeriodicC0Space T E} (h : ∀ t : ℝ, u t = v t) : u = v :=
  DFunLike.ext u v h

section SimpAPI

variable (u : PeriodicC0Space T E) (t : ℝ)

@[simp, grind =]
theorem toBoundedContinuousFunction_apply : u.toBoundedContinuousFunction t = u t := rfl

@[simp]
theorem coe_toBoundedContinuousFunction : (u.toBoundedContinuousFunction : ℝ → E) = u := rfl

/-- The underlying continuous map `C(ℝ, E)`. -/
def toContinuousMap : C(ℝ, E) := u.toBoundedContinuousFunction.toContinuousMap

@[simp, grind =]
theorem toContinuousMap_apply : u.toContinuousMap t = u t := by rfl

@[simp]
theorem toBoundedContinuousFunction_ofBoundedContinuousFunction (f : ℝ →ᵇ E)
    (hp : Function.Periodic f T) :
    (ofBoundedContinuousFunction f hp).toBoundedContinuousFunction = f := by rfl

@[simp, grind =]
theorem ofBoundedContinuousFunction_apply (f : ℝ →ᵇ E) (hp : Function.Periodic f T) (t : ℝ) :
    ofBoundedContinuousFunction f hp t = f t := by rfl

@[simp, grind =]
theorem ofPeriodicContinuous_apply (hT : 0 < T) (f : ℝ → E) (hfc : Continuous f)
    (hp : Function.Periodic f T) (t : ℝ) :
    ofPeriodicContinuous hT f hfc hp t = f t := by rfl

theorem toBoundedContinuousFunction_injective :
    Function.Injective (toBoundedContinuousFunction : PeriodicC0Space T E → ℝ →ᵇ E) :=
  fun _ _ h ↦ ext fun s ↦ by
    rw [← toBoundedContinuousFunction_apply, ← toBoundedContinuousFunction_apply, h]

theorem periodic : Function.Periodic u T := mem_periodicC0Submodule_iff.mp u.toSubmodule.2

@[simp, grind =]
theorem apply_add_period : u (t + T) = u t := u.periodic t

@[simp, grind =]
theorem apply_sub_period : u (t - T) = u t := u.periodic.sub_eq t

theorem continuous : Continuous (u : ℝ → E) := u.toBoundedContinuousFunction.continuous

end SimpAPI

instance : Zero (PeriodicC0Space T E) := ⟨⟨0⟩⟩

instance : Add (PeriodicC0Space T E) := ⟨fun u v ↦ ⟨u.toSubmodule + v.toSubmodule⟩⟩

instance : Neg (PeriodicC0Space T E) := ⟨fun u ↦ ⟨-u.toSubmodule⟩⟩

instance : Sub (PeriodicC0Space T E) := ⟨fun u v ↦ ⟨u.toSubmodule - v.toSubmodule⟩⟩

instance : SMul ℝ (PeriodicC0Space T E) := ⟨fun c u ↦ ⟨c • u.toSubmodule⟩⟩

instance : SMul ℕ (PeriodicC0Space T E) := ⟨fun n u ↦ ⟨n • u.toSubmodule⟩⟩

instance : SMul ℤ (PeriodicC0Space T E) := ⟨fun n u ↦ ⟨n • u.toSubmodule⟩⟩

section AlgSimp

variable (u v : PeriodicC0Space T E) (c t : ℝ) (n : ℕ) (m : ℤ)

@[simp]
theorem toBoundedContinuousFunction_zero :
    (0 : PeriodicC0Space T E).toBoundedContinuousFunction = 0 := rfl

@[simp]
theorem toBoundedContinuousFunction_add :
    (u + v).toBoundedContinuousFunction =
      u.toBoundedContinuousFunction + v.toBoundedContinuousFunction := rfl

@[simp]
theorem toBoundedContinuousFunction_neg :
    (-u).toBoundedContinuousFunction = -u.toBoundedContinuousFunction := rfl

@[simp]
theorem toBoundedContinuousFunction_sub :
    (u - v).toBoundedContinuousFunction =
      u.toBoundedContinuousFunction - v.toBoundedContinuousFunction := rfl

@[simp]
theorem toBoundedContinuousFunction_smul :
    (c • u).toBoundedContinuousFunction = c • u.toBoundedContinuousFunction := rfl

@[simp]
theorem toBoundedContinuousFunction_nsmul :
    (n • u).toBoundedContinuousFunction = n • u.toBoundedContinuousFunction := rfl

@[simp]
theorem toBoundedContinuousFunction_zsmul :
    (m • u).toBoundedContinuousFunction = m • u.toBoundedContinuousFunction := rfl

@[simp, grind =]
theorem zero_apply : (0 : PeriodicC0Space T E) t = 0 := rfl

@[simp, grind =]
theorem add_apply : (u + v) t = u t + v t := rfl

@[simp, grind =]
theorem neg_apply : (-u) t = -u t := rfl

@[simp, grind =]
theorem sub_apply : (u - v) t = u t - v t := rfl

@[simp, grind =]
theorem smul_apply : (c • u) t = c • u t := rfl

end AlgSimp

instance : AddCommGroup (PeriodicC0Space T E) :=
  Function.Injective.addCommGroup toBoundedContinuousFunction
    toBoundedContinuousFunction_injective toBoundedContinuousFunction_zero
    toBoundedContinuousFunction_add toBoundedContinuousFunction_neg
    toBoundedContinuousFunction_sub (fun u n ↦ toBoundedContinuousFunction_nsmul u n)
    (fun u m ↦ toBoundedContinuousFunction_zsmul u m)

instance : Module ℝ (PeriodicC0Space T E) :=
  Function.Injective.module ℝ
    ({ toFun := toBoundedContinuousFunction, map_zero' := toBoundedContinuousFunction_zero,
       map_add' := toBoundedContinuousFunction_add } :
      PeriodicC0Space T E →+ ℝ →ᵇ E)
    toBoundedContinuousFunction_injective fun c u ↦ toBoundedContinuousFunction_smul u c

/-- Exact uniform norm `‖u‖ = ‖u.toBoundedContinuousFunction‖`. -/
instance instNorm : Norm (PeriodicC0Space T E) := ⟨fun u ↦ ‖u.toBoundedContinuousFunction‖⟩

theorem norm_def (u : PeriodicC0Space T E) : ‖u‖ = ‖u.toBoundedContinuousFunction‖ := rfl

instance instNormedAddCommGroup : NormedAddCommGroup (PeriodicC0Space T E) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := fun u ↦ norm_nonneg u.toBoundedContinuousFunction
      norm_smul := fun (c : ℝ) u ↦ norm_smul c u.toBoundedContinuousFunction
      norm_triangle := fun u v ↦
        norm_add_le u.toBoundedContinuousFunction v.toBoundedContinuousFunction
      norm_eq_zero_iff := fun u ↦ by
        rw [norm_def, norm_eq_zero]
        exact ⟨fun h ↦ toBoundedContinuousFunction_injective h, fun h ↦ by
          rw [h, toBoundedContinuousFunction_zero]⟩ }

instance instNormedSpace : NormedSpace ℝ (PeriodicC0Space T E) where
  norm_smul_le c u := (norm_smul c u.toBoundedContinuousFunction).le

private theorem isometry_toSubmodule :
    Isometry (toSubmodule : PeriodicC0Space T E → periodicC0Submodule T E) :=
  Isometry.of_dist_eq fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact (Submodule.norm_coe (u.toSubmodule - v.toSubmodule)).symm

/-- `PeriodicC0Space T E` is a Banach space whenever `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (PeriodicC0Space T E) :=
  (isometry_toSubmodule.isUniformInducing.completeSpace_congr (fun s ↦ ⟨⟨s⟩, rfl⟩)).2
    inferInstance

theorem norm_apply_le (u : PeriodicC0Space T E) (t : ℝ) : ‖u t‖ ≤ ‖u‖ :=
  u.toBoundedContinuousFunction.norm_coe_le_norm t

theorem norm_le_of_forall_apply_le {u : PeriodicC0Space T E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t : ℝ, ‖u t‖ ≤ C) : ‖u‖ ≤ C :=
  (BoundedContinuousFunction.norm_le hC).2 h

theorem norm_le_of_Icc_apply_le (hT : 0 < T) {u : PeriodicC0Space T E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖u t‖ ≤ C) : ‖u‖ ≤ C :=
  norm_le_of_forall_apply_le hC (norm_periodic_le_of_Icc hT u.periodic h)

end Basic

/-! ### 3. Circle Isometric Equivalence and Structural Operators -/

section Operators

variable {T : ℝ} {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Canonical inclusion `PeriodicC0Space T E →L[ℝ] (ℝ →ᵇ E)` (isometric). -/
def toBoundedContinuousFunctionL : PeriodicC0Space T E →L[ℝ] (ℝ →ᵇ E) :=
  LinearMap.mkContinuous
    { toFun := toBoundedContinuousFunction
      map_add' := toBoundedContinuousFunction_add
      map_smul' := fun c u ↦ toBoundedContinuousFunction_smul u c }
    1 fun u ↦ by rw [one_mul]; exact le_rfl

@[simp]
theorem toBoundedContinuousFunctionL_apply (u : PeriodicC0Space T E) :
    toBoundedContinuousFunctionL u = u.toBoundedContinuousFunction := by rfl

theorem norm_toBoundedContinuousFunctionL_apply (u : PeriodicC0Space T E) :
    ‖toBoundedContinuousFunctionL u‖ = ‖u‖ := by rfl

/-- Evaluation at `t : ℝ` as a continuous `ℝ`-linear map. -/
def evalCLM (t : ℝ) : PeriodicC0Space T E →L[ℝ] E :=
  (BoundedContinuousFunction.evalCLM ℝ t).comp toBoundedContinuousFunctionL

theorem evalCLM_def (t : ℝ) :
    evalCLM (T := T) (E := E) t =
      (BoundedContinuousFunction.evalCLM ℝ t).comp toBoundedContinuousFunctionL := by rfl

@[simp, grind =]
theorem evalCLM_apply (t : ℝ) (u : PeriodicC0Space T E) : evalCLM t u = u t := by rfl

@[simp]
theorem evalCLM_add_period (t : ℝ) :
    evalCLM (T := T) (E := E) (t + T) = evalCLM t := by
  ext u
  simp

theorem norm_evalCLM_le_one (t : ℝ) : ‖evalCLM (T := T) (E := E) t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa using u.norm_apply_le t

/-- Constant function as an element of `PeriodicC0Space T E`. -/
def const (a : E) : PeriodicC0Space T E :=
  ofBoundedContinuousFunction (BoundedContinuousFunction.const ℝ a) fun _ ↦ rfl

@[simp, grind =]
theorem const_apply (a : E) (t : ℝ) : const (T := T) a t = a := by rfl

@[simp]
theorem toBoundedContinuousFunction_const (a : E) :
    (const (T := T) a).toBoundedContinuousFunction = BoundedContinuousFunction.const ℝ a := by rfl

@[simp]
theorem norm_const (a : E) : ‖const (T := T) a‖ = ‖a‖ :=
  BoundedContinuousFunction.norm_const_eq a

@[simp]
theorem const_zero : const (T := T) (0 : E) = 0 := ext fun _ ↦ rfl

@[simp]
theorem const_neg (a : E) : const (T := T) (-a) = -const a := ext fun _ ↦ rfl

@[simp]
theorem const_add (a b : E) : const (T := T) (a + b) = const a + const b := ext fun _ ↦ rfl

@[simp]
theorem const_smul (c : ℝ) (a : E) : const (T := T) (c • a) = c • const a := ext fun _ ↦ rfl

/-- Constant-function embedding `E →L[ℝ] PeriodicC0Space T E`. -/
def constL : E →L[ℝ] PeriodicC0Space T E :=
  LinearMap.mkContinuous
    { toFun := const, map_add' := const_add, map_smul' := const_smul }
    1 fun a ↦ by simp

@[simp]
theorem constL_apply (a : E) : constL (T := T) a = const a := by rfl

theorem norm_constL_le_one : ‖constL (T := T) (E := E)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp]
theorem norm_constL [Nontrivial E] : ‖constL (T := T) (E := E)‖ = 1 := by
  obtain ⟨a, ha⟩ := exists_ne (0 : E)
  refine le_antisymm norm_constL_le_one ?_
  simpa only [constL_apply, norm_const, le_mul_iff_one_le_left (norm_pos_iff.mpr ha)] using
    (constL (T := T) (E := E)).le_opNorm a

@[simp]
theorem norm_evalCLM [Nontrivial E] (t : ℝ) : ‖evalCLM (T := T) (E := E) t‖ = 1 := by
  obtain ⟨a, ha⟩ := exists_ne (0 : E)
  refine le_antisymm (norm_evalCLM_le_one t) ?_
  simpa only [evalCLM_apply, const_apply, norm_const,
    le_mul_iff_one_le_left (norm_pos_iff.mpr ha)] using
    (evalCLM (T := T) (E := E) t).le_opNorm (const a)

/-- The range of `constL` is closed in `PeriodicC0Space T E`. -/
theorem isClosed_range_constL : IsClosed (Set.range (constL (T := T) (E := E))) := by
  have h : Set.range (constL (T := T) (E := E)) =
      ⋂ t : ℝ, (evalCLM (T := T) (E := E) t - evalCLM (T := T) (E := E) 0) ⁻¹' {0} := by
    ext u
    simp only [mem_range, mem_iInter, mem_preimage, mem_singleton_iff, _root_.sub_apply,
      evalCLM_apply, sub_eq_zero]
    exact ⟨fun ⟨a, ha⟩ t ↦ by rw [← ha]; rfl, fun hu ↦ ⟨u 0, ext fun t ↦ by simp [hu t]⟩⟩
  rw [h]
  exact isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (ContinuousLinearMap.continuous _)

instance instNontrivial [Nontrivial E] : Nontrivial (PeriodicC0Space T E) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne E
  exact ⟨const a, const b, fun h ↦ hab (by simpa using DFunLike.congr_fun h 0)⟩

/-- Canonical descent of a `T`-periodic continuous map to `C(AddCircle T, E)`. -/
def toAddCircleContinuousMap (u : PeriodicC0Space T E) : C(AddCircle T, E) :=
  ⟨u.periodic.lift, continuous_quot_lift _ u.continuous⟩

@[simp, grind =]
theorem toAddCircleContinuousMap_coe (u : PeriodicC0Space T E) (t : ℝ) :
    u.toAddCircleContinuousMap (t : AddCircle T) = u t :=
  u.periodic.lift_coe t

/-- Canonical lift of a continuous map on `AddCircle T` to `PeriodicC0Space T E` (`0 < T`). -/
def ofAddCircleContinuousMap (hT : 0 < T) (f : C(AddCircle T, E)) : PeriodicC0Space T E :=
  ofPeriodicContinuous hT (fun t : ℝ ↦ f (t : AddCircle T))
    (f.continuous.comp (AddCircle.continuous_mk' T))
    fun t ↦ by
      dsimp only
      rw [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]

@[simp, grind =]
theorem ofAddCircleContinuousMap_apply (hT : 0 < T) (f : C(AddCircle T, E)) (t : ℝ) :
    ofAddCircleContinuousMap hT f t = f (t : AddCircle T) := by rfl

/-- Isometric linear equivalence `PeriodicC0Space T E ≃L[ℝ] C(AddCircle T, E)`
when `Fact (0 < T)`. -/
def toAddCircleCLE [hT : Fact (0 < T)] : PeriodicC0Space T E ≃L[ℝ] C(AddCircle T, E) :=
  LinearIsometryEquiv.toContinuousLinearEquiv
    { toFun := toAddCircleContinuousMap
      invFun := ofAddCircleContinuousMap hT.out
      map_add' := fun u v ↦ by
        ext x
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
        change (u + v).toAddCircleContinuousMap (t : AddCircle T) =
          u.toAddCircleContinuousMap (t : AddCircle T) +
            v.toAddCircleContinuousMap (t : AddCircle T)
        simp
      map_smul' := fun c u ↦ by
        ext x
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
        change (c • u).toAddCircleContinuousMap (t : AddCircle T) =
          c • u.toAddCircleContinuousMap (t : AddCircle T)
        simp
      left_inv := fun u ↦ ext fun t ↦ by simp
      right_inv := fun f ↦ by
        ext x
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
        change (ofAddCircleContinuousMap hT.out f).toAddCircleContinuousMap (t : AddCircle T) =
          f (t : AddCircle T)
        simp
      norm_map' := fun u ↦ by
        refine le_antisymm ?_ ?_
        · rw [ContinuousMap.norm_le _ (norm_nonneg u)]
          intro x
          obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
          change ‖u.toAddCircleContinuousMap (t : AddCircle T)‖ ≤ ‖u‖
          rw [toAddCircleContinuousMap_coe]
          exact u.norm_apply_le t
        · refine norm_le_of_forall_apply_le (norm_nonneg _) fun t ↦ ?_
          rw [← toAddCircleContinuousMap_coe u t]
          exact u.toAddCircleContinuousMap.norm_coe_le_norm (t : AddCircle T) }

@[simp, grind =]
theorem toAddCircleCLE_apply [Fact (0 < T)] (u : PeriodicC0Space T E) (x : AddCircle T) :
    toAddCircleCLE u x = u.toAddCircleContinuousMap x := by rfl

@[simp, grind =]
theorem toAddCircleCLE_symm_apply [Fact (0 < T)] (f : C(AddCircle T, E)) (t : ℝ) :
    toAddCircleCLE.symm f t = f (t : AddCircle T) := by rfl

/-- Postcomposition with a continuous `ℝ`-linear map `L : E →L[ℝ] F`. -/
def compLeftL (L : E →L[ℝ] F) : PeriodicC0Space T E →L[ℝ] PeriodicC0Space T F :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ofBoundedContinuousFunction
          (L.compLeftContinuousBounded ℝ u.toBoundedContinuousFunction)
          fun t ↦ by
            change L (u (t + T)) = L (u t)
            rw [u.apply_add_period t]
      map_add' := fun u v ↦ ext fun t ↦ by
        change L ((u + v) t) = L (u t) + L (v t)
        simp
      map_smul' := fun c u ↦ ext fun t ↦ by
        change L ((c • u) t) = c • L (u t)
        simp }
    ‖L‖ fun u ↦ norm_le_of_forall_apply_le (by positivity) fun t ↦
      (L.le_opNorm (u t)).trans (mul_le_mul_of_nonneg_left (u.norm_apply_le t) (norm_nonneg L))

@[simp, grind =]
theorem compLeftL_apply (L : E →L[ℝ] F) (u : PeriodicC0Space T E) (t : ℝ) :
    compLeftL L u t = L (u t) := by rfl

theorem norm_compLeftL_le (L : E →L[ℝ] F) : ‖compLeftL (T := T) L‖ ≤ ‖L‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg L) _

private def shiftContinuousMap (θ : ℝ) : C(ℝ, ℝ) where
  toFun t := t - θ
  continuous_toFun := continuous_id.sub continuous_const

/-- Isometric translation operator `(phaseShiftL θ u) t = u (t - θ)` on `PeriodicC0Space T E`. -/
def phaseShiftL (θ : ℝ) : PeriodicC0Space T E →L[ℝ] PeriodicC0Space T E :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ofBoundedContinuousFunction
          (u.toBoundedContinuousFunction.compContinuous (shiftContinuousMap θ))
          fun t ↦ by
            simp only [BoundedContinuousFunction.coe_compContinuous, shiftContinuousMap,
              ContinuousMap.coe_mk, Function.comp_apply, toBoundedContinuousFunction_apply]
            rw [add_sub_right_comm, u.apply_add_period (t - θ)]
      map_add' := fun _ _ ↦ ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ext fun _ ↦ rfl }
    1 fun u ↦ by
      rw [one_mul]
      exact norm_le_of_forall_apply_le (norm_nonneg u) fun t ↦ u.norm_apply_le (t - θ)

@[simp, grind =]
theorem phaseShiftL_apply (θ : ℝ) (u : PeriodicC0Space T E) (t : ℝ) :
    phaseShiftL θ u t = u (t - θ) := by rfl

@[simp]
theorem phaseShiftL_phaseShiftL (θ₁ θ₂ : ℝ) (u : PeriodicC0Space T E) :
    phaseShiftL θ₁ (phaseShiftL θ₂ u) = phaseShiftL (θ₁ + θ₂) u := by
  ext t
  simp [sub_sub]

@[simp]
theorem phaseShiftL_zero :
    phaseShiftL (T := T) (E := E) 0 = ContinuousLinearMap.id ℝ _ := by
  ext u t
  simp

@[simp]
theorem phaseShiftL_period :
    phaseShiftL (T := T) (E := E) T = ContinuousLinearMap.id ℝ _ := by
  ext u t
  simp

/-- `phaseShiftL θ` is a linear isometry: `‖phaseShiftL θ u‖ = ‖u‖`. -/
@[simp]
theorem norm_phaseShiftL (θ : ℝ) (u : PeriodicC0Space T E) : ‖phaseShiftL θ u‖ = ‖u‖ := by
  have hle : ∀ (φ : ℝ) (v : PeriodicC0Space T E), ‖phaseShiftL φ v‖ ≤ ‖v‖ := fun φ v ↦
    ((phaseShiftL φ).le_opNorm v).trans
      (mul_le_of_le_one_left (norm_nonneg v) (LinearMap.mkContinuous_norm_le _ zero_le_one _))
  refine le_antisymm (hle θ u) ?_
  calc ‖u‖ = ‖phaseShiftL (-θ) (phaseShiftL θ u)‖ := by
        rw [phaseShiftL_phaseShiftL, neg_add_cancel, phaseShiftL_zero]
        rfl
    _ ≤ ‖phaseShiftL θ u‖ := hle (-θ) _

/-- Isometric reflection operator `(reflectL u) t = u (-t)` on `PeriodicC0Space T E`. -/
def reflectL : PeriodicC0Space T E →L[ℝ] PeriodicC0Space T E :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ofBoundedContinuousFunction
          (u.toBoundedContinuousFunction.compContinuous ⟨fun t : ℝ ↦ -t, continuous_neg⟩)
          fun t ↦ by
            simp only [BoundedContinuousFunction.coe_compContinuous, ContinuousMap.coe_mk,
              Function.comp_apply, toBoundedContinuousFunction_apply]
            rw [neg_add, ← sub_eq_add_neg, u.apply_sub_period (-t)]
      map_add' := fun _ _ ↦ ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ext fun _ ↦ rfl }
    1 fun u ↦ by
      rw [one_mul]
      exact norm_le_of_forall_apply_le (norm_nonneg u) fun t ↦ u.norm_apply_le (-t)

@[simp, grind =]
theorem reflectL_apply (u : PeriodicC0Space T E) (t : ℝ) : reflectL u t = u (-t) := by rfl

@[simp]
theorem reflectL_reflectL (u : PeriodicC0Space T E) : reflectL (reflectL u) = u := by
  ext t
  simp

/-- `reflectL` is a linear isometry: `‖reflectL u‖ = ‖u‖`. -/
@[simp]
theorem norm_reflectL (u : PeriodicC0Space T E) : ‖reflectL u‖ = ‖u‖ := by
  have hle (v : PeriodicC0Space T E) : ‖reflectL v‖ ≤ ‖v‖ :=
    ((reflectL (T := T) (E := E)).le_opNorm v).trans
      (mul_le_of_le_one_left (norm_nonneg v) (LinearMap.mkContinuous_norm_le _ zero_le_one _))
  exact le_antisymm (hle u) (by simpa only [reflectL_reflectL] using hle (reflectL u))

private def bilinearAux (B : E →L[ℝ] F →L[ℝ] G)
    (u : PeriodicC0Space T E) (v : PeriodicC0Space T F) : PeriodicC0Space T G :=
  ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup (fun t ↦ B (u t) (v t))
      (B.continuous₂.comp (u.continuous.prodMk v.continuous)) (‖B‖ * ‖u‖ * ‖v‖) fun t ↦
        (B.le_opNorm₂ (u t) (v t)).trans (by
          gcongr
          · exact u.norm_apply_le t
          · exact v.norm_apply_le t))
    fun t ↦ by
      change B (u (t + T)) (v (t + T)) = B (u t) (v t)
      rw [u.apply_add_period t, v.apply_add_period t]

private theorem bilinearAux_apply (B : E →L[ℝ] F →L[ℝ] G)
    (u : PeriodicC0Space T E) (v : PeriodicC0Space T F) (t : ℝ) :
    bilinearAux B u v t = B (u t) (v t) := rfl

/-- Pointwise bilinear pairing on `PeriodicC0Space`. -/
def bilinearComp (B : E →L[ℝ] F →L[ℝ] G) :
    PeriodicC0Space T E →L[ℝ] PeriodicC0Space T F →L[ℝ] PeriodicC0Space T G :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (bilinearAux B)
      (fun _ _ _ ↦ ext fun _ ↦ by simp [bilinearAux_apply])
      (fun _ _ _ ↦ ext fun _ ↦ by simp [bilinearAux_apply])
      (fun _ _ _ ↦ ext fun _ ↦ by simp [bilinearAux_apply])
      (fun _ _ _ ↦ ext fun _ ↦ by simp [bilinearAux_apply]))
    ‖B‖ fun u v ↦ norm_le_of_forall_apply_le (by positivity) fun t ↦
      (B.le_opNorm₂ (u t) (v t)).trans (by
        gcongr
        · exact u.norm_apply_le t
        · exact v.norm_apply_le t)

@[simp, grind =]
theorem bilinearComp_apply (B : E →L[ℝ] F →L[ℝ] G)
    (u : PeriodicC0Space T E) (v : PeriodicC0Space T F) (t : ℝ) :
    bilinearComp B u v t = B (u t) (v t) := by rfl

theorem norm_bilinearComp_le (B : E →L[ℝ] F →L[ℝ] G) :
    ‖bilinearComp (T := T) B‖ ≤ ‖B‖ :=
  LinearMap.mkContinuous₂_norm_le _ (norm_nonneg B) _

/-- Pointwise application of a continuous `T`-periodic operator family to a `T`-periodic curve. -/
def applyFamilyCLM :
    PeriodicC0Space T (E →L[ℝ] F) →L[ℝ] PeriodicC0Space T E →L[ℝ] PeriodicC0Space T F :=
  bilinearComp (ContinuousLinearMap.id ℝ (E →L[ℝ] F))

@[simp, grind =]
theorem applyFamilyCLM_apply (Φ : PeriodicC0Space T (E →L[ℝ] F)) (u : PeriodicC0Space T E)
    (t : ℝ) : applyFamilyCLM Φ u t = Φ t (u t) := by rfl

theorem norm_applyFamilyCLM_le_one :
    ‖applyFamilyCLM (T := T) (E := E) (F := F)‖ ≤ 1 :=
  (norm_bilinearComp_le _).trans ContinuousLinearMap.norm_id_le

end Operators

/-! ### 4. Period Integrals, Means, and Hilbert $L^2$ Pairing -/

section Integrals

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Period integral functional `u ↦ ∫ t in 0..T, u t` on `PeriodicC0Space T E`. -/
def periodIntegralL (hT : 0 < T) : PeriodicC0Space T E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ t in (0 : ℝ)..T, u t
      map_add' := fun u v ↦ by
        simpa only [add_apply] using
          intervalIntegral.integral_add (u.continuous.intervalIntegrable 0 T)
            (v.continuous.intervalIntegrable 0 T)
      map_smul' := fun c u ↦ by
        simpa only [smul_apply, RingHom.id_apply] using
          intervalIntegral.integral_smul c (u : ℝ → E) }
    T fun u ↦ by
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := T) (f := (u : ℝ → E)) (C := ‖u‖) fun t _ ↦ u.norm_apply_le t
      rwa [sub_zero, abs_of_pos hT, mul_comm] at hint

theorem periodIntegralL_def (hT : 0 < T) (u : PeriodicC0Space T E) :
    periodIntegralL hT u = ∫ t in (0 : ℝ)..T, u t := by rfl

theorem norm_periodIntegralL_le (hT : 0 < T) :
    ‖periodIntegralL (T := T) (E := E) hT‖ ≤ T :=
  LinearMap.mkContinuous_norm_le _ hT.le _

@[simp]
theorem periodIntegralL_const [CompleteSpace E] (hT : 0 < T) (a : E) :
    periodIntegralL hT (const a) = T • a := by
  rw [periodIntegralL_def]
  simp

@[simp]
theorem periodIntegralL_phaseShiftL (hT : 0 < T) (θ : ℝ) (u : PeriodicC0Space T E) :
    periodIntegralL hT (phaseShiftL θ u) = periodIntegralL hT u := by
  rw [periodIntegralL_def, periodIntegralL_def]
  have hsub := intervalIntegral.integral_comp_sub_right (u : ℝ → E) θ (a := 0) (b := T)
  rw [zero_sub, sub_eq_add_neg, add_comm T] at hsub
  simpa only [phaseShiftL_apply] using hsub.trans (by
    simpa only [zero_add] using u.periodic.intervalIntegral_add_eq (-θ) 0)

@[simp]
theorem periodIntegralL_reflectL (hT : 0 < T) (u : PeriodicC0Space T E) :
    periodIntegralL hT (reflectL u) = periodIntegralL hT u := by
  rw [periodIntegralL_def, periodIntegralL_def]
  have hneg := intervalIntegral.integral_comp_neg (u : ℝ → E) (a := 0) (b := T)
  have hper := u.periodic.intervalIntegral_add_eq (-T) 0
  rw [neg_zero] at hneg
  rw [neg_add_cancel, zero_add] at hper
  simpa only [reflectL_apply] using hneg.trans hper

/-- Period mean functional `u ↦ T⁻¹ • ∫ t in 0..T, u t` on `PeriodicC0Space T E`. -/
def periodMeanL (hT : 0 < T) : PeriodicC0Space T E →L[ℝ] E :=
  T⁻¹ • periodIntegralL hT

theorem periodMeanL_def (hT : 0 < T) (u : PeriodicC0Space T E) :
    periodMeanL hT u = T⁻¹ • ∫ t in (0 : ℝ)..T, u t := by rfl

theorem norm_periodMeanL_le_one (hT : 0 < T) :
    ‖periodMeanL (T := T) (E := E) hT‖ ≤ 1 := by
  rw [periodMeanL, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
  exact (mul_le_mul_of_nonneg_left (norm_periodIntegralL_le hT) (inv_nonneg.mpr hT.le)).trans_eq
    (inv_mul_cancel₀ hT.ne')

@[simp]
theorem periodMeanL_const [CompleteSpace E] (hT : 0 < T) (a : E) :
    periodMeanL hT (const a) = a := by
  rw [periodMeanL, _root_.smul_apply, periodIntegralL_const, inv_smul_smul₀ hT.ne']

@[simp]
theorem periodMeanL_phaseShiftL (hT : 0 < T) (θ : ℝ) (u : PeriodicC0Space T E) :
    periodMeanL hT (phaseShiftL θ u) = periodMeanL hT u := by
  simp [periodMeanL]

@[simp]
theorem periodMeanL_reflectL (hT : 0 < T) (u : PeriodicC0Space T E) :
    periodMeanL hT (reflectL u) = periodMeanL hT u := by
  simp [periodMeanL]

end Integrals

section InnerProduct

variable {T : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Continuous $L^2([0, T])$ inner product pairing `(u, v) ↦ ∫ t in 0..T, ⟪u t, v t⟫_ℝ` on
`PeriodicC0Space T H`. -/
def l2InnerCLM (hT : 0 < T) :
    PeriodicC0Space T H →L[ℝ] PeriodicC0Space T H →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v ↦ ∫ t in (0 : ℝ)..T, ⟪u t, v t⟫_ℝ)
      (fun u₁ u₂ v ↦ by
        have h1 : Continuous (fun t ↦ ⟪u₁ t, v t⟫_ℝ) := u₁.continuous.inner v.continuous
        have h2 : Continuous (fun t ↦ ⟪u₂ t, v t⟫_ℝ) := u₂.continuous.inner v.continuous
        simp_rw [add_apply, inner_add_left]
        exact intervalIntegral.integral_add (h1.intervalIntegrable 0 T)
          (h2.intervalIntegrable 0 T))
      (fun c u v ↦ by
        simp_rw [smul_apply, real_inner_smul_left]
        exact intervalIntegral.integral_const_mul c _)
      (fun u v₁ v₂ ↦ by
        have h1 : Continuous (fun t ↦ ⟪u t, v₁ t⟫_ℝ) := u.continuous.inner v₁.continuous
        have h2 : Continuous (fun t ↦ ⟪u t, v₂ t⟫_ℝ) := u.continuous.inner v₂.continuous
        simp_rw [add_apply, inner_add_right]
        exact intervalIntegral.integral_add (h1.intervalIntegrable 0 T)
          (h2.intervalIntegrable 0 T))
      (fun c u v ↦ by
        simp_rw [smul_apply, real_inner_smul_right]
        exact intervalIntegral.integral_const_mul c _))
    T fun u v ↦ by
      have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) T, ‖⟪u t, v t⟫_ℝ‖ ≤ ‖u‖ * ‖v‖ := fun t _ ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm (u t) (v t)).trans
          (mul_le_mul (u.norm_apply_le t) (v.norm_apply_le t) (norm_nonneg _) (norm_nonneg _))
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [sub_zero, abs_of_pos hT, Real.norm_eq_abs] at hint
      exact hint.trans_eq (by ring)

theorem l2InnerCLM_def (hT : 0 < T) (u v : PeriodicC0Space T H) :
    l2InnerCLM hT u v = ∫ t in (0 : ℝ)..T, ⟪u t, v t⟫_ℝ := by rfl

theorem norm_l2InnerCLM_le (hT : 0 < T) :
    ‖l2InnerCLM (T := T) (H := H) hT‖ ≤ T :=
  LinearMap.mkContinuous₂_norm_le _ hT.le _

theorem l2InnerCLM_symm (hT : 0 < T) (u v : PeriodicC0Space T H) :
    l2InnerCLM hT u v = l2InnerCLM hT v u := by
  simp_rw [l2InnerCLM_def, real_inner_comm]

theorem l2InnerCLM_self_pos_of_ne_zero (hT : 0 < T) {u : PeriodicC0Space T H} (hu : u ≠ 0) :
    0 < l2InnerCLM hT u u := by
  rw [l2InnerCLM_def]
  have hcont : Continuous fun t : ℝ ↦ ⟪u t, u t⟫_ℝ := u.continuous.inner u.continuous
  have hnonneg : ∀ t ∈ Set.Ioc (0 : ℝ) T, 0 ≤ ⟪u t, u t⟫_ℝ := fun _ _ ↦ real_inner_self_nonneg
  have hex : ∃ t₀ : ℝ, u t₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (ext h)
  obtain ⟨t₀, ht₀⟩ := hex
  set k : ℤ := ⌊t₀ / T⌋
  set s₀ : ℝ := t₀ - (k : ℝ) * T
  have hs0 : 0 ≤ s₀ := by linarith [(le_div_iff₀ hT).mp (Int.floor_le (t₀ / T))]
  have hs1 : s₀ ≤ T := by linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t₀ / T))]
  have hus₀ : u s₀ ≠ 0 := by
    have hper := u.periodic.int_mul k s₀
    rw [show s₀ + (k : ℝ) * T = t₀ by ring] at hper
    exact fun h ↦ ht₀ (hper.trans h)
  exact intervalIntegral.integral_pos hT hcont.continuousOn hnonneg
    ⟨s₀, ⟨hs0, hs1⟩, real_inner_self_pos.mpr hus₀⟩

end InnerProduct

/-! ### 5. Nemytskii Superposition Operators on `C_T^0(ℝ, E)` -/

section Superposition

variable {T : ℝ} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Nemytskii superposition operator `u ↦ G ∘ u` on `PeriodicC0Space T E` for continuous `G`. -/
def superposition (hT : 0 < T) (G : E → F) (hG : Continuous G) (u : PeriodicC0Space T E) :
    PeriodicC0Space T F :=
  ofPeriodicContinuous hT (fun t ↦ G (u t)) (hG.comp u.continuous) fun t ↦ by
    simp [u.apply_add_period t]

theorem superposition_def (hT : 0 < T) (G : E → F) (hG : Continuous G)
    (u : PeriodicC0Space T E) :
    superposition hT G hG u = ofPeriodicContinuous hT (fun t ↦ G (u t)) (hG.comp u.continuous)
      fun t ↦ by simp [u.apply_add_period t] := by rfl

@[simp, grind =]
theorem superposition_apply (hT : 0 < T) (G : E → F) (hG : Continuous G)
    (u : PeriodicC0Space T E) (t : ℝ) : superposition hT G hG u t = G (u t) := by rfl

private theorem continuousAt_of_pointwise_uniform {u₀ : PeriodicC0Space T E} {s : Set E}
    {δ : ℝ} (hδ : 0 < δ) (hs : ∀ t : ℝ, Metric.ball (u₀ t) δ ⊆ s)
    {G : E → F} (hGu : UniformContinuousOn G s)
    {N : PeriodicC0Space T E → PeriodicC0Space T F}
    (hN : ∀ u ∈ Metric.ball u₀ δ, ∀ t : ℝ, N u t = G (u t)) :
    ContinuousAt N u₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨η, hη, hηu⟩ := Metric.uniformContinuousOn_iff.1 hGu (ε / 2) (half_pos hε)
  refine ⟨min δ η, lt_min hδ hη, fun {u} hu ↦ ?_⟩
  rw [dist_eq_norm] at hu ⊢
  have huδ : u ∈ Metric.ball u₀ δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hu.trans_le (min_le_left _ _)
  have hle : ‖N u - N u₀‖ ≤ ε / 2 := norm_le_of_forall_apply_le (half_pos hε).le fun t ↦ by
    rw [sub_apply, hN u huδ t, hN u₀ (Metric.mem_ball_self hδ) t]
    have hxt : u t ∈ s := hs t (by
      rw [Metric.mem_ball, dist_eq_norm]
      exact ((u - u₀).norm_apply_le t).trans_lt (hu.trans_le (min_le_left _ _)))
    have hyt : u₀ t ∈ s := hs t (Metric.mem_ball_self hδ)
    have hdist : dist (u t) (u₀ t) < η := by
      rw [dist_eq_norm]
      exact ((u - u₀).norm_apply_le t).trans_lt (hu.trans_le (min_le_right _ _))
    rw [← dist_eq_norm]
    exact (hηu (u t) hxt (u₀ t) hyt hdist).le
  exact hle.trans_lt (half_lt_self hε)

/-- Continuity of `superposition hT G hG` at `u₀` when `G` is uniformly continuous on a set
containing a uniform `δ`-tube around `u₀`. -/
theorem continuousAt_superposition (hT : 0 < T) {u₀ : PeriodicC0Space T E} {s : Set E}
    {δ : ℝ} (hδ : 0 < δ) (hs : ∀ t : ℝ, Metric.ball (u₀ t) δ ⊆ s)
    {G : E → F} (hG : Continuous G) (hGu : UniformContinuousOn G s) :
    ContinuousAt (superposition hT G hG) u₀ :=
  continuousAt_of_pointwise_uniform hδ hs hGu fun _ _ _ ↦ rfl

private theorem hasStrictFDerivAt_of_pointwise_uniform {u₀ : PeriodicC0Space T E} {s : Set E}
    {δ : ℝ} (hδ : 0 < δ) (hs : ∀ t : ℝ, Metric.ball (u₀ t) δ ⊆ s)
    {G : E → F} {G' : E → (E →L[ℝ] F)}
    (hG' : ∀ x ∈ s, HasFDerivAt G (G' x) x)
    (hG'u : UniformContinuousOn G' s)
    {N : PeriodicC0Space T E → PeriodicC0Space T F}
    (hN : ∀ u ∈ Metric.ball u₀ δ, ∀ t : ℝ, N u t = G (u t))
    (Φ : PeriodicC0Space T (E →L[ℝ] F)) (hΦ : ∀ t : ℝ, Φ t = G' (u₀ t)) :
    HasStrictFDerivAt N (applyFamilyCLM Φ) u₀ := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨η, hη, hηu⟩ := Metric.uniformContinuousOn_iff.1 hG'u (ε / 2) (half_pos hε)
  refine Metric.eventually_nhds_iff.2 ⟨min δ η, lt_min hδ hη, fun {p} hp ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hp
  have hp1 : p.1 ∈ Metric.ball u₀ δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hp.1.trans_le (min_le_left _ _)
  have hp2 : p.2 ∈ Metric.ball u₀ δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hp.2.trans_le (min_le_left _ _)
  have hnorm : ‖N p.1 - N p.2 - applyFamilyCLM Φ (p.1 - p.2)‖ ≤ (ε / 2) * ‖p.1 - p.2‖ := by
    refine norm_le_of_forall_apply_le (mul_nonneg (half_pos hε).le (norm_nonneg _)) fun t ↦ ?_
    simp only [sub_apply, applyFamilyCLM_apply, hN p.1 hp1 t, hN p.2 hp2 t, hΦ t]
    set B : Set E := Metric.ball (u₀ t) (min δ η)
    have hBsub : B ⊆ s := (Metric.ball_subset_ball (min_le_left _ _)).trans (hs t)
    have hp1B : p.1 t ∈ B := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact ((p.1 - u₀).norm_apply_le t).trans_lt hp.1
    have hp2B : p.2 t ∈ B := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact ((p.2 - u₀).norm_apply_le t).trans_lt hp.2
    have hmvt := (convex_ball (u₀ t) (min δ η)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun x ↦ G x - G' (u₀ t) x) (f' := fun x ↦ G' x - G' (u₀ t))
      (fun x hx ↦ ((hG' x (hBsub hx)).sub (G' (u₀ t)).hasFDerivAt).hasFDerivWithinAt)
      (fun x hx ↦ by
        have hdist : dist x (u₀ t) < η := (Metric.mem_ball.1 hx).trans_le (min_le_right _ _)
        rw [← dist_eq_norm]
        exact (hηu x (hBsub hx) (u₀ t) (hs t (Metric.mem_ball_self hδ)) hdist).le)
      hp2B hp1B
    have hsub : (G (p.1 t) - G' (u₀ t) (p.1 t)) - (G (p.2 t) - G' (u₀ t) (p.2 t)) =
        G (p.1 t) - G (p.2 t) - G' (u₀ t) (p.1 t - p.2 t) := by
      rw [map_sub]
      abel
    rw [hsub] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left ((p.1 - p.2).norm_apply_le t) (half_pos hε).le)
  exact hnorm.trans (mul_le_mul_of_nonneg_right (half_lt_self hε).le (norm_nonneg _))

/-- Strict Fréchet differentiability of the Nemytskii superposition operator `u ↦ G ∘ u`
at `u₀` under uniform continuity of `G'` on a uniform `δ`-tube around `u₀`. -/
theorem hasStrictFDerivAt_superposition (hT : 0 < T) {u₀ : PeriodicC0Space T E} {s : Set E}
    {δ : ℝ} (hδ : 0 < δ) (hs : ∀ t : ℝ, Metric.ball (u₀ t) δ ⊆ s)
    {G : E → F} (hG : Continuous G) {G' : E → (E →L[ℝ] F)}
    (hG' : ∀ x ∈ s, HasFDerivAt G (G' x) x) (hG'u : UniformContinuousOn G' s)
    (Φ : PeriodicC0Space T (E →L[ℝ] F)) (hΦ : ∀ t : ℝ, Φ t = G' (u₀ t)) :
    HasStrictFDerivAt (superposition hT G hG) (applyFamilyCLM Φ) u₀ :=
  hasStrictFDerivAt_of_pointwise_uniform hδ hs hG' hG'u (fun _ _ _ ↦ rfl) Φ hΦ

private theorem uniformContinuousOn_zero_of_iteratedFDeriv {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {G : E → F'} {s : Set E}
    (h : UniformContinuousOn (iteratedFDeriv ℝ 0 G) s) : UniformContinuousOn G s := by
  have heq : G = (continuousMultilinearCurryFin0 ℝ E F') ∘ iteratedFDeriv ℝ 0 G := by
    funext x
    exact ((continuousMultilinearCurryFin0 ℝ E F').apply_symm_apply (G x)).symm
  rw [heq]
  exact (continuousMultilinearCurryFin0 ℝ E F').isometry.uniformContinuous.comp_uniformContinuousOn
    h

private theorem uniformContinuousOn_iteratedFDeriv_fderiv {G : E → F} {s : Set E} {k : ℕ}
    (h : UniformContinuousOn (iteratedFDeriv ℝ (k + 1) G) s) :
    UniformContinuousOn (iteratedFDeriv ℝ k (fderiv ℝ G)) s := by
  have heq : iteratedFDeriv ℝ k (fderiv ℝ G) =
      (continuousMultilinearCurryRightEquiv' ℝ k E F) ∘
        iteratedFDeriv ℝ (k + 1) G := by
    funext x
    have hcomp := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (n := k) (f := G) (x := x)
    dsimp only [Function.comp_def] at hcomp ⊢
    have hinv := congrArg (continuousMultilinearCurryRightEquiv' ℝ k E F) hcomp
    rw [LinearIsometryEquiv.apply_symm_apply] at hinv
    exact hinv.symm
  rw [heq]
  exact ((continuousMultilinearCurryRightEquiv' ℝ k E F).isometry.uniformContinuous)
    |>.comp_uniformContinuousOn h

private theorem continuousOn_of_pointwise_uniform {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {u₀ : PeriodicC0Space T E} {s : Set E} {δ : ℝ} (hδ : 0 < δ)
    (hsub : ∀ t : ℝ, Metric.ball (u₀ t) δ ⊆ s)
    {G : E → F'} (hGu : UniformContinuousOn G s)
    {N : PeriodicC0Space T E → PeriodicC0Space T F'}
    (hN : ∀ u ∈ Metric.ball u₀ δ, ∀ t : ℝ, N u t = G (u t)) :
    ContinuousOn N (Metric.ball u₀ (δ / 2)) := by
  refine continuousOn_iff_continuous_domRestrict.mpr
    (continuous_iff_continuousAt.mpr fun ⟨u, hu⟩ ↦ ?_)
  have hu_cont : ContinuousAt N u := by
    rw [Metric.mem_ball, dist_eq_norm] at hu
    have hsub_u : ∀ t : ℝ, Metric.ball (u t) (δ / 2) ⊆ s := fun t x hx ↦
      hsub t (by
        rw [Metric.mem_ball] at hx ⊢
        calc dist x (u₀ t) ≤ dist x (u t) + dist (u t) (u₀ t) := dist_triangle _ _ _
          _ < δ / 2 + δ / 2 := by
              refine add_lt_add hx ?_
              rw [dist_eq_norm]
              exact ((u - u₀).norm_apply_le t).trans_lt hu
          _ = δ := add_halves δ)
    have hN_u : ∀ v ∈ Metric.ball u (δ / 2), ∀ t : ℝ, N v t = G (v t) := fun v hv t ↦
      hN v (by
        rw [Metric.mem_ball] at hv ⊢
        rw [dist_eq_norm] at hv ⊢
        linarith [norm_sub_le_norm_sub_add_norm_sub v u u₀]) t
    exact continuousAt_of_pointwise_uniform (half_pos hδ) hsub_u hGu hN_u
  exact hu_cont.comp continuousAt_subtype_val

private theorem contDiffOn_succ_of_deriv {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {u₀ : PeriodicC0Space T E} {s : Set E} {δ : ℝ} (hδ : 0 < δ) (hs : IsOpen s)
    (hsub : ∀ t : ℝ, Metric.ball (u₀ t) δ ⊆ s)
    {G : E → F'} (m : ℕ) (hGc : ContDiffOn ℝ ((m + 1 : ℕ)) G s)
    (hGu' : UniformContinuousOn (fderiv ℝ G) s)
    {N : PeriodicC0Space T E → PeriodicC0Space T F'}
    (hN : ∀ u ∈ Metric.ball u₀ δ, ∀ t : ℝ, N u t = G (u t))
    {N' : PeriodicC0Space T E → PeriodicC0Space T (E →L[ℝ] F')}
    (hN'_eq : ∀ u ∈ Metric.ball u₀ δ, ∀ t : ℝ, N' u t = fderiv ℝ G (u t))
    (hN'_cd : ContDiffOn ℝ m N' (Metric.ball u₀ (δ / 2))) :
    ContDiffOn ℝ ((m + 1 : ℕ)) N (Metric.ball u₀ (δ / 2)) := by
  have hcd_iff := (contDiffOn_succ_iff_fderiv_of_isOpen hs (n := m) (f := G)).1 hGc
  have hderiv_pt : ∀ u ∈ Metric.ball u₀ (δ / 2),
      HasFDerivAt N (applyFamilyCLM (N' u)) u := by
    intro u hu
    have huδ : u ∈ Metric.ball u₀ δ :=
      Metric.ball_subset_ball (by linarith) hu
    rw [Metric.mem_ball, dist_eq_norm] at hu
    have hsub_u : ∀ t : ℝ, Metric.ball (u t) (δ / 2) ⊆ s := fun t x hx ↦
      hsub t (by
        rw [Metric.mem_ball] at hx ⊢
        calc dist x (u₀ t) ≤ dist x (u t) + dist (u t) (u₀ t) := dist_triangle _ _ _
          _ < δ / 2 + δ / 2 := by
              refine add_lt_add hx ?_
              rw [dist_eq_norm]
              exact ((u - u₀).norm_apply_le t).trans_lt hu
          _ = δ := add_halves δ)
    have hN_u : ∀ v ∈ Metric.ball u (δ / 2), ∀ t : ℝ, N v t = G (v t) := fun v hv t ↦
      hN v (by
        rw [Metric.mem_ball] at hv ⊢
        rw [dist_eq_norm] at hv ⊢
        linarith [norm_sub_le_norm_sub_add_norm_sub v u u₀]) t
    have hG'_u : ∀ x ∈ s, HasFDerivAt G (fderiv ℝ G x) x := fun x hx ↦
      (hcd_iff.1 x hx).differentiableAt (hs.mem_nhds hx) |>.hasFDerivAt
    exact (hasStrictFDerivAt_of_pointwise_uniform (half_pos hδ) hsub_u hG'_u
      hGu' hN_u (N' u) (hN'_eq u huδ)).hasFDerivAt
  have hdiffOn : DifferentiableOn ℝ N (Metric.ball u₀ (δ / 2)) :=
    fun u hu ↦ (hderiv_pt u hu).differentiableAt.differentiableWithinAt
  have hfderiv_eq : ContDiffOn ℝ m (fderiv ℝ N) (Metric.ball u₀ (δ / 2)) := by
    have hcomp : ContDiffOn ℝ m
        (fun u ↦ (applyFamilyCLM (T := T) (E := E) (F := F')) (N' u))
        (Metric.ball u₀ (δ / 2)) :=
      (applyFamilyCLM (T := T) (E := E) (F := F')).contDiff.fun_comp_contDiffOn hN'_cd
    exact hcomp.congr fun u hu ↦ (hderiv_pt u hu).fderiv
  rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
  exact ⟨hdiffOn, fun hm ↦ absurd hm WithTop.coe_ne_top, hfderiv_eq⟩

private theorem contDiffOn_of_pointwise_uniform_max {u₀ : PeriodicC0Space T E}
    (hT : 0 < T) (n : ℕ) :
    ∀ {F' : Type (max u_1 u_2)} [NormedAddCommGroup F'] [NormedSpace ℝ F']
      {s : Set E} {δ : ℝ}, 0 < δ → IsOpen s →
      (∀ t : ℝ, Metric.ball (u₀ t) δ ⊆ s) →
      ∀ {G : E → F'}, ContDiffOn ℝ n G s →
      (∀ k ≤ n, UniformContinuousOn (iteratedFDeriv ℝ k G) s) →
      ∀ {N : PeriodicC0Space T E → PeriodicC0Space T F'},
      (∀ u ∈ Metric.ball u₀ δ, ∀ t : ℝ, N u t = G (u t)) →
      ContDiffOn ℝ n N (Metric.ball u₀ (δ / 2)) := by
  induction n with
  | zero =>
    intro F' _ _ s δ hδ _ hsub G _ hGu N hN
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuousOn_of_pointwise_uniform hδ hsub
      (uniformContinuousOn_zero_of_iteratedFDeriv (hGu 0 (le_refl 0))) hN
  | succ m ih =>
    intro F' _ _ s δ hδ hs hsub G hGc hGu N hN
    classical
    have hcd_iff := (contDiffOn_succ_iff_fderiv_of_isOpen hs (n := m) (f := G)).1 hGc
    have hfderiv_cd : ContDiffOn ℝ m (fderiv ℝ G) s := hcd_iff.2.2
    have hfderiv_cont : ContinuousOn (fderiv ℝ G) s := hfderiv_cd.continuousOn
    let N' : PeriodicC0Space T E → PeriodicC0Space T (E →L[ℝ] F') := fun u ↦
      if h : ∀ t : ℝ, u t ∈ s then
        let hp : Function.Periodic (fun t ↦ fderiv ℝ G (u t)) T := fun t ↦ by
          dsimp only
          rw [u.apply_add_period t]
        ofPeriodicContinuous hT (fun t ↦ fderiv ℝ G (u t))
          (hfderiv_cont.comp_continuous u.continuous h) hp
      else 0
    have hN'_eq : ∀ u ∈ Metric.ball u₀ δ, ∀ t : ℝ, N' u t = fderiv ℝ G (u t) := by
      intro u hu t
      have hu_mem : ∀ r : ℝ, u r ∈ s := fun r ↦ hsub r (by
        rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
        exact ((u - u₀).norm_apply_le r).trans_lt hu)
      dsimp only [N']
      split_ifs
      exact ofPeriodicContinuous_apply hT _ _ _ t
    have hGu' : ∀ k ≤ m, UniformContinuousOn (iteratedFDeriv ℝ k (fderiv ℝ G)) s :=
      fun k hk ↦ uniformContinuousOn_iteratedFDeriv_fderiv
        (hGu (k + 1) (Nat.add_le_add_right hk 1))
    have hN'_cd : ContDiffOn ℝ m N' (Metric.ball u₀ (δ / 2)) :=
      ih hδ hs hsub hfderiv_cd hGu' hN'_eq
    exact contDiffOn_succ_of_deriv hδ hs hsub m hGc
      (uniformContinuousOn_zero_of_iteratedFDeriv (hGu' 0 (Nat.zero_le m))) hN hN'_eq hN'_cd

/-- Local $C^n$ regularity (`n : ℕ`) of the Nemytskii superposition operator `u ↦ G ∘ u`
around `u₀` when `G` is `ContDiffOn ℝ n G s` and its iterated derivatives up to order `n` are
uniformly continuous on `s` containing a uniform `δ`-tube around `u₀`. -/
theorem contDiffOn_superposition_of_uniform (hT : 0 < T) (n : ℕ) {u₀ : PeriodicC0Space T E}
    {s : Set E} {δ : ℝ} (hδ : 0 < δ) (hs : ∀ t : ℝ, Metric.ball (u₀ t) δ ⊆ s)
    {G : E → F} (hG : Continuous G) (hGc : ContDiffOn ℝ n G s)
    (hGu : ∀ k ≤ n, UniformContinuousOn (iteratedFDeriv ℝ k G) s) :
    ContDiffOn ℝ n (superposition hT G hG) (Metric.ball u₀ (δ / 2)) := by
  let s' : Set E := ⋃ t : ℝ, Metric.ball (u₀ t) δ
  have hs'_open : IsOpen s' := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hs'_sub : s' ⊆ s := Set.iUnion_subset hs
  have hsub' : ∀ t : ℝ, Metric.ball (u₀ t) δ ⊆ s' := fun t ↦
    Set.subset_iUnion (fun r : ℝ ↦ Metric.ball (u₀ r) δ) t
  cases n with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuousOn_of_pointwise_uniform hδ hsub'
      ((uniformContinuousOn_zero_of_iteratedFDeriv (hGu 0 (le_refl 0))).mono hs'_sub)
      fun _ _ _ ↦ rfl
  | succ m =>
    classical
    have hGc' : ContDiffOn ℝ ((m + 1 : ℕ)) G s' := hGc.mono hs'_sub
    have hGu' : ∀ k ≤ m + 1, UniformContinuousOn (iteratedFDeriv ℝ k G) s' :=
      fun k hk ↦ (hGu k hk).mono hs'_sub
    have hcd_iff := (contDiffOn_succ_iff_fderiv_of_isOpen hs'_open (n := m) (f := G)).1 hGc'
    have hfderiv_cd : ContDiffOn ℝ m (fderiv ℝ G) s' := hcd_iff.2.2
    have hfderiv_cont : ContinuousOn (fderiv ℝ G) s' := hfderiv_cd.continuousOn
    let N' : PeriodicC0Space T E → PeriodicC0Space T (E →L[ℝ] F) := fun u ↦
      if h : ∀ t : ℝ, u t ∈ s' then
        let hp : Function.Periodic (fun t ↦ fderiv ℝ G (u t)) T := fun t ↦ by
          dsimp only
          rw [u.apply_add_period t]
        ofPeriodicContinuous hT (fun t ↦ fderiv ℝ G (u t))
          (hfderiv_cont.comp_continuous u.continuous h) hp
      else 0
    have hN'_eq : ∀ u ∈ Metric.ball u₀ δ, ∀ t : ℝ, N' u t = fderiv ℝ G (u t) := by
      intro u hu t
      have hu_mem : ∀ r : ℝ, u r ∈ s' := fun r ↦ hsub' r (by
        rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
        exact ((u - u₀).norm_apply_le r).trans_lt hu)
      dsimp only [N']
      split_ifs
      exact ofPeriodicContinuous_apply hT _ _ _ t
    have hGu'_deriv : ∀ k ≤ m, UniformContinuousOn (iteratedFDeriv ℝ k (fderiv ℝ G)) s' :=
      fun k hk ↦ uniformContinuousOn_iteratedFDeriv_fderiv
        (hGu' (k + 1) (Nat.add_le_add_right hk 1))
    have hN'_cd : ContDiffOn ℝ m N' (Metric.ball u₀ (δ / 2)) :=
      contDiffOn_of_pointwise_uniform_max hT m hδ hs'_open hsub' hfderiv_cd hGu'_deriv hN'_eq
    exact contDiffOn_succ_of_deriv hδ hs'_open hsub' m hGc'
      (uniformContinuousOn_zero_of_iteratedFDeriv (hGu'_deriv 0 (Nat.zero_le m)))
      (fun _ _ _ ↦ rfl) hN'_eq hN'_cd

/-- On a proper real Banach/normed space `E` (in particular any finite-dimensional space),
every `ContDiff ℝ n G` map (`n : ℕ∞`) induces a globally `ContDiff ℝ n` superposition operator
`superposition hT G hG : PeriodicC0Space T E → PeriodicC0Space T F`. -/
theorem contDiff_superposition (hT : 0 < T) [ProperSpace E] {n : ℕ∞}
    {G : E → F} (hG : ContDiff ℝ n G) :
    ContDiff ℝ n (superposition hT G hG.continuous) := by
  have hfin : ∀ m : ℕ, (m : ℕ∞) ≤ n →
      ContDiff ℝ m (superposition hT G hG.continuous) := by
    intro m hm
    rw [contDiff_iff_contDiffAt]
    intro u₀
    have hGm : ContDiff ℝ m G := hG.of_le (by exact_mod_cast hm)
    set R : ℝ := ‖u₀‖ + 2
    have hs_sub : ∀ t : ℝ, Metric.ball (u₀ t) 1 ⊆ Metric.ball (0 : E) R := fun t x hx ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hx
      calc ‖x‖ = ‖(x - u₀ t) + u₀ t‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - u₀ t‖ + ‖u₀ t‖ := norm_add_le _ _
        _ < 1 + ‖u₀‖ := add_lt_add_of_lt_of_le hx (u₀.norm_apply_le t)
        _ < R := by linarith
    have hGu : ∀ k ≤ m, UniformContinuousOn (iteratedFDeriv ℝ k G) (Metric.ball (0 : E) R) := by
      intro k hk
      have hkc : Continuous (iteratedFDeriv ℝ k G) :=
        hGm.continuous_iteratedFDeriv (by exact_mod_cast hk)
      exact (isCompact_closedBall (0 : E) R |>.uniformContinuousOn_of_continuous
        hkc.continuousOn).mono Metric.ball_subset_closedBall
    have hcd := contDiffOn_superposition_of_uniform hT m zero_lt_one hs_sub hG.continuous
      hGm.contDiffOn hGu
    exact hcd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
  rcases eq_or_ne n ⊤ with rfl | hn
  · exact contDiff_infty.mpr fun m ↦ hfin m le_top
  · obtain ⟨m, rfl⟩ := WithTop.ne_top_iff_exists.mp hn
    exact hfin m le_rfl

/-- On a proper domain space `E`, if `ContDiff ℝ 1 G`, then `superposition hT G hG.continuous`
is everywhere strictly Fréchet differentiable with derivative
`h ↦ (t ↦ fderiv ℝ G (u₀ t) (h t))`. -/
theorem hasStrictFDerivAt_superposition_of_contDiff (hT : 0 < T) [ProperSpace E]
    {G : E → F} (hG : ContDiff ℝ 1 G) (u₀ : PeriodicC0Space T E) :
    HasStrictFDerivAt (superposition hT G hG.continuous)
      (applyFamilyCLM (superposition hT (fderiv ℝ G) (hG.continuous_fderiv one_ne_zero) u₀))
      u₀ := by
  set R : ℝ := ‖u₀‖ + 2
  have hs_sub : ∀ t : ℝ, Metric.ball (u₀ t) 1 ⊆ Metric.ball (0 : E) R := fun t x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hx
    calc ‖x‖ = ‖(x - u₀ t) + u₀ t‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - u₀ t‖ + ‖u₀ t‖ := norm_add_le _ _
      _ < 1 + ‖u₀‖ := add_lt_add_of_lt_of_le hx (u₀.norm_apply_le t)
      _ < R := by linarith
  have hG'u : UniformContinuousOn (fderiv ℝ G) (Metric.ball (0 : E) R) :=
    (isCompact_closedBall (0 : E) R |>.uniformContinuousOn_of_continuous
      (hG.continuous_fderiv one_ne_zero).continuousOn).mono Metric.ball_subset_closedBall
  exact hasStrictFDerivAt_superposition hT zero_lt_one hs_sub hG.continuous
    (fun x _ ↦ (hG.differentiable one_ne_zero x).hasFDerivAt) hG'u _ fun _ ↦ rfl

end Superposition

end PeriodicC0Space

end PaperLib.PeriodicContDiff
