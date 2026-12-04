/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Weakly Continuous Paths and Weak Convergence in Bochner `Lp` Spaces

This module develops the locally convex space `NormedSpace.WeaklyContinuousPath K E` of weakly
continuous maps from a topological space `K` into a real seminormed or normed space `E`, together
with its specialization `NormedSpace.WeaklyContinuousOnIcc T E` on a compact interval `[0, T]`
and weak convergence `NormedSpace.TendstoWeakLp` in Bochner spaces `MeasureTheory.Lp E p μ`.

When `K` is compact, the family of seminorms
`p_φ(f) = ‖t ↦ φ(f t)‖_{C(K, ℝ)} = ⨆ t : K, |φ(f t)|` indexed by `φ ∈ StrongDual ℝ E` endows
`WeaklyContinuousPath K E` with a locally convex topology of uniform weak convergence on `K`.
This topology is Hausdorff whenever `E` is a normed space (by the Hahn--Banach theorem), makes
the canonical inclusion `C(K, E) → WeaklyContinuousPath K E` continuous, and makes pointwise
evaluation into `WeakSpace ℝ E` continuous. For Bochner spaces `Lp E p μ` (`1 ≤ p`), weak
convergence is characterized via `WeakSpace ℝ (Lp E p μ)` and, when `p = 2` and the target is a
real Hilbert space, via inner-product pairings `TendstoWeakLpPairing` using the Riesz
representation theorem.

## Main declarations

* `NormedSpace.WeaklyContinuousPath`, `NormedSpace.WeaklyContinuousPath.continuous_comp_dual`,
  `NormedSpace.WeaklyContinuousPath.continuous_toWeakSpace`,
  `NormedSpace.WeaklyContinuousPath.continuous_toWeakSpace_iff`,
  `NormedSpace.WeaklyContinuousPath.ofContinuousToWeakSpace`,
  `NormedSpace.WeaklyContinuousPath.equivContinuousWeakSpace`
* `NormedSpace.WeaklyContinuousPath.const`,
  `NormedSpace.WeaklyContinuousPath.ofContinuousMap`,
  `NormedSpace.WeaklyContinuousPath.injective_ofContinuousMap`,
  `NormedSpace.WeaklyContinuousPath.eval`,
  `NormedSpace.WeaklyContinuousPath.pairEval`
* `NormedSpace.WeaklyContinuousPath.dualSeminorm`,
  `NormedSpace.WeaklyContinuousPath.dualSeminorm_eq_iSup`,
  `NormedSpace.WeaklyContinuousPath.dualSeminormFamily`,
  `NormedSpace.WeaklyContinuousPath.withSeminorms_dualSeminormFamily`,
  `NormedSpace.WeaklyContinuousPath.t2Space_weaklyContinuousPath`,
  `NormedSpace.WeaklyContinuousPath.tendsto_iff_forall_dual`,
  `NormedSpace.WeaklyContinuousPath.continuous_pairEval`,
  `NormedSpace.WeaklyContinuousPath.continuous_ofContinuousMap`,
  `NormedSpace.WeaklyContinuousPath.continuous_eval_weakSpace`
* `NormedSpace.WeaklyContinuousOnIcc`
* `NormedSpace.TendstoWeakLp`,
  `NormedSpace.tendstoWeakLp_iff_tendsto_toWeakSpace`,
  `NormedSpace.TendstoWeakLp.of_tendsto`,
  `NormedSpace.TendstoWeakLp.unique`,
  `NormedSpace.TendstoWeakLpPairing`,
  `NormedSpace.tendstoWeakLp_two_iff_pairing`,
  `NormedSpace.TendstoWeakLpPairing.of_tendsto`
* Non-degenerate witnesses: `NormedSpace.WeaklyContinuousPath.parabolaPath`,
  `NormedSpace.WeaklyContinuousPath.dualSeminorm_parabolaPath_proj_zero`,
  `NormedSpace.WeaklyContinuousPath.dualSeminorm_parabolaPath_proj_one`,
  `NormedSpace.WeaklyContinuousPath.approxParabolaPath`,
  `NormedSpace.WeaklyContinuousPath.tendsto_approxParabolaPath`,
  `NormedSpace.WeaklyContinuousPath.unitIntervalStepFun`,
  `NormedSpace.WeaklyContinuousPath.not_weaklyContinuous_unitIntervalStepFun`
-/

open scoped Topology ENNReal InnerProductSpace
open Filter MeasureTheory

public section
noncomputable section

namespace NormedSpace

/-- A weakly continuous path from a topological space `K` into a real seminormed space `E`:
a map `f : K → E` whose composition `t ↦ φ (f t)` with every continuous linear functional
`φ : StrongDual ℝ E` is continuous. -/
structure WeaklyContinuousPath (K : Type*) [TopologicalSpace K]
    (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying function `K → E`. -/
  toFun : K → E
  /-- Composition with every continuous linear functional is continuous. -/
  continuous_comp_dual' : ∀ φ : StrongDual ℝ E, Continuous (fun t ↦ φ (toFun t))

namespace WeaklyContinuousPath

section Basic

variable {K : Type*} [TopologicalSpace K]
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- `FunLike` instance viewing a weakly continuous path as a function `K → E`. -/
instance instFunLike : FunLike (WeaklyContinuousPath K E) K E where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

@[simp]
theorem mk_apply (f : K → E) (hf : ∀ φ : StrongDual ℝ E, Continuous (fun t ↦ φ (f t))) (t : K) :
    (⟨f, hf⟩ : WeaklyContinuousPath K E) t = f t := by rfl

/-- Extensionality for weakly continuous paths: two paths are equal if they agree pointwise. -/
@[ext]
theorem ext {f g : WeaklyContinuousPath K E} (h : ∀ t, f t = g t) : f = g :=
  DFunLike.ext f g h

/-- Composition of a weakly continuous path with any continuous linear functional is continuous. -/
theorem continuous_comp_dual (f : WeaklyContinuousPath K E) (φ : StrongDual ℝ E) :
    Continuous (fun t ↦ φ (f t)) :=
  f.continuous_comp_dual' φ

/-- A map `f : K → E` is continuous into `WeakSpace ℝ E` if and only if `t ↦ φ (f t)` is
continuous for every `φ : StrongDual ℝ E`. -/
theorem continuous_toWeakSpace_iff {f : K → E} :
    Continuous (fun t ↦ toWeakSpace ℝ E (f t)) ↔
      ∀ φ : StrongDual ℝ E, Continuous (fun t ↦ φ (f t)) := by
  constructor
  · intro hf φ
    exact (WeakBilin.eval_continuous (B := (topDualPairing ℝ E).flip) φ).comp hf
  · intro hf
    exact WeakBilin.continuous_of_continuous_eval (B := (topDualPairing ℝ E).flip) hf

/-- Every weakly continuous path is continuous when viewed as a map into `WeakSpace ℝ E`. -/
theorem continuous_toWeakSpace (f : WeaklyContinuousPath K E) :
    Continuous (fun t ↦ toWeakSpace ℝ E (f t)) :=
  continuous_toWeakSpace_iff.mpr f.continuous_comp_dual

/-- Constructs a weakly continuous path from a map continuous into `WeakSpace ℝ E`. -/
def ofContinuousToWeakSpace (f : K → E)
    (hf : Continuous (fun t ↦ toWeakSpace ℝ E (f t))) : WeaklyContinuousPath K E where
  toFun := f
  continuous_comp_dual' := continuous_toWeakSpace_iff.mp hf

theorem ofContinuousToWeakSpace_def (f : K → E)
    (hf : Continuous (fun t ↦ toWeakSpace ℝ E (f t))) :
    ofContinuousToWeakSpace f hf = ⟨f, continuous_toWeakSpace_iff.mp hf⟩ := by rfl

@[simp]
theorem ofContinuousToWeakSpace_apply (f : K → E)
    (hf : Continuous (fun t ↦ toWeakSpace ℝ E (f t))) (t : K) :
    ofContinuousToWeakSpace f hf t = f t := by rfl

/-- Views a weakly continuous path as a continuous map `C(K, WeakSpace ℝ E)`. -/
def toWeakContinuousMap (f : WeaklyContinuousPath K E) : C(K, WeakSpace ℝ E) where
  toFun t := toWeakSpace ℝ E (f t)
  continuous_toFun := f.continuous_toWeakSpace

theorem toWeakContinuousMap_def (f : WeaklyContinuousPath K E) :
    f.toWeakContinuousMap = ⟨fun t ↦ toWeakSpace ℝ E (f t), f.continuous_toWeakSpace⟩ := by rfl

@[simp]
theorem toWeakContinuousMap_apply (f : WeaklyContinuousPath K E) (t : K) :
    f.toWeakContinuousMap t = toWeakSpace ℝ E (f t) := by rfl

/-- Zero weakly continuous path. -/
instance instZero : Zero (WeaklyContinuousPath K E) where
  zero := ⟨fun _ ↦ 0, fun _ ↦ continuous_const⟩

/-- Pointwise addition of weakly continuous paths. -/
instance instAdd : Add (WeaklyContinuousPath K E) where
  add f g := ⟨fun t ↦ f t + g t, fun φ ↦ by
    have h : (fun t ↦ φ (f t + g t)) = fun t ↦ φ (f t) + φ (g t) := by
      funext t; exact map_add φ (f t) (g t)
    rw [h]
    exact (f.continuous_comp_dual φ).add (g.continuous_comp_dual φ)⟩

/-- Pointwise negation of a weakly continuous path. -/
instance instNeg : Neg (WeaklyContinuousPath K E) where
  neg f := ⟨fun t ↦ -f t, fun φ ↦ by
    have h : (fun t ↦ φ (-f t)) = fun t ↦ -φ (f t) := by
      funext t; exact map_neg φ (f t)
    rw [h]
    exact (f.continuous_comp_dual φ).neg⟩

/-- Pointwise subtraction of weakly continuous paths. -/
instance instSub : Sub (WeaklyContinuousPath K E) where
  sub f g := ⟨fun t ↦ f t - g t, fun φ ↦ by
    have h : (fun t ↦ φ (f t - g t)) = fun t ↦ φ (f t) - φ (g t) := by
      funext t; exact map_sub φ (f t) (g t)
    rw [h]
    exact (f.continuous_comp_dual φ).sub (g.continuous_comp_dual φ)⟩

/-- Pointwise real scalar multiplication on weakly continuous paths. -/
instance instSMul : SMul ℝ (WeaklyContinuousPath K E) where
  smul c f := ⟨fun t ↦ c • f t, fun φ ↦ by
    have h : (fun t ↦ φ (c • f t)) = fun t ↦ c • φ (f t) := by
      funext t; exact map_smul φ c (f t)
    rw [h]
    exact (f.continuous_comp_dual φ).const_smul c⟩

/-- Pointwise natural-number scalar multiplication on weakly continuous paths. -/
instance instNSMul : SMul ℕ (WeaklyContinuousPath K E) where
  smul n f := ⟨fun t ↦ n • f t, fun φ ↦ by
    have h : (fun t ↦ φ (n • f t)) = fun t ↦ n • φ (f t) := by
      funext t; exact map_nsmul φ n (f t)
    rw [h]
    exact (f.continuous_comp_dual φ).const_smul n⟩

/-- Pointwise integer scalar multiplication on weakly continuous paths. -/
instance instZSMul : SMul ℤ (WeaklyContinuousPath K E) where
  smul n f := ⟨fun t ↦ n • f t, fun φ ↦ by
    have h : (fun t ↦ φ (n • f t)) = fun t ↦ n • φ (f t) := by
      funext t; exact map_zsmul φ n (f t)
    rw [h]
    exact (f.continuous_comp_dual φ).const_smul n⟩

@[simp]
theorem zero_apply (t : K) : (0 : WeaklyContinuousPath K E) t = 0 := by rfl

@[simp]
theorem add_apply (f g : WeaklyContinuousPath K E) (t : K) : (f + g) t = f t + g t := by rfl

@[simp]
theorem neg_apply (f : WeaklyContinuousPath K E) (t : K) : (-f) t = -f t := by rfl

@[simp]
theorem sub_apply (f g : WeaklyContinuousPath K E) (t : K) : (f - g) t = f t - g t := by rfl

@[simp]
theorem smul_apply (c : ℝ) (f : WeaklyContinuousPath K E) (t : K) : (c • f) t = c • f t := by rfl

@[simp]
theorem nsmul_apply (n : ℕ) (f : WeaklyContinuousPath K E) (t : K) : (n • f) t = n • f t := by rfl

@[simp]
theorem zsmul_apply (n : ℤ) (f : WeaklyContinuousPath K E) (t : K) : (n • f) t = n • f t := by rfl

/-- Additive commutative group structure on weakly continuous paths via pointwise operations. -/
instance instAddCommGroup : AddCommGroup (WeaklyContinuousPath K E) :=
  DFunLike.coe_injective.addCommGroup DFunLike.coe
    (by funext t; exact zero_apply t)
    (fun f g ↦ by funext t; exact add_apply f g t)
    (fun f ↦ by funext t; exact neg_apply f t)
    (fun f g ↦ by funext t; exact sub_apply f g t)
    (fun f n ↦ by funext t; exact nsmul_apply n f t)
    (fun f n ↦ by funext t; exact zsmul_apply n f t)

/-- Real vector space structure on weakly continuous paths via pointwise operations. -/
instance instModule : Module ℝ (WeaklyContinuousPath K E) :=
  DFunLike.coe_injective.module ℝ
    { toFun := DFunLike.coe
      map_zero' := by funext t; exact zero_apply t
      map_add' := fun f g ↦ by funext t; exact add_apply f g t }
    (fun c f ↦ by funext t; exact smul_apply c f t)

/-- The canonical linear equivalence between `WeaklyContinuousPath K E` and
`C(K, WeakSpace ℝ E)`. -/
def equivContinuousWeakSpace : WeaklyContinuousPath K E ≃ₗ[ℝ] C(K, WeakSpace ℝ E) where
  toFun := toWeakContinuousMap
  invFun g := ofContinuousToWeakSpace (fun t ↦ (toWeakSpace ℝ E).symm (g t)) (by
    simpa only [LinearEquiv.apply_symm_apply] using g.continuous)
  left_inv f := by
    ext t
    rw [ofContinuousToWeakSpace_apply, toWeakContinuousMap_apply]
    exact (toWeakSpace ℝ E).symm_apply_apply (f t)
  right_inv g := by
    ext t
    rw [toWeakContinuousMap_apply, ofContinuousToWeakSpace_apply]
    exact (toWeakSpace ℝ E).apply_symm_apply (g t)
  map_add' f g := by
    ext t
    rw [toWeakContinuousMap_apply, add_apply, ContinuousMap.add_apply,
      toWeakContinuousMap_apply, toWeakContinuousMap_apply]
    exact map_add (toWeakSpace ℝ E) (f t) (g t)
  map_smul' c f := by
    ext t
    rw [toWeakContinuousMap_apply, smul_apply, RingHom.id_apply, ContinuousMap.smul_apply,
      toWeakContinuousMap_apply]
    exact map_smul (toWeakSpace ℝ E) c (f t)

theorem equivContinuousWeakSpace_def (f : WeaklyContinuousPath K E) :
    equivContinuousWeakSpace f = f.toWeakContinuousMap := by rfl

@[simp]
theorem equivContinuousWeakSpace_apply (f : WeaklyContinuousPath K E) (t : K) :
    equivContinuousWeakSpace f t = toWeakSpace ℝ E (f t) := by rfl

@[simp]
theorem equivContinuousWeakSpace_symm_apply (g : C(K, WeakSpace ℝ E)) (t : K) :
    equivContinuousWeakSpace.symm g t = (toWeakSpace ℝ E).symm (g t) := by rfl

/-- The constant weakly continuous path taking the value `x : E` everywhere. -/
def const (x : E) : WeaklyContinuousPath K E where
  toFun _ := x
  continuous_comp_dual' _ := continuous_const

theorem const_def (x : E) :
    const (K := K) x = ⟨fun _ ↦ x, fun _ ↦ continuous_const⟩ := by rfl

@[simp]
theorem const_apply (x : E) (t : K) : const (K := K) x t = x := by rfl

/-- Canonical real-linear inclusion of strongly continuous paths `C(K, E)` into
`WeaklyContinuousPath K E`. -/
def ofContinuousMap : C(K, E) →ₗ[ℝ] WeaklyContinuousPath K E where
  toFun f := ⟨f, fun φ ↦ φ.continuous.comp f.continuous⟩
  map_add' f g := by
    ext t
    rw [add_apply, mk_apply, mk_apply, mk_apply, ContinuousMap.add_apply]
  map_smul' c f := by
    ext t
    rw [RingHom.id_apply, smul_apply, mk_apply, mk_apply, ContinuousMap.smul_apply]

theorem ofContinuousMap_def (f : C(K, E)) :
    ofContinuousMap f = ⟨f, fun φ ↦ φ.continuous.comp f.continuous⟩ := by rfl

@[simp]
theorem ofContinuousMap_apply (f : C(K, E)) (t : K) : ofContinuousMap f t = f t := by rfl

/-- The canonical inclusion `C(K, E) →ₗ[ℝ] WeaklyContinuousPath K E` is injective. -/
theorem injective_ofContinuousMap : Function.Injective (ofContinuousMap (K := K) (E := E)) := by
  intro f g h
  ext t
  exact DFunLike.congr_fun h t

/-- Pointwise evaluation `f ↦ f t` as a real-linear map `WeaklyContinuousPath K E →ₗ[ℝ] E`. -/
def eval (t : K) : WeaklyContinuousPath K E →ₗ[ℝ] E where
  toFun f := f t
  map_add' f g := add_apply f g t
  map_smul' c f := smul_apply c f t

theorem eval_def (t : K) : (eval (K := K) (E := E) t : WeaklyContinuousPath K E → E) =
    fun f ↦ f t := by rfl

@[simp]
theorem eval_apply (t : K) (f : WeaklyContinuousPath K E) : eval t f = f t := by rfl

/-- Pairing a weakly continuous path with a continuous linear functional `φ : StrongDual ℝ E`
produces a real-valued continuous function `C(K, ℝ)`. -/
def pairEval (φ : StrongDual ℝ E) : WeaklyContinuousPath K E →ₗ[ℝ] C(K, ℝ) where
  toFun f := ⟨fun t ↦ φ (f t), f.continuous_comp_dual φ⟩
  map_add' f g := by
    ext t
    rw [ContinuousMap.coe_mk, ContinuousMap.add_apply, ContinuousMap.coe_mk,
      ContinuousMap.coe_mk, add_apply]
    exact map_add φ (f t) (g t)
  map_smul' c f := by
    ext t
    rw [ContinuousMap.coe_mk, RingHom.id_apply, ContinuousMap.smul_apply,
      ContinuousMap.coe_mk, smul_apply]
    exact map_smul φ c (f t)

theorem pairEval_def (φ : StrongDual ℝ E) (f : WeaklyContinuousPath K E) :
    pairEval φ f = ⟨fun t ↦ φ (f t), f.continuous_comp_dual φ⟩ := by rfl

@[simp]
theorem pairEval_apply (φ : StrongDual ℝ E) (f : WeaklyContinuousPath K E) (t : K) :
    pairEval φ f t = φ (f t) := by rfl

end Basic

section LocallyConvexTopology

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The uniform-on-`K` seminorm `f ↦ ‖t ↦ φ (f t)‖_{C(K, ℝ)}` associated to a continuous linear
functional `φ : StrongDual ℝ E`. -/
def dualSeminorm (φ : StrongDual ℝ E) : Seminorm ℝ (WeaklyContinuousPath K E) :=
  (normSeminorm ℝ C(K, ℝ)).comp (pairEval φ)

theorem dualSeminorm_def (φ : StrongDual ℝ E) :
    dualSeminorm (K := K) (E := E) φ = (normSeminorm ℝ C(K, ℝ)).comp (pairEval φ) := by rfl

@[simp]
theorem dualSeminorm_apply (φ : StrongDual ℝ E) (f : WeaklyContinuousPath K E) :
    dualSeminorm φ f = ‖pairEval φ f‖ := by rfl

/-- Explicit supremum formula for `dualSeminorm`: on a compact space `K`,
`dualSeminorm φ f = ⨆ t : K, |φ (f t)|`. -/
theorem dualSeminorm_eq_iSup (φ : StrongDual ℝ E) (f : WeaklyContinuousPath K E) :
    dualSeminorm φ f = ⨆ t : K, |φ (f t)| := by
  rw [dualSeminorm_apply, ContinuousMap.norm_eq_iSup_norm]
  simp only [pairEval_apply, Real.norm_eq_abs]

/-- Pointwise absolute value bound from `dualSeminorm`. -/
theorem abs_apply_le_dualSeminorm (φ : StrongDual ℝ E) (f : WeaklyContinuousPath K E) (t : K) :
    |φ (f t)| ≤ dualSeminorm φ f := by
  simpa only [dualSeminorm_apply, pairEval_apply, Real.norm_eq_abs] using
    ContinuousMap.norm_coe_le_norm (pairEval φ f) t

/-- Uniform bound characterization for `dualSeminorm`. -/
theorem dualSeminorm_le_iff (φ : StrongDual ℝ E) (f : WeaklyContinuousPath K E)
    {C : ℝ} (hC : 0 ≤ C) :
    dualSeminorm φ f ≤ C ↔ ∀ t : K, |φ (f t)| ≤ C := by
  rw [dualSeminorm_apply, ContinuousMap.norm_le _ hC]
  simp only [pairEval_apply, Real.norm_eq_abs]

/-- For a strongly continuous path `f : C(K, E)`, the dual seminorm satisfies
`dualSeminorm φ (ofContinuousMap f) ≤ ‖φ‖ * ‖f‖`. -/
theorem dualSeminorm_ofContinuousMap_le (φ : StrongDual ℝ E) (f : C(K, E)) :
    dualSeminorm φ (ofContinuousMap f) ≤ ‖φ‖ * ‖f‖ := by
  rw [dualSeminorm_le_iff _ _ (mul_nonneg (norm_nonneg φ) (norm_nonneg f))]
  intro t
  calc
    |φ (ofContinuousMap f t)| = ‖φ (f t)‖ := by rw [ofContinuousMap_apply, Real.norm_eq_abs]
    _ ≤ ‖φ‖ * ‖f t‖ := φ.le_opNorm (f t)
    _ ≤ ‖φ‖ * ‖f‖ :=
      mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f t) (norm_nonneg φ)

/-- The defining family of seminorms `{dualSeminorm φ | φ : StrongDual ℝ E}` on
`WeaklyContinuousPath K E`. -/
def dualSeminormFamily :
    SeminormFamily ℝ (WeaklyContinuousPath K E) (StrongDual ℝ E) :=
  fun φ ↦ dualSeminorm φ

theorem dualSeminormFamily_def :
    dualSeminormFamily (K := K) (E := E) = fun φ ↦ dualSeminorm φ := by rfl

@[simp]
theorem dualSeminormFamily_apply (φ : StrongDual ℝ E) :
    dualSeminormFamily (K := K) (E := E) φ = dualSeminorm φ := by rfl

/-- The locally convex topology of uniform weak convergence on `WeaklyContinuousPath K E`,
induced by `dualSeminormFamily`. -/
instance instTopologicalSpace : TopologicalSpace (WeaklyContinuousPath K E) :=
  (dualSeminormFamily (K := K) (E := E)).moduleFilterBasis.topology

/-- The topology on `WeaklyContinuousPath K E` is defined by `dualSeminormFamily`. -/
theorem withSeminorms_dualSeminormFamily :
    WithSeminorms (dualSeminormFamily (K := K) (E := E)) := by
  exact ⟨rfl⟩

/-- `WeaklyContinuousPath K E` is a topological additive group under the topology of uniform
weak convergence. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (WeaklyContinuousPath K E) :=
  withSeminorms_dualSeminormFamily.isTopologicalAddGroup

/-- Real scalar multiplication is continuous on `WeaklyContinuousPath K E`. -/
instance instContinuousSMul : ContinuousSMul ℝ (WeaklyContinuousPath K E) :=
  withSeminorms_dualSeminormFamily.continuousSMul

/-- `WeaklyContinuousPath K E` is a locally convex real topological vector space. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (WeaklyContinuousPath K E) :=
  withSeminorms_dualSeminormFamily.toLocallyConvexSpace

/-- A filter on `WeaklyContinuousPath K E` converges to `f` if and only if for every
`φ : StrongDual ℝ E`, the paired continuous functions `pairEval φ (u i)` converge uniformly on
`K` (i.e., in `C(K, ℝ)`) to `pairEval φ f`. -/
theorem tendsto_iff_forall_dual {ι : Type*} {l : Filter ι}
    {u : ι → WeaklyContinuousPath K E} {f : WeaklyContinuousPath K E} :
    Tendsto u l (𝓝 f) ↔
      ∀ φ : StrongDual ℝ E, Tendsto (fun i ↦ pairEval φ (u i)) l (𝓝 (pairEval φ f)) := by
  rw [withSeminorms_dualSeminormFamily.tendsto_nhds u f]
  constructor
  · intro h φ
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h φ ε hε] with i hi
    simpa only [dualSeminormFamily_apply, dualSeminorm_apply, map_sub, dist_eq_norm] using hi
  · intro h φ ε hε
    have hφ := (Metric.tendsto_nhds.mp (h φ)) ε hε
    filter_upwards [hφ] with i hi
    simpa only [dualSeminormFamily_apply, dualSeminorm_apply, map_sub, dist_eq_norm] using hi

/-- Pairing with a fixed continuous linear functional `φ : StrongDual ℝ E` is continuous from
`WeaklyContinuousPath K E` into `C(K, ℝ)`. -/
theorem continuous_pairEval (φ : StrongDual ℝ E) :
    Continuous (pairEval (K := K) (E := E) φ) := by
  refine withSeminorms_dualSeminormFamily.continuous_of_isBounded (norm_withSeminorms ℝ C(K, ℝ))
    (pairEval φ) ?_
  intro _
  refine ⟨{φ}, 1, ?_⟩
  intro f
  simp only [Seminorm.comp_apply, coe_normSeminorm, one_smul,
    Finset.sup_singleton, dualSeminormFamily_apply, dualSeminorm_apply, le_refl]

/-- The canonical inclusion `ofContinuousMap : C(K, E) →ₗ[ℝ] WeaklyContinuousPath K E` is
continuous: strong uniform convergence implies uniform weak convergence. -/
theorem continuous_ofContinuousMap :
    Continuous (ofContinuousMap (K := K) (E := E)) := by
  refine (norm_withSeminorms ℝ C(K, E)).continuous_of_isBounded withSeminorms_dualSeminormFamily
    ofContinuousMap ?_
  intro φ
  refine ⟨{()}, ‖φ‖₊, ?_⟩
  intro f
  simpa only [Seminorm.comp_apply, dualSeminormFamily_apply, _root_.smul_apply,
    Finset.sup_singleton, coe_normSeminorm, NNReal.smul_def, smul_eq_mul, coe_nnNorm] using
    dualSeminorm_ofContinuousMap_le φ f

/-- Pointwise evaluation at `t : K` is continuous from `WeaklyContinuousPath K E` into
`WeakSpace ℝ E`. -/
theorem continuous_eval_weakSpace (t : K) :
    Continuous (fun f : WeaklyContinuousPath K E ↦ toWeakSpace ℝ E (f t)) := by
  refine WeakBilin.continuous_of_continuous_eval (B := (topDualPairing ℝ E).flip) fun φ ↦ ?_
  change Continuous ((fun g : C(K, ℝ) ↦ g t) ∘ pairEval φ)
  exact (continuous_eval_const t).comp (continuous_pairEval φ)

/-- Uniform weak convergence on `K` implies pointwise weak convergence at every `t : K`. -/
theorem tendsto_eval_weakSpace_of_tendsto {ι : Type*} {l : Filter ι}
    {u : ι → WeaklyContinuousPath K E} {f : WeaklyContinuousPath K E}
    (h : Tendsto u l (𝓝 f)) (t : K) :
    Tendsto (fun i ↦ toWeakSpace ℝ E (u i t)) l (𝓝 (toWeakSpace ℝ E (f t))) :=
  ((continuous_eval_weakSpace t).tendsto f).comp h

end LocallyConvexTopology

section Hausdorff

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- When `E` is a normed space and `K` is compact, `WeaklyContinuousPath K E` is Hausdorff
(by Hahn--Banach separation of points). -/
theorem t2Space_weaklyContinuousPath : T2Space (WeaklyContinuousPath K E) := by
  have _ : T1Space (WeaklyContinuousPath K E) := by
    refine withSeminorms_dualSeminormFamily.T1_of_separating fun f hf ↦ ?_
    have hex : ∃ t : K, f t ≠ 0 := by
      by_contra h
      push Not at h
      exact hf (ext fun t ↦ by rw [zero_apply]; exact h t)
    obtain ⟨t, ht⟩ := hex
    obtain ⟨φ, _, hφ⟩ := exists_dual_vector ℝ (f t) (norm_ne_zero_iff.mpr ht)
    refine ⟨φ, ?_⟩
    have hpos : 0 < dualSeminorm φ f := by
      calc
        0 < ‖f t‖ := norm_pos_iff.mpr ht
        _ = |φ (f t)| := by
          rw [hφ, RCLike.ofReal_real_eq_id, id_eq, abs_of_nonneg (norm_nonneg (f t))]
        _ ≤ dualSeminorm φ f := abs_apply_le_dualSeminorm φ f t
    exact ne_of_gt hpos
  exact inferInstance

/-- Hausdorff instance for `WeaklyContinuousPath K E` when `K` is compact and `E` is normed. -/
instance instT2Space : T2Space (WeaklyContinuousPath K E) :=
  t2Space_weaklyContinuousPath

end Hausdorff

end WeaklyContinuousPath

/-- Weakly continuous paths on the compact interval `[0, T]` with values in a real seminormed space
`E`. -/
abbrev WeaklyContinuousOnIcc (T : ℝ) (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :=
  WeaklyContinuousPath (Set.Icc (0 : ℝ) T) E

section WeakLp

variable {α : Type*} [MeasurableSpace α]

/-- Weak convergence in the Bochner space `Lp E p μ` (`1 ≤ p`): every continuous linear
functional `ψ : StrongDual ℝ (Lp E p μ)` satisfies `ψ (u i) → ψ v` along the filter `l`. -/
def TendstoWeakLp (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (l : Filter ι) (u : ι → Lp E p μ) (v : Lp E p μ) : Prop :=
  ∀ ψ : StrongDual ℝ (Lp E p μ), Tendsto (fun i ↦ ψ (u i)) l (𝓝 (ψ v))

theorem tendstoWeakLp_def (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (l : Filter ι) (u : ι → Lp E p μ) (v : Lp E p μ) :
    TendstoWeakLp μ p l u v =
      ∀ ψ : StrongDual ℝ (Lp E p μ), Tendsto (fun i ↦ ψ (u i)) l (𝓝 (ψ v)) := by rfl

theorem tendstoWeakLp_iff (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (l : Filter ι) (u : ι → Lp E p μ) (v : Lp E p μ) :
    TendstoWeakLp μ p l u v ↔
      ∀ ψ : StrongDual ℝ (Lp E p μ), Tendsto (fun i ↦ ψ (u i)) l (𝓝 (ψ v)) := by
  exact Iff.rfl

/-- Weak convergence in `Lp E p μ` is equivalent to topological convergence in
`WeakSpace ℝ (Lp E p μ)`. -/
theorem tendstoWeakLp_iff_tendsto_toWeakSpace (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (l : Filter ι) (u : ι → Lp E p μ) (v : Lp E p μ) :
    TendstoWeakLp μ p l u v ↔
      Tendsto (fun i ↦ toWeakSpace ℝ (Lp E p μ) (u i)) l
        (𝓝 (toWeakSpace ℝ (Lp E p μ) v)) := by
  have hinj : Function.Injective (topDualPairing ℝ (Lp E p μ)).flip := by
    intro x y hxy
    by_contra hne
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨ψ, _, hψ⟩ := exists_dual_vector ℝ (x - y) (norm_ne_zero_iff.mpr hsub)
    have heq : ψ x = ψ y := DFunLike.congr_fun hxy ψ
    have hzero : ψ (x - y) = 0 := by rw [map_sub, heq, sub_self]
    rw [hψ, RCLike.ofReal_real_eq_id, id_eq] at hzero
    exact norm_ne_zero_iff.mpr hsub hzero
  have h := WeakBilin.tendsto_iff_forall_eval_tendsto (B := (topDualPairing ℝ (Lp E p μ)).flip)
    hinj (l := l) (f := fun i ↦ toWeakSpace ℝ (Lp E p μ) (u i))
    (x := toWeakSpace ℝ (Lp E p μ) v)
  rw [tendstoWeakLp_iff]
  exact h.symm

/-- Strong (norm) convergence in `Lp E p μ` implies weak convergence `TendstoWeakLp`. -/
theorem TendstoWeakLp.of_tendsto {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {l : Filter ι} {u : ι → Lp E p μ} {v : Lp E p μ}
    (h : Tendsto u l (𝓝 v)) : TendstoWeakLp μ p l u v := by
  rw [tendstoWeakLp_iff]
  exact fun ψ ↦ (ψ.continuous.tendsto v).comp h

/-- Weak limits in `Lp E p μ` along a nontrivial filter are unique. -/
theorem TendstoWeakLp.unique {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {l : Filter ι} [NeBot l] {u : ι → Lp E p μ} {v w : Lp E p μ}
    (hv : TendstoWeakLp μ p l u v) (hw : TendstoWeakLp μ p l u w) : v = w := by
  have hv' := (tendstoWeakLp_iff_tendsto_toWeakSpace μ p l u v).mp hv
  have hw' := (tendstoWeakLp_iff_tendsto_toWeakSpace μ p l u w).mp hw
  exact (toWeakSpace ℝ (Lp E p μ)).injective (tendsto_nhds_unique hv' hw')

/-- Weak convergence in `Lp E p μ` is preserved under addition. -/
theorem TendstoWeakLp.add {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {l : Filter ι} {u₁ u₂ : ι → Lp E p μ} {v₁ v₂ : Lp E p μ}
    (h₁ : TendstoWeakLp μ p l u₁ v₁) (h₂ : TendstoWeakLp μ p l u₂ v₂) :
    TendstoWeakLp μ p l (fun i ↦ u₁ i + u₂ i) (v₁ + v₂) := by
  rw [tendstoWeakLp_iff] at h₁ h₂ ⊢
  intro ψ
  simpa only [map_add] using (h₁ ψ).add (h₂ ψ)

/-- Weak convergence in `Lp E p μ` is preserved under real scalar multiplication. -/
theorem TendstoWeakLp.smul {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {l : Filter ι} {u : ι → Lp E p μ} {v : Lp E p μ}
    (c : ℝ) (h : TendstoWeakLp μ p l u v) :
    TendstoWeakLp μ p l (fun i ↦ c • u i) (c • v) := by
  rw [tendstoWeakLp_iff] at h ⊢
  intro ψ
  simpa only [map_smul] using (h ψ).const_smul c

/-- Explicit inner-product pairing formulation of weak convergence in the Bochner Hilbert space
`Lp H 2 μ`: for every `φ : Lp H 2 μ`, `⟪φ, u i⟫_ℝ → ⟪φ, v⟫_ℝ` along `l`. -/
def TendstoWeakLpPairing (μ : Measure α)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} (l : Filter ι) (u : ι → Lp H 2 μ) (v : Lp H 2 μ) : Prop :=
  ∀ φ : Lp H 2 μ, Tendsto (fun i ↦ ⟪φ, u i⟫_ℝ) l (𝓝 ⟪φ, v⟫_ℝ)

theorem tendstoWeakLpPairing_def (μ : Measure α)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} (l : Filter ι) (u : ι → Lp H 2 μ) (v : Lp H 2 μ) :
    TendstoWeakLpPairing μ l u v =
      ∀ φ : Lp H 2 μ, Tendsto (fun i ↦ ⟪φ, u i⟫_ℝ) l (𝓝 ⟪φ, v⟫_ℝ) := by rfl

theorem tendstoWeakLpPairing_iff (μ : Measure α)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} (l : Filter ι) (u : ι → Lp H 2 μ) (v : Lp H 2 μ) :
    TendstoWeakLpPairing μ l u v ↔
      ∀ φ : Lp H 2 μ, Tendsto (fun i ↦ ⟪φ, u i⟫_ℝ) l (𝓝 ⟪φ, v⟫_ℝ) := by
  exact Iff.rfl

/-- By the Riesz representation theorem on the real Hilbert space `Lp H 2 μ`, weak convergence
`TendstoWeakLp μ 2` is equivalent to convergence of all `L²`-inner-product pairings
`TendstoWeakLpPairing`. -/
theorem tendstoWeakLp_two_iff_pairing (μ : Measure α)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : Type*} (l : Filter ι) (u : ι → Lp H 2 μ) (v : Lp H 2 μ) :
    TendstoWeakLp μ 2 l u v ↔ TendstoWeakLpPairing μ l u v := by
  rw [tendstoWeakLp_iff, tendstoWeakLpPairing_iff]
  constructor
  · intro h φ
    simpa only [InnerProductSpace.toDual_apply_apply] using
      h (InnerProductSpace.toDual ℝ (Lp H 2 μ) φ)
  · intro h ψ
    let φ : Lp H 2 μ := (InnerProductSpace.toDual ℝ (Lp H 2 μ)).symm ψ
    have hψ : ∀ x : Lp H 2 μ, ψ x = ⟪φ, x⟫_ℝ := fun x ↦ by
      simpa only [φ, InnerProductSpace.toDual_apply_apply] using
        DFunLike.congr_fun ((InnerProductSpace.toDual ℝ (Lp H 2 μ)).apply_symm_apply ψ).symm x
    simpa only [hψ] using h φ

/-- Strong (norm) convergence in `Lp H 2 μ` implies weak `L²` inner-product convergence. -/
theorem TendstoWeakLpPairing.of_tendsto {μ : Measure α}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} {l : Filter ι} {u : ι → Lp H 2 μ} {v : Lp H 2 μ}
    (h : Tendsto u l (𝓝 v)) : TendstoWeakLpPairing μ l u v := by
  rw [tendstoWeakLpPairing_iff]
  intro φ
  simpa only [Function.comp_def, innerSL_apply_apply] using
    ((innerSL ℝ φ).continuous.tendsto v).comp h

end WeakLp

namespace WeaklyContinuousPath

section Witnesses

private theorem continuous_parabola_aux :
    Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(t : ℝ), (t : ℝ) ^ 2]) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact continuous_subtype_val
  · exact continuous_subtype_val.pow 2

/-- Concrete non-constant weakly continuous path `t ↦ (t, t²)` on `[0, 1]` into `ℝ²`. -/
def parabolaPath : WeaklyContinuousOnIcc 1 (EuclideanSpace ℝ (Fin 2)) :=
  ofContinuousMap
    ⟨fun t ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(t : ℝ), (t : ℝ) ^ 2],
      continuous_parabola_aux⟩

theorem parabolaPath_def (t : Set.Icc (0 : ℝ) 1) :
    parabolaPath t = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(t : ℝ), (t : ℝ) ^ 2] := by rfl

@[simp]
theorem parabolaPath_apply_zero (t : Set.Icc (0 : ℝ) 1) :
    parabolaPath t 0 = (t : ℝ) := by rfl

@[simp]
theorem parabolaPath_apply_one (t : Set.Icc (0 : ℝ) 1) :
    parabolaPath t 1 = (t : ℝ) ^ 2 := by rfl

/-- The first-coordinate dual seminorm of `parabolaPath` on `[0, 1]` equals `1`. -/
theorem dualSeminorm_parabolaPath_proj_zero :
    dualSeminorm (EuclideanSpace.proj (0 : Fin 2)) parabolaPath = 1 := by
  apply le_antisymm
  · rw [dualSeminorm_le_iff _ _ zero_le_one]
    intro t
    have h0 : 0 ≤ (t : ℝ) := t.2.1
    have h1 : (t : ℝ) ≤ 1 := t.2.2
    have hval : EuclideanSpace.proj (0 : Fin 2) (parabolaPath t) = (t : ℝ) := by
      exact parabolaPath_apply_zero t
    rw [hval, abs_of_nonneg h0]
    exact h1
  · have hmem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have h := abs_apply_le_dualSeminorm (EuclideanSpace.proj (0 : Fin 2)) parabolaPath ⟨1, hmem⟩
    have hval : EuclideanSpace.proj (0 : Fin 2) (parabolaPath ⟨1, hmem⟩) = 1 := by
      exact parabolaPath_apply_zero ⟨1, hmem⟩
    rw [hval, abs_one] at h
    exact h

/-- The second-coordinate dual seminorm of `parabolaPath` on `[0, 1]` equals `1`. -/
theorem dualSeminorm_parabolaPath_proj_one :
    dualSeminorm (EuclideanSpace.proj (1 : Fin 2)) parabolaPath = 1 := by
  apply le_antisymm
  · rw [dualSeminorm_le_iff _ _ zero_le_one]
    intro t
    have h0 : 0 ≤ (t : ℝ) := t.2.1
    have h1 : (t : ℝ) ≤ 1 := t.2.2
    have hsq0 : 0 ≤ (t : ℝ) ^ 2 := sq_nonneg (t : ℝ)
    have hsq1 : (t : ℝ) ^ 2 ≤ 1 := by nlinarith
    have hval : EuclideanSpace.proj (1 : Fin 2) (parabolaPath t) = (t : ℝ) ^ 2 := by
      exact parabolaPath_apply_one t
    rw [hval, abs_of_nonneg hsq0]
    exact hsq1
  · have hmem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have h := abs_apply_le_dualSeminorm (EuclideanSpace.proj (1 : Fin 2)) parabolaPath ⟨1, hmem⟩
    have hval : EuclideanSpace.proj (1 : Fin 2) (parabolaPath ⟨1, hmem⟩) = 1 := by
      change (parabolaPath ⟨1, hmem⟩) 1 = 1
      rw [parabolaPath_apply_one, one_pow]
    rw [hval, abs_one] at h
    exact h

/-- Approximating sequence `f_n(t) = (1 + 1/(n+1)) • (t, t²)` in `WeaklyContinuousOnIcc 1 ℝ²`. -/
def approxParabolaPath (n : ℕ) : WeaklyContinuousOnIcc 1 (EuclideanSpace ℝ (Fin 2)) :=
  (1 + ((n : ℝ) + 1)⁻¹) • parabolaPath

theorem approxParabolaPath_def (n : ℕ) :
    approxParabolaPath n = (1 + ((n : ℝ) + 1)⁻¹) • parabolaPath := by rfl

@[simp]
theorem approxParabolaPath_apply (n : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    approxParabolaPath n t = (1 + ((n : ℝ) + 1)⁻¹) • parabolaPath t := by
  rw [approxParabolaPath_def, smul_apply]

/-- The approximating sequence `approxParabolaPath n` converges to `parabolaPath` in the
locally convex topology of uniform weak convergence on `[0, 1]`. -/
theorem tendsto_approxParabolaPath :
    Tendsto approxParabolaPath atTop (𝓝 parabolaPath) := by
  have hscalar : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 : ℝ)) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  have hfun : approxParabolaPath = fun n : ℕ ↦ (1 + ((n : ℝ) + 1)⁻¹) • parabolaPath := by
    funext n
    exact approxParabolaPath_def n
  rw [hfun]
  simpa only [one_smul] using hscalar.smul (tendsto_const_nhds (x := parabolaPath))

/-- A discontinuous step function on `[0, 1]` jumping from `0` to `1` at `1 / 2`. -/
def unitIntervalStepFun (t : Set.Icc (0 : ℝ) 1) : ℝ :=
  if (t : ℝ) < 1 / 2 then 0 else 1

theorem unitIntervalStepFun_def :
    unitIntervalStepFun = fun t : Set.Icc (0 : ℝ) 1 ↦ if (t : ℝ) < 1 / 2 then 0 else 1 := by rfl

@[simp]
theorem unitIntervalStepFun_apply (t : Set.Icc (0 : ℝ) 1) :
    unitIntervalStepFun t = if (t : ℝ) < 1 / 2 then 0 else 1 := by rfl

/-- Negative witness: `unitIntervalStepFun` is not weakly continuous, because pairing with the
identity functional `ContinuousLinearMap.id ℝ ℝ` yields a discontinuous real function. -/
theorem not_weaklyContinuous_unitIntervalStepFun :
    ¬ ∀ φ : StrongDual ℝ ℝ, Continuous (fun t ↦ φ (unitIntervalStepFun t)) := by
  intro h
  have hcont : Continuous unitIntervalStepFun := by
    simpa only [ContinuousLinearMap.id_apply] using h (ContinuousLinearMap.id ℝ ℝ)
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hseq : ∀ n : ℕ, (1 / 2 : ℝ) - (2 * ((n : ℝ) + 1))⁻¹ ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hinv : (2 * ((n : ℝ) + 1))⁻¹ ≤ 1 / 2 := by
      rw [one_div, inv_le_inv₀ (by positivity) two_pos]
      linarith
    constructor <;> linarith [inv_pos.mpr (show (0 : ℝ) < 2 * ((n : ℝ) + 1) by positivity)]
  let x : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦ ⟨1 / 2 - (2 * ((n : ℝ) + 1))⁻¹, hseq n⟩
  have hx : Tendsto x atTop (𝓝 ⟨1 / 2, hhalf⟩) := by
    rw [tendsto_subtype_rng]
    have h0 : Tendsto (fun n : ℕ ↦ (2 * ((n : ℝ) + 1))⁻¹) atTop (𝓝 (0 : ℝ)) := by
      have hmul : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop two_pos
      exact tendsto_inv_atTop_zero.comp hmul
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  have hval : Tendsto (fun n ↦ unitIntervalStepFun (x n)) atTop
      (𝓝 (unitIntervalStepFun ⟨1 / 2, hhalf⟩)) :=
    (hcont.tendsto ⟨1 / 2, hhalf⟩).comp hx
  have hzero : (fun n ↦ unitIntervalStepFun (x n)) = fun _ ↦ (0 : ℝ) := by
    funext n
    have hlt : (x n : ℝ) < 1 / 2 := by
      have hpos : (0 : ℝ) < (2 * ((n : ℝ) + 1))⁻¹ := by positivity
      dsimp [x]
      linarith
    rw [unitIntervalStepFun_apply, ite_eq_left_iff]
    intro hnot
    exact (hnot hlt).elim
  have hone : unitIntervalStepFun ⟨1 / 2, hhalf⟩ = 1 := by
    rw [unitIntervalStepFun_apply, ite_eq_right_iff]
    intro hlt
    exact (lt_irrefl (1 / 2 : ℝ) hlt).elim
  rw [hzero, hone] at hval
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hval)

/-- Equivalent negative witness: `unitIntervalStepFun` is not continuous into `WeakSpace ℝ ℝ`. -/
theorem not_continuous_toWeakSpace_unitIntervalStepFun :
    ¬ Continuous (fun t ↦ toWeakSpace ℝ ℝ (unitIntervalStepFun t)) := by
  rw [continuous_toWeakSpace_iff]
  exact not_weaklyContinuous_unitIntervalStepFun

end Witnesses

end WeaklyContinuousPath

end NormedSpace
