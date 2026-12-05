/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.Nonlocal
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Calculus.UniformLimitsDeriv
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.Linear
import TauCeti.Analysis.ODE.SecondOrder

/-!
# Bond-Based Peridynamics: $\mathcal{C}_b^1$ Spaces, Dispersion, and Well-Posedness

This module develops foundational Banach-space, spectral-dispersion, moving-horizon calculus, and
global Cauchy well-posedness infrastructure for linear bond-based peridynamics:

1. **The Banach space $\mathcal{C}_b^1(E)$ (`TauCeti.PDE.BoundedC1`)**: bounded $C^1$ scalar
   fields on a real normed space `E` with bounded continuous Fréchet derivative, equipped with the
   norm `‖u‖ = max ‖u‖_∞ ‖Du‖_∞`, an explicit `LinearIsometryEquiv` onto the closed derivative-graph
   subspace of `(E →ᵇ ℝ) × (E →ᵇ (E →L[ℝ] ℝ))` via `TauCeti.isClosed_setOf_hasFDerivAt`,
   `CompleteSpace`, and a 1D constructor `BoundedC1.ofReal`.
2. **1D bond-based peridynamic operators and dispersion relation**: global and finite-horizon 1D
   bond-based peridynamic operators `peridynamicOp` and `horizonPeridynamicOp`, bridge
   `peridynamicOp_eq_nonlocalOperator` to `TauCeti.PDE.nonlocalOperator`, indicator reduction
   `horizonPeridynamicOp_eq_peridynamicOp_indicator`, dispersion modulus `peridynamicModulus` and
   angular frequency `peridynamicDispersionFreq`, cosine plane-wave eigenvalue identity
   `peridynamicOp_cos_eq`, and bounded linear operators `peridynamicCLM` and
   `horizonPeridynamicCLM` on `BoundedC1 ℝ` valid for all $L^1$ micromodulus kernels (including
   non-differentiable V-shaped and tent kernels).
3. **Global $C^\infty$ / $C^2([0, T], X)$ well-posedness**: `existsUnique_secondOrderODE_banach`
   for second-order linear evolution equations $u''(t) = A u(t)$ on any real Banach space `X` via
   `ContinuousLinearMap.flow` and `TauCeti.max_norm_le_exp_of_second_order`, specialized to
   `peridynamic_cauchy_wellposed_cb1` and `horizonPeridynamic_cauchy_wellposed_cb1`.
4. **Exact Leibniz rule for horizon differentiation**: `hasDerivAt_horizonPeridynamicOp_param` and
   `hasDerivAt_horizonPeridynamicOp` differentiating finite-horizon peridynamic integrals with
   respect to the horizon radius $\delta \in \mathbb{R}$.
5. **2D polar bond-based peridynamic operator and sine-mode eigenvalue identity**:
   `peridynamicPolarOp2D` and `peridynamicPolarOp2D_sin_mode`, together with concrete dispersion,
   non-differentiable tent-kernel, moving-horizon Leibniz, and 2D polar sine-mode witnesses.

## Main declarations

* `TauCeti.PDE.BoundedC1`, `TauCeti.PDE.BoundedC1.jetSubmodule`,
  `TauCeti.PDE.BoundedC1.toJetSubmoduleEquiv`, `TauCeti.PDE.BoundedC1.norm_def`,
  `TauCeti.PDE.BoundedC1.abs_apply_le_norm`, `TauCeti.PDE.BoundedC1.norm_fderiv_apply_le_norm`,
  `TauCeti.PDE.BoundedC1.contDiff_one`, `TauCeti.PDE.BoundedC1.ofReal`.
* `TauCeti.PDE.peridynamicOp`, `TauCeti.PDE.horizonPeridynamicOp`,
  `TauCeti.PDE.peridynamicOp_eq_nonlocalOperator`,
  `TauCeti.PDE.horizonPeridynamicOp_eq_peridynamicOp_indicator`,
  `TauCeti.PDE.peridynamicModulus`, `TauCeti.PDE.peridynamicDispersionFreq`,
  `TauCeti.PDE.peridynamicModulus_zero`, `TauCeti.PDE.peridynamicModulus_neg`,
  `TauCeti.PDE.peridynamicModulus_nonneg`, `TauCeti.PDE.peridynamicOp_cos_eq`,
  `TauCeti.PDE.peridynamicCLM`, `TauCeti.PDE.norm_peridynamicCLM_le`,
  `TauCeti.PDE.norm_peridynamicCLM_le_abs`, `TauCeti.PDE.horizonPeridynamicCLM`,
  `TauCeti.PDE.norm_horizonPeridynamicCLM_le`.
* `TauCeti.PDE.existsUnique_secondOrderODE_banach`,
  `TauCeti.PDE.peridynamic_cauchy_wellposed_cb1`,
  `TauCeti.PDE.horizonPeridynamic_cauchy_wellposed_cb1`.
* `TauCeti.PDE.hasDerivAt_horizonPeridynamicOp_param`,
  `TauCeti.PDE.hasDerivAt_horizonPeridynamicOp`,
  `TauCeti.PDE.hasDerivAt_horizonPeridynamicOp_of_nonneg`.
* `TauCeti.PDE.peridynamicPolarOp2D`, `TauCeti.PDE.peridynamicPolarOp2D_sin_mode`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ContDiff

/-! ### 1. The Banach space `BoundedC1 E` ($\mathcal{C}_b^1(E)$) -/

/-- The space $\mathcal{C}_b^1(E)$ of bounded $C^1$ real-valued functions on a real normed space
`E` whose Fréchet derivative is also bounded and continuous on `E`. -/
structure BoundedC1 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying bounded continuous function. -/
  toBoundedContinuousFunction : E →ᵇ ℝ
  /-- The bounded continuous Fréchet derivative field. -/
  derivMap : E →ᵇ (E →L[ℝ] ℝ)
  /-- Pointwise Fréchet differentiability witness `HasFDerivAt f (Df x) x`. -/
  hasFDerivAt : ∀ x : E, HasFDerivAt toBoundedContinuousFunction (derivMap x) x

namespace BoundedC1

section Basics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance instFunLike : FunLike (BoundedC1 E) E ℝ where
  coe u := u.toBoundedContinuousFunction
  coe_injective u v h := by
    obtain ⟨f, df, hf⟩ := u
    obtain ⟨g, dg, hg⟩ := v
    have hfg : f = g := DFunLike.coe_injective h
    subst hfg
    have hdf : df = dg := BoundedContinuousFunction.ext fun x ↦ (hf x).unique (hg x)
    subst hdf
    rfl

/-- Two elements of `BoundedC1 E` are equal iff they agree pointwise on `E`. -/
@[ext]
theorem ext {u v : BoundedC1 E} (h : ∀ x, u x = v x) : u = v :=
  DFunLike.ext u v h

@[simp]
theorem coe_mk (f : E →ᵇ ℝ) (df : E →ᵇ (E →L[ℝ] ℝ))
    (hf : ∀ x : E, HasFDerivAt f (df x) x) :
    (mk f df hf : E → ℝ) = f := rfl

@[simp]
theorem coe_toBoundedContinuousFunction (u : BoundedC1 E) :
    (u.toBoundedContinuousFunction : E → ℝ) = u := rfl

@[simp]
theorem fderiv_apply (u : BoundedC1 E) (x : E) :
    fderiv ℝ u x = u.derivMap x :=
  (u.hasFDerivAt x).fderiv

theorem fderiv_eq (u : BoundedC1 E) :
    fderiv ℝ u = u.derivMap :=
  funext u.fderiv_apply

theorem differentiable (u : BoundedC1 E) : Differentiable ℝ u :=
  fun x ↦ (u.hasFDerivAt x).differentiableAt

theorem continuous (u : BoundedC1 E) : Continuous u :=
  u.toBoundedContinuousFunction.continuous

/-- Every element of `BoundedC1 E` is continuously differentiable of order `1`. -/
@[simp]
theorem contDiff_one (u : BoundedC1 E) : ContDiff ℝ 1 u :=
  contDiff_one_iff_fderiv.mpr
    ⟨u.differentiable, by simpa only [u.fderiv_eq] using u.derivMap.continuous⟩

instance instZero : Zero (BoundedC1 E) where
  zero := ⟨0, 0, fun x ↦ by
    change HasFDerivAt (fun _ : E ↦ (0 : ℝ)) (0 : E →L[ℝ] ℝ) x
    exact hasFDerivAt_const (0 : ℝ) x⟩

instance instIsZeroApply : IsZeroApply (BoundedC1 E) where

instance instAdd : Add (BoundedC1 E) where
  add u v := ⟨u.toBoundedContinuousFunction + v.toBoundedContinuousFunction,
    u.derivMap + v.derivMap, fun x ↦ (u.hasFDerivAt x).add (v.hasFDerivAt x)⟩

instance instIsAddApply : IsAddApply (BoundedC1 E) where

instance instNeg : Neg (BoundedC1 E) where
  neg u := ⟨-u.toBoundedContinuousFunction, -u.derivMap, fun x ↦ (u.hasFDerivAt x).neg⟩

instance instIsNegApply : IsNegApply (BoundedC1 E) where

instance instSub : Sub (BoundedC1 E) where
  sub u v := ⟨u.toBoundedContinuousFunction - v.toBoundedContinuousFunction,
    u.derivMap - v.derivMap, fun x ↦ (u.hasFDerivAt x).sub (v.hasFDerivAt x)⟩

instance instIsSubApply : IsSubApply (BoundedC1 E) where

instance instSMulNat : SMul ℕ (BoundedC1 E) where
  smul n u := ⟨n • u.toBoundedContinuousFunction, n • u.derivMap, fun x ↦ by
    have h1 : (⇑(n • u.toBoundedContinuousFunction)) = fun y ↦ (n : ℝ) • u y := by
      ext y
      simp [nsmul_eq_mul]
    have h2 : (n • u.derivMap) x = (n : ℝ) • u.derivMap x := by
      rw [smul_apply, ← Nat.cast_smul_eq_nsmul ℝ n (u.derivMap x)]
    rw [h1, h2]
    exact (u.hasFDerivAt x).const_smul (n : ℝ)⟩

instance instIsSMulApplyNat : IsSMulApply ℕ (BoundedC1 E) where

instance instSMulInt : SMul ℤ (BoundedC1 E) where
  smul n u := ⟨n • u.toBoundedContinuousFunction, n • u.derivMap, fun x ↦ by
    have h1 : (⇑(n • u.toBoundedContinuousFunction)) = fun y ↦ (n : ℝ) • u y := by
      ext y
      simp [zsmul_eq_mul]
    have h2 : (n • u.derivMap) x = (n : ℝ) • u.derivMap x := by
      rw [smul_apply, ← Int.cast_smul_eq_zsmul ℝ n (u.derivMap x)]
    rw [h1, h2]
    exact (u.hasFDerivAt x).const_smul (n : ℝ)⟩

instance instIsSMulApplyInt : IsSMulApply ℤ (BoundedC1 E) where

instance instSMulReal : SMul ℝ (BoundedC1 E) where
  smul c u := ⟨c • u.toBoundedContinuousFunction, c • u.derivMap,
    fun x ↦ (u.hasFDerivAt x).const_smul c⟩

instance instIsSMulApplyReal : IsSMulApply ℝ (BoundedC1 E) where

@[simp] theorem toBoundedContinuousFunction_zero :
    (0 : BoundedC1 E).toBoundedContinuousFunction = 0 := rfl

@[simp] theorem toBoundedContinuousFunction_add (u v : BoundedC1 E) :
    (u + v).toBoundedContinuousFunction =
      u.toBoundedContinuousFunction + v.toBoundedContinuousFunction := rfl

@[simp] theorem toBoundedContinuousFunction_neg (u : BoundedC1 E) :
    (-u).toBoundedContinuousFunction = -u.toBoundedContinuousFunction := rfl

@[simp] theorem toBoundedContinuousFunction_sub (u v : BoundedC1 E) :
    (u - v).toBoundedContinuousFunction =
      u.toBoundedContinuousFunction - v.toBoundedContinuousFunction := rfl

@[simp] theorem toBoundedContinuousFunction_smul (c : ℝ) (u : BoundedC1 E) :
    (c • u).toBoundedContinuousFunction = c • u.toBoundedContinuousFunction := rfl

@[simp] theorem derivMap_zero : (0 : BoundedC1 E).derivMap = 0 := rfl

@[simp] theorem derivMap_add (u v : BoundedC1 E) : (u + v).derivMap = u.derivMap + v.derivMap := rfl

@[simp] theorem derivMap_neg (u : BoundedC1 E) : (-u).derivMap = -u.derivMap := rfl

@[simp] theorem derivMap_sub (u v : BoundedC1 E) : (u - v).derivMap = u.derivMap - v.derivMap := rfl

@[simp] theorem derivMap_smul (c : ℝ) (u : BoundedC1 E) :
    (c • u).derivMap = c • u.derivMap := rfl

instance instAddCommGroup : AddCommGroup (BoundedC1 E) := fast_instance% FunLike.addCommGroup

instance instModule : Module ℝ (BoundedC1 E) := fast_instance% FunLike.module

/-- Linear embedding of `BoundedC1 E` into the product `(E →ᵇ ℝ) × (E →ᵇ (E →L[ℝ] ℝ))`. -/
def toJetLM : BoundedC1 E →ₗ[ℝ] (E →ᵇ ℝ) × (E →ᵇ (E →L[ℝ] ℝ)) where
  toFun u := (u.toBoundedContinuousFunction, u.derivMap)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toJetLM_injective : Function.Injective (toJetLM (E := E)) := fun _ _ h ↦
  ext fun x ↦ DFunLike.congr_fun (Prod.ext_iff.mp h).1 x

instance instNormedAddCommGroup : NormedAddCommGroup (BoundedC1 E) :=
  fast_instance% NormedAddCommGroup.induced _ _ toJetLM toJetLM_injective

instance instNormedSpace : NormedSpace ℝ (BoundedC1 E) where
  norm_smul_le c u := by
    change max ‖c • u.toBoundedContinuousFunction‖ ‖c • u.derivMap‖ ≤
      ‖c‖ * max ‖u.toBoundedContinuousFunction‖ ‖u.derivMap‖
    rw [norm_smul, norm_smul, mul_max_of_nonneg _ _ (norm_nonneg c)]

/-- The $\mathcal{C}_b^1$ norm is the maximum of the supremum norms of `u` and `u.derivMap`. -/
theorem norm_def (u : BoundedC1 E) : ‖u‖ = max ‖u.toBoundedContinuousFunction‖ ‖u.derivMap‖ := rfl

theorem norm_toBoundedContinuousFunction_le (u : BoundedC1 E) :
    ‖u.toBoundedContinuousFunction‖ ≤ ‖u‖ := le_max_left _ _

theorem norm_derivMap_le (u : BoundedC1 E) : ‖u.derivMap‖ ≤ ‖u‖ := le_max_right _ _

/-- Pointwise value bound `|u x| ≤ ‖u‖` for `u : BoundedC1 E`. -/
theorem abs_apply_le_norm (u : BoundedC1 E) (x : E) : |u x| ≤ ‖u‖ :=
  (u.toBoundedContinuousFunction.norm_coe_le_norm x).trans u.norm_toBoundedContinuousFunction_le

/-- Pointwise derivative operator-norm bound `‖fderiv ℝ u x‖ ≤ ‖u‖` for `u : BoundedC1 E`. -/
theorem norm_fderiv_apply_le_norm (u : BoundedC1 E) (x : E) : ‖fderiv ℝ u x‖ ≤ ‖u‖ := by
  rw [u.fderiv_apply]
  exact (u.derivMap.norm_coe_le_norm x).trans u.norm_derivMap_le

theorem norm_le {u : BoundedC1 E} {C : ℝ} (hC : 0 ≤ C) :
    ‖u‖ ≤ C ↔ (∀ x, |u x| ≤ C) ∧ (∀ x, ‖u.derivMap x‖ ≤ C) := by
  rw [norm_def, max_le_iff, BoundedContinuousFunction.norm_le hC,
    BoundedContinuousFunction.norm_le hC]
  rfl

/-- The closed linear subspace of `(E →ᵇ ℝ) × (E →ᵇ (E →L[ℝ] ℝ))` cut out by `HasFDerivAt`. -/
def jetSubmodule : Submodule ℝ ((E →ᵇ ℝ) × (E →ᵇ (E →L[ℝ] ℝ))) where
  carrier := {J : (E →ᵇ ℝ) × (E →ᵇ (E →L[ℝ] ℝ)) |
    ∀ x, HasFDerivAt (J.1 : E → ℝ) (J.2 x) x}
  zero_mem' x := by
    change HasFDerivAt (fun _ : E ↦ (0 : ℝ)) (0 : E →L[ℝ] ℝ) x
    exact hasFDerivAt_const (0 : ℝ) x
  add_mem' {a b} ha hb x := (ha x).add (hb x)
  smul_mem' c {a} ha x := (ha x).const_smul c

theorem isClosed_jetSubmodule :
    IsClosed (jetSubmodule (E := E) : Set ((E →ᵇ ℝ) × (E →ᵇ (E →L[ℝ] ℝ)))) :=
  TauCeti.isClosed_setOf_hasFDerivAt

/-- Isometric linear equivalence between `BoundedC1 E` and the closed derivative-graph subspace
`jetSubmodule` of `(E →ᵇ ℝ) × (E →ᵇ (E →L[ℝ] ℝ))`. -/
def toJetSubmoduleEquiv : BoundedC1 E ≃ₗᵢ[ℝ] jetSubmodule (E := E) where
  toFun u := ⟨(u.toBoundedContinuousFunction, u.derivMap), u.hasFDerivAt⟩
  invFun J := ⟨J.1.1, J.1.2, J.2⟩
  left_inv u := by cases u; rfl
  right_inv J := Subtype.ext (Prod.ext rfl rfl)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp]
theorem toJetSubmoduleEquiv_apply (u : BoundedC1 E) :
    ((toJetSubmoduleEquiv u : jetSubmodule (E := E)) :
      (E →ᵇ ℝ) × (E →ᵇ (E →L[ℝ] ℝ))) =
      (u.toBoundedContinuousFunction, u.derivMap) := rfl

@[simp]
theorem toJetSubmoduleEquiv_symm_apply (J : jetSubmodule (E := E)) (x : E) :
    ((toJetSubmoduleEquiv).symm J) x = (J : (E →ᵇ ℝ) × (E →ᵇ (E →L[ℝ] ℝ))).1 x := rfl

instance instCompleteSpace : CompleteSpace (BoundedC1 E) :=
  (completeSpace_congr (e := (toJetSubmoduleEquiv (E := E)).toEquiv)
    (toJetSubmoduleEquiv (E := E)).isometry.isUniformEmbedding).mpr
    (TauCeti.isClosed_setOf_hasFDerivAt (𝕜 := ℝ) (E := E) (Y := ℝ)).completeSpace_coe

end Basics

section OneDim

/-- Construct an element of `BoundedC1 ℝ` from a function `f : ℝ → ℝ` with continuous bounded
derivative `f' : ℝ → ℝ`. -/
def ofReal (f f' : ℝ → ℝ) (M M' : ℝ) (hf_bound : ∀ x, |f x| ≤ M)
    (hf'_bound : ∀ x, |f' x| ≤ M') (hf'_cont : Continuous f')
    (hderiv : ∀ x, HasDerivAt f (f' x) x) : BoundedC1 ℝ where
  toBoundedContinuousFunction := BoundedContinuousFunction.ofNormedAddCommGroup
    f (Differentiable.continuous fun x ↦ (hderiv x).differentiableAt) M hf_bound
  derivMap := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ) (f' x))
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp hf'_cont)
    M' (fun x ↦ by
      change ‖ContinuousLinearMap.toSpanSingleton ℝ (f' x)‖ ≤ M'
      rw [ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]
      exact hf'_bound x)
  hasFDerivAt x := by
    rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    exact (hderiv x).hasFDerivAt

@[simp]
theorem coe_ofReal (f f' : ℝ → ℝ) (M M' : ℝ) (hf_bound : ∀ x, |f x| ≤ M)
    (hf'_bound : ∀ x, |f' x| ≤ M') (hf'_cont : Continuous f')
    (hderiv : ∀ x, HasDerivAt f (f' x) x) :
    (ofReal f f' M M' hf_bound hf'_bound hf'_cont hderiv : ℝ → ℝ) = f :=
  BoundedContinuousFunction.coe_ofNormedAddCommGroup f
    (Differentiable.continuous fun x ↦ (hderiv x).differentiableAt) M hf_bound

@[simp]
theorem derivMap_ofReal_apply_one (f f' : ℝ → ℝ) (M M' : ℝ) (hf_bound : ∀ x, |f x| ≤ M)
    (hf'_bound : ∀ x, |f' x| ≤ M') (hf'_cont : Continuous f')
    (hderiv : ∀ x, HasDerivAt f (f' x) x) (x : ℝ) :
    (ofReal f f' M M' hf_bound hf'_bound hf'_cont hderiv).derivMap x 1 = f' x := by
  rw [ofReal, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ (f' x)

theorem norm_ofReal_le (f f' : ℝ → ℝ) (M M' : ℝ) (hM : 0 ≤ M)
    (hf_bound : ∀ x, |f x| ≤ M) (hf'_bound : ∀ x, |f' x| ≤ M') (hf'_cont : Continuous f')
    (hderiv : ∀ x, HasDerivAt f (f' x) x) :
    ‖ofReal f f' M M' hf_bound hf'_bound hf'_cont hderiv‖ ≤ max M M' := by
  refine (norm_le (le_max_of_le_left hM)).mpr ⟨?_, ?_⟩
  · intro x
    rw [coe_ofReal]
    exact (hf_bound x).trans (le_max_left M M')
  · intro x
    have hdm :
        ‖(ofReal f f' M M' hf_bound hf'_bound hf'_cont hderiv).derivMap x‖ = |f' x| := by
      rw [ofReal, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      change ‖ContinuousLinearMap.toSpanSingleton ℝ (f' x)‖ = |f' x|
      rw [ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]
    rw [hdm]
    exact (hf'_bound x).trans (le_max_right M M')

/-- Cosine plane wave `x ↦ Real.cos (k * x)` as an element of `BoundedC1 ℝ`. -/
def cosMode (k : ℝ) : BoundedC1 ℝ :=
  ofReal (fun x ↦ Real.cos (k * x)) (fun x ↦ -k * Real.sin (k * x)) 1 |k|
    (fun x ↦ Real.abs_cos_le_one (k * x))
    (fun x ↦ by
      rw [abs_mul, abs_neg]
      exact mul_le_of_le_one_right (abs_nonneg k) (Real.abs_sin_le_one (k * x)))
    (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    (fun x ↦ ((Real.hasDerivAt_cos (k * x)).comp x
      ((hasDerivAt_id x).const_mul k)).congr_deriv (by ring))

@[simp]
theorem cosMode_apply (k x : ℝ) : cosMode k x = Real.cos (k * x) := by
  rw [cosMode, coe_ofReal]

end OneDim

end BoundedC1

/-! ### 2. 1D Bond-Based Peridynamic Operators, Dispersion, and $\mathcal{C}_b^1(\mathbb{R})$ -/

/-- Global 1D bond-based peridynamic operator
$(L_C u)(x) = \int_{\mathbb{R}} C(|x - y|)\,(u(x) - u(y))\,\mathrm{d}y$. -/
def peridynamicOp (C : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, C |x - y| * (u x - u y)

theorem peridynamicOp_def (C : ℝ → ℝ) (u : ℝ → ℝ) :
    peridynamicOp C u = fun x ↦ ∫ y, C |x - y| * (u x - u y) := rfl

@[simp, grind =]
theorem peridynamicOp_apply (C : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    peridynamicOp C u x = ∫ y, C |x - y| * (u x - u y) := rfl

/-- Finite-horizon 1D bond-based peridynamic operator
$(L_{C, \delta} u)(x) = \int_{x - \delta}^{x + \delta} C(|x - y|)\,(u(x) - u(y))\,\mathrm{d}y$. -/
def horizonPeridynamicOp (C : ℝ → ℝ) (δ : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (x - δ)..(x + δ), C |x - y| * (u x - u y)

theorem horizonPeridynamicOp_def (C : ℝ → ℝ) (δ : ℝ) (u : ℝ → ℝ) :
    horizonPeridynamicOp C δ u =
      fun x ↦ ∫ y in (x - δ)..(x + δ), C |x - y| * (u x - u y) := rfl

@[simp, grind =]
theorem horizonPeridynamicOp_apply (C : ℝ → ℝ) (δ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    horizonPeridynamicOp C δ u x =
      ∫ y in (x - δ)..(x + δ), C |x - y| * (u x - u y) := rfl

/-- Pointwise bridge between `peridynamicOp` and `TauCeti.PDE.nonlocalOperator` on `(ℝ, volume)`. -/
theorem peridynamicOp_eq_nonlocalOperator (C : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    peridynamicOp C u x = nonlocalOperator volume (fun x y ↦ C |x - y|) u x := by
  simp only [peridynamicOp_apply, nonlocalOperator_apply, mul_comm]

/-- For `0 ≤ δ`, `horizonPeridynamicOp C δ` agrees with `peridynamicOp` applied to the indicator
kernel `Set.indicator (Set.Icc (-δ) δ) C`. -/
theorem horizonPeridynamicOp_eq_peridynamicOp_indicator {C : ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (u : ℝ → ℝ) (x : ℝ) :
    horizonPeridynamicOp C δ u x =
      peridynamicOp ((Set.Icc (-δ) δ).indicator C) u x := by
  rw [horizonPeridynamicOp_apply, peridynamicOp_apply,
    intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  congr 1
  ext y
  by_cases hy : y ∈ Set.Icc (x - δ) (x + δ)
  · have habs : |x - y| ∈ Set.Icc (-δ) δ :=
      ⟨by linarith [abs_nonneg (x - y)],
        abs_sub_le_iff.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    simp [hy, habs]
  · have habs : |x - y| ∉ Set.Icc (-δ) δ := fun h ↦
      hy ⟨by linarith [(abs_le.mp h.2).2], by linarith [(abs_le.mp h.2).1]⟩
    simp [hy, habs]

/-- Peridynamic dispersion modulus
$M_C(k) = \int_{\mathbb{R}} (1 - \cos(k \xi))\,C(\xi)\,\mathrm{d}\xi$. -/
def peridynamicModulus (C : ℝ → ℝ) (k : ℝ) : ℝ :=
  ∫ ξ, (1 - Real.cos (k * ξ)) * C ξ

theorem peridynamicModulus_def (C : ℝ → ℝ) (k : ℝ) :
    peridynamicModulus C k = ∫ ξ, (1 - Real.cos (k * ξ)) * C ξ := rfl

@[simp, grind =]
theorem peridynamicModulus_apply (C : ℝ → ℝ) (k : ℝ) :
    peridynamicModulus C k = ∫ ξ, (1 - Real.cos (k * ξ)) * C ξ := rfl

/-- Peridynamic dispersion angular frequency $\omega_C(k) = \sqrt{M_C(k)}$. -/
def peridynamicDispersionFreq (C : ℝ → ℝ) (k : ℝ) : ℝ :=
  Real.sqrt (peridynamicModulus C k)

theorem peridynamicDispersionFreq_def (C : ℝ → ℝ) (k : ℝ) :
    peridynamicDispersionFreq C k = Real.sqrt (peridynamicModulus C k) := rfl

@[simp, grind =]
theorem peridynamicDispersionFreq_apply (C : ℝ → ℝ) (k : ℝ) :
    peridynamicDispersionFreq C k = Real.sqrt (peridynamicModulus C k) := rfl

theorem peridynamicModulus_zero (C : ℝ → ℝ) : peridynamicModulus C 0 = 0 := by
  simp [peridynamicModulus]

theorem peridynamicModulus_neg (C : ℝ → ℝ) (k : ℝ) :
    peridynamicModulus C (-k) = peridynamicModulus C k := by
  simp [peridynamicModulus, neg_mul]

/-- When the micromodulus kernel `C` is pointwise nonnegative, `peridynamicModulus C k ≥ 0`. -/
theorem peridynamicModulus_nonneg {C : ℝ → ℝ} (hC : ∀ ξ, 0 ≤ C ξ) (k : ℝ) :
    0 ≤ peridynamicModulus C k :=
  integral_nonneg fun ξ ↦ mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (hC ξ)

theorem peridynamicDispersionFreq_zero (C : ℝ → ℝ) :
    peridynamicDispersionFreq C 0 = 0 := by
  simp

theorem peridynamicDispersionFreq_neg (C : ℝ → ℝ) (k : ℝ) :
    peridynamicDispersionFreq C (-k) = peridynamicDispersionFreq C k := by
  simp

theorem peridynamicDispersionFreq_nonneg (C : ℝ → ℝ) (k : ℝ) :
    0 ≤ peridynamicDispersionFreq C k :=
  Real.sqrt_nonneg _

private lemma even_comp_abs {C : ℝ → ℝ} (hC : Function.Even C) (ξ : ℝ) : C |ξ| = C ξ := by
  rcases le_total 0 ξ with hξ | hξ
  · rw [abs_of_nonneg hξ]
  · rw [abs_of_nonpos hξ, hC ξ]

private lemma integral_peridynamic_shift (C f : ℝ → ℝ) (x : ℝ) :
    (∫ y, C |x - y| * (f x - f y)) = ∫ z, C |z| * (f x - f (x - z)) := by
  rw [← integral_sub_left_eq_self (fun z ↦ C |z| * (f x - f (x - z))) volume x]
  simp_rw [sub_sub_cancel]

/-- Plane-wave cosine eigenvalue identity: for an even kernel $C \in L^1(\mathbb{R})$,
$L_C(\cos(k \cdot))(x) = M_C(k)\,\cos(k x)$. -/
theorem peridynamicOp_cos_eq {C : ℝ → ℝ} (hC_even : Function.Even C) (hC_int : Integrable C)
    (k x : ℝ) :
    peridynamicOp C (fun y ↦ Real.cos (k * y)) x =
      peridynamicModulus C k * Real.cos (k * x) := by
  rw [peridynamicOp_apply, integral_peridynamic_shift C (fun y ↦ Real.cos (k * y)) x]
  have hsplit_integrand :
      (fun ξ ↦ C |ξ| * (Real.cos (k * x) - Real.cos (k * (x - ξ)))) =
        fun ξ ↦ ((1 - Real.cos (k * ξ)) * C ξ) * Real.cos (k * x) -
          (Real.sin (k * ξ) * C ξ) * Real.sin (k * x) := by
    ext ξ
    rw [even_comp_abs hC_even ξ, mul_sub k x ξ, Real.cos_sub]
    ring
  rw [hsplit_integrand]
  have hint1 : Integrable (fun ξ ↦ (1 - Real.cos (k * ξ)) * C ξ) := by
    refine (hC_int.norm.const_mul 2).mono'
      (((continuous_const.sub (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable).mul
        hC_int.aestronglyMeasurable)
      (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have h1 : |1 - Real.cos (k * ξ)| ≤ 2 := abs_le.mpr
      ⟨by linarith [Real.cos_le_one (k * ξ)], by linarith [Real.neg_one_le_cos (k * ξ)]⟩
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hint2 : Integrable (fun ξ ↦ Real.sin (k * ξ) * C ξ) := by
    refine hC_int.norm.mono'
      (((Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable).mul
        hC_int.aestronglyMeasurable)
      (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one (k * ξ))
  rw [integral_sub (hint1.mul_const _) (hint2.mul_const _),
    integral_mul_const, integral_mul_const]
  have hodd : (∫ ξ, Real.sin (k * ξ) * C ξ) = 0 := by
    have hneg : (∫ ξ, Real.sin (k * (-ξ)) * C (-ξ)) = ∫ ξ, Real.sin (k * ξ) * C ξ :=
      integral_neg_eq_self (fun ξ ↦ Real.sin (k * ξ) * C ξ) volume
    have hneg' : (∫ ξ, Real.sin (k * (-ξ)) * C (-ξ)) = -∫ ξ, Real.sin (k * ξ) * C ξ := by
      simp_rw [mul_neg, Real.sin_neg, hC_even _, neg_mul, integral_neg]
    linarith
  rw [hodd, zero_mul, sub_zero, peridynamicModulus_apply]

section BoundedOperator

private lemma integrable_comp_abs {C : ℝ → ℝ} (hC : Integrable C) :
    Integrable (fun z : ℝ ↦ C |z|) := by
  have heq : (fun z : ℝ ↦ C |z|) =
      (Set.Ici (0 : ℝ)).indicator C + (Set.Iio (0 : ℝ)).indicator (fun z ↦ C (-z)) := by
    ext z
    rcases lt_or_ge z 0 with hz | hz
    · have h1 : z ∉ Set.Ici (0 : ℝ) := notMem_Ici.mpr hz
      have h2 : z ∈ Set.Iio (0 : ℝ) := hz
      simp [h1, h2, abs_of_neg hz]
    · have h1 : z ∈ Set.Ici (0 : ℝ) := hz
      have h2 : z ∉ Set.Iio (0 : ℝ) := notMem_Iio.mpr hz
      simp [h1, h2, abs_of_nonneg hz]
  rw [heq]
  exact (hC.indicator measurableSet_Ici).add (hC.comp_neg.indicator measurableSet_Iio)

private lemma integral_abs_comp_abs_le {C : ℝ → ℝ} (hC : Integrable C) :
    (∫ z, |(C |z|)|) ≤ 2 * ∫ z, |C z| := by
  rw [integral_comp_abs (f := fun z ↦ |C z|)]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hC.norm (.of_forall fun _ ↦ abs_nonneg _)) zero_le_two

private lemma abs_sub_shift_le {f : ℝ → ℝ} {M : ℝ} (hf_bdd : ∀ x, |f x| ≤ M) (x z : ℝ) :
    |f x - f (x - z)| ≤ 2 * M := by
  calc |f x - f (x - z)| ≤ |f x| + |f (x - z)| := abs_sub _ _
    _ ≤ M + M := add_le_add (hf_bdd x) (hf_bdd (x - z))
    _ = 2 * M := (two_mul M).symm

private lemma norm_kernel_mul_sub_le (C : ℝ → ℝ) {f : ℝ → ℝ} {M : ℝ}
    (hf_bdd : ∀ x, |f x| ≤ M) (x z : ℝ) :
    ‖C |z| * (f x - f (x - z))‖ ≤ 2 * M * |(C |z|)| := by
  rw [Real.norm_eq_abs, abs_mul]
  calc |(C |z|)| * |f x - f (x - z)|
      ≤ |(C |z|)| * (2 * M) :=
        mul_le_mul_of_nonneg_left (abs_sub_shift_le hf_bdd x z) (abs_nonneg _)
    _ = 2 * M * |(C |z|)| := mul_comm _ _

private lemma integrable_peridynamic_kernel_diff {C : ℝ → ℝ} (hC_abs : Integrable (fun z ↦ C |z|))
    {f : ℝ → ℝ} (hf_cont : Continuous f) {M : ℝ} (hf_bdd : ∀ x, |f x| ≤ M) (x : ℝ) :
    Integrable (fun z ↦ C |z| * (f x - f (x - z))) :=
  (hC_abs.norm.const_mul (2 * M)).mono'
    (hC_abs.aestronglyMeasurable.mul
      (continuous_const.sub
        (hf_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (.of_forall (norm_kernel_mul_sub_le C hf_bdd x))

private lemma abs_peridynamicOp_le {C : ℝ → ℝ} (hC_abs : Integrable (fun z ↦ C |z|))
    {f : ℝ → ℝ} (hf_cont : Continuous f) {M : ℝ} (hf_bdd : ∀ x, |f x| ≤ M) (x : ℝ) :
    |peridynamicOp C f x| ≤ (2 * ∫ z, |(C |z|)|) * M := by
  rw [peridynamicOp_apply, integral_peridynamic_shift, ← Real.norm_eq_abs]
  calc ‖∫ z, C |z| * (f x - f (x - z))‖
      ≤ ∫ z, ‖C |z| * (f x - f (x - z))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, 2 * M * |(C |z|)| :=
        integral_mono (integrable_peridynamic_kernel_diff hC_abs hf_cont hf_bdd x).norm
          (hC_abs.norm.const_mul (2 * M)) (norm_kernel_mul_sub_le C hf_bdd x)
    _ = (2 * ∫ z, |(C |z|)|) * M := by
        rw [integral_const_mul]
        ring

private lemma continuous_peridynamicOp {C : ℝ → ℝ} (hC_abs : Integrable (fun z ↦ C |z|))
    {f : ℝ → ℝ} (hf_cont : Continuous f) {M : ℝ} (hf_bdd : ∀ x, |f x| ≤ M) :
    Continuous (peridynamicOp C f) := by
  have heq : peridynamicOp C f = fun x ↦ ∫ z, C |z| * (f x - f (x - z)) :=
    funext fun x ↦ by rw [peridynamicOp_apply, integral_peridynamic_shift]
  rw [heq]
  refine continuous_of_dominated (bound := fun z ↦ 2 * M * |(C |z|)|) ?_ ?_ ?_ ?_
  · intro x
    exact hC_abs.aestronglyMeasurable.mul
      (continuous_const.sub
        (hf_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · exact fun x ↦ .of_forall (norm_kernel_mul_sub_le C hf_bdd x)
  · exact hC_abs.norm.const_mul (2 * M)
  · filter_upwards with z
    exact continuous_const.mul (hf_cont.sub (hf_cont.comp (continuous_id.sub continuous_const)))

private lemma abs_derivMap_one_le (u : BoundedC1 ℝ) (x : ℝ) : |u.derivMap x 1| ≤ ‖u‖ := by
  have h1 : |u.derivMap x 1| ≤ ‖u.derivMap x‖ * ‖(1 : ℝ)‖ := (u.derivMap x).le_opNorm 1
  rw [norm_one, mul_one] at h1
  exact h1.trans ((u.derivMap.norm_coe_le_norm x).trans u.norm_derivMap_le)

private lemma hasDerivAt_peridynamicOp {C : ℝ → ℝ} (hC_abs : Integrable (fun z ↦ C |z|))
    (u : BoundedC1 ℝ) (x₀ : ℝ) :
    HasDerivAt (peridynamicOp C u) (peridynamicOp C (fun x ↦ u.derivMap x 1) x₀) x₀ := by
  let u' : ℝ → ℝ := fun x ↦ u.derivMap x 1
  let L : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).toContinuousLinearMap
  have hu'_cont : Continuous u' :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp u.derivMap.continuous
  have hu'_bdd : ∀ x, |u' x| ≤ ‖u‖ := abs_derivMap_one_le u
  have hF_meas : ∀ x : ℝ,
      AEStronglyMeasurable (fun z ↦ C |z| * (u x - u (x - z))) volume := fun x ↦
    hC_abs.aestronglyMeasurable.mul
      (continuous_const.sub
        (u.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hF_int : Integrable (fun z ↦ C |z| * (u x₀ - u (x₀ - z))) volume :=
    integrable_peridynamic_kernel_diff hC_abs u.continuous u.abs_apply_le_norm x₀
  have hF'_meas : AEStronglyMeasurable
      (fun z ↦ L (C |z| * (u' x₀ - u' (x₀ - z)))) volume :=
    L.continuous.comp_aestronglyMeasurable
      (hC_abs.aestronglyMeasurable.mul
        (continuous_const.sub
          (hu'_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
  have h_bound : ∀ᵐ z ∂volume, ∀ x ∈ (Set.univ : Set ℝ),
      ‖L (C |z| * (u' x - u' (x - z)))‖ ≤ 2 * ‖u‖ * |(C |z|)| := by
    refine .of_forall fun z x _ ↦ ?_
    have hL : ‖L (C |z| * (u' x - u' (x - z)))‖ =
        ‖C |z| * (u' x - u' (x - z))‖ :=
      ContinuousLinearMap.norm_toSpanSingleton (𝕜 := ℝ) _
    rw [hL]
    exact norm_kernel_mul_sub_le C hu'_bdd x z
  have h_diff : ∀ᵐ z ∂volume, ∀ x ∈ (Set.univ : Set ℝ),
      HasFDerivAt (fun t ↦ C |z| * (u t - u (t - z)))
        (L (C |z| * (u' x - u' (x - z)))) x := by
    refine .of_forall fun z x _ ↦ ?_
    have hd1 : HasDerivAt u (u' x) x := (u.hasFDerivAt x).hasDerivAt
    have hd2 : HasDerivAt (fun t ↦ u (t - z)) (u' (x - z)) x :=
      ((u.hasFDerivAt (x - z)).hasDerivAt.comp x
        ((hasDerivAt_id x).sub_const z)).congr_deriv (by ring)
    exact ((hd1.sub hd2).const_mul (C |z|)).hasFDerivAt
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Set.univ) Filter.univ_mem (.of_forall hF_meas) hF_int hF'_meas
    h_bound (hC_abs.norm.const_mul (2 * ‖u‖)) h_diff
  have heq_lhs : (fun x ↦ ∫ z, C |z| * (u x - u (x - z))) = peridynamicOp C u :=
    funext fun x ↦ (integral_peridynamic_shift C u x).symm
  have hint_deriv : Integrable (fun z ↦ C |z| * (u' x₀ - u' (x₀ - z))) volume :=
    integrable_peridynamic_kernel_diff hC_abs hu'_cont hu'_bdd x₀
  have heq_rhs : (∫ z, L (C |z| * (u' x₀ - u' (x₀ - z)))) =
      L (peridynamicOp C u' x₀) := by
    rw [L.integral_comp_comm hint_deriv, peridynamicOp_apply,
      integral_peridynamic_shift C u' x₀]
  rw [heq_lhs, heq_rhs] at hfd
  simpa [L] using hfd.hasDerivAt

end BoundedOperator

end TauCeti.PDE

end

end

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ContDiff

section BoundedOperator

/-- The 1D bond-based peridynamic operator `peridynamicOp C` as a bounded linear operator
`BoundedC1 ℝ →L[ℝ] BoundedC1 ℝ` for any micromodulus kernel `C ∈ L¹(ℝ)` (including
non-differentiable V-shaped and tent kernels). -/
def peridynamicCLM (C : ℝ → ℝ) (hC : Integrable C) : BoundedC1 ℝ →L[ℝ] BoundedC1 ℝ :=
  let hC_abs := integrable_comp_abs hC
  let M : ℝ := 2 * ∫ z, |(C |z|)|
  let u' : BoundedC1 ℝ → ℝ → ℝ := fun u x ↦ u.derivMap x 1
  let hu'_cont : ∀ u : BoundedC1 ℝ, Continuous (u' u) := fun u ↦
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp u.derivMap.continuous
  let applyFn : BoundedC1 ℝ → BoundedC1 ℝ := fun u ↦
    BoundedC1.ofReal (peridynamicOp C u) (peridynamicOp C (u' u)) (M * ‖u‖) (M * ‖u‖)
      (abs_peridynamicOp_le hC_abs u.continuous u.abs_apply_le_norm)
      (abs_peridynamicOp_le hC_abs (hu'_cont u) (abs_derivMap_one_le u))
      (continuous_peridynamicOp hC_abs (hu'_cont u) (abs_derivMap_one_le u))
      (hasDerivAt_peridynamicOp hC_abs u)
  LinearMap.mkContinuous
    { toFun := applyFn
      map_add' := fun u v ↦ by
        ext x
        have hu : Integrable (fun y ↦ C |x - y| * (u x - u y)) := by
          simpa only [sub_sub_cancel] using
            (integrable_peridynamic_kernel_diff hC_abs u.continuous
              u.abs_apply_le_norm x).comp_sub_left x
        have hv : Integrable (fun y ↦ C |x - y| * (v x - v y)) := by
          simpa only [sub_sub_cancel] using
            (integrable_peridynamic_kernel_diff hC_abs v.continuous
              v.abs_apply_le_norm x).comp_sub_left x
        change applyFn (u + v) x = applyFn u x + applyFn v x
        simp only [applyFn, BoundedC1.coe_ofReal, peridynamicOp_apply]
        have hadd : ∀ z : ℝ, (u + v) z = u z + v z := fun _ ↦ rfl
        simp_rw [hadd]
        have hsplit : (fun y ↦ C |x - y| * (u x + v x - (u y + v y))) =
            fun y ↦ C |x - y| * (u x - u y) + C |x - y| * (v x - v y) := by
          ext y; ring
        rw [hsplit, integral_add hu hv]
      map_smul' := fun c u ↦ by
        ext x
        change applyFn (c • u) x = c * applyFn u x
        simp only [applyFn, BoundedC1.coe_ofReal, peridynamicOp_apply]
        have hsmul : ∀ z : ℝ, (c • u) z = c * u z := fun _ ↦ rfl
        simp_rw [hsmul]
        have hsplit : (fun y ↦ C |x - y| * (c * u x - c * u y)) =
            fun y ↦ c * (C |x - y| * (u x - u y)) := by
          ext y; ring
        rw [hsplit, integral_const_mul] }
    M
    (fun u ↦ by
      have hM : 0 ≤ M * ‖u‖ :=
        mul_nonneg (mul_nonneg zero_le_two (integral_nonneg fun _ ↦ abs_nonneg _))
          (norm_nonneg u)
      refine (BoundedC1.norm_le hM).mpr ⟨fun x ↦ ?_, fun x ↦ ?_⟩
      · exact abs_peridynamicOp_le hC_abs u.continuous u.abs_apply_le_norm x
      · refine ((applyFn u).derivMap.norm_coe_le_norm x).trans
          (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM fun y ↦ ?_)
        change ‖ContinuousLinearMap.toSpanSingleton ℝ (peridynamicOp C (u' u) y)‖ ≤ M * ‖u‖
        rw [ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]
        exact abs_peridynamicOp_le hC_abs (hu'_cont u) (abs_derivMap_one_le u) y)

@[simp, grind =]
theorem peridynamicCLM_apply (C : ℝ → ℝ) (hC : Integrable C) (u : BoundedC1 ℝ) (x : ℝ) :
    peridynamicCLM C hC u x = peridynamicOp C u x := by
  simp [peridynamicCLM]

/-- Sharp operator norm bound `‖peridynamicCLM C hC‖ ≤ 2 * ∫ z, |(C |z|)|` for general
`C ∈ L¹(ℝ)`. -/
theorem norm_peridynamicCLM_le_abs (C : ℝ → ℝ) (hC : Integrable C) :
    ‖peridynamicCLM C hC‖ ≤ 2 * ∫ z, |(C |z|)| := by
  dsimp only [peridynamicCLM]
  exact LinearMap.mkContinuous_norm_le _
    (mul_nonneg zero_le_two (integral_nonneg fun _ ↦ abs_nonneg _)) _

/-- Operator norm bound `‖peridynamicCLM C hC‖ ≤ 2 * ∫ z, |C z|` for even micromodulus kernels
`C ∈ L¹(ℝ)`. -/
theorem norm_peridynamicCLM_le (C : ℝ → ℝ) (hC : Integrable C) (hC_even : Function.Even C) :
    ‖peridynamicCLM C hC‖ ≤ 2 * ∫ z, |C z| := by
  refine (norm_peridynamicCLM_le_abs C hC).trans_eq ?_
  congr 1
  exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [even_comp_abs hC_even z])

/-- Unconditional operator norm bound `‖peridynamicCLM C hC‖ ≤ 4 * ∫ z, |C z|` for arbitrary
(possibly non-even) kernels `C ∈ L¹(ℝ)`. -/
theorem norm_peridynamicCLM_le_four (C : ℝ → ℝ) (hC : Integrable C) :
    ‖peridynamicCLM C hC‖ ≤ 4 * ∫ z, |C z| := by
  calc ‖peridynamicCLM C hC‖ ≤ 2 * ∫ z, |(C |z|)| := norm_peridynamicCLM_le_abs C hC
    _ ≤ 2 * (2 * ∫ z, |C z|) := mul_le_mul_of_nonneg_left (integral_abs_comp_abs_le hC) zero_le_two
    _ = 4 * ∫ z, |C z| := by ring

/-- Cosine plane waves are eigenvectors of `peridynamicCLM C hC` with eigenvalue
`peridynamicModulus C k`. -/
theorem peridynamicCLM_cosMode {C : ℝ → ℝ} (hC_even : Function.Even C) (hC : Integrable C)
    (k : ℝ) :
    peridynamicCLM C hC (BoundedC1.cosMode k) =
      peridynamicModulus C k • BoundedC1.cosMode k := by
  ext x
  have hcoe : (BoundedC1.cosMode k : ℝ → ℝ) = fun y ↦ Real.cos (k * y) :=
    funext (BoundedC1.cosMode_apply k)
  rw [peridynamicCLM_apply]
  change peridynamicOp C (BoundedC1.cosMode k) x =
    peridynamicModulus C k * BoundedC1.cosMode k x
  rw [hcoe]
  exact peridynamicOp_cos_eq hC_even hC k x

private def horizonKernel (C : ℝ → ℝ) (δ : ℝ) : ℝ → ℝ :=
  if 0 ≤ δ then (Set.Icc (-|δ|) |δ|).indicator C else -((Set.Icc (-|δ|) |δ|).indicator C)

private lemma integrable_horizonKernel {C : ℝ → ℝ} {δ : ℝ}
    (hC : IntegrableOn C (Set.Icc (-|δ|) |δ|)) :
    Integrable (horizonKernel C δ) := by
  have hind : Integrable ((Set.Icc (-|δ|) |δ|).indicator C) :=
    hC.integrable_indicator measurableSet_Icc
  by_cases hδ : 0 ≤ δ
  · simpa [horizonKernel, hδ] using hind
  · simpa [horizonKernel, hδ] using hind.neg

private lemma horizonPeridynamicOp_eq_peridynamicOp_horizonKernel (C : ℝ → ℝ) (δ : ℝ)
    (u : ℝ → ℝ) (x : ℝ) :
    horizonPeridynamicOp C δ u x = peridynamicOp (horizonKernel C δ) u x := by
  by_cases hδ : 0 ≤ δ
  · have h1 := horizonPeridynamicOp_eq_peridynamicOp_indicator (C := C) hδ u x
    simpa [horizonKernel, hδ, abs_of_nonneg hδ] using h1
  · have hδ_neg : δ < 0 := lt_of_not_ge hδ
    have hpos : 0 ≤ -δ := by linarith
    have hsymm : horizonPeridynamicOp C δ u x = -horizonPeridynamicOp C (-δ) u x := by
      rw [horizonPeridynamicOp_apply, horizonPeridynamicOp_apply]
      have h1 : x - (-δ) = x + δ := by ring
      have h2 : x + (-δ) = x - δ := by ring
      rw [h1, h2, intervalIntegral.integral_symm]
    rw [hsymm, horizonPeridynamicOp_eq_peridynamicOp_indicator (C := C) hpos u x]
    simp [horizonKernel, hδ, abs_of_neg hδ_neg, peridynamicOp_apply, integral_neg]

private lemma integral_abs_horizonKernel (C : ℝ → ℝ) (δ : ℝ) :
    (∫ z, |horizonKernel C δ z|) = ∫ z in Set.Icc (-|δ|) |δ|, |C z| := by
  have habs : (fun z ↦ |horizonKernel C δ z|) =
      (Set.Icc (-|δ|) |δ|).indicator (fun z ↦ |C z|) := by
    ext z
    by_cases hδ : 0 ≤ δ <;> by_cases hz : z ∈ Set.Icc (-|δ|) |δ| <;>
      simp [horizonKernel, hδ, hz]
  rw [habs, integral_indicator measurableSet_Icc]

/-- Finite-horizon 1D bond-based peridynamic operator `horizonPeridynamicOp C δ` as a bounded
linear operator `BoundedC1 ℝ →L[ℝ] BoundedC1 ℝ` for any locally integrable kernel
`IntegrableOn C (Set.Icc (-|δ|) |δ|)`. -/
def horizonPeridynamicCLM (C : ℝ → ℝ) (δ : ℝ) (hC : IntegrableOn C (Set.Icc (-|δ|) |δ|)) :
    BoundedC1 ℝ →L[ℝ] BoundedC1 ℝ :=
  peridynamicCLM (horizonKernel C δ) (integrable_horizonKernel hC)

@[simp, grind =]
theorem horizonPeridynamicCLM_apply (C : ℝ → ℝ) (δ : ℝ)
    (hC : IntegrableOn C (Set.Icc (-|δ|) |δ|)) (u : BoundedC1 ℝ) (x : ℝ) :
    horizonPeridynamicCLM C δ hC u x = horizonPeridynamicOp C δ u x := by
  rw [horizonPeridynamicCLM, peridynamicCLM_apply,
    horizonPeridynamicOp_eq_peridynamicOp_horizonKernel]

/-- Operator norm bound for `horizonPeridynamicCLM` when `C` is even. -/
theorem norm_horizonPeridynamicCLM_le (C : ℝ → ℝ) (δ : ℝ)
    (hC : IntegrableOn C (Set.Icc (-|δ|) |δ|)) (hC_even : Function.Even C) :
    ‖horizonPeridynamicCLM C δ hC‖ ≤ 2 * ∫ z in Set.Icc (-|δ|) |δ|, |C z| := by
  have hker_even : Function.Even (horizonKernel C δ) := fun z ↦ by
    have hmem : -z ∈ Set.Icc (-|δ|) |δ| ↔ z ∈ Set.Icc (-|δ|) |δ| := by
      simp only [Set.mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    by_cases hδ : 0 ≤ δ
    · simp only [horizonKernel, hδ, ↓reduceIte]
      by_cases hz : z ∈ Set.Icc (-|δ|) |δ|
      · simp [hz, hmem.mpr hz, hC_even z]
      · simp [hz, mt hmem.mp hz]
    · simp only [horizonKernel, hδ, ↓reduceIte, Pi.neg_apply]
      by_cases hz : z ∈ Set.Icc (-|δ|) |δ|
      · simp [hz, hmem.mpr hz, hC_even z]
      · simp [hz, mt hmem.mp hz]
  refine (norm_peridynamicCLM_le (horizonKernel C δ)
    (integrable_horizonKernel hC) hker_even).trans_eq ?_
  rw [integral_abs_horizonKernel]

/-- Unconditional operator norm bound for `horizonPeridynamicCLM` for arbitrary kernels. -/
theorem norm_horizonPeridynamicCLM_le_four (C : ℝ → ℝ) (δ : ℝ)
    (hC : IntegrableOn C (Set.Icc (-|δ|) |δ|)) :
    ‖horizonPeridynamicCLM C δ hC‖ ≤ 4 * ∫ z in Set.Icc (-|δ|) |δ|, |C z| := by
  refine (norm_peridynamicCLM_le_four (horizonKernel C δ)
    (integrable_horizonKernel hC)).trans_eq ?_
  rw [integral_abs_horizonKernel]

end BoundedOperator

/-! ### 3. Global $C^\infty$ / $C^2([0, T], X)$ Well-Posedness of Second-Order Cauchy Problems -/

/-- Global $C^\infty$ existence and $[0, T]$ uniqueness for second-order linear Cauchy problems
$u''(t) = A u(t)$, $u(0) = u_0$, $u'(0) = v_0$ in any real Banach space `X`. -/
theorem existsUnique_secondOrderODE_banach {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (A : X →L[ℝ] X) (u₀ v₀ : X) :
    ∃ u : ℝ → X,
      ContDiff ℝ ⊤ u ∧
      u 0 = u₀ ∧
      deriv u 0 = v₀ ∧
      (∀ t : ℝ, deriv (deriv u) t = A (u t)) ∧
      (∀ (T : ℝ), 0 ≤ T → ∀ (w w' : ℝ → X),
        (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt w (w' t) (Set.Icc 0 T) t) →
        (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt w' (A (w t)) (Set.Icc 0 T) t) →
        w 0 = u₀ → w' 0 = v₀ → ∀ t ∈ Set.Icc 0 T, w t = u t) := by
  let L : (X × X) →L[ℝ] (X × X) :=
    (ContinuousLinearMap.snd ℝ X X).prod (A.comp (ContinuousLinearMap.fst ℝ X X))
  let z : ℝ → X × X := fun t ↦ L.flow t (u₀, v₀)
  let u : ℝ → X := fun t ↦ (z t).1
  let v : ℝ → X := fun t ↦ (z t).2
  have hz_eq : z = fun t ↦ NormedSpace.exp (t • L) (u₀, v₀) := by
    ext t <;> simp [z, ContinuousLinearMap.flow_apply]
  have hz_deriv : ∀ t : ℝ, HasDerivAt z (L (z t)) t := fun t ↦ by
    rw [hz_eq]
    simpa using (hasDerivAt_exp_smul_const' L t).clm_apply (hasDerivAt_const t (u₀, v₀))
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (v t) t := fun t ↦ by
    change HasDerivAt (Prod.fst ∘ z) (v t) t
    simpa [u, v, L] using
      (ContinuousLinearMap.fst ℝ X X).hasFDerivAt.comp_hasDerivAt t (hz_deriv t)
  have hv_deriv : ∀ t : ℝ, HasDerivAt v (A (u t)) t := fun t ↦ by
    change HasDerivAt (Prod.snd ∘ z) (A (u t)) t
    simpa [u, v, L] using
      (ContinuousLinearMap.snd ℝ X X).hasFDerivAt.comp_hasDerivAt t (hz_deriv t)
  have hu_smooth : ContDiff ℝ ⊤ u := by
    have hsmul : ContDiff ℝ ⊤ (fun t : ℝ ↦ t • L) :=
      ((ContinuousLinearMap.id ℝ ℝ).smulRight L).contDiff
    have hexp : ContDiff ℝ ⊤ (fun t : ℝ ↦ NormedSpace.exp (t • L)) :=
      (NormedSpace.contDiff_exp ℝ).comp hsmul
    have happ : ContDiff ℝ ⊤ z := by
      rw [hz_eq]
      exact (ContinuousLinearMap.apply ℝ (X × X) (u₀, v₀)).contDiff.comp hexp
    exact (ContinuousLinearMap.fst ℝ X X).contDiff.comp happ
  have hu0 : u 0 = u₀ := by simp [u, z]
  have hv0 : v 0 = v₀ := by simp [v, z]
  have hdu_eq : deriv u = v := funext fun t ↦ (hu_deriv t).deriv
  refine ⟨u, hu_smooth, hu0, ?_, ?_, ?_⟩
  · rw [hdu_eq, hv0]
  · intro t
    rw [hdu_eq]
    exact (hv_deriv t).deriv
  · intro T _ w w' hw hw' hw0 hw'0 t ht
    let y : ℝ → X := fun s ↦ w s - u s
    let y' : ℝ → X := fun s ↦ w' s - v s
    have hy : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt y (y' s) (Set.Icc 0 T) s :=
      fun s hs ↦ (hw s hs).sub (hu_deriv s).hasDerivWithinAt
    have hy' : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt y' (A (y s)) (Set.Icc 0 T) s := fun s hs ↦ by
      convert (hw' s hs).sub (hv_deriv s).hasDerivWithinAt using 1
      rw [map_sub]
    have hbound : ∀ s ∈ Set.Icc 0 T, ‖A (y s)‖ ≤ ‖A‖ * ‖y s‖ :=
      fun s _ ↦ A.le_opNorm (y s)
    have hmax := TauCeti.max_norm_le_exp_of_second_order hy hy' hbound ht
    have hy0 : y 0 = 0 := sub_eq_zero.mpr (hw0.trans hu0.symm)
    have hy'0 : y' 0 = 0 := sub_eq_zero.mpr (hw'0.trans hv0.symm)
    rw [hy0, hy'0, norm_zero, max_self, zero_mul] at hmax
    have hyt_le : ‖y t‖ ≤ 0 := (le_max_left _ _).trans hmax
    have hyt_zero : y t = 0 := norm_le_zero_iff.mp hyt_le
    exact sub_eq_zero.mp hyt_zero

/-- Global $C^\infty(\mathbb{R}, \mathcal{C}_b^1(\mathbb{R}))$ existence and local $[0, T]$
$C^2$-uniqueness for the 1D bond-based peridynamic Cauchy problem
$\partial_t^2 u(t) = L_C u(t)$, $u(0) = u_0$, $\partial_t u(0) = v_0$. -/
theorem peridynamic_cauchy_wellposed_cb1 (C : ℝ → ℝ) (hC : Integrable C)
    (u₀ v₀ : BoundedC1 ℝ) :
    ∃ u : ℝ → BoundedC1 ℝ,
      ContDiff ℝ ⊤ u ∧
      u 0 = u₀ ∧
      deriv u 0 = v₀ ∧
      (∀ t : ℝ, deriv (deriv u) t = peridynamicCLM C hC (u t)) ∧
      (∀ t x : ℝ, (deriv (deriv u) t : BoundedC1 ℝ) x = peridynamicOp C (u t) x) ∧
      (∀ (T : ℝ), 0 ≤ T → ∀ (w w' : ℝ → BoundedC1 ℝ),
        (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt w (w' t) (Set.Icc 0 T) t) →
        (∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt w' (peridynamicCLM C hC (w t)) (Set.Icc 0 T) t) →
        w 0 = u₀ → w' 0 = v₀ → ∀ t ∈ Set.Icc 0 T, w t = u t) := by
  obtain ⟨u, hsm, hu0, hdu0, hode, huniq⟩ :=
    existsUnique_secondOrderODE_banach (peridynamicCLM C hC) u₀ v₀
  refine ⟨u, hsm, hu0, hdu0, hode, fun t x ↦ ?_, huniq⟩
  rw [hode t, peridynamicCLM_apply]

/-- Global $C^\infty(\mathbb{R}, \mathcal{C}_b^1(\mathbb{R}))$ existence and local $[0, T]$
$C^2$-uniqueness for the finite-horizon 1D bond-based peridynamic Cauchy problem
$\partial_t^2 u(t) = L_{C, \delta} u(t)$, $u(0) = u_0$, $\partial_t u(0) = v_0$. -/
theorem horizonPeridynamic_cauchy_wellposed_cb1 (C : ℝ → ℝ) (δ : ℝ)
    (hC : IntegrableOn C (Set.Icc (-|δ|) |δ|)) (u₀ v₀ : BoundedC1 ℝ) :
    ∃ u : ℝ → BoundedC1 ℝ,
      ContDiff ℝ ⊤ u ∧
      u 0 = u₀ ∧
      deriv u 0 = v₀ ∧
      (∀ t : ℝ, deriv (deriv u) t = horizonPeridynamicCLM C δ hC (u t)) ∧
      (∀ t x : ℝ, (deriv (deriv u) t : BoundedC1 ℝ) x = horizonPeridynamicOp C δ (u t) x) ∧
      (∀ (T : ℝ), 0 ≤ T → ∀ (w w' : ℝ → BoundedC1 ℝ),
        (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt w (w' t) (Set.Icc 0 T) t) →
        (∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt w' (horizonPeridynamicCLM C δ hC (w t)) (Set.Icc 0 T) t) →
        w 0 = u₀ → w' 0 = v₀ → ∀ t ∈ Set.Icc 0 T, w t = u t) := by
  obtain ⟨u, hsm, hu0, hdu0, hode, huniq⟩ :=
    existsUnique_secondOrderODE_banach (horizonPeridynamicCLM C δ hC) u₀ v₀
  refine ⟨u, hsm, hu0, hdu0, hode, fun t x ↦ ?_, huniq⟩
  rw [hode t, horizonPeridynamicCLM_apply]

/-! ### 4. Exact Leibniz Rule for Horizon Differentiation -/

/-- Exact parametric Leibniz rule for differentiating finite-horizon peridynamic integrals
$\delta \mapsto \int_{x - \delta}^{x + \delta}
C(|x - y|)\,(\Phi(x, \delta) - \Phi(y, \delta))\,\mathrm{d}y$
with respect to the horizon parameter $\delta \in \mathbb{R}$. -/
theorem hasDerivAt_horizonPeridynamicOp_param {C : ℝ → ℝ} {Φ Φ_δ : ℝ → ℝ → ℝ}
    (hC : Continuous C) (hΦ_cont : Continuous (Function.uncurry Φ))
    (hΦ_deriv : ∀ y δ, HasDerivAt (fun d ↦ Φ y d) (Φ_δ y δ) δ)
    (hΦ_δ_cont : Continuous (Function.uncurry Φ_δ)) (x δ : ℝ) :
    HasDerivAt
      (fun d ↦ ∫ y in (x - d)..(x + d), C |x - y| * (Φ x d - Φ y d))
      ((∫ y in (x - δ)..(x + δ), C |x - y| * (Φ_δ x δ - Φ_δ y δ)) +
        C |δ| * (2 * Φ x δ - Φ (x - δ) δ - Φ (x + δ) δ))
      δ := by
  let F : ℝ → ℝ → ℝ := fun y d ↦ C |x - y| * (Φ x d - Φ y d)
  let Ft : ℝ → ℝ → ℝ := fun y d ↦ C |x - y| * (Φ_δ x d - Φ_δ y d)
  let A : ℝ := x - |δ| - 2
  let B : ℝ := x + |δ| + 2
  have hK_cont : Continuous (fun p : ℝ × ℝ ↦ C |x - p.1|) :=
    hC.comp (continuous_abs.comp (continuous_const.sub continuous_fst))
  have hF_cont : Continuous (Function.uncurry F) :=
    hK_cont.mul ((hΦ_cont.comp (continuous_const.prodMk continuous_snd)).sub hΦ_cont)
  have hFt_cont : Continuous (Function.uncurry Ft) :=
    hK_cont.mul ((hΦ_δ_cont.comp (continuous_const.prodMk continuous_snd)).sub hΦ_δ_cont)
  have hderiv : ∀ y ∈ Set.Icc A B, ∀ d ∈ Set.Icc (δ - 1) (δ + 1),
      HasDerivAt (fun τ ↦ F y τ) (Ft y d) d := fun y _ d _ ↦
    ((hΦ_deriv x d).sub (hΦ_deriv y d)).const_mul (C |x - y|)
  have hr_mem : ∀ᶠ d in 𝓝 δ, x - d ∈ Set.Icc A B := by
    filter_upwards [Metric.ball_mem_nhds δ one_pos] with d hd
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hd
    exact ⟨by linarith [le_abs_self δ], by linarith [neg_abs_le δ]⟩
  have hs_mem : ∀ᶠ d in 𝓝 δ, x + d ∈ Set.Icc A B := by
    filter_upwards [Metric.ball_mem_nhds δ one_pos] with d hd
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hd
    exact ⟨by linarith [neg_abs_le δ], by linarith [le_abs_self δ]⟩
  have hr : HasDerivAt (fun d ↦ x - d) (-1) δ := (hasDerivAt_id δ).const_sub x
  have hs : HasDerivAt (fun d ↦ x + d) 1 δ := (hasDerivAt_id δ).const_add x
  have hmain := intervalIntegral.hasDerivAt_integral_of_continuousOn one_pos
    hF_cont.continuousOn hFt_cont.continuousOn hderiv hr_mem hs_mem hr hs
  refine hmain.congr_deriv ?_
  have h1 : |x - (x + δ)| = |δ| := by
    rw [show x - (x + δ) = -δ by ring, abs_neg]
  have h2 : |x - (x - δ)| = |δ| := by
    rw [show x - (x - δ) = δ by ring]
  simp only [F, Ft, h1, h2]
  ring

/-- Exact Leibniz rule for horizon differentiation of `horizonPeridynamicOp C δ u x` at any
horizon `δ : ℝ` when `C` and `u` are continuous. -/
theorem hasDerivAt_horizonPeridynamicOp {C u : ℝ → ℝ} (hC : Continuous C) (hu : Continuous u)
    (x δ : ℝ) :
    HasDerivAt (fun d ↦ horizonPeridynamicOp C d u x)
      (C |δ| * (2 * u x - u (x - δ) - u (x + δ))) δ := by
  have h := hasDerivAt_horizonPeridynamicOp_param hC
    (Φ := fun y _ ↦ u y) (Φ_δ := fun _ _ ↦ 0)
    (hu.comp continuous_fst) (fun y d ↦ hasDerivAt_const d (u y)) continuous_const x δ
  simpa [horizonPeridynamicOp] using h

/-- Nonnegative-horizon specialization (`0 ≤ δ`) of `hasDerivAt_horizonPeridynamicOp`. -/
theorem hasDerivAt_horizonPeridynamicOp_of_nonneg {C u : ℝ → ℝ} (hC : Continuous C)
    (hu : Continuous u) (x : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    HasDerivAt (fun d ↦ horizonPeridynamicOp C d u x)
      (C δ * (2 * u x - u (x - δ) - u (x + δ))) δ := by
  simpa [abs_of_nonneg hδ] using hasDerivAt_horizonPeridynamicOp hC hu x δ

/-! ### 5. 2D Polar Bond-Based Peridynamic Operator, Sine-Mode Eigenvalue Identity, and Witnesses -/

/-- Two-dimensional polar bond-based peridynamic operator with micromodulus constant `c` and
horizon `δ`:
$(L_{c, \delta}^{(2)} u)(x, y) = \frac{6 c^2}{\pi \delta^3}
\int_0^{2\pi} \int_0^\delta \bigl(u(x + \xi \cos \varphi, y + \xi \sin \varphi) - u(x, y)\bigr)
\xi\,\mathrm{d}\xi\,\mathrm{d}\varphi$. -/
@[expose]
def peridynamicPolarOp2D (c δ : ℝ) (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (6 * c ^ 2 / (Real.pi * δ ^ 3)) *
    ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ξ in (0 : ℝ)..δ,
      (u (x + ξ * Real.cos φ) (y + ξ * Real.sin φ) - u x y) * ξ

theorem peridynamicPolarOp2D_def (c δ : ℝ) (u : ℝ → ℝ → ℝ) :
    peridynamicPolarOp2D c δ u = fun x y ↦
      (6 * c ^ 2 / (Real.pi * δ ^ 3)) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ξ in (0 : ℝ)..δ,
          (u (x + ξ * Real.cos φ) (y + ξ * Real.sin φ) - u x y) * ξ := rfl

@[simp, grind =]
theorem peridynamicPolarOp2D_apply (c δ : ℝ) (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    peridynamicPolarOp2D c δ u x y =
      (6 * c ^ 2 / (Real.pi * δ ^ 3)) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ξ in (0 : ℝ)..δ,
          (u (x + ξ * Real.cos φ) (y + ξ * Real.sin φ) - u x y) * ξ := rfl

private lemma intervalIntegral_two_pi_zero_of_add_pi_neg {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_anti : ∀ φ, g (φ + Real.pi) = -g φ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ = 0 := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) 0 Real.pi)
    (hg_cont.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
  have hshift : (∫ φ in Real.pi..(2 * Real.pi), g φ) = -∫ φ in (0 : ℝ)..Real.pi, g φ := by
    have hcomp := intervalIntegral.integral_comp_add_right g Real.pi (a := 0) (b := Real.pi)
    rw [zero_add, ← two_mul] at hcomp
    rw [← hcomp]
    simp_rw [hg_anti, intervalIntegral.integral_neg]
  rw [← hsplit, hshift, add_neg_cancel]

private lemma intervalIntegral_two_pi_zero_of_two_pi_sub_neg {g : ℝ → ℝ}
    (h_anti : ∀ φ, g (2 * Real.pi - φ) = -g φ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ = 0 := by
  have hcomp := intervalIntegral.integral_comp_sub_left g (2 * Real.pi)
    (a := 0) (b := 2 * Real.pi)
  rw [sub_self, sub_zero] at hcomp
  have hneg : (∫ φ in (0 : ℝ)..(2 * Real.pi), g (2 * Real.pi - φ)) =
      -∫ φ in (0 : ℝ)..(2 * Real.pi), g φ := by
    simp_rw [h_anti, intervalIntegral.integral_neg]
  linarith

private lemma intervalIntegral_swap_continuous {F : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) (a b c d : ℝ) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y := by
  refine intervalIntegral_intervalIntegral_swap ?_
  exact (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

/-- Exact 2D polar sine-mode eigenvalue identity: `u(x, y) = sin(mBar * x) * sin(nBar * y)` is an
exact eigenfunction of `peridynamicPolarOp2D c δ` with eigenvalue
`- (6 c² / (π δ³)) ∫₀^{2π} ∫₀^δ (1 - cos(mBar ξ cos φ) cos(nBar ξ sin φ)) ξ dξ dφ`. -/
theorem peridynamicPolarOp2D_sin_mode (c δ mBar nBar x y : ℝ) :
    peridynamicPolarOp2D c δ (fun x y ↦ Real.sin (mBar * x) * Real.sin (nBar * y)) x y =
      -((6 * c ^ 2 / (Real.pi * δ ^ 3)) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ξ in (0 : ℝ)..δ,
          (1 - Real.cos (mBar * ξ * Real.cos φ) * Real.cos (nBar * ξ * Real.sin φ)) * ξ) *
        (Real.sin (mBar * x) * Real.sin (nBar * y)) := by
  rw [peridynamicPolarOp2D_apply]
  let F : ℝ → ℝ → ℝ := fun φ ξ ↦
    (Real.sin (mBar * (x + ξ * Real.cos φ)) * Real.sin (nBar * (y + ξ * Real.sin φ)) -
      Real.sin (mBar * x) * Real.sin (nBar * y)) * ξ
  let G : ℝ → ℝ → ℝ := fun φ ξ ↦
    (1 - Real.cos (mBar * ξ * Real.cos φ) * Real.cos (nBar * ξ * Real.sin φ)) * ξ
  have hF_cont : Continuous (Function.uncurry F) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ Real.sin (mBar * (x + p.2 * Real.cos p.1))) :=
      Real.continuous_sin.comp (continuous_const.mul (continuous_const.add
        (continuous_snd.mul (Real.continuous_cos.comp continuous_fst))))
    have h2 : Continuous (fun p : ℝ × ℝ ↦ Real.sin (nBar * (y + p.2 * Real.sin p.1))) :=
      Real.continuous_sin.comp (continuous_const.mul (continuous_const.add
        (continuous_snd.mul (Real.continuous_sin.comp continuous_fst))))
    exact ((h1.mul h2).sub continuous_const).mul continuous_snd
  have hG_cont : Continuous (Function.uncurry G) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ Real.cos (mBar * p.2 * Real.cos p.1)) :=
      Real.continuous_cos.comp ((continuous_const.mul continuous_snd).mul
        (Real.continuous_cos.comp continuous_fst))
    have h2 : Continuous (fun p : ℝ × ℝ ↦ Real.cos (nBar * p.2 * Real.sin p.1)) :=
      Real.continuous_cos.comp ((continuous_const.mul continuous_snd).mul
        (Real.continuous_sin.comp continuous_fst))
    exact (continuous_const.sub (h1.mul h2)).mul continuous_snd
  have hswapF : (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ξ in (0 : ℝ)..δ, F φ ξ) =
      ∫ ξ in (0 : ℝ)..δ, ∫ φ in (0 : ℝ)..(2 * Real.pi), F φ ξ :=
    intervalIntegral_swap_continuous hF_cont 0 (2 * Real.pi) 0 δ
  have hswapG : (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ξ in (0 : ℝ)..δ, G φ ξ) =
      ∫ ξ in (0 : ℝ)..δ, ∫ φ in (0 : ℝ)..(2 * Real.pi), G φ ξ :=
    intervalIntegral_swap_continuous hG_cont 0 (2 * Real.pi) 0 δ
  change (6 * c ^ 2 / (Real.pi * δ ^ 3)) *
      (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ξ in (0 : ℝ)..δ, F φ ξ) =
    -((6 * c ^ 2 / (Real.pi * δ ^ 3)) *
      (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ξ in (0 : ℝ)..δ, G φ ξ)) *
      (Real.sin (mBar * x) * Real.sin (nBar * y))
  rw [hswapF, hswapG]
  have h_inner : ∀ ξ : ℝ, (∫ φ in (0 : ℝ)..(2 * Real.pi), F φ ξ) =
      -(Real.sin (mBar * x) * Real.sin (nBar * y)) *
        (∫ φ in (0 : ℝ)..(2 * Real.pi), G φ ξ) := fun ξ ↦ by
    let t1 : ℝ → ℝ := fun φ ↦ -(Real.sin (mBar * x) * Real.sin (nBar * y)) * G φ ξ
    let t2 : ℝ → ℝ := fun φ ↦ (Real.cos (mBar * x) * Real.sin (nBar * y)) *
      (Real.sin (mBar * ξ * Real.cos φ) * Real.cos (nBar * ξ * Real.sin φ) * ξ)
    let t3 : ℝ → ℝ := fun φ ↦ (Real.sin (mBar * x) * Real.cos (nBar * y)) *
      (Real.cos (mBar * ξ * Real.cos φ) * Real.sin (nBar * ξ * Real.sin φ) * ξ)
    let t4 : ℝ → ℝ := fun φ ↦ (Real.cos (mBar * x) * Real.cos (nBar * y)) *
      (Real.sin (mBar * ξ * Real.cos φ) * Real.sin (nBar * ξ * Real.sin φ) * ξ)
    have ht1_cont : Continuous t1 :=
      continuous_const.mul (hG_cont.comp (continuous_id.prodMk continuous_const))
    have ht2_cont : Continuous t2 := continuous_const.mul
      (((Real.continuous_sin.comp (continuous_const.mul Real.continuous_cos)).mul
        (Real.continuous_cos.comp (continuous_const.mul Real.continuous_sin))).mul continuous_const)
    have ht3_cont : Continuous t3 := continuous_const.mul
      (((Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)).mul
        (Real.continuous_sin.comp (continuous_const.mul Real.continuous_sin))).mul continuous_const)
    have ht4_cont : Continuous t4 := continuous_const.mul
      (((Real.continuous_sin.comp (continuous_const.mul Real.continuous_cos)).mul
        (Real.continuous_sin.comp (continuous_const.mul Real.continuous_sin))).mul continuous_const)
    have hdecomp : (fun φ ↦ F φ ξ) = fun φ ↦ ((t1 φ + t2 φ) + t3 φ) + t4 φ := by
      ext φ
      simp only [F, G, t1, t2, t3, t4]
      rw [mul_add mBar x _, mul_add nBar y _, Real.sin_add, Real.sin_add]
      simp only [mul_assoc]
      ring
    rw [hdecomp,
      intervalIntegral.integral_add (f := fun φ ↦ (t1 φ + t2 φ) + t3 φ) (g := t4)
        ((ht1_cont.add ht2_cont).add ht3_cont |>.intervalIntegrable _ _)
        (ht4_cont.intervalIntegrable _ _),
      intervalIntegral.integral_add (f := fun φ ↦ t1 φ + t2 φ) (g := t3)
        ((ht1_cont.add ht2_cont).intervalIntegrable _ _)
        (ht3_cont.intervalIntegrable _ _),
      intervalIntegral.integral_add (f := t1) (g := t2)
        (ht1_cont.intervalIntegrable _ _)
        (ht2_cont.intervalIntegrable _ _)]
    have ht2_zero : ∫ φ in (0 : ℝ)..(2 * Real.pi), t2 φ = 0 :=
      intervalIntegral_two_pi_zero_of_add_pi_neg ht2_cont fun φ ↦ by
        simp only [t2, Real.cos_add_pi, Real.sin_add_pi, mul_neg, Real.sin_neg, Real.cos_neg]
        ring
    have ht3_zero : ∫ φ in (0 : ℝ)..(2 * Real.pi), t3 φ = 0 :=
      intervalIntegral_two_pi_zero_of_add_pi_neg ht3_cont fun φ ↦ by
        simp only [t3, Real.cos_add_pi, Real.sin_add_pi, mul_neg, Real.sin_neg, Real.cos_neg]
        ring
    have ht4_zero : ∫ φ in (0 : ℝ)..(2 * Real.pi), t4 φ = 0 :=
      intervalIntegral_two_pi_zero_of_two_pi_sub_neg fun φ ↦ by
        simp only [t4, Real.cos_two_pi_sub, Real.sin_two_pi_sub, mul_neg, Real.sin_neg]
        ring
    rw [ht2_zero, ht3_zero, ht4_zero, add_zero, add_zero, add_zero]
    exact intervalIntegral.integral_const_mul _ _
  simp_rw [h_inner, intervalIntegral.integral_const_mul]
  ring

/-! ### 6. Concrete Benchmark & Sharpness Witnesses -/

/-- Explicit $C^\infty$ dispersion plane-wave witness $U(t, x) = \cosh(\omega_C(k) t) \cos(k x)$
solving $\partial_t^2 U(t, x) = (L_C U(t))(x)$ for any even kernel $C \in L^1(\mathbb{R})$ with
$C \ge 0$. -/
theorem peridynamicDispersion_cosh_cos_solution {C : ℝ → ℝ} (hC_even : Function.Even C)
    (hC_int : Integrable C) (hC_nonneg : ∀ ξ, 0 ≤ C ξ) (k t x : ℝ) :
    deriv (deriv (fun τ ↦ Real.cosh (peridynamicDispersionFreq C k * τ) * Real.cos (k * x))) t =
      peridynamicOp C
        (fun y ↦ Real.cosh (peridynamicDispersionFreq C k * t) * Real.cos (k * y)) x ∧
      Real.cosh (peridynamicDispersionFreq C k * 0) * Real.cos (k * x) = Real.cos (k * x) ∧
      deriv (fun τ ↦ Real.cosh (peridynamicDispersionFreq C k * τ) * Real.cos (k * x)) 0 = 0 := by
  let freq : ℝ := peridynamicDispersionFreq C k
  let U : ℝ → ℝ → ℝ := fun τ y ↦ Real.cosh (freq * τ) * Real.cos (k * y)
  have h1 : ∀ τ,
      HasDerivAt (fun s ↦ U s x) (Real.sinh (freq * τ) * freq * Real.cos (k * x)) τ :=
    fun τ ↦ by
      have hcosh : HasDerivAt (fun s ↦ Real.cosh (freq * s)) (Real.sinh (freq * τ) * freq) τ :=
        ((Real.hasDerivAt_cosh (freq * τ)).comp τ
          ((hasDerivAt_id τ).const_mul freq)).congr_deriv (by ring)
      exact hcosh.mul_const (Real.cos (k * x))
  have h2 : HasDerivAt (fun τ ↦ Real.sinh (freq * τ) * freq * Real.cos (k * x))
      (freq ^ 2 * (Real.cosh (freq * t) * Real.cos (k * x))) t := by
    have hsinh : HasDerivAt (fun s ↦ Real.sinh (freq * s) * freq)
        (freq ^ 2 * Real.cosh (freq * t)) t :=
      (((Real.hasDerivAt_sinh (freq * t)).comp t
        ((hasDerivAt_id t).const_mul freq)).mul_const freq).congr_deriv (by ring)
    exact (hsinh.mul_const (Real.cos (k * x))).congr_deriv (by ring)
  have hd1_eq :
      deriv (fun τ ↦ U τ x) = fun τ ↦ Real.sinh (freq * τ) * freq * Real.cos (k * x) :=
    funext fun τ ↦ (h1 τ).deriv
  have hfreq_sq : freq ^ 2 = peridynamicModulus C k :=
    Real.sq_sqrt (peridynamicModulus_nonneg hC_nonneg k)
  refine ⟨?_, ?_, ?_⟩
  · change deriv (deriv (fun τ ↦ U τ x)) t = peridynamicOp C (U t) x
    rw [hd1_eq, h2.deriv, hfreq_sq]
    have hop : peridynamicOp C (U t) x =
        Real.cosh (freq * t) * peridynamicOp C (fun y ↦ Real.cos (k * y)) x := by
      simp only [U, peridynamicOp_apply]
      have hmul : (fun y ↦ C |x - y| * (Real.cosh (freq * t) * Real.cos (k * x) -
          Real.cosh (freq * t) * Real.cos (k * y))) =
          fun y ↦ Real.cosh (freq * t) * (C |x - y| * (Real.cos (k * x) - Real.cos (k * y))) := by
        ext y; ring
      rw [hmul, integral_const_mul]
    rw [hop, peridynamicOp_cos_eq hC_even hC_int k x]
    ring
  · dsimp [U]
    rw [mul_zero, Real.cosh_zero, one_mul]
  · change deriv (fun τ ↦ U τ x) 0 = 0
    rw [hd1_eq]
    simp

/-- $\mathcal{C}_b^1(\mathbb{R})$ dispersion wave witness: `u t = cosh(ω(k) t) • cosMode k` solves
the Banach-valued second-order Cauchy problem `u'' = peridynamicCLM C hC u`. -/
theorem peridynamicDispersion_cosh_cos_cb1 {C : ℝ → ℝ} (hC_even : Function.Even C)
    (hC_int : Integrable C) (hC_nonneg : ∀ ξ, 0 ≤ C ξ) (k t : ℝ) :
    (Real.cosh (peridynamicDispersionFreq C k * 0) • BoundedC1.cosMode k) =
      BoundedC1.cosMode k ∧
      deriv (fun τ : ℝ ↦ Real.cosh (peridynamicDispersionFreq C k * τ) • BoundedC1.cosMode k) 0 =
        0 ∧
      deriv (deriv (fun τ : ℝ ↦
        Real.cosh (peridynamicDispersionFreq C k * τ) • BoundedC1.cosMode k)) t =
        peridynamicCLM C hC_int
          (Real.cosh (peridynamicDispersionFreq C k * t) • BoundedC1.cosMode k) := by
  let freq : ℝ := peridynamicDispersionFreq C k
  let u : ℝ → BoundedC1 ℝ := fun τ ↦ Real.cosh (freq * τ) • BoundedC1.cosMode k
  have h1 : ∀ τ,
      HasDerivAt u ((Real.sinh (freq * τ) * freq) • BoundedC1.cosMode k) τ := fun τ ↦ by
    have hcosh : HasDerivAt (fun s ↦ Real.cosh (freq * s)) (Real.sinh (freq * τ) * freq) τ :=
      ((Real.hasDerivAt_cosh (freq * τ)).comp τ
        ((hasDerivAt_id τ).const_mul freq)).congr_deriv (by ring)
    exact hcosh.smul_const (BoundedC1.cosMode k)
  have h2 : HasDerivAt (fun τ ↦ (Real.sinh (freq * τ) * freq) • BoundedC1.cosMode k)
      ((freq ^ 2 * Real.cosh (freq * t)) • BoundedC1.cosMode k) t := by
    have hsinh : HasDerivAt (fun s ↦ Real.sinh (freq * s) * freq)
        (freq ^ 2 * Real.cosh (freq * t)) t :=
      (((Real.hasDerivAt_sinh (freq * t)).comp t
        ((hasDerivAt_id t).const_mul freq)).mul_const freq).congr_deriv (by ring)
    exact hsinh.smul_const (BoundedC1.cosMode k)
  have hd1_eq : deriv u = fun τ ↦ (Real.sinh (freq * τ) * freq) • BoundedC1.cosMode k :=
    funext fun τ ↦ (h1 τ).deriv
  have hfreq_sq : freq ^ 2 = peridynamicModulus C k :=
    Real.sq_sqrt (peridynamicModulus_nonneg hC_nonneg k)
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_zero, Real.cosh_zero, one_smul]
  · change deriv u 0 = 0
    rw [hd1_eq]
    simp
  · change deriv (deriv u) t = peridynamicCLM C hC_int (u t)
    rw [hd1_eq, h2.deriv, hfreq_sq]
    dsimp only [u]
    rw [map_smul, peridynamicCLM_cosMode hC_even hC_int k, smul_smul, mul_comm]

/-- Non-differentiable tent micromodulus kernel $C(\xi) = \max(0, 1 - |\xi|)$ supported on
$[-1, 1]$. -/
@[expose]
def tentKernel (ξ : ℝ) : ℝ := max 0 (1 - |ξ|)

theorem tentKernel_even : Function.Even tentKernel := fun ξ ↦ by
  simp [tentKernel]

theorem tentKernel_nonneg (ξ : ℝ) : 0 ≤ tentKernel ξ :=
  le_max_left 0 _

theorem tentKernel_integrable : Integrable tentKernel := by
  have hcont : Continuous tentKernel :=
    continuous_const.max (continuous_const.sub continuous_abs)
  have hsupp : HasCompactSupport tentKernel :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun ξ hξ ↦ by
      rw [Function.mem_support, tentKernel] at hξ
      have hpos : 0 < 1 - |ξ| := by
        by_contra hle
        exact hξ (max_eq_left (not_lt.mp hle))
      exact abs_le.mp (by linarith)
  exact hcont.integrable_of_hasCompactSupport hsupp

/-- Operator norm bound `‖peridynamicCLM tentKernel tentKernel_integrable‖ ≤ 2` for the
non-differentiable tent kernel. -/
theorem norm_peridynamicCLM_tentKernel_le :
    ‖peridynamicCLM tentKernel tentKernel_integrable‖ ≤ 2 := by
  have hle := norm_peridynamicCLM_le tentKernel tentKernel_integrable tentKernel_even
  have hint_le : (∫ z, |tentKernel z|) ≤ 1 := by
    have heq : (fun z ↦ |tentKernel z|) = (Set.Icc (-1 : ℝ) 1).indicator tentKernel := by
      ext z
      by_cases hz : z ∈ Set.Icc (-1 : ℝ) 1
      · simp [hz, abs_of_nonneg (tentKernel_nonneg z)]
      · have hzero : tentKernel z = 0 := by
          rw [tentKernel, max_eq_left_iff]
          by_contra hgt
          exact hz (abs_le.mp (by linarith))
        simp [hz, hzero]
    rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num)]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (tentKernel_integrable.intervalIntegrable (a := (-1 : ℝ)) (b := 0))
      (tentKernel_integrable.intervalIntegrable (a := (0 : ℝ)) (b := 1))
    have hleft : ∫ z in (-1 : ℝ)..0, tentKernel z = ∫ z in (-1 : ℝ)..0, (1 + z) := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hz
      rw [tentKernel, abs_of_nonpos hz.2, max_eq_right (by linarith [hz.1])]
      ring
    have hright : ∫ z in (0 : ℝ)..1, tentKernel z = ∫ z in (0 : ℝ)..1, (1 - z) := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hz
      rw [tentKernel, abs_of_nonneg hz.1, max_eq_right (by linarith [hz.2])]
    have hid_int : ∀ a b : ℝ, IntervalIntegrable (fun z : ℝ ↦ z) volume a b :=
      fun a b ↦ continuous_id.intervalIntegrable a b
    have hval1 : (∫ z in (-1 : ℝ)..0, (1 + z)) = 1 / 2 := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hid_int _ _),
        intervalIntegral.integral_const, integral_id]
      norm_num
    have hval2 : (∫ z in (0 : ℝ)..1, (1 - z)) = 1 / 2 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hid_int _ _),
        intervalIntegral.integral_const, integral_id]
      norm_num
    linarith
  linarith

/-- Concrete moving-horizon Leibniz witness: for $C(r) = 1$ and $u(y) = y^2$, the horizon map
$\delta \mapsto L_{C, \delta} u(x)$ has derivative $-2 \delta^2$ at any $\delta \in \mathbb{R}$. -/
theorem hasDerivAt_horizonPeridynamicOp_sq_witness (x δ : ℝ) :
    HasDerivAt (fun d ↦ horizonPeridynamicOp (fun _ ↦ 1) d (fun y ↦ y ^ 2) x)
      (-2 * δ ^ 2) δ := by
  refine (hasDerivAt_horizonPeridynamicOp continuous_const (continuous_pow 2) x δ).congr_deriv ?_
  ring

/-- Concrete parametric moving-horizon Leibniz witness: for $C(r) = 1$ and $\Phi(y, d) = d y^2$,
differentiating around $x = 0$ yields interior contribution $-\frac{2}{3} \delta^3$ and boundary
contribution $-2 \delta^3$, summing to $-\frac{8}{3} \delta^3$. -/
theorem hasDerivAt_horizonPeridynamicOp_param_witness (δ : ℝ) :
    HasDerivAt
      (fun d ↦ ∫ y in (0 - d)..(0 + d), (1 : ℝ) * (d * 0 ^ 2 - d * y ^ 2))
      (-8 / 3 * δ ^ 3) δ := by
  have h := hasDerivAt_horizonPeridynamicOp_param (C := fun _ ↦ 1)
    (Φ := fun y d ↦ d * y ^ 2) (Φ_δ := fun y _ ↦ y ^ 2)
    continuous_const (continuous_snd.mul (continuous_fst.pow 2))
    (fun y d ↦ by simpa using (hasDerivAt_id d).mul_const (y ^ 2))
    (continuous_fst.pow 2) 0 δ
  refine h.congr_deriv ?_
  have hint : (∫ y in (0 - δ)..(0 + δ), (1 : ℝ) * (0 ^ 2 - y ^ 2)) = -2 / 3 * δ ^ 3 := by
    have heq : (fun y : ℝ ↦ (1 : ℝ) * (0 ^ 2 - y ^ 2)) = fun y ↦ -(y ^ 2) := by
      ext y; ring
    rw [heq, intervalIntegral.integral_neg, integral_pow]
    ring
  rw [hint]
  ring

/-- Concrete 2D polar sine-mode witness at $c = 1, \delta = 1, \bar{m} = 1, \bar{n} = 0$:
the sine mode $\sin(x) \sin(0 \cdot y)$ vanishes identically and is annihilated by
`peridynamicPolarOp2D 1 1`. -/
theorem peridynamicPolarOp2D_sin_mode_witness (x y : ℝ) :
    peridynamicPolarOp2D 1 1 (fun x y ↦ Real.sin x * Real.sin (0 * y)) x y = 0 := by
  simp [Real.sin_zero]

end TauCeti.PDE

end

end
