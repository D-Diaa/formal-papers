/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.DolbeaultResolvent
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.LinearAlgebra.Trace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Basic

/-!
# Pointwise Dolbeault Fiber, Resolvent Kernel Operator, and Global Trace Formula

This module constructs the pointwise fiber `ZeroQFiber E M q x`, the bounded evaluation and
Riesz-kernel operators for the iterated Dolbeault resolvent `R_{q, ε}^{n + 1}`, and proves the
exact global resolvent kernel trace formula:

`holomorphicLefschetzNumber E f hf hJf =`
`  ∑ q ∈ range (n + 1), (-1)^q * ∫ x, kernelTraceIntegrand ... x dV(x)`.

## Main declarations

* `TauCeti.ZeroQFiber`, `TauCeti.evalZeroQFiber`, `TauCeti.chartLiftZeroQFiber`
* `TauCeti.fiberPullback`, `TauCeti.exists_fiberPullback_norm_bound`
* `TauCeti.haarScale_mul_chartVolumeDensity_eq_one_of_flat`,
  `TauCeti.zeroQFiber_inner_chartLiftZeroQFiber_of_flat`
* `TauCeti.resolventEvalOp`, `TauCeti.resolventKernelOp`
* `TauCeti.kernelTraceIntegrand`, `TauCeti.integrable_kernelTraceIntegrand`
* `TauCeti.holomorphicLefschetzNumber_eq_sum_integral_kernelTraceIntegrand`
-/

public section

noncomputable section

open Bundle Complex Filter MeasureTheory Metric Module Set Topology
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

/-! ### Part 1: Pointwise `(0, q)`-Fiber `ZeroQFiber` and `fiberPullback` -/

/-- Wrapper around the fiber of `(0, q)`-forms at `x : M`, equipped with the Riemannian Hermitian
inner product `hermitianFormInner (0 + q)`. -/
structure ZeroQFiber (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] (q : ℕ) (x : M) where
  /-- Underlying `(0, q)`-form on `TangentSpace 𝓘(ℝ, E) x`. -/
  val : {w : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (0 + q)]→L[ℝ] ℂ //
    w.IsOfType ((ofComplexManifold E M).toEndomorphism x) 0 q}

section ZeroQFiberAlgebra

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

@[ext]
theorem ZeroQFiber.ext {q : ℕ} {x : M} {u v : ZeroQFiber E M q x} (h : u.val.1 = v.val.1) :
    u = v := by
  cases u; cases v; congr; exact Subtype.ext h

instance {q : ℕ} {x : M} : AddCommGroup (ZeroQFiber E M q x) where
  zero := ⟨⟨0, ContinuousAlternatingMap.isOfType_iff.2 ⟨rfl, by simp⟩⟩⟩
  add u v := ⟨⟨u.val.1 + v.val.1, u.val.2.add v.val.2⟩⟩
  neg u := ⟨⟨-u.val.1, u.val.2.neg⟩⟩
  sub u v := ⟨⟨u.val.1 - v.val.1, u.val.2.sub v.val.2⟩⟩
  add_assoc a b c := ZeroQFiber.ext (add_assoc a.val.1 b.val.1 c.val.1)
  zero_add a := ZeroQFiber.ext (zero_add a.val.1)
  add_zero a := ZeroQFiber.ext (add_zero a.val.1)
  add_comm a b := ZeroQFiber.ext (add_comm a.val.1 b.val.1)
  neg_add_cancel a := ZeroQFiber.ext (neg_add_cancel a.val.1)
  sub_eq_add_neg a b := ZeroQFiber.ext (sub_eq_add_neg a.val.1 b.val.1)
  nsmul n a := ⟨⟨n • a.val.1, by
    simpa [Nat.cast_smul_eq_nsmul] using a.val.2.smul (n : ℂ)⟩⟩
  nsmul_zero a := ZeroQFiber.ext (zero_nsmul a.val.1)
  nsmul_succ n a := ZeroQFiber.ext (succ_nsmul a.val.1 n)
  zsmul n a := ⟨⟨n • a.val.1, by
    simpa [Int.cast_smul_eq_zsmul] using a.val.2.smul (n : ℂ)⟩⟩
  zsmul_zero' a := ZeroQFiber.ext (zero_zsmul a.val.1)
  zsmul_succ' n a := ZeroQFiber.ext (SubNegMonoid.zsmul_succ' n a.val.1)
  zsmul_neg' n a := ZeroQFiber.ext (SubNegMonoid.zsmul_neg' n a.val.1)

instance {q : ℕ} {x : M} : Module ℂ (ZeroQFiber E M q x) where
  smul c u := ⟨⟨c • u.val.1, u.val.2.smul c⟩⟩
  one_smul a := ZeroQFiber.ext (one_smul ℂ a.val.1)
  mul_smul c d a := ZeroQFiber.ext (mul_smul c d a.val.1)
  smul_zero c := ZeroQFiber.ext (smul_zero c)
  smul_add c a b := ZeroQFiber.ext (smul_add c a.val.1 b.val.1)
  add_smul c d a := ZeroQFiber.ext (add_smul c d a.val.1)
  zero_smul a := ZeroQFiber.ext (zero_smul ℂ a.val.1)

@[simp] theorem ZeroQFiber.val_zero {q : ℕ} {x : M} :
    (0 : ZeroQFiber E M q x).val.1 = 0 := (rfl)
@[simp] theorem ZeroQFiber.val_add {q : ℕ} {x : M} (u v : ZeroQFiber E M q x) :
    (u + v).val.1 = u.val.1 + v.val.1 := (rfl)
@[simp] theorem ZeroQFiber.val_neg {q : ℕ} {x : M} (u : ZeroQFiber E M q x) :
    (-u).val.1 = -u.val.1 := (rfl)
@[simp] theorem ZeroQFiber.val_sub {q : ℕ} {x : M} (u v : ZeroQFiber E M q x) :
    (u - v).val.1 = u.val.1 - v.val.1 := (rfl)
@[simp] theorem ZeroQFiber.val_smul {q : ℕ} {x : M} (c : ℂ) (u : ZeroQFiber E M q x) :
    (c • u).val.1 = c • u.val.1 := (rfl)

/-- Evaluate a smooth `(0, q)`-form at a point `x : M` as an element of `ZeroQFiber E M q x`. -/
def evalZeroQFiber (q : ℕ) (x : M) :
    (ofComplexManifold E M).typeForms (F := ℂ) 0 q →ₗ[ℂ] ZeroQFiber E M q x where
  toFun α := ⟨⟨α.1.1 x, (((ofComplexManifold E M).mem_typeForms 0 q _).1 α.2).apply x⟩⟩
  map_add' _ _ := ZeroQFiber.ext rfl
  map_smul' _ _ := ZeroQFiber.ext rfl

@[simp]
theorem evalZeroQFiber_val (q : ℕ) (x : M) (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    (evalZeroQFiber q x α).val.1 = α.1.1 x := (rfl)

/-- Chart-model linear equivalence `↥(zeroQSubmodule n q) ≃ₗ[ℂ] ZeroQFiber E M q (chartPt eE x₀ y)`
for `y ∈ chartDomain eE x₀`. -/
def chartLiftZeroQFiber [FiniteDimensional ℂ E] {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q : ℕ)
    {y : CoordinateSpace (2 * n)} (hy : y ∈ chartDomain eE x₀) :
    ↥(zeroQSubmodule n q) ≃ₗ[ℂ] ZeroQFiber E M q (chartPt eE x₀ y) where
  toFun u := ⟨⟨((castZeroAddForm q).symm (zeroQToForm n q u)).compContinuousLinearMap
      ((chartCoordCLE eE).toContinuousLinearMap.comp
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousLinearMapAt ℝ
          (chartPt eE x₀ y))), by
    have hp : chartPt eE x₀ y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet :=
      chartPt_mem_source eE x₀ hy
    have hu : ((castZeroAddForm q).symm (zeroQToForm n q u)).IsOfType (stdComplexStruct n) 0 q :=
      castZeroAddForm_symm_isOfType (zeroQToForm_isOfType n q u)
    refine hu.compContinuousLinearMap fun v ↦ ?_
    set L : TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ y) →L[ℝ] CoordinateSpace (2 * n) :=
      (chartCoordCLE eE).toContinuousLinearMap.comp
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousLinearMapAt ℝ (chartPt eE x₀ y))
    have hinv : chartTangentMap eE x₀ y (L v) = v := by
      simp only [L, chartTangentMap_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
      exact (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL_continuousLinearMapAt (R := ℝ) hp v
    have hL_ctm (w : CoordinateSpace (2 * n)) : L (chartTangentMap eE x₀ y w) = w := by
      simp only [L, chartTangentMap_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, Trivialization.continuousLinearMapAt_symmL _ hp,
        ContinuousLinearEquiv.apply_symm_apply]
    symm
    calc L ((ofComplexManifold E M).toEndomorphism (chartPt eE x₀ y) v)
        = L ((ofComplexManifold E M).toEndomorphism (chartPt eE x₀ y)
            (chartTangentMap eE x₀ y (L v))) := by rw [hinv]
      _ = L (chartTangentMap eE x₀ y (stdComplexStruct n (L v))) := by
            rw [chartTangentMap_stdComplexStruct eE x₀ hy (L v)]
      _ = stdComplexStruct n (L v) := hL_ctm _⟩⟩
  invFun w := formToZeroQ n q (castZeroAddForm q
    (w.val.1.compContinuousLinearMap (chartTangentMap eE x₀ y)))
  map_add' u₁ u₂ := ZeroQFiber.ext (by ext v; simp [map_add])
  map_smul' c u := ZeroQFiber.ext (by ext v; simp [map_smul])
  left_inv u := by
    have hp : chartPt eE x₀ y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet :=
      chartPt_mem_source eE x₀ hy
    have hcomp : ((((castZeroAddForm q).symm (zeroQToForm n q u)).compContinuousLinearMap
        ((chartCoordCLE eE).toContinuousLinearMap.comp
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousLinearMapAt ℝ
            (chartPt eE x₀ y)))).compContinuousLinearMap
        (chartTangentMap eE x₀ y)) = (castZeroAddForm q).symm (zeroQToForm n q u) := by
      ext v
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      congr 1; funext i
      simp only [Function.comp_apply, chartTangentMap_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, Trivialization.continuousLinearMapAt_symmL _ hp,
        ContinuousLinearEquiv.apply_symm_apply]
    change formToZeroQ n q (castZeroAddForm q _) = u
    rw [hcomp, LinearIsometryEquiv.apply_symm_apply, formToZeroQ_zeroQToForm]
  right_inv w := by
    have hp : chartPt eE x₀ y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet :=
      chartPt_mem_source eE x₀ hy
    have hty : (castZeroAddForm q
        (w.val.1.compContinuousLinearMap (chartTangentMap eE x₀ y))).IsOfType
        (stdComplexStruct n) 0 q :=
      castZeroAddForm_isOfType (w.val.2.compContinuousLinearMap fun v ↦
        chartTangentMap_stdComplexStruct eE x₀ hy v)
    apply ZeroQFiber.ext
    change ((castZeroAddForm q).symm (zeroQToForm n q (formToZeroQ n q (castZeroAddForm q
      (w.val.1.compContinuousLinearMap (chartTangentMap eE x₀ y)))))).compContinuousLinearMap
      ((chartCoordCLE eE).toContinuousLinearMap.comp
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousLinearMapAt ℝ
          (chartPt eE x₀ y))) = w.val.1
    rw [zeroQToForm_formToZeroQ, hty.typeProjection_self, LinearIsometryEquiv.symm_apply_apply]
    ext v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1; funext i
    simp only [Function.comp_apply, chartTangentMap_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    exact (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL_continuousLinearMapAt (R := ℝ) hp _

theorem chartLiftZeroQFiber_val_eq_comp [FiniteDimensional ℂ E] {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q : ℕ)
    {y : CoordinateSpace (2 * n)} (hy : y ∈ chartDomain eE x₀) (u : ↥(zeroQSubmodule n q)) :
    (chartLiftZeroQFiber eE x₀ q hy u).val.1 =
      ((castZeroAddForm q).symm (zeroQToForm n q u)).compContinuousLinearMap
        ((chartCoordCLE eE).toContinuousLinearMap.comp
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousLinearMapAt ℝ
            (chartPt eE x₀ y))) := (rfl)

theorem chartLiftZeroQFiber_chartZeroQ [FiniteDimensional ℂ E] {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) {q : ℕ}
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q)
    {y : CoordinateSpace (2 * n)} (hy : y ∈ chartDomain eE x₀) :
    chartLiftZeroQFiber eE x₀ q hy (chartZeroQ eE x₀ α y) =
      evalZeroQFiber q (chartPt eE x₀ y) α := by
  have hsymm : (chartLiftZeroQFiber eE x₀ q hy).symm (evalZeroQFiber q (chartPt eE x₀ y) α) =
      chartZeroQ eE x₀ α y := by
    rw [chartZeroQ_def, chartPullbackForm_eq_comp_chartTangentMap eE x₀ α.1.1 hy]
    rfl
  rw [← hsymm, LinearEquiv.apply_symm_apply]

@[simp]
theorem chartLiftZeroQFiber_val [FiniteDimensional ℂ E] [T2Space M] {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q : ℕ)
    {y : CoordinateSpace (2 * n)} (hy : y ∈ chartDomain eE x₀) (u : ↥(zeroQSubmodule n q)) :
    (chartLiftZeroQFiber eE x₀ q hy u).val.1 = chartLiftForm eE x₀ q y u := by
  obtain ⟨χ, hχ, hχ_sub, hχ_one⟩ :=
    exists_schwartz_one_nhds_tsupport_subset eE x₀ isCompact_singleton
      (Set.singleton_subset_iff.mpr hy)
  let g : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n q) := fun z ↦ χ z • u
  have hg_cd : ContDiff ℝ ∞ g := (χ.smooth ⊤).smul contDiff_const
  have hg_supp : HasCompactSupport g :=
    hχ.mono (Function.support_subset_iff'.mpr fun z hz ↦ by
      simp [g, Function.notMem_support.mp hz])
  have hg_sub : tsupport g ⊆ chartDomain eE x₀ :=
    (closure_mono (Function.support_subset_iff'.mpr fun z hz ↦ by
      simp [g, Function.notMem_support.mp hz])).trans hχ_sub
  let α := pushChartZeroQ eE x₀ g hg_cd hg_supp hg_sub
  have hcz : chartZeroQ eE x₀ α y = u := by
    rw [chartZeroQ_pushChartZeroQ eE x₀ hg_cd hg_supp hg_sub hy]
    simp only [g, (hχ_one y (Set.mem_singleton y)).self_of_nhds, one_smul]
  rw [← hcz, chartLiftZeroQFiber_chartZeroQ eE x₀ α hy, evalZeroQFiber_val,
    chartLiftForm_chartZeroQ eE x₀ α hy]

instance finiteDimensional_zeroQFiber [FiniteDimensional ℂ E] {q : ℕ} {x : M} :
    FiniteDimensional ℂ (ZeroQFiber E M q x) := by
  let n := Module.finrank ℂ E
  let eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv.trans
      (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toContinuousLinearEquiv
  have hy : chartMap eE x x ∈ chartDomain eE x :=
    chartMap_mem_chartDomain eE x (mem_chart_source E x)
  have hpt : chartPt eE x (chartMap eE x x) = x :=
    chartPt_chartMap eE x (mem_chart_source E x)
  have e : ↥(zeroQSubmodule n q) ≃ₗ[ℂ] ZeroQFiber E M q x :=
    hpt ▸ chartLiftZeroQFiber eE x q hy
  exact e.finiteDimensional

theorem finrank_zeroQFiber_eq [FiniteDimensional ℂ E] {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (q : ℕ) (x : M) :
    Module.finrank ℂ (ZeroQFiber E M q x) = Module.finrank ℂ ↥(zeroQSubmodule n q) := by
  have hy : chartMap eE x x ∈ chartDomain eE x :=
    chartMap_mem_chartDomain eE x (mem_chart_source E x)
  have hpt : chartPt eE x (chartMap eE x x) = x :=
    chartPt_chartMap eE x (mem_chart_source E x)
  have e : ↥(zeroQSubmodule n q) ≃ₗ[ℂ] ZeroQFiber E M q x :=
    hpt ▸ chartLiftZeroQFiber eE x q hy
  exact e.finrank_eq.symm

end ZeroQFiberAlgebra

/-- Pointwise Riemannian Hermitian inner product core on `ZeroQFiber E M q x`. -/
instance zeroQFiberCore (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] (q : ℕ) (x : M) :
    InnerProductSpace.Core ℂ (ZeroQFiber E M q x) where
  inner u v :=
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    hermitianFormInner (TangentSpace 𝓘(ℝ, E) x) (0 + q) u.val.1 v.val.1
  conj_inner_symm u v := by
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    exact hermitianFormInner_conj_symm v.val.1 u.val.1
  re_inner_nonneg u := by
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    rw [RCLike.re_to_complex, hermitianFormInner_self_eq_ofReal, Complex.ofReal_re]
    exact hermitianFormNormSq_nonneg u.val.1
  add_left u₁ u₂ v := by
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    exact hermitianFormInner_add_left u₁.val.1 u₂.val.1 v.val.1
  smul_left u v c := by
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    exact hermitianFormInner_smul_left c u.val.1 v.val.1
  definite u h := by
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    refine ZeroQFiber.ext (hermitianFormNormSq_eq_zero.mp ?_)
    rw [hermitianFormInner_self_eq_ofReal] at h
    exact Complex.ofReal_eq_zero.mp h

section ZeroQFiberMetric

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

instance zeroQFiberNormedAddCommGroup {q : ℕ} {x : M} :
    NormedAddCommGroup (ZeroQFiber E M q x) :=
  (zeroQFiberCore E M q x).toNormedAddCommGroup

instance zeroQFiberInnerProductSpace {q : ℕ} {x : M} :
    InnerProductSpace ℂ (ZeroQFiber E M q x) :=
  InnerProductSpace.ofCore (zeroQFiberCore E M q x).toCore

theorem zeroQFiber_inner {q : ℕ} {x : M} (u v : ZeroQFiber E M q x) :
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    ⟪u, v⟫_ℂ = hermitianFormInner (TangentSpace 𝓘(ℝ, E) x) (0 + q) u.val.1 v.val.1 := (rfl)

theorem zeroQFiber_norm_sq {q : ℕ} {x : M} (u : ZeroQFiber E M q x) :
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    ‖u‖ ^ 2 = hermitianFormNormSq (TangentSpace 𝓘(ℝ, E) x) (0 + q) u.val.1 := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, zeroQFiber_inner,
    hermitianFormInner_self_eq_ofReal, Complex.ofReal_re]

theorem zeroQFiber_norm_eq_sqrt {q : ℕ} {x : M} (u : ZeroQFiber E M q x) :
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    ‖u‖ = √(hermitianFormNormSq (TangentSpace 𝓘(ℝ, E) x) (0 + q) u.val.1) := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  dsimp only
  rw [← zeroQFiber_norm_sq u, Real.sqrt_sq (norm_nonneg u)]

private theorem hermitianFormInner_castZeroAddForm_symm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (q : ℕ)
    (α β : V [⋀^Fin q]→L[ℝ] ℂ) :
    hermitianFormInner V (0 + q) ((castZeroAddForm q).symm α)
        ((castZeroAddForm q).symm β) =
      hermitianFormInner V q α β := by
  have hgen : ∀ (k : ℕ) (hk : k = q) (γ δ : V [⋀^Fin q]→L[ℝ] ℂ),
      hermitianFormInner V k
        { γ.toAlternatingMap.domDomCongr (finCongr hk).symm with
          cont := γ.cont.comp (continuous_pi fun i ↦ continuous_apply _) }
        { δ.toAlternatingMap.domDomCongr (finCongr hk).symm with
          cont := δ.cont.comp (continuous_pi fun i ↦ continuous_apply _) } =
        hermitianFormInner V q γ δ := by
    rintro k rfl γ δ
    have h (η : V [⋀^Fin k]→L[ℝ] ℂ) :
        ({ η.toAlternatingMap.domDomCongr (finCongr rfl).symm with
            cont := η.cont.comp (continuous_pi fun i ↦ continuous_apply _) } :
          V [⋀^Fin k]→L[ℝ] ℂ) = η := by ext v; rfl
    rw [h, h]
  have hcast (γ : V [⋀^Fin q]→L[ℝ] ℂ) : (castZeroAddForm q).symm γ =
      { γ.toAlternatingMap.domDomCongr (finCongr (Nat.zero_add q)).symm with
        cont := γ.cont.comp (continuous_pi fun i ↦ continuous_apply _) } := by
    ext v; exact castZeroAddForm_symm_apply q γ v
  rw [hcast α, hcast β]
  exact hgen (0 + q) (Nat.zero_add q) α β

/-- At any flat-metric chart point, `chartLiftZeroQFiber` preserves the Hermitian inner product. -/
theorem zeroQFiber_inner_chartLiftZeroQFiber_of_flat {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q : ℕ)
    {y : CoordinateSpace (2 * n)} (hy : y ∈ chartDomain eE x₀)
    (hflat : ∀ v w : TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ y),
      ⟪v, w⟫_ℝ = localFlatChartForm eE x₀ (chartPt eE x₀ y) v w)
    (u v : ↥(zeroQSubmodule n q)) :
    ⟪chartLiftZeroQFiber eE x₀ q hy u, chartLiftZeroQFiber eE x₀ q hy v⟫_ℂ = ⟪u, v⟫_ℂ := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  set p := chartPt eE x₀ y
  have hp : p ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet :=
    chartPt_mem_source eE x₀ hy
  let Tinv : TangentSpace 𝓘(ℝ, E) p →L[ℝ] CoordinateSpace (2 * n) :=
    (chartCoordCLE eE).toContinuousLinearMap.comp
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousLinearMapAt ℝ p)
  let eTan : TangentSpace 𝓘(ℝ, E) p ≃ₗᵢ[ℝ] CoordinateSpace (2 * n) :=
    { toFun := Tinv
      invFun := chartTangentMap eE x₀ y
      map_add' := Tinv.map_add
      map_smul' := Tinv.map_smul
      left_inv := fun w ↦ by
        simp only [Tinv, chartTangentMap_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
        exact (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL_continuousLinearMapAt
          (R := ℝ) hp w
      right_inv := fun w ↦ by
        simp only [Tinv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          chartTangentMap_apply]
        change (chartCoordCLE eE)
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousLinearMapAt ℝ p
            ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ p
              ((chartCoordCLE eE).symm w))) = w
        rw [Trivialization.continuousLinearMapAt_symmL _ hp,
          ContinuousLinearEquiv.apply_symm_apply]
      norm_map' := fun w ↦ by
        change ‖Tinv w‖ = ‖w‖
        have hsq : ‖Tinv w‖ ^ 2 = ‖w‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hflat,
            localFlatChartForm_apply, flatEuclideanForm_eq_inner_chartCoordCLE]
          rfl
        nlinarith [norm_nonneg (Tinv w), norm_nonneg w] }
  rw [zeroQFiber_inner, chartLiftZeroQFiber_val_eq_comp, chartLiftZeroQFiber_val_eq_comp]
  change hermitianFormInner (TangentSpace 𝓘(ℝ, E) p) (0 + q)
      (((castZeroAddForm q).symm (zeroQToForm n q u)).compContinuousLinearMap
        eTan.toContinuousLinearMap)
      (((castZeroAddForm q).symm (zeroQToForm n q v)).compContinuousLinearMap
        eTan.toContinuousLinearMap) = ⟪u, v⟫_ℂ
  rw [hermitianFormInner_comp_isometryEquiv eTan,
    hermitianFormInner_castZeroAddForm_symm, ← inner_zeroQ]

/-- At any flat-metric chart point, `haarScale eE * chartVolumeDensity x₀ (chartPt y) = 1`. -/
theorem haarScale_mul_chartVolumeDensity_eq_one_of_flat [T2Space M] {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    {y : CoordinateSpace (2 * n)} (hy : y ∈ chartDomain eE x₀)
    (hflat : ∀ v w : TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ y),
      ⟪v, w⟫_ℝ = localFlatChartForm eE x₀ (chartPt eE x₀ y) v w) :
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    haarScale eE * chartVolumeDensity (I := 𝓘(ℝ, E)) x₀ (chartPt eE x₀ y) = 1 := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let ω0 : CoordinateSpace (2 * n) [⋀^Fin 0]→L[ℝ] ℂ :=
    ContinuousAlternatingMap.constOfIsEmpty ℝ (CoordinateSpace (2 * n)) (Fin 0) (1 : ℂ)
  have hω0_type : ω0.IsOfType (stdComplexStruct n) 0 0 :=
    ContinuousAlternatingMap.isOfType_iff.2 ⟨rfl, by
      ext v; simp [ContinuousLinearMap.alternatingDerivation_apply]⟩
  let u₀ : ↥(zeroQSubmodule n 0) := formToZeroQ n 0 ω0
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun z ↦ zeroQToForm n 0 z Fin.elim0) h0
    rw [map_zero, zeroQToForm_formToZeroQ, hω0_type.typeProjection_self] at h1
    simp [ω0] at h1
  have hinner_ne : (⟪u₀, u₀⟫_ℂ : ℂ) ≠ 0 := inner_self_ne_zero.mpr hu₀_ne
  have h1 := inner_chartMetricOp eE x₀ 0 y u₀ u₀
  dsimp only at h1
  rw [chartMetricOp_eq_id_of_flat eE x₀ 0 hy hflat, ContinuousLinearMap.id_apply,
    ← chartLiftZeroQFiber_val eE x₀ 0 hy u₀, ← zeroQFiber_inner,
    zeroQFiber_inner_chartLiftZeroQFiber_of_flat eE x₀ 0 hy hflat u₀ u₀] at h1
  have h2 :
      (((haarScale eE * chartVolumeDensity (I := 𝓘(ℝ, E)) x₀ (chartPt eE x₀ y) : ℝ) : ℂ) - 1) *
        ⟪u₀, u₀⟫_ℂ = 0 := by
    linear_combination -h1
  have h3 :
      ((haarScale eE * chartVolumeDensity (I := 𝓘(ℝ, E)) x₀ (chartPt eE x₀ y) : ℝ) : ℂ) = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hinner_ne)
  exact Complex.ofReal_injective (by simpa using h3)

/-- Pointwise holomorphic pullback on the `(0, q)`-fibers:
`fiberPullback hJf q x : ZeroQFiber E M q (f x) →L[ℂ] ZeroQFiber E M q x`. -/
def fiberPullback {f : M → M}
    (hJf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    (q : ℕ) (x : M) :
    ZeroQFiber E M q (f x) →L[ℂ] ZeroQFiber E M q x :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦
        ⟨⟨w.val.1.compContinuousLinearMap (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x),
          w.val.2.compContinuousLinearMap fun v ↦
            ((isPseudoholomorphic_iff.1 hJf x).mfderiv_apply_commute v).symm⟩⟩
      map_add' := fun _ _ ↦ ZeroQFiber.ext (by ext v; rfl)
      map_smul' := fun _ _ ↦ ZeroQFiber.ext (by ext v; rfl) }

@[simp]
theorem fiberPullback_val {f : M → M}
    (hJf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    (q : ℕ) (x : M) (w : ZeroQFiber E M q (f x)) :
    (fiberPullback hJf q x w).val.1 =
      w.val.1.compContinuousLinearMap (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x) := (rfl)

theorem fiberPullback_evalZeroQFiber {f : M → M} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    (q : ℕ) (x : M) (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    fiberPullback hJf q x (evalZeroQFiber q (f x) α) =
      evalZeroQFiber q x (pullbackZeroQ hf hJf q α) := by
  apply ZeroQFiber.ext
  rw [fiberPullback_val, evalZeroQFiber_val, evalZeroQFiber_val, coe_pullbackZeroQ,
    SmoothForm.coe_mpullback, mpullback_apply_eq_compContinuousLinearMapCLM,
    ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Chart representation of the derivative of `f` between charts at `x₀` and `y₀`. -/
theorem fderiv_chartMap_comp_f_comp_chartPt {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ y₀ : M)
    {f : M → M} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    {y : CoordinateSpace (2 * n)} (hy : y ∈ chartDomain eE x₀)
    (hfy : f (chartPt eE x₀ y) ∈ (chartAt E y₀).source) :
    fderiv ℝ (fun z ↦ chartMap eE y₀ (f (chartPt eE x₀ z))) y =
      ((chartCoordCLE eE).toContinuousLinearMap.comp
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) y₀).continuousLinearMapAt ℝ
          (f (chartPt eE x₀ y)))).comp
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (chartPt eE x₀ y)).comp
          (chartTangentMap eE x₀ y)) := by
  let p := chartPt eE x₀ y
  have hp_src : p ∈ (chartAt E x₀).source := chartPt_mem_source eE x₀ hy
  have hmd_pt : MDifferentiableAt 𝓘(ℝ, CoordinateSpace (2 * n)) 𝓘(ℝ, E) (chartPt eE x₀) y :=
    ((contMDiffOn_chartPt eE x₀).contMDiffAt
      ((isOpen_chartDomain eE x₀).mem_nhds hy)).mdifferentiableAt (by simp)
  have hmd_f : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f p :=
    (hf p).mdifferentiableAt (by simp)
  have hmd_ec : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) y₀) (f p) :=
    mdifferentiableAt_extChartAt hfy
  have hmd_cle : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, CoordinateSpace (2 * n)) (chartCoordCLE eE)
      (extChartAt 𝓘(ℝ, E) y₀ (f p)) :=
    ((chartCoordCLE eE).contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) _
  have hcm_ev : chartMap eE y₀ =ᶠ[𝓝 (f p)]
      ((chartCoordCLE eE) ∘ extChartAt 𝓘(ℝ, E) y₀) :=
    Filter.eventually_of_mem ((chartAt E y₀).open_source.mem_nhds hfy) fun _ hq ↦
      chartMap_eq_chartCoordCLE eE y₀ hq
  have hmd_cm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, CoordinateSpace (2 * n)) (chartMap eE y₀) (f p) :=
    (hmd_cle.comp (f p) hmd_ec).congr_of_eventuallyEq hcm_ev
  have hcm_d : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, CoordinateSpace (2 * n)) (chartMap eE y₀) (f p) =
      (chartCoordCLE eE).toContinuousLinearMap.comp
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) y₀).continuousLinearMapAt ℝ (f p)) := by
    rw [hcm_ev.mfderiv_eq, mfderiv_comp (f p) hmd_cle hmd_ec,
      TangentBundle.continuousLinearMapAt_trivializationAt hfy]
    ext v
    simp only [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
    rfl
  have hpt_d : mfderiv 𝓘(ℝ, CoordinateSpace (2 * n)) 𝓘(ℝ, E) (chartPt eE x₀) y =
      chartTangentMap eE x₀ y := by
    have hmd_symm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
        ((chartCoordCLE eE).symm y) := by
      have hopen : IsOpen (extChartAt 𝓘(ℝ, E) x₀).target := by
        simpa [extChartAt] using (chartAt E x₀).open_target
      have hy_tgt : (chartCoordCLE eE).symm y ∈ (extChartAt 𝓘(ℝ, E) x₀).target :=
        (mem_chartDomain_iff eE x₀).mp hy
      exact ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).contMDiffAt
        (hopen.mem_nhds hy_tgt)).mdifferentiableAt (by simp)
    have hmd_cs : MDifferentiableAt 𝓘(ℝ, CoordinateSpace (2 * n)) 𝓘(ℝ, E)
        (chartCoordCLE eE).symm y :=
      ((chartCoordCLE eE).symm.contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) _
    have hpt_eq : chartPt eE x₀ = (extChartAt 𝓘(ℝ, E) x₀).symm ∘ (chartCoordCLE eE).symm :=
      funext fun z ↦ chartPt_def eE x₀ z
    rw [hpt_eq, mfderiv_comp y hmd_symm hmd_cs]
    have hsymm_eq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
        ((chartCoordCLE eE).symm y) =
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ p := by
      have h1 := TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ, E)) (x₀ := x₀) (x := p) hp_src
      have hy_tgt : (chartCoordCLE eE).symm y ∈ (extChartAt 𝓘(ℝ, E) x₀).target :=
        (mem_chartDomain_iff eE x₀).mp hy
      have h2 : extChartAt 𝓘(ℝ, E) x₀ p = (chartCoordCLE eE).symm y := by
        dsimp only [p]
        rw [chartPt_def]
        exact (extChartAt 𝓘(ℝ, E) x₀).right_inv hy_tgt
      rw [h2, modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at h1
      exact h1.symm
    refine ContinuousLinearMap.ext fun v ↦ ?_
    let v' : CoordinateSpace (2 * n) := v
    have hcs_v :
        (mfderiv 𝓘(ℝ, CoordinateSpace (2 * n)) 𝓘(ℝ, E) (chartCoordCLE eE).symm y) v =
          (chartCoordCLE eE).symm v' := by
      rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
      rfl
    have hsymm_v := congrArg (fun T ↦ T ((chartCoordCLE eE).symm v')) hsymm_eq
    change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm ((chartCoordCLE eE).symm y))
        ((mfderiv 𝓘(ℝ, CoordinateSpace (2 * n)) 𝓘(ℝ, E) (chartCoordCLE eE).symm y) v) =
      chartTangentMap eE x₀ y v'
    rw [hcs_v]
    exact hsymm_v.trans (chartTangentMap_apply eE x₀ y v').symm
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hmf : mfderiv 𝓘(ℝ, CoordinateSpace (2 * n)) 𝓘(ℝ, CoordinateSpace (2 * n))
      ((chartMap eE y₀) ∘ (f ∘ chartPt eE x₀)) y v =
      (((chartCoordCLE eE).toContinuousLinearMap.comp
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) y₀).continuousLinearMapAt ℝ (f p))).comp
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f p).comp (chartTangentMap eE x₀ y))) v := by
    rw [mfderiv_comp y hmd_cm (hmd_f.comp y hmd_pt), mfderiv_comp y hmd_f hmd_pt]
    change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, CoordinateSpace (2 * n)) (chartMap eE y₀) (f p) ∘L
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f p ∘L
          mfderiv 𝓘(ℝ, CoordinateSpace (2 * n)) 𝓘(ℝ, E) (chartPt eE x₀) y)) v = _
    rw [hcm_d, hpt_d]
    rfl
  rw [mfderiv_eq_fderiv] at hmf
  exact hmf

/-- Chart representation of `fiberPullback` between charts at `x₀` and `y₀`:
pulling back a lifted fiber element corresponds to precomposition with `fderiv ℝ fChart y`. -/
theorem chartLiftZeroQFiber_symm_fiberPullback {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ y₀ : M)
    {f : M → M} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f) (q : ℕ)
    {y : CoordinateSpace (2 * n)} (hy : y ∈ chartDomain eE x₀)
    (hfy : f (chartPt eE x₀ y) ∈ (chartAt E y₀).source)
    (u : ↥(zeroQSubmodule n q)) :
    let z := chartMap eE y₀ (f (chartPt eE x₀ y))
    have hz : z ∈ chartDomain eE y₀ := chartMap_mem_chartDomain eE y₀ hfy
    have hpt : chartPt eE y₀ z = f (chartPt eE x₀ y) := chartPt_chartMap eE y₀ hfy
    (chartLiftZeroQFiber eE x₀ q hy).symm
        (fiberPullback hJf q (chartPt eE x₀ y)
          (hpt ▸ chartLiftZeroQFiber eE y₀ q hz u)) =
      formToZeroQ n q ((zeroQToForm n q u).compContinuousLinearMap
        (fderiv ℝ (fun t ↦ chartMap eE y₀ (f (chartPt eE x₀ t))) y)) := by
  intro z hz hpt
  have hcast_aux : ∀ (p' : M) (hp' : chartPt eE y₀ z = p'),
      (hp' ▸ chartLiftZeroQFiber eE y₀ q hz u : ZeroQFiber E M q p').val.1 =
        ((castZeroAddForm q).symm (zeroQToForm n q u)).compContinuousLinearMap
          ((chartCoordCLE eE).toContinuousLinearMap.comp
            ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) y₀).continuousLinearMapAt ℝ p')) := by
    rintro p' rfl
    exact chartLiftZeroQFiber_val_eq_comp eE y₀ q hz u
  have hcast_eq := hcast_aux (f (chartPt eE x₀ y)) hpt
  change formToZeroQ n q (castZeroAddForm q
    ((fiberPullback hJf q (chartPt eE x₀ y)
      (hpt ▸ chartLiftZeroQFiber eE y₀ q hz u)).val.1.compContinuousLinearMap
      (chartTangentMap eE x₀ y))) = _
  rw [fiberPullback_val, hcast_eq]
  congr 1
  ext v
  rw [castZeroAddForm_apply, fderiv_chartMap_comp_f_comp_chartPt eE x₀ y₀ hf hy hfy]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [castZeroAddForm_symm_apply]
  rfl

/-- Elementary operator-norm bound for precomposing a model `(0, q)`-form by a bounded linear map
`A`. -/
private theorem exists_norm_formToZeroQ_compContinuousLinearMap_le (n q : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (A : CoordinateSpace (2 * n) →L[ℝ] CoordinateSpace (2 * n))
      (B : ℝ) (_hB : 0 ≤ B) (_hA : ‖A‖ ≤ B) (u : ↥(zeroQSubmodule n q)),
      ‖formToZeroQ n q ((zeroQToForm n q u).compContinuousLinearMap A)‖ ≤ (K * B ^ q) * ‖u‖ := by
  let _ : FiniteDimensional ℂ (CoordinateSpace (2 * n) [⋀^Fin q]→L[ℝ] ℂ) :=
    (formToEuclidean n q).symm.finiteDimensional
  let T1 := (zeroQToForm n q).toContinuousLinearMap
  let T2 := (formToZeroQ n q).toContinuousLinearMap
  refine ⟨‖T2‖ * ‖T1‖, by positivity, fun A B hB hA u ↦ ?_⟩
  calc ‖formToZeroQ n q ((zeroQToForm n q u).compContinuousLinearMap A)‖
      = ‖T2 ((T1 u).compContinuousLinearMap A)‖ := rfl
    _ ≤ ‖T2‖ * ‖(T1 u).compContinuousLinearMap A‖ := T2.le_opNorm _
    _ ≤ ‖T2‖ * (‖T1 u‖ * ‖A‖ ^ Fintype.card (Fin q)) :=
        mul_le_mul_of_nonneg_left ((T1 u).norm_compContinuousLinearMap_le A) (norm_nonneg _)
    _ ≤ ‖T2‖ * ((‖T1‖ * ‖u‖) * B ^ q) := by
        rw [Fintype.card_fin]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact mul_le_mul (T1.le_opNorm u) (pow_le_pow_left₀ (norm_nonneg _) hA q)
          (by positivity) (by positivity)
    _ = (‖T2‖ * ‖T1‖ * B ^ q) * ‖u‖ := by ring

/-- On a compact complex manifold, the operator norm of `fiberPullback hJf q x` is uniformly
bounded in `x : M`. -/
theorem exists_fiberPullback_norm_bound [CompactSpace M] [T2Space M]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {f : M → M} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f) (q : ℕ) :
    ∃ Mf : ℝ, 0 ≤ Mf ∧ ∀ x : M, ‖fiberPullback hJf q x‖ ≤ Mf := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let n := Module.finrank ℂ E
  let eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv.trans
      (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toContinuousLinearEquiv
  have hlocal (x₀ : M) : ∃ U : Set M, U ∈ 𝓝 x₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ U, ‖fiberPullback hJf q x‖ ≤ C := by
    let y₀ := f x₀
    let W : Set (CoordinateSpace (2 * n)) :=
      chartDomain eE x₀ ∩ (fun y ↦ f (chartPt eE x₀ y)) ⁻¹' (chartAt E y₀).source
    have hW_open : IsOpen W := by
      have hcont : ContinuousOn (fun y ↦ f (chartPt eE x₀ y)) (chartDomain eE x₀) :=
        hf.continuous.comp_continuousOn (continuousOn_chartPt eE x₀)
      exact hcont.isOpen_inter_preimage (isOpen_chartDomain eE x₀) (chartAt E y₀).open_source
    have hy₀_mem : chartMap eE x₀ x₀ ∈ W := by
      have hm : chartMap eE x₀ x₀ ∈ chartDomain eE x₀ :=
        chartMap_mem_chartDomain eE x₀ (mem_chart_source E x₀)
      refine ⟨hm, ?_⟩
      change f (chartPt eE x₀ (chartMap eE x₀ x₀)) ∈ (chartAt E (f x₀)).source
      rw [chartPt_chartMap eE x₀ (mem_chart_source E x₀)]
      exact mem_chart_source E (f x₀)
    obtain ⟨r, hr_pos, hr_sub⟩ := nhds_basis_closedBall.mem_iff.mp (hW_open.mem_nhds hy₀_mem)
    let K : Set (CoordinateSpace (2 * n)) := Metric.closedBall (chartMap eE x₀ x₀) r
    have hK_comp : IsCompact K := isCompact_closedBall _ _
    have hK_dom : K ⊆ chartDomain eE x₀ := hr_sub.trans inter_subset_left
    have hK_fsrc : ∀ y ∈ K, f (chartPt eE x₀ y) ∈ (chartAt E y₀).source :=
      fun y hy ↦ (hr_sub hy).2
    let fChart : CoordinateSpace (2 * n) → CoordinateSpace (2 * n) :=
      fun y ↦ chartMap eE y₀ (f (chartPt eE x₀ y))
    have hfChart_cd : ContDiffOn ℝ ∞ fChart W := by
      have h1 : ContMDiffOn 𝓘(ℝ, CoordinateSpace (2 * n)) 𝓘(ℝ, E) ∞
          (fun y ↦ f (chartPt eE x₀ y)) W :=
        hf.comp_contMDiffOn ((contMDiffOn_chartPt eE x₀).mono inter_subset_left)
      have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, CoordinateSpace (2 * n)) ∞
          (chartMap eE y₀) (chartAt E y₀).source := by
        have hec : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) y₀)
            (chartAt E y₀).source := by
          simpa [extChartAt_source] using contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := y₀)
        exact (((chartCoordCLE eE).contDiff (n := ∞)).contMDiff.comp_contMDiffOn hec).congr
          fun _ hq ↦ chartMap_eq_chartCoordCLE eE y₀ hq
      exact (h2.comp h1 (fun _ hy ↦ hy.2)).contDiffOn
    have hK2_comp : IsCompact (fChart '' K) :=
      hK_comp.image_of_continuousOn (hfChart_cd.continuousOn.mono hr_sub)
    have hK2_dom : fChart '' K ⊆ chartDomain eE y₀ := by
      rintro _ ⟨y, hy, rfl⟩
      exact chartMap_mem_chartDomain eE y₀ (hK_fsrc y hy)
    obtain ⟨MH, hMH_nn, hMH⟩ := exists_chartMetricOp_upper_bound eE x₀ q hK_comp hK_dom
    obtain ⟨cvol, hcvol_pos, hcvol⟩ := exists_chartVolumeDensity_lower_bound eE x₀ hK_comp hK_dom
    obtain ⟨mH, hmH_pos, hmH⟩ := exists_chartMetricOp_lower_bound eE y₀ q hK2_comp hK2_dom
    have hρmax_ex : ∃ ρmax : ℝ, 0 < ρmax ∧
        ∀ z ∈ fChart '' K,
          haarScale eE * chartVolumeDensity (I := 𝓘(ℝ, E)) y₀ (chartPt eE y₀ z) ≤ ρmax := by
      have hcont : ContinuousOn
          (fun z ↦ haarScale eE * chartVolumeDensity (I := 𝓘(ℝ, E)) y₀ (chartPt eE y₀ z))
          (fChart '' K) := by
        have _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by
          simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
        have hcd : ContinuousOn (chartVolumeDensity (I := 𝓘(ℝ, E)) y₀) (chartAt E y₀).source :=
          (contMDiffOn_chartVolumeDensity (I := 𝓘(ℝ, E)) (n := ∞) y₀).continuousOn
        exact continuousOn_const.mul (hcd.comp (continuousOn_chartPt eE y₀ |>.mono hK2_dom)
          fun z hz ↦ chartPt_mem_source eE y₀ (hK2_dom hz))
      obtain ⟨B0, hB0⟩ := hK2_comp.exists_bound_of_continuousOn hcont
      refine ⟨max B0 1, by positivity, fun z hz ↦ ?_⟩
      exact ((le_abs_self _).trans (hB0 z hz)).trans (le_max_left _ _)
    obtain ⟨ρmax, hρmax_pos, hρmax⟩ := hρmax_ex
    have hD_cont : ContinuousOn (fun y ↦ fderiv ℝ fChart y) K :=
      (hfChart_cd.fderiv_of_isOpen hW_open (m := 0) (by simp)).continuousOn.mono hr_sub
    obtain ⟨MD, hMD⟩ := hK_comp.exists_bound_of_continuousOn hD_cont
    obtain ⟨Kform, hKform_nn, hKform⟩ := exists_norm_formToZeroQ_compContinuousLinearMap_le n q
    let B : ℝ := max MD 1
    have hB_nn : 0 ≤ B := by positivity
    let MA : ℝ := Kform * B ^ q
    let C : ℝ := √((MH / cvol) * (ρmax / mH)) * MA
    let U : Set M := (chartAt E x₀).source ∩ chartMap eE x₀ ⁻¹' Metric.ball (chartMap eE x₀ x₀) r
    have hU_nhds : U ∈ 𝓝 x₀ := by
      have hcont : ContinuousAt (chartMap eE x₀) x₀ :=
        (continuousOn_chartMap eE x₀).continuousAt
          ((chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀))
      exact Filter.inter_mem ((chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀))
        (hcont.preimage_mem_nhds (Metric.ball_mem_nhds _ hr_pos))
    refine ⟨U, hU_nhds, C, by positivity, fun x hx ↦ ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    let y := chartMap eE x₀ x
    have hyK : y ∈ K := Metric.ball_subset_closedBall hx.2
    have hyU : y ∈ chartDomain eE x₀ := hK_dom hyK
    have hptx : chartPt eE x₀ y = x := chartPt_chartMap eE x₀ hx.1
    have hfy_src : f (chartPt eE x₀ y) ∈ (chartAt E y₀).source := hK_fsrc y hyK
    let z := fChart y
    have hzK2 : z ∈ fChart '' K := ⟨y, hyK, rfl⟩
    have hzU : z ∈ chartDomain eE y₀ := hK2_dom hzK2
    have hptz : chartPt eE y₀ z = f (chartPt eE x₀ y) := chartPt_chartMap eE y₀ hfy_src
    let w' : ZeroQFiber E M q (f (chartPt eE x₀ y)) := hptx.symm ▸ w
    let u : ↥(zeroQSubmodule n q) := (chartLiftZeroQFiber eE y₀ q hzU).symm (hptz.symm ▸ w')
    let v : ↥(zeroQSubmodule n q) :=
      (chartLiftZeroQFiber eE x₀ q hyU).symm (fiberPullback hJf q (chartPt eE x₀ y) w')
    have hptz_aux : ∀ (p' : M) (hp' : chartPt eE y₀ z = p') (v' : ZeroQFiber E M q p'),
        hp' ▸ chartLiftZeroQFiber eE y₀ q hzU
            ((chartLiftZeroQFiber eE y₀ q hzU).symm (hp'.symm ▸ v')) = v' ∧
          ‖chartLiftZeroQFiber eE y₀ q hzU
            ((chartLiftZeroQFiber eE y₀ q hzU).symm (hp'.symm ▸ v'))‖ = ‖v'‖ := by
      rintro p' rfl v'
      exact ⟨(chartLiftZeroQFiber eE y₀ q hzU).apply_symm_apply v', by
        rw [(chartLiftZeroQFiber eE y₀ q hzU).apply_symm_apply]⟩
    have hu_eq : hptz ▸ chartLiftZeroQFiber eE y₀ q hzU u = w' :=
      (hptz_aux (f (chartPt eE x₀ y)) hptz w').1
    have hu_norm_eq : ‖chartLiftZeroQFiber eE y₀ q hzU u‖ = ‖w'‖ :=
      (hptz_aux (f (chartPt eE x₀ y)) hptz w').2
    have hv_eq : chartLiftZeroQFiber eE x₀ q hyU v = fiberPullback hJf q (chartPt eE x₀ y) w' :=
      (chartLiftZeroQFiber eE x₀ q hyU).apply_symm_apply _
    have hv_form : v = formToZeroQ n q ((zeroQToForm n q u).compContinuousLinearMap
        (fderiv ℝ fChart y)) := by
      dsimp only [v]
      rw [← hu_eq]
      exact chartLiftZeroQFiber_symm_fiberPullback eE x₀ y₀ hf hJf q hyU hfy_src u
    have hv_le : ‖v‖ ≤ MA * ‖u‖ := by
      rw [hv_form]
      exact hKform (fderiv ℝ fChart y) B hB_nn ((hMD y hyK).trans (le_max_left _ _)) u
    have hptx_aux : ∀ (p : M) (hp : p = x),
        ‖(hp.symm ▸ w : ZeroQFiber E M q (f p))‖ = ‖w‖ ∧
          ‖fiberPullback hJf q p (hp.symm ▸ w)‖ = ‖fiberPullback hJf q x w‖ := by
      rintro p rfl
      exact ⟨rfl, rfl⟩
    have hnorm_w' : ‖w'‖ = ‖w‖ := (hptx_aux (chartPt eE x₀ y) hptx).1
    have hnorm_pb : ‖fiberPullback hJf q (chartPt eE x₀ y) w'‖ = ‖fiberPullback hJf q x w‖ :=
      (hptx_aux (chartPt eE x₀ y) hptx).2
    have hx_sq : ‖fiberPullback hJf q x w‖ ^ 2 ≤ (MH / cvol) * ‖v‖ ^ 2 := by
      rw [← hnorm_pb, zeroQFiber_norm_sq, ← hv_eq, chartLiftZeroQFiber_val]
      have hinner := inner_chartMetricOp eE x₀ q y v v
      dsimp only at hinner
      rw [hermitianFormInner_self_eq_ofReal, ← Complex.ofReal_mul] at hinner
      have hre : (⟪v, chartMetricOp eE x₀ q y v⟫_ℂ).re =
          (haarScale eE * chartVolumeDensity (I := 𝓘(ℝ, E)) x₀ (chartPt eE x₀ y)) *
            hermitianFormNormSq (V := TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ y)) (0 + q)
              (chartLiftForm eE x₀ q y v) := by
        rw [hinner, Complex.ofReal_re]
      have hnn := hermitianFormNormSq_nonneg
        (V := TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ y)) (k := 0 + q) (chartLiftForm eE x₀ q y v)
      have h1 : cvol * hermitianFormNormSq (V := TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ y)) (0 + q)
            (chartLiftForm eE x₀ q y v) ≤ MH * ‖v‖ ^ 2 :=
        (mul_le_mul_of_nonneg_right (hcvol y hyK) hnn).trans (hre.symm ▸ hMH y hyK v)
      rw [div_mul_eq_mul_div, le_div_iff₀ hcvol_pos, mul_comm _ cvol]
      exact h1
    have hu_sq : ‖u‖ ^ 2 ≤ (ρmax / mH) * ‖w‖ ^ 2 := by
      rw [← hnorm_w']
      have hnorm_u_eq :
          hermitianFormNormSq (V := TangentSpace 𝓘(ℝ, E) (chartPt eE y₀ z)) (0 + q)
            (chartLiftForm eE y₀ q z u) = ‖w'‖ ^ 2 := by
        have h1 : ‖chartLiftZeroQFiber eE y₀ q hzU u‖ ^ 2 = ‖w'‖ ^ 2 := by
          rw [hu_norm_eq]
        simpa [zeroQFiber_norm_sq] using h1
      have hinner := inner_chartMetricOp eE y₀ q z u u
      dsimp only at hinner
      rw [hermitianFormInner_self_eq_ofReal, ← Complex.ofReal_mul, hnorm_u_eq] at hinner
      have hre : (⟪u, chartMetricOp eE y₀ q z u⟫_ℂ).re =
          (haarScale eE * chartVolumeDensity (I := 𝓘(ℝ, E)) y₀ (chartPt eE y₀ z)) * ‖w'‖ ^ 2 := by
        rw [hinner, Complex.ofReal_re]
      have h1 : mH * ‖u‖ ^ 2 ≤ ρmax * ‖w'‖ ^ 2 :=
        (hmH z hzK2 u).trans (hre ▸ mul_le_mul_of_nonneg_right (hρmax z hzK2) (sq_nonneg _))
      rw [div_mul_eq_mul_div, le_div_iff₀ hmH_pos, mul_comm _ mH]
      exact h1
    refine le_of_sq_le_sq ?_ (by positivity)
    calc ‖fiberPullback hJf q x w‖ ^ 2
        ≤ (MH / cvol) * ‖v‖ ^ 2 := hx_sq
      _ ≤ (MH / cvol) * (MA * ‖u‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv_le 2)
            (div_nonneg hMH_nn hcvol_pos.le)
      _ = (MH / cvol) * MA ^ 2 * ‖u‖ ^ 2 := by ring
      _ ≤ (MH / cvol) * MA ^ 2 * ((ρmax / mH) * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hu_sq (by positivity)
      _ = ((MH / cvol) * (ρmax / mH)) * MA ^ 2 * ‖w‖ ^ 2 := by ring
      _ = (C * ‖w‖) ^ 2 := by
          dsimp only [C, MA]
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
          ring
  choose U hU_nhds C hC_nn hC_le using hlocal
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ ↦ hU_nhds x)
  refine ⟨∑ x₀ ∈ t, C x₀, Finset.sum_nonneg fun x₀ _ ↦ hC_nn x₀, fun x ↦ ?_⟩
  obtain ⟨x₀, hx₀t, hxx₀⟩ := mem_iUnion₂.mp (ht.2 (mem_univ x))
  exact (hC_le x₀ x hxx₀).trans (Finset.single_le_sum (fun y _ ↦ hC_nn y) hx₀t)

end ZeroQFiberMetric

/-! ### Part 2: Resolvent Evaluation and Riesz Kernel Operators -/

section ResolventKernel

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

private def evalResolventPowLM
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x : M) :
    (ofComplexManifold E M).typeForms (F := ℂ) 0 q →ₗ[ℂ] ZeroQFiber E M q x where
  toFun α := evalZeroQFiber q x (resolventPowSmooth hJ q ε hε hε1 (Module.finrank ℂ E + 1) α)
  map_add' α β := by rw [resolventPowSmooth_add, map_add]
  map_smul' c α := by rw [resolventPowSmooth_smul, map_smul]; rfl

/-- Bounded pointwise evaluation of `R_{q, ε}^{n + 1}` at `x : M`:
`resolventEvalOp hJ q ε hε hε1 x : DolbeaultL2 E M q →L[ℂ] ZeroQFiber E M q x`. -/
def resolventEvalOp
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x : M) :
    DolbeaultL2 E M q →L[ℂ] ZeroQFiber E M q x :=
  (evalResolventPowLM hJ q ε hε hε1 x).extendOfNorm (embedL2 q)

/-- Riesz kernel operator for `R_{q, ε}^{n + 1}` at `x : M`, defined as the Hilbert-space adjoint
of `resolventEvalOp`. -/
def resolventKernelOp
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x : M) :
    ZeroQFiber E M q x →L[ℂ] DolbeaultL2 E M q :=
  (resolventEvalOp hJ q ε hε hε1 x).adjoint

theorem resolventEvalOp_embedL2
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x : M)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    resolventEvalOp hJ q ε hε hε1 x (embedL2 q α) =
      evalZeroQFiber q x (resolventPowSmooth hJ q ε hε hε1 (Module.finrank ℂ E + 1) α) := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  obtain ⟨C, _, hC⟩ := exists_resolventPow_pointwise_bound hJ q
  refine LinearMap.extendOfNorm_eq (denseRange_embedL2 q)
    ⟨C * ε⁻¹ ^ (Module.finrank ℂ E + 1), fun β ↦ ?_⟩ α
  change ‖evalZeroQFiber q x (resolventPowSmooth hJ q ε hε hε1 (Module.finrank ℂ E + 1) β)‖ ≤ _
  rw [zeroQFiber_norm_eq_sqrt, evalZeroQFiber_val]
  exact hC ε hε hε1 β x

theorem resolventEvalOp_oneAddSmulLaplacian_pow
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x : M)
    (γ : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    resolventEvalOp hJ q ε hε hε1 x
        (embedL2 q ((oneAddSmulLaplacian q ε ^ (Module.finrank ℂ E + 1)) γ)) =
      evalZeroQFiber q x γ := by
  rw [resolventEvalOp_embedL2, resolventPowSmooth_oneAddSmulLaplacian_pow]

theorem resolventKernelOp_inner_left
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x : M)
    (w : ZeroQFiber E M q x) (u : DolbeaultL2 E M q) :
    ⟪resolventKernelOp hJ q ε hε hε1 x w, u⟫_ℂ = ⟪w, resolventEvalOp hJ q ε hε hε1 x u⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ u w

theorem resolventKernelOp_inner_embedL2
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x : M)
    (w : ZeroQFiber E M q x) (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    ⟪resolventKernelOp hJ q ε hε hε1 x w, embedL2 q α⟫_ℂ =
      ⟪w, evalZeroQFiber q x (resolventPowSmooth hJ q ε hε hε1 (Module.finrank ℂ E + 1) α)⟫_ℂ := by
  rw [resolventKernelOp_inner_left, resolventEvalOp_embedL2]

theorem resolventKernelOp_inner_oneAddSmulLaplacian_pow
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x : M)
    (w : ZeroQFiber E M q x) (γ : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    ⟪resolventKernelOp hJ q ε hε hε1 x w,
        embedL2 q ((oneAddSmulLaplacian q ε ^ (Module.finrank ℂ E + 1)) γ)⟫_ℂ =
      ⟪w, evalZeroQFiber q x γ⟫_ℂ := by
  rw [resolventKernelOp_inner_left, resolventEvalOp_oneAddSmulLaplacian_pow]

theorem exists_resolventEvalOp_norm_bound
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x : M),
      ‖resolventEvalOp hJ q ε hε hε1 x‖ ≤ C * ε⁻¹ ^ (Module.finrank ℂ E + 1) := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  obtain ⟨C, hC_nn, hC⟩ := exists_resolventPow_pointwise_bound hJ q
  refine ⟨C, hC_nn, fun ε hε hε1 x ↦ ?_⟩
  refine LinearMap.opNorm_extendOfNorm_le (denseRange_embedL2 q) (by positivity) (fun α ↦ ?_)
  change ‖evalZeroQFiber q x (resolventPowSmooth hJ q ε hε hε1 (Module.finrank ℂ E + 1) α)‖ ≤ _
  rw [zeroQFiber_norm_eq_sqrt, evalZeroQFiber_val]
  exact hC ε hε hε1 α x

theorem norm_resolventKernelOp_eq
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x : M) :
    ‖resolventKernelOp hJ q ε hε hε1 x‖ = ‖resolventEvalOp hJ q ε hε hε1 x‖ :=
  ContinuousLinearMap.adjoint.norm_map _

theorem exists_resolventKernelOp_norm_bound
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x : M),
      ‖resolventKernelOp hJ q ε hε hε1 x‖ ≤ C * ε⁻¹ ^ (Module.finrank ℂ E + 1) := by
  obtain ⟨C, hC_nn, hC⟩ := exists_resolventEvalOp_norm_bound hJ q
  exact ⟨C, hC_nn, fun ε hε hε1 x ↦ (norm_resolventKernelOp_eq hJ q ε hε hε1 x).le.trans
    (hC ε hε hε1 x)⟩

theorem resolventEvalOp_eigenform
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x : M)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) {lam : ℝ} (hlam_nn : 0 ≤ lam)
    (hlap : dolbeaultLaplacian q α = (lam : ℂ) • α) :
    resolventEvalOp hJ q ε hε hε1 x (embedL2 q α) =
      (((1 + ε * lam)⁻¹ ^ (Module.finrank ℂ E + 1) : ℝ) : ℂ) • evalZeroQFiber q x α := by
  have hpow : ∀ k : ℕ, (oneAddSmulLaplacian q ε ^ k) α =
      (((1 + ε * lam) ^ k : ℝ) : ℂ) • α := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul,
        oneAddSmulLaplacian_apply, hlap, smul_add, smul_smul, smul_smul, ← add_smul]
      congr 1
      push_cast
      rw [pow_succ']
      ring
  have hpos : 0 < 1 + ε * lam := by nlinarith
  have hc_ne : (((1 + ε * lam) ^ (Module.finrank ℂ E + 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hpos.ne')
  have hact := resolventEvalOp_oneAddSmulLaplacian_pow hJ q ε hε hε1 x α
  rw [hpow (Module.finrank ℂ E + 1), map_smul, map_smul] at hact
  have hinv := congrArg (fun v : ZeroQFiber E M q x ↦
    (((1 + ε * lam) ^ (Module.finrank ℂ E + 1) : ℝ) : ℂ)⁻¹ • v) hact
  rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hinv
  rw [hinv]
  congr 1
  rw [← Complex.ofReal_inv, inv_pow]

/-! ### Part 3: Global Resolvent Kernel Trace Integrand and Trace Formula -/

/-- Pointwise trace integrand for the global resolvent kernel trace formula:
`tr(fiberPullback hJf q x ∘ resolventEvalOp (f x) ∘ resolventKernelOp x)`. -/
def kernelTraceIntegrand
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {f : M → M}
    (hJf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    (q : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x : M) : ℂ :=
  LinearMap.trace ℂ (ZeroQFiber E M q x)
    ((fiberPullback hJf q x ∘L resolventEvalOp hJ q ε hε hε1 (f x) ∘L
      resolventKernelOp hJ q ε hε hε1 x).toLinearMap)

theorem kernelTraceIntegrand_def
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {f : M → M}
    (hJf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    (q : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x : M) :
    kernelTraceIntegrand hJ hJf q ε hε hε1 x =
      LinearMap.trace ℂ (ZeroQFiber E M q x)
        ((fiberPullback hJf q x ∘L resolventEvalOp hJ q ε hε hε1 (f x) ∘L
          resolventKernelOp hJ q ε hε hε1 x).toLinearMap) := (rfl)

theorem norm_trace_le_finrank_mul_opNorm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (T : V →L[ℂ] V) :
    ‖LinearMap.trace ℂ V T.toLinearMap‖ ≤ (Module.finrank ℂ V : ℝ) * ‖T‖ := by
  let e := stdOrthonormalBasis ℂ V
  rw [LinearMap.trace_eq_sum_inner T.toLinearMap e]
  calc ‖∑ a, ⟪e a, T (e a)⟫_ℂ‖
      ≤ ∑ a, ‖⟪e a, T (e a)⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ _a : Fin (Module.finrank ℂ V), ‖T‖ := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        calc ‖⟪e a, T (e a)⟫_ℂ‖
            ≤ ‖e a‖ * ‖T (e a)‖ := norm_inner_le_norm _ _
          _ ≤ ‖e a‖ * (‖T‖ * ‖e a‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
          _ = ‖T‖ := by rw [e.orthonormal.1 a]; ring
    _ = (Module.finrank ℂ V : ℝ) * ‖T‖ := by simp

theorem norm_kernelTraceIntegrand_le
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {f : M → M}
    (hJf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    (q : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x : M) :
    ‖kernelTraceIntegrand hJ hJf q ε hε hε1 x‖ ≤
      (Module.finrank ℂ (ZeroQFiber E M q x) : ℝ) *
        ‖fiberPullback hJf q x ∘L resolventEvalOp hJ q ε hε hε1 (f x) ∘L
          resolventKernelOp hJ q ε hε hε1 x‖ :=
  norm_trace_le_finrank_mul_opNorm _

private theorem hilbertBasis_tsum_norm_inner_sq {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (v : H) :
    Summable (fun i : ι ↦ ‖⟪b i, v⟫_ℂ‖ ^ 2) ∧ ∑' i : ι, ‖⟪b i, v⟫_ℂ‖ ^ 2 = ‖v‖ ^ 2 := by
  have hhas := b.hasSum_inner_mul_inner v v
  have hre := Complex.reCLM.hasSum hhas
  have hterm (i : ι) : Complex.reCLM (⟪v, b i⟫_ℂ * ⟪b i, v⟫_ℂ) = ‖⟪b i, v⟫_ℂ‖ ^ 2 := by
    change (⟪v, b i⟫_ℂ * ⟪b i, v⟫_ℂ).re = _
    rw [← inner_conj_symm v (b i), mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have htarget : Complex.reCLM ⟪v, v⟫_ℂ = ‖v‖ ^ 2 := by
    change (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex]
  simp_rw [hterm, htarget] at hre
  exact ⟨hre.summable, hre.tsum_eq⟩

private theorem kernelTraceIntegrand_hasSum_eigenbasis
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {f : M → M} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    (q : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {s : Set (DolbeaultL2 E M q)} (b : HilbertBasis s ℂ (DolbeaultL2 E M q))
    (eigenform : s → (ofComplexManifold E M).typeForms (F := ℂ) 0 q) (ev : s → ℝ)
    (hemb : ∀ i : s, embedL2 q (eigenform i) = b i)
    (hev_nn : ∀ i : s, 0 ≤ ev i)
    (hlap : ∀ i : s, dolbeaultLaplacian q (eigenform i) = (ev i : ℂ) • eigenform i)
    (x : M) :
    let F : s → ℂ := fun i ↦
      (((1 + ε * ev i)⁻¹ ^ (2 * (Module.finrank ℂ E + 1)) : ℝ) : ℂ) *
        ⟪evalZeroQFiber q x (eigenform i),
          evalZeroQFiber q x (pullbackZeroQ hf hJf q (eigenform i))⟫_ℂ
    HasSum F (kernelTraceIntegrand hJ hJf q ε hε hε1 x) ∧
      Summable (fun i : s ↦ ‖F i‖) ∧
      ∑' i : s, ‖F i‖ ≤
        (1 / 2 : ℝ) * (Module.finrank ℂ (ZeroQFiber E M q x) : ℝ) *
          (‖resolventEvalOp hJ q ε hε hε1 x‖ ^ 2 +
            ‖fiberPullback hJf q x‖ ^ 2 * ‖resolventEvalOp hJ q ε hε hε1 (f x)‖ ^ 2) := by
  intro F
  let e := stdOrthonormalBasis ℂ (ZeroQFiber E M q x)
  let Kx := resolventKernelOp hJ q ε hε hε1 x
  let Tfx : DolbeaultL2 E M q →L[ℂ] ZeroQFiber E M q x :=
    fiberPullback hJf q x ∘L resolventEvalOp hJ q ε hε hε1 (f x)
  have hu_eq (i : s) :
      resolventEvalOp hJ q ε hε hε1 x (b i) =
        (((1 + ε * ev i)⁻¹ ^ (Module.finrank ℂ E + 1) : ℝ) : ℂ) •
          evalZeroQFiber q x (eigenform i) := by
    rw [← hemb i]
    exact resolventEvalOp_eigenform hJ q ε hε hε1 x (eigenform i) (hev_nn i) (hlap i)
  have hTf_eq (i : s) :
      Tfx (b i) =
        (((1 + ε * ev i)⁻¹ ^ (Module.finrank ℂ E + 1) : ℝ) : ℂ) •
          evalZeroQFiber q x (pullbackZeroQ hf hJf q (eigenform i)) := by
    change fiberPullback hJf q x (resolventEvalOp hJ q ε hε hε1 (f x) (b i)) = _
    rw [← hemb i,
      resolventEvalOp_eigenform hJ q ε hε hε1 (f x) (eigenform i) (hev_nn i) (hlap i),
      map_smul, fiberPullback_evalZeroQFiber hf hJf]
  have hF_eq (i : s) : F i = ⟪resolventEvalOp hJ q ε hε hε1 x (b i), Tfx (b i)⟫_ℂ := by
    rw [hu_eq i, hTf_eq i, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    dsimp only [F]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← sq, ← pow_mul, mul_comm (Module.finrank ℂ E + 1) 2]
  have hhas_a (a : Fin (Module.finrank ℂ (ZeroQFiber E M q x))) :
      HasSum (fun i : s ↦ ⟪resolventEvalOp hJ q ε hε hε1 x (b i), e a⟫_ℂ * ⟪e a, Tfx (b i)⟫_ℂ)
        ⟪e a, Tfx (Kx (e a))⟫_ℂ := by
    have h1 := b.hasSum_inner_mul_inner (Tfx.adjoint (e a)) (Kx (e a))
    have htarget : ⟪Tfx.adjoint (e a), Kx (e a)⟫_ℂ = ⟪e a, Tfx (Kx (e a))⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_left Tfx (Kx (e a)) (e a)
    rw [htarget] at h1
    refine h1.congr_fun fun i ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left Tfx (b i) (e a),
      ← ContinuousLinearMap.adjoint_inner_right (resolventEvalOp hJ q ε hε hε1 x) (b i) (e a),
      mul_comm]
    rfl
  have hhas : HasSum F (kernelTraceIntegrand hJ hJf q ε hε hε1 x) := by
    have hsum_all := hasSum_sum fun a (_ : a ∈ Finset.univ) ↦ hhas_a a
    have htr : ∑ a, ⟪e a, Tfx (Kx (e a))⟫_ℂ = kernelTraceIntegrand hJ hJf q ε hε hε1 x := by
      dsimp only [kernelTraceIntegrand]
      rw [LinearMap.trace_eq_sum_inner _ e]
      rfl
    rw [htr] at hsum_all
    refine hsum_all.congr_fun fun i ↦ ?_
    rw [hF_eq i]
    exact (e.sum_inner_mul_inner (resolventEvalOp hJ q ε hε hε1 x (b i)) (Tfx (b i))).symm
  -- Now prove the Hilbert–Schmidt absolute summability bound via Parseval.
  have hsq_x : Summable (fun i : s ↦ ‖resolventEvalOp hJ q ε hε hε1 x (b i)‖ ^ 2) ∧
      ∑' i : s, ‖resolventEvalOp hJ q ε hε hε1 x (b i)‖ ^ 2 ≤
        (Module.finrank ℂ (ZeroQFiber E M q x) : ℝ) * ‖resolventEvalOp hJ q ε hε hε1 x‖ ^ 2 := by
    have hparse (i : s) :
        ‖resolventEvalOp hJ q ε hε hε1 x (b i)‖ ^ 2 =
          ∑ a, ‖⟪b i, Kx (e a)⟫_ℂ‖ ^ 2 := by
      rw [← e.sum_sq_norm_inner_left]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← ContinuousLinearMap.adjoint_inner_right (resolventEvalOp hJ q ε hε hε1 x) (b i) (e a)]
      rfl
    have hpart (a : Fin (Module.finrank ℂ (ZeroQFiber E M q x))) :=
      hilbertBasis_tsum_norm_inner_sq b (Kx (e a))
    have hsum : Summable (fun i : s ↦ ∑ a, ‖⟪b i, Kx (e a)⟫_ℂ‖ ^ 2) :=
      summable_sum fun a _ ↦ (hpart a).1
    refine ⟨hsum.congr fun i ↦ (hparse i).symm, ?_⟩
    simp_rw [hparse]
    rw [Summable.tsum_finsetSum fun a _ ↦ (hpart a).1]
    calc ∑ a, ∑' i : s, ‖⟪b i, Kx (e a)⟫_ℂ‖ ^ 2
        = ∑ a, ‖Kx (e a)‖ ^ 2 := Finset.sum_congr rfl fun a _ ↦ (hpart a).2
      _ ≤ ∑ _a : Fin (Module.finrank ℂ (ZeroQFiber E M q x)),
            ‖resolventEvalOp hJ q ε hε hε1 x‖ ^ 2 := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have h1 : ‖Kx (e a)‖ ≤ ‖resolventEvalOp hJ q ε hε hε1 x‖ := by
            calc ‖Kx (e a)‖ ≤ ‖Kx‖ * ‖e a‖ := Kx.le_opNorm _
              _ = ‖resolventEvalOp hJ q ε hε hε1 x‖ := by
                  rw [norm_resolventKernelOp_eq, e.orthonormal.1 a, mul_one]
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (Module.finrank ℂ (ZeroQFiber E M q x) : ℝ) * ‖resolventEvalOp hJ q ε hε hε1 x‖ ^ 2 := by
          simp
  have hsq_fx : Summable (fun i : s ↦ ‖Tfx (b i)‖ ^ 2) ∧
      ∑' i : s, ‖Tfx (b i)‖ ^ 2 ≤
        (Module.finrank ℂ (ZeroQFiber E M q x) : ℝ) *
          (‖fiberPullback hJf q x‖ ^ 2 * ‖resolventEvalOp hJ q ε hε hε1 (f x)‖ ^ 2) := by
    have hparse (i : s) :
        ‖Tfx (b i)‖ ^ 2 = ∑ a, ‖⟪b i, Tfx.adjoint (e a)⟫_ℂ‖ ^ 2 := by
      rw [← e.sum_sq_norm_inner_left]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← ContinuousLinearMap.adjoint_inner_right Tfx (b i) (e a)]
    have hpart (a : Fin (Module.finrank ℂ (ZeroQFiber E M q x))) :=
      hilbertBasis_tsum_norm_inner_sq b (Tfx.adjoint (e a))
    have hsum : Summable (fun i : s ↦ ∑ a, ‖⟪b i, Tfx.adjoint (e a)⟫_ℂ‖ ^ 2) :=
      summable_sum fun a _ ↦ (hpart a).1
    refine ⟨hsum.congr fun i ↦ (hparse i).symm, ?_⟩
    simp_rw [hparse]
    rw [Summable.tsum_finsetSum fun a _ ↦ (hpart a).1]
    calc ∑ a, ∑' i : s, ‖⟪b i, Tfx.adjoint (e a)⟫_ℂ‖ ^ 2
        = ∑ a, ‖Tfx.adjoint (e a)‖ ^ 2 := Finset.sum_congr rfl fun a _ ↦ (hpart a).2
      _ ≤ ∑ _a : Fin (Module.finrank ℂ (ZeroQFiber E M q x)),
            (‖fiberPullback hJf q x‖ ^ 2 * ‖resolventEvalOp hJ q ε hε hε1 (f x)‖ ^ 2) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have h1 : ‖Tfx.adjoint (e a)‖ ≤
              ‖fiberPullback hJf q x‖ * ‖resolventEvalOp hJ q ε hε hε1 (f x)‖ := by
            calc ‖Tfx.adjoint (e a)‖ ≤ ‖Tfx.adjoint‖ * ‖e a‖ := Tfx.adjoint.le_opNorm _
              _ = ‖Tfx‖ := by rw [ContinuousLinearMap.adjoint.norm_map, e.orthonormal.1 a, mul_one]
              _ ≤ ‖fiberPullback hJf q x‖ * ‖resolventEvalOp hJ q ε hε hε1 (f x)‖ :=
                  ContinuousLinearMap.opNorm_comp_le _ _
          calc ‖Tfx.adjoint (e a)‖ ^ 2
              ≤ (‖fiberPullback hJf q x‖ * ‖resolventEvalOp hJ q ε hε hε1 (f x)‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) h1 2
            _ = ‖fiberPullback hJf q x‖ ^ 2 * ‖resolventEvalOp hJ q ε hε hε1 (f x)‖ ^ 2 :=
                mul_pow _ _ 2
      _ = (Module.finrank ℂ (ZeroQFiber E M q x) : ℝ) *
            (‖fiberPullback hJf q x‖ ^ 2 * ‖resolventEvalOp hJ q ε hε hε1 (f x)‖ ^ 2) := by
          simp
  have hdom_sum : Summable (fun i : s ↦
      (1 / 2 : ℝ) * (‖resolventEvalOp hJ q ε hε hε1 x (b i)‖ ^ 2 + ‖Tfx (b i)‖ ^ 2)) :=
    (hsq_x.1.add hsq_fx.1).mul_left (1 / 2 : ℝ)
  have hdom_le (i : s) :
      ‖F i‖ ≤ (1 / 2 : ℝ) * (‖resolventEvalOp hJ q ε hε hε1 x (b i)‖ ^ 2 + ‖Tfx (b i)‖ ^ 2) := by
    rw [hF_eq i]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (resolventEvalOp hJ q ε hε hε1 x (b i)) (Tfx (b i))
    have ham : ‖resolventEvalOp hJ q ε hε hε1 x (b i)‖ * ‖Tfx (b i)‖ ≤
        (1 / 2 : ℝ) * (‖resolventEvalOp hJ q ε hε hε1 x (b i)‖ ^ 2 + ‖Tfx (b i)‖ ^ 2) := by
      nlinarith [sq_nonneg (‖resolventEvalOp hJ q ε hε hε1 x (b i)‖ - ‖Tfx (b i)‖)]
    exact hcs.trans ham
  have hF_norm_sum : Summable (fun i : s ↦ ‖F i‖) :=
    hdom_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom_le
  refine ⟨hhas, hF_norm_sum, ?_⟩
  calc ∑' i : s, ‖F i‖
      ≤ ∑' i : s, (1 / 2 : ℝ) *
          (‖resolventEvalOp hJ q ε hε hε1 x (b i)‖ ^ 2 + ‖Tfx (b i)‖ ^ 2) :=
        hF_norm_sum.tsum_le_tsum hdom_le hdom_sum
    _ = (1 / 2 : ℝ) *
          ((∑' i : s, ‖resolventEvalOp hJ q ε hε hε1 x (b i)‖ ^ 2) +
            (∑' i : s, ‖Tfx (b i)‖ ^ 2)) := by
        rw [tsum_mul_left, hsq_x.1.tsum_add hsq_fx.1]
    _ ≤ (1 / 2 : ℝ) *
          ((Module.finrank ℂ (ZeroQFiber E M q x) : ℝ) * ‖resolventEvalOp hJ q ε hε hε1 x‖ ^ 2 +
            (Module.finrank ℂ (ZeroQFiber E M q x) : ℝ) *
              (‖fiberPullback hJf q x‖ ^ 2 * ‖resolventEvalOp hJ q ε hε hε1 (f x)‖ ^ 2)) := by
        gcongr
        · exact hsq_x.2
        · exact hsq_fx.2
    _ = (1 / 2 : ℝ) * (Module.finrank ℂ (ZeroQFiber E M q x) : ℝ) *
          (‖resolventEvalOp hJ q ε hε hε1 x‖ ^ 2 +
            ‖fiberPullback hJf q x‖ ^ 2 * ‖resolventEvalOp hJ q ε hε hε1 (f x)‖ ^ 2) := by ring

private theorem countable_of_forall_finite_le {ι : Type*} (ev : ι → ℝ)
    (hfin : ∀ R : ℝ, Set.Finite {i : ι | ev i ≤ R}) : Countable ι := by
  have huniv : (Set.univ : Set ι) = ⋃ k : ℕ, {i : ι | ev i ≤ (k : ℝ)} := by
    ext i
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨Nat.ceil (ev i), Nat.le_ceil (ev i)⟩
  rw [← Set.countable_univ_iff, huniv]
  exact Set.countable_iUnion fun k ↦ (hfin (k : ℝ)).countable

/-- The global kernel trace integrand is integrable on `M` with respect to
`dolbeaultMeasure E M`. -/
theorem integrable_kernelTraceIntegrand
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {f : M → M} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    (q : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Integrable (kernelTraceIntegrand hJ hJf q ε hε hε1) (dolbeaultMeasure E M) := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : IsFiniteMeasure (dolbeaultMeasure E M) := isFiniteMeasure_dolbeaultMeasure
  obtain ⟨s, b, eigenform, ev, hemb, hev_nn, hlap, _, hfin⟩ := exists_dolbeault_spectral_basis hJ q
  have _ : Countable s := countable_of_forall_finite_le ev hfin
  let F : s → M → ℂ := fun i x ↦
    (((1 + ε * ev i)⁻¹ ^ (2 * (Module.finrank ℂ E + 1)) : ℝ) : ℂ) *
      ⟪evalZeroQFiber q x (eigenform i),
        evalZeroQFiber q x (pullbackZeroQ hf hJf q (eigenform i))⟫_ℂ
  have hF_cont (i : s) : Continuous (F i) := by
    have hFeq : F i = fun x ↦
        (((1 + ε * ev i)⁻¹ ^ (2 * (Module.finrank ℂ E + 1)) : ℝ) : ℂ) *
          hermitianFormInner (TangentSpace 𝓘(ℝ, E) x) (0 + q)
            ((eigenform i).1.1 x) ((pullbackZeroQ hf hJf q (eigenform i)).1.1 x) :=
      funext fun x ↦ by
        dsimp only [F]
        rw [zeroQFiber_inner, evalZeroQFiber_val, evalZeroQFiber_val]
    rw [hFeq]
    exact continuous_const.mul (continuous_hermitianFormInner (eigenform i).1
      (pullbackZeroQ hf hJf q (eigenform i)).1)
  have hsum_cont (S : Finset s) : Continuous (fun x ↦ ∑ i ∈ S, F i x) := by
    classical
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a S ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a S, F i x) = F a + fun x ↦ ∑ i ∈ S, F i x :=
        funext fun x ↦ Finset.sum_insert ha
      rw [heq]
      exact (hF_cont a).add ih
  have hmeas : AEStronglyMeasurable (kernelTraceIntegrand hJ hJf q ε hε hε1)
      (dolbeaultMeasure E M) := by
    refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset s))
      (fun S ↦ (hsum_cont S).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    exact (kernelTraceIntegrand_hasSum_eigenbasis hJ hf hJf q ε hε hε1 b eigenform ev
      hemb hev_nn hlap x).1
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_resolventEvalOp_norm_bound hJ q
  obtain ⟨Mf, hMf_nn, hMf⟩ := exists_fiberPullback_norm_bound hf hJf q
  let n := Module.finrank ℂ E
  let eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv.trans
      (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toContinuousLinearEquiv
  let d : ℝ := (Module.finrank ℂ ↥(zeroQSubmodule n q) : ℝ)
  let B : ℝ := d * Mf * (C₀ * ε⁻¹ ^ (n + 1)) ^ 2
  refine Integrable.of_bound hmeas B (Filter.Eventually.of_forall fun x ↦ ?_)
  calc ‖kernelTraceIntegrand hJ hJf q ε hε hε1 x‖
      ≤ (Module.finrank ℂ (ZeroQFiber E M q x) : ℝ) *
          ‖fiberPullback hJf q x ∘L resolventEvalOp hJ q ε hε hε1 (f x) ∘L
            resolventKernelOp hJ q ε hε hε1 x‖ :=
        norm_kernelTraceIntegrand_le hJ hJf q ε hε hε1 x
    _ = d * ‖fiberPullback hJf q x ∘L resolventEvalOp hJ q ε hε hε1 (f x) ∘L
          resolventKernelOp hJ q ε hε hε1 x‖ := by
        rw [finrank_zeroQFiber_eq eE q x]
    _ ≤ d * (‖fiberPullback hJf q x‖ *
          (‖resolventEvalOp hJ q ε hε hε1 (f x)‖ * ‖resolventKernelOp hJ q ε hε hε1 x‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ d * (Mf * ((C₀ * ε⁻¹ ^ (n + 1)) * (C₀ * ε⁻¹ ^ (n + 1)))) := by
        rw [norm_resolventKernelOp_eq]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul (hMf x) (mul_le_mul (hC₀ ε hε hε1 (f x)) (hC₀ ε hε hε1 x)
          (norm_nonneg _) (by positivity)) (by positivity) hMf_nn
    _ = B := by dsimp only [B]; ring

/-- For every smooth spectral basis of `Δ_q`, the integral of `kernelTraceIntegrand` equals the
weighted eigenbasis trace series with exponent `2 * (n + 1)`. -/
theorem integral_kernelTraceIntegrand_eq_tsum
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {f : M → M} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    (q : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {s : Set (DolbeaultL2 E M q)} (b : HilbertBasis s ℂ (DolbeaultL2 E M q))
    (eigenform : s → (ofComplexManifold E M).typeForms (F := ℂ) 0 q) (ev : s → ℝ)
    (hemb : ∀ i : s, embedL2 q (eigenform i) = b i)
    (hev_nn : ∀ i : s, 0 ≤ ev i)
    (hlap : ∀ i : s, dolbeaultLaplacian q (eigenform i) = (ev i : ℂ) • eigenform i)
    (hfin : ∀ R : ℝ, Set.Finite {i : s | ev i ≤ R}) :
    Summable (fun i : s ↦
      (((1 + ε * ev i)⁻¹ ^ (2 * (Module.finrank ℂ E + 1)) : ℝ) : ℂ) *
        ⟪b i, embedL2 q (pullbackZeroQ hf hJf q (eigenform i))⟫_ℂ) ∧
    ∫ x : M, kernelTraceIntegrand hJ hJf q ε hε hε1 x ∂(dolbeaultMeasure E M) =
      ∑' i : s, (((1 + ε * ev i)⁻¹ ^ (2 * (Module.finrank ℂ E + 1)) : ℝ) : ℂ) *
        ⟪b i, embedL2 q (pullbackZeroQ hf hJf q (eigenform i))⟫_ℂ := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : IsFiniteMeasure (dolbeaultMeasure E M) := isFiniteMeasure_dolbeaultMeasure
  have _ : Countable s := countable_of_forall_finite_le ev hfin
  let F : s → M → ℂ := fun i x ↦
    (((1 + ε * ev i)⁻¹ ^ (2 * (Module.finrank ℂ E + 1)) : ℝ) : ℂ) *
      ⟪evalZeroQFiber q x (eigenform i),
        evalZeroQFiber q x (pullbackZeroQ hf hJf q (eigenform i))⟫_ℂ
  have hFeq (i : s) : F i = fun x ↦
      (((1 + ε * ev i)⁻¹ ^ (2 * (Module.finrank ℂ E + 1)) : ℝ) : ℂ) *
        hermitianFormInner (TangentSpace 𝓘(ℝ, E) x) (0 + q)
          ((eigenform i).1.1 x) ((pullbackZeroQ hf hJf q (eigenform i)).1.1 x) :=
    funext fun x ↦ by
      dsimp only [F]
      rw [zeroQFiber_inner, evalZeroQFiber_val, evalZeroQFiber_val]
  have hF_int (i : s) : Integrable (F i) (dolbeaultMeasure E M) := by
    rw [hFeq i]
    exact (integrable_hermitianFormInner (eigenform i).1
      (pullbackZeroQ hf hJf q (eigenform i)).1).const_mul _
  have hF_integral (i : s) :
      ∫ x : M, F i x ∂(dolbeaultMeasure E M) =
        (((1 + ε * ev i)⁻¹ ^ (2 * (Module.finrank ℂ E + 1)) : ℝ) : ℂ) *
          ⟪b i, embedL2 q (pullbackZeroQ hf hJf q (eigenform i))⟫_ℂ := by
    rw [hFeq i, integral_const_mul, ← hemb i, embedL2_inner, dolbeaultL2Inner_eq_integral]
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_resolventEvalOp_norm_bound hJ q
  obtain ⟨Mf, hMf_nn, hMf⟩ := exists_fiberPullback_norm_bound hf hJf q
  let n := Module.finrank ℂ E
  let eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv.trans
      (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toContinuousLinearEquiv
  let d : ℝ := (Module.finrank ℂ ↥(zeroQSubmodule n q) : ℝ)
  let Bdom : ℝ := (1 / 2 : ℝ) * d * (1 + Mf ^ 2) * (C₀ * ε⁻¹ ^ (n + 1)) ^ 2
  have htsum_pt (x : M) :
      ∑' i : s, F i x = kernelTraceIntegrand hJ hJf q ε hε hε1 x ∧
        Summable (fun i : s ↦ ‖F i x‖) ∧
        ∑' i : s, ‖F i x‖ ≤ Bdom := by
    have h := kernelTraceIntegrand_hasSum_eigenbasis hJ hf hJf q ε hε hε1 b eigenform ev
      hemb hev_nn hlap x
    refine ⟨h.1.tsum_eq, h.2.1, h.2.2.trans ?_⟩
    rw [finrank_zeroQFiber_eq eE q x]
    have h1 : ‖resolventEvalOp hJ q ε hε hε1 x‖ ^ 2 ≤ (C₀ * ε⁻¹ ^ (n + 1)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hC₀ ε hε hε1 x) 2
    have h2 : ‖fiberPullback hJf q x‖ ^ 2 * ‖resolventEvalOp hJ q ε hε hε1 (f x)‖ ^ 2 ≤
        Mf ^ 2 * (C₀ * ε⁻¹ ^ (n + 1)) ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hMf x) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (hC₀ ε hε hε1 (f x)) 2) (sq_nonneg _) (sq_nonneg _)
    calc (1 / 2 : ℝ) * d *
            (‖resolventEvalOp hJ q ε hε hε1 x‖ ^ 2 +
              ‖fiberPullback hJf q x‖ ^ 2 * ‖resolventEvalOp hJ q ε hε hε1 (f x)‖ ^ 2)
        ≤ (1 / 2 : ℝ) * d * ((C₀ * ε⁻¹ ^ (n + 1)) ^ 2 + Mf ^ 2 * (C₀ * ε⁻¹ ^ (n + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = Bdom := by dsimp only [Bdom]; ring
  have hsum_norm_int (S : Finset s) :
      Integrable (fun x ↦ ∑ i ∈ S, ‖F i x‖) (dolbeaultMeasure E M) ∧
        ∑ i ∈ S, ∫ x : M, ‖F i x‖ ∂(dolbeaultMeasure E M) =
          ∫ x : M, (∑ i ∈ S, ‖F i x‖) ∂(dolbeaultMeasure E M) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a S, ‖F i x‖) =
          (fun x ↦ ‖F a x‖) + fun x ↦ ∑ i ∈ S, ‖F i x‖ :=
        funext fun x ↦ Finset.sum_insert ha
      refine ⟨heq ▸ (hF_int a).norm.add ih.1, ?_⟩
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hF_int a).norm ih.1, ih.2]
  have hsum_int_norm : Summable (fun i : s ↦ ∫ x : M, ‖F i x‖ ∂(dolbeaultMeasure E M)) := by
    refine summable_of_sum_le (c := Bdom * (dolbeaultMeasure E M).real Set.univ)
      (fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun S ↦ ?_
    rw [(hsum_norm_int S).2]
    have hle : ∫ x : M, (∑ i ∈ S, ‖F i x‖) ∂(dolbeaultMeasure E M) ≤
        ∫ _x : M, Bdom ∂(dolbeaultMeasure E M) := by
      refine integral_mono (hsum_norm_int S).1 (integrable_const Bdom) fun x ↦ ?_
      exact ((htsum_pt x).2.1.sum_le_tsum S (fun _ _ ↦ norm_nonneg _)).trans (htsum_pt x).2.2
    simpa [integral_const, smul_eq_mul, mul_comm] using hle
  have hsum_int : Summable (fun i : s ↦ ∫ x : M, F i x ∂(dolbeaultMeasure E M)) :=
    hsum_int_norm.of_norm_bounded fun i ↦ norm_integral_le_integral_norm _
  have heq_tsum := integral_tsum_of_summable_integral_norm hF_int hsum_int_norm
  simp_rw [hF_integral] at hsum_int heq_tsum
  refine ⟨hsum_int, ?_⟩
  rw [heq_tsum]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (htsum_pt x).1.symm)

/-- **Exact global resolvent kernel trace formula**: for every `ε ∈ (0, 1]`, the holomorphic
Lefschetz number of `f` equals the alternating sum of global integrals of `kernelTraceIntegrand`. -/
theorem holomorphicLefschetzNumber_eq_sum_integral_kernelTraceIntegrand
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {f : M → M} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    holomorphicLefschetzNumber E f hf hJf =
      ∑ q ∈ Finset.range (Module.finrank ℂ E + 1),
        (-1 : ℂ) ^ q *
          ∫ x : M, kernelTraceIntegrand hJ hJf q ε hε hε1 x ∂(dolbeaultMeasure E M) := by
  choose s b eigenform ev hemb hev_nn hlap _ hfin using
    fun q ↦ exists_dolbeault_spectral_basis hJ q
  have hq_eq (q : ℕ) :=
    integral_kernelTraceIntegrand_eq_tsum hJ hf hJf q ε hε hε1
      (b q) (eigenform q) (ev q) (hemb q) (hev_nn q) (hlap q) (hfin q)
  rw [holomorphicLefschetzNumber_eq_sum_tsum_of_summable hJ hf hJf ε
    (2 * (Module.finrank ℂ E + 1)) s b eigenform ev hemb hev_nn hlap hfin
    (fun q _ ↦ (hq_eq q).1)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [(hq_eq q).2]

end ResolventKernel

end TauCeti
