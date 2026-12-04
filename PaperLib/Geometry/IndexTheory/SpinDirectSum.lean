/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinTrace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Affine

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Complex Trace Derivatives and Direct-Sum Spinor Connections

Provides `ℂ`-linear covariant derivative differentiation rules, vanishing of the covariant
derivative of a traceless `ℂ`-linear endomorphism (`trace_hom_complex_eq_zero`), `ℂ`-linearity
of curvature (`curvatureTensor_complex_smul`), smoothness of `cov.addOneForm A`, and the direct-sum
covariant derivative `prodCovariantDerivative` on `Spos ×ᵇ Sneg`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Finset Module Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

open TauCeti

namespace IndexTheory

/-! ### 1. Complex trace and `ℂ`-linear covariant derivatives -/

section ComplexTraceDeriv

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
theorem contMDiffAt_real_complex_section {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
    [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
    {f : M → ℂ} {σ : Π y : M, V y} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f x) (hσ : CMDiffAt ∞ (T% σ) x) :
    CMDiffAt ∞ (T% (fun y ↦ f y • σ y)) x := by
  have hre : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ (f y).re) x :=
    Complex.reCLM.contDiff.contMDiff.contMDiffAt.comp x hf
  have him : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ (f y).im) x :=
    Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp x hf
  have hIσ : CMDiffAt ∞ (T% (fun y ↦ Complex.I • σ y)) x :=
    (contMDiffAt_const (c := Complex.I)).smul_totalSpace hσ
  refine ((hre.smul_section hσ).add_section (him.smul_section hIσ)).congr_of_eventuallyEq ?_
  filter_upwards with y
  congr 1
  calc f y • σ y
      = (((f y).re : ℂ) + ((f y).im : ℂ) * Complex.I) • σ y := by
          rw [Complex.re_add_im]
    _ = ((f y).re : ℂ) • σ y + (((f y).im : ℂ) * Complex.I) • σ y := add_smul _ _ _
    _ = (f y).re • σ y + (f y).im • (Complex.I • σ y) := by
          rw [← smul_smul]
          congr 1 <;> exact algebraMap_smul (R := ℝ) ℂ _ _

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
theorem covariantDerivative_complex_smul {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
    [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
    (cov : CovariantDerivative I F V)
    (hC : ∀ (c : ℂ) (σ : Π y : M, V y) (y : M) (v : TangentSpace I y),
      CMDiff ∞ (T% σ) → cov (fun z ↦ c • σ z) y v = c • cov σ y v)
    {f : M → ℂ} {σ : Π y : M, V y} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f x) (hσ : CMDiff ∞ (T% σ))
    (u : TangentSpace I x) :
    cov (fun y ↦ f y • σ y) x u =
      f x • cov σ x u + (mvfderiv I f x u) • σ x := by
  have hf_md := hf.mdifferentiableAt (by simp)
  have hre_md : MDiffAt (fun y ↦ (f y).re) x :=
    (Complex.reCLM.contDiff.contMDiff.contMDiffAt.comp x hf).mdifferentiableAt (by simp)
  have him_md : MDiffAt (fun y ↦ (f y).im) x :=
    (Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp x hf).mdifferentiableAt (by simp)
  have hIσ : CMDiff ∞ (T% (fun y ↦ Complex.I • σ y)) :=
    (contMDiff_const (c := Complex.I)).smul_totalSpace hσ
  have hdec : (fun y ↦ f y • σ y) =
      (fun y ↦ (f y).re) • σ + (fun y ↦ (f y).im) • (fun y ↦ Complex.I • σ y) := by
    ext y
    change f y • σ y = (f y).re • σ y + (f y).im • (Complex.I • σ y)
    calc f y • σ y = (((f y).re : ℂ) + ((f y).im : ℂ) * Complex.I) • σ y := by
            rw [Complex.re_add_im]
      _ = ((f y).re : ℂ) • σ y + (((f y).im : ℂ) * Complex.I) • σ y := add_smul _ _ _
      _ = (f y).re • σ y + (f y).im • (Complex.I • σ y) := by
            rw [← smul_smul]
            congr 1 <;> exact algebraMap_smul (R := ℝ) ℂ _ _
  have h1 := hre_md.smul_section ((hσ x).mdifferentiableAt (by simp))
  have h2 := him_md.smul_section ((hIσ x).mdifferentiableAt (by simp))
  rw [hdec, cov.isCovariantDerivativeOnUniv.add h1 h2, add_apply]
  rw [cov.covariantDerivative_smul_section_apply hre_md ((hσ x).mdifferentiableAt (by simp)) u,
    cov.covariantDerivative_smul_section_apply him_md ((hIσ x).mdifferentiableAt (by simp)) u]
  rw [hC Complex.I σ x u hσ]
  have hmf : mvfderiv I f x u =
      ((mvfderiv I (fun y ↦ (f y).re) x u : ℂ) +
        (mvfderiv I (fun y ↦ (f y).im) x u : ℂ) * Complex.I) := by
    have hre_f : mvfderiv I (fun y ↦ (f y).re) x u =
        (Complex.reCLM (mvfderiv I f x u)) := by
      have hc := (((Complex.reCLM.hasFDerivAt (x := f x)).hasMFDerivAt
        (𝕜 := ℝ) (E := ℂ) (E' := ℝ)).comp x hf_md.hasMFDerivAt).mfderiv
      rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
      change (mfderiv I 𝓘(ℝ, ℝ) (Complex.reCLM ∘ f) x) u = _
      rw [hc]
      rfl
    have him_f : mvfderiv I (fun y ↦ (f y).im) x u =
        (Complex.imCLM (mvfderiv I f x u)) := by
      have hc := (((Complex.imCLM.hasFDerivAt (x := f x)).hasMFDerivAt
        (𝕜 := ℝ) (E := ℂ) (E' := ℝ)).comp x hf_md.hasMFDerivAt).mfderiv
      rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
      change (mfderiv I 𝓘(ℝ, ℝ) (Complex.imCLM ∘ f) x) u = _
      rw [hc]
      rfl
    rw [hre_f, him_f]
    exact (Complex.re_add_im (mvfderiv I f x u)).symm
  rw [hmf]
  calc ((f x).re • cov σ x u + mvfderiv I (fun y ↦ (f y).re) x u • σ x) +
        ((f x).im • (Complex.I • cov σ x u) +
          mvfderiv I (fun y ↦ (f y).im) x u • (Complex.I • σ x))
      = ((f x).re • cov σ x u + (f x).im • (Complex.I • cov σ x u)) +
          (mvfderiv I (fun y ↦ (f y).re) x u • σ x +
            mvfderiv I (fun y ↦ (f y).im) x u • (Complex.I • σ x)) := by abel
    _ = f x • cov σ x u +
          ((mvfderiv I (fun y ↦ (f y).re) x u : ℂ) +
            (mvfderiv I (fun y ↦ (f y).im) x u : ℂ) * Complex.I) • σ x := by
          congr 1
          · calc (f x).re • cov σ x u + (f x).im • (Complex.I • cov σ x u)
                = ((f x).re : ℂ) • cov σ x u +
                    ((f x).im : ℂ) • (Complex.I • cov σ x u) := by
                    congr 1 <;> exact (algebraMap_smul (R := ℝ) ℂ _ _).symm
              _ = (((f x).re : ℂ) + ((f x).im : ℂ) * Complex.I) • cov σ x u := by
                    rw [smul_smul, add_smul]
              _ = f x • cov σ x u := by rw [Complex.re_add_im]
          · calc mvfderiv I (fun y ↦ (f y).re) x u • σ x +
                  mvfderiv I (fun y ↦ (f y).im) x u • (Complex.I • σ x)
                = (mvfderiv I (fun y ↦ (f y).re) x u : ℂ) • σ x +
                    (mvfderiv I (fun y ↦ (f y).im) x u : ℂ) • (Complex.I • σ x) := by
                    congr 1 <;> exact (algebraMap_smul (R := ℝ) ℂ _ _).symm
              _ = _ := by rw [smul_smul, add_smul]

theorem curvatureTensor_complex_smul {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
    [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
    [ContMDiffVectorBundle ∞ F V I]
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (hC : ∀ (c : ℂ) (σ : Π y : M, V y) (y : M) (v : TangentSpace I y),
      CMDiff ∞ (T% σ) → cov (fun z ↦ c • σ z) y v = c • cov σ y v)
    (x : M) (u v : TangentSpace I x) (c : ℂ) (s : V x) :
    cov.curvatureTensor x u v (c • s) = c • cov.curvatureTensor x u v s := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨σ, hσ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ s
  have hσc : CMDiff ∞ (T% (fun y ↦ c • σ y)) :=
    fun y ↦ contMDiffAt_real_complex_section contMDiffAt_const (hσ y)
  rw [cov.curvatureTensor_apply x hX hY hσc, cov.curvatureTensor_apply x hX hY hσ,
    curvatureOperator_apply, curvatureOperator_apply]
  have hYsm : (fun y ↦ cov (fun z ↦ c • σ z) y (Y y)) = fun y ↦ c • cov σ y (Y y) :=
    funext fun y ↦ hC c σ y (Y y) hσ
  have hXsm : (fun y ↦ cov (fun z ↦ c • σ z) y (X y)) = fun y ↦ c • cov σ y (X y) :=
    funext fun y ↦ hC c σ y (X y) hσ
  have hYcd : CMDiff ∞ (T% (fun y ↦ cov σ y (Y y))) := cov.contMDiff_apply hY hσ
  have hXcd : CMDiff ∞ (T% (fun y ↦ cov σ y (X y))) := cov.contMDiff_apply hX hσ
  rw [hYsm, hXsm, hC c _ x (X x) hYcd, hC c _ x (Y x) hXcd,
    hC c σ x (VectorField.mlieBracket I X Y x) hσ]
  simp only [smul_sub]

theorem trace_hom_complex_eq_zero {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [FiniteDimensional ℝ F] [FiniteDimensional ℂ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
    [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
    [ContMDiffVectorBundle ∞ F V I]
    (cov : CovariantDerivative I F V)
    (hC : ∀ (c : ℂ) (σ : Π y : M, V y) (y : M) (v : TangentSpace I y),
      CMDiff ∞ (T% σ) → cov (fun z ↦ c • σ z) y v = c • cov σ y v)
    {T : Π x : M, V x →L[ℂ] V x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y
        ((T y).restrictScalars ℝ)))
    (hTr : ∀ y : M, ∀ [FiniteDimensional ℂ (V y)],
      LinearMap.trace ℂ (V y) (T y).toLinearMap = 0)
    (x : M) (u : TangentSpace I x) (A : V x →L[ℂ] V x)
    (hA : ∀ v : V x, A v = cov.hom cov (fun y ↦ (T y).restrictScalars ℝ) x u v) :
    LinearMap.trace ℂ (V x) A.toLinearMap = 0 := by
  classical
  let e := trivializationAt F V x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
  let b := Module.finBasis ℂ F
  obtain ⟨ρ, hρsupp, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) (e.open_baseSet.mem_nhds hx)).mem_iff.mp
      (e.open_baseSet.mem_nhds hx)
  let s : Fin (finrank ℂ F) → Π y : M, V y := fun i y ↦
    if hy : y ∈ e.baseSet then (ρ y : ℝ) • e.symmL ℂ y (b i) else 0
  have hs_sm : ∀ i, CMDiff ∞ (T% (s i)) := fun i ↦ by
    have hloc : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
        (fun y ↦ TotalSpace.mk' F (E := V) y (e.symm y (b i))) e.baseSet :=
      TauCeti.Manifold.contMDiffOn_symm_baseSet (I := I) (e := e) (b i)
    have hglob := ρ.contMDiff.contMDiffOn.smul_section_of_tsupport e.open_baseSet hρsupp hloc
    refine hglob.congr fun y ↦ congrArg (TotalSpace.mk' F (E := V) y) ?_
    by_cases hy : y ∈ e.baseSet
    · simp only [s, hy, dite_true]
      congr 1
      exact e.symmL_apply (R := ℂ) hy (b i)
    · have hρ0 : ρ y = 0 := by
        by_contra hnz
        exact hy (hρsupp (subset_closure hnz))
      simp only [s, hy, dite_false]
      change (0 : V y) = ρ y • e.symm y (b i)
      rw [hρ0, zero_smul]
  let f : Fin (finrank ℂ F) → Fin (finrank ℂ F) → M → ℂ := fun i j y ↦
    if hy : y ∈ e.baseSet then b.repr (e.continuousLinearMapAt ℂ y (T y (s i y))) j else 0
  have hf_cd : ∀ i j, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (f i j) x := fun i j ↦ by
    have hTs : CMDiff ∞ (T% (fun y ↦ T y (s i y))) := fun y ↦
      (hT y).clm_bundle_apply ((hs_sm i) y)
    have he_cd : ContMDiffAt I 𝓘(ℝ, F) ∞
        (fun y ↦ (e ⟨y, T y (s i y)⟩).2) x := by
      have hcd := ((e.contMDiffOn_iff (fun y hy ↦ e.mem_source.2 hy)).1
        ((hTs).contMDiffOn)).2
      exact (hcd x hx).contMDiffAt (e.open_baseSet.mem_nhds hx)
    have hlin : ContDiff ℝ ∞ (fun v : F ↦ b.repr v j) :=
      ((b.coord j).toContinuousLinearMap.restrictScalars ℝ).contDiff
    have hcomp : ContMDiffAt I 𝓘(ℝ, ℂ) ∞
        (fun y ↦ b.repr ((e ⟨y, T y (s i y)⟩).2) j) x :=
      hlin.contDiffAt.comp_contMDiffAt he_cd
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    simp only [f, hy, dite_true]
    rw [e.continuousLinearMapAt_apply_of_mem ℂ hy (T y (s i y))]
  have hT_exp : ∀ i, ∀ᶠ y in 𝓝 x,
      T y (s i y) = ∑ j, f i j y • s j y := fun i ↦ by
    filter_upwards [ρ.eventuallyEq_one, e.open_baseSet.mem_nhds hx] with y hρy hy
    rw [Pi.one_apply] at hρy
    have h1 : T y (s i y) =
        e.symmL ℂ y (e.continuousLinearMapAt ℂ y (T y (s i y))) :=
      (e.symmL_continuousLinearMapAt hy (T y (s i y))).symm
    have h2 : e.continuousLinearMapAt ℂ y (T y (s i y)) =
        ∑ j, b.repr (e.continuousLinearMapAt ℂ y (T y (s i y))) j • b j :=
      (b.sum_repr _).symm
    rw [h1, h2, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f, s, hy, dite_true, hρy, one_smul, map_smul]
  have hcov_T : ∀ i, cov (fun y ↦ T y (s i y)) x u =
      ∑ j, (f i j x • cov (s j) x u + mvfderiv I (f i j) x u • s j x) := fun i ↦ by
    have hsum_sm : CMDiffAt ∞ (T% (fun y ↦ ∑ j, f i j y • s j y)) x :=
      ContMDiffAt.sum_section fun j _ ↦
        contMDiffAt_real_complex_section (hf_cd i j) ((hs_sm j) x)
    have hTs : CMDiff ∞ (T% (fun y ↦ T y (s i y))) := fun y ↦
      (hT y).clm_bundle_apply ((hs_sm i) y)
    have hcongr := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hTs x).mdifferentiableAt (by simp)) (hsum_sm.mdifferentiableAt (by simp))
      Filter.univ_mem (hT_exp i)
    rw [hcongr]
    have hsum_eq : (fun y ↦ ∑ j, f i j y • s j y) =
        ∑ j, fun y ↦ f i j y • s j y := by ext y; simp [Finset.sum_apply]
    rw [hsum_eq, TauCeti.Manifold.covariantDerivative_sum cov.isCovariantDerivativeOnUniv
      (mem_univ x) (fun j _ ↦
        (contMDiffAt_real_complex_section (hf_cd i j) ((hs_sm j) x)).mdifferentiableAt
          (by simp))]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦
      covariantDerivative_complex_smul cov hC (hf_cd i j) (hs_sm j) u
  let bx : Basis (Fin (finrank ℂ F)) ℂ (V x) := e.basisAt b hx
  have hbx_eq : ∀ i, s i x = bx i := fun i ↦ by
    simp [s, hx, bx, TauCeti.Manifold.basisAt_apply b hx i]
  have hA_bx : ∀ i, A (bx i) =
      ∑ j, (f i j x • cov (s j) x u + mvfderiv I (f i j) x u • bx j) -
        T x (cov (s i) x u) := fun i ↦ by
    rw [← hbx_eq i, hA (s i x)]
    have hTs_md : MDiffAt
        (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y
          ((T y).restrictScalars ℝ)) x :=
      (hT x).mdifferentiableAt (by simp)
    rw [cov.hom_apply cov hTs_md ((hs_sm i x).mdifferentiableAt (by simp)) u]
    change cov (fun y ↦ T y (s i y)) x u - T x (cov (s i) x u) = _
    rw [hcov_T i]
    simp_rw [hbx_eq]
  have hT_bx : ∀ k, T x (bx k) = ∑ l, f k l x • bx l := fun k ↦ by
    have h := (hT_exp k).self_of_nhds
    simpa only [hbx_eq] using h
  let c : Fin (finrank ℂ F) → Fin (finrank ℂ F) → ℂ := fun i k ↦
    bx.repr (cov (s i) x u) k
  have hcov_exp : ∀ i, cov (s i) x u = ∑ k, c i k • bx k := fun i ↦
    (bx.sum_repr (cov (s i) x u)).symm
  rw [LinearMap.trace_eq_matrix_trace ℂ bx]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe]
  have hsum_fap (s₀ : Finset (Fin (finrank ℂ F)))
      (g : Fin (finrank ℂ F) → Fin (finrank ℂ F) →₀ ℂ) (k : Fin (finrank ℂ F)) :
      (∑ a ∈ s₀, g a : Fin (finrank ℂ F) →₀ ℂ) k = ∑ a ∈ s₀, g a k := by
    induction s₀ using Finset.induction with
    | empty => simp
    | @insert a₀ s₀ ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih]
  have hdiag : ∀ i, bx.repr (A (bx i)) i =
      mvfderiv I (f i i) x u + ∑ j, f i j x * c j i - ∑ k, c i k * f k i x := fun i ↦ by
    rw [hA_bx i, map_sub, map_sum, Finsupp.coe_sub, Pi.sub_apply, hsum_fap Finset.univ]
    have h1 : (∑ j, bx.repr
          (f i j x • cov (s j) x u + mvfderiv I (f i j) x u • bx j) i) =
        mvfderiv I (f i i) x u + ∑ j, f i j x * c j i := by
      simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, bx.repr_self, Finsupp.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp only [c]
      rw [add_comm]
    have h2 : bx.repr (T x (cov (s i) x u)) i = ∑ k, c i k * f k i x := by
      conv_lhs => rw [hcov_exp i, map_sum]
      simp only [map_smul, hT_bx, Finset.smul_sum, smul_smul, map_sum, hsum_fap Finset.univ,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        bx.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h1, h2]
  simp_rw [hdiag]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hcross : (∑ i, ∑ j, f i j x * c j i) - ∑ i, ∑ k, c i k * f k i x = 0 := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j ↦ f i j x * c j i)]
    simp_rw [mul_comm (f _ _ x) (c _ _)]
    exact sub_self _
  have htr0 : (∑ i, mvfderiv I (f i i) x u) = 0 := by
    have hsum_f : (fun y ↦ ∑ i, f i i y) =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) := by
      filter_upwards [ρ.eventuallyEq_one, e.open_baseSet.mem_nhds hx] with y hρy hy
      rw [Pi.one_apply] at hρy
      let _ : FiniteDimensional ℂ (V y) := VectorBundle.finiteDimensional ℂ F V y
      let by_ : Basis (Fin (finrank ℂ F)) ℂ (V y) := e.basisAt b hy
      have htrace := hTr y
      rw [LinearMap.trace_eq_matrix_trace ℂ by_] at htrace
      simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
        ContinuousLinearMap.coe_coe] at htrace
      rw [← htrace]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsy : s i y = by_ i := by
        simp [s, hy, hρy, by_, TauCeti.Manifold.basisAt_apply b hy i]
      simp only [f, hy, dite_true, hsy]
      rw [e.continuousLinearMapAt_apply_of_mem ℂ hy]
      rfl
    have hsum_fn : (fun y ↦ ∑ i, f i i y) = ∑ i, f i i := by ext y; simp [Finset.sum_apply]
    have hH : HasMFDerivAt I 𝓘(ℝ, ℂ) (∑ i, f i i) x (∑ i, mvfderiv I (f i i) x) :=
      HasMFDerivAt.sum fun i _ ↦ ((hf_cd i i).mdifferentiableAt (by simp)).hasMFDerivAt
    have hmv : mvfderiv I (fun y ↦ ∑ i, f i i y) x u = ∑ i, mvfderiv I (f i i) x u := by
      rw [hsum_fn, mvfderiv_apply_eq_mfderiv_apply, hH.mfderiv]
      exact sum_apply ..
    rw [← hmv, hsum_f.mvfderiv_eq, mvfderiv_const, zero_apply]
  rw [htr0, zero_add]
  exact hcross

theorem contMDiffCovariantDerivative_addOneForm
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousSMul ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (A : Π x : M, V x →L[ℝ] TangentSpace I x →L[ℝ] V x)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] E →L[ℝ] F)
        (E := fun y ↦ V y →L[ℝ] TangentSpace I y →L[ℝ] V y) x (A x))) :
    ContMDiffCovariantDerivative (cov.addOneForm A) ∞ where
  contMDiff := by
    refine ⟨fun {σ} hσ ↦ ?_⟩
    rw [contMDiffOn_univ] at hσ ⊢
    let _ : ∀ x, ContinuousAdd (V x) := fun _ ↦ inferInstance
    let _ : ∀ x, ContinuousSMul ℝ (V x) := fun _ ↦ inferInstance
    refine (TauCeti.Manifold.contMDiff_hom_iff (V := TangentSpace I) (W := V)
      (fun x ↦ (cov.addOneForm A) σ x)).2 fun X hX x ↦ ?_
    have h1 := cov.contMDiff_apply hX hσ x
    have h2 : ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞
        (fun y ↦ TotalSpace.mk' F (E := V) y (A y (σ y) (X y))) x :=
      ((hA x).clm_bundle_apply (hσ x)).clm_bundle_apply (hX x)
    exact (h1.add_section h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

end ComplexTraceDeriv

/-! ### 2. Direct-sum covariant derivative on `Spos ×ᵇ Sneg` -/

section DirectSumConnection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {Fpos : Type*} [NormedAddCommGroup Fpos] [NormedSpace ℝ Fpos] [FiniteDimensional ℝ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, AddCommGroup (Spos x)] [∀ x, Module ℝ (Spos x)]
  [∀ x, TopologicalSpace (Spos x)] [∀ x, IsTopologicalAddGroup (Spos x)]
  [∀ x, ContinuousSMul ℝ (Spos x)] [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos I]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [NormedSpace ℝ Fneg] [FiniteDimensional ℝ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, AddCommGroup (Sneg x)] [∀ x, Module ℝ (Sneg x)]
  [∀ x, TopologicalSpace (Sneg x)] [∀ x, IsTopologicalAddGroup (Sneg x)]
  [∀ x, ContinuousSMul ℝ (Sneg x)] [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg I]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ Fpos]
  [∀ x, Module ℝ (Spos x)] [∀ x, IsTopologicalAddGroup (Spos x)]
  [∀ x, ContinuousSMul ℝ (Spos x)]
  [VectorBundle ℝ Fpos Spos] [ContMDiffVectorBundle ∞ Fpos Spos I]
  [FiniteDimensional ℝ Fneg] [∀ x, Module ℝ (Sneg x)]
  [∀ x, IsTopologicalAddGroup (Sneg x)] [∀ x, ContinuousSMul ℝ (Sneg x)]
  [VectorBundle ℝ Fneg Sneg] [ContMDiffVectorBundle ∞ Fneg Sneg I] in
theorem mdiffAt_prod_fst {σ : Π y : M, (Spos ×ᵇ Sneg) y} {x : M}
    (hσ : MDiffAt (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) x) :
    MDiffAt (T% (fun y ↦ (σ y).1)) x := by
  have hσ' := (mdifferentiableAt_totalSpace (IB := I) (F := Fpos × Fneg) (E := Spos ×ᵇ Sneg)
    (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y))).1 hσ
  refine (mdifferentiableAt_totalSpace (IB := I) (F := Fpos) (E := Spos)
    (fun y ↦ TotalSpace.mk' Fpos (E := Spos) y (σ y).1)).2 ⟨hσ'.1, ?_⟩
  have hcomp : MDiffAt (fun y ↦ ContinuousLinearMap.fst ℝ Fpos Fneg
      ((trivializationAt (Fpos × Fneg) (Spos ×ᵇ Sneg) x ⟨y, σ y⟩).2)) x :=
    (ContinuousLinearMap.fst ℝ Fpos Fneg).differentiableAt.mdifferentiableAt.comp x hσ'.2
  refine hcomp.congr_of_eventuallyEq ?_
  have h1 : (trivializationAt Fpos Spos x).baseSet ∈ 𝓝 x :=
    (trivializationAt Fpos Spos x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt Fpos Spos x)
  have h2 : (trivializationAt Fneg Sneg x).baseSet ∈ 𝓝 x :=
    (trivializationAt Fneg Sneg x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt Fneg Sneg x)
  filter_upwards [h1, h2] with y _ _
  simp only [FiberBundle.prod_trivializationAt']
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ Fpos]
  [∀ x, Module ℝ (Spos x)] [∀ x, IsTopologicalAddGroup (Spos x)]
  [∀ x, ContinuousSMul ℝ (Spos x)]
  [VectorBundle ℝ Fpos Spos] [ContMDiffVectorBundle ∞ Fpos Spos I]
  [FiniteDimensional ℝ Fneg] [∀ x, Module ℝ (Sneg x)]
  [∀ x, IsTopologicalAddGroup (Sneg x)] [∀ x, ContinuousSMul ℝ (Sneg x)]
  [VectorBundle ℝ Fneg Sneg] [ContMDiffVectorBundle ∞ Fneg Sneg I] in
theorem mdiffAt_prod_snd {σ : Π y : M, (Spos ×ᵇ Sneg) y} {x : M}
    (hσ : MDiffAt (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) x) :
    MDiffAt (T% (fun y ↦ (σ y).2)) x := by
  have hσ' := (mdifferentiableAt_totalSpace (IB := I) (F := Fpos × Fneg) (E := Spos ×ᵇ Sneg)
    (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y))).1 hσ
  refine (mdifferentiableAt_totalSpace (IB := I) (F := Fneg) (E := Sneg)
    (fun y ↦ TotalSpace.mk' Fneg (E := Sneg) y (σ y).2)).2 ⟨hσ'.1, ?_⟩
  have hcomp : MDiffAt (fun y ↦ ContinuousLinearMap.snd ℝ Fpos Fneg
      ((trivializationAt (Fpos × Fneg) (Spos ×ᵇ Sneg) x ⟨y, σ y⟩).2)) x :=
    (ContinuousLinearMap.snd ℝ Fpos Fneg).differentiableAt.mdifferentiableAt.comp x hσ'.2
  refine hcomp.congr_of_eventuallyEq ?_
  have h1 : (trivializationAt Fpos Spos x).baseSet ∈ 𝓝 x :=
    (trivializationAt Fpos Spos x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt Fpos Spos x)
  have h2 : (trivializationAt Fneg Sneg x).baseSet ∈ 𝓝 x :=
    (trivializationAt Fneg Sneg x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt Fneg Sneg x)
  filter_upwards [h1, h2] with y _ _
  simp only [FiberBundle.prod_trivializationAt']
  rfl

/-- Direct-sum covariant derivative on `Spos ×ᵇ Sneg`. -/
def prodCovariantDerivative
    (covPos : CovariantDerivative I Fpos Spos)
    (covNeg : CovariantDerivative I Fneg Sneg) :
    CovariantDerivative I (Fpos × Fneg) (Spos ×ᵇ Sneg) where
  toFun σ x :=
    (ContinuousLinearMap.inl ℝ (Spos x) (Sneg x)).comp (covPos (fun y ↦ (σ y).1) x) +
      (ContinuousLinearMap.inr ℝ (Spos x) (Sneg x)).comp (covNeg (fun y ↦ (σ y).2) x)
  isCovariantDerivativeOnUniv := {
    add := fun {σ σ' x} hσ hσ' hx ↦ by
      have h1 := covPos.isCovariantDerivativeOnUniv.add
        (mdiffAt_prod_fst hσ) (mdiffAt_prod_fst hσ') hx
      have h2 := covNeg.isCovariantDerivativeOnUniv.add
        (mdiffAt_prod_snd hσ) (mdiffAt_prod_snd hσ') hx
      have hs1 : (fun y ↦ ((σ + σ') y).1) = (fun y ↦ (σ y).1) + (fun y ↦ (σ' y).1) := rfl
      have hs2 : (fun y ↦ ((σ + σ') y).2) = (fun y ↦ (σ y).2) + (fun y ↦ (σ' y).2) := rfl
      refine ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ ?_
      · rw [hs1]
        simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
          ContinuousLinearMap.inr_apply, Prod.fst_add, add_zero] using
          congrFun (congrArg DFunLike.coe h1) v
      · rw [hs2]
        simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
          ContinuousLinearMap.inr_apply, Prod.snd_add, zero_add] using
          congrFun (congrArg DFunLike.coe h2) v
    leibniz := fun {σ g x} hσ hg hx ↦ by
      have h1 := covPos.isCovariantDerivativeOnUniv.leibniz (mdiffAt_prod_fst hσ) hg hx
      have h2 := covNeg.isCovariantDerivativeOnUniv.leibniz (mdiffAt_prod_snd hσ) hg hx
      have hs1 : (fun y ↦ ((g • σ) y).1) = g • (fun y ↦ (σ y).1) := rfl
      have hs2 : (fun y ↦ ((g • σ) y).2) = g • (fun y ↦ (σ y).2) := rfl
      refine ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ ?_
      · rw [hs1]
        simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
          ContinuousLinearMap.inr_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          Prod.fst_add, Prod.smul_fst, add_zero] using congrFun (congrArg DFunLike.coe h1) v
      · rw [hs2]
        simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
          ContinuousLinearMap.inr_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          Prod.snd_add, Prod.smul_snd, zero_add] using congrFun (congrArg DFunLike.coe h2) v }

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ Fpos] [VectorBundle ℝ Fpos Spos] [ContMDiffVectorBundle ∞ Fpos Spos I]
  [FiniteDimensional ℝ Fneg] [VectorBundle ℝ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg I] in
theorem prodCovariantDerivative_apply
    (covPos : CovariantDerivative I Fpos Spos)
    (covNeg : CovariantDerivative I Fneg Sneg)
    (σ : Π y : M, (Spos ×ᵇ Sneg) y) (x : M) (u : TangentSpace I x) :
    prodCovariantDerivative covPos covNeg σ x u =
      (covPos (fun y ↦ (σ y).1) x u, covNeg (fun y ↦ (σ y).2) x u) := by
  simp [prodCovariantDerivative]

instance instContMDiffCovariantDerivative_prod
    (covPos : CovariantDerivative I Fpos Spos)
    (covNeg : CovariantDerivative I Fneg Sneg)
    [ContMDiffCovariantDerivative covPos ∞]
    [ContMDiffCovariantDerivative covNeg ∞] :
    ContMDiffCovariantDerivative (prodCovariantDerivative covPos covNeg) ∞ where
  contMDiff := by
    refine ⟨fun {σ} hσ ↦ ?_⟩
    rw [contMDiffOn_univ] at hσ ⊢
    let _ : ∀ x, ContinuousAdd ((Spos ×ᵇ Sneg) x) := fun _ ↦ inferInstance
    let _ : ∀ x, ContinuousSMul ℝ ((Spos ×ᵇ Sneg) x) := fun _ ↦ inferInstance
    refine (TauCeti.Manifold.contMDiff_hom_iff
      (V := fun x ↦ TangentSpace I x) (W := Spos ×ᵇ Sneg)
      (fun x ↦ prodCovariantDerivative covPos covNeg σ x)).2 fun X hX x ↦ ?_
    have hσ' := fun y ↦ (Bundle.contMDiffAt_totalSpace_prod_iff
      (f := fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) z (σ z))).1 (hσ y)
    have hσ1 : CMDiff ∞ (T% (fun y ↦ (σ y).1)) := fun y ↦ (hσ' y).1
    have hσ2 : CMDiff ∞ (T% (fun y ↦ (σ y).2)) := fun y ↦ (hσ' y).2
    have hp1 : ContMDiffAt I (I.prod 𝓘(ℝ, Fpos)) ∞
        (fun y ↦ TotalSpace.mk' Fpos y (prodCovariantDerivative covPos covNeg σ y (X y)).1) x :=
      ((covPos.contMDiff_apply hX hσ1) x).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ congrArg (TotalSpace.mk' Fpos y)
          (by rw [prodCovariantDerivative_apply]))
    have hp2 : ContMDiffAt I (I.prod 𝓘(ℝ, Fneg)) ∞
        (fun y ↦ TotalSpace.mk' Fneg y (prodCovariantDerivative covPos covNeg σ y (X y)).2) x :=
      ((covNeg.contMDiff_apply hX hσ2) x).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ congrArg (TotalSpace.mk' Fneg y)
          (by rw [prodCovariantDerivative_apply]))
    refine (Bundle.contMDiffAt_totalSpace_prod_iff
      (f := fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y
        (prodCovariantDerivative covPos covNeg σ y (X y)))).2 ?_
    exact ⟨hp1, hp2⟩

theorem prodCovariantDerivative_curvatureTensor
    (covPos : CovariantDerivative I Fpos Spos)
    (covNeg : CovariantDerivative I Fneg Sneg)
    [ContMDiffCovariantDerivative covPos ∞]
    [ContMDiffCovariantDerivative covNeg ∞]
    (x : M) (u v : TangentSpace I x) (ψ : Spos x) (φ : Sneg x) :
    (prodCovariantDerivative covPos covNeg).curvatureTensor x u v (ψ, φ) =
      (covPos.curvatureTensor x u v ψ, covNeg.curvatureTensor x u v φ) := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨ψs, hψs, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I Fpos ∞ ψ
  obtain ⟨φs, hφs, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I Fneg ∞ φ
  let σ : Π y : M, (Spos ×ᵇ Sneg) y := fun y ↦ (ψs y, φs y)
  have hσ : CMDiff ∞ (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)) :=
    fun y ↦ (Bundle.contMDiffAt_totalSpace_prod_iff
      (f := fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) z (σ z))).2
      ⟨hψs y, hφs y⟩
  rw [(prodCovariantDerivative covPos covNeg).curvatureTensor_apply x hX hY hσ,
    covPos.curvatureTensor_apply x hX hY hψs,
    covNeg.curvatureTensor_apply x hX hY hφs,
    curvatureOperator_apply, curvatureOperator_apply, curvatureOperator_apply]
  have hXeq : (fun y ↦ prodCovariantDerivative covPos covNeg σ y (X y)) =
      fun y ↦ (covPos ψs y (X y), covNeg φs y (X y)) := by
    funext y; exact prodCovariantDerivative_apply covPos covNeg σ y (X y)
  have hYeq : (fun y ↦ prodCovariantDerivative covPos covNeg σ y (Y y)) =
      fun y ↦ (covPos ψs y (Y y), covNeg φs y (Y y)) := by
    funext y; exact prodCovariantDerivative_apply covPos covNeg σ y (Y y)
  simp only [hXeq, hYeq, σ]
  rw [prodCovariantDerivative_apply, prodCovariantDerivative_apply, prodCovariantDerivative_apply]
  exact Prod.ext rfl rfl

end DirectSumConnection

section DirectSumSpin

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {k : ℕ} {o : Manifold.Orientation I M (Fin (4 * (k + 1)))}
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos I]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg I]
  {Dpos :
    differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
  {Dneg :
    differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1}

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℂ Fpos] [ContMDiffVectorBundle ∞ Fpos Spos I]
  [FiniteDimensional ℂ Fneg] [ContMDiffVectorBundle ∞ Fneg Sneg I] in
theorem prodCovariantDerivative_complex_smul
    (covPos : CovariantDerivative I Fpos Spos)
    (covNeg : CovariantDerivative I Fneg Sneg)
    (hCpos : ∀ (c : ℂ) (ψ : Cₛ^∞⟮I; Fpos, Spos⟯) (x : M) (v : TangentSpace I x),
      covPos (fun y ↦ (c • ψ) y) x v = c • covPos (fun y ↦ ψ y) x v)
    (hCneg : ∀ (c : ℂ) (φ : Cₛ^∞⟮I; Fneg, Sneg⟯) (x : M) (v : TangentSpace I x),
      covNeg (fun y ↦ (c • φ) y) x v = c • covNeg (fun y ↦ φ y) x v)
    (c : ℂ) (σ : Π y : M, (Spos ×ᵇ Sneg) y)
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)))
    (x : M) (v : TangentSpace I x) :
    prodCovariantDerivative covPos covNeg (fun y ↦ c • σ y) x v =
      c • prodCovariantDerivative covPos covNeg σ x v := by
  have hσp := fun y ↦ (Bundle.contMDiffAt_totalSpace_prod_iff
    (f := fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) z (σ z))).1 (hσ y)
  let ψs : Cₛ^∞⟮I; Fpos, Spos⟯ := ⟨fun y ↦ (σ y).1, fun y ↦ (hσp y).1⟩
  let φs : Cₛ^∞⟮I; Fneg, Sneg⟯ := ⟨fun y ↦ (σ y).2, fun y ↦ (hσp y).2⟩
  refine Prod.ext ?_ ?_
  · have h1 := hCpos c ψs x v
    change covPos (fun y ↦ c • (σ y).1) x v = c • covPos (fun y ↦ (σ y).1) x v at h1
    simpa only [prodCovariantDerivative_apply, Prod.smul_fst] using h1
  · have h2 := hCneg c φs x v
    change covNeg (fun y ↦ c • (σ y).2) x v = c • covNeg (fun y ↦ (σ y).2) x v at h2
    simpa only [prodCovariantDerivative_apply, Prod.smul_snd] using h2

theorem prodCovariantDerivative_comm_chirality
    (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (covPos : CovariantDerivative I Fpos Spos)
    (covNeg : CovariantDerivative I Fneg Sneg)
    (σ : Π y : M, (Spos ×ᵇ Sneg) y)
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y)))
    (x : M) (v : TangentSpace I x) :
    prodCovariantDerivative covPos covNeg (fun y ↦ spinChirality hD y (σ y)) x v =
      spinChirality hD x (prodCovariantDerivative covPos covNeg σ x v) := by
  have hσp := fun y ↦ (Bundle.contMDiffAt_totalSpace_prod_iff
    (f := fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) z (σ z))).1 (hσ y)
  have hneg : covNeg (fun y ↦ -(σ y).2) x v = -covNeg (fun y ↦ (σ y).2) x v := by
    have hsm := covNeg.isCovariantDerivativeOnUniv.leibniz
      (((hσp x).2).mdifferentiableAt (by simp)) (mdifferentiableAt_const (c := (-1 : ℝ)))
      (mem_univ x)
    have hpt := congrFun (congrArg DFunLike.coe hsm) v
    have hfun_neg : ((fun _ : M ↦ (-1 : ℝ)) • fun y ↦ (σ y).2) = fun y ↦ -(σ y).2 :=
      funext fun y ↦ neg_one_smul ℝ ((σ y).2)
    rw [hfun_neg] at hpt
    simpa only [Pi.smul_apply, neg_one_smul, add_apply, mvfderiv_const,
      ContinuousLinearMap.smulRight_apply, neg_apply,
      zero_apply, zero_smul, add_zero] using hpt
  have hfun1 : (fun y ↦ (spinChirality hD y (σ y)).1) = fun y ↦ (σ y).1 :=
    funext fun y ↦ by rcases σ y with ⟨ψ, φ⟩; rw [spinChirality_apply]
  have hfun2 : (fun y ↦ (spinChirality hD y (σ y)).2) = fun y ↦ -(σ y).2 :=
    funext fun y ↦ by rcases σ y with ⟨ψ, φ⟩; rw [spinChirality_apply]
  rw [prodCovariantDerivative_apply, prodCovariantDerivative_apply, spinChirality_apply,
    hfun1, hfun2]
  exact Prod.ext rfl hneg

theorem prodCovariantDerivative_curvatureTensor_spin
    (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (covPos : CovariantDerivative I Fpos Spos)
    (covNeg : CovariantDerivative I Fneg Sneg)
    [ContMDiffCovariantDerivative covPos ∞]
    [ContMDiffCovariantDerivative covNeg ∞]
    (hRpos : ∀ (x : M) (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x))
      (u v : TangentSpace I x),
      covPos.curvatureTensor x u v =
        (1 / 4 : ℝ) • ∑ a : Fin (4 * (k + 1)), ∑ b : Fin (4 * (k + 1)),
          ⟪(leviCivitaConnection I M).curvatureTensor x u v (e a), e b⟫_ℝ •
            (tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg x
                BoundarylessManifold.isInteriorPoint (e a)).comp
              (tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos x
                BoundarylessManifold.isInteriorPoint (e b)))
    (hRneg : ∀ (x : M) (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x))
      (u v : TangentSpace I x),
      covNeg.curvatureTensor x u v =
        (1 / 4 : ℝ) • ∑ a : Fin (4 * (k + 1)), ∑ b : Fin (4 * (k + 1)),
          ⟪(leviCivitaConnection I M).curvatureTensor x u v (e a), e b⟫_ℝ •
            (tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos x
                BoundarylessManifold.isInteriorPoint (e a)).comp
              (tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg x
                BoundarylessManifold.isInteriorPoint (e b)))
    (x : M) (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x))
    (u v : TangentSpace I x) (s : (Spos ×ᵇ Sneg) x) :
    (prodCovariantDerivative covPos covNeg).curvatureTensor x u v s =
      ((1 / 4 : ℝ) • ∑ a : Fin (4 * (k + 1)), ∑ b : Fin (4 * (k + 1)),
        ⟪(leviCivitaConnection I M).curvatureTensor x u v (e a), e b⟫_ℝ •
          (chiralClifford hD x (e a)).comp (chiralClifford hD x (e b))) s := by
  rcases s with ⟨ψ, φ⟩
  rw [prodCovariantDerivative_curvatureTensor, hRpos x e u v, hRneg x e u v]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, chiralClifford_apply, sigmaPosCLM_apply, sigmaNegCLM_apply]
  refine Prod.ext ?_ ?_ <;>
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sum, Prod.snd_sum]

end DirectSumSpin

end IndexTheory
