/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen
public import PaperLib.Analysis.Sobolev.ComplexWkp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space

import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainAtlas
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.SmoothMultiplication
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Higher-Order Boundary Traces and Green's Second Identity on Smooth Bounded Domains

Canonical Dirichlet traces `u|_{∂Ω}` and normal-derivative traces `∂_ν u|_{∂Ω}` for real and
complex higher-order Hilbert Sobolev spaces `W^{k,2}(Ω)` and `ComplexSobolev.WkpComplex`
on any smooth bounded domain `Ω ⊆ ℝ^d` (`d ≥ 2`), together with `L²`-product Cauchy--Schwarz
estimates and Green's second identity for the Laplacian `Δ` on `W^{2,2}(Ω; ℂ)` and the
biharmonic operator `Δ²` on `W^{4,2}(Ω; ℂ)`, proved strictly under standard Lean axioms.

## Main declarations

* `ComplexSobolev.boundaryTraceW1pL`, `ComplexSobolev.boundaryTraceW1pL_ae_eq_of_continuousOn`,
  `ComplexSobolev.boundaryTraceRealL`, `ComplexSobolev.boundaryTraceRealL_zero`,
  `ComplexSobolev.boundaryTraceRealL_ae_eq_of_continuousOn`,
  `ComplexSobolev.boundaryTraceRealL_comp_castLEL`, `ComplexSobolev.boundaryTraceComplexL`,
  `ComplexSobolev.re_boundaryTraceComplexL_ae`, `ComplexSobolev.im_boundaryTraceComplexL_ae`,
  `ComplexSobolev.boundaryTraceComplexL_ae_eq_of_continuousOn`,
  `ComplexSobolev.boundaryTraceComplexL_comp_castLEL`.
* `ComplexSobolev.normalExtensionRealWith`, `ComplexSobolev.normalExtensionRealL`,
  `ComplexSobolev.normalDerivTraceRealL`,
  `ComplexSobolev.normalDerivTraceRealL_ae_eq_of_contDiffOn`,
  `ComplexSobolev.normalDerivTraceRealL_comp_castLEL`, `ComplexSobolev.normalExtensionComplexL`,
  `ComplexSobolev.normalDerivTraceComplexL`,
  `ComplexSobolev.normalDerivTraceComplexL_eq_boundaryTraceComplexL_normalExtension`,
  `ComplexSobolev.normalDerivTraceComplexL_ae_eq_of_contDiffOn`,
  `ComplexSobolev.normalDerivTraceComplexL_comp_castLEL`.
* `ComplexSobolev.integrable_lp_mul`, `ComplexSobolev.norm_integral_lp_mul_le`,
  `ComplexSobolev.wkpDirectionalDerivL_castLEL`, `ComplexSobolev.wkpPartialDerivL_castLEL`,
  `ComplexSobolev.wkpLaplacianL_castLEL`, `ComplexSobolev.WkpComplex.laplacianL_castLEL`,
  `ComplexSobolev.WkpComplex.biharmonicL_eq`,
  `ComplexSobolev.greenSecondIdentity_wkpLaplacian`,
  `ComplexSobolev.greenSecondIdentity_wkpComplex_laplacian`,
  `ComplexSobolev.greenSecondIdentity_wkpComplex_biharmonic`.
* Non-vacuity witnesses on the unit ball `B(0, 1) ⊂ ℝ³`:
  `ComplexSobolev.exists_nonzero_normalDerivTrace_unitBall3`,
  `ComplexSobolev.greenSecondIdentity_unitBall3_normSq_witness`.
-/

public section

noncomputable section

namespace ComplexSobolev

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Laplacian NNReal Topology

/-! ### Section 1: Smooth-Domain Dirichlet Traces (`W^{k+1,2} → L²(∂Ω)`) -/

section BoundaryDirichletTrace

private abbrev splitDomain {d : ℕ} (hd : 2 ≤ d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
  ⟨TauCeti.PDE.euclidSplitEquiv hd '' (Ω : Set (EuclideanSpace ℝ (Fin d))),
    (TauCeti.PDE.euclidSplitEquiv hd).toHomeomorph.isOpenMap _ Ω.isOpen⟩

private theorem splitDomain_eq_preimage {d : ℕ} (hd : 2 ≤ d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    (splitDomain hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) =
      (TauCeti.PDE.euclidSplitEquiv hd).toAffineIsometryEquiv.symm ⁻¹'
        (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
  (TauCeti.PDE.euclidSplitEquiv hd).toEquiv.image_eq_preimage_symm _

private theorem isBounded_splitDomain {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    Bornology.IsBounded
      (splitDomain hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) :=
  (TauCeti.PDE.euclidSplitEquiv hd).isometry.lipschitzWith.isBounded_image hΩ.isBounded

private theorem measurePreserving_splitSurface {d : ℕ} (hd : 2 ≤ d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    MeasurePreserving (TauCeti.PDE.euclidSplitEquiv hd)
      (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
      ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict
        (frontier (splitDomain hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))))) := by
  have hmp_all : MeasurePreserving (TauCeti.PDE.euclidSplitEquiv hd)
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
      (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) := by
    refine ⟨(TauCeti.PDE.euclidSplitEquiv hd).continuous.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply (TauCeti.PDE.euclidSplitEquiv hd).continuous.measurable hs,
      finrank_euclideanSpace_fin]
    have hpre : TauCeti.PDE.euclidSplitEquiv hd ⁻¹' s =
        (TauCeti.PDE.euclidSplitEquiv hd).symm '' s := by
      ext x
      exact ⟨fun hx ↦ ⟨TauCeti.PDE.euclidSplitEquiv hd x, hx,
          (TauCeti.PDE.euclidSplitEquiv hd).symm_apply_apply x⟩,
        fun ⟨y, hy, hyx⟩ ↦ by
          rw [← hyx, mem_preimage, (TauCeti.PDE.euclidSplitEquiv hd).apply_symm_apply]; exact hy⟩
    rw [hpre]
    exact (TauCeti.PDE.euclidSplitEquiv hd).symm.isometry.euclideanHausdorffMeasure_image s
  have hfr : TauCeti.PDE.euclidSplitEquiv hd ⁻¹'
      frontier (splitDomain hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) =
      frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    change TauCeti.PDE.euclidSplitEquiv hd ⁻¹'
        frontier ((TauCeti.PDE.euclidSplitEquiv hd).toHomeomorph ''
          (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))
    rw [← (TauCeti.PDE.euclidSplitEquiv hd).toHomeomorph.image_frontier]
    exact (TauCeti.PDE.euclidSplitEquiv hd).injective.preimage_image _
  rw [TauCeti.PDE.surfaceMeasure_def, ← hfr]
  exact hmp_all.restrict_preimage isClosed_frontier.measurableSet

/-- Canonical Dirichlet boundary trace `W^{1,2}(Ω) →L[ℝ] L²(∂Ω, surfaceMeasure Ω)` on any
smooth bounded domain `Ω ⊆ ℝ^d` (`d ≥ 2`), pulled back from `TauCeti.W1p.frontierTrace`. -/
def boundaryTraceW1pL {d : ℕ} (hd : 2 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    TauCeti.W1p volume Ω 2 →L[ℝ]
      Lp ℝ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  let pullL := TauCeti.W1p.compAffineIsometryEquivL (p := 2)
    (TauCeti.PDE.euclidSplitEquiv hd).toAffineIsometryEquiv.symm (splitDomain_eq_preimage hd Ω)
  let tr' := TauCeti.W1p.frontierTrace (Ω := splitDomain hd Ω) (p := 2) (by norm_num)
    (TauCeti.PDE.isLipschitzDomainWith_euclidSplit hd hΩ) (isBounded_splitDomain hd hΩ)
  let backL := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ
    (TauCeti.PDE.euclidSplitEquiv hd) (measurePreserving_splitSurface hd Ω)).toContinuousLinearMap
  backL.comp (tr'.comp pullL)

/-- Agreement of `boundaryTraceW1pL` with any continuous boundary extension on `closure Ω`. -/
theorem boundaryTraceW1pL_ae_eq_of_continuousOn {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : TauCeti.W1p volume Ω 2} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hu : TauCeti.W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f) :
    boundaryTraceW1pL hd hΩ u =ᵐ[TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      f := by
  let e := (TauCeti.PDE.euclidSplitEquiv hd).toAffineIsometryEquiv
  let hmp := measurePreserving_splitSurface hd Ω
  let u' := TauCeti.W1p.compAffineIsometryEquivL e.symm (splitDomain_eq_preimage hd Ω) u
  have hsymm : ∀ x, e.symm (TauCeti.PDE.euclidSplitEquiv hd x) = x := fun x ↦ e.symm_apply_apply x
  have hcl : MapsTo e.symm
      (closure (splitDomain hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))))
      (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun y hy ↦ by
    change y ∈ closure ((TauCeti.PDE.euclidSplitEquiv hd).toHomeomorph '' (Ω : Set _)) at hy
    rw [← (TauCeti.PDE.euclidSplitEquiv hd).toHomeomorph.image_closure] at hy
    rcases hy with ⟨x, hx, rfl⟩
    change e.symm (TauCeti.PDE.euclidSplitEquiv hd x) ∈ _; rwa [hsymm x]
  have hmp_vol : MeasurePreserving e.symm
      (volume.restrict (splitDomain hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    have h1 := e.symm.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
    rwa [(splitDomain_eq_preimage hd Ω).symm] at h1
  have hu' : TauCeti.W1p.value u' =ᵐ[volume.restrict (splitDomain hd Ω : Set _)]
      fun y ↦ f (e.symm y) :=
    (TauCeti.W1p.value_compAffineIsometryEquivL_ae e.symm (splitDomain_eq_preimage hd Ω) u).trans
      (hmp_vol.quasiMeasurePreserving.ae hu)
  have htr' := TauCeti.W1p.frontierTrace_ae_eq_of_continuousOn (Ω := splitDomain hd Ω) (p := 2)
    (by norm_num) (TauCeti.PDE.isLipschitzDomainWith_euclidSplit hd hΩ)
    (isBounded_splitDomain hd hΩ) (hf.comp e.symm.continuous.continuousOn hcl) hu'
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (TauCeti.W1p.frontierTrace (Ω := splitDomain hd Ω) (p := 2) (by norm_num)
        (TauCeti.PDE.isLipschitzDomainWith_euclidSplit hd hΩ) (isBounded_splitDomain hd hΩ) u')
      hmp,
    hmp.quasiMeasurePreserving.ae htr'] with x hx1 hx2
  change (Lp.compMeasurePreserving (TauCeti.PDE.euclidSplitEquiv hd) hmp
    (TauCeti.W1p.frontierTrace (Ω := splitDomain hd Ω) (p := 2) (by norm_num)
      (TauCeti.PDE.isLipschitzDomainWith_euclidSplit hd hΩ) (isBounded_splitDomain hd hΩ) u'))
    x = f x
  rw [hx1, Function.comp_apply, hx2, Function.comp_apply, hsymm x]

/-- Real higher-order Dirichlet trace `W^{k+1,2}(Ω) →L[ℝ] L²(∂Ω, surfaceMeasure Ω)`. -/
def boundaryTraceRealL {d : ℕ} (hd : 2 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    TauCeti.Wkp volume Ω 2 (k + 1) →L[ℝ]
      Lp ℝ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (boundaryTraceW1pL hd hΩ).comp (TauCeti.Wkp.firstOrderL k)

theorem boundaryTraceRealL_def {d : ℕ} (hd : 2 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    boundaryTraceRealL hd hΩ k = (boundaryTraceW1pL hd hΩ).comp (TauCeti.Wkp.firstOrderL k) := by
  rfl

theorem boundaryTraceRealL_zero {d : ℕ} (hd : 2 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : TauCeti.Wkp volume Ω 2 1) :
    boundaryTraceRealL hd hΩ 0 u = boundaryTraceW1pL hd hΩ u := by
  rw [boundaryTraceRealL_def, ContinuousLinearMap.comp_apply, TauCeti.Wkp.firstOrderL_apply,
    TauCeti.Wkp.firstOrder_zero]

theorem boundaryTraceRealL_ae_eq_of_continuousOn {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    {u : TauCeti.Wkp volume Ω 2 (k + 1)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hu : TauCeti.Wkp.value (k + 1) u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f) :
    boundaryTraceRealL hd hΩ k u =ᵐ[TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      f := by
  rw [boundaryTraceRealL_def, ContinuousLinearMap.comp_apply, TauCeti.Wkp.firstOrderL_apply]
  refine boundaryTraceW1pL_ae_eq_of_continuousOn hd hΩ hf ?_
  rwa [TauCeti.Wkp.value_firstOrder]

@[simp] theorem boundaryTraceRealL_comp_castLEL {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {k m : ℕ} (hkm : k ≤ m) (u : TauCeti.Wkp volume Ω 2 (m + 1)) :
    boundaryTraceRealL hd hΩ k (wkpCastLEL (Nat.succ_le_succ hkm) u) =
      boundaryTraceRealL hd hΩ m u := by
  rw [boundaryTraceRealL_def, boundaryTraceRealL_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  congr 1
  apply TauCeti.W1p.ext_value
  rw [TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrderL_apply,
    TauCeti.Wkp.value_firstOrder, TauCeti.Wkp.value_firstOrder, value_wkpCastLEL]

private def liftBoundaryOpReal {d m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (T : TauCeti.Wkp volume Ω 2 m →L[ℝ] Lp ℝ 2 ν) :
    WkpComplex volume Ω 2 m →L[ℝ] Lp ℂ 2 ν :=
  ((Complex.ofRealCLM.compLpL 2 ν).comp (T.comp (WkpComplex.reL m))) +
    ((((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2 ν).comp
      (T.comp (WkpComplex.imL m)))

private lemma liftBoundaryOpReal_apply_ae {d m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (T : TauCeti.Wkp volume Ω 2 m →L[ℝ] Lp ℝ 2 ν) (u : WkpComplex volume Ω 2 m) :
    ∀ᵐ x ∂ν, liftBoundaryOpReal T u x = (T u.re x : ℂ) + Complex.I * (T u.im x : ℂ) := by
  have h1 : liftBoundaryOpReal T u = Complex.ofRealCLM.compLpL 2 ν (T u.re) +
      ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2 ν (T u.im) := by
    simp only [liftBoundaryOpReal, add_apply, ContinuousLinearMap.comp_apply,
      WkpComplex.reL_apply, WkpComplex.imL_apply]
  rw [h1]
  filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLpL 2 ν (T u.re))
      (((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2 ν (T u.im)),
    Complex.ofRealCLM.coeFn_compLpL (T u.re),
    ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).coeFn_compLpL (p := 2) (μ := ν) (T u.im)]
    with x hadd hre him
  rw [hadd, Pi.add_apply, hre, him]; simp [Complex.real_smul, mul_comm]

private def liftBoundaryOp {d m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (T : TauCeti.Wkp volume Ω 2 m →L[ℝ] Lp ℝ 2 ν) :
    WkpComplex volume Ω 2 m →L[ℂ] Lp ℂ 2 ν where
  toFun := liftBoundaryOpReal T
  map_add' := (liftBoundaryOpReal T).map_add
  map_smul' c u := by
    apply Lp.ext
    have hTre : T (c • u).re = c.re • T u.re - c.im • T u.im := by
      rw [WkpComplex.re_smul, map_sub, map_smul, map_smul]
    have hTim : T (c • u).im = c.im • T u.re + c.re • T u.im := by
      rw [WkpComplex.im_smul, map_add, map_smul, map_smul]
    have hre1 : (T (c • u).re : _ → ℝ) =ᵐ[ν] fun x ↦ c.re * T u.re x - c.im * T u.im x := by
      rw [hTre]
      filter_upwards [Lp.coeFn_sub (c.re • T u.re) (c.im • T u.im),
        Lp.coeFn_smul c.re (T u.re), Lp.coeFn_smul c.im (T u.im)] with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have him1 : (T (c • u).im : _ → ℝ) =ᵐ[ν] fun x ↦ c.im * T u.re x + c.re * T u.im x := by
      rw [hTim]
      filter_upwards [Lp.coeFn_add (c.im • T u.re) (c.re • T u.im),
        Lp.coeFn_smul c.im (T u.re), Lp.coeFn_smul c.re (T u.im)] with x hadd h1 h2
      rw [hadd, Pi.add_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    filter_upwards [liftBoundaryOpReal_apply_ae T (c • u),
      Lp.coeFn_smul c (liftBoundaryOpReal T u), liftBoundaryOpReal_apply_ae T u, hre1, him1]
      with x hcu hsm hu hr hi
    change liftBoundaryOpReal T (c • u) x = (c • liftBoundaryOpReal T u) x
    rw [hcu, hr, hi, hsm, Pi.smul_apply, smul_eq_mul, hu]
    apply Complex.ext
    · simp
    · simp; ring
  cont := (liftBoundaryOpReal T).continuous

private lemma liftBoundaryOp_apply_ae {d m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (T : TauCeti.Wkp volume Ω 2 m →L[ℝ] Lp ℝ 2 ν) (u : WkpComplex volume Ω 2 m) :
    ∀ᵐ x ∂ν, liftBoundaryOp T u x = (T u.re x : ℂ) + Complex.I * (T u.im x : ℂ) :=
  liftBoundaryOpReal_apply_ae T u

/-- Complex higher-order Dirichlet trace `W^{k+1,2}(Ω; ℂ) →L[ℂ] L²(∂Ω, surfaceMeasure Ω; ℂ)`. -/
def boundaryTraceComplexL {d : ℕ} (hd : 2 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    WkpComplex volume Ω 2 (k + 1) →L[ℂ]
      Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  liftBoundaryOp (boundaryTraceRealL hd hΩ k)

theorem re_boundaryTraceComplexL_ae {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    (u : WkpComplex volume Ω 2 (k + 1)) :
    ∀ᵐ x ∂TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (boundaryTraceComplexL hd hΩ k u x).re = boundaryTraceRealL hd hΩ k u.re x := by
  filter_upwards [liftBoundaryOp_apply_ae (boundaryTraceRealL hd hΩ k) u] with x hx
  rw [boundaryTraceComplexL, hx]; simp

theorem im_boundaryTraceComplexL_ae {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    (u : WkpComplex volume Ω 2 (k + 1)) :
    ∀ᵐ x ∂TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (boundaryTraceComplexL hd hΩ k u x).im = boundaryTraceRealL hd hΩ k u.im x := by
  filter_upwards [liftBoundaryOp_apply_ae (boundaryTraceRealL hd hΩ k) u] with x hx
  rw [boundaryTraceComplexL, hx]; simp

theorem boundaryTraceComplexL_ae_eq_of_continuousOn {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    {u : WkpComplex volume Ω 2 (k + 1)} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hu : (WkpComplex.value (k + 1) u : EuclideanSpace ℝ (Fin d) → ℂ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f) :
    (boundaryTraceComplexL hd hΩ k u : EuclideanSpace ℝ (Fin d) → ℂ)
      =ᵐ[TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] f := by
  have hre_val : (TauCeti.Wkp.value (k + 1) u.re : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ (f x).re := by
    filter_upwards [WkpComplex.re_value_apply_ae (k + 1) u, hu] with x h1 h2; rw [← h1, h2]
  have him_val : (TauCeti.Wkp.value (k + 1) u.im : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ (f x).im := by
    filter_upwards [WkpComplex.im_value_apply_ae (k + 1) u, hu] with x h1 h2; rw [← h1, h2]
  filter_upwards [liftBoundaryOp_apply_ae (boundaryTraceRealL hd hΩ k) u,
    boundaryTraceRealL_ae_eq_of_continuousOn hd hΩ k (Complex.continuous_re.comp_continuousOn hf)
      hre_val,
    boundaryTraceRealL_ae_eq_of_continuousOn hd hΩ k (Complex.continuous_im.comp_continuousOn hf)
      him_val] with x hx hre him
  rw [boundaryTraceComplexL, hx, hre, him]
  apply Complex.ext <;> simp

@[simp] theorem boundaryTraceComplexL_comp_castLEL {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {k m : ℕ} (hkm : k ≤ m) (u : WkpComplex volume Ω 2 (m + 1)) :
    boundaryTraceComplexL hd hΩ k (WkpComplex.castLEL (Nat.succ_le_succ hkm) u) =
      boundaryTraceComplexL hd hΩ m u := by
  apply Lp.ext
  filter_upwards [liftBoundaryOp_apply_ae (boundaryTraceRealL hd hΩ k)
      (WkpComplex.castLEL (Nat.succ_le_succ hkm) u),
    liftBoundaryOp_apply_ae (boundaryTraceRealL hd hΩ m) u] with x h1 h2
  rw [boundaryTraceComplexL, h1, boundaryTraceComplexL, h2, WkpComplex.re_castLEL,
    WkpComplex.im_castLEL, boundaryTraceRealL_comp_castLEL hd hΩ hkm,
    boundaryTraceRealL_comp_castLEL hd hΩ hkm]

end BoundaryDirichletTrace

private lemma restrictL_ofTestFunctionₗ_value_ae {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    (TauCeti.Wkp.value k (TauCeti.Wkp.restrictL (le_top : Ω ≤ ⊤) k
        (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) k φ)) :
      EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] (φ : _ → ℝ) := by
  filter_upwards [TauCeti.Wkp.value_restrictL_ae (le_top : Ω ≤ ⊤) k
      (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) k φ),
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤))
      (TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := ⊤) 2 φ)] with x hx1 hx2
  rw [hx1, TauCeti.Wkp.value_ofTestFunctionₗ, hx2]

/-! ### Section 2: Normal-Derivative Extensions and Boundary Traces (`W^{m+2,2} → L²(∂Ω)`) -/

section NormalDerivTrace

private noncomputable def canonicalDefiningFunction {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  (TauCeti.PDE.exists_globalSmoothDefiningFunction hd hΩ).choose

private lemma canonicalDefiningFunction_spec {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    let ρ := canonicalDefiningFunction hd hΩ
    ContDiff ℝ ∞ ρ ∧ (∀ x ∈ (Ω : Set _), 0 < ρ x) ∧ (∀ x ∈ frontier (Ω : Set _), ρ x = 0) ∧
      (∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0) ∧
      (∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1 ∧
        ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt (Ω : Set _) ν x ↔ ν = gradient ρ x) :=
  (TauCeti.PDE.exists_globalSmoothDefiningFunction hd hΩ).choose_spec

/-- Interior normal-derivative extension operator with respect to a smooth defining function
`ρ ∈ C^∞(ℝ^d; ℝ)`, sending `u ∈ W^{m+2,2}(Ω)` to `-∑_j (∂_j ρ) (∂_j u) ∈ W^{m+1,2}(Ω)`. -/
def normalExtensionRealWith {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (m : ℕ) :
    TauCeti.Wkp volume Ω 2 (m + 2) →L[ℝ] TauCeti.Wkp volume Ω 2 (m + 1) :=
  ∑ j : Fin d,
    (TauCeti.Wkp.contDiffOnSMulL uniqueDiffOn_univ hΩ.isCompact_closure (subset_univ _) (m + 1)
      ((PaperLib.Analysis.PDE.ContDiff.partialDeriv hρ (by simp) j).neg.contDiffOn)).comp
      (wkpPartialDerivL j (m + 1))

private lemma value_normalExtensionRealWith_ae_of_contDiffOn {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (m : ℕ)
    (u : TauCeti.Wkp volume Ω 2 (m + 2)) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ 1 f Ω)
    (hu : (TauCeti.Wkp.value (m + 2) u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f) :
    (TauCeti.Wkp.value (m + 1) (normalExtensionRealWith hΩ hρ m u) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ -⟪gradient f x, gradient ρ x⟫_ℝ := by
  have hsum : TauCeti.Wkp.value (m + 1) (normalExtensionRealWith hΩ hρ m u) =
      ∑ j : Fin d, TauCeti.Wkp.value (m + 1)
        (TauCeti.Wkp.contDiffOnSMulL uniqueDiffOn_univ hΩ.isCompact_closure (subset_univ _) (m + 1)
          ((PaperLib.Analysis.PDE.ContDiff.partialDeriv hρ (by simp) j).neg.contDiffOn)
          (wkpPartialDerivL j (m + 1) u)) := by
    rw [normalExtensionRealWith, sum_apply, ← TauCeti.Wkp.valueL_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, TauCeti.Wkp.valueL_apply]
  have hterm (j : Fin d) :
      (TauCeti.Wkp.value (m + 1)
        (TauCeti.Wkp.contDiffOnSMulL uniqueDiffOn_univ hΩ.isCompact_closure (subset_univ _) (m + 1)
          ((PaperLib.Analysis.PDE.ContDiff.partialDeriv hρ (by simp) j).neg.contDiffOn)
          (wkpPartialDerivL j (m + 1) u)) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ -PaperLib.Analysis.PDE.partialDeriv j ρ x *
        PaperLib.Analysis.PDE.partialDeriv j f x := by
    filter_upwards [TauCeti.Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hΩ.isCompact_closure
        (subset_univ _) (m + 1)
        ((PaperLib.Analysis.PDE.ContDiff.partialDeriv hρ (by simp) j).neg.contDiffOn)
        (wkpPartialDerivL j (m + 1) u),
      value_wkpPartialDerivL_ae_of_contDiffOn j (m + 1) u hf hu] with x h1 h2
    rw [h1, h2]
  rw [hsum]
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin d))
      (fun j : Fin d ↦ TauCeti.Wkp.value (m + 1)
        (TauCeti.Wkp.contDiffOnSMulL uniqueDiffOn_univ hΩ.isCompact_closure (subset_univ _) (m + 1)
          ((PaperLib.Analysis.PDE.ContDiff.partialDeriv hρ (by simp) j).neg.contDiffOn)
          (wkpPartialDerivL j (m + 1) u))),
    ae_all_iff.mpr hterm] with x h1 h2
  rw [h1, Finset.sum_congr rfl fun j _ ↦ h2 j, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [star_trivial, ← PaperLib.Analysis.PDE.spatialGrad_eq_gradient,
    PaperLib.Analysis.PDE.spatialGrad_apply, neg_mul, Finset.sum_neg_distrib]

/-- Canonical interior normal-derivative extension operator
`W^{m+2,2}(Ω) →L[ℝ] W^{m+1,2}(Ω)` agreeing with `-⟪∇u, ∇ρ⟫ = ⟪∇u, ν_ext⟫` on `C¹(Ω)`. -/
def normalExtensionRealL {d : ℕ} (hd : 2 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (m : ℕ) :
    TauCeti.Wkp volume Ω 2 (m + 2) →L[ℝ] TauCeti.Wkp volume Ω 2 (m + 1) :=
  normalExtensionRealWith hΩ (canonicalDefiningFunction_spec hd hΩ).1 m

private lemma normalExtensionRealL_eq {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (m : ℕ) :
    normalExtensionRealL hd hΩ m =
      normalExtensionRealWith hΩ (canonicalDefiningFunction_spec hd hΩ).1 m := by rfl

/-- Canonical real normal-derivative boundary trace `∂_ν : W^{m+2,2}(Ω) →L[ℝ] L²(∂Ω)`. -/
def normalDerivTraceRealL {d : ℕ} (hd : 2 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (m : ℕ) :
    TauCeti.Wkp volume Ω 2 (m + 2) →L[ℝ]
      Lp ℝ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (boundaryTraceRealL hd hΩ m).comp (normalExtensionRealL hd hΩ m)

theorem normalDerivTraceRealL_def {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (m : ℕ) :
    normalDerivTraceRealL hd hΩ m =
      (boundaryTraceRealL hd hΩ m).comp (normalExtensionRealL hd hΩ m) := by rfl

/-- Independence of `normalDerivTraceRealL` from the choice of smooth defining function `ρ`. -/
theorem normalDerivTraceRealL_eq_of_inwardNormal {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (m : ℕ)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hν : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))),
      TauCeti.PDE.HasInwardUnitNormalAt (Ω : Set (EuclideanSpace ℝ (Fin d))) (gradient ρ x) x)
    (u : TauCeti.Wkp volume Ω 2 (m + 2)) :
    normalDerivTraceRealL hd hΩ m u =
      boundaryTraceRealL hd hΩ m (normalExtensionRealWith hΩ hρ m u) := by
  have hdense := TauCeti.PDE.denseRange_restrictL_ofTestFunctionₗ_smoothDomain_wkp hd hΩ (m + 2)
  have hcl : IsClosed {w : TauCeti.Wkp volume Ω 2 (m + 2) |
      normalDerivTraceRealL hd hΩ m w =
        boundaryTraceRealL hd hΩ m (normalExtensionRealWith hΩ hρ m w)} :=
    isClosed_eq (normalDerivTraceRealL hd hΩ m).continuous
      ((boundaryTraceRealL hd hΩ m).comp (normalExtensionRealWith hΩ hρ m)).continuous
  have hsub := closure_minimal (Set.range_subset_iff.mpr fun φ ↦ by
    let uφ := TauCeti.Wkp.restrictL (le_top : Ω ≤ ⊤) (m + 2)
      (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (m + 2) φ)
    have huφ_ae := restrictL_ofTestFunctionₗ_value_ae Ω (m + 2) φ
    have hgradφ : Continuous
        (fun x ↦ -⟪gradient (φ : _ → ℝ) x, gradient (canonicalDefiningFunction hd hΩ) x⟫_ℝ) :=
      (((InnerProductSpace.toDual ℝ _).symm.continuous.comp
        ((φ.contDiff (n := (⊤ : ℕ∞))).continuous_fderiv (by simp))).inner
        ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
          ((canonicalDefiningFunction_spec hd hΩ).1.continuous_fderiv (by simp)))).neg
    have hgradρ : Continuous (fun x ↦ -⟪gradient (φ : _ → ℝ) x, gradient ρ x⟫_ℝ) :=
      (((InnerProductSpace.toDual ℝ _).symm.continuous.comp
        ((φ.contDiff (n := (⊤ : ℕ∞))).continuous_fderiv (by simp))).inner
        ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
          (hρ.continuous_fderiv (by simp)))).neg
    have h1 := boundaryTraceRealL_ae_eq_of_continuousOn hd hΩ m hgradφ.continuousOn
      (value_normalExtensionRealWith_ae_of_contDiffOn hΩ (canonicalDefiningFunction_spec hd hΩ).1 m
        uφ ((φ.contDiff (n := (⊤ : ℕ∞))).of_le (by simp)).contDiffOn huφ_ae)
    have h2 := boundaryTraceRealL_ae_eq_of_continuousOn hd hΩ m hgradρ.continuousOn
      (value_normalExtensionRealWith_ae_of_contDiffOn hΩ hρ m uφ
        ((φ.contDiff (n := (⊤ : ℕ∞))).of_le (by simp)).contDiffOn huφ_ae)
    apply Lp.ext
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier (Ω : Set (EuclideanSpace ℝ (Fin d))),
      h1, h2] with x hxfr hx1 hx2
    change normalDerivTraceRealL hd hΩ m uφ x =
      boundaryTraceRealL hd hΩ m (normalExtensionRealWith hΩ hρ m uφ) x
    have hnorm_eq : gradient ρ x = gradient (canonicalDefiningFunction hd hΩ) x :=
      ((canonicalDefiningFunction_spec hd hΩ).2.2.2.2 x hxfr).2 (gradient ρ x) |>.mp (hν x hxfr)
    rw [normalDerivTraceRealL_def, ContinuousLinearMap.comp_apply, normalExtensionRealL_eq,
      hx1, hx2, hnorm_eq]) hcl
  exact hsub (by rw [hdense.closure_range]; trivial)

/-- On `C²` representatives on an open neighborhood `U ⊇ closure Ω`, `normalDerivTraceRealL`
agrees `surfaceMeasure Ω`-a.e. with `⟪∇f, ν⟫` for any exterior normal field `ν`. -/
theorem normalDerivTraceRealL_ae_eq_of_contDiffOn {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (m : ℕ)
    {u : TauCeti.Wkp volume Ω 2 (m + 2)} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hΩU : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 2 f U)
    (hu : (TauCeti.Wkp.value (m + 2) u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f)
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))),
      TauCeti.PDE.HasInwardUnitNormalAt (Ω : Set (EuclideanSpace ℝ (Fin d))) (-ν x) x) :
    (normalDerivTraceRealL hd hΩ m u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ⟪gradient f x, ν x⟫_ℝ := by
  have hf1 : ContDiffOn ℝ 1 f Ω :=
    (hf.mono (subset_closure.trans hΩU)).of_le (by norm_num)
  have hgrad_cont : ContinuousOn
      (fun x ↦ -⟪gradient f x, gradient (canonicalDefiningFunction hd hΩ) x⟫_ℝ)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (((InnerProductSpace.toDual ℝ _).symm.continuous.continuousOn.comp
        ((hf.continuousOn_fderiv_of_isOpen hU (by norm_num)).mono hΩU) (mapsTo_univ _ _)).inner
      (((InnerProductSpace.toDual ℝ _).symm.continuous.comp
        ((canonicalDefiningFunction_spec hd hΩ).1.continuous_fderiv (by simp))).continuousOn)).neg
  have htr := boundaryTraceRealL_ae_eq_of_continuousOn hd hΩ m hgrad_cont
    (value_normalExtensionRealWith_ae_of_contDiffOn hΩ (canonicalDefiningFunction_spec hd hΩ).1 m u
      hf1 hu)
  filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier (Ω : Set (EuclideanSpace ℝ (Fin d))),
    htr] with x hxfr hx
  have hnegν : -ν x = gradient (canonicalDefiningFunction hd hΩ) x :=
    ((canonicalDefiningFunction_spec hd hΩ).2.2.2.2 x hxfr).2 (-ν x) |>.mp (hν x hxfr)
  rw [normalDerivTraceRealL_def, ContinuousLinearMap.comp_apply, normalExtensionRealL_eq,
    hx, ← hnegν, inner_neg_right, neg_neg]

theorem normalDerivTraceRealL_comp_castLEL {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {k m : ℕ} (hkm : k ≤ m) (u : TauCeti.Wkp volume Ω 2 (m + 2)) :
    normalDerivTraceRealL hd hΩ k (wkpCastLEL (Nat.add_le_add_right hkm 2) u) =
      normalDerivTraceRealL hd hΩ m u := by
  have hdense := TauCeti.PDE.denseRange_restrictL_ofTestFunctionₗ_smoothDomain_wkp hd hΩ (m + 2)
  have hcl : IsClosed {w : TauCeti.Wkp volume Ω 2 (m + 2) |
      normalDerivTraceRealL hd hΩ k (wkpCastLEL (Nat.add_le_add_right hkm 2) w) =
        normalDerivTraceRealL hd hΩ m w} :=
    isClosed_eq
      ((normalDerivTraceRealL hd hΩ k).comp (wkpCastLEL (Nat.add_le_add_right hkm 2))).continuous
      (normalDerivTraceRealL hd hΩ m).continuous
  have hsub := closure_minimal (Set.range_subset_iff.mpr fun φ ↦ by
    let uφ := TauCeti.Wkp.restrictL (le_top : Ω ≤ ⊤) (m + 2)
      (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (m + 2) φ)
    have huφ_ae := restrictL_ofTestFunctionₗ_value_ae Ω (m + 2) φ
    have huφ_k : (TauCeti.Wkp.value (k + 2)
        (wkpCastLEL (Nat.add_le_add_right hkm 2) uφ) : _ → ℝ)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] (φ : _ → ℝ) := by
      rwa [value_wkpCastLEL]
    let ν := fun x ↦ -gradient (canonicalDefiningFunction hd hΩ) x
    have hν : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.PDE.HasInwardUnitNormalAt (Ω : Set (EuclideanSpace ℝ (Fin d))) (-ν x) x :=
      fun x hx ↦ ((canonicalDefiningFunction_spec hd hΩ).2.2.2.2 x hx).2 _ |>.mpr (neg_neg _)
    have h1 := normalDerivTraceRealL_ae_eq_of_contDiffOn hd hΩ k isOpen_univ (subset_univ _)
      ((φ.contDiff (n := (⊤ : ℕ∞))).of_le (by simp)).contDiffOn huφ_k hν
    have h2 := normalDerivTraceRealL_ae_eq_of_contDiffOn hd hΩ m isOpen_univ (subset_univ _)
      ((φ.contDiff (n := (⊤ : ℕ∞))).of_le (by simp)).contDiffOn huφ_ae hν
    exact Lp.ext (h1.trans h2.symm)) hcl
  exact hsub (by rw [hdense.closure_range]; trivial)

private def liftWkpOp {d k₁ k₂ : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : TauCeti.Wkp volume Ω 2 k₁ →L[ℝ] TauCeti.Wkp volume Ω 2 k₂) :
    WkpComplex volume Ω 2 k₁ →L[ℂ] WkpComplex volume Ω 2 k₂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WkpComplex.ofPair (T u.re) (T u.im)
      map_add' := fun u v ↦ WkpComplex.ext_re_im (by simp [map_add]) (by simp [map_add])
      map_smul' := fun c u ↦ WkpComplex.ext_re_im
        (by simp [WkpComplex.re_smul, map_sub, map_smul])
        (by simp [WkpComplex.im_smul, map_add, map_smul]) }
    (2 * ‖T‖) fun u ↦ by
      calc ‖WkpComplex.ofPair (T u.re) (T u.im)‖
          ≤ ‖(WkpComplex.ofPair (T u.re) (T u.im)).re‖ +
              ‖(WkpComplex.ofPair (T u.re) (T u.im)).im‖ :=
            WkpComplex.norm_le_norm_re_add_norm_im _
        _ = ‖T u.re‖ + ‖T u.im‖ := by
            rw [WkpComplex.re_ofPair, WkpComplex.im_ofPair]
        _ ≤ ‖T‖ * ‖u.re‖ + ‖T‖ * ‖u.im‖ :=
            add_le_add (T.le_opNorm _) (T.le_opNorm _)
        _ ≤ ‖T‖ * ‖u‖ + ‖T‖ * ‖u‖ :=
            add_le_add
              (mul_le_mul_of_nonneg_left (WkpComplex.norm_re_le u) (norm_nonneg T))
              (mul_le_mul_of_nonneg_left (WkpComplex.norm_im_le u) (norm_nonneg T))
        _ = 2 * ‖T‖ * ‖u‖ := by ring

/-- Complex normal-derivative extension operator
`W^{m+2,2}(Ω; ℂ) →L[ℂ] W^{m+1,2}(Ω; ℂ)`. -/
def normalExtensionComplexL {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (m : ℕ) :
    WkpComplex volume Ω 2 (m + 2) →L[ℂ] WkpComplex volume Ω 2 (m + 1) :=
  liftWkpOp (normalExtensionRealL hd hΩ m)

/-- Complex normal-derivative boundary trace `∂_ν : W^{m+2,2}(Ω; ℂ) →L[ℂ] L²(∂Ω; ℂ)`. -/
def normalDerivTraceComplexL {d : ℕ} (hd : 2 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (m : ℕ) :
    WkpComplex volume Ω 2 (m + 2) →L[ℂ]
      Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  liftBoundaryOp (normalDerivTraceRealL hd hΩ m)

theorem normalDerivTraceComplexL_eq_boundaryTraceComplexL_normalExtension {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (m : ℕ)
    (u : WkpComplex volume Ω 2 (m + 2)) :
    normalDerivTraceComplexL hd hΩ m u =
      boundaryTraceComplexL hd hΩ m (normalExtensionComplexL hd hΩ m u) := by
  have hre : (normalExtensionComplexL hd hΩ m u).re = normalExtensionRealL hd hΩ m u.re :=
    WkpComplex.re_ofPair _ _
  have him : (normalExtensionComplexL hd hΩ m u).im = normalExtensionRealL hd hΩ m u.im :=
    WkpComplex.im_ofPair _ _
  apply Lp.ext
  filter_upwards [liftBoundaryOp_apply_ae (normalDerivTraceRealL hd hΩ m) u,
    liftBoundaryOp_apply_ae (boundaryTraceRealL hd hΩ m) (normalExtensionComplexL hd hΩ m u)]
    with x h1 h2
  rw [normalDerivTraceComplexL, h1, boundaryTraceComplexL, h2, hre, him,
    normalDerivTraceRealL_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]

theorem re_normalDerivTraceComplexL_ae {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (m : ℕ)
    (u : WkpComplex volume Ω 2 (m + 2)) :
    ∀ᵐ x ∂TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (normalDerivTraceComplexL hd hΩ m u x).re = normalDerivTraceRealL hd hΩ m u.re x := by
  filter_upwards [liftBoundaryOp_apply_ae (normalDerivTraceRealL hd hΩ m) u] with x hx
  rw [normalDerivTraceComplexL, hx]; simp

theorem im_normalDerivTraceComplexL_ae {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (m : ℕ)
    (u : WkpComplex volume Ω 2 (m + 2)) :
    ∀ᵐ x ∂TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (normalDerivTraceComplexL hd hΩ m u x).im = normalDerivTraceRealL hd hΩ m u.im x := by
  filter_upwards [liftBoundaryOp_apply_ae (normalDerivTraceRealL hd hΩ m) u] with x hx
  rw [normalDerivTraceComplexL, hx]; simp

theorem normalDerivTraceComplexL_ae_eq_of_contDiffOn {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (m : ℕ)
    {u : WkpComplex volume Ω 2 (m + 2)} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hΩU : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ U)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiffOn ℝ 2 f U)
    (hu : (WkpComplex.value (m + 2) u : EuclideanSpace ℝ (Fin d) → ℂ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f)
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))),
      TauCeti.PDE.HasInwardUnitNormalAt (Ω : Set (EuclideanSpace ℝ (Fin d))) (-ν x) x) :
    (normalDerivTraceComplexL hd hΩ m u : EuclideanSpace ℝ (Fin d) → ℂ)
      =ᵐ[TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ fderiv ℝ f x (ν x) := by
  have huRe : (TauCeti.Wkp.value (m + 2) u.re : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ (f x).re := by
    filter_upwards [WkpComplex.re_value_apply_ae (m + 2) u, hu] with x h1 h2; rw [← h1, h2]
  have huIm : (TauCeti.Wkp.value (m + 2) u.im : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ (f x).im := by
    filter_upwards [WkpComplex.im_value_apply_ae (m + 2) u, hu] with x h1 h2; rw [← h1, h2]
  have htrRe := normalDerivTraceRealL_ae_eq_of_contDiffOn hd hΩ m hU hΩU
    (Complex.reCLM.contDiff.comp_contDiffOn hf) huRe hν
  have htrIm := normalDerivTraceRealL_ae_eq_of_contDiffOn hd hΩ m hU hΩU
    (Complex.imCLM.contDiff.comp_contDiffOn hf) huIm hν
  filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier (Ω : Set (EuclideanSpace ℝ (Fin d))),
    liftBoundaryOp_apply_ae (normalDerivTraceRealL hd hΩ m) u, htrRe, htrIm]
    with x hxfr hx hre him
  have hxU : x ∈ U := hΩU (frontier_subset_closure hxfr)
  have hd_at : DifferentiableAt ℝ f x :=
    (hf.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
  have hgradRe : ⟪gradient (Complex.reCLM ∘ f) x, ν x⟫_ℝ = (fderiv ℝ f x (ν x)).re := by
    rw [← InnerProductSpace.toDual_apply_apply,
      ← (hasGradientAt_iff_hasFDerivAt.mp
        (Complex.reCLM.differentiableAt.comp x hd_at).hasGradientAt).fderiv,
      (Complex.reCLM.hasFDerivAt.comp x hd_at.hasFDerivAt).fderiv]; rfl
  have hgradIm : ⟪gradient (Complex.imCLM ∘ f) x, ν x⟫_ℝ = (fderiv ℝ f x (ν x)).im := by
    rw [← InnerProductSpace.toDual_apply_apply,
      ← (hasGradientAt_iff_hasFDerivAt.mp
        (Complex.imCLM.differentiableAt.comp x hd_at).hasGradientAt).fderiv,
      (Complex.imCLM.hasFDerivAt.comp x hd_at.hasFDerivAt).fderiv]; rfl
  rw [normalDerivTraceComplexL, hx, hre, him, hgradRe, hgradIm]
  apply Complex.ext <;> simp

@[simp] theorem normalDerivTraceComplexL_comp_castLEL {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {k m : ℕ} (hkm : k ≤ m) (u : WkpComplex volume Ω 2 (m + 2)) :
    normalDerivTraceComplexL hd hΩ k (WkpComplex.castLEL (Nat.add_le_add_right hkm 2) u) =
      normalDerivTraceComplexL hd hΩ m u := by
  apply Lp.ext
  filter_upwards [liftBoundaryOp_apply_ae (normalDerivTraceRealL hd hΩ k)
      (WkpComplex.castLEL (Nat.add_le_add_right hkm 2) u),
    liftBoundaryOp_apply_ae (normalDerivTraceRealL hd hΩ m) u] with x h1 h2
  rw [normalDerivTraceComplexL, h1, normalDerivTraceComplexL, h2, WkpComplex.re_castLEL,
    WkpComplex.im_castLEL, normalDerivTraceRealL_comp_castLEL hd hΩ hkm,
    normalDerivTraceRealL_comp_castLEL hd hΩ hkm]

end NormalDerivTrace

/-! ### Section 3: `L²`-Product Bilinearity and Green's Second Identity for `Δ` and `Δ²` -/

section GreenSecondIdentities

private def lpConjL {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] (ν : Measure α) :
    Lp 𝕜 2 ν →L[ℝ] Lp 𝕜 2 ν :=
  (RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜).toContinuousLinearMap.compLpL 2 ν

private lemma lpConjL_ae {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] (ν : Measure α)
    (f : Lp 𝕜 2 ν) : ∀ᵐ x ∂ν, lpConjL ν f x = starRingEnd 𝕜 (f x) :=
  (RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜).toContinuousLinearMap.coeFn_compLpL f

private lemma norm_lpConjL_le {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] (ν : Measure α)
    (f : Lp 𝕜 2 ν) : ‖lpConjL ν f‖ ≤ ‖f‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [lpConjL_ae ν f] with x hx
  rw [hx, RCLike.norm_conj]

/-- Pointwise multiplication of two `L²(ν)` functions is `ν`-integrable (`𝕜 = ℝ` or `ℂ`). -/
theorem integrable_lp_mul {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] {ν : Measure α}
    (f g : Lp 𝕜 2 ν) : Integrable (fun x ↦ f x * g x) ν := by
  refine (MeasureTheory.L2.integrable_inner (lpConjL ν f) g).congr ?_
  filter_upwards [lpConjL_ae ν f] with x hx
  simp only [RCLike.inner_apply, hx, starRingEnd_self_apply, mul_comm]

private lemma integral_lp_mul_eq_inner {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α]
    {ν : Measure α} (f g : Lp 𝕜 2 ν) :
    ∫ x, f x * g x ∂ν = ⟪lpConjL ν f, g⟫_𝕜 := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [lpConjL_ae ν f] with x hx
  simp only [RCLike.inner_apply, hx, starRingEnd_self_apply, mul_comm]

/-- Cauchy--Schwarz inequality `‖∫ f * g ∂ν‖ ≤ ‖f‖_{L²} * ‖g‖_{L²}` for `f, g ∈ L²(ν)`. -/
theorem norm_integral_lp_mul_le {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] {ν : Measure α}
    (f g : Lp 𝕜 2 ν) : ‖∫ x, f x * g x ∂ν‖ ≤ ‖f‖ * ‖g‖ := by
  rw [integral_lp_mul_eq_inner]
  exact (norm_inner_le_norm (lpConjL ν f) g).trans
    (mul_le_mul_of_nonneg_right (norm_lpConjL_le ν f) (norm_nonneg g))

private def lpPairIntegral {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] (ν : Measure α) :
    Lp 𝕜 2 ν → Lp 𝕜 2 ν → 𝕜 :=
  fun f g ↦ ⟪lpConjL ν f, g⟫_𝕜

private lemma continuous_lpPairIntegral_right {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α]
    (ν : Measure α) (f : Lp 𝕜 2 ν) : Continuous (fun g ↦ lpPairIntegral ν f g) :=
  Continuous.inner continuous_const continuous_id

private lemma continuous_lpPairIntegral_left {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α]
    (ν : Measure α) (g : Lp 𝕜 2 ν) : Continuous (fun f ↦ lpPairIntegral ν f g) :=
  Continuous.inner (lpConjL ν).continuous continuous_const

private lemma lpPairIntegral_eq {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] {ν : Measure α}
    (f g : Lp 𝕜 2 ν) : lpPairIntegral ν f g = ∫ x, f x * g x ∂ν :=
  (integral_lp_mul_eq_inner f g).symm

section CastLECompat

variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Weak directional differentiation commutes with `wkpCastLEL`. -/
theorem wkpDirectionalDerivL_castLEL (v : EuclideanSpace ℝ (Fin d)) {k m : ℕ} (hkm : k ≤ m)
    (u : TauCeti.Wkp μ Ω p (m + 1)) :
    wkpDirectionalDerivL (μ := μ) (Ω := Ω) (p := p) v k
        (wkpCastLEL (Nat.succ_le_succ hkm) u) =
      wkpCastLEL hkm (wkpDirectionalDerivL v m u) := by
  symm
  rw [eq_wkpDirectionalDerivL_iff, value_wkpCastLEL, value_wkpCastLEL]
  exact hasWeakLineDerivOn_wkpDirectionalDerivL v m u

/-- Weak coordinate partial differentiation commutes with `wkpCastLEL`. -/
theorem wkpPartialDerivL_castLEL (j : Fin d) {k m : ℕ} (hkm : k ≤ m)
    (u : TauCeti.Wkp μ Ω p (m + 1)) :
    wkpPartialDerivL (μ := μ) (Ω := Ω) (p := p) j k (wkpCastLEL (Nat.succ_le_succ hkm) u) =
      wkpCastLEL hkm (wkpPartialDerivL j m u) := by
  rw [wkpPartialDerivL_def, wkpPartialDerivL_def]
  exact wkpDirectionalDerivL_castLEL (EuclideanSpace.single j (1 : ℝ)) hkm u

/-- Weak Laplacian commutes with order-lowering `wkpCastLEL`. -/
theorem wkpLaplacianL_castLEL {k m : ℕ} (hkm : k ≤ m) (u : TauCeti.Wkp μ Ω p (m + 2)) :
    wkpLaplacianL (μ := μ) (Ω := Ω) (p := p) k (wkpCastLEL (Nat.add_le_add_right hkm 2) u) =
      wkpCastLEL hkm (wkpLaplacianL m u) := by
  simp only [wkpLaplacianL_def, sum_apply, ContinuousLinearMap.comp_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [wkpPartialDerivL_castLEL j (Nat.succ_le_succ hkm), wkpPartialDerivL_castLEL j hkm]

/-- Complex weak Laplacian commutes with order-lowering `WkpComplex.castLEL`. -/
theorem WkpComplex.laplacianL_castLEL {k m : ℕ} (hkm : k ≤ m)
    (u : WkpComplex μ Ω p (m + 2)) :
    WkpComplex.laplacianL k (WkpComplex.castLEL (Nat.add_le_add_right hkm 2) u) =
      WkpComplex.castLEL hkm (WkpComplex.laplacianL m u) := by
  refine WkpComplex.ext_re_im ?_ ?_
  · simp [wkpLaplacianL_castLEL hkm u.re]
  · simp [wkpLaplacianL_castLEL hkm u.im]

/-- Complex weak biharmonic operator equals iterated complex weak Laplacian. -/
theorem WkpComplex.biharmonicL_eq {k : ℕ} (u : WkpComplex μ Ω p (k + 4)) :
    WkpComplex.biharmonicL k u = WkpComplex.laplacianL k (WkpComplex.laplacianL (k + 2) u) := by
  refine WkpComplex.ext_re_im ?_ ?_
  · rw [WkpComplex.re_biharmonicL, WkpComplex.re_laplacianL, WkpComplex.re_laplacianL,
      wkpBiharmonicL_def, ContinuousLinearMap.comp_apply]
  · rw [WkpComplex.im_biharmonicL, WkpComplex.im_laplacianL, WkpComplex.im_laplacianL,
      wkpBiharmonicL_def, ContinuousLinearMap.comp_apply]

end CastLECompat

private theorem greenSecondIdentity_wkpLaplacian_test {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (φ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    let uφ := TauCeti.Wkp.restrictL (le_top : Ω ≤ ⊤) 2
      (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)
    let uψ := TauCeti.Wkp.restrictL (le_top : Ω ≤ ⊤) 2
      (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 ψ)
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.Wkp.value 0 (wkpLaplacianL 0 uφ) x * TauCeti.Wkp.value 2 uψ x -
        TauCeti.Wkp.value 2 uφ x * TauCeti.Wkp.value 0 (wkpLaplacianL 0 uψ) x =
      ∫ x, normalDerivTraceRealL hd hΩ 0 uφ x * boundaryTraceRealL hd hΩ 1 uψ x -
        boundaryTraceRealL hd hΩ 1 uφ x * normalDerivTraceRealL hd hΩ 0 uψ x
        ∂TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  intro uφ uψ
  let ρ := canonicalDefiningFunction hd hΩ
  have hρ := canonicalDefiningFunction_spec hd hΩ
  have h1 := TauCeti.PDE.greenFirstIdentity hd hΩ hρ.1 hρ.2.1 hρ.2.2.1
    (fun x hx ↦ (hρ.2.2.2.2 x hx).1)
    ((φ.contDiff (n := (⊤ : ℕ∞))).of_le (by simp))
    ((ψ.contDiff (n := (⊤ : ℕ∞))).of_le (by simp))
  have h2 := TauCeti.PDE.greenFirstIdentity hd hΩ hρ.1 hρ.2.1 hρ.2.2.1
    (fun x hx ↦ (hρ.2.2.2.2 x hx).1)
    ((ψ.contDiff (n := (⊤ : ℕ∞))).of_le (by simp))
    ((φ.contDiff (n := (⊤ : ℕ∞))).of_le (by simp))
  have hφ_ae := restrictL_ofTestFunctionₗ_value_ae Ω 2 φ
  have hψ_ae := restrictL_ofTestFunctionₗ_value_ae Ω 2 ψ
  have hφ_lap := value_wkpLaplacianL_ae_of_contDiffOn 0 uφ
    (((φ.contDiff (n := (⊤ : ℕ∞))).of_le (by simp)).contDiffOn) hφ_ae
  have hψ_lap := value_wkpLaplacianL_ae_of_contDiffOn 0 uψ
    (((ψ.contDiff (n := (⊤ : ℕ∞))).of_le (by simp)).contDiffOn) hψ_ae
  have hφ_bd := boundaryTraceRealL_ae_eq_of_continuousOn hd hΩ 1
    (φ.contDiff (n := (⊤ : ℕ∞))).continuous.continuousOn hφ_ae
  have hψ_bd := boundaryTraceRealL_ae_eq_of_continuousOn hd hΩ 1
    (ψ.contDiff (n := (⊤ : ℕ∞))).continuous.continuousOn hψ_ae
  let ν := fun x ↦ -gradient ρ x
  have hν : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))),
      TauCeti.PDE.HasInwardUnitNormalAt (Ω : Set (EuclideanSpace ℝ (Fin d))) (-ν x) x :=
    fun x hx ↦ (hρ.2.2.2.2 x hx).2 _ |>.mpr (neg_neg _)
  have hφ_nd := normalDerivTraceRealL_ae_eq_of_contDiffOn hd hΩ 0 isOpen_univ (subset_univ _)
    ((φ.contDiff (n := (⊤ : ℕ∞))).of_le (by simp)).contDiffOn hφ_ae hν
  have hψ_nd := normalDerivTraceRealL_ae_eq_of_contDiffOn hd hΩ 0 isOpen_univ (subset_univ _)
    ((ψ.contDiff (n := (⊤ : ℕ∞))).of_le (by simp)).contDiffOn hψ_ae hν
  have hL1 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      TauCeti.Wkp.value 0 (wkpLaplacianL 0 uφ) x * TauCeti.Wkp.value 2 uψ x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), Δ (φ : _ → ℝ) x * ψ x := by
    refine integral_congr_ae ?_
    filter_upwards [hφ_lap, hψ_ae] with x hx1 hx2
    rw [hx1, hx2]
  have hL2 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      TauCeti.Wkp.value 2 uφ x * TauCeti.Wkp.value 0 (wkpLaplacianL 0 uψ) x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), Δ (ψ : _ → ℝ) x * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [hψ_lap, hφ_ae] with x hx1 hx2
    rw [hx1, hx2, mul_comm]
  have hR1 : (∫ x, normalDerivTraceRealL hd hΩ 0 uφ x * boundaryTraceRealL hd hΩ 1 uψ x
      ∂TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      -(∫ x, ψ x * ⟪gradient (φ : _ → ℝ) x, gradient ρ x⟫_ℝ
        ∂TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hφ_nd, hψ_bd] with x hx1 hx2
    rw [hx1, hx2]
    simp only [ν, inner_neg_right, mul_neg, mul_comm]
  have hR2 : (∫ x, boundaryTraceRealL hd hΩ 1 uφ x * normalDerivTraceRealL hd hΩ 0 uψ x
      ∂TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      -(∫ x, φ x * ⟪gradient (ψ : _ → ℝ) x, gradient ρ x⟫_ℝ
        ∂TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hφ_bd, hψ_nd] with x hx1 hx2
    rw [hx1, hx2]
    simp only [ν, inner_neg_right, mul_neg]
  have hgrad_symm : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪gradient (φ : _ → ℝ) x, gradient (ψ : _ → ℝ) x⟫_ℝ) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪gradient (ψ : _ → ℝ) x, gradient (φ : _ → ℝ) x⟫_ℝ :=
    integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm _ _)
  rw [integral_sub (integrable_lp_mul (TauCeti.Wkp.value 0 (wkpLaplacianL 0 uφ))
        (TauCeti.Wkp.value 2 uψ))
      (integrable_lp_mul (TauCeti.Wkp.value 2 uφ) (TauCeti.Wkp.value 0 (wkpLaplacianL 0 uψ))),
    integral_sub (integrable_lp_mul (normalDerivTraceRealL hd hΩ 0 uφ)
        (boundaryTraceRealL hd hΩ 1 uψ))
      (integrable_lp_mul (boundaryTraceRealL hd hΩ 1 uφ) (normalDerivTraceRealL hd hΩ 0 uψ)),
    hL1, hL2, hR1, hR2, h1, h2, hgrad_symm]
  ring

/-- **Green's Second Identity** for the weak Laplacian on `W^{2,2}(Ω)` over a smooth bounded
domain `Ω ⊆ ℝ^d` (`d ≥ 2`), proved under standard Lean axioms by test-function density. -/
theorem greenSecondIdentity_wkpLaplacian {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u v : TauCeti.Wkp volume Ω 2 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.Wkp.value 0 (wkpLaplacianL 0 u) x * TauCeti.Wkp.value 2 v x -
        TauCeti.Wkp.value 2 u x * TauCeti.Wkp.value 0 (wkpLaplacianL 0 v) x =
      ∫ x, normalDerivTraceRealL hd hΩ 0 u x * boundaryTraceRealL hd hΩ 1 v x -
        boundaryTraceRealL hd hΩ 1 u x * normalDerivTraceRealL hd hΩ 0 v x
        ∂TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let σΩ := TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let L (a b : TauCeti.Wkp volume Ω 2 2) : ℝ :=
    lpPairIntegral μΩ (TauCeti.Wkp.value 0 (wkpLaplacianL 0 a)) (TauCeti.Wkp.value 2 b) -
      lpPairIntegral μΩ (TauCeti.Wkp.value 2 a) (TauCeti.Wkp.value 0 (wkpLaplacianL 0 b))
  let R (a b : TauCeti.Wkp volume Ω 2 2) : ℝ :=
    lpPairIntegral σΩ (normalDerivTraceRealL hd hΩ 0 a) (boundaryTraceRealL hd hΩ 1 b) -
      lpPairIntegral σΩ (boundaryTraceRealL hd hΩ 1 a) (normalDerivTraceRealL hd hΩ 0 b)
  have h_eq_L (a b : TauCeti.Wkp volume Ω 2 2) :
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          TauCeti.Wkp.value 0 (wkpLaplacianL 0 a) x * TauCeti.Wkp.value 2 b x -
          TauCeti.Wkp.value 2 a x * TauCeti.Wkp.value 0 (wkpLaplacianL 0 b) x = L a b := by
    rw [integral_sub (integrable_lp_mul _ _) (integrable_lp_mul _ _), ← lpPairIntegral_eq,
      ← lpPairIntegral_eq]
  have h_eq_R (a b : TauCeti.Wkp volume Ω 2 2) :
      ∫ x, normalDerivTraceRealL hd hΩ 0 a x * boundaryTraceRealL hd hΩ 1 b x -
          boundaryTraceRealL hd hΩ 1 a x * normalDerivTraceRealL hd hΩ 0 b x ∂σΩ = R a b := by
    rw [integral_sub (integrable_lp_mul _ _) (integrable_lp_mul _ _), ← lpPairIntegral_eq,
      ← lpPairIntegral_eq]
  have h_cont_L_right (a : TauCeti.Wkp volume Ω 2 2) : Continuous (fun b ↦ L a b) := by
    simp only [L, ← TauCeti.Wkp.valueL_apply]
    exact ((continuous_lpPairIntegral_right μΩ _).comp (TauCeti.Wkp.valueL 2).continuous).sub
      ((continuous_lpPairIntegral_right μΩ _).comp
        ((TauCeti.Wkp.valueL 0).comp (wkpLaplacianL 0)).continuous)
  have h_cont_R_right (a : TauCeti.Wkp volume Ω 2 2) : Continuous (fun b ↦ R a b) :=
    ((continuous_lpPairIntegral_right σΩ _).comp (boundaryTraceRealL hd hΩ 1).continuous).sub
      ((continuous_lpPairIntegral_right σΩ _).comp (normalDerivTraceRealL hd hΩ 0).continuous)
  have h_cont_L_left (b : TauCeti.Wkp volume Ω 2 2) : Continuous (fun a ↦ L a b) := by
    simp only [L, ← TauCeti.Wkp.valueL_apply]
    exact ((continuous_lpPairIntegral_left μΩ _).comp
        ((TauCeti.Wkp.valueL 0).comp (wkpLaplacianL 0)).continuous).sub
      ((continuous_lpPairIntegral_left μΩ _).comp (TauCeti.Wkp.valueL 2).continuous)
  have h_cont_R_left (b : TauCeti.Wkp volume Ω 2 2) : Continuous (fun a ↦ R a b) :=
    ((continuous_lpPairIntegral_left σΩ _).comp (normalDerivTraceRealL hd hΩ 0).continuous).sub
      ((continuous_lpPairIntegral_left σΩ _).comp (boundaryTraceRealL hd hΩ 1).continuous)
  have hdense := TauCeti.PDE.denseRange_restrictL_ofTestFunctionₗ_smoothDomain_wkp hd hΩ 2
  have h_left (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
      (b : TauCeti.Wkp volume Ω 2 2) :
      L (TauCeti.Wkp.restrictL (le_top : Ω ≤ ⊤) 2
          (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)) b =
        R (TauCeti.Wkp.restrictL (le_top : Ω ≤ ⊤) 2
          (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)) b := by
    have hcl : IsClosed {w : TauCeti.Wkp volume Ω 2 2 |
        L (TauCeti.Wkp.restrictL (le_top : Ω ≤ ⊤) 2
            (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)) w =
          R (TauCeti.Wkp.restrictL (le_top : Ω ≤ ⊤) 2
            (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)) w} :=
      isClosed_eq (h_cont_L_right _) (h_cont_R_right _)
    have hb : b ∈ closure (Set.range fun ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) ↦
        TauCeti.Wkp.restrictL (le_top : Ω ≤ ⊤) 2
          (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 ψ)) := by
      rw [hdense.closure_range]; trivial
    refine closure_minimal (Set.range_subset_iff.mpr fun ψ ↦ ?_) hcl hb
    change L _ _ = R _ _
    rw [← h_eq_L, ← h_eq_R]
    exact greenSecondIdentity_wkpLaplacian_test hd hΩ φ ψ
  rw [h_eq_L, h_eq_R]
  have hcl : IsClosed {w : TauCeti.Wkp volume Ω 2 2 | L w v = R w v} :=
    isClosed_eq (h_cont_L_left v) (h_cont_R_left v)
  have hu : u ∈ closure (Set.range fun φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) ↦
      TauCeti.Wkp.restrictL (le_top : Ω ≤ ⊤) 2
        (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)) := by
    rw [hdense.closure_range]; trivial
  exact closure_minimal (Set.range_subset_iff.mpr fun φ ↦ h_left φ v) hcl hu

private lemma integral_lp_complex_mul_re {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (f g : Lp ℂ 2 ν) (fRe fIm gRe gIm : Lp ℝ 2 ν)
    (hfRe : ∀ᵐ x ∂ν, (f x).re = fRe x) (hfIm : ∀ᵐ x ∂ν, (f x).im = fIm x)
    (hgRe : ∀ᵐ x ∂ν, (g x).re = gRe x) (hgIm : ∀ᵐ x ∂ν, (g x).im = gIm x) :
    (∫ x, f x * g x ∂ν).re = (∫ x, fRe x * gRe x ∂ν) - ∫ x, fIm x * gIm x ∂ν := by
  have hint : Integrable (fun x ↦ f x * g x) ν := integrable_lp_mul f g
  have hre : (∫ x, f x * g x ∂ν).re = ∫ x, (f x * g x).re ∂ν :=
    (Complex.reCLM.integral_comp_comm hint).symm
  rw [hre, ← integral_sub (integrable_lp_mul fRe gRe) (integrable_lp_mul fIm gIm)]
  refine integral_congr_ae ?_
  filter_upwards [hfRe, hfIm, hgRe, hgIm] with x h1 h2 h3 h4
  simp [Complex.mul_re, h1, h2, h3, h4]

private lemma integral_lp_complex_mul_im {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (f g : Lp ℂ 2 ν) (fRe fIm gRe gIm : Lp ℝ 2 ν)
    (hfRe : ∀ᵐ x ∂ν, (f x).re = fRe x) (hfIm : ∀ᵐ x ∂ν, (f x).im = fIm x)
    (hgRe : ∀ᵐ x ∂ν, (g x).re = gRe x) (hgIm : ∀ᵐ x ∂ν, (g x).im = gIm x) :
    (∫ x, f x * g x ∂ν).im = (∫ x, fRe x * gIm x ∂ν) + ∫ x, fIm x * gRe x ∂ν := by
  have hint : Integrable (fun x ↦ f x * g x) ν := integrable_lp_mul f g
  have him : (∫ x, f x * g x ∂ν).im = ∫ x, (f x * g x).im ∂ν :=
    (Complex.imCLM.integral_comp_comm hint).symm
  rw [him, ← integral_add (integrable_lp_mul fRe gIm) (integrable_lp_mul fIm gRe)]
  refine integral_congr_ae ?_
  filter_upwards [hfRe, hfIm, hgRe, hgIm] with x h1 h2 h3 h4
  simp [Complex.mul_im, h1, h2, h3, h4]

/-- **Complex Green's Second Identity** for the weak Laplacian on `W^{2,2}(Ω; ℂ)`. -/
theorem greenSecondIdentity_wkpComplex_laplacian {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u v : WkpComplex volume Ω 2 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        WkpComplex.value 0 (WkpComplex.laplacianL 0 u) x * WkpComplex.value 2 v x -
        WkpComplex.value 2 u x * WkpComplex.value 0 (WkpComplex.laplacianL 0 v) x =
      ∫ x, normalDerivTraceComplexL hd hΩ 0 u x * boundaryTraceComplexL hd hΩ 1 v x -
        boundaryTraceComplexL hd hΩ 1 u x * normalDerivTraceComplexL hd hΩ 0 v x
        ∂TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  have hre_lap (w : WkpComplex volume Ω 2 2) :
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (WkpComplex.value 0 (WkpComplex.laplacianL 0 w) x).re =
          TauCeti.Wkp.value 0 (wkpLaplacianL 0 w.re) x := by
    filter_upwards [WkpComplex.re_value_apply_ae 0 (WkpComplex.laplacianL 0 w)] with x hx
    rwa [WkpComplex.re_laplacianL] at hx
  have him_lap (w : WkpComplex volume Ω 2 2) :
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (WkpComplex.value 0 (WkpComplex.laplacianL 0 w) x).im =
          TauCeti.Wkp.value 0 (wkpLaplacianL 0 w.im) x := by
    filter_upwards [WkpComplex.im_value_apply_ae 0 (WkpComplex.laplacianL 0 w)] with x hx
    rwa [WkpComplex.im_laplacianL] at hx
  have hre_val (w : WkpComplex volume Ω 2 2) := WkpComplex.re_value_apply_ae 2 w
  have him_val (w : WkpComplex volume Ω 2 2) := WkpComplex.im_value_apply_ae 2 w
  have hre_bd (w : WkpComplex volume Ω 2 2) := re_boundaryTraceComplexL_ae hd hΩ 1 w
  have him_bd (w : WkpComplex volume Ω 2 2) := im_boundaryTraceComplexL_ae hd hΩ 1 w
  have hre_nd (w : WkpComplex volume Ω 2 2) := re_normalDerivTraceComplexL_ae hd hΩ 0 w
  have him_nd (w : WkpComplex volume Ω 2 2) := im_normalDerivTraceComplexL_ae hd hΩ 0 w
  have hrr := greenSecondIdentity_wkpLaplacian hd hΩ u.re v.re
  have hii := greenSecondIdentity_wkpLaplacian hd hΩ u.im v.im
  have hri := greenSecondIdentity_wkpLaplacian hd hΩ u.re v.im
  have hir := greenSecondIdentity_wkpLaplacian hd hΩ u.im v.re
  rw [integral_sub (integrable_lp_mul _ _) (integrable_lp_mul _ _),
    integral_sub (integrable_lp_mul _ _) (integrable_lp_mul _ _)] at hrr hii hri hir
  have hLHS :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          WkpComplex.value 0 (WkpComplex.laplacianL 0 u) x * WkpComplex.value 2 v x -
          WkpComplex.value 2 u x * WkpComplex.value 0 (WkpComplex.laplacianL 0 v) x) =
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            WkpComplex.value 0 (WkpComplex.laplacianL 0 u) x * WkpComplex.value 2 v x) -
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            WkpComplex.value 2 u x * WkpComplex.value 0 (WkpComplex.laplacianL 0 v) x :=
    integral_sub (integrable_lp_mul _ _) (integrable_lp_mul _ _)
  have hRHS :
      (∫ x, normalDerivTraceComplexL hd hΩ 0 u x * boundaryTraceComplexL hd hΩ 1 v x -
          boundaryTraceComplexL hd hΩ 1 u x * normalDerivTraceComplexL hd hΩ 0 v x
          ∂TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
        (∫ x, normalDerivTraceComplexL hd hΩ 0 u x * boundaryTraceComplexL hd hΩ 1 v x
            ∂TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) -
          ∫ x, boundaryTraceComplexL hd hΩ 1 u x * normalDerivTraceComplexL hd hΩ 0 v x
            ∂TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    integral_sub (integrable_lp_mul _ _) (integrable_lp_mul _ _)
  rw [hLHS, hRHS]
  apply Complex.ext
  · simp only [Complex.sub_re]
    rw [integral_lp_complex_mul_re _ _ _ _ _ _ (hre_lap u) (him_lap u) (hre_val v) (him_val v),
      integral_lp_complex_mul_re _ _ _ _ _ _ (hre_val u) (him_val u) (hre_lap v) (him_lap v),
      integral_lp_complex_mul_re _ _ _ _ _ _ (hre_nd u) (him_nd u) (hre_bd v) (him_bd v),
      integral_lp_complex_mul_re _ _ _ _ _ _ (hre_bd u) (him_bd u) (hre_nd v) (him_nd v)]
    linarith
  · simp only [Complex.sub_im]
    rw [integral_lp_complex_mul_im _ _ _ _ _ _ (hre_lap u) (him_lap u) (hre_val v) (him_val v),
      integral_lp_complex_mul_im _ _ _ _ _ _ (hre_val u) (him_val u) (hre_lap v) (him_lap v),
      integral_lp_complex_mul_im _ _ _ _ _ _ (hre_nd u) (him_nd u) (hre_bd v) (him_bd v),
      integral_lp_complex_mul_im _ _ _ _ _ _ (hre_bd u) (him_bd u) (hre_nd v) (him_nd v)]
    linarith

/-- **Complex Green's Second Identity** for the weak biharmonic operator `Δ²` on `W^{4,2}(Ω; ℂ)`:
`∫_Ω ((Δ² u) v - u (Δ² v)) = ∫_{∂Ω} (∂_ν(Δu) v - (Δu) ∂_ν v + ∂_ν u (Δv) - u ∂_ν(Δv)) dσ`. -/
theorem greenSecondIdentity_wkpComplex_biharmonic {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u v : WkpComplex volume Ω 2 4) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        WkpComplex.value 0 (WkpComplex.biharmonicL 0 u) x * WkpComplex.value 4 v x -
        WkpComplex.value 4 u x * WkpComplex.value 0 (WkpComplex.biharmonicL 0 v) x =
      ∫ x,
        normalDerivTraceComplexL hd hΩ 0 (WkpComplex.laplacianL 2 u) x *
            boundaryTraceComplexL hd hΩ 3 v x -
          boundaryTraceComplexL hd hΩ 1 (WkpComplex.laplacianL 2 u) x *
            normalDerivTraceComplexL hd hΩ 2 v x +
          normalDerivTraceComplexL hd hΩ 2 u x *
            boundaryTraceComplexL hd hΩ 1 (WkpComplex.laplacianL 2 v) x -
          boundaryTraceComplexL hd hΩ 3 u x *
            normalDerivTraceComplexL hd hΩ 0 (WkpComplex.laplacianL 2 v) x
        ∂TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  let u₂ : WkpComplex volume Ω 2 2 := WkpComplex.castLEL (by decide : 2 ≤ 4) u
  let v₂ : WkpComplex volume Ω 2 2 := WkpComplex.castLEL (by decide : 2 ≤ 4) v
  have h1 := greenSecondIdentity_wkpComplex_laplacian hd hΩ (WkpComplex.laplacianL 2 u) v₂
  have h2 := greenSecondIdentity_wkpComplex_laplacian hd hΩ u₂ (WkpComplex.laplacianL 2 v)
  have hlap_u : WkpComplex.laplacianL 0 u₂ =
      WkpComplex.castLEL (Nat.zero_le 2) (WkpComplex.laplacianL 2 u) :=
    WkpComplex.laplacianL_castLEL (k := 0) (m := 2) (Nat.zero_le 2) u
  have hlap_v : WkpComplex.laplacianL 0 v₂ =
      WkpComplex.castLEL (Nat.zero_le 2) (WkpComplex.laplacianL 2 v) :=
    WkpComplex.laplacianL_castLEL (k := 0) (m := 2) (Nat.zero_le 2) v
  have hvu2 : WkpComplex.value 2 u₂ = WkpComplex.value 4 u := WkpComplex.value_castLEL _ u
  have hvv2 : WkpComplex.value 2 v₂ = WkpComplex.value 4 v := WkpComplex.value_castLEL _ v
  have hvlap_u : WkpComplex.value 0 (WkpComplex.laplacianL 0 u₂) =
      WkpComplex.value 2 (WkpComplex.laplacianL 2 u) := by
    rw [hlap_u, WkpComplex.value_castLEL]
  have hvlap_v : WkpComplex.value 0 (WkpComplex.laplacianL 0 v₂) =
      WkpComplex.value 2 (WkpComplex.laplacianL 2 v) := by
    rw [hlap_v, WkpComplex.value_castLEL]
  have hbd_u : boundaryTraceComplexL hd hΩ 1 u₂ = boundaryTraceComplexL hd hΩ 3 u :=
    boundaryTraceComplexL_comp_castLEL hd hΩ (by decide : 1 ≤ 3) u
  have hbd_v : boundaryTraceComplexL hd hΩ 1 v₂ = boundaryTraceComplexL hd hΩ 3 v :=
    boundaryTraceComplexL_comp_castLEL hd hΩ (by decide : 1 ≤ 3) v
  have hnd_u : normalDerivTraceComplexL hd hΩ 0 u₂ = normalDerivTraceComplexL hd hΩ 2 u :=
    normalDerivTraceComplexL_comp_castLEL hd hΩ (Nat.zero_le 2) u
  have hnd_v : normalDerivTraceComplexL hd hΩ 0 v₂ = normalDerivTraceComplexL hd hΩ 2 v :=
    normalDerivTraceComplexL_comp_castLEL hd hΩ (Nat.zero_le 2) v
  rw [hvv2, hvlap_v] at h1
  rw [hvu2, hvlap_u] at h2
  rw [hbd_v, hnd_v] at h1
  rw [hbd_u, hnd_u] at h2
  have hLHS :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          WkpComplex.value 0 (WkpComplex.biharmonicL 0 u) x * WkpComplex.value 4 v x -
          WkpComplex.value 4 u x * WkpComplex.value 0 (WkpComplex.biharmonicL 0 v) x) =
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            WkpComplex.value 0 (WkpComplex.laplacianL 0 (WkpComplex.laplacianL 2 u)) x *
              WkpComplex.value 4 v x -
            WkpComplex.value 2 (WkpComplex.laplacianL 2 u) x *
              WkpComplex.value 2 (WkpComplex.laplacianL 2 v) x) +
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            WkpComplex.value 2 (WkpComplex.laplacianL 2 u) x *
              WkpComplex.value 2 (WkpComplex.laplacianL 2 v) x -
            WkpComplex.value 4 u x *
              WkpComplex.value 0 (WkpComplex.laplacianL 0 (WkpComplex.laplacianL 2 v)) x := by
    have hL₁ : WkpComplex.value 0 (WkpComplex.biharmonicL 0 u) =
        WkpComplex.value 0 (WkpComplex.laplacianL 0 (WkpComplex.laplacianL 2 u)) := by
      rw [WkpComplex.biharmonicL_eq]
    have hL₂ : WkpComplex.value 0 (WkpComplex.biharmonicL 0 v) =
        WkpComplex.value 0 (WkpComplex.laplacianL 0 (WkpComplex.laplacianL 2 v)) := by
      rw [WkpComplex.biharmonicL_eq]
    rw [hL₁, hL₂]
    let f₁ := WkpComplex.value 0 (WkpComplex.laplacianL 0 (WkpComplex.laplacianL 2 u))
    let g₁ := WkpComplex.value 4 v
    let m₁ := WkpComplex.value 2 (WkpComplex.laplacianL 2 u)
    let m₂ := WkpComplex.value 2 (WkpComplex.laplacianL 2 v)
    let f₂ := WkpComplex.value 4 u
    let g₂ := WkpComplex.value 0 (WkpComplex.laplacianL 0 (WkpComplex.laplacianL 2 v))
    change ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f₁ x * g₁ x - f₂ x * g₂ x =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f₁ x * g₁ x - m₁ x * m₂ x) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), m₁ x * m₂ x - f₂ x * g₂ x
    rw [integral_sub (integrable_lp_mul f₁ g₁) (integrable_lp_mul f₂ g₂),
      integral_sub (integrable_lp_mul f₁ g₁) (integrable_lp_mul m₁ m₂),
      integral_sub (integrable_lp_mul m₁ m₂) (integrable_lp_mul f₂ g₂)]
    ring
  have hRHS :
      (∫ x,
          normalDerivTraceComplexL hd hΩ 0 (WkpComplex.laplacianL 2 u) x *
              boundaryTraceComplexL hd hΩ 3 v x -
            boundaryTraceComplexL hd hΩ 1 (WkpComplex.laplacianL 2 u) x *
              normalDerivTraceComplexL hd hΩ 2 v x +
            normalDerivTraceComplexL hd hΩ 2 u x *
              boundaryTraceComplexL hd hΩ 1 (WkpComplex.laplacianL 2 v) x -
            boundaryTraceComplexL hd hΩ 3 u x *
              normalDerivTraceComplexL hd hΩ 0 (WkpComplex.laplacianL 2 v) x
          ∂TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
        (∫ x,
            normalDerivTraceComplexL hd hΩ 0 (WkpComplex.laplacianL 2 u) x *
                boundaryTraceComplexL hd hΩ 3 v x -
              boundaryTraceComplexL hd hΩ 1 (WkpComplex.laplacianL 2 u) x *
                normalDerivTraceComplexL hd hΩ 2 v x
            ∂TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) +
          ∫ x,
            normalDerivTraceComplexL hd hΩ 2 u x *
                boundaryTraceComplexL hd hΩ 1 (WkpComplex.laplacianL 2 v) x -
              boundaryTraceComplexL hd hΩ 3 u x *
                normalDerivTraceComplexL hd hΩ 0 (WkpComplex.laplacianL 2 v) x
            ∂TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    let a₁ := normalDerivTraceComplexL hd hΩ 0 (WkpComplex.laplacianL 2 u)
    let b₁ := boundaryTraceComplexL hd hΩ 3 v
    let c₁ := boundaryTraceComplexL hd hΩ 1 (WkpComplex.laplacianL 2 u)
    let d₁ := normalDerivTraceComplexL hd hΩ 2 v
    let a₂ := normalDerivTraceComplexL hd hΩ 2 u
    let b₂ := boundaryTraceComplexL hd hΩ 1 (WkpComplex.laplacianL 2 v)
    let c₂ := boundaryTraceComplexL hd hΩ 3 u
    let d₂ := normalDerivTraceComplexL hd hΩ 0 (WkpComplex.laplacianL 2 v)
    change (∫ x, a₁ x * b₁ x - c₁ x * d₁ x + a₂ x * b₂ x - c₂ x * d₂ x
        ∂TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      (∫ x, a₁ x * b₁ x - c₁ x * d₁ x
        ∂TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) +
        ∫ x, a₂ x * b₂ x - c₂ x * d₂ x
          ∂TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
    have i1 := (integrable_lp_mul a₁ b₁).sub (integrable_lp_mul c₁ d₁)
    have i2 := (integrable_lp_mul a₂ b₂).sub (integrable_lp_mul c₂ d₂)
    exact (integral_congr_ae (Eventually.of_forall fun x ↦ by ring)).trans (integral_add i1 i2)
  exact (hLHS.trans (congrArg₂ (· + ·) h1 h2)).trans hRHS.symm

end GreenSecondIdentities

/-! ### Section 4: Non-Vacuity Witnesses on `B(0, 1) ⊂ ℝ³` -/

section UnitBallWitnesses

/-- Non-vacuity witness: Green's second identity for `Δ` on the unit ball `B(0, 1) ⊂ ℝ³` paired
against `u(x) = ‖x‖²` and `v(x) = 1` produces a strictly positive real part on both sides. -/
theorem greenSecondIdentity_unitBall3_normSq_witness :
    let ball3 : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    have hball : TauCeti.PDE.IsSmoothBoundedDomain (ball3 : Set (EuclideanSpace ℝ (Fin 3))) :=
      TauCeti.PDE.isSmoothBoundedDomain_ball 0 zero_lt_one
    let u : WkpComplex volume ball3 2 2 :=
      WkpComplex.ofContDiffOnOfIsCompact isOpen_univ hball.isCompact_closure subset_closure
        (subset_univ _) 2 (f := fun x ↦ ((‖x‖ ^ 2 : ℝ) : ℂ))
        ((Complex.ofRealCLM.contDiff.comp (contDiff_id.norm_sq ℝ)).contDiffOn)
    let v : WkpComplex volume ball3 2 2 :=
      WkpComplex.ofContDiffOnOfIsCompact isOpen_univ hball.isCompact_closure subset_closure
        (subset_univ _) 2 (f := fun _ ↦ (1 : ℂ)) contDiff_const.contDiffOn
    0 < (∫ x in (ball3 : Set (EuclideanSpace ℝ (Fin 3))),
        WkpComplex.value 0 (WkpComplex.laplacianL 0 u) x * WkpComplex.value 2 v x -
        WkpComplex.value 2 u x * WkpComplex.value 0 (WkpComplex.laplacianL 0 v) x).re ∧
      ∫ x in (ball3 : Set (EuclideanSpace ℝ (Fin 3))),
          WkpComplex.value 0 (WkpComplex.laplacianL 0 u) x * WkpComplex.value 2 v x -
          WkpComplex.value 2 u x * WkpComplex.value 0 (WkpComplex.laplacianL 0 v) x =
        ∫ x, normalDerivTraceComplexL (by decide : 2 ≤ 3) hball 0 u x *
            boundaryTraceComplexL (by decide : 2 ≤ 3) hball 1 v x -
          boundaryTraceComplexL (by decide : 2 ≤ 3) hball 1 u x *
            normalDerivTraceComplexL (by decide : 2 ≤ 3) hball 0 v x
          ∂TauCeti.PDE.surfaceMeasure (ball3 : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro ball3 hball u v
  have hgreen := greenSecondIdentity_wkpComplex_laplacian (by decide : 2 ≤ 3) hball u v
  have hu_val : (WkpComplex.value 2 u : EuclideanSpace ℝ (Fin 3) → ℂ)
      =ᵐ[volume.restrict (ball3 : Set _)] fun x ↦ ((‖x‖ ^ 2 : ℝ) : ℂ) :=
    WkpComplex.value_ofContDiffOnOfIsCompact_ae isOpen_univ hball.isCompact_closure subset_closure
      (subset_univ _) 2 _
  have hv_val : (WkpComplex.value 2 v : EuclideanSpace ℝ (Fin 3) → ℂ)
      =ᵐ[volume.restrict (ball3 : Set _)] fun _ ↦ (1 : ℂ) :=
    WkpComplex.value_ofContDiffOnOfIsCompact_ae isOpen_univ hball.isCompact_closure subset_closure
      (subset_univ _) 2 _
  have hu_lap : (WkpComplex.value 0 (WkpComplex.laplacianL 0 u) : EuclideanSpace ℝ (Fin 3) → ℂ)
      =ᵐ[volume.restrict (ball3 : Set _)] fun _ ↦ (6 : ℂ) := by
    have h1 := WkpComplex.value_laplacianL_ae_of_contDiffOn 0 u
      ((Complex.ofRealCLM.contDiff.comp (contDiff_id.norm_sq ℝ) : ContDiff ℝ 2 _).contDiffOn)
      hu_val
    refine h1.trans (Eventually.of_forall fun x ↦ ?_)
    have hc : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) x :=
      (contDiff_id.norm_sq ℝ : ContDiff ℝ 2 _).contDiffAt
    have hΔ := hc.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
    change Δ (Complex.ofRealCLM ∘ fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) x = 6
    rw [hΔ]
    dsimp only [Function.comp_apply]
    rw [TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
    norm_num
  have hv_lap : (WkpComplex.value 0 (WkpComplex.laplacianL 0 v) : EuclideanSpace ℝ (Fin 3) → ℂ)
      =ᵐ[volume.restrict (ball3 : Set _)] fun _ ↦ (0 : ℂ) := by
    have h1 := WkpComplex.value_laplacianL_ae_of_contDiffOn 0 v contDiff_const.contDiffOn hv_val
    refine h1.trans (Eventually.of_forall fun x ↦ ?_)
    simp [InnerProductSpace.laplacian_const]
  have hLHS : ∫ x in (ball3 : Set (EuclideanSpace ℝ (Fin 3))),
      WkpComplex.value 0 (WkpComplex.laplacianL 0 u) x * WkpComplex.value 2 v x -
      WkpComplex.value 2 u x * WkpComplex.value 0 (WkpComplex.laplacianL 0 v) x =
      ((6 * volume.real (ball3 : Set (EuclideanSpace ℝ (Fin 3))) : ℝ) : ℂ) := by
    have hint_eq : ∫ x in (ball3 : Set (EuclideanSpace ℝ (Fin 3))),
        WkpComplex.value 0 (WkpComplex.laplacianL 0 u) x * WkpComplex.value 2 v x -
        WkpComplex.value 2 u x * WkpComplex.value 0 (WkpComplex.laplacianL 0 v) x =
        ∫ _x in (ball3 : Set (EuclideanSpace ℝ (Fin 3))), (6 : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [hu_lap, hv_val, hv_lap] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]; ring
    rw [hint_eq, setIntegral_const, Complex.real_smul, mul_comm]
    norm_cast
  have hvol_pos : 0 < volume.real (ball3 : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos
      (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 3)) zero_lt_one).ne'
      (Metric.isBounded_ball.measure_lt_top.ne)
  refine ⟨?_, hgreen⟩
  rw [hLHS, Complex.ofReal_re]
  linarith

/-- Non-vacuity witness: there exists `u ∈ W^{2,2}(B(0, 1); ℂ)` (`B(0, 1) ⊂ ℝ³`) with nonzero
normal-derivative trace `normalDerivTraceComplexL`. -/
theorem exists_nonzero_normalDerivTrace_unitBall3 :
    let ball3 : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ (hball : TauCeti.PDE.IsSmoothBoundedDomain (ball3 : Set (EuclideanSpace ℝ (Fin 3))))
      (u : WkpComplex volume ball3 2 2),
      normalDerivTraceComplexL (by decide : 2 ≤ 3) hball 0 u ≠ 0 := by
  intro ball3
  have hball : TauCeti.PDE.IsSmoothBoundedDomain (ball3 : Set (EuclideanSpace ℝ (Fin 3))) :=
    TauCeti.PDE.isSmoothBoundedDomain_ball 0 zero_lt_one
  let u : WkpComplex volume ball3 2 2 :=
    WkpComplex.ofContDiffOnOfIsCompact isOpen_univ hball.isCompact_closure subset_closure
      (subset_univ _) 2 (f := fun x ↦ ((‖x‖ ^ 2 : ℝ) : ℂ))
      ((Complex.ofRealCLM.contDiff.comp (contDiff_id.norm_sq ℝ)).contDiffOn)
  let v : WkpComplex volume ball3 2 2 :=
    WkpComplex.ofContDiffOnOfIsCompact isOpen_univ hball.isCompact_closure subset_closure
      (subset_univ _) 2 (f := fun _ ↦ (1 : ℂ)) contDiff_const.contDiffOn
  refine ⟨hball, u, fun hzero ↦ ?_⟩
  have hv_val : (WkpComplex.value 2 v : EuclideanSpace ℝ (Fin 3) → ℂ)
      =ᵐ[volume.restrict (ball3 : Set _)] fun _ ↦ (1 : ℂ) :=
    WkpComplex.value_ofContDiffOnOfIsCompact_ae isOpen_univ hball.isCompact_closure subset_closure
      (subset_univ _) 2 _
  have hv_nd : (normalDerivTraceComplexL (by decide : 2 ≤ 3) hball 0 v :
      EuclideanSpace ℝ (Fin 3) → ℂ)
      =ᵐ[TauCeti.PDE.surfaceMeasure (ball3 : Set (EuclideanSpace ℝ (Fin 3)))] fun _ ↦ (0 : ℂ) := by
    let ρ := canonicalDefiningFunction (by decide : 2 ≤ 3) hball
    have hρ := canonicalDefiningFunction_spec (by decide : 2 ≤ 3) hball
    have hnd := normalDerivTraceComplexL_ae_eq_of_contDiffOn (by decide : 2 ≤ 3) hball 0
      isOpen_univ (subset_univ _) contDiff_const.contDiffOn hv_val
      (fun x hx ↦ (hρ.2.2.2.2 x hx).2 _ |>.mpr (neg_neg _))
    refine hnd.trans (Eventually.of_forall fun x ↦ ?_)
    simp
  have hu_nd : (normalDerivTraceComplexL (by decide : 2 ≤ 3) hball 0 u :
      EuclideanSpace ℝ (Fin 3) → ℂ)
      =ᵐ[TauCeti.PDE.surfaceMeasure (ball3 : Set (EuclideanSpace ℝ (Fin 3)))] fun _ ↦ (0 : ℂ) := by
    rw [hzero]
    exact Lp.coeFn_zero ℂ 2 _
  obtain ⟨hpos, heq⟩ := greenSecondIdentity_unitBall3_normSq_witness
  have hRHS0 : ∫ x, normalDerivTraceComplexL (by decide : 2 ≤ 3) hball 0 u x *
        boundaryTraceComplexL (by decide : 2 ≤ 3) hball 1 v x -
      boundaryTraceComplexL (by decide : 2 ≤ 3) hball 1 u x *
        normalDerivTraceComplexL (by decide : 2 ≤ 3) hball 0 v x
      ∂TauCeti.PDE.surfaceMeasure (ball3 : Set (EuclideanSpace ℝ (Fin 3))) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hu_nd, hv_nd] with x hxu hxv
    change (normalDerivTraceComplexL (by decide : 2 ≤ 3) hball 0 u x) * _ -
      _ * (normalDerivTraceComplexL (by decide : 2 ≤ 3) hball 0 v x) = 0
    rw [hxu, hxv]
    ring
  rw [hRHS0] at heq
  rw [heq, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

end UnitBallWitnesses

end ComplexSobolev
