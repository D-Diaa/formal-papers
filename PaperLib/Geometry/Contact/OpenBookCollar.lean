/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.SymplecticContact.GirouxOpenBook
public import PaperLib.Geometry.Contact.ReebRescale

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Contact.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Binding Collar Construction for Horizontally Transverse Contact Sections

Given a smooth complex-valued section `f : Y → ℂ` on a closed contact three-manifold `(Y, α)`
equipped with a `UniformContactAtlas`, such that `horizDet U f y > 0` on `{y | ‖f y‖ < c₀}`,
this module constructs:

1. **Canonical horizontal lifts (`PaperLib.Contact.horizLift1`, `PaperLib.Contact.horizLift2`)**:
   the unique horizontal tangent vectors in `ker (α.1 y)` mapped by `df_y` to `1` and `Complex.I`,
   satisfying `dα_y(horizLift1, horizLift2) = (horizDet U f y)⁻¹`.
2. **Global smooth cutoff horizontal fields (`collarField1`, `collarField2`)**: globally `C^∞`
   vector fields agreeing with `horizLift1`, `horizLift2` on `{‖f‖ < c₀ / 4}` and vanishing outside
   `{‖f‖ < c₀ / 2}`.
3. **Two-flow radial binding collar (`PaperLib.Contact.exists_openBookCollar_and_normal_pos`)**:
   composing the global flows of `collarField1` and `collarField2` along any compact boundaryless
   smoothly embedded binding `i_B : B → Y` inside `f⁻¹(0)` yields a radial binding collar
   `IsOpenBookCollar J 𝓘(ℝ, E) i_B (pageProj f) r ψ` along which `d(g • α)` is strictly positive on
   the oriented normal disk `(∂_x, ∂_y)` at every binding point `b : B`.

## References

* E. Giroux, *Géométrie de contact : de la dimension trois vers les dimensions supérieures*,
  Proceedings of the International Congress of Mathematicians (Beijing, 2002), Vol. II, Higher
  Education Press, 2002, pp. 405–414, Theorem 3.
* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics
  **109**, Cambridge University Press, 2008, Sections 4.4.2 and 7.3.
-/

public section

noncomputable section

open Function Set Topology TopologicalSpace Metric TauCeti Filter Manifold
open scoped ContDiff Manifold

namespace PaperLib.Contact

section SmoothCutoff

private def collarChi (t : ℝ) : ℝ :=
  1 - Real.smoothTransition ((4 / 3 : ℝ) * (t - 1 / 4))

private theorem contDiff_collarChi : ContDiff ℝ ∞ collarChi := by
  unfold collarChi
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const)))

private theorem collarChi_eq_one {t : ℝ} (ht : t ≤ 1 / 4) : collarChi t = 1 := by
  unfold collarChi
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

private theorem collarChi_eq_zero {t : ℝ} (ht : 1 ≤ t) : collarChi t = 0 := by
  unfold collarChi
  rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

end SmoothCutoff

section VectorFieldAlgebra

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]

private theorem contMDiffAt_tangentBundle_add
    {V W : (y : Y) → TangentSpace 𝓘(ℝ, E) y} {y₀ : Y}
    (hV : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% V) y₀)
    (hW : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% W) y₀) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% fun y ↦ V y + W y) y₀ := by
  rw [Bundle.contMDiffAt_totalSpace_iff] at hV hW ⊢
  refine ⟨contMDiffAt_id, ?_⟩
  refine (hV.2.add hW.2).congr_of_eventuallyEq ?_
  let tr := trivializationAt E (TangentSpace 𝓘(ℝ, E)) y₀
  filter_upwards [tr.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E
    (TangentSpace 𝓘(ℝ, E)) y₀)] with y hy
  exact (tr.linear ℝ hy).map_add (V y) (W y)

private theorem contMDiffAt_tangentBundle_smul
    {c : Y → ℝ} {V : (y : Y) → TangentSpace 𝓘(ℝ, E) y} {y₀ : Y}
    (hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ c y₀)
    (hV : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% V) y₀) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% fun y ↦ c y • V y) y₀ := by
  rw [Bundle.contMDiffAt_totalSpace_iff] at hV ⊢
  refine ⟨contMDiffAt_id, ?_⟩
  refine (hc.smul hV.2).congr_of_eventuallyEq ?_
  let tr := trivializationAt E (TangentSpace 𝓘(ℝ, E)) y₀
  filter_upwards [tr.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E
    (TangentSpace 𝓘(ℝ, E)) y₀)] with y hy
  exact (tr.linear ℝ hy).map_smul (c y) (V y)

private theorem contMDiffAt_tangentBundle_sub
    {V W : (y : Y) → TangentSpace 𝓘(ℝ, E) y} {y₀ : Y}
    (hV : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% V) y₀)
    (hW : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% W) y₀) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% fun y ↦ V y - W y) y₀ := by
  have hneg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% fun y ↦ (-1 : ℝ) • W y) y₀ :=
    contMDiffAt_tangentBundle_smul contMDiffAt_const hW
  refine (contMDiffAt_tangentBundle_add hV hneg).congr_of_eventuallyEq ?_
  filter_upwards with y
  simp [sub_eq_add_neg]

end VectorFieldAlgebra

section HorizontalLifts

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {α : SmoothForm 𝓘(ℝ, E) Y ℝ 1} (U : UniformContactAtlas α)

/-- Pushforward of a constant direction `ξ : ℂ × ℝ` by `(U.chart q).symm` at `U.chart q y`,
viewed as a tangent vector at `y`. -/
private def chartPush (q : Y) (ξ : ℂ × ℝ) (y : Y) : TangentSpace 𝓘(ℝ, E) y :=
  mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) (U.chart q).symm (U.chart q y) ξ

/-- Local smooth horizontal frame vector `E₁` in the Darboux chart centered at `q`. -/
private def chartFrameE1 (q y : Y) : TangentSpace 𝓘(ℝ, E) y :=
  chartPush U q ((1 : ℂ), (0 : ℝ)) y +
    ((1 / 2 : ℝ) * (U.chart q y).1.im) • chartPush U q ((0 : ℂ), (1 : ℝ)) y

/-- Local smooth horizontal frame vector `E₂` in the Darboux chart centered at `q`. -/
private def chartFrameE2 (q y : Y) : TangentSpace 𝓘(ℝ, E) y :=
  chartPush U q (Complex.I, (0 : ℝ)) y +
    (-(1 / 2 : ℝ) * (U.chart q y).1.re) • chartPush U q ((0 : ℂ), (1 : ℝ)) y

private theorem mfderiv_chart_chartPush {q y : Y} (hy : y ∈ (U.chart q).source) (v : ℂ × ℝ) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart q) y (chartPush U q v y) = v := by
  have hz : U.chart q y ∈ (U.chart q).target := (U.chart q).map_source hy
  have hsymm_eq : (U.chart q).symm (U.chart q y) = y := (U.chart q).left_inv hy
  have hmd1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart q) ((U.chart q).symm (U.chart q y)) :=
    ((U.chart q).contMDiffOn.contMDiffAt
      ((U.chart q).open_source.mem_nhds (by rwa [hsymm_eq]))).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) (U.chart q).symm (U.chart q y) :=
    ((U.chart q).symm.contMDiffOn.contMDiffAt
      ((U.chart q).open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hev : (U.chart q) ∘ (U.chart q).symm =ᶠ[𝓝 (U.chart q y)] id := by
    filter_upwards [(U.chart q).open_target.mem_nhds hz] with z hz'
    exact (U.chart q).right_inv hz'
  let vT : TangentSpace 𝓘(ℝ, ℂ × ℝ) (U.chart q y) := v
  have hch := congrArg (fun L ↦ L vT) (mfderiv_comp (U.chart q y) hmd1 hmd2)
  rw [hev.mfderiv_eq, mfderiv_id] at hch
  change vT = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart q) ((U.chart q).symm (U.chart q y))
      (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) (U.chart q).symm (U.chart q y) vT) at hch
  rw [hsymm_eq] at hch
  exact hch.symm

private theorem mfderiv_chart_chartFrameE1 {q y : Y} (hy : y ∈ (U.chart q).source) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart q) y (chartFrameE1 U q y) =
      ((1 : ℂ), (1 / 2 : ℝ) * (U.chart q y).1.im) := by
  unfold chartFrameE1
  rw [map_add, map_smul, mfderiv_chart_chartPush U hy, mfderiv_chart_chartPush U hy]
  change ((1 : ℂ), (0 : ℝ)) + ((1 / 2 : ℝ) * (U.chart q y).1.im) • ((0 : ℂ), (1 : ℝ)) = _
  ext <;> simp

private theorem mfderiv_chart_chartFrameE2 {q y : Y} (hy : y ∈ (U.chart q).source) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart q) y (chartFrameE2 U q y) =
      (Complex.I, -(1 / 2 : ℝ) * (U.chart q y).1.re) := by
  unfold chartFrameE2
  rw [map_add, map_smul, mfderiv_chart_chartPush U hy, mfderiv_chart_chartPush U hy]
  change (Complex.I, (0 : ℝ)) + (-(1 / 2 : ℝ) * (U.chart q y).1.re) • ((0 : ℂ), (1 : ℝ)) = _
  ext <;> simp

private theorem alpha_chartFrameE1 {q y : Y} (hy : y ∈ (U.chart q).source) :
    α.1 y ![chartFrameE1 U q y] = 0 := by
  have hp := (U.chart_pullback q y hy (chartFrameE1 U q y)).symm
  rw [hp, mfderiv_chart_chartFrameE1 U hy, symDarbouxForm_apply]
  dsimp only [cpxOmega_def]
  simp only [Complex.one_re, Complex.one_im, mul_zero, mul_one, zero_sub]
  ring

private theorem alpha_chartFrameE2 {q y : Y} (hy : y ∈ (U.chart q).source) :
    α.1 y ![chartFrameE2 U q y] = 0 := by
  have hp := (U.chart_pullback q y hy (chartFrameE2 U q y)).symm
  rw [hp, mfderiv_chart_chartFrameE2 U hy, symDarbouxForm_apply]
  dsimp only [cpxOmega_def]
  simp only [Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero]
  ring

private theorem mextDeriv_chartFrameE1_chartFrameE2 {q y : Y} (hy : y ∈ (U.chart q).source) :
    mextDeriv α.1 y ![chartFrameE1 U q y, chartFrameE2 U q y] = 1 := by
  let S : Opens Y := ⟨(U.chart q).source, (U.chart q).open_source⟩
  let yS : S := ⟨y, hy⟩
  let φS : S → ℂ × ℝ := fun x ↦ U.chart q x.1
  have hφS : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) ∞ φS := fun x ↦
    ((U.chart q).contMDiffOn.contMDiffAt
      ((U.chart q).open_source.mem_nhds x.2)).comp x (contMDiff_subtype_val x)
  let αS : SmoothForm 𝓘(ℝ, E) S ℝ 1 :=
    SmoothForm.mpullback (Subtype.val : S → Y) contMDiff_subtype_val α
  have hpull_eq : SmoothForm.mpullback φS hφS symDarbouxForm = αS := by
    ext x v
    have hfin : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) φS x (v i)) =
        ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) φS x (v 0)] := by
      ext i; fin_cases i; rfl
    have hfin' : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : S → Y) x (v i)) =
        ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : S → Y) x (v 0)] := by
      ext i; fin_cases i; rfl
    have hch : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) φS x (v 0) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart q) x.1
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : S → Y) x (v 0)) := by
      have hmd1 := ((U.chart q).contMDiffOn.contMDiffAt
        ((U.chart q).open_source.mem_nhds x.2)).mdifferentiableAt (by simp)
      have hmd2 := (contMDiff_subtype_val (U := S) (I := 𝓘(ℝ, E)) (n := ∞)).mdifferentiableAt
        (x := x) (by simp)
      exact congrArg (fun L ↦ L (v 0)) (mfderiv_comp x hmd1 hmd2)
    simp only [SmoothForm.mpullback_apply, αS, hfin, hfin', hch, φS]
    exact U.chart_pullback q x.1 x.2 _
  let v1 : TangentSpace 𝓘(ℝ, E) yS :=
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) yS).symm (chartFrameE1 U q y)
  let v2 : TangentSpace 𝓘(ℝ, E) yS :=
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) yS).symm (chartFrameE2 U q y)
  have hval1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : S → Y) yS v1 = chartFrameE1 U q y := by
    rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
    exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) yS).apply_symm_apply _
  have hval2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : S → Y) yS v2 = chartFrameE2 U q y := by
    rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
    exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) yS).apply_symm_apply _
  have hm_eq := congrArg
    (fun (η : SmoothForm 𝓘(ℝ, E) S ℝ 1) ↦ mextDeriv η.1 yS ![v1, v2]) hpull_eq
  have hLHS := SmoothForm.mextDeriv_mpullback_apply_two φS hφS symDarbouxForm yS v1 v2
  have hRHS : mextDeriv αS.1 yS ![v1, v2] =
      mextDeriv α.1 y ![chartFrameE1 U q y, chartFrameE2 U q y] := by
    have h := SmoothForm.mextDeriv_mpullback_apply_two (Subtype.val : S → Y)
      contMDiff_subtype_val α yS v1 v2
    simpa only [αS, hval1, hval2] using h
  have hmd1 := ((U.chart q).contMDiffOn.contMDiffAt
    ((U.chart q).open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hmd2 := (contMDiff_subtype_val (U := S) (I := 𝓘(ℝ, E)) (n := ∞)).mdifferentiableAt
    (x := yS) (by simp)
  have hφ1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) φS yS v1 =
      ((1 : ℂ), (1 / 2 : ℝ) * (U.chart q y).1.im) := by
    have hc : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) φS yS v1 =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart q) y
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : S → Y) yS v1) :=
      congrArg (fun L ↦ L v1) (mfderiv_comp yS hmd1 hmd2)
    rw [hc, hval1]
    exact mfderiv_chart_chartFrameE1 U hy
  have hφ2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) φS yS v2 =
      (Complex.I, -(1 / 2 : ℝ) * (U.chart q y).1.re) := by
    have hc : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) φS yS v2 =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart q) y
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : S → Y) yS v2) :=
      congrArg (fun L ↦ L v2) (mfderiv_comp yS hmd1 hmd2)
    rw [hc, hval2]
    exact mfderiv_chart_chartFrameE2 U hy
  rw [hLHS, hRHS, hφ1, hφ2] at hm_eq
  rw [← hm_eq, mextDeriv_symDarbouxForm_apply]
  simp [cpxOmega_def]

private theorem contMDiffAt_chartPush {q y₀ : Y} (hy₀ : y₀ ∈ (U.chart q).source) (ξ : ℂ × ℝ) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (chartPush U q ξ)) y₀ := by
  have hsymm := ((U.chart q).symm.contMDiffOn.contMDiffOn_totalSpaceMk_mfderiv_apply
    (m := ∞) (by simp) (U.chart q).open_target ξ).contMDiffAt
    ((U.chart q).open_target.mem_nhds ((U.chart q).map_source hy₀))
  have hch := (U.chart q).contMDiffOn.contMDiffAt ((U.chart q).open_source.mem_nhds hy₀)
  refine (hsymm.comp y₀ hch).congr_of_eventuallyEq ?_
  filter_upwards [(U.chart q).open_source.mem_nhds hy₀] with y hy
  have hinv : (U.chart q).symm (U.chart q y) = y := (U.chart q).left_inv hy
  exact Bundle.TotalSpace.ext hinv.symm HEq.rfl

private theorem contMDiffAt_chartFrameE1 {q y₀ : Y} (hy₀ : y₀ ∈ (U.chart q).source) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (chartFrameE1 U q)) y₀ := by
  have hch := (U.chart q).contMDiffOn.contMDiffAt ((U.chart q).open_source.mem_nhds hy₀)
  have hfst : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun y ↦ (U.chart q y).1) y₀ :=
    (ContinuousLinearMap.fst ℝ ℂ ℝ).contDiff.contMDiff.contMDiffAt.comp y₀ hch
  have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y ↦ (1 / 2 : ℝ) * (U.chart q y).1.im) y₀ :=
    contMDiffAt_const.mul (Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp y₀ hfst)
  exact contMDiffAt_tangentBundle_add (contMDiffAt_chartPush U hy₀ (1, 0))
    (contMDiffAt_tangentBundle_smul hc (contMDiffAt_chartPush U hy₀ (0, 1)))

private theorem contMDiffAt_chartFrameE2 {q y₀ : Y} (hy₀ : y₀ ∈ (U.chart q).source) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (chartFrameE2 U q)) y₀ := by
  have hch := (U.chart q).contMDiffOn.contMDiffAt ((U.chart q).open_source.mem_nhds hy₀)
  have hfst : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun y ↦ (U.chart q y).1) y₀ :=
    (ContinuousLinearMap.fst ℝ ℂ ℝ).contDiff.contMDiff.contMDiffAt.comp y₀ hch
  have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y ↦ -(1 / 2 : ℝ) * (U.chart q y).1.re) y₀ :=
    contMDiffAt_const.mul (Complex.reCLM.contDiff.contMDiff.contMDiffAt.comp y₀ hfst)
  exact contMDiffAt_tangentBundle_add (contMDiffAt_chartPush U hy₀ (Complex.I, 0))
    (contMDiffAt_tangentBundle_smul hc (contMDiffAt_chartPush U hy₀ (0, 1)))

/-- Canonical horizontal lift `horizLift1 U f y ∈ ker (α.1 y)` mapping under `df_y` to `1`
whenever `horizDet U f y ≠ 0`. -/
def horizLift1 (f : Y → ℂ) (y : Y) : TangentSpace 𝓘(ℝ, E) y :=
  (horizDet U f y)⁻¹ • ((dX2 U f y).im • chartX1 U y - (dX1 U f y).im • chartX2 U y)

/-- Canonical horizontal lift `horizLift2 U f y ∈ ker (α.1 y)` mapping under `df_y` to `Complex.I`
whenever `horizDet U f y ≠ 0`. -/
def horizLift2 (f : Y → ℂ) (y : Y) : TangentSpace 𝓘(ℝ, E) y :=
  (horizDet U f y)⁻¹ • ((-(dX2 U f y).re) • chartX1 U y + (dX1 U f y).re • chartX2 U y)

theorem alpha_horizLift1 (f : Y → ℂ) (y : Y) :
    α.1 y ![horizLift1 U f y] = 0 := by
  unfold horizLift1
  have h1 := alpha_apply_chartX1 U y
  have h2 := alpha_apply_chartX2 U y
  have hsmul : ∀ (c : ℝ) (v : TangentSpace 𝓘(ℝ, E) y),
      α.1 y ![c • v] = c * α.1 y ![v] := fun c v ↦ by
    have := (α.1 y).map_update_smul ![v] (0 : Fin 1) c v
    have heq : Function.update ![v] (0 : Fin 1) (c • v) = ![c • v] := by
      ext i; fin_cases i; simp
    have heq2 : Function.update ![v] (0 : Fin 1) v = ![v] := by
      ext i; fin_cases i; simp
    rw [heq, heq2] at this
    simpa [smul_eq_mul] using this
  have hsub : ∀ (v w : TangentSpace 𝓘(ℝ, E) y),
      α.1 y ![v - w] = α.1 y ![v] - α.1 y ![w] := fun v w ↦ by
    have := (α.1 y).map_update_sub ![v] (0 : Fin 1) v w
    have h1' : Function.update ![v] (0 : Fin 1) (v - w) = ![v - w] := by
      ext i; fin_cases i; simp
    have h2' : Function.update ![v] (0 : Fin 1) v = ![v] := by
      ext i; fin_cases i; simp
    have h3' : Function.update ![v] (0 : Fin 1) w = ![w] := by
      ext i; fin_cases i; simp
    rwa [h1', h2', h3'] at this
  rw [hsmul, hsub, hsmul, hsmul, h1, h2]
  ring

theorem alpha_horizLift2 (f : Y → ℂ) (y : Y) :
    α.1 y ![horizLift2 U f y] = 0 := by
  unfold horizLift2
  have h1 := alpha_apply_chartX1 U y
  have h2 := alpha_apply_chartX2 U y
  have hsmul : ∀ (c : ℝ) (v : TangentSpace 𝓘(ℝ, E) y),
      α.1 y ![c • v] = c * α.1 y ![v] := fun c v ↦ by
    have := (α.1 y).map_update_smul ![v] (0 : Fin 1) c v
    have heq : Function.update ![v] (0 : Fin 1) (c • v) = ![c • v] := by
      ext i; fin_cases i; simp
    have heq2 : Function.update ![v] (0 : Fin 1) v = ![v] := by
      ext i; fin_cases i; simp
    rw [heq, heq2] at this
    simpa [smul_eq_mul] using this
  have hadd : ∀ (v w : TangentSpace 𝓘(ℝ, E) y),
      α.1 y ![v + w] = α.1 y ![v] + α.1 y ![w] := fun v w ↦ by
    have := (α.1 y).map_update_add ![v] (0 : Fin 1) v w
    have h1' : Function.update ![v] (0 : Fin 1) (v + w) = ![v + w] := by
      ext i; fin_cases i; simp
    have h2' : Function.update ![v] (0 : Fin 1) v = ![v] := by
      ext i; fin_cases i; simp
    have h3' : Function.update ![v] (0 : Fin 1) w = ![w] := by
      ext i; fin_cases i; simp
    rwa [h1', h2', h3'] at this
  rw [hsmul, hadd, hsmul, hsmul, h1, h2]
  ring

theorem mfderiv_horizLift1 {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f)
    {y : Y} (hΔ : horizDet U f y ≠ 0) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f y (horizLift1 U f y) : ℂ) = (1 : ℂ) := by
  unfold horizLift1
  rw [map_smul, map_sub, map_smul, map_smul,
    mfderiv_chartX1 U (hf y), mfderiv_chartX2 U (hf y)]
  change ((horizDet U f y)⁻¹ • ((dX2 U f y).im • dX1 U f y - (dX1 U f y).im • dX2 U f y) : ℂ) = 1
  have hΔ_eq : horizDet U f y = (dX1 U f y).re * (dX2 U f y).im -
      (dX1 U f y).im * (dX2 U f y).re := rfl
  apply Complex.ext
  · simp only [Complex.real_smul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, zero_mul, sub_zero]
    rw [show (dX2 U f y).im * (dX1 U f y).re - (dX1 U f y).im * (dX2 U f y).re =
        horizDet U f y by rw [hΔ_eq]; ring]
    exact inv_mul_cancel₀ hΔ
  · simp only [Complex.real_smul, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_im, zero_mul, add_zero]
    ring

theorem mfderiv_horizLift2 {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f)
    {y : Y} (hΔ : horizDet U f y ≠ 0) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f y (horizLift2 U f y) : ℂ) = Complex.I := by
  unfold horizLift2
  rw [map_smul, map_add, map_smul, map_smul,
    mfderiv_chartX1 U (hf y), mfderiv_chartX2 U (hf y)]
  change ((horizDet U f y)⁻¹ • ((-(dX2 U f y).re) • dX1 U f y + (dX1 U f y).re • dX2 U f y) : ℂ) =
    Complex.I
  have hΔ_eq : horizDet U f y = (dX1 U f y).re * (dX2 U f y).im -
      (dX1 U f y).im * (dX2 U f y).re := rfl
  apply Complex.ext
  · simp only [Complex.real_smul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, zero_mul, sub_zero]
    ring
  · simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_im, zero_mul, add_zero]
    rw [show -(dX2 U f y).re * (dX1 U f y).im + (dX1 U f y).re * (dX2 U f y).im =
        horizDet U f y by rw [hΔ_eq]; ring]
    exact inv_mul_cancel₀ hΔ

private theorem mextDeriv_linear_comb (y : Y) (a₁ a₂ b₁ b₂ : ℝ) :
    mextDeriv α.1 y ![a₁ • chartX1 U y + a₂ • chartX2 U y, b₁ • chartX1 U y + b₂ • chartX2 U y] =
      a₁ * b₂ - a₂ * b₁ := by
  have hbilin : ∀ u v : TangentSpace 𝓘(ℝ, E) y,
      mextDeriv α.1 y ![u, v] = (mextDerivₗ 𝓘(ℝ, E) 1 α).bilinFormAt y u v := fun u v ↦
    SmoothForm.mextDeriv_eq_bilinFormAt α y u v
  have h12 : (mextDerivₗ 𝓘(ℝ, E) 1 α).bilinFormAt y (chartX1 U y) (chartX2 U y) = 1 := by
    rw [← hbilin]; exact mextDeriv_alpha_chartX1_chartX2 U y
  have h11 : (mextDerivₗ 𝓘(ℝ, E) 1 α).bilinFormAt y (chartX1 U y) (chartX1 U y) = 0 := by
    rw [← hbilin]
    exact (mextDeriv α.1 y).map_eq_zero_of_eq ![chartX1 U y, chartX1 U y]
      (i := 0) (j := 1) rfl (by decide)
  have h22 : (mextDerivₗ 𝓘(ℝ, E) 1 α).bilinFormAt y (chartX2 U y) (chartX2 U y) = 0 := by
    rw [← hbilin]
    exact (mextDeriv α.1 y).map_eq_zero_of_eq ![chartX2 U y, chartX2 U y]
      (i := 0) (j := 1) rfl (by decide)
  have h21 : (mextDerivₗ 𝓘(ℝ, E) 1 α).bilinFormAt y (chartX2 U y) (chartX1 U y) = -1 := by
    rw [← hbilin]
    have hsw := (mextDeriv α.1 y).map_swap ![chartX1 U y, chartX2 U y] (i := 0) (j := 1)
      (by decide)
    have hfin : ![chartX1 U y, chartX2 U y] ∘ Equiv.swap (0 : Fin 2) 1 =
        ![chartX2 U y, chartX1 U y] := by ext i; fin_cases i <;> rfl
    rw [hfin] at hsw
    change (mextDeriv α.1 y) ![chartX2 U y, chartX1 U y] =
      -(mextDeriv α.1 y) ![chartX1 U y, chartX2 U y] at hsw
    rw [mextDeriv_alpha_chartX1_chartX2 U y] at hsw
    exact hsw
  rw [hbilin]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, h11, h12, h21, h22]
  ring

theorem mextDeriv_horizLift1_horizLift2 (f : Y → ℂ) {y : Y} (hΔ : horizDet U f y ≠ 0) :
    mextDeriv α.1 y ![horizLift1 U f y, horizLift2 U f y] = (horizDet U f y)⁻¹ := by
  have heq1 : horizLift1 U f y =
      ((horizDet U f y)⁻¹ * (dX2 U f y).im) • chartX1 U y +
        (-((horizDet U f y)⁻¹ * (dX1 U f y).im)) • chartX2 U y := by
    unfold horizLift1
    rw [smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
  have heq2 : horizLift2 U f y =
      (-((horizDet U f y)⁻¹ * (dX2 U f y).re)) • chartX1 U y +
        ((horizDet U f y)⁻¹ * (dX1 U f y).re) • chartX2 U y := by
    unfold horizLift2
    rw [smul_add, smul_smul, smul_smul, mul_neg]
  rw [heq1, heq2, mextDeriv_linear_comb]
  have hΔ_eq : horizDet U f y = (dX1 U f y).re * (dX2 U f y).im -
      (dX1 U f y).im * (dX2 U f y).re := rfl
  have hcalc : (horizDet U f y)⁻¹ * (dX2 U f y).im * ((horizDet U f y)⁻¹ * (dX1 U f y).re) -
      -((horizDet U f y)⁻¹ * (dX1 U f y).im) * -((horizDet U f y)⁻¹ * (dX2 U f y).re) =
      (horizDet U f y)⁻¹ * ((horizDet U f y)⁻¹ * horizDet U f y) := by
    rw [hΔ_eq]; ring
  rw [hcalc, inv_mul_cancel₀ hΔ, mul_one]

private theorem eq_of_mem_ker_alpha_mfderiv_eq {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f)
    {y : Y} (hΔ : horizDet U f y ≠ 0) {w₁ w₂ : TangentSpace 𝓘(ℝ, E) y}
    (hw₁ : α.1 y ![w₁] = 0) (hw₂ : α.1 y ![w₂] = 0)
    (hdf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f y w₁ = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f y w₂) :
    w₁ = w₂ := by
  have hker : α.1 y ![w₁ - w₂] = 0 := by
    have hsub := (α.1 y).map_update_sub ![w₁] (0 : Fin 1) w₁ w₂
    have h1' : Function.update ![w₁] (0 : Fin 1) (w₁ - w₂) = ![w₁ - w₂] := by
      ext i; fin_cases i; simp
    have h2' : Function.update ![w₁] (0 : Fin 1) w₁ = ![w₁] := by
      ext i; fin_cases i; simp
    have h3' : Function.update ![w₁] (0 : Fin 1) w₂ = ![w₂] := by
      ext i; fin_cases i; simp
    rw [h1', h2', h3', hw₁, hw₂, sub_self] at hsub
    exact hsub
  obtain ⟨a, b, hab⟩ := mem_ker_alpha_eq_span_chartX1_chartX2 U y hker
  have hzero : (a • dX1 U f y + b • dX2 U f y : ℂ) = 0 := by
    have := congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f y) hab
    rw [map_sub, hdf, sub_self, map_add, map_smul, map_smul,
      mfderiv_chartX1 U (hf y), mfderiv_chartX2 U (hf y)] at this
    exact this.symm
  have hre : a * (dX1 U f y).re + b * (dX2 U f y).re = 0 := by
    have := congrArg Complex.re hzero
    simpa [Complex.real_smul] using this
  have him : a * (dX1 U f y).im + b * (dX2 U f y).im = 0 := by
    have := congrArg Complex.im hzero
    simpa [Complex.real_smul] using this
  have hΔ_eq : horizDet U f y = (dX1 U f y).re * (dX2 U f y).im -
      (dX1 U f y).im * (dX2 U f y).re := rfl
  have ha0 : a * horizDet U f y = 0 := by
    rw [hΔ_eq]
    calc a * ((dX1 U f y).re * (dX2 U f y).im - (dX1 U f y).im * (dX2 U f y).re)
        = (a * (dX1 U f y).re + b * (dX2 U f y).re) * (dX2 U f y).im -
          (a * (dX1 U f y).im + b * (dX2 U f y).im) * (dX2 U f y).re := by ring
      _ = 0 := by rw [hre, him]; ring
  have hb0 : b * horizDet U f y = 0 := by
    rw [hΔ_eq]
    calc b * ((dX1 U f y).re * (dX2 U f y).im - (dX1 U f y).im * (dX2 U f y).re)
        = (dX1 U f y).re * (a * (dX1 U f y).im + b * (dX2 U f y).im) -
          (dX1 U f y).im * (a * (dX1 U f y).re + b * (dX2 U f y).re) := by ring
      _ = 0 := by rw [hre, him]; ring
  have ha : a = 0 := (mul_eq_zero.mp ha0).resolve_right hΔ
  have hb : b = 0 := (mul_eq_zero.mp hb0).resolve_right hΔ
  rw [ha, hb, zero_smul, zero_smul, add_zero] at hab
  exact sub_eq_zero.mp hab

private theorem cpxOmega_chartFrame_eq_horizDet {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f)
    {q y : Y} (hy : y ∈ (U.chart q).source) :
    cpxOmega (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f y (chartFrameE1 U q y))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f y (chartFrameE2 U q y)) = horizDet U f y := by
  obtain ⟨a₁, a₂, ha⟩ := mem_ker_alpha_eq_span_chartX1_chartX2 U y (alpha_chartFrameE1 U hy)
  obtain ⟨b₁, b₂, hb⟩ := mem_ker_alpha_eq_span_chartX1_chartX2 U y (alpha_chartFrameE2 U hy)
  have hdet1 : a₁ * b₂ - a₂ * b₁ = 1 := by
    have h := mextDeriv_chartFrameE1_chartFrameE2 U hy
    rw [ha, hb, mextDeriv_linear_comb] at h
    exact h
  rw [ha, hb, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    mfderiv_chartX1 U (hf y), mfderiv_chartX2 U (hf y)]
  change cpxOmega (a₁ • dX1 U f y + a₂ • dX2 U f y : ℂ) (b₁ • dX1 U f y + b₂ • dX2 U f y : ℂ) =
    horizDet U f y
  have hΔ_eq : horizDet U f y = (dX1 U f y).re * (dX2 U f y).im -
      (dX1 U f y).im * (dX2 U f y).re := rfl
  rw [hΔ_eq]
  dsimp only [cpxOmega_def]
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  calc (a₁ * (dX1 U f y).re + a₂ * (dX2 U f y).re) *
        (b₁ * (dX1 U f y).im + b₂ * (dX2 U f y).im) -
        (a₁ * (dX1 U f y).im + a₂ * (dX2 U f y).im) *
        (b₁ * (dX1 U f y).re + b₂ * (dX2 U f y).re)
      = (a₁ * b₂ - a₂ * b₁) *
        ((dX1 U f y).re * (dX2 U f y).im - (dX1 U f y).im * (dX2 U f y).re) := by ring
    _ = (dX1 U f y).re * (dX2 U f y).im - (dX1 U f y).im * (dX2 U f y).re := by rw [hdet1, one_mul]

private theorem contMDiffAt_mfderiv_chartPush {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f)
    {q y₀ : Y} (hy₀ : y₀ ∈ (U.chart q).source) (ξ : ℂ × ℝ) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
      (fun y ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f y (chartPush U q ξ y) : ℂ)) y₀ := by
  have hcomp_cd : ContDiffOn ℝ ∞ (f ∘ (U.chart q).symm) (U.chart q).target :=
    (contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (U.chart q).symm.contMDiffOn))
  have hfderiv_at : ContDiffAt ℝ ∞ (fun z ↦ fderiv ℝ (f ∘ (U.chart q).symm) z ξ) (U.chart q y₀) :=
    ((hcomp_cd.contDiffAt ((U.chart q).open_target.mem_nhds
      ((U.chart q).map_source hy₀))).fderiv_right (by simp)).clm_apply contDiffAt_const
  have hch := (U.chart q).contMDiffOn.contMDiffAt ((U.chart q).open_source.mem_nhds hy₀)
  have hAt : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
      (fun y ↦ fderiv ℝ (f ∘ (U.chart q).symm) (U.chart q y) ξ) y₀ :=
    hfderiv_at.contMDiffAt.comp y₀ hch
  refine hAt.congr_of_eventuallyEq ?_
  filter_upwards [(U.chart q).open_source.mem_nhds hy₀] with y hy
  have hinv : (U.chart q).symm (U.chart q y) = y := (U.chart q).left_inv hy
  have hmd1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f ((U.chart q).symm (U.chart q y)) :=
    (hf _).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) (U.chart q).symm (U.chart q y) :=
    ((U.chart q).symm.contMDiffOn.contMDiffAt
      ((U.chart q).open_target.mem_nhds ((U.chart q).map_source hy))).mdifferentiableAt (by simp)
  let ξT : TangentSpace 𝓘(ℝ, ℂ × ℝ) (U.chart q y) := ξ
  have hc := congrArg (fun L ↦ L ξT) (mfderiv_comp (U.chart q y) hmd1 hmd2)
  have hlhs : (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ) (f ∘ (U.chart q).symm) (U.chart q y) ξT : ℂ) =
      fderiv ℝ (f ∘ (U.chart q).symm) (U.chart q y) ξ := by
    rw [mfderiv_eq_fderiv]; rfl
  change (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ) (f ∘ (U.chart q).symm) (U.chart q y) ξT : ℂ) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f ((U.chart q).symm (U.chart q y))
        (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) (U.chart q).symm (U.chart q y) ξT) at hc
  rw [hlhs, hinv] at hc
  exact hc.symm

private theorem contMDiffAt_horizLift {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f)
    {y₀ : Y} (hΔ₀ : horizDet U f y₀ ≠ 0) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (horizLift1 U f)) y₀ ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (horizLift2 U f)) y₀ := by
  let q := y₀
  have hq : y₀ ∈ (U.chart q).source := U.mem_source y₀
  let w1 : Y → ℂ := fun y ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f y (chartFrameE1 U q y)
  let w2 : Y → ℂ := fun y ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f y (chartFrameE2 U q y)
  have hch := (U.chart q).contMDiffOn.contMDiffAt ((U.chart q).open_source.mem_nhds hq)
  have hfst : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun y ↦ (U.chart q y).1) y₀ :=
    (ContinuousLinearMap.fst ℝ ℂ ℝ).contDiff.contMDiff.contMDiffAt.comp y₀ hch
  have hw1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ w1 y₀ := by
    have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y ↦ (1 / 2 : ℝ) * (U.chart q y).1.im) y₀ :=
      contMDiffAt_const.mul (Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp y₀ hfst)
    refine ((contMDiffAt_mfderiv_chartPush U hf hq (1, 0)).add
      (hc.smul (contMDiffAt_mfderiv_chartPush U hf hq (0, 1)))).congr_of_eventuallyEq ?_
    filter_upwards with y
    simp only [w1, chartFrameE1, map_add, map_smul]
    rfl
  have hw2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ w2 y₀ := by
    have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y ↦ -(1 / 2 : ℝ) * (U.chart q y).1.re) y₀ :=
      contMDiffAt_const.mul (Complex.reCLM.contDiff.contMDiff.contMDiffAt.comp y₀ hfst)
    refine ((contMDiffAt_mfderiv_chartPush U hf hq (Complex.I, 0)).add
      (hc.smul (contMDiffAt_mfderiv_chartPush U hf hq (0, 1)))).congr_of_eventuallyEq ?_
    filter_upwards with y
    simp only [w2, chartFrameE2, map_add, map_smul]
    rfl
  have hw1_re : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y ↦ (w1 y).re) y₀ :=
    Complex.reCLM.contDiff.contMDiff.contMDiffAt.comp y₀ hw1
  have hw1_im : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y ↦ (w1 y).im) y₀ :=
    Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp y₀ hw1
  have hw2_re : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y ↦ (w2 y).re) y₀ :=
    Complex.reCLM.contDiff.contMDiff.contMDiffAt.comp y₀ hw2
  have hw2_im : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y ↦ (w2 y).im) y₀ :=
    Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp y₀ hw2
  let det_q : Y → ℝ := fun y ↦ cpxOmega (w1 y) (w2 y)
  have hdet_cd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ det_q y₀ :=
    (hw1_re.mul hw2_im).sub (hw1_im.mul hw2_re)
  have hdet_eq : ∀ y ∈ (U.chart q).source, det_q y = horizDet U f y := fun y hy ↦
    cpxOmega_chartFrame_eq_horizDet U hf hy
  have hdet0 : det_q y₀ ≠ 0 := by rwa [hdet_eq y₀ hq]
  have hdet_inv : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y ↦ (det_q y)⁻¹) y₀ :=
    (contDiffAt_inv ℝ hdet0).contMDiffAt.comp y₀ hdet_cd
  have hdet_open : ∀ᶠ y in 𝓝 y₀, det_q y ≠ 0 :=
    hdet_cd.continuousAt.eventually_ne hdet0
  let loc1 : (y : Y) → TangentSpace 𝓘(ℝ, E) y := fun y ↦
    (det_q y)⁻¹ • ((w2 y).im • chartFrameE1 U q y - (w1 y).im • chartFrameE2 U q y)
  let loc2 : (y : Y) → TangentSpace 𝓘(ℝ, E) y := fun y ↦
    (det_q y)⁻¹ • ((-(w2 y).re) • chartFrameE1 U q y + (w1 y).re • chartFrameE2 U q y)
  have hloc1_cd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% loc1) y₀ :=
    contMDiffAt_tangentBundle_smul hdet_inv
      (contMDiffAt_tangentBundle_sub
        (contMDiffAt_tangentBundle_smul hw2_im (contMDiffAt_chartFrameE1 U hq))
        (contMDiffAt_tangentBundle_smul hw1_im (contMDiffAt_chartFrameE2 U hq)))
  have hloc2_cd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% loc2) y₀ :=
    contMDiffAt_tangentBundle_smul hdet_inv
      (contMDiffAt_tangentBundle_add
        (contMDiffAt_tangentBundle_smul hw2_re.neg (contMDiffAt_chartFrameE1 U hq))
        (contMDiffAt_tangentBundle_smul hw1_re (contMDiffAt_chartFrameE2 U hq)))
  constructor
  · refine hloc1_cd.congr_of_eventuallyEq ?_
    filter_upwards [(U.chart q).open_source.mem_nhds hq, hdet_open] with y hy hdy
    have hΔy : horizDet U f y ≠ 0 := by rwa [← hdet_eq y hy]
    have hker : α.1 y ![loc1 y] = 0 := by
      have hsmul : ∀ (c : ℝ) (v : TangentSpace 𝓘(ℝ, E) y), α.1 y ![c • v] = c * α.1 y ![v] :=
        fun c v ↦ by
          have := (α.1 y).map_update_smul ![v] (0 : Fin 1) c v
          have h1' : Function.update ![v] (0 : Fin 1) (c • v) = ![c • v] := by
            ext i; fin_cases i; simp
          have h2' : Function.update ![v] (0 : Fin 1) v = ![v] := by ext i; fin_cases i; simp
          rw [h1', h2'] at this; simpa [smul_eq_mul] using this
      have hsub : ∀ (v w : TangentSpace 𝓘(ℝ, E) y), α.1 y ![v - w] = α.1 y ![v] - α.1 y ![w] :=
        fun v w ↦ by
          have := (α.1 y).map_update_sub ![v] (0 : Fin 1) v w
          have h1' : Function.update ![v] (0 : Fin 1) (v - w) = ![v - w] := by
            ext i; fin_cases i; simp
          have h2' : Function.update ![v] (0 : Fin 1) v = ![v] := by ext i; fin_cases i; simp
          have h3' : Function.update ![v] (0 : Fin 1) w = ![w] := by ext i; fin_cases i; simp
          rwa [h1', h2', h3'] at this
      dsimp only [loc1]
      rw [hsmul, hsub, hsmul, hsmul, alpha_chartFrameE1 U hy, alpha_chartFrameE2 U hy]
      ring
    have hdf : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f y (loc1 y) : ℂ) = (1 : ℂ) := by
      dsimp only [loc1]
      rw [map_smul, map_sub, map_smul, map_smul]
      change ((det_q y)⁻¹ • ((w2 y).im • w1 y - (w1 y).im • w2 y) : ℂ) = 1
      apply Complex.ext
      · simp only [Complex.real_smul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.one_re, zero_mul, sub_zero]
        rw [show (w2 y).im * (w1 y).re - (w1 y).im * (w2 y).re = det_q y by
            dsimp only [det_q, cpxOmega_def]; ring]
        exact inv_mul_cancel₀ hdy
      · simp only [Complex.real_smul, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.one_im, zero_mul, add_zero]
        ring
    have heq := eq_of_mem_ker_alpha_mfderiv_eq U hf hΔy (alpha_horizLift1 U f y) hker
      ((mfderiv_horizLift1 U hf hΔy).trans hdf.symm)
    exact Bundle.TotalSpace.ext rfl (by simp [heq])
  · refine hloc2_cd.congr_of_eventuallyEq ?_
    filter_upwards [(U.chart q).open_source.mem_nhds hq, hdet_open] with y hy hdy
    have hΔy : horizDet U f y ≠ 0 := by rwa [← hdet_eq y hy]
    have hker : α.1 y ![loc2 y] = 0 := by
      have hsmul : ∀ (c : ℝ) (v : TangentSpace 𝓘(ℝ, E) y), α.1 y ![c • v] = c * α.1 y ![v] :=
        fun c v ↦ by
          have := (α.1 y).map_update_smul ![v] (0 : Fin 1) c v
          have h1' : Function.update ![v] (0 : Fin 1) (c • v) = ![c • v] := by
            ext i; fin_cases i; simp
          have h2' : Function.update ![v] (0 : Fin 1) v = ![v] := by ext i; fin_cases i; simp
          rw [h1', h2'] at this; simpa [smul_eq_mul] using this
      have hadd : ∀ (v w : TangentSpace 𝓘(ℝ, E) y), α.1 y ![v + w] = α.1 y ![v] + α.1 y ![w] :=
        fun v w ↦ by
          have := (α.1 y).map_update_add ![v] (0 : Fin 1) v w
          have h1' : Function.update ![v] (0 : Fin 1) (v + w) = ![v + w] := by
            ext i; fin_cases i; simp
          have h2' : Function.update ![v] (0 : Fin 1) v = ![v] := by ext i; fin_cases i; simp
          have h3' : Function.update ![v] (0 : Fin 1) w = ![w] := by ext i; fin_cases i; simp
          rwa [h1', h2', h3'] at this
      dsimp only [loc2]
      rw [hsmul, hadd, hsmul, hsmul, alpha_chartFrameE1 U hy, alpha_chartFrameE2 U hy]
      ring
    have hdf : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f y (loc2 y) : ℂ) = Complex.I := by
      dsimp only [loc2]
      rw [map_smul, map_add, map_smul, map_smul]
      change ((det_q y)⁻¹ • ((-(w2 y).re) • w1 y + (w1 y).re • w2 y) : ℂ) = Complex.I
      apply Complex.ext
      · simp only [Complex.real_smul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, zero_mul, sub_zero]
        ring
      · simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_im, zero_mul, add_zero]
        rw [show -(w2 y).re * (w1 y).im + (w1 y).re * (w2 y).im = det_q y by
            dsimp only [det_q, cpxOmega_def]; ring]
        exact inv_mul_cancel₀ hdy
    have heq := eq_of_mem_ker_alpha_mfderiv_eq U hf hΔy (alpha_horizLift2 U f y) hker
      ((mfderiv_horizLift2 U hf hΔy).trans hdf.symm)
    exact Bundle.TotalSpace.ext rfl (by simp [heq])

/-- Global smooth cutoff horizontal vector field equal to `horizLift1` on `{‖f‖ ≤ c₀ / 4}`. -/
private def collarField1 (c₀ : ℝ) (f : Y → ℂ) (y : Y) : TangentSpace 𝓘(ℝ, E) y :=
  if ‖f y‖ < c₀ then collarChi (‖f y‖ ^ 2 / (c₀ / 2) ^ 2) • horizLift1 U f y else 0

/-- Global smooth cutoff horizontal vector field equal to `horizLift2` on `{‖f‖ ≤ c₀ / 4}`. -/
private def collarField2 (c₀ : ℝ) (f : Y → ℂ) (y : Y) : TangentSpace 𝓘(ℝ, E) y :=
  if ‖f y‖ < c₀ then collarChi (‖f y‖ ^ 2 / (c₀ / 2) ^ 2) • horizLift2 U f y else 0

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Y] in
private theorem contMDiff_collarCut {c₀ : ℝ} {f : Y → ℂ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y ↦ collarChi (‖f y‖ ^ 2 / (c₀ / 2) ^ 2)) := by
  have hnormsq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y ↦ ‖f y‖ ^ 2) := by
    have hre : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y ↦ (f y).re) :=
      Complex.reCLM.contDiff.contMDiff.comp hf
    have him : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y ↦ (f y).im) :=
      Complex.imCLM.contDiff.contMDiff.comp hf
    have heq : (fun y ↦ ‖f y‖ ^ 2) = fun y ↦ (f y).re ^ 2 + (f y).im ^ 2 := by
      funext y; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [heq]
    exact (hre.pow 2).add (him.pow 2)
  exact contDiff_collarChi.contMDiff.comp (hnormsq.div_const _)

private theorem contMDiff_collarFields {c₀ : ℝ} {f : Y → ℂ} (hc₀ : 0 < c₀)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f)
    (hΔ : ∀ y : Y, ‖f y‖ < c₀ → 0 < horizDet U f y) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (collarField1 U c₀ f)) ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (collarField2 U c₀ f)) := by
  have hcut := contMDiff_collarCut (c₀ := c₀) hf
  have hδ_pos : 0 < c₀ / 2 := by linarith
  constructor <;> intro y₀
  · by_cases hlt : ‖f y₀‖ < c₀
    · have hopen : IsOpen {y : Y | ‖f y‖ < c₀} := isOpen_lt hf.continuous.norm continuous_const
      have hsm := contMDiffAt_tangentBundle_smul (hcut y₀)
        (contMDiffAt_horizLift U hf (hΔ y₀ hlt).ne').1
      refine hsm.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hlt] with y hy
      exact Bundle.TotalSpace.ext rfl (by simp [collarField1, hy])
    · have hgt : c₀ / 2 < ‖f y₀‖ := by linarith [not_lt.mp hlt]
      have hopen : IsOpen {y : Y | c₀ / 2 < ‖f y‖} := isOpen_lt continuous_const hf.continuous.norm
      have hz : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
          (fun y : Y ↦ Bundle.TotalSpace.mk' E y (0 : TangentSpace 𝓘(ℝ, E) y)) y₀ :=
        contMDiff_tangentBundle_mk_zero contMDiff_id y₀
      refine hz.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hgt] with y hy
      have hge1 : 1 ≤ ‖f y‖ ^ 2 / (c₀ / 2) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hδ_pos), one_mul]
        exact pow_le_pow_left₀ hδ_pos.le (le_of_lt hy) 2
      exact Bundle.TotalSpace.ext rfl (by simp [collarField1, collarChi_eq_zero hge1])
  · by_cases hlt : ‖f y₀‖ < c₀
    · have hopen : IsOpen {y : Y | ‖f y‖ < c₀} := isOpen_lt hf.continuous.norm continuous_const
      have hsm := contMDiffAt_tangentBundle_smul (hcut y₀)
        (contMDiffAt_horizLift U hf (hΔ y₀ hlt).ne').2
      refine hsm.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hlt] with y hy
      exact Bundle.TotalSpace.ext rfl (by simp [collarField2, hy])
    · have hgt : c₀ / 2 < ‖f y₀‖ := by linarith [not_lt.mp hlt]
      have hopen : IsOpen {y : Y | c₀ / 2 < ‖f y‖} := isOpen_lt continuous_const hf.continuous.norm
      have hz : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
          (fun y : Y ↦ Bundle.TotalSpace.mk' E y (0 : TangentSpace 𝓘(ℝ, E) y)) y₀ :=
        contMDiff_tangentBundle_mk_zero contMDiff_id y₀
      refine hz.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hgt] with y hy
      have hge1 : 1 ≤ ‖f y‖ ^ 2 / (c₀ / 2) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hδ_pos), one_mul]
        exact pow_le_pow_left₀ hδ_pos.le (le_of_lt hy) 2
      exact Bundle.TotalSpace.ext rfl (by simp [collarField2, collarChi_eq_zero hge1])

private theorem collarField1_eq_of_norm_lt {c₀ : ℝ} {f : Y → ℂ} (hc₀ : 0 < c₀)
    {y : Y} (hy : ‖f y‖ < c₀ / 4) :
    collarField1 U c₀ f y = horizLift1 U f y := by
  have hlt : ‖f y‖ < c₀ := by linarith
  have hle : ‖f y‖ ^ 2 / (c₀ / 2) ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < c₀ / 2))]
    have hsq : ‖f y‖ ^ 2 ≤ (c₀ / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy.le 2
    nlinarith
  simp [collarField1, hlt, collarChi_eq_one hle]

private theorem collarField2_eq_of_norm_lt {c₀ : ℝ} {f : Y → ℂ} (hc₀ : 0 < c₀)
    {y : Y} (hy : ‖f y‖ < c₀ / 4) :
    collarField2 U c₀ f y = horizLift2 U f y := by
  have hlt : ‖f y‖ < c₀ := by linarith
  have hle : ‖f y‖ ^ 2 / (c₀ / 2) ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < c₀ / 2))]
    have hsq : ‖f y‖ ^ 2 ≤ (c₀ / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy.le 2
    nlinarith
  simp [collarField2, hlt, collarChi_eq_one hle]

end HorizontalLifts

section FlowDisplacement

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y] [T2Space Y]

/-- Complex translation along a global flow: if `df(V) = v₀` (with `‖v₀‖ = 1`) on `{‖f‖ < R}`,
then `f (Φ t x) = f x + (t : ℂ) * v₀` whenever `‖f x‖ + |t| < R`. -/
private theorem apply_globalFlow_complex_add
    {V : (y : Y) → TangentSpace 𝓘(ℝ, E) y}
    (hV1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% V))
    (hcomp : IsCompleteVectorField V)
    {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f)
    {R : ℝ} {v₀ : ℂ} (hv₀ : ‖v₀‖ = 1)
    (hdfV : ∀ y : Y, ‖f y‖ < R → (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f y (V y) : ℂ) = v₀)
    {x : Y} {t : ℝ} (hxt : ‖f x‖ + |t| < R) :
    f (globalFlow V hV1 hcomp t x) = f x + (t : ℂ) * v₀ := by
  let sgn : ℝ := if 0 ≤ t then 1 else -1
  have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> simp
  have hsgn_mul : sgn * |t| = t := by
    dsimp only [sgn]
    split_ifs with ht
    · rw [one_mul, abs_of_nonneg ht]
    · rw [abs_of_neg (not_le.mp ht)]; ring
  let γ : ℝ → Y := fun u ↦ globalFlow V hV1 hcomp (sgn * u) x
  have hγ_cont : Continuous γ :=
    (globalFlow V hV1 hcomp).continuous (continuous_const.mul continuous_id) continuous_const
  let S : Set ℝ := {u : ℝ | f (γ u) = f x + ((sgn * u : ℝ) : ℂ) * v₀}
  have hS_closed : IsClosed S := isClosed_eq (hf.continuous.comp hγ_cont)
    (continuous_const.add ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)).mul continuous_const))
  suffices hsub : Icc 0 |t| ⊆ S by
    have := hsub ⟨abs_nonneg t, le_rfl⟩
    simpa only [S, γ, mem_ofPred_eq, hsgn_mul] using this
  refine (hS_closed.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin ?_ ?_
  · simp only [S, γ, mem_ofPred_eq, mul_zero, Flow.map_zero_apply, Complex.ofReal_zero, zero_mul,
      add_zero]
  rintro u ⟨hu, hu0, hut⟩
  have hu' : f (γ u) = f x + ((sgn * u : ℝ) : ℂ) * v₀ := hu
  have hnorm_u : ‖f (γ u)‖ < R := by
    rw [hu']
    calc ‖f x + ((sgn * u : ℝ) : ℂ) * v₀‖
        ≤ ‖f x‖ + ‖((sgn * u : ℝ) : ℂ) * v₀‖ := norm_add_le _ _
      _ = ‖f x‖ + |sgn * u| * ‖v₀‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = ‖f x‖ + u := by
          rw [abs_mul, hsgn_abs, one_mul, abs_of_nonneg hu0, hv₀, mul_one]
      _ ≤ ‖f x‖ + |t| := by linarith
      _ < R := hxt
  have hopen : IsOpen {y : Y | ‖f y‖ < R} := isOpen_lt hf.continuous.norm continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hopen.preimage hγ_cont) u hnorm_u
  have hderiv : ∀ s ∈ Metric.ball u ε,
      HasDerivAt (fun w : ℝ ↦ f (γ w) - ((sgn * w : ℝ) : ℂ) * v₀) 0 s := by
    intro s hs
    have hsU : ‖f (γ s)‖ < R := hball hs
    have hmd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f (globalFlow V hV1 hcomp (sgn * s) x) :=
      (hf _).mdifferentiableAt (by simp)
    have hd1 : HasDerivAt (fun r : ℝ ↦ f (globalFlow V hV1 hcomp r x))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f (γ s) (V (γ s)) : ℂ) (sgn * s) := by
      have h := Manifold.hasDerivAt_comp_curve hmd
        (isMIntegralCurve_globalFlow hV1 hcomp x (sgn * s))
      simpa only [Function.comp_def, mvfderiv_apply_eq_mfderiv_apply] using h
    rw [hdfV (γ s) hsU] at hd1
    have hd_lin : HasDerivAt (fun w : ℝ ↦ sgn * w) sgn s := by
      simpa using (hasDerivAt_id' s).const_mul sgn
    have hd_comp : HasDerivAt (fun w : ℝ ↦ f (γ w)) (sgn • v₀) s := by
      have := hd1.scomp s hd_lin
      simpa only [Function.comp_def, γ] using this
    have hd_sub : HasDerivAt (fun w : ℝ ↦ ((sgn * w : ℝ) : ℂ) * v₀) (sgn • v₀) s := by
      have h1 : HasDerivAt (fun w : ℝ ↦ ((sgn * w : ℝ) : ℂ)) (sgn : ℂ) s :=
        hd_lin.ofReal_comp
      have h2 := h1.mul_const v₀
      simpa [Complex.real_smul] using h2
    have hdiff := hd_comp.sub hd_sub
    rw [sub_self] at hdiff
    exact hdiff
  have hconst : ∀ s ∈ Metric.ball u ε,
      f (γ s) - ((sgn * s : ℝ) : ℂ) * v₀ = f (γ u) - ((sgn * u : ℝ) : ℂ) * v₀ := fun s hs ↦
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball u ε).isPreconnected
      (fun w hw ↦ (hderiv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hderiv w hw).deriv) hs (Metric.mem_ball_self hε)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds u hε)] with s hs
  have hcs := hconst s hs
  rw [hu', add_sub_cancel_right] at hcs
  exact eq_add_of_sub_eq hcs

end FlowDisplacement

section CollarConstruction

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {α : SmoothForm 𝓘(ℝ, E) Y ℝ 1} (U : UniformContactAtlas α)

/-- **Two-flow radial binding collar and normal-disk `dβ`-positivity**:
given a smooth section `f : Y → ℂ` with `horizDet U f > 0` on `{‖f‖ < c₀}`, a positive conformal
factor `g`, and a nonempty compact boundaryless codimension-two smoothly embedded submanifold
`i_B : B → Y` contained in `f⁻¹(0)`, there exist `r > 0` and a smooth partial diffeomorphism `ψ`
forming an `IsOpenBookCollar` for `(i_B, pageProj f)` whose oriented normal-disk `(∂_x, ∂_y)`
pairs strictly positively with `d(g • α)` at every binding point `b : B`. -/
theorem exists_openBookCollar_and_normal_pos
    [CompactSpace Y] [T2Space Y]
    {F H' B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B] [BoundarylessManifold J B]
    [CompactSpace B] [Nonempty B]
    {c₀ : ℝ} {f : Y → ℂ} {g : C^∞⟮𝓘(ℝ, E), Y; ℝ⟯} {i_B : B → Y}
    (hc₀ : 0 < c₀)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f)
    (hg_pos : ∀ y : Y, 0 < g y)
    (hΔ : ∀ y : Y, ‖f y‖ < c₀ → 0 < horizDet U f y)
    (hi_B : IsSmoothEmbedding J 𝓘(ℝ, E) ∞ i_B)
    (hdim : Module.finrank ℝ F + 2 = Module.finrank ℝ E)
    (hzero : ∀ b : B, f (i_B b) = 0) :
    ∃ (r : ℝ) (ψ : PartialDiffeomorph (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B × ℂ) Y ∞),
      _root_.Contact.IsOpenBookCollar J 𝓘(ℝ, E) i_B (pageProj f) r ψ ∧
      ∀ b : B, 0 < mextDeriv (SmoothForm.funSMulₗ g α).1 (i_B b)
        ![mfderiv (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) ψ (b, 0) ((0 : TangentSpace J b), (1 : ℂ)),
          mfderiv (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) ψ (b, 0) ((0 : TangentSpace J b), Complex.I)] := by
  have hV_cd := contMDiff_collarFields U hc₀ hf hΔ
  let V₁ := collarField1 U c₀ f
  let V₂ := collarField2 U c₀ f
  have hV₁1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% V₁) := hV_cd.1.of_le (by simp)
  have hV₂1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% V₂) := hV_cd.2.of_le (by simp)
  have hcomp₁ : IsCompleteVectorField V₁ := isCompleteVectorField_of_compactSpace hV₁1
  have hcomp₂ : IsCompleteVectorField V₂ := isCompleteVectorField_of_compactSpace hV₂1
  let Φ₁ := globalFlow V₁ hV₁1 hcomp₁
  let Φ₂ := globalFlow V₂ hV₂1 hcomp₂
  have hΦ₁_cd : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (Function.uncurry Φ₁) :=
    contMDiff_globalFlow_uncurry hcomp₁ (n := ⊤) le_top hV_cd.1
  have hΦ₂_cd : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (Function.uncurry Φ₂) :=
    contMDiff_globalFlow_uncurry hcomp₂ (n := ⊤) le_top hV_cd.2
  let ψ₀ : B × ℂ → Y := fun p ↦ Φ₂ p.2.im (Φ₁ p.2.re (i_B p.1))
  have hψ₀_cd : ContMDiff (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) ∞ ψ₀ := by
    have hre : ContMDiff (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ) ∞ (fun p : B × ℂ ↦ p.2.re) :=
      Complex.reCLM.contDiff.contMDiff.comp contMDiff_snd
    have him : ContMDiff (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ) ∞ (fun p : B × ℂ ↦ p.2.im) :=
      Complex.imCLM.contDiff.contMDiff.comp contMDiff_snd
    have hi : ContMDiff (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) ∞ (fun p : B × ℂ ↦ i_B p.1) :=
      hi_B.contMDiff.comp contMDiff_fst
    have h1 : ContMDiff (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) ∞ (fun p : B × ℂ ↦ Φ₁ p.2.re (i_B p.1)) :=
      hΦ₁_cd.comp (hre.prodMk hi)
    exact hΦ₂_cd.comp (him.prodMk h1)
  have hψ₀_zero : ∀ b : B, ψ₀ (b, 0) = i_B b := fun b ↦ by
    simp [ψ₀, Φ₁, Φ₂]
  have hdfV₁ : ∀ y : Y, ‖f y‖ < c₀ / 4 → (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f y (V₁ y) : ℂ) = (1 : ℂ) :=
    fun y hy ↦ by
      dsimp only [V₁]
      rw [collarField1_eq_of_norm_lt U hc₀ hy]
      exact mfderiv_horizLift1 U hf (hΔ y (by linarith)).ne'
  have hdfV₂ : ∀ y : Y, ‖f y‖ < c₀ / 4 → (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f y (V₂ y) : ℂ) = Complex.I :=
    fun y hy ↦ by
      dsimp only [V₂]
      rw [collarField2_eq_of_norm_lt U hc₀ hy]
      exact mfderiv_horizLift2 U hf (hΔ y (by linarith)).ne'
  have hf_ψ₀ : ∀ (b : B) (w : ℂ), ‖w‖ < c₀ / 8 → f (ψ₀ (b, w)) = w := by
    intro b w hw
    have hre_lt : |w.re| < c₀ / 8 := (Complex.abs_re_le_norm w).trans_lt hw
    have him_lt : |w.im| < c₀ / 8 := (Complex.abs_im_le_norm w).trans_lt hw
    have h1 : f (Φ₁ w.re (i_B b)) = (w.re : ℂ) := by
      have := apply_globalFlow_complex_add hV₁1 hcomp₁ hf (R := c₀ / 4) (v₀ := 1) norm_one hdfV₁
        (x := i_B b) (t := w.re) (by rw [hzero b, norm_zero, zero_add]; linarith)
      simpa [hzero b, Φ₁] using this
    have h2 : f (Φ₂ w.im (Φ₁ w.re (i_B b))) = (w.re : ℂ) + (w.im : ℂ) * Complex.I := by
      have hnorm1 : ‖f (Φ₁ w.re (i_B b))‖ + |w.im| < c₀ / 4 := by
        rw [h1, Complex.norm_real, Real.norm_eq_abs]; linarith
      have := apply_globalFlow_complex_add hV₂1 hcomp₂ hf (R := c₀ / 4) (v₀ := Complex.I)
        Complex.norm_I hdfV₂ (x := Φ₁ w.re (i_B b)) (t := w.im) hnorm1
      simpa [h1, Φ₂] using this
    simpa [ψ₀, Complex.re_add_im] using h2
  let oneR : TangentSpace 𝓘(ℝ) (0 : ℝ) := (1 : ℝ)
  -- Compute the differential of `ψ₀` at `(b, 0)` along `(u, 0)`, `(0, 1)`, and `(0, I)`.
  have hd_B : ∀ (b : B) (u : TangentSpace J b),
      mfderiv (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) ψ₀ (b, 0) ((u : TangentSpace J b), (0 : ℂ)) =
        mfderiv J 𝓘(ℝ, E) i_B b u := by
    intro b u
    let ιB : B → B × ℂ := fun b' ↦ (b', 0)
    have hιB_cd : ContMDiff J (J.prod 𝓘(ℝ, ℂ)) ∞ ιB := contMDiff_id.prodMk contMDiff_const
    have hcomp_eq : ψ₀ ∘ ιB = i_B := funext hψ₀_zero
    have hch : mfderiv J 𝓘(ℝ, E) (ψ₀ ∘ ιB) b u =
        mfderiv (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) ψ₀ (b, 0) (mfderiv J (J.prod 𝓘(ℝ, ℂ)) ιB b u) :=
      congrArg (fun L ↦ L u) (mfderiv_comp b ((hψ₀_cd (b, 0)).mdifferentiableAt (by simp))
        ((hιB_cd b).mdifferentiableAt (by simp)))
    have hιB_d : mfderiv J (J.prod 𝓘(ℝ, ℂ)) ιB b u = ((u : TangentSpace J b), (0 : ℂ)) := by
      have hmd1 : MDifferentiableAt J J id b := mdifferentiableAt_id
      have hmd2 : MDifferentiableAt J 𝓘(ℝ, ℂ) (fun _ : B ↦ (0 : ℂ)) b := mdifferentiableAt_const
      have h := mfderiv_prodMk hmd1 hmd2
      have hu := congrArg (fun L ↦ L u) h
      simp only [mfderiv_id, mfderiv_const] at hu
      exact hu
    rw [hιB_d] at hch
    have hleft : mfderiv J 𝓘(ℝ, E) (ψ₀ ∘ ιB) b u = mfderiv J 𝓘(ℝ, E) i_B b u := by
      rw [hcomp_eq]
    exact hch.symm.trans hleft
  have hd_1 : ∀ b : B,
      mfderiv (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) ψ₀ (b, 0) ((0 : TangentSpace J b), (1 : ℂ)) =
        horizLift1 U f (i_B b) := by
    intro b
    let γ₁ : ℝ → B × ℂ := fun t ↦ (b, (t : ℂ))
    have hγ₁0 : γ₁ 0 = (b, 0) := by simp [γ₁]
    have hγ₁_cd : ContMDiff 𝓘(ℝ) (J.prod 𝓘(ℝ, ℂ)) ∞ γ₁ :=
      contMDiff_const.prodMk Complex.ofRealCLM.contDiff.contMDiff
    have hcomp_eq : ψ₀ ∘ γ₁ = fun t ↦ Φ₁ t (i_B b) := by
      funext t; simp [ψ₀, γ₁, Φ₂]
    have hch : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (ψ₀ ∘ γ₁) 0 oneR =
        mfderiv (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) ψ₀ (γ₁ 0)
          (mfderiv 𝓘(ℝ) (J.prod 𝓘(ℝ, ℂ)) γ₁ 0 oneR) :=
      congrArg (fun L ↦ L oneR) (mfderiv_comp (0 : ℝ)
        ((hψ₀_cd (γ₁ 0)).mdifferentiableAt (by simp)) ((hγ₁_cd 0).mdifferentiableAt (by simp)))
    have hγ₁_d : mfderiv 𝓘(ℝ) (J.prod 𝓘(ℝ, ℂ)) γ₁ 0 oneR =
        ((0 : TangentSpace J b), (1 : ℂ)) := by
      have hmd1 : MDifferentiableAt 𝓘(ℝ) J (fun _ : ℝ ↦ b) 0 := mdifferentiableAt_const
      have hmd2 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ ↦ (t : ℂ)) 0 :=
        ((Complex.ofRealCLM.contDiff (n := ∞)).contMDiff 0).mdifferentiableAt (by simp)
      have h := congrArg (fun L ↦ L oneR) (mfderiv_prodMk hmd1 hmd2)
      have hre : (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ ↦ (t : ℂ)) 0 oneR : ℂ) = (1 : ℂ) := by
        rw [mfderiv_eq_fderiv]
        exact congrArg (fun L ↦ L (1 : ℝ)) Complex.ofRealCLM.fderiv
      simp only [mfderiv_const] at h
      change mfderiv 𝓘(ℝ) (J.prod 𝓘(ℝ, ℂ)) γ₁ 0 oneR =
        ((0 : TangentSpace J b), mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ ↦ (t : ℂ)) 0 oneR) at h
      rw [h]
      exact Prod.ext rfl hre
    have hcurve : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun t ↦ Φ₁ t (i_B b)) 0 oneR = V₁ (i_B b) := by
      have h := congrArg (fun L ↦ L oneR)
        (isMIntegralCurve_globalFlow hV₁1 hcomp₁ (i_B b) 0).mfderiv
      change mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun t ↦ Φ₁ t (i_B b)) 0 oneR =
        (1 : ℝ) • V₁ (Φ₁ 0 (i_B b)) at h
      rwa [one_smul, Φ₁.map_zero] at h
    rw [hγ₁_d] at hch
    have hleft : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (ψ₀ ∘ γ₁) 0 oneR = V₁ (i_B b) := by
      rw [hcomp_eq]; exact hcurve
    have hV1_eq : V₁ (i_B b) = horizLift1 U f (i_B b) :=
      collarField1_eq_of_norm_lt U hc₀ (by rw [hzero b, norm_zero]; positivity)
    have hch' : mfderiv (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) ψ₀ (b, 0) ((0 : TangentSpace J b), (1 : ℂ)) =
        V₁ (i_B b) := by
      let F : B × ℂ → E := fun p ↦
        mfderiv (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) ψ₀ p ((0 : TangentSpace J b), (1 : ℂ))
      exact (congrArg F hγ₁0).symm.trans (hch.symm.trans hleft)
    exact hch'.trans hV1_eq
  have hd_I : ∀ b : B,
      mfderiv (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) ψ₀ (b, 0) ((0 : TangentSpace J b), Complex.I) =
        horizLift2 U f (i_B b) := by
    intro b
    let L_I : ℝ →L[ℝ] ℂ := (1 : ℝ →L[ℝ] ℝ).smulRight Complex.I
    have hL_eq : (fun s : ℝ ↦ (s : ℂ) * Complex.I) = ⇑L_I := by
      funext s; simp [L_I, Complex.real_smul]
    let γ₂ : ℝ → B × ℂ := fun s ↦ (b, L_I s)
    have hγ₂0 : γ₂ 0 = (b, 0) := by simp [γ₂]
    have hγ₂_cd : ContMDiff 𝓘(ℝ) (J.prod 𝓘(ℝ, ℂ)) ∞ γ₂ :=
      contMDiff_const.prodMk L_I.contDiff.contMDiff
    have hcomp_eq : ψ₀ ∘ γ₂ = fun s ↦ Φ₂ s (i_B b) := by
      funext s
      have hLs : L_I s = (s : ℂ) * Complex.I := (congrFun hL_eq s).symm
      simp [ψ₀, γ₂, hLs, Φ₁]
    have hch : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (ψ₀ ∘ γ₂) 0 oneR =
        mfderiv (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) ψ₀ (γ₂ 0)
          (mfderiv 𝓘(ℝ) (J.prod 𝓘(ℝ, ℂ)) γ₂ 0 oneR) :=
      congrArg (fun L ↦ L oneR) (mfderiv_comp (0 : ℝ)
        ((hψ₀_cd (γ₂ 0)).mdifferentiableAt (by simp)) ((hγ₂_cd 0).mdifferentiableAt (by simp)))
    have hγ₂_d : mfderiv 𝓘(ℝ) (J.prod 𝓘(ℝ, ℂ)) γ₂ 0 oneR =
        ((0 : TangentSpace J b), Complex.I) := by
      have hmd1 : MDifferentiableAt 𝓘(ℝ) J (fun _ : ℝ ↦ b) 0 := mdifferentiableAt_const
      have hmd2 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (⇑L_I) 0 :=
        ((L_I.contDiff (n := ∞)).contMDiff 0).mdifferentiableAt (by simp)
      have h := congrArg (fun L ↦ L oneR) (mfderiv_prodMk hmd1 hmd2)
      have him : (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (⇑L_I) 0 oneR : ℂ) = Complex.I := by
        rw [mfderiv_eq_fderiv]
        change fderiv ℝ (⇑L_I) 0 (1 : ℝ) = Complex.I
        rw [L_I.fderiv]
        simp [L_I]
      simp only [mfderiv_const] at h
      change mfderiv 𝓘(ℝ) (J.prod 𝓘(ℝ, ℂ)) γ₂ 0 oneR =
        ((0 : TangentSpace J b), mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (⇑L_I) 0 oneR) at h
      rw [h]
      exact Prod.ext rfl him
    have hcurve : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun s ↦ Φ₂ s (i_B b)) 0 oneR = V₂ (i_B b) := by
      have h := congrArg (fun L ↦ L oneR)
        (isMIntegralCurve_globalFlow hV₂1 hcomp₂ (i_B b) 0).mfderiv
      change mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun s ↦ Φ₂ s (i_B b)) 0 oneR =
        (1 : ℝ) • V₂ (Φ₂ 0 (i_B b)) at h
      rwa [one_smul, Φ₂.map_zero] at h
    rw [hγ₂_d] at hch
    have hleft : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (ψ₀ ∘ γ₂) 0 oneR = V₂ (i_B b) := by
      rw [hcomp_eq]; exact hcurve
    have hV2_eq : V₂ (i_B b) = horizLift2 U f (i_B b) :=
      collarField2_eq_of_norm_lt U hc₀ (by rw [hzero b, norm_zero]; positivity)
    have hch' : mfderiv (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) ψ₀ (b, 0) ((0 : TangentSpace J b), Complex.I) =
        V₂ (i_B b) := by
      let F : B × ℂ → E := fun p ↦
        mfderiv (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) ψ₀ p ((0 : TangentSpace J b), Complex.I)
      exact (congrArg F hγ₂0).symm.trans (hch.symm.trans hleft)
    exact hch'.trans hV2_eq
  -- Show `ψ₀` is a `C^∞` local diffeomorphism at every `(b, 0)`.
  have hlocal_zero : ∀ p ∈ (Set.univ : Set B) ×ˢ ({(0 : ℂ)} : Set ℂ),
      IsLocalDiffeomorphAt (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) ∞ ψ₀ p := by
    rintro ⟨b, w⟩ ⟨-, hw⟩
    rw [mem_singleton_iff] at hw
    subst hw
    have hdim_prod : Module.finrank ℝ (F × ℂ) = Module.finrank ℝ E := by
      rw [Module.finrank_prod, Complex.finrank_real_complex, hdim]
    refine isLocalDiffeomorphAt_of_injective_mfderiv hψ₀_cd.contMDiffOn isOpen_univ (mem_univ _)
      (BoundarylessManifold.isInteriorPoint (I := J.prod 𝓘(ℝ, ℂ)) (x := (b, 0))) (by simp) ?_
      hdim_prod
    have hinj : Injective (mfderiv (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) ψ₀ (b, 0)) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨u, v⟩ huv
      let p1 : TangentSpace (J.prod 𝓘(ℝ, ℂ)) (b, (0 : ℂ)) := ((u : TangentSpace J b), (0 : ℂ))
      let p2 : TangentSpace (J.prod 𝓘(ℝ, ℂ)) (b, (0 : ℂ)) := ((0 : TangentSpace J b), (1 : ℂ))
      let p3 : TangentSpace (J.prod 𝓘(ℝ, ℂ)) (b, (0 : ℂ)) := ((0 : TangentSpace J b), Complex.I)
      have hsplit : ((u, v) : TangentSpace (J.prod 𝓘(ℝ, ℂ)) (b, (0 : ℂ))) =
          p1 + v.re • p2 + v.im • p3 := by
        apply Prod.ext
        · change u = u + v.re • (0 : F) + v.im • (0 : F); simp
        · change v = 0 + v.re • (1 : ℂ) + v.im • Complex.I
          simp only [zero_add, Complex.real_smul, mul_one]
          exact (Complex.re_add_im v).symm
      have huv' : mfderiv (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) ψ₀ (b, (0 : ℂ))
          (p1 + v.re • p2 + v.im • p3) = 0 := by
        rw [← hsplit]; exact huv
      rw [map_add, map_add, map_smul, map_smul, hd_B b u, hd_1 b, hd_I b] at huv'
      have huv_i : (mfderiv J 𝓘(ℝ, E) i_B b u + v.re • horizLift1 U f (i_B b) +
          v.im • horizLift2 U f (i_B b) : TangentSpace 𝓘(ℝ, E) (i_B b)) = 0 := huv'
      have hΔb : horizDet U f (i_B b) ≠ 0 :=
        (hΔ (i_B b) (by rw [hzero b, norm_zero]; exact hc₀)).ne'
      have hfi_zero :
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f (i_B b) (mfderiv J 𝓘(ℝ, E) i_B b u) : ℂ) = 0 := by
        have hcomp : f ∘ i_B = fun _ : B ↦ (0 : ℂ) := funext hzero
        have hch := congrArg (fun L ↦ L (u : TangentSpace J b)) (mfderiv_comp b
          ((hf (i_B b)).mdifferentiableAt (by simp))
          ((hi_B.contMDiff b).mdifferentiableAt (by simp)))
        rw [hcomp, mfderiv_const] at hch
        change (0 : ℂ) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f (i_B b) (mfderiv J 𝓘(ℝ, E) i_B b u) at hch
        exact hch.symm
      have hv_zero : v = 0 := by
        have happly := congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f (i_B b)) huv_i
        rw [map_zero, map_add, map_add, map_smul, map_smul, hfi_zero, zero_add,
          mfderiv_horizLift1 U hf hΔb, mfderiv_horizLift2 U hf hΔb] at happly
        have hv_eq : (v.re • (1 : ℂ) + v.im • Complex.I : ℂ) = v := by
          simp only [Complex.real_smul, mul_one, Complex.re_add_im]
        change (v.re • (1 : ℂ) + v.im • Complex.I : ℂ) = 0 at happly
        rwa [hv_eq] at happly
      rw [hv_zero, Complex.zero_re, Complex.zero_im, zero_smul, zero_smul,
        add_zero, add_zero] at huv_i
      have hu_zero : u = 0 := by
        have hinjB := hi_B.isImmersion.mfderiv_injective (by simp) b
        exact hinjB (huv_i.trans (map_zero _).symm)
      exact Prod.ext hu_zero hv_zero
    exact hinj
  have hinj_zero : InjOn ψ₀ ((Set.univ : Set B) ×ˢ ({(0 : ℂ)} : Set ℂ)) := by
    rintro ⟨b₁, w₁⟩ ⟨-, hw₁⟩ ⟨b₂, w₂⟩ ⟨-, hw₂⟩ hEq
    rw [mem_singleton_iff] at hw₁ hw₂
    subst hw₁; subst hw₂
    rw [hψ₀_zero b₁, hψ₀_zero b₂] at hEq
    exact Prod.ext (hi_B.isEmbedding.injective hEq) rfl
  obtain ⟨W, hW_open, hW_sub, hW_inj, hW_ld⟩ :=
    hinj_zero.exists_isOpen_superset_isLocalDiffeomorphOn
      (isCompact_univ.prod isCompact_singleton) hlocal_zero
  obtain ⟨U₁, V₁, _, hV₁_open, hU₁_sub, hV₁_sub, hprod_sub⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hW_open hW_sub
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ :=
    Metric.isOpen_iff.mp hV₁_open (0 : ℂ) (hV₁_sub (mem_singleton 0))
  let r : ℝ := min r₁ (c₀ / 8)
  have hr_pos : 0 < r := lt_min hr₁_pos (by linarith)
  let ψ : PartialDiffeomorph (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B × ℂ) Y ∞ :=
    hW_ld.partialDiffeomorphOfInjOn hW_open hW_inj
  have hψ_coe : (⇑ψ : B × ℂ → Y) = ψ₀ := hW_ld.coe_partialDiffeomorphOfInjOn hW_open hW_inj
  have hψ_src : ψ.source = W := hW_ld.partialDiffeomorphOfInjOn_source hW_open hW_inj
  refine ⟨r, ψ, ⟨hr_pos, ?_, ?_, ?_⟩, ?_⟩
  · rw [hψ_src]
    rintro ⟨b, w⟩ ⟨-, hw⟩
    refine hprod_sub ⟨hU₁_sub (mem_univ b), hr₁_ball ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    exact lt_of_lt_of_le hw (min_le_left _ _)
  · intro b
    rw [hψ_coe]
    exact hψ₀_zero b
  · intro b w hw hw0
    rw [hψ_coe]
    have hw_lt : ‖w‖ < c₀ / 8 := by
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact lt_of_lt_of_le hw (min_le_right _ _)
    have hfw : f (ψ₀ (b, w)) = w := hf_ψ₀ b w hw_lt
    have hne : f (ψ₀ (b, w)) ≠ 0 := by rwa [hfw]
    rw [pageProj_apply_of_ne_zero hne, hfw]
  · intro b
    rw [hψ_coe, hd_1 b, hd_I b]
    rw [SmoothForm.coe_funSMulₗ g α,
      mextDeriv_fun_smul_apply ((g.contMDiff (i_B b)).mdifferentiableAt (by simp))
        (α.mdifferentiableAt (i_B b)),
      alpha_horizLift1 U f (i_B b), alpha_horizLift2 U f (i_B b)]
    have hΔ_pos : 0 < horizDet U f (i_B b) := hΔ (i_B b) (by rw [hzero b, norm_zero]; exact hc₀)
    have hterm : mextDeriv α.1 (i_B b) ![horizLift1 U f (i_B b), horizLift2 U f (i_B b)] =
        (horizDet U f (i_B b))⁻¹ :=
      mextDeriv_horizLift1_horizLift2 U f hΔ_pos.ne'
    rw [hterm]
    have hpos : 0 < g (i_B b) * (horizDet U f (i_B b))⁻¹ :=
      mul_pos (hg_pos (i_B b)) (inv_pos.mpr hΔ_pos)
    linarith

end CollarConstruction

end PaperLib.Contact
