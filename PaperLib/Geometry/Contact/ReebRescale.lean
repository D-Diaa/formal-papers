/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Contact.AsymptoticSection
public import TauCeti.Geometry.Manifold.DeRham.Circle

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Contact.Basic
import TauCeti.Geometry.Contact.Reeb
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Conformal Reeb Rescaling and Angular Positivity for Asymptotically Holomorphic Contact Sections

Given an asymptotically holomorphic, uniformly transverse section `f : Y → ℂ` on a closed
contact three-manifold `(Y, α)` equipped with a `UniformContactAtlas`, this module constructs a
strictly positive smooth conformal factor `g = exp h : C^∞⟮𝓘(ℝ, E), Y; ℝ⟯` supported near the zero
locus `f⁻¹(0)` such that the rescaled contact form `β = SmoothForm.funSMulₗ g α` has Reeb vector
field `R_β` pairing strictly positively with `π^* dθ` everywhere on `{y | f y ≠ 0}`, where
`π y = f y / ‖f y‖ : Circle`.

## Main definitions and results

* `PaperLib.Contact.chartX1`, `PaperLib.Contact.chartX2`: local horizontal Darboux frame vectors
  at `y : Y` induced by `U.chart y`.
* `PaperLib.Contact.pageProj`: the circle-valued page projection `y ↦ f y / ‖f y‖` away from
  `f⁻¹(0)`.
* `PaperLib.Contact.contMDiffOn_pageProj`: `pageProj f` is `C^∞` on `{y | f y ≠ 0}`.
* `PaperLib.Contact.circleAngularForm_mfderiv_pageProj`: exact formula
  `(π^* dθ)_y(v) = cpxOmega (f y) (df_y v) / ‖f y‖^2` on `{y | f y ≠ 0}`.
* `PaperLib.Contact.exists_conformal_reeb_positive_section`: existence of a smooth section
  `f : Y → ℂ` with `horizDet U f > 0` on `{‖f‖ < c₀}` and a strictly positive smooth conformal
  factor `g : C^∞⟮𝓘(ℝ, E), Y; ℝ⟯` such that `β = SmoothForm.funSMulₗ g α` is a contact form with
  `circleAngularForm (pageProj f y) ![mfderiv 𝓘(ℝ, E) (𝓡 1) (pageProj f) y (β.reebVectorField y)]
  > 0` for all `y` with `f y ≠ 0`.

## References

* E. Giroux, *Géométrie de contact : de la dimension trois vers les dimensions supérieures*,
  Proceedings of the International Congress of Mathematicians (Beijing, 2002), Vol. II, Higher
  Education Press, 2002, pp. 405–414, Theorem 3.
* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics
  **109**, Cambridge University Press, 2008, Section 4.4.2.
* S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*, Journal of Differential
  Geometry **44** (1996), no. 4, 666–705.
-/

public section

noncomputable section

open Function Set Topology TopologicalSpace Metric TauCeti Filter
open scoped ContDiff Manifold

namespace PaperLib.Contact

attribute [local instance] finrank_real_complex_fact'

/-! ### 1. Smooth Cutoff Function and Elementary Bounds -/

section Cutoff

/-- Smooth cutoff equal to `1` on `(-∞, 1/4]`, `0` on `[1, ∞)`, and valued in `[0, 1]`. -/
private def cutoffChi (t : ℝ) : ℝ :=
  1 - Real.smoothTransition ((4 / 3 : ℝ) * (t - 1 / 4))

private theorem contDiff_cutoffChi : ContDiff ℝ ∞ cutoffChi := by
  unfold cutoffChi
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const)))

private theorem cutoffChi_eq_one {t : ℝ} (ht : t ≤ 1 / 4) : cutoffChi t = 1 := by
  unfold cutoffChi
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

private theorem cutoffChi_eq_zero {t : ℝ} (ht : 1 ≤ t) : cutoffChi t = 0 := by
  unfold cutoffChi
  rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

private theorem cutoffChi_nonneg (t : ℝ) : 0 ≤ cutoffChi t := by
  unfold cutoffChi
  linarith [Real.smoothTransition.le_one (x := (4 / 3 : ℝ) * (t - 1 / 4))]

private theorem cutoffChi_le_one (t : ℝ) : cutoffChi t ≤ 1 := by
  unfold cutoffChi
  linarith [Real.smoothTransition.nonneg (x := (4 / 3 : ℝ) * (t - 1 / 4))]

private theorem exists_deriv_cutoffChi_bound :
    ∃ C_χ : ℝ, 0 ≤ C_χ ∧ ∀ t : ℝ, |deriv cutoffChi t| ≤ C_χ := by
  have hcd1 : ContDiff ℝ 1 cutoffChi := contDiff_cutoffChi.of_le (by simp)
  have hcont : Continuous (deriv cutoffChi) := hcd1.continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ↦ ?_⟩
  by_cases hlt : t < 1 / 4
  · have hev : cutoffChi =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      exact cutoffChi_eq_one hs.le
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact le_max_right _ _
  · by_cases hgt : 1 < t
    · have hev : cutoffChi =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        exact cutoffChi_eq_zero hs.le
      rw [hev.deriv_eq, deriv_const, abs_zero]
      exact le_max_right _ _
    · have hmem : t ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith, by linarith⟩
      have hbound : |deriv cutoffChi t| ≤ C := by simpa [Real.norm_eq_abs] using hC t hmem
      exact hbound.trans (le_max_left _ _)

end Cutoff

/-! ### 2. Local Darboux Frame and Conformal Reeb Formula -/

section LocalFrame

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {α : SmoothForm 𝓘(ℝ, E) Y ℝ 1} (U : UniformContactAtlas α)

/-- First horizontal Darboux frame vector at `y : Y` induced by `U.chart y`. -/
def chartX1 (y : Y) : TangentSpace 𝓘(ℝ, E) y :=
  mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) (U.chart y).symm 0 (1, 0)

/-- Second horizontal Darboux frame vector at `y : Y` induced by `U.chart y`. -/
def chartX2 (y : Y) : TangentSpace 𝓘(ℝ, E) y :=
  mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) (U.chart y).symm 0 (Complex.I, 0)

private theorem chart_symm_zero (y : Y) : (U.chart y).symm 0 = y := by
  have h := (U.chart y).toPartialEquiv.left_inv (U.mem_source y)
  rwa [U.chart_self y] at h

private theorem zero_mem_chart_target (y : Y) : (0 : ℂ × ℝ) ∈ (U.chart y).target :=
  U.closedBall_subset_target y (mem_closedBall_self U.r₀_pos.le)

private theorem mdifferentiableAt_chart_symm_zero (y : Y) :
    MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) (U.chart y).symm 0 :=
  ((U.chart y).symm.contMDiffOn.contMDiffAt
    ((U.chart y).open_target.mem_nhds (zero_mem_chart_target U y))).mdifferentiableAt (by simp)

private theorem mdifferentiableAt_chart_self (y : Y) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart y) y :=
  ((U.chart y).contMDiffOn.contMDiffAt
    ((U.chart y).open_source.mem_nhds (U.mem_source y))).mdifferentiableAt (by simp)

private theorem mfderiv_chart_comp_symm_zero (y : Y) (v : ℂ × ℝ) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart y) y
      (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) (U.chart y).symm 0 v) = v := by
  have h0t := zero_mem_chart_target U y
  have hcomp : ((U.chart y) ∘ (U.chart y).symm) =ᶠ[𝓝 (0 : ℂ × ℝ)] id := by
    filter_upwards [(U.chart y).open_target.mem_nhds h0t] with z hz
    exact (U.chart y).toPartialEquiv.right_inv hz
  have hmd1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart y) ((U.chart y).symm 0) := by
    rw [chart_symm_zero U y]; exact mdifferentiableAt_chart_self U y
  have hmd2 := mdifferentiableAt_chart_symm_zero U y
  have h1 : mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ((U.chart y) ∘ (U.chart y).symm) 0 v = v := by
    rw [hcomp.mfderiv_eq, mfderiv_id]; rfl
  rw [mfderiv_comp (0 : ℂ × ℝ) hmd1 hmd2] at h1
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart y) ((U.chart y).symm 0)
      (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) (U.chart y).symm 0 v) = v at h1
  have heq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart y) y
        (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) (U.chart y).symm 0 v) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart y) ((U.chart y).symm 0)
        (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) (U.chart y).symm 0 v) := by
    have hq := chart_symm_zero U y
    generalize (U.chart y).symm 0 = q at hq ⊢
    subst hq; rfl
  exact heq.trans h1

private theorem mfderiv_symm_comp_chart_self (y : Y) (w : TangentSpace 𝓘(ℝ, E) y) :
    mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) (U.chart y).symm 0
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart y) y w) = w := by
  have hcomp : ((U.chart y).symm ∘ (U.chart y)) =ᶠ[𝓝 y] id := by
    filter_upwards [(U.chart y).open_source.mem_nhds (U.mem_source y)] with x hx
    exact (U.chart y).toPartialEquiv.left_inv hx
  have hmd1 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) (U.chart y).symm (U.chart y y) := by
    rw [U.chart_self y]; exact mdifferentiableAt_chart_symm_zero U y
  have hmd2 := mdifferentiableAt_chart_self U y
  have h1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((U.chart y).symm ∘ (U.chart y)) y w = w := by
    rw [hcomp.mfderiv_eq, mfderiv_id]; rfl
  rw [mfderiv_comp y hmd1 hmd2] at h1
  change mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) (U.chart y).symm (U.chart y y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart y) y w) = w at h1
  have heq : mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) (U.chart y).symm 0
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart y) y w) =
      mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) (U.chart y).symm (U.chart y y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart y) y w) := by
    have hq := U.chart_self y
    generalize U.chart y y = q at hq ⊢
    subst hq; rfl
  exact heq.trans h1

theorem mfderiv_chartX1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Y → F} {y : Y} (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g y) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) g y (chartX1 U y) = dX1 U g y := by
  have hmd1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) g ((U.chart y).symm 0) := by
    rw [chart_symm_zero U y]; exact hg.mdifferentiableAt (by simp)
  have hchain := mfderiv_comp (0 : ℂ × ℝ) hmd1 (mdifferentiableAt_chart_symm_zero U y)
  rw [chart_symm_zero U y] at hchain
  have h1 : mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, F) (g ∘ (U.chart y).symm) 0 ((1 : ℂ), (0 : ℝ)) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) g y (chartX1 U y) :=
    congrArg (fun L ↦ L ((1 : ℂ), (0 : ℝ))) hchain
  have h2 : mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, F) (g ∘ (U.chart y).symm) 0 ((1 : ℂ), (0 : ℝ)) =
      dX1 U g y := by
    rw [mfderiv_eq_fderiv]; rfl
  exact h1.symm.trans h2

theorem mfderiv_chartX2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Y → F} {y : Y} (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g y) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) g y (chartX2 U y) = dX2 U g y := by
  have hmd1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) g ((U.chart y).symm 0) := by
    rw [chart_symm_zero U y]; exact hg.mdifferentiableAt (by simp)
  have hchain := mfderiv_comp (0 : ℂ × ℝ) hmd1 (mdifferentiableAt_chart_symm_zero U y)
  rw [chart_symm_zero U y] at hchain
  have h1 : mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, F) (g ∘ (U.chart y).symm) 0 (Complex.I, (0 : ℝ)) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) g y (chartX2 U y) :=
    congrArg (fun L ↦ L (Complex.I, (0 : ℝ))) hchain
  have h2 : mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, F) (g ∘ (U.chart y).symm) 0 (Complex.I, (0 : ℝ)) =
      dX2 U g y := by
    rw [mfderiv_eq_fderiv]; rfl
  exact h1.symm.trans h2

@[simp] theorem alpha_apply_chartX1 (y : Y) : α.1 y ![chartX1 U y] = 0 := by
  rw [← U.chart_pullback y y (U.mem_source y) (chartX1 U y), chartX1,
    mfderiv_chart_comp_symm_zero, U.chart_self y, symDarbouxForm_apply]
  simp [cpxOmega_def]

@[simp] theorem alpha_apply_chartX2 (y : Y) : α.1 y ![chartX2 U y] = 0 := by
  rw [← U.chart_pullback y y (U.mem_source y) (chartX2 U y), chartX2,
    mfderiv_chart_comp_symm_zero, U.chart_self y, symDarbouxForm_apply]
  simp [cpxOmega_def]

theorem mextDeriv_alpha_chartX1_chartX2 (y : Y) :
    mextDeriv α.1 y ![chartX1 U y, chartX2 U y] = 1 := by
  let S : Opens Y := ⟨(U.chart y).source, (U.chart y).open_source⟩
  let yS : S := ⟨y, U.mem_source y⟩
  let φS : S → ℂ × ℝ := fun x ↦ U.chart y x.1
  have hφS : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) ∞ φS := by
    intro x
    exact ((U.chart y).contMDiffOn.contMDiffAt
      ((U.chart y).open_source.mem_nhds x.2)).comp x
      (contMDiff_subtype_val.contMDiffAt)
  let αS : SmoothForm 𝓘(ℝ, E) S ℝ 1 := SmoothForm.mpullback Subtype.val contMDiff_subtype_val α
  have hpull_eq : SmoothForm.mpullback φS hφS symDarbouxForm = αS := by
    apply Subtype.ext; funext x; ext v
    have hfin : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) φS x (v i)) =
        ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) φS x (v 0)] := by ext i; fin_cases i; rfl
    have hfin' : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : S → Y) x (v i)) =
        ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : S → Y) x (v 0)] := by ext i; fin_cases i; rfl
    have hch : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) φS x (v 0) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart y) x.1
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : S → Y) x (v 0)) := by
      have hmd1 := ((U.chart y).contMDiffOn.contMDiffAt
        ((U.chart y).open_source.mem_nhds x.2)).mdifferentiableAt (by simp)
      have hmd2 := (contMDiff_subtype_val (U := S) (I := 𝓘(ℝ, E)) (n := ∞)).mdifferentiableAt
        (x := x) (by simp)
      exact congrArg (fun L ↦ L (v 0)) (mfderiv_comp x hmd1 hmd2)
    simp only [SmoothForm.mpullback_apply, αS, hfin, hfin', hch, φS]
    exact U.chart_pullback y x.1 x.2 _
  let v1 : TangentSpace 𝓘(ℝ, E) yS :=
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) yS).symm (chartX1 U y)
  let v2 : TangentSpace 𝓘(ℝ, E) yS :=
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) yS).symm (chartX2 U y)
  have hval1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : S → Y) yS v1 = chartX1 U y := by
    rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
    exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) yS).apply_symm_apply _
  have hval2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : S → Y) yS v2 = chartX2 U y := by
    rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
    exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) yS).apply_symm_apply _
  have hm_eq := congrArg
    (fun (η : SmoothForm 𝓘(ℝ, E) S ℝ 1) ↦ mextDeriv η.1 yS ![v1, v2]) hpull_eq
  have hLHS : mextDeriv (SmoothForm.mpullback φS hφS symDarbouxForm).1 yS ![v1, v2] =
      mextDeriv symDarbouxForm.1 (φS yS)
        ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) φS yS v1,
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) φS yS v2] :=
    SmoothForm.mextDeriv_mpullback_apply_two φS hφS symDarbouxForm yS v1 v2
  have hRHS : mextDeriv αS.1 yS ![v1, v2] =
      mextDeriv α.1 y ![chartX1 U y, chartX2 U y] := by
    have h := SmoothForm.mextDeriv_mpullback_apply_two (Subtype.val : S → Y)
      contMDiff_subtype_val α yS v1 v2
    simpa only [αS, hval1, hval2] using h
  have hφ1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) φS yS v1 = (1, 0) := by
    have hmd1 := mdifferentiableAt_chart_self U y
    have hmd2 := (contMDiff_subtype_val (U := S) (I := 𝓘(ℝ, E)) (n := ∞)).mdifferentiableAt
      (x := yS) (by simp)
    have hc : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) φS yS v1 =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart y) y
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : S → Y) yS v1) :=
      congrArg (fun L ↦ L v1) (mfderiv_comp yS hmd1 hmd2)
    rw [hc, hval1]
    exact mfderiv_chart_comp_symm_zero U y (1, 0)
  have hφ2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) φS yS v2 = (Complex.I, 0) := by
    have hmd1 := mdifferentiableAt_chart_self U y
    have hmd2 := (contMDiff_subtype_val (U := S) (I := 𝓘(ℝ, E)) (n := ∞)).mdifferentiableAt
      (x := yS) (by simp)
    have hc : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) φS yS v2 =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart y) y
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : S → Y) yS v2) :=
      congrArg (fun L ↦ L v2) (mfderiv_comp yS hmd1 hmd2)
    rw [hc, hval2]
    exact mfderiv_chart_comp_symm_zero U y (Complex.I, 0)
  rw [hLHS, hRHS, hφ1, hφ2] at hm_eq
  rw [← hm_eq, mextDeriv_symDarbouxForm_apply]
  simp [cpxOmega_def]

theorem mem_ker_alpha_eq_span_chartX1_chartX2 (y : Y) {w : TangentSpace 𝓘(ℝ, E) y}
    (hw : α.1 y ![w] = 0) :
    ∃ a b : ℝ, w = a • chartX1 U y + b • chartX2 U y := by
  let v : ℂ × ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℝ) (U.chart y) y w
  have hv0 : symDarbouxForm.1 0 ![v] = 0 := by
    have hp := U.chart_pullback y y (U.mem_source y) w
    rw [hw, U.chart_self y] at hp
    exact hp
  have hv2 : v.2 = 0 := by
    rw [symDarbouxForm_apply] at hv0
    simpa [cpxOmega_def] using hv0
  have hv_eq : v = v.1.re • ((1 : ℂ), (0 : ℝ)) + v.1.im • (Complex.I, (0 : ℝ)) := by
    apply Prod.ext
    · apply Complex.ext <;> simp
    · simp [hv2]
  refine ⟨v.1.re, v.1.im, ?_⟩
  have hback : mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) (U.chart y).symm 0 v = w :=
    mfderiv_symm_comp_chart_self U y w
  let L := mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) (U.chart y).symm 0
  let e1 : TangentSpace 𝓘(ℝ, ℂ × ℝ) (0 : ℂ × ℝ) := ((1 : ℂ), (0 : ℝ))
  let e2 : TangentSpace 𝓘(ℝ, ℂ × ℝ) (0 : ℂ × ℝ) := (Complex.I, (0 : ℝ))
  have hv_eq' : (v : TangentSpace 𝓘(ℝ, ℂ × ℝ) (0 : ℂ × ℝ)) = v.1.re • e1 + v.1.im • e2 := hv_eq
  have hlin : L (v.1.re • e1 + v.1.im • e2) = v.1.re • chartX1 U y + v.1.im • chartX2 U y := by
    rw [L.map_add, L.map_smul, L.map_smul]; rfl
  exact hback.symm.trans ((congrArg L hv_eq').trans hlin)

/-- Exact pointwise formula for the Reeb vector field of a conformal rescaling `β = exp(h) • α`
in the local Darboux frame `(R_α, chartX1, chartX2)`. -/
theorem reebVectorField_exp_smul (hα : α.IsContactForm)
    {h : Y → ℝ} (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h) (y : Y) :
    let g : C^∞⟮𝓘(ℝ, E), Y; ℝ⟯ := ⟨fun x ↦ Real.exp (h x), Real.contDiff_exp.contMDiff.comp hh⟩
    (SmoothForm.funSMulₗ g α).reebVectorField y =
      Real.exp (-h y) • (α.reebVectorField y +
        dX2 U h y • chartX1 U y - dX1 U h y • chartX2 U y) := by
  intro g
  set β := SmoothForm.funSMulₗ g α
  have hβ_eq : ∀ x, β.1 x = (fun z ↦ Real.exp (h z)) x • α.1 x := fun x ↦
    congrFun (SmoothForm.coe_funSMulₗ g α) x
  have hg_cd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 (fun z ↦ Real.exp (h z)) y :=
    (g.contMDiff.of_le (by simp)).contMDiffAt
  set Z : TangentSpace 𝓘(ℝ, E) y :=
    Real.exp (-h y) • (dX2 U h y • chartX1 U y - dX1 U h y • chartX2 U y)
  have hrew : Real.exp (-h y) • (α.reebVectorField y +
      dX2 U h y • chartX1 U y - dX1 U h y • chartX2 U y) =
      (Real.exp (h y))⁻¹ • α.reebVectorField y + Z := by
    dsimp only [Z]
    rw [Real.exp_neg, ← smul_add, add_sub_assoc]
  rw [hrew, hα.reebVectorField_eq_inv_smul_add_iff hg_cd hβ_eq Z]
  refine ⟨?_, fun w hw ↦ ?_⟩
  · have h1 := alpha_apply_chartX1 U y
    have h2 := alpha_apply_chartX2 U y
    have hlin : ∀ u₁ u₂ : TangentSpace 𝓘(ℝ, E) y, ∀ c₁ c₂ : ℝ,
        α.1 y ![c₁ • u₁ - c₂ • u₂] = c₁ * α.1 y ![u₁] - c₂ * α.1 y ![u₂] := fun u₁ u₂ c₁ c₂ ↦ by
      have hsub := (α.1 y).map_update_sub ![c₁ • u₁] 0 (c₁ • u₁) (c₂ • u₂)
      have hs1 := (α.1 y).map_update_smul ![u₁] 0 c₁ u₁
      have hs2 := (α.1 y).map_update_smul ![u₂] 0 c₂ u₂
      have hu : ∀ a : TangentSpace 𝓘(ℝ, E) y, Function.update (![a] : Fin 1 → _) 0 a = ![a] :=
        fun a ↦ by ext i; fin_cases i; rfl
      have hu' : ∀ a b : TangentSpace 𝓘(ℝ, E) y, Function.update (![a] : Fin 1 → _) 0 b = ![b] :=
        fun a b ↦ by ext i; fin_cases i; rfl
      rw [hu', hu, hu'] at hsub
      rw [hu', hu] at hs1 hs2
      simp only [smul_eq_mul] at hs1 hs2
      rw [hsub, hs1, hs2]
    have hsm := (α.1 y).map_update_smul ![dX2 U h y • chartX1 U y - dX1 U h y • chartX2 U y] 0
      (Real.exp (-h y)) (dX2 U h y • chartX1 U y - dX1 U h y • chartX2 U y)
    have hu' : ∀ a b : TangentSpace 𝓘(ℝ, E) y, Function.update (![a] : Fin 1 → _) 0 b = ![b] :=
      fun a b ↦ by ext i; fin_cases i; rfl
    rw [hu', hu'] at hsm
    change α.1 y ![Real.exp (-h y) • (dX2 U h y • chartX1 U y - dX1 U h y • chartX2 U y)] = 0
    rw [hsm, smul_eq_mul, hlin, h1, h2]; ring
  · obtain ⟨a, b, rfl⟩ := mem_ker_alpha_eq_span_chartX1_chartX2 U y hw
    have hd_alt : mextDeriv α.1 y ![chartX2 U y, chartX1 U y] = -1 := by
      have hswap : mextDeriv α.1 y (![chartX1 U y, chartX2 U y] ∘ Equiv.swap (0 : Fin 2) 1) =
          -(mextDeriv α.1 y ![chartX1 U y, chartX2 U y]) :=
        (mextDeriv α.1 y).map_swap ![chartX1 U y, chartX2 U y] (show (0 : Fin 2) ≠ 1 by decide)
      have heq : (![chartX1 U y, chartX2 U y] ∘ Equiv.swap (0 : Fin 2) 1) =
          ![chartX2 U y, chartX1 U y] := by ext i; fin_cases i <;> rfl
      rw [heq, mextDeriv_alpha_chartX1_chartX2 U y] at hswap
      exact hswap
    have hd_self : ∀ u : TangentSpace 𝓘(ℝ, E) y, mextDeriv α.1 y ![u, u] = 0 := fun u ↦
      (mextDeriv α.1 y).map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) rfl (by decide)
    -- Compute LHS by bilinearity of `mextDeriv α.1 y`
    let B := (mextDerivₗ 𝓘(ℝ, E) 1 α).bilinFormAt y
    have hB : ∀ u v, mextDeriv α.1 y ![u, v] = B u v := fun u v ↦
      SmoothForm.mextDeriv_eq_bilinFormAt α y u v
    have hB12 : B (chartX1 U y) (chartX2 U y) = 1 := by
      rw [← hB]; exact mextDeriv_alpha_chartX1_chartX2 U y
    have hB21 : B (chartX2 U y) (chartX1 U y) = -1 := by rw [← hB]; exact hd_alt
    have hB11 : B (chartX1 U y) (chartX1 U y) = 0 := by rw [← hB]; exact hd_self _
    have hB22 : B (chartX2 U y) (chartX2 U y) = 0 := by rw [← hB]; exact hd_self _
    have hLHS : mextDeriv α.1 y ![Z, a • chartX1 U y + b • chartX2 U y] =
        Real.exp (-h y) * (a * dX1 U h y + b * dX2 U h y) := by
      rw [hB]
      dsimp only [Z]
      simp only [map_smul, map_sub, map_add, LinearMap.smul_apply, LinearMap.sub_apply,
        smul_eq_mul, hB12, hB21, hB11, hB22]
      ring
    -- Compute RHS via chain rule on `exp ∘ h`
    have hdg : mvfderiv 𝓘(ℝ, E) (fun z ↦ Real.exp (h z)) y =
        Real.exp (h y) • mvfderiv 𝓘(ℝ, E) h y := by
      ext v
      have hexp : HasFDerivAt Real.exp (Real.exp (h y) • ContinuousLinearMap.id ℝ ℝ) (h y) :=
        (Real.hasDerivAt_exp (h y)).hasFDerivAt.congr_fderiv (by ext; simp)
      have h1 := mfderiv_comp y (hexp.hasMFDerivAt.mdifferentiableAt)
        ((hh y).mdifferentiableAt (by simp))
      have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Real.exp (h y) =
          Real.exp (h y) • ContinuousLinearMap.id ℝ ℝ := by
        rw [mfderiv_eq_fderiv]; exact hexp.fderiv
      rw [mvfderiv_apply_eq_mfderiv_apply, smul_apply, mvfderiv_apply_eq_mfderiv_apply]
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (Real.exp ∘ h) y v = _
      rw [h1, h2]
      rfl
    have hRHS : mvfderiv 𝓘(ℝ, E) (fun z ↦ Real.exp (h z)) y
        (a • chartX1 U y + b • chartX2 U y) / Real.exp (h y) ^ 2 =
        Real.exp (-h y) * (a * dX1 U h y + b * dX2 U h y) := by
      rw [hdg, smul_apply, map_add, map_smul, map_smul,
        mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply,
        mfderiv_chartX1 U (hh y), mfderiv_chartX2 U (hh y), smul_eq_mul, smul_eq_mul,
        smul_eq_mul, Real.exp_neg]
      have hexp_ne : Real.exp (h y) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hexp_ne]
    rw [hLHS, hRHS]

end LocalFrame

/-! ### 3. Page Projection and Exact Angular Form Pullback Formula -/

section PageProj

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]

/-- Circle-valued page projection `y ↦ f y / ‖f y‖` away from `f⁻¹(0)` (and `1` on `f⁻¹(0)`). -/
def pageProj (f : Y → ℂ) (y : Y) : Circle :=
  if h : f y = 0 then 1
  else ⟨f y / (‖f y‖ : ℂ), by
    change _ ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (norm_pos_iff.mpr h), div_self (norm_ne_zero_iff.mpr h)]⟩

omit [TopologicalSpace Y] in
theorem pageProj_apply_of_ne_zero {f : Y → ℂ} {y : Y} (hy : f y ≠ 0) :
    (pageProj f y : ℂ) = f y / (‖f y‖ : ℂ) := by
  simp [pageProj, hy]

omit [FiniteDimensional ℝ E] in
theorem contMDiffOn_pageProj {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiffOn 𝓘(ℝ, E) (𝓡 1) ∞ (pageProj f) {y | f y ≠ 0} := by
  have hopen : IsOpen {y : Y | f y ≠ 0} := isOpen_ne_fun hf.continuous continuous_const
  let U1 : Opens Y := ⟨{y | f y ≠ 0}, hopen⟩
  have hfnorm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun z : U1 ↦ ‖f z.1‖⁻¹ • f z.1) := by
    intro z
    have hf1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun w : U1 ↦ f w.1) z :=
      (hf z.1).comp z contMDiff_subtype_val.contMDiffAt
    have hinv : ContDiffAt ℝ ∞ (fun w : ℂ ↦ ‖w‖⁻¹ • w) (f z.1) :=
      ((contDiffAt_norm ℝ z.2).inv (norm_ne_zero_iff.mpr z.2)).smul contDiffAt_id
    exact hinv.contMDiffAt.comp z hf1
  have hsub : ContMDiff 𝓘(ℝ, E) (𝓡 1) ∞ (fun z : U1 ↦ pageProj f z.1) := by
    have hsp : ContMDiff 𝓘(ℝ, E) (𝓡 1) ∞
        (fun z : U1 ↦ (⟨‖f z.1‖⁻¹ • f z.1, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr z.2)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr z.2)]⟩ :
          sphere (0 : ℂ) 1)) :=
      hfnorm.codRestrict_sphere _
    have heq : (fun z : U1 ↦ pageProj f z.1) =
        fun z : U1 ↦ (⟨‖f z.1‖⁻¹ • f z.1, by
          change _ ∈ sphere (0 : ℂ) 1
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr z.2)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr z.2)]⟩ : Circle) := by
      funext z
      apply Subtype.ext
      change (pageProj f z.1 : ℂ) = ‖f z.1‖⁻¹ • f z.1
      rw [pageProj_apply_of_ne_zero z.2, Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]
    rw [heq]
    exact hsp
  intro y hy
  exact (contMDiffAt_subtype_iff.mp (hsub ⟨y, hy⟩)).contMDiffWithinAt

omit [FiniteDimensional ℝ E] in
/-- Exact pullback formula for `circleAngularForm` under `pageProj f`:
`(π^* dθ)_y(v) = cpxOmega (f y) (df_y v) / ‖f y‖^2` whenever `f y ≠ 0`. -/
theorem circleAngularForm_mfderiv_pageProj {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f)
    {y : Y} (hy : f y ≠ 0) (v : TangentSpace 𝓘(ℝ, E) y) :
    circleAngularForm (pageProj f y) ![mfderiv 𝓘(ℝ, E) (𝓡 1) (pageProj f) y v] =
      cpxOmega (f y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f y v) / ‖f y‖ ^ 2 := by
  have hopen : IsOpen {x : Y | f x ≠ 0} := isOpen_ne_fun hf.continuous continuous_const
  have hπ_md : MDifferentiableAt 𝓘(ℝ, E) (𝓡 1) (pageProj f) y :=
    ((contMDiffOn_pageProj hf).contMDiffAt (hopen.mem_nhds hy)).mdifferentiableAt (by simp)
  have hcoe_md : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) (pageProj f y) :=
    (contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)
  have hchain : mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) (pageProj f y)
        (mfderiv 𝓘(ℝ, E) (𝓡 1) (pageProj f) y v) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun x ↦ (pageProj f x : ℂ)) y v :=
    (congrArg (fun L ↦ L v) (mfderiv_comp y hcoe_md hπ_md)).symm
  -- Express `fun x ↦ (pageProj f x : ℂ)` near `y` as `(fun z : ℂ ↦ ‖z‖⁻¹ • z) ∘ f`
  have hev : (fun x ↦ (pageProj f x : ℂ)) =ᶠ[𝓝 y] (fun z : ℂ ↦ ‖z‖⁻¹ • z) ∘ f := by
    filter_upwards [hopen.mem_nhds hy] with x hx
    simp only [comp_apply, pageProj_apply_of_ne_zero hx, Complex.real_smul, div_eq_inv_mul,
      Complex.ofReal_inv]
  have hnorm_d : DifferentiableAt ℝ (fun z : ℂ ↦ ‖z‖⁻¹) (f y) :=
    ((contDiffAt_norm ℝ (n := ∞) hy).inv (norm_ne_zero_iff.mpr hy)).differentiableAt (by simp)
  have hrad_fd : HasFDerivAt (fun z : ℂ ↦ ‖z‖⁻¹ • z)
      ((‖f y‖⁻¹) • ContinuousLinearMap.id ℝ ℂ +
        (fderiv ℝ (fun z : ℂ ↦ ‖z‖⁻¹) (f y)).smulRight (f y)) (f y) :=
    hnorm_d.hasFDerivAt.smul (hasFDerivAt_id (f y))
  have hf_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f y := (hf y).mdifferentiableAt (by simp)
  set w : ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f y v
  have hsmul : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ((fun z : ℂ ↦ ‖z‖⁻¹ • z) ∘ f) y v : ℂ) =
      (‖f y‖⁻¹) • w + (fderiv ℝ (fun z : ℂ ↦ ‖z‖⁻¹) (f y) w) • f y := by
    have hc := mfderiv_comp y hrad_fd.hasMFDerivAt.mdifferentiableAt hf_md
    have hrad_mf : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ ↦ ‖z‖⁻¹ • z) (f y) =
        (‖f y‖⁻¹) • ContinuousLinearMap.id ℝ ℂ +
          (fderiv ℝ (fun z : ℂ ↦ ‖z‖⁻¹) (f y)).smulRight (f y) := by
      rw [mfderiv_eq_fderiv]; exact hrad_fd.fderiv
    have hv := congrArg (fun L ↦ L v) hc
    rw [ContinuousLinearMap.comp_apply, hrad_mf] at hv
    exact hv
  have hmd_eq : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun x ↦ (pageProj f x : ℂ)) y v : ℂ) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ((fun z : ℂ ↦ ‖z‖⁻¹ • z) ∘ f) y v : ℂ) := by
    rw [hev.mfderiv_eq]; rfl
  rw [circleAngularForm_def, mpullback_apply]
  have hfin : (fun i : Fin 1 ↦ mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) (pageProj f y)
        (![mfderiv 𝓘(ℝ, E) (𝓡 1) (pageProj f) y v] i)) =
      ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun x ↦ (pageProj f x : ℂ)) y v] := by
    ext i; fin_cases i; exact hchain
  rw [hfin]
  have hpl : planeAngularForm (pageProj f y : ℂ)
      ![(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun x ↦ (pageProj f x : ℂ)) y v : ℂ)] =
      (pageProj f y : ℂ).re *
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun x ↦ (pageProj f x : ℂ)) y v : ℂ).im -
      (pageProj f y : ℂ).im *
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun x ↦ (pageProj f x : ℂ)) y v : ℂ).re :=
    planeAngularForm_apply (pageProj f y : ℂ)
      ![(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun x ↦ (pageProj f x : ℂ)) y v : ℂ)]
  change planeAngularForm (pageProj f y : ℂ)
      ![(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun x ↦ (pageProj f x : ℂ)) y v : ℂ)] = _
  rw [hpl, hmd_eq, hsmul, pageProj_apply_of_ne_zero hy]
  set r := ‖f y‖
  set c := fderiv ℝ (fun z : ℂ ↦ ‖z‖⁻¹) (f y) w
  have hr_ne : r ≠ 0 := norm_ne_zero_iff.mpr hy
  have hdiv_re : (f y / (r : ℂ)).re = (f y).re / r := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hdiv_im : (f y / (r : ℂ)).im = (f y).im / r := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hdiv_re, hdiv_im]
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, cpxOmega_def]
  field_simp [hr_ne]
  ring

end PageProj

/-! ### 4. Conformal Rescaling and Global Reeb Positivity -/

section ReebPositivity

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {α : SmoothForm 𝓘(ℝ, E) Y ℝ 1} (U : UniformContactAtlas α)

/-- Core algebraic identity for the conformal perturbation `h = χ * ω(f, E) / Δ` on the collar
`{‖f‖ < c₀}`: the leading horizontal derivative cancels `χ * ω(f, E)` and leaves explicit
remainder terms. -/
private theorem reeb_cancel_identity
    (u v Eu Ev X1u X1v X2u X2v X1Eu X1Ev X2Eu X2Ev X1χ X2χ X1Δ X2Δ χ Δ k : ℝ)
    (hΔ_ne : Δ ≠ 0) (hΔ_eq : Δ = X1u * X2v - X1v * X2u) :
    let ωfE := u * Ev - v * Eu
    let dh1 := X1χ * (ωfE / Δ) + (χ / Δ) * (X1u * Ev - X1v * Eu + u * X1Ev - v * X1Eu) -
      χ * ωfE * X1Δ / Δ ^ 2
    let dh2 := X2χ * (ωfE / Δ) + (χ / Δ) * (X2u * Ev - X2v * Eu + u * X2Ev - v * X2Eu) -
      χ * ωfE * X2Δ / Δ ^ 2
    let p1 := u * X1v - v * X1u
    let p2 := u * X2v - v * X2u
    k * (u ^ 2 + v ^ 2) + ωfE + dh2 * p1 - dh1 * p2 =
      k * (u ^ 2 + v ^ 2) + (1 - χ) * ωfE +
        (X2χ * p1 - X1χ * p2) * (ωfE / Δ) +
        (χ / Δ) * ((u * X2Ev - v * X2Eu) * p1 - (u * X1Ev - v * X1Eu) * p2) -
        (χ * ωfE / Δ ^ 2) * (X2Δ * p1 - X1Δ * p2) := by
  intro ωfE dh1 dh2 p1 p2
  dsimp only [dh1, dh2, ωfE, p1, p2]
  subst hΔ_eq
  field_simp [hΔ_ne]
  ring

/-- Horizontal derivatives of a smooth real-valued function `h` defined by
`cutoffChi (‖f‖^2 / δ^2) * cpxOmega (f ·) (reebErr U k f ·) / horizDet U f ·` at a point `y`
where `‖f y‖ < c₀` and `horizDet U f y > 0`. -/
private theorem dX1_dX2_conformal_exponent
    {k c₀ : ℝ} (hc₀ : 0 < c₀)
    {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f)
    (hΔ_pos : ∀ x : Y, ‖f x‖ < c₀ → 0 < horizDet U f x)
    {y : Y} (hy : ‖f y‖ < c₀) :
    let δ := c₀ / 2
    let h : Y → ℝ := fun x ↦
      if ‖f x‖ < c₀ then
        cutoffChi (‖f x‖ ^ 2 / δ ^ 2) * cpxOmega (f x) (reebErr U k f x) / horizDet U f x
      else 0
    let χ := cutoffChi (‖f y‖ ^ 2 / δ ^ 2)
    let χ' := deriv cutoffChi (‖f y‖ ^ 2 / δ ^ 2)
    let Δ := horizDet U f y
    let Ev := reebErr U k f y
    let ωfE := cpxOmega (f y) Ev
    let X1χ := χ' * (2 * ((f y).re * (dX1 U f y).re + (f y).im * (dX1 U f y).im) / δ ^ 2)
    let X2χ := χ' * (2 * ((f y).re * (dX2 U f y).re + (f y).im * (dX2 U f y).im) / δ ^ 2)
    dX1 U h y =
      X1χ * (ωfE / Δ) +
        (χ / Δ) * (cpxOmega (dX1 U f y) Ev + cpxOmega (f y) (dX1 U (reebErr U k f) y)) -
        χ * ωfE * dX1 U (horizDet U f) y / Δ ^ 2 ∧
    dX2 U h y =
      X2χ * (ωfE / Δ) +
        (χ / Δ) * (cpxOmega (dX2 U f y) Ev + cpxOmega (f y) (dX2 U (reebErr U k f) y)) -
        χ * ωfE * dX2 U (horizDet U f) y / Δ ^ 2 := by
  intro δ h χ χ' Δ Ev ωfE X1χ X2χ
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hΔ_ne : Δ ≠ 0 := (hΔ_pos y hy).ne'
  let gf : ℂ × ℝ → ℂ := fun z ↦ f ((U.chart y).symm z)
  let gE : ℂ × ℝ → ℂ := fun z ↦ reebErr U k f ((U.chart y).symm z)
  let gΔ : ℂ × ℝ → ℝ := fun z ↦ horizDet U f ((U.chart y).symm z)
  have h0t := zero_mem_chart_target U y
  have hsymm_cd : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E) ∞ (U.chart y).symm 0 :=
    (U.chart y).symm.contMDiffOn.contMDiffAt ((U.chart y).open_target.mem_nhds h0t)
  have hgf_d : DifferentiableAt ℝ gf 0 :=
    ((hf ((U.chart y).symm 0)).comp 0 hsymm_cd).contDiffAt.differentiableAt (by simp)
  have hgE_d : DifferentiableAt ℝ gE 0 :=
    (((contMDiff_reebErr U k hf) ((U.chart y).symm 0)).comp 0 hsymm_cd).contDiffAt.differentiableAt
      (by simp)
  have hgΔ_d : DifferentiableAt ℝ gΔ 0 :=
    (((contMDiff_horizDet U hf) ((U.chart y).symm 0)).comp 0 hsymm_cd).contDiffAt.differentiableAt
      (by simp)
  have hgf0 : gf 0 = f y := by
    change f ((U.chart y).symm 0) = f y; rw [chart_symm_zero U y]
  have hgE0 : gE 0 = Ev := by
    change reebErr U k f ((U.chart y).symm 0) = Ev; rw [chart_symm_zero U y]
  have hgΔ0 : gΔ 0 = Δ := by
    change horizDet U f ((U.chart y).symm 0) = Δ; rw [chart_symm_zero U y]
  -- Local agreement of `h ∘ (U.chart y).symm` with the smooth quotient near `0`
  have hev : (fun z ↦ h ((U.chart y).symm z)) =ᶠ[𝓝 (0 : ℂ × ℝ)]
      fun z ↦ cutoffChi (((gf z).re ^ 2 + (gf z).im ^ 2) / δ ^ 2) *
        cpxOmega (gf z) (gE z) * (gΔ z)⁻¹ := by
    have hcont : ContinuousAt (fun z ↦ ‖gf z‖) 0 := hgf_d.continuousAt.norm
    have hlt0 : ‖gf 0‖ < c₀ := by rwa [hgf0]
    filter_upwards [hcont.eventually (gt_mem_nhds hlt0)] with z hz
    have hnsq : ‖gf z‖ ^ 2 = (gf z).re ^ 2 + (gf z).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hz' : ‖f ((U.chart y).symm z)‖ < c₀ := hz
    simp only [h, hz', ↓reduceIte, gf, gE, gΔ, div_eq_mul_inv]
    rw [show ‖f ((U.chart y).symm z)‖ ^ 2 =
      (f ((U.chart y).symm z)).re ^ 2 + (f ((U.chart y).symm z)).im ^ 2 from hnsq]
  -- Derivatives of the three scalar factors at `0` along any direction `v : ℂ × ℝ`
  have hr_f : HasFDerivAt (fun z ↦ (gf z).re) (Complex.reCLM.comp (fderiv ℝ gf 0)) 0 :=
    Complex.reCLM.hasFDerivAt.comp 0 hgf_d.hasFDerivAt
  have hi_f : HasFDerivAt (fun z ↦ (gf z).im) (Complex.imCLM.comp (fderiv ℝ gf 0)) 0 :=
    Complex.imCLM.hasFDerivAt.comp 0 hgf_d.hasFDerivAt
  have hr_E : HasFDerivAt (fun z ↦ (gE z).re) (Complex.reCLM.comp (fderiv ℝ gE 0)) 0 :=
    Complex.reCLM.hasFDerivAt.comp 0 hgE_d.hasFDerivAt
  have hi_E : HasFDerivAt (fun z ↦ (gE z).im) (Complex.imCLM.comp (fderiv ℝ gE 0)) 0 :=
    Complex.imCLM.hasFDerivAt.comp 0 hgE_d.hasFDerivAt
  -- Factor 1: `a(z) := cutoffChi (((gf z).re ^ 2 + (gf z).im ^ 2) / δ ^ 2)`
  let Lr2 : (ℂ × ℝ) →L[ℝ] ℝ :=
    ((2 * (gf 0).re) • (Complex.reCLM.comp (fderiv ℝ gf 0)) +
      (2 * (gf 0).im) • (Complex.imCLM.comp (fderiv ℝ gf 0)))
  have hsq_re : HasFDerivAt (fun z ↦ (gf z).re ^ 2)
      ((2 * (gf 0).re) • (Complex.reCLM.comp (fderiv ℝ gf 0))) 0 := by
    have h1 := hr_f.pow 2
    simpa [pow_one, smul_smul, mul_comm] using h1
  have hsq_im : HasFDerivAt (fun z ↦ (gf z).im ^ 2)
      ((2 * (gf 0).im) • (Complex.imCLM.comp (fderiv ℝ gf 0))) 0 := by
    have h1 := hi_f.pow 2
    simpa [pow_one, smul_smul, mul_comm] using h1
  have ha_arg : HasFDerivAt (fun z ↦ ((gf z).re ^ 2 + (gf z).im ^ 2) / δ ^ 2)
      ((δ ^ 2)⁻¹ • Lr2) 0 := by
    have h1 := (hsq_re.add hsq_im).const_mul (δ ^ 2)⁻¹
    have heq : (fun z ↦ (δ ^ 2)⁻¹ * ((fun w ↦ (gf w).re ^ 2) + fun w ↦ (gf w).im ^ 2) z) =
        fun z ↦ ((gf z).re ^ 2 + (gf z).im ^ 2) / δ ^ 2 := by
      funext z; simp [div_eq_inv_mul]
    rwa [heq] at h1
  have hchi_d : HasDerivAt cutoffChi χ' (((gf 0).re ^ 2 + (gf 0).im ^ 2) / δ ^ 2) := by
    have hnsq : (gf 0).re ^ 2 + (gf 0).im ^ 2 = ‖f y‖ ^ 2 := by
      rw [hgf0, Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hnsq]
    exact (contDiff_cutoffChi.differentiable (by simp) _).hasDerivAt
  have ha_fd : HasFDerivAt (fun z ↦ cutoffChi (((gf z).re ^ 2 + (gf z).im ^ 2) / δ ^ 2))
      (χ' • ((δ ^ 2)⁻¹ • Lr2)) 0 := by
    have hcomp := hchi_d.hasFDerivAt.comp 0 ha_arg
    have hsm : (ContinuousLinearMap.toSpanSingleton ℝ χ').comp ((δ ^ 2)⁻¹ • Lr2) =
        χ' • ((δ ^ 2)⁻¹ • Lr2) := by
      apply ContinuousLinearMap.ext; intro v; simp; ring
    rwa [hsm] at hcomp
  -- Factor 2: `b(z) := cpxOmega (gf z) (gE z)`
  let Lb : (ℂ × ℝ) →L[ℝ] ℝ :=
    ((gf 0).re • (Complex.imCLM.comp (fderiv ℝ gE 0)) +
      (gE 0).im • (Complex.reCLM.comp (fderiv ℝ gf 0))) -
    ((gf 0).im • (Complex.reCLM.comp (fderiv ℝ gE 0)) +
      (gE 0).re • (Complex.imCLM.comp (fderiv ℝ gf 0)))
  have hb_fd : HasFDerivAt (fun z ↦ cpxOmega (gf z) (gE z)) Lb 0 :=
    (hr_f.mul hi_E).sub (hi_f.mul hr_E)
  -- Quotient `a * b * gΔ⁻¹`
  have hab_fd := ha_fd.mul hb_fd
  have hinv_fd : HasFDerivAt (fun z ↦ (gΔ z)⁻¹) ((-(gΔ 0 ^ 2)⁻¹) • fderiv ℝ gΔ 0) 0 := by
    have h1 := (hasDerivAt_inv (by rwa [hgΔ0] : gΔ 0 ≠ 0)).hasFDerivAt.comp 0 hgΔ_d.hasFDerivAt
    have hsm : (ContinuousLinearMap.toSpanSingleton ℝ (-(gΔ 0 ^ 2)⁻¹)).comp (fderiv ℝ gΔ 0) =
        (-(gΔ 0 ^ 2)⁻¹) • fderiv ℝ gΔ 0 := by
      apply ContinuousLinearMap.ext; intro v; simp [mul_comm]
    rwa [hsm] at h1
  have hq_fd := hab_fd.mul hinv_fd
  have hval_eval : ∀ v : ℂ × ℝ,
      fderiv ℝ (fun z ↦ h ((U.chart y).symm z)) 0 v =
        (χ' * (2 * ((f y).re * (fderiv ℝ gf 0 v).re +
          (f y).im * (fderiv ℝ gf 0 v).im) / δ ^ 2)) * (ωfE / Δ) +
        (χ / Δ) * (cpxOmega (fderiv ℝ gf 0 v) Ev + cpxOmega (f y) (fderiv ℝ gE 0 v)) -
        χ * ωfE * (fderiv ℝ gΔ 0 v) / Δ ^ 2 := by
    intro v
    have hmul_eq : (fun z ↦ cutoffChi (((gf z).re ^ 2 + (gf z).im ^ 2) / δ ^ 2) *
          cpxOmega (gf z) (gE z) * (gΔ z)⁻¹) =
        ((fun z ↦ cutoffChi (((gf z).re ^ 2 + (gf z).im ^ 2) / δ ^ 2)) *
          (fun z ↦ cpxOmega (gf z) (gE z))) * (fun z ↦ (gΔ z)⁻¹) := rfl
    rw [hev.fderiv_eq, hmul_eq, hq_fd.fderiv]
    have ha0 : cutoffChi (((gf 0).re ^ 2 + (gf 0).im ^ 2) / δ ^ 2) = χ := by
      have hnsq : (gf 0).re ^ 2 + (gf 0).im ^ 2 = ‖f y‖ ^ 2 := by
        rw [hgf0, Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hnsq]
    have hb0 : cpxOmega (gf 0) (gE 0) = ωfE := by rw [hgf0, hgE0]
    simp only [add_apply, smul_apply, Pi.mul_apply, smul_eq_mul]
    rw [ha0, hb0, hgΔ0]
    simp only [Lr2, Lb, sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, hgf0, hgE0, cpxOmega_def]
    field_simp [hΔ_ne, hδ_pos.ne']
    ring
  refine ⟨?_, ?_⟩
  · change fderiv ℝ (fun z ↦ h ((U.chart y).symm z)) 0 (1, 0) = _
    rw [hval_eval (1, 0)]; rfl
  · change fderiv ℝ (fun z ↦ h ((U.chart y).symm z)) 0 (Complex.I, 0) = _
    rw [hval_eval (Complex.I, 0)]; rfl

private theorem conformal_reeb_pos_collar
    (U : UniformContactAtlas α)
    {M c₀ k C_χ : ℝ} (hM_pos : 0 < M) (hc₀_pos : 0 < c₀) (hk_pos : 0 < k)
    (hCχ_nn : 0 ≤ C_χ) (hCχ_bound : ∀ t : ℝ, |deriv cutoffChi t| ≤ C_χ)
    {f : Y → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f)
    (hΔ_ge : ∀ y : Y, ‖f y‖ < c₀ → (c₀ ^ 2 / 2) * k ≤ horizDet U f y)
    (hΔ_pos : ∀ y : Y, ‖f y‖ < c₀ → 0 < horizDet U f y)
    {y : Y} (hy0 : f y ≠ 0) (hlt : ‖f y‖ < c₀)
    (hX1f : ‖dX1 U f y‖ ≤ M * Real.sqrt k)
    (hX2f : ‖dX2 U f y‖ ≤ M * Real.sqrt k)
    (hE_b : ‖reebErr U k f y‖ ≤ M * Real.sqrt k)
    (hX1E : ‖dX1 U (reebErr U k f) y‖ ≤ M * k)
    (hX2E : ‖dX2 U (reebErr U k f) y‖ ≤ M * k)
    (h11 : ‖dX11 U f y‖ ≤ M * k) (h12 : ‖dX12 U f y‖ ≤ M * k)
    (h21 : ‖dX21 U f y‖ ≤ M * k) (h22 : ‖dX22 U f y‖ ≤ M * k)
    (hsqk_gt : 8 * M / c₀ +
      64 * C_χ * M ^ 3 * (2 / c₀ ^ 2) * c₀ / (c₀ / 2) ^ 2 +
      16 * M ^ 2 * (2 / c₀ ^ 2) +
      64 * M ^ 4 * (2 / c₀ ^ 2) ^ 2 < Real.sqrt k) :
    let h : Y → ℝ := fun x ↦
      if ‖f x‖ < c₀ then
        cutoffChi (‖f x‖ ^ 2 / (c₀ / 2) ^ 2) * cpxOmega (f x) (reebErr U k f x) / horizDet U f x
      else 0
    0 < k * ‖f y‖ ^ 2 + cpxOmega (f y) (reebErr U k f y) +
      dX2 U h y * cpxOmega (f y) (dX1 U f y) -
      dX1 U h y * cpxOmega (f y) (dX2 U f y) := by
  intro h
  set δ : ℝ := c₀ / 2
  set C_Δ : ℝ := 2 / c₀ ^ 2
  set C_tot : ℝ :=
    8 * M / c₀ +
    64 * C_χ * M ^ 3 * C_Δ * c₀ / δ ^ 2 +
    16 * M ^ 2 * C_Δ +
    64 * M ^ 4 * C_Δ ^ 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hCΔ_pos : 0 < C_Δ := div_pos two_pos (sq_pos_of_pos hc₀_pos)
  have hsqk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  set r := ‖f y‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hy0
  have hr_sq : (f y).re ^ 2 + (f y).im ^ 2 = r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  obtain ⟨hdh1, hdh2⟩ := dX1_dX2_conformal_exponent U hc₀_pos hf hΔ_pos hlt
  set χ := cutoffChi (r ^ 2 / δ ^ 2)
  set χ' := deriv cutoffChi (r ^ 2 / δ ^ 2)
  set Δ := horizDet U f y
  set Ev := reebErr U k f y
  set ωfE := cpxOmega (f y) Ev
  set p1 := cpxOmega (f y) (dX1 U f y)
  set p2 := cpxOmega (f y) (dX2 U f y)
  set X1χ := χ' * (2 * ((f y).re * (dX1 U f y).re + (f y).im * (dX1 U f y).im) / δ ^ 2)
  set X2χ := χ' * (2 * ((f y).re * (dX2 U f y).re + (f y).im * (dX2 U f y).im) / δ ^ 2)
  have hΔp : 0 < Δ := hΔ_pos y hlt
  have hΔ_eq_det : Δ = (dX1 U f y).re * (dX2 U f y).im - (dX1 U f y).im * (dX2 U f y).re := rfl
  have hΔ_lb : (c₀ ^ 2 / 2) * k ≤ Δ := hΔ_ge y hlt
  have hΔ_inv : 1 / Δ ≤ C_Δ / k := by
    rw [div_le_div_iff₀ hΔp hk_pos]
    have h1 : C_Δ * ((c₀ ^ 2 / 2) * k) = k := by
      dsimp only [C_Δ]; field_simp [hc₀_pos.ne']
    calc 1 * k = C_Δ * ((c₀ ^ 2 / 2) * k) := by rw [one_mul, h1]
      _ ≤ C_Δ * Δ := mul_le_mul_of_nonneg_left hΔ_lb hCΔ_pos.le
  have hid := reeb_cancel_identity (f y).re (f y).im Ev.re Ev.im
    (dX1 U f y).re (dX1 U f y).im (dX2 U f y).re (dX2 U f y).im
    (dX1 U (reebErr U k f) y).re (dX1 U (reebErr U k f) y).im
    (dX2 U (reebErr U k f) y).re (dX2 U (reebErr U k f) y).im
    X1χ X2χ (dX1 U (horizDet U f) y) (dX2 U (horizDet U f) y) χ Δ k
    hΔp.ne' hΔ_eq_det
  rw [hr_sq] at hid
  have hlhs : k * r ^ 2 + ωfE + dX2 U h y * p1 - dX1 U h y * p2 =
      k * r ^ 2 + (1 - χ) * ωfE +
        (X2χ * p1 - X1χ * p2) * (ωfE / Δ) +
        (χ / Δ) * (cpxOmega (f y) (dX2 U (reebErr U k f) y) * p1 -
          cpxOmega (f y) (dX1 U (reebErr U k f) y) * p2) -
        (χ * ωfE / Δ ^ 2) * (dX2 U (horizDet U f) y * p1 - dX1 U (horizDet U f) y * p2) := by
    rw [hdh1, hdh2]
    dsimp only [cpxOmega_def, ωfE, p1, p2] at hid ⊢
    linear_combination hid
  change 0 < k * r ^ 2 + ωfE + dX2 U h y * p1 - dX1 U h y * p2
  rw [hlhs]
  have hωfE_b : |ωfE| ≤ 2 * M * r * Real.sqrt k := by
    calc |ωfE| ≤ 2 * r * ‖Ev‖ := abs_cpxOmega_le (f y) Ev
      _ ≤ 2 * r * (M * Real.sqrt k) := mul_le_mul_of_nonneg_left hE_b (by positivity)
      _ = 2 * M * r * Real.sqrt k := by ring
  have hp1_b : |p1| ≤ 2 * M * r * Real.sqrt k := by
    calc |p1| ≤ 2 * r * ‖dX1 U f y‖ := abs_cpxOmega_le (f y) (dX1 U f y)
      _ ≤ 2 * r * (M * Real.sqrt k) := mul_le_mul_of_nonneg_left hX1f (by positivity)
      _ = 2 * M * r * Real.sqrt k := by ring
  have hp2_b : |p2| ≤ 2 * M * r * Real.sqrt k := by
    calc |p2| ≤ 2 * r * ‖dX2 U f y‖ := abs_cpxOmega_le (f y) (dX2 U f y)
      _ ≤ 2 * r * (M * Real.sqrt k) := mul_le_mul_of_nonneg_left hX2f (by positivity)
      _ = 2 * M * r * Real.sqrt k := by ring
  have hχ_nn : 0 ≤ χ := cutoffChi_nonneg _
  have hχ_le1 : χ ≤ 1 := cutoffChi_le_one _
  have hT1 : |(1 - χ) * ωfE| ≤ (8 * M / c₀) * r ^ 2 * Real.sqrt k := by
    by_cases hle : r ≤ c₀ / 4
    · have hle' : r ^ 2 / δ ^ 2 ≤ 1 / 4 := by
        rw [div_le_iff₀ (sq_pos_of_pos hδ_pos)]
        have hsq : r ^ 2 ≤ (c₀ / 4) ^ 2 := pow_le_pow_left₀ hr_pos.le hle 2
        have heq : (c₀ / 4) ^ 2 = (1 / 4 : ℝ) * δ ^ 2 := by dsimp only [δ]; ring
        linarith
      have hχ1 : χ = 1 := cutoffChi_eq_one hle'
      rw [hχ1, sub_self, zero_mul, abs_zero]
      positivity
    · have hge : c₀ / 4 < r := not_le.mp hle
      have h1_le : 1 ≤ 4 * r / c₀ := by
        rw [le_div_iff₀ hc₀_pos]; linarith
      have h1mχ : |1 - χ| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
      calc |(1 - χ) * ωfE| = |1 - χ| * |ωfE| := abs_mul _ _
        _ ≤ 1 * (2 * M * r * Real.sqrt k) :=
            mul_le_mul h1mχ hωfE_b (abs_nonneg _) zero_le_one
        _ ≤ (4 * r / c₀) * (2 * M * r * Real.sqrt k) :=
            mul_le_mul_of_nonneg_right h1_le (by positivity)
        _ = (8 * M / c₀) * r ^ 2 * Real.sqrt k := by ring
  have hX1χ_b : |X1χ| ≤ 4 * C_χ * M * r * Real.sqrt k / δ ^ 2 := by
    have hdot : |(f y).re * (dX1 U f y).re + (f y).im * (dX1 U f y).im| ≤
        2 * r * (M * Real.sqrt k) := by
      have h1 : |(f y).re * (dX1 U f y).re| ≤ r * (M * Real.sqrt k) := by
        rw [abs_mul]
        exact mul_le_mul (Complex.abs_re_le_norm _) ((Complex.abs_re_le_norm _).trans hX1f)
          (abs_nonneg _) hr_pos.le
      have h2 : |(f y).im * (dX1 U f y).im| ≤ r * (M * Real.sqrt k) := by
        rw [abs_mul]
        exact mul_le_mul (Complex.abs_im_le_norm _) ((Complex.abs_im_le_norm _).trans hX1f)
          (abs_nonneg _) hr_pos.le
      linarith [abs_add_le ((f y).re * (dX1 U f y).re) ((f y).im * (dX1 U f y).im)]
    dsimp only [X1χ]
    rw [abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (sq_pos_of_pos hδ_pos)]
    have hmul := mul_le_mul (hCχ_bound (r ^ 2 / δ ^ 2))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdot (by norm_num : (0 : ℝ) ≤ 2))
        (sq_nonneg δ))
      (by positivity) hCχ_nn
    calc |χ'| * (2 * |(f y).re * (dX1 U f y).re + (f y).im * (dX1 U f y).im| / δ ^ 2)
        ≤ C_χ * (2 * (2 * r * (M * Real.sqrt k)) / δ ^ 2) := hmul
      _ = 4 * C_χ * M * r * Real.sqrt k / δ ^ 2 := by ring
  have hX2χ_b : |X2χ| ≤ 4 * C_χ * M * r * Real.sqrt k / δ ^ 2 := by
    have hdot : |(f y).re * (dX2 U f y).re + (f y).im * (dX2 U f y).im| ≤
        2 * r * (M * Real.sqrt k) := by
      have h1 : |(f y).re * (dX2 U f y).re| ≤ r * (M * Real.sqrt k) := by
        rw [abs_mul]
        exact mul_le_mul (Complex.abs_re_le_norm _) ((Complex.abs_re_le_norm _).trans hX2f)
          (abs_nonneg _) hr_pos.le
      have h2 : |(f y).im * (dX2 U f y).im| ≤ r * (M * Real.sqrt k) := by
        rw [abs_mul]
        exact mul_le_mul (Complex.abs_im_le_norm _) ((Complex.abs_im_le_norm _).trans hX2f)
          (abs_nonneg _) hr_pos.le
      linarith [abs_add_le ((f y).re * (dX2 U f y).re) ((f y).im * (dX2 U f y).im)]
    dsimp only [X2χ]
    rw [abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (sq_pos_of_pos hδ_pos)]
    have hmul := mul_le_mul (hCχ_bound (r ^ 2 / δ ^ 2))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdot (by norm_num : (0 : ℝ) ≤ 2))
        (sq_nonneg δ))
      (by positivity) hCχ_nn
    calc |χ'| * (2 * |(f y).re * (dX2 U f y).re + (f y).im * (dX2 U f y).im| / δ ^ 2)
        ≤ C_χ * (2 * (2 * r * (M * Real.sqrt k)) / δ ^ 2) := hmul
      _ = 4 * C_χ * M * r * Real.sqrt k / δ ^ 2 := by ring
  have hT2 : |(X2χ * p1 - X1χ * p2) * (ωfE / Δ)| ≤
      (64 * C_χ * M ^ 3 * C_Δ * c₀ / δ ^ 2) * r ^ 2 * Real.sqrt k := by
    have hbr : |X2χ * p1 - X1χ * p2| ≤ 16 * C_χ * M ^ 2 * r ^ 2 * k / δ ^ 2 := by
      have ht1 : |X2χ * p1| ≤ (4 * C_χ * M * r * Real.sqrt k / δ ^ 2) *
          (2 * M * r * Real.sqrt k) := by
        rw [abs_mul]; exact mul_le_mul hX2χ_b hp1_b (abs_nonneg _) (by positivity)
      have ht2 : |X1χ * p2| ≤ (4 * C_χ * M * r * Real.sqrt k / δ ^ 2) *
          (2 * M * r * Real.sqrt k) := by
        rw [abs_mul]; exact mul_le_mul hX1χ_b hp2_b (abs_nonneg _) (by positivity)
      have heq : (4 * C_χ * M * r * Real.sqrt k / δ ^ 2) * (2 * M * r * Real.sqrt k) =
          8 * C_χ * M ^ 2 * r ^ 2 * (Real.sqrt k ^ 2) / δ ^ 2 := by ring
      rw [heq, Real.sq_sqrt hk_pos.le] at ht1 ht2
      have h16 : 8 * C_χ * M ^ 2 * r ^ 2 * k / δ ^ 2 + 8 * C_χ * M ^ 2 * r ^ 2 * k / δ ^ 2 =
          16 * C_χ * M ^ 2 * r ^ 2 * k / δ ^ 2 := by ring
      linarith [abs_sub (X2χ * p1) (X1χ * p2)]
    have hfrac : |ωfE / Δ| ≤ 2 * M * C_Δ * r / Real.sqrt k := by
      rw [abs_div, abs_of_pos hΔp, div_eq_mul_one_div]
      calc |ωfE| * (1 / Δ) ≤ (2 * M * r * Real.sqrt k) * (C_Δ / k) :=
            mul_le_mul hωfE_b hΔ_inv (by positivity) (by positivity)
        _ = 2 * M * C_Δ * r * (Real.sqrt k / (Real.sqrt k ^ 2)) := by
            rw [Real.sq_sqrt hk_pos.le]; ring
        _ = 2 * M * C_Δ * r / Real.sqrt k := by field_simp [hsqk_pos.ne']
    rw [abs_mul]
    calc |X2χ * p1 - X1χ * p2| * |ωfE / Δ|
        ≤ (16 * C_χ * M ^ 2 * r ^ 2 * k / δ ^ 2) * (2 * M * C_Δ * r / Real.sqrt k) :=
          mul_le_mul hbr hfrac (abs_nonneg _) (by positivity)
      _ = (32 * C_χ * M ^ 3 * C_Δ / δ ^ 2) * r * (r ^ 2 * (k / Real.sqrt k)) := by ring
      _ = (32 * C_χ * M ^ 3 * C_Δ / δ ^ 2) * r * (r ^ 2 * Real.sqrt k) := by
          rw [Real.div_sqrt]
      _ ≤ (32 * C_χ * M ^ 3 * C_Δ / δ ^ 2) * c₀ * (r ^ 2 * Real.sqrt k) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hlt.le (by positivity)
      _ = (32 * C_χ * M ^ 3 * C_Δ * c₀ / δ ^ 2) * r ^ 2 * Real.sqrt k := by ring
      _ ≤ (64 * C_χ * M ^ 3 * C_Δ * c₀ / δ ^ 2) * r ^ 2 * Real.sqrt k := by
          have hnn : 0 ≤ (C_χ * M ^ 3 * C_Δ * c₀ / δ ^ 2) * r ^ 2 * Real.sqrt k := by positivity
          have he1 : (32 * C_χ * M ^ 3 * C_Δ * c₀ / δ ^ 2) * r ^ 2 * Real.sqrt k =
              32 * ((C_χ * M ^ 3 * C_Δ * c₀ / δ ^ 2) * r ^ 2 * Real.sqrt k) := by ring
          have he2 : (64 * C_χ * M ^ 3 * C_Δ * c₀ / δ ^ 2) * r ^ 2 * Real.sqrt k =
              64 * ((C_χ * M ^ 3 * C_Δ * c₀ / δ ^ 2) * r ^ 2 * Real.sqrt k) := by ring
          linarith
  have hT3 : |(χ / Δ) * (cpxOmega (f y) (dX2 U (reebErr U k f) y) * p1 -
        cpxOmega (f y) (dX1 U (reebErr U k f) y) * p2)| ≤
      (16 * M ^ 2 * C_Δ) * r ^ 2 * Real.sqrt k := by
    have hω1 : |cpxOmega (f y) (dX1 U (reebErr U k f) y)| ≤ 2 * M * r * k := by
      calc |cpxOmega (f y) (dX1 U (reebErr U k f) y)|
          ≤ 2 * r * ‖dX1 U (reebErr U k f) y‖ := abs_cpxOmega_le _ _
        _ ≤ 2 * r * (M * k) := mul_le_mul_of_nonneg_left hX1E (by positivity)
        _ = 2 * M * r * k := by ring
    have hω2 : |cpxOmega (f y) (dX2 U (reebErr U k f) y)| ≤ 2 * M * r * k := by
      calc |cpxOmega (f y) (dX2 U (reebErr U k f) y)|
          ≤ 2 * r * ‖dX2 U (reebErr U k f) y‖ := abs_cpxOmega_le _ _
        _ ≤ 2 * r * (M * k) := mul_le_mul_of_nonneg_left hX2E (by positivity)
        _ = 2 * M * r * k := by ring
    have hbr : |cpxOmega (f y) (dX2 U (reebErr U k f) y) * p1 -
        cpxOmega (f y) (dX1 U (reebErr U k f) y) * p2| ≤
        8 * M ^ 2 * r ^ 2 * k * Real.sqrt k := by
      have ht1 : |cpxOmega (f y) (dX2 U (reebErr U k f) y) * p1| ≤
          (2 * M * r * k) * (2 * M * r * Real.sqrt k) := by
        rw [abs_mul]; exact mul_le_mul hω2 hp1_b (abs_nonneg _) (by positivity)
      have ht2 : |cpxOmega (f y) (dX1 U (reebErr U k f) y) * p2| ≤
          (2 * M * r * k) * (2 * M * r * Real.sqrt k) := by
        rw [abs_mul]; exact mul_le_mul hω1 hp2_b (abs_nonneg _) (by positivity)
      linarith [abs_sub (cpxOmega (f y) (dX2 U (reebErr U k f) y) * p1)
        (cpxOmega (f y) (dX1 U (reebErr U k f) y) * p2)]
    have hχΔ : |χ / Δ| ≤ C_Δ / k := by
      rw [abs_div, abs_of_nonneg hχ_nn, abs_of_pos hΔp]
      exact (div_le_div_of_nonneg_right hχ_le1 hΔp.le).trans hΔ_inv
    rw [abs_mul]
    calc |χ / Δ| * |cpxOmega (f y) (dX2 U (reebErr U k f) y) * p1 -
            cpxOmega (f y) (dX1 U (reebErr U k f) y) * p2|
        ≤ (C_Δ / k) * (8 * M ^ 2 * r ^ 2 * k * Real.sqrt k) :=
          mul_le_mul hχΔ hbr (abs_nonneg _) (by positivity)
      _ = (8 * M ^ 2 * C_Δ) * r ^ 2 * Real.sqrt k := by field_simp [hk_pos.ne']
      _ ≤ (16 * M ^ 2 * C_Δ) * r ^ 2 * Real.sqrt k := by
          have hnn : 0 ≤ M ^ 2 * C_Δ * r ^ 2 * Real.sqrt k := by positivity
          linarith
  have hT4 : |(χ * ωfE / Δ ^ 2) *
        (dX2 U (horizDet U f) y * p1 - dX1 U (horizDet U f) y * p2)| ≤
      (64 * M ^ 4 * C_Δ ^ 2) * r ^ 2 * Real.sqrt k := by
    obtain ⟨hd1Δ, hd2Δ⟩ := dX1_dX2_horizDet U hf y
    have hX1Δ : |dX1 U (horizDet U f) y| ≤ 4 * M ^ 2 * k * Real.sqrt k := by
      rw [hd1Δ]
      have ha : |cpxOmega (dX11 U f y) (dX2 U f y)| ≤ 2 * (M * k) * (M * Real.sqrt k) := by
        calc |cpxOmega (dX11 U f y) (dX2 U f y)|
            ≤ 2 * ‖dX11 U f y‖ * ‖dX2 U f y‖ := abs_cpxOmega_le _ _
          _ ≤ 2 * (M * k) * (M * Real.sqrt k) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h11 zero_le_two) hX2f
                (norm_nonneg _) (by positivity)
      have hb : |cpxOmega (dX1 U f y) (dX12 U f y)| ≤ 2 * (M * Real.sqrt k) * (M * k) := by
        calc |cpxOmega (dX1 U f y) (dX12 U f y)|
            ≤ 2 * ‖dX1 U f y‖ * ‖dX12 U f y‖ := abs_cpxOmega_le _ _
          _ ≤ 2 * (M * Real.sqrt k) * (M * k) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hX1f zero_le_two) h12
                (norm_nonneg _) (by positivity)
      linarith [abs_add_le (cpxOmega (dX11 U f y) (dX2 U f y))
        (cpxOmega (dX1 U f y) (dX12 U f y))]
    have hX2Δ : |dX2 U (horizDet U f) y| ≤ 4 * M ^ 2 * k * Real.sqrt k := by
      rw [hd2Δ]
      have ha : |cpxOmega (dX21 U f y) (dX2 U f y)| ≤ 2 * (M * k) * (M * Real.sqrt k) := by
        calc |cpxOmega (dX21 U f y) (dX2 U f y)|
            ≤ 2 * ‖dX21 U f y‖ * ‖dX2 U f y‖ := abs_cpxOmega_le _ _
          _ ≤ 2 * (M * k) * (M * Real.sqrt k) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h21 zero_le_two) hX2f
                (norm_nonneg _) (by positivity)
      have hb : |cpxOmega (dX1 U f y) (dX22 U f y)| ≤ 2 * (M * Real.sqrt k) * (M * k) := by
        calc |cpxOmega (dX1 U f y) (dX22 U f y)|
            ≤ 2 * ‖dX1 U f y‖ * ‖dX22 U f y‖ := abs_cpxOmega_le _ _
          _ ≤ 2 * (M * Real.sqrt k) * (M * k) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hX1f zero_le_two) h22
                (norm_nonneg _) (by positivity)
      linarith [abs_add_le (cpxOmega (dX21 U f y) (dX2 U f y))
        (cpxOmega (dX1 U f y) (dX22 U f y))]
    have hbr : |dX2 U (horizDet U f) y * p1 - dX1 U (horizDet U f) y * p2| ≤
        16 * M ^ 3 * r * k ^ 2 := by
      have ht1 : |dX2 U (horizDet U f) y * p1| ≤
          (4 * M ^ 2 * k * Real.sqrt k) * (2 * M * r * Real.sqrt k) := by
        rw [abs_mul]; exact mul_le_mul hX2Δ hp1_b (abs_nonneg _) (by positivity)
      have ht2 : |dX1 U (horizDet U f) y * p2| ≤
          (4 * M ^ 2 * k * Real.sqrt k) * (2 * M * r * Real.sqrt k) := by
        rw [abs_mul]; exact mul_le_mul hX1Δ hp2_b (abs_nonneg _) (by positivity)
      have heq : (4 * M ^ 2 * k * Real.sqrt k) * (2 * M * r * Real.sqrt k) =
          8 * M ^ 3 * r * k * Real.sqrt k ^ 2 := by ring
      rw [heq, Real.sq_sqrt hk_pos.le] at ht1 ht2
      linarith [abs_sub (dX2 U (horizDet U f) y * p1) (dX1 U (horizDet U f) y * p2)]
    have hfac : |χ * ωfE / Δ ^ 2| ≤ 2 * M * C_Δ ^ 2 * r * Real.sqrt k / k ^ 2 := by
      have hΔ2 : 1 / Δ ^ 2 ≤ C_Δ ^ 2 / k ^ 2 := by
        have := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / Δ) hΔ_inv 2
        simpa [div_pow, one_pow] using this
      rw [abs_div, abs_mul, abs_of_nonneg hχ_nn, abs_of_pos (sq_pos_of_pos hΔp),
        div_eq_mul_one_div]
      have hnum : χ * |ωfE| ≤ 2 * M * r * Real.sqrt k :=
        (mul_le_mul_of_nonneg_right hχ_le1 (abs_nonneg _)).trans (by simpa using hωfE_b)
      calc χ * |ωfE| * (1 / Δ ^ 2) ≤ (2 * M * r * Real.sqrt k) * (C_Δ ^ 2 / k ^ 2) :=
            mul_le_mul hnum hΔ2 (by positivity) (by positivity)
        _ = 2 * M * C_Δ ^ 2 * r * Real.sqrt k / k ^ 2 := by ring
    rw [abs_mul]
    calc |χ * ωfE / Δ ^ 2| * |dX2 U (horizDet U f) y * p1 - dX1 U (horizDet U f) y * p2|
        ≤ (2 * M * C_Δ ^ 2 * r * Real.sqrt k / k ^ 2) * (16 * M ^ 3 * r * k ^ 2) :=
          mul_le_mul hfac hbr (abs_nonneg _) (by positivity)
      _ = (32 * M ^ 4 * C_Δ ^ 2) * r ^ 2 * Real.sqrt k := by
          field_simp [hk_pos.ne']; ring
      _ ≤ (64 * M ^ 4 * C_Δ ^ 2) * r ^ 2 * Real.sqrt k := by
          have hnn : 0 ≤ M ^ 4 * C_Δ ^ 2 * r ^ 2 * Real.sqrt k := by positivity
          linarith
  have hmain : C_tot * r ^ 2 * Real.sqrt k < k * r ^ 2 := by
    have h1 := mul_lt_mul_of_pos_right hsqk_gt (mul_pos (sq_pos_of_pos hr_pos) hsqk_pos)
    have h2 : Real.sqrt k * (r ^ 2 * Real.sqrt k) = k * r ^ 2 := by
      rw [show Real.sqrt k * (r ^ 2 * Real.sqrt k) = (Real.sqrt k ^ 2) * r ^ 2 by ring,
        Real.sq_sqrt hk_pos.le]
    linarith
  have h1 := (neg_abs_le ((1 - χ) * ωfE)).trans' (neg_le_neg hT1)
  have h2 := (neg_abs_le ((X2χ * p1 - X1χ * p2) * (ωfE / Δ))).trans' (neg_le_neg hT2)
  have h3 := (neg_abs_le ((χ / Δ) * (cpxOmega (f y) (dX2 U (reebErr U k f) y) * p1 -
      cpxOmega (f y) (dX1 U (reebErr U k f) y) * p2))).trans' (neg_le_neg hT3)
  have h4 := (le_abs_self ((χ * ωfE / Δ ^ 2) *
      (dX2 U (horizDet U f) y * p1 - dX1 U (horizDet U f) y * p2))).trans hT4
  have hsum : C_tot * r ^ 2 * Real.sqrt k =
      (8 * M / c₀) * r ^ 2 * Real.sqrt k +
      (64 * C_χ * M ^ 3 * C_Δ * c₀ / δ ^ 2) * r ^ 2 * Real.sqrt k +
      (16 * M ^ 2 * C_Δ) * r ^ 2 * Real.sqrt k +
      (64 * M ^ 4 * C_Δ ^ 2) * r ^ 2 * Real.sqrt k := by
    dsimp only [C_tot]; ring
  linarith

/-- **Conformal Reeb-positive asymptotically holomorphic section**: on any closed contact
three-manifold `(Y, α)` equipped with a `UniformContactAtlas`, there exist a smooth section
`f : Y → ℂ`, a threshold `c₀ > 0`, and a strictly positive smooth conformal factor
`g : C^∞⟮𝓘(ℝ, E), Y; ℝ⟯` such that `horizDet U f y > 0` whenever `‖f y‖ < c₀`, and the rescaled
contact form `β = SmoothForm.funSMulₗ g α` satisfies
`circleAngularForm (pageProj f y) ![mfderiv 𝓘(ℝ, E) (𝓡 1) (pageProj f) y (β.reebVectorField y)] > 0`
at every point `y` with `f y ≠ 0`. -/
theorem exists_conformal_reeb_positive_section
    [CompactSpace Y]
    (hα : α.IsContactForm) :
    ∃ (c₀ : ℝ) (f : Y → ℂ) (g : C^∞⟮𝓘(ℝ, E), Y; ℝ⟯),
      0 < c₀ ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f ∧
      (∀ y : Y, 0 < g y) ∧
      (SmoothForm.funSMulₗ g α).IsContactForm ∧
      (∀ y : Y, ‖f y‖ < c₀ → 0 < horizDet U f y) ∧
      (∀ y : Y, f y ≠ 0 →
        0 < circleAngularForm (pageProj f y)
          ![mfderiv 𝓘(ℝ, E) (𝓡 1) (pageProj f) y
            ((SmoothForm.funSMulₗ g α).reebVectorField y)]) := by
  obtain ⟨M, c₀, k₀, hM_pos, hc₀_pos, hk₀_ge, hsec⟩ :=
    exists_asymptoticallyHolomorphic_transverse_section U
  obtain ⟨C_χ, hCχ_nn, hCχ_bound⟩ := exists_deriv_cutoffChi_bound
  set δ : ℝ := c₀ / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  set C_Δ : ℝ := 2 / c₀ ^ 2
  set C_tot : ℝ :=
    8 * M / c₀ +
    64 * C_χ * M ^ 3 * C_Δ * c₀ / δ ^ 2 +
    16 * M ^ 2 * C_Δ +
    64 * M ^ 4 * C_Δ ^ 2
  have hCΔ_pos : 0 < C_Δ := div_pos two_pos (sq_pos_of_pos hc₀_pos)
  have hCtot_pos : 0 < C_tot := by
    have h1 : 0 < 8 * M / c₀ := div_pos (by linarith) hc₀_pos
    have h2 : 0 ≤ 64 * C_χ * M ^ 3 * C_Δ * c₀ / δ ^ 2 := by positivity
    have h3 : 0 ≤ 16 * M ^ 2 * C_Δ := by positivity
    have h4 : 0 ≤ 64 * M ^ 4 * C_Δ ^ 2 := by positivity
    dsimp only [C_tot]; linarith
  set k : ℝ := max (max k₀ (2 * M ^ 2 / c₀ ^ 2 + 1)) ((C_tot + 1) ^ 2)
  have hk_ge_k0 : k₀ ≤ k := (le_max_left _ _).trans (le_max_left _ _)
  have hk_ge1 : 1 ≤ k := hk₀_ge.trans hk_ge_k0
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk_ge1
  have hsqk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hk_M : 2 * M ^ 2 / c₀ ^ 2 < k := by
    have h1 : 2 * M ^ 2 / c₀ ^ 2 + 1 ≤ k := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  have hsqk_gt_Ctot : C_tot < Real.sqrt k := by
    have h1 : (C_tot + 1) ^ 2 ≤ k := le_max_right _ _
    have h2 : C_tot + 1 ≤ Real.sqrt k := by
      have := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by linarith)] at this
    linarith
  obtain ⟨f, hf, hbounds, htrans⟩ := hsec hk_ge_k0
  have hΔ_ge : ∀ y : Y, ‖f y‖ < c₀ → (c₀ ^ 2 / 2) * k ≤ horizDet U f y := by
    intro y hy
    have hdel : c₀ * Real.sqrt k ≤ ‖delHor U f y‖ := htrans y hy
    have hdbar : ‖dbarHor U f y‖ ≤ M := (hbounds y).2.2.2.1
    rw [horizDet_eq_sq_sub_sq U f y]
    have h1 : c₀ ^ 2 * k ≤ ‖delHor U f y‖ ^ 2 := by
      have := pow_le_pow_left₀ (mul_nonneg hc₀_pos.le hsqk_pos.le) hdel 2
      rwa [mul_pow, Real.sq_sqrt hk_pos.le] at this
    have h2 : ‖dbarHor U f y‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdbar 2
    have h3 : M ^ 2 < (c₀ ^ 2 / 2) * k := by
      have hmul := mul_lt_mul_of_pos_left hk_M (sq_pos_of_pos hc₀_pos)
      have heq : c₀ ^ 2 * (2 * M ^ 2 / c₀ ^ 2) = 2 * M ^ 2 := by
        field_simp [hc₀_pos.ne']
      rw [heq] at hmul
      linarith
    linarith
  have hΔ_pos : ∀ y : Y, ‖f y‖ < c₀ → 0 < horizDet U f y := fun y hy ↦
    lt_of_lt_of_le (mul_pos (div_pos (sq_pos_of_pos hc₀_pos) two_pos) hk_pos) (hΔ_ge y hy)
  let h : Y → ℝ := fun y ↦
    if ‖f y‖ < c₀ then
      cutoffChi (‖f y‖ ^ 2 / δ ^ 2) * cpxOmega (f y) (reebErr U k f y) / horizDet U f y
    else 0
  have hh_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h := by
    intro y
    by_cases hy : ‖f y‖ < c₀
    · have hopen : IsOpen {x : Y | ‖f x‖ < c₀} :=
        isOpen_lt hf.continuous.norm continuous_const
      have hnsq_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
          (fun x ↦ ((f x).re ^ 2 + (f x).im ^ 2) / δ ^ 2) := by
        have hre : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x ↦ (f x).re) :=
          Complex.reCLM.contDiff.contMDiff.comp hf
        have him : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x ↦ (f x).im) :=
          Complex.imCLM.contDiff.contMDiff.comp hf
        exact ((hre.pow 2).add (him.pow 2)).div_const (δ ^ 2)
      have hchi_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
          (fun x ↦ cutoffChi (((f x).re ^ 2 + (f x).im ^ 2) / δ ^ 2)) :=
        contDiff_cutoffChi.contMDiff.comp hnsq_cd
      have hω_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x ↦ cpxOmega (f x) (reebErr U k f x)) := by
        have hf_re := Complex.reCLM.contDiff.contMDiff.comp hf
        have hf_im := Complex.imCLM.contDiff.contMDiff.comp hf
        have hE_re := Complex.reCLM.contDiff.contMDiff.comp (contMDiff_reebErr U k hf)
        have hE_im := Complex.imCLM.contDiff.contMDiff.comp (contMDiff_reebErr U k hf)
        exact (hf_re.mul hE_im).sub (hf_im.mul hE_re)
      have hnum_cd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
          (fun x ↦ cutoffChi (((f x).re ^ 2 + (f x).im ^ 2) / δ ^ 2) *
            cpxOmega (f x) (reebErr U k f x) * (horizDet U f x)⁻¹) y :=
        ((hchi_cd.mul hω_cd) y).mul
          ((contDiffAt_inv ℝ (hΔ_pos y hy).ne').contMDiffAt.comp y ((contMDiff_horizDet U hf) y))
      have hev : h =ᶠ[𝓝 y] fun x ↦ cutoffChi (((f x).re ^ 2 + (f x).im ^ 2) / δ ^ 2) *
          cpxOmega (f x) (reebErr U k f x) * (horizDet U f x)⁻¹ := by
        filter_upwards [hopen.mem_nhds hy] with x hx
        have hnsq : ‖f x‖ ^ 2 = (f x).re ^ 2 + (f x).im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        simp only [h, hx, ↓reduceIte, hnsq, div_eq_mul_inv]
      exact hnum_cd.congr_of_eventuallyEq hev
    · have hgt : δ < ‖f y‖ := by
        have : c₀ ≤ ‖f y‖ := not_lt.mp hy
        dsimp only [δ]; linarith
      have hopen : IsOpen {x : Y | δ < ‖f x‖} :=
        isOpen_lt continuous_const hf.continuous.norm
      have hev : h =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hgt] with x hx
        dsimp only [h]
        split_ifs with hlt
        · have hge1 : 1 ≤ ‖f x‖ ^ 2 / δ ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hδ_pos), one_mul]
            exact pow_le_pow_left₀ hδ_pos.le hx.le 2
          rw [cutoffChi_eq_zero hge1, zero_mul, zero_div]
        · rfl
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  let g : C^∞⟮𝓘(ℝ, E), Y; ℝ⟯ :=
    ⟨fun y ↦ Real.exp (h y), Real.contDiff_exp.contMDiff.comp hh_smooth⟩
  set β := SmoothForm.funSMulₗ g α
  have hg_pos : ∀ y : Y, 0 < g y := fun y ↦ Real.exp_pos (h y)
  have hβ_contact : β.IsContactForm :=
    (SmoothForm.isContactForm_iff_of_eq_smul (g.contMDiff.of_le (by simp))
      (fun y ↦ (hg_pos y).ne') (fun y ↦ congrFun (SmoothForm.coe_funSMulₗ g α) y)).mpr hα
  refine ⟨c₀, f, g, hc₀_pos, hf, hg_pos, hβ_contact, hΔ_pos, fun y hy0 ↦ ?_⟩
  rw [circleAngularForm_mfderiv_pageProj hf hy0]
  refine div_pos ?_ (sq_pos_of_pos (norm_pos_iff.mpr hy0))
  have hRβ : β.reebVectorField y = Real.exp (-h y) • (α.reebVectorField y +
      dX2 U h y • chartX1 U y - dX1 U h y • chartX2 U y) :=
    reebVectorField_exp_smul U hα hh_smooth y
  have hdf_Rβ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f y (β.reebVectorField y) =
      Real.exp (-h y) • (dReeb U f y +
        dX2 U h y • dX1 U f y - dX1 U h y • dX2 U f y) := by
    rw [hRβ, map_smul, map_sub, map_add, map_smul, map_smul,
      ← dReeb_eq_mfderiv_reebVectorField U hα hf y,
      mfderiv_chartX1 U (hf y), mfderiv_chartX2 U (hf y)]
    rfl
  rw [hdf_Rβ]
  have hcpx_smul : cpxOmega (f y) (Real.exp (-h y) • (dReeb U f y +
        dX2 U h y • dX1 U f y - dX1 U h y • dX2 U f y)) =
      Real.exp (-h y) * cpxOmega (f y) (dReeb U f y +
        dX2 U h y • dX1 U f y - dX1 U h y • dX2 U f y) := by
    dsimp only [cpxOmega_def]; simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
  rw [hcpx_smul]
  refine mul_pos (Real.exp_pos _) ?_
  set r := ‖f y‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hy0
  have hr_sq : (f y).re ^ 2 + (f y).im ^ 2 = r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hdReeb_eq : dReeb U f y = Complex.I * (k : ℂ) * f y + reebErr U k f y := by
    dsimp only [reebErr_def]; ring
  have hω_expand : cpxOmega (f y) (dReeb U f y +
        dX2 U h y • dX1 U f y - dX1 U h y • dX2 U f y) =
      k * r ^ 2 + cpxOmega (f y) (reebErr U k f y) +
        dX2 U h y * cpxOmega (f y) (dX1 U f y) -
        dX1 U h y * cpxOmega (f y) (dX2 U f y) := by
    rw [hdReeb_eq, ← hr_sq]
    dsimp only [cpxOmega_def]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.real_smul,
      zero_mul, one_mul, mul_zero, sub_zero, add_zero]
    ring
  rw [hω_expand]
  obtain ⟨_, hX1f, hX2f, _, hE_b, hX1E, hX2E, h11, h12, h21, h22⟩ := hbounds y
  by_cases hlt : r < c₀
  · exact conformal_reeb_pos_collar U hM_pos hc₀_pos hk_pos hCχ_nn hCχ_bound hf hΔ_ge hΔ_pos
      hy0 hlt hX1f hX2f hE_b hX1E hX2E h11 h12 h21 h22 hsqk_gt_Ctot
  · have hge : c₀ ≤ r := not_lt.mp hlt
    have hgt : δ < ‖f y‖ := by dsimp only [δ]; linarith
    have hopen : IsOpen {x : Y | δ < ‖f x‖} := isOpen_lt continuous_const hf.continuous.norm
    have hev0 : (fun z ↦ h ((U.chart y).symm z)) =ᶠ[𝓝 (0 : ℂ × ℝ)] fun _ ↦ (0 : ℝ) := by
      have hsymm_c : ContinuousAt (U.chart y).symm 0 :=
        ((U.chart y).symm.contMDiffOn.contMDiffAt
          ((U.chart y).open_target.mem_nhds (zero_mem_chart_target U y))).continuousAt
      have h0 : δ < ‖f ((U.chart y).symm 0)‖ := by rwa [chart_symm_zero U y]
      filter_upwards [hsymm_c.eventually (hopen.mem_nhds h0)] with z hz
      dsimp only [h]
      split_ifs with hlt'
      · have hge1 : 1 ≤ ‖f ((U.chart y).symm z)‖ ^ 2 / δ ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hδ_pos), one_mul]
          exact pow_le_pow_left₀ hδ_pos.le (le_of_lt hz) 2
        rw [cutoffChi_eq_zero hge1, zero_mul, zero_div]
      · rfl
    have hd1 : dX1 U h y = 0 := by
      change fderiv ℝ (fun z ↦ h ((U.chart y).symm z)) 0 (1, 0) = 0
      rw [hev0.fderiv_eq]; simp
    have hd2 : dX2 U h y = 0 := by
      change fderiv ℝ (fun z ↦ h ((U.chart y).symm z)) 0 (Complex.I, 0) = 0
      rw [hev0.fderiv_eq]; simp
    rw [hd1, hd2, zero_mul, zero_mul, add_zero, sub_zero]
    have hω : |cpxOmega (f y) (reebErr U k f y)| ≤ (8 * M / c₀) * r ^ 2 * Real.sqrt k := by
      have h1 : |cpxOmega (f y) (reebErr U k f y)| ≤ 2 * M * r * Real.sqrt k := by
        calc |cpxOmega (f y) (reebErr U k f y)| ≤ 2 * r * ‖reebErr U k f y‖ := abs_cpxOmega_le _ _
          _ ≤ 2 * r * (M * Real.sqrt k) := mul_le_mul_of_nonneg_left hE_b (by positivity)
          _ = 2 * M * r * Real.sqrt k := by ring
      have h2 : 1 ≤ 4 * r / c₀ := by rw [le_div_iff₀ hc₀_pos]; linarith
      calc |cpxOmega (f y) (reebErr U k f y)| ≤ 1 * (2 * M * r * Real.sqrt k) := by linarith
        _ ≤ (4 * r / c₀) * (2 * M * r * Real.sqrt k) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (8 * M / c₀) * r ^ 2 * Real.sqrt k := by ring
    have h8_le : 8 * M / c₀ ≤ C_tot := by
      dsimp only [C_tot]
      have : 0 ≤ 64 * C_χ * M ^ 3 * C_Δ * c₀ / δ ^ 2 +
          16 * M ^ 2 * C_Δ + 64 * M ^ 4 * C_Δ ^ 2 := by positivity
      linarith
    have hmain : (8 * M / c₀) * r ^ 2 * Real.sqrt k < k * r ^ 2 := by
      have hlt' : 8 * M / c₀ < Real.sqrt k := lt_of_le_of_lt h8_le hsqk_gt_Ctot
      have h1 := mul_lt_mul_of_pos_right hlt' (mul_pos (sq_pos_of_pos hr_pos) hsqk_pos)
      have h2 : Real.sqrt k * (r ^ 2 * Real.sqrt k) = k * r ^ 2 := by
        rw [show Real.sqrt k * (r ^ 2 * Real.sqrt k) = (Real.sqrt k ^ 2) * r ^ 2 by ring,
          Real.sq_sqrt hk_pos.le]
      linarith
    linarith [neg_abs_le (cpxOmega (f y) (reebErr U k f y))]

end ReebPositivity

end PaperLib.Contact
