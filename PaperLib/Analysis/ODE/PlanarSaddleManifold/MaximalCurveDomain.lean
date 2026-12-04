/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.OpenDomainStability
public import Mathlib.Geometry.Manifold.Immersion
public import TauCeti.Geometry.Manifold.IntegralCurve.Interval
public import TauCeti.Geometry.Manifold.IntegralCurve.Maximal

import PaperLib.Analysis.ODE.Bendixson
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.IntegralCurve.Flow
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Open-Submanifold Maximal Integral Curves & Immersion Criteria

Infrastructure for restricting a `C¹` planar vector field `v : ℝ × ℝ → ℝ × ℝ` to an open
submanifold `⟨U, hU⟩ : TopologicalSpace.Opens (ℝ × ℝ)`, comparing maximal integral curves with
global forward ODE solutions, establishing `C¹` regularity, equilibrium avoidance, and
injectivity on maximal intervals, and verifying immersion from nonvanishing derivatives.

## Main declarations

* `ODE.PlanarSaddleManifold.contMDiff_openSubmanifold_field_sm`: `C¹` smoothness of `v` as a
  section of the tangent bundle of an open subset `U ⊆ ℝ × ℝ`.
* `ODE.PlanarSaddleManifold.isMIntegralCurveOn_lift_open_sm`: lifts a planar ODE solution staying
  in `U` to a manifold integral curve on `⟨U, hU⟩`.
* `ODE.PlanarSaddleManifold.maximalCurve_open_eqOn_Ici_sm`: forward agreement of the
  open-submanifold maximal integral curve with any global forward ODE solution on `[0, ∞)`.
* `ODE.PlanarSaddleManifold.maximalCurve_open_contDiffOn_and_hasDerivAt`: `C¹` regularity and ODE
  derivative identity on the maximal interval of existence.
* `ODE.PlanarSaddleManifold.maximalCurve_open_interval_eq_Ioi_or_univ`: characterization of
  maximal intervals containing `[0, ∞)` as `Set.univ` or `(sInf J, ∞)`.
* `ODE.PlanarSaddleManifold.maximalCurve_open_mem_stableBasinOn_of_tendsto`: stable-basin
  membership along maximal integral curves converging to `p` as `t → ∞`.
* `ODE.PlanarSaddleManifold.maximalCurve_open_ne_eq_and_injOn`: equilibrium avoidance and
  injectivity along convergent maximal integral curves.
* `ODE.PlanarSaddleManifold.contDiff_isImmersion_of_deriv_ne_zero`: `C¹` immersion criterion for
  planar curves with nowhere-vanishing velocity.
-/

@[expose] public section

open Filter Manifold Metric Set Topology
open scoped ContDiff NNReal Topology

noncomputable section

namespace ODE.PlanarSaddleManifold

section MaximalCurveDomain

/-- A `C¹` vector field `v : ℝ × ℝ → ℝ × ℝ` on an open set `U` induces a `C¹` section of
the tangent bundle of the open submanifold `⟨U, hU⟩`. -/
lemma contMDiff_openSubmanifold_field_sm {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {v : ℝ × ℝ → ℝ × ℝ} (hv : ContDiffOn ℝ 1 v U) :
    let M : TopologicalSpace.Opens (ℝ × ℝ) := ⟨U, hU⟩
    let vM : (x : M) → TangentSpace 𝓘(ℝ, ℝ × ℝ) x := fun x ↦ v x.1
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent 1
      (fun x : M ↦ (⟨x, vM x⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) := by
  intro M vM x
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  have hv_at : ContDiffAt ℝ 1 v (x : ℝ × ℝ) := hv.contDiffAt (hU.mem_nhds x.2)
  have hcoord :
      (fun y : M ↦
        (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : M → Type _) x ⟨y, vM y⟩).2) =ᶠ[𝓝 x]
      (fun y : M ↦ v (y : ℝ × ℝ)) := by
    have htriv_open :
        (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : M → Type _) x).baseSet ∈ 𝓝 x :=
      (trivializationAt (ℝ × ℝ)
        (TangentSpace 𝓘(ℝ, ℝ × ℝ) : M → Type _) x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt (ℝ × ℝ) _ x)
    filter_upwards [htriv_open,
      TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
        (I := 𝓘(ℝ, ℝ × ℝ)) (U := M) x] with y hy hsymm
    have hproj :
        (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : M → Type _) x ⟨y, vM y⟩).2 =
          (trivializationAt (ℝ × ℝ)
            (TangentSpace 𝓘(ℝ, ℝ × ℝ) : M → Type _) x).continuousLinearMapAt
            ℝ y (vM y) :=
      ((trivializationAt (ℝ × ℝ)
        (TangentSpace 𝓘(ℝ, ℝ × ℝ) : M → Type _) x).continuousLinearMapAt_apply_of_mem
        (R := ℝ) hy (vM y)).symm
    rw [hproj]
    let z : ℝ × ℝ := (trivializationAt (ℝ × ℝ)
      (TangentSpace 𝓘(ℝ, ℝ × ℝ) : M → Type _) x).continuousLinearMapAt ℝ y (vM y)
    have hz1 : (trivializationAt (ℝ × ℝ)
        (TangentSpace 𝓘(ℝ, ℝ × ℝ) : M → Type _) x).symmL ℝ y z = vM y :=
      (trivializationAt (ℝ × ℝ)
        (TangentSpace 𝓘(ℝ, ℝ × ℝ) : M → Type _) x).symmL_continuousLinearMapAt hy (vM y)
    have hz2 : TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) y
          ((trivializationAt (ℝ × ℝ)
            (TangentSpace 𝓘(ℝ, ℝ × ℝ) : M → Type _) x).symmL ℝ y z) =
        (trivializationAt (ℝ × ℝ)
          (TangentSpace 𝓘(ℝ, ℝ × ℝ) : ℝ × ℝ → Type _) (x : ℝ × ℝ)).symmL ℝ
          (y : ℝ × ℝ) z :=
      hsymm z
    rw [hz1] at hz2
    have hmodel :
        (trivializationAt (ℝ × ℝ)
          (TangentSpace 𝓘(ℝ, ℝ × ℝ) : ℝ × ℝ → Type _) (x : ℝ × ℝ)).symmL ℝ
          (y : ℝ × ℝ) z = z := by
      rw [TangentBundle.symmL_trivializationAt_eq_core (by simp)]
      have hc := tangentBundleCore_coordChange_model_space (I := 𝓘(ℝ, ℝ × ℝ))
        (x : ℝ × ℝ) (y : ℝ × ℝ) (y : ℝ × ℝ)
      exact DFunLike.congr_fun hc z
    rw [hmodel, TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at hz2
    exact hz2.symm
  have hv_mdiff : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 1 (fun y : M ↦ v (y : ℝ × ℝ)) x :=
    hv_at.contMDiffAt.comp x (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (U := M) x)
  exact hv_mdiff.congr_of_eventuallyEq hcoord

/-- Lifts a planar ODE solution taking values in an open set `U` to a manifold integral curve of
the restricted vector field on `⟨U, hU⟩`. -/
lemma isMIntegralCurveOn_lift_open_sm {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {v : ℝ × ℝ → ℝ × ℝ} {s : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hmem : ∀ t ∈ s, γ t ∈ U) (hderiv : ∀ t ∈ s, HasDerivWithinAt γ (v (γ t)) s t)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ U) [DecidablePred (· ∈ U)] :
    let M : TopologicalSpace.Opens (ℝ × ℝ) := ⟨U, hU⟩
    let vM : (x : M) → TangentSpace 𝓘(ℝ, ℝ × ℝ) x := fun x ↦ v x.1
    let γM : ℝ → M := fun t ↦ if h : γ t ∈ U then ⟨γ t, h⟩ else ⟨x₀, hx₀⟩
    IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ × ℝ)) γM vM s := by
  intro M vM γM t ht
  have hγM_val : ∀ r ∈ s, (γM r : ℝ × ℝ) = γ r := fun r hr ↦ by
    dsimp only [γM]; rw [dite_eq_left (hmem r hr)]
  have hγt : (γM t : ℝ × ℝ) = γ t := hγM_val t ht
  have hcont_val : ContinuousWithinAt (fun r ↦ (γM r : ℝ × ℝ)) s t :=
    (hderiv t ht).continuousWithinAt.congr hγM_val hγt
  have hcont : ContinuousWithinAt γM s t := tendsto_subtype_rng.mpr hcont_val
  refine ⟨hcont, ?_⟩
  have hchart_eq : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) t γM =ᶠ[𝓝[s] t] γ := by
    have hsrc : ∀ᶠ r in 𝓝[s] t, γM r ∈ (chartAt (ℝ × ℝ) (γM t)).source :=
      hcont.preimage_mem_nhdsWithin (chart_source_mem_nhds (ℝ × ℝ) (γM t))
    filter_upwards [hsrc, self_mem_nhdsWithin] with r _ hrs
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
    rw [extChartAt_coe, TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]
    exact hγM_val r hrs
  have hchart_at : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) t γM t = γ t := by
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
    rw [extChartAt_coe, TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]
    exact hγt
  have hderiv_self :
      HasFDerivWithinAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γM t : ℝ × ℝ))) s t := by
    rw [hγt, ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
    exact (hderiv t ht).hasFDerivWithinAt
  have hderiv_chart :
      HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) t γM)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γM t : ℝ × ℝ))) s t :=
    hderiv_self.congr_of_eventuallyEq hchart_eq hchart_at
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm, id_eq,
    ModelWithCorners.range_eq_univ 𝓘(ℝ, ℝ), preimage_id, inter_univ]
  exact hderiv_chart

/-- Any global forward ODE solution `x` on `[0, ∞)` inside open `U` agrees on `[0, ∞)` with
the maximal integral curve of the restricted vector field starting at `x 0`. -/
lemma maximalCurve_open_eqOn_Ici_sm {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {v : ℝ × ℝ → ℝ × ℝ} (hv : ContDiffOn ℝ 1 v U)
    {x : ℝ → ℝ × ℝ} (hx : IsGlobalForwardODESol v U (x 0) x) :
    let M : TopologicalSpace.Opens (ℝ × ℝ) := ⟨U, hU⟩
    let vM : (z : M) → TangentSpace 𝓘(ℝ, ℝ × ℝ) z := fun z ↦ v z.1
    let x₀M : M := ⟨x 0, hx.mem_domain le_rfl⟩
    Ici (0 : ℝ) ⊆ maximalIntegralCurveInterval (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM x₀M ∧
      EqOn (fun t ↦
        ((maximalIntegralCurve (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM x₀M t : M) : ℝ × ℝ))
        x (Ici 0) := by
  classical
  intro M vM x₀M
  have hvM : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent 1
      (fun z : M ↦ (⟨z, vM z⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) :=
    contMDiff_openSubmanifold_field_sm hU hv
  let γM : ℝ → M := maximalIntegralCurve (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM x₀M
  let J : Set ℝ := maximalIntegralCurveInterval (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM x₀M
  have h0J : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval (hvM x₀M)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_maximalIntegralCurveInterval (M := M)
    (I := 𝓘(ℝ, ℝ × ℝ)) (v := vM) (x := x₀M)) 0 h0J
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  let b : ℝ := δ / 2
  have hb_pos : 0 < b := half_pos hδ_pos
  have hbJ : b ∈ J := hball ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  let xM : ℝ → M := fun t ↦ if h : x t ∈ U then ⟨x t, h⟩ else x₀M
  have hxM_val : ∀ t ∈ Ici (0 : ℝ), (xM t : ℝ × ℝ) = x t := fun t ht ↦ by
    dsimp only [xM]; rw [dite_eq_left (hx.mem_domain ht)]
  have hxM_ic : IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ × ℝ)) xM vM (Ici 0) :=
    isMIntegralCurveOn_lift_open_sm hU (fun t ht ↦ hx.mem_domain ht)
      (fun t ht ↦ hx.hasDerivWithinAt ht) (hx.mem_domain le_rfl)
  have hx0M : xM 0 = x₀M := by apply Subtype.ext; exact hxM_val 0 le_rfl
  have hγM_ic : IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ × ℝ)) γM vM J :=
    isMIntegralCurveOn_maximalIntegralCurve hvM
  have hIcc_sub : Icc 0 b ⊆ J := fun t ht ↦
    hball ⟨by linarith [ht.1], by dsimp [b] at ht; linarith [ht.2]⟩
  have heq_Icc : EqOn γM xM (Icc 0 b) :=
    IsMIntegralCurveOn.eqOn_of_isPreconnected (hγM_ic.mono hIcc_sub)
      (hxM_ic.mono Icc_subset_Ici_self) isPreconnected_Icc ⟨le_rfl, hb_pos.le⟩
      (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) (fun z _ ↦ hvM (γM z))
      (maximalIntegralCurve_zero.trans hx0M.symm)
  have hγb : γM b = xM b := heq_Icc ⟨hb_pos.le, le_rfl⟩
  have hIoi_sub : Ioi (-b) ⊆
      maximalIntegralCurveInterval (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM (xM b) := by
    simpa [zero_sub] using hxM_ic.Ioi_subset_maximalIntegralCurveInterval_of_Ici hb_pos
  have heq_Ioi : EqOn (maximalIntegralCurve (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM (xM b))
      (xM ∘ (· + b)) (Ioi (-b)) := fun t ht ↦
    hxM_ic.eqOn_maximalIntegralCurve_Ici hvM hb_pos (by simpa [zero_sub] using ht)
  have hsub_Ici : Ici (0 : ℝ) ⊆ J := fun t ht ↦ by
    rcases le_or_gt t b with htb | hbt
    · exact hIcc_sub ⟨ht, htb⟩
    · have htb_mem : t - b ∈ Ioi (-b) := by simp only [mem_Ioi]; linarith [show 0 ≤ t from ht]
      have htb_int : t - b ∈
          maximalIntegralCurveInterval (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM (γM b) :=
        hγb ▸ hIoi_sub htb_mem
      have hadd :=
        (TauCeti.mem_maximalIntegralCurveInterval_maximalIntegralCurve_iff hvM hbJ).mp htb_int
      rwa [add_sub_cancel] at hadd
  refine ⟨hsub_Ici, fun t ht ↦ ?_⟩
  rcases le_or_gt t b with htb | hbt
  · change (γM t : ℝ × ℝ) = x t; rw [heq_Icc ⟨ht, htb⟩, hxM_val t ht]
  · have htb_mem : t - b ∈ Ioi (-b) := by simp only [mem_Ioi]; linarith [show 0 ≤ t from ht]
    have hadd_eq : γM t =
        maximalIntegralCurve (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM (γM b) (t - b) := by
      have h := TauCeti.maximalIntegralCurve_add (v := vM) (x := x₀M) (t := b) (s := t - b)
        hvM hbJ (by simpa [add_sub_cancel] using hsub_Ici ht)
      simpa [add_sub_cancel, γM] using h
    change (γM t : ℝ × ℝ) = x t
    rw [hadd_eq, hγb, heq_Ioi htb_mem, Function.comp_apply, sub_add_cancel, hxM_val t ht]

/-- The maximal integral curve of a `C¹` vector field on an open planar domain `U` is `C¹`
and satisfies `HasDerivAt γ (v (γ t)) t` at every point `t` of its maximal interval. -/
lemma maximalCurve_open_contDiffOn_and_hasDerivAt {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {v : ℝ × ℝ → ℝ × ℝ} (hv : ContDiffOn ℝ 1 v U) {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ U) :
    let M : TopologicalSpace.Opens (ℝ × ℝ) := ⟨U, hU⟩
    let vM : (z : M) → TangentSpace 𝓘(ℝ, ℝ × ℝ) z := fun z ↦ v z.1
    let x₀M : M := ⟨x₀, hx₀⟩
    let J : Set ℝ := maximalIntegralCurveInterval (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM x₀M
    let γ : ℝ → ℝ × ℝ := fun t ↦
      ((maximalIntegralCurve (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM x₀M t : M) : ℝ × ℝ)
    ContDiffOn ℝ 1 γ J ∧ ∀ t ∈ J, HasDerivAt γ (v (γ t)) t := by
  intro M vM x₀M J γ
  have hvM : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent 1
      (fun z : M ↦ (⟨z, vM z⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) :=
    contMDiff_openSubmanifold_field_sm hU hv
  have hflow_md :
      ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) 1
        (fun q : M × ℝ ↦ maximalIntegralCurve (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM q.1 q.2)
        (TauCeti.maximalIntegralCurveFlowDomain vM) :=
    TauCeti.contMDiffOn_maximalIntegralCurve (I := 𝓘(ℝ, ℝ × ℝ)) le_rfl hvM
  have hpair_md : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 1
      (fun t : ℝ ↦ (x₀M, t)) J :=
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn
  have hmaps : MapsTo (fun t : ℝ ↦ (x₀M, t)) J (TauCeti.maximalIntegralCurveFlowDomain vM) :=
    fun t ht ↦ TauCeti.mem_maximalIntegralCurveFlowDomain.mpr ht
  have hval_md : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 1 (Subtype.val : M → ℝ × ℝ) := fun z ↦
    (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (U := M) z).of_le le_top
  have hγ_md : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 1 γ J :=
    hval_md.comp_contMDiffOn (hflow_md.comp hpair_md hmaps)
  refine ⟨contMDiffOn_iff_contDiffOn.mp hγ_md, fun t ht ↦ ?_⟩
  have hpush : IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ × ℝ))
      (Subtype.val ∘ maximalIntegralCurve (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM x₀M)
      (fun x : ℝ × ℝ ↦ (v x : TangentSpace 𝓘(ℝ, ℝ × ℝ) x)) J :=
    (isMIntegralCurveOn_maximalIntegralCurve hvM).map_of_mfderiv_eq
      (f := (Subtype.val : M → ℝ × ℝ))
      (fun r _ ↦ (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (U := M)).mdifferentiableAt one_ne_zero)
      (fun r _ ↦ by
        rw [TauCeti.Manifold.mfderiv_subtype_val]
        exact TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := 𝓘(ℝ, ℝ × ℝ))
          (maximalIntegralCurve (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM x₀M r)
          (v (maximalIntegralCurve (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM x₀M r : ℝ × ℝ)))
  exact ((TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mp hpush) t ht).hasDerivAt
    (isOpen_maximalIntegralCurveInterval.mem_nhds ht)

/-- Any maximal integral curve interval in an open domain containing `[0, ∞)` is either
`Set.univ` or `(sInf J, ∞)` with `sInf J < 0`. -/
lemma maximalCurve_open_interval_eq_Ioi_or_univ {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {v : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ U)
    (hIci : Ici (0 : ℝ) ⊆
      maximalIntegralCurveInterval (M := (⟨U, hU⟩ : TopologicalSpace.Opens (ℝ × ℝ)))
        (I := 𝓘(ℝ, ℝ × ℝ)) (fun z ↦ v z.1) ⟨x₀, hx₀⟩) :
    let M : TopologicalSpace.Opens (ℝ × ℝ) := ⟨U, hU⟩
    let vM : (z : M) → TangentSpace 𝓘(ℝ, ℝ × ℝ) z := fun z ↦ v z.1
    let J : Set ℝ := maximalIntegralCurveInterval (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨x₀, hx₀⟩
    (BddBelow J ∧ J = Ioi (sInf J) ∧ sInf J < 0) ∨ (¬ BddBelow J ∧ J = univ) := by
  intro M vM J
  have hJ_open : IsOpen J := isOpen_maximalIntegralCurveInterval
  have hJ_ord : J.OrdConnected := ordConnected_maximalIntegralCurveInterval
  have h0J : (0 : ℝ) ∈ J := hIci le_rfl
  by_cases hbdd : BddBelow J
  · refine Or.inl ⟨hbdd, ?_, ?_⟩
    · ext t
      simp only [mem_Ioi]
      refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
      · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJ_open t ht
        rw [Real.ball_eq_Ioo] at hball
        have hle : sInf J ≤ t - δ / 2 :=
          csInf_le hbdd (hball ⟨by linarith, by linarith⟩)
        linarith
      · obtain ⟨z, hzJ, hz_lt⟩ := exists_lt_of_csInf_lt ⟨0, h0J⟩ ht
        rcases le_or_gt 0 t with ht0 | ht0
        · exact hIci ht0
        · exact hJ_ord.out hzJ h0J ⟨hz_lt.le, ht0.le⟩
    · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
      rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
      have hle : sInf J ≤ -(δ / 2) := csInf_le hbdd (hball ⟨by linarith, by linarith⟩)
      linarith
  · refine Or.inr ⟨hbdd, eq_univ_iff_forall.mpr fun t ↦ ?_⟩
    rw [not_bddBelow_iff] at hbdd
    obtain ⟨z, hzJ, hzt⟩ := hbdd t
    rcases le_or_gt 0 t with ht0 | ht0
    · exact hIci ht0
    · exact hJ_ord.out hzJ h0J ⟨hzt.le, ht0.le⟩

/-- If a maximal integral curve in an open domain `U` is defined on `[0, ∞)` and converges
to `p` as `t → ∞`, then every point on the curve lies in `ODE.stableBasinOn v U p`. -/
lemma maximalCurve_open_mem_stableBasinOn_of_tendsto {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {v : ℝ × ℝ → ℝ × ℝ} (hv : ContDiffOn ℝ 1 v U) {x₀ p : ℝ × ℝ} (hx₀ : x₀ ∈ U)
    (hIci : Ici (0 : ℝ) ⊆
      maximalIntegralCurveInterval (M := (⟨U, hU⟩ : TopologicalSpace.Opens (ℝ × ℝ)))
        (I := 𝓘(ℝ, ℝ × ℝ)) (fun z ↦ v z.1) ⟨x₀, hx₀⟩)
    (hlim : Tendsto
      (fun t ↦ ((maximalIntegralCurve (M := (⟨U, hU⟩ : TopologicalSpace.Opens (ℝ × ℝ)))
        (I := 𝓘(ℝ, ℝ × ℝ)) (fun z ↦ v z.1) ⟨x₀, hx₀⟩ t :
        (⟨U, hU⟩ : TopologicalSpace.Opens (ℝ × ℝ))) : ℝ × ℝ)) atTop (𝓝 p)) :
    let M : TopologicalSpace.Opens (ℝ × ℝ) := ⟨U, hU⟩
    let vM : (z : M) → TangentSpace 𝓘(ℝ, ℝ × ℝ) z := fun z ↦ v z.1
    let J : Set ℝ := maximalIntegralCurveInterval (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨x₀, hx₀⟩
    let γ : ℝ → ℝ × ℝ := fun t ↦
      ((maximalIntegralCurve (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨x₀, hx₀⟩ t : M) : ℝ × ℝ)
    ∀ t ∈ J, γ t ∈ stableBasinOn v U p := by
  intro M vM J γ t ht
  obtain ⟨_, hderiv⟩ := maximalCurve_open_contDiffOn_and_hasDerivAt hU hv hx₀
  have hJ_ord : J.OrdConnected := ordConnected_maximalIntegralCurveInterval
  have hts_mem : ∀ s ∈ Ici (0 : ℝ), t + s ∈ J := fun s hs ↦ by
    have hmax : max 0 (t + s) ∈ J := hIci (le_max_left 0 (t + s))
    exact hJ_ord.out ht hmax ⟨by linarith [show 0 ≤ s from hs], le_max_right 0 (t + s)⟩
  refine ⟨(maximalIntegralCurve (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨x₀, hx₀⟩ t).2,
    fun s ↦ γ (t + s), ?_, ?_⟩
  · refine ⟨by simp, fun s hs ↦
      (maximalIntegralCurve (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨x₀, hx₀⟩ (t + s)).2, fun s hs ↦ ?_⟩
    have hd := (hderiv (t + s) (hts_mem s hs)).scomp s ((hasDerivAt_id s).const_add t)
    change HasDerivWithinAt (fun s ↦ γ (t + s)) (v (γ (t + s))) (Ici 0) s
    dsimp [γ, vM]
    simpa only [Function.comp_def, id_eq, mul_one, one_smul] using
      hd.hasDerivWithinAt (s := Ici 0)
  · exact hlim.comp (tendsto_atTop_add_const_left atTop t tendsto_id)

/-- A maximal integral curve of a `C¹` vector field on open `U` starting away from an
equilibrium `p` and converging to `p` as `t → ∞` never hits `p` and is injective on its
maximal interval. -/
lemma maximalCurve_open_ne_eq_and_injOn {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {v : ℝ × ℝ → ℝ × ℝ} (hv : ContDiffOn ℝ 1 v U) {x₀ p : ℝ × ℝ} (hx₀ : x₀ ∈ U)
    (hpU : p ∈ U) (hp0 : v p = 0) (hne : x₀ ≠ p)
    (hIci : Ici (0 : ℝ) ⊆
      maximalIntegralCurveInterval (M := (⟨U, hU⟩ : TopologicalSpace.Opens (ℝ × ℝ)))
        (I := 𝓘(ℝ, ℝ × ℝ)) (fun z ↦ v z.1) ⟨x₀, hx₀⟩)
    (hlim : Tendsto
      (fun t ↦ ((maximalIntegralCurve (M := (⟨U, hU⟩ : TopologicalSpace.Opens (ℝ × ℝ)))
        (I := 𝓘(ℝ, ℝ × ℝ)) (fun z ↦ v z.1) ⟨x₀, hx₀⟩ t :
        (⟨U, hU⟩ : TopologicalSpace.Opens (ℝ × ℝ))) : ℝ × ℝ)) atTop (𝓝 p)) :
    let M : TopologicalSpace.Opens (ℝ × ℝ) := ⟨U, hU⟩
    let vM : (z : M) → TangentSpace 𝓘(ℝ, ℝ × ℝ) z := fun z ↦ v z.1
    let J : Set ℝ := maximalIntegralCurveInterval (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨x₀, hx₀⟩
    let γ : ℝ → ℝ × ℝ := fun t ↦
      ((maximalIntegralCurve (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM ⟨x₀, hx₀⟩ t : M) : ℝ × ℝ)
    (∀ t ∈ J, γ t ≠ p) ∧ InjOn γ J := by
  classical
  intro M vM J γ
  have hvM : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent 1
      (fun z : M ↦ (⟨z, vM z⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) :=
    contMDiff_openSubmanifold_field_sm hU hv
  let x₀M : M := ⟨x₀, hx₀⟩
  let pM : M := ⟨p, hpU⟩
  have hp_sol : IsGlobalForwardODESol v U ((fun _ : ℝ ↦ p) 0) (fun _ : ℝ ↦ p) :=
    ⟨rfl, fun _ _ ↦ hpU, fun t _ ↦ by
      simpa [hp0] using hasDerivWithinAt_const t (Ici (0 : ℝ)) p⟩
  obtain ⟨hp_Ici, hp_eq_Ici⟩ := maximalCurve_open_eqOn_Ici_sm (x := fun _ : ℝ ↦ p) hU hv hp_sol
  have hp_curve_nonneg : ∀ s : ℝ, 0 ≤ s →
      maximalIntegralCurve (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM pM s = pM := fun s hs ↦
    Subtype.ext (hp_eq_Ici hs)
  have hp_curve : ∀ s : ℝ, maximalIntegralCurve (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM pM s = pM := by
    intro s
    rcases le_or_gt 0 s with hs0 | hs0
    · exact hp_curve_nonneg s hs0
    · have hns : 0 ≤ -s := by linarith
      have hadd := TauCeti.maximalIntegralCurve_add (v := vM) (x := pM) (t := -s) (s := s)
        hvM (hp_Ici hns) (by simpa only [neg_add_cancel] using hp_Ici le_rfl)
      rw [neg_add_cancel, maximalIntegralCurve_zero, hp_curve_nonneg (-s) hns] at hadd
      exact hadd.symm
  have hne_p : ∀ t ∈ J, γ t ≠ p := by
    intro t ht htp
    have htM : maximalIntegralCurve (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM x₀M t = pM :=
      Subtype.ext htp
    have h0J : (0 : ℝ) ∈ J := hIci le_rfl
    have hback := TauCeti.maximalIntegralCurve_add (v := vM) (x := x₀M) (t := t) (s := -t)
      hvM ht (by simpa only [add_neg_cancel] using h0J)
    rw [add_neg_cancel, maximalIntegralCurve_zero, htM, hp_curve] at hback
    exact hne (congrArg Subtype.val hback)
  refine ⟨hne_p, fun t₁ ht₁ t₂ ht₂ heq ↦ ?_⟩
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · let S : ℝ := max 0 (-t₁)
    have ht₁S : 0 ≤ t₁ + S := by linarith [le_max_right (0 : ℝ) (-t₁)]
    have ht₂S : 0 ≤ t₂ + S := by linarith
    let T : ℝ := t₂ - t₁
    have hT : 0 < T := sub_pos.mpr hlt
    have hshift_eq : γ (t₁ + S) = γ (t₂ + S) := by
      have h1M : maximalIntegralCurve (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM x₀M t₁ =
          maximalIntegralCurve (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM x₀M t₂ := Subtype.ext heq
      have ha1 := TauCeti.maximalIntegralCurve_add (v := vM) (x := x₀M) (t := t₁) (s := S)
        hvM ht₁ (hIci ht₁S)
      have ha2 := TauCeti.maximalIntegralCurve_add (v := vM) (x := x₀M) (t := t₂) (s := S)
        hvM ht₂ (hIci ht₂S)
      rw [h1M] at ha1
      exact congrArg Subtype.val (ha1.trans ha2.symm)
    have hper : ∀ n : ℕ, γ (t₁ + S + n * T) = γ (t₁ + S) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hn0 : 0 ≤ t₁ + S + n * T := by positivity
        have hn1 : 0 ≤ t₁ + S + n * T + T := by linarith
        have ha1 := TauCeti.maximalIntegralCurve_add (v := vM) (x := x₀M)
          (t := t₁ + S + n * T) (s := T) hvM (hIci hn0) (hIci hn1)
        have ha2 := TauCeti.maximalIntegralCurve_add (v := vM) (x := x₀M)
          (t := t₁ + S) (s := T) hvM (hIci ht₁S)
          (hIci (by linarith : 0 ≤ t₁ + S + T))
        have hM_ih : maximalIntegralCurve (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM x₀M (t₁ + S + n * T) =
            maximalIntegralCurve (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM x₀M (t₁ + S) := Subtype.ext ih
        rw [hM_ih] at ha1
        have hstep : γ (t₁ + S + (n + 1 : ℕ) * T) = γ (t₁ + S + T) := by
          have hcast : t₁ + S + ((n + 1 : ℕ) : ℝ) * T = t₁ + S + n * T + T := by push_cast; ring
          rw [hcast]
          exact congrArg Subtype.val (ha1.trans ha2.symm)
        have hT_eq : t₁ + S + T = t₂ + S := by dsimp [T]; ring
        rw [hstep, hT_eq, ← hshift_eq]
    have hseq_lim : Tendsto (fun n : ℕ ↦ γ (t₁ + S + n * T)) atTop (𝓝 p) := by
      refine hlim.comp (tendsto_atTop_add_const_left atTop (t₁ + S) ?_)
      exact (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hT
    have heq_p : γ (t₁ + S) = p :=
      tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hper n).symm) hseq_lim
    exact absurd heq_p (hne_p (t₁ + S) (hIci ht₁S))
  · rfl
  · let S : ℝ := max 0 (-t₂)
    have ht₂S : 0 ≤ t₂ + S := by linarith [le_max_right (0 : ℝ) (-t₂)]
    have ht₁S : 0 ≤ t₁ + S := by linarith
    let T : ℝ := t₁ - t₂
    have hT : 0 < T := sub_pos.mpr hgt
    have hshift_eq : γ (t₂ + S) = γ (t₁ + S) := by
      have h2M : maximalIntegralCurve (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM x₀M t₂ =
          maximalIntegralCurve (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM x₀M t₁ := Subtype.ext heq.symm
      have ha1 := TauCeti.maximalIntegralCurve_add (v := vM) (x := x₀M) (t := t₂) (s := S)
        hvM ht₂ (hIci ht₂S)
      have ha2 := TauCeti.maximalIntegralCurve_add (v := vM) (x := x₀M) (t := t₁) (s := S)
        hvM ht₁ (hIci ht₁S)
      rw [h2M] at ha1
      exact congrArg Subtype.val (ha1.trans ha2.symm)
    have hper : ∀ n : ℕ, γ (t₂ + S + n * T) = γ (t₂ + S) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hn0 : 0 ≤ t₂ + S + n * T := by positivity
        have hn1 : 0 ≤ t₂ + S + n * T + T := by linarith
        have ha1 := TauCeti.maximalIntegralCurve_add (v := vM) (x := x₀M)
          (t := t₂ + S + n * T) (s := T) hvM (hIci hn0) (hIci hn1)
        have ha2 := TauCeti.maximalIntegralCurve_add (v := vM) (x := x₀M)
          (t := t₂ + S) (s := T) hvM (hIci ht₂S)
          (hIci (by linarith : 0 ≤ t₂ + S + T))
        have hM_ih : maximalIntegralCurve (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM x₀M (t₂ + S + n * T) =
            maximalIntegralCurve (M := M) (I := 𝓘(ℝ, ℝ × ℝ)) vM x₀M (t₂ + S) := Subtype.ext ih
        rw [hM_ih] at ha1
        have hstep : γ (t₂ + S + (n + 1 : ℕ) * T) = γ (t₂ + S + T) := by
          have hcast : t₂ + S + ((n + 1 : ℕ) : ℝ) * T = t₂ + S + n * T + T := by push_cast; ring
          rw [hcast]
          exact congrArg Subtype.val (ha1.trans ha2.symm)
        have hT_eq : t₂ + S + T = t₁ + S := by dsimp [T]; ring
        rw [hstep, hT_eq, ← hshift_eq]
    have hseq_lim : Tendsto (fun n : ℕ ↦ γ (t₂ + S + n * T)) atTop (𝓝 p) := by
      refine hlim.comp (tendsto_atTop_add_const_left atTop (t₂ + S) ?_)
      exact (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hT
    have heq_p : γ (t₂ + S) = p :=
      tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hper n).symm) hseq_lim
    exact absurd heq_p (hne_p (t₂ + S) (hIci ht₂S))

/-- A `C¹` curve `γ : ℝ → ℝ × ℝ` with everywhere nonvanishing derivative `deriv γ s ≠ 0` is a
`C¹` manifold immersion `Manifold.IsImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 1 γ`. -/
lemma contDiff_isImmersion_of_deriv_ne_zero {γ : ℝ → ℝ × ℝ}
    (hcd : ContDiff ℝ 1 γ) (hderiv : ∀ s : ℝ, deriv γ s ≠ 0) :
    Manifold.IsImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 1 γ := by
  refine ContMDiff.isImmersion_of_injective_mfderiv hcd.contMDiff le_rfl fun s a b hab ↦ ?_
  have hd : HasDerivAt γ (deriv γ s) s := (hcd.differentiable one_ne_zero s).hasDerivAt
  rw [mfderiv_eq_fderiv] at hab
  have hfab : fderiv ℝ γ s (NormedSpace.fromTangentSpace s a) =
      fderiv ℝ γ s (NormedSpace.fromTangentSpace s b) :=
    (NormedSpace.fromTangentSpace (γ s)).symm.injective hab
  have h1 :
      fderiv ℝ γ s (NormedSpace.fromTangentSpace s a - NormedSpace.fromTangentSpace s b) = 0 := by
    rw [map_sub, hfab, sub_self]
  have h2 :
      (NormedSpace.fromTangentSpace s a - NormedSpace.fromTangentSpace s b) • deriv γ s = 0 := by
    simpa [hd.hasFDerivAt.fderiv] using h1
  have hsub0 : NormedSpace.fromTangentSpace s a = NormedSpace.fromTangentSpace s b :=
    sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right (hderiv s))
  exact (NormedSpace.fromTangentSpace s).injective hsub0

end MaximalCurveDomain

end ODE.PlanarSaddleManifold
