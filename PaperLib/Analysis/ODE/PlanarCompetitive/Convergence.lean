/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.AutonomousFlow
public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.OmegaLimitCompact
public import PaperLib.Analysis.ODE.PlanarCompetitive.Comparison

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Geometry.Manifold.IntegralCurve.Flow
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Planar Competitive Systems: Hirsch's Convergence Theorem

Open-submanifold flow bridge, Hirsch's nonordering dichotomy on precompact $\omega$-limit sets,
`ODE.tendsto_equilibrium_of_planarStronglyCompetitiveOn`, and active/sharpness witnesses for planar
strongly competitive systems on open convex rectangles $I \times J \subseteq \mathbb{R}^2$.

## Main declarations

* `ODE.tendsto_equilibrium_of_planarStronglyCompetitiveOn`.
* `ODE.exists_planarStronglyCompetitiveOn_convergence_witness`,
  `ODE.not_tendsto_rotation_noncompetitive_counterexample`.
-/

@[expose] public section

open Filter Manifold Metric Set Topology
open scoped ContDiff Topology

noncomputable section

namespace ODE

/-! ### 3. Hirsch's Planar Competitive Convergence Theorem -/

section HirschConvergence

private lemma contMDiff_openSubmanifold_field {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U) {v : E → E} (hv : ContDiffOn ℝ 1 v U) :
    let M : TopologicalSpace.Opens E := ⟨U, hU⟩
    let vM : (x : M) → TangentSpace 𝓘(ℝ, E) x := fun x ↦ v x.1
    CMDiff 1 (fun x : M ↦ (⟨x, vM x⟩ : TangentBundle 𝓘(ℝ, E) M)) := by
  intro M vM x
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  have hv_at : ContDiffAt ℝ 1 v (x : E) := hv.contDiffAt (hU.mem_nhds x.2)
  have hcoord :
      (fun y : M ↦
        (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x ⟨y, vM y⟩).2) =ᶠ[𝓝 x]
      (fun y : M ↦ v (y : E)) := by
    have htriv_open :
        (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x).baseSet ∈ 𝓝 x :=
      (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt E _ x)
    filter_upwards [htriv_open,
      TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
        (I := 𝓘(ℝ, E)) (U := M) x] with y hy hsymm
    have hproj :
        (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x ⟨y, vM y⟩).2 =
          (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x).continuousLinearMapAt
            ℝ y (vM y) :=
      ((trivializationAt E
        (TangentSpace 𝓘(ℝ, E) : M → Type _) x).continuousLinearMapAt_apply_of_mem
        (R := ℝ) hy (vM y)).symm
    rw [hproj]
    let z : E := (trivializationAt E
      (TangentSpace 𝓘(ℝ, E) : M → Type _) x).continuousLinearMapAt ℝ y (vM y)
    have hz1 : (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x).symmL ℝ y z =
        vM y :=
      (trivializationAt E
        (TangentSpace 𝓘(ℝ, E) : M → Type _) x).symmL_continuousLinearMapAt hy (vM y)
    have hz2 : TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) y
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x).symmL ℝ y z) =
        (trivializationAt E
          (TangentSpace 𝓘(ℝ, E) : E → Type _) (x : E)).symmL ℝ (y : E) z :=
      hsymm z
    rw [hz1] at hz2
    have hmodel :
        (trivializationAt E
          (TangentSpace 𝓘(ℝ, E) : E → Type _) (x : E)).symmL ℝ (y : E) z = z := by
      rw [TangentBundle.symmL_trivializationAt_eq_core (by simp)]
      have hc := tangentBundleCore_coordChange_model_space (I := 𝓘(ℝ, E)) (x : E) (y : E) (y : E)
      exact DFunLike.congr_fun hc z
    rw [hmodel, TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at hz2
    exact hz2.symm
  have hv_mdiff : CMDiffAt 1 (fun y : M ↦ v (y : E)) x :=
    hv_at.contMDiffAt.comp x (contMDiff_subtype_val (I := 𝓘(ℝ, E)) (U := M) x)
  exact hv_mdiff.congr_of_eventuallyEq hcoord

private lemma isMIntegralCurveOn_lift_open_field {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U) {v : E → E} {s : Set ℝ} {γ : ℝ → E}
    (hmem : ∀ t ∈ s, γ t ∈ U) (hderiv : ∀ t ∈ s, HasDerivWithinAt γ (v (γ t)) s t)
    {x₀ : E} (hx₀ : x₀ ∈ U) [DecidablePred (· ∈ U)] :
    let M : TopologicalSpace.Opens E := ⟨U, hU⟩
    let vM : (x : M) → TangentSpace 𝓘(ℝ, E) x := fun x ↦ v x.1
    let γM : ℝ → M := fun t ↦ if h : γ t ∈ U then ⟨γ t, h⟩ else ⟨x₀, hx₀⟩
    IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γM vM s := by
  intro M vM γM t ht
  have hγM_val : ∀ r ∈ s, (γM r : E) = γ r := fun r hr ↦ by
    dsimp only [γM]; rw [dite_eq_left (hmem r hr)]
  have hγt : (γM t : E) = γ t := hγM_val t ht
  have hcont_val : ContinuousWithinAt (fun r ↦ (γM r : E)) s t :=
    (hderiv t ht).continuousWithinAt.congr hγM_val hγt
  have hcont : ContinuousWithinAt γM s t := tendsto_subtype_rng.mpr hcont_val
  refine ⟨hcont, ?_⟩
  have hchart_eq : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) t γM =ᶠ[𝓝[s] t] γ := by
    have hsrc : ∀ᶠ r in 𝓝[s] t, γM r ∈ (chartAt E (γM t)).source :=
      hcont.preimage_mem_nhdsWithin (chart_source_mem_nhds E (γM t))
    filter_upwards [hsrc, self_mem_nhdsWithin] with r _ hrs
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
    rw [extChartAt_coe, TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]
    exact hγM_val r hrs
  have hchart_at : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) t γM t = γ t := by
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
    rw [extChartAt_coe, TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]
    exact hγt
  have hderiv_self :
      HasFDerivWithinAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γM t : E))) s t := by
    rw [hγt, ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
    exact (hderiv t ht).hasFDerivWithinAt
  have hderiv_chart :
      HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) t γM)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γM t : E))) s t :=
    hderiv_self.congr_of_eventuallyEq hchart_eq hchart_at
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm, id_eq,
    ModelWithCorners.range_eq_univ 𝓘(ℝ, ℝ), preimage_id, inter_univ]
  exact hderiv_chart

private lemma hasDerivAt_maximalCurve_open_field {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U) {v : E → E} (hv : ContDiffOn ℝ 1 v U)
    {z₀ : (⟨U, hU⟩ : TopologicalSpace.Opens E)} :
    let M : TopologicalSpace.Opens E := ⟨U, hU⟩
    let vM : (x : M) → TangentSpace 𝓘(ℝ, E) x := fun x ↦ v x.1
    ∀ t ∈ maximalIntegralCurveInterval (M := M) (I := 𝓘(ℝ, E)) vM z₀,
      HasDerivAt (fun s ↦ ((maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM z₀ s : M) : E))
        (v (maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM z₀ t : E)) t := by
  intro M vM t ht
  have hvM : CMDiff 1 (fun x : M ↦ (⟨x, vM x⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    contMDiff_openSubmanifold_field hU hv
  have hpush : IsMIntegralCurveOn (I := 𝓘(ℝ, E))
      (Subtype.val ∘ maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM z₀)
      (fun x : E ↦ (v x : TangentSpace 𝓘(ℝ, E) x))
      (maximalIntegralCurveInterval (M := M) (I := 𝓘(ℝ, E)) vM z₀) :=
    (isMIntegralCurveOn_maximalIntegralCurve hvM).map_of_mfderiv_eq
      (f := (Subtype.val : M → E))
      (fun r _ ↦ (contMDiff_subtype_val (I := 𝓘(ℝ, E)) (U := M)).mdifferentiableAt one_ne_zero)
      (fun r _ ↦ by
        rw [TauCeti.Manifold.mfderiv_subtype_val]
        exact TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := 𝓘(ℝ, E))
          (maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM z₀ r)
          (v (maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM z₀ r : E)))
  exact ((TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mp hpush) t ht).hasDerivAt
    (isOpen_maximalIntegralCurveInterval.mem_nhds ht)

private lemma exists_ltSE_time_pair_of_omegaLimitSet {x : ℝ → ℝ × ℝ} {p q : ℝ × ℝ}
    (hp : p ∈ omegaLimitSet x) (hq : q ∈ omegaLimitSet x) (hpq : LtSE p q) :
    ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ t₁ < t₂ ∧ LtSE (x t₁) (x t₂) := by
  let U : Set (ℝ × ℝ) := {z | z.1 < (p.1 + q.1) / 2 ∧ (q.2 + p.2) / 2 < z.2}
  let V : Set (ℝ × ℝ) := {z | (p.1 + q.1) / 2 < z.1 ∧ z.2 < (q.2 + p.2) / 2}
  have hU_open : IsOpen U := (isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt continuous_const continuous_snd)
  have hV_open : IsOpen V := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_snd continuous_const)
  have hpU : p ∈ U := ⟨by linarith [hpq.1], by linarith [hpq.2]⟩
  have hqV : q ∈ V := ⟨by linarith [hpq.1], by linarith [hpq.2]⟩
  rw [mem_omegaLimitSet_iff, mapClusterPt_iff_frequently] at hp hq
  obtain ⟨t₁, ht₁_ge, ht₁U⟩ := frequently_atTop.mp (hp U (hU_open.mem_nhds hpU)) 0
  obtain ⟨t₂, ht₂_ge, ht₂V⟩ := frequently_atTop.mp (hq V (hV_open.mem_nhds hqV)) (t₁ + 1)
  exact ⟨t₁, t₂, ht₁_ge, by linarith, ⟨ht₁U.1.trans ht₂V.1, ht₂V.2.trans ht₁U.2⟩⟩

private lemma maximalCurve_open_eqOn_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {U : Set E} (hU : IsOpen U) {v : E → E} (hv : ContDiffOn ℝ 1 v U)
    {x : ℝ → E} (hx : IsGlobalForwardODESol v U (x 0) x) :
    let M : TopologicalSpace.Opens E := ⟨U, hU⟩
    let vM : (z : M) → TangentSpace 𝓘(ℝ, E) z := fun z ↦ v z.1
    let x₀M : M := ⟨x 0, hx.mem_domain le_rfl⟩
    Ici (0 : ℝ) ⊆ maximalIntegralCurveInterval (M := M) (I := 𝓘(ℝ, E)) vM x₀M ∧
      EqOn (fun t ↦ ((maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM x₀M t : M) : E))
        x (Ici 0) := by
  classical
  intro M vM x₀M
  have hvM : CMDiff 1 (fun z : M ↦ (⟨z, vM z⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    contMDiff_openSubmanifold_field hU hv
  let γM : ℝ → M := maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM x₀M
  let J : Set ℝ := maximalIntegralCurveInterval (M := M) (I := 𝓘(ℝ, E)) vM x₀M
  have h0J : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval hvM.contMDiffAt
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_maximalIntegralCurveInterval (M := M)
    (I := 𝓘(ℝ, E)) (v := vM) (x := x₀M)) 0 h0J
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  let b : ℝ := δ / 2
  have hb_pos : 0 < b := half_pos hδ_pos
  have hbJ : b ∈ J := hball ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  let xM : ℝ → M := fun t ↦ if h : x t ∈ U then ⟨x t, h⟩ else x₀M
  have hxM_val : ∀ t ∈ Ici (0 : ℝ), (xM t : E) = x t := fun t ht ↦ by
    dsimp only [xM]; rw [dite_eq_left (hx.mem_domain ht)]
  have hxM_ic : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) xM vM (Ici 0) :=
    isMIntegralCurveOn_lift_open_field hU (fun t ht ↦ hx.mem_domain ht)
      (fun t ht ↦ hx.hasDerivWithinAt ht) (hx.mem_domain le_rfl)
  have hx0M : xM 0 = x₀M := by apply Subtype.ext; exact hxM_val 0 le_rfl
  have hγM_ic : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γM vM J :=
    isMIntegralCurveOn_maximalIntegralCurve hvM
  have hIcc_sub : Icc 0 b ⊆ J := fun t ht ↦
    hball ⟨by linarith [ht.1], by dsimp [b] at ht; linarith [ht.2]⟩
  have heq_Icc : EqOn γM xM (Icc 0 b) :=
    IsMIntegralCurveOn.eqOn_of_isPreconnected (hγM_ic.mono hIcc_sub)
      (hxM_ic.mono Icc_subset_Ici_self) isPreconnected_Icc ⟨le_rfl, hb_pos.le⟩
      (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) (fun _ _ ↦ hvM.contMDiffAt)
      (maximalIntegralCurve_zero.trans hx0M.symm)
  have hγb : γM b = xM b := heq_Icc ⟨hb_pos.le, le_rfl⟩
  have hIoi_sub : Ioi (-b) ⊆ maximalIntegralCurveInterval (M := M) (I := 𝓘(ℝ, E)) vM (xM b) := by
    simpa [zero_sub] using hxM_ic.Ioi_subset_maximalIntegralCurveInterval_of_Ici hb_pos
  have heq_Ioi : EqOn (maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM (xM b)) (xM ∘ (· + b))
      (Ioi (-b)) := by
    intro t ht
    exact hxM_ic.eqOn_maximalIntegralCurve_Ici hvM hb_pos (by simpa [zero_sub] using ht)
  have hsub_Ici : Ici (0 : ℝ) ⊆ J := by
    intro t ht
    rcases le_or_gt t b with htb | hbt
    · exact hIcc_sub ⟨ht, htb⟩
    · have htb_mem : t - b ∈ Ioi (-b) := by simp only [mem_Ioi]; linarith [show 0 ≤ t from ht]
      have htb_int : t - b ∈ maximalIntegralCurveInterval (M := M) (I := 𝓘(ℝ, E)) vM (γM b) :=
        hγb ▸ hIoi_sub htb_mem
      have hadd :=
        (TauCeti.mem_maximalIntegralCurveInterval_maximalIntegralCurve_iff hvM hbJ).mp htb_int
      rwa [add_sub_cancel] at hadd
  refine ⟨hsub_Ici, fun t ht ↦ ?_⟩
  rcases le_or_gt t b with htb | hbt
  · change (γM t : E) = x t
    rw [heq_Icc ⟨ht, htb⟩, hxM_val t ht]
  · have htb_mem : t - b ∈ Ioi (-b) := by simp only [mem_Ioi]; linarith [show 0 ≤ t from ht]
    have hadd_eq : γM t = maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM (γM b) (t - b) := by
      have h := TauCeti.maximalIntegralCurve_add (v := vM) (x := x₀M) (t := b) (s := t - b) hvM hbJ
        (by simpa [add_sub_cancel] using hsub_Ici ht)
      simpa [add_sub_cancel, γM] using h
    change (γM t : E) = x t
    rw [hadd_eq, hγb, heq_Ioi htb_mem, Function.comp_apply, sub_add_cancel, hxM_val t ht]

private lemma omegaLimitSet_open_forward_invariance {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {U : Set E} (hU : IsOpen U) {v : E → E}
    (hv : ContDiffOn ℝ 1 v U) {x : ℝ → E} (hx : IsGlobalForwardODESol v U (x 0) x)
    (hK_comp : IsCompact (closure (x '' Ici 0))) (hK_sub : closure (x '' Ici 0) ⊆ U)
    {z : E} (hz : z ∈ omegaLimitSet x) :
    let M : TopologicalSpace.Opens E := ⟨U, hU⟩
    let vM : (w : M) → TangentSpace 𝓘(ℝ, E) w := fun w ↦ v w.1
    let zM : M := ⟨z, hK_sub (((omegaLimitSet_eq_iInter_closure x).symm ▸
      iInter_subset _ (0 : ℝ)) hz)⟩
    maximalIntegralCurveInterval (M := M) (I := 𝓘(ℝ, E)) vM zM = univ ∧
      ∀ s : ℝ, ((maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM zM s : M) : E) ∈
        omegaLimitSet x := by
  classical
  intro M vM zM
  have hvM : CMDiff 1 (fun w : M ↦ (⟨w, vM w⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    contMDiff_openSubmanifold_field hU hv
  obtain ⟨hIci, hEq⟩ := maximalCurve_open_eqOn_Ici hU hv hx
  let x₀M : M := ⟨x 0, hx.mem_domain le_rfl⟩
  let γx : ℝ → M := maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM x₀M
  have hz_map : MapClusterPt zM atTop γx := by
    rw [mapClusterPt_iff_frequently]
    intro W hW
    obtain ⟨V, hVW, hVo, hzV⟩ := _root_.mem_nhds_iff.mp hW
    have hV_open : IsOpen (Subtype.val '' V) := hU.isOpenMap_subtype_val V hVo
    have hzV_E : z ∈ Subtype.val '' V := ⟨zM, hzV, rfl⟩
    have hfreq := (mapClusterPt_iff_frequently.mp (mem_omegaLimitSet_iff.mp hz))
      (Subtype.val '' V) (hV_open.mem_nhds hzV_E)
    rw [frequently_atTop] at hfreq ⊢
    intro a
    obtain ⟨t, ht, ⟨w, hwV, hwe⟩⟩ := hfreq (max a 0)
    refine ⟨t, (le_max_left a 0).trans ht, hVW ?_⟩
    have ht0 : 0 ≤ t := (le_max_right a 0).trans ht
    have hval : (γx t : E) = x t := hEq ht0
    have hwe' : (w : E) = (γx t : E) := hwe.trans hval.symm
    exact (Subtype.ext hwe'.symm) ▸ hwV
  have hK_M : IsCompact ((Subtype.val : M → E) ⁻¹' closure (x '' Ici 0)) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hK_comp
      (show closure (x '' Ici 0) ⊆ range (Subtype.val : M → E) by
        intro w hw; exact ⟨⟨w, hK_sub hw⟩, rfl⟩)
  have hsub_all : ∀ s ∈ maximalIntegralCurveInterval (M := M) (I := 𝓘(ℝ, E)) vM zM,
      maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM zM s ∈
        (Subtype.val : M → E) ⁻¹' closure (x '' Ici 0) := by
    intro s hs
    have hs_cl : MapClusterPt (maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM zM s) atTop γx :=
      TauCeti.mapClusterPt_atTop_maximalIntegralCurve hvM hIci hz_map hs
    have hval_cl :
        ((maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM zM s : M) : E) ∈ omegaLimitSet x := by
      rw [mem_omegaLimitSet_iff, mapClusterPt_iff_frequently]
      intro W hW
      obtain ⟨W₀, hW₀sub, hW₀open, hmemW₀⟩ := _root_.mem_nhds_iff.mp hW
      have hfreq := (mapClusterPt_iff_frequently.mp hs_cl)
        ((Subtype.val : M → E) ⁻¹' W₀) (hW₀open.preimage continuous_subtype_val |>.mem_nhds hmemW₀)
      rw [frequently_atTop] at hfreq ⊢
      intro a
      obtain ⟨t, ht, hwt⟩ := hfreq (max a 0)
      refine ⟨t, (le_max_left a 0).trans ht, hW₀sub ?_⟩
      change (γx t : E) ∈ W₀ at hwt
      have heq_t : (γx t : E) = x t := hEq ((le_max_right a 0).trans ht)
      exact heq_t ▸ hwt
    exact ((omegaLimitSet_eq_iInter_closure x).symm ▸ iInter_subset _ (0 : ℝ)) hval_cl
  have huniv : maximalIntegralCurveInterval (M := M) (I := 𝓘(ℝ, E)) vM zM = univ :=
    maximalIntegralCurveInterval_eq_univ_of_isCompact_of_mapsTo hvM hK_M hsub_all
  refine ⟨huniv, fun s ↦ ?_⟩
  have hs_cl := TauCeti.mapClusterPt_atTop_maximalIntegralCurve hvM hIci hz_map (huniv ▸ mem_univ s)
  rw [mem_omegaLimitSet_iff, mapClusterPt_iff_frequently]
  intro W hW
  obtain ⟨W₀, hW₀sub, hW₀open, hmemW₀⟩ := _root_.mem_nhds_iff.mp hW
  have hfreq := (mapClusterPt_iff_frequently.mp hs_cl)
    ((Subtype.val : M → E) ⁻¹' W₀) (hW₀open.preimage continuous_subtype_val |>.mem_nhds hmemW₀)
  rw [frequently_atTop] at hfreq ⊢
  intro a
  obtain ⟨t, ht, hwt⟩ := hfreq (max a 0)
  refine ⟨t, (le_max_left a 0).trans ht, hW₀sub ?_⟩
  change (γx t : E) ∈ W₀ at hwt
  have heq_t : (γx t : E) = x t := hEq ((le_max_right a 0).trans ht)
  exact heq_t ▸ hwt

private noncomputable def openFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) (v : E → E) (z : E) (t : ℝ) : E := by
  classical
  let M : TopologicalSpace.Opens E := ⟨U, hU⟩
  let vM : (w : M) → TangentSpace 𝓘(ℝ, E) w := fun w ↦ v w.1
  exact if hz : z ∈ U then
    ((maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM ⟨z, hz⟩ t : M) : E)
  else z

private lemma openFlow_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {v : E → E} {z : E} (hz : z ∈ U) (t : ℝ) :
    openFlow hU v z t ∈ U := by
  classical
  let M : TopologicalSpace.Opens E := ⟨U, hU⟩
  let vM : (w : M) → TangentSpace 𝓘(ℝ, E) w := fun w ↦ v w.1
  have hdef : openFlow hU v z t =
      ((maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM ⟨z, hz⟩ t : M) : E) := by
    dsimp only [openFlow]; exact dite_eq_left hz
  rw [hdef]
  exact (maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM ⟨z, hz⟩ t).2

private lemma openFlow_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) (v : E → E) (z : E) :
    openFlow hU v z 0 = z := by
  classical
  dsimp only [openFlow]
  split_ifs with hz
  · exact congrArg Subtype.val maximalIntegralCurve_zero
  · rfl

private lemma openFlow_eq_of_isGlobalForwardODESol {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {U : Set E} (hU : IsOpen U) {v : E → E}
    (hv : ContDiffOn ℝ 1 v U) {x : ℝ → E} (hx : IsGlobalForwardODESol v U (x 0) x) :
    ∀ t ∈ Ici (0 : ℝ), openFlow hU v (x 0) t = x t := by
  classical
  intro t ht
  dsimp only [openFlow]
  rw [dite_eq_left (hx.mem_domain le_rfl)]
  exact (maximalCurve_open_eqOn_Ici hU hv hx).2 ht

private lemma openFlow_compact_global {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {U : Set E} (hU : IsOpen U) {v : E → E} (hv : ContDiffOn ℝ 1 v U)
    {x : ℝ → E} (hx : IsGlobalForwardODESol v U (x 0) x)
    (hK_comp : IsCompact (closure (x '' Ici 0))) (hK_sub : closure (x '' Ici 0) ⊆ U)
    {z : E} (hz : z ∈ omegaLimitSet x) :
    (∀ s : ℝ, openFlow hU v z s ∈ omegaLimitSet x) ∧
    (∀ s : ℝ, HasDerivAt (openFlow hU v z) (v (openFlow hU v z s)) s) ∧
    (∀ s t : ℝ, openFlow hU v z (s + t) = openFlow hU v (openFlow hU v z s) t) ∧
    (∀ s : ℝ, ContinuousAt (fun p : E × ℝ ↦ openFlow hU v p.1 p.2) (z, s)) := by
  classical
  have hzU : z ∈ U :=
    hK_sub (((omegaLimitSet_eq_iInter_closure x).symm ▸ iInter_subset _ (0 : ℝ)) hz)
  let M : TopologicalSpace.Opens E := ⟨U, hU⟩
  let vM : (w : M) → TangentSpace 𝓘(ℝ, E) w := fun w ↦ v w.1
  let zM : M := ⟨z, hzU⟩
  have hvM : CMDiff 1 (fun w : M ↦ (⟨w, vM w⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    contMDiff_openSubmanifold_field hU hv
  obtain ⟨huniv, hmem⟩ := omegaLimitSet_open_forward_invariance hU hv hx hK_comp hK_sub hz
  have hof : ∀ r : ℝ, openFlow hU v z r =
      ((maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM zM r : M) : E) := fun r ↦ by
    dsimp only [openFlow]; exact dite_eq_left hzU
  refine ⟨fun s ↦ (hof s).symm ▸ hmem s, fun s ↦ ?_, fun s t ↦ ?_, fun s ↦ ?_⟩
  · have hd := hasDerivAt_maximalCurve_open_field hU hv (z₀ := zM) s (huniv ▸ mem_univ s)
    exact (hd.congr_of_eventuallyEq (Eventually.of_forall hof)).congr_deriv (by rw [hof s])
  · have hzsU : openFlow hU v z s ∈ U := openFlow_mem hU hzU s
    have h1 := TauCeti.maximalIntegralCurve_add (v := vM) (x := zM) (t := s) (s := t) hvM
      (huniv ▸ mem_univ s) (huniv ▸ mem_univ (s + t))
    rw [hof (s + t), h1]
    have hof2 : openFlow hU v (openFlow hU v z s) t =
        ((maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM
          ⟨openFlow hU v z s, hzsU⟩ t : M) : E) := by
      dsimp only [openFlow]; exact dite_eq_left hzsU
    rw [hof2]
    exact congrArg (fun p : M ↦ ((maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM p t : M) : E))
      (Subtype.ext (hof s).symm)
  · have hs_mem : s ∈ maximalIntegralCurveInterval (M := M) (I := 𝓘(ℝ, E)) vM zM :=
      huniv ▸ mem_univ s
    have hcontM : ContinuousAt
        (fun q : M × ℝ ↦ ((maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM q.1 q.2 : M) : E))
        (zM, s) :=
      continuous_subtype_val.continuousAt.comp
        (TauCeti.continuousAt_maximalIntegralCurve (I := 𝓘(ℝ, E)) hvM (p := (zM, s)) hs_mem)
    let wrap : E × ℝ → M × ℝ := fun p ↦ (if h : p.1 ∈ U then ⟨p.1, h⟩ else zM, p.2)
    have hwrap_cont : ContinuousAt wrap (z, s) := by
      let fU : E → M := fun q ↦ if h : q ∈ U then ⟨q, h⟩ else zM
      have hfst : ContinuousAt fU z := by
        refine tendsto_subtype_rng.mpr ?_
        have hval : (fun q : E ↦ (fU q : E)) =ᶠ[𝓝 z] id :=
          Filter.eventually_of_mem (hU.mem_nhds hzU) fun q hq ↦ by simp [fU, hq]
        exact continuousAt_id.congr hval.symm
      have hfst' : ContinuousAt (fun p : E × ℝ ↦ fU p.1) (z, s) :=
        hfst.comp (f := Prod.fst) (g := fU) (x := (z, s)) continuousAt_fst
      exact hfst'.prodMk continuousAt_snd
    have hwrap_at : wrap (z, s) = (zM, s) := by simp [wrap, hzU, zM]
    have hcomp_eq :
        (fun p : E × ℝ ↦ openFlow hU v p.1 p.2) =ᶠ[𝓝 (z, s)]
          (fun p : E × ℝ ↦
            ((maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM (wrap p).1 (wrap p).2 : M) : E)) := by
      filter_upwards [(continuousAt_fst (p := (z, s))).eventually (hU.mem_nhds hzU)] with p hp
      have hpU : p.1 ∈ U := hp
      dsimp only [openFlow, wrap]
      have h1 : (if hz : p.1 ∈ U then
          ((maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM ⟨p.1, hz⟩ p.2 : M) : E) else p.1) =
          ((maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM ⟨p.1, hpU⟩ p.2 : M) : E) :=
        dite_eq_left hpU
      have h2 : (if h : p.1 ∈ U then (⟨p.1, h⟩ : M) else zM) = ⟨p.1, hpU⟩ :=
        dite_eq_left hpU
      rw [h1, h2]
    exact (hcontM.comp_of_eq hwrap_cont hwrap_at).congr_of_eventuallyEq hcomp_eq

private lemma nonordering_omegaLimitSet_of_stronglyCompetitive {I J : Set ℝ} (hI : IsOpen I)
    (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J) {v : ℝ × ℝ → ℝ × ℝ}
    (hv : ContDiffOn ℝ 1 v (I ×ˢ J)) (hcomp : IsPlanarStronglyCompetitiveOn v (I ×ˢ J))
    {x : ℝ → ℝ × ℝ} (hx : IsGlobalForwardODESol v (I ×ˢ J) (x 0) x)
    (hK_comp : IsCompact (closure (x '' Ici 0))) (hK_sub : closure (x '' Ici 0) ⊆ I ×ˢ J)
    {p q : ℝ × ℝ} (hp : p ∈ omegaLimitSet x) (hq : q ∈ omegaLimitSet x) :
    ¬ LtSE p q := by
  intro hpq
  classical
  obtain ⟨t₁, t₂, ht₁_ge, ht₁₂, hlt_t⟩ := exists_ltSE_time_pair_of_omegaLimitSet hp hq hpq
  let s : ℝ := t₂ - t₁
  have hs_pos : 0 < s := sub_pos.mpr ht₁₂
  let hU : IsOpen (I ×ˢ J) := hI.prod hJ
  let step : ℕ → ℝ → ℝ × ℝ := fun k t ↦ x (t₁ + k * s + t)
  have hstep_sol : ∀ k : ℕ, ∀ t ∈ Ici (0 : ℝ),
      step k t ∈ I ×ˢ J ∧ HasDerivWithinAt (step k) (v (step k t)) (Ici 0) t := fun k t ht ↦ by
    have hsum : 0 ≤ t₁ + k * s + t :=
      add_nonneg (add_nonneg ht₁_ge (mul_nonneg (Nat.cast_nonneg k) hs_pos.le)) ht
    refine ⟨hx.mem_domain hsum, ?_⟩
    have hmaps : MapsTo (fun u ↦ t₁ + k * s + u) (Ici 0) (Ici 0) := fun u hu ↦
      add_nonneg (add_nonneg ht₁_ge (mul_nonneg (Nat.cast_nonneg k) hs_pos.le)) hu
    have hshift := (hx.hasDerivWithinAt hsum).scomp t
      (((hasDerivAt_id' t).const_add (t₁ + k * s)).hasDerivWithinAt) hmaps
    simpa only [Function.comp_def, one_smul] using hshift
  have hstep_mono : ∀ k : ℕ, LtSE (x (t₁ + k * s)) (x (t₁ + (k + 1 : ℕ) * s)) := by
    intro k
    induction k with
    | zero =>
      simpa only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul, s,
        add_sub_cancel] using hlt_t
    | succ k ih =>
      have hcmp := ltSE_of_planarStronglyCompetitiveOn hI hIc hJ hJc hv hcomp hs_pos.le
        (fun t ht ↦ ⟨(hstep_sol k t ht.1).1, (hstep_sol k t ht.1).2.mono Icc_subset_Ici_self⟩)
        (fun t ht ↦ ⟨(hstep_sol (k + 1) t ht.1).1,
          (hstep_sol (k + 1) t ht.1).2.mono Icc_subset_Ici_self⟩)
        (by simpa [step] using ih) s ⟨hs_pos.le, le_rfl⟩
      have heq1 : step k s = x (t₁ + ((k + 1 : ℕ) : ℝ) * s) := by
        dsimp [step]; congr 1; push_cast; ring
      have heq2 : step (k + 1) s = x (t₁ + ((k + 1 + 1 : ℕ) : ℝ) * s) := by
        dsimp [step]; congr 1; push_cast; ring
      rwa [heq1, heq2] at hcmp
  let z : ℕ → ℝ × ℝ := fun k ↦ x (t₁ + k * s)
  have hz_mem_K : ∀ k : ℕ, z k ∈ closure (x '' Ici 0) := fun k ↦
    subset_closure ⟨t₁ + k * s, add_nonneg ht₁_ge (mul_nonneg (Nat.cast_nonneg k) hs_pos.le), rfl⟩
  have hz₁_mono : StrictMono fun k : ℕ ↦ (z k).1 :=
    strictMono_nat_of_lt_succ fun k ↦ (hstep_mono k).1
  have hz₂_anti : StrictAnti fun k : ℕ ↦ (z k).2 :=
    strictAnti_nat_of_succ_lt fun k ↦ (hstep_mono k).2
  have hb₁ : BddAbove (range fun k : ℕ ↦ (z k).1) :=
    (hK_comp.image continuous_fst).bddAbove.mono
      (by rintro _ ⟨k, rfl⟩; exact ⟨z k, hz_mem_K k, rfl⟩)
  have hb₂ : BddBelow (range fun k : ℕ ↦ (z k).2) :=
    (hK_comp.image continuous_snd).bddBelow.mono
      (by rintro _ ⟨k, rfl⟩; exact ⟨z k, hz_mem_K k, rfl⟩)
  let e : ℝ × ℝ := (⨆ k : ℕ, (z k).1, ⨅ k : ℕ, (z k).2)
  have hz_tend : Tendsto z atTop (𝓝 e) :=
    (tendsto_atTop_ciSup hz₁_mono.monotone hb₁).prodMk_nhds
      (tendsto_atTop_ciInf hz₂_anti.antitone hb₂)
  have hseq_tend : Tendsto (fun k : ℕ ↦ t₁ + k * s) atTop atTop :=
    tendsto_atTop_add_const_left atTop t₁
      (tendsto_natCast_atTop_atTop.atTop_mul_const hs_pos)
  have heΩ : e ∈ omegaLimitSet x :=
    (mem_omegaLimitSet_iff_exists_seq (γ := x) (x := e)).mpr
      ⟨fun k : ℕ ↦ t₁ + k * s, hseq_tend, hz_tend⟩
  obtain ⟨he_in, he_deriv, he_add, he_cont⟩ :=
    openFlow_compact_global hU hv hx hK_comp hK_sub heΩ
  have hflow_z : ∀ k : ℕ, ∀ r ≥ 0, openFlow hU v (z k) r = x (t₁ + (k : ℝ) * s + r) := by
    intro k r hr
    have hsol_k : IsGlobalForwardODESol v (I ×ˢ J) (step k 0) (step k) :=
      ⟨rfl, fun t ht ↦ (hstep_sol k t ht).1, fun t ht ↦ (hstep_sol k t ht).2⟩
    have hstep0 : step k 0 = z k := by simp [step, z]
    simpa [step, hstep0] using openFlow_eq_of_isGlobalForwardODESol hU hv hsol_k r hr
  have he_s : openFlow hU v e s = e := by
    have hcont_s : ContinuousAt (fun q ↦ openFlow hU v q s) e :=
      (he_cont s).comp (f := fun q ↦ (q, s)) (continuousAt_id.prodMk continuousAt_const)
    have hlim1 : Tendsto (fun k : ℕ ↦ openFlow hU v (z k) s) atTop (𝓝 (openFlow hU v e s)) :=
      hcont_s.tendsto.comp hz_tend
    have hlim2 : Tendsto (fun k : ℕ ↦ openFlow hU v (z k) s) atTop (𝓝 e) := by
      refine (hz_tend.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ ?_
      rw [hflow_z k s hs_pos.le]
      dsimp [z]; congr 1; push_cast; ring
    exact tendsto_nhds_unique hlim1 hlim2
  have hmem_on_gamma : ∀ w ∈ omegaLimitSet x, ∃ r ∈ Icc 0 s, openFlow hU v e r = w := by
    intro w hw
    rw [mem_omegaLimitSet_iff_exists_seq] at hw
    obtain ⟨u, hu_tend, hxu⟩ := hw
    have hu_large : ∀ᶠ n in atTop, t₁ ≤ u n := hu_tend.eventually (eventually_ge_atTop t₁)
    let kn : ℕ → ℕ := fun n ↦ ⌊max (u n - t₁) 0 / s⌋₊
    let rn : ℕ → ℝ := fun n ↦ max (u n - t₁) 0 - (kn n : ℝ) * s
    have hrn_Icc : ∀ n : ℕ, rn n ∈ Icc 0 s := fun n ↦ by
      have hdiv_nn : 0 ≤ max (u n - t₁) 0 / s := div_nonneg (le_max_right _ _) hs_pos.le
      refine ⟨?_, ?_⟩
      · have hfl := mul_le_mul_of_nonneg_right (Nat.floor_le hdiv_nn) hs_pos.le
        rw [div_mul_cancel₀ _ hs_pos.ne'] at hfl
        dsimp [rn, kn]; linarith
      · have hfl := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (max (u n - t₁) 0 / s)) hs_pos
        rw [div_mul_cancel₀ _ hs_pos.ne'] at hfl
        dsimp [rn, kn]; linarith
    obtain ⟨r, hr_Icc, φ, hφ_mono, hφ_rn⟩ := isCompact_Icc.tendsto_subseq hrn_Icc
    have hkn_tend : Tendsto kn atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro N
      obtain ⟨M₀, hM₀⟩ :=
        eventually_atTop.mp (hu_tend.eventually (eventually_ge_atTop (t₁ + N * s)))
      refine ⟨M₀, fun n hn ↦ Nat.le_floor ?_⟩
      rw [le_div_iff₀ hs_pos]
      exact le_trans (by linarith [hM₀ n hn]) (le_max_left _ _)
    have hkn_eq : ∀ᶠ n in atTop, x (u n) = openFlow hU v (z (kn n)) (rn n) := by
      filter_upwards [hu_large] with n hn
      have hu_eq : u n = t₁ + (kn n : ℝ) * s + rn n := by
        dsimp [rn]; rw [max_eq_left (sub_nonneg.mpr hn)]; ring
      rw [hu_eq, hflow_z (kn n) (rn n) (hrn_Icc n).1]
    have hpair_tend : Tendsto (fun m ↦ (z (kn (φ m)), rn (φ m))) atTop (𝓝 (e, r)) :=
      (hz_tend.comp (hkn_tend.comp hφ_mono.tendsto_atTop)).prodMk_nhds hφ_rn
    have hx_sub_tend : Tendsto (fun m ↦ x (u (φ m))) atTop (𝓝 w) :=
      hxu.comp hφ_mono.tendsto_atTop
    have hx_sub_tend2 : Tendsto (fun m ↦ x (u (φ m))) atTop (𝓝 (openFlow hU v e r)) := by
      refine ((he_cont r).tendsto.comp hpair_tend).congr' ?_
      filter_upwards [(hφ_mono.tendsto_atTop).eventually hkn_eq] with m hm
      exact hm.symm
    exact ⟨r, hr_Icc, tendsto_nhds_unique hx_sub_tend2 hx_sub_tend⟩
  obtain ⟨r₁, _, hr₁_eq⟩ := hmem_on_gamma p hp
  obtain ⟨r₂, _, hr₂_eq⟩ := hmem_on_gamma q hq
  let γe : ℝ → ℝ × ℝ := openFlow hU v e
  have hγe_per : ∀ t : ℝ, γe (t + s) = γe t := fun t ↦ by
    dsimp [γe]; rw [add_comm, he_add s t, he_s]
  have hγe_int_per : ∀ (m : ℕ) (t : ℝ), γe (t + m * s) = γe t := fun m t ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, hγe_per, ih]
  have hγe_cont : Continuous γe :=
    continuous_iff_continuousAt.mpr fun t ↦ (he_deriv t).continuousAt
  have hr₂_open : ∃ δ > (0 : ℝ), ∀ τ : ℝ, |τ - r₂| < δ → LtSE (γe r₁) (γe τ) := by
    let W : Set (ℝ × ℝ) := {w | (γe r₁).1 < w.1 ∧ w.2 < (γe r₁).2}
    have hW_open : IsOpen W :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_snd continuous_const)
    have hr₂W : γe r₂ ∈ W := by simpa [W, γe, hr₁_eq, hr₂_eq] using hpq
    exact Metric.isOpen_iff.mp (hW_open.preimage hγe_cont) r₂ hr₂W
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := hr₂_open
  let K : ℕ := ⌈(r₁ - r₂) / s + 1⌉₊
  let r₂' : ℝ := r₂ + (K : ℝ) * s
  have hr₂'_gt : r₁ < r₂' := by
    have hle := Nat.le_ceil ((r₁ - r₂) / s + 1)
    have hmul := mul_le_mul_of_nonneg_right hle hs_pos.le
    rw [add_mul, div_mul_cancel₀ _ hs_pos.ne', one_mul] at hmul
    dsimp [r₂', K]; linarith
  let N : ℕ := ⌈s / δ⌉₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_gt : s / δ < N :=
    (Nat.le_ceil (s / δ)).trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self _))
  let m : ℕ := ⌊(r₂' - r₁) * N / s⌋₊ + 1
  let q_t : ℝ := (m : ℝ) / (N : ℝ) * s
  have hqt_pos : 0 < q_t := by positivity
  have hqt_approx : |((r₁ + q_t) - r₂')| < δ := by
    have hfl_gt : (r₂' - r₁) * N / s < m := by
      simpa [m] using Nat.lt_floor_add_one ((r₂' - r₁) * N / s)
    have hfl_le : (m : ℝ) - 1 ≤ (r₂' - r₁) * N / s := by
      have := Nat.floor_le (show 0 ≤ (r₂' - r₁) * N / s by positivity)
      dsimp [m]; push_cast; linarith
    have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have hs_N : s / N < δ :=
      (div_lt_iff₀ hN_real).mpr ((div_lt_iff₀ hδ_pos).mp hN_gt |>.trans_eq (mul_comm _ _))
    have hdiff_lo : r₂' - r₁ < q_t := by
      have h1 := mul_lt_mul_of_pos_right hfl_gt (div_pos hs_pos hN_real)
      have h2 : (r₂' - r₁) * (N : ℝ) / s * (s / (N : ℝ)) = r₂' - r₁ := by
        field_simp [hs_pos.ne', hN_real.ne']
      rw [h2] at h1
      simpa [q_t, div_mul_eq_mul_div, mul_div_assoc] using h1
    have hdiff_hi : q_t - (r₂' - r₁) ≤ s / N := by
      have h1 := mul_le_mul_of_nonneg_right hfl_le (div_pos hs_pos hN_real).le
      have h2 : (r₂' - r₁) * (N : ℝ) / s * (s / (N : ℝ)) = r₂' - r₁ := by
        field_simp [hs_pos.ne', hN_real.ne']
      rw [h2] at h1
      have h3 : ((m : ℝ) - 1) * (s / (N : ℝ)) = q_t - s / (N : ℝ) := by dsimp [q_t]; ring
      linarith
    rw [abs_of_pos (by linarith)]
    linarith
  have hr_lt : LtSE (γe r₁) (γe (r₁ + q_t)) := by
    have hr₂'_per : |(r₁ + q_t - (K : ℝ) * s) - r₂| < δ := by
      rwa [show r₁ + q_t - (K : ℝ) * s - r₂ = (r₁ + q_t) - r₂' by dsimp [r₂']; ring]
    have h := hδ_lt _ hr₂'_per
    have heq : γe (r₁ + q_t - (K : ℝ) * s) = γe (r₁ + q_t) := by
      have hper := hγe_int_per K (r₁ + q_t - (K : ℝ) * s)
      rw [sub_add_cancel] at hper
      exact hper.symm
    rwa [← heq]
  have heU : e ∈ I ×ˢ J :=
    hK_sub (((omegaLimitSet_eq_iInter_closure x).symm ▸ iInter_subset _ (0 : ℝ)) heΩ)
  have hiter : ∀ k : ℕ, 1 ≤ k → LtSE (γe r₁) (γe (r₁ + k * q_t)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simpa using hr_lt
    | succ k hk ih =>
      have hd_shift : ∀ (c : ℝ) (t : ℝ),
          HasDerivWithinAt (fun τ ↦ γe (c + τ)) (v (γe (c + t))) (Icc 0 q_t) t := fun c t ↦ by
        have hcomp := (he_deriv (c + t)).scomp t ((hasDerivAt_id' t).const_add c)
        exact (hcomp.congr_deriv (one_smul _ _)).hasDerivWithinAt
      have hcmp := ltSE_of_planarStronglyCompetitiveOn hI hIc hJ hJc hv hcomp hqt_pos.le
        (x := fun t ↦ γe (r₁ + t)) (y := fun t ↦ γe (r₁ + (k : ℝ) * q_t + t))
        (fun t _ ↦ ⟨openFlow_mem hU heU _, hd_shift r₁ t⟩)
        (fun t _ ↦ ⟨openFlow_mem hU heU _, hd_shift (r₁ + (k : ℝ) * q_t) t⟩)
        (by simpa using ih) q_t ⟨hqt_pos.le, le_rfl⟩
      have h1_lt := ltSE_of_ltSE_of_leSE hr_lt hcmp.leSE
      have heq2 : r₁ + (k : ℝ) * q_t + q_t = r₁ + ((k + 1 : ℕ) : ℝ) * q_t := by
        push_cast; ring
      rwa [heq2] at h1_lt
  have hN_eq : r₁ + (N : ℝ) * q_t = r₁ + (m : ℝ) * s := by
    dsimp [q_t]
    have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN_pos).ne'
    field_simp [hNne]
  have hfinal := hiter N hN_pos
  rw [hN_eq, hγe_int_per m r₁] at hfinal
  exact ltSE_irrefl _ hfinal

private lemma isConnected_inter_Ici_sub_const_lt {x : ℝ → ℝ × ℝ} {r : ℝ × ℝ}
    (hx_cont : ContinuousOn x (Ici 0)) (hne : ∀ t ≥ 0, x t ≠ r)
    (hsplit : ∀ t ≥ 0, (x t).1 ≤ r.1 ∧ (x t).2 ≤ r.2 ∨ r.1 ≤ (x t).1 ∧ r.2 ≤ (x t).2) :
    (∀ t ≥ 0, (x t).1 ≤ r.1 ∧ (x t).2 ≤ r.2) ∨ (∀ t ≥ 0, r.1 ≤ (x t).1 ∧ r.2 ≤ (x t).2) := by
  let A : Set (ℝ × ℝ) := {w | w.1 ≤ r.1 ∧ w.2 ≤ r.2}
  let B : Set (ℝ × ℝ) := {w | r.1 ≤ w.1 ∧ r.2 ≤ w.2}
  let S₁ : Set (Ici (0 : ℝ)) := {t | x t ∈ A}
  let S₂ : Set (Ici (0 : ℝ)) := {t | x t ∈ B}
  have hA_cl : IsClosed A :=
    (isClosed_le continuous_fst continuous_const).inter
      (isClosed_le continuous_snd continuous_const)
  have hB_cl : IsClosed B :=
    (isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd)
  have hS₁_cl : IsClosed S₁ := hA_cl.preimage hx_cont.domRestrict
  have hS₂_cl : IsClosed S₂ := hB_cl.preimage hx_cont.domRestrict
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun t ht₁ ht₂ ↦
    hne t.1 t.2 (Prod.ext (le_antisymm ht₁.1 ht₂.1) (le_antisymm ht₁.2 ht₂.2))
  have huniv : S₁ ∪ S₂ = univ := Set.eq_univ_iff_forall.mpr fun t ↦ hsplit t.1 t.2
  have _ : PreconnectedSpace (Ici (0 : ℝ)) :=
    Subtype.preconnectedSpace isPreconnected_Ici
  rcases hsplit 0 le_rfl with h0 | h0
  · refine Or.inl fun t ht ↦ ?_
    have hc : S₁ = S₂ᶜ := subset_antisymm hdisj.subset_compl_right fun z hz ↦
      ((Set.eq_univ_iff_forall.mp huniv) z).resolve_right hz
    have hall := isPreconnected_univ.subset_isClopen
      ⟨hS₁_cl, hc ▸ hS₂_cl.isOpen_compl⟩ ⟨⟨0, le_rfl⟩, mem_univ _, h0⟩
    exact hall (mem_univ ⟨t, ht⟩)
  · refine Or.inr fun t ht ↦ ?_
    have hc : S₂ = S₁ᶜ := subset_antisymm hdisj.subset_compl_left fun z hz ↦
      ((Set.eq_univ_iff_forall.mp huniv) z).resolve_left hz
    have hall := isPreconnected_univ.subset_isClopen
      ⟨hS₂_cl, hc ▸ hS₁_cl.isOpen_compl⟩ ⟨⟨0, le_rfl⟩, mem_univ _, h0⟩
    exact hall (mem_univ ⟨t, ht⟩)

/-- **Hirsch's Planar Competitive Convergence Theorem** (`lem:competitive-convergence`):
if `v : ℝ × ℝ → ℝ × ℝ` is `C¹` and strongly competitive (`∂₂ v₁ < 0` and `∂₁ v₂ < 0`) on an open
convex rectangle `I ×ˢ J`, and `x : ℝ → ℝ × ℝ` is a global forward solution on `[0, ∞)` inside
`I ×ˢ J` whose positive semiorbit has compact closure contained in `I ×ˢ J`, then there exists an
equilibrium `e ∈ I ×ˢ J` (`v e = 0`) such that `Filter.Tendsto x Filter.atTop (𝓝 e)`. -/
theorem tendsto_equilibrium_of_planarStronglyCompetitiveOn {I J : Set ℝ} (hI : IsOpen I)
    (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J) {v : ℝ × ℝ → ℝ × ℝ}
    (hv : ContDiffOn ℝ 1 v (I ×ˢ J)) (hcomp : IsPlanarStronglyCompetitiveOn v (I ×ˢ J))
    {x : ℝ → ℝ × ℝ} (hx : IsGlobalForwardODESol v (I ×ˢ J) (x 0) x)
    (hK_comp : IsCompact (closure (x '' Ici 0))) (hK_sub : closure (x '' Ici 0) ⊆ I ×ˢ J) :
    ∃ e ∈ I ×ˢ J, v e = 0 ∧ Tendsto x atTop (𝓝 e) := by
  classical
  have hU : IsOpen (I ×ˢ J) := hI.prod hJ
  have hΩ_conn := isConnected_omegaLimitSet_of_isCompact_closure hx.continuousOn hK_comp
  have hΩ_ne : (omegaLimitSet x).Nonempty := hΩ_conn.nonempty
  have hΩ_sub : omegaLimitSet x ⊆ I ×ˢ J :=
    ((omegaLimitSet_eq_iInter_closure x).symm ▸ iInter_subset _ (0 : ℝ)).trans hK_sub
  have hnonord : ∀ p ∈ omegaLimitSet x, ∀ q ∈ omegaLimitSet x, ¬ LtSE p q :=
    fun p hp q hq ↦ nonordering_omegaLimitSet_of_stronglyCompetitive hI hIc hJ hJc hv hcomp hx
      hK_comp hK_sub hp hq
  have hLeSE_eq : ∀ a ∈ omegaLimitSet x, ∀ b ∈ omegaLimitSet x, LeSE a b → a = b :=
    fun a ha b hb hle ↦ by
      by_contra hne
      obtain ⟨ha_in, ha_deriv, _, _⟩ := openFlow_compact_global hU hv hx hK_comp hK_sub ha
      obtain ⟨hb_in, hb_deriv, _, _⟩ := openFlow_compact_global hU hv hx hK_comp hK_sub hb
      have hlt1 := ltSE_of_leSE_ne_of_planarStronglyCompetitiveOn hI hIc hJ hJc hv hcomp
        zero_le_one (x := openFlow hU v a) (y := openFlow hU v b)
        (fun t _ ↦ ⟨openFlow_mem hU (hΩ_sub ha) t, (ha_deriv t).hasDerivWithinAt⟩)
        (fun t _ ↦ ⟨openFlow_mem hU (hΩ_sub hb) t, (hb_deriv t).hasDerivWithinAt⟩)
        (by simpa [openFlow_zero] using hle)
        (by simpa [openFlow_zero] using hne) 1 ⟨zero_lt_one, le_rfl⟩
      exact hnonord _ (ha_in 1) _ (hb_in 1) hlt1
  have hNE_total : ∀ p ∈ omegaLimitSet x, ∀ q ∈ omegaLimitSet x,
      (p.1 ≤ q.1 ∧ p.2 ≤ q.2) ∨ (q.1 ≤ p.1 ∧ q.2 ≤ p.2) := fun p hp q hq ↦ by
    rcases le_or_gt p.1 q.1 with h1 | h1
    · rcases le_or_gt p.2 q.2 with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · exact False.elim (h2.ne (congrArg Prod.snd (hLeSE_eq p hp q hq ⟨h1, h2.le⟩)).symm)
    · rcases le_or_gt q.2 p.2 with h2 | h2
      · exact Or.inr ⟨h1.le, h2⟩
      · exact False.elim (h1.ne' (congrArg Prod.fst (hLeSE_eq q hq p hp ⟨h1.le, h2.le⟩)).symm)
  let L : ℝ × ℝ → ℝ := fun w ↦ w.1 + w.2
  have hL_inj : InjOn L (omegaLimitSet x) := fun p hp q hq hLpq ↦ by
    rcases hNE_total p hp q hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (by dsimp [L] at hLpq; linarith) (by dsimp [L] at hLpq; linarith)
    · exact Prod.ext (by dsimp [L] at hLpq; linarith) (by dsimp [L] at hLpq; linarith)
  have hΩ_subsing : (omegaLimitSet x).Subsingleton := by
    by_contra hnot_sub
    rw [Set.not_subsingleton_iff] at hnot_sub
    obtain ⟨p₀, hp₀, q₀, hq₀, hpq₀⟩ := hnot_sub
    have hL_ne : L p₀ ≠ L q₀ := fun h ↦ hpq₀ (hL_inj hp₀ hq₀ h)
    obtain ⟨p, hp, q, hq, hLpq⟩ : ∃ p ∈ omegaLimitSet x, ∃ q ∈ omegaLimitSet x, L p < L q := by
      rcases lt_or_gt_of_ne hL_ne with h | h
      · exact ⟨p₀, hp₀, q₀, hq₀, h⟩
      · exact ⟨q₀, hq₀, p₀, hp₀, h⟩
    have hL_conn : IsPreconnected (L '' omegaLimitSet x) :=
      hΩ_conn.isPreconnected.image L (continuous_fst.add continuous_snd).continuousOn
    have hIcc_sub : Icc (L p) (L q) ⊆ L '' omegaLimitSet x :=
      hL_conn.Icc_subset ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    let r_val : ℝ := (L p + L q) / 2
    obtain ⟨r, hr, hLr⟩ := hIcc_sub ⟨by change L p ≤ (L p + L q) / 2; linarith,
      by change (L p + L q) / 2 ≤ L q; linarith⟩
    have hLr_eq : r.1 + r.2 = r_val := hLr
    have hpr_NE : p.1 ≤ r.1 ∧ p.2 ≤ r.2 :=
      (hNE_total p hp r hr).resolve_right fun h ↦ by
        have h' : r.1 + r.2 = (p.1 + p.2 + (q.1 + q.2)) / 2 := hLr_eq
        have hlt' : p.1 + p.2 < q.1 + q.2 := hLpq
        linarith [h.1, h.2]
    have hrq_NE : r.1 ≤ q.1 ∧ r.2 ≤ q.2 :=
      (hNE_total r hr q hq).resolve_right fun h ↦ by
        have h' : r.1 + r.2 = (p.1 + p.2 + (q.1 + q.2)) / 2 := hLr_eq
        have hlt' : p.1 + p.2 < q.1 + q.2 := hLpq
        linarith [h.1, h.2]
    have hpr_ne : p ≠ r := fun h ↦ by
      have hp_eq : p.1 + p.2 = r.1 + r.2 := by rw [h]
      have h' : r.1 + r.2 = (p.1 + p.2 + (q.1 + q.2)) / 2 := hLr_eq
      have hlt' : p.1 + p.2 < q.1 + q.2 := hLpq
      linarith
    have hrq_ne : r ≠ q := fun h ↦ by
      have hq_eq : r.1 + r.2 = q.1 + q.2 := by rw [h]
      have h' : r.1 + r.2 = (p.1 + p.2 + (q.1 + q.2)) / 2 := hLr_eq
      have hlt' : p.1 + p.2 < q.1 + q.2 := hLpq
      linarith
    by_cases hvr : v r = 0
    · have hrU : r ∈ I ×ˢ J := hΩ_sub hr
      have hshift_sol : ∀ t ≥ (0 : ℝ), ∀ s ≥ (0 : ℝ), ∀ u ∈ Icc 0 s,
          x (t + u) ∈ I ×ˢ J ∧
            HasDerivWithinAt (fun τ ↦ x (t + τ)) (v (x (t + u))) (Icc 0 s) u :=
        fun t ht s _ u hu ↦ ⟨hx.mem_domain (add_nonneg ht hu.1),
          ((hx.hasDerivWithinAt (add_nonneg ht hu.1)).scomp u
            ((hasDerivAt_id' u).const_add t).hasDerivWithinAt
            (fun (w : ℝ) (hw : w ∈ Icc 0 s) ↦ add_nonneg ht hw.1)).congr_deriv (one_smul _ _)⟩
      have h_no_SE_r : ∀ t ≥ 0, ¬ LtSE (x t) r ∧ ¬ LtSE r (x t) := fun t ht ↦ by
        refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
        · have hstep : ∀ s ≥ 0, LtSE (x (t + s)) r := fun s hs ↦ by
            have hcmp := ltSE_of_planarStronglyCompetitiveOn hI hIc hJ hJc hv hcomp hs
              (hshift_sol t ht s hs)
              (fun u _ ↦ ⟨hrU, by simpa [hvr] using hasDerivWithinAt_const u (Icc 0 s) r⟩)
              (by simpa using hlt) s ⟨hs, le_rfl⟩
            simpa using hcmp
          have hcl : LeSE q r := by
            rw [mem_omegaLimitSet_iff_exists_seq] at hq
            obtain ⟨u, hu_tend, hqu⟩ := hq
            have hev := hu_tend.eventually (eventually_ge_atTop t)
            refine ⟨le_of_tendsto ((continuous_fst.tendsto _).comp hqu) ?_,
              ge_of_tendsto ((continuous_snd.tendsto _).comp hqu) ?_⟩
            · filter_upwards [hev] with n hn
              have := (hstep (u n - t) (sub_nonneg.mpr hn)).1
              rw [add_sub_cancel] at this; exact this.le
            · filter_upwards [hev] with n hn
              have := (hstep (u n - t) (sub_nonneg.mpr hn)).2
              rw [add_sub_cancel] at this; exact this.le
          exact hrq_ne (hLeSE_eq q hq r hr hcl).symm
        · have hstep : ∀ s ≥ 0, LtSE r (x (t + s)) := fun s hs ↦ by
            have hcmp := ltSE_of_planarStronglyCompetitiveOn hI hIc hJ hJc hv hcomp hs
              (fun u _ ↦ ⟨hrU, by simpa [hvr] using hasDerivWithinAt_const u (Icc 0 s) r⟩)
              (hshift_sol t ht s hs)
              (by simpa using hlt) s ⟨hs, le_rfl⟩
            simpa using hcmp
          have hcl : LeSE r p := by
            rw [mem_omegaLimitSet_iff_exists_seq] at hp
            obtain ⟨u, hu_tend, hpu⟩ := hp
            have hev := hu_tend.eventually (eventually_ge_atTop t)
            refine ⟨ge_of_tendsto ((continuous_fst.tendsto _).comp hpu) ?_,
              le_of_tendsto ((continuous_snd.tendsto _).comp hpu) ?_⟩
            · filter_upwards [hev] with n hn
              have := (hstep (u n - t) (sub_nonneg.mpr hn)).1
              rw [add_sub_cancel] at this; exact this.le
            · filter_upwards [hev] with n hn
              have := (hstep (u n - t) (sub_nonneg.mpr hn)).2
              rw [add_sub_cancel] at this; exact this.le
          exact hpr_ne (hLeSE_eq r hr p hp hcl).symm
      have hne_r : ∀ t ≥ 0, x t ≠ r := fun t ht hxr ↦ by
        have hconst : EqOn (fun u ↦ x (t + u)) (fun _ ↦ r) (Ici 0) :=
          eqOn_Ici_of_contDiffOn_open hU hv
            (fun u hu ↦ ⟨hx.mem_domain (add_nonneg ht hu),
              ((hx.hasDerivWithinAt (add_nonneg ht hu)).scomp u
                ((hasDerivAt_id' u).const_add t).hasDerivWithinAt
                (fun (w : ℝ) (hw : w ∈ Ici 0) ↦ add_nonneg ht hw)).congr_deriv (one_smul _ _)⟩)
            (fun u _ ↦ ⟨hrU, by simpa [hvr] using hasDerivWithinAt_const u (Ici 0) r⟩)
            (by simp [hxr])
        have hx_const : Tendsto x atTop (𝓝 r) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          refine ⟨t, fun s hs ↦ ?_⟩
          have h := hconst (show s - t ∈ Ici 0 from sub_nonneg.mpr hs)
          dsimp only at h
          rw [add_sub_cancel] at h
          simpa [h] using hε
        have hq_mem : q ∈ ({r} : Set (ℝ × ℝ)) := omegaLimitSet_eq_singleton_of_tendsto hx_const ▸ hq
        exact hrq_ne hq_mem.symm
      have hsplit : ∀ t ≥ 0,
          (x t).1 ≤ r.1 ∧ (x t).2 ≤ r.2 ∨ r.1 ≤ (x t).1 ∧ r.2 ≤ (x t).2 := fun t ht ↦ by
        rcases le_or_gt (x t).1 r.1 with h1 | h1
        · rcases le_or_gt (x t).2 r.2 with h2 | h2
          · exact Or.inl ⟨h1, h2⟩
          · exact False.elim ((h_no_SE_r t ht).1 ⟨lt_of_le_of_ne h1 fun heq ↦ by
              have hcmp := ltSE_of_leSE_ne_of_planarStronglyCompetitiveOn hI hIc hJ hJc hv hcomp
                zero_le_one (hshift_sol t ht 1 zero_le_one)
                (fun u _ ↦ ⟨hrU, by simpa [hvr] using hasDerivWithinAt_const u (Icc 0 1) r⟩)
                ⟨by simpa using heq.le, by simpa using h2.le⟩
                (fun heq_xr ↦ hne_r t ht (by simpa using heq_xr))
                1 ⟨zero_lt_one, le_rfl⟩
              exact (h_no_SE_r (t + 1) (by linarith)).1 (by simpa using hcmp), h2⟩)
        · rcases le_or_gt r.2 (x t).2 with h2 | h2
          · exact Or.inr ⟨h1.le, h2⟩
          · exact False.elim ((h_no_SE_r t ht).2 ⟨h1, h2⟩)
      rcases isConnected_inter_Ici_sub_const_lt hx.continuousOn hne_r hsplit with h_le | h_ge
      · have hq_le : q.1 ≤ r.1 ∧ q.2 ≤ r.2 := by
          rw [mem_omegaLimitSet_iff_exists_seq] at hq
          obtain ⟨u, hu_tend, hqu⟩ := hq
          have hev := hu_tend.eventually (eventually_ge_atTop 0)
          exact ⟨le_of_tendsto ((continuous_fst.tendsto _).comp hqu)
              (hev.mono fun n hn ↦ (h_le (u n) hn).1),
            le_of_tendsto ((continuous_snd.tendsto _).comp hqu)
              (hev.mono fun n hn ↦ (h_le (u n) hn).2)⟩
        have h' : r.1 + r.2 = (p.1 + p.2 + (q.1 + q.2)) / 2 := hLr_eq
        have hlt' : p.1 + p.2 < q.1 + q.2 := hLpq
        linarith [hq_le.1, hq_le.2]
      · have hp_ge : r.1 ≤ p.1 ∧ r.2 ≤ p.2 := by
          rw [mem_omegaLimitSet_iff_exists_seq] at hp
          obtain ⟨u, hu_tend, hpu⟩ := hp
          have hev := hu_tend.eventually (eventually_ge_atTop 0)
          exact ⟨ge_of_tendsto ((continuous_fst.tendsto _).comp hpu)
              (hev.mono fun n hn ↦ (h_ge (u n) hn).1),
            ge_of_tendsto ((continuous_snd.tendsto _).comp hpu)
              (hev.mono fun n hn ↦ (h_ge (u n) hn).2)⟩
        have h' : r.1 + r.2 = (p.1 + p.2 + (q.1 + q.2)) / 2 := hLr_eq
        have hlt' : p.1 + p.2 < q.1 + q.2 := hLpq
        linarith [hp_ge.1, hp_ge.2]
    · obtain ⟨hr_in, hr_deriv, _, _⟩ := openFlow_compact_global hU hv hx hK_comp hK_sub hr
      have hvr_sum_ne : (v r).1 + (v r).2 ≠ 0 := by
        intro hsum0
        have h1ne : (v r).1 ≠ 0 := fun h1 ↦ by
          have h2 : (v r).2 = 0 := by linarith
          exact hvr (Prod.ext h1 h2)
        let γr : ℝ → ℝ × ℝ := openFlow hU v r
        have hγr0 : γr 0 = r := openFlow_zero hU v r
        have hdr0 : HasDerivAt γr (v r) 0 := by simpa [γr, hγr0] using hr_deriv 0
        have hslope1 : HasDerivAt (fun t ↦ (γr t).1) (v r).1 0 :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hdr0
        have hslope2 : HasDerivAt (fun t ↦ (γr t).2) (v r).2 0 :=
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hdr0
        rcases lt_or_gt_of_ne h1ne with h1neg | h1pos
        · have h2pos : 0 < (v r).2 := by linarith
          obtain ⟨t₀, ht₀, ht1, ht2⟩ : ∃ t₀ > (0 : ℝ), (γr t₀).1 < r.1 ∧ r.2 < (γr t₀).2 := by
            have hev := (((hasDerivAt_iff_tendsto_slope.mp hslope1).eventually
              (Iio_mem_nhds h1neg)).and ((hasDerivAt_iff_tendsto_slope.mp hslope2).eventually
                (Ioi_mem_nhds h2pos)))
            rw [nhdsWithin, Filter.eventually_inf_principal] at hev
            obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
            let t₀ : ℝ := δ / 2
            have ht₀ : 0 < t₀ := half_pos hδ
            have ht₀_lt : t₀ < δ := half_lt_self hδ
            have h := hball (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀])
              ht₀.ne'
            rw [slope_def_field, slope_def_field, sub_zero, hγr0] at h
            have h1 := mul_lt_mul_of_pos_right h.1 ht₀
            have h2 := mul_lt_mul_of_pos_right h.2 ht₀
            rw [div_mul_cancel₀ _ ht₀.ne', zero_mul] at h1 h2
            exact ⟨t₀, ht₀, by linarith, by linarith⟩
          exact hnonord (γr t₀) (hr_in t₀) r hr ⟨ht1, ht2⟩
        · have h2neg : (v r).2 < 0 := by linarith
          obtain ⟨t₀, ht₀, ht1, ht2⟩ : ∃ t₀ > (0 : ℝ), r.1 < (γr t₀).1 ∧ (γr t₀).2 < r.2 := by
            have hev := (((hasDerivAt_iff_tendsto_slope.mp hslope1).eventually
              (Ioi_mem_nhds h1pos)).and ((hasDerivAt_iff_tendsto_slope.mp hslope2).eventually
                (Iio_mem_nhds h2neg)))
            rw [nhdsWithin, Filter.eventually_inf_principal] at hev
            obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
            let t₀ : ℝ := δ / 2
            have ht₀ : 0 < t₀ := half_pos hδ
            have ht₀_lt : t₀ < δ := half_lt_self hδ
            have h := hball (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀])
              ht₀.ne'
            rw [slope_def_field, slope_def_field, sub_zero, hγr0] at h
            have h1 := mul_lt_mul_of_pos_right h.1 ht₀
            have h2 := mul_lt_mul_of_pos_right h.2 ht₀
            rw [div_mul_cancel₀ _ ht₀.ne', zero_mul] at h1 h2
            exact ⟨t₀, ht₀, by linarith, by linarith⟩
          exact hnonord r hr (γr t₀) (hr_in t₀) ⟨ht1, ht2⟩
      let σ : ℝ := if 0 < (v r).1 + (v r).2 then 1 else -1
      have hσ_pos : 0 < σ * ((v r).1 + (v r).2) := by
        dsimp [σ]
        split_ifs with h
        · linarith
        · have hneg : (v r).1 + (v r).2 < 0 := lt_of_le_of_ne (not_lt.mp h) hvr_sum_ne
          linarith
      have hv_cont : ContinuousOn v (I ×ˢ J) := hv.continuousOn
      have hv_cont_r : ContinuousAt (fun w ↦ σ * ((v w).1 + (v w).2)) r :=
        continuousAt_const.mul
          ((continuousAt_fst.comp (hv_cont.continuousAt (hU.mem_nhds (hΩ_sub hr)))).add
            (continuousAt_snd.comp (hv_cont.continuousAt (hU.mem_nhds (hΩ_sub hr)))))
      obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.mem_nhds_iff.mp
        (hv_cont_r.eventually (Ioi_mem_nhds hσ_pos))
      have hΩ_ne_r : ∀ w ∈ omegaLimitSet x, w ∉ Metric.ball r ρ → L w ≠ L r :=
        fun w hw hnb hLw ↦ hnb (by rw [hL_inj hw hr hLw]; exact Metric.mem_ball_self hρ_pos)
      let K_diff : Set (ℝ × ℝ) := omegaLimitSet x \ Metric.ball r ρ
      have hK_diff_comp : IsCompact K_diff :=
        (isCompact_omegaLimitSet_of_isCompact_closure hK_comp).diff Metric.isOpen_ball
      let minDist : ℝ :=
        if _ : K_diff.Nonempty then sInf ((fun w ↦ |L w - L r|) '' K_diff) else 1
      have hmin_pos : 0 < minDist := by
        dsimp [minDist]
        split_ifs with hne
        · have himg_comp : IsCompact ((fun w ↦ |L w - L r|) '' K_diff) :=
            hK_diff_comp.image ((continuous_fst.add continuous_snd).sub continuous_const).abs
          obtain ⟨w₀, hw₀, hw₀_eq⟩ :=
            himg_comp.isClosed.csInf_mem (hne.image _) himg_comp.bddBelow
          rw [← hw₀_eq]
          exact abs_pos.mpr (sub_ne_zero.mpr (hΩ_ne_r w₀ hw₀.1 hw₀.2))
        · exact zero_lt_one
      let V_nbhd : Set (ℝ × ℝ) := Metric.ball r ρ ∪ {w | minDist / 2 < |L w - L r|}
      have hV_open : IsOpen V_nbhd :=
        Metric.isOpen_ball.union (isOpen_lt continuous_const
          ((continuous_fst.add continuous_snd).sub continuous_const).abs)
      have hΩ_V : omegaLimitSet x ⊆ V_nbhd := fun w hw ↦ by
        by_cases hball : w ∈ Metric.ball r ρ
        · exact Or.inl hball
        · right
          have hwK : w ∈ K_diff := ⟨hw, hball⟩
          have hne : K_diff.Nonempty := ⟨w, hwK⟩
          have himg_comp : IsCompact ((fun w ↦ |L w - L r|) '' K_diff) :=
            hK_diff_comp.image ((continuous_fst.add continuous_snd).sub continuous_const).abs
          have hle : minDist ≤ |L w - L r| := by
            change (if _ : K_diff.Nonempty then sInf ((fun w ↦ |L w - L r|) '' K_diff) else 1) ≤
              |L w - L r|
            rw [dite_eq_left hne]
            exact csInf_le himg_comp.bddBelow ⟨w, hwK, rfl⟩
          change minDist / 2 < |L w - L r|
          linarith [hmin_pos]
      obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
        (eventually_mem_of_isOpen_of_isCompact_closure hK_comp hV_open hΩ_V)
      let T : ℝ := max T₀ 1
      have hT_gt : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hcross_pos : ∀ t ≥ T, L (x t) = L r →
          0 < σ * ((v (x t)).1 + (v (x t)).2) := fun t ht hLxt ↦ by
        have htV := hT₀ t ((le_max_left _ _).trans ht)
        rcases htV with hball | hfar
        · exact hρ_ball hball
        · simp only [mem_ofPred_eq, hLxt, sub_self, abs_zero] at hfar
          linarith [hmin_pos]
      let g : ℝ → ℝ := fun t ↦ σ * (L (x t) - L r)
      have hg_deriv : ∀ t > 0, HasDerivAt g (σ * ((v (x t)).1 + (v (x t)).2)) t :=
        fun t ht_pos ↦ by
          have hd1 : HasDerivAt (fun s ↦ (x s).1) (v (x t)).1 t :=
            (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hx.hasDerivAt ht_pos)
          have hd2 : HasDerivAt (fun s ↦ (x s).2) (v (x t)).2 t :=
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hx.hasDerivAt ht_pos)
          exact ((hd1.add hd2).sub_const (L r)).const_mul σ
      have hg_stay_pos : ∀ t₀ ≥ T, 0 < g t₀ → ∀ t ≥ t₀, 0 < g t := fun t₀ ht₀ hg0 t ht ↦ by
        by_contra hle; push Not at hle
        let S : Set ℝ := {s ∈ Icc t₀ t | g s ≤ 0}
        have hg_cont : ContinuousOn g (Icc t₀ t) :=
          continuousOn_const.mul
            ((((continuous_fst.add continuous_snd).comp_continuousOn
              (hx.continuousOn.mono fun s (hs : s ∈ Icc t₀ t) ↦
                hT_gt.le.trans (ht₀.trans hs.1)))).sub continuousOn_const)
        have hS_closed : IsClosed S :=
          hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
        let tstar : ℝ := sInf S
        have hmem : tstar ∈ S :=
          hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hle⟩ ⟨t₀, fun _ hs ↦ hs.1.1⟩
        have htstar_gt : t₀ < tstar :=
          lt_of_le_of_ne hmem.1.1 fun h ↦ by linarith [h ▸ hmem.2]
        have hbefore : ∀ s ∈ Ico t₀ tstar, 0 < g s := fun s hs ↦ by
          by_contra hs_le; push Not at hs_le
          exact not_le_of_gt hs.2
            (csInf_le ⟨t₀, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hs_le⟩)
        have hgt_ge : 0 ≤ g tstar := by
          have hne : (𝓝[Ioo t₀ tstar] tstar).NeBot := by
            rw [nhdsWithin_Ioo_eq_nhdsLT htstar_gt]; infer_instance
          have hsub : Ioo t₀ tstar ⊆ Icc t₀ t := fun s hs ↦ ⟨hs.1.le, hs.2.le.trans hmem.1.2⟩
          exact ge_of_tendsto ((hg_cont tstar hmem.1).mono hsub)
            (eventually_nhdsWithin_of_forall fun s (hs : s ∈ Ioo t₀ tstar) ↦
              (hbefore s ⟨hs.1.le, hs.2⟩).le)
        have hg_eq0 : g tstar = 0 := le_antisymm hmem.2 hgt_ge
        have hL_eq : L (x tstar) = L r := by
          dsimp [g] at hg_eq0
          have hσne : σ ≠ 0 := by dsimp [σ]; split_ifs <;> norm_num
          linarith [(mul_eq_zero.mp hg_eq0).resolve_left hσne]
        have hderiv_pos : 0 < σ * ((v (x tstar)).1 + (v (x tstar)).2) :=
          hcross_pos tstar (ht₀.trans hmem.1.1) hL_eq
        have hslope := (hasDerivAt_iff_tendsto_slope.mp
          (hg_deriv tstar (hT_gt.trans_le (ht₀.trans hmem.1.1)))).mono_left
          (nhdsWithin_mono tstar (s := Iio tstar) fun s (hs : s ∈ Iio tstar) ↦ LT.lt.ne hs)
        obtain ⟨s, hs_pos, hs_Ioo⟩ :=
          ((hslope.eventually (Ioi_mem_nhds hderiv_pos)).and (Ioo_mem_nhdsLT htstar_gt)).exists
        rw [slope_def_field, hg_eq0, sub_zero] at hs_pos
        have hs_neg : g s / (s - tstar) < 0 :=
          div_neg_of_pos_of_neg (hbefore s ⟨hs_Ioo.1.le, hs_Ioo.2⟩) (sub_neg.mpr hs_Ioo.2)
        linarith
      have hfreq_sign : (∀ M₀ : ℝ, ∃ t ≥ M₀, 0 < g t) ∧ (∀ M₀ : ℝ, ∃ t ≥ M₀, g t < 0) := by
        have h_hit : ∀ w ∈ omegaLimitSet x, L w ≠ L r →
            ∀ M₀ : ℝ, ∃ t ≥ M₀, (0 < L w - L r → L r < L (x t)) ∧
              (L w - L r < 0 → L (x t) < L r) := by
          intro w hw hne M₀
          let W₀ : Set (ℝ × ℝ) := {z | |L z - L w| < |L w - L r| / 2}
          have hW₀_open : IsOpen W₀ :=
            isOpen_lt ((continuous_fst.add continuous_snd).sub continuous_const).abs
              continuous_const
          have hwW₀ : w ∈ W₀ := by
            simp only [W₀, mem_ofPred_eq, sub_self, abs_zero]
            exact half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
          rw [mem_omegaLimitSet_iff, mapClusterPt_iff_frequently] at hw
          obtain ⟨t, ht, htW⟩ := frequently_atTop.mp (hw W₀ (hW₀_open.mem_nhds hwW₀)) M₀
          refine ⟨t, ht, fun hpos ↦ ?_, fun hneg ↦ ?_⟩
          · rw [mem_ofPred_eq, abs_of_pos hpos, abs_lt] at htW; linarith
          · rw [mem_ofPred_eq, abs_of_neg hneg, abs_lt] at htW; linarith
        rcases eq_or_ne σ 1 with hσ1 | hσneg
        · refine ⟨fun M₀ ↦ ?_, fun M₀ ↦ ?_⟩
          · obtain ⟨t, ht, hpos, _⟩ := h_hit q hq (by dsimp [r_val] at hLr_eq; linarith) M₀
            have hgt : L r < L (x t) := hpos (by dsimp [r_val, L] at hLr_eq ⊢; linarith)
            exact ⟨t, ht, by change σ * (L (x t) - L r) > 0; rw [hσ1, one_mul]; linarith⟩
          · obtain ⟨t, ht, _, hneg⟩ := h_hit p hp (by dsimp [r_val] at hLr_eq; linarith) M₀
            have hlt : L (x t) < L r := hneg (by dsimp [r_val, L] at hLr_eq ⊢; linarith)
            exact ⟨t, ht, by change σ * (L (x t) - L r) < 0; rw [hσ1, one_mul]; linarith⟩
        · have hσm1 : σ = -1 := by
            dsimp [σ] at hσneg ⊢
            split_ifs at hσneg ⊢
            · exact absurd rfl hσneg
            · rfl
          refine ⟨fun M₀ ↦ ?_, fun M₀ ↦ ?_⟩
          · obtain ⟨t, ht, _, hneg⟩ := h_hit p hp (by dsimp [r_val] at hLr_eq; linarith) M₀
            have hlt : L (x t) < L r := hneg (by dsimp [r_val, L] at hLr_eq ⊢; linarith)
            exact ⟨t, ht, by change σ * (L (x t) - L r) > 0; rw [hσm1]; linarith⟩
          · obtain ⟨t, ht, hpos, _⟩ := h_hit q hq (by dsimp [r_val] at hLr_eq; linarith) M₀
            have hgt : L r < L (x t) := hpos (by dsimp [r_val, L] at hLr_eq ⊢; linarith)
            exact ⟨t, ht, by change σ * (L (x t) - L r) < 0; rw [hσm1]; linarith⟩
      obtain ⟨t₁, ht₁, hg_pos⟩ := hfreq_sign.1 T
      obtain ⟨t₂, ht₂, hg_neg⟩ := hfreq_sign.2 t₁
      exact absurd (hg_stay_pos t₁ ht₁ hg_pos t₂ ht₂) (not_lt.mpr hg_neg.le)
  obtain ⟨e, heΩ⟩ := hΩ_ne
  have hΩ_eq : omegaLimitSet x = {e} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨heΩ, fun z hz ↦ hΩ_subsing hz heΩ⟩
  have hx_tend : Tendsto x atTop (𝓝 e) := by
    have hinf := tendsto_infDist_omegaLimitSet_zero_of_isCompact_closure hK_comp
    rw [hΩ_eq] at hinf
    simp only [Metric.infDist_singleton] at hinf
    exact tendsto_iff_dist_tendsto_zero.mpr hinf
  have heU : e ∈ I ×ˢ J := hΩ_sub heΩ
  have hve : v e = 0 := by
    obtain ⟨he_in, he_deriv, _, _⟩ := openFlow_compact_global hU hv hx hK_comp hK_sub heΩ
    have hconst : ∀ t : ℝ, openFlow hU v e t = e := fun t ↦ hΩ_subsing (he_in t) heΩ
    have hd := he_deriv 0
    have hd0 : HasDerivAt (openFlow hU v e) 0 0 :=
      (hasDerivAt_const 0 e).congr_of_eventuallyEq (Eventually.of_forall hconst)
    have hv_eq := hd.unique hd0
    simpa [hconst 0] using hv_eq
  exact ⟨e, heU, hve, hx_tend⟩

end HirschConvergence

/-! ### 4. Active Linear Convergence Witness and Rotational Sharpness Counterexample -/

section Witnesses

/-- **Active strongly competitive convergence witness**: the linear competitive system
`v (x₁, x₂) = (-x₁ - x₂ / 2 + 3 / 2, -x₂ - x₁ / 2 + 3 / 2)` on `(0, ∞) × (0, ∞)` is `C¹` and
strongly competitive (`∂₂ v₁ = -1 / 2 < 0`, `∂₁ v₂ = -1 / 2 < 0`), and its explicit trajectory from
`(2, 1)` stays inside the compact box `[1 / 2, 5 / 2]^2 ⊂ (0, ∞)^2` and converges to `(1, 1)`. -/
theorem exists_planarStronglyCompetitiveOn_convergence_witness :
    let v : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-p.1 - p.2 / 2 + 3 / 2, -p.2 - p.1 / 2 + 3 / 2)
    let x : ℝ → ℝ × ℝ := fun t ↦
      (1 + Real.exp (-3 / 2 * t) / 2 + Real.exp (-t / 2) / 2,
       1 + Real.exp (-3 / 2 * t) / 2 - Real.exp (-t / 2) / 2)
    ContDiffOn ℝ 1 v (Ioi 0 ×ˢ Ioi 0) ∧
    IsPlanarStronglyCompetitiveOn v (Ioi 0 ×ˢ Ioi 0) ∧
    IsGlobalForwardODESol v (Ioi 0 ×ˢ Ioi 0) (2, 1) x ∧
    IsCompact (closure (x '' Ici 0)) ∧
    closure (x '' Ici 0) ⊆ Ioi 0 ×ˢ Ioi 0 ∧
    (∃ e ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), v e = 0 ∧ Tendsto x atTop (𝓝 e)) := by
  intro v x
  have hv_cd : ContDiff ℝ 1 v :=
    ((contDiff_fst.neg.sub (contDiff_snd.div_const 2)).add contDiff_const).prodMk
      ((contDiff_snd.neg.sub (contDiff_fst.div_const 2)).add contDiff_const)
  have hcomp : IsPlanarStronglyCompetitiveOn v (Ioi 0 ×ˢ Ioi 0) := fun p _ ↦ by
    have hsnd : HasDerivAt (fun y ↦ -p.1 - y / 2 + 3 / 2) (-1 / 2) p.2 :=
      (((hasDerivAt_const p.2 (-p.1)).sub ((hasDerivAt_id' p.2).div_const 2)).add_const
        (3 / 2)).congr_deriv (by ring)
    have hfst : HasDerivAt (fun x₁ ↦ -p.2 - x₁ / 2 + 3 / 2) (-1 / 2) p.1 :=
      (((hasDerivAt_const p.1 (-p.2)).sub ((hasDerivAt_id' p.1).div_const 2)).add_const
        (3 / 2)).congr_deriv (by ring)
    rw [partialSnd_def, partialFst_def, hsnd.deriv, hfst.deriv]
    norm_num
  have hmem : ∀ t : ℝ, 0 ≤ t → x t ∈ Icc (1 / 2 : ℝ) (5 / 2) ×ˢ Icc (1 / 2 : ℝ) (5 / 2) :=
    fun t ht ↦ by
      have he1 : 0 < Real.exp (-3 / 2 * t) := Real.exp_pos _
      have he2 : 0 < Real.exp (-t / 2) := Real.exp_pos _
      have he1_le : Real.exp (-3 / 2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have he2_le : Real.exp (-t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      exact ⟨⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩,
        ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩⟩
  have hx0 : x 0 = (2, 1) := Prod.ext (by simp [x]; norm_num) (by simp [x])
  have hx_sol : IsGlobalForwardODESol v (Ioi 0 ×ˢ Ioi 0) (x 0) x := by
    refine ⟨rfl, fun t ht ↦ ?_, fun t _ ↦ ?_⟩
    · have hm := hmem t ht
      refine ⟨show (0 : ℝ) < (x t).1 by linarith [hm.1.1],
        show (0 : ℝ) < (x t).2 by linarith [hm.2.1]⟩
    · have hde1 :
          HasDerivAt (fun s ↦ Real.exp (-3 / 2 * s)) (-3 / 2 * Real.exp (-3 / 2 * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-3 / 2 : ℝ)).exp
      have hde2 : HasDerivAt (fun s ↦ Real.exp (-s / 2)) (-1 / 2 * Real.exp (-t / 2)) t := by
        have hd : HasDerivAt (fun s : ℝ ↦ -s / 2) (-1 / 2) t :=
          ((hasDerivAt_id' t).neg.div_const 2).congr_deriv (by ring)
        simpa [mul_comm] using hd.exp
      have hd1 : HasDerivAt (fun s ↦ (x s).1)
          (-3 / 2 * Real.exp (-3 / 2 * t) / 2 + -1 / 2 * Real.exp (-t / 2) / 2) t :=
        (((hasDerivAt_const t (1 : ℝ)).fun_add (hde1.div_const 2)).fun_add
          (hde2.div_const 2)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun s ↦ (x s).2)
          (-3 / 2 * Real.exp (-3 / 2 * t) / 2 - -1 / 2 * Real.exp (-t / 2) / 2) t :=
        (((hasDerivAt_const t (1 : ℝ)).fun_add (hde1.div_const 2)).fun_sub
          (hde2.div_const 2)).congr_deriv (by ring)
      have hprod : HasDerivAt x
          (-3 / 2 * Real.exp (-3 / 2 * t) / 2 + -1 / 2 * Real.exp (-t / 2) / 2,
           -3 / 2 * Real.exp (-3 / 2 * t) / 2 - -1 / 2 * Real.exp (-t / 2) / 2) t :=
        hd1.prodMk hd2
      have hderiv_eq :
          (-3 / 2 * Real.exp (-3 / 2 * t) / 2 + -1 / 2 * Real.exp (-t / 2) / 2,
           -3 / 2 * Real.exp (-3 / 2 * t) / 2 - -1 / 2 * Real.exp (-t / 2) / 2) = v (x t) := by
        ext <;> dsimp [v, x] <;> ring
      exact hderiv_eq ▸ hprod.hasDerivWithinAt
  have hK_sub : Icc (1 / 2 : ℝ) (5 / 2) ×ˢ Icc (1 / 2 : ℝ) (5 / 2) ⊆ Ioi 0 ×ˢ Ioi 0 :=
    fun p hp ↦ ⟨show (0 : ℝ) < p.1 by linarith [hp.1.1], show (0 : ℝ) < p.2 by linarith [hp.2.1]⟩
  have hbox_comp : IsCompact (Icc (1 / 2 : ℝ) (5 / 2) ×ˢ Icc (1 / 2 : ℝ) (5 / 2)) :=
    isCompact_Icc.prod isCompact_Icc
  have hcl_sub : closure (x '' Ici 0) ⊆ Icc (1 / 2 : ℝ) (5 / 2) ×ˢ Icc (1 / 2 : ℝ) (5 / 2) :=
    closure_minimal (by rintro _ ⟨t, ht, rfl⟩; exact hmem t ht) hbox_comp.isClosed
  have hK_comp : IsCompact (closure (x '' Ici 0)) :=
    hbox_comp.of_isClosed_subset isClosed_closure hcl_sub
  exact ⟨hv_cd.contDiffOn, hcomp, hx0 ▸ hx_sol, hK_comp, hcl_sub.trans hK_sub,
    tendsto_equilibrium_of_planarStronglyCompetitiveOn isOpen_Ioi (convex_Ioi 0)
      isOpen_Ioi (convex_Ioi 0) hv_cd.contDiffOn hcomp hx_sol hK_comp (hcl_sub.trans hK_sub)⟩

/-- **Sharpness counterexample**: the rotational planar vector field `v (x₁, x₂) = (-x₂, x₁)` on
`ℝ × ℝ` fails competitiveness (`∂₁ v₂ = 1 > 0`), and its precompact periodic trajectory
`x(t) = (cos t, sin t)` stays on the unit circle without converging to any equilibrium. -/
theorem not_tendsto_rotation_noncompetitive_counterexample :
    let v : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-p.2, p.1)
    let x : ℝ → ℝ × ℝ := fun t ↦ (Real.cos t, Real.sin t)
    ¬ IsPlanarCompetitiveOn v (univ ×ˢ univ) ∧
    IsGlobalForwardODESol v (univ ×ˢ univ) (1, 0) x ∧
    IsCompact (closure (x '' Ici 0)) ∧
    ¬ ∃ e : ℝ × ℝ, Tendsto x atTop (𝓝 e) := by
  intro v x
  refine ⟨fun hcomp ↦ ?_, ⟨by simp [x], fun _ _ ↦ ⟨trivial, trivial⟩, fun t _ ↦ ?_⟩, ?_, ?_⟩
  · have h := (hcomp (0, 0) ⟨trivial, trivial⟩).2
    have hfst : HasDerivAt (fun s : ℝ ↦ (v (s, 0)).2) 1 0 := by simpa [v] using hasDerivAt_id' 0
    rw [partialFst_def, hfst.deriv] at h
    norm_num at h
  · exact HasDerivAt.hasDerivWithinAt ((Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t))
  · have hsub : x '' Ici 0 ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
      rintro _ ⟨t, _, rfl⟩
      exact ⟨⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩,
        ⟨Real.neg_one_le_sin t, Real.sin_le_one t⟩⟩
    have hbox : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    exact hbox.of_isClosed_subset isClosed_closure (closure_minimal hsub hbox.isClosed)
  · rintro ⟨e, he⟩
    have he_cos : Tendsto (fun t ↦ Real.cos t) atTop (𝓝 e.1) := (continuous_fst.tendsto _).comp he
    have h1 := tendsto_nhds_unique (he_cos.comp (tendsto_natCast_atTop_atTop.atTop_mul_const
      (by positivity : 0 < 2 * Real.pi)))
      (tendsto_const_nhds (x := (1 : ℝ)).congr fun k ↦ by
        simp [Real.cos_nat_mul_two_pi])
    have hneg1 := tendsto_nhds_unique (he_cos.comp (tendsto_atTop_add_const_left atTop Real.pi
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < 2 * Real.pi))))
      (tendsto_const_nhds (x := (-1 : ℝ)).congr fun k ↦ by
        simp [Real.cos_add_nat_mul_two_pi])
    linarith

end Witnesses

end ODE

end
