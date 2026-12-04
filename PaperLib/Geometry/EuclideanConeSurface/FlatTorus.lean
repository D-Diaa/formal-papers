module

public import PaperLib.Combinatorics.RibbonGraph.CleanMap.DegreeFormula
public import PaperLib.Geometry.EuclideanConeSurface.Basic
public import PaperLib.Geometry.EuclideanConeSurface.HolonomyTheorem

import Mathlib.Analysis.Complex.Liouville
import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# Trivial Rotational Holonomy on Flat Tori and Ribbon-Graph Coverings

This module establishes two general geometric and combinatorial building blocks for flat tori and
combinatorial maps:

1. **Vanishing rotational holonomy on cone-free tori**
   (`TauCeti.EuclideanConeSurface.rotHolonomyGroup_eq_bot_of_coneSet_empty`): on any compact
   connected Hausdorff second-countable Riemann surface `M` homeomorphic to `Circle × Circle`, a
   cone-free Euclidean cone surface `S : TauCeti.EuclideanConeSurface M` (`S.coneSet = ∅`) whose
   rotational holonomy group is contained in `TauCeti.cyclicCircleSubgroup n` for some `0 < n` has
   trivial rotational holonomy (`S.rotHolonomyGroup x₀ = ⊥`).
2. **Combinatorial homomorphisms and coverings of finite ribbon graphs**
   (`PaperLib.RibbonGraph.Hom`, `PaperLib.RibbonGraph.Hom.IsCovering`): dart maps intertwining
     vertex
   rotation `rot` and edge reversal `edgeRev`, induced cell maps (`mapVertex`, `mapEdge`,
   `mapFace`), automatic surjectivity onto connected targets (`Hom.surjective_of_isConnected`), and
   constant dart-fiber cardinality for combinatorial coverings onto connected ribbon graphs
   (`Hom.IsCovering.card_fiber_mul_card_D`).

## Main declarations

- `TauCeti.EuclideanConeSurface.rotHolonomyGroup_eq_bot_of_coneSet_empty`,
  `TauCeti.EuclideanConeSurface.rotHolonomyGroup_eq_bot_of_coneSet_empty_le_cyclic`: cone-free
  finite-cyclic rotational holonomy on a topological torus is trivial.
- `PaperLib.RibbonGraph.Hom`, `PaperLib.RibbonGraph.Hom.id`, `PaperLib.RibbonGraph.Hom.comp`,
  `PaperLib.RibbonGraph.Hom.ofIso`, `PaperLib.RibbonGraph.Hom.map_facePerm`,
  `PaperLib.RibbonGraph.Hom.mapVertex`, `PaperLib.RibbonGraph.Hom.mapEdge`,
  `PaperLib.RibbonGraph.Hom.mapFace`: homomorphisms of finite ribbon graphs and induced cell maps.
- `PaperLib.RibbonGraph.Hom.surjective_of_isConnected`,
  `PaperLib.RibbonGraph.Hom.mapVertex_surjective_of_isConnected`,
  `PaperLib.RibbonGraph.Hom.mapEdge_surjective_of_isConnected`,
  `PaperLib.RibbonGraph.Hom.mapFace_surjective_of_isConnected`: surjectivity onto connected ribbon
  graphs.
- `PaperLib.RibbonGraph.Hom.IsCovering`,
  `PaperLib.RibbonGraph.Hom.card_fiber_eq_of_isConnected`,
  `PaperLib.RibbonGraph.Hom.IsCovering.card_fiber_eq`,
  `PaperLib.RibbonGraph.Hom.IsCovering.card_fiber_pos`,
  `PaperLib.RibbonGraph.Hom.IsCovering.card_fiber_mul_card_D`: combinatorial coverings of ribbon
  graphs and constant fiber cardinality over connected targets.
-/

public section
noncomputable section

open Set Filter Topology ChartedSpace StructureGroupoid
open scoped Manifold ContDiff UpperHalfPlane

namespace TauCeti

open PaperLib
/-! ### Part 1: Trivial Rotational Holonomy on Cone-Free Tori -/

namespace EuclideanConeSurface

section FlatTorusHolonomy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

private theorem isLocalDiffeomorph_markedComplexTorusMk' (τ : ℍ) :
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (Complex.markedComplexTorusMk τ) := by
  rw [Complex.markedComplexTorusMk_def, (Complex.periodLattice τ).coe_orbitRelQuotientMkHom]
  exact TauCeti.isLocalDiffeomorph_addQuotientMk (G := Complex.periodLattice τ) (M := ℂ)
    (I := 𝓘(ℂ)) (n := ω)

private def torusLiftCoord (τ : ℍ) (Φ : M ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Complex.MarkedComplexTorus τ)
    (z₀ : ℂ) (y : M) : ℂ :=
  (isLocalDiffeomorph_markedComplexTorusMk' τ z₀).localInverse (Φ y)

private theorem torusLiftCoord_eventuallyEq_add_const (τ : ℍ)
    (Φ : M ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Complex.MarkedComplexTorus τ) {z₁ z₂ : ℂ} {x : M}
    (hz₁ : Complex.markedComplexTorusMk τ z₁ = Φ x)
    (hz₂ : Complex.markedComplexTorusMk τ z₂ = Φ x) :
    torusLiftCoord τ Φ z₂ =ᶠ[𝓝 x] fun y ↦ torusLiftCoord τ Φ z₁ y + (z₂ - z₁) := by
  have hmem : z₂ - z₁ ∈ Complex.periodLattice τ :=
    Complex.markedComplexTorusMk_eq_iff.mp (hz₂.trans hz₁.symm)
  let h₁ := isLocalDiffeomorph_markedComplexTorusMk' τ z₁
  let h₂ := isLocalDiffeomorph_markedComplexTorusMk' τ z₂
  have hx₁ : Φ x ∈ h₁.localInverse.source := hz₁ ▸ h₁.localInverse_mem_source
  have hL₁z₁ : h₁.localInverse (Φ x) = z₁ := by
    rw [← hz₁]; exact h₁.localInverse_left_inv h₁.localInverse_mem_target
  have hshift : Tendsto (fun w : ℂ ↦ w + (z₂ - z₁)) (𝓝 z₁) (𝓝 z₂) := by
    have hc : Continuous (fun w : ℂ ↦ w + (z₂ - z₁)) := continuous_id.add continuous_const
    simpa only [add_sub_cancel] using hc.continuousAt (x := z₁) |>.tendsto
  have hcomp_z₁ : ∀ᶠ w in 𝓝 z₁,
      h₂.localInverse (Complex.markedComplexTorusMk τ w) = w + (z₂ - z₁) := by
    filter_upwards [hshift.eventually
      (h₂.localInverse.open_target.mem_nhds h₂.localInverse_mem_target)] with w hw
    have heq : Complex.markedComplexTorusMk τ (w + (z₂ - z₁)) = Complex.markedComplexTorusMk τ w :=
      Complex.markedComplexTorusMk_eq_iff.mpr (by simpa only [add_sub_cancel_left] using hmem)
    rw [← heq]; exact h₂.localInverse_left_inv hw
  have hcont_L₁ : Tendsto (fun y ↦ h₁.localInverse (Φ y)) (𝓝 x) (𝓝 z₁) := by
    have ht := ((hz₁ ▸ h₁.continuousAt_localInverse).comp Φ.continuous.continuousAt).tendsto
    rwa [Function.comp_apply, hL₁z₁] at ht
  filter_upwards [Φ.continuous.continuousAt.eventually (h₁.localInverse_open_source.mem_nhds hx₁),
    hcont_L₁.eventually hcomp_z₁] with y hy₁ hy_eq
  change h₂.localInverse (Φ y) = h₁.localInverse (Φ y) + (z₂ - z₁)
  exact (congrArg h₂.localInverse (h₁.localInverse_right_inv hy₁)).symm.trans hy_eq

private theorem torusLiftCoord_eventuallyEq_of_mem_source (τ : ℍ)
    (Φ : M ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Complex.MarkedComplexTorus τ) {z₀ : ℂ} {y : M}
    (hy : Φ y ∈ (isLocalDiffeomorph_markedComplexTorusMk' τ z₀).localInverse.source) :
    torusLiftCoord τ Φ ((isLocalDiffeomorph_markedComplexTorusMk' τ z₀).localInverse (Φ y)) =ᶠ[𝓝 y]
      torusLiftCoord τ Φ z₀ := by
  let h₀ := isLocalDiffeomorph_markedComplexTorusMk' τ z₀
  let z_w := h₀.localInverse (Φ y)
  let h_zw := isLocalDiffeomorph_markedComplexTorusMk' τ z_w
  have hcont_L₀ : ContinuousAt (torusLiftCoord τ Φ z₀) y :=
    (h₀.contMDiffOn_localInverse.continuousOn.continuousAt
      (h₀.localInverse_open_source.mem_nhds hy)).comp (g := h₀.localInverse) (f := Φ)
      Φ.continuous.continuousAt
  filter_upwards [Φ.continuous.continuousAt.eventually (h₀.localInverse_open_source.mem_nhds hy),
    hcont_L₀.eventually h_zw.localInverse_eventuallyEq_left] with p hp_Φ hp_id
  change h_zw.localInverse (Φ p) = h₀.localInverse (Φ p)
  exact (congrArg h_zw.localInverse (h₀.localInverse_right_inv hp_Φ)).symm.trans hp_id

private theorem analyticAt_torusLiftCoord_comp_symm (τ : ℍ)
    (Φ : M ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Complex.MarkedComplexTorus τ)
    {e : OpenPartialHomeomorph M ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 M)
    {x : M} (hx : x ∈ e.source) {z₀ : ℂ} (hz₀ : Complex.markedComplexTorusMk τ z₀ = Φ x) :
    AnalyticAt ℂ (torusLiftCoord τ Φ z₀ ∘ e.symm) (e x) ∧
      deriv (torusLiftCoord τ Φ z₀ ∘ e.symm) (e x) ≠ 0 := by
  let h₀ := isLocalDiffeomorph_markedComplexTorusMk' τ z₀
  have hω_ne : (ω : ℕ∞ω) ≠ 0 := by simp
  have hx₀ : Φ x ∈ h₀.localInverse.source := hz₀ ▸ h₀.localInverse_mem_source
  have hmd_coord : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (torusLiftCoord τ Φ z₀) y := by
    filter_upwards [Φ.continuous.continuousAt.eventually
      (h₀.localInverse_open_source.mem_nhds hx₀)] with y hy
    exact ((h₀.contMDiffOn_localInverse.contMDiffAt
      (h₀.localInverse_open_source.mem_nhds hy)).mdifferentiableAt hω_ne).comp y
        (Φ.contMDiff.contMDiffAt.mdifferentiableAt hω_ne)
  have han : AnalyticAt ℂ (torusLiftCoord τ Φ z₀ ∘ e.symm) (e x) :=
    TauCeti.analyticAt_chart_comp_comp_symm he
      (IsManifold.chart_mem_maximalAtlas (torusLiftCoord τ Φ z₀ x)) hx (mem_chart_source ℂ _)
      hmd_coord
  have hinv_md : ∀ᶠ w in 𝓝 z₀,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w ↦ Φ.symm (Complex.markedComplexTorusMk τ w)) w :=
    Eventually.of_forall fun w ↦
      (Φ.symm.contMDiff.contMDiffAt.mdifferentiableAt hω_ne).comp w
        (((Complex.contMDiff_markedComplexTorusMk τ ω).contMDiffAt).mdifferentiableAt hω_ne)
  have hfx : Φ.symm (Complex.markedComplexTorusMk τ z₀) = x := by rw [hz₀, Φ.symm_apply_apply]
  have han_inv : AnalyticAt ℂ (fun w ↦ e (Φ.symm (Complex.markedComplexTorusMk τ w))) z₀ :=
    TauCeti.analyticAt_chart_comp_comp_symm (IsManifold.chart_mem_maximalAtlas z₀) he
      (mem_chart_source ℂ z₀) (hfx.symm ▸ hx) hinv_md
  have hev_id : (fun w ↦ (torusLiftCoord τ Φ z₀ ∘ e.symm)
      (e (Φ.symm (Complex.markedComplexTorusMk τ w)))) =ᶠ[𝓝 z₀] id := by
    have ht_inv : Tendsto (fun w ↦ Φ.symm (Complex.markedComplexTorusMk τ w)) (𝓝 z₀) (𝓝 x) := by
      have ht := (hinv_md.self_of_nhds).continuousAt.tendsto; rwa [hfx] at ht
    filter_upwards [ht_inv.eventually (e.open_source.mem_nhds hx),
      h₀.localInverse.open_target.mem_nhds h₀.localInverse_mem_target] with w hw_e hw_t
    dsimp only [Function.comp_apply, torusLiftCoord]
    rw [e.left_inv hw_e, Φ.apply_symm_apply, h₀.localInverse_left_inv hw_t, id_eq]
  refine ⟨han, fun h0 ↦ zero_ne_one (α := ℂ) ?_⟩
  have hval0 : e (Φ.symm (Complex.markedComplexTorusMk τ z₀)) = e x := congrArg e hfx
  have h1 : deriv (torusLiftCoord τ Φ z₀ ∘ e.symm) (e x) *
      deriv (fun w ↦ e (Φ.symm (Complex.markedComplexTorusMk τ w))) z₀ = 1 := by
    have h1' := (((hval0 ▸ han.differentiableAt.hasDerivAt).comp z₀
      han_inv.differentiableAt.hasDerivAt).congr_of_eventuallyEq hev_id.symm).unique
        (hasDerivAt_id z₀)
    rwa [hval0] at h1'
  rwa [h0, zero_mul] at h1

private theorem analyticAt_const_of_pow_eventuallyEq {q : ℂ → ℂ} {n : ℕ} (hn : 0 < n)
    (hq_an : AnalyticAt ℂ q 0) (hq0_ne : q 0 ≠ 0)
    (hpow : ∀ᶠ w in 𝓝 (0 : ℂ), (q w) ^ n = (q 0) ^ n) :
    ∀ᶠ w in 𝓝 (0 : ℂ), q w = q 0 := by
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.eventually_nhds_iff.mp
    (hq_an.eventually_analyticAt.and ((hq_an.continuousAt.eventually_ne hq0_ne).and hpow))
  have hdiff_ball : DifferentiableOn ℂ q (Metric.ball 0 δ) := fun w hw ↦
    (hδ_prop (by simpa [dist_zero_right] using hw)).1.differentiableAt.differentiableWithinAt
  have hderiv_zero : ∀ w ∈ Metric.ball (0 : ℂ) δ, deriv q w = 0 := fun w hw ↦ by
    have hw_d : dist w 0 < δ := by simpa [dist_zero_right] using hw
    have hqw_diff : DifferentiableAt ℂ q w := (hδ_prop hw_d).1.differentiableAt
    have hqw_ne : q w ≠ 0 := (hδ_prop hw_d).2.1
    have hpow_loc : (fun z ↦ (q z) ^ n) =ᶠ[𝓝 w] fun _ ↦ (q 0) ^ n := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
      exact (hδ_prop (by simpa [dist_zero_right] using hz)).2.2
    have hd_pow : HasDerivAt (fun z ↦ (q z) ^ n) ((n : ℂ) * (q w) ^ (n - 1) * deriv q w) w := by
      simpa using hqw_diff.hasDerivAt.fun_pow n
    have hd_zero : (n : ℂ) * (q w) ^ (n - 1) * deriv q w = 0 :=
      (hd_pow.congr_of_eventuallyEq hpow_loc.symm).deriv.symm.trans
        (deriv_const w ((q 0) ^ n))
    exact (mul_eq_zero.mp hd_zero).resolve_left
      (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero (n - 1) hqw_ne))
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)] with w hw
  exact (convex_ball (0 : ℂ) δ).is_const_of_fderivWithin_eq_zero hdiff_ball (fun z hz ↦ by
    have hqz := (hδ_prop (by simpa [dist_zero_right] using hz)).1.differentiableAt
    rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffWithinAt hz) hqz]
    have h0 : HasDerivAt q 0 z := hderiv_zero z hz ▸ hqz.hasDerivAt
    simpa using h0.hasFDerivAt.fderiv) hw (Metric.mem_ball_self hδ_pos)

/-- On a compact connected Hausdorff second-countable Riemann surface `M` homeomorphic to
`Circle × Circle`, any Euclidean cone surface `S : EuclideanConeSurface M` with empty cone set
`S.coneSet = ∅` and rotational holonomy `S.rotHolonomyGroup x₀ ≤ cyclicCircleSubgroup n` (`0 < n`)
has trivial rotational holonomy `S.rotHolonomyGroup x₀ = ⊥`. -/
theorem rotHolonomyGroup_eq_bot_of_coneSet_empty_le_cyclic
    [IsManifold 𝓘(ℂ) 1 M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    [SecondCountableTopology M] (htorus : Nonempty (M ≃ₜ Circle × Circle))
    (S : EuclideanConeSurface M) (hcone : S.coneSet = ∅)
    (x₀ : S.SmoothLocus) {n : ℕ} (hn : 0 < n)
    (hH : S.rotHolonomyGroup x₀ ≤ cyclicCircleSubgroup n) :
    S.rotHolonomyGroup x₀ = ⊥ := by
  obtain ⟨τ, ⟨Φ⟩⟩ := Complex.exists_biholomorph_markedComplexTorus_of_homeomorph_torus htorus
  let zLift : M → ℂ := fun p ↦
    Function.surjInv (Complex.isOpenQuotientMap_markedComplexTorusMk τ).surjective (Φ p)
  have hzLift : ∀ p : M, Complex.markedComplexTorusMk τ (zLift p) = Φ p := fun p ↦
    Function.surjInv_eq (Complex.isOpenQuotientMap_markedComplexTorusMk τ).surjective (Φ p)
  let uLift : S.SmoothLocus → UniversalCover x₀ :=
    Function.surjInv (UniversalCover.proj_surjective (x₀ := x₀))
  have huLift : ∀ x : S.SmoothLocus, (uLift x).proj = x :=
    Function.surjInv_eq (UniversalCover.proj_surjective (x₀ := x₀))
  let devChart : OpenPartialHomeomorph M ℂ → UniversalCover x₀ → ℂ → ℂ := fun e u w ↦
    pullbackChart S.coneSet e
      (fun y ↦ S.developingMap x₀
        ((UniversalCover.isCoveringMap x₀).isLocalHomeomorph.localInverseAt u y)) w
  have hdev_ev : ∀ (e : OpenPartialHomeomorph M ℂ) (x : S.SmoothLocus), x.1 ∈ e.source →
      ∀ (u : UniversalCover x₀), u.proj = x →
        devChart e u =ᶠ[𝓝 (e x.1)]
          fun w ↦ pathTransport EuclideanMotion2D ℂ u.path • S.pullbackFlatChart e x w :=
    fun e x hx u hu ↦ by
      let hp := (UniversalCover.isCoveringMap x₀).isLocalHomeomorph
      let L := hp.localInverseAt u
      have hx_L : x ∈ L.source := hu ▸ hp.apply_self_mem_localInverseAt_source
      have hLu : L x = u := hu ▸ hp.localInverseAt_apply_self
      have hev_dev := universalDevelopingMap_eventuallyEq_chartAt EuclideanMotion2D ℂ x₀ u
      obtain ⟨V_dev, hV_dev_prop, hV_dev_open, hu_V_dev⟩ := eventually_nhds_iff.mp
        (by rwa [← S.developingMap_def x₀] at hev_dev)
      have hx_open : x ∈ L.source ∩ L ⁻¹' V_dev := ⟨hx_L, by change L x ∈ V_dev; rwa [hLu]⟩
      obtain ⟨W_M, hWM_open, hWM_eq⟩ := isOpen_induced_iff.mp
        (L.continuousOn.isOpen_inter_preimage L.open_source hV_dev_open)
      have hx_WM : x.1 ∈ W_M := (hWM_eq ▸ hx_open : x ∈ Subtype.val ⁻¹' W_M)
      have hts : Tendsto e.symm (𝓝 (e x.1)) (𝓝 x.1) := e.tendsto_symm hx
      filter_upwards [hts.eventually (S.isOpen_compl_coneSet.mem_nhds x.2),
        hts.eventually (hWM_open.mem_nhds hx_WM)] with w hwnot hwWM
      have hmem_ind : (⟨e.symm w, hwnot⟩ : S.SmoothLocus) ∈ L.source ∩ L ⁻¹' V_dev :=
        hWM_eq.symm ▸ hwWM
      change pullbackChart S.coneSet e _ w =
        pathTransport EuclideanMotion2D ℂ u.path • S.pullbackFlatChart e x w
      rw [pullbackChart_apply_of_not_mem hwnot, hV_dev_prop _ hmem_ind.2,
        S.pullbackFlatChart_apply_of_not_mem e x hwnot]
      dsimp only
      congr 1
      rw [hp.chartAt_chartedSpaceComap_apply (H := ℂ) u (L ⟨e.symm w, hwnot⟩), hu]
      exact congrArg (chartAt ℂ x) (hp.apply_localInverseAt_of_mem hmem_ind.1)
  have hdev_pow : ∀ (e : OpenPartialHomeomorph M ℂ) (x : S.SmoothLocus), x.1 ∈ e.source →
      ∀ {u₁ u₂ : UniversalCover x₀}, u₁.proj = x → u₂.proj = x →
        (deriv (devChart e u₁) (e x.1)) ^ n = (deriv (devChart e u₂) (e x.1)) ^ n :=
    fun e x hx {u₁ u₂} hu₁ hu₂ ↦ by
      obtain ⟨γ, rfl⟩ := UniversalCover.proj_eq_iff_mem_orbit.mp (hu₁.trans hu₂.symm)
      have hev₁ := hdev_ev e x hx (γ • u₂) hu₁
      have hev₂ := hdev_ev e x hx u₂ hu₂
      by_cases hdiff : DifferentiableAt ℂ (S.pullbackFlatChart e x) (e x.1)
      · have hd₁ := (((EuclideanMotion2D.hasDerivAt_smul _ _).comp (e x.1)
          hdiff.hasDerivAt).congr_of_eventuallyEq hev₁).deriv
        have hd₂ := (((EuclideanMotion2D.hasDerivAt_smul _ _).comp (e x.1)
          hdiff.hasDerivAt).congr_of_eventuallyEq hev₂).deriv
        have hpath : pathTransport EuclideanMotion2D ℂ (γ • u₂).path =
            S.affineHolonomyHom x₀ γ * pathTransport EuclideanMotion2D ℂ u₂.path := by
          rcases u₂ with ⟨p, q⟩
          change pathTransport EuclideanMotion2D ℂ (γ⁻¹.toPath.trans q) = _
          rw [pathTransport_trans, S.affineHolonomyHom_apply, holonomyHom_apply]
        have hrot_pow : (((S.affineHolonomyHom x₀ γ).rot : ℂ)) ^ n = 1 := by
          have hmem : S.rotHolonomyHom x₀ γ ∈ cyclicCircleSubgroup n :=
            hH ((S.mem_rotHolonomyGroup_iff x₀).mpr ⟨γ, rfl⟩)
          rw [mem_cyclicCircleSubgroup_iff, S.rotHolonomyHom_apply] at hmem
          simpa only [Circle.coe_pow, Circle.coe_one] using congrArg ((↑) : Circle → ℂ) hmem
        rw [hd₁, hd₂, hpath, EuclideanMotion2D.mul_rot, Circle.coe_mul, mul_assoc, mul_pow,
          hrot_pow, one_mul]
      · have hnd : ∀ {u : UniversalCover x₀},
            devChart e u =ᶠ[𝓝 (e x.1)]
              (fun w ↦ pathTransport EuclideanMotion2D ℂ u.path • S.pullbackFlatChart e x w) →
            ¬ DifferentiableAt ℂ (devChart e u) (e x.1) := fun {u} hev hd ↦ hdiff <| by
          set g := pathTransport EuclideanMotion2D ℂ u.path
          have hinv : S.pullbackFlatChart e x =ᶠ[𝓝 (e x.1)] fun w ↦ g⁻¹ • devChart e u w :=
            hev.mono fun w hw ↦ by dsimp only at hw ⊢; rw [hw, inv_smul_smul]
          exact (((EuclideanMotion2D.hasDerivAt_smul g⁻¹ _).comp (e x.1)
            hd.hasDerivAt).congr_of_eventuallyEq hinv).differentiableAt
        rw [deriv_zero_of_not_differentiableAt (hnd hev₁),
          deriv_zero_of_not_differentiableAt (hnd hev₂)]
  have hnot_cone : ∀ p : M, p ∉ S.coneSet := fun p hp ↦ by simp [hcone] at hp
  let F : M → ℂ := fun p ↦
    let x : S.SmoothLocus := ⟨p, hnot_cone p⟩
    (deriv (devChart (chartAt ℂ p) (uLift x)) (chartAt ℂ p p) /
      deriv (torusLiftCoord τ Φ (zLift p) ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)) ^ n
  have hF_chart : ∀ {e : OpenPartialHomeomorph M ℂ}, e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 M →
      ∀ (x : S.SmoothLocus), x.1 ∈ e.source →
      ∀ {z₀ : ℂ}, Complex.markedComplexTorusMk τ z₀ = Φ x.1 →
      ∀ {u : UniversalCover x₀}, u.proj = x →
        F x.1 = (deriv (devChart e u) (e x.1) /
          deriv (torusLiftCoord τ Φ z₀ ∘ e.symm) (e x.1)) ^ n :=
    fun {e} he x hx_e {z₀} hz₀ {u} hu ↦ by
      let c := chartAt ℂ x.1
      have hc_max : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 M := IsManifold.chart_mem_maximalAtlas x.1
      have hx_c : x.1 ∈ c.source := mem_chart_source ℂ x.1
      have hd_Z_eq : deriv (torusLiftCoord τ Φ (zLift x.1) ∘ c.symm) (c x.1) =
          deriv (torusLiftCoord τ Φ z₀ ∘ c.symm) (c x.1) := by
        have hev_w : torusLiftCoord τ Φ (zLift x.1) ∘ c.symm =ᶠ[𝓝 (c x.1)]
            fun w ↦ (torusLiftCoord τ Φ z₀ ∘ c.symm) w + (zLift x.1 - z₀) :=
          (c.tendsto_symm hx_c).eventually
            (torusLiftCoord_eventuallyEq_add_const τ Φ hz₀ (hzLift x.1))
        rw [hev_w.deriv_eq, deriv_add_const]
      have han_tr := TauCeti.analyticAt_symm_trans hc_max he hx_c hx_e
      have htr_ne := TauCeti.deriv_symm_trans_ne_zero hc_max he hx_c hx_e
      have htr_val : (e ∘ c.symm) (c x.1) = e x.1 := by simp [c, c.left_inv hx_c]
      have hd_Z : deriv (torusLiftCoord τ Φ z₀ ∘ c.symm) (c x.1) =
          deriv (torusLiftCoord τ Φ z₀ ∘ e.symm) (e x.1) * deriv (e ∘ c.symm) (c x.1) := by
        have hev_Z : torusLiftCoord τ Φ z₀ ∘ c.symm =ᶠ[𝓝 (c x.1)]
            (torusLiftCoord τ Φ z₀ ∘ e.symm) ∘ (e ∘ c.symm) := by
          filter_upwards [(c.tendsto_symm hx_c).eventually (e.open_source.mem_nhds hx_e)]
            with w hw_e
          simp only [Function.comp_apply, e.left_inv hw_e]
        have han_Z := (analyticAt_torusLiftCoord_comp_symm τ Φ he hx_e hz₀).1
        have hcomp := (((htr_val.symm ▸ han_Z.differentiableAt.hasDerivAt).comp (c x.1)
          han_tr.differentiableAt.hasDerivAt).congr_of_eventuallyEq hev_Z).deriv
        rwa [htr_val] at hcomp
      have hev_tr : ∀ {e₁ e₂ : OpenPartialHomeomorph M ℂ}, x.1 ∈ e₁.source → x.1 ∈ e₂.source →
          devChart e₁ u =ᶠ[𝓝 (e₁ x.1)] devChart e₂ u ∘ (e₂ ∘ e₁.symm) :=
        fun {e₁ e₂} hx₁ hx₂ ↦ by
          filter_upwards [(e₁.tendsto_symm hx₁).eventually (e₂.open_source.mem_nhds hx₂)] with w hw₂
          dsimp only [Function.comp_apply, devChart]
          rw [pullbackChart_apply_of_not_mem (hnot_cone _),
            pullbackChart_apply_of_not_mem (hnot_cone _)]
          exact congrArg (fun y : S.SmoothLocus ↦ S.developingMap x₀
            ((UniversalCover.isCoveringMap x₀).isLocalHomeomorph.localInverseAt u y))
            (Subtype.ext (e₂.left_inv hw₂).symm)
      have hd_dev : deriv (devChart c u) (c x.1) =
          deriv (devChart e u) (e x.1) * deriv (e ∘ c.symm) (c x.1) := by
        obtain ⟨_, _, hc_amb_deriv⟩ := S.hasDerivAt_pullbackFlatChart_ambient x
        have hdiff_c : DifferentiableAt ℂ (devChart c u) (c x.1) :=
          (((EuclideanMotion2D.hasDerivAt_smul _ _).comp (c x.1) hc_amb_deriv).congr_of_eventuallyEq
            (hdev_ev c x hx_c u hu)).differentiableAt
        have htr_inv_val : (c ∘ e.symm) (e x.1) = c x.1 := by simp [c, e.left_inv hx_e]
        have hdiff_e : DifferentiableAt ℂ (devChart e u) (e x.1) := by
          have han_tr_inv := TauCeti.analyticAt_symm_trans he hc_max hx_e hx_c
          exact (((htr_inv_val.symm ▸ hdiff_c.hasDerivAt).comp (e x.1)
            han_tr_inv.differentiableAt.hasDerivAt).congr_of_eventuallyEq
              (hev_tr hx_e hx_c)).differentiableAt
        have hcomp := (((htr_val.symm ▸ hdiff_e.hasDerivAt).comp (c x.1)
          han_tr.differentiableAt.hasDerivAt).congr_of_eventuallyEq (hev_tr hx_c hx_e)).deriv
        rwa [htr_val] at hcomp
      dsimp only [F]
      rw [div_pow, div_pow, show (⟨x.1, hnot_cone x.1⟩ : S.SmoothLocus) = x from rfl,
        hdev_pow c x hx_c (huLift x) hu, hd_Z_eq, hd_Z, hd_dev, mul_pow, mul_pow,
        mul_div_mul_right _ _ (pow_ne_zero n htr_ne)]
  have hF_coneChart : ∀ (x : S.SmoothLocus) {r : ℝ} {e : OpenPartialHomeomorph M ℂ},
      0 < r → e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 M → x.1 ∈ e.source → e x.1 = 0 →
      e.target = Metric.ball (0 : ℂ) r →
      ∀ {c_loc : ℂ}, (∀ᶠ w in 𝓝 (0 : ℂ), HasDerivAt (S.pullbackFlatChart e x) c_loc w) →
        (F ∘ e.symm) =ᶠ[𝓝 (0 : ℂ)] fun w ↦
          (((pathTransport EuclideanMotion2D ℂ (uLift x).path).rot : ℂ) *
            (c_loc / deriv (torusLiftCoord τ Φ (zLift x.1) ∘ e.symm) w)) ^ n :=
    fun x {r e} hr_pos he_max hx_src hex he_tgt {c_loc} hc_ev ↦ by
      let z_x := zLift x.1
      let h₀ := isLocalDiffeomorph_markedComplexTorusMk' τ z_x
      have hx₀_src : Φ x.1 ∈ h₀.localInverse.source := hzLift x.1 ▸ h₀.localInverse_mem_source
      let u_x := uLift x
      let hp_cov := (UniversalCover.isCoveringMap x₀).isLocalHomeomorph
      let L_x := hp_cov.localInverseAt u_x
      have hxx_Lx : x ∈ L_x.source := huLift x ▸ hp_cov.apply_self_mem_localInverseAt_source
      obtain ⟨W_M, hWM_open, hWM_eq⟩ := isOpen_induced_iff.mp L_x.open_source
      have hx_WM : x.1 ∈ W_M := (hWM_eq ▸ hxx_Lx : x ∈ Subtype.val ⁻¹' W_M)
      obtain ⟨U_ev, hU_ev_eq, hU_ev_open, h0_U⟩ := eventually_nhds_iff.mp
        (hex ▸ hdev_ev e x hx_src u_x (huLift x))
      obtain ⟨V_c, hVc_prop, hVc_open, h0_Vc⟩ := eventually_nhds_iff.mp hc_ev
      have hts_e : Tendsto e.symm (𝓝 (0 : ℂ)) (𝓝 x.1) := hex ▸ e.tendsto_symm hx_src
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos),
        hU_ev_open.mem_nhds h0_U, hVc_open.mem_nhds h0_Vc,
        hts_e.eventually (hWM_open.mem_nhds hx_WM),
        (Φ.continuous.continuousAt.tendsto.comp hts_e).eventually
          (h₀.localInverse_open_source.mem_nhds hx₀_src)] with w hw_ball hw_U hw_Vc hw_WM hw_Φ
      have hw_tgt : w ∈ e.target := he_tgt ▸ hw_ball
      have hw_src : e.symm w ∈ e.source := e.map_target hw_tgt
      have hexw : e (e.symm w) = w := e.right_inv hw_tgt
      let x_w : S.SmoothLocus := ⟨e.symm w, hnot_cone (e.symm w)⟩
      have hxw_Lx : x_w ∈ L_x.source := hWM_eq.symm ▸ hw_WM
      let u_w : UniversalCover x₀ := L_x x_w
      have hFw := hF_chart he_max x_w hw_src (h₀.localInverse_right_inv hw_Φ)
        (hp_cov.apply_localInverseAt_of_mem hxw_Lx)
      rw [hexw] at hFw
      have hev_zw_zx : torusLiftCoord τ Φ (h₀.localInverse (Φ (e.symm w))) ∘ e.symm =ᶠ[𝓝 w]
          torusLiftCoord τ Φ z_x ∘ e.symm :=
        (hexw ▸ e.tendsto_symm hw_src).eventually
          (torusLiftCoord_eventuallyEq_of_mem_source τ Φ hw_Φ)
      have hev_uw_ux : devChart e u_w =ᶠ[𝓝 w] devChart e u_x := by
        have heq_L : L_x =ᶠ[𝓝 x_w] hp_cov.localInverseAt u_w := by
          have hcomp : hp_cov.localInverseAt u_w ∘ UniversalCover.proj =ᶠ[𝓝 u_w] id :=
            hp_cov.localInverseAt_comp_eventuallyEq continuousAt_id
              hp_cov.self_mem_localInverseAt_target (Eventually.of_forall fun _ ↦ rfl)
          filter_upwards [L_x.open_source.mem_nhds hxw_Lx,
            (L_x.continuousOn.continuousAt (L_x.open_source.mem_nhds hxw_Lx)).eventually hcomp]
            with y hy hy_eq
          have hy_eq' : hp_cov.localInverseAt u_w (L_x y).proj = L_x y := hy_eq
          rwa [hp_cov.apply_localInverseAt_of_mem hy, eq_comm] at hy_eq'
        obtain ⟨O_S, hOS_eq, hOS_open, hxw_OS⟩ := eventually_nhds_iff.mp heq_L
        obtain ⟨O_M, hOM_open, hOM_eq⟩ := isOpen_induced_iff.mp hOS_open
        have hxw_OM : x_w.1 ∈ O_M := (hOM_eq ▸ hxw_OS : x_w ∈ Subtype.val ⁻¹' O_M)
        filter_upwards [Metric.isOpen_ball.mem_nhds hw_ball,
          (hexw ▸ e.tendsto_symm hw_src).eventually (hOM_open.mem_nhds hxw_OM)] with z _ hzOM
        dsimp only [devChart]
        rw [pullbackChart_apply_of_not_mem (hnot_cone _),
          pullbackChart_apply_of_not_mem (hnot_cone _), ← hOS_eq _ (hOM_eq.symm ▸ hzOM)]
      have hderiv_ux : HasDerivAt (devChart e u_x)
          (((pathTransport EuclideanMotion2D ℂ u_x.path).rot : ℂ) * c_loc) w :=
        ((EuclideanMotion2D.hasDerivAt_smul _ _).comp w (hVc_prop w hw_Vc)).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hU_ev_open.mem_nhds hw_U) hU_ev_eq)
      dsimp only [Function.comp_apply]
      rw [hFw, hev_zw_zx.deriv_eq, hev_uw_ux.deriv_eq, hderiv_ux.deriv, mul_div_assoc]
  have hF_loc : ∀ p : M, AnalyticAt ℂ (F ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) := fun p ↦ by
    obtain ⟨r, e, hr_pos, he_max, hp_src, hep, he_tgt, _, h_deriv⟩ := S.hasConeChart p
    let x_p : S.SmoothLocus := ⟨p, hnot_cone p⟩
    obtain ⟨c_loc, _, hc_ev⟩ := (h_deriv x_p hp_src).2 rfl
    have hc_ev' : ∀ᶠ w in 𝓝 (0 : ℂ), HasDerivAt (S.pullbackFlatChart e x_p) c_loc w :=
      hc_ev.mono fun w hw ↦ by rwa [S.pullbackFlatChart_eq]
    obtain ⟨han_Zp, hd_Zp_ne⟩ := analyticAt_torusLiftCoord_comp_symm τ Φ he_max hp_src (hzLift p)
    rw [hep] at han_Zp hd_Zp_ne
    have han_Fe : AnalyticAt ℂ (F ∘ e.symm) 0 :=
      ((analyticAt_const.mul (analyticAt_const.div han_Zp.deriv hd_Zp_ne)).pow n).congr
        (hF_coneChart x_p hr_pos he_max hp_src hep he_tgt hc_ev').symm
    have hp_c : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
    have han_tr := TauCeti.analyticAt_symm_trans
      (IsManifold.chart_mem_maximalAtlas p) he_max hp_c hp_src
    have htr_val : (e ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) = 0 := by
      simp [hep, (chartAt ℂ p).left_inv hp_c]
    have hev_Fc : (F ∘ (chartAt ℂ p).symm) =ᶠ[𝓝 (chartAt ℂ p p)]
        (F ∘ e.symm) ∘ (e ∘ (chartAt ℂ p).symm) := by
      filter_upwards [((chartAt ℂ p).tendsto_symm hp_c).eventually
        (e.open_source.mem_nhds hp_src)] with w hw_e
      simp only [Function.comp_apply, e.left_inv hw_e]
    exact ((htr_val ▸ han_Fe).comp han_tr).congr hev_Fc.symm
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun p ↦ by
    have hp_c : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
    have hev : F =ᶠ[𝓝 p] (F ∘ (chartAt ℂ p).symm) ∘ chartAt ℂ p := by
      filter_upwards [(chartAt ℂ p).open_source.mem_nhds hp_c] with y hy
      simp only [Function.comp_apply, (chartAt ℂ p).left_inv hy]
    exact (((hF_loc p).continuousAt).comp ((chartAt ℂ p).continuousAt hp_c)).congr hev.symm
  let ψ : ℂ → M := fun z ↦ Φ.symm (Complex.markedComplexTorusMk τ z)
  have hω_ne : (ω : ℕ∞ω) ≠ 0 := by simp
  have hψ_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψ := fun z ↦
    (Φ.symm.contMDiff.contMDiffAt.mdifferentiableAt hω_ne).comp z
      (((Complex.contMDiff_markedComplexTorusMk τ ω).contMDiffAt).mdifferentiableAt hω_ne)
  have hFψ_diff : Differentiable ℂ (F ∘ ψ) := fun z ↦ by
    let p := ψ z
    have hp_c : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
    let f_c : ℂ → ℂ := F ∘ (chartAt ℂ p).symm
    let g_c : ℂ → ℂ := fun w ↦ chartAt ℂ p (ψ w)
    have hf_c : AnalyticAt ℂ f_c (g_c z) := hF_loc p
    have hg_c : AnalyticAt ℂ g_c z :=
      TauCeti.analyticAt_chart_comp_comp_symm (IsManifold.chart_mem_maximalAtlas z)
        (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source ℂ z) hp_c
        (Eventually.of_forall hψ_mdiff)
    have hev : F ∘ ψ =ᶠ[𝓝 z] f_c ∘ g_c := by
      filter_upwards [(hψ_mdiff z).continuousAt.eventually
        ((chartAt ℂ p).open_source.mem_nhds hp_c)] with w hw
      simp only [Function.comp_apply, f_c, g_c, (chartAt ℂ p).left_inv hw]
    exact ((hf_c.comp hg_c).congr hev.symm).differentiableAt
  have hFψ_bdd : Bornology.IsBounded (Set.range (F ∘ ψ)) :=
    (isCompact_range hF_cont).isBounded.subset (Set.range_comp_subset_range ψ F)
  have hF_const : ∀ p : M, F p = F x₀.1 := fun p ↦ by
    obtain ⟨z, hz⟩ := (Complex.isOpenQuotientMap_markedComplexTorusMk τ).surjective (Φ p)
    obtain ⟨z₀, hz₀⟩ := (Complex.isOpenQuotientMap_markedComplexTorusMk τ).surjective (Φ x₀.1)
    have hψz : ψ z = p := by dsimp only [ψ]; rw [hz, Φ.symm_apply_apply]
    have hψz₀ : ψ z₀ = x₀.1 := by dsimp only [ψ]; rw [hz₀, Φ.symm_apply_apply]
    simpa only [Function.comp_apply, hψz, hψz₀] using
      hFψ_diff.apply_eq_apply_of_bounded hFψ_bdd z z₀
  rw [Subgroup.eq_bot_iff_forall]
  intro u_rot hmem
  obtain ⟨g, rfl⟩ := (S.mem_rotHolonomyGroup_iff x₀).mp hmem
  rw [S.rotHolonomyHom_apply, S.affineHolonomyHom_apply, holonomyHom_apply]
  induction g⁻¹.toPath using Path.Homotopic.Quotient.ind with
  | mk γ =>
    let D_flat : S.SmoothLocus → S.SmoothLocus → ℂ := fun b y ↦
      deriv (S.pullbackFlatChart (chartAt ℂ y.1) b) (chartAt ℂ y.1 y.1) /
        deriv (torusLiftCoord τ Φ (zLift y.1) ∘ (chartAt ℂ y.1).symm) (chartAt ℂ y.1 y.1)
    have hD_loc_const : ∀ x : S.SmoothLocus, ∃ U : Set S.SmoothLocus,
        IsOpen U ∧ x ∈ U ∧ U ⊆ (chartAt ℂ x).source ∧
        ∀ y ∈ U, DifferentiableAt ℂ (S.pullbackFlatChart (chartAt ℂ y.1) x) (chartAt ℂ y.1 y.1) ∧
          D_flat x y = D_flat x x ∧ D_flat x x ≠ 0 := fun x ↦ by
      obtain ⟨r, e, hr_pos, he_max, hx_src, hex, he_tgt, _, h_deriv⟩ := S.hasConeChart x.1
      obtain ⟨c_loc, hc_ne, hc_ev⟩ := (h_deriv x hx_src).2 rfl
      have hc_ev' : ∀ᶠ w in 𝓝 (0 : ℂ), HasDerivAt (S.pullbackFlatChart e x) c_loc w :=
        hc_ev.mono fun w hw ↦ by rwa [S.pullbackFlatChart_eq]
      let z_x := zLift x.1
      obtain ⟨han_Zx, hd_Zx_ne⟩ :=
        analyticAt_torusLiftCoord_comp_symm τ Φ he_max hx_src (hzLift x.1)
      rw [hex] at han_Zx hd_Zx_ne
      let h₀ := isLocalDiffeomorph_markedComplexTorusMk' τ z_x
      have hx₀_src : Φ x.1 ∈ h₀.localInverse.source := hzLift x.1 ▸ h₀.localInverse_mem_source
      set rot_x : ℂ := ((pathTransport EuclideanMotion2D ℂ (uLift x).path).rot : ℂ)
      let q : ℂ → ℂ := fun w ↦ c_loc / deriv (torusLiftCoord τ Φ z_x ∘ e.symm) w
      have hq_pow_ev : ∀ᶠ w in 𝓝 (0 : ℂ), (rot_x * q w) ^ n = F x₀.1 :=
        (hF_coneChart x hr_pos he_max hx_src hex he_tgt hc_ev').mono fun w hw ↦
          hw.symm.trans (hF_const (e.symm w))
      have hq_ev_const : ∀ᶠ w in 𝓝 (0 : ℂ), q w = q 0 :=
        analyticAt_const_of_pow_eventuallyEq hn (analyticAt_const.div han_Zx.deriv hd_Zx_ne)
          (div_ne_zero hc_ne hd_Zx_ne) (hq_pow_ev.mono fun w hw ↦ mul_left_cancel₀
            (pow_ne_zero n (Circle.coe_ne_zero _)) (by
              rw [← mul_pow, ← mul_pow, hw, hq_pow_ev.self_of_nhds]))
      obtain ⟨V_c, hVc_prop, hVc_open, h0_Vc⟩ := eventually_nhds_iff.mp hc_ev'
      obtain ⟨W_q, hWq_eq, hWq_open, h0_Wq⟩ := eventually_nhds_iff.mp hq_ev_const
      let W_amb : Set M :=
        e.source ∩ e ⁻¹' (Metric.ball (0 : ℂ) r ∩ V_c ∩ W_q) ∩ Φ ⁻¹' h₀.localInverse.source
      have hW_amb_open : IsOpen W_amb :=
        (e.continuousOn.isOpen_inter_preimage e.open_source
          ((Metric.isOpen_ball.inter hVc_open).inter hWq_open)).inter
          (h₀.localInverse_open_source.preimage Φ.continuous)
      let U : Set S.SmoothLocus := (chartAt ℂ x).source ∩ Subtype.val ⁻¹' W_amb
      have hx_U : x ∈ U := ⟨mem_chart_source ℂ x,
        ⟨hx_src, by simp [hex, hr_pos, h0_Vc, h0_Wq]⟩, hx₀_src⟩
      have hD_eq_q : ∀ y ∈ U,
          DifferentiableAt ℂ (S.pullbackFlatChart (chartAt ℂ y.1) x) (chartAt ℂ y.1 y.1) ∧
          D_flat x y = q 0 := fun y hy ↦ by
        obtain ⟨_, ⟨hy_src, ⟨⟨_, hy_Vc⟩, hy_Wq⟩⟩, hy_Φ⟩ := hy
        let w := e y.1
        let c_y := chartAt ℂ y.1
        have hy_cy : y.1 ∈ c_y.source := mem_chart_source ℂ y.1
        have han_tr := TauCeti.analyticAt_symm_trans (IsManifold.chart_mem_maximalAtlas y.1)
          he_max hy_cy hy_src
        have htr_ne := TauCeti.deriv_symm_trans_ne_zero (IsManifold.chart_mem_maximalAtlas y.1)
          he_max hy_cy hy_src
        have htr_val : (e ∘ c_y.symm) (c_y y.1) = w := by simp [c_y, w, c_y.left_inv hy_cy]
        have hev_flat : S.pullbackFlatChart c_y x =ᶠ[𝓝 (c_y y.1)]
            S.pullbackFlatChart e x ∘ (e ∘ c_y.symm) := by
          filter_upwards [(c_y.tendsto_symm hy_cy).eventually (e.open_source.mem_nhds hy_src)]
            with z hz_e
          dsimp only [Function.comp_apply]
          rw [S.pullbackFlatChart_apply_of_not_mem c_y x (hnot_cone _),
            S.pullbackFlatChart_apply_of_not_mem e x (hnot_cone _)]
          exact congrArg (chartAt ℂ x) (Subtype.ext (e.left_inv hz_e).symm)
        have hderiv_flat_cy : HasDerivAt (S.pullbackFlatChart c_y x)
            (c_loc * deriv (e ∘ c_y.symm) (c_y y.1)) (c_y y.1) :=
          (((htr_val.symm ▸ hVc_prop w hy_Vc).comp (c_y y.1)
            han_tr.differentiableAt.hasDerivAt).congr_of_eventuallyEq hev_flat)
        let z_w := h₀.localInverse (Φ y.1)
        have hzw_mk := h₀.localInverse_right_inv hy_Φ
        have hev_zw_zx := torusLiftCoord_eventuallyEq_of_mem_source τ Φ hy_Φ
        have hev_Z_cy : torusLiftCoord τ Φ (zLift y.1) ∘ c_y.symm =ᶠ[𝓝 (c_y y.1)]
            fun z ↦ ((torusLiftCoord τ Φ z_x ∘ e.symm) ∘ (e ∘ c_y.symm)) z +
              (zLift y.1 - z_w) := by
          filter_upwards [(c_y.tendsto_symm hy_cy).eventually
              (torusLiftCoord_eventuallyEq_add_const τ Φ hzw_mk (hzLift y.1)),
            (c_y.tendsto_symm hy_cy).eventually hev_zw_zx,
            (c_y.tendsto_symm hy_cy).eventually (e.open_source.mem_nhds hy_src)]
            with z hz1 hz2 hz_e
          dsimp only [Function.comp_apply] at hz1 hz2 ⊢
          rw [hz1, hz2, e.left_inv hz_e]
        have han_Zx_w : AnalyticAt ℂ (torusLiftCoord τ Φ z_x ∘ e.symm) w :=
          (analyticAt_torusLiftCoord_comp_symm τ Φ he_max hy_src hzw_mk).1.congr
            (hev_zw_zx.comp_tendsto (e.tendsto_symm hy_src))
        have hd_Z_cy : deriv (torusLiftCoord τ Φ (zLift y.1) ∘ c_y.symm) (c_y y.1) =
            deriv (torusLiftCoord τ Φ z_x ∘ e.symm) w * deriv (e ∘ c_y.symm) (c_y y.1) := by
          have hcomp := ((((htr_val.symm ▸ han_Zx_w.differentiableAt.hasDerivAt).comp
            (c_y y.1) han_tr.differentiableAt.hasDerivAt).add_const
              (zLift y.1 - z_w)).congr_of_eventuallyEq hev_Z_cy).deriv
          rwa [htr_val] at hcomp
        refine ⟨hderiv_flat_cy.differentiableAt, ?_⟩
        dsimp only [D_flat]
        rw [hderiv_flat_cy.deriv, hd_Z_cy, mul_div_mul_right _ _ htr_ne]
        exact hWq_eq w hy_Wq
      refine ⟨U, (chartAt ℂ x).open_source.inter (hW_amb_open.preimage continuous_subtype_val),
        hx_U, fun _ hy ↦ hy.1, fun y hy ↦ ?_⟩
      rw [(hD_eq_q y hy).2, (hD_eq_q x hx_U).2]
      exact ⟨(hD_eq_q y hy).1, rfl, div_ne_zero hc_ne hd_Zx_ne⟩
    choose U_loc hU_loc_open hx_U_loc hU_loc_sub hU_loc_prop using hD_loc_const
    have hcov_nhds : ∀ s : unitInterval, ∃ i : unitInterval, γ ⁻¹' U_loc (γ i) ∈ 𝓝 s := fun s ↦
      ⟨s, (hU_loc_open (γ s)).preimage γ.continuous |>.mem_nhds (hx_U_loc (γ s))⟩
    obtain ⟨m, tSeq, ht0, htm, hmono, hcov⟩ := γ.exists_monotone_range_subpath_subset hcov_nhds
    choose idx hidx using hcov
    let part : unitInterval.Partition m := ⟨tSeq, hmono, ht0, htm⟩
    let b : Fin m → S.SmoothLocus := fun i ↦ γ (idx i)
    have hsub_mem : ∀ (i : Fin m) (s : unitInterval),
        s ∈ Icc (part.t i.castSucc) (part.t i.succ) → γ s ∈ U_loc (b i) := fun i s hs ↦ by
      have hi := hidx i
      rw [Path.range_subpath_of_le _ _ _ (hmono i.castSucc_le_succ)] at hi
      exact hi ⟨s, hs, rfl⟩
    have hb : ∀ i : Fin m,
        MapsTo γ (Icc (part.t i.castSucc) (part.t i.succ)) (chartAt ℂ (b i)).source :=
      fun i s hs ↦ hU_loc_sub (b i) (hsub_mem i s hs)
    rw [pathTransport_eq_subdivisionTransport EuclideanMotion2D ℂ γ part b hb,
      subdivisionTransport_def]
    apply Circle.coe_injective
    rw [Circle.coe_one]
    have hprod_coe : ∀ {k : ℕ} (f : Fin k → EuclideanMotion2D),
        (((List.ofFn f).prod).rot : ℂ) = (List.ofFn fun j ↦ ((f j).rot : ℂ)).prod := by
      intro k f; induction k with
      | zero => simp
      | succ k ih =>
        rw [List.ofFn_succ, List.prod_cons, EuclideanMotion2D.mul_rot, Circle.coe_mul,
          ih (fun j ↦ f j.succ), List.ofFn_succ, List.prod_cons]
    rw [hprod_coe]
    let D : Fin (m + 2) → unitInterval → ℂ := fun j t ↦ D_flat (subdivCenter x₀ x₀ b j) (γ t)
    have hD_x0 := hU_loc_prop x₀ x₀ (hx_U_loc x₀)
    have hD_right : ∀ k : Fin (m + 1),
        DifferentiableAt ℂ (S.pullbackFlatChart (chartAt ℂ (γ (part.t k)).1)
          (subdivCenter x₀ x₀ b k.succ)) (chartAt ℂ (γ (part.t k)).1 (γ (part.t k)).1) ∧
          D k.succ (part.t k) ≠ 0 := fun k ↦ by
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · dsimp only [D]; rw [Fin.succ_last, subdivCenter_last, part.t_last, γ.target]
        exact ⟨hD_x0.1, hD_x0.2.2⟩
      · dsimp only [D]; rw [subdivCenter_succ_castSucc]
        have hp_i := hU_loc_prop (b i) _ (hsub_mem i (part.t i.castSucc)
          ⟨le_rfl, part.t_castSucc_le_succ i⟩)
        exact ⟨hp_i.1, hp_i.2.1.symm ▸ hp_i.2.2⟩
    have hlist_eq :
        (List.ofFn fun k : Fin (m + 1) ↦
          ((chartTransitionAt EuclideanMotion2D ℂ (subdivCenter x₀ x₀ b k.succ)
            (subdivCenter x₀ x₀ b k.castSucc)
            (mem_subdivCenter_right (X := ℂ) γ part b hb k)
            (mem_subdivCenter_left (X := ℂ) γ part b hb k)).rot : ℂ)) =
        (List.ofFn fun k : Fin (m + 1) ↦ D k.castSucc (part.t k) / D k.succ (part.t k)) := by
      congr 1; funext k
      set y := γ (part.t k)
      set c_y := chartAt ℂ y.1
      have hy_symm : (⟨c_y.symm (c_y y.1), hnot_cone _⟩ : S.SmoothLocus) = y :=
        Subtype.ext (c_y.left_inv (mem_chart_source ℂ y.1))
      have hy_r : y ∈ (chartAt ℂ (subdivCenter x₀ x₀ b k.succ)).source :=
        mem_subdivCenter_right (X := ℂ) γ part b hb k
      have hy_l : y ∈ (chartAt ℂ (subdivCenter x₀ x₀ b k.castSucc)).source :=
        mem_subdivCenter_left (X := ℂ) γ part b hb k
      have hd_tr := S.deriv_pullbackFlatChart_eq_rot_mul c_y (mem_chart_target ℂ y.1) (hnot_cone _)
        (hy_symm.symm ▸ hy_r) (hy_symm.symm ▸ hy_l) (hD_right k).1
      have hrot_eq :
          (chartTransitionAt EuclideanMotion2D ℂ (subdivCenter x₀ x₀ b k.succ)
            (subdivCenter x₀ x₀ b k.castSucc) (hy_symm.symm ▸ hy_r) (hy_symm.symm ▸ hy_l)).rot =
          (chartTransitionAt EuclideanMotion2D ℂ (subdivCenter x₀ x₀ b k.succ)
            (subdivCenter x₀ x₀ b k.castSucc) hy_r hy_l).rot := by
        congr 1
        refine (chartTransitionAt_eq_iff (G := EuclideanMotion2D) (X := ℂ)
          (hy_symm.symm ▸ hy_r) (hy_symm.symm ▸ hy_l)).mpr ?_
        rw [hy_symm]
        exact chartTransitionAt_spec (G := EuclideanMotion2D) (X := ℂ) hy_r hy_l
      rw [hrot_eq] at hd_tr
      refine eq_div_of_mul_eq (hD_right k).2 ?_
      dsimp only [D, D_flat]
      change _ * (_ / deriv (torusLiftCoord τ Φ (zLift y.1) ∘ c_y.symm) (c_y y.1)) =
        deriv (S.pullbackFlatChart c_y (subdivCenter x₀ x₀ b k.castSucc)) (c_y y.1) /
          deriv (torusLiftCoord τ Φ (zLift y.1) ∘ c_y.symm) (c_y y.1)
      rw [← mul_div_assoc, hd_tr]
    rw [hlist_eq]
    have htelescope : ∀ (r : ℕ) (hr : r ≤ m),
        (List.ofFn fun j : Fin (r + 1) ↦
          let kj : Fin (m + 1) := ⟨j.1, by omega⟩
          D kj.castSucc (part.t kj) / D kj.succ (part.t kj)).prod =
        D 0 (part.t 0) / D (⟨r, Nat.lt_succ_of_le hr⟩ : Fin (m + 1)).succ
          (part.t ⟨r, Nat.lt_succ_of_le hr⟩) := by
      intro r hr; induction r with
      | zero => simp [List.ofFn_succ]
      | succ r ih =>
        let kr : Fin (m + 1) := ⟨r, by omega⟩
        let kr1 : Fin (m + 1) := ⟨r + 1, Nat.lt_succ_of_le hr⟩
        let ir : Fin m := ⟨r, hr⟩
        rw [List.ofFn_succ', List.prod_concat]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (Nat.le_of_succ_le hr)]
        have hedge : D ir.castSucc.succ (part.t ir.succ) =
            D ir.castSucc.succ (part.t ir.castSucc) := by
          dsimp only [D]; rw [subdivCenter_succ_castSucc]
          exact (hU_loc_prop (b ir) _ (hsub_mem ir (part.t ir.succ)
            ⟨part.t_castSucc_le_succ ir, le_rfl⟩)).2.1.trans
            (hU_loc_prop (b ir) _ (hsub_mem ir (part.t ir.castSucc)
              ⟨le_rfl, part.t_castSucc_le_succ ir⟩)).2.1.symm
        change D 0 (part.t 0) / D kr.succ (part.t kr) *
          (D kr1.castSucc (part.t kr1) / D kr1.succ (part.t kr1)) =
          D 0 (part.t 0) / D kr1.succ (part.t kr1)
        rw [show kr1.castSucc = ir.castSucc.succ from rfl, show kr1 = ir.succ from rfl, hedge,
          show ir.castSucc.succ = kr.succ from rfl, show ir.castSucc = kr from rfl,
          div_mul_div_cancel₀ (hD_right kr).2]
    have hlast_eq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
    rw [show (List.ofFn fun k : Fin (m + 1) ↦ D k.castSucc (part.t k) / D k.succ (part.t k)).prod =
        D 0 (part.t 0) / D (Fin.last m).succ (part.t (Fin.last m)) by
      simpa only [hlast_eq] using htelescope m le_rfl]
    dsimp only [D]
    rw [subdivCenter_zero, Fin.succ_last, subdivCenter_last, part.t_zero, part.t_last,
      γ.source, γ.target, div_self hD_x0.2.2]

/-- **Trivial rotational holonomy of cone-free tori**: on a compact connected Hausdorff
second-countable Riemann surface `M` homeomorphic to `Circle × Circle`, if a Euclidean cone surface
`S : EuclideanConeSurface M` has empty cone set (`S.coneSet = ∅`) and finite cyclic rotational
holonomy (`∃ n : ℕ, 0 < n ∧ S.rotHolonomyGroup x₀ ≤ cyclicCircleSubgroup n`), then its rotational
holonomy group is trivial (`S.rotHolonomyGroup x₀ = ⊥`). -/
theorem rotHolonomyGroup_eq_bot_of_coneSet_empty
    [IsManifold 𝓘(ℂ) 1 M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    [SecondCountableTopology M] (htorus : Nonempty (M ≃ₜ Circle × Circle))
    (S : EuclideanConeSurface M) (hcone : S.coneSet = ∅) (x₀ : S.SmoothLocus)
    (hfin : ∃ n : ℕ, 0 < n ∧ S.rotHolonomyGroup x₀ ≤ cyclicCircleSubgroup n) :
    S.rotHolonomyGroup x₀ = ⊥ := by
  obtain ⟨n, hn, hH⟩ := hfin
  exact rotHolonomyGroup_eq_bot_of_coneSet_empty_le_cyclic htorus S hcone x₀ hn hH

end FlatTorusHolonomy

end EuclideanConeSurface

/-! ### Part 2: Combinatorial Homomorphisms and Coverings of Finite Ribbon Graphs -/

end TauCeti
namespace PaperLib.RibbonGraph
open TauCeti

universe u v w

/-- A combinatorial homomorphism between finite ribbon graphs `M` and `N`, consisting of a map on
darts that intertwines both the vertex rotation `rot` and the edge-reversal involution `edgeRev`. -/
@[ext]
structure Hom (M : RibbonGraph.{u}) (N : RibbonGraph.{v}) where
  /-- The underlying map on darts. -/
  toFun : M.D → N.D
  /-- Vertex rotations are intertwined. -/
  map_rot : ∀ d : M.D, toFun (M.rot d) = N.rot (toFun d)
  /-- Edge-reversal involutions are intertwined. -/
  map_edgeRev : ∀ d : M.D, toFun (M.edgeRev d) = N.edgeRev (toFun d)

namespace Hom

/-- `FunLike` instance coercing `RibbonGraph.Hom M N` to `M.D → N.D`. -/
instance instFunLike {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} :
    FunLike (Hom M N) M.D N.D where
  coe := Hom.toFun
  coe_injective _ _ h := Hom.ext h

@[simp, grind =]
theorem toFun_eq_coe {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} (φ : Hom M N) :
    φ.toFun = (φ : M.D → N.D) := (rfl)

@[simp, grind =]
theorem coe_mk {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} (f : M.D → N.D)
    (hrot : ∀ d, f (M.rot d) = N.rot (f d))
    (hrev : ∀ d, f (M.edgeRev d) = N.edgeRev (f d)) :
    ((⟨f, hrot, hrev⟩ : Hom M N) : M.D → N.D) = f := (rfl)

@[simp, grind =]
theorem map_rot_apply {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} (φ : Hom M N) (d : M.D) :
    φ (M.rot d) = N.rot (φ d) :=
  φ.map_rot d

@[simp, grind =]
theorem map_edgeRev_apply {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} (φ : Hom M N) (d : M.D) :
    φ (M.edgeRev d) = N.edgeRev (φ d) :=
  φ.map_edgeRev d

/-- A ribbon-graph homomorphism intertwines the inverse vertex rotations `rot⁻¹`. -/
@[grind =]
theorem map_rot_inv {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} (φ : Hom M N) (d : M.D) :
    φ (M.rot⁻¹ d) = N.rot⁻¹ (φ d) := by
  apply N.rot.injective
  rw [← φ.map_rot_apply]
  simp

/-- A ribbon-graph homomorphism intertwines the face permutations `facePerm`. -/
@[simp, grind =]
theorem map_facePerm {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} (φ : Hom M N) (d : M.D) :
    φ (M.facePerm d) = N.facePerm (φ d) := by
  rw [M.facePerm_eq_rot_inv_mul_edgeRev, N.facePerm_eq_rot_inv_mul_edgeRev,
    Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, φ.map_rot_inv, φ.map_edgeRev_apply]

/-- A ribbon-graph homomorphism intertwines the inverse face permutations `facePerm⁻¹`. -/
@[grind =]
theorem map_facePerm_inv {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} (φ : Hom M N) (d : M.D) :
    φ (M.facePerm⁻¹ d) = N.facePerm⁻¹ (φ d) := by
  apply N.facePerm.injective
  rw [← φ.map_facePerm]
  simp

/-- The identity homomorphism of a ribbon graph. -/
def id (M : RibbonGraph.{u}) : Hom M M where
  toFun := _root_.id
  map_rot _ := rfl
  map_edgeRev _ := rfl

/-- Definitional unfolding of `RibbonGraph.Hom.id`. -/
theorem id_def (M : RibbonGraph.{u}) : (id M : M.D → M.D) = _root_.id := (rfl)

@[simp, grind =]
theorem id_apply (M : RibbonGraph.{u}) (d : M.D) : id M d = d := (rfl)

/-- Composition of ribbon-graph homomorphisms. -/
def comp {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} {P : RibbonGraph.{w}}
    (ψ : Hom N P) (φ : Hom M N) : Hom M P where
  toFun := ψ ∘ φ
  map_rot d := by simp only [Function.comp_apply, φ.map_rot_apply, ψ.map_rot_apply]
  map_edgeRev d := by simp only [Function.comp_apply, φ.map_edgeRev_apply, ψ.map_edgeRev_apply]

/-- Definitional unfolding of `RibbonGraph.Hom.comp`. -/
theorem comp_def {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} {P : RibbonGraph.{w}}
    (ψ : Hom N P) (φ : Hom M N) : (ψ.comp φ : M.D → P.D) = ψ ∘ φ := (rfl)

@[simp, grind =]
theorem comp_apply {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} {P : RibbonGraph.{w}}
    (ψ : Hom N P) (φ : Hom M N) (d : M.D) : ψ.comp φ d = ψ (φ d) := (rfl)

@[simp]
theorem id_comp {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} (φ : Hom M N) :
    (id N).comp φ = φ := by ext; rfl

@[simp]
theorem comp_id {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} (φ : Hom M N) :
    φ.comp (id M) = φ := by ext; rfl

/-- Associativity of ribbon-graph homomorphism composition. -/
theorem comp_assoc {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} {P : RibbonGraph.{w}}
    {Q : RibbonGraph} (χ : Hom P Q) (ψ : Hom N P) (φ : Hom M N) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by ext; rfl

/-- The underlying homomorphism of a ribbon-graph isomorphism `M.Iso N`. -/
def ofIso {M N : RibbonGraph.{u}} (f : M.Iso N) : Hom M N where
  toFun := f.dart
  map_rot := f.map_rot
  map_edgeRev := f.map_edgeRev

/-- Definitional unfolding of `RibbonGraph.Hom.ofIso`. -/
theorem ofIso_def {M N : RibbonGraph.{u}} (f : M.Iso N) : (ofIso f : M.D → N.D) = f.dart := (rfl)

@[simp, grind =]
theorem ofIso_apply {M N : RibbonGraph.{u}} (f : M.Iso N) (d : M.D) : ofIso f d = f.dart d := (rfl)

private theorem sameCycle_map {α β : Type*} (p₁ : Equiv.Perm α) (p₂ : Equiv.Perm β) (f : α → β)
    (hf : ∀ a, f (p₁ a) = p₂ (f a)) {x y : α} (hxy : p₁.SameCycle x y) :
    p₂.SameCycle (f x) (f y) := by
  obtain ⟨k, rfl⟩ := hxy
  refine ⟨k, ?_⟩
  have hpow : ∀ (m : ℤ) (a : α), f ((p₁ ^ m) a) = (p₂ ^ m) (f a) := by
    intro m
    induction m using Int.induction_on with
    | zero => intro a; simp
    | succ n ih =>
      intro a
      rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hf, zpow_add, zpow_one,
        Equiv.Perm.mul_apply]
    | pred n ih =>
      intro a
      have hinv : ∀ b, f (p₁⁻¹ b) = p₂⁻¹ (f b) := fun b ↦
        p₂.injective (by rw [← hf]; simp)
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih, hinv,
        zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
  exact (hpow k x).symm

/-- Induced map on vertices `M.Vertex → N.Vertex` for a ribbon-graph homomorphism `φ`. -/
def mapVertex {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} (φ : Hom M N) :
    M.Vertex → N.Vertex :=
  Quotient.map φ fun _ _ ↦ sameCycle_map M.rot N.rot φ φ.map_rot_apply

@[simp, grind =]
theorem mapVertex_vertexOf {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} (φ : Hom M N) (d : M.D) :
    φ.mapVertex (M.vertexOf d) = N.vertexOf (φ d) := (rfl)

@[simp]
theorem mapVertex_id (M : RibbonGraph.{u}) : (id M).mapVertex = _root_.id := by
  ext v; induction v using Quotient.inductionOn; rfl

/-- `mapVertex` respects composition of homomorphisms. -/
theorem mapVertex_comp {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} {P : RibbonGraph.{w}}
    (ψ : Hom N P) (φ : Hom M N) :
    (ψ.comp φ).mapVertex = ψ.mapVertex ∘ φ.mapVertex := by
  ext v; induction v using Quotient.inductionOn; rfl

/-- Induced map on unoriented edges `M.Edge → N.Edge` for a ribbon-graph homomorphism `φ`. -/
def mapEdge {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} (φ : Hom M N) :
    M.Edge → N.Edge :=
  Quotient.map φ fun _ _ ↦ sameCycle_map M.edgeRev N.edgeRev φ φ.map_edgeRev_apply

@[simp, grind =]
theorem mapEdge_edgeOf {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} (φ : Hom M N) (d : M.D) :
    φ.mapEdge (M.edgeOf d) = N.edgeOf (φ d) := (rfl)

@[simp]
theorem mapEdge_id (M : RibbonGraph.{u}) : (id M).mapEdge = _root_.id := by
  ext e; induction e using Quotient.inductionOn; rfl

/-- `mapEdge` respects composition of homomorphisms. -/
theorem mapEdge_comp {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} {P : RibbonGraph.{w}}
    (ψ : Hom N P) (φ : Hom M N) :
    (ψ.comp φ).mapEdge = ψ.mapEdge ∘ φ.mapEdge := by
  ext e; induction e using Quotient.inductionOn; rfl

/-- Induced map on faces `M.Face → N.Face` for a ribbon-graph homomorphism `φ`. -/
def mapFace {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} (φ : Hom M N) :
    M.Face → N.Face :=
  Quotient.map φ fun _ _ ↦ sameCycle_map M.facePerm N.facePerm φ φ.map_facePerm

@[simp, grind =]
theorem mapFace_faceOf {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} (φ : Hom M N) (d : M.D) :
    φ.mapFace (M.faceOf d) = N.faceOf (φ d) := (rfl)

@[simp]
theorem mapFace_id (M : RibbonGraph.{u}) : (id M).mapFace = _root_.id := by
  ext f; induction f using Quotient.inductionOn; rfl

/-- `mapFace` respects composition of homomorphisms. -/
theorem mapFace_comp {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} {P : RibbonGraph.{w}}
    (ψ : Hom N P) (φ : Hom M N) :
    (ψ.comp φ).mapFace = ψ.mapFace ∘ φ.mapFace := by
  ext f; induction f using Quotient.inductionOn; rfl

/-- **Automatic surjectivity onto connected ribbon graphs**: if `N` is connected and `M.D` is
nonempty, every ribbon-graph homomorphism `φ : Hom M N` is surjective on darts. -/
theorem surjective_of_isConnected {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} (φ : Hom M N)
    [Nonempty M.D] (hN : N.IsConnected) : Function.Surjective φ := by
  let H : Subgroup (Equiv.Perm N.D) :=
    { carrier := {g : Equiv.Perm N.D |
        (∀ x ∈ Set.range φ, g x ∈ Set.range φ) ∧ (∀ x ∈ Set.range φ, g⁻¹ x ∈ Set.range φ)}
      one_mem' := ⟨fun _ hx ↦ hx, fun _ hx ↦ hx⟩
      mul_mem' := fun {g₁ g₂} h₁ h₂ ↦
        ⟨fun x hx ↦ h₁.1 _ (h₂.1 x hx),
          fun x hx ↦ by rw [mul_inv_rev]; exact h₂.2 _ (h₁.2 x hx)⟩
      inv_mem' := fun {g} h ↦ ⟨h.2, by simpa using h.1⟩ }
  have hle : N.monodromyGroup ≤ H := by
    rw [N.monodromyGroup_def, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · refine ⟨?_, ?_⟩
      · rintro _ ⟨d, rfl⟩; exact ⟨M.rot d, φ.map_rot_apply d⟩
      · rintro _ ⟨d, rfl⟩; exact ⟨M.rot⁻¹ d, φ.map_rot_inv d⟩
    · refine ⟨?_, ?_⟩
      · rintro _ ⟨d, rfl⟩; exact ⟨M.edgeRev d, φ.map_edgeRev_apply d⟩
      · rw [N.edgeRev_inv]; rintro _ ⟨d, rfl⟩; exact ⟨M.edgeRev d, φ.map_edgeRev_apply d⟩
  intro y
  obtain ⟨d₀⟩ := ‹Nonempty M.D›
  obtain ⟨g, hg⟩ := (N.isConnected_iff.mp hN).2.exists_smul_eq (φ d₀) y
  have hg_eq : (g : Equiv.Perm N.D) (φ d₀) = y := hg
  rw [← hg_eq]
  exact (hle g.2).1 (φ d₀) ⟨d₀, rfl⟩

/-- If `N` is connected and `M.D` is nonempty, `φ.mapVertex` is surjective. -/
theorem mapVertex_surjective_of_isConnected {M : RibbonGraph.{u}} {N : RibbonGraph.{v}}
    (φ : Hom M N) [Nonempty M.D] (hN : N.IsConnected) : Function.Surjective φ.mapVertex := by
  intro v
  obtain ⟨e, rfl⟩ := N.vertexOf_surjective v
  obtain ⟨d, rfl⟩ := φ.surjective_of_isConnected hN e
  exact ⟨M.vertexOf d, φ.mapVertex_vertexOf d⟩

/-- If `N` is connected and `M.D` is nonempty, `φ.mapEdge` is surjective. -/
theorem mapEdge_surjective_of_isConnected {M : RibbonGraph.{u}} {N : RibbonGraph.{v}}
    (φ : Hom M N) [Nonempty M.D] (hN : N.IsConnected) : Function.Surjective φ.mapEdge := by
  intro e₀
  obtain ⟨e, rfl⟩ := N.edgeOf_surjective e₀
  obtain ⟨d, rfl⟩ := φ.surjective_of_isConnected hN e
  exact ⟨M.edgeOf d, φ.mapEdge_edgeOf d⟩

/-- If `N` is connected and `M.D` is nonempty, `φ.mapFace` is surjective. -/
theorem mapFace_surjective_of_isConnected {M : RibbonGraph.{u}} {N : RibbonGraph.{v}}
    (φ : Hom M N) [Nonempty M.D] (hN : N.IsConnected) : Function.Surjective φ.mapFace := by
  intro f₀
  obtain ⟨e, rfl⟩ := N.faceOf_surjective f₀
  obtain ⟨d, rfl⟩ := φ.surjective_of_isConnected hN e
  exact ⟨M.faceOf d, φ.mapFace_faceOf d⟩

/-- A combinatorial homomorphism `φ : Hom M N` is an **unramified covering** (`IsCovering`) if it
is surjective on darts and preserves vertex and face degrees (i.e., restricts to a bijection on
each vertex `rot`-cycle and each face `facePerm`-cycle). -/
def IsCovering {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} (φ : Hom M N) : Prop :=
  Function.Surjective φ ∧
    ∀ d : M.D, M.vertexDegree (M.vertexOf d) = N.vertexDegree (N.vertexOf (φ d)) ∧
      M.faceDegree (M.faceOf d) = N.faceDegree (N.faceOf (φ d))

/-- Definitional characterization of `RibbonGraph.Hom.IsCovering`. -/
@[simp, grind =]
theorem isCovering_iff {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} (φ : Hom M N) :
    φ.IsCovering ↔ Function.Surjective φ ∧
      ∀ d : M.D, M.vertexDegree (M.vertexOf d) = N.vertexDegree (N.vertexOf (φ d)) ∧
        M.faceDegree (M.faceOf d) = N.faceDegree (N.faceOf (φ d)) :=
  Iff.rfl

/-- Every isomorphism `f : M.Iso N` induces a covering `Hom.ofIso f`. -/
theorem isCovering_ofIso {M N : RibbonGraph.{u}} (f : M.Iso N) : (ofIso f).IsCovering := by
  refine ⟨f.dart.surjective, fun d ↦ ⟨?_, ?_⟩⟩
  · simpa only [ofIso_apply, ← f.vertexEquiv_vertexOf] using (f.vertexDegree_eq (M.vertexOf d)).symm
  · simpa only [ofIso_apply, ← f.faceEquiv_faceOf] using (f.faceDegree_eq (M.faceOf d)).symm

/-- The identity homomorphism is a covering. -/
theorem isCovering_id (M : RibbonGraph.{u}) : (id M).IsCovering :=
  ⟨Function.surjective_id, fun _ ↦ ⟨rfl, rfl⟩⟩

/-- Composition of coverings is a covering. -/
theorem IsCovering.comp {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} {P : RibbonGraph.{w}}
    {ψ : Hom N P} {φ : Hom M N} (hψ : ψ.IsCovering) (hφ : φ.IsCovering) :
    (ψ.comp φ).IsCovering :=
  ⟨hψ.1.comp hφ.1, fun d ↦
    ⟨(hφ.2 d).1.trans (hψ.2 (φ d)).1, (hφ.2 d).2.trans (hψ.2 (φ d)).2⟩⟩

private theorem card_fiber_perm_eq {α β : Type*} [Fintype α] [DecidableEq β]
    (p₁ : Equiv.Perm α) (p₂ : Equiv.Perm β) (f : α → β) (hf : ∀ a, f (p₁ a) = p₂ (f a)) (b : β) :
    (Finset.univ.filter fun a : α ↦ f a = b).card =
      (Finset.univ.filter fun a : α ↦ f a = p₂ b).card := by
  refine Finset.card_bij (fun a _ ↦ p₁ a) ?_ (fun _ _ _ _ h ↦ p₁.injective h) ?_
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨Finset.mem_univ _, by rw [hf, ha.2]⟩
  · intro a ha
    rw [Finset.mem_filter] at ha
    refine ⟨p₁⁻¹ a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    apply p₂.injective
    rw [← hf]
    simpa using ha.2

/-- Over a connected target `N`, all dart fibers of a homomorphism `φ : Hom M N` have equal
cardinality. -/
theorem card_fiber_eq_of_isConnected
    {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} (φ : Hom M N) (hN : N.IsConnected)
    (e₁ e₂ : N.D) :
    (Finset.univ.filter fun d : M.D ↦ φ d = e₁).card =
      (Finset.univ.filter fun d : M.D ↦ φ d = e₂).card := by
  let fib : N.D → ℕ := fun e ↦ (Finset.univ.filter fun d : M.D ↦ φ d = e).card
  let H : Subgroup (Equiv.Perm N.D) :=
    { carrier := {g : Equiv.Perm N.D | (∀ e, fib (g e) = fib e) ∧ (∀ e, fib (g⁻¹ e) = fib e)}
      one_mem' := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
      mul_mem' := fun {g₁ g₂} h₁ h₂ ↦
        ⟨fun e ↦ (h₁.1 (g₂ e)).trans (h₂.1 e),
          fun e ↦ by rw [mul_inv_rev]; exact (h₂.2 (g₁⁻¹ e)).trans (h₁.2 e)⟩
      inv_mem' := fun {g} h ↦ ⟨h.2, by simpa using h.1⟩ }
  have hle : N.monodromyGroup ≤ H := by
    rw [N.monodromyGroup_def, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact ⟨fun e ↦ (card_fiber_perm_eq M.rot N.rot φ φ.map_rot_apply e).symm,
        fun e ↦ (card_fiber_perm_eq M.rot⁻¹ N.rot⁻¹ φ φ.map_rot_inv e).symm⟩
    · refine ⟨fun e ↦ (card_fiber_perm_eq M.edgeRev N.edgeRev φ φ.map_edgeRev_apply e).symm, ?_⟩
      rw [N.edgeRev_inv]
      exact fun e ↦ (card_fiber_perm_eq M.edgeRev N.edgeRev φ φ.map_edgeRev_apply e).symm
  obtain ⟨g, hg⟩ := (N.isConnected_iff.mp hN).2.exists_smul_eq e₁ e₂
  have hg_eq : (g : Equiv.Perm N.D) e₁ = e₂ := hg
  rw [← hg_eq]
  exact ((hle g.2).1 e₁).symm

/-- **Constant fiber cardinality formula** for any ribbon-graph homomorphism onto a connected
target `N`: `card {d | φ d = e} * card N.D = card M.D`. -/
theorem card_fiber_mul_card_D_of_isConnected {M : RibbonGraph.{u}} {N : RibbonGraph.{v}}
    (φ : Hom M N) (hN : N.IsConnected) (e : N.D) :
    Fintype.card {d : M.D // φ d = e} * Fintype.card N.D = Fintype.card M.D := by
  have hsum : ∑ e' : N.D, (Finset.univ.filter fun d : M.D ↦ φ d = e').card = Fintype.card M.D := by
    rw [← Finset.card_biUnion]
    · convert Finset.card_univ; ext d; simp
    · intro x _ y _ hxy
      exact Finset.disjoint_left.mpr fun d hx hy ↦
        hxy ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
  have hconst : ∀ e' : N.D,
      (Finset.univ.filter fun d : M.D ↦ φ d = e').card = Fintype.card {d : M.D // φ d = e} :=
    fun e' ↦ (φ.card_fiber_eq_of_isConnected hN e' e).trans (Fintype.card_subtype _).symm
  rw [Finset.sum_congr rfl fun e' _ ↦ hconst e', Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_comm] at hsum
  exact hsum

namespace IsCovering

/-- Every dart fiber of a covering has positive cardinality. -/
theorem card_fiber_pos {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} {φ : Hom M N}
    (hcov : φ.IsCovering) (e : N.D) : 0 < Fintype.card {d : M.D // φ d = e} := by
  obtain ⟨d, hd⟩ := hcov.1 e
  exact Fintype.card_pos_iff.mpr ⟨⟨d, hd⟩⟩

/-- All dart fibers `{d : M.D | φ d = e}` of a covering over a connected ribbon graph have equal
positive cardinality. -/
theorem card_fiber_eq {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} {φ : Hom M N}
    (hcov : φ.IsCovering) (hN : N.IsConnected) (e₁ e₂ : N.D) :
    0 < Fintype.card {d : M.D // φ d = e₁} ∧
      Fintype.card {d : M.D // φ d = e₁} = Fintype.card {d : M.D // φ d = e₂} := by
  refine ⟨hcov.card_fiber_pos e₁, ?_⟩
  rw [Fintype.card_subtype, Fintype.card_subtype]
  exact φ.card_fiber_eq_of_isConnected hN e₁ e₂

/-- **Constant fiber cardinality formula** for a covering `φ : Hom M N` onto a connected ribbon
graph `N`: `0 < card {d | φ d = e}` and `card {d | φ d = e} * card N.D = card M.D`. -/
theorem card_fiber_mul_card_D {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} {φ : Hom M N}
    (hcov : φ.IsCovering) (hN : N.IsConnected) (e : N.D) :
    0 < Fintype.card {d : M.D // φ d = e} ∧
      Fintype.card {d : M.D // φ d = e} * Fintype.card N.D = Fintype.card M.D :=
  ⟨hcov.card_fiber_pos e, φ.card_fiber_mul_card_D_of_isConnected hN e⟩

end IsCovering

/-! ### Part 3: Non-Vacuity and Separation Witnesses on `[Nontrivial M.D]` -/

/-- Positive `[Nontrivial]` witness: on the connected toroidal triangulation `torusTriangulation1`
(which has `6` darts), the identity homomorphism is a covering. -/
theorem exists_nontrivial_isCovering :
    ∃ (M : RibbonGraph.{0}) (_ : Nontrivial M.D) (φ : Hom M M),
      M.IsConnected ∧ φ.IsCovering :=
  ⟨torusTriangulation1,
    Fintype.one_lt_card_iff_nontrivial.mp (by change 1 < Fintype.card (Fin 6); decide),
    id torusTriangulation1, isConnected_torusTriangulation1, isCovering_id torusTriangulation1⟩

/-- Negative `[Nontrivial]` witness: the `2`-to-`1` ramified wrap of `torusTriangulation1` (`6`
darts, `1` vertex of degree `6`) onto the `2`-dart bouquet (`1` vertex of degree `2`) is a
surjective homomorphism between connected ribbon graphs with nontrivial dart sets that fails
`IsCovering`. -/
theorem exists_nontrivial_hom_not_isCovering :
    ∃ (M N : RibbonGraph.{0}) (_ : Nontrivial M.D) (_ : Nontrivial N.D) (φ : Hom M N),
      M.IsConnected ∧ N.IsConnected ∧ Function.Surjective φ ∧ ¬ φ.IsCovering := by
  let N : RibbonGraph.{0} :=
    { D := Fin 2
      fintypeD := inferInstance
      decidableEqD := inferInstance
      rot := Equiv.addRight 1
      edgeRev := Equiv.addRight 1
      isPerfectMatching_edgeRev := by rw [isPerfectMatching_iff]; decide }
  let φ : Hom torusTriangulation1 N :=
    { toFun := fun x ↦ ⟨x.1 % 2, Nat.mod_lt x.1 (by decide)⟩
      map_rot := fun x ↦ by fin_cases x <;> decide
      map_edgeRev := fun x ↦ by fin_cases x <;> decide }
  have hN_conn : N.IsConnected := by
    rw [N.isConnected_iff]
    refine ⟨⟨0⟩, ⟨fun x y ↦ ?_⟩⟩
    let r : N.monodromyGroup := ⟨N.rot, N.rot_mem_monodromyGroup⟩
    refine ⟨r ^ (y.1 : ℤ) * (r ^ (x.1 : ℤ))⁻¹, ?_⟩
    fin_cases x <;> fin_cases y <;> decide
  have hsurj : Function.Surjective φ :=
    @surjective_of_isConnected torusTriangulation1 N φ ⟨(0 : Fin 6)⟩ hN_conn
  refine ⟨torusTriangulation1, N,
    Fintype.one_lt_card_iff_nontrivial.mp (by change 1 < Fintype.card (Fin 6); decide),
    Fintype.one_lt_card_iff_nontrivial.mp (by change 1 < Fintype.card (Fin 2); decide),
    φ, isConnected_torusTriangulation1, hN_conn, hsurj, fun hcov ↦ ?_⟩
  have hdeg := (hcov.2 (0 : Fin 6)).1
  have hM_deg : torusTriangulation1.vertexDegree (torusTriangulation1.vertexOf (0 : Fin 6)) = 6 :=
    vertexDegree_torusTriangulation1 _
  have hN_le := N.vertexDegree_le_card_D (N.vertexOf (φ (0 : Fin 6)))
  have hN_card : Fintype.card N.D = 2 := Fintype.card_fin 2
  omega

end Hom

end PaperLib.RibbonGraph
