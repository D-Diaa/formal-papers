module

public import PaperLib.Geometry.Manifold.OsculatorBundle.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Immersion.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Functorial Pushforward, Block Jacobians, Immersions, and 2-Tangent Structure on `Osc2`

Continuation of `PaperLib.Geometry.Manifold.OsculatorBundle.Basic`, developing:

1. **Functorial pushforward**: `PaperLib.Manifold.Osc2.map`, `PaperLib.Manifold.Osc2.map_id`,
   `PaperLib.Manifold.Osc2.map_comp`, `PaperLib.Manifold.Osc2.proj_map`,
   `PaperLib.Manifold.Osc2.chartCoord_map`, and `PaperLib.Manifold.Osc2.contMDiff_map`.
2. **Block Jacobian and immersions**: `PaperLib.Manifold.Osc2.fderiv_osc2Transition_eq`,
   `PaperLib.Manifold.Osc2.fderiv_osc2MapCoord_eq`,
   `PaperLib.Manifold.Osc2.mfderiv_map_injective`, and `PaperLib.Manifold.Osc2.isImmersion_map`.
3. **The 2-tangent structure**: `PaperLib.Manifold.twoTangentStruct`,
   `PaperLib.Manifold.twoTangentStruct_comp_three`,
   `PaperLib.Manifold.twoTangentStruct_comp_two_ne_zero`, and
   `PaperLib.Manifold.twoTangentStruct_comp_fderiv_osc2Transition`.
4. **Concrete witnesses**: `PaperLib.Manifold.Osc2.finrank_model_real`,
   `PaperLib.Manifold.Osc2.finrank_model_euclidean2`,
   `PaperLib.Manifold.Osc2.twoTangentStruct_witness_real`,
   `PaperLib.Manifold.Osc2.chartCoord_map_parabola_id`, and
   `PaperLib.Manifold.Osc2.isImmersion_map_parabola`.

## Main declarations

- `PaperLib.Manifold.Osc2.map`, `PaperLib.Manifold.Osc2.map_def`,
  `PaperLib.Manifold.Osc2.map_mkCurve`, `PaperLib.Manifold.Osc2.map_id`,
  `PaperLib.Manifold.Osc2.map_comp`, `PaperLib.Manifold.Osc2.proj_map`,
  `PaperLib.Manifold.Osc2.chartCoord_map`, `PaperLib.Manifold.Osc2.contMDiff_map`.
- `PaperLib.Manifold.Osc2.fderiv_osc2Transition_eq`,
  `PaperLib.Manifold.Osc2.fderiv_osc2MapCoord_eq`, `PaperLib.Manifold.Osc2.mfderiv_map_injective`,
  `PaperLib.Manifold.Osc2.isImmersion_map`.
- `PaperLib.Manifold.twoTangentStruct`, `PaperLib.Manifold.twoTangentStruct_def`,
  `PaperLib.Manifold.twoTangentStruct_apply`, `PaperLib.Manifold.twoTangentStruct_comp_three`,
  `PaperLib.Manifold.twoTangentStruct_comp_two_ne_zero`,
  `PaperLib.Manifold.twoTangentStruct_comp_fderiv_osc2Transition`.
- `PaperLib.Manifold.Osc2.finrank_model_real`, `PaperLib.Manifold.Osc2.finrank_model_euclidean2`,
  `PaperLib.Manifold.Osc2.twoTangentStruct_witness_real`, `PaperLib.Manifold.Osc2.parabolaMap`,
  `PaperLib.Manifold.Osc2.contMDiff_parabolaMap`,
  `PaperLib.Manifold.Osc2.chartCoord_map_parabola_id`,
  `PaperLib.Manifold.Osc2.isImmersion_map_parabola`.
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

open Manifold

namespace PaperLib.Manifold

/-! ### 1. Functorial pushforward `Osc2.map` and coordinate formula -/

section FunctorialMap

namespace Osc2

section MapDef

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {I' : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {K L : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [TopologicalSpace L]
  {I'' : ModelWithCorners ℝ K L} {P : Type*} [TopologicalSpace P] [ChartedSpace L P]

/-- Functorial pushforward `Osc2.map f hf : Osc2 I M → Osc2 I' N` of a smooth map `f : M → N`,
sending `⟦ρ⟧ ↦ ⟦f ∘ ρ⟧`. -/
@[expose]
noncomputable def map (f : M → N) (hf : ContMDiff I I' ∞ f) (u : Osc2 I M) : Osc2 I' N :=
  ⟨Quotient.lift
    (fun ρ : C^∞⟮𝓘(ℝ, ℝ), ℝ; I, M⟯ ↦
      Quotient.mk (osc2Setoid I' N) (ContMDiffMap.comp (contMDiffMapMk I I' f hf) ρ))
    (fun _ _ h ↦ Quotient.sound (HasCurveContact.comp h hf)) u.toQuotient⟩

/-- Defining formula for `PaperLib.Manifold.Osc2.map`. -/
theorem map_def (f : M → N) (hf : ContMDiff I I' ∞ f) (u : Osc2 I M) :
    (map f hf u).toQuotient =
      Quotient.lift
        (fun ρ : C^∞⟮𝓘(ℝ, ℝ), ℝ; I, M⟯ ↦
          Quotient.mk (osc2Setoid I' N) (ContMDiffMap.comp (contMDiffMapMk I I' f hf) ρ))
        (fun _ _ h ↦ Quotient.sound (HasCurveContact.comp h hf)) u.toQuotient := rfl

@[simp, grind =]
theorem map_mkCurve (f : M → N) (hf : ContMDiff I I' ∞ f) (ρ : C^∞⟮𝓘(ℝ, ℝ), ℝ; I, M⟯) :
    map f hf (mkCurve ρ) = mkCurve (ContMDiffMap.comp (contMDiffMapMk I I' f hf) ρ) := rfl

/-- Functoriality on identity: `Osc2.map id contMDiff_id = id`. -/
@[simp]
theorem map_id :
    map (I := I) (I' := I) (id : M → M) contMDiff_id = id := by
  ext1 u
  induction u using Osc2.ind with
  | h ρ =>
    rw [map_mkCurve]
    congr 1

/-- Functoriality under composition: `Osc2.map (g ∘ f) = Osc2.map g ∘ Osc2.map f`. -/
theorem map_comp {g : N → P} (hg : ContMDiff I' I'' ∞ g)
    {f : M → N} (hf : ContMDiff I I' ∞ f) :
    map (g ∘ f) (hg.comp hf) = map g hg ∘ map f hf := by
  ext1 u
  induction u using Osc2.ind with
  | h ρ =>
    rw [Function.comp_apply, map_mkCurve, map_mkCurve, map_mkCurve]
    congr 1

end MapDef

section MapProperties

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {I' : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold I' ∞ N] [T2Space N]

/-- `Osc2.proj` commutes with `Osc2.map`: `(Osc2.map f hf u).proj = f u.proj`. -/
@[simp, grind =]
theorem proj_map {f : M → N} (hf : ContMDiff I I' ∞ f) (u : Osc2 I M) :
    (map f hf u).proj = f u.proj := by
  induction u using Osc2.ind with
  | h ρ => rw [map_mkCurve, proj_mkCurve, proj_mkCurve]; rfl

variable [I.Boundaryless] [I'.Boundaryless]

/-- Exact local coordinate formula `(2.2)` for `Osc2.map f hf u` in maximal-atlas charts `eM`
around `u.proj` and `eN` around `f u.proj`. -/
theorem chartCoord_map {f : M → N} (hf : ContMDiff I I' ∞ f)
    {eM : OpenPartialHomeomorph M H} (heM : eM ∈ IsManifold.maximalAtlas I ∞ M)
    {eN : OpenPartialHomeomorph N G} (heN : eN ∈ IsManifold.maximalAtlas I' ∞ N)
    {u : Osc2 I M} (huM : u.proj ∈ eM.source) (huN : f u.proj ∈ eN.source) :
    chartCoord eN (map f hf u) =
      osc2Transition (eN.extend I' ∘ f ∘ (eM.extend I).symm)
        (chartCoord eM u).1 (chartCoord eM u).2.1 (chartCoord eM u).2.2 := by
  induction u using Osc2.ind with
  | h ρ =>
    have hρM : ρ 0 ∈ eM.source := huM
    have hρN : (ContMDiffMap.comp (contMDiffMapMk I I' f hf) ρ) 0 ∈ eN.source := huN
    rw [map_mkCurve, chartCoord_mkCurve heN hρN, chartCoord_mkCurve heM hρM]
    let Φ : E → F := eN.extend I' ∘ f ∘ (eM.extend I).symm
    let γ : ℝ → E := eM.extend I ∘ ρ
    have hΦ_cd : ContDiffAt ℝ 2 Φ (γ 0) :=
      (contDiffAt_writtenInExtend (hf (ρ 0)) heM hρM heN huN).of_le (by simp)
    have hγ_cd : ContDiffAt ℝ 2 γ 0 :=
      (contMDiffAt_iff_contDiffAt.mp ((eM.contMDiffAt_extend heM hρM).comp 0
        (ρ.contMDiff 0))).of_le (by simp)
    have hsrc : ∀ᶠ t in 𝓝 (0 : ℝ), ρ t ∈ eM.source :=
      ρ.contMDiff.continuous.continuousAt.preimage_mem_nhds (eM.open_source.mem_nhds hρM)
    have hev : (eN.extend I' ∘ ⇑(ContMDiffMap.comp (contMDiffMapMk I I' f hf) ρ)) =ᶠ[𝓝 (0 : ℝ)]
        Φ ∘ γ := by
      filter_upwards [hsrc] with t ht
      simp only [Function.comp_apply, Φ, γ]
      change eN.extend I' (f (ρ t)) = eN.extend I' (f ((eM.extend I).symm (eM.extend I (ρ t))))
      rw [eM.extend_left_inv ht]
    have h0_eq : eN.extend I' ((ContMDiffMap.comp (contMDiffMapMk I I' f hf) ρ) 0) = Φ (γ 0) := by
      simp only [Function.comp_apply, Φ, γ]
      change eN.extend I' (f (ρ 0)) = eN.extend I' (f ((eM.extend I).symm (eM.extend I (ρ 0))))
      rw [eM.extend_left_inv hρM]
    have hderiv1 : deriv (eN.extend I' ∘ ⇑(ContMDiffMap.comp (contMDiffMapMk I I' f hf) ρ)) 0 =
        deriv (Φ ∘ γ) 0 := hev.deriv_eq
    have hderiv2 :
        iteratedDeriv 2 (eN.extend I' ∘ ⇑(ContMDiffMap.comp (contMDiffMapMk I I' f hf) ρ)) 0 =
        iteratedDeriv 2 (Φ ∘ γ) 0 :=
      (hev.iteratedDeriv 2).eq_of_nhds
    rw [h0_eq, hderiv1, hderiv2]
    exact coordTriple_comp_eq_osc2Transition hΦ_cd hγ_cd

private theorem extChartAt_map_eventuallyEq {f : M → N} (hf : ContMDiff I I' ∞ f)
    (u : Osc2 I M) :
    let eM := chartAt H u.proj
    let eN := chartAt G (f u.proj)
    let Φ : E → F := writtenInExtChartAt I I' u.proj f
    let W := ((eM.extend I).target ∩ (eM.extend I).symm ⁻¹' (f ⁻¹' eN.source)) ×ˢ
      (Set.univ : Set E) ×ˢ (Set.univ : Set E)
    IsOpen W ∧ extChartAt 𝓘(ℝ, E × E × E) u u ∈ W ∧
      ContDiffOn ℝ ∞ (fun q : E × E × E ↦ osc2Transition Φ q.1 q.2.1 q.2.2) W ∧
      (extChartAt 𝓘(ℝ, F × F × F) (map f hf u) ∘ map f hf ∘
        (extChartAt 𝓘(ℝ, E × E × E) u).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E × E × E) u u)]
        fun q : E × E × E ↦ osc2Transition Φ q.1 q.2.1 q.2.2 := by
  let eM := chartAt H u.proj
  let eN := chartAt G (f u.proj)
  have heM := IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) u.proj
  have heN := IsManifold.chart_mem_maximalAtlas (I := I') (n := ∞) (f u.proj)
  let s : Set E := (eM.extend I).target ∩ (eM.extend I).symm ⁻¹' (f ⁻¹' eN.source)
  have hs : IsOpen s :=
    isOpen_inter_preimage_extend_symm heM (eN.open_source.preimage hf.continuous)
  let W : Set (E × E × E) := s ×ˢ Set.univ ×ˢ Set.univ
  have hW : IsOpen W := hs.prod (isOpen_univ.prod isOpen_univ)
  let Φ : E → F := writtenInExtChartAt I I' u.proj f
  have hΦ_smooth : ContDiffOn ℝ ∞ Φ s := fun p hp ↦ by
    have hp_src : (eM.extend I).symm p ∈ eM.source := by
      rw [← eM.extend_source (I := I)]
      exact (eM.extend I).map_target hp.1
    have hp_eq : eM.extend I ((eM.extend I).symm p) = p := (eM.extend I).right_inv hp.1
    have hcd := contDiffAt_writtenInExtend (hf ((eM.extend I).symm p)) heM hp_src heN hp.2
    rw [hp_eq] at hcd
    exact hcd.contDiffWithinAt
  have hT_smooth : ContDiffOn ℝ ∞
      (fun q : E × E × E ↦ osc2Transition Φ q.1 q.2.1 q.2.2) W :=
    contDiffOn_osc2Transition hs hΦ_smooth
  have h1 : (chartCoord eM u).1 = eM.extend I u.proj :=
    chartCoord_fst_eq heM (mem_chart_source H u.proj)
  have hq₀ : extChartAt 𝓘(ℝ, E × E × E) u u ∈ W := by
    rw [extChartAt_eq u, chartPartialEquiv_apply]
    refine ⟨⟨?_, ?_⟩, trivial, trivial⟩
    · rw [h1]
      exact (eM.extend I).map_source (by
        rw [eM.extend_source (I := I)]; exact mem_chart_source H u.proj)
    · rw [mem_preimage, mem_preimage, h1, eM.extend_left_inv (mem_chart_source H u.proj)]
      exact mem_chart_source G (f u.proj)
  have hchart_fu : extChartAt 𝓘(ℝ, F × F × F) (map f hf u) = chartPartialEquiv heN := by
    rw [extChartAt_eq (map f hf u)]
    simp only [proj_map]
  have hev_chart :
      (extChartAt 𝓘(ℝ, F × F × F) (map f hf u) ∘ map f hf ∘
        (extChartAt 𝓘(ℝ, E × E × E) u).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E × E × E) u u)]
        fun q : E × E × E ↦ osc2Transition Φ q.1 q.2.1 q.2.2 := by
    filter_upwards [hW.mem_nhds hq₀] with q hq
    have hq1 : q.1 ∈ (eM.extend I).target := hq.1.1
    have hq2 : f ((eM.extend I).symm q.1) ∈ eN.source := hq.1.2
    have hsymm_proj : ((chartPartialEquiv heM).symm q).proj = (eM.extend I).symm q.1 := by
      rw [chartPartialEquiv_symm_apply heM hq1, proj_mkCurve, polyCurve_zero]
    rw [Function.comp_apply, Function.comp_apply, extChartAt_eq u, hchart_fu,
      chartPartialEquiv_apply]
    rw [chartCoord_map hf heM heN
      (by rw [hsymm_proj, ← eM.extend_source (I := I)]; exact (eM.extend I).map_target hq1)
      (by rw [hsymm_proj]; exact hq2)]
    have h_inv := (chartPartialEquiv heM).right_inv ⟨hq1, trivial, trivial⟩
    rw [chartPartialEquiv_apply] at h_inv
    rw [h_inv]
    rfl
  exact ⟨hW, hq₀, hT_smooth, hev_chart⟩

/-- The pushforward `Osc2.map f hf : Osc2 I M → Osc2 I' N` of a `C^∞` map `f : M → N` is `C^∞`. -/
theorem contMDiff_map {f : M → N} (hf : ContMDiff I I' ∞ f) :
    ContMDiff 𝓘(ℝ, E × E × E) 𝓘(ℝ, F × F × F) ∞ (map f hf) := by
  intro u
  let eM := chartAt H u.proj
  let eN := chartAt G (f u.proj)
  have heM := IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) u.proj
  have heN := IsManifold.chart_mem_maximalAtlas (I := I') (n := ∞) (f u.proj)
  let cM := chartOpenPartialHomeomorph heM
  let cN := chartOpenPartialHomeomorph heN
  let Φ : E → F := writtenInExtChartAt I I' u.proj f
  obtain ⟨hW, hq₀, hT_smooth, hev_chart⟩ := extChartAt_map_eventuallyEq hf u
  have hcont_at : ContinuousAt (map f hf) u := by
    let V : Set (Osc2 I M) := proj ⁻¹' (eM.source ∩ f ⁻¹' eN.source)
    have hV_open : IsOpen V :=
      continuous_proj.isOpen_preimage _
        (eM.open_source.inter (eN.open_source.preimage hf.continuous))
    have huV : u ∈ V := ⟨mem_chart_source H u.proj, mem_chart_source G (f u.proj)⟩
    have hev : map f hf =ᶠ[𝓝 u]
        cN.symm ∘ (fun q : E × E × E ↦ osc2Transition Φ q.1 q.2.1 q.2.2) ∘ cM := by
      filter_upwards [hV_open.mem_nhds huV] with v hv
      have hmap_src : map f hf v ∈ cN.source := by
        rw [chartOpenPartialHomeomorph_source, mem_preimage, proj_map]
        exact hv.2
      rw [Function.comp_apply, Function.comp_apply, chartOpenPartialHomeomorph_apply]
      have hΦ_eq : Φ = eN.extend I' ∘ f ∘ (eM.extend I).symm := rfl
      rw [hΦ_eq, ← chartCoord_map hf heM heN hv.1 hv.2, ← chartOpenPartialHomeomorph_apply heN,
        cN.left_inv hmap_src]
    have hcM : ContinuousAt cM u :=
      cM.continuousAt (by rw [chartOpenPartialHomeomorph_source]; exact mem_chart_source H u.proj)
    have hT_cont : ContinuousAt (fun q : E × E × E ↦ osc2Transition Φ q.1 q.2.1 q.2.2) (cM u) := by
      have hq₀' :
          cM u ∈ ((eM.extend I).target ∩ (eM.extend I).symm ⁻¹' (f ⁻¹' eN.source)) ×ˢ
            (Set.univ : Set E) ×ˢ (Set.univ : Set E) := by
        simpa only [cM, chartOpenPartialHomeomorph_apply, extChartAt_eq u,
          chartPartialEquiv_apply] using hq₀
      exact hT_smooth.continuousOn.continuousAt (hW.mem_nhds hq₀')
    have hcN_symm : ContinuousAt cN.symm (osc2Transition Φ (cM u).1 (cM u).2.1 (cM u).2.2) := by
      refine cN.continuousOn_symm.continuousAt (cN.open_target.mem_nhds ?_)
      have hΦ_eq : Φ = eN.extend I' ∘ f ∘ (eM.extend I).symm := rfl
      rw [chartOpenPartialHomeomorph_target, chartOpenPartialHomeomorph_apply, hΦ_eq,
        ← chartCoord_map hf heM heN (mem_chart_source H u.proj) (mem_chart_source G (f u.proj)),
        ← chartOpenPartialHomeomorph_apply heN, ← chartOpenPartialHomeomorph_target heN]
      refine cN.map_source ?_
      rw [chartOpenPartialHomeomorph_source, mem_preimage, proj_map]
      exact mem_chart_source G (f u.proj)
    have hcomp := ContinuousAt.comp (g := cN.symm)
      (f := fun q : E × E × E ↦ osc2Transition Φ q.1 q.2.1 q.2.2) hcN_symm hT_cont
    exact (hcomp.comp hcM).congr hev.symm
  rw [contMDiffAt_iff]
  refine ⟨hcont_at, ?_⟩
  exact ((hT_smooth.contDiffAt (hW.mem_nhds hq₀)).congr_of_eventuallyEq hev_chart).contDiffWithinAt

end MapProperties

/-! ### 2. Block Jacobian `(2.3)` and immersions -/

section JacobianAndImmersions

/-- Explicit block-lower-triangular Jacobian `(2.3)` of `osc2Transition τ` at `(p, v₁, v₂)` when
`ContDiffAt ℝ 3 τ p`. -/
theorem fderiv_osc2Transition_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {τ : E → F} {p : E} (hτ : ContDiffAt ℝ 3 τ p) (v₁ v₂ X₀ X₁ X₂ : E) :
    fderiv ℝ (fun q : E × E × E ↦ osc2Transition τ q.1 q.2.1 q.2.2) (p, v₁, v₂) (X₀, X₁, X₂) =
      (fderiv ℝ τ p X₀,
       fderiv ℝ (fderiv ℝ τ) p X₀ v₁ + fderiv ℝ τ p X₁,
       (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ τ)) p X₀ v₁ v₁ +
         fderiv ℝ (fderiv ℝ τ) p X₀ v₂ + fderiv ℝ (fderiv ℝ τ) p v₁ X₁ +
         fderiv ℝ τ p X₂) := by
  let q₀ : E × E × E := (p, v₁, v₂)
  obtain ⟨U, hU, hτU⟩ := hτ.contDiffOn (m := 3) le_rfl (by simp)
  have hev : (fun q : E × E × E ↦ osc2Transition τ q.1 q.2.1 q.2.2) =ᶠ[𝓝 q₀]
      fun q : E × E × E ↦
        (τ q.1, fderiv ℝ τ q.1 q.2.1,
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ τ) q.1 q.2.1 q.2.1 + fderiv ℝ τ q.1 q.2.2) := by
    obtain ⟨V, hVU, hV_open, hpV⟩ := mem_nhds_iff.mp hU
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hV_open.mem_nhds hpV)] with q hq
    have hq_cd : ContDiffAt ℝ 2 τ q.1 :=
      ((hτU q.1 (hVU hq)).contDiffAt (mem_of_superset (hV_open.mem_nhds hq) hVU)).of_le
        (by norm_num)
    exact osc2Transition_eq_fderiv_snd hq_cd q.2.1 q.2.2
  have hτ0 : DifferentiableAt ℝ τ p := hτ.differentiableAt (by norm_num)
  have hτ1 : DifferentiableAt ℝ (fderiv ℝ τ) p :=
    (hτ.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hτ2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ τ)) p :=
    ((hτ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  have h_fst : HasFDerivAt (fun q : E × E × E ↦ q.1)
      (ContinuousLinearMap.fst ℝ E (E × E)) q₀ := hasFDerivAt_fst
  have h_v1 : HasFDerivAt (fun q : E × E × E ↦ q.2.1)
      ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))) q₀ :=
    hasFDerivAt_fst.comp q₀ hasFDerivAt_snd
  have h_v2 : HasFDerivAt (fun q : E × E × E ↦ q.2.2)
      ((ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))) q₀ :=
    hasFDerivAt_snd.comp q₀ hasFDerivAt_snd
  have hc0 := hτ0.hasFDerivAt.comp q₀ h_fst
  have hc1 := (hτ1.hasFDerivAt.comp q₀ h_fst).clm_apply h_v1
  have hc2a := ((hτ2.hasFDerivAt.comp q₀ h_fst).clm_apply h_v1).clm_apply h_v1
  have hc2b := (hτ1.hasFDerivAt.comp q₀ h_fst).clm_apply h_v2
  have hc2 := (hc2a.const_smul (1 / 2 : ℝ)).add hc2b
  have hfd := ((hc0.prodMk (hc1.prodMk hc2)).congr_of_eventuallyEq hev).fderiv
  have hτ_2 : ContDiffAt ℝ 2 τ p := hτ.of_le (by norm_num)
  have hsymm := ContDiffAt.isSymmSndFDerivAt hτ_2 (by simp)
  have hval := congrArg (fun L : E × E × E →L[ℝ] F × F × F ↦ L (X₀, X₁, X₂)) hfd
  dsimp only [q₀] at hval
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply, smul_apply,
    ContinuousLinearMap.flip_apply, Function.comp_apply] at hval
  rw [hval]
  refine Prod.ext rfl (Prod.ext (add_comm _ _) ?_)
  dsimp only
  rw [hsymm.eq X₁ v₁]
  simp only [smul_add]
  norm_num
  module

section ManifoldJacobian

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {I' : ModelWithCorners ℝ F G} [I'.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold I' ∞ N] [T2Space N]

/-- Explicit block Jacobian formula `(2.3)` for `mfderiv` of `Osc2.map f hf` at `u` in the
canonical extended chart coordinates. -/
theorem fderiv_osc2MapCoord_eq {f : M → N} (hf : ContMDiff I I' ∞ f) (u : Osc2 I M)
    (X₀ X₁ X₂ : E) :
    mfderiv 𝓘(ℝ, E × E × E) 𝓘(ℝ, F × F × F) (map f hf) u (X₀, X₁, X₂) =
      (fderiv ℝ (writtenInExtChartAt I I' u.proj f) (extChartAt I u.proj u.proj) X₀,
       fderiv ℝ (fderiv ℝ (writtenInExtChartAt I I' u.proj f)) (extChartAt I u.proj u.proj)
           X₀ (chartCoord (chartAt H u.proj) u).2.1 +
         fderiv ℝ (writtenInExtChartAt I I' u.proj f) (extChartAt I u.proj u.proj) X₁,
       (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (writtenInExtChartAt I I' u.proj f)))
           (extChartAt I u.proj u.proj) X₀ (chartCoord (chartAt H u.proj) u).2.1
           (chartCoord (chartAt H u.proj) u).2.1 +
         fderiv ℝ (fderiv ℝ (writtenInExtChartAt I I' u.proj f)) (extChartAt I u.proj u.proj)
           X₀ (chartCoord (chartAt H u.proj) u).2.2 +
         fderiv ℝ (fderiv ℝ (writtenInExtChartAt I I' u.proj f)) (extChartAt I u.proj u.proj)
           (chartCoord (chartAt H u.proj) u).2.1 X₁ +
         fderiv ℝ (writtenInExtChartAt I I' u.proj f) (extChartAt I u.proj u.proj) X₂) := by
  let eM := chartAt H u.proj
  have heM := IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) u.proj
  have heN := IsManifold.chart_mem_maximalAtlas (I := I') (n := ∞) (f u.proj)
  let Φ : E → F := writtenInExtChartAt I I' u.proj f
  have hΦ_cd : ContDiffAt ℝ 3 Φ (extChartAt I u.proj u.proj) :=
    (contDiffAt_writtenInExtend (hf u.proj) heM (mem_chart_source H u.proj) heN
      (mem_chart_source G (f u.proj))).of_le (by simp)
  have hm_deriv := ((contMDiff_map hf u).mdifferentiableAt (by simp)).hasMFDerivAt.2
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at hm_deriv
  have hmf : mfderiv 𝓘(ℝ, E × E × E) 𝓘(ℝ, F × F × F) (map f hf) u (X₀, X₁, X₂) =
      fderiv ℝ (extChartAt 𝓘(ℝ, F × F × F) (map f hf u) ∘ map f hf ∘
        (extChartAt 𝓘(ℝ, E × E × E) u).symm) (extChartAt 𝓘(ℝ, E × E × E) u u) (X₀, X₁, X₂) :=
    congrArg (fun L : E × E × E →L[ℝ] F × F × F ↦ L (X₀, X₁, X₂)) hm_deriv.fderiv.symm
  obtain ⟨_, _, _, hev_chart⟩ := extChartAt_map_eventuallyEq hf u
  have h1 : (chartCoord eM u).1 = extChartAt I u.proj u.proj :=
    chartCoord_fst_eq heM (mem_chart_source H u.proj)
  have hpt : extChartAt 𝓘(ℝ, E × E × E) u u =
      (extChartAt I u.proj u.proj, (chartCoord eM u).2.1, (chartCoord eM u).2.2) := by
    rw [extChartAt_eq u, chartPartialEquiv_apply, ← h1]
  rw [hmf, hev_chart.fderiv_eq, hpt]
  exact fderiv_osc2Transition_eq hΦ_cd _ _ X₀ X₁ X₂

/-- Injectivity of `mfderiv` lifts from `f : M → N` to `Osc2.map f hf : Osc2 I M → Osc2 I' N`. -/
theorem mfderiv_map_injective {f : M → N} (hf : ContMDiff I I' ∞ f)
    (hinj : ∀ x : M, Function.Injective (mfderiv I I' f x)) (u : Osc2 I M) :
    Function.Injective (mfderiv 𝓘(ℝ, E × E × E) 𝓘(ℝ, F × F × F) (map f hf) u) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨X₀, X₁, X₂⟩ hX
  have h2 := ((hf u.proj).mdifferentiableAt (by simp)).hasMFDerivAt.2
  rw [I.range_eq_univ, hasFDerivWithinAt_univ] at h2
  have hmf_eq : fderiv ℝ (writtenInExtChartAt I I' u.proj f) (extChartAt I u.proj u.proj) =
      (tangentSpaceCastModel I' (f u.proj)).toContinuousLinearMap.comp
        ((mfderiv I I' f u.proj).comp
          (tangentSpaceCastModel I u.proj).symm.toContinuousLinearMap) :=
    h2.fderiv
  have hinj_u : Function.Injective
      (fderiv ℝ (writtenInExtChartAt I I' u.proj f) (extChartAt I u.proj u.proj)) := by
    rw [hmf_eq]
    exact (tangentSpaceCastModel I' (f u.proj)).injective.comp
      ((hinj u.proj).comp (tangentSpaceCastModel I u.proj).symm.injective)
  rw [fderiv_osc2MapCoord_eq hf u X₀ X₁ X₂] at hX
  rcases Prod.ext_iff.mp hX with ⟨hY₀, hY₁₂⟩
  rcases Prod.ext_iff.mp hY₁₂ with ⟨hY₁, hY₂⟩
  change fderiv ℝ (writtenInExtChartAt I I' u.proj f) (extChartAt I u.proj u.proj) X₀ = 0 at hY₀
  have hX₀ : X₀ = 0 := hinj_u (hY₀.trans (map_zero _).symm)
  subst hX₀
  simp only [map_zero, zero_apply, zero_add, smul_zero] at hY₁ hY₂
  have hX₁ : X₁ = 0 := hinj_u (hY₁.trans (map_zero _).symm)
  subst hX₁
  simp only [map_zero, zero_add] at hY₂
  have hX₂ : X₂ = 0 := hinj_u (hY₂.trans (map_zero _).symm)
  subst hX₂
  rfl

/-- If `f : M → N` is a smooth immersion (injective differential everywhere), then
`Osc2.map f hf : Osc2 I M → Osc2 I' N` is a smooth immersion. -/
theorem isImmersion_map {f : M → N} (hf : ContMDiff I I' ∞ f)
    (hinj : ∀ x : M, Function.Injective (mfderiv I I' f x)) :
    IsImmersion 𝓘(ℝ, E × E × E) 𝓘(ℝ, F × F × F) ∞ (map f hf) :=
  (contMDiff_map hf).isImmersion_of_injective_mfderiv (by simp) (mfderiv_map_injective hf hinj)

end ManifoldJacobian

end JacobianAndImmersions

end Osc2

end FunctorialMap

/-! ### 3. The 2-tangent structure `twoTangentStruct` ($\mathbb{J}$) -/

section TwoTangentStructure

/-- Canonical 2-tangent structure `J : E × E × E →L[ℝ] E × E × E` sending
`(X₀, X₁, X₂) ↦ (0, X₀, X₁)`. -/
@[expose]
def twoTangentStruct (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E × E × E) →L[ℝ] (E × E × E) where
  toFun X := (0, X.1, X.2.1)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  cont := continuous_const.prodMk (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

/-- Defining formula for `PaperLib.Manifold.twoTangentStruct`. -/
theorem twoTangentStruct_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : E × E × E) :
    twoTangentStruct E X = (0, X.1, X.2.1) := rfl

@[simp, grind =]
theorem twoTangentStruct_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X₀ X₁ X₂ : E) :
    twoTangentStruct E (X₀, X₁, X₂) = (0, X₀, X₁) := rfl

/-- Nilpotency of order 3: `J ∘ J ∘ J = 0`. -/
theorem twoTangentStruct_comp_three (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (twoTangentStruct E).comp ((twoTangentStruct E).comp (twoTangentStruct E)) = 0 := by
  apply ContinuousLinearMap.ext
  intro X
  simp [twoTangentStruct_def]

/-- `J ∘ J ≠ 0` whenever `E` is nontrivial. -/
theorem twoTangentStruct_comp_two_ne_zero (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    (twoTangentStruct E).comp (twoTangentStruct E) ≠ 0 := by
  intro hzero
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hval := congrArg (fun L : (E × E × E) →L[ℝ] (E × E × E) ↦ (L (x, 0, 0)).2.2) hzero
  simp only [ContinuousLinearMap.comp_apply, twoTangentStruct_apply,
    zero_apply, Prod.snd_zero] at hval
  exact hx hval

private theorem hasFDerivAt_osc2Transition_snd_fst {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {τ : E → F} {p : E} (hτ : ContDiffAt ℝ 2 τ p) (v₁ v₂ : E) :
    ∃ L : E × E × E →L[ℝ] F,
      HasFDerivAt (fun q : E × E × E ↦ (osc2Transition τ q.1 q.2.1 q.2.2).2.1) L (p, v₁, v₂) ∧
      ∀ X : E × E × E, L X = fderiv ℝ (fderiv ℝ τ) p X.1 v₁ + fderiv ℝ τ p X.2.1 := by
  have hτ1 : DifferentiableAt ℝ (fderiv ℝ τ) p :=
    (hτ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h_v1 : HasFDerivAt (fun q : E × E × E ↦ q.2.1)
      ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))) (p, v₁, v₂) :=
    hasFDerivAt_fst.comp (p, v₁, v₂) hasFDerivAt_snd
  have hG₁ := (hτ1.hasFDerivAt.comp (p, v₁, v₂) hasFDerivAt_fst).clm_apply h_v1
  refine ⟨_, hG₁, fun X ↦ ?_⟩
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.flip_apply]
  exact add_comm _ _

/-- Chart invariance of the 2-tangent structure: `twoTangentStruct` intertwines with the Fréchet
derivative of `osc2Transition τ` at `(p, v₁, v₂)` whenever `ContDiffAt ℝ 2 τ p`. -/
theorem twoTangentStruct_comp_fderiv_osc2Transition {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {τ : E → F} {p : E} (hτ : ContDiffAt ℝ 2 τ p) (v₁ v₂ : E) :
    (twoTangentStruct F).comp
        (fderiv ℝ (fun q : E × E × E ↦ osc2Transition τ q.1 q.2.1 q.2.2) (p, v₁, v₂)) =
      (fderiv ℝ (fun q : E × E × E ↦ osc2Transition τ q.1 q.2.1 q.2.2) (p, v₁, v₂)).comp
        (twoTangentStruct E) := by
  let G : E × E × E → F × F × F := fun q ↦ osc2Transition τ q.1 q.2.1 q.2.2
  let q₀ : E × E × E := (p, v₁, v₂)
  by_cases hG : DifferentiableAt ℝ G q₀
  · obtain ⟨L₁, hG₁, hL₁_val⟩ := hasFDerivAt_osc2Transition_snd_fst hτ v₁ v₂
    have hL₁ := (hG.hasFDerivAt.snd.fst).unique hG₁
    have hτ0 : DifferentiableAt ℝ τ p := hτ.differentiableAt two_ne_zero
    have hG₀ : HasFDerivAt (fun q : E × E × E ↦ (G q).1)
        ((fderiv ℝ τ p).comp (ContinuousLinearMap.fst ℝ E (E × E))) q₀ :=
      hτ0.hasFDerivAt.comp q₀ (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := E × E))
    have hL₀ := (hG.hasFDerivAt.fst).unique hG₀
    apply ContinuousLinearMap.ext
    intro X
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · have h0_rhs := congrArg (fun M : E × E × E →L[ℝ] F ↦ M (twoTangentStruct E X)) hL₀
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        twoTangentStruct_def, map_zero] at h0_rhs
      change (0 : F) = (fderiv ℝ G q₀ (twoTangentStruct E X)).1
      exact h0_rhs.symm
    · have hlhs := congrArg (fun M : E × E × E →L[ℝ] F ↦ M X) hL₀
      have hrhs := congrArg (fun M : E × E × E →L[ℝ] F ↦ M (twoTangentStruct E X)) hL₁
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd'] at hlhs hrhs
      rw [hL₁_val (twoTangentStruct E X), twoTangentStruct_def, map_zero,
        zero_apply, zero_add] at hrhs
      change (fderiv ℝ G q₀ X).1 = (fderiv ℝ G q₀ (0, X.1, X.2.1)).2.1
      rw [hlhs, hrhs]
    · let ι : E × E → E × E × E := fun w ↦ (p, w.1, w.2)
      let ιL : E × E →L[ℝ] E × E × E :=
        (0 : E × E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ (E × E))
      have hι : HasFDerivAt ι ιL (v₁, v₂) :=
        (hasFDerivAt_const p (v₁, v₂)).prodMk (hasFDerivAt_id (v₁, v₂))
      have hG₂_comp := (hG.hasFDerivAt.snd.snd).comp (v₁, v₂) hι
      have hG₂_simp : (fun w : E × E ↦ (G (ι w)).2.2) =
          fun w : E × E ↦ (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ τ) p w.1 w.1 + fderiv ℝ τ p w.2 := by
        ext w
        exact congrArg (fun t : F × F × F ↦ t.2.2) (osc2Transition_eq_fderiv_snd hτ w.1 w.2)
      have h_bilin :=
        ((fderiv ℝ (fderiv ℝ τ) p).hasFDerivAt.comp (v₁, v₂) hasFDerivAt_fst).clm_apply
          (hasFDerivAt_fst (E := E) (F := E))
      have h_lin := (fderiv ℝ τ p).hasFDerivAt.comp (v₁, v₂) hasFDerivAt_snd
      have h_direct := (h_bilin.const_smul (1 / 2 : ℝ)).add h_lin
      have hL₂ := (hG₂_comp.congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ (congrFun hG₂_simp w).symm)).unique h_direct
      have hlhs := congrArg (fun M : E × E × E →L[ℝ] F ↦ M X) hL₁
      have hrhs := congrArg (fun M : E × E →L[ℝ] F ↦ M (X.1, X.2.1)) hL₂
      have hsymm := ContDiffAt.isSymmSndFDerivAt hτ (by simp)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd'] at hlhs hrhs
      have hιL : ιL (X.1, X.2.1) = (0, X.1, X.2.1) := rfl
      rw [hιL] at hrhs
      rw [hL₁_val X] at hlhs
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.flip_apply, Function.comp_apply] at hrhs
      change (fderiv ℝ G q₀ X).2.1 = (fderiv ℝ G q₀ (twoTangentStruct E X)).2.2
      rw [hlhs]
      change _ = (fderiv ℝ G q₀ (0, X.1, X.2.1)).2.2
      rw [hrhs, hsymm.eq v₁ X.1, ← two_smul ℝ (fderiv ℝ (fderiv ℝ τ) p X.1 v₁), smul_smul]
      norm_num
  · rw [fderiv_zero_of_not_differentiableAt hG, ContinuousLinearMap.comp_zero,
      ContinuousLinearMap.zero_comp]

end TwoTangentStructure

/-! ### 4. Concrete witnesses on `ℝ` and `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

namespace Osc2

/-- Concrete dimension witness: the model space of `Osc2 𝓘(ℝ, ℝ) ℝ` has real dimension `3`. -/
theorem finrank_model_real : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by
  rw [finrank_model (E := ℝ), Module.finrank_self, mul_one]

/-- Concrete dimension witness: the model space of `Osc2` on `EuclideanSpace ℝ (Fin 2)` has real
dimension `6`. -/
theorem finrank_model_euclidean2 :
    Module.finrank ℝ
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) = 6 := by
  rw [finrank_model (E := EuclideanSpace ℝ (Fin 2)), finrank_euclideanSpace_fin]

/-- Concrete non-degeneracy witness for `twoTangentStruct ℝ`: `(J ∘ J) (1, 0, 0) = (0, 0, 1) ≠ 0`
while `J ∘ J ∘ J = 0`. -/
theorem twoTangentStruct_witness_real :
    ((twoTangentStruct ℝ).comp (twoTangentStruct ℝ)) (1, 0, 0) = (0, 0, 1) ∧
      (twoTangentStruct ℝ).comp ((twoTangentStruct ℝ).comp (twoTangentStruct ℝ)) = 0 :=
  ⟨by simp [twoTangentStruct_def], twoTangentStruct_comp_three ℝ⟩

/-- Smooth parabola embedding `t ↦ (t, t ^ 2)` into `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
noncomputable def parabolaMap (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![t, t ^ 2]

/-- Defining formula for `PaperLib.Manifold.Osc2.parabolaMap`. -/
theorem parabolaMap_def (t : ℝ) :
    parabolaMap t = WithLp.toLp 2 ![t, t ^ 2] := rfl

private theorem parabolaMap_eq_basis (t : ℝ) :
    parabolaMap t =
      t • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (t ^ 2) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  ext i
  fin_cases i <;> simp [parabolaMap, EuclideanSpace.single]

private theorem hasDerivAt_parabolaMap (t : ℝ) :
    HasDerivAt parabolaMap (WithLp.toLp 2 ![1, 2 * t]) t := by
  have heq : parabolaMap = fun s : ℝ ↦
      s • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (s ^ 2) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :=
    funext parabolaMap_eq_basis
  have hd : HasDerivAt (fun s : ℝ ↦
      s • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (s ^ 2) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
      ((1 : ℝ) • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (2 * t ^ (2 - 1)) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) t :=
    ((hasDerivAt_id' t).smul_const _).add ((hasDerivAt_pow 2 t).smul_const _)
  have hval : (1 : ℝ) • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      (2 * t ^ (2 - 1)) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      WithLp.toLp 2 ![1, 2 * t] := by
    ext i
    fin_cases i <;> simp [EuclideanSpace.single]
  rw [heq]
  exact hd.congr_deriv hval

/-- `parabolaMap : ℝ → EuclideanSpace ℝ (Fin 2)` is `C^∞`. -/
theorem contMDiff_parabolaMap :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ parabolaMap := by
  have heq : parabolaMap = fun s : ℝ ↦
      s • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (s ^ 2) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :=
    funext parabolaMap_eq_basis
  rw [heq]
  exact ((contDiff_id.smul contDiff_const).add
    ((contDiff_id.pow 2).smul contDiff_const)).contMDiff

/-- Concrete coordinate witness: `Osc2.map parabolaMap` sends the standard curve `t ↦ t` at `0`
to the 2-jet `((0, 0), (1, 0), (0, 1))` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem chartCoord_map_parabola_id :
    chartCoord (chartAt (EuclideanSpace ℝ (Fin 2)) (parabolaMap 0))
        (map parabolaMap contMDiff_parabolaMap
          (mkCurve (contMDiffMapMk 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id contMDiff_id))) =
      (WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]) := by
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (n := ∞)
    (parabolaMap 0)
  rw [map_mkCurve, chartCoord_mkCurve he (mem_chart_source _ _)]
  have hcomp_id : (chartAt (EuclideanSpace ℝ (Fin 2)) (parabolaMap 0)).extend
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∘
      ⇑(ContMDiffMap.comp (contMDiffMapMk 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        parabolaMap contMDiff_parabolaMap)
        (contMDiffMapMk 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id contMDiff_id)) = parabolaMap := by
    ext t i
    change ((parabolaMap t).ofLp i) = (parabolaMap t).ofLp i
    rfl
  rw [hcomp_id]
  change (parabolaMap 0, deriv parabolaMap 0, (1 / 2 : ℝ) • iteratedDeriv 2 parabolaMap 0) = _
  have hp0 : parabolaMap 0 = WithLp.toLp 2 ![0, 0] := by
    ext i; fin_cases i <;> simp [parabolaMap]
  have hd1 : deriv parabolaMap 0 = WithLp.toLp 2 ![1, 0] := by
    simpa using (hasDerivAt_parabolaMap 0).deriv
  have hderiv_eq : deriv parabolaMap = fun t : ℝ ↦ WithLp.toLp 2 ![1, 2 * t] :=
    funext fun t ↦ (hasDerivAt_parabolaMap t).deriv
  have hd2 : iteratedDeriv 2 parabolaMap 0 = WithLp.toLp 2 ![0, 2] := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq]
    have heq : (fun t : ℝ ↦ (WithLp.toLp 2 ![1, 2 * t] : EuclideanSpace ℝ (Fin 2))) = fun t ↦
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
          (2 * t) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
      ext t i
      fin_cases i <;> simp [EuclideanSpace.single]
    have hd0 : HasDerivAt (fun t : ℝ ↦
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
          (2 * t) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
        ((0 : EuclideanSpace ℝ (Fin 2)) +
          (((2 : ℝ) * 1) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))) 0 :=
      (hasDerivAt_const (0 : ℝ) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
        (((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).smul_const
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    have hval : (0 : EuclideanSpace ℝ (Fin 2)) +
        (((2 : ℝ) * 1) • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) =
        WithLp.toLp 2 ![0, 2] := by
      ext i
      fin_cases i <;> simp [EuclideanSpace.single]
    rw [heq]
    exact (hd0.congr_deriv hval).deriv
  refine Prod.ext hp0 (Prod.ext hd1 ?_)
  rw [hd2]
  ext i
  fin_cases i <;> simp [PiLp.smul_apply]

/-- Concrete immersion witness: `Osc2.map parabolaMap contMDiff_parabolaMap` is a smooth
immersion with injective `mfderiv` everywhere. -/
theorem isImmersion_map_parabola :
    IsImmersion 𝓘(ℝ, ℝ × ℝ × ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
      ∞ (map parabolaMap contMDiff_parabolaMap) ∧
      ∀ u : Osc2 𝓘(ℝ, ℝ) ℝ, Function.Injective
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ)
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
          (map parabolaMap contMDiff_parabolaMap) u) := by
  have hinj : ∀ t : ℝ, Function.Injective
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) parabolaMap t) := fun t ↦ by
    have hmf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) parabolaMap t =
        fderiv ℝ parabolaMap t := mfderiv_eq_fderiv
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [hmf] at hv
    let r : ℝ := v
    have hder0 : (fderiv ℝ parabolaMap t 1).ofLp 0 = 1 := by
      have hd : fderiv ℝ parabolaMap t 1 = deriv parabolaMap t := rfl
      rw [hd, (hasDerivAt_parabolaMap t).deriv]
      simp
    have hlin : fderiv ℝ parabolaMap t r = r • fderiv ℝ parabolaMap t 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    have hv0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) hv
    change (fderiv ℝ parabolaMap t r).ofLp 0 = 0 at hv0
    rw [hlin, PiLp.smul_apply, smul_eq_mul, hder0, mul_one] at hv0
    exact hv0
  exact ⟨isImmersion_map contMDiff_parabolaMap hinj,
    mfderiv_map_injective contMDiff_parabolaMap hinj⟩

end Osc2

end Witnesses

end PaperLib.Manifold
