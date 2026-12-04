/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.ConalOrder.DifferentialPositivity

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.CompactOpen
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# $C^1$-Stability of Strict Cone Preservation and Planar Flow Witnesses

This module proves that strict cone preservation on a compact subset of a boundaryless
finite-dimensional $C^1$ manifold is an open condition in the $C^1$ topology—expressed both in local
chart coordinates and intrinsically via compact subsets of the tangent bundle—and provides planar
linear flow witnesses on `EuclideanSpace ℝ (Fin 2)` separating strong differential positivity,
differential positivity, and failure of differential positivity.

## Main declarations

* $C^1$-openness and stability of strict cone preservation:
  `Manifold.exists_c1_nhds_strictlyConePreserving`,
  `Manifold.exists_compact_tangentBundle_strictlyConePreserving`,
  `Manifold.eventually_strictlyConePreserving_of_tendsto_tangentMap`,
  `Manifold.eventually_conalSLe_of_tendsto_tangentMap`.
* Planar linear flow witnesses on `EuclideanSpace ℝ (Fin 2)`:
  `Manifold.hyperbolicMixingCLM`, `Manifold.hyperbolicMixingFlow`,
  `Manifold.isStronglyDiffPositive_hyperbolicMixingFlow`,
  `Manifold.conalSLe_hyperbolicMixingFlow_stdBasis`,
  `Manifold.diagonalExpFlow`, `Manifold.isDiffPositive_diagonalExpFlow`,
  `Manifold.not_isStronglyDiffPositive_diagonalExpFlow`,
  `Manifold.planarRotationCLM`, `Manifold.planarRotationFlow`,
  `Manifold.not_isDiffPositive_planarRotationFlow`.
-/

@[expose] public section

open Bundle ContinuousLinearMap Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

namespace Manifold

/-! ### Part 1: $C^1$-openness of strict cone preservation on compact subsets -/

section Stability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Chart-coordinate $C^1$-openness of strict cone preservation on compact sets**: if `K ⊆ M` is
compact and `f : M → M` is `C^1` and strictly cone preserving on `K`, there exist a finite chart
subcover `(t, U)` of `K` and `δ > 0` such that every differentiable map `g : M → M` uniformly
`δ`-close to `f` in chart positions and `inCoordinates` differentials on `K` is also strictly cone
preserving on `K`. -/
theorem exists_c1_nhds_strictlyConePreserving [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [I.Boundaryless] {C : ConeField I M} (hsolid : C.IsPointedSolid) (hC : C.IsContinuous)
    {K : Set M} (hK : IsCompact K) {f : M → M} (hf_cont : ContMDiff I I 1 f)
    (hf_strict : IsStrictlyConePreservingMapOn C f K) :
    ∃ (t : Finset M) (U : M → Set M) (δ : ℝ),
      (∀ z₀ ∈ t, z₀ ∈ K) ∧
      (∀ z₀ ∈ t, IsOpen (U z₀) ∧ z₀ ∈ U z₀ ∧ U z₀ ⊆ (chartAt H z₀).source ∧
        MapsTo f (U z₀) (extChartAt I (f z₀)).source) ∧
      K ⊆ ⋃ z₀ ∈ t, U z₀ ∧ 0 < δ ∧
      ∀ g : M → M, (∀ x ∈ K, MDifferentiableAt I I g x) →
        (∀ z₀ ∈ t, ∀ x ∈ K ∩ U z₀,
          g x ∈ (extChartAt I (f z₀)).source ∧
          dist (extChartAt I (f z₀) (g x)) (extChartAt I (f z₀) (f x)) < δ ∧
          ‖inCoordinates E (TangentSpace I) E (TangentSpace I) z₀ x (f z₀) (g x) (mfderiv I I g x) -
            inCoordinates E (TangentSpace I) E (TangentSpace I) z₀ x (f z₀) (f x)
              (mfderiv I I f x)‖ < δ) →
        IsStrictlyConePreservingMapOn C g K := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · let U : M → Set M := fun z₀ ↦ (chartAt H z₀).source ∩ f ⁻¹' (extChartAt I (f z₀)).source
    have hU_open : ∀ z₀ : M, IsOpen (U z₀) := fun z₀ ↦
      (chartAt H z₀).open_source.inter
        ((isOpen_extChartAt_source (f z₀)).preimage hf_cont.continuous)
    have hz_U : ∀ z₀ : M, z₀ ∈ U z₀ := fun z₀ ↦
      ⟨mem_chart_source H z₀, mem_extChartAt_source (f z₀)⟩
    obtain ⟨t, ht_mem, ht_cover⟩ :=
      hK.elim_nhds_subcover U fun z₀ _ ↦ (hU_open z₀).mem_nhds (hz_U z₀)
    refine ⟨t, U, 1, ht_mem, fun z₀ _ ↦ ⟨hU_open z₀, hz_U z₀, inter_subset_left,
      fun _ hx ↦ hx.2⟩, ht_cover, zero_lt_one, fun g hg _ x hx ↦ ⟨hg x hx, ?_⟩⟩
    have : Subsingleton (TangentSpace I x) := (tangentSpaceCastModel I x).injective.subsingleton
    rintro _ ⟨v, ⟨_, hv0⟩, _⟩
    exact False.elim (hv0 (Subsingleton.elim v 0))
  · have hloc : ∀ z₀ : M, ∃ (U₀ : Set M) (ρ₂ δ_op : ℝ) (W₀ : Set E),
        IsOpen U₀ ∧ z₀ ∈ U₀ ∧ 0 < ρ₂ ∧ 0 < δ_op ∧ U₀ ⊆ (chartAt H z₀).source ∧
        MapsTo f U₀ (extChartAt I (f z₀)).source ∧
        (z₀ ∈ K → ball (extChartAt I (f z₀) (f z₀)) ρ₂ ⊆ (extChartAt I (f z₀)).target ∧
          (∀ z ∈ U₀, dist (extChartAt I (f z₀) (f z)) (extChartAt I (f z₀) (f z₀)) < ρ₂ / 2) ∧
          (∀ z ∈ U₀, ∀ L : E →L[ℝ] E,
            ‖L - inTangentCoordinates I I id f (mfderiv I I f) z₀ z‖ < δ_op →
            ∀ v : E, (trivializationAt E (TangentSpace I) z₀).symmL ℝ z v ∈ C.cone z →
              v ≠ 0 → L v ∈ W₀) ∧
          (∀ q ∈ ball (extChartAt I (f z₀) (f z₀)) ρ₂, ∀ w ∈ W₀,
            (trivializationAt E (TangentSpace I) (f z₀)).symmL ℝ
              ((extChartAt I (f z₀)).symm q) w ∈
              interior (C.cone ((extChartAt I (f z₀)).symm q)))) := fun z₀ ↦ by
      by_cases hz₀ : z₀ ∈ K
      · obtain ⟨U₀, ρ₂, δ_op, W₀, hUo, hzU, hρ₂, hδ_op, _, _, _, hUsrc, hρ₂_tgt, hmaps, hdf_W₀,
            hW₀_int⟩ := exists_local_open_cone_at hsolid hC hf_cont (hf_strict z₀ hz₀).2
        let e₂ := extChartAt I (f z₀)
        let V₂ : Set M := e₂.source ∩ e₂ ⁻¹' ball (e₂ (f z₀)) (ρ₂ / 2)
        have hV₂_open : IsOpen V₂ :=
          (continuousOn_extChartAt (f z₀)).isOpen_inter_preimage (isOpen_extChartAt_source (f z₀))
            isOpen_ball
        refine ⟨U₀ ∩ f ⁻¹' V₂, ρ₂, δ_op, W₀, hUo.inter (hV₂_open.preimage hf_cont.continuous),
          ⟨hzU, mem_extChartAt_source (f z₀), mem_ball_self (half_pos hρ₂)⟩, hρ₂, hδ_op,
          inter_subset_left.trans hUsrc, fun z hz ↦ hz.2.1, fun _ ↦ ⟨hρ₂_tgt,
            fun z hz ↦ mem_ball.mp hz.2.2, fun z hz ↦ hdf_W₀ z hz.1, hW₀_int⟩⟩
      · exact ⟨(chartAt H z₀).source ∩ f ⁻¹' (extChartAt I (f z₀)).source, 1, 1, ∅,
          (chartAt H z₀).open_source.inter
            ((isOpen_extChartAt_source (f z₀)).preimage hf_cont.continuous),
          ⟨mem_chart_source H z₀, mem_extChartAt_source (f z₀)⟩, zero_lt_one, zero_lt_one,
          inter_subset_left, fun _ hz ↦ hz.2, fun h ↦ absurd h hz₀⟩
    choose U ρ₂ δ_op W₀ hU_open hz_U hρ₂ hδ_op hU_src hU_fsrc hK_prop using hloc
    obtain ⟨t, ht_mem, ht_cover⟩ :=
      hK.elim_nhds_subcover U fun z₀ _ ↦ (hU_open z₀).mem_nhds (hz_U z₀)
    let step : M → ℝ := fun z₀ ↦ min (ρ₂ z₀ / 2) (δ_op z₀)
    have hstep_pos : ∀ z₀ : M, 0 < step z₀ := fun z₀ ↦ lt_min (half_pos (hρ₂ z₀)) (hδ_op z₀)
    let δ : ℝ := if hne : t.Nonempty then t.inf' hne step else 1
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      split_ifs with hne
      · exact (Finset.lt_inf'_iff hne).mpr fun z₀ _ ↦ hstep_pos z₀
      · exact zero_lt_one
    refine ⟨t, U, δ, ht_mem, fun z₀ _ ↦ ⟨hU_open z₀, hz_U z₀, hU_src z₀, hU_fsrc z₀⟩,
      ht_cover, hδ_pos, fun g hg hclose x hxK ↦ ⟨hg x hxK, ?_⟩⟩
    obtain ⟨z₀, hz₀_t, hxU⟩ := mem_iUnion₂.mp (ht_cover hxK)
    have hne : t.Nonempty := ⟨z₀, hz₀_t⟩
    have hδ_le : δ ≤ step z₀ := by
      dsimp only [δ]
      split_ifs
      exact Finset.inf'_le step hz₀_t
    obtain ⟨_, hdf_half, hdf_W₀, hW₀_int⟩ := hK_prop z₀ (ht_mem z₀ hz₀_t)
    obtain ⟨hgx_src, hdist_gf, hnorm_L⟩ := hclose z₀ hz₀_t x ⟨hxK, hxU⟩
    let e₂ := extChartAt I (f z₀)
    let tr₁ := trivializationAt E (TangentSpace I) z₀
    let tr₂ := trivializationAt E (TangentSpace I) (f z₀)
    have hgx_ball : e₂ (g x) ∈ ball (e₂ (f z₀)) (ρ₂ z₀) := by
      rw [mem_ball]
      calc dist (e₂ (g x)) (e₂ (f z₀))
          ≤ dist (e₂ (g x)) (e₂ (f x)) + dist (e₂ (f x)) (e₂ (f z₀)) := dist_triangle _ _ _
        _ < δ + ρ₂ z₀ / 2 := add_lt_add hdist_gf (hdf_half x hxU)
        _ ≤ ρ₂ z₀ := by linarith [hδ_le.trans (min_le_left _ _)]
    rintro _ ⟨w, ⟨hw_cone, hw_ne⟩, rfl⟩
    have hx_base : x ∈ tr₁.baseSet := by simpa [tr₁] using hU_src z₀ hxU
    have hgx_base : g x ∈ tr₂.baseSet := by
      have h : g x ∈ (chartAt H (f z₀)).source := (extChartAt_source I (f z₀)) ▸ hgx_src
      simpa [tr₂] using h
    let vE : E := tr₁.continuousLinearMapAt ℝ x w
    have hvE_symm : tr₁.symmL ℝ x vE = w := tr₁.symmL_continuousLinearMapAt hx_base w
    have hvE_ne : vE ≠ 0 := fun h0 ↦ hw_ne (by simpa [h0] using hvE_symm.symm)
    let L_g : E →L[ℝ] E := inCoordinates E (TangentSpace I) E (TangentSpace I) z₀ x (f z₀) (g x)
      (mfderiv I I g x)
    have hLg_W₀ : L_g vE ∈ W₀ z₀ := hdf_W₀ x hxU L_g
      (hnorm_L.trans_le (hδ_le.trans (min_le_right _ _))) vE (hvE_symm.symm ▸ hw_cone) hvE_ne
    have hmem_int := hW₀_int (e₂ (g x)) hgx_ball (L_g vE) hLg_W₀
    rw [e₂.left_inv hgx_src] at hmem_int
    change tr₂.symmL ℝ (g x)
      (tr₂.continuousLinearMapAt ℝ (g x) (mfderiv I I g x (tr₁.symmL ℝ x vE))) ∈
      interior (C.cone (g x)) at hmem_int
    rwa [tr₂.symmL_continuousLinearMapAt hgx_base, hvE_symm] at hmem_int

/-- **Intrinsic `TangentBundle` compact-slice characterization of strict cone preservation**:
for any compact subset `K ⊆ M` on a boundaryless Hausdorff `C^1` manifold, there exists a compact
subset `S ⊆ TangentBundle I M` such that for every map `g : M → M` differentiable on `K`,
`IsStrictlyConePreservingMapOn C g K ↔ MapsTo (tangentMap I I g) S C.interiorTotalSet`. -/
theorem exists_compact_tangentBundle_strictlyConePreserving [FiniteDimensional ℝ E] [T2Space M]
    [IsManifold I 1 M] [I.Boundaryless] {C : ConeField I M} (hsolid : C.IsPointedSolid)
    (hC : C.IsContinuous) {K : Set M} (hK : IsCompact K) :
    ∃ S : Set (TangentBundle I M), IsCompact S ∧
      ∀ g : M → M, (∀ x ∈ K, MDifferentiableAt I I g x) →
        (IsStrictlyConePreservingMapOn C g K ↔ MapsTo (tangentMap I I g) S C.interiorTotalSet) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨∅, isCompact_empty, fun g hg ↦ ⟨fun _ ↦ mapsTo_empty _ _, fun _ x hx ↦ ⟨hg x hx, ?_⟩⟩⟩
    have : Subsingleton (TangentSpace I x) := (tangentSpaceCastModel I x).injective.subsingleton
    rintro _ ⟨v, ⟨_, hv0⟩, _⟩
    exact False.elim (hv0 (Subsingleton.elim v 0))
  · have hrad : ∀ z₀ : M, ∃ r₀ > 0,
        closedBall (extChartAt I z₀ z₀) r₀ ⊆ (extChartAt I z₀).target := fun z₀ ↦ by
      obtain ⟨r₀, hr₀, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
        ((isOpen_extChartAt_target (I := I) z₀).mem_nhds (mem_extChartAt_target (I := I) z₀))
      exact ⟨r₀, hr₀, hsub⟩
    choose r₀ hr₀ hcb_tgt using hrad
    let V : M → Set M := fun z₀ ↦
      (extChartAt I z₀).source ∩ extChartAt I z₀ ⁻¹' ball (extChartAt I z₀ z₀) (r₀ z₀)
    let D : M → Set M := fun z₀ ↦
      (extChartAt I z₀).symm '' closedBall (extChartAt I z₀ z₀) (r₀ z₀)
    have hV_open : ∀ z₀ : M, IsOpen (V z₀) := fun z₀ ↦
      (continuousOn_extChartAt z₀).isOpen_inter_preimage (isOpen_extChartAt_source z₀) isOpen_ball
    have hD_compact : ∀ z₀ : M, IsCompact (D z₀) := fun z₀ ↦
      (isCompact_closedBall _ _).image_of_continuousOn
        ((continuousOn_extChartAt_symm z₀).mono (hcb_tgt z₀))
    have hV_sub_D : ∀ z₀ : M, V z₀ ⊆ D z₀ := fun z₀ x hx ↦
      ⟨extChartAt I z₀ x, ball_subset_closedBall hx.2, (extChartAt I z₀).left_inv hx.1⟩
    have hD_base : ∀ z₀ : M, D z₀ ⊆ (trivializationAt E (TangentSpace I) z₀).baseSet := by
      rintro z₀ _ ⟨p, hp, rfl⟩
      simpa using (extChartAt I z₀).map_target (hcb_tgt z₀ hp)
    obtain ⟨t, -, ht_cover⟩ := hK.elim_nhds_subcover V fun z₀ _ ↦
      (hV_open z₀).mem_nhds ⟨mem_extChartAt_source z₀, mem_ball_self (hr₀ z₀)⟩
    let S_piece : M → Set (TangentBundle I M) := fun z₀ ↦
      ((trivializationAt E (TangentSpace I) z₀).toOpenPartialHomeomorph.symm ''
        ((K ∩ D z₀) ×ˢ sphere (0 : E) 1)) ∩ C.totalSet
    have hSp_compact : ∀ z₀ : M, IsCompact (S_piece z₀) := fun z₀ ↦ by
      let tr := trivializationAt E (TangentSpace I) z₀
      have hprod_cpt : IsCompact ((K ∩ D z₀) ×ˢ sphere (0 : E) 1) :=
        (hK.inter_right (hD_compact z₀).isClosed).prod (isCompact_sphere (0 : E) 1)
      have hprod_tgt : (K ∩ D z₀) ×ˢ sphere (0 : E) 1 ⊆ tr.target := fun q hq ↦
        tr.mem_target.mpr (hD_base z₀ hq.1.2)
      exact (hprod_cpt.image_of_continuousOn
        (tr.toOpenPartialHomeomorph.continuousOn_symm.mono hprod_tgt)).inter_right
        hC.isUpperSemicontinuous
    let S : Set (TangentBundle I M) := ⋃ z₀ ∈ t, S_piece z₀
    refine ⟨S, t.finite_toSet.isCompact_biUnion fun z₀ _ ↦ hSp_compact z₀, fun g hg ↦ ⟨?_, ?_⟩⟩
    · intro hstrict p hpS
      obtain ⟨z₀, -, ⟨⟨x, v⟩, ⟨⟨hxK, hxD⟩, hvsph⟩, rfl⟩, hp_cone⟩ := mem_iUnion₂.mp hpS
      let tr := trivializationAt E (TangentSpace I) z₀
      have hbase : x ∈ tr.baseSet := hD_base z₀ hxD
      have hp_eq : tr.toOpenPartialHomeomorph.symm (x, v) = ⟨x, tr.symmL ℝ x v⟩ := by
        rw [← tr.mk_symm hbase v, ← tr.symmL_apply (R := ℝ) hbase]
      rw [hp_eq] at hp_cone ⊢
      have hv_ne : v ≠ 0 := by rintro rfl; simp at hvsph
      have htrv_ne : tr.symmL ℝ x v ≠ 0 := fun h0 ↦
        hv_ne (by simpa [h0] using (tr.continuousLinearMapAt_symmL (R := ℝ) hbase v).symm)
      exact (hstrict x hxK).2 ⟨tr.symmL ℝ x v, ⟨hp_cone, htrv_ne⟩, rfl⟩
    · intro hmaps x hxK
      refine ⟨hg x hxK, ?_⟩
      rintro _ ⟨w, ⟨hw_cone, hw_ne⟩, rfl⟩
      obtain ⟨z₀, hz₀_t, hxV⟩ := mem_iUnion₂.mp (ht_cover hxK)
      let tr := trivializationAt E (TangentSpace I) z₀
      have hxD : x ∈ D z₀ := hV_sub_D z₀ hxV
      have hbase : x ∈ tr.baseSet := hD_base z₀ hxD
      let uE : E := tr.continuousLinearMapAt ℝ x w
      have huE_symm : tr.symmL ℝ x uE = w := tr.symmL_continuousLinearMapAt hbase w
      have huE_pos : 0 < ‖uE‖ := norm_pos_iff.mpr fun h0 ↦ hw_ne (by simpa [h0] using huE_symm.symm)
      let v : E := ‖uE‖⁻¹ • uE
      have hv_sph : v ∈ sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr huE_pos),
          inv_mul_cancel₀ huE_pos.ne']
      have hp_eq : tr.toOpenPartialHomeomorph.symm (x, v) = ⟨x, ‖uE‖⁻¹ • w⟩ := by
        rw [← tr.mk_symm hbase v, ← tr.symmL_apply (R := ℝ) hbase, map_smul, huE_symm]
      have hp_mem : (⟨x, ‖uE‖⁻¹ • w⟩ : TangentBundle I M) ∈ S := mem_iUnion₂.mpr ⟨z₀, hz₀_t,
        hp_eq ▸ ⟨⟨(x, v), ⟨⟨hxK, hxD⟩, hv_sph⟩, rfl⟩,
          by rw [hp_eq]; exact (hsolid x).1.smul_mem (inv_nonneg.mpr huE_pos.le) hw_cone⟩⟩
      have himg : mfderiv I I g x (‖uE‖⁻¹ • w) ∈ interior (C.cone (g x)) := hmaps hp_mem
      simpa [map_smul, smul_inv_smul₀ huE_pos.ne'] using
        (hsolid (g x)).smul_mem_interior huE_pos himg

/-- **Uniform $C^1$-convergence stability of strict cone preservation**: if `g_i` are `C^1` maps
whose `tangentMap`s converge to `tangentMap I I f` in the compact-open topology on
`C(TangentBundle I M, TangentBundle I M)`, and `f` is `C^1` and strictly cone preserving on a
compact set `K ⊆ M`, then eventually `g_i` is strictly cone preserving on `K`. -/
theorem eventually_strictlyConePreserving_of_tendsto_tangentMap [FiniteDimensional ℝ E] [T2Space M]
    [IsManifold I 1 M] [I.Boundaryless] {C : ConeField I M} (hsolid : C.IsPointedSolid)
    (hC : C.IsContinuous) {K : Set M} (hK : IsCompact K) {f : M → M}
    (hf_cont : ContMDiff I I 1 f) (hf_strict : IsStrictlyConePreservingMapOn C f K)
    {ι : Type*} {l : Filter ι} {g : ι → M → M} (hg_cont : ∀ i : ι, ContMDiff I I 1 (g i))
    (htend : Tendsto
      (fun i : ι ↦ (⟨tangentMap I I (g i), (hg_cont i).continuous_tangentMap le_rfl⟩ :
        C(TangentBundle I M, TangentBundle I M))) l
      (𝓝 ⟨tangentMap I I f, hf_cont.continuous_tangentMap le_rfl⟩)) :
    ∀ᶠ i : ι in l, IsStrictlyConePreservingMapOn C (g i) K := by
  obtain ⟨S, hS_cpt, hS_iff⟩ :=
    exists_compact_tangentBundle_strictlyConePreserving hsolid hC hK
  have hf_maps : MapsTo (tangentMap I I f) S C.interiorTotalSet :=
    (hS_iff f fun x _ ↦ hf_cont.mdifferentiable one_ne_zero x).mp hf_strict
  have hev := htend.eventually (ContinuousMap.eventually_mapsTo hS_cpt hC.isLowerSemicontinuous
    hf_maps)
  exact hev.mono fun i hi ↦
    (hS_iff (g i) fun x _ ↦ (hg_cont i).mdifferentiable one_ne_zero x).mpr hi

/-- On a compact boundaryless manifold `M`, if injective `C^1` maps `g_i` (in particular `C^1`
diffeomorphisms) converge to a strictly cone-preserving `C^1` map `f` in the compact-open topology
on `C(TangentBundle I M, TangentBundle I M)`, then eventually `g_i` is strictly cone preserving and
maps `ConalLt C x y` into `ConalSLe C (g_i x) (g_i y)`. -/
theorem eventually_conalSLe_of_tendsto_tangentMap [FiniteDimensional ℝ E] [T2Space M]
    [CompactSpace M] [IsManifold I 1 M] [I.Boundaryless] {C : ConeField I M}
    (hsolid : C.IsPointedSolid) (hC : C.IsContinuous) {f : M → M}
    (hf_cont : ContMDiff I I 1 f) (hf_strict : IsStrictlyConePreservingMap C f)
    {ι : Type*} {l : Filter ι} {g : ι → M → M} (hg_cont : ∀ i : ι, ContMDiff I I 1 (g i))
    (hg_inj : ∀ i : ι, Injective (g i))
    (htend : Tendsto
      (fun i : ι ↦ (⟨tangentMap I I (g i), (hg_cont i).continuous_tangentMap le_rfl⟩ :
        C(TangentBundle I M, TangentBundle I M))) l
      (𝓝 ⟨tangentMap I I f, hf_cont.continuous_tangentMap le_rfl⟩)) :
    ∀ᶠ i : ι in l, IsStrictlyConePreservingMap C (g i) ∧
      ∀ ⦃x y : M⦄, ConalLt C x y → ConalSLe C (g i x) (g i y) := by
  have hev := eventually_strictlyConePreserving_of_tendsto_tangentMap hsolid hC isCompact_univ
    hf_cont (hf_strict.isStrictlyConePreservingMapOn univ) hg_cont htend
  refine hev.mono fun i hi ↦ ?_
  have hi' : IsStrictlyConePreservingMap C (g i) := isStrictlyConePreservingMapOn_univ_iff.mp hi
  exact ⟨hi', fun _ _ hxy ↦ hi'.conalSLe_map_of_injective hsolid hC (hg_cont i) (hg_inj i) hxy⟩

end Stability

/-! ### Part 2: Planar linear flow witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarWitnesses

/-- The linear operator `e^{t A}` on `EuclideanSpace ℝ (Fin 2)` generated by the off-diagonal
matrix `A = [[0, 1], [1, 0]]`, acting by `(x₀, x₁) ↦ (cosh t · x₀ + sinh t · x₁,
sinh t · x₀ + cosh t · x₁)`. -/
noncomputable def hyperbolicMixingCLM (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm
        ![Real.cosh t * x 0 + Real.sinh t * x 1, Real.sinh t * x 0 + Real.cosh t * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }

@[simp]
theorem hyperbolicMixingCLM_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    hyperbolicMixingCLM t x = (WithLp.equiv 2 (Fin 2 → ℝ)).symm
      ![Real.cosh t * x 0 + Real.sinh t * x 1, Real.sinh t * x 0 + Real.cosh t * x 1] := rfl

/-- Positive witness: the smooth hyperbolic mixing linear flow on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def hyperbolicMixingFlow : Flow ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun t x := hyperbolicMixingCLM t x
  cont' := by
    refine (PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact ((Real.continuous_cosh.comp continuous_fst).mul
          ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp continuous_snd)).add
        ((Real.continuous_sinh.comp continuous_fst).mul
          ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp continuous_snd))
    · exact ((Real.continuous_sinh.comp continuous_fst).mul
          ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp continuous_snd)).add
        ((Real.continuous_cosh.comp continuous_fst).mul
          ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp continuous_snd))
  map_zero' x := by ext i; fin_cases i <;> simp
  map_add' s t x := by
    ext i; fin_cases i <;> simp [Real.cosh_add, Real.sinh_add] <;> ring

@[simp]
theorem hyperbolicMixingFlow_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    hyperbolicMixingFlow t x = (WithLp.equiv 2 (Fin 2 → ℝ)).symm
      ![Real.cosh t * x 0 + Real.sinh t * x 1, Real.sinh t * x 0 + Real.cosh t * x 1] := rfl

private lemma fromTangentSpace_mfderiv_clm
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    NormedSpace.fromTangentSpace (L x)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) L x v) =
      L (NormedSpace.fromTangentSpace x v) := by
  rw [mfderiv_eq_fderiv]
  simp [ContinuousLinearMap.fderiv]

/-- `hyperbolicMixingFlow` is strongly differentially positive with respect to
`nonnegOrthantConeField`. -/
theorem isStronglyDiffPositive_hyperbolicMixingFlow :
    IsStronglyDiffPositive nonnegOrthantConeField hyperbolicMixingFlow := by
  refine IsStronglyDiffPositive.of_forall_pos isPointedSolid_nonnegOrthantConeField
    (fun x ↦ congrFun hyperbolicMixingFlow.map_zero x) fun t ht x ↦
    ⟨(hyperbolicMixingCLM t).contDiff.contMDiff.mdifferentiable one_ne_zero x, ?_⟩
  rintro _ ⟨v, ⟨hv_cone, hv_ne⟩, rfl⟩
  change NormedSpace.fromTangentSpace (hyperbolicMixingCLM t x)
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (hyperbolicMixingCLM t) x v) ∈ interior nonnegOrthantCone
  rw [fromTangentSpace_mfderiv_clm, interior_nonnegOrthantCone]
  let v' : EuclideanSpace ℝ (Fin 2) := NormedSpace.fromTangentSpace x v
  have hv_cone' : ∀ i : Fin 2, 0 ≤ v' i := by
    change NormedSpace.fromTangentSpace x v ∈ nonnegOrthantCone at hv_cone
    exact hv_cone
  have hv_ne' : v' ≠ 0 := fun h0 ↦
    hv_ne ((NormedSpace.fromTangentSpace x).injective (h0.trans (map_zero _).symm))
  have hv0 : 0 ≤ v' 0 := hv_cone' 0
  have hv1 : 0 ≤ v' 1 := hv_cone' 1
  have hsum_pos : 0 < v' 0 + v' 1 := by
    by_contra hle
    refine hv_ne' ?_
    have h0 : v' 0 = 0 := by linarith
    have h1 : v' 1 = 0 := by linarith
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1
  have hsinh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hcosh_gt : Real.sinh t < Real.cosh t := by
    linarith [Real.cosh_sub_sinh t, Real.exp_pos (-t)]
  intro i
  fin_cases i <;> simp <;> nlinarith

/-- Active smoothing witness: `(0, 0) < (1, 0)` on the boundary of `nonnegOrthantCone` is mapped by
`hyperbolicMixingFlow t` into `ConalSLe` for every `t > 0`. -/
theorem conalSLe_hyperbolicMixingFlow_stdBasis {t : ℝ} (ht : 0 < t) :
    ConalSLe nonnegOrthantConeField (hyperbolicMixingFlow t 0)
      (hyperbolicMixingFlow t ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0])) := by
  refine isStronglyDiffPositive_hyperbolicMixingFlow.conalSLe_flow
    isPointedSolid_nonnegOrthantConeField isContinuous_nonnegOrthantConeField
    (fun s _ ↦ (hyperbolicMixingCLM s).contDiff.contMDiff) ⟨?_, ?_⟩ ht
  · rw [conalLe_nonnegOrthantConeField_iff]
    intro i; fin_cases i <;> simp
  · intro heq
    simpa using (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq).symm

/-- Negative witness 1 (differentially positive, NOT strongly differentially positive): the
isotropic exponential scaling flow `(t, x) ↦ exp t • x` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def diagonalExpFlow : Flow ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun t x := Real.exp t • x
  cont' := (Real.continuous_exp.comp continuous_fst).smul continuous_snd
  map_zero' x := by simp
  map_add' s t x := by rw [Real.exp_add, mul_smul]

@[simp]
theorem diagonalExpFlow_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diagonalExpFlow t x = Real.exp t • x := rfl

/-- `diagonalExpFlow` is differentially positive with respect to `nonnegOrthantConeField`. -/
theorem isDiffPositive_diagonalExpFlow :
    IsDiffPositive nonnegOrthantConeField diagonalExpFlow := fun t _ x ↦ by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Real.exp t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have heq : (diagonalExpFlow t : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = L := rfl
  rw [heq]
  refine ⟨L.contDiff.contMDiff.mdifferentiable one_ne_zero x, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  change NormedSpace.fromTangentSpace (L x)
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) L x v) ∈
    nonnegOrthantCone
  rw [fromTangentSpace_mfderiv_clm, mem_nonnegOrthantCone_iff]
  change NormedSpace.fromTangentSpace x v ∈ nonnegOrthantCone at hv
  exact fun i ↦ mul_nonneg (Real.exp_pos t).le (hv i)

/-- `diagonalExpFlow` is NOT strongly differentially positive with respect to
`nonnegOrthantConeField`. -/
theorem not_isStronglyDiffPositive_diagonalExpFlow :
    ¬ IsStronglyDiffPositive nonnegOrthantConeField diagonalExpFlow := fun h ↦ by
  let e₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  let v₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 2)) :=
    (NormedSpace.fromTangentSpace (0 : EuclideanSpace ℝ (Fin 2))).symm e₀
  have hv₀_cone : v₀ ∈ nonnegOrthantConeField.cone (0 : EuclideanSpace ℝ (Fin 2)) := by
    change e₀ ∈ nonnegOrthantCone
    intro i; fin_cases i <;> simp [e₀]
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have h0' := congrArg (NormedSpace.fromTangentSpace (0 : EuclideanSpace ℝ (Fin 2))) h0
    simp only [v₀, ContinuousLinearEquiv.apply_symm_apply, map_zero] at h0'
    simpa [e₀] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0'
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Real.exp 1 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hstrict := (h.isStrictlyConePreservingMap zero_lt_one).mfderiv_mem_interior
    (x := 0) hv₀_cone hv₀_ne
  change NormedSpace.fromTangentSpace (L 0)
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) L 0 v₀) ∈
    interior nonnegOrthantCone at hstrict
  rw [fromTangentSpace_mfderiv_clm, interior_nonnegOrthantCone] at hstrict
  have h1 := hstrict 1
  simp only [v₀, ContinuousLinearEquiv.apply_symm_apply] at h1
  change 0 < (L e₀) 1 at h1
  simp [L, e₀] at h1

/-- Linear rotation operator on `EuclideanSpace ℝ (Fin 2)` by angle `t`. -/
noncomputable def planarRotationCLM (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm
        ![Real.cos t * x 0 - Real.sin t * x 1, Real.sin t * x 0 + Real.cos t * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }

@[simp]
theorem planarRotationCLM_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarRotationCLM t x = (WithLp.equiv 2 (Fin 2 → ℝ)).symm
      ![Real.cos t * x 0 - Real.sin t * x 1, Real.sin t * x 0 + Real.cos t * x 1] := rfl

/-- Negative witness 2 (smooth flow failing differential positivity): planar rotation flow. -/
noncomputable def planarRotationFlow : Flow ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun t x := planarRotationCLM t x
  cont' := by
    refine (PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact ((Real.continuous_cos.comp continuous_fst).mul
          ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp continuous_snd)).sub
        ((Real.continuous_sin.comp continuous_fst).mul
          ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp continuous_snd))
    · exact ((Real.continuous_sin.comp continuous_fst).mul
          ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp continuous_snd)).add
        ((Real.continuous_cos.comp continuous_fst).mul
          ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp continuous_snd))
  map_zero' x := by ext i; fin_cases i <;> simp
  map_add' s t x := by
    ext i; fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring

@[simp]
theorem planarRotationFlow_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarRotationFlow t x = (WithLp.equiv 2 (Fin 2 → ℝ)).symm
      ![Real.cos t * x 0 - Real.sin t * x 1, Real.sin t * x 0 + Real.cos t * x 1] := rfl

/-- `planarRotationFlow` is NOT differentially positive with respect to `nonnegOrthantConeField`. -/
theorem not_isDiffPositive_planarRotationFlow :
    ¬ IsDiffPositive nonnegOrthantConeField planarRotationFlow := fun h ↦ by
  let e₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  let v₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 2)) :=
    (NormedSpace.fromTangentSpace (0 : EuclideanSpace ℝ (Fin 2))).symm e₀
  have hv₀_cone : v₀ ∈ nonnegOrthantConeField.cone (0 : EuclideanSpace ℝ (Fin 2)) := by
    change e₀ ∈ nonnegOrthantCone
    intro i; fin_cases i <;> simp [e₀]
  have hmem := (h Real.pi Real.pi_pos.le).mfderiv_mem (x := 0) hv₀_cone
  change NormedSpace.fromTangentSpace (planarRotationCLM Real.pi 0)
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (planarRotationCLM Real.pi) 0 v₀) ∈ nonnegOrthantCone at hmem
  rw [fromTangentSpace_mfderiv_clm, mem_nonnegOrthantCone_iff] at hmem
  have h0 := hmem 0
  simp only [v₀, ContinuousLinearEquiv.apply_symm_apply] at h0
  change 0 ≤ (planarRotationCLM Real.pi e₀) 0 at h0
  simp [e₀] at h0
  linarith

end PlanarWitnesses

end Manifold

end
