/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.ParametrixOffDiag

/-!
# Uniform Approximate Identity for the Heat Parametrix

Proves that `∫ z, parametrix C N t x z (α z) ∂riemannianVolume 𝓘(ℝ, E) M → α x` uniformly on `M`
as `t → 0⁺` for every continuous `2k`-form `α`.
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators Nat

namespace TauCeti

open PaperLib (NormalFramePatch)

section ApproxIdentity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

private theorem localParametrixPoly_zero_diag (C : NormalFrameCover hdim o)
    (i : Fin C.numPatches) (N : ℕ) (u : EuclideanSpace ℝ (Fin (4 * k))) :
    localParametrixPoly C i N 0 (u, 0) = ContinuousLinearMap.id ℝ (ExteriorSpace (4 * k)) := by
  rw [localParametrixPoly_def,
    (C.cutoff i).one_of_mem_closedBall (Metric.mem_closedBall_self (C.cutoff i).rIn_pos.le),
    one_smul, Finset.sum_range_succ']
  have hzero : ∑ m ∈ Finset.range N, ((0 : ℝ) ^ (m + 1)) •
      (C.patch i).transportCoeffCoord (m + 1) (u, 0) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by rw [zero_pow (Nat.succ_ne_zero m), zero_smul]
  rw [hzero, zero_add, pow_zero, one_smul, NormalFramePatch.transportCoeffCoord_zero]
  rfl

private theorem radialMat_diag_eq_one (P : NormalFramePatch hdim o)
    {y : M} (hy : y ∈ P.baseSet) :
    P.radialMat (P.chartToV y, 0) = fun b a ↦ if b = a then (1 : ℝ) else 0 := by
  funext b a
  have h0 : (0 : EuclideanSpace ℝ (Fin (4 * k))) ∈ Metric.ball 0 P.radius :=
    Metric.mem_ball_self P.radius_pos
  have hm := P.radialMat_eq y hy 0 h0 b a
  dsimp only at hm
  change P.radialMat (P.chartToV y, 0) b a = _ at hm
  rw [frameOrthonormalBasis_eq_frameBasisAt P] at hm
  let e_y := P.frameBasisAt (P.baseSet_subset_frameSet hy)
  let q0 := riemannianExp 𝓘(ℝ, E) M y (e_y.repr.symm 0)
  change P.radialMat (P.chartToV y, 0) b a =
    ⟪P.frame b q0, radialParallelFrame (P.normalDomain y hy) e_y a q0⟫_ℝ at hm
  have hq0 : q0 = y := by simp only [q0, map_zero, riemannianExp_zero]
  rw [hq0, radialParallelFrame_self] at hm
  rw [hm, ← P.frameBasisAt_apply (P.baseSet_subset_frameSet hy) b]
  exact orthonormal_iff_ite.mp e_y.orthonormal b a

private theorem exists_approx_id_parametrixTerm_loc [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (C : NormalFrameCover hdim o) (i : Fin C.numPatches) (N : ℕ)
    {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)} {ε Mα : ℝ} (hε : 0 < ε) (hMα_nn : 0 ≤ Mα)
    (hMα_le : ∀ z : M, formNorm (TangentSpace 𝓘(ℝ, E) z) (2 * k) (α z) ≤ Mα)
    (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) (x₀ : M) :
    ∃ W : Set M, IsOpen W ∧ x₀ ∈ W ∧ ∃ δ₀ > 0,
      ∀ t ∈ Set.Ioo (0 : ℝ) δ₀, ∀ x ∈ W,
        formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          ((∫ z, parametrixTerm C i N t x z (α z) ∂riemannianVolume 𝓘(ℝ, E) M) -
            C.pou i x • α x) < ε := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  let P := C.patch i
  let V := EuclideanSpace ℝ (Fin (4 * k))
  let volM : ℝ := (riemannianVolume 𝓘(ℝ, E) M Set.univ).toReal
  by_cases hx₀_base : x₀ ∈ P.baseSet
  · let u₀ := P.chartToV x₀
    have hu₀_base : u₀ ∈ P.baseCoord := P.chartToV_mem_baseCoord hx₀_base
    have hu₀_fr : u₀ ∈ P.frameCoord :=
      P.chartToV_mem_frameCoord (P.baseSet_subset_frameSet hx₀_base)
    obtain ⟨L⟩ := exists_localLogInv P P hu₀_fr hu₀_base rfl
    have hcb_sub : Metric.closedBall u₀ L.uRad ⊆ P.frameCoord :=
      (Metric.closedBall_subset_ball (by linarith [L.uRad_pos])).trans L.ball_u_subset
    let W : Set M := P.chartFromV '' Metric.ball u₀ L.uRad
    have hW_open : IsOpen W := isOpen_chartFromV_image_ball P
      (Metric.ball_subset_closedBall.trans hcb_sub)
    have hx₀_W : x₀ ∈ W :=
      ⟨u₀, Metric.mem_ball_self L.uRad_pos,
        P.chartFromV_chartToV (P.baseSet_subset_frameSet hx₀_base)⟩
    -- Far piece off-diagonal bound on `Uhalfᶜ`.
    let Uhalf : Set M := P.frameSet ∩ P.chartToV ⁻¹' Metric.ball u₀ (L.vRad / 2)
    have hUhalf_open : IsOpen Uhalf :=
      P.contMDiffOn_chartToV.continuousOn.isOpen_inter_preimage
        P.isOpen_frameSet Metric.isOpen_ball
    have hdisj : Disjoint (P.chartFromV '' Metric.closedBall u₀ L.uRad) Uhalfᶜ := by
      rw [Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ hnot
      exact hnot ⟨P.baseSet_subset_frameSet (L.diag_mem_ball u hu).1, (L.diag_mem_ball u hu).2⟩
    obtain ⟨Bfar, hBfar_nn, hBfar_le⟩ :=
      exists_bound_hsNorm_parametrixTerm_offDiag C i N one_pos P
        (isCompact_closedBall u₀ L.uRad) hcb_sub hUhalf_open.isClosed_compl hdisj
    -- Define continuous `G : ℝ × V × V → ExteriorSpace (4 * k)` on
    -- `[0, 1] × closedBall u₀ L.uRad × closedBall 0 (L.ξRad / 2)`.
    let B_tgt : Set (V × V) := Metric.ball u₀ (2 * L.uRad) ×ˢ Metric.ball 0 L.ξRad
    let G : ℝ × V × V → ExteriorSpace (4 * k) := fun p ↦
      let t := p.1; let u := p.2.1; let ξ := p.2.2
      (L.jac (u, ξ) * P.chartVolDensity (L.ψ (u, ξ)) * L.bump (L.ψ (u, ξ)) *
        C.pou i (P.chartFromV (L.ψ (u, ξ))) *
        (Real.sqrt (P.jacobianCoord (L.ψ (u, ξ), ξ)))⁻¹) •
        extDegProj (4 * k) (2 * k)
          ((extMatrixAction (4 * k) (P.radialMat (L.ψ (u, ξ), ξ))).comp
            (localParametrixPoly C i N t (L.ψ (u, ξ), ξ))
            (formToExtFrame P.frame (2 * k) α (P.chartFromV (L.ψ (u, ξ)))))
    have hpair_maps : MapsTo (fun q : V × V ↦ (L.ψ q, q.2)) B_tgt P.paramDom := fun q hq ↦ by
      refine ⟨L.ψ_mem_baseCoord q hq, ?_⟩
      have hq2 : ‖q.2‖ < L.ξRad := by simpa [Metric.mem_ball, dist_zero_right] using hq.2
      rw [Metric.mem_ball, dist_zero_right]
      linarith [L.ξRad_lt_radius, P.radius_pos]
    have hG_cont : ContinuousOn G (Set.univ ×ˢ B_tgt) := by
      have hψ_c : ContinuousOn (fun p : ℝ × V × V ↦ L.ψ p.2) (Set.univ ×ˢ B_tgt) :=
        L.contDiffOn_ψ.continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2
      have hcf_c : ContinuousOn (fun p : ℝ × V × V ↦ P.chartFromV (L.ψ p.2))
          (Set.univ ×ˢ B_tgt) :=
        P.contMDiffOn_chartFromV.continuousOn.comp hψ_c fun _ hp ↦ L.ψ_mem_baseCoord _ hp.2
      have hpair_c : ContinuousOn (fun p : ℝ × V × V ↦ (L.ψ p.2, p.2.2)) (Set.univ ×ˢ B_tgt) :=
        hψ_c.prodMk (continuous_snd.continuousOn.comp continuousOn_snd (Set.mapsTo_univ _ _))
      have hvol_c : ContinuousOn (fun p : ℝ × V × V ↦ P.chartVolDensity (L.ψ p.2))
          (Set.univ ×ˢ B_tgt) :=
        P.contDiffOn_chartVolDensity.continuousOn.comp hψ_c fun _ hp ↦ by
          have hv := L.ψ_mem_baseCoord _ hp.2
          exact P.chartToV_chartFromV hv ▸
            P.chartToV_mem_frameCoord (P.baseSet_subset_frameSet (P.chartFromV_mem_baseSet hv))
      have hjac_inv_c : ContinuousOn (fun p : ℝ × V × V ↦
          (Real.sqrt (P.jacobianCoord (L.ψ p.2, p.2.2)))⁻¹) (Set.univ ×ˢ B_tgt) :=
        (Real.continuous_sqrt.comp_continuousOn
          (P.contDiffOn_jacobianCoord.continuousOn.comp hpair_c fun _ hp ↦ hpair_maps hp.2)).inv₀
            fun _ hp ↦ (Real.sqrt_pos.mpr (P.jacobianCoord_pos (hpair_maps hp.2))).ne'
      have hsc_c : ContinuousOn (fun p : ℝ × V × V ↦
          L.jac p.2 * P.chartVolDensity (L.ψ p.2) * L.bump (L.ψ p.2) *
            C.pou i (P.chartFromV (L.ψ p.2)) *
            (Real.sqrt (P.jacobianCoord (L.ψ p.2, p.2.2)))⁻¹) (Set.univ ×ˢ B_tgt) :=
        ((((L.contDiffOn_jac.continuousOn.comp continuousOn_snd
          (fun _ (hp : _ ∈ Set.univ ×ˢ B_tgt) ↦ hp.2)).mul hvol_c).mul
          (L.bump.continuous.comp_continuousOn hψ_c)).mul
            ((C.pou i).2.continuous.comp_continuousOn hcf_c)).mul hjac_inv_c
      have hrad_c : ContinuousOn (fun p : ℝ × V × V ↦
          extMatrixAction (4 * k) (P.radialMat (L.ψ p.2, p.2.2))) (Set.univ ×ˢ B_tgt) := by
        have hr : ContDiffOn ℝ ∞ P.radialMat P.paramDom := P.contDiffOn_radialMat
        exact ((contDiff_extMatrixAction (4 * k)).comp_contDiffOn hr).continuousOn.comp
          hpair_c fun _ hp ↦ hpair_maps hp.2
      have hpoly_c : ContinuousOn (fun p : ℝ × V × V ↦
          localParametrixPoly C i N p.1 (L.ψ p.2, p.2.2)) (Set.univ ×ˢ B_tgt) := by
        have hEq : (fun p : ℝ × V × V ↦ localParametrixPoly C i N p.1 (L.ψ p.2, p.2.2)) =
            fun p ↦ C.cutoff i p.2.2 • ∑ m ∈ Finset.range (N + 1),
              (p.1 ^ m) • P.transportCoeffCoord m (L.ψ p.2, p.2.2) :=
          funext fun p ↦ localParametrixPoly_def C i N p.1 _
        rw [hEq]
        exact ((C.cutoff i).continuous.comp_continuousOn
          (continuous_snd.continuousOn.comp continuousOn_snd (Set.mapsTo_univ _ _))).smul
          (continuousOn_finsetSum _ fun m _ ↦
            (continuousOn_fst.pow m).smul
              ((P.contDiffOn_transportCoeffCoord m).continuousOn.comp hpair_c
                fun _ hp ↦ hpair_maps hp.2))
      have hα_c : ContinuousOn (fun p : ℝ × V × V ↦
          formToExtFrame P.frame (2 * k) α (P.chartFromV (L.ψ p.2))) (Set.univ ×ˢ B_tgt) :=
        (continuousOn_formToExtFrame_of_isSmoothForm P hα).comp hcf_c fun _ hp ↦
          P.baseSet_subset_frameSet (P.chartFromV_mem_baseSet (L.ψ_mem_baseCoord _ hp.2))
      exact hsc_c.smul ((extDegProj (4 * k) (2 * k)).continuous.comp_continuousOn
        ((hrad_c.clm_comp hpoly_c).clm_apply hα_c))
    -- Compact domain `K_G := [0, 1] × closedBall u₀ L.uRad × closedBall 0 (L.ξRad / 2)`.
    let K_G : Set (ℝ × V × V) :=
      Set.Icc (0 : ℝ) 1 ×ˢ (Metric.closedBall u₀ L.uRad ×ˢ Metric.closedBall 0 (L.ξRad / 2))
    have hK_G_comp : IsCompact K_G :=
      isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    have hK_G_sub : K_G ⊆ Set.univ ×ˢ B_tgt :=
      Set.prod_mono (subset_univ _)
        (Set.prod_mono (Metric.closedBall_subset_ball (by linarith [L.uRad_pos]))
          (Metric.closedBall_subset_ball (by linarith [L.ξRad_pos])))
    obtain ⟨M_G0, hM_G0⟩ := hK_G_comp.exists_bound_of_continuousOn (hG_cont.mono hK_G_sub)
    let M_G : ℝ := max M_G0 0
    have hM_G_nn : 0 ≤ M_G := le_max_right _ _
    have hM_G_le : ∀ p ∈ K_G, ‖G p‖ ≤ M_G := fun p hp ↦ (hM_G0 p hp).trans (le_max_left _ _)
    -- Exact diagonal value
    -- `G (0, u, 0) = C.pou i (P.chartFromV u) • formToExtFrame P.frame (2k) α (P.chartFromV u)`.
    have hG_diag : ∀ u ∈ Metric.closedBall u₀ L.uRad,
        G (0, u, 0) = C.pou i (P.chartFromV u) •
          formToExtFrame P.frame (2 * k) α (P.chartFromV u) := fun u hu ↦ by
      have hψ0 : L.ψ (u, 0) = u := by
        rw [L.ψ_zero u hu, P.chartToV_chartFromV_of_frameCoord (hcb_sub hu)]
      have hvol_jac : L.jac (u, 0) * P.chartVolDensity (L.ψ (u, 0)) = 1 := by
        rw [mul_comm]; exact L.chartVolDensity_mul_jac_zero u hu
      have hbump1 : L.bump (L.ψ (u, 0)) = 1 := by
        rw [hψ0]
        have hmem := (L.diag_mem_ball u hu).2
        rw [P.chartToV_chartFromV_of_frameCoord (hcb_sub hu)] at hmem
        exact L.bump.one_of_mem_closedBall (by
          rw [L.bump_rIn]; exact Metric.ball_subset_closedBall hmem)
      have hx_base : P.chartFromV u ∈ P.baseSet := (L.diag_mem_ball u hu).1
      have hjac0 : P.jacobianCoord (u, 0) = 1 := by
        have h1 := P.jacobianCoord_zero hx_base
        rwa [P.chartToV_chartFromV_of_frameCoord (hcb_sub hu)] at h1
      have hrad0 : P.radialMat (u, 0) = fun b a ↦ if b = a then (1 : ℝ) else 0 := by
        have h1 := radialMat_diag_eq_one P hx_base
        rwa [P.chartToV_chartFromV_of_frameCoord (hcb_sub hu)] at h1
      have hproj : extDegProj (4 * k) (2 * k)
          (formToExtFrame P.frame (2 * k) α (P.chartFromV u)) =
          formToExtFrame P.frame (2 * k) α (P.chartFromV u) := by
        have hx_fr := P.baseSet_subset_frameSet hx_base
        rw [formToExtFrame_eq_formToExt P.isLocalFrame P.orthonormal (2 * k) α hx_fr,
          ← extToForm_formToExt (frameOrthonormalBasis P.isLocalFrame P.orthonormal hx_fr)
            (2 * k) (α (P.chartFromV u)),
          formToExt_extToForm, ← ContinuousLinearMap.comp_apply, extDegProj_comp_extDegProj]
      dsimp only [G]
      rw [hvol_jac, hbump1, mul_one, hψ0, hjac0, Real.sqrt_one, inv_one, mul_one, one_mul, hrad0,
        extMatrixAction_one, localParametrixPoly_zero_diag, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.id_apply, hproj]
    -- Gaussian tail radius `R` and uniform continuity modulus `η_uc` on `K_G`.
    obtain ⟨R, hR_pos, hR_tail⟩ := exists_radius_gaussian_tail_lt k
      (show 0 < ε / (8 * (M_G + 1)) by positivity)
    have hG_uc : UniformContinuousOn G K_G :=
      hK_G_comp.uniformContinuousOn_of_continuous (hG_cont.mono hK_G_sub)
    obtain ⟨η_uc, hη_uc_pos, hη_uc_le⟩ :=
      Metric.uniformContinuousOn_iff.mp hG_uc (ε / 4) (by linarith)
    let η : ℝ := min (min η_uc (L.ξRad / 2)) 1
    have hη_pos : 0 < η := lt_min (lt_min hη_uc_pos (by linarith [L.ξRad_pos])) one_pos
    let δ₀ : ℝ := min (min (η / 2) ((η / (2 * R)) ^ 2))
      (min 1 (Real.sqrt (ε / (4 * (Bfar * Mα * volM + 1)))))
    have hδ₀_pos : 0 < δ₀ := by
      have h1 : 0 < η / 2 := by linarith
      have h2 : 0 < (η / (2 * R)) ^ 2 := by positivity
      have h3 : 0 < Real.sqrt (ε / (4 * (Bfar * Mα * volM + 1))) :=
        Real.sqrt_pos.mpr (by positivity)
      exact lt_min (lt_min h1 h2) (lt_min one_pos h3)
    refine ⟨W, hW_open, hx₀_W, δ₀, hδ₀_pos, fun t ht x hxW ↦ ?_⟩
    rcases hxW with ⟨u, hu_ball, rfl⟩
    have hu_cb : u ∈ Metric.closedBall u₀ L.uRad := Metric.ball_subset_closedBall hu_ball
    have hu_open : u ∈ Metric.ball u₀ (2 * L.uRad) :=
      Metric.closedBall_subset_ball (by linarith [L.uRad_pos]) hu_cb
    have ht_le1 : t ≤ 1 := ht.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have ht_Ioc : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, ht_le1⟩
    -- Split integral into `ηM(z)` (near) + `(1 - ηM(z))` (far).
    let ηM : M → ℝ := Set.indicator P.frameSet (fun z ↦ L.bump (P.chartToV z))
    have hηM_cont : Continuous ηM := L.continuous_bump_chartToV
    have hcont_ap := continuous_parametrixTerm_apply C i N ht.1 (P.chartFromV u) hα
    have hnear_int : Integrable (fun z ↦ ηM z • parametrixTerm C i N t (P.chartFromV u) z (α z))
        (riemannianVolume 𝓘(ℝ, E) M) :=
      (hηM_cont.smul hcont_ap).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hfar_int : Integrable
        (fun z ↦ (1 - ηM z) • parametrixTerm C i N t (P.chartFromV u) z (α z))
        (riemannianVolume 𝓘(ℝ, E) M) :=
      ((continuous_const.sub hηM_cont).smul hcont_ap).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsplit : (∫ z, parametrixTerm C i N t (P.chartFromV u) z (α z)
            ∂riemannianVolume 𝓘(ℝ, E) M) - C.pou i (P.chartFromV u) • α (P.chartFromV u) =
        ((∫ z, ηM z • parametrixTerm C i N t (P.chartFromV u) z (α z)
            ∂riemannianVolume 𝓘(ℝ, E) M) - C.pou i (P.chartFromV u) • α (P.chartFromV u)) +
        (∫ z, (1 - ηM z) • parametrixTerm C i N t (P.chartFromV u) z (α z)
            ∂riemannianVolume 𝓘(ℝ, E) M) := by
      have hsum : ∫ z, parametrixTerm C i N t (P.chartFromV u) z (α z)
            ∂riemannianVolume 𝓘(ℝ, E) M =
          (∫ z, ηM z • parametrixTerm C i N t (P.chartFromV u) z (α z)
            ∂riemannianVolume 𝓘(ℝ, E) M) +
          (∫ z, (1 - ηM z) • parametrixTerm C i N t (P.chartFromV u) z (α z)
            ∂riemannianVolume 𝓘(ℝ, E) M) := by
        rw [← integral_add hnear_int hfar_int]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only; rw [← add_smul, add_sub_cancel, one_smul]
      rw [hsum]; abel
    rw [hsplit]
    refine lt_of_le_of_lt (formNorm_add_le (2 * k) _ _) ?_
    have hx_fr : P.chartFromV u ∈ P.frameSet := P.chartFromV_mem_frameSet (hcb_sub hu_cb)
    -- Bound 1: Near piece `< 3 * ε / 4`.
    have hnear_lt : formNorm (TangentSpace 𝓘(ℝ, E) (P.chartFromV u)) (2 * k)
        ((∫ z, ηM z • parametrixTerm C i N t (P.chartFromV u) z (α z)
            ∂riemannianVolume 𝓘(ℝ, E) M) - C.pou i (P.chartFromV u) • α (P.chartFromV u)) <
        3 * ε / 4 := by
      rw [formNorm_eq_norm_formToExt P hx_fr, map_sub]
      have hcomm := ContinuousLinearMap.integral_comp_comm
        (formToExt (P.frameBasisAt hx_fr) (2 * k)).toContinuousLinearMap hnear_int
      change ‖(formToExt (P.frameBasisAt hx_fr) (2 * k)).toContinuousLinearMap
            (∫ z, ηM z • parametrixTerm C i N t (P.chartFromV u) z (α z)
              ∂riemannianVolume 𝓘(ℝ, E) M) - _‖ < 3 * ε / 4
      rw [← hcomm]
      have hsupp_fr : Function.support (fun z ↦
          formToExt (P.frameBasisAt hx_fr) (2 * k)
            (ηM z • parametrixTerm C i N t (P.chartFromV u) z (α z))) ⊆ P.frameSet :=
        fun z hz ↦ by
          by_contra hnot; have h0 : ηM z = 0 := Set.indicator_of_notMem hnot _
          exact hz (by simp [h0])
      have hmeas_ext : AEStronglyMeasurable (fun z ↦
          formToExt (P.frameBasisAt hx_fr) (2 * k)
            (ηM z • parametrixTerm C i N t (P.chartFromV u) z (α z)))
          (riemannianVolume 𝓘(ℝ, E) M) :=
        ((formToExt (P.frameBasisAt hx_fr) (2 * k)).toContinuousLinearMap.continuous.comp
          (hηM_cont.smul hcont_ap)).aestronglyMeasurable
      change ‖(∫ z, formToExt (P.frameBasisAt hx_fr) (2 * k)
            (ηM z • parametrixTerm C i N t (P.chartFromV u) z (α z))
            ∂riemannianVolume 𝓘(ℝ, E) M) -
          formToExt (P.frameBasisAt hx_fr) (2 * k)
            (C.pou i (P.chartFromV u) • α (P.chartFromV u))‖ < 3 * ε / 4
      rw [P.integral_eq_setIntegral_chartFromV_of_support_subset hmeas_ext hsupp_fr]
      -- Rewrite integrand on `P.frameCoord` first so `ηM (P.chartFromV v) = L.bump v` cleanly!
      have hEq_v : ∀ v ∈ P.frameCoord,
          P.chartVolDensity v • formToExt (P.frameBasisAt hx_fr) (2 * k)
            (ηM (P.chartFromV v) • parametrixTerm C i N t (P.chartFromV u) (P.chartFromV v)
              (α (P.chartFromV v))) =
          P.chartVolDensity v • (L.bump v • formToExt (P.frameBasisAt hx_fr) (2 * k)
            (parametrixTerm C i N t (P.chartFromV u) (P.chartFromV v) (α (P.chartFromV v)))) :=
        fun v hv ↦ by
          simp only [ηM, Set.indicator_of_mem (P.chartFromV_mem_frameSet hv),
            P.chartToV_chartFromV_of_frameCoord hv, map_smul]
      rw [setIntegral_congr_fun P.isOpen_frameCoord.measurableSet hEq_v]
      have hsupp_v : Function.support (fun v ↦ P.chartVolDensity v • (L.bump v •
          formToExt (P.frameBasisAt hx_fr) (2 * k)
            (parametrixTerm C i N t (P.chartFromV u) (P.chartFromV v) (α (P.chartFromV v))))) ⊆
          Metric.ball u₀ L.vRad := fun v hv ↦ by
        by_contra hnot
        have h0 : L.bump v = 0 :=
          L.bump.zero_of_le_dist (by rw [L.bump_rOut]; exact not_lt.mp hnot)
        exact hv (by simp [h0])
      rw [L.integral_eq_ball hu_cb hsupp_v]
      have hEq_ξ : ∀ ξ ∈ Metric.ball (0 : V) L.ξRad,
          L.jac (u, ξ) • (P.chartVolDensity (L.ψ (u, ξ)) • (L.bump (L.ψ (u, ξ)) •
            formToExt (P.frameBasisAt hx_fr) (2 * k)
              (parametrixTerm C i N t (P.chartFromV u) (P.chartFromV (L.ψ (u, ξ)))
                (α (P.chartFromV (L.ψ (u, ξ))))))) =
          (((4 * Real.pi * t) ^ (2 * k))⁻¹ * scaledGaussian (4 * k) t ξ) • G (t, u, ξ) := by
        intro ξ hξ
        have hqB : (u, ξ) ∈ B_tgt := ⟨hu_open, hξ⟩
        have hdom : (P.chartFromV (L.ψ (u, ξ)), P.chartFromV u) ∈ P.dom :=
          L.pair_mem_dom (u, ξ) hqB
        have hlog : P.logMap (P.chartFromV (L.ψ (u, ξ)), P.chartFromV u) = ξ :=
          L.logMap_ψ (u, ξ) hqB
        have hchart : P.chartToV (P.chartFromV (L.ψ (u, ξ))) = L.ψ (u, ξ) :=
          P.chartToV_chartFromV (L.ψ_mem_baseCoord (u, ξ) hqB)
        rw [parametrixTerm_of_mem_dom C i N t hdom, smul_apply, map_smul,
          extEndToFormKernel_apply, formToExt_extToForm, localParametrixFrameEnd_def, hchart,
          hlog, smul_apply, map_smul,
          ← frameOrthonormalBasis_eq_frameBasisAt P,
          ← formToExtFrame_eq_formToExt P.isLocalFrame P.orthonormal (2 * k) α]
        dsimp only [G]
        simp only [smul_smul]
        congr 1; ring
      rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet hEq_ξ,
        setIntegral_scaledGaussian_smul_eq k ht.1 (fun ξ ↦ G (t, u, ξ))]
      -- Rewrite target `C.pou i x • formToExt ... (α x)` as Gaussian integral of `G (0, u, 0)`.
      have htarget : formToExt (P.frameBasisAt hx_fr) (2 * k)
          (C.pou i (P.chartFromV u) • α (P.chartFromV u)) =
          ∫ w : V, (((4 * Real.pi) ^ (2 * k))⁻¹ * stdGaussian (4 * k) w) • G (0, u, 0) := by
        rw [integral_smul_const, integral_inv_four_pi_pow_mul_stdGaussian k, one_smul,
          hG_diag u hu_cb, map_smul,
          formToExtFrame_eq_formToExt P.isLocalFrame P.orthonormal (2 * k) α hx_fr,
          frameOrthonormalBasis_eq_frameBasisAt P]
      rw [htarget]
      -- Integrability of the two Gaussian-weighted integrands.
      let gw : V → ℝ := fun w ↦ ((4 * Real.pi) ^ (2 * k))⁻¹ * stdGaussian (4 * k) w
      have hgw_nn : ∀ w, 0 ≤ gw w := fun w ↦ mul_nonneg (by positivity) (stdGaussian_pos _ _).le
      have hgw_int : Integrable gw := (integrable_stdGaussian (4 * k)).const_mul _
      have hG_ind_le : ∀ w : V, ‖Set.indicator (Metric.ball (0 : V) L.ξRad)
          (fun ξ ↦ G (t, u, ξ)) (Real.sqrt t • w)‖ ≤ M_G := fun w ↦ by
        by_cases hw : Real.sqrt t • w ∈ Metric.ball (0 : V) L.ξRad
        · rw [Set.indicator_of_mem hw]
          by_cases hmem_v : L.ψ (u, Real.sqrt t • w) ∈ Metric.closedBall u₀ L.vRad
          · have hξ_half : Real.sqrt t • w ∈ Metric.closedBall (0 : V) (L.ξRad / 2) := by
              rw [Metric.mem_closedBall, dist_zero_right]
              exact L.norm_le_half_ξRad_of_ψ_mem u hu_cb _ hw hmem_v
            exact hM_G_le (t, u, Real.sqrt t • w) ⟨⟨ht.1.le, ht_le1⟩, hu_cb, hξ_half⟩
          · have h0 : L.bump (L.ψ (u, Real.sqrt t • w)) = 0 := L.bump.zero_of_le_dist (by
              rw [L.bump_rOut]; exact (not_le.mp hmem_v).le)
            have hG0 : G (t, u, Real.sqrt t • w) = 0 := by simp [G, h0]
            rw [hG0, norm_zero]; exact hM_G_nn
        · rw [Set.indicator_of_notMem hw, norm_zero]; exact hM_G_nn
      have hint1 : Integrable (fun w : V ↦ gw w •
          Set.indicator (Metric.ball (0 : V) L.ξRad)
            (fun ξ ↦ G (t, u, ξ)) (Real.sqrt t • w)) := by
        refine (hgw_int.mul_const M_G).mono' ?_ (ae_of_all _ fun w ↦ ?_)
        · have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
          have hiff : ∀ w : V, Real.sqrt t • w ∈ Metric.ball (0 : V) L.ξRad ↔
              w ∈ Metric.ball (0 : V) (L.ξRad / Real.sqrt t) := fun w ↦ by
            simp only [Metric.mem_ball, dist_zero_right, norm_smul,
              Real.norm_of_nonneg hs.le, lt_div_iff₀' hs]
          have hEq_ind : (fun w : V ↦ Set.indicator (Metric.ball (0 : V) L.ξRad)
              (fun ξ ↦ G (t, u, ξ)) (Real.sqrt t • w)) =
              Set.indicator (Metric.ball (0 : V) (L.ξRad / Real.sqrt t))
                (fun w ↦ G (t, u, Real.sqrt t • w)) := by
            funext w
            by_cases hw : w ∈ Metric.ball (0 : V) (L.ξRad / Real.sqrt t)
            · rw [Set.indicator_of_mem ((hiff w).mpr hw), Set.indicator_of_mem hw]
            · rw [Set.indicator_of_notMem (mt (hiff w).mp hw), Set.indicator_of_notMem hw]
          have hcont_Gs : ContinuousOn (fun w : V ↦ G (t, u, Real.sqrt t • w))
              (Metric.ball (0 : V) (L.ξRad / Real.sqrt t)) :=
            hG_cont.comp
              (continuousOn_const.prodMk
                (continuousOn_const.prodMk (continuous_const_smul (Real.sqrt t)).continuousOn))
              fun w hw ↦ ⟨trivial, hu_open, (hiff w).mpr hw⟩
          have hmeas_ind : AEStronglyMeasurable
              (fun w : V ↦ Set.indicator (Metric.ball (0 : V) L.ξRad)
                (fun ξ ↦ G (t, u, ξ)) (Real.sqrt t • w)) volume := by
            rw [hEq_ind]
            exact (aestronglyMeasurable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
              (hcont_Gs.aestronglyMeasurable Metric.isOpen_ball.measurableSet)
          exact hgw_int.aestronglyMeasurable.smul hmeas_ind
        · rw [norm_smul, Real.norm_of_nonneg (hgw_nn w)]
          exact mul_le_mul_of_nonneg_left (hG_ind_le w) (hgw_nn w)
      have hint2 : Integrable (fun w : V ↦ gw w • G (0, u, 0)) := hgw_int.smul_const _
      rw [← integral_sub hint1 hint2]
      classical
      have hnorm_diff : ∀ w : V,
          ‖gw w • Set.indicator (Metric.ball (0 : V) L.ξRad) (fun ξ ↦ G (t, u, ξ))
            (Real.sqrt t • w) - gw w • G (0, u, 0)‖ ≤
          gw w * (if w ∈ Metric.ball (0 : V) R then ε / 4 else 2 * M_G) := fun w ↦ by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hgw_nn w)]
        refine mul_le_mul_of_nonneg_left ?_ (hgw_nn w)
        split_ifs with hwR
        · have hlt_eta : ‖Real.sqrt t • w‖ < η := by
            rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg t)]
            have ht_sq : t < (η / (2 * R)) ^ 2 :=
              ht.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
            have hsqrt_lt : Real.sqrt t < η / (2 * R) := by
              rw [Real.sqrt_lt' (by positivity)]; exact ht_sq
            have hw_lt : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hwR
            calc Real.sqrt t * ‖w‖ < (η / (2 * R)) * R :=
                  mul_lt_mul'' hsqrt_lt hw_lt (Real.sqrt_nonneg _) (norm_nonneg _)
              _ = η / 2 := by field_simp [hR_pos.ne']
              _ < η := by linarith
          have hw_ball : Real.sqrt t • w ∈ Metric.ball (0 : V) L.ξRad := by
            rw [Metric.mem_ball, dist_zero_right]
            have hη_le : η ≤ L.ξRad / 2 := (min_le_left _ _).trans (min_le_right _ _)
            linarith [L.ξRad_pos]
          rw [Set.indicator_of_mem hw_ball]
          have hp1 : (t, u, Real.sqrt t • w) ∈ K_G := by
            refine ⟨⟨ht.1.le, ht_le1⟩, hu_cb, ?_⟩
            rw [Metric.mem_closedBall, dist_zero_right]
            exact hlt_eta.le.trans ((min_le_left _ _).trans (min_le_right _ _))
          have hp0 : ((0 : ℝ), u, (0 : V)) ∈ K_G :=
            ⟨⟨le_rfl, zero_le_one⟩, hu_cb, Metric.mem_closedBall_self (by linarith [L.ξRad_pos])⟩
          have hdist_lt : dist (t, u, Real.sqrt t • w) ((0 : ℝ), u, (0 : V)) < η_uc := by
            have ht_lt : t < η / 2 := ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
            have hη_uc : η ≤ η_uc := (min_le_left _ _).trans (min_le_left _ _)
            rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
            refine ⟨by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith,
              by simp [hη_uc_pos], by rw [dist_zero_right]; linarith⟩
          have hlt : ‖G (t, u, Real.sqrt t • w) - G (0, u, 0)‖ < ε / 4 := by
            simpa [dist_eq_norm] using hη_uc_le _ hp1 _ hp0 hdist_lt
          exact hlt.le
        · calc ‖Set.indicator (Metric.ball (0 : V) L.ξRad) (fun ξ ↦ G (t, u, ξ))
                  (Real.sqrt t • w) - G (0, u, 0)‖
              ≤ ‖Set.indicator (Metric.ball (0 : V) L.ξRad) (fun ξ ↦ G (t, u, ξ))
                  (Real.sqrt t • w)‖ + ‖G (0, u, 0)‖ := norm_sub_le _ _
            _ ≤ M_G + M_G := add_le_add (hG_ind_le w)
                  (hM_G_le (0, u, 0) ⟨⟨le_rfl, zero_le_one⟩, hu_cb,
                    Metric.mem_closedBall_self (by linarith [L.ξRad_pos])⟩)
            _ = 2 * M_G := by ring
      have hrhs_int : Integrable (fun w : V ↦
          gw w * (if w ∈ Metric.ball (0 : V) R then ε / 4 else 2 * M_G)) := by
        have h1 : Integrable (Set.indicator (Metric.ball (0 : V) R) (fun w ↦ gw w * (ε / 4))) :=
          (hgw_int.mul_const _).indicator Metric.isOpen_ball.measurableSet
        have h2 : Integrable
            (Set.indicator (Metric.ball (0 : V) R)ᶜ (fun w ↦ gw w * (2 * M_G))) :=
          (hgw_int.mul_const _).indicator Metric.isOpen_ball.isClosed_compl.measurableSet
        refine (h1.add h2).congr (ae_of_all _ fun w ↦ ?_)
        by_cases hw : w ∈ Metric.ball (0 : V) R
        · simp [hw]
        · simp [hw]
      calc ‖∫ w : V, (gw w • Set.indicator (Metric.ball (0 : V) L.ξRad) (fun ξ ↦ G (t, u, ξ))
                (Real.sqrt t • w) - gw w • G (0, u, 0))‖
          ≤ ∫ w : V, ‖gw w • Set.indicator (Metric.ball (0 : V) L.ξRad) (fun ξ ↦ G (t, u, ξ))
                (Real.sqrt t • w) - gw w • G (0, u, 0)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ w : V, gw w * (if w ∈ Metric.ball (0 : V) R then ε / 4 else 2 * M_G) :=
            integral_mono (hint1.sub hint2).norm hrhs_int hnorm_diff
        _ = (∫ w in Metric.ball (0 : V) R, gw w * (ε / 4)) +
              (∫ w in (Metric.ball (0 : V) R)ᶜ, gw w * (2 * M_G)) := by
            rw [← integral_indicator Metric.isOpen_ball.measurableSet,
              ← integral_indicator Metric.isOpen_ball.isClosed_compl.measurableSet,
              ← integral_add ((hgw_int.mul_const _).indicator Metric.isOpen_ball.measurableSet)
                ((hgw_int.mul_const _).indicator Metric.isOpen_ball.isClosed_compl.measurableSet)]
            refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
            by_cases hw : w ∈ Metric.ball (0 : V) R <;> simp [hw]
        _ = (∫ w in Metric.ball (0 : V) R, gw w) * (ε / 4) +
              (∫ w in (Metric.ball (0 : V) R)ᶜ, gw w) * (2 * M_G) := by
            rw [integral_mul_const, integral_mul_const]
        _ ≤ 1 * (ε / 4) + (ε / (8 * (M_G + 1))) * (2 * M_G) := by
            refine add_le_add ?_ ?_
            · refine mul_le_mul_of_nonneg_right ?_ (by linarith)
              calc ∫ w in Metric.ball (0 : V) R, gw w ≤ ∫ w : V, gw w :=
                    setIntegral_le_integral hgw_int (ae_of_all _ hgw_nn)
                _ = 1 := integral_inv_four_pi_pow_mul_stdGaussian k
            · exact mul_le_mul_of_nonneg_right hR_tail.le (by positivity)
        _ < 3 * ε / 4 := by
            have hfrac : (ε / (8 * (M_G + 1))) * (2 * M_G) < ε / 4 := by
              have hpos : 0 < 8 * (M_G + 1) := by positivity
              rw [div_mul_eq_mul_div, div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
              nlinarith
            linarith
    -- Bound 2: Far piece `< ε / 4`.
    have hfar_lt : formNorm (TangentSpace 𝓘(ℝ, E) (P.chartFromV u)) (2 * k)
        (∫ z, (1 - ηM z) • parametrixTerm C i N t (P.chartFromV u) z (α z)
          ∂riemannianVolume 𝓘(ℝ, E) M) < ε / 4 := by
      rw [formNorm_eq_norm_formToExt P hx_fr]
      have hcomm := ContinuousLinearMap.integral_comp_comm
        (formToExt (P.frameBasisAt hx_fr) (2 * k)).toContinuousLinearMap hfar_int
      change ‖(formToExt (P.frameBasisAt hx_fr) (2 * k)).toContinuousLinearMap
            (∫ z, (1 - ηM z) • parametrixTerm C i N t (P.chartFromV u) z (α z)
              ∂riemannianVolume 𝓘(ℝ, E) M)‖ < ε / 4
      rw [← hcomm]
      have hpt : ∀ z : M, ‖formToExt (P.frameBasisAt hx_fr) (2 * k)
          ((1 - ηM z) • parametrixTerm C i N t (P.chartFromV u) z (α z))‖ ≤
          Bfar * t ^ 2 * Mα := fun z ↦ by
        rw [← formNorm_eq_norm_formToExt P hx_fr]
        by_cases hzU : z ∈ Uhalf
        · have h1 : ηM z = 1 := by
            dsimp only [ηM]; rw [Set.indicator_of_mem hzU.1]
            exact L.bump.one_of_mem_closedBall (by
              rw [L.bump_rIn]; exact Metric.ball_subset_closedBall hzU.2)
          rw [h1, sub_self, zero_smul, formNorm_zero]; positivity
        · rw [formNorm_smul]
          have h1m : |1 - ηM z| ≤ 1 := by
            have h0 : 0 ≤ ηM z := Set.indicator_nonneg (fun _ _ ↦ L.bump.nonneg) z
            have h1 : ηM z ≤ 1 := by
              by_cases hzf : z ∈ P.frameSet
              · dsimp only [ηM]; rw [Set.indicator_of_mem hzf]; exact L.bump.le_one
              · dsimp only [ηM]; rw [Set.indicator_of_notMem hzf]; exact zero_le_one
            rw [abs_of_nonneg (by linarith)]; linarith
          calc |1 - ηM z| * formNorm (TangentSpace 𝓘(ℝ, E) (P.chartFromV u)) (2 * k)
                  (parametrixTerm C i N t (P.chartFromV u) z (α z))
              ≤ 1 * (formKernelHSNorm (parametrixTerm C i N t (P.chartFromV u) z) *
                  formNorm (TangentSpace 𝓘(ℝ, E) z) (2 * k) (α z)) :=
                mul_le_mul h1m (formNorm_apply_le _ _) (formNorm_nonneg _ _) zero_le_one
            _ ≤ Bfar * t ^ 2 * Mα := by
                rw [one_mul]
                exact mul_le_mul (hBfar_le t ht_Ioc z hzU u hu_cb) (hMα_le z)
                  (formNorm_nonneg _ _) (by positivity)
      have hfar_ext_int : Integrable (fun z ↦ formToExt (P.frameBasisAt hx_fr) (2 * k)
          ((1 - ηM z) • parametrixTerm C i N t (P.chartFromV u) z (α z)))
          (riemannianVolume 𝓘(ℝ, E) M) :=
        ((formToExt (P.frameBasisAt hx_fr) (2 * k)).toContinuousLinearMap.continuous.comp
          ((continuous_const.sub hηM_cont).smul hcont_ap)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      have htsq_lt : t ^ 2 < ε / (4 * (Bfar * Mα * volM + 1)) := by
        have ht_lt : t < Real.sqrt (ε / (4 * (Bfar * Mα * volM + 1))) :=
          ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have hsq := sq_lt_sq'
          (by linarith [ht.1, Real.sqrt_nonneg (ε / (4 * (Bfar * Mα * volM + 1)))]) ht_lt
        rwa [Real.sq_sqrt (by positivity)] at hsq
      calc ‖∫ z, formToExt (P.frameBasisAt hx_fr) (2 * k)
                ((1 - ηM z) • parametrixTerm C i N t (P.chartFromV u) z (α z))
                ∂riemannianVolume 𝓘(ℝ, E) M‖
          ≤ ∫ z, ‖formToExt (P.frameBasisAt hx_fr) (2 * k)
                ((1 - ηM z) • parametrixTerm C i N t (P.chartFromV u) z (α z))‖
                ∂riemannianVolume 𝓘(ℝ, E) M := norm_integral_le_integral_norm _
        _ ≤ ∫ _z : M, (Bfar * t ^ 2 * Mα) ∂riemannianVolume 𝓘(ℝ, E) M :=
            integral_mono hfar_ext_int.norm (integrable_const _) hpt
        _ = (Bfar * Mα * volM) * t ^ 2 := by
            rw [integral_const, smul_eq_mul, Measure.real]; ring
        _ ≤ (Bfar * Mα * volM + 1) * t ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)
        _ < (Bfar * Mα * volM + 1) * (ε / (4 * (Bfar * Mα * volM + 1))) :=
            mul_lt_mul_of_pos_left htsq_lt (by positivity)
        _ = ε / 4 := by
            have hne : Bfar * Mα * volM + 1 ≠ 0 := by positivity
            field_simp [hne]
    linarith
  · -- Case 2: `x₀ ∉ P.baseSet`, hence `x₀ ∉ tsupport (C.pou i)`.
    obtain ⟨r, hr⟩ := C.exists_mem_support x₀
    let Qx := C.patch r
    have hx₀_Q : x₀ ∈ Qx.frameSet := Qx.baseSet_subset_frameSet (C.support_subset_baseSet r hr)
    let u₀ := Qx.chartToV x₀
    have hopen_u : IsOpen {u ∈ Qx.frameCoord | Qx.chartFromV u ∉ tsupport (C.pou i)} :=
      Qx.contMDiffOn_chartFromV_frameCoord.continuousOn.isOpen_inter_preimage
        Qx.isOpen_frameCoord (isClosed_tsupport _).isOpen_compl
    have hu₀_mem : u₀ ∈ {u ∈ Qx.frameCoord | Qx.chartFromV u ∉ tsupport (C.pou i)} :=
      ⟨Qx.chartToV_mem_frameCoord hx₀_Q, fun hm ↦
        hx₀_base (C.tsupport_subset_baseSet i (by rwa [Qx.chartFromV_chartToV hx₀_Q] at hm))⟩
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp (hopen_u.mem_nhds hu₀_mem)
    have hcb_sub : Metric.closedBall u₀ (ρ / 2) ⊆ Qx.frameCoord := fun u hu ↦
      (hρ_sub (Metric.closedBall_subset_ball (by linarith) hu)).1
    let W : Set M := Qx.chartFromV '' Metric.ball u₀ (ρ / 2)
    have hW_open : IsOpen W := isOpen_chartFromV_image_ball Qx
      (Metric.ball_subset_closedBall.trans hcb_sub)
    have hx₀_W : x₀ ∈ W := ⟨u₀, Metric.mem_ball_self (by linarith), Qx.chartFromV_chartToV hx₀_Q⟩
    have hdisj : Disjoint (Qx.chartFromV '' Metric.closedBall u₀ (ρ / 2))
        (tsupport (C.pou i)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ hmem
      exact (hρ_sub (Metric.closedBall_subset_ball (by linarith) hu)).2 hmem
    obtain ⟨Boff, hBoff_nn, hBoff_le⟩ :=
      exists_bound_hsNorm_parametrixTerm_offDiag C i N one_pos Qx
        (isCompact_closedBall u₀ (ρ / 2)) hcb_sub (isClosed_tsupport _) hdisj
    let δ₀ : ℝ := min 1 (Real.sqrt (ε / (Boff * Mα * volM + 1)))
    have hδ₀_pos : 0 < δ₀ := lt_min one_pos (Real.sqrt_pos.mpr (by positivity))
    refine ⟨W, hW_open, hx₀_W, δ₀, hδ₀_pos, fun t ht x hxW ↦ ?_⟩
    rcases hxW with ⟨u, hu_ball, rfl⟩
    have hu_cb : u ∈ Metric.closedBall u₀ (ρ / 2) := Metric.ball_subset_closedBall hu_ball
    have hx_fr : Qx.chartFromV u ∈ Qx.frameSet := Qx.chartFromV_mem_frameSet (hcb_sub hu_cb)
    have hpou0 : C.pou i (Qx.chartFromV u) = 0 :=
      image_eq_zero_of_notMem_tsupport
        (hρ_sub (Metric.closedBall_subset_ball (by linarith) hu_cb)).2
    rw [hpou0, zero_smul, sub_zero, formNorm_eq_norm_formToExt Qx hx_fr]
    have hcont_ap := continuous_parametrixTerm_apply C i N ht.1 (Qx.chartFromV u) hα
    have hint_ap : Integrable (fun z ↦ parametrixTerm C i N t (Qx.chartFromV u) z (α z))
        (riemannianVolume 𝓘(ℝ, E) M) :=
      hcont_ap.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcomm := ContinuousLinearMap.integral_comp_comm
      (formToExt (Qx.frameBasisAt hx_fr) (2 * k)).toContinuousLinearMap hint_ap
    change ‖(formToExt (Qx.frameBasisAt hx_fr) (2 * k)).toContinuousLinearMap
          (∫ z, parametrixTerm C i N t (Qx.chartFromV u) z (α z)
            ∂riemannianVolume 𝓘(ℝ, E) M)‖ < ε
    rw [← hcomm]
    have hpt : ∀ z : M, ‖formToExt (Qx.frameBasisAt hx_fr) (2 * k)
        (parametrixTerm C i N t (Qx.chartFromV u) z (α z))‖ ≤ Boff * t ^ 2 * Mα := fun z ↦ by
      rw [← formNorm_eq_norm_formToExt Qx hx_fr]
      by_cases hzt : z ∈ tsupport (C.pou i)
      · exact (formNorm_apply_le _ _).trans (mul_le_mul
          (hBoff_le t ⟨ht.1, ht.2.le.trans (min_le_left _ _)⟩ z hzt u hu_cb)
          (hMα_le z) (formNorm_nonneg _ _) (by positivity))
      · have hnot : (Qx.chartFromV u, z) ∉ C.paramSupport i := fun hm ↦
          hzt (C.snd_mem_tsupport_of_mem_paramSupport i hm)
        rw [parametrixTerm_eq_zero_of_not_mem_paramSupport C i N t hnot, zero_apply,
          formNorm_zero]; positivity
    have hext_int : Integrable (fun z ↦ formToExt (Qx.frameBasisAt hx_fr) (2 * k)
        (parametrixTerm C i N t (Qx.chartFromV u) z (α z))) (riemannianVolume 𝓘(ℝ, E) M) :=
      ((formToExt (Qx.frameBasisAt hx_fr) (2 * k)).toContinuousLinearMap.continuous.comp
        hcont_ap).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have htsq_lt : t ^ 2 < ε / (Boff * Mα * volM + 1) := by
      have ht_lt : t < Real.sqrt (ε / (Boff * Mα * volM + 1)) :=
        ht.2.trans_le (min_le_right _ _)
      have hsq := sq_lt_sq'
        (by linarith [ht.1, Real.sqrt_nonneg (ε / (Boff * Mα * volM + 1))]) ht_lt
      rwa [Real.sq_sqrt (by positivity)] at hsq
    calc ‖∫ z, formToExt (Qx.frameBasisAt hx_fr) (2 * k)
              (parametrixTerm C i N t (Qx.chartFromV u) z (α z))
              ∂riemannianVolume 𝓘(ℝ, E) M‖
        ≤ ∫ z, ‖formToExt (Qx.frameBasisAt hx_fr) (2 * k)
              (parametrixTerm C i N t (Qx.chartFromV u) z (α z))‖
              ∂riemannianVolume 𝓘(ℝ, E) M := norm_integral_le_integral_norm _
      _ ≤ ∫ _z : M, (Boff * t ^ 2 * Mα) ∂riemannianVolume 𝓘(ℝ, E) M :=
          integral_mono hext_int.norm (integrable_const _) hpt
      _ = (Boff * Mα * volM) * t ^ 2 := by rw [integral_const, smul_eq_mul, Measure.real]; ring
      _ ≤ (Boff * Mα * volM + 1) * t ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)
      _ < (Boff * Mα * volM + 1) * (ε / (Boff * Mα * volM + 1)) :=
          mul_lt_mul_of_pos_left htsq_lt (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)

private theorem exists_approx_id_parametrixTerm [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (C : NormalFrameCover hdim o) (i : Fin C.numPatches) (N : ℕ)
    {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)} (hα : IsSmoothForm 𝓘(ℝ, E) 0 α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, ∀ x : M,
      formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        ((∫ z, parametrixTerm C i N t x z (α z) ∂riemannianVolume 𝓘(ℝ, E) M) -
          C.pou i x • α x) < ε := by
  have hα_norm_cont : Continuous (fun z : M ↦ formNorm (TangentSpace 𝓘(ℝ, E) z) (2 * k) (α z)) := by
    have h1 := continuous_alternatingFormInner (I := 𝓘(ℝ, E)) hα hα
    have hEq : (fun z : M ↦ formNorm (TangentSpace 𝓘(ℝ, E) z) (2 * k) (α z)) =
        fun z ↦ Real.sqrt (alternatingFormInner (TangentSpace 𝓘(ℝ, E) z) (2 * k) (α z) (α z)) :=
      funext fun z ↦ by rw [← formNorm_sq (2 * k) (α z), Real.sqrt_sq (formNorm_nonneg _ _)]
    rw [hEq]
    exact Real.continuous_sqrt.comp h1
  obtain ⟨Mα₀, hMα₀⟩ := isCompact_univ.exists_bound_of_continuousOn hα_norm_cont.continuousOn
  let Mα : ℝ := max Mα₀ 0
  have hMα_nn : 0 ≤ Mα := le_max_right _ _
  have hMα_le : ∀ z : M, formNorm (TangentSpace 𝓘(ℝ, E) z) (2 * k) (α z) ≤ Mα := fun z ↦ by
    have h1 := hMα₀ z (Set.mem_univ z)
    rw [Real.norm_of_nonneg (formNorm_nonneg _ _)] at h1
    exact h1.trans (le_max_left _ _)
  choose W hW_open hx_W δ_x hδx_pos hδx_lt using fun x₀ : M ↦
    exists_approx_id_parametrixTerm_loc C i N hε hMα_nn hMα_le hα x₀
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W hW_open fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, hx_W x⟩
  have hmem : ∀ x : M, ∃ x₀, ∃ (_ : x₀ ∈ s), x ∈ W x₀ := fun x ↦
    Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  by_cases hsne : s.Nonempty
  · let δ : ℝ := s.inf' hsne δ_x
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hsne).mpr fun x₀ _ ↦ hδx_pos x₀
    refine ⟨δ, hδ_pos, fun t ht x ↦ ?_⟩
    obtain ⟨x₀, hx₀s, hxW⟩ := hmem x
    exact hδx_lt x₀ t ⟨ht.1, ht.2.trans_le (Finset.inf'_le δ_x hx₀s)⟩ x hxW
  · refine ⟨1, one_pos, fun t _ x ↦ ?_⟩
    obtain ⟨x₀, hx₀s, _⟩ := hmem x
    exact False.elim (hsne ⟨x₀, hx₀s⟩)

/-- **Uniform approximate identity for the global order-`N` heat parametrix**:
for every `C^0` `2k`-form `α`, `∫ z, parametrix C N t x z (α z) ∂dV → α x` uniformly in `x : M`
in the pointwise Riemannian form norm `formNorm` as `t → 0⁺`. -/
theorem exists_approx_id_parametrix [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (C : NormalFrameCover hdim o) (N : ℕ)
    {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)} (hα : IsSmoothForm 𝓘(ℝ, E) 0 α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, ∀ x : M,
      formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        ((∫ z, parametrix C N t x z (α z) ∂riemannianVolume 𝓘(ℝ, E) M) - α x) < ε := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  have hε' : 0 < ε / ((C.numPatches : ℝ) + 1) := by positivity
  choose δ_i hδi_pos hδi_lt using fun i : Fin C.numPatches ↦
    exists_approx_id_parametrixTerm C i N hα hε'
  by_cases hpos : 0 < C.numPatches
  · have hne : (Finset.univ : Finset (Fin C.numPatches)).Nonempty := ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
    let δ : ℝ := Finset.univ.inf' hne δ_i
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hδi_pos i
    refine ⟨δ, hδ_pos, fun t ht x ↦ ?_⟩
    have hint_i : ∀ i : Fin C.numPatches,
        Integrable (fun z ↦ parametrixTerm C i N t x z (α z)) (riemannianVolume 𝓘(ℝ, E) M) :=
      fun i ↦ (continuous_parametrixTerm_apply C i N ht.1 x hα).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsplit : (∫ z, parametrix C N t x z (α z) ∂riemannianVolume 𝓘(ℝ, E) M) - α x =
        ∑ i : Fin C.numPatches,
          ((∫ z, parametrixTerm C i N t x z (α z) ∂riemannianVolume 𝓘(ℝ, E) M) -
            C.pou i x • α x) := by
      have hpar : (fun z ↦ parametrix C N t x z (α z)) =
          fun z ↦ ∑ i : Fin C.numPatches, parametrixTerm C i N t x z (α z) :=
        funext fun z ↦ by rw [parametrix_def, FunLike.coe_sum, Finset.sum_apply]
      rw [hpar, integral_finsetSum _ fun i _ ↦ hint_i i, Finset.sum_sub_distrib,
        ← Finset.sum_smul, C.sum_pou_eq_one, one_smul]
    rw [hsplit]
    have hnorm_sum : formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (∑ i : Fin C.numPatches,
          ((∫ z, parametrixTerm C i N t x z (α z) ∂riemannianVolume 𝓘(ℝ, E) M) -
            C.pou i x • α x)) ≤
        ∑ i : Fin C.numPatches, formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          ((∫ z, parametrixTerm C i N t x z (α z) ∂riemannianVolume 𝓘(ℝ, E) M) -
            C.pou i x • α x) := by
      induction (Finset.univ : Finset (Fin C.numPatches)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (formNorm_add_le (2 * k) _ _).trans (add_le_add le_rfl ih)
    calc formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) _
        ≤ ∑ i : Fin C.numPatches, formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
            ((∫ z, parametrixTerm C i N t x z (α z) ∂riemannianVolume 𝓘(ℝ, E) M) -
              C.pou i x • α x) := hnorm_sum
      _ < ∑ _i : Fin C.numPatches, (ε / ((C.numPatches : ℝ) + 1)) :=
          Finset.sum_lt_sum_of_nonempty hne fun i _ ↦
            hδi_lt i t ⟨ht.1, ht.2.trans_le (Finset.inf'_le δ_i (Finset.mem_univ i))⟩ x
      _ = (C.numPatches : ℝ) * (ε / ((C.numPatches : ℝ) + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  · refine ⟨1, one_pos, fun _ _ x ↦ ?_⟩
    obtain ⟨i, _⟩ := C.exists_mem_support x
    exact False.elim (hpos (Nat.pos_of_ne_zero (Fin.pos i).ne'))

/-- Pointwise convergence `∫ z, parametrix C N t x z (α z) ∂dV → α x` as `t → 0⁺` for every
`C^0` `2k`-form `α`. -/
theorem tendsto_integral_parametrix_apply [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (C : NormalFrameCover hdim o) (N : ℕ)
    {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)} (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) (x : M) :
    Tendsto (fun t ↦ ∫ z, parametrix C N t x z (α z) ∂riemannianVolume 𝓘(ℝ, E) M)
      (𝓝[>] (0 : ℝ)) (𝓝 (α x)) := by
  obtain ⟨r, hr⟩ := C.exists_mem_support x
  let Qx := C.patch r
  have hx : x ∈ Qx.frameSet := Qx.baseSet_subset_frameSet (C.support_subset_baseSet r hr)
  have hfun : (fun t ↦ ∫ z, parametrix C N t x z (α z) ∂riemannianVolume 𝓘(ℝ, E) M) =
      (extToForm (Qx.frameBasisAt hx) (2 * k)).toContinuousLinearMap ∘
        fun t ↦ formToExt (Qx.frameBasisAt hx) (2 * k)
          (∫ z, parametrix C N t x z (α z) ∂riemannianVolume 𝓘(ℝ, E) M) :=
    funext fun t ↦ (extToForm_formToExt (Qx.frameBasisAt hx) (2 * k) _).symm
  rw [hfun, ← extToForm_formToExt (Qx.frameBasisAt hx) (2 * k) (α x)]
  refine (extToForm (Qx.frameBasisAt hx)
    (2 * k)).toContinuousLinearMap.continuous.continuousAt.tendsto.comp ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := exists_approx_id_parametrix C N hα hε
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
  rw [dist_eq_norm, ← map_sub, ← formNorm_eq_norm_formToExt Qx hx]
  exact hδ_lt t ht x

end ApproxIdentity

end TauCeti

end
