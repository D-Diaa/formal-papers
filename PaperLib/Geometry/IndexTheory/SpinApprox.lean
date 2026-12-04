/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinOffDiag

/-!
# Uniform Approximate Identity for the Spin Heat Parametrix

Proves that `∫ z, spinParametrix C N t x z (σ z) ∂riemannianVolume 𝓘(ℝ, E) M → σ x` uniformly
on `M` as `t → 0⁺` for every continuous section `σ` of `SpinSpace P`.
-/

@[expose] public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators Nat

open TauCeti

namespace IndexTheory

open PaperLib.Geometry.IndexTheory (SpinSpace spinCov isMetricCompatible_spinCov
  spinFrameKernelCoord_comp_apply spinToFrame_eq_toLp frameToSpin_spinToFrame
  continuousOn_spinToFrame_of_isSmoothSpinor exists_bound_hsNorm_spinParametrixTerm_offDiag
  continuous_spinParametrixTerm_apply)

section SpinApproxIdentity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, E) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * (k + 1)}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1)))}
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos 𝓘(ℝ, E)]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg 𝓘(ℝ, E)]
  {Dpos : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ 1}
  {Dneg : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ 1}
  {hD : IsChiralSpinDiracPair o Dpos Dneg}

private theorem spinNorm_eq_norm_spinToFrame {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Q : SpinFramePatch hdim o P S) {x : M}
    (hx : x ∈ Q.norm.frameSet) (s : SpinSpace P x) :
    spinNorm P x s = ‖spinToFrame Q hx s‖ := by
  rw [spinNorm_eq_norm]
  exact (LinearIsometryEquiv.norm_map (Q.spinBasisAt hx).repr s).symm

private theorem spinMatToCLM_one (d : ℕ) :
    spinMatToCLM ((fun b a : Fin d ↦ if b = a then (1 : ℝ) else 0) :
        Matrix (Fin d) (Fin d) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  ext v b
  have h1 := spinMatToCLM_apply_coord
    ((fun b a : Fin d ↦ if b = a then (1 : ℝ) else 0) : Matrix (Fin d) (Fin d) ℝ) v b
  rw [h1]
  simp

private theorem localSpinParametrixPoly_zero_diag {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (i : Fin C.numPatches) (N : ℕ) (u : EuclideanSpace ℝ (Fin (4 * (k + 1)))) :
    localSpinParametrixPoly C i N 0 (u, 0) =
      ContinuousLinearMap.id ℝ (SpinCoordSpace Fpos Fneg) := by
  rw [localSpinParametrixPoly_def,
    (C.cutoff i).one_of_mem_closedBall (Metric.mem_closedBall_self (C.cutoff i).rIn_pos.le),
    one_smul, Finset.sum_range_succ']
  have hzero : ∑ m ∈ Finset.range N, ((0 : ℝ) ^ (m + 1)) •
      (C.patch i).spinTransportCoeffCoord (m + 1) (u, 0) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by rw [zero_pow (Nat.succ_ne_zero m), zero_smul]
  rw [hzero, zero_add, pow_zero, one_smul, SpinFramePatch.spinTransportCoeffCoord_zero]

private theorem spinRadialMat_diag_eq_one {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Q : SpinFramePatch hdim o P S)
    {y : M} (hy : y ∈ Q.norm.baseSet) :
    Q.spinRadialMat (Q.norm.chartToV y, 0) = fun b a ↦ if b = a then (1 : ℝ) else 0 := by
  funext b a
  have h0 : (0 : EuclideanSpace ℝ (Fin (4 * (k + 1)))) ∈ Metric.ball 0 Q.norm.radius :=
    Metric.mem_ball_self Q.norm.radius_pos
  have hm := Q.spinRadialMat_eq y hy 0 h0 b a
  dsimp only at hm
  let hy_fr := Q.norm.baseSet_subset_frameSet hy
  let e_y := Q.norm.frameBasisAt hy_fr
  let v0 : TangentSpace 𝓘(ℝ, E) y := e_y.repr.symm 0
  have hv0 : v0 = 0 := map_zero _
  have hpar0 : spinParallel P S y v0 (Q.spinFrame a y) ≍ Q.spinFrame a y := by
    have h1 : spinParallel P S y v0 (Q.spinFrame a y) ≍
        spinParallel P S y 0 (Q.spinFrame a y) := by
      rw [hv0]
    exact h1.trans (heq_radialParallelBundle_zero (spinCov P S)
      (isMetricCompatible_spinCov P S) y (Q.spinFrame a y))
  have hinner : ∀ (z₁ z₂ : M) (_hz : z₁ = z₂) (s₁ : SpinSpace P z₁) (s₂ : SpinSpace P z₂),
      s₁ ≍ s₂ →
      ⟪Q.spinFrame b z₁, s₁⟫_ℝ = ⟪Q.spinFrame b z₂, s₂⟫_ℝ := by
    rintro _ _ rfl _ _ rfl; rfl
  have hexp0 : riemannianExp 𝓘(ℝ, E) M y v0 = y := by
    rw [hv0, riemannianExp_zero]
  rw [hm]
  refine (hinner (riemannianExp 𝓘(ℝ, E) M y v0) y hexp0 _ (Q.spinFrame a y) hpar0).trans ?_
  rw [← Q.spinBasisAt_apply hy_fr b, ← Q.spinBasisAt_apply hy_fr a]
  exact orthonormal_iff_ite.mp (Q.spinBasisAt hy_fr).orthonormal b a

private theorem localSpinParametrixFrameEnd_mem_dom_coord'
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches) (N : ℕ)
    {t : ℝ} (ht : 0 < t) {x y : M} (h : (y, x) ∈ (C.patch i).norm.dom) :
    ∃ A : SpinKernelFiber P x y,
      localSpinParametrixFrameEnd C i N t ((C.patch i).norm.chartToV y,
          (C.patch i).norm.logMap (y, x)) =
        spinFrameKernelCoord (C.patch i) (C.patch i)
          ((C.patch i).norm.snd_mem_frameSet_of_mem_dom h)
          ((C.patch i).norm.baseSet_subset_frameSet
            (((C.patch i).norm.mem_dom_iff (y, x)).mp h).1) A := by
  let Q := C.patch i
  have hy : y ∈ Q.norm.baseSet := ((Q.norm.mem_dom_iff (y, x)).mp h).1
  rcases ((Q.norm.mem_dom_iff (y, x)).mp h).2 with ⟨v, hv, hxv⟩
  change riemannianExp 𝓘(ℝ, E) M y v = x at hxv
  let e_y := Q.norm.frameBasisAt (Q.norm.baseSet_subset_frameSet hy)
  let ξ := e_y.repr v
  have hξ : ξ ∈ Metric.ball 0 Q.norm.radius := by
    rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
    simpa [Metric.mem_ball, dist_zero_right] using hv
  have hlog : Q.norm.logMap (y, x) = ξ := by
    rw [← hxv, Q.norm.logMap_eq y hy v hv, frameOrthonormalBasis_eq_frameBasisAt Q.norm]
  have hpt : riemannianExp 𝓘(ℝ, E) M y (e_y.repr.symm ξ) = x := by
    rw [LinearIsometryEquiv.symm_apply_apply, hxv]
  have hcast : ∀ {z₁ z₂ : M} (_hz : z₁ = z₂)
      (hz₁ : z₁ ∈ Q.norm.frameSet) (hz₂ : z₂ ∈ Q.norm.frameSet)
      (B₁ : SpinKernelFiber P z₁ y),
      localSpinParametrixFrameEnd C i N t (Q.norm.chartToV y, ξ) =
        spinFrameKernelCoord Q Q hz₁ (Q.norm.baseSet_subset_frameSet hy) B₁ →
      ∃ B₂ : SpinKernelFiber P z₂ y,
        localSpinParametrixFrameEnd C i N t (Q.norm.chartToV y, ξ) =
          spinFrameKernelCoord Q Q hz₂ (Q.norm.baseSet_subset_frameSet hy) B₂ := by
    rintro _ _ rfl _ _ B₁ hB₁
    exact ⟨B₁, hB₁⟩
  rw [hlog]
  exact hcast hpt _ _ _ (localSpinParametrixFrameEnd_eq_coord C i N ht hy hξ)

private theorem exists_approx_id_spinParametrixTerm_near {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (i : Fin C.numPatches) (N : ℕ) {σ : Π x : M, SpinSpace P x}
    (hσ : IsSmoothSpinor P 0 σ) {Mσ : ℝ} (hMσ_nn : 0 ≤ Mσ)
    (hMσ_le : ∀ z : M, spinNorm P z (σ z) ≤ Mσ)
    {ε : ℝ} (hε : 0 < ε) {x₀ : M} (hx₀_base : x₀ ∈ (C.patch i).norm.baseSet) :
    ∃ W : Set M, IsOpen W ∧ x₀ ∈ W ∧ ∃ δ₀ > 0,
      ∀ t ∈ Set.Ioo (0 : ℝ) δ₀, ∀ x ∈ W,
        spinNorm P x ((∫ z, spinParametrixTerm C i N t x z (σ z)
            ∂riemannianVolume 𝓘(ℝ, E) M) - C.pou i x • σ x) < ε := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  let _ : ∀ x : M, FiniteDimensional ℝ (SpinSpace P x) := fun x ↦
    VectorBundle.finiteDimensional ℝ (Fpos × Fneg) (SpinSpace P) x
  let _ : ∀ x : M, CompleteSpace (SpinSpace P x) := fun x ↦
    FiniteDimensional.completeSpace ℝ (SpinSpace P x)
  let Q := C.patch i
  let V := EuclideanSpace ℝ (Fin (4 * (k + 1)))
  let volM : ℝ := (riemannianVolume 𝓘(ℝ, E) M Set.univ).toReal
  let u₀ := Q.norm.chartToV x₀
  have hu₀_base : u₀ ∈ Q.norm.baseCoord := Q.norm.chartToV_mem_baseCoord hx₀_base
  have hu₀_fr : u₀ ∈ Q.norm.frameCoord :=
    Q.norm.chartToV_mem_frameCoord (Q.norm.baseSet_subset_frameSet hx₀_base)
  obtain ⟨L⟩ := exists_localLogInv Q.norm Q.norm hu₀_fr hu₀_base rfl
  have hcb_sub : Metric.closedBall u₀ L.uRad ⊆ Q.norm.frameCoord :=
    (Metric.closedBall_subset_ball (by linarith [L.uRad_pos])).trans L.ball_u_subset
  let W : Set M := Q.norm.chartFromV '' Metric.ball u₀ L.uRad
  have hW_open : IsOpen W := isOpen_chartFromV_image_ball Q.norm
    (Metric.ball_subset_closedBall.trans hcb_sub)
  have hx₀_W : x₀ ∈ W :=
    ⟨u₀, Metric.mem_ball_self L.uRad_pos,
      Q.norm.chartFromV_chartToV (Q.norm.baseSet_subset_frameSet hx₀_base)⟩
  let Uhalf : Set M := Q.norm.frameSet ∩ Q.norm.chartToV ⁻¹' Metric.ball u₀ (L.vRad / 2)
  have hUhalf_open : IsOpen Uhalf :=
    Q.norm.contMDiffOn_chartToV.continuousOn.isOpen_inter_preimage
      Q.norm.isOpen_frameSet Metric.isOpen_ball
  have hdisj : Disjoint (Q.norm.chartFromV '' Metric.closedBall u₀ L.uRad) Uhalfᶜ := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ hnot
    exact hnot ⟨Q.norm.baseSet_subset_frameSet (L.diag_mem_ball u hu).1,
      (L.diag_mem_ball u hu).2⟩
  obtain ⟨Bfar, hBfar_nn, hBfar_le⟩ :=
    exists_bound_hsNorm_spinParametrixTerm_offDiag C i N 2 one_pos Q
      (isCompact_closedBall u₀ L.uRad) hcb_sub hUhalf_open.isClosed_compl hdisj
  let B_tgt : Set (V × V) := Metric.ball u₀ (2 * L.uRad) ×ˢ Metric.ball 0 L.ξRad
  let G : ℝ × V × V → SpinCoordSpace Fpos Fneg := fun p ↦
    let t := p.1; let u := p.2.1; let ξ := p.2.2
    (L.jac (u, ξ) * Q.norm.chartVolDensity (L.ψ (u, ξ)) * L.bump (L.ψ (u, ξ)) *
      C.pou i (Q.norm.chartFromV (L.ψ (u, ξ))) *
      (Real.sqrt (Q.norm.jacobianCoord (L.ψ (u, ξ), ξ)))⁻¹) •
      ((spinMatToCLM (Q.spinRadialMat (L.ψ (u, ξ), ξ))).comp
        (localSpinParametrixPoly C i N t (L.ψ (u, ξ), ξ))
        (WithLp.toLp 2 (fun a ↦
          ⟪Q.spinFrame a (Q.norm.chartFromV (L.ψ (u, ξ))),
            σ (Q.norm.chartFromV (L.ψ (u, ξ)))⟫_ℝ)))
  have hpair_maps : MapsTo (fun q : V × V ↦ (L.ψ q, q.2)) B_tgt Q.norm.paramDom :=
    fun q hq ↦ by
      refine ⟨L.ψ_mem_baseCoord q hq, ?_⟩
      have hq2 : ‖q.2‖ < L.ξRad := by simpa [Metric.mem_ball, dist_zero_right] using hq.2
      rw [Metric.mem_ball, dist_zero_right]
      linarith [L.ξRad_lt_radius, Q.norm.radius_pos]
  have hG_cont : ContinuousOn G (Set.univ ×ˢ B_tgt) := by
    have hψ_c : ContinuousOn (fun p : ℝ × V × V ↦ L.ψ p.2) (Set.univ ×ˢ B_tgt) :=
      L.contDiffOn_ψ.continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2
    have hcf_c : ContinuousOn (fun p : ℝ × V × V ↦ Q.norm.chartFromV (L.ψ p.2))
        (Set.univ ×ˢ B_tgt) :=
      Q.norm.contMDiffOn_chartFromV.continuousOn.comp hψ_c fun _ hp ↦
        L.ψ_mem_baseCoord _ hp.2
    have hpair_c : ContinuousOn (fun p : ℝ × V × V ↦ (L.ψ p.2, p.2.2))
        (Set.univ ×ˢ B_tgt) :=
      hψ_c.prodMk (continuous_snd.continuousOn.comp continuousOn_snd (Set.mapsTo_univ _ _))
    have hvol_c : ContinuousOn (fun p : ℝ × V × V ↦ Q.norm.chartVolDensity (L.ψ p.2))
        (Set.univ ×ˢ B_tgt) :=
      Q.norm.contDiffOn_chartVolDensity.continuousOn.comp hψ_c fun _ hp ↦ by
        have hv := L.ψ_mem_baseCoord _ hp.2
        exact Q.norm.chartToV_chartFromV hv ▸
          Q.norm.chartToV_mem_frameCoord
            (Q.norm.baseSet_subset_frameSet (Q.norm.chartFromV_mem_baseSet hv))
    have hjac_inv_c : ContinuousOn (fun p : ℝ × V × V ↦
        (Real.sqrt (Q.norm.jacobianCoord (L.ψ p.2, p.2.2)))⁻¹) (Set.univ ×ˢ B_tgt) :=
      (Real.continuous_sqrt.comp_continuousOn
        (Q.norm.contDiffOn_jacobianCoord.continuousOn.comp hpair_c
          fun _ hp ↦ hpair_maps hp.2)).inv₀
          fun _ hp ↦ (Real.sqrt_pos.mpr (Q.norm.jacobianCoord_pos (hpair_maps hp.2))).ne'
    have hsc_c : ContinuousOn (fun p : ℝ × V × V ↦
        L.jac p.2 * Q.norm.chartVolDensity (L.ψ p.2) * L.bump (L.ψ p.2) *
          C.pou i (Q.norm.chartFromV (L.ψ p.2)) *
          (Real.sqrt (Q.norm.jacobianCoord (L.ψ p.2, p.2.2)))⁻¹) (Set.univ ×ˢ B_tgt) :=
      ((((L.contDiffOn_jac.continuousOn.comp continuousOn_snd
        (fun _ (hp : _ ∈ Set.univ ×ˢ B_tgt) ↦ hp.2)).mul hvol_c).mul
        (L.bump.continuous.comp_continuousOn hψ_c)).mul
          ((C.pou i).2.continuous.comp_continuousOn hcf_c)).mul hjac_inv_c
    have hrad_c : ContinuousOn (fun p : ℝ × V × V ↦
        spinMatToCLM (Q.spinRadialMat (L.ψ p.2, p.2.2))) (Set.univ ×ˢ B_tgt) :=
      (contDiffOn_spinMatToCLM Q.contDiffOn_spinRadialMat).continuousOn.comp
        hpair_c fun _ hp ↦ hpair_maps hp.2
    have hpoly_c : ContinuousOn (fun p : ℝ × V × V ↦
        localSpinParametrixPoly C i N p.1 (L.ψ p.2, p.2.2)) (Set.univ ×ˢ B_tgt) := by
      have hEq : (fun p : ℝ × V × V ↦
          localSpinParametrixPoly C i N p.1 (L.ψ p.2, p.2.2)) =
          fun p ↦ C.cutoff i p.2.2 • ∑ m ∈ Finset.range (N + 1),
            (p.1 ^ m) • Q.spinTransportCoeffCoord m (L.ψ p.2, p.2.2) :=
        funext fun p ↦ localSpinParametrixPoly_def C i N p.1 _
      rw [hEq]
      exact ((C.cutoff i).continuous.comp_continuousOn
        (continuous_snd.continuousOn.comp continuousOn_snd (Set.mapsTo_univ _ _))).smul
        (continuousOn_finsetSum _ fun m _ ↦
          (continuousOn_fst.pow m).smul
            ((Q.contDiffOn_spinTransportCoeffCoord m).continuousOn.comp hpair_c
              fun _ hp ↦ hpair_maps hp.2))
    have hσ_c : ContinuousOn (fun p : ℝ × V × V ↦
        WithLp.toLp 2 (fun a ↦ ⟪Q.spinFrame a (Q.norm.chartFromV (L.ψ p.2)),
          σ (Q.norm.chartFromV (L.ψ p.2))⟫_ℝ)) (Set.univ ×ˢ B_tgt) :=
      (continuousOn_spinToFrame_of_isSmoothSpinor Q hσ).comp hcf_c fun _ hp ↦
        Q.norm.baseSet_subset_frameSet (Q.norm.chartFromV_mem_baseSet
          (L.ψ_mem_baseCoord _ hp.2))
    exact hsc_c.smul ((hrad_c.clm_comp hpoly_c).clm_apply hσ_c)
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
  have hG_diag : ∀ (u) (hu : u ∈ Metric.closedBall u₀ L.uRad),
      G (0, u, 0) = C.pou i (Q.norm.chartFromV u) •
        spinToFrame Q (Q.norm.chartFromV_mem_frameSet (hcb_sub hu))
          (σ (Q.norm.chartFromV u)) := fun u hu ↦ by
    have hψ0 : L.ψ (u, 0) = u := by
      rw [L.ψ_zero u hu, Q.norm.chartToV_chartFromV_of_frameCoord (hcb_sub hu)]
    have hvol_jac : L.jac (u, 0) * Q.norm.chartVolDensity (L.ψ (u, 0)) = 1 := by
      rw [mul_comm]; exact L.chartVolDensity_mul_jac_zero u hu
    have hbump1 : L.bump (L.ψ (u, 0)) = 1 := by
      rw [hψ0]
      have hmem := (L.diag_mem_ball u hu).2
      rw [Q.norm.chartToV_chartFromV_of_frameCoord (hcb_sub hu)] at hmem
      exact L.bump.one_of_mem_closedBall (by
        rw [L.bump_rIn]; exact Metric.ball_subset_closedBall hmem)
    have hx_base : Q.norm.chartFromV u ∈ Q.norm.baseSet := (L.diag_mem_ball u hu).1
    have hjac0 : Q.norm.jacobianCoord (u, 0) = 1 := by
      have h1 := Q.norm.jacobianCoord_zero hx_base
      rwa [Q.norm.chartToV_chartFromV_of_frameCoord (hcb_sub hu)] at h1
    have hrad0 : Q.spinRadialMat (u, 0) = fun b a ↦ if b = a then (1 : ℝ) else 0 := by
      have h1 := spinRadialMat_diag_eq_one Q hx_base
      rwa [Q.norm.chartToV_chartFromV_of_frameCoord (hcb_sub hu)] at h1
    dsimp only [G]
    rw [hvol_jac, hbump1, mul_one, hψ0, hjac0, Real.sqrt_one, inv_one, mul_one, one_mul,
      hrad0, spinMatToCLM_one, localSpinParametrixPoly_zero_diag,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.id_apply,
      ← spinToFrame_eq_toLp Q (Q.norm.chartFromV_mem_frameSet (hcb_sub hu))]
  obtain ⟨R, hR_pos, hR_tail⟩ := exists_radius_gaussian_tail_lt (k + 1)
    (show 0 < ε / (8 * (M_G + 1)) by positivity)
  have hG_uc : UniformContinuousOn G K_G :=
    hK_G_comp.uniformContinuousOn_of_continuous (hG_cont.mono hK_G_sub)
  obtain ⟨η_uc, hη_uc_pos, hη_uc_le⟩ :=
    Metric.uniformContinuousOn_iff.mp hG_uc (ε / 4) (by linarith)
  let η : ℝ := min (min η_uc (L.ξRad / 2)) 1
  have hη_pos : 0 < η := lt_min (lt_min hη_uc_pos (by linarith [L.ξRad_pos])) one_pos
  let δ₀ : ℝ := min (min (η / 2) ((η / (2 * R)) ^ 2))
    (min 1 (Real.sqrt (ε / (4 * (Bfar * Mσ * volM + 1)))))
  have hδ₀_pos : 0 < δ₀ := by
    have h1 : 0 < η / 2 := by linarith
    have h2 : 0 < (η / (2 * R)) ^ 2 := by positivity
    have h3 : 0 < Real.sqrt (ε / (4 * (Bfar * Mσ * volM + 1))) :=
      Real.sqrt_pos.mpr (by positivity)
    exact lt_min (lt_min h1 h2) (lt_min one_pos h3)
  refine ⟨W, hW_open, hx₀_W, δ₀, hδ₀_pos, fun t ht x hxW ↦ ?_⟩
  rcases hxW with ⟨u, hu_ball, rfl⟩
  have hu_cb : u ∈ Metric.closedBall u₀ L.uRad := Metric.ball_subset_closedBall hu_ball
  have hu_open : u ∈ Metric.ball u₀ (2 * L.uRad) :=
    Metric.closedBall_subset_ball (by linarith [L.uRad_pos]) hu_cb
  have ht_le1 : t ≤ 1 := ht.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht_Ioc : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, ht_le1⟩
  let ηM : M → ℝ := Set.indicator Q.norm.frameSet (fun z ↦ L.bump (Q.norm.chartToV z))
  have hηM_cont : Continuous ηM := L.continuous_bump_chartToV
  have hcont_ap := continuous_spinParametrixTerm_apply C i N ht.1 (Q.norm.chartFromV u) hσ
  have hnear_int : Integrable (fun z ↦ ηM z •
      spinParametrixTerm C i N t (Q.norm.chartFromV u) z (σ z))
      (riemannianVolume 𝓘(ℝ, E) M) :=
    (hηM_cont.smul hcont_ap).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfar_int : Integrable (fun z ↦ (1 - ηM z) •
      spinParametrixTerm C i N t (Q.norm.chartFromV u) z (σ z))
      (riemannianVolume 𝓘(ℝ, E) M) :=
    ((continuous_const.sub hηM_cont).smul hcont_ap).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsplit : (∫ z, spinParametrixTerm C i N t (Q.norm.chartFromV u) z (σ z)
          ∂riemannianVolume 𝓘(ℝ, E) M) - C.pou i (Q.norm.chartFromV u) •
          σ (Q.norm.chartFromV u) =
      ((∫ z, ηM z • spinParametrixTerm C i N t (Q.norm.chartFromV u) z (σ z)
          ∂riemannianVolume 𝓘(ℝ, E) M) - C.pou i (Q.norm.chartFromV u) •
          σ (Q.norm.chartFromV u)) +
      (∫ z, (1 - ηM z) • spinParametrixTerm C i N t (Q.norm.chartFromV u) z (σ z)
          ∂riemannianVolume 𝓘(ℝ, E) M) := by
    have hsum : ∫ z, spinParametrixTerm C i N t (Q.norm.chartFromV u) z (σ z)
          ∂riemannianVolume 𝓘(ℝ, E) M =
        (∫ z, ηM z • spinParametrixTerm C i N t (Q.norm.chartFromV u) z (σ z)
          ∂riemannianVolume 𝓘(ℝ, E) M) +
        (∫ z, (1 - ηM z) • spinParametrixTerm C i N t (Q.norm.chartFromV u) z (σ z)
          ∂riemannianVolume 𝓘(ℝ, E) M) := by
      rw [← integral_add hnear_int hfar_int]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only; rw [← add_smul, add_sub_cancel, one_smul]
    rw [hsum]; abel
  rw [hsplit]
  refine lt_of_le_of_lt (spinNorm_add_le P _ _ _) ?_
  have hx_fr : Q.norm.chartFromV u ∈ Q.norm.frameSet :=
    Q.norm.chartFromV_mem_frameSet (hcb_sub hu_cb)
  have hnear_lt : spinNorm P (Q.norm.chartFromV u)
      ((∫ z, ηM z • spinParametrixTerm C i N t (Q.norm.chartFromV u) z (σ z)
          ∂riemannianVolume 𝓘(ℝ, E) M) - C.pou i (Q.norm.chartFromV u) •
          σ (Q.norm.chartFromV u)) < 3 * ε / 4 := by
    rw [spinNorm_eq_norm_spinToFrame Q hx_fr, map_sub]
    have hcomm := ContinuousLinearMap.integral_comp_comm (spinToFrame Q hx_fr) hnear_int
    rw [← hcomm]
    have hsupp_fr : Function.support (fun z ↦ spinToFrame Q hx_fr
        (ηM z • spinParametrixTerm C i N t (Q.norm.chartFromV u) z (σ z))) ⊆
        Q.norm.frameSet := fun z hz ↦ by
      by_contra hnot
      have h0 : ηM z = 0 := Set.indicator_of_notMem hnot _
      exact hz (by simp [h0])
    have hmeas_sp : AEStronglyMeasurable (fun z ↦ spinToFrame Q hx_fr
        (ηM z • spinParametrixTerm C i N t (Q.norm.chartFromV u) z (σ z)))
        (riemannianVolume 𝓘(ℝ, E) M) :=
      ((spinToFrame Q hx_fr).continuous.comp (hηM_cont.smul hcont_ap)).aestronglyMeasurable
    rw [Q.norm.integral_eq_setIntegral_chartFromV_of_support_subset hmeas_sp hsupp_fr]
    have hEq_v : ∀ v ∈ Q.norm.frameCoord,
        Q.norm.chartVolDensity v • spinToFrame Q hx_fr
          (ηM (Q.norm.chartFromV v) • spinParametrixTerm C i N t (Q.norm.chartFromV u)
            (Q.norm.chartFromV v) (σ (Q.norm.chartFromV v))) =
        Q.norm.chartVolDensity v • (L.bump v • spinToFrame Q hx_fr
          (spinParametrixTerm C i N t (Q.norm.chartFromV u) (Q.norm.chartFromV v)
            (σ (Q.norm.chartFromV v)))) := fun v hv ↦ by
      simp only [ηM, Set.indicator_of_mem (Q.norm.chartFromV_mem_frameSet hv),
        Q.norm.chartToV_chartFromV_of_frameCoord hv, map_smul]
    rw [setIntegral_congr_fun Q.norm.isOpen_frameCoord.measurableSet hEq_v]
    have hsupp_v : Function.support (fun v ↦ Q.norm.chartVolDensity v •
        (L.bump v • spinToFrame Q hx_fr (spinParametrixTerm C i N t (Q.norm.chartFromV u)
          (Q.norm.chartFromV v) (σ (Q.norm.chartFromV v))))) ⊆ Metric.ball u₀ L.vRad :=
      fun v hv ↦ by
        by_contra hnot
        have h0 : L.bump v = 0 :=
          L.bump.zero_of_le_dist (by rw [L.bump_rOut]; exact not_lt.mp hnot)
        exact hv (by simp [h0])
    rw [L.integral_eq_ball hu_cb hsupp_v]
    have hEq_ξ : ∀ ξ ∈ Metric.ball (0 : V) L.ξRad,
        L.jac (u, ξ) • (Q.norm.chartVolDensity (L.ψ (u, ξ)) •
          (L.bump (L.ψ (u, ξ)) • spinToFrame Q hx_fr
            (spinParametrixTerm C i N t (Q.norm.chartFromV u)
              (Q.norm.chartFromV (L.ψ (u, ξ))) (σ (Q.norm.chartFromV (L.ψ (u, ξ))))))) =
        (((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹ * scaledGaussian (4 * (k + 1)) t ξ) •
          G (t, u, ξ) := by
      intro ξ hξ
      have hqB : (u, ξ) ∈ B_tgt := ⟨hu_open, hξ⟩
      have hdom : (Q.norm.chartFromV (L.ψ (u, ξ)), Q.norm.chartFromV u) ∈ Q.norm.dom :=
        L.pair_mem_dom (u, ξ) hqB
      have hlog : Q.norm.logMap (Q.norm.chartFromV (L.ψ (u, ξ)), Q.norm.chartFromV u) = ξ :=
        L.logMap_ψ (u, ξ) hqB
      have hz_base : Q.norm.chartFromV (L.ψ (u, ξ)) ∈ Q.norm.baseSet :=
        ((Q.norm.mem_dom_iff _).mp hdom).1
      have hz_fr : Q.norm.chartFromV (L.ψ (u, ξ)) ∈ Q.norm.frameSet :=
        Q.norm.baseSet_subset_frameSet hz_base
      have hchart : Q.norm.chartToV (Q.norm.chartFromV (L.ψ (u, ξ))) = L.ψ (u, ξ) :=
        Q.norm.chartToV_chartFromV (L.ψ_mem_baseCoord (u, ξ) hqB)
      rw [spinParametrixTerm_of_mem_dom C i N t hdom, smul_apply, map_smul]
      obtain ⟨A, hA⟩ := localSpinParametrixFrameEnd_mem_dom_coord' C i N ht.1 hdom
      rw [hA, spinFrameToKernel_spinFrameKernelCoord,
        spinFrameKernelCoord_comp_apply Q Q hx_fr hz_fr, ← hA, hchart, hlog,
        localSpinParametrixFrameEnd_def, smul_apply]
      dsimp only [G]
      rw [← spinToFrame_eq_toLp Q hz_fr]
      simp only [smul_smul]
      congr 1; ring
    rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet hEq_ξ,
      setIntegral_scaledGaussian_smul_eq (k + 1) ht.1 (fun ξ ↦ G (t, u, ξ))]
    have htarget : spinToFrame Q hx_fr
        (C.pou i (Q.norm.chartFromV u) • σ (Q.norm.chartFromV u)) =
        ∫ w : V, (((4 * Real.pi) ^ (2 * (k + 1)))⁻¹ * stdGaussian (4 * (k + 1)) w) •
          G (0, u, 0) := by
      rw [integral_smul_const, integral_inv_four_pi_pow_mul_stdGaussian (k + 1), one_smul,
        hG_diag u hu_cb, map_smul]
    rw [htarget]
    let gw : V → ℝ := fun w ↦
      ((4 * Real.pi) ^ (2 * (k + 1)))⁻¹ * stdGaussian (4 * (k + 1)) w
    have hgw_nn : ∀ w, 0 ≤ gw w := fun w ↦ mul_nonneg (by positivity) (stdGaussian_pos _ _).le
    have hgw_int : Integrable gw := (integrable_stdGaussian (4 * (k + 1))).const_mul _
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
              _ = 1 := integral_inv_four_pi_pow_mul_stdGaussian (k + 1)
          · exact mul_le_mul_of_nonneg_right hR_tail.le (by positivity)
      _ < 3 * ε / 4 := by
          have hfrac : (ε / (8 * (M_G + 1))) * (2 * M_G) < ε / 4 := by
            have hpos : 0 < 8 * (M_G + 1) := by positivity
            rw [div_mul_eq_mul_div, div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
            nlinarith
          linarith
  have hfar_lt : spinNorm P (Q.norm.chartFromV u)
      (∫ z, (1 - ηM z) • spinParametrixTerm C i N t (Q.norm.chartFromV u) z (σ z)
        ∂riemannianVolume 𝓘(ℝ, E) M) < ε / 4 := by
    rw [spinNorm_eq_norm_spinToFrame Q hx_fr]
    have hcomm := ContinuousLinearMap.integral_comp_comm (spinToFrame Q hx_fr) hfar_int
    rw [← hcomm]
    have hpt : ∀ z : M, ‖spinToFrame Q hx_fr
        ((1 - ηM z) • spinParametrixTerm C i N t (Q.norm.chartFromV u) z (σ z))‖ ≤
        Bfar * t ^ 2 * Mσ := fun z ↦ by
      rw [← spinNorm_eq_norm_spinToFrame Q hx_fr]
      by_cases hzU : z ∈ Uhalf
      · have h1 : ηM z = 1 := by
          dsimp only [ηM]; rw [Set.indicator_of_mem hzU.1]
          exact L.bump.one_of_mem_closedBall (by
            rw [L.bump_rIn]; exact Metric.ball_subset_closedBall hzU.2)
        rw [h1, sub_self, zero_smul, spinNorm_zero]; positivity
      · rw [spinNorm_smul]
        have h1m : |1 - ηM z| ≤ 1 := by
          have h0 : 0 ≤ ηM z := Set.indicator_nonneg (fun _ _ ↦ L.bump.nonneg) z
          have h1 : ηM z ≤ 1 := by
            by_cases hzf : z ∈ Q.norm.frameSet
            · dsimp only [ηM]; rw [Set.indicator_of_mem hzf]; exact L.bump.le_one
            · dsimp only [ηM]; rw [Set.indicator_of_notMem hzf]; exact zero_le_one
          rw [abs_of_nonneg (by linarith)]; linarith
        calc |1 - ηM z| * spinNorm P (Q.norm.chartFromV u)
                (spinParametrixTerm C i N t (Q.norm.chartFromV u) z (σ z))
            ≤ 1 * (spinKernelHSNorm P (spinParametrixTerm C i N t (Q.norm.chartFromV u) z) *
                spinNorm P z (σ z)) :=
              mul_le_mul h1m (spinNorm_apply_le P _ _) (spinNorm_nonneg P _ _) zero_le_one
          _ ≤ Bfar * t ^ 2 * Mσ := by
              rw [one_mul]
              exact mul_le_mul (hBfar_le t ht_Ioc z hzU u hu_cb) (hMσ_le z)
                (spinNorm_nonneg P _ _) (by positivity)
    have hfar_sp_int : Integrable (fun z ↦ spinToFrame Q hx_fr
        ((1 - ηM z) • spinParametrixTerm C i N t (Q.norm.chartFromV u) z (σ z)))
        (riemannianVolume 𝓘(ℝ, E) M) :=
      ((spinToFrame Q hx_fr).continuous.comp
        ((continuous_const.sub hηM_cont).smul hcont_ap)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have htsq_lt : t ^ 2 < ε / (4 * (Bfar * Mσ * volM + 1)) := by
      have ht_lt : t < Real.sqrt (ε / (4 * (Bfar * Mσ * volM + 1))) :=
        ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hsq := sq_lt_sq'
        (by linarith [ht.1, Real.sqrt_nonneg (ε / (4 * (Bfar * Mσ * volM + 1)))]) ht_lt
      rwa [Real.sq_sqrt (by positivity)] at hsq
    calc ‖∫ z, spinToFrame Q hx_fr
              ((1 - ηM z) • spinParametrixTerm C i N t (Q.norm.chartFromV u) z (σ z))
              ∂riemannianVolume 𝓘(ℝ, E) M‖
        ≤ ∫ z, ‖spinToFrame Q hx_fr
              ((1 - ηM z) • spinParametrixTerm C i N t (Q.norm.chartFromV u) z (σ z))‖
              ∂riemannianVolume 𝓘(ℝ, E) M := norm_integral_le_integral_norm _
      _ ≤ ∫ _z : M, (Bfar * t ^ 2 * Mσ) ∂riemannianVolume 𝓘(ℝ, E) M :=
          integral_mono hfar_sp_int.norm (integrable_const _) hpt
      _ = (Bfar * Mσ * volM) * t ^ 2 := by
          rw [integral_const, smul_eq_mul, Measure.real]; ring
      _ ≤ (Bfar * Mσ * volM + 1) * t ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)
      _ < (Bfar * Mσ * volM + 1) * (ε / (4 * (Bfar * Mσ * volM + 1))) :=
          mul_lt_mul_of_pos_left htsq_lt (by positivity)
      _ = ε / 4 := by
          have hne : Bfar * Mσ * volM + 1 ≠ 0 := by positivity
          field_simp [hne]
  linarith

private theorem exists_approx_id_spinParametrixTerm_offDiag {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (i : Fin C.numPatches) (N : ℕ) {σ : Π x : M, SpinSpace P x}
    (hσ : IsSmoothSpinor P 0 σ) {Mσ : ℝ} (hMσ_nn : 0 ≤ Mσ)
    (hMσ_le : ∀ z : M, spinNorm P z (σ z) ≤ Mσ)
    {ε : ℝ} (hε : 0 < ε) {x₀ : M} (hx₀_base : x₀ ∉ (C.patch i).norm.baseSet) :
    ∃ W : Set M, IsOpen W ∧ x₀ ∈ W ∧ ∃ δ₀ > 0,
      ∀ t ∈ Set.Ioo (0 : ℝ) δ₀, ∀ x ∈ W,
        spinNorm P x ((∫ z, spinParametrixTerm C i N t x z (σ z)
            ∂riemannianVolume 𝓘(ℝ, E) M) - C.pou i x • σ x) < ε := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  let _ : ∀ x : M, FiniteDimensional ℝ (SpinSpace P x) := fun x ↦
    VectorBundle.finiteDimensional ℝ (Fpos × Fneg) (SpinSpace P) x
  let _ : ∀ x : M, CompleteSpace (SpinSpace P x) := fun x ↦
    FiniteDimensional.completeSpace ℝ (SpinSpace P x)
  let volM : ℝ := (riemannianVolume 𝓘(ℝ, E) M Set.univ).toReal
  obtain ⟨r, hr⟩ := C.normCover.exists_mem_support x₀
  let Qx := C.patch r
  have hx₀_Q : x₀ ∈ Qx.norm.frameSet :=
    Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet r hr)
  let u₀ := Qx.norm.chartToV x₀
  have hopen_u : IsOpen {u ∈ Qx.norm.frameCoord | Qx.norm.chartFromV u ∉ tsupport (C.pou i)} :=
    Qx.norm.contMDiffOn_chartFromV_frameCoord.continuousOn.isOpen_inter_preimage
      Qx.norm.isOpen_frameCoord (isClosed_tsupport _).isOpen_compl
  have hu₀_mem :
      u₀ ∈ {u ∈ Qx.norm.frameCoord | Qx.norm.chartFromV u ∉ tsupport (C.pou i)} :=
    ⟨Qx.norm.chartToV_mem_frameCoord hx₀_Q, fun hm ↦
      hx₀_base (C.normCover.tsupport_subset_baseSet i
        (by rwa [Qx.norm.chartFromV_chartToV hx₀_Q] at hm))⟩
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hopen_u u₀ hu₀_mem
  have hcb_sub : Metric.closedBall u₀ (ρ / 2) ⊆ Qx.norm.frameCoord := fun u hu ↦
    (hρ_sub (Metric.closedBall_subset_ball (by linarith) hu)).1
  let W : Set M := Qx.norm.chartFromV '' Metric.ball u₀ (ρ / 2)
  have hW_open : IsOpen W := isOpen_chartFromV_image_ball Qx.norm
    (Metric.ball_subset_closedBall.trans hcb_sub)
  have hx₀_W : x₀ ∈ W :=
    ⟨u₀, Metric.mem_ball_self (by linarith), Qx.norm.chartFromV_chartToV hx₀_Q⟩
  have hdisj : Disjoint (Qx.norm.chartFromV '' Metric.closedBall u₀ (ρ / 2))
      (tsupport (C.pou i)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ hmem
    exact (hρ_sub (Metric.closedBall_subset_ball (by linarith) hu)).2 hmem
  obtain ⟨Boff, hBoff_nn, hBoff_le⟩ :=
    exists_bound_hsNorm_spinParametrixTerm_offDiag C i N 2 one_pos Qx
      (isCompact_closedBall u₀ (ρ / 2)) hcb_sub (isClosed_tsupport _) hdisj
  let δ₀ : ℝ := min 1 (Real.sqrt (ε / (Boff * Mσ * volM + 1)))
  have hδ₀_pos : 0 < δ₀ := lt_min one_pos (Real.sqrt_pos.mpr (by positivity))
  refine ⟨W, hW_open, hx₀_W, δ₀, hδ₀_pos, fun t ht x hxW ↦ ?_⟩
  rcases hxW with ⟨u, hu_ball, rfl⟩
  have hu_cb : u ∈ Metric.closedBall u₀ (ρ / 2) := Metric.ball_subset_closedBall hu_ball
  have hx_fr : Qx.norm.chartFromV u ∈ Qx.norm.frameSet :=
    Qx.norm.chartFromV_mem_frameSet (hcb_sub hu_cb)
  have hpou0 : C.pou i (Qx.norm.chartFromV u) = 0 :=
    image_eq_zero_of_notMem_tsupport
      (hρ_sub (Metric.closedBall_subset_ball (by linarith) hu_cb)).2
  rw [hpou0, zero_smul, sub_zero, spinNorm_eq_norm_spinToFrame Qx hx_fr]
  have hcont_ap := continuous_spinParametrixTerm_apply C i N ht.1 (Qx.norm.chartFromV u) hσ
  have hint_ap : Integrable (fun z ↦ spinParametrixTerm C i N t (Qx.norm.chartFromV u) z (σ z))
      (riemannianVolume 𝓘(ℝ, E) M) :=
    hcont_ap.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcomm := ContinuousLinearMap.integral_comp_comm (spinToFrame Qx hx_fr) hint_ap
  rw [← hcomm]
  have hpt : ∀ z : M, ‖spinToFrame Qx hx_fr
      (spinParametrixTerm C i N t (Qx.norm.chartFromV u) z (σ z))‖ ≤
      Boff * t ^ 2 * Mσ := fun z ↦ by
    rw [← spinNorm_eq_norm_spinToFrame Qx hx_fr]
    by_cases hzt : z ∈ tsupport (C.pou i)
    · exact (spinNorm_apply_le P _ _).trans (mul_le_mul
        (hBoff_le t ⟨ht.1, ht.2.le.trans (min_le_left _ _)⟩ z hzt u hu_cb)
        (hMσ_le z) (spinNorm_nonneg P _ _) (by positivity))
    · have hnot : (Qx.norm.chartFromV u, z) ∉ C.normCover.paramSupport i := fun hm ↦
        hzt (C.normCover.snd_mem_tsupport_of_mem_paramSupport i hm)
      rw [spinParametrixTerm_eq_zero_of_not_mem_paramSupport C i N t hnot,
        zero_apply, spinNorm_zero]
      positivity
  have hsp_int : Integrable (fun z ↦ spinToFrame Qx hx_fr
      (spinParametrixTerm C i N t (Qx.norm.chartFromV u) z (σ z)))
      (riemannianVolume 𝓘(ℝ, E) M) :=
    ((spinToFrame Qx hx_fr).continuous.comp hcont_ap).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have htsq_lt : t ^ 2 < ε / (Boff * Mσ * volM + 1) := by
    have ht_lt : t < Real.sqrt (ε / (Boff * Mσ * volM + 1)) :=
      ht.2.trans_le (min_le_right _ _)
    have hsq := sq_lt_sq'
      (by linarith [ht.1, Real.sqrt_nonneg (ε / (Boff * Mσ * volM + 1))]) ht_lt
    rwa [Real.sq_sqrt (by positivity)] at hsq
  calc ‖∫ z, spinToFrame Qx hx_fr
            (spinParametrixTerm C i N t (Qx.norm.chartFromV u) z (σ z))
            ∂riemannianVolume 𝓘(ℝ, E) M‖
      ≤ ∫ z, ‖spinToFrame Qx hx_fr
            (spinParametrixTerm C i N t (Qx.norm.chartFromV u) z (σ z))‖
            ∂riemannianVolume 𝓘(ℝ, E) M := norm_integral_le_integral_norm _
    _ ≤ ∫ _z : M, (Boff * t ^ 2 * Mσ) ∂riemannianVolume 𝓘(ℝ, E) M :=
        integral_mono hsp_int.norm (integrable_const _) hpt
    _ = (Boff * Mσ * volM) * t ^ 2 := by rw [integral_const, smul_eq_mul, Measure.real]; ring
    _ ≤ (Boff * Mσ * volM + 1) * t ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)
    _ < (Boff * Mσ * volM + 1) * (ε / (Boff * Mσ * volM + 1)) :=
        mul_lt_mul_of_pos_left htsq_lt (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private theorem exists_approx_id_spinParametrixTerm {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (i : Fin C.numPatches) (N : ℕ) {σ : Π x : M, SpinSpace P x}
    (hσ : IsSmoothSpinor P 0 σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, ∀ x : M,
      spinNorm P x ((∫ z, spinParametrixTerm C i N t x z (σ z)
          ∂riemannianVolume 𝓘(ℝ, E) M) - C.pou i x • σ x) < ε := by
  have hσ_norm_cont : Continuous (fun z : M ↦ spinNorm P z (σ z)) := by
    have h1 : ContinuousOn (fun z : M ↦ ⟪σ z, σ z⟫_ℝ) Set.univ :=
      (ContMDiffOn.inner_bundle (IB := 𝓘(ℝ, E)) (F := Fpos × Fneg) (E := SpinSpace P)
        (b := id) hσ.contMDiffOn hσ.contMDiffOn).continuousOn
    exact Real.continuous_sqrt.comp (continuousOn_univ.mp h1)
  obtain ⟨Mσ₀, hMσ₀⟩ := isCompact_univ.exists_bound_of_continuousOn hσ_norm_cont.continuousOn
  let Mσ : ℝ := max Mσ₀ 0
  have hMσ_nn : 0 ≤ Mσ := le_max_right _ _
  have hMσ_le : ∀ z : M, spinNorm P z (σ z) ≤ Mσ := fun z ↦ by
    have h1 := hMσ₀ z (Set.mem_univ z)
    rw [Real.norm_of_nonneg (spinNorm_nonneg P z _)] at h1
    exact h1.trans (le_max_left _ _)
  have hloc : ∀ x₀ : M, ∃ W : Set M, IsOpen W ∧ x₀ ∈ W ∧ ∃ δ₀ > 0,
      ∀ t ∈ Set.Ioo (0 : ℝ) δ₀, ∀ x ∈ W,
        spinNorm P x ((∫ z, spinParametrixTerm C i N t x z (σ z)
            ∂riemannianVolume 𝓘(ℝ, E) M) - C.pou i x • σ x) < ε := by
    intro x₀
    by_cases hx₀_base : x₀ ∈ (C.patch i).norm.baseSet
    · exact exists_approx_id_spinParametrixTerm_near C i N hσ hMσ_nn hMσ_le hε hx₀_base
    · exact exists_approx_id_spinParametrixTerm_offDiag C i N hσ hMσ_nn hMσ_le hε hx₀_base
  choose W hW_open hx_W δ_x hδx_pos hδx_lt using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W hW_open fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, hx_W x⟩
  by_cases hsne : s.Nonempty
  · let δ : ℝ := s.inf' hsne δ_x
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hsne).mpr fun x₀ _ ↦ hδx_pos x₀
    refine ⟨δ, hδ_pos, fun t ht x ↦ ?_⟩
    obtain ⟨x₀, hx₀s, hxW⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact hδx_lt x₀ t ⟨ht.1, ht.2.trans_le (Finset.inf'_le δ_x hx₀s)⟩ x hxW
  · refine ⟨1, one_pos, fun _ _ x ↦ ?_⟩
    obtain ⟨x₀, hx₀s, _⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact False.elim (hsne ⟨x₀, hx₀s⟩)

/-- **Uniform approximate identity for the global order-`N` spin heat parametrix**:
for every `C^0` spinor section `σ`, `∫ z, spinParametrix C N t x z (σ z) ∂dV → σ x` uniformly
in `x : M` in the pointwise spinor norm `spinNorm P` as `t → 0⁺`. -/
theorem exists_approx_id_spinParametrix {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) (N : ℕ)
    {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 0 σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, ∀ x : M,
      spinNorm P x
        ((∫ z, spinParametrix C N t x z (σ z) ∂riemannianVolume 𝓘(ℝ, E) M) - σ x) < ε := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  have hε' : 0 < ε / ((C.numPatches : ℝ) + 1) := by positivity
  choose δ_i hδi_pos hδi_lt using fun i : Fin C.numPatches ↦
    exists_approx_id_spinParametrixTerm C i N hσ hε'
  by_cases hpos : 0 < C.numPatches
  · have hne : (Finset.univ : Finset (Fin C.numPatches)).Nonempty := ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
    let δ : ℝ := Finset.univ.inf' hne δ_i
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hδi_pos i
    refine ⟨δ, hδ_pos, fun t ht x ↦ ?_⟩
    have hint_i : ∀ i : Fin C.numPatches,
        Integrable (fun z ↦ spinParametrixTerm C i N t x z (σ z))
          (riemannianVolume 𝓘(ℝ, E) M) :=
      fun i ↦ (continuous_spinParametrixTerm_apply C i N ht.1 x hσ).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsplit : (∫ z, spinParametrix C N t x z (σ z) ∂riemannianVolume 𝓘(ℝ, E) M) - σ x =
        ∑ i : Fin C.numPatches,
          ((∫ z, spinParametrixTerm C i N t x z (σ z) ∂riemannianVolume 𝓘(ℝ, E) M) -
            C.pou i x • σ x) := by
      have hpar : (fun z ↦ spinParametrix C N t x z (σ z)) =
          fun z ↦ ∑ i : Fin C.numPatches, spinParametrixTerm C i N t x z (σ z) :=
        funext fun z ↦ by rw [spinParametrix_def, FunLike.coe_sum, Finset.sum_apply]
      have hpou_sum : ∑ i : Fin C.numPatches, C.pou i x = 1 := C.normCover.sum_pou_eq_one x
      rw [hpar, integral_finsetSum _ fun i _ ↦ hint_i i, Finset.sum_sub_distrib,
        ← Finset.sum_smul, hpou_sum, one_smul]
    rw [hsplit]
    have hnorm_sum : spinNorm P x
        (∑ i : Fin C.numPatches,
          ((∫ z, spinParametrixTerm C i N t x z (σ z) ∂riemannianVolume 𝓘(ℝ, E) M) -
            C.pou i x • σ x)) ≤
        ∑ i : Fin C.numPatches, spinNorm P x
          ((∫ z, spinParametrixTerm C i N t x z (σ z) ∂riemannianVolume 𝓘(ℝ, E) M) -
            C.pou i x • σ x) := by
      induction (Finset.univ : Finset (Fin C.numPatches)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (spinNorm_add_le P x _ _).trans (add_le_add le_rfl ih)
    calc spinNorm P x _
        ≤ ∑ i : Fin C.numPatches, spinNorm P x
            ((∫ z, spinParametrixTerm C i N t x z (σ z) ∂riemannianVolume 𝓘(ℝ, E) M) -
              C.pou i x • σ x) := hnorm_sum
      _ < ∑ _i : Fin C.numPatches, (ε / ((C.numPatches : ℝ) + 1)) :=
          Finset.sum_lt_sum_of_nonempty hne fun i _ ↦
            hδi_lt i t ⟨ht.1, ht.2.trans_le (Finset.inf'_le δ_i (Finset.mem_univ i))⟩ x
      _ = (C.numPatches : ℝ) * (ε / ((C.numPatches : ℝ) + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  · refine ⟨1, one_pos, fun _ _ x ↦ ?_⟩
    obtain ⟨i, _⟩ := C.normCover.exists_mem_support x
    exact False.elim (hpos (Nat.pos_of_ne_zero (Fin.pos i).ne'))

/-- Pointwise convergence `∫ z, spinParametrix C N t x z (σ z) ∂dV → σ x` as `t → 0⁺` for
every `C^0` spinor section `σ`. -/
theorem tendsto_integral_spinParametrix_apply {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) (N : ℕ)
    {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 0 σ) (x : M) :
    Tendsto (fun t ↦ ∫ z, spinParametrix C N t x z (σ z) ∂riemannianVolume 𝓘(ℝ, E) M)
      (𝓝[>] (0 : ℝ)) (𝓝 (σ x)) := by
  obtain ⟨r, hr⟩ := C.normCover.exists_mem_support x
  let Qx := C.patch r
  have hx : x ∈ Qx.norm.frameSet :=
    Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet r hr)
  have hfun : (fun t ↦ ∫ z, spinParametrix C N t x z (σ z) ∂riemannianVolume 𝓘(ℝ, E) M) =
      (frameToSpin Qx hx) ∘
        fun t ↦ spinToFrame Qx hx
          (∫ z, spinParametrix C N t x z (σ z) ∂riemannianVolume 𝓘(ℝ, E) M) :=
    funext fun t ↦ (frameToSpin_spinToFrame Qx hx _).symm
  rw [hfun, ← frameToSpin_spinToFrame Qx hx (σ x)]
  refine (frameToSpin Qx hx).continuous.continuousAt.tendsto.comp ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := exists_approx_id_spinParametrix C N hσ hε
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
  rw [dist_eq_norm, ← map_sub, ← spinNorm_eq_norm_spinToFrame Qx hx]
  exact hδ_lt t ht x

end SpinApproxIdentity

end IndexTheory

end
