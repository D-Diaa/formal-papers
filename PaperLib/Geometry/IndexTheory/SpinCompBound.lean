/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinKernelFamily
public import PaperLib.Geometry.IndexTheory.SpinComp

/-!
# Uniform Derivative Bounds for Spatial Spin Parametrix Composition

Establishes uniform-in-`τ ∈ (0, T]` `C^m` `O(s²)` derivative bounds for the spatial composition
`spinSpatialKernelComp (spinParametrix C N τ) (H s)`.
-/

@[expose] public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators Nat

open TauCeti
open PaperLib (aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable
  norm_iteratedFDeriv_clm_comp_le)

namespace IndexTheory

open PaperLib.Geometry.IndexTheory (exists_bound_iteratedFDeriv_spinParametrixTerm_offDiag)

section SpatialSpinParametrixBounds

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

private theorem spinCoordCLM_apply {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Qx Py : SpinFramePatch hdim o P S) {x y : M}
    (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet) (A : SpinKernelFiber P x y) :
    spinCoordCLM Qx Py hx hy A = spinFrameKernelCoord Qx Py hx hy A := rfl

/-- Off-diagonal uniform `C^m` `O(s²)` bound for a weighted spatial composition of
`spinParametrixTerm C i N τ` with `H s` on `Metric.ball u₀ r₀`. -/
private theorem exists_bound_iteratedFDeriv_spinSpatialKernelComp_spinParametrixTerm_offDiag
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches) (N m : ℕ) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    (Qx Py : SpinFramePatch hdim o P S) {u₀ : EuclideanSpace ℝ (Fin (4 * (k + 1)))} {r₀ : ℝ}
    (_hr₀ : 0 < r₀) (hcb_sub : Metric.closedBall u₀ r₀ ⊆ Qx.norm.frameCoord)
    {Kz : Set M} (hKz : IsClosed Kz)
    (hdisj : Disjoint (Qx.norm.chartFromV '' Metric.closedBall u₀ r₀) Kz)
    {w : M → ℝ} (hw_cont : Continuous w) (hw_le : ∀ z, |w z| ≤ 1)
    (hvan : ∀ τ ∈ Set.Ioc (0 : ℝ) T, ∀ u ∈ Metric.ball u₀ r₀, ∀ z ∉ Kz,
      w z • spinParametrixTerm C i N τ (Qx.norm.chartFromV u) z = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ ∈ Set.Ioc (0 : ℝ) T, ∀ s ∈ Set.Ioc (0 : ℝ) T,
      ∀ y ∈ Py.norm.frameSet,
        let F := fun u ↦ ∑ r : Fin C.numPatches,
          ∫ z, Set.indicator (C.patch r).norm.frameSet (fun z ↦
            (w z * C.pou r z) •
              (spinKernelInFrame Qx (C.patch r) (spinParametrixTerm C i N τ) u z).comp
                (spinKernelInFrame (C.patch r) Py (H s) ((C.patch r).norm.chartToV z) y)) z
            ∂riemannianVolume 𝓘(ℝ, E) M
        ContDiffOn ℝ (m : WithTop ℕ∞) F (Metric.ball u₀ r₀) ∧
          ∀ u ∈ Metric.ball u₀ r₀, ∀ j ≤ m, ‖iteratedFDeriv ℝ j F u‖ ≤ B * s ^ 2 := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  obtain ⟨BH, hBH_nn, hBH_le⟩ := hH.exists_bound_hsNorm C
  have hbo : ∀ r : Fin C.numPatches, ∃ B_r : ℝ, 0 ≤ B_r ∧
      ∀ τ ∈ Set.Ioc (0 : ℝ) T, ∀ z ∈ Kz, z ∈ (C.patch r).norm.frameSet →
        ∀ u ∈ Metric.closedBall u₀ r₀, ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j
            (fun u' ↦ spinKernelInFrame Qx (C.patch r) (spinParametrixTerm C i N τ) u' z) u‖ ≤
            B_r * τ ^ 2 := fun r ↦
    exists_bound_iteratedFDeriv_spinParametrixTerm_offDiag C i N m 2 hT Qx (C.patch r)
      (isCompact_closedBall u₀ r₀) hcb_sub hKz hdisj
  choose B_r hBr_nn hBr_le using hbo
  let volM : ℝ := (riemannianVolume 𝓘(ℝ, E) M Set.univ).toReal
  let Bsum : ℝ := ∑ r : Fin C.numPatches, B_r r
  refine ⟨volM * Bsum * T ^ 2 * BH, by
      have hBsum : 0 ≤ Bsum := Finset.sum_nonneg fun r _ ↦ hBr_nn r
      positivity,
    fun τ hτ s hs y hy ↦ ?_⟩
  have hterm : ∀ r : Fin C.numPatches,
      let Fr := fun u ↦ ∫ z, Set.indicator (C.patch r).norm.frameSet (fun z ↦
          (w z * C.pou r z) •
            (spinKernelInFrame Qx (C.patch r) (spinParametrixTerm C i N τ) u z).comp
              (spinKernelInFrame (C.patch r) Py (H s) ((C.patch r).norm.chartToV z) y)) z
          ∂riemannianVolume 𝓘(ℝ, E) M
      ContDiffOn ℝ (m : WithTop ℕ∞) Fr (Metric.ball u₀ r₀) ∧
        ∀ u ∈ Metric.ball u₀ r₀, ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j Fr u‖ ≤ volM * (B_r r * T ^ 2 * (BH * s ^ 2)) := fun r ↦ by
    let Pr := C.patch r
    let G : EuclideanSpace ℝ (Fin (4 * (k + 1))) → M → SpinEndCoord Fpos Fneg := fun u z ↦
      Set.indicator Pr.norm.frameSet (fun z ↦
        (w z * C.pou r z) • (spinKernelInFrame Qx Pr (spinParametrixTerm C i N τ) u z).comp
          (spinKernelInFrame Pr Py (H s) (Pr.norm.chartToV z) y)) z
    have hG_diff : ∀ z : M, ContDiffOn ℝ (m : WithTop ℕ∞) (G · z) (Metric.ball u₀ r₀) := fun z ↦ by
      by_cases hz : z ∈ Pr.norm.frameSet
      · have hEq_z : (G · z) = fun u ↦
            ((w z * C.pou r z) • spinKernelInFrame Qx Pr (spinParametrixTerm C i N τ) u
              (Pr.norm.chartFromV (Pr.norm.chartToV z))).comp
              (spinKernelInFrame Pr Py (H s) (Pr.norm.chartToV z) y) := funext fun u ↦ by
          simp only [G, Set.indicator_of_mem hz, Pr.norm.chartFromV_chartToV hz,
            ContinuousLinearMap.smul_comp]
        rw [hEq_z]
        have hpar : ContDiffOn ℝ ∞
            (fun u ↦ spinKernelInFrame Qx Pr (spinParametrixTerm C i N τ) u
              (Pr.norm.chartFromV (Pr.norm.chartToV z))) (Metric.ball u₀ r₀) :=
          (contDiffOn_spinKernelInFrame_spinParametrixTerm_joint C i N Qx Pr).comp
            (contDiffOn_const.prodMk (contDiffOn_id.prodMk contDiffOn_const))
            fun u hu ↦ ⟨hτ.1, hcb_sub (Metric.ball_subset_closedBall hu),
              Pr.norm.chartToV_mem_frameCoord hz⟩
        exact ((hpar.const_smul (w z * C.pou r z)).clm_comp contDiffOn_const).of_le
          (WithTop.coe_le_coe.mpr le_top)
      · have hEq_z : (G · z) = 0 := funext fun u ↦ by
          simp only [G, Set.indicator_of_notMem hz]; rfl
        rw [hEq_z]
        exact contDiffOn_const
    have hG_meas0 : ∀ u ∈ Metric.ball u₀ r₀,
        AEStronglyMeasurable (G u) (riemannianVolume 𝓘(ℝ, E) M) := fun u hu ↦ by
      have hu_fr : u ∈ Qx.norm.frameCoord := hcb_sub (Metric.ball_subset_closedBall hu)
      have hEq_u : G u = fun z ↦ (w z * C.pou r z) •
          spinFrameKernelCoord Qx Py (Qx.norm.chartFromV_mem_frameSet hu_fr) hy
            ((spinParametrixTerm C i N τ (Qx.norm.chartFromV u) z).comp (H s z y)) :=
        funext fun z ↦ by
          by_cases hz : z ∈ Pr.norm.frameSet
          · simp only [G, Set.indicator_of_mem hz,
              spinKernelInFrame_of_mem Qx Pr _ hu_fr hz,
              spinKernelInFrame_of_mem Pr Py _ (Pr.norm.chartToV_mem_frameCoord hz) hy]
            have hcongr : ∀ {z' : M} (hz' : z' ∈ Pr.norm.frameSet), z' = z →
                spinFrameKernelCoord Pr Py hz' hy (H s z' y) =
                spinFrameKernelCoord Pr Py hz hy (H s z y) := by
              rintro _ _ rfl; rfl
            rw [hcongr _ (Pr.norm.chartFromV_chartToV hz),
              spinFrameKernelCoord_comp Qx Pr Py (Qx.norm.chartFromV_mem_frameSet hu_fr) hz hy]
          · have hp0 : C.pou r z = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
              hz (Pr.norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hmem))
            simp only [G, Set.indicator_of_notMem hz, hp0, mul_zero, zero_smul]
      rw [hEq_u]
      let L := spinCoordCLM Qx Py (Qx.norm.chartFromV_mem_frameSet hu_fr) hy
      have hint := integrable_spinParametrixTerm_comp_regular C i N hH hτ.1 hs
        (Qx.norm.chartFromV u) y
      exact (hw_cont.mul (C.pou r).2.continuous).aestronglyMeasurable.smul
        (L.integrable_comp hint).aestronglyMeasurable
    have hG_meas : ∀ u ∈ Metric.ball u₀ r₀, ∀ j : ℕ, (j : WithTop ℕ∞) ≤ (m : ℕ∞) →
        AEStronglyMeasurable (fun z ↦ iteratedFDeriv ℝ j (G · z) u)
          (riemannianVolume 𝓘(ℝ, E) M) := fun u hu j hj ↦
      aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable Metric.isOpen_ball hG_meas0
        (ae_of_all _ hG_diff) j (by exact_mod_cast hj) u hu
    have hG_bd : ∀ᵐ z ∂riemannianVolume 𝓘(ℝ, E) M,
        ∀ u ∈ Metric.ball u₀ r₀, ∀ j : ℕ, (j : WithTop ℕ∞) ≤ (m : ℕ∞) →
          ‖iteratedFDeriv ℝ j (G · z) u‖ ≤ B_r r * T ^ 2 * (BH * s ^ 2) :=
      ae_of_all _ fun z u hu j hj ↦ by
        have hjm : j ≤ m := by exact_mod_cast hj
        by_cases hz_mem : z ∈ Kz ∧ z ∈ Pr.norm.frameSet
        · rcases hz_mem with ⟨hzK, hz_fr⟩
          let Bz : SpinEndCoord Fpos Fneg :=
            spinKernelInFrame Pr Py (H s) (Pr.norm.chartToV z) y
          let Lz : SpinEndCoord Fpos Fneg →L[ℝ] SpinEndCoord Fpos Fneg :=
            (ContinuousLinearMap.compL ℝ (SpinCoordSpace Fpos Fneg)
              (SpinCoordSpace Fpos Fneg) (SpinCoordSpace Fpos Fneg)).flip Bz |>.comp
              ((w z * C.pou r z) • ContinuousLinearMap.id ℝ _)
          have hLz_norm : ‖Lz‖ ≤ BH * s ^ 2 := by
            refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T' ↦ ?_
            change ‖((w z * C.pou r z) • T').comp Bz‖ ≤ BH * s ^ 2 * ‖T'‖
            have hp_le : |C.pou r z| ≤ 1 := by
              rw [abs_of_nonneg (C.pou.nonneg r z)]
              exact (Finset.single_le_sum (f := fun a ↦ C.pou a z)
                (fun a _ ↦ C.pou.nonneg a z) (Finset.mem_univ r)).trans_eq
                  (C.normCover.sum_pou_eq_one z)
            have hwc_le : |w z * C.pou r z| ≤ 1 := by
              rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hw_le z)).trans hp_le
            have hBz_le : ‖Bz‖ ≤ BH * s ^ 2 := by
              dsimp only [Bz]
              rw [spinKernelInFrame_of_mem Pr Py _ (Pr.norm.chartToV_mem_frameCoord hz_fr) hy]
              exact (norm_spinFrameKernelCoord_le_spinKernelHSNorm Pr Py _ hy _).trans
                (hBH_le s hs _ y)
            calc ‖((w z * C.pou r z) • T').comp Bz‖
                ≤ ‖(w z * C.pou r z) • T'‖ * ‖Bz‖ := ContinuousLinearMap.opNorm_comp_le _ _
              _ = |w z * C.pou r z| * ‖T'‖ * ‖Bz‖ := by rw [norm_smul, Real.norm_eq_abs]
              _ ≤ 1 * ‖T'‖ * (BH * s ^ 2) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hwc_le (norm_nonneg T')) hBz_le
                    (norm_nonneg _) (by positivity)
              _ = BH * s ^ 2 * ‖T'‖ := by ring
          let Az : EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinEndCoord Fpos Fneg :=
            fun u' ↦ spinKernelInFrame Qx Pr (spinParametrixTerm C i N τ) u' z
          have hEq_z : (G · z) = Lz ∘ Az := funext fun u' ↦ by
            simp only [G, Set.indicator_of_mem hz_fr, Function.comp_apply, Lz, Az, Bz,
              ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
              ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
              ContinuousLinearMap.smul_comp, smul_apply]
          have hAz_cd : ContDiffAt ℝ ∞ Az u := by
            have hcd : ContDiffOn ℝ ∞ Az (Metric.ball u₀ r₀) := by
              have hEqA : Az = fun u' ↦ spinKernelInFrame Qx Pr
                  (spinParametrixTerm C i N τ) u' (Pr.norm.chartFromV (Pr.norm.chartToV z)) :=
                funext fun u' ↦ by simp only [Az, Pr.norm.chartFromV_chartToV hz_fr]
              rw [hEqA]
              exact (contDiffOn_spinKernelInFrame_spinParametrixTerm_joint C i N Qx Pr).comp
                (contDiffOn_const.prodMk (contDiffOn_id.prodMk contDiffOn_const))
                fun u' hu' ↦ ⟨hτ.1, hcb_sub (Metric.ball_subset_closedBall hu'),
                  Pr.norm.chartToV_mem_frameCoord hz_fr⟩
            exact hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hu)
          rw [hEq_z]
          have h1 := Lz.norm_iteratedFDeriv_comp_left hAz_cd (by simp : (j : WithTop ℕ∞) ≤ ∞)
          have h2 : ‖iteratedFDeriv ℝ j Az u‖ ≤ B_r r * T ^ 2 :=
            (hBr_le r τ hτ z hzK hz_fr u (Metric.ball_subset_closedBall hu) j hjm).trans
              (mul_le_mul_of_nonneg_left
                (sq_le_sq' (by linarith [hτ.1, hτ.2]) hτ.2) (hBr_nn r))
          calc ‖iteratedFDeriv ℝ j (Lz ∘ Az) u‖
              ≤ ‖Lz‖ * ‖iteratedFDeriv ℝ j Az u‖ := h1
            _ ≤ (BH * s ^ 2) * (B_r r * T ^ 2) :=
                mul_le_mul hLz_norm h2 (norm_nonneg _) (by positivity)
            _ = B_r r * T ^ 2 * (BH * s ^ 2) := by ring
        · have hEv : (G · z) =ᶠ[𝓝 u] 0 := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hu] with u' hu'
            by_cases hz_fr : z ∈ Pr.norm.frameSet
            · have hzK : z ∉ Kz := fun hK ↦ hz_mem ⟨hK, hz_fr⟩
              have hu'_fr : u' ∈ Qx.norm.frameCoord := hcb_sub (Metric.ball_subset_closedBall hu')
              have hv0 := hvan τ hτ u' hu' z hzK
              have hsc : w z •
                  spinKernelInFrame Qx Pr (spinParametrixTerm C i N τ) u' z = 0 := by
                rw [spinKernelInFrame_of_mem Qx Pr _ hu'_fr hz_fr, ← spinFrameKernelCoord_smul,
                  hv0, spinFrameKernelCoord_zero]
              simp only [G, Set.indicator_of_mem hz_fr, Pi.zero_apply]
              rw [mul_comm (w z), mul_smul, ← ContinuousLinearMap.smul_comp, hsc,
                ContinuousLinearMap.zero_comp, smul_zero]
            · simp only [G, Set.indicator_of_notMem hz_fr, Pi.zero_apply]
          rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hEv j).eq_of_nhds,
            iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
          have := hBr_nn r; positivity
    obtain ⟨hcd, hEq_d⟩ := contDiffOn_integral_and_iteratedFDeriv_eq (n := (m : ℕ∞))
      Metric.isOpen_ball (ae_of_all _ hG_diff) hG_meas hG_bd (fun _ _ ↦ integrable_const _)
    refine ⟨hcd, fun u hu j hj ↦ ?_⟩
    rw [hEq_d u hu j (by exact_mod_cast hj)]
    calc ‖∫ z, iteratedFDeriv ℝ j (G · z) u ∂riemannianVolume 𝓘(ℝ, E) M‖
        ≤ ∫ z, ‖iteratedFDeriv ℝ j (G · z) u‖ ∂riemannianVolume 𝓘(ℝ, E) M :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _z, (B_r r * T ^ 2 * (BH * s ^ 2)) ∂riemannianVolume 𝓘(ℝ, E) M := by
          refine integral_mono_ae ?_ (integrable_const _) ?_
          · exact (integrable_const (B_r r * T ^ 2 * (BH * s ^ 2))).mono'
              (hG_meas u hu j (by exact_mod_cast hj)).norm
              (hG_bd.mono fun z hz ↦ by
                rw [Real.norm_of_nonneg (norm_nonneg _)]
                exact hz u hu j (by exact_mod_cast hj))
          · exact hG_bd.mono fun z hz ↦ hz u hu j (by exact_mod_cast hj)
      _ = volM * (B_r r * T ^ 2 * (BH * s ^ 2)) := by
          rw [integral_const, smul_eq_mul]; rfl
  refine ⟨ContDiffOn.sum fun r _ ↦ (hterm r).1, fun u hu j hj ↦ ?_⟩
  rw [iteratedFDeriv_fun_sum_apply fun r _ ↦
    ((hterm r).1.contDiffAt (Metric.isOpen_ball.mem_nhds hu)).of_le (by exact_mod_cast hj)]
  calc ‖∑ r : Fin C.numPatches, iteratedFDeriv ℝ j
          (fun u' ↦ ∫ z, Set.indicator (C.patch r).norm.frameSet (fun z ↦
            (w z * C.pou r z) •
              (spinKernelInFrame Qx (C.patch r) (spinParametrixTerm C i N τ) u' z).comp
                (spinKernelInFrame (C.patch r) Py (H s) ((C.patch r).norm.chartToV z) y)) z
            ∂riemannianVolume 𝓘(ℝ, E) M) u‖
      ≤ ∑ r : Fin C.numPatches, ‖iteratedFDeriv ℝ j
          (fun u' ↦ ∫ z, Set.indicator (C.patch r).norm.frameSet (fun z ↦
            (w z * C.pou r z) •
              (spinKernelInFrame Qx (C.patch r) (spinParametrixTerm C i N τ) u' z).comp
                (spinKernelInFrame (C.patch r) Py (H s) ((C.patch r).norm.chartToV z) y)) z
            ∂riemannianVolume 𝓘(ℝ, E) M) u‖ := norm_sum_le _ _
    _ ≤ ∑ r : Fin C.numPatches, volM * (B_r r * T ^ 2 * (BH * s ^ 2)) :=
        Finset.sum_le_sum fun r _ ↦ (hterm r).2 u hu j hj
    _ = volM * Bsum * T ^ 2 * BH * s ^ 2 := by
        dsimp only [Bsum]; rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ by ring

private def nearKernelCoeff {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches)
    (Qx : SpinFramePatch hdim o P S) {u₀ v₀ : EuclideanSpace ℝ (Fin (4 * (k + 1)))}
    (L : LocalLogInv Qx.norm (C.patch i).norm u₀ v₀) (r : ℕ)
    (q : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1)))) :
    SpinEndCoord Fpos Fneg :=
  let Q := C.patch i
  (L.jac q * Q.norm.chartVolDensity (L.ψ q) * L.bump (L.ψ q) *
    C.pou i (Q.norm.chartFromV (L.ψ q)) *
    (Real.sqrt (Q.norm.jacobianCoord (L.ψ q, q.2)))⁻¹ * C.cutoff i q.2) •
  ((spinMatToCLM (fun b a ↦
      ⟪Qx.spinFrame b (Qx.norm.chartFromV q.1),
        Q.spinFrame a (Qx.norm.chartFromV q.1)⟫_ℝ)).comp
    (((spinMatToCLM (Q.spinRadialMat (L.ψ q, q.2))).comp
      (Q.spinTransportCoeffCoord r (L.ψ q, q.2))).comp
      (spinMatToCLM (fun b a ↦
        ⟪Q.spinFrame b (Q.norm.chartFromV (L.ψ q)),
          Q.spinFrame a (Q.norm.chartFromV (L.ψ q))⟫_ℝ))))

private lemma localLogInv_psi_mem_frameCoord {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Qx Q : SpinFramePatch hdim o P S)
    {u₀ v₀ : EuclideanSpace ℝ (Fin (4 * (k + 1)))}
    (L : LocalLogInv Qx.norm Q.norm u₀ v₀) :
    ∀ q ∈ Metric.ball u₀ (2 * L.uRad) ×ˢ Metric.ball 0 L.ξRad, L.ψ q ∈ Q.norm.frameCoord :=
  fun q hq ↦ by
  have hv := L.ψ_mem_baseCoord q hq
  exact Q.norm.chartToV_chartFromV hv ▸
    Q.norm.chartToV_mem_frameCoord
      (Q.norm.baseSet_subset_frameSet (Q.norm.chartFromV_mem_baseSet hv))

private theorem contDiffOn_nearKernelCoeff {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches)
    (Qx : SpinFramePatch hdim o P S) {u₀ v₀ : EuclideanSpace ℝ (Fin (4 * (k + 1)))}
    (L : LocalLogInv Qx.norm (C.patch i).norm u₀ v₀) (r : ℕ) :
    ContDiffOn ℝ ∞ (nearKernelCoeff C i Qx L r)
      (Metric.ball u₀ (2 * L.uRad) ×ˢ Metric.ball 0 L.ξRad) := by
  let V := EuclideanSpace ℝ (Fin (4 * (k + 1)))
  let Q := C.patch i
  let B_tgt : Set (V × V) := Metric.ball u₀ (2 * L.uRad) ×ˢ Metric.ball 0 L.ξRad
  have hpair_maps : MapsTo (fun q : V × V ↦ (L.ψ q, q.2)) B_tgt Q.norm.paramDom := fun q hq ↦ by
    refine ⟨L.ψ_mem_baseCoord q hq, ?_⟩
    have hq2 : ‖q.2‖ < L.ξRad := by simpa [Metric.mem_ball, dist_zero_right] using hq.2
    rw [Metric.mem_ball, dist_zero_right]
    linarith [L.ξRad_lt_radius, Q.norm.radius_pos]
  have hpair_cd : ContDiffOn ℝ ∞ (fun q : V × V ↦ (L.ψ q, q.2)) B_tgt :=
    L.contDiffOn_ψ.prodMk contDiffOn_snd
  have hψ_fr : ∀ q ∈ B_tgt, L.ψ q ∈ Q.norm.frameCoord :=
    localLogInv_psi_mem_frameCoord Qx Q L
  have hvol_cd : ContDiffOn ℝ ∞ (fun q : V × V ↦ Q.norm.chartVolDensity (L.ψ q)) B_tgt :=
    Q.norm.contDiffOn_chartVolDensity.comp L.contDiffOn_ψ hψ_fr
  have hjac_inv_cd : ContDiffOn ℝ ∞
      (fun q : V × V ↦ (Real.sqrt (Q.norm.jacobianCoord (L.ψ q, q.2)))⁻¹) B_tgt := by
    have hsqrt : ContDiffOn ℝ ∞
        (fun q : V × V ↦ Real.sqrt (Q.norm.jacobianCoord (L.ψ q, q.2))) B_tgt :=
      fun q hq ↦ (Real.contDiffAt_sqrt
        (Q.norm.jacobianCoord_pos (hpair_maps hq)).ne').comp_contDiffWithinAt
        q ((Q.norm.contDiffOn_jacobianCoord.comp hpair_cd hpair_maps) q hq)
    exact hsqrt.inv fun q hq ↦
      (Real.sqrt_pos.mpr (Q.norm.jacobianCoord_pos (hpair_maps hq))).ne'
  have hpou_cd : ContDiffOn ℝ ∞ (fun q : V × V ↦ C.pou i (Q.norm.chartFromV (L.ψ q))) B_tgt := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (C.pou i).2.comp_contMDiffOn
      (Q.norm.contMDiffOn_chartFromV.comp L.contDiffOn_ψ.contMDiffOn L.ψ_mem_baseCoord)
  have hrad_cd : ContDiffOn ℝ ∞
      (fun q : V × V ↦ spinMatToCLM (Q.spinRadialMat (L.ψ q, q.2))) B_tgt :=
    (contDiffOn_spinMatToCLM Q.contDiffOn_spinRadialMat).comp hpair_cd hpair_maps
  have hQmat_cd : ContDiffOn ℝ ∞
      (fun q : V × V ↦ spinMatToCLM (fun b a ↦
        ⟪Qx.spinFrame b (Qx.norm.chartFromV q.1),
          Q.spinFrame a (Qx.norm.chartFromV q.1)⟫_ℝ)) B_tgt :=
    contDiffOn_spinMatToCLM fun b a ↦
      ((contDiff_apply ℝ (fun _ ↦ ℝ) a).comp
        (contDiff_apply ℝ (fun _ ↦ Fin _ → ℝ) b)).comp_contDiffOn
        ((contDiffOn_spinFrameInnerMatrix Qx Q).comp
          (contDiffOn_fst : ContDiffOn ℝ ∞ Prod.fst B_tgt) fun q hq ↦
          ⟨L.ball_u_subset hq.1, Q.norm.snd_mem_frameSet_of_mem_dom (L.pair_mem_dom q hq)⟩)
  have hPmat_cd : ContDiffOn ℝ ∞
      (fun q : V × V ↦ spinMatToCLM (fun b a ↦
        ⟪Q.spinFrame b (Q.norm.chartFromV (L.ψ q)),
          Q.spinFrame a (Q.norm.chartFromV (L.ψ q))⟫_ℝ)) B_tgt :=
    contDiffOn_spinMatToCLM fun b a ↦
      ((contDiff_apply ℝ (fun _ ↦ ℝ) a).comp
        (contDiff_apply ℝ (fun _ ↦ Fin _ → ℝ) b)).comp_contDiffOn
        ((contDiffOn_spinFrameInnerMatrix Q Q).comp L.contDiffOn_ψ fun q hq ↦
          ⟨hψ_fr q hq, Q.norm.chartFromV_mem_frameSet (hψ_fr q hq)⟩)
  have hsc : ContDiffOn ℝ ∞
      (fun q : V × V ↦ L.jac q * Q.norm.chartVolDensity (L.ψ q) * L.bump (L.ψ q) *
        C.pou i (Q.norm.chartFromV (L.ψ q)) *
        (Real.sqrt (Q.norm.jacobianCoord (L.ψ q, q.2)))⁻¹ * C.cutoff i q.2) B_tgt :=
    ((((L.contDiffOn_jac.mul hvol_cd).mul
      (L.bump.contDiff.comp_contDiffOn L.contDiffOn_ψ)).mul hpou_cd).mul
      hjac_inv_cd).mul ((C.cutoff i).contDiff.comp_contDiffOn contDiffOn_snd)
  have htr_cd : ContDiffOn ℝ ∞
      (fun q : V × V ↦ Q.spinTransportCoeffCoord r (L.ψ q, q.2)) B_tgt :=
    (Q.contDiffOn_spinTransportCoeffCoord r).comp hpair_cd hpair_maps
  exact hsc.smul (hQmat_cd.clm_comp ((hrad_cd.clm_comp htr_cd).clm_comp hPmat_cd))

private theorem near_spatialComp_integral_eq
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches) (N m : ℕ) {T : ℝ}
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    (Qx Py : SpinFramePatch hdim o P S)
    {u₀ v₀ : EuclideanSpace ℝ (Fin (4 * (k + 1)))}
    (L : LocalLogInv Qx.norm (C.patch i).norm u₀ v₀)
    {τ s : ℝ} (hτ : 0 < τ) (hs : s ∈ Set.Ioc (0 : ℝ) T)
    {y : M} (hy : y ∈ Py.norm.frameSet)
    {u : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hu : u ∈ Metric.ball u₀ L.uRad) :
    ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin (4 * (k + 1)))) L.ξRad,
        (((4 * Real.pi * τ) ^ (2 * (k + 1)))⁻¹ * scaledGaussian (4 * (k + 1)) τ ξ) •
          ∑ r ∈ Finset.range (N + 1), (τ ^ r) •
            ((nearKernelCoeff C i Qx L r (u, ξ)).comp
              (spinKernelInFrame (C.patch i) Py (H s) (L.ψ (u, ξ)) y)) =
      ∫ z, Set.indicator (C.patch i).norm.frameSet
          (fun z' ↦ L.bump ((C.patch i).norm.chartToV z')) z •
          spinFrameKernelCoord Qx Py
            (Qx.norm.chartFromV_mem_frameSet
              (L.ball_u_subset (Metric.ball_subset_ball (by linarith [L.uRad_pos]) hu))) hy
            ((spinParametrixTerm C i N τ (Qx.norm.chartFromV u) z).comp (H s z y))
          ∂riemannianVolume 𝓘(ℝ, E) M := by
  let V := EuclideanSpace ℝ (Fin (4 * (k + 1)))
  let Q := C.patch i
  let B_tgt : Set (V × V) := Metric.ball u₀ (2 * L.uRad) ×ˢ Metric.ball 0 L.ξRad
  have hψ_fr : ∀ q ∈ B_tgt, L.ψ q ∈ Q.norm.frameCoord := localLogInv_psi_mem_frameCoord Qx Q L
  have hu_fr : u ∈ Qx.norm.frameCoord :=
    L.ball_u_subset (Metric.ball_subset_ball (by linarith [L.uRad_pos]) hu)
  let ηM : M → ℝ := Set.indicator Q.norm.frameSet (fun z' ↦ L.bump (Q.norm.chartToV z'))
  have hηM_cont : Continuous ηM := L.continuous_bump_chartToV
  have hint_all := integrable_spinParametrixTerm_comp_regular C i N hH hτ hs
    (Qx.norm.chartFromV u) y
  let Lf := spinCoordCLM Qx Py (Qx.norm.chartFromV_mem_frameSet hu_fr) hy
  have hnear_meas : AEStronglyMeasurable
      (fun z ↦ ηM z • spinFrameKernelCoord Qx Py (Qx.norm.chartFromV_mem_frameSet hu_fr) hy
        ((spinParametrixTerm C i N τ (Qx.norm.chartFromV u) z).comp (H s z y)))
      (riemannianVolume 𝓘(ℝ, E) M) :=
    (hηM_cont.aestronglyMeasurable.smul
      (Lf.integrable_comp hint_all).aestronglyMeasurable).congr
      (ae_of_all _ fun _ ↦ rfl)
  have hsupp_fr : Function.support
      (fun z ↦ ηM z • spinFrameKernelCoord Qx Py (Qx.norm.chartFromV_mem_frameSet hu_fr) hy
        ((spinParametrixTerm C i N τ (Qx.norm.chartFromV u) z).comp (H s z y))) ⊆
      Q.norm.frameSet :=
    fun z hz ↦ by
      by_contra hnot
      exact hz (by simp [ηM, Set.indicator_of_notMem hnot])
  symm
  rw [Q.norm.integral_eq_setIntegral_chartFromV_of_support_subset hnear_meas hsupp_fr]
  have hEq_v : ∀ v ∈ Q.norm.frameCoord,
      Q.norm.chartVolDensity v • (ηM (Q.norm.chartFromV v) •
        spinFrameKernelCoord Qx Py (Qx.norm.chartFromV_mem_frameSet hu_fr) hy
          ((spinParametrixTerm C i N τ (Qx.norm.chartFromV u) (Q.norm.chartFromV v)).comp
            (H s (Q.norm.chartFromV v) y))) =
      (Q.norm.chartVolDensity v * L.bump v) •
        spinFrameKernelCoord Qx Py (Qx.norm.chartFromV_mem_frameSet hu_fr) hy
          ((spinParametrixTerm C i N τ (Qx.norm.chartFromV u) (Q.norm.chartFromV v)).comp
            (H s (Q.norm.chartFromV v) y)) := fun v hv ↦ by
    simp only [ηM, Set.indicator_of_mem (Q.norm.chartFromV_mem_frameSet hv),
      Q.norm.chartToV_chartFromV_of_frameCoord hv, smul_smul]
  rw [setIntegral_congr_fun Q.norm.isOpen_frameCoord.measurableSet hEq_v]
  have hsupp_ball : Function.support
      (fun v ↦ (Q.norm.chartVolDensity v * L.bump v) •
        spinFrameKernelCoord Qx Py (Qx.norm.chartFromV_mem_frameSet hu_fr) hy
          ((spinParametrixTerm C i N τ (Qx.norm.chartFromV u) (Q.norm.chartFromV v)).comp
            (H s (Q.norm.chartFromV v) y))) ⊆ Metric.ball v₀ L.vRad := fun v hv ↦ by
    by_contra hnot
    have hb0 : L.bump v = 0 := L.bump.zero_of_le_dist (by
      rw [L.bump_rOut]; exact not_lt.mp hnot)
    exact hv (by simp [hb0])
  rw [L.integral_eq_ball (Metric.ball_subset_closedBall hu) hsupp_ball]
  refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ξ hξ ↦ ?_
  have hq_tgt : (u, ξ) ∈ B_tgt :=
    ⟨Metric.ball_subset_ball (by linarith [L.uRad_pos]) hu, hξ⟩
  have hv_base : L.ψ (u, ξ) ∈ Q.norm.baseCoord := L.ψ_mem_baseCoord (u, ξ) hq_tgt
  have hv_fr : L.ψ (u, ξ) ∈ Q.norm.frameCoord := hψ_fr (u, ξ) hq_tgt
  have hz_fr : Q.norm.chartFromV (L.ψ (u, ξ)) ∈ Q.norm.frameSet :=
    Q.norm.chartFromV_mem_frameSet hv_fr
  have hdom : (Q.norm.chartFromV (L.ψ (u, ξ)), Qx.norm.chartFromV u) ∈ Q.norm.dom :=
    L.pair_mem_dom (u, ξ) hq_tgt
  have hxQ : Qx.norm.chartFromV u ∈ Q.norm.frameSet := Q.norm.snd_mem_frameSet_of_mem_dom hdom
  have hchart : Q.norm.chartToV (Q.norm.chartFromV (L.ψ (u, ξ))) = L.ψ (u, ξ) :=
    Q.norm.chartToV_chartFromV hv_base
  have hlog : Q.norm.logMap (Q.norm.chartFromV (L.ψ (u, ξ)), Qx.norm.chartFromV u) = ξ :=
    L.logMap_ψ (u, ξ) hq_tgt
  rw [← spinFrameKernelCoord_comp Qx Q Py (Qx.norm.chartFromV_mem_frameSet hu_fr) hz_fr hy,
    ← spinKernelInFrame_of_mem Q Py (H s) hv_fr hy,
    spinParametrixTerm_of_mem_dom C i N τ hdom, spinFrameKernelCoord_smul,
    spinFrameKernelCoord_change Qx Q Q (Qx.norm.chartFromV_mem_frameSet hu_fr)
      hz_fr hxQ hz_fr]
  have ⟨A, hA⟩ :
      ∃ A : SpinKernelFiber P (Qx.norm.chartFromV u) (Q.norm.chartFromV (L.ψ (u, ξ))),
        localSpinParametrixFrameEnd C i N τ
          (Q.norm.chartToV (Q.norm.chartFromV (L.ψ (u, ξ))),
            Q.norm.logMap (Q.norm.chartFromV (L.ψ (u, ξ)), Qx.norm.chartFromV u)) =
          spinFrameKernelCoord Q Q hxQ hz_fr A := by
    have hdom' := (Q.norm.mem_dom_iff _).mp hdom
    rcases hdom'.2 with ⟨vξ, hvξ, hxv⟩
    change riemannianExp 𝓘(ℝ, E) M (Q.norm.chartFromV (L.ψ (u, ξ))) vξ =
      Qx.norm.chartFromV u at hxv
    let ξ' := (Q.norm.frameBasisAt (Q.norm.baseSet_subset_frameSet hdom'.1)).repr vξ
    have hξ' : ξ' ∈ Metric.ball 0 Q.norm.radius := by
      rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
      simpa [Metric.mem_ball, dist_zero_right] using hvξ
    have hlog' : Q.norm.logMap (Q.norm.chartFromV (L.ψ (u, ξ)), Qx.norm.chartFromV u) = ξ' := by
      rw [← hxv, Q.norm.logMap_eq _ hdom'.1 vξ hvξ, frameOrthonormalBasis_eq_frameBasisAt Q.norm]
    have hEq := localSpinParametrixFrameEnd_eq_coord C i N hτ hdom'.1 hξ'
    have hx_eq : riemannianExp 𝓘(ℝ, E) M (Q.norm.chartFromV (L.ψ (u, ξ)))
        ((Q.norm.frameBasisAt (Q.norm.baseSet_subset_frameSet hdom'.1)).repr.symm ξ') =
        Qx.norm.chartFromV u := by
      simpa [ξ'] using hxv
    have hcongr : ∀ {x' : M} (hx' : x' ∈ Q.norm.frameSet), x' = Qx.norm.chartFromV u →
        ∀ B : SpinKernelFiber P x' (Q.norm.chartFromV (L.ψ (u, ξ))),
          ∃ A : SpinKernelFiber P (Qx.norm.chartFromV u) (Q.norm.chartFromV (L.ψ (u, ξ))),
            spinFrameKernelCoord Q Q hx' (Q.norm.baseSet_subset_frameSet hdom'.1) B =
              spinFrameKernelCoord Q Q hxQ hz_fr A := by
      rintro _ _ rfl B
      exact ⟨B, rfl⟩
    rw [hlog']
    obtain ⟨A, hA'⟩ := hcongr _ hx_eq _
    exact ⟨A, hEq.trans hA'⟩
  rw [hA, spinFrameToKernel_spinFrameKernelCoord, ← hA,
    hchart, hlog, localSpinParametrixFrameEnd_def, localSpinParametrixPoly_def]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  dsimp only [nearKernelCoeff]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, sum_apply,
    map_sum, map_smul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1; ring

/-- Near-diagonal uniform `C^m` `O(s²)` bound for the `L.bump`-localized spatial composition of
`spinParametrixTerm C i N τ` with `H s` on `Metric.ball u₀ L.uRad`. -/
private theorem exists_bound_iteratedFDeriv_spinSpatialKernelComp_spinParametrixTerm_near
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches) (N m : ℕ) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    (Qx Py : SpinFramePatch hdim o P S)
    {u₀ v₀ : EuclideanSpace ℝ (Fin (4 * (k + 1)))}
    (L : LocalLogInv Qx.norm (C.patch i).norm u₀ v₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ ∈ Set.Ioc (0 : ℝ) T, ∀ s ∈ Set.Ioc (0 : ℝ) T,
      ∀ y (hy : y ∈ Py.norm.frameSet),
        ∃ F : EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinEndCoord Fpos Fneg,
          ContDiffOn ℝ (m : WithTop ℕ∞) F (Metric.ball u₀ L.uRad) ∧
          (∀ u (hu : u ∈ Metric.ball u₀ L.uRad),
            F u = ∫ z, Set.indicator (C.patch i).norm.frameSet
              (fun z' ↦ L.bump ((C.patch i).norm.chartToV z')) z •
              spinFrameKernelCoord Qx Py
                (Qx.norm.chartFromV_mem_frameSet
                  (L.ball_u_subset (Metric.ball_subset_ball (by linarith [L.uRad_pos]) hu))) hy
                ((spinParametrixTerm C i N τ (Qx.norm.chartFromV u) z).comp (H s z y))
              ∂riemannianVolume 𝓘(ℝ, E) M) ∧
          ∀ u ∈ Metric.ball u₀ L.uRad, ∀ j ≤ m, ‖iteratedFDeriv ℝ j F u‖ ≤ B * s ^ 2 := by
  let V := EuclideanSpace ℝ (Fin (4 * (k + 1)))
  let Q := C.patch i
  let B_tgt : Set (V × V) := Metric.ball u₀ (2 * L.uRad) ×ˢ Metric.ball 0 L.ξRad
  have hB_tgt_open : IsOpen B_tgt := Metric.isOpen_ball.prod Metric.isOpen_ball
  let K_near : Set (V × V) := Metric.closedBall u₀ L.uRad ×ˢ Metric.closedBall 0 (L.ξRad / 2)
  have hK_near_comp : IsCompact K_near :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hK_near_sub : K_near ⊆ B_tgt :=
    Set.prod_mono (Metric.closedBall_subset_ball (by linarith [L.uRad_pos]))
      (Metric.closedBall_subset_ball (by linarith [L.ξRad_pos]))
  have hψ_fr : ∀ q ∈ B_tgt, L.ψ q ∈ Q.norm.frameCoord := localLogInv_psi_mem_frameCoord Qx Q L
  let A_r : ℕ → V × V → SpinEndCoord Fpos Fneg := nearKernelCoeff C i Qx L
  have hAr_cd : ∀ r : ℕ, ContDiffOn ℝ ∞ (A_r r) B_tgt := fun r ↦
    contDiffOn_nearKernelCoeff C i Qx L r
  have hAr_bd : ∀ r : Fin (N + 1), ∀ j : Fin (m + 1), ∃ MA : ℝ, 0 ≤ MA ∧
      ∀ q ∈ K_near, ‖iteratedFDeriv ℝ j.1 (A_r r.1) q‖ ≤ MA := fun r j ↦
    exists_bound_iteratedFDeriv_on_compact hB_tgt_open hK_near_comp hK_near_sub (hAr_cd r.1)
      (by simp)
  choose MA hMA_nn hMA_le using hAr_bd
  let MAmax : ℝ := ∑ r : Fin (N + 1), ∑ j : Fin (m + 1), MA r j
  have hMAmax_nn : 0 ≤ MAmax :=
    Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun j _ ↦ hMA_nn r j
  have hψ_bd : ∀ j : Fin (m + 1), ∃ Dψ : ℝ, 0 ≤ Dψ ∧
      ∀ q ∈ K_near, ‖iteratedFDeriv ℝ j.1 L.ψ q‖ ≤ Dψ := fun j ↦
    exists_bound_iteratedFDeriv_on_compact hB_tgt_open hK_near_comp hK_near_sub L.contDiffOn_ψ
      (by simp)
  choose Dψ hDψ_nn hDψ_le using hψ_bd
  let D : ℝ := 1 + ∑ j : Fin (m + 1), Dψ j
  have hD_ge_one : 1 ≤ D := by
    have : 0 ≤ ∑ j : Fin (m + 1), Dψ j := Finset.sum_nonneg fun j _ ↦ hDψ_nn j
    linarith
  let Kp : Set V := L.ψ '' K_near
  have hKp_comp : IsCompact Kp :=
    hK_near_comp.image_of_continuousOn (L.contDiffOn_ψ.continuousOn.mono hK_near_sub)
  have hKp_sub : Kp ⊆ Q.norm.frameCoord := by
    rintro _ ⟨q, hq, rfl⟩; exact hψ_fr q (hK_near_sub hq)
  obtain ⟨BHn, hBHn_nn, hBHn_le⟩ := hH.exists_bound Q Py hKp_comp hKp_sub
  let C_comp : ℝ := (m ! : ℝ) * BHn * D ^ m
  have hC_comp_nn : 0 ≤ C_comp := by positivity
  let Bnear : ℝ := (∑ r ∈ Finset.range (N + 1), T ^ r) * (2 ^ m * MAmax * C_comp)
  have hBnear_nn : 0 ≤ Bnear := by
    have h1 : 0 ≤ ∑ r ∈ Finset.range (N + 1), T ^ r :=
      Finset.sum_nonneg fun r _ ↦ pow_nonneg hT.le r
    positivity
  refine ⟨Bnear, hBnear_nn, fun τ hτ s hs y hy ↦ ?_⟩
  let wτ : V → ℝ :=
    fun ξ ↦ ((4 * Real.pi * τ) ^ (2 * (k + 1)))⁻¹ * scaledGaussian (4 * (k + 1)) τ ξ
  have hwτ_pos : ∀ ξ : V, 0 < wτ ξ := fun ξ ↦ by
    have hτ0 : 0 < τ := hτ.1
    exact mul_pos (inv_pos.mpr (pow_pos (by positivity) _))
      (scaledGaussian_pos (4 * (k + 1)) τ ξ)
  let G : V → V → SpinEndCoord Fpos Fneg := fun u ξ ↦
    wτ ξ • ∑ r ∈ Finset.range (N + 1), (τ ^ r) •
      ((A_r r (u, ξ)).comp (spinKernelInFrame Q Py (H s) (L.ψ (u, ξ)) y))
  let F : V → SpinEndCoord Fpos Fneg := fun u ↦ ∫ ξ in Metric.ball (0 : V) L.ξRad, G u ξ
  have hG_diff : ∀ ξ ∈ Metric.ball (0 : V) L.ξRad,
      ContDiffOn ℝ (m : WithTop ℕ∞) (G · ξ) (Metric.ball u₀ L.uRad) := fun ξ hξ ↦ by
    have hψ_u : ContDiffOn ℝ ∞ (fun u ↦ L.ψ (u, ξ)) (Metric.ball u₀ L.uRad) :=
      L.contDiffOn_ψ.comp (contDiffOn_id.prodMk contDiffOn_const) fun u hu ↦
        ⟨Metric.ball_subset_ball (by linarith [L.uRad_pos]) hu, hξ⟩
    have hH_u : ContDiffOn ℝ (m : WithTop ℕ∞)
        (fun u ↦ spinKernelInFrame Q Py (H s) (L.ψ (u, ξ)) y) (Metric.ball u₀ L.uRad) :=
      (hH.contDiffOn_x s hs Q Py y hy).comp (hψ_u.of_le (by norm_cast; exact le_top))
        fun u hu ↦ hψ_fr (u, ξ) ⟨Metric.ball_subset_ball (by linarith [L.uRad_pos]) hu, hξ⟩
    refine ContDiffOn.const_smul (wτ ξ) (ContDiffOn.sum fun r _ ↦ ContDiffOn.const_smul (τ ^ r) ?_)
    have hA_u : ContDiffOn ℝ (m : WithTop ℕ∞) (fun u ↦ A_r r (u, ξ)) (Metric.ball u₀ L.uRad) :=
      ((hAr_cd r).comp (contDiffOn_id.prodMk contDiffOn_const) fun u hu ↦
        ⟨Metric.ball_subset_ball (by linarith [L.uRad_pos]) hu, hξ⟩).of_le
        (by norm_cast; exact le_top)
    exact hA_u.clm_comp hH_u
  have hG_meas0 : ∀ u ∈ Metric.ball u₀ L.uRad,
      AEStronglyMeasurable (G u) (volume.restrict (Metric.ball (0 : V) L.ξRad)) := fun u hu ↦ by
    have hu2 : u ∈ Metric.ball u₀ (2 * L.uRad) :=
      Metric.ball_subset_ball (by linarith [L.uRad_pos]) hu
    have hw_cont : Continuous wτ :=
      continuous_const.mul (contDiff_scaledGaussian (4 * (k + 1)) τ).continuous
    have hψ_ξ : ContinuousOn (fun ξ ↦ L.ψ (u, ξ)) (Metric.ball (0 : V) L.ξRad) :=
      L.contDiffOn_ψ.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun ξ hξ ↦ ⟨hu2, hξ⟩
    have hH_ξ : ContinuousOn (fun ξ ↦ spinKernelInFrame Q Py (H s) (L.ψ (u, ξ)) y)
        (Metric.ball (0 : V) L.ξRad) :=
      (hH.contDiffOn_x s hs Q Py y hy).continuousOn.comp hψ_ξ
        fun ξ hξ ↦ hψ_fr (u, ξ) ⟨hu2, hξ⟩
    have hG_cont : ContinuousOn (G u) (Metric.ball (0 : V) L.ξRad) :=
      hw_cont.continuousOn.smul (continuousOn_finsetSum _ fun r _ ↦
        (((ContinuousLinearMap.compL ℝ (SpinCoordSpace Fpos Fneg)
          (SpinCoordSpace Fpos Fneg) (SpinCoordSpace Fpos Fneg)).continuous₂).comp_continuousOn
          (((hAr_cd r).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
            fun ξ hξ ↦ ⟨hu2, hξ⟩).prodMk hH_ξ)).const_smul (τ ^ r))
    exact hG_cont.aestronglyMeasurable Metric.isOpen_ball.measurableSet
  have hG_meas : ∀ u ∈ Metric.ball u₀ L.uRad, ∀ j : ℕ, (j : WithTop ℕ∞) ≤ (m : ℕ∞) →
      AEStronglyMeasurable (fun ξ ↦ iteratedFDeriv ℝ j (G · ξ) u)
        (volume.restrict (Metric.ball (0 : V) L.ξRad)) := fun u hu j hj ↦
    aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable Metric.isOpen_ball hG_meas0
      ((ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr (ae_of_all _ hG_diff))
      j (by exact_mod_cast hj) u hu
  have hG_bd : ∀ᵐ ξ ∂(volume.restrict (Metric.ball (0 : V) L.ξRad)),
      ∀ u ∈ Metric.ball u₀ L.uRad, ∀ j : ℕ, (j : WithTop ℕ∞) ≤ (m : ℕ∞) →
        ‖iteratedFDeriv ℝ j (G · ξ) u‖ ≤ wτ ξ * (Bnear * s ^ 2) := by
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    refine ae_of_all _ fun ξ hξ u hu j hj ↦ ?_
    have hjm : j ≤ m := by exact_mod_cast hj
    by_cases hξ_half : ξ ∈ Metric.closedBall (0 : V) (L.ξRad / 2)
    · have hq_K : (u, ξ) ∈ K_near := ⟨Metric.ball_subset_closedBall hu, hξ_half⟩
      have hψ_u : ContDiffOn ℝ ∞ (fun u' ↦ L.ψ (u', ξ)) (Metric.ball u₀ L.uRad) :=
        L.contDiffOn_ψ.comp (contDiffOn_id.prodMk contDiffOn_const) fun u' hu' ↦
          ⟨Metric.ball_subset_ball (by linarith [L.uRad_pos]) hu', hξ⟩
      have hH_u : ContDiffOn ℝ (m : WithTop ℕ∞)
          (fun u' ↦ spinKernelInFrame Q Py (H s) (L.ψ (u', ξ)) y) (Metric.ball u₀ L.uRad) :=
        (hH.contDiffOn_x s hs Q Py y hy).comp (hψ_u.of_le (by norm_cast; exact le_top))
          fun u' hu' ↦ hψ_fr (u', ξ) ⟨Metric.ball_subset_ball (by linarith [L.uRad_pos]) hu', hξ⟩
      have hHu_bd : ∀ a ≤ m,
          ‖iteratedFDeriv ℝ a (fun u' ↦ spinKernelInFrame Q Py (H s) (L.ψ (u', ξ)) y) u‖ ≤
            C_comp * s ^ 2 := fun a ham ↦ by
        have hψ_Kp : L.ψ (u, ξ) ∈ Kp := ⟨(u, ξ), hq_K, rfl⟩
        rw [← iteratedFDerivWithin_of_isOpen a Metric.isOpen_ball hu]
        have hcomp := norm_iteratedFDerivWithin_comp_le
          (hH.contDiffOn_x s hs Q Py y hy) (hψ_u.of_le (by norm_cast; exact le_top))
          (by exact_mod_cast ham : (a : WithTop ℕ∞) ≤ (m : WithTop ℕ∞))
          Q.norm.isOpen_frameCoord.uniqueDiffOn Metric.isOpen_ball.uniqueDiffOn
          (fun u' hu' ↦ hψ_fr (u', ξ)
            ⟨Metric.ball_subset_ball (by linarith [L.uRad_pos]) hu', hξ⟩)
          hu (C := BHn * s ^ 2) (D := D)
          (fun b hba ↦ by
            rw [iteratedFDerivWithin_of_isOpen b Q.norm.isOpen_frameCoord (hKp_sub hψ_Kp)]
            exact hBHn_le s hs y hy (L.ψ (u, ξ)) hψ_Kp b (hba.trans ham))
          (fun b hb1 hba ↦ by
            rw [iteratedFDerivWithin_of_isOpen b Metric.isOpen_ball hu]
            have h1 := norm_iteratedFDeriv_curry_left_le hB_tgt_open L.contDiffOn_ψ
              (hK_near_sub hq_K) b
            have hbm : b < m + 1 := Nat.lt_succ_of_le (hba.trans ham)
            have h2 : ‖iteratedFDeriv ℝ b L.ψ (u, ξ)‖ ≤ D := by
              have h3 := hDψ_le ⟨b, hbm⟩ (u, ξ) hq_K
              have h4 : Dψ ⟨b, hbm⟩ ≤ ∑ c : Fin (m + 1), Dψ c :=
                Finset.single_le_sum (fun c _ ↦ hDψ_nn c)
                  (Finset.mem_univ (⟨b, hbm⟩ : Fin (m + 1)))
              linarith
            exact (h1.trans h2).trans (le_self_pow₀ hD_ge_one (by omega)))
        have hfac : (a ! : ℝ) ≤ (m ! : ℝ) := by exact_mod_cast Nat.factorial_le ham
        have hpow : D ^ a ≤ D ^ m := pow_le_pow_right₀ hD_ge_one ham
        calc ‖iteratedFDerivWithin ℝ a
                (fun u' ↦ spinKernelInFrame Q Py (H s) (L.ψ (u', ξ)) y)
                (Metric.ball u₀ L.uRad) u‖
            ≤ (a ! : ℝ) * (BHn * s ^ 2) * D ^ a := hcomp
          _ ≤ (m ! : ℝ) * (BHn * s ^ 2) * D ^ m := by
              have h1 := mul_le_mul_of_nonneg_right hfac (by positivity : 0 ≤ BHn * s ^ 2)
              exact mul_le_mul h1 hpow (by positivity) (by positivity)
          _ = C_comp * s ^ 2 := by dsimp only [C_comp]; ring
      have hterm_bd : ∀ r ∈ Finset.range (N + 1),
          ‖iteratedFDeriv ℝ j (fun u' ↦ (τ ^ r) •
            ((A_r r (u', ξ)).comp (spinKernelInFrame Q Py (H s) (L.ψ (u', ξ)) y))) u‖ ≤
            T ^ r * (2 ^ m * MAmax * C_comp * s ^ 2) := fun r hr ↦ by
        have hr_lt : r < N + 1 := Finset.mem_range.mp hr
        have hA_u : ContDiffOn ℝ (m : WithTop ℕ∞) (fun u' ↦ A_r r (u', ξ))
            (Metric.ball u₀ L.uRad) :=
          ((hAr_cd r).comp (contDiffOn_id.prodMk contDiffOn_const) fun u' hu' ↦
            ⟨Metric.ball_subset_ball (by linarith [L.uRad_pos]) hu', hξ⟩).of_le
            (by norm_cast; exact le_top)
        have hprod_cd : ContDiffAt ℝ (j : WithTop ℕ∞)
            (fun u' ↦ (A_r r (u', ξ)).comp (spinKernelInFrame Q Py (H s) (L.ψ (u', ξ)) y)) u :=
          ((hA_u.clm_comp hH_u).contDiffAt (Metric.isOpen_ball.mem_nhds hu)).of_le
            (by exact_mod_cast hjm)
        rw [iteratedFDeriv_const_smul_apply' hprod_cd, norm_smul,
          Real.norm_of_nonneg (pow_nonneg hτ.1.le r)]
        have hcomp_bd := norm_iteratedFDeriv_clm_comp_le Metric.isOpen_ball hu hA_u hH_u
          (by exact_mod_cast hjm)
        have hsum_le : ∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) *
            ‖iteratedFDeriv ℝ a (fun u' ↦ A_r r (u', ξ)) u‖ *
            ‖iteratedFDeriv ℝ (j - a) (fun u' ↦ spinKernelInFrame Q Py (H s) (L.ψ (u', ξ)) y) u‖ ≤
            2 ^ m * MAmax * C_comp * s ^ 2 := by
          have hpt : ∀ a ∈ Finset.range (j + 1),
              (j.choose a : ℝ) * ‖iteratedFDeriv ℝ a (fun u' ↦ A_r r (u', ξ)) u‖ *
                ‖iteratedFDeriv ℝ (j - a)
                  (fun u' ↦ spinKernelInFrame Q Py (H s) (L.ψ (u', ξ)) y) u‖ ≤
                (j.choose a : ℝ) * (MAmax * (C_comp * s ^ 2)) := fun a ha ↦ by
            have haj : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            have ha_lt : a < m + 1 := Nat.lt_succ_of_le (haj.trans hjm)
            have hA_a : ‖iteratedFDeriv ℝ a (fun u' ↦ A_r r (u', ξ)) u‖ ≤ MAmax :=
              (norm_iteratedFDeriv_curry_left_le hB_tgt_open (hAr_cd r) (hK_near_sub hq_K) a).trans
                ((hMA_le ⟨r, hr_lt⟩ ⟨a, ha_lt⟩ (u, ξ) hq_K).trans
                  ((Finset.single_le_sum (f := fun b : Fin (m + 1) ↦ MA ⟨r, hr_lt⟩ b)
                    (fun b _ ↦ hMA_nn _ b) (Finset.mem_univ (⟨a, ha_lt⟩ : Fin (m + 1)))).trans
                    (Finset.single_le_sum
                      (f := fun r' : Fin (N + 1) ↦ ∑ b : Fin (m + 1), MA r' b)
                      (fun r' _ ↦ Finset.sum_nonneg fun b _ ↦ hMA_nn r' b)
                      (Finset.mem_univ (⟨r, hr_lt⟩ : Fin (N + 1))))))
            have hH_a := hHu_bd (j - a) ((Nat.sub_le j a).trans hjm)
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul hA_a hH_a (norm_nonneg _) hMAmax_nn) (Nat.cast_nonneg _)
          have hsum_choose : ∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) = (2 : ℝ) ^ j := by
            exact_mod_cast Nat.sum_range_choose j
          calc ∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) *
                  ‖iteratedFDeriv ℝ a (fun u' ↦ A_r r (u', ξ)) u‖ *
                  ‖iteratedFDeriv ℝ (j - a)
                    (fun u' ↦ spinKernelInFrame Q Py (H s) (L.ψ (u', ξ)) y) u‖
              ≤ ∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) * (MAmax * (C_comp * s ^ 2)) :=
                Finset.sum_le_sum hpt
            _ = (2 : ℝ) ^ j * (MAmax * (C_comp * s ^ 2)) := by
                rw [← Finset.sum_mul, hsum_choose]
            _ ≤ (2 : ℝ) ^ m * (MAmax * (C_comp * s ^ 2)) :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjm) (by positivity)
            _ = 2 ^ m * MAmax * C_comp * s ^ 2 := by ring
        exact mul_le_mul (pow_le_pow_left₀ hτ.1.le hτ.2 r)
          (hcomp_bd.trans hsum_le) (norm_nonneg _) (pow_nonneg hT.le r)
      have hsum_cd : ContDiffAt ℝ (j : WithTop ℕ∞)
          (fun u' ↦ ∑ r ∈ Finset.range (N + 1), (τ ^ r) •
            ((A_r r (u', ξ)).comp (spinKernelInFrame Q Py (H s) (L.ψ (u', ξ)) y))) u := by
        have hcd_all : ContDiffOn ℝ (m : WithTop ℕ∞)
            (fun u' ↦ ∑ r ∈ Finset.range (N + 1), (τ ^ r) •
              ((A_r r (u', ξ)).comp (spinKernelInFrame Q Py (H s) (L.ψ (u', ξ)) y)))
            (Metric.ball u₀ L.uRad) :=
          ContDiffOn.sum fun r _ ↦ ContDiffOn.const_smul (τ ^ r)
            ((((hAr_cd r).comp (contDiffOn_id.prodMk contDiffOn_const) fun u' hu' ↦
              ⟨Metric.ball_subset_ball (by linarith [L.uRad_pos]) hu', hξ⟩).of_le
              (by norm_cast; exact le_top)).clm_comp hH_u)
        exact (hcd_all.contDiffAt (Metric.isOpen_ball.mem_nhds hu)).of_le (by exact_mod_cast hjm)
      change ‖iteratedFDeriv ℝ j (fun u' ↦ wτ ξ • ∑ r ∈ Finset.range (N + 1), (τ ^ r) •
          ((A_r r (u', ξ)).comp (spinKernelInFrame Q Py (H s) (L.ψ (u', ξ)) y))) u‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply' hsum_cd, norm_smul,
        Real.norm_of_nonneg (hwτ_pos ξ).le,
        iteratedFDeriv_fun_sum_apply fun r _ ↦ by
          have hA_u : ContDiffOn ℝ (m : WithTop ℕ∞) (fun u' ↦ A_r r (u', ξ))
              (Metric.ball u₀ L.uRad) :=
            ((hAr_cd r).comp (contDiffOn_id.prodMk contDiffOn_const) fun u' hu' ↦
              ⟨Metric.ball_subset_ball (by linarith [L.uRad_pos]) hu', hξ⟩).of_le
              (by norm_cast; exact le_top)
          exact ((ContDiffOn.const_smul (τ ^ r) (hA_u.clm_comp hH_u)).contDiffAt
            (Metric.isOpen_ball.mem_nhds hu)).of_le (by exact_mod_cast hjm)]
      refine mul_le_mul_of_nonneg_left ?_ (hwτ_pos ξ).le
      calc ‖∑ r ∈ Finset.range (N + 1), iteratedFDeriv ℝ j (fun u' ↦ (τ ^ r) •
              ((A_r r (u', ξ)).comp (spinKernelInFrame Q Py (H s) (L.ψ (u', ξ)) y))) u‖
          ≤ ∑ r ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ j (fun u' ↦ (τ ^ r) •
              ((A_r r (u', ξ)).comp (spinKernelInFrame Q Py (H s) (L.ψ (u', ξ)) y))) u‖ :=
            norm_sum_le _ _
        _ ≤ ∑ r ∈ Finset.range (N + 1), T ^ r * (2 ^ m * MAmax * C_comp * s ^ 2) :=
            Finset.sum_le_sum hterm_bd
        _ = Bnear * s ^ 2 := by dsimp only [Bnear]; rw [← Finset.sum_mul]; ring
    · have hEv : (G · ξ) =ᶠ[𝓝 u] 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hu] with u' hu'
        have hnot_v : L.ψ (u', ξ) ∉ Metric.closedBall v₀ L.vRad := fun hmem ↦
          hξ_half (by
            simpa [Metric.mem_closedBall, dist_zero_right] using
              L.norm_le_half_ξRad_of_ψ_mem u' (Metric.ball_subset_closedBall hu') ξ hξ hmem)
        have hb0 : L.bump (L.ψ (u', ξ)) = 0 := L.bump.zero_of_le_dist (by
          rw [L.bump_rOut]
          exact le_of_not_ge (by simpa [Metric.mem_closedBall] using hnot_v))
        have hAr0 : ∀ r, A_r r (u', ξ) = 0 := fun r ↦ by
          dsimp only [A_r, nearKernelCoeff]
          rw [hb0, mul_zero, zero_mul, zero_mul, zero_mul]
          exact zero_smul ℝ _
        dsimp only [G]
        simp only [hAr0, ContinuousLinearMap.zero_comp, smul_zero, Finset.sum_const_zero]
        rfl
      rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hEv j).eq_of_nhds,
        iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      exact mul_nonneg (hwτ_pos ξ).le (mul_nonneg hBnear_nn (sq_nonneg s))
  have hwτ_int : Integrable wτ volume := by
    have h1 : Integrable (fun ξ : V ↦ scaledGaussian (4 * (k + 1)) τ ξ) volume := by
      have hs_ne : (Real.sqrt τ)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hτ.1).ne'
      have hstd := (integrable_stdGaussian (4 * (k + 1))).comp_smul hs_ne
      simpa [scaledGaussian_def] using hstd
    exact h1.const_mul _
  have hbound_int : Integrable (fun ξ ↦ wτ ξ * (Bnear * s ^ 2))
      (volume.restrict (Metric.ball (0 : V) L.ξRad)) :=
    (hwτ_int.mul_const (Bnear * s ^ 2)).restrict
  obtain ⟨hF_cd, hF_deriv⟩ := contDiffOn_integral_and_iteratedFDeriv_eq (n := (m : ℕ∞))
    Metric.isOpen_ball
    ((ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr (ae_of_all _ hG_diff))
    hG_meas hG_bd (fun _ _ ↦ hbound_int)
  refine ⟨F, hF_cd, fun u hu ↦ ?_, fun u hu j hj ↦ ?_⟩
  · exact near_spatialComp_integral_eq C i N m hH Qx Py L hτ.1 hs hy hu
  · rw [hF_deriv u hu j (by exact_mod_cast hj)]
    calc ‖∫ ξ in Metric.ball (0 : V) L.ξRad, iteratedFDeriv ℝ j (G · ξ) u‖
        ≤ ∫ ξ in Metric.ball (0 : V) L.ξRad, ‖iteratedFDeriv ℝ j (G · ξ) u‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ξ in Metric.ball (0 : V) L.ξRad, wτ ξ * (Bnear * s ^ 2) := by
          refine integral_mono_ae ?_ hbound_int ?_
          · exact hbound_int.mono' (hG_meas u hu j (by exact_mod_cast hj)).norm
              (hG_bd.mono fun ξ hξ ↦ by
                rw [Real.norm_of_nonneg (norm_nonneg _)]
                exact hξ u hu j (by exact_mod_cast hj))
          · exact hG_bd.mono fun ξ hξ ↦ hξ u hu j (by exact_mod_cast hj)
      _ ≤ ∫ ξ : V, wτ ξ * (Bnear * s ^ 2) :=
          setIntegral_le_integral (hwτ_int.mul_const (Bnear * s ^ 2))
            (ae_of_all _ fun ξ ↦ mul_nonneg (hwτ_pos ξ).le (mul_nonneg hBnear_nn (sq_nonneg s)))
      _ = (∫ ξ : V, wτ ξ) * (Bnear * s ^ 2) := integral_mul_const _ _
      _ = Bnear * s ^ 2 := by
          rw [integral_inv_four_pi_pow_mul_scaledGaussian_eq_one (k + 1) hτ.1, one_mul]

/-- Uniform-in-`τ ∈ (0, T]` `C^m` `O(s²)` bound for a single spin parametrix term composed with
`H s`. -/
theorem exists_bound_iteratedFDeriv_spinSpatialKernelComp_spinParametrixTerm
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches) (N m : ℕ) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    (Qx Py : SpinFramePatch hdim o P S)
    {Kx : Set (EuclideanSpace ℝ (Fin (4 * (k + 1))))} (hKx : IsCompact Kx)
    (hKx_sub : Kx ⊆ Qx.norm.frameCoord) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ ∈ Set.Ioc (0 : ℝ) T, ∀ s ∈ Set.Ioc (0 : ℝ) T,
      ∀ y ∈ Py.norm.frameSet, ∀ u ∈ Kx, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j
          (fun u' ↦ spinKernelInFrame Qx Py
            (spinSpatialKernelComp (spinParametrixTerm C i N τ) (H s)) u' y) u‖ ≤
          B * s ^ 2 := by
  classical
  let V := EuclideanSpace ℝ (Fin (4 * (k + 1)))
  let Q := C.patch i
  have hloc : ∀ u₀ ∈ Kx, ∃ W : Set V, IsOpen W ∧ u₀ ∈ W ∧
      ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ τ ∈ Set.Ioc (0 : ℝ) T, ∀ s ∈ Set.Ioc (0 : ℝ) T,
        ∀ y ∈ Py.norm.frameSet, ∀ u ∈ W, ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j
            (fun u' ↦ spinKernelInFrame Qx Py
              (spinSpatialKernelComp (spinParametrixTerm C i N τ) (H s)) u' y) u‖ ≤
            B₀ * s ^ 2 := by
    intro u₀ hu₀
    by_cases hx₀_base : Qx.norm.chartFromV u₀ ∈ Q.norm.baseSet
    · let v₀ := Q.norm.chartToV (Qx.norm.chartFromV u₀)
      obtain ⟨L⟩ := exists_localLogInv Qx.norm Q.norm (hKx_sub hu₀)
        (Q.norm.chartToV_mem_baseCoord hx₀_base)
        (Q.norm.chartFromV_chartToV (Q.norm.baseSet_subset_frameSet hx₀_base))
      have hcb_sub : Metric.closedBall u₀ L.uRad ⊆ Qx.norm.frameCoord :=
        (Metric.closedBall_subset_ball (by linarith [L.uRad_pos])).trans L.ball_u_subset
      let ηM : M → ℝ := Set.indicator Q.norm.frameSet (fun z ↦ L.bump (Q.norm.chartToV z))
      let Uhalf : Set M := Q.norm.frameSet ∩ Q.norm.chartToV ⁻¹' Metric.ball v₀ (L.vRad / 2)
      have hUhalf_open : IsOpen Uhalf :=
        Q.norm.contMDiffOn_chartToV.continuousOn.isOpen_inter_preimage Q.norm.isOpen_frameSet
          Metric.isOpen_ball
      have hdisj : Disjoint (Qx.norm.chartFromV '' Metric.closedBall u₀ L.uRad) Uhalfᶜ := by
        rw [Set.disjoint_left]
        rintro _ ⟨u, hu, rfl⟩ hnot
        exact hnot ⟨Q.norm.baseSet_subset_frameSet (L.diag_mem_ball u hu).1,
          (L.diag_mem_ball u hu).2⟩
      have hfar_van : ∀ τ ∈ Set.Ioc (0 : ℝ) T, ∀ u ∈ Metric.ball u₀ L.uRad, ∀ z ∉ Uhalfᶜ,
          (1 - ηM z) • spinParametrixTerm C i N τ (Qx.norm.chartFromV u) z = 0 :=
        fun _ _ _ _ z hz ↦ by
          have hzU : z ∈ Uhalf := not_not.mp hz
          have hb1 : L.bump (Q.norm.chartToV z) = 1 := L.bump.one_of_mem_closedBall (by
            rw [L.bump_rIn]; exact Metric.ball_subset_closedBall hzU.2)
          simp [ηM, Set.indicator_of_mem hzU.1, hb1]
      have hw_le : ∀ z, |1 - ηM z| ≤ 1 := fun z ↦ by
        have h0 : 0 ≤ ηM z := by
          by_cases hz : z ∈ Q.norm.frameSet
          · simp [ηM, Set.indicator_of_mem hz, L.bump.nonneg]
          · simp [ηM, Set.indicator_of_notMem hz]
        have h1 : ηM z ≤ 1 := by
          by_cases hz : z ∈ Q.norm.frameSet
          · simp [ηM, Set.indicator_of_mem hz, L.bump.le_one]
          · simp [ηM, Set.indicator_of_notMem hz]
        rw [abs_le]; constructor <;> linarith
      obtain ⟨Bfar, hBfar_nn, hBfar⟩ :=
        exists_bound_iteratedFDeriv_spinSpatialKernelComp_spinParametrixTerm_offDiag C i N m hT hH
          Qx Py L.uRad_pos hcb_sub hUhalf_open.isClosed_compl hdisj
          (continuous_const.sub L.continuous_bump_chartToV) hw_le hfar_van
      obtain ⟨Bnear, hBnear_nn, hBnear⟩ :=
        exists_bound_iteratedFDeriv_spinSpatialKernelComp_spinParametrixTerm_near C i N m hT hH
          Qx Py L
      refine ⟨Metric.ball u₀ L.uRad, Metric.isOpen_ball, Metric.mem_ball_self L.uRad_pos,
        Bnear + Bfar, add_nonneg hBnear_nn hBfar_nn, fun τ hτ s hs y hy u hu j hj ↦ ?_⟩
      obtain ⟨Fnear, hFnear_cd, hFnear_eq, hFnear_bd⟩ := hBnear τ hτ s hs y hy
      obtain ⟨hFfar_cd, hFfar_bd⟩ := hBfar τ hτ s hs y hy
      let Ffar : V → SpinEndCoord Fpos Fneg := fun u' ↦
        ∑ r : Fin C.numPatches,
          ∫ z, Set.indicator (C.patch r).norm.frameSet (fun z ↦
            ((1 - ηM z) * C.pou r z) •
              (spinKernelInFrame Qx (C.patch r) (spinParametrixTerm C i N τ) u' z).comp
                (spinKernelInFrame (C.patch r) Py (H s) ((C.patch r).norm.chartToV z) y)) z
            ∂riemannianVolume 𝓘(ℝ, E) M
      have hEv : (fun u' ↦ spinKernelInFrame Qx Py
            (spinSpatialKernelComp (spinParametrixTerm C i N τ) (H s)) u' y) =ᶠ[𝓝 u]
          (Fnear + Ffar) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hu] with u' hu'
        have hu'_fr : u' ∈ Qx.norm.frameCoord := hcb_sub (Metric.ball_subset_closedBall hu')
        have hint := integrable_spinParametrixTerm_comp_regular C i N hH hτ.1 hs
          (Qx.norm.chartFromV u') y
        let Lf := spinCoordCLM Qx Py (Qx.norm.chartFromV_mem_frameSet hu'_fr) hy
        have hLf_int := Lf.integrable_comp hint
        have hη_le : ∀ z, ‖ηM z‖ ≤ 1 := fun z ↦ by
          by_cases hz : z ∈ Q.norm.frameSet
          · simp [ηM, Set.indicator_of_mem hz, Real.norm_of_nonneg L.bump.nonneg, L.bump.le_one]
          · simp [ηM, Set.indicator_of_notMem hz]
        have h1_int : Integrable (fun z ↦ ηM z •
            spinFrameKernelCoord Qx Py (Qx.norm.chartFromV_mem_frameSet hu'_fr) hy
              ((spinParametrixTerm C i N τ (Qx.norm.chartFromV u') z).comp (H s z y)))
            (riemannianVolume 𝓘(ℝ, E) M) :=
          hLf_int.norm.mono'
            (L.continuous_bump_chartToV.aestronglyMeasurable.smul hLf_int.aestronglyMeasurable)
            (ae_of_all _ fun z ↦ by
              rw [norm_smul]
              exact mul_le_of_le_one_left (norm_nonneg _) (hη_le z))
        have h2_int : Integrable (fun z ↦ (1 - ηM z) •
            spinFrameKernelCoord Qx Py (Qx.norm.chartFromV_mem_frameSet hu'_fr) hy
              ((spinParametrixTerm C i N τ (Qx.norm.chartFromV u') z).comp (H s z y)))
            (riemannianVolume 𝓘(ℝ, E) M) :=
          hLf_int.norm.mono'
            ((continuous_const.sub L.continuous_bump_chartToV).aestronglyMeasurable.smul
              hLf_int.aestronglyMeasurable)
            (ae_of_all _ fun z ↦ by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_of_le_one_left (norm_nonneg _) (hw_le z))
        have hFfar_eq : Ffar u' = ∫ z, (1 - ηM z) •
            spinFrameKernelCoord Qx Py (Qx.norm.chartFromV_mem_frameSet hu'_fr) hy
              ((spinParametrixTerm C i N τ (Qx.norm.chartFromV u') z).comp (H s z y))
            ∂riemannianVolume 𝓘(ℝ, E) M :=
          (spinFrameKernelCoord_weighted_spatialKernelComp_eq_sum C Qx Py hu'_fr hy
            (continuous_const.sub L.continuous_bump_chartToV)
            (fun z ↦ by simpa [Real.norm_eq_abs] using hw_le z) hint).symm
        change spinKernelInFrame Qx Py
            (spinSpatialKernelComp (spinParametrixTerm C i N τ) (H s)) u' y =
          Fnear u' + Ffar u'
        rw [spinKernelInFrame_of_mem Qx Py _ hu'_fr hy, spinSpatialKernelComp_def,
          spinFrameKernelCoord_integral Qx Py (Qx.norm.chartFromV_mem_frameSet hu'_fr) hy hint,
          hFnear_eq u' hu', hFfar_eq]
        change _ = (∫ z, ηM z •
            spinFrameKernelCoord Qx Py (Qx.norm.chartFromV_mem_frameSet hu'_fr) hy
              ((spinParametrixTerm C i N τ (Qx.norm.chartFromV u') z).comp (H s z y))
            ∂riemannianVolume 𝓘(ℝ, E) M) +
          ∫ z, (1 - ηM z) •
            spinFrameKernelCoord Qx Py (Qx.norm.chartFromV_mem_frameSet hu'_fr) hy
              ((spinParametrixTerm C i N τ (Qx.norm.chartFromV u') z).comp (H s z y))
            ∂riemannianVolume 𝓘(ℝ, E) M
        rw [← integral_add h1_int h2_int]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [← add_smul, add_sub_cancel, one_smul]
      change ContDiffOn ℝ (↑m) Ffar (Metric.ball u₀ L.uRad) at hFfar_cd
      change ∀ u ∈ Metric.ball u₀ L.uRad, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j Ffar u‖ ≤ Bfar * s ^ 2 at hFfar_bd
      rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hEv j).eq_of_nhds,
        iteratedFDeriv_add_apply
        ((hFnear_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hu)).of_le (by exact_mod_cast hj))
        ((hFfar_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hu)).of_le (by exact_mod_cast hj))]
      calc ‖iteratedFDeriv ℝ j Fnear u + iteratedFDeriv ℝ j Ffar u‖
          ≤ ‖iteratedFDeriv ℝ j Fnear u‖ + ‖iteratedFDeriv ℝ j Ffar u‖ := norm_add_le _ _
        _ ≤ Bnear * s ^ 2 + Bfar * s ^ 2 := add_le_add (hFnear_bd u hu j hj) (hFfar_bd u hu j hj)
        _ = (Bnear + Bfar) * s ^ 2 := by ring
    · have hx₀_not : Qx.norm.chartFromV u₀ ∉ tsupport (C.pou i) := fun hmem ↦
        hx₀_base (C.normCover.tsupport_subset_baseSet i hmem)
      let Ooff : Set V := Qx.norm.frameCoord ∩ Qx.norm.chartFromV ⁻¹' (tsupport (C.pou i))ᶜ
      have hOoff_open : IsOpen Ooff :=
        Qx.norm.contMDiffOn_chartFromV_frameCoord.continuousOn.isOpen_inter_preimage
          Qx.norm.isOpen_frameCoord (isClosed_tsupport _).isOpen_compl
      obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hOoff_open u₀ ⟨hKx_sub hu₀, hx₀_not⟩
      have hcb_sub : Metric.closedBall u₀ (ρ / 2) ⊆ Qx.norm.frameCoord := fun u hu ↦
        (hρ_sub (Metric.closedBall_subset_ball (by linarith) hu)).1
      have hdisj : Disjoint (Qx.norm.chartFromV '' Metric.closedBall u₀ (ρ / 2))
          (tsupport (C.pou i)) := by
        rw [Set.disjoint_left]
        rintro _ ⟨u, hu, rfl⟩ hmem
        exact (hρ_sub (Metric.closedBall_subset_ball (by linarith) hu)).2 hmem
      have hvan : ∀ τ ∈ Set.Ioc (0 : ℝ) T, ∀ u ∈ Metric.ball u₀ (ρ / 2),
          ∀ z ∉ tsupport (C.pou i),
            (1 : ℝ) • spinParametrixTerm C i N τ (Qx.norm.chartFromV u) z = 0 :=
        fun τ _ u _ z hz ↦ by
          rw [one_smul]
          exact spinParametrixTerm_eq_zero_of_not_mem_paramSupport C i N τ fun hmem ↦
            hz (C.normCover.snd_mem_tsupport_of_mem_paramSupport i hmem)
      obtain ⟨Boff, hBoff_nn, hBoff⟩ :=
        exists_bound_iteratedFDeriv_spinSpatialKernelComp_spinParametrixTerm_offDiag C i N m hT hH
          Qx Py (by linarith : 0 < ρ / 2) hcb_sub (isClosed_tsupport _) hdisj
          continuous_const (fun _ ↦ by simp) hvan
      refine ⟨Metric.ball u₀ (ρ / 2), Metric.isOpen_ball, Metric.mem_ball_self (by linarith),
        Boff, hBoff_nn, fun τ hτ s hs y hy u hu j hj ↦ ?_⟩
      obtain ⟨_, hbd⟩ := hBoff τ hτ s hs y hy
      have hEv : (fun u' ↦ spinKernelInFrame Qx Py
            (spinSpatialKernelComp (spinParametrixTerm C i N τ) (H s)) u' y) =ᶠ[𝓝 u]
          (fun u' ↦ ∑ r : Fin C.numPatches,
            ∫ z, Set.indicator (C.patch r).norm.frameSet (fun z ↦
              ((1 : ℝ) * C.pou r z) •
                (spinKernelInFrame Qx (C.patch r) (spinParametrixTerm C i N τ) u' z).comp
                  (spinKernelInFrame (C.patch r) Py (H s) ((C.patch r).norm.chartToV z) y)) z
              ∂riemannianVolume 𝓘(ℝ, E) M) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hu] with u' hu'
        have hu'_fr := hcb_sub (Metric.ball_subset_closedBall hu')
        simpa only [one_mul] using spinKernelInFrame_spinSpatialKernelComp_eq_sum C Qx Py hu'_fr hy
          (integrable_spinParametrixTerm_comp_regular C i N hH hτ.1 hs
            (Qx.norm.chartFromV u') y)
      rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hEv j).eq_of_nhds]
      exact hbd u hu j hj
  have hloc' : ∀ x : Kx, ∃ W : Set V, IsOpen W ∧ x.1 ∈ W ∧
      ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ τ ∈ Set.Ioc (0 : ℝ) T, ∀ s ∈ Set.Ioc (0 : ℝ) T,
        ∀ y ∈ Py.norm.frameSet, ∀ u ∈ W, ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j
            (fun u' ↦ spinKernelInFrame Qx Py
              (spinSpatialKernelComp (spinParametrixTerm C i N τ) (H s)) u' y) u‖ ≤
            B₀ * s ^ 2 :=
    fun x ↦ hloc x.1 x.2
  choose W hW_open hx_W B₀ hB₀_nn hB₀_le using hloc'
  obtain ⟨s_fin, hs_cov⟩ := hKx.elim_finite_subcover W hW_open fun u hu ↦
    Set.mem_iUnion.mpr ⟨⟨u, hu⟩, hx_W ⟨u, hu⟩⟩
  refine ⟨∑ x ∈ s_fin, B₀ x, Finset.sum_nonneg fun x _ ↦ hB₀_nn x,
    fun τ hτ s hs y hy u hu j hj ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp (hs_cov hu) with ⟨x, hx_s, hu_W⟩
  exact (hB₀_le x τ hτ s hs y hy u hu_W j hj).trans
    (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun x' _ ↦ hB₀_nn x') hx_s) (sq_nonneg s))

/-- Uniform-in-`τ ∈ (0, T]` `C^m` `O(s²)` bound for
`spinSpatialKernelComp (spinParametrix C N τ) (H s)`. -/
theorem exists_bound_iteratedFDeriv_spinSpatialKernelComp_spinParametrix
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N m : ℕ) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    (Qx Py : SpinFramePatch hdim o P S)
    {Kx : Set (EuclideanSpace ℝ (Fin (4 * (k + 1))))} (hKx : IsCompact Kx)
    (hKx_sub : Kx ⊆ Qx.norm.frameCoord) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ ∈ Set.Ioc (0 : ℝ) T, ∀ s ∈ Set.Ioc (0 : ℝ) T,
      ∀ y ∈ Py.norm.frameSet, ∀ u ∈ Kx, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j
          (fun u' ↦ spinKernelInFrame Qx Py
            (spinSpatialKernelComp (spinParametrix C N τ) (H s)) u' y) u‖ ≤
          B * s ^ 2 := by
  have hterm : ∀ i : Fin C.numPatches, ∃ B_i : ℝ, 0 ≤ B_i ∧
      ∀ τ ∈ Set.Ioc (0 : ℝ) T, ∀ s ∈ Set.Ioc (0 : ℝ) T,
        ∀ y ∈ Py.norm.frameSet, ∀ u ∈ Kx, ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j
            (fun u' ↦ spinKernelInFrame Qx Py
              (spinSpatialKernelComp (spinParametrixTerm C i N τ) (H s)) u' y) u‖ ≤
            B_i * s ^ 2 := fun i ↦
    exists_bound_iteratedFDeriv_spinSpatialKernelComp_spinParametrixTerm C i N m hT hH Qx Py hKx
      hKx_sub
  choose B_i hBi_nn hBi_le using hterm
  refine ⟨∑ i : Fin C.numPatches, B_i i, Finset.sum_nonneg fun i _ ↦ hBi_nn i,
    fun τ hτ s hs y hy u hu j hj ↦ ?_⟩
  have hEv : (fun u' ↦ spinKernelInFrame Qx Py
        (spinSpatialKernelComp (spinParametrix C N τ) (H s)) u' y) =ᶠ[𝓝 u]
      (fun u' ↦ ∑ i : Fin C.numPatches,
        spinKernelInFrame Qx Py
          (spinSpatialKernelComp (spinParametrixTerm C i N τ) (H s)) u' y) := by
    filter_upwards [Qx.norm.isOpen_frameCoord.mem_nhds (hKx_sub hu)] with u' hu'
    have hsum : spinSpatialKernelComp (spinParametrix C N τ) (H s) =
        fun x' y' ↦ ∑ i : Fin C.numPatches,
          spinSpatialKernelComp (spinParametrixTerm C i N τ) (H s) x' y' :=
      funext fun x' ↦ funext fun y' ↦ by
        have hp : spinParametrix C N τ = fun a b ↦ ∑ i : Fin C.numPatches,
            spinParametrixTerm C i N τ a b :=
          funext fun a ↦ funext fun b ↦ spinParametrix_def C N τ a b
        rw [hp]
        exact spinSpatialKernelComp_sum_left Finset.univ (fun i ↦ spinParametrixTerm C i N τ)
          (H s) fun i _ ↦ integrable_spinParametrixTerm_comp_regular C i N hH hτ.1 hs x' y'
    rw [hsum, spinKernelInFrame_sum]
  have hcd_i : ∀ i : Fin C.numPatches, ContDiffAt ℝ (j : WithTop ℕ∞)
      (fun u' ↦ spinKernelInFrame Qx Py
        (spinSpatialKernelComp (spinParametrixTerm C i N τ) (H s)) u' y) u := fun i ↦ by
    have hcd := (contDiffOn_spinKernelInFrame_spinSpatialKernelComp_of_joint C
      (fun P₁ P₂ ↦ contDiffOn_spinKernelInFrame_spinParametrixTerm_joint C i N P₁ P₂) hH Qx Py
      hs hy).comp (contDiffOn_const.prodMk contDiffOn_id) fun u' hu' ↦ ⟨hτ.1, hu'⟩
    exact (hcd.contDiffAt (Qx.norm.isOpen_frameCoord.mem_nhds (hKx_sub hu))).of_le
      (by norm_cast; exact le_top)
  rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hEv j).eq_of_nhds,
    iteratedFDeriv_fun_sum_apply fun i _ ↦ hcd_i i]
  calc ‖∑ i : Fin C.numPatches, iteratedFDeriv ℝ j
          (fun u' ↦ spinKernelInFrame Qx Py
            (spinSpatialKernelComp (spinParametrixTerm C i N τ) (H s)) u' y) u‖
      ≤ ∑ i : Fin C.numPatches, ‖iteratedFDeriv ℝ j
          (fun u' ↦ spinKernelInFrame Qx Py
            (spinSpatialKernelComp (spinParametrixTerm C i N τ) (H s)) u' y) u‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Fin C.numPatches, B_i i * s ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hBi_le i τ hτ s hs y hy u hu j hj
    _ = (∑ i : Fin C.numPatches, B_i i) * s ^ 2 := (Finset.sum_mul _ _ _).symm

end SpatialSpinParametrixBounds

end IndexTheory

end
