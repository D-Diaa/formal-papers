/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinKernelFamily
public import PaperLib.Geometry.IndexTheory.ParametrixComp

/-!
# Regularity and Uniform Derivative Bounds for Spatial Spin Parametrix Composition

Establishes smoothness, joint continuity, and uniform-in-`τ ∈ (0, T]` `C^m` `O(s²)` derivative
bounds for the spatial composition `spinSpatialKernelComp (spinParametrix C N τ) (H s)` of the
order-`N` spin parametrix with any `(T, m)`-regular spin kernel family `H`.
-/

@[expose] public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators Nat

open TauCeti
open PaperLib (aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable)

namespace IndexTheory

open PaperLib.Geometry.IndexTheory (SpinSpace)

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

/-- Local frame coordinate map `SpinKernelFiber P x y →L[ℝ] SpinEndCoord Fpos Fneg` as a
continuous `ℝ`-linear map. -/
def spinCoordCLM {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Qx Py : SpinFramePatch hdim o P S) {x y : M}
    (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet) :
    SpinKernelFiber P x y →L[ℝ] SpinEndCoord Fpos Fneg :=
  let _ : FiniteDimensional ℂ (SpinSpace P x) :=
    VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (SpinSpace P) x
  let _ : FiniteDimensional ℂ (SpinSpace P y) :=
    VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (SpinSpace P) y
  let _ : FiniteDimensional ℝ (SpinKernelFiber P x y) := Module.Finite.trans ℂ _
  LinearMap.toContinuousLinearMap
    { toFun := spinFrameKernelCoord Qx Py hx hy
      map_add' := spinFrameKernelCoord_add Qx Py hx hy
      map_smul' := spinFrameKernelCoord_smul Qx Py hx hy }

/-- General joint `C^∞` regularity in `(τ, u)` for `spinSpatialKernelComp (A τ) (H s)` whenever
`A` is jointly `C^∞` in `(τ, u, w)` on `(0, ∞) × P₁.norm.frameCoord × P₂.norm.frameCoord`. -/
theorem contDiffOn_spinKernelInFrame_spinSpatialKernelComp_of_joint
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {T : ℝ} {m : ℕ}
    {A : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hA_cd : ∀ (P₁ P₂ : SpinFramePatch hdim o P S),
      ContDiffOn ℝ ∞
        (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
            EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
          spinKernelInFrame P₁ P₂ (A p.1) p.2.1 (P₂.norm.chartFromV p.2.2))
        (Set.Ioi (0 : ℝ) ×ˢ P₁.norm.frameCoord ×ˢ P₂.norm.frameCoord))
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    (Qx Py : SpinFramePatch hdim o P S) {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) T)
    {y : M} (hy : y ∈ Py.norm.frameSet) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
        spinKernelInFrame Qx Py (spinSpatialKernelComp (A p.1) (H s)) p.2 y)
      (Set.Ioi (0 : ℝ) ×ˢ Qx.norm.frameCoord) := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  obtain ⟨BH, hBH_nn, hBH_le⟩ := hH.exists_bound_hsNorm C
  have hO_open : IsOpen (Set.Ioi (0 : ℝ) ×ˢ Qx.norm.frameCoord) :=
    isOpen_Ioi.prod Qx.norm.isOpen_frameCoord
  have hA_int : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Qx.norm.frameCoord,
      Integrable (fun z ↦ (A p.1 (Qx.norm.chartFromV p.2) z).comp (H s z y))
        (riemannianVolume 𝓘(ℝ, E) M) := fun p hp ↦
    (continuous_spin_comp_regular_of_continuousOn C hH (A := A p.1) (fun a b ↦
      (hA_cd (C.patch a) (C.patch b)).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) fun _ hq ↦ ⟨hp.1, hq.1, hq.2⟩)
      hs _ y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rintro ⟨τ₀, u₀⟩ ⟨hτ₀, hu₀⟩
  change 0 < τ₀ at hτ₀
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp Qx.norm.isOpen_frameCoord u₀ hu₀
  let Oloc : Set (ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1)))) :=
    Set.Ioo (τ₀ / 2) (2 * τ₀) ×ˢ Metric.ball u₀ (ρ / 2)
  have hOloc_open : IsOpen Oloc := isOpen_Ioo.prod Metric.isOpen_ball
  have hp₀_Oloc : (τ₀, u₀) ∈ Oloc :=
    ⟨⟨by linarith, by linarith⟩, Metric.mem_ball_self (by linarith)⟩
  have hOloc_sub : Oloc ⊆ Set.Ioi (0 : ℝ) ×ˢ Qx.norm.frameCoord := fun p hp ↦
    ⟨Set.mem_Ioi.mpr (by linarith [hp.1.1]), hρ_sub (Metric.ball_subset_ball (by linarith) hp.2)⟩
  let Kloc : Set (ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1)))) :=
    Set.Icc (τ₀ / 2) (2 * τ₀) ×ˢ Metric.closedBall u₀ (ρ / 2)
  have hKloc_comp : IsCompact Kloc := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKloc_sub : Kloc ⊆ Set.Ioi (0 : ℝ) ×ˢ Qx.norm.frameCoord := fun p hp ↦
    ⟨Set.mem_Ioi.mpr (by linarith [hp.1.1]),
      hρ_sub (Metric.closedBall_subset_ball (by linarith) hp.2)⟩
  have hOloc_sub_Kloc : Oloc ⊆ Kloc :=
    Set.prod_mono Set.Ioo_subset_Icc_self Metric.ball_subset_closedBall
  have hterm_cd : ∀ r : Fin C.numPatches,
      ContDiffOn ℝ ∞
        (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
          ∫ z, Set.indicator (C.patch r).norm.frameSet (fun z ↦
            C.pou r z • (spinKernelInFrame Qx (C.patch r) (A p.1) p.2 z).comp
              (spinKernelInFrame (C.patch r) Py (H s) ((C.patch r).norm.chartToV z) y)) z
            ∂riemannianVolume 𝓘(ℝ, E) M) Oloc := fun r ↦ by
    let Pr := C.patch r
    let Fr : (ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1)))) → M → SpinEndCoord Fpos Fneg :=
      fun p z ↦
        Set.indicator Pr.norm.frameSet (fun z ↦
          C.pou r z • (spinKernelInFrame Qx Pr (A p.1) p.2 z).comp
            (spinKernelInFrame Pr Py (H s) (Pr.norm.chartToV z) y)) z
    have hpar_cd := hA_cd Qx Pr
    let Kv : Set (EuclideanSpace ℝ (Fin (4 * (k + 1)))) :=
      Pr.norm.chartToV '' tsupport (C.pou r)
    have hKv_comp : IsCompact Kv :=
      (C.normCover.isCompact_tsupport r).image_of_continuousOn
        (Pr.norm.contMDiffOn_chartToV.continuousOn.mono
          ((C.normCover.tsupport_subset_baseSet r).trans Pr.norm.baseSet_subset_frameSet))
    have hKv_sub : Kv ⊆ Pr.norm.frameCoord := by
      rintro _ ⟨z, hz, rfl⟩
      exact Pr.norm.chartToV_mem_frameCoord
        (Pr.norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hz))
    have hbig_cd : ContDiffOn ℝ ∞
        (fun q : (ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1)))) ×
            EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
          spinKernelInFrame Qx Pr (A q.1.1) q.1.2 (Pr.norm.chartFromV q.2))
        ((Set.Ioi (0 : ℝ) ×ˢ Qx.norm.frameCoord) ×ˢ Pr.norm.frameCoord) :=
      hpar_cd.comp ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
        fun _ hq ↦ ⟨hq.1.1, hq.1.2, hq.2⟩
    have hbd_i : ∀ i : ℕ, ∃ M_i : ℝ, 0 ≤ M_i ∧
        ∀ q ∈ Kloc ×ˢ Kv,
          ‖iteratedFDeriv ℝ i
            (fun q' : (ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1)))) ×
                EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
              spinKernelInFrame Qx Pr (A q'.1.1) q'.1.2 (Pr.norm.chartFromV q'.2)) q‖ ≤
            M_i :=
      fun i ↦ exists_bound_iteratedFDeriv_on_compact
        (hO_open.prod Pr.norm.isOpen_frameCoord) (hKloc_comp.prod hKv_comp)
        (Set.prod_mono hKloc_sub hKv_sub) hbig_cd (by simp)
    choose M_i hMi_nn hMi_le using hbd_i
    have hFr_diff : ∀ z : M, ContDiffOn ℝ ∞ (Fr · z) Oloc := fun z ↦ by
      by_cases hz : z ∈ tsupport (C.pou r)
      · have hz_fr : z ∈ Pr.norm.frameSet :=
          Pr.norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hz)
        have hEq_z : (Fr · z) = fun p ↦
            (C.pou r z • spinKernelInFrame Qx Pr (A p.1) p.2
              (Pr.norm.chartFromV (Pr.norm.chartToV z))).comp
              (spinKernelInFrame Pr Py (H s) (Pr.norm.chartToV z) y) := funext fun p ↦ by
          simp only [Fr, Set.indicator_of_mem hz_fr, Pr.norm.chartFromV_chartToV hz_fr,
            ContinuousLinearMap.smul_comp]
        rw [hEq_z]
        have hleft : ContDiffOn ℝ ∞
            (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
              C.pou r z • spinKernelInFrame Qx Pr (A p.1) p.2
                (Pr.norm.chartFromV (Pr.norm.chartToV z))) Oloc :=
          (hpar_cd.comp
            (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const))
            fun p hp ↦ ⟨(hOloc_sub hp).1, (hOloc_sub hp).2,
              Pr.norm.chartToV_mem_frameCoord hz_fr⟩).const_smul (C.pou r z)
        exact hleft.clm_comp contDiffOn_const
      · have hp0 : C.pou r z = 0 := image_eq_zero_of_notMem_tsupport hz
        have hEq_z : (Fr · z) = 0 := funext fun p ↦ by
          by_cases hzf : z ∈ Pr.norm.frameSet
          · simp [Fr, Set.indicator_of_mem hzf, hp0]
          · simp [Fr, Set.indicator_of_notMem hzf]
        rw [hEq_z]
        exact contDiffOn_const
    have hFr_meas0 : ∀ p ∈ Oloc,
        AEStronglyMeasurable (Fr p) (riemannianVolume 𝓘(ℝ, E) M) := fun p hp ↦ by
      have hp_O := hOloc_sub hp
      have hEq_p : Fr p = fun z ↦ C.pou r z •
          spinFrameKernelCoord Qx Py (Qx.norm.chartFromV_mem_frameSet hp_O.2) hy
            ((A p.1 (Qx.norm.chartFromV p.2) z).comp (H s z y)) := funext fun z ↦ by
        by_cases hz : z ∈ Pr.norm.frameSet
        · simp only [Fr, Set.indicator_of_mem hz,
            spinKernelInFrame_of_mem Qx Pr (A p.1) hp_O.2 hz,
            spinKernelInFrame_of_mem Pr Py (H s) (Pr.norm.chartToV_mem_frameCoord hz) hy]
          have hcongr : ∀ {z' : M} (hz' : z' ∈ Pr.norm.frameSet), z' = z →
              spinFrameKernelCoord Pr Py hz' hy (H s z' y) =
              spinFrameKernelCoord Pr Py hz hy (H s z y) := by
            rintro _ _ rfl; rfl
          rw [hcongr _ (Pr.norm.chartFromV_chartToV hz),
            spinFrameKernelCoord_comp Qx Pr Py (Qx.norm.chartFromV_mem_frameSet hp_O.2) hz hy]
        · have hp0 : C.pou r z = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
            hz (Pr.norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hmem))
          simp only [Fr, Set.indicator_of_notMem hz, hp0, zero_smul]
      rw [hEq_p]
      let L := spinCoordCLM Qx Py (Qx.norm.chartFromV_mem_frameSet hp_O.2) hy
      change AEStronglyMeasurable (fun z ↦ C.pou r z • L _) (riemannianVolume 𝓘(ℝ, E) M)
      exact (C.pou r).2.continuous.aestronglyMeasurable.smul
        (L.integrable_comp (hA_int p hp_O)).aestronglyMeasurable
    have hFr_meas : ∀ p ∈ Oloc, ∀ i : ℕ, (i : WithTop ℕ∞) ≤ (⊤ : ℕ∞) →
        AEStronglyMeasurable (fun z ↦ iteratedFDeriv ℝ i (Fr · z) p)
          (riemannianVolume 𝓘(ℝ, E) M) := fun p hp i _ ↦
      aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable hOloc_open hFr_meas0
        (ae_of_all _ fun z ↦ (hFr_diff z).of_le (by simp)) i le_rfl p hp
    have hFr_bd : ∀ᵐ z ∂riemannianVolume 𝓘(ℝ, E) M,
        ∀ p ∈ Oloc, ∀ i : ℕ, (i : WithTop ℕ∞) ≤ (⊤ : ℕ∞) →
          ‖iteratedFDeriv ℝ i (Fr · z) p‖ ≤ M_i i * (BH * s ^ 2) :=
      ae_of_all _ fun z p hp i _ ↦ by
        by_cases hz : z ∈ tsupport (C.pou r)
        · have hz_fr : z ∈ Pr.norm.frameSet :=
            Pr.norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hz)
          let v := Pr.norm.chartToV z
          have hv_Kv : v ∈ Kv := ⟨z, hz, rfl⟩
          let Bz : SpinEndCoord Fpos Fneg := spinKernelInFrame Pr Py (H s) v y
          let Lz : SpinEndCoord Fpos Fneg →L[ℝ] SpinEndCoord Fpos Fneg :=
            (ContinuousLinearMap.compL ℝ (SpinCoordSpace Fpos Fneg)
              (SpinCoordSpace Fpos Fneg) (SpinCoordSpace Fpos Fneg)).flip Bz |>.comp
              (C.pou r z • ContinuousLinearMap.id ℝ _)
          have hLz_norm : ‖Lz‖ ≤ BH * s ^ 2 := by
            refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T ↦ ?_
            change ‖(C.pou r z • T).comp Bz‖ ≤ BH * s ^ 2 * ‖T‖
            have hp_le : |C.pou r z| ≤ 1 := by
              rw [abs_of_nonneg (C.pou.nonneg r z)]
              exact (Finset.single_le_sum (f := fun j ↦ C.pou j z)
                (fun j _ ↦ C.pou.nonneg j z) (Finset.mem_univ r)).trans_eq
                (C.normCover.sum_pou_eq_one z)
            have hBz_le : ‖Bz‖ ≤ BH * s ^ 2 := by
              dsimp only [Bz]
              rw [spinKernelInFrame_of_mem Pr Py _ (Pr.norm.chartToV_mem_frameCoord hz_fr) hy]
              exact (norm_spinFrameKernelCoord_le_spinKernelHSNorm Pr Py _ hy _).trans
                (hBH_le s hs _ y)
            calc ‖(C.pou r z • T).comp Bz‖
                ≤ ‖C.pou r z • T‖ * ‖Bz‖ := ContinuousLinearMap.opNorm_comp_le _ _
              _ = |C.pou r z| * ‖T‖ * ‖Bz‖ := by rw [norm_smul, Real.norm_eq_abs]
              _ ≤ 1 * ‖T‖ * (BH * s ^ 2) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hp_le (norm_nonneg T)) hBz_le
                    (norm_nonneg _) (by positivity)
              _ = BH * s ^ 2 * ‖T‖ := by ring
          let Az : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinEndCoord Fpos Fneg :=
            fun p' ↦ spinKernelInFrame Qx Pr (A p'.1) p'.2 (Pr.norm.chartFromV v)
          have hEq_z : (Fr · z) = Lz ∘ Az := funext fun p' ↦ by
            simp only [Fr, Set.indicator_of_mem hz_fr, Function.comp_apply, Lz, Az, Bz, v,
              Pr.norm.chartFromV_chartToV hz_fr, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply,
              ContinuousLinearMap.compL_apply, ContinuousLinearMap.smul_comp, smul_apply]
          have hAz_cd : ContDiffAt ℝ ∞ Az p := by
            have hcd : ContDiffOn ℝ ∞ Az Oloc :=
              hpar_cd.comp (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const))
                fun p' hp' ↦ ⟨(hOloc_sub hp').1, (hOloc_sub hp').2, hKv_sub hv_Kv⟩
            exact hcd.contDiffAt (hOloc_open.mem_nhds hp)
          rw [hEq_z]
          have h1 := Lz.norm_iteratedFDeriv_comp_left hAz_cd (by simp : (i : WithTop ℕ∞) ≤ ∞)
          have h2 : ‖iteratedFDeriv ℝ i Az p‖ ≤ M_i i :=
            (norm_iteratedFDeriv_curry_left_le (hO_open.prod Pr.norm.isOpen_frameCoord) hbig_cd
              ⟨hOloc_sub hp, hKv_sub hv_Kv⟩ i).trans
              (hMi_le i (p, v) ⟨hOloc_sub_Kloc hp, hv_Kv⟩)
          calc ‖iteratedFDeriv ℝ i (Lz ∘ Az) p‖
              ≤ ‖Lz‖ * ‖iteratedFDeriv ℝ i Az p‖ := h1
            _ ≤ (BH * s ^ 2) * M_i i :=
                mul_le_mul hLz_norm h2 (norm_nonneg _) (by positivity)
            _ = M_i i * (BH * s ^ 2) := mul_comm _ _
        · have hp0 : C.pou r z = 0 := image_eq_zero_of_notMem_tsupport hz
          have hEq_z : (Fr · z) = 0 := funext fun p' ↦ by
            by_cases hzf : z ∈ Pr.norm.frameSet
            · simp [Fr, Set.indicator_of_mem hzf, hp0]
            · simp [Fr, Set.indicator_of_notMem hzf]
          rw [hEq_z, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
          exact mul_nonneg (hMi_nn i) (by positivity)
    exact (contDiffOn_integral_and_iteratedFDeriv_eq (n := (⊤ : ℕ∞)) hOloc_open
      (ae_of_all _ hFr_diff) hFr_meas hFr_bd
      (fun i _ ↦ integrable_const _)).1
  have hsum_cd : ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
        ∑ r : Fin C.numPatches,
          ∫ z, Set.indicator (C.patch r).norm.frameSet (fun z ↦
            C.pou r z • (spinKernelInFrame Qx (C.patch r) (A p.1) p.2 z).comp
              (spinKernelInFrame (C.patch r) Py (H s) ((C.patch r).norm.chartToV z) y)) z
            ∂riemannianVolume 𝓘(ℝ, E) M) Oloc :=
    ContDiffOn.sum fun r _ ↦ hterm_cd r
  refine ((hsum_cd.contDiffAt (hOloc_open.mem_nhds hp₀_Oloc)).congr_of_eventuallyEq
    ?_).contDiffWithinAt
  filter_upwards [hOloc_open.mem_nhds hp₀_Oloc] with p hp
  exact spinKernelInFrame_spinSpatialKernelComp_eq_sum C Qx Py (hOloc_sub hp).2 hy
    (hA_int p (hOloc_sub hp))

/-- For fixed `s ∈ (0, T]` and `y ∈ Py.norm.frameSet`, the spatial composition
`(τ, u) ↦ spinKernelInFrame Qx Py (spinSpatialKernelComp (spinParametrix C N τ) (H s)) u y` is
`C^∞` jointly on `(0, ∞) × Qx.norm.frameCoord`. -/
theorem contDiffOn_spinKernelInFrame_spinSpatialKernelComp_spinParametrix
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) {T : ℝ} {m : ℕ}
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    (Qx Py : SpinFramePatch hdim o P S) {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) T)
    {y : M} (hy : y ∈ Py.norm.frameSet) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
        spinKernelInFrame Qx Py (spinSpatialKernelComp (spinParametrix C N p.1) (H s)) p.2 y)
      (Set.Ioi (0 : ℝ) ×ˢ Qx.norm.frameCoord) :=
  contDiffOn_spinKernelInFrame_spinSpatialKernelComp_of_joint C
    (fun P₁ P₂ ↦ contDiffOn_spinKernelInFrame_spinParametrix_joint C N P₁ P₂) hH Qx Py hs hy

/-- Joint continuity in `(τ, s, u, w)` of `spinSpatialKernelComp (A τ) (H s)` whenever `A` is
jointly continuous in `(τ, u, w)` on `(0, ∞) × P₁.norm.frameCoord × P₂.norm.frameCoord`. -/
theorem continuousOn_spinKernelInFrame_spinSpatialKernelComp_of_joint
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {T : ℝ} {m : ℕ}
    {A : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hA_cont : ∀ (P₁ P₂ : SpinFramePatch hdim o P S),
      ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
            EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
          spinKernelInFrame P₁ P₂ (A p.1) p.2.1 (P₂.norm.chartFromV p.2.2))
        (Set.Ioi (0 : ℝ) ×ˢ P₁.norm.frameCoord ×ˢ P₂.norm.frameCoord))
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    (Qx Py : SpinFramePatch hdim o P S) :
    ContinuousOn
      (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
          EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
        spinKernelInFrame Qx Py (spinSpatialKernelComp (A p.1) (H p.2.1)) p.2.2.1
          (Py.norm.chartFromV p.2.2.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioc (0 : ℝ) T ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord) := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  obtain ⟨BH, hBH_nn, hBH_le⟩ := hH.exists_bound_hsNorm C
  let D := Set.Ioi (0 : ℝ) ×ˢ Set.Ioc (0 : ℝ) T ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord
  intro p₀ hp₀
  rcases p₀ with ⟨τ₀, s₀, u₀, w₀⟩
  rcases hp₀ with ⟨hτ₀, hs₀, hu₀, hw₀⟩
  change 0 < τ₀ at hτ₀
  obtain ⟨ρu, hρu_pos, hρu_sub⟩ := Metric.isOpen_iff.mp Qx.norm.isOpen_frameCoord u₀ hu₀
  obtain ⟨ρw, hρw_pos, hρw_sub⟩ := Metric.isOpen_iff.mp Py.norm.isOpen_frameCoord w₀ hw₀
  let Kloc : Set (ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
      EuclideanSpace ℝ (Fin (4 * (k + 1)))) :=
    Set.Icc (τ₀ / 2) (2 * τ₀) ×ˢ Set.Icc (s₀ / 2) T ×ˢ
      Metric.closedBall u₀ (ρu / 2) ×ˢ Metric.closedBall w₀ (ρw / 2)
  have hKloc_sub : Kloc ⊆ D := fun p hp ↦
    ⟨Set.mem_Ioi.mpr (by linarith [hp.1.1]), ⟨by linarith [hp.2.1.1, hs₀.1], hp.2.1.2⟩,
      hρu_sub (Metric.closedBall_subset_ball (by linarith) hp.2.2.1),
      hρw_sub (Metric.closedBall_subset_ball (by linarith) hp.2.2.2)⟩
  have hKloc_nhds : Kloc ∈ 𝓝[D] (τ₀, s₀, u₀, w₀) := by
    let O : Set (ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1)))) :=
      Set.Ioo (τ₀ / 2) (2 * τ₀) ×ˢ Set.Ioi (s₀ / 2) ×ˢ
        Metric.ball u₀ (ρu / 2) ×ˢ Metric.ball w₀ (ρw / 2)
    have hO_open : IsOpen O :=
      isOpen_Ioo.prod (isOpen_Ioi.prod (Metric.isOpen_ball.prod Metric.isOpen_ball))
    have hp₀_O : (τ₀, s₀, u₀, w₀) ∈ O :=
      ⟨⟨by linarith, by linarith⟩, Set.mem_Ioi.mpr (by linarith [hs₀.1]),
        Metric.mem_ball_self (by linarith), Metric.mem_ball_self (by linarith)⟩
    refine Filter.mem_of_superset (inter_mem_nhdsWithin D (hO_open.mem_nhds hp₀_O)) ?_
    rintro p ⟨hpD, hpO⟩
    exact ⟨⟨hpO.1.1.le, hpO.1.2.le⟩, ⟨hpO.2.1.le, hpD.2.1.2⟩,
      Metric.ball_subset_closedBall hpO.2.2.1, Metric.ball_subset_closedBall hpO.2.2.2⟩
  have hA_int : ∀ p ∈ D,
      Integrable (fun z ↦ (A p.1 (Qx.norm.chartFromV p.2.2.1) z).comp
          (H p.2.1 z (Py.norm.chartFromV p.2.2.2)))
        (riemannianVolume 𝓘(ℝ, E) M) := fun p hp ↦
    (continuous_spin_comp_regular_of_continuousOn C hH (A := A p.1) (fun a b ↦
      (hA_cont (C.patch a) (C.patch b)).comp
        (continuousOn_const.prodMk continuousOn_id) fun _ hq ↦ ⟨hp.1, hq.1, hq.2⟩)
      hp.2.1 _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hterm_cont : ∀ r : Fin C.numPatches,
      ContinuousOn
        (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
            EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
          ∫ z, Set.indicator (C.patch r).norm.frameSet (fun z ↦
            C.pou r z • (spinKernelInFrame Qx (C.patch r) (A p.1) p.2.2.1 z).comp
              (spinKernelInFrame (C.patch r) Py (H p.2.1) ((C.patch r).norm.chartToV z)
                (Py.norm.chartFromV p.2.2.2))) z ∂riemannianVolume 𝓘(ℝ, E) M) Kloc := fun r ↦ by
    let Pr := C.patch r
    let Fr : (ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1)))) → M → SpinEndCoord Fpos Fneg := fun p z ↦
      Set.indicator Pr.norm.frameSet (fun z ↦
        C.pou r z • (spinKernelInFrame Qx Pr (A p.1) p.2.2.1 z).comp
          (spinKernelInFrame Pr Py (H p.2.1) (Pr.norm.chartToV z)
            (Py.norm.chartFromV p.2.2.2))) z
    let Kv : Set (EuclideanSpace ℝ (Fin (4 * (k + 1)))) :=
      Pr.norm.chartToV '' tsupport (C.pou r)
    have hKv_comp : IsCompact Kv :=
      (C.normCover.isCompact_tsupport r).image_of_continuousOn
        (Pr.norm.contMDiffOn_chartToV.continuousOn.mono
          ((C.normCover.tsupport_subset_baseSet r).trans Pr.norm.baseSet_subset_frameSet))
    have hKv_sub : Kv ⊆ Pr.norm.frameCoord := by
      rintro _ ⟨z, hz, rfl⟩
      exact Pr.norm.chartToV_mem_frameCoord
        (Pr.norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hz))
    let KA : Set (ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1)))) :=
      Set.Icc (τ₀ / 2) (2 * τ₀) ×ˢ Metric.closedBall u₀ (ρu / 2) ×ˢ Kv
    have hKA_comp : IsCompact KA :=
      isCompact_Icc.prod ((isCompact_closedBall _ _).prod hKv_comp)
    have hKA_sub : KA ⊆ Set.Ioi (0 : ℝ) ×ˢ Qx.norm.frameCoord ×ˢ Pr.norm.frameCoord :=
      fun q hq ↦
        ⟨Set.mem_Ioi.mpr (by linarith [hq.1.1]),
          hρu_sub (Metric.closedBall_subset_ball (by linarith) hq.2.1), hKv_sub hq.2.2⟩
    obtain ⟨MA, hMA⟩ := hKA_comp.exists_bound_of_continuousOn ((hA_cont Qx Pr).mono hKA_sub)
    let MA' : ℝ := max MA 0
    have hMA'_nn : 0 ≤ MA' := le_max_right _ _
    change ContinuousOn (fun p ↦ ∫ z, Fr p z ∂riemannianVolume 𝓘(ℝ, E) M) Kloc
    refine continuousOn_of_dominated (bound := fun _ ↦ MA' * (BH * T ^ 2)) ?_ ?_
      (integrable_const _) ?_
    · intro p hp
      have hpD := hKloc_sub hp
      have hEq_p : Fr p = fun z ↦ C.pou r z •
          spinFrameKernelCoord Qx Py (Qx.norm.chartFromV_mem_frameSet hpD.2.2.1)
            (Py.norm.chartFromV_mem_frameSet hpD.2.2.2)
            ((A p.1 (Qx.norm.chartFromV p.2.2.1) z).comp
              (H p.2.1 z (Py.norm.chartFromV p.2.2.2))) := funext fun z ↦ by
        by_cases hz : z ∈ Pr.norm.frameSet
        · simp only [Fr, Set.indicator_of_mem hz,
            spinKernelInFrame_of_mem Qx Pr (A p.1) hpD.2.2.1 hz,
            spinKernelInFrame_of_mem Pr Py (H p.2.1) (Pr.norm.chartToV_mem_frameCoord hz)
              (Py.norm.chartFromV_mem_frameSet hpD.2.2.2)]
          have hcongr : ∀ {z' : M} (hz' : z' ∈ Pr.norm.frameSet), z' = z →
              spinFrameKernelCoord Pr Py hz' (Py.norm.chartFromV_mem_frameSet hpD.2.2.2)
                (H p.2.1 z' (Py.norm.chartFromV p.2.2.2)) =
              spinFrameKernelCoord Pr Py hz (Py.norm.chartFromV_mem_frameSet hpD.2.2.2)
                (H p.2.1 z (Py.norm.chartFromV p.2.2.2)) := by
            rintro _ _ rfl; rfl
          rw [hcongr _ (Pr.norm.chartFromV_chartToV hz),
            spinFrameKernelCoord_comp Qx Pr Py (Qx.norm.chartFromV_mem_frameSet hpD.2.2.1) hz
              (Py.norm.chartFromV_mem_frameSet hpD.2.2.2)]
        · have hp0 : C.pou r z = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
            hz (Pr.norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hmem))
          simp only [Fr, Set.indicator_of_notMem hz, hp0, zero_smul]
      rw [hEq_p]
      let L := spinCoordCLM Qx Py (Qx.norm.chartFromV_mem_frameSet hpD.2.2.1)
        (Py.norm.chartFromV_mem_frameSet hpD.2.2.2)
      change AEStronglyMeasurable (fun z ↦ C.pou r z • L _) (riemannianVolume 𝓘(ℝ, E) M)
      exact (C.pou r).2.continuous.aestronglyMeasurable.smul
        (L.integrable_comp (hA_int p hpD)).aestronglyMeasurable
    · intro p hp
      refine ae_of_all _ fun z ↦ ?_
      by_cases hz : z ∈ tsupport (C.pou r)
      · have hz_fr : z ∈ Pr.norm.frameSet :=
          Pr.norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hz)
        have hpD := hKloc_sub hp
        have hp_le : |C.pou r z| ≤ 1 := by
          rw [abs_of_nonneg (C.pou.nonneg r z)]
          exact (Finset.single_le_sum (f := fun j ↦ C.pou j z)
            (fun j _ ↦ C.pou.nonneg j z) (Finset.mem_univ r)).trans_eq
                (C.normCover.sum_pou_eq_one z)
        have h1 : ‖spinKernelInFrame Qx Pr (A p.1) p.2.2.1 z‖ ≤ MA' := by
          rw [← Pr.norm.chartFromV_chartToV hz_fr]
          exact (hMA (p.1, p.2.2.1, Pr.norm.chartToV z)
            ⟨hp.1, hp.2.2.1, ⟨z, hz, rfl⟩⟩).trans (le_max_left _ _)
        have h2 : ‖spinKernelInFrame Pr Py (H p.2.1) (Pr.norm.chartToV z)
            (Py.norm.chartFromV p.2.2.2)‖ ≤ BH * T ^ 2 := by
          rw [spinKernelInFrame_of_mem Pr Py _ (Pr.norm.chartToV_mem_frameCoord hz_fr)
            (Py.norm.chartFromV_mem_frameSet hpD.2.2.2)]
          have hs_sq : p.2.1 ^ 2 ≤ T ^ 2 :=
            sq_le_sq' (by linarith [hpD.2.1.1, hpD.2.1.2]) hpD.2.1.2
          exact (norm_spinFrameKernelCoord_le_spinKernelHSNorm Pr Py _ _ _).trans
            ((hBH_le p.2.1 hpD.2.1 _ _).trans
              (mul_le_mul_of_nonneg_left hs_sq hBH_nn))
        simp only [Fr, Set.indicator_of_mem hz_fr, norm_smul, Real.norm_eq_abs]
        calc |C.pou r z| * ‖(spinKernelInFrame Qx Pr (A p.1) p.2.2.1 z).comp
              (spinKernelInFrame Pr Py (H p.2.1) (Pr.norm.chartToV z)
                (Py.norm.chartFromV p.2.2.2))‖
            ≤ 1 * (‖spinKernelInFrame Qx Pr (A p.1) p.2.2.1 z‖ *
                ‖spinKernelInFrame Pr Py (H p.2.1) (Pr.norm.chartToV z)
                  (Py.norm.chartFromV p.2.2.2)‖) :=
              mul_le_mul hp_le (ContinuousLinearMap.opNorm_comp_le _ _)
                (norm_nonneg _) zero_le_one
          _ ≤ 1 * (MA' * (BH * T ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul h1 h2 (norm_nonneg _) hMA'_nn) zero_le_one
          _ = MA' * (BH * T ^ 2) := one_mul _
      · have hp0 : C.pou r z = 0 := image_eq_zero_of_notMem_tsupport hz
        have h0 : Fr p z = 0 := by
          by_cases hzf : z ∈ Pr.norm.frameSet
          · simp [Fr, Set.indicator_of_mem hzf, hp0]
          · simp [Fr, Set.indicator_of_notMem hzf]
        rw [h0, norm_zero]
        positivity
    · refine ae_of_all _ fun z ↦ ?_
      by_cases hz : z ∈ tsupport (C.pou r)
      · have hz_fr : z ∈ Pr.norm.frameSet :=
          Pr.norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hz)
        have hEq_z : (Fr · z) = fun p ↦
            C.pou r z • (spinKernelInFrame Qx Pr (A p.1) p.2.2.1
              (Pr.norm.chartFromV (Pr.norm.chartToV z))).comp
              (spinKernelInFrame Pr Py (H p.2.1) (Pr.norm.chartToV z)
                (Py.norm.chartFromV p.2.2.2)) :=
          funext fun p ↦ by
            simp only [Fr, Set.indicator_of_mem hz_fr, Pr.norm.chartFromV_chartToV hz_fr]
        rw [hEq_z]
        have hleft : ContinuousOn
            (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
                EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
              spinKernelInFrame Qx Pr (A p.1) p.2.2.1
                (Pr.norm.chartFromV (Pr.norm.chartToV z))) Kloc :=
          (hA_cont Qx Pr).comp
            (continuous_fst.prodMk
              ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
                continuous_const)).continuousOn
            fun p hp ↦ ⟨(hKloc_sub hp).1, (hKloc_sub hp).2.2.1,
              Pr.norm.chartToV_mem_frameCoord hz_fr⟩
        have hright : ContinuousOn
            (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
                EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
              spinKernelInFrame Pr Py (H p.2.1) (Pr.norm.chartToV z)
                (Py.norm.chartFromV p.2.2.2)) Kloc :=
          (hH.continuousOn_joint Pr Py).comp
            ((continuous_fst.comp continuous_snd).prodMk
              (continuous_const.prodMk
                (continuous_snd.comp (continuous_snd.comp continuous_snd)))).continuousOn
            fun p hp ↦ ⟨(hKloc_sub hp).2.1, Pr.norm.chartToV_mem_frameCoord hz_fr,
              (hKloc_sub hp).2.2.2⟩
        exact (((ContinuousLinearMap.compL ℝ (SpinCoordSpace Fpos Fneg)
            (SpinCoordSpace Fpos Fneg) (SpinCoordSpace Fpos Fneg)).continuous₂).comp_continuousOn
            (hleft.prodMk hright)).const_smul (C.pou r z)
      · have hp0 : C.pou r z = 0 := image_eq_zero_of_notMem_tsupport hz
        have hEq_z : (Fr · z) = 0 := funext fun p ↦ by
          by_cases hzf : z ∈ Pr.norm.frameSet
          · simp [Fr, Set.indicator_of_mem hzf, hp0]
          · simp [Fr, Set.indicator_of_notMem hzf]
        rw [hEq_z]
        exact continuousOn_const
  have hsum_cont : ContinuousOn
      (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
          EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
        ∑ r : Fin C.numPatches,
          ∫ z, Set.indicator (C.patch r).norm.frameSet (fun z ↦
            C.pou r z • (spinKernelInFrame Qx (C.patch r) (A p.1) p.2.2.1 z).comp
              (spinKernelInFrame (C.patch r) Py (H p.2.1) ((C.patch r).norm.chartToV z)
                (Py.norm.chartFromV p.2.2.2))) z ∂riemannianVolume 𝓘(ℝ, E) M) Kloc :=
    continuousOn_finsetSum Finset.univ fun r _ ↦ hterm_cont r
  have hp₀_Kloc : (τ₀, s₀, u₀, w₀) ∈ Kloc :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hs₀.1], hs₀.2⟩,
      Metric.mem_closedBall_self (by linarith), Metric.mem_closedBall_self (by linarith)⟩
  have hca : ContinuousWithinAt
      (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
          EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
        ∑ r : Fin C.numPatches,
          ∫ z, Set.indicator (C.patch r).norm.frameSet (fun z ↦
            C.pou r z • (spinKernelInFrame Qx (C.patch r) (A p.1) p.2.2.1 z).comp
              (spinKernelInFrame (C.patch r) Py (H p.2.1) ((C.patch r).norm.chartToV z)
                (Py.norm.chartFromV p.2.2.2))) z ∂riemannianVolume 𝓘(ℝ, E) M)
      D (τ₀, s₀, u₀, w₀) :=
    (hsum_cont _ hp₀_Kloc).mono_of_mem_nhdsWithin hKloc_nhds
  refine hca.congr_of_eventuallyEq (Filter.eventually_of_mem self_mem_nhdsWithin fun p hp ↦ ?_) ?_
  · exact spinKernelInFrame_spinSpatialKernelComp_eq_sum C Qx Py hp.2.2.1
      (Py.norm.chartFromV_mem_frameSet hp.2.2.2) (hA_int p hp)
  · exact spinKernelInFrame_spinSpatialKernelComp_eq_sum C Qx Py hu₀
      (Py.norm.chartFromV_mem_frameSet hw₀) (hA_int (τ₀, s₀, u₀, w₀) ⟨hτ₀, hs₀, hu₀, hw₀⟩)

/-- Joint continuity in `(τ, s, u, w)` of `spinSpatialKernelComp (spinParametrix C N τ) (H s)`. -/
theorem continuousOn_spinKernelInFrame_spinSpatialKernelComp_spinParametrix_joint
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) {T : ℝ} {m : ℕ}
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    (Qx Py : SpinFramePatch hdim o P S) :
    ContinuousOn
      (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
          EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
        spinKernelInFrame Qx Py (spinSpatialKernelComp (spinParametrix C N p.1) (H p.2.1))
          p.2.2.1 (Py.norm.chartFromV p.2.2.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioc (0 : ℝ) T ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord) :=
  continuousOn_spinKernelInFrame_spinSpatialKernelComp_of_joint C
    (fun P₁ P₂ ↦ (contDiffOn_spinKernelInFrame_spinParametrix_joint C N P₁ P₂).continuousOn)
    hH Qx Py


end SpatialSpinParametrixBounds

end IndexTheory

end
