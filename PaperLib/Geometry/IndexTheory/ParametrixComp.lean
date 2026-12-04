/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.KernelFamily

/-!
# Regularity and Uniform Derivative Bounds for Spatial Parametrix Composition

Establishes smoothness, joint continuity, and uniform-in-`τ ∈ (0, T]` `C^m` `O(s²)` derivative
bounds for the spatial composition `spatialKernelComp (parametrix C N τ) (H s)` of the order-`N`
parametrix with any `(T, m)`-regular kernel family `H`.

Main results:
- `TauCeti.contDiffOn_kernelInFrame_spatialKernelComp_parametrix`: for fixed `s ∈ (0, T]` and `y`,
  `(τ, u) ↦ kernelInFrame Qx Py (spatialKernelComp (parametrix C N τ) (H s)) u y` is `C^∞` on
  `(0, ∞) × Qx.frameCoord`.
- `TauCeti.continuousOn_kernelInFrame_spatialKernelComp_parametrix_joint`: joint continuity in
  `(τ, s, u, w)` on `(0, ∞) × (0, T] × Qx.frameCoord × Py.frameCoord`.
- `TauCeti.exists_bound_iteratedFDeriv_spatialKernelComp_parametrix`: uniform-in-`τ ∈ (0, T]`
  `C^m` `O(s²)` bounds via `LocalLogInv` near-diagonal change of variables and off-diagonal decay.
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators Nat

namespace TauCeti

open PaperLib (IsRegularKernelFamily NormalFramePatch
  aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable
  continuous_comp_regular_of_kernelInFrame_continuousOn
  frameKernelCoord_integral
  frameKernelCoord_weighted_spatialKernelComp_eq_sum
  integrable_parametrixTerm_comp_regular
  kernelInFrame_spatialKernelComp_eq_sum
  norm_frameKernelCoord_le_formKernelHSNorm
  norm_iteratedFDeriv_clm_comp_le
  spatialKernelComp spatialKernelComp_def spatialKernelComp_sum_left)

section SpatialParametrixBounds

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

/-- General joint `C^∞` regularity in `(τ, u)` for `spatialKernelComp (A τ) (H s)` whenever
`A` is jointly `C^∞` in `(τ, u, w)` on `(0, ∞) × Qx.frameCoord × Pr.frameCoord`. -/
theorem contDiffOn_kernelInFrame_spatialKernelComp_of_joint
    (C : NormalFrameCover hdim o) {T : ℝ} {m : ℕ}
    {A : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hA_cd : ∀ (P₁ P₂ : NormalFramePatch hdim o),
      ContDiffOn ℝ ∞
        (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
          kernelInFrame P₁ P₂ (A p.1) p.2.1 (P₂.chartFromV p.2.2))
        (Set.Ioi (0 : ℝ) ×ˢ P₁.frameCoord ×ˢ P₂.frameCoord))
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    (Qx Py : NormalFramePatch hdim o) {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) T)
    {y : M} (hy : y ∈ Py.frameSet) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ↦
        kernelInFrame Qx Py (spatialKernelComp (A p.1) (H s)) p.2 y)
      (Set.Ioi (0 : ℝ) ×ˢ Qx.frameCoord) := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  obtain ⟨BH, hBH_nn, hBH_le⟩ := hH.exists_bound_hsNorm C
  have hO_open : IsOpen (Set.Ioi (0 : ℝ) ×ˢ Qx.frameCoord) := isOpen_Ioi.prod Qx.isOpen_frameCoord
  have hA_int : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Qx.frameCoord,
      Integrable (fun z ↦ (A p.1 (Qx.chartFromV p.2) z).comp (H s z y))
        (riemannianVolume 𝓘(ℝ, E) M) := fun p hp ↦
    (continuous_comp_regular_of_kernelInFrame_continuousOn C hH (A := A p.1) (fun a b ↦
      (hA_cd (C.patch a) (C.patch b)).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) fun _ hq ↦ ⟨hp.1, hq.1, hq.2⟩)
      hs _ y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rintro ⟨τ₀, u₀⟩ ⟨hτ₀, hu₀⟩
  change 0 < τ₀ at hτ₀
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp Qx.isOpen_frameCoord u₀ hu₀
  let Oloc : Set (ℝ × EuclideanSpace ℝ (Fin (4 * k))) :=
    Set.Ioo (τ₀ / 2) (2 * τ₀) ×ˢ Metric.ball u₀ (ρ / 2)
  have hOloc_open : IsOpen Oloc := isOpen_Ioo.prod Metric.isOpen_ball
  have hp₀_Oloc : (τ₀, u₀) ∈ Oloc :=
    ⟨⟨by linarith, by linarith⟩, Metric.mem_ball_self (by linarith)⟩
  have hOloc_sub : Oloc ⊆ Set.Ioi (0 : ℝ) ×ˢ Qx.frameCoord := fun p hp ↦
    ⟨Set.mem_Ioi.mpr (by linarith [hp.1.1]), hρ_sub (Metric.ball_subset_ball (by linarith) hp.2)⟩
  let Kloc : Set (ℝ × EuclideanSpace ℝ (Fin (4 * k))) :=
    Set.Icc (τ₀ / 2) (2 * τ₀) ×ˢ Metric.closedBall u₀ (ρ / 2)
  have hKloc_comp : IsCompact Kloc := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKloc_sub : Kloc ⊆ Set.Ioi (0 : ℝ) ×ˢ Qx.frameCoord := fun p hp ↦
    ⟨Set.mem_Ioi.mpr (by linarith [hp.1.1]),
      hρ_sub (Metric.closedBall_subset_ball (by linarith) hp.2)⟩
  have hOloc_sub_Kloc : Oloc ⊆ Kloc :=
    Set.prod_mono Set.Ioo_subset_Icc_self Metric.ball_subset_closedBall
  have hterm_cd : ∀ r : Fin C.numPatches,
      ContDiffOn ℝ ∞
        (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ↦
          ∫ z, Set.indicator (C.patch r).frameSet (fun z ↦
            C.pou r z • (kernelInFrame Qx (C.patch r) (A p.1) p.2 z).comp
              (kernelInFrame (C.patch r) Py (H s) ((C.patch r).chartToV z) y)) z
            ∂riemannianVolume 𝓘(ℝ, E) M) Oloc := fun r ↦ by
    let Pr := C.patch r
    let Fr : (ℝ × EuclideanSpace ℝ (Fin (4 * k))) → M →
        (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) := fun p z ↦
      Set.indicator Pr.frameSet (fun z ↦
        C.pou r z • (kernelInFrame Qx Pr (A p.1) p.2 z).comp
          (kernelInFrame Pr Py (H s) (Pr.chartToV z) y)) z
    have hpar_cd := hA_cd Qx Pr
    let Kv : Set (EuclideanSpace ℝ (Fin (4 * k))) := Pr.chartToV '' tsupport (C.pou r)
    have hKv_comp : IsCompact Kv :=
      (C.isCompact_tsupport r).image_of_continuousOn
        (Pr.contMDiffOn_chartToV.continuousOn.mono
          ((C.tsupport_subset_baseSet r).trans Pr.baseSet_subset_frameSet))
    have hKv_sub : Kv ⊆ Pr.frameCoord := by
      rintro _ ⟨z, hz, rfl⟩
      exact Pr.chartToV_mem_frameCoord
        (Pr.baseSet_subset_frameSet (C.tsupport_subset_baseSet r hz))
    have hbig_cd : ContDiffOn ℝ ∞
        (fun q : (ℝ × EuclideanSpace ℝ (Fin (4 * k))) × EuclideanSpace ℝ (Fin (4 * k)) ↦
          kernelInFrame Qx Pr (A q.1.1) q.1.2 (Pr.chartFromV q.2))
        ((Set.Ioi (0 : ℝ) ×ˢ Qx.frameCoord) ×ˢ Pr.frameCoord) :=
      hpar_cd.comp ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
        fun _ hq ↦ ⟨hq.1.1, hq.1.2, hq.2⟩
    have hbd_i : ∀ i : ℕ, ∃ M_i : ℝ, 0 ≤ M_i ∧
        ∀ q ∈ Kloc ×ˢ Kv,
          ‖iteratedFDeriv ℝ i
            (fun q' : (ℝ × EuclideanSpace ℝ (Fin (4 * k))) × EuclideanSpace ℝ (Fin (4 * k)) ↦
              kernelInFrame Qx Pr (A q'.1.1) q'.1.2 (Pr.chartFromV q'.2)) q‖ ≤ M_i :=
      fun i ↦ exists_bound_iteratedFDeriv_on_compact
        (hO_open.prod Pr.isOpen_frameCoord) (hKloc_comp.prod hKv_comp)
        (Set.prod_mono hKloc_sub hKv_sub) hbig_cd (by simp)
    choose M_i hMi_nn hMi_le using hbd_i
    have hFr_diff : ∀ z : M, ContDiffOn ℝ ∞ (Fr · z) Oloc := fun z ↦ by
      by_cases hz : z ∈ tsupport (C.pou r)
      · have hz_fr : z ∈ Pr.frameSet := Pr.baseSet_subset_frameSet (C.tsupport_subset_baseSet r hz)
        have hEq_z : (Fr · z) = fun p ↦
            (C.pou r z • kernelInFrame Qx Pr (A p.1) p.2
              (Pr.chartFromV (Pr.chartToV z))).comp
              (kernelInFrame Pr Py (H s) (Pr.chartToV z) y) := funext fun p ↦ by
          simp only [Fr, Set.indicator_of_mem hz_fr, Pr.chartFromV_chartToV hz_fr,
            ContinuousLinearMap.smul_comp]
        rw [hEq_z]
        have hleft : ContDiffOn ℝ ∞
            (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ↦
              C.pou r z • kernelInFrame Qx Pr (A p.1) p.2
                (Pr.chartFromV (Pr.chartToV z))) Oloc :=
          (hpar_cd.comp
            (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const))
            fun p hp ↦ ⟨(hOloc_sub hp).1, (hOloc_sub hp).2,
              Pr.chartToV_mem_frameCoord hz_fr⟩).const_smul (C.pou r z)
        exact hleft.clm_comp contDiffOn_const
      · have hp0 : C.pou r z = 0 := image_eq_zero_of_notMem_tsupport hz
        have hEq_z : (Fr · z) = 0 := funext fun p ↦ by
          by_cases hzf : z ∈ Pr.frameSet
          · simp [Fr, Set.indicator_of_mem hzf, hp0]
          · simp [Fr, Set.indicator_of_notMem hzf]
        rw [hEq_z]
        exact contDiffOn_const
    have hFr_meas0 : ∀ p ∈ Oloc,
        AEStronglyMeasurable (Fr p) (riemannianVolume 𝓘(ℝ, E) M) := fun p hp ↦ by
      have hp_O := hOloc_sub hp
      have hEq_p : Fr p = fun z ↦ C.pou r z •
          frameKernelCoord Qx Py (Qx.chartFromV_mem_frameSet hp_O.2) hy
            ((A p.1 (Qx.chartFromV p.2) z).comp (H s z y)) := funext fun z ↦ by
        by_cases hz : z ∈ Pr.frameSet
        · simp only [Fr, Set.indicator_of_mem hz,
            frameKernelCoord_comp Qx Pr Py (Qx.chartFromV_mem_frameSet hp_O.2) hz hy,
            kernelInFrame_of_mem Qx Pr (A p.1) hp_O.2 hz,
            kernelInFrame_of_mem Pr Py (H s) (Pr.chartToV_mem_frameCoord hz) hy]
          have hcongr : ∀ {z' : M} (hz' : z' ∈ Pr.frameSet), z' = z →
              frameKernelCoord Pr Py hz' hy (H s z' y) =
              frameKernelCoord Pr Py hz hy (H s z y) := by
            rintro _ _ rfl; rfl
          rw [hcongr _ (Pr.chartFromV_chartToV hz)]
        · have hp0 : C.pou r z = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
            hz (Pr.baseSet_subset_frameSet (C.tsupport_subset_baseSet r hmem))
          simp only [Fr, Set.indicator_of_notMem hz, hp0, zero_smul]
      rw [hEq_p]
      let L : FormKernelFiber 𝓘(ℝ, E) (2 * k) (Qx.chartFromV p.2) y →L[ℝ]
          (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
        LinearMap.toContinuousLinearMap
          { toFun := frameKernelCoord Qx Py (Qx.chartFromV_mem_frameSet hp_O.2) hy
            map_add' := fun X Y ↦ by ext v S; simp [frameKernelCoord_def]
            map_smul' := fun c X ↦ by ext v S; simp [frameKernelCoord_def] }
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
        · have hz_fr : z ∈ Pr.frameSet :=
            Pr.baseSet_subset_frameSet (C.tsupport_subset_baseSet r hz)
          let v := Pr.chartToV z
          have hv_Kv : v ∈ Kv := ⟨z, hz, rfl⟩
          let Bz : ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k) :=
            kernelInFrame Pr Py (H s) v y
          let Lz : (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) →L[ℝ]
              (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
            (ContinuousLinearMap.compL ℝ (ExteriorSpace (4 * k)) (ExteriorSpace (4 * k))
              (ExteriorSpace (4 * k))).flip Bz |>.comp (C.pou r z • ContinuousLinearMap.id ℝ _)
          have hLz_norm : ‖Lz‖ ≤ BH * s ^ 2 := by
            refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T ↦ ?_
            change ‖(C.pou r z • T).comp Bz‖ ≤ BH * s ^ 2 * ‖T‖
            have hp_le : |C.pou r z| ≤ 1 := by
              rw [abs_of_nonneg (C.pou.nonneg r z)]
              exact (Finset.single_le_sum (f := fun j ↦ C.pou j z)
                (fun j _ ↦ C.pou.nonneg j z) (Finset.mem_univ r)).trans_eq (C.sum_pou_eq_one z)
            have hBz_le : ‖Bz‖ ≤ BH * s ^ 2 := by
              dsimp only [Bz]
              rw [kernelInFrame_of_mem Pr Py _ (Pr.chartToV_mem_frameCoord hz_fr) hy]
              exact (norm_frameKernelCoord_le_formKernelHSNorm Pr Py _ hy _).trans
                (hBH_le s hs _ y)
            calc ‖(C.pou r z • T).comp Bz‖
                ≤ ‖C.pou r z • T‖ * ‖Bz‖ := ContinuousLinearMap.opNorm_comp_le _ _
              _ = |C.pou r z| * ‖T‖ * ‖Bz‖ := by rw [norm_smul, Real.norm_eq_abs]
              _ ≤ 1 * ‖T‖ * (BH * s ^ 2) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hp_le (norm_nonneg T)) hBz_le
                    (norm_nonneg _) (by positivity)
              _ = BH * s ^ 2 * ‖T‖ := by ring
          let Az : ℝ × EuclideanSpace ℝ (Fin (4 * k)) →
              (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
            fun p' ↦ kernelInFrame Qx Pr (A p'.1) p'.2 (Pr.chartFromV v)
          have hEq_z : (Fr · z) = Lz ∘ Az := funext fun p' ↦ by
            simp only [Fr, Set.indicator_of_mem hz_fr, Function.comp_apply, Lz, Az, Bz, v,
              Pr.chartFromV_chartToV hz_fr, ContinuousLinearMap.comp_apply,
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
            (norm_iteratedFDeriv_curry_left_le (hO_open.prod Pr.isOpen_frameCoord) hbig_cd
              ⟨hOloc_sub hp, hKv_sub hv_Kv⟩ i).trans
              (hMi_le i (p, v) ⟨hOloc_sub_Kloc hp, hv_Kv⟩)
          calc ‖iteratedFDeriv ℝ i (Lz ∘ Az) p‖
              ≤ ‖Lz‖ * ‖iteratedFDeriv ℝ i Az p‖ := h1
            _ ≤ (BH * s ^ 2) * M_i i :=
                mul_le_mul hLz_norm h2 (norm_nonneg _) (by positivity)
            _ = M_i i * (BH * s ^ 2) := mul_comm _ _
        · have hp0 : C.pou r z = 0 := image_eq_zero_of_notMem_tsupport hz
          have hEq_z : (Fr · z) = 0 := funext fun p' ↦ by
            by_cases hzf : z ∈ Pr.frameSet
            · simp [Fr, Set.indicator_of_mem hzf, hp0]
            · simp [Fr, Set.indicator_of_notMem hzf]
          rw [hEq_z, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
          exact mul_nonneg (hMi_nn i) (by positivity)
    exact (contDiffOn_integral_and_iteratedFDeriv_eq (n := (⊤ : ℕ∞)) hOloc_open
      (ae_of_all _ hFr_diff) hFr_meas hFr_bd
      (fun i _ ↦ integrable_const _)).1
  have hsum_cd : ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ↦
        ∑ r : Fin C.numPatches,
          ∫ z, Set.indicator (C.patch r).frameSet (fun z ↦
            C.pou r z • (kernelInFrame Qx (C.patch r) (A p.1) p.2 z).comp
              (kernelInFrame (C.patch r) Py (H s) ((C.patch r).chartToV z) y)) z
            ∂riemannianVolume 𝓘(ℝ, E) M) Oloc :=
    ContDiffOn.sum fun r _ ↦ hterm_cd r
  refine ((hsum_cd.contDiffAt (hOloc_open.mem_nhds hp₀_Oloc)).congr_of_eventuallyEq
    ?_).contDiffWithinAt
  filter_upwards [hOloc_open.mem_nhds hp₀_Oloc] with p hp
  exact kernelInFrame_spatialKernelComp_eq_sum C Qx Py (hOloc_sub hp).2 hy
    (hA_int p (hOloc_sub hp))

/-- For fixed `s ∈ (0, T]` and `y ∈ Py.frameSet`, the spatial composition
`(τ, u) ↦ kernelInFrame Qx Py (spatialKernelComp (parametrix C N τ) (H s)) u y` is `C^∞` jointly
on `(0, ∞) × Qx.frameCoord`. -/
theorem contDiffOn_kernelInFrame_spatialKernelComp_parametrix
    (C : NormalFrameCover hdim o) (N : ℕ) {T : ℝ} {m : ℕ}
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    (Qx Py : NormalFramePatch hdim o) {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) T)
    {y : M} (hy : y ∈ Py.frameSet) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) ↦
        kernelInFrame Qx Py (spatialKernelComp (parametrix C N p.1) (H s)) p.2 y)
      (Set.Ioi (0 : ℝ) ×ˢ Qx.frameCoord) :=
  contDiffOn_kernelInFrame_spatialKernelComp_of_joint C
    (fun P₁ P₂ ↦ contDiffOn_kernelInFrame_parametrix_joint C N P₁ P₂) hH Qx Py hs hy

/-- Joint continuity in `(τ, s, u, w)` of `spatialKernelComp (A τ) (H s)` whenever `A` is jointly
continuous in `(τ, u, w)` on `(0, ∞) × P₁.frameCoord × P₂.frameCoord`. -/
theorem continuousOn_kernelInFrame_spatialKernelComp_of_joint
    (C : NormalFrameCover hdim o) {T : ℝ} {m : ℕ}
    {A : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hA_cont : ∀ (P₁ P₂ : NormalFramePatch hdim o),
      ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
          kernelInFrame P₁ P₂ (A p.1) p.2.1 (P₂.chartFromV p.2.2))
        (Set.Ioi (0 : ℝ) ×ˢ P₁.frameCoord ×ˢ P₂.frameCoord))
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    (Qx Py : NormalFramePatch hdim o) :
    ContinuousOn
      (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
        kernelInFrame Qx Py (spatialKernelComp (A p.1) (H p.2.1)) p.2.2.1
          (Py.chartFromV p.2.2.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioc (0 : ℝ) T ×ˢ Qx.frameCoord ×ˢ Py.frameCoord) := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  obtain ⟨BH, hBH_nn, hBH_le⟩ := hH.exists_bound_hsNorm C
  let D := Set.Ioi (0 : ℝ) ×ˢ Set.Ioc (0 : ℝ) T ×ˢ Qx.frameCoord ×ˢ Py.frameCoord
  intro p₀ hp₀
  rcases p₀ with ⟨τ₀, s₀, u₀, w₀⟩
  rcases hp₀ with ⟨hτ₀, hs₀, hu₀, hw₀⟩
  change 0 < τ₀ at hτ₀
  obtain ⟨ρu, hρu_pos, hρu_sub⟩ := Metric.isOpen_iff.mp Qx.isOpen_frameCoord u₀ hu₀
  obtain ⟨ρw, hρw_pos, hρw_sub⟩ := Metric.isOpen_iff.mp Py.isOpen_frameCoord w₀ hw₀
  let Kloc : Set (ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :=
    Set.Icc (τ₀ / 2) (2 * τ₀) ×ˢ Set.Icc (s₀ / 2) T ×ˢ
      Metric.closedBall u₀ (ρu / 2) ×ˢ Metric.closedBall w₀ (ρw / 2)
  have hKloc_sub : Kloc ⊆ D := fun p hp ↦
    ⟨Set.mem_Ioi.mpr (by linarith [hp.1.1]), ⟨by linarith [hp.2.1.1, hs₀.1], hp.2.1.2⟩,
      hρu_sub (Metric.closedBall_subset_ball (by linarith) hp.2.2.1),
      hρw_sub (Metric.closedBall_subset_ball (by linarith) hp.2.2.2)⟩
  have hKloc_nhds : Kloc ∈ 𝓝[D] (τ₀, s₀, u₀, w₀) := by
    let O : Set (ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :=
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
      Integrable (fun z ↦ (A p.1 (Qx.chartFromV p.2.2.1) z).comp
          (H p.2.1 z (Py.chartFromV p.2.2.2)))
        (riemannianVolume 𝓘(ℝ, E) M) := fun p hp ↦
    (continuous_comp_regular_of_kernelInFrame_continuousOn C hH (A := A p.1) (fun a b ↦
      (hA_cont (C.patch a) (C.patch b)).comp
        (continuousOn_const.prodMk continuousOn_id) fun _ hq ↦ ⟨hp.1, hq.1, hq.2⟩)
      hp.2.1 _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hterm_cont : ∀ r : Fin C.numPatches,
      ContinuousOn
        (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
          ∫ z, Set.indicator (C.patch r).frameSet (fun z ↦
            C.pou r z • (kernelInFrame Qx (C.patch r) (A p.1) p.2.2.1 z).comp
              (kernelInFrame (C.patch r) Py (H p.2.1) ((C.patch r).chartToV z)
                (Py.chartFromV p.2.2.2))) z ∂riemannianVolume 𝓘(ℝ, E) M) Kloc := fun r ↦ by
    let Pr := C.patch r
    let Fr : (ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) → M →
        (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) := fun p z ↦
      Set.indicator Pr.frameSet (fun z ↦
        C.pou r z • (kernelInFrame Qx Pr (A p.1) p.2.2.1 z).comp
          (kernelInFrame Pr Py (H p.2.1) (Pr.chartToV z) (Py.chartFromV p.2.2.2))) z
    let Kv : Set (EuclideanSpace ℝ (Fin (4 * k))) := Pr.chartToV '' tsupport (C.pou r)
    have hKv_comp : IsCompact Kv :=
      (C.isCompact_tsupport r).image_of_continuousOn
        (Pr.contMDiffOn_chartToV.continuousOn.mono
          ((C.tsupport_subset_baseSet r).trans Pr.baseSet_subset_frameSet))
    have hKv_sub : Kv ⊆ Pr.frameCoord := by
      rintro _ ⟨z, hz, rfl⟩
      exact Pr.chartToV_mem_frameCoord
        (Pr.baseSet_subset_frameSet (C.tsupport_subset_baseSet r hz))
    let KA : Set (ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :=
      Set.Icc (τ₀ / 2) (2 * τ₀) ×ˢ Metric.closedBall u₀ (ρu / 2) ×ˢ Kv
    have hKA_comp : IsCompact KA :=
      isCompact_Icc.prod ((isCompact_closedBall _ _).prod hKv_comp)
    have hKA_sub : KA ⊆ Set.Ioi (0 : ℝ) ×ˢ Qx.frameCoord ×ˢ Pr.frameCoord := fun q hq ↦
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
          frameKernelCoord Qx Py (Qx.chartFromV_mem_frameSet hpD.2.2.1)
            (Py.chartFromV_mem_frameSet hpD.2.2.2)
            ((A p.1 (Qx.chartFromV p.2.2.1) z).comp
              (H p.2.1 z (Py.chartFromV p.2.2.2))) := funext fun z ↦ by
        by_cases hz : z ∈ Pr.frameSet
        · simp only [Fr, Set.indicator_of_mem hz,
            frameKernelCoord_comp Qx Pr Py (Qx.chartFromV_mem_frameSet hpD.2.2.1) hz
              (Py.chartFromV_mem_frameSet hpD.2.2.2),
            kernelInFrame_of_mem Qx Pr (A p.1) hpD.2.2.1 hz,
            kernelInFrame_of_mem Pr Py (H p.2.1) (Pr.chartToV_mem_frameCoord hz)
              (Py.chartFromV_mem_frameSet hpD.2.2.2)]
          have hcongr : ∀ {z' : M} (hz' : z' ∈ Pr.frameSet), z' = z →
              frameKernelCoord Pr Py hz' (Py.chartFromV_mem_frameSet hpD.2.2.2)
                (H p.2.1 z' (Py.chartFromV p.2.2.2)) =
              frameKernelCoord Pr Py hz (Py.chartFromV_mem_frameSet hpD.2.2.2)
                (H p.2.1 z (Py.chartFromV p.2.2.2)) := by
            rintro _ _ rfl; rfl
          rw [hcongr _ (Pr.chartFromV_chartToV hz)]
        · have hp0 : C.pou r z = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
            hz (Pr.baseSet_subset_frameSet (C.tsupport_subset_baseSet r hmem))
          simp only [Fr, Set.indicator_of_notMem hz, hp0, zero_smul]
      rw [hEq_p]
      let L : FormKernelFiber 𝓘(ℝ, E) (2 * k) (Qx.chartFromV p.2.2.1)
            (Py.chartFromV p.2.2.2) →L[ℝ]
          (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
        LinearMap.toContinuousLinearMap
          { toFun := frameKernelCoord Qx Py (Qx.chartFromV_mem_frameSet hpD.2.2.1)
              (Py.chartFromV_mem_frameSet hpD.2.2.2)
            map_add' := fun X Y ↦ by ext v S; simp [frameKernelCoord_def]
            map_smul' := fun c X ↦ by ext v S; simp [frameKernelCoord_def] }
      exact (C.pou r).2.continuous.aestronglyMeasurable.smul
        (L.integrable_comp (hA_int p hpD)).aestronglyMeasurable
    · intro p hp
      refine ae_of_all _ fun z ↦ ?_
      by_cases hz : z ∈ tsupport (C.pou r)
      · have hz_fr : z ∈ Pr.frameSet :=
          Pr.baseSet_subset_frameSet (C.tsupport_subset_baseSet r hz)
        have hpD := hKloc_sub hp
        have hp_le : |C.pou r z| ≤ 1 := by
          rw [abs_of_nonneg (C.pou.nonneg r z)]
          exact (Finset.single_le_sum (f := fun j ↦ C.pou j z)
            (fun j _ ↦ C.pou.nonneg j z) (Finset.mem_univ r)).trans_eq (C.sum_pou_eq_one z)
        have h1 : ‖kernelInFrame Qx Pr (A p.1) p.2.2.1 z‖ ≤ MA' := by
          rw [← Pr.chartFromV_chartToV hz_fr]
          exact (hMA (p.1, p.2.2.1, Pr.chartToV z) ⟨hp.1, hp.2.2.1, ⟨z, hz, rfl⟩⟩).trans
            (le_max_left _ _)
        have h2 : ‖kernelInFrame Pr Py (H p.2.1) (Pr.chartToV z) (Py.chartFromV p.2.2.2)‖ ≤
            BH * T ^ 2 := by
          rw [kernelInFrame_of_mem Pr Py _ (Pr.chartToV_mem_frameCoord hz_fr)
            (Py.chartFromV_mem_frameSet hpD.2.2.2)]
          have hs_sq : p.2.1 ^ 2 ≤ T ^ 2 :=
            sq_le_sq' (by linarith [hpD.2.1.1, hpD.2.1.2]) hpD.2.1.2
          exact (norm_frameKernelCoord_le_formKernelHSNorm Pr Py _ _ _).trans
            ((hBH_le p.2.1 hpD.2.1 _ _).trans
              (mul_le_mul_of_nonneg_left hs_sq hBH_nn))
        simp only [Fr, Set.indicator_of_mem hz_fr, norm_smul, Real.norm_eq_abs]
        calc |C.pou r z| * ‖(kernelInFrame Qx Pr (A p.1) p.2.2.1 z).comp
              (kernelInFrame Pr Py (H p.2.1) (Pr.chartToV z) (Py.chartFromV p.2.2.2))‖
            ≤ 1 * (‖kernelInFrame Qx Pr (A p.1) p.2.2.1 z‖ *
                ‖kernelInFrame Pr Py (H p.2.1) (Pr.chartToV z) (Py.chartFromV p.2.2.2)‖) :=
              mul_le_mul hp_le (ContinuousLinearMap.opNorm_comp_le _ _)
                (norm_nonneg _) zero_le_one
          _ ≤ 1 * (MA' * (BH * T ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul h1 h2 (norm_nonneg _) hMA'_nn) zero_le_one
          _ = MA' * (BH * T ^ 2) := one_mul _
      · have hp0 : C.pou r z = 0 := image_eq_zero_of_notMem_tsupport hz
        have h0 : Fr p z = 0 := by
          by_cases hzf : z ∈ Pr.frameSet
          · simp [Fr, Set.indicator_of_mem hzf, hp0]
          · simp [Fr, Set.indicator_of_notMem hzf]
        rw [h0, norm_zero]
        positivity
    · refine ae_of_all _ fun z ↦ ?_
      by_cases hz : z ∈ tsupport (C.pou r)
      · have hz_fr : z ∈ Pr.frameSet :=
          Pr.baseSet_subset_frameSet (C.tsupport_subset_baseSet r hz)
        have hEq_z : (Fr · z) = fun p ↦
            C.pou r z • (kernelInFrame Qx Pr (A p.1) p.2.2.1
              (Pr.chartFromV (Pr.chartToV z))).comp
              (kernelInFrame Pr Py (H p.2.1) (Pr.chartToV z) (Py.chartFromV p.2.2.2)) :=
          funext fun p ↦ by
            simp only [Fr, Set.indicator_of_mem hz_fr, Pr.chartFromV_chartToV hz_fr]
        rw [hEq_z]
        have hleft : ContinuousOn
            (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
              kernelInFrame Qx Pr (A p.1) p.2.2.1 (Pr.chartFromV (Pr.chartToV z))) Kloc :=
          (hA_cont Qx Pr).comp
            (continuous_fst.prodMk
              ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
                continuous_const)).continuousOn
            fun p hp ↦ ⟨(hKloc_sub hp).1, (hKloc_sub hp).2.2.1, Pr.chartToV_mem_frameCoord hz_fr⟩
        have hright : ContinuousOn
            (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
              kernelInFrame Pr Py (H p.2.1) (Pr.chartToV z) (Py.chartFromV p.2.2.2)) Kloc :=
          (hH.continuousOn_joint_kernelInFrame Pr Py).comp
            ((continuous_fst.comp continuous_snd).prodMk
              (continuous_const.prodMk
                (continuous_snd.comp (continuous_snd.comp continuous_snd)))).continuousOn
            fun p hp ↦ ⟨(hKloc_sub hp).2.1, Pr.chartToV_mem_frameCoord hz_fr,
              (hKloc_sub hp).2.2.2⟩
        exact (((ContinuousLinearMap.compL ℝ (ExteriorSpace (4 * k)) (ExteriorSpace (4 * k))
            (ExteriorSpace (4 * k))).continuous₂).comp_continuousOn
            (hleft.prodMk hright)).const_smul (C.pou r z)
      · have hp0 : C.pou r z = 0 := image_eq_zero_of_notMem_tsupport hz
        have hEq_z : (Fr · z) = 0 := funext fun p ↦ by
          by_cases hzf : z ∈ Pr.frameSet
          · simp [Fr, Set.indicator_of_mem hzf, hp0]
          · simp [Fr, Set.indicator_of_notMem hzf]
        rw [hEq_z]
        exact continuousOn_const
  have hsum_cont : ContinuousOn
      (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
        ∑ r : Fin C.numPatches,
          ∫ z, Set.indicator (C.patch r).frameSet (fun z ↦
            C.pou r z • (kernelInFrame Qx (C.patch r) (A p.1) p.2.2.1 z).comp
              (kernelInFrame (C.patch r) Py (H p.2.1) ((C.patch r).chartToV z)
                (Py.chartFromV p.2.2.2))) z ∂riemannianVolume 𝓘(ℝ, E) M) Kloc :=
    continuousOn_finsetSum Finset.univ fun r _ ↦ hterm_cont r
  have hp₀_Kloc : (τ₀, s₀, u₀, w₀) ∈ Kloc :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hs₀.1], hs₀.2⟩,
      Metric.mem_closedBall_self (by linarith), Metric.mem_closedBall_self (by linarith)⟩
  have hca : ContinuousWithinAt
      (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
        ∑ r : Fin C.numPatches,
          ∫ z, Set.indicator (C.patch r).frameSet (fun z ↦
            C.pou r z • (kernelInFrame Qx (C.patch r) (A p.1) p.2.2.1 z).comp
              (kernelInFrame (C.patch r) Py (H p.2.1) ((C.patch r).chartToV z)
                (Py.chartFromV p.2.2.2))) z ∂riemannianVolume 𝓘(ℝ, E) M) D (τ₀, s₀, u₀, w₀) :=
    (hsum_cont _ hp₀_Kloc).mono_of_mem_nhdsWithin hKloc_nhds
  refine hca.congr_of_eventuallyEq (Filter.eventually_of_mem self_mem_nhdsWithin fun p hp ↦ ?_) ?_
  · exact kernelInFrame_spatialKernelComp_eq_sum C Qx Py hp.2.2.1
      (Py.chartFromV_mem_frameSet hp.2.2.2) (hA_int p hp)
  · exact kernelInFrame_spatialKernelComp_eq_sum C Qx Py hu₀ (Py.chartFromV_mem_frameSet hw₀)
      (hA_int (τ₀, s₀, u₀, w₀) ⟨hτ₀, hs₀, hu₀, hw₀⟩)

/-- Joint continuity in `(τ, s, u, w)` of `spatialKernelComp (parametrix C N τ) (H s)`. -/
theorem continuousOn_kernelInFrame_spatialKernelComp_parametrix_joint
    (C : NormalFrameCover hdim o) (N : ℕ) {T : ℝ} {m : ℕ}
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    (Qx Py : NormalFramePatch hdim o) :
    ContinuousOn
      (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
        kernelInFrame Qx Py (spatialKernelComp (parametrix C N p.1) (H p.2.1)) p.2.2.1
          (Py.chartFromV p.2.2.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioc (0 : ℝ) T ×ˢ Qx.frameCoord ×ˢ Py.frameCoord) :=
  continuousOn_kernelInFrame_spatialKernelComp_of_joint C
    (fun P₁ P₂ ↦ (contDiffOn_kernelInFrame_parametrix_joint C N P₁ P₂).continuousOn) hH Qx Py

/-- Off-diagonal uniform `C^m` `O(s²)` bound for a weighted spatial composition of
`parametrixTerm C i N τ` with `H s` on `Metric.ball u₀ r₀`. -/
private theorem exists_bound_iteratedFDeriv_spatialKernelComp_parametrixTerm_offDiag
    (C : NormalFrameCover hdim o) (i : Fin C.numPatches) (N m : ℕ) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    (Qx Py : NormalFramePatch hdim o) {u₀ : EuclideanSpace ℝ (Fin (4 * k))} {r₀ : ℝ}
    (_hr₀ : 0 < r₀) (hcb_sub : Metric.closedBall u₀ r₀ ⊆ Qx.frameCoord)
    {Kz : Set M} (hKz : IsClosed Kz)
    (hdisj : Disjoint (Qx.chartFromV '' Metric.closedBall u₀ r₀) Kz)
    {w : M → ℝ} (hw_cont : Continuous w) (hw_le : ∀ z, |w z| ≤ 1)
    (hvan : ∀ τ ∈ Set.Ioc (0 : ℝ) T, ∀ u ∈ Metric.ball u₀ r₀, ∀ z ∉ Kz,
      w z • parametrixTerm C i N τ (Qx.chartFromV u) z = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ ∈ Set.Ioc (0 : ℝ) T, ∀ s ∈ Set.Ioc (0 : ℝ) T,
      ∀ y ∈ Py.frameSet,
        let F := fun u ↦ ∑ r : Fin C.numPatches,
          ∫ z, Set.indicator (C.patch r).frameSet (fun z ↦
            (w z * C.pou r z) • (kernelInFrame Qx (C.patch r) (parametrixTerm C i N τ) u z).comp
              (kernelInFrame (C.patch r) Py (H s) ((C.patch r).chartToV z) y)) z
            ∂riemannianVolume 𝓘(ℝ, E) M
        ContDiffOn ℝ (m : WithTop ℕ∞) F (Metric.ball u₀ r₀) ∧
          ∀ u ∈ Metric.ball u₀ r₀, ∀ j ≤ m, ‖iteratedFDeriv ℝ j F u‖ ≤ B * s ^ 2 := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  obtain ⟨BH, hBH_nn, hBH_le⟩ := hH.exists_bound_hsNorm C
  have hbo : ∀ r : Fin C.numPatches, ∃ B_r : ℝ, 0 ≤ B_r ∧
      ∀ τ ∈ Set.Ioc (0 : ℝ) T, ∀ z ∈ Kz, z ∈ (C.patch r).frameSet →
        ∀ u ∈ Metric.closedBall u₀ r₀, ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j
            (fun u' ↦ kernelInFrame Qx (C.patch r) (parametrixTerm C i N τ) u' z) u‖ ≤
            B_r * τ ^ 2 := fun r ↦
    exists_bound_iteratedFDeriv_parametrixTerm_offDiag C i N m hT Qx (C.patch r)
      (isCompact_closedBall u₀ r₀) hcb_sub hKz hdisj
  choose B_r hBr_nn hBr_le using hbo
  let volM : ℝ := (riemannianVolume 𝓘(ℝ, E) M Set.univ).toReal
  let Bsum : ℝ := ∑ r : Fin C.numPatches, B_r r
  refine ⟨volM * Bsum * T ^ 2 * BH, by
      have hBsum : 0 ≤ Bsum := Finset.sum_nonneg fun r _ ↦ hBr_nn r
      positivity,
    fun τ hτ s hs y hy ↦ ?_⟩
  have hterm : ∀ r : Fin C.numPatches,
      let Fr := fun u ↦ ∫ z, Set.indicator (C.patch r).frameSet (fun z ↦
          (w z * C.pou r z) • (kernelInFrame Qx (C.patch r) (parametrixTerm C i N τ) u z).comp
            (kernelInFrame (C.patch r) Py (H s) ((C.patch r).chartToV z) y)) z
          ∂riemannianVolume 𝓘(ℝ, E) M
      ContDiffOn ℝ (m : WithTop ℕ∞) Fr (Metric.ball u₀ r₀) ∧
        ∀ u ∈ Metric.ball u₀ r₀, ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j Fr u‖ ≤ volM * (B_r r * T ^ 2 * (BH * s ^ 2)) := fun r ↦ by
    let Pr := C.patch r
    let G : EuclideanSpace ℝ (Fin (4 * k)) → M →
        (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) := fun u z ↦
      Set.indicator Pr.frameSet (fun z ↦
        (w z * C.pou r z) • (kernelInFrame Qx Pr (parametrixTerm C i N τ) u z).comp
          (kernelInFrame Pr Py (H s) (Pr.chartToV z) y)) z
    have hG_diff : ∀ z : M, ContDiffOn ℝ (m : WithTop ℕ∞) (G · z) (Metric.ball u₀ r₀) := fun z ↦ by
      by_cases hz : z ∈ Pr.frameSet
      · have hEq_z : (G · z) = fun u ↦
            ((w z * C.pou r z) • kernelInFrame Qx Pr (parametrixTerm C i N τ) u
              (Pr.chartFromV (Pr.chartToV z))).comp
              (kernelInFrame Pr Py (H s) (Pr.chartToV z) y) := funext fun u ↦ by
          simp only [G, Set.indicator_of_mem hz, Pr.chartFromV_chartToV hz,
            ContinuousLinearMap.smul_comp]
        rw [hEq_z]
        have hpar : ContDiffOn ℝ ∞
            (fun u ↦ kernelInFrame Qx Pr (parametrixTerm C i N τ) u
              (Pr.chartFromV (Pr.chartToV z))) (Metric.ball u₀ r₀) :=
          (contDiffOn_kernelInFrame_parametrixTerm_joint C i N Qx Pr).comp
            (contDiffOn_const.prodMk (contDiffOn_id.prodMk contDiffOn_const))
            fun u hu ↦ ⟨hτ.1, hcb_sub (Metric.ball_subset_closedBall hu),
              Pr.chartToV_mem_frameCoord hz⟩
        exact ((hpar.const_smul (w z * C.pou r z)).clm_comp contDiffOn_const).of_le
          (WithTop.coe_le_coe.mpr le_top)
      · have hEq_z : (G · z) = 0 := funext fun u ↦ by simp only [G, Set.indicator_of_notMem hz]; rfl
        rw [hEq_z]
        exact contDiffOn_const
    have hG_meas0 : ∀ u ∈ Metric.ball u₀ r₀,
        AEStronglyMeasurable (G u) (riemannianVolume 𝓘(ℝ, E) M) := fun u hu ↦ by
      have hu_fr : u ∈ Qx.frameCoord := hcb_sub (Metric.ball_subset_closedBall hu)
      have hEq_u : G u = fun z ↦ (w z * C.pou r z) •
          frameKernelCoord Qx Py (Qx.chartFromV_mem_frameSet hu_fr) hy
            ((parametrixTerm C i N τ (Qx.chartFromV u) z).comp (H s z y)) := funext fun z ↦ by
        by_cases hz : z ∈ Pr.frameSet
        · simp only [G, Set.indicator_of_mem hz,
            frameKernelCoord_comp Qx Pr Py (Qx.chartFromV_mem_frameSet hu_fr) hz hy,
            kernelInFrame_of_mem Qx Pr _ hu_fr hz,
            kernelInFrame_of_mem Pr Py _ (Pr.chartToV_mem_frameCoord hz) hy]
          have hcongr : ∀ {z' : M} (hz' : z' ∈ Pr.frameSet), z' = z →
              frameKernelCoord Pr Py hz' hy (H s z' y) =
              frameKernelCoord Pr Py hz hy (H s z y) := by
            rintro _ _ rfl; rfl
          rw [hcongr _ (Pr.chartFromV_chartToV hz)]
        · have hp0 : C.pou r z = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
            hz (Pr.baseSet_subset_frameSet (C.tsupport_subset_baseSet r hmem))
          simp only [G, Set.indicator_of_notMem hz, hp0, mul_zero, zero_smul]
      rw [hEq_u]
      let L : FormKernelFiber 𝓘(ℝ, E) (2 * k) (Qx.chartFromV u) y →L[ℝ]
          (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
        LinearMap.toContinuousLinearMap
          { toFun := frameKernelCoord Qx Py (Qx.chartFromV_mem_frameSet hu_fr) hy
            map_add' := fun X Y ↦ by ext v S; simp [frameKernelCoord_def]
            map_smul' := fun c X ↦ by ext v S; simp [frameKernelCoord_def] }
      have hint := integrable_parametrixTerm_comp_regular C i N hH hτ.1 hs (Qx.chartFromV u) y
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
        by_cases hz_mem : z ∈ Kz ∧ z ∈ Pr.frameSet
        · rcases hz_mem with ⟨hzK, hz_fr⟩
          let Bz : ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k) :=
            kernelInFrame Pr Py (H s) (Pr.chartToV z) y
          let Lz : (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) →L[ℝ]
              (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
            (ContinuousLinearMap.compL ℝ (ExteriorSpace (4 * k)) (ExteriorSpace (4 * k))
              (ExteriorSpace (4 * k))).flip Bz |>.comp
              ((w z * C.pou r z) • ContinuousLinearMap.id ℝ _)
          have hLz_norm : ‖Lz‖ ≤ BH * s ^ 2 := by
            refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T' ↦ ?_
            change ‖((w z * C.pou r z) • T').comp Bz‖ ≤ BH * s ^ 2 * ‖T'‖
            have hp_le : |C.pou r z| ≤ 1 := by
              rw [abs_of_nonneg (C.pou.nonneg r z)]
              exact (Finset.single_le_sum (f := fun a ↦ C.pou a z)
                (fun a _ ↦ C.pou.nonneg a z) (Finset.mem_univ r)).trans_eq (C.sum_pou_eq_one z)
            have hwc_le : |w z * C.pou r z| ≤ 1 := by
              rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hw_le z)).trans hp_le
            have hBz_le : ‖Bz‖ ≤ BH * s ^ 2 := by
              dsimp only [Bz]
              rw [kernelInFrame_of_mem Pr Py _ (Pr.chartToV_mem_frameCoord hz_fr) hy]
              exact (norm_frameKernelCoord_le_formKernelHSNorm Pr Py _ hy _).trans
                (hBH_le s hs _ y)
            calc ‖((w z * C.pou r z) • T').comp Bz‖
                ≤ ‖(w z * C.pou r z) • T'‖ * ‖Bz‖ := ContinuousLinearMap.opNorm_comp_le _ _
              _ = |w z * C.pou r z| * ‖T'‖ * ‖Bz‖ := by rw [norm_smul, Real.norm_eq_abs]
              _ ≤ 1 * ‖T'‖ * (BH * s ^ 2) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hwc_le (norm_nonneg T')) hBz_le
                    (norm_nonneg _) (by positivity)
              _ = BH * s ^ 2 * ‖T'‖ := by ring
          let Az : EuclideanSpace ℝ (Fin (4 * k)) →
              (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
            fun u' ↦ kernelInFrame Qx Pr (parametrixTerm C i N τ) u' z
          have hEq_z : (G · z) = Lz ∘ Az := funext fun u' ↦ by
            simp only [G, Set.indicator_of_mem hz_fr, Function.comp_apply, Lz, Az, Bz,
              ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
              ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
              ContinuousLinearMap.smul_comp, smul_apply]
          have hAz_cd : ContDiffAt ℝ ∞ Az u := by
            have hcd : ContDiffOn ℝ ∞ Az (Metric.ball u₀ r₀) := by
              have hEqA : Az = fun u' ↦ kernelInFrame Qx Pr (parametrixTerm C i N τ) u'
                  (Pr.chartFromV (Pr.chartToV z)) := funext fun u' ↦ by
                simp only [Az, Pr.chartFromV_chartToV hz_fr]
              rw [hEqA]
              exact (contDiffOn_kernelInFrame_parametrixTerm_joint C i N Qx Pr).comp
                (contDiffOn_const.prodMk (contDiffOn_id.prodMk contDiffOn_const))
                fun u' hu' ↦ ⟨hτ.1, hcb_sub (Metric.ball_subset_closedBall hu'),
                  Pr.chartToV_mem_frameCoord hz_fr⟩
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
            by_cases hz_fr : z ∈ Pr.frameSet
            · have hzK : z ∉ Kz := fun hK ↦ hz_mem ⟨hK, hz_fr⟩
              have hu'_fr : u' ∈ Qx.frameCoord := hcb_sub (Metric.ball_subset_closedBall hu')
              have hv0 := hvan τ hτ u' hu' z hzK
              have hsc : w z • kernelInFrame Qx Pr (parametrixTerm C i N τ) u' z = 0 := by
                rw [kernelInFrame_of_mem Qx Pr _ hu'_fr hz_fr, ← frameKernelCoord_smul, hv0,
                  frameKernelCoord_zero]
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
          (fun u' ↦ ∫ z, Set.indicator (C.patch r).frameSet (fun z ↦
            (w z * C.pou r z) • (kernelInFrame Qx (C.patch r) (parametrixTerm C i N τ) u' z).comp
              (kernelInFrame (C.patch r) Py (H s) ((C.patch r).chartToV z) y)) z
            ∂riemannianVolume 𝓘(ℝ, E) M) u‖
      ≤ ∑ r : Fin C.numPatches, ‖iteratedFDeriv ℝ j
          (fun u' ↦ ∫ z, Set.indicator (C.patch r).frameSet (fun z ↦
            (w z * C.pou r z) • (kernelInFrame Qx (C.patch r) (parametrixTerm C i N τ) u' z).comp
              (kernelInFrame (C.patch r) Py (H s) ((C.patch r).chartToV z) y)) z
            ∂riemannianVolume 𝓘(ℝ, E) M) u‖ := norm_sum_le _ _
    _ ≤ ∑ r : Fin C.numPatches, volM * (B_r r * T ^ 2 * (BH * s ^ 2)) :=
        Finset.sum_le_sum fun r _ ↦ (hterm r).2 u hu j hj
    _ = volM * Bsum * T ^ 2 * BH * s ^ 2 := by
        dsimp only [Bsum]; rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- Near-diagonal uniform `C^m` `O(s²)` bound for the `L.bump`-localized spatial composition of
`parametrixTerm C i N τ` with `H s` on `Metric.ball u₀ L.uRad`. -/
private theorem exists_bound_iteratedFDeriv_spatialKernelComp_parametrixTerm_near
    (C : NormalFrameCover hdim o) (i : Fin C.numPatches) (N m : ℕ) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    (Qx Py : NormalFramePatch hdim o)
    {u₀ v₀ : EuclideanSpace ℝ (Fin (4 * k))} (L : LocalLogInv Qx (C.patch i) u₀ v₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ ∈ Set.Ioc (0 : ℝ) T, ∀ s ∈ Set.Ioc (0 : ℝ) T,
      ∀ y (hy : y ∈ Py.frameSet),
        ∃ F : EuclideanSpace ℝ (Fin (4 * k)) →
          (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)),
          ContDiffOn ℝ (m : WithTop ℕ∞) F (Metric.ball u₀ L.uRad) ∧
          (∀ u (hu : u ∈ Metric.ball u₀ L.uRad),
            F u = ∫ z, Set.indicator (C.patch i).frameSet
              (fun z' ↦ L.bump ((C.patch i).chartToV z')) z •
              frameKernelCoord Qx Py
                (Qx.chartFromV_mem_frameSet
                  (L.ball_u_subset (Metric.ball_subset_ball (by linarith [L.uRad_pos]) hu))) hy
                ((parametrixTerm C i N τ (Qx.chartFromV u) z).comp (H s z y))
              ∂riemannianVolume 𝓘(ℝ, E) M) ∧
          ∀ u ∈ Metric.ball u₀ L.uRad, ∀ j ≤ m, ‖iteratedFDeriv ℝ j F u‖ ≤ B * s ^ 2 := by
  let V := EuclideanSpace ℝ (Fin (4 * k))
  let P := C.patch i
  let B_tgt : Set (V × V) := Metric.ball u₀ (2 * L.uRad) ×ˢ Metric.ball 0 L.ξRad
  have hB_tgt_open : IsOpen B_tgt := Metric.isOpen_ball.prod Metric.isOpen_ball
  let K_near : Set (V × V) := Metric.closedBall u₀ L.uRad ×ˢ Metric.closedBall 0 (L.ξRad / 2)
  have hK_near_comp : IsCompact K_near :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hK_near_sub : K_near ⊆ B_tgt :=
    Set.prod_mono (Metric.closedBall_subset_ball (by linarith [L.uRad_pos]))
      (Metric.closedBall_subset_ball (by linarith [L.ξRad_pos]))
  have hpair_maps : MapsTo (fun q : V × V ↦ (L.ψ q, q.2)) B_tgt P.paramDom := fun q hq ↦ by
    refine ⟨L.ψ_mem_baseCoord q hq, ?_⟩
    have hq2 : ‖q.2‖ < L.ξRad := by simpa [Metric.mem_ball, dist_zero_right] using hq.2
    rw [Metric.mem_ball, dist_zero_right]
    linarith [L.ξRad_lt_radius, P.radius_pos]
  have hpair_cd : ContDiffOn ℝ ∞ (fun q : V × V ↦ (L.ψ q, q.2)) B_tgt :=
    L.contDiffOn_ψ.prodMk contDiffOn_snd
  have hψ_fr : ∀ q ∈ B_tgt, L.ψ q ∈ P.frameCoord := fun q hq ↦ by
    have hv := L.ψ_mem_baseCoord q hq
    exact P.chartToV_chartFromV hv ▸
      P.chartToV_mem_frameCoord (P.baseSet_subset_frameSet (P.chartFromV_mem_baseSet hv))
  have hvol_cd : ContDiffOn ℝ ∞ (fun q : V × V ↦ P.chartVolDensity (L.ψ q)) B_tgt :=
    P.contDiffOn_chartVolDensity.comp L.contDiffOn_ψ hψ_fr
  have hjac_inv_cd : ContDiffOn ℝ ∞
      (fun q : V × V ↦ (Real.sqrt (P.jacobianCoord (L.ψ q, q.2)))⁻¹) B_tgt := by
    have hsqrt : ContDiffOn ℝ ∞
        (fun q : V × V ↦ Real.sqrt (P.jacobianCoord (L.ψ q, q.2))) B_tgt :=
      fun q hq ↦ (Real.contDiffAt_sqrt
        (P.jacobianCoord_pos (hpair_maps hq)).ne').comp_contDiffWithinAt
        q ((P.contDiffOn_jacobianCoord.comp hpair_cd hpair_maps) q hq)
    exact hsqrt.inv fun q hq ↦
      (Real.sqrt_pos.mpr (P.jacobianCoord_pos (hpair_maps hq))).ne'
  have hpou_cd : ContDiffOn ℝ ∞ (fun q : V × V ↦ C.pou i (P.chartFromV (L.ψ q))) B_tgt := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (C.pou i).2.comp_contMDiffOn
      (P.contMDiffOn_chartFromV.comp L.contDiffOn_ψ.contMDiffOn L.ψ_mem_baseCoord)
  have hrad_cd : ContDiffOn ℝ ∞
      (fun q : V × V ↦ extMatrixAction (4 * k) (P.radialMat (L.ψ q, q.2))) B_tgt := by
    have hr : ContDiffOn ℝ ∞ P.radialMat P.paramDom := P.contDiffOn_radialMat
    exact (contDiff_extMatrixAction (4 * k)).comp_contDiffOn (hr.comp hpair_cd hpair_maps)
  have hQmat_cd : ContDiffOn ℝ ∞
      (fun q : V × V ↦ extMatrixAction (4 * k) (fun b a ↦
        ⟪Qx.frame b (Qx.chartFromV q.1), P.frame a (Qx.chartFromV q.1)⟫_ℝ)) B_tgt :=
    (contDiff_extMatrixAction (4 * k)).comp_contDiffOn
      ((contDiffOn_frameInnerMatrix Qx P).comp contDiffOn_fst fun q hq ↦
        ⟨L.ball_u_subset hq.1, P.snd_mem_frameSet_of_mem_dom (L.pair_mem_dom q hq)⟩)
  have hPmat_cd : ContDiffOn ℝ ∞
      (fun q : V × V ↦ extMatrixAction (4 * k) (fun b a ↦
        ⟪P.frame b (P.chartFromV (L.ψ q)), P.frame a (P.chartFromV (L.ψ q))⟫_ℝ)) B_tgt :=
    (contDiff_extMatrixAction (4 * k)).comp_contDiffOn
      ((contDiffOn_frameInnerMatrix P P).comp L.contDiffOn_ψ fun q hq ↦
        ⟨hψ_fr q hq, P.chartFromV_mem_frameSet (hψ_fr q hq)⟩)
  let A_r : ℕ → V × V → (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) := fun r q ↦
    (L.jac q * P.chartVolDensity (L.ψ q) * L.bump (L.ψ q) *
      C.pou i (P.chartFromV (L.ψ q)) *
      (Real.sqrt (P.jacobianCoord (L.ψ q, q.2)))⁻¹ * C.cutoff i q.2) •
    ((extDegProj (4 * k) (2 * k)).comp
      (((extMatrixAction (4 * k) (fun b a ↦
          ⟪Qx.frame b (Qx.chartFromV q.1), P.frame a (Qx.chartFromV q.1)⟫_ℝ)).comp
        (((extMatrixAction (4 * k) (P.radialMat (L.ψ q, q.2))).comp
          (P.transportCoeffCoord r (L.ψ q, q.2))).comp
          (extMatrixAction (4 * k) (fun b a ↦
            ⟪P.frame b (P.chartFromV (L.ψ q)), P.frame a (P.chartFromV (L.ψ q))⟫_ℝ)))).comp
        (extDegProj (4 * k) (2 * k))))
  have hAr_cd : ∀ r : ℕ, ContDiffOn ℝ ∞ (A_r r) B_tgt := fun r ↦ by
    have hsc : ContDiffOn ℝ ∞
        (fun q : V × V ↦ L.jac q * P.chartVolDensity (L.ψ q) * L.bump (L.ψ q) *
          C.pou i (P.chartFromV (L.ψ q)) *
          (Real.sqrt (P.jacobianCoord (L.ψ q, q.2)))⁻¹ * C.cutoff i q.2) B_tgt :=
      ((((L.contDiffOn_jac.mul hvol_cd).mul
        (L.bump.contDiff.comp_contDiffOn L.contDiffOn_ψ)).mul hpou_cd).mul
        hjac_inv_cd).mul ((C.cutoff i).contDiff.comp_contDiffOn contDiffOn_snd)
    have htr_cd : ContDiffOn ℝ ∞ (fun q : V × V ↦ P.transportCoeffCoord r (L.ψ q, q.2)) B_tgt :=
      (P.contDiffOn_transportCoeffCoord r).comp hpair_cd hpair_maps
    exact hsc.smul (contDiffOn_const.clm_comp
      ((hQmat_cd.clm_comp ((hrad_cd.clm_comp htr_cd).clm_comp hPmat_cd)).clm_comp
        contDiffOn_const))
  -- Uniform derivative bounds on `K_near` for `A_r`, `L.ψ`, and `H` on `Kp := L.ψ '' K_near`.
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
  have hKp_sub : Kp ⊆ P.frameCoord := by
    rintro _ ⟨q, hq, rfl⟩; exact hψ_fr q (hK_near_sub hq)
  obtain ⟨BHn, hBHn_nn, hBHn_le⟩ := hH.exists_bound_kernelInFrame P Py hKp_comp hKp_sub
  let C_comp : ℝ := (m ! : ℝ) * BHn * D ^ m
  have hC_comp_nn : 0 ≤ C_comp := by positivity
  let C_near : ℝ := ∑ r ∈ Finset.range (N + 1), T ^ r *
    (∑ a ∈ Finset.range (m + 1), (m.choose a : ℝ) * MAmax * C_comp)
  -- Replace binomial factor with uniform bound `2 ^ m * MAmax * C_comp` over all `j ≤ m`:
  let Bnear : ℝ := (∑ r ∈ Finset.range (N + 1), T ^ r) * (2 ^ m * MAmax * C_comp)
  have hBnear_nn : 0 ≤ Bnear := by
    have h1 : 0 ≤ ∑ r ∈ Finset.range (N + 1), T ^ r :=
      Finset.sum_nonneg fun r _ ↦ pow_nonneg hT.le r
    positivity
  refine ⟨Bnear, hBnear_nn, fun τ hτ s hs y hy ↦ ?_⟩
  let wτ : V → ℝ := fun ξ ↦ ((4 * Real.pi * τ) ^ (2 * k))⁻¹ * scaledGaussian (4 * k) τ ξ
  have hwτ_pos : ∀ ξ : V, 0 < wτ ξ := fun ξ ↦ by
    have hτ0 : 0 < τ := hτ.1
    exact mul_pos (inv_pos.mpr (pow_pos (by positivity) _))
      (scaledGaussian_pos (4 * k) τ ξ)
  let G : V → V → (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) := fun u ξ ↦
    wτ ξ • ∑ r ∈ Finset.range (N + 1), (τ ^ r) •
      ((A_r r (u, ξ)).comp (kernelInFrame P Py (H s) (L.ψ (u, ξ)) y))
  let F : V → (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) := fun u ↦
    ∫ ξ in Metric.ball (0 : V) L.ξRad, G u ξ
  have hG_diff : ∀ ξ ∈ Metric.ball (0 : V) L.ξRad,
      ContDiffOn ℝ (m : WithTop ℕ∞) (G · ξ) (Metric.ball u₀ L.uRad) := fun ξ hξ ↦ by
    have hψ_u : ContDiffOn ℝ ∞ (fun u ↦ L.ψ (u, ξ)) (Metric.ball u₀ L.uRad) :=
      L.contDiffOn_ψ.comp (contDiffOn_id.prodMk contDiffOn_const) fun u hu ↦
        ⟨Metric.ball_subset_ball (by linarith [L.uRad_pos]) hu, hξ⟩
    have hH_u : ContDiffOn ℝ (m : WithTop ℕ∞)
        (fun u ↦ kernelInFrame P Py (H s) (L.ψ (u, ξ)) y) (Metric.ball u₀ L.uRad) :=
      (hH.contDiffOn_x_kernelInFrame hs P Py hy).comp (hψ_u.of_le (by norm_cast; exact le_top))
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
      continuous_const.mul (contDiff_scaledGaussian (4 * k) τ).continuous
    have hψ_ξ : ContinuousOn (fun ξ ↦ L.ψ (u, ξ)) (Metric.ball (0 : V) L.ξRad) :=
      L.contDiffOn_ψ.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun ξ hξ ↦ ⟨hu2, hξ⟩
    have hH_ξ : ContinuousOn (fun ξ ↦ kernelInFrame P Py (H s) (L.ψ (u, ξ)) y)
        (Metric.ball (0 : V) L.ξRad) :=
      (hH.contDiffOn_x_kernelInFrame hs P Py hy).continuousOn.comp hψ_ξ
        fun ξ hξ ↦ hψ_fr (u, ξ) ⟨hu2, hξ⟩
    have hG_cont : ContinuousOn (G u) (Metric.ball (0 : V) L.ξRad) :=
      hw_cont.continuousOn.smul (continuousOn_finsetSum _ fun r _ ↦
        (((ContinuousLinearMap.compL ℝ (ExteriorSpace (4 * k)) (ExteriorSpace (4 * k))
          (ExteriorSpace (4 * k))).continuous₂).comp_continuousOn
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
          (fun u' ↦ kernelInFrame P Py (H s) (L.ψ (u', ξ)) y) (Metric.ball u₀ L.uRad) :=
        (hH.contDiffOn_x_kernelInFrame hs P Py hy).comp (hψ_u.of_le (by norm_cast; exact le_top))
          fun u' hu' ↦ hψ_fr (u', ξ) ⟨Metric.ball_subset_ball (by linarith [L.uRad_pos]) hu', hξ⟩
      have hHu_bd : ∀ a ≤ m,
          ‖iteratedFDeriv ℝ a (fun u' ↦ kernelInFrame P Py (H s) (L.ψ (u', ξ)) y) u‖ ≤
            C_comp * s ^ 2 := fun a ham ↦ by
        have hψ_Kp : L.ψ (u, ξ) ∈ Kp := ⟨(u, ξ), hq_K, rfl⟩
        rw [← iteratedFDerivWithin_of_isOpen a Metric.isOpen_ball hu]
        have hcomp := norm_iteratedFDerivWithin_comp_le
          (hH.contDiffOn_x_kernelInFrame hs P Py hy) (hψ_u.of_le (by norm_cast; exact le_top))
          (by exact_mod_cast ham : (a : WithTop ℕ∞) ≤ (m : WithTop ℕ∞))
          P.isOpen_frameCoord.uniqueDiffOn Metric.isOpen_ball.uniqueDiffOn
          (fun u' hu' ↦ hψ_fr (u', ξ) ⟨Metric.ball_subset_ball (by linarith [L.uRad_pos]) hu', hξ⟩)
          hu (C := BHn * s ^ 2) (D := D)
          (fun b hba ↦ by
            rw [iteratedFDerivWithin_of_isOpen b P.isOpen_frameCoord (hKp_sub hψ_Kp)]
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
        calc ‖iteratedFDerivWithin ℝ a (fun u' ↦ kernelInFrame P Py (H s) (L.ψ (u', ξ)) y)
                (Metric.ball u₀ L.uRad) u‖
            ≤ (a ! : ℝ) * (BHn * s ^ 2) * D ^ a := hcomp
          _ ≤ (m ! : ℝ) * (BHn * s ^ 2) * D ^ m := by
              have h1 := mul_le_mul_of_nonneg_right hfac (by positivity : 0 ≤ BHn * s ^ 2)
              exact mul_le_mul h1 hpow (by positivity) (by positivity)
          _ = C_comp * s ^ 2 := by dsimp only [C_comp]; ring
      have hterm_bd : ∀ r ∈ Finset.range (N + 1),
          ‖iteratedFDeriv ℝ j (fun u' ↦ (τ ^ r) •
            ((A_r r (u', ξ)).comp (kernelInFrame P Py (H s) (L.ψ (u', ξ)) y))) u‖ ≤
            T ^ r * (2 ^ m * MAmax * C_comp * s ^ 2) := fun r hr ↦ by
        have hr_lt : r < N + 1 := Finset.mem_range.mp hr
        have hA_u : ContDiffOn ℝ (m : WithTop ℕ∞) (fun u' ↦ A_r r (u', ξ))
            (Metric.ball u₀ L.uRad) :=
          ((hAr_cd r).comp (contDiffOn_id.prodMk contDiffOn_const) fun u' hu' ↦
            ⟨Metric.ball_subset_ball (by linarith [L.uRad_pos]) hu', hξ⟩).of_le
            (by norm_cast; exact le_top)
        have hprod_cd : ContDiffAt ℝ (j : WithTop ℕ∞)
            (fun u' ↦ (A_r r (u', ξ)).comp (kernelInFrame P Py (H s) (L.ψ (u', ξ)) y)) u :=
          ((hA_u.clm_comp hH_u).contDiffAt (Metric.isOpen_ball.mem_nhds hu)).of_le
            (by exact_mod_cast hjm)
        rw [iteratedFDeriv_const_smul_apply' hprod_cd, norm_smul,
          Real.norm_of_nonneg (pow_nonneg hτ.1.le r)]
        have hcomp_bd := norm_iteratedFDeriv_clm_comp_le Metric.isOpen_ball hu hA_u hH_u
          (by exact_mod_cast hjm)
        have hsum_le : ∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) *
            ‖iteratedFDeriv ℝ a (fun u' ↦ A_r r (u', ξ)) u‖ *
            ‖iteratedFDeriv ℝ (j - a) (fun u' ↦ kernelInFrame P Py (H s) (L.ψ (u', ξ)) y) u‖ ≤
            2 ^ m * MAmax * C_comp * s ^ 2 := by
          have hpt : ∀ a ∈ Finset.range (j + 1),
              (j.choose a : ℝ) * ‖iteratedFDeriv ℝ a (fun u' ↦ A_r r (u', ξ)) u‖ *
                ‖iteratedFDeriv ℝ (j - a) (fun u' ↦ kernelInFrame P Py (H s) (L.ψ (u', ξ)) y) u‖ ≤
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
                    (fun u' ↦ kernelInFrame P Py (H s) (L.ψ (u', ξ)) y) u‖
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
            ((A_r r (u', ξ)).comp (kernelInFrame P Py (H s) (L.ψ (u', ξ)) y))) u := by
        have hcd_all : ContDiffOn ℝ (m : WithTop ℕ∞)
            (fun u' ↦ ∑ r ∈ Finset.range (N + 1), (τ ^ r) •
              ((A_r r (u', ξ)).comp (kernelInFrame P Py (H s) (L.ψ (u', ξ)) y)))
            (Metric.ball u₀ L.uRad) :=
          ContDiffOn.sum fun r _ ↦ ContDiffOn.const_smul (τ ^ r)
            ((((hAr_cd r).comp (contDiffOn_id.prodMk contDiffOn_const) fun u' hu' ↦
              ⟨Metric.ball_subset_ball (by linarith [L.uRad_pos]) hu', hξ⟩).of_le
              (by norm_cast; exact le_top)).clm_comp hH_u)
        exact (hcd_all.contDiffAt (Metric.isOpen_ball.mem_nhds hu)).of_le (by exact_mod_cast hjm)
      change ‖iteratedFDeriv ℝ j (fun u' ↦ wτ ξ • ∑ r ∈ Finset.range (N + 1), (τ ^ r) •
          ((A_r r (u', ξ)).comp (kernelInFrame P Py (H s) (L.ψ (u', ξ)) y))) u‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply' hsum_cd, norm_smul, Real.norm_of_nonneg (hwτ_pos ξ).le,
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
              ((A_r r (u', ξ)).comp (kernelInFrame P Py (H s) (L.ψ (u', ξ)) y))) u‖
          ≤ ∑ r ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ j (fun u' ↦ (τ ^ r) •
              ((A_r r (u', ξ)).comp (kernelInFrame P Py (H s) (L.ψ (u', ξ)) y))) u‖ :=
            norm_sum_le _ _
        _ ≤ ∑ r ∈ Finset.range (N + 1), T ^ r * (2 ^ m * MAmax * C_comp * s ^ 2) :=
            Finset.sum_le_sum hterm_bd
        _ = Bnear * s ^ 2 := by dsimp only [Bnear]; rw [← Finset.sum_mul]; ring
    · -- Outside `closedBall 0 (L.ξRad / 2)`, `L.bump (L.ψ (u', ξ)) = 0` on `ball u₀ L.uRad`.
      have hEv : (G · ξ) =ᶠ[𝓝 u] 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hu] with u' hu'
        have hnot_v : L.ψ (u', ξ) ∉ Metric.closedBall v₀ L.vRad := fun hmem ↦
          hξ_half (by
            simpa [Metric.mem_closedBall, dist_zero_right] using
              L.norm_le_half_ξRad_of_ψ_mem u' (Metric.ball_subset_closedBall hu') ξ hξ hmem)
        have hb0 : L.bump (L.ψ (u', ξ)) = 0 := L.bump.zero_of_le_dist (by
          rw [L.bump_rOut]
          exact le_of_not_ge (by simpa [Metric.mem_closedBall] using hnot_v))
        simp [G, A_r, hb0]
      rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hEv j).eq_of_nhds,
        iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      exact mul_nonneg (hwτ_pos ξ).le (by positivity)
  have hwτ_int : Integrable wτ volume := by
    have h1 : Integrable (fun ξ : V ↦ scaledGaussian (4 * k) τ ξ) volume := by
      have hs_ne : (Real.sqrt τ)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hτ.1).ne'
      have hstd := (integrable_stdGaussian (4 * k)).comp_smul hs_ne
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
  · -- Prove `F u = ∫ z, ηM z • frameKernelCoord ...`.
    let hu_fr : u ∈ Qx.frameCoord :=
      L.ball_u_subset (Metric.ball_subset_ball (by linarith [L.uRad_pos]) hu)
    let ηM : M → ℝ := Set.indicator P.frameSet (fun z' ↦ L.bump (P.chartToV z'))
    have hηM_cont : Continuous ηM := L.continuous_bump_chartToV
    have hint_all := integrable_parametrixTerm_comp_regular C i N hH hτ.1 hs (Qx.chartFromV u) y
    let Lf : FormKernelFiber 𝓘(ℝ, E) (2 * k) (Qx.chartFromV u) y →L[ℝ]
        (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
      LinearMap.toContinuousLinearMap
        { toFun := frameKernelCoord Qx Py (Qx.chartFromV_mem_frameSet hu_fr) hy
          map_add' := fun X Y ↦ by ext v S; simp [frameKernelCoord_def]
          map_smul' := fun c X ↦ by ext v S; simp [frameKernelCoord_def] }
    have hnear_meas : AEStronglyMeasurable
        (fun z ↦ ηM z • frameKernelCoord Qx Py (Qx.chartFromV_mem_frameSet hu_fr) hy
          ((parametrixTerm C i N τ (Qx.chartFromV u) z).comp (H s z y)))
        (riemannianVolume 𝓘(ℝ, E) M) :=
      hηM_cont.aestronglyMeasurable.smul (Lf.integrable_comp hint_all).aestronglyMeasurable
    have hsupp_fr : Function.support
        (fun z ↦ ηM z • frameKernelCoord Qx Py (Qx.chartFromV_mem_frameSet hu_fr) hy
          ((parametrixTerm C i N τ (Qx.chartFromV u) z).comp (H s z y))) ⊆ P.frameSet :=
      fun z hz ↦ by
        by_contra hnot
        exact hz (by simp [ηM, Set.indicator_of_notMem hnot])
    symm
    rw [P.integral_eq_setIntegral_chartFromV_of_support_subset hnear_meas hsupp_fr]
    have hEq_v : ∀ v ∈ P.frameCoord,
        P.chartVolDensity v • (ηM (P.chartFromV v) •
          frameKernelCoord Qx Py (Qx.chartFromV_mem_frameSet hu_fr) hy
            ((parametrixTerm C i N τ (Qx.chartFromV u) (P.chartFromV v)).comp
              (H s (P.chartFromV v) y))) =
        (P.chartVolDensity v * L.bump v) •
          frameKernelCoord Qx Py (Qx.chartFromV_mem_frameSet hu_fr) hy
            ((parametrixTerm C i N τ (Qx.chartFromV u) (P.chartFromV v)).comp
              (H s (P.chartFromV v) y)) := fun v hv ↦ by
      simp only [ηM, Set.indicator_of_mem (P.chartFromV_mem_frameSet hv),
        P.chartToV_chartFromV_of_frameCoord hv, smul_smul]
    rw [setIntegral_congr_fun P.isOpen_frameCoord.measurableSet hEq_v]
    have hsupp_ball : Function.support
        (fun v ↦ (P.chartVolDensity v * L.bump v) •
          frameKernelCoord Qx Py (Qx.chartFromV_mem_frameSet hu_fr) hy
            ((parametrixTerm C i N τ (Qx.chartFromV u) (P.chartFromV v)).comp
              (H s (P.chartFromV v) y))) ⊆ Metric.ball v₀ L.vRad := fun v hv ↦ by
      by_contra hnot
      have hb0 : L.bump v = 0 := L.bump.zero_of_le_dist (by
        rw [L.bump_rOut]; exact not_lt.mp hnot)
      exact hv (by simp [hb0])
    rw [L.integral_eq_ball (Metric.ball_subset_closedBall hu) hsupp_ball]
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ξ hξ ↦ ?_
    have hq_tgt : (u, ξ) ∈ B_tgt :=
      ⟨Metric.ball_subset_ball (by linarith [L.uRad_pos]) hu, hξ⟩
    have hv_base : L.ψ (u, ξ) ∈ P.baseCoord := L.ψ_mem_baseCoord (u, ξ) hq_tgt
    have hv_fr : L.ψ (u, ξ) ∈ P.frameCoord := hψ_fr (u, ξ) hq_tgt
    have hz_fr : P.chartFromV (L.ψ (u, ξ)) ∈ P.frameSet := P.chartFromV_mem_frameSet hv_fr
    have hdom : (P.chartFromV (L.ψ (u, ξ)), Qx.chartFromV u) ∈ P.dom :=
      L.pair_mem_dom (u, ξ) hq_tgt
    have hxP : Qx.chartFromV u ∈ P.frameSet := P.snd_mem_frameSet_of_mem_dom hdom
    have hchart : P.chartToV (P.chartFromV (L.ψ (u, ξ))) = L.ψ (u, ξ) :=
      P.chartToV_chartFromV hv_base
    have hlog : P.logMap (P.chartFromV (L.ψ (u, ξ)), Qx.chartFromV u) = ξ :=
      L.logMap_ψ (u, ξ) hq_tgt
    rw [frameKernelCoord_comp Qx P Py (Qx.chartFromV_mem_frameSet hu_fr) hz_fr hy,
      ← kernelInFrame_of_mem P Py (H s) hv_fr hy,
      parametrixTerm_of_mem_dom C i N τ hdom, frameKernelCoord_smul,
      frameKernelCoord_extEndToFormKernel_change Qx P P (Qx.chartFromV_mem_frameSet hu_fr)
        hz_fr hxP hz_fr,
      hchart, hlog, localParametrixFrameEnd_def, localParametrixPoly_def]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    dsimp only [G, A_r, wτ]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, sum_apply,
      map_sum, map_smul, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1; ring
  · -- Norm bound `‖iteratedFDeriv ℝ j F u‖ ≤ Bnear * s ^ 2`.
    rw [hF_deriv u hu j (by exact_mod_cast hj)]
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
          rw [integral_inv_four_pi_pow_mul_scaledGaussian_eq_one k hτ.1, one_mul]

/-- Uniform-in-`τ ∈ (0, T]` `C^m` `O(s²)` bound for a single parametrix term composed with `H s`. -/
theorem exists_bound_iteratedFDeriv_spatialKernelComp_parametrixTerm
    (C : NormalFrameCover hdim o) (i : Fin C.numPatches) (N m : ℕ) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    (Qx Py : NormalFramePatch hdim o)
    {Kx : Set (EuclideanSpace ℝ (Fin (4 * k)))} (hKx : IsCompact Kx)
    (hKx_sub : Kx ⊆ Qx.frameCoord) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ ∈ Set.Ioc (0 : ℝ) T, ∀ s ∈ Set.Ioc (0 : ℝ) T,
      ∀ y ∈ Py.frameSet, ∀ u ∈ Kx, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j
          (fun u' ↦ kernelInFrame Qx Py
            (spatialKernelComp (parametrixTerm C i N τ) (H s)) u' y) u‖ ≤ B * s ^ 2 := by
  classical
  let V := EuclideanSpace ℝ (Fin (4 * k))
  let P := C.patch i
  have hloc : ∀ u₀ ∈ Kx, ∃ W : Set V, IsOpen W ∧ u₀ ∈ W ∧
      ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ τ ∈ Set.Ioc (0 : ℝ) T, ∀ s ∈ Set.Ioc (0 : ℝ) T,
        ∀ y ∈ Py.frameSet, ∀ u ∈ W, ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j
            (fun u' ↦ kernelInFrame Qx Py
              (spatialKernelComp (parametrixTerm C i N τ) (H s)) u' y) u‖ ≤ B₀ * s ^ 2 := by
    intro u₀ hu₀
    by_cases hx₀_base : Qx.chartFromV u₀ ∈ P.baseSet
    · let v₀ := P.chartToV (Qx.chartFromV u₀)
      obtain ⟨L⟩ := exists_localLogInv Qx P (hKx_sub hu₀)
        (P.chartToV_mem_baseCoord hx₀_base)
        (P.chartFromV_chartToV (P.baseSet_subset_frameSet hx₀_base))
      have hcb_sub : Metric.closedBall u₀ L.uRad ⊆ Qx.frameCoord :=
        (Metric.closedBall_subset_ball (by linarith [L.uRad_pos])).trans L.ball_u_subset
      let ηM : M → ℝ := Set.indicator P.frameSet (fun z ↦ L.bump (P.chartToV z))
      let Uhalf : Set M := P.frameSet ∩ P.chartToV ⁻¹' Metric.ball v₀ (L.vRad / 2)
      have hUhalf_open : IsOpen Uhalf :=
        P.contMDiffOn_chartToV.continuousOn.isOpen_inter_preimage P.isOpen_frameSet
          Metric.isOpen_ball
      have hdisj : Disjoint (Qx.chartFromV '' Metric.closedBall u₀ L.uRad) Uhalfᶜ := by
        rw [Set.disjoint_left]
        rintro _ ⟨u, hu, rfl⟩ hnot
        exact hnot ⟨P.baseSet_subset_frameSet (L.diag_mem_ball u hu).1, (L.diag_mem_ball u hu).2⟩
      have hfar_van : ∀ τ ∈ Set.Ioc (0 : ℝ) T, ∀ u ∈ Metric.ball u₀ L.uRad, ∀ z ∉ Uhalfᶜ,
          (1 - ηM z) • parametrixTerm C i N τ (Qx.chartFromV u) z = 0 := fun _ _ _ _ z hz ↦ by
        have hzU : z ∈ Uhalf := not_not.mp hz
        have hb1 : L.bump (P.chartToV z) = 1 := L.bump.one_of_mem_closedBall (by
          rw [L.bump_rIn]; exact Metric.ball_subset_closedBall hzU.2)
        simp [ηM, Set.indicator_of_mem hzU.1, hb1]
      have hw_le : ∀ z, |1 - ηM z| ≤ 1 := fun z ↦ by
        have h0 : 0 ≤ ηM z := by
          by_cases hz : z ∈ P.frameSet
          · simp [ηM, Set.indicator_of_mem hz, L.bump.nonneg]
          · simp [ηM, Set.indicator_of_notMem hz]
        have h1 : ηM z ≤ 1 := by
          by_cases hz : z ∈ P.frameSet
          · simp [ηM, Set.indicator_of_mem hz, L.bump.le_one]
          · simp [ηM, Set.indicator_of_notMem hz]
        rw [abs_le]; constructor <;> linarith
      obtain ⟨Bfar, hBfar_nn, hBfar⟩ :=
        exists_bound_iteratedFDeriv_spatialKernelComp_parametrixTerm_offDiag C i N m hT hH Qx Py
          L.uRad_pos hcb_sub hUhalf_open.isClosed_compl hdisj
          (continuous_const.sub L.continuous_bump_chartToV) hw_le hfar_van
      obtain ⟨Bnear, hBnear_nn, hBnear⟩ :=
        exists_bound_iteratedFDeriv_spatialKernelComp_parametrixTerm_near C i N m hT hH Qx Py L
      refine ⟨Metric.ball u₀ L.uRad, Metric.isOpen_ball, Metric.mem_ball_self L.uRad_pos,
        Bnear + Bfar, add_nonneg hBnear_nn hBfar_nn, fun τ hτ s hs y hy u hu j hj ↦ ?_⟩
      obtain ⟨Fnear, hFnear_cd, hFnear_eq, hFnear_bd⟩ := hBnear τ hτ s hs y hy
      obtain ⟨hFfar_cd, hFfar_bd⟩ := hBfar τ hτ s hs y hy
      let Ffar : V → (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) := fun u' ↦
        ∑ r : Fin C.numPatches,
          ∫ z, Set.indicator (C.patch r).frameSet (fun z ↦
            ((1 - ηM z) * C.pou r z) •
              (kernelInFrame Qx (C.patch r) (parametrixTerm C i N τ) u' z).comp
                (kernelInFrame (C.patch r) Py (H s) ((C.patch r).chartToV z) y)) z
            ∂riemannianVolume 𝓘(ℝ, E) M
      have hEv : (fun u' ↦ kernelInFrame Qx Py
            (spatialKernelComp (parametrixTerm C i N τ) (H s)) u' y) =ᶠ[𝓝 u]
          (Fnear + Ffar) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hu] with u' hu'
        have hu'_fr : u' ∈ Qx.frameCoord := hcb_sub (Metric.ball_subset_closedBall hu')
        have hint := integrable_parametrixTerm_comp_regular C i N hH hτ.1 hs (Qx.chartFromV u') y
        let Lf : FormKernelFiber 𝓘(ℝ, E) (2 * k) (Qx.chartFromV u') y →L[ℝ]
            (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
          LinearMap.toContinuousLinearMap
            { toFun := frameKernelCoord Qx Py (Qx.chartFromV_mem_frameSet hu'_fr) hy
              map_add' := fun X Y ↦ by ext v S; simp [frameKernelCoord_def]
              map_smul' := fun c X ↦ by ext v S; simp [frameKernelCoord_def] }
        have hLf_int := Lf.integrable_comp hint
        have hη_le : ∀ z, ‖ηM z‖ ≤ 1 := fun z ↦ by
          by_cases hz : z ∈ P.frameSet
          · simp [ηM, Set.indicator_of_mem hz, Real.norm_of_nonneg L.bump.nonneg, L.bump.le_one]
          · simp [ηM, Set.indicator_of_notMem hz]
        have h1_int : Integrable (fun z ↦ ηM z •
            frameKernelCoord Qx Py (Qx.chartFromV_mem_frameSet hu'_fr) hy
              ((parametrixTerm C i N τ (Qx.chartFromV u') z).comp (H s z y)))
            (riemannianVolume 𝓘(ℝ, E) M) :=
          hLf_int.norm.mono'
            (L.continuous_bump_chartToV.aestronglyMeasurable.smul hLf_int.aestronglyMeasurable)
            (ae_of_all _ fun z ↦ by
              rw [norm_smul]
              exact mul_le_of_le_one_left (norm_nonneg _) (hη_le z))
        have h2_int : Integrable (fun z ↦ (1 - ηM z) •
            frameKernelCoord Qx Py (Qx.chartFromV_mem_frameSet hu'_fr) hy
              ((parametrixTerm C i N τ (Qx.chartFromV u') z).comp (H s z y)))
            (riemannianVolume 𝓘(ℝ, E) M) :=
          hLf_int.norm.mono'
            ((continuous_const.sub L.continuous_bump_chartToV).aestronglyMeasurable.smul
              hLf_int.aestronglyMeasurable)
            (ae_of_all _ fun z ↦ by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_of_le_one_left (norm_nonneg _) (hw_le z))
        have hFfar_eq : Ffar u' = ∫ z, (1 - ηM z) •
            frameKernelCoord Qx Py (Qx.chartFromV_mem_frameSet hu'_fr) hy
              ((parametrixTerm C i N τ (Qx.chartFromV u') z).comp (H s z y))
            ∂riemannianVolume 𝓘(ℝ, E) M :=
          (frameKernelCoord_weighted_spatialKernelComp_eq_sum C Qx Py hu'_fr hy
            (continuous_const.sub L.continuous_bump_chartToV)
            (fun z ↦ by simpa [Real.norm_eq_abs] using hw_le z) hint).symm
        change kernelInFrame Qx Py
            (spatialKernelComp (parametrixTerm C i N τ) (H s)) u' y = Fnear u' + Ffar u'
        rw [kernelInFrame_of_mem Qx Py _ hu'_fr hy, spatialKernelComp_def,
          frameKernelCoord_integral Qx Py (Qx.chartFromV_mem_frameSet hu'_fr) hy hint,
          hFnear_eq u' hu', hFfar_eq]
        change _ = (∫ z, ηM z • frameKernelCoord Qx Py (Qx.chartFromV_mem_frameSet hu'_fr) hy
            ((parametrixTerm C i N τ (Qx.chartFromV u') z).comp (H s z y))
            ∂riemannianVolume 𝓘(ℝ, E) M) +
          ∫ z, (1 - ηM z) • frameKernelCoord Qx Py (Qx.chartFromV_mem_frameSet hu'_fr) hy
            ((parametrixTerm C i N τ (Qx.chartFromV u') z).comp (H s z y))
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
    · -- Off-diagonal case: `Qx.chartFromV u₀ ∉ P.baseSet`, hence outside `tsupport (C.pou i)`.
      have hx₀_not : Qx.chartFromV u₀ ∉ tsupport (C.pou i) := fun hmem ↦
        hx₀_base (C.tsupport_subset_baseSet i hmem)
      let Ooff : Set V := Qx.frameCoord ∩ Qx.chartFromV ⁻¹' (tsupport (C.pou i))ᶜ
      have hOoff_open : IsOpen Ooff :=
        Qx.contMDiffOn_chartFromV_frameCoord.continuousOn.isOpen_inter_preimage
          Qx.isOpen_frameCoord (isClosed_tsupport _).isOpen_compl
      obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hOoff_open u₀ ⟨hKx_sub hu₀, hx₀_not⟩
      have hcb_sub : Metric.closedBall u₀ (ρ / 2) ⊆ Qx.frameCoord := fun u hu ↦
        (hρ_sub (Metric.closedBall_subset_ball (by linarith) hu)).1
      have hdisj : Disjoint (Qx.chartFromV '' Metric.closedBall u₀ (ρ / 2))
          (tsupport (C.pou i)) := by
        rw [Set.disjoint_left]
        rintro _ ⟨u, hu, rfl⟩ hmem
        exact (hρ_sub (Metric.closedBall_subset_ball (by linarith) hu)).2 hmem
      have hvan : ∀ τ ∈ Set.Ioc (0 : ℝ) T, ∀ u ∈ Metric.ball u₀ (ρ / 2),
          ∀ z ∉ tsupport (C.pou i),
            (1 : ℝ) • parametrixTerm C i N τ (Qx.chartFromV u) z = 0 := fun τ _ u _ z hz ↦ by
        rw [one_smul]
        exact parametrixTerm_eq_zero_of_not_mem_paramSupport C i N τ fun hmem ↦
          hz (C.snd_mem_tsupport_of_mem_paramSupport i hmem)
      obtain ⟨Boff, hBoff_nn, hBoff⟩ :=
        exists_bound_iteratedFDeriv_spatialKernelComp_parametrixTerm_offDiag C i N m hT hH Qx Py
          (by linarith : 0 < ρ / 2) hcb_sub (isClosed_tsupport _) hdisj
          continuous_const (fun _ ↦ by simp) hvan
      refine ⟨Metric.ball u₀ (ρ / 2), Metric.isOpen_ball, Metric.mem_ball_self (by linarith),
        Boff, hBoff_nn, fun τ hτ s hs y hy u hu j hj ↦ ?_⟩
      obtain ⟨_, hbd⟩ := hBoff τ hτ s hs y hy
      have hEv : (fun u' ↦ kernelInFrame Qx Py
            (spatialKernelComp (parametrixTerm C i N τ) (H s)) u' y) =ᶠ[𝓝 u]
          (fun u' ↦ ∑ r : Fin C.numPatches,
            ∫ z, Set.indicator (C.patch r).frameSet (fun z ↦
              ((1 : ℝ) * C.pou r z) •
                (kernelInFrame Qx (C.patch r) (parametrixTerm C i N τ) u' z).comp
                  (kernelInFrame (C.patch r) Py (H s) ((C.patch r).chartToV z) y)) z
              ∂riemannianVolume 𝓘(ℝ, E) M) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hu] with u' hu'
        have hu'_fr := hcb_sub (Metric.ball_subset_closedBall hu')
        simpa only [one_mul] using kernelInFrame_spatialKernelComp_eq_sum C Qx Py hu'_fr hy
          (integrable_parametrixTerm_comp_regular C i N hH hτ.1 hs (Qx.chartFromV u') y)
      rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hEv j).eq_of_nhds]
      exact hbd u hu j hj
  have hloc' : ∀ x : Kx, ∃ W : Set V, IsOpen W ∧ x.1 ∈ W ∧
      ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ τ ∈ Set.Ioc (0 : ℝ) T, ∀ s ∈ Set.Ioc (0 : ℝ) T,
        ∀ y ∈ Py.frameSet, ∀ u ∈ W, ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j
            (fun u' ↦ kernelInFrame Qx Py
              (spatialKernelComp (parametrixTerm C i N τ) (H s)) u' y) u‖ ≤ B₀ * s ^ 2 :=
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

/-- Uniform-in-`τ ∈ (0, T]` `C^m` `O(s²)` bound for `spatialKernelComp (parametrix C N τ) (H s)`. -/
theorem exists_bound_iteratedFDeriv_spatialKernelComp_parametrix
    (C : NormalFrameCover hdim o) (N m : ℕ) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    (Qx Py : NormalFramePatch hdim o)
    {Kx : Set (EuclideanSpace ℝ (Fin (4 * k)))} (hKx : IsCompact Kx)
    (hKx_sub : Kx ⊆ Qx.frameCoord) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ ∈ Set.Ioc (0 : ℝ) T, ∀ s ∈ Set.Ioc (0 : ℝ) T,
      ∀ y ∈ Py.frameSet, ∀ u ∈ Kx, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j
          (fun u' ↦ kernelInFrame Qx Py
            (spatialKernelComp (parametrix C N τ) (H s)) u' y) u‖ ≤ B * s ^ 2 := by
  have hterm : ∀ i : Fin C.numPatches, ∃ B_i : ℝ, 0 ≤ B_i ∧
      ∀ τ ∈ Set.Ioc (0 : ℝ) T, ∀ s ∈ Set.Ioc (0 : ℝ) T, ∀ y ∈ Py.frameSet, ∀ u ∈ Kx, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j
          (fun u' ↦ kernelInFrame Qx Py
            (spatialKernelComp (parametrixTerm C i N τ) (H s)) u' y) u‖ ≤ B_i * s ^ 2 := fun i ↦
    exists_bound_iteratedFDeriv_spatialKernelComp_parametrixTerm C i N m hT hH Qx Py hKx hKx_sub
  choose B_i hBi_nn hBi_le using hterm
  refine ⟨∑ i : Fin C.numPatches, B_i i, Finset.sum_nonneg fun i _ ↦ hBi_nn i,
    fun τ hτ s hs y hy u hu j hj ↦ ?_⟩
  have hEv : (fun u' ↦ kernelInFrame Qx Py
        (spatialKernelComp (parametrix C N τ) (H s)) u' y) =ᶠ[𝓝 u]
      (fun u' ↦ ∑ i : Fin C.numPatches,
        kernelInFrame Qx Py (spatialKernelComp (parametrixTerm C i N τ) (H s)) u' y) := by
    filter_upwards [Qx.isOpen_frameCoord.mem_nhds (hKx_sub hu)] with u' hu'
    have hsum : spatialKernelComp (parametrix C N τ) (H s) =
        fun x' y' ↦ ∑ i : Fin C.numPatches,
          spatialKernelComp (parametrixTerm C i N τ) (H s) x' y' :=
      funext fun x' ↦ funext fun y' ↦ by
        have hp : parametrix C N τ = fun a b ↦ ∑ i : Fin C.numPatches,
            parametrixTerm C i N τ a b :=
          funext fun a ↦ funext fun b ↦ parametrix_def C N τ a b
        rw [hp]
        exact spatialKernelComp_sum_left Finset.univ (fun i ↦ parametrixTerm C i N τ) (H s)
          fun i _ ↦ integrable_parametrixTerm_comp_regular C i N hH hτ.1 hs x' y'
    rw [hsum, kernelInFrame_sum]
  have hcd_i : ∀ i : Fin C.numPatches, ContDiffAt ℝ (j : WithTop ℕ∞)
      (fun u' ↦ kernelInFrame Qx Py
        (spatialKernelComp (parametrixTerm C i N τ) (H s)) u' y) u := fun i ↦ by
    have hcd := (contDiffOn_kernelInFrame_spatialKernelComp_of_joint C
      (fun P₁ P₂ ↦ contDiffOn_kernelInFrame_parametrixTerm_joint C i N P₁ P₂) hH Qx Py hs hy).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun u' hu' ↦ ⟨hτ.1, hu'⟩
    exact (hcd.contDiffAt (Qx.isOpen_frameCoord.mem_nhds (hKx_sub hu))).of_le
      (by norm_cast; exact le_top)
  rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hEv j).eq_of_nhds,
    iteratedFDeriv_fun_sum_apply fun i _ ↦ hcd_i i]
  calc ‖∑ i : Fin C.numPatches, iteratedFDeriv ℝ j
          (fun u' ↦ kernelInFrame Qx Py
            (spatialKernelComp (parametrixTerm C i N τ) (H s)) u' y) u‖
      ≤ ∑ i : Fin C.numPatches, ‖iteratedFDeriv ℝ j
          (fun u' ↦ kernelInFrame Qx Py
            (spatialKernelComp (parametrixTerm C i N τ) (H s)) u' y) u‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin C.numPatches, B_i i * s ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hBi_le i τ hτ s hs y hy u hu j hj
    _ = (∑ i : Fin C.numPatches, B_i i) * s ^ 2 := (Finset.sum_mul _ _ _).symm

end SpatialParametrixBounds

end TauCeti

end
