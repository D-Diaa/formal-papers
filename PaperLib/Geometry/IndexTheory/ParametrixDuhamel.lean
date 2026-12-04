/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpatialDuhamel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact Duhamel Heat Equation for Parametrix Volterra Convolutions

Establishes the exact time-derivative and rough Hodge Laplacian identity for the `ε`-truncated
and full Volterra convolutions of the order-`N` heat parametrix `parametrix C N` with any
`(T, m)`-regular kernel family `H` (`2 ≤ m`, `2 * k ≤ N`, `4 ≤ 2 * (N - 2 * k)`).

Main results:
- `TauCeti.hasDerivAt_formKernelConvTrunc_parametrix_add_roughMidLaplacian`: exact heat equation
  for the `ε`-truncated Volterra convolution `formKernelConvTrunc ε (parametrix C N) H`.
- `TauCeti.hasDerivAt_formKernelConv_parametrix_add_roughMidLaplacian`: exact Duhamel PDE
  `(∂_t + Δ_x) (parametrix C N ⋆ H) = H + parametrixRemainder C N ⋆ H` on `Set.Ioo 0 T`.
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators Nat

namespace TauCeti

open PaperLib (IsRegularKernelFamily NormalFramePatch
  aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable
  formKernelConv formKernelConvTrunc formKernelConvTrunc_apply formKernelConvTrunc_def
  formKernelConv_sub_formKernelConvTrunc integrable_parametrix_comp_regular
  isRegularKernelFamily_parametrixRemainder kernelInFrame_integral spatialKernelComp
  spatialKernelComp_apply)

/-! ### 4. Exact heat equation for `formKernelConvTrunc ε (parametrix C N) H` -/

section TruncatedHeatEq

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
private theorem exists_frameSet_pair (C : NormalFrameCover hdim o) (x y : M) :
    ∃ Qx Py : NormalFramePatch hdim o, x ∈ Qx.frameSet ∧ y ∈ Py.frameSet := by
  obtain ⟨ix, hix⟩ := C.exists_mem_support x
  obtain ⟨iy, hiy⟩ := C.exists_mem_support y
  exact ⟨C.patch ix, C.patch iy,
    (C.patch ix).baseSet_subset_frameSet (C.support_subset_baseSet ix hix),
    (C.patch iy).baseSet_subset_frameSet (C.support_subset_baseSet iy hiy)⟩

/-- Commuting `roughMidLaplacian` inside the time integral for `formKernelConvTrunc`. -/
private theorem roughMidLaplacian_formKernelConvTrunc_parametrix_eq (hk : 1 ≤ k)
    (C : NormalFrameCover hdim o) {N m : ℕ} (hm : 2 ≤ m) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    {ε t₀ : ℝ} (hε : 0 < ε) (ht₀ : t₀ ∈ Set.Ioo ε T) (x y : M)
    (v_y : TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    roughMidLaplacian hk o
      (fun z ↦ formKernelConvTrunc ε (parametrix C N) H t₀ z y v_y) x =
      ∫ s in Set.Ioo (0 : ℝ) (t₀ - ε),
        roughMidLaplacian hk o
          (fun z ↦ spatialKernelComp (parametrix C N (t₀ - s)) (H s) z y v_y) x := by
  obtain ⟨Qx, Py, hx, hy⟩ := exists_frameSet_pair C x y
  let u₀ := Qx.chartToV x
  have hu₀ : u₀ ∈ Qx.frameCoord := Qx.chartToV_mem_frameCoord hx
  have ht₀T : t₀ ∈ Set.Ioc (0 : ℝ) T := ⟨hε.trans ht₀.1, ht₀.2.le⟩
  obtain ⟨B_comp, hBcomp_nn, hBcomp⟩ := exists_bound_iteratedFDeriv_spatialKernelComp_parametrix
    C N m hT hH Qx Py isCompact_singleton (Set.singleton_subset_iff.mpr hu₀)
  have hfun_eq : (fun z ↦ formKernelConvTrunc ε (parametrix C N) H t₀ z y v_y) =
      fun z ↦ ∫ s in Set.Ioo (0 : ℝ) (t₀ - ε),
        spatialKernelComp (parametrix C N (t₀ - s)) (H s) z y v_y :=
    funext fun z ↦ formKernelConvTrunc_apply
      (integrableOn_spatialKernelComp_parametrix C N hT hH ht₀T (a := 0) (b := t₀ - ε)
        le_rfl (by linarith) z y) v_y
  rw [hfun_eq]
  let V := EuclideanSpace ℝ (Fin (4 * k))
  let W := ExteriorSpace (4 * k)
  let w_y : W := formToExt (Py.frameBasisAt hy) (2 * k) v_y
  let ev : (W →L[ℝ] W) →L[ℝ] W := ContinuousLinearMap.apply ℝ W w_y
  let μ := volume.restrict (Set.Ioo (0 : ℝ) (t₀ - ε))
  have hpc : ∀ (j : ℕ) (T : V [×j]→L[ℝ] (W →L[ℝ] W)),
      postCompMultilinearCLM ev j T = ev.compContinuousMultilinearMap T :=
    fun j T ↦ by ext m; simp
  have hK_int : ∀ j ≤ 2, Integrable (fun s ↦ iteratedFDeriv ℝ j
        (fun u' ↦ kernelInFrame Qx Py
          (spatialKernelComp (parametrix C N (t₀ - s)) (H s)) u' y) u₀) μ := fun j hj ↦ by
    have hmeas_j : AEStronglyMeasurable
        (fun s ↦ iteratedFDeriv ℝ j
          (fun u' ↦ kernelInFrame Qx Py
            (spatialKernelComp (parametrix C N (t₀ - s)) (H s)) u' y) u₀) μ := by
      have hcont0 : ∀ u' ∈ Qx.frameCoord, AEStronglyMeasurable
          (fun s ↦ kernelInFrame Qx Py
            (spatialKernelComp (parametrix C N (t₀ - s)) (H s)) u' y) μ := fun u' hu' ↦ by
        have hjoint := continuousOn_kernelInFrame_spatialKernelComp_parametrix_joint C N hH Qx Py
        let gmap : ℝ → ℝ × ℝ × V × V := fun s ↦ (t₀ - s, s, u', Py.chartToV y)
        have hg : Continuous gmap :=
          (continuous_const.sub continuous_id).prodMk
            (continuous_id.prodMk (continuous_const.prodMk continuous_const))
        have hmaps : Set.MapsTo gmap (Set.Ioo (0 : ℝ) (t₀ - ε))
            (Set.Ioi (0 : ℝ) ×ˢ Set.Ioc (0 : ℝ) T ×ˢ Qx.frameCoord ×ˢ Py.frameCoord) :=
          fun s hs ↦ ⟨Set.mem_Ioi.mpr (by linarith [hs.2]),
            ⟨hs.1, by linarith [hs.2, ht₀.2]⟩, hu', Py.chartToV_mem_frameCoord hy⟩
        exact ((hjoint.comp hg.continuousOn hmaps).congr fun s _ ↦ by
          simp only [Function.comp_apply, gmap, Py.chartFromV_chartToV hy]).aestronglyMeasurable
            measurableSet_Ioo
      have hdiff_s : ∀ᵐ s ∂μ, ContDiffOn ℝ (j : WithTop ℕ∞)
          (fun u' ↦ kernelInFrame Qx Py
            (spatialKernelComp (parametrix C N (t₀ - s)) (H s)) u' y) Qx.frameCoord := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact ((contDiffOn_kernelInFrame_spatialKernelComp_parametrix C N hH Qx Py
          ⟨hs.1, by linarith [hs.2, ht₀.2]⟩ hy).comp (contDiffOn_const.prodMk contDiffOn_id)
          fun _ hu' ↦ ⟨Set.mem_Ioi.mpr (by linarith [hs.2]), hu'⟩).of_le (by simp)
      exact aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable Qx.isOpen_frameCoord
        hcont0 hdiff_s j le_rfl u₀ hu₀
    refine (integrableOn_const (C := B_comp * T ^ 2) (by simp [Real.volume_Ioo])).mono'
      hmeas_j ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsT : s ∈ Set.Ioc (0 : ℝ) T := ⟨hs.1, by linarith [hs.2, ht₀.2]⟩
    have hts : t₀ - s ∈ Set.Ioc (0 : ℝ) T := ⟨by linarith [hs.2], by linarith [hs.1, ht₀.2]⟩
    exact (hBcomp (t₀ - s) hts s hsT y hy u₀ rfl j (hj.trans hm)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsT.1.le hsT.2 2) hBcomp_nn)
  have hg_eq : ∀ s ∈ Set.Ioo (0 : ℝ) (t₀ - ε),
      (fun u ↦ formToExtFrame Qx.frame (2 * k)
        (fun z ↦ spatialKernelComp (parametrix C N (t₀ - s)) (H s) z y v_y)
        (Qx.chartFromV u)) =ᶠ[𝓝 u₀]
        ev ∘ (fun u ↦ kernelInFrame Qx Py
          (spatialKernelComp (parametrix C N (t₀ - s)) (H s)) u y) := fun s _ ↦ by
    filter_upwards [Qx.isOpen_frameCoord.mem_nhds hu₀] with u hu
    exact formToExtFrame_kernel_apply_eq Qx Py _ hu hy v_y
  have hder_pt : ∀ (j : ℕ), ∀ s ∈ Set.Ioo (0 : ℝ) (t₀ - ε),
      postCompMultilinearCLM ev j (iteratedFDeriv ℝ j
        (fun u' ↦ kernelInFrame Qx Py
          (spatialKernelComp (parametrix C N (t₀ - s)) (H s)) u' y) u₀) =
      iteratedFDeriv ℝ j (formToExtFrame Qx.frame (2 * k)
        (fun z ↦ spatialKernelComp (parametrix C N (t₀ - s)) (H s) z y v_y) ∘
        Qx.chartFromV) u₀ := fun j s hs ↦ by
    have hcd_s : ContDiffAt ℝ ∞
        (fun u' ↦ kernelInFrame Qx Py
          (spatialKernelComp (parametrix C N (t₀ - s)) (H s)) u' y) u₀ :=
      ((contDiffOn_kernelInFrame_spatialKernelComp_parametrix C N hH Qx Py
        ⟨hs.1, by linarith [hs.2, ht₀.2]⟩ hy).comp (contDiffOn_const.prodMk contDiffOn_id)
        fun _ hu' ↦ ⟨Set.mem_Ioi.mpr (by linarith [hs.2]), hu'⟩).contDiffAt
        (Qx.isOpen_frameCoord.mem_nhds hu₀)
    rw [hpc j, ← ev.iteratedFDeriv_comp_left hcd_s (by simp : (j : WithTop ℕ∞) ≤ ∞),
      ← (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) (hg_eq s hs) j).eq_of_nhds]
    rfl
  have hder_ext : ∀ j ≤ 2,
      iteratedFDeriv ℝ j (fun u ↦ ∫ s in Set.Ioo (0 : ℝ) (t₀ - ε),
        formToExtFrame Qx.frame (2 * k)
          (fun z ↦ spatialKernelComp (parametrix C N (t₀ - s)) (H s) z y v_y)
          (Qx.chartFromV u)) u₀ =
      ∫ s in Set.Ioo (0 : ℝ) (t₀ - ε),
        iteratedFDeriv ℝ j (formToExtFrame Qx.frame (2 * k)
          (fun z ↦ spatialKernelComp (parametrix C N (t₀ - s)) (H s) z y v_y) ∘
          Qx.chartFromV) u₀ := fun j hj ↦ by
    have hEv_int : (fun u ↦ ∫ s in Set.Ioo (0 : ℝ) (t₀ - ε),
          formToExtFrame Qx.frame (2 * k)
            (fun z ↦ spatialKernelComp (parametrix C N (t₀ - s)) (H s) z y v_y)
            (Qx.chartFromV u)) =ᶠ[𝓝 u₀]
        ev ∘ (fun u ↦ kernelInFrame Qx Py
          (formKernelConvTrunc ε (parametrix C N) H t₀) u y) := by
      filter_upwards [Qx.isOpen_frameCoord.mem_nhds hu₀] with u hu
      have hfun : formKernelConvTrunc ε (parametrix C N) H t₀ = fun x' y' ↦
          ∫ s in Set.Ioo (0 : ℝ) (t₀ - ε),
            spatialKernelComp (parametrix C N (t₀ - s)) (H s) x' y' :=
        funext fun x' ↦ funext fun y' ↦ formKernelConvTrunc_def _ _ _ _ _ _
      have hint_u := integrableOn_spatialKernelComp_parametrix C N hT hH ht₀T
        (a := 0) (b := t₀ - ε) le_rfl (by linarith) (Qx.chartFromV u) y
      dsimp only [Function.comp_apply, ev]
      rw [hfun, kernelInFrame_integral Qx Py hu hy hint_u, ← ev.integral_comp_comm]
      · refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
        exact formToExtFrame_kernel_apply_eq Qx Py _ hu hy v_y
      · let hL : FormKernelFiber 𝓘(ℝ, E) (2 * k) (Qx.chartFromV u) y →L[ℝ] (W →L[ℝ] W) :=
          LinearMap.toContinuousLinearMap
            { toFun := frameKernelCoord Qx Py (Qx.chartFromV_mem_frameSet hu) hy
              map_add' := fun _ _ ↦ by ext v S; simp [frameKernelCoord_def]
              map_smul' := fun _ _ ↦ by ext v S; simp [frameKernelCoord_def] }
        refine (hL.integrable_comp hint_u).congr (ae_of_all _ fun s ↦ ?_)
        exact (kernelInFrame_of_mem Qx Py _ hu hy).symm
    have hcd_trunc : ContDiffAt ℝ (m : WithTop ℕ∞)
        (fun u ↦ kernelInFrame Qx Py
          (formKernelConvTrunc ε (parametrix C N) H t₀) u y) u₀ :=
      (contDiffOn_kernelInFrame_formKernelConvTrunc_parametrix C N m hT hH Qx Py
        hε.le ht₀T hy).contDiffAt (Qx.isOpen_frameCoord.mem_nhds hu₀)
    rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hEv_int j).eq_of_nhds,
      ev.iteratedFDeriv_comp_left hcd_trunc (by exact_mod_cast hj.trans hm),
      iteratedFDeriv_kernelInFrame_formKernelConvTrunc_parametrix C N m hT hH Qx Py
        hε.le ht₀T hy hu₀ (hj.trans hm),
      ← hpc j, ← (postCompMultilinearCLM ev j).integral_comp_comm (hK_int j hj)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hder_pt j s hs
  have hint_ext : ∀ j ≤ 2, Integrable
      (fun s ↦ iteratedFDeriv ℝ j (formToExtFrame Qx.frame (2 * k)
        (fun z ↦ spatialKernelComp (parametrix C N (t₀ - s)) (H s) z y v_y) ∘
        Qx.chartFromV) u₀) μ := fun j hj ↦ by
    refine ((postCompMultilinearCLM ev j).integrable_comp (hK_int j hj)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hder_pt j s hs
  have hsm_trunc : IsSmoothForm 𝓘(ℝ, E) 2
      (fun z ↦ formKernelConvTrunc ε (parametrix C N) H t₀ z y v_y) :=
    (isSmoothForm_formKernelConvTrunc_parametrix C N m hT hH hε.le ht₀T y v_y).of_le
      (by exact_mod_cast hm)
  refine PaperLib.roughMidLaplacian_integral_eq hk Qx hx
    (fun x' _ ↦ (ContinuousLinearMap.apply ℝ _ v_y).integrable_comp
      (integrableOn_spatialKernelComp_parametrix C N hT hH ht₀T
        (a := 0) (b := t₀ - ε) le_rfl (by linarith) x' y))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact (isSmoothForm_spatialKernelComp_parametrix C N hH
        (by linarith [hs.2]) ⟨hs.1, by linarith [hs.2, ht₀.2]⟩ y v_y).of_le (by simp))
    (by rwa [hfun_eq] at hsm_trunc)
    ?_ ?_ ?_
    (fderiv_integral_of_iteratedFDeriv_eq (hder_ext 1 (by omega)) (hint_ext 1 (by omega)))
    (fderiv_fderiv_integral_of_iteratedFDeriv_eq (hder_ext 2 le_rfl) (hint_ext 2 le_rfl))
  · let e0 := (continuousMultilinearCurryFin0 ℝ V W).toContinuousLinearEquiv.toContinuousLinearMap
    refine (e0.integrable_comp (hint_ext 0 (by omega))).congr (ae_of_all _ fun s ↦ ?_)
    simp [e0, u₀, Qx.chartFromV_chartToV hx]
  · refine ((curry1CLM V W).integrable_comp (hint_ext 1 (by omega))).congr
      (ae_of_all _ fun s ↦ curry1CLM_iteratedFDeriv _ u₀)
  · refine ((curry2CLM V W).integrable_comp (hint_ext 2 le_rfl)).congr
      (ae_of_all _ fun s ↦ curry2CLM_iteratedFDeriv _ u₀)

/-- **Exact heat equation for `ε`-truncated Volterra convolution**:
for `0 < ε < t₀ < T`, `2 ≤ m`, `2 * k ≤ N`, `4 ≤ 2 * (N - 2 * k)`, and `(T, m)`-regular `H`:
`∂_t (k_N ⋆_ε H) + Δ_x (k_N ⋆_ε H) = (k_N ε ∘_M H (t₀ - ε)) + (r_N ⋆_ε H)`. -/
theorem hasDerivAt_formKernelConvTrunc_parametrix_add_roughMidLaplacian (hk : 1 ≤ k)
    (C : NormalFrameCover hdim o) {N m : ℕ} (hm : 2 ≤ m)
    (hN : 2 * k ≤ N) (hN4 : 4 ≤ 2 * (N - 2 * k))
    {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    {ε t₀ : ℝ} (hε : 0 < ε) (ht₀ : t₀ ∈ Set.Ioo ε T) (x y : M)
    (v_y : TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    HasDerivAt
      (fun t ↦ formKernelConvTrunc ε (parametrix C N) H t x y v_y)
      (spatialKernelComp (parametrix C N ε) (H (t₀ - ε)) x y v_y +
        formKernelConvTrunc ε (parametrixRemainder C N) H t₀ x y v_y -
        roughMidLaplacian hk o
          (fun z ↦ formKernelConvTrunc ε (parametrix C N) H t₀ z y v_y) x) t₀ := by
  have hR : IsRegularKernelFamily hdim o T 0 2 (parametrixRemainder C N) :=
    isRegularKernelFamily_parametrixRemainder C hN hN4 hT
  obtain ⟨Qx, Py, hx, hy⟩ := exists_frameSet_pair C x y
  let u₀ := Qx.chartToV x
  have hu₀ : u₀ ∈ Qx.frameCoord := Qx.chartToV_mem_frameCoord hx
  let δ : ℝ := min (ε / 4) (min ((t₀ - ε) / 2) ((T - t₀) / 2))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith [ht₀.1]) (by linarith [ht₀.2]))
  have hδ_ε : δ ≤ ε / 4 := min_le_left _ _
  have hδ_b : δ ≤ (t₀ - ε) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_T : δ ≤ (T - t₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hb₀_δ : δ < t₀ - ε := by linarith [ht₀.1, hδ_b]
  let F : ℝ → ℝ → (TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ) := fun t s ↦
    spatialKernelComp (parametrix C N (t - s)) (H s) x y v_y
  let F' : ℝ → ℝ → (TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ) := fun t s ↦
    spatialKernelComp (parametrixRemainder C N (t - s)) (H s) x y v_y -
      roughMidLaplacian hk o
        (fun z ↦ spatialKernelComp (parametrix C N (t - s)) (H s) z y v_y) x
  -- Uniform bound on `‖F' t s‖` over `(t₀ - δ, t₀ + δ) × (0, t₀ - ε + δ)`
  obtain ⟨BR, hBR_nn, hBR⟩ := hR.exists_bound_hsNorm C
  obtain ⟨BH, hBH_nn, hBH⟩ := hH.exists_bound_hsNorm C
  obtain ⟨c_op, hc_nn, hc_le⟩ := exists_opNorm_le_mul_formKernelHSNorm C x y
  obtain ⟨C_lap, hClap_nn, hClap⟩ :=
    exists_bound_roughMidLaplacian_of_iteratedFDeriv hk Qx Py hx hy v_y
  obtain ⟨B_comp, hBcomp_nn, hBcomp⟩ := exists_bound_iteratedFDeriv_spatialKernelComp_parametrix
    C N m hT hH Qx Py isCompact_singleton (Set.singleton_subset_iff.mpr hu₀)
  let volM := (riemannianVolume 𝓘(ℝ, E) M).real Set.univ
  let M_bd : ℝ := c_op * (volM * (BR * T ^ 2 * (BH * T ^ 2))) * ‖v_y‖ +
    C_lap * (3 * (B_comp * T ^ 2))
  have hM_nn : 0 ≤ M_bd := add_nonneg
    (mul_nonneg (mul_nonneg hc_nn (mul_nonneg ENNReal.toReal_nonneg (by positivity)))
      (norm_nonneg _))
    (mul_nonneg hClap_nn (by positivity))
  have hmem_rect : ∀ s ∈ Set.Ioo (0 : ℝ) (t₀ - ε + δ), ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
      t - s ∈ Set.Ioc (0 : ℝ) T ∧ s ∈ Set.Ioc (0 : ℝ) T := fun s hs t ht ↦
    ⟨⟨by linarith [ht.1, hs.2, hδ_ε], by linarith [ht.2, hs.1, hδ_T]⟩,
      ⟨hs.1, by linarith [hs.2, hδ_ε, ht₀.2]⟩⟩
  have hdiff_F : ∀ s ∈ Set.Ioo (0 : ℝ) (t₀ - ε + δ), ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
      HasDerivAt (fun τ ↦ F τ s) (F' t s) t := fun s hs t ht ↦ by
    obtain ⟨hts, hsT⟩ := hmem_rect s hs t ht
    have hd := hasDerivAt_spatialKernelComp_parametrix_add_roughMidLaplacian
      hk C N hH hts.1 hsT x y v_y
    have hshift : HasDerivAt (fun τ : ℝ ↦ τ - s) (1 : ℝ) t := (hasDerivAt_id t).sub_const s
    simpa [F, F', Function.comp_def, one_smul] using hd.scomp t hshift
  have hbound_F' : ∀ s ∈ Set.Ioo (0 : ℝ) (t₀ - ε + δ), ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
      ‖F' t s‖ ≤ M_bd := fun s hs t ht ↦ by
    obtain ⟨hts, hsT⟩ := hmem_rect s hs t ht
    have h1 : ‖spatialKernelComp (parametrixRemainder C N (t - s)) (H s) x y v_y‖ ≤
        c_op * (volM * (BR * T ^ 2 * (BH * T ^ 2))) * ‖v_y‖ := by
      calc ‖spatialKernelComp (parametrixRemainder C N (t - s)) (H s) x y v_y‖
          ≤ ‖spatialKernelComp (parametrixRemainder C N (t - s)) (H s) x y‖ * ‖v_y‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (c_op * formKernelHSNorm (spatialKernelComp (parametrixRemainder C N (t - s))
              (H s) x y)) * ‖v_y‖ :=
            mul_le_mul_of_nonneg_right (hc_le _) (norm_nonneg _)
        _ ≤ (c_op * (volM * (BR * T ^ 2 * (BH * T ^ 2)))) * ‖v_y‖ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc_nn) (norm_nonneg _)
            exact formKernelHSNorm_spatialKernelComp_le C hR hH hts hsT
              (by positivity) (by positivity)
              (fun a b' ↦ (hBR (t - s) hts a b').trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hts.1.le hts.2 2) hBR_nn))
              (fun a b' ↦ (hBH s hsT a b').trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsT.1.le hsT.2 2) hBH_nn)) x y
    have hcd_k : ContDiffAt ℝ 2 (fun u ↦ kernelInFrame Qx Py
        (spatialKernelComp (parametrix C N (t - s)) (H s)) u y) u₀ :=
      (((contDiffOn_kernelInFrame_spatialKernelComp_parametrix C N hH Qx Py hsT hy).comp
        (contDiffOn_const.prodMk contDiffOn_id) fun _ hu ↦ ⟨hts.1, hu⟩).contDiffAt
        (Qx.isOpen_frameCoord.mem_nhds hu₀)).of_le (by simp)
    have hsm_k := (isSmoothForm_spatialKernelComp_parametrix C N hH hts.1 hsT y v_y).of_le
      (by simp : (2 : WithTop ℕ∞) ≤ ∞)
    have hj_le : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fun u ↦ kernelInFrame Qx Py
        (spatialKernelComp (parametrix C N (t - s)) (H s)) u y) u₀‖ ≤ B_comp * T ^ 2 :=
      fun j hj ↦ (hBcomp (t - s) hts s hsT y hy u₀ rfl j (hj.trans hm)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsT.1.le hsT.2 2) hBcomp_nn)
    have h2 : ‖roughMidLaplacian hk o (fun z ↦ spatialKernelComp (parametrix C N (t - s))
          (H s) z y v_y) x‖ ≤ C_lap * (3 * (B_comp * T ^ 2)) :=
      (hClap _ hsm_k hcd_k).trans (mul_le_mul_of_nonneg_left
        (by linarith [hj_le 0 (by omega), hj_le 1 (by omega), hj_le 2 le_rfl]) hClap_nn)
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hF_cont_t₀ : ContinuousOn (F t₀) (Set.Ioo (0 : ℝ) (t₀ - ε + δ)) := by
    have ht₀T : t₀ ∈ Set.Ioc (0 : ℝ) T := ⟨hε.trans ht₀.1, ht₀.2.le⟩
    have hc := (ContinuousLinearMap.apply ℝ _ v_y).continuous.comp_continuousOn
      (continuousOn_spatialKernelComp_parametrix_s C N hH ht₀T x y)
    exact hc.mono (Set.Ioo_subset_Ioo_right (by linarith [hδ_ε]))
  have hF_int : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
      IntegrableOn (F t) (Set.Ioo (0 : ℝ) (t₀ - ε + δ)) := fun t ht ↦ by
    have htT : t ∈ Set.Ioc (0 : ℝ) T :=
      ⟨by linarith [ht.1, ht₀.1, hδ_b, hε], by linarith [ht.2, hδ_T]⟩
    have hle : t₀ - ε + δ ≤ t := by linarith [ht.1, hδ_ε]
    exact (ContinuousLinearMap.apply ℝ _ v_y).integrable_comp
      (integrableOn_spatialKernelComp_parametrix C N hT hH htT
        (a := 0) (b := t₀ - ε + δ) le_rfl hle x y)
  obtain ⟨hF'_int, hleib⟩ := hasDerivAt_setIntegral_Ioo_sub_right
    hδ_pos hb₀_δ hM_nn hF_cont_t₀ hF_int hdiff_F hbound_F'
  have ht₀T : t₀ ∈ Set.Ioc (0 : ℝ) T := ⟨hε.trans ht₀.1, ht₀.2.le⟩
  have hEv_lhs : (fun t ↦ formKernelConvTrunc ε (parametrix C N) H t x y v_y) =ᶠ[𝓝 t₀]
      fun t ↦ ∫ s in Set.Ioo (0 : ℝ) (t - ε), F t s := by
    filter_upwards [Ioo_mem_nhds (by linarith [hδ_pos] : t₀ - δ < t₀)
      (by linarith [hδ_pos] : t₀ < t₀ + δ)] with t ht
    have htT : t ∈ Set.Ioc (0 : ℝ) T :=
      ⟨by linarith [ht.1, ht₀.1, hδ_b, hε], by linarith [ht.2, hδ_T]⟩
    exact formKernelConvTrunc_apply
      (integrableOn_spatialKernelComp_parametrix C N hT hH htT
        (a := 0) (b := t - ε) le_rfl (by linarith) x y) v_y
  have hlap_comm := roughMidLaplacian_formKernelConvTrunc_parametrix_eq hk C (N := N) hm hT hH hε
    ht₀ x y v_y
  have hrem_int : IntegrableOn
      (fun s ↦ spatialKernelComp (parametrixRemainder C N (t₀ - s)) (H s) x y v_y)
      (Set.Ioo (0 : ℝ) (t₀ - ε)) :=
    (ContinuousLinearMap.apply ℝ (TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ)
      v_y).integrable_comp (integrableOn_spatialKernelComp_regular C hT hR hH ht₀T
        (a := 0) (b := t₀ - ε) le_rfl (by linarith) x y)
  have hlap_int : IntegrableOn
      (fun s ↦ roughMidLaplacian hk o
        (fun z ↦ spatialKernelComp (parametrix C N (t₀ - s)) (H s) z y v_y) x)
      (Set.Ioo (0 : ℝ) (t₀ - ε)) := by
    have hEq : (fun s ↦ roughMidLaplacian hk o
          (fun z ↦ spatialKernelComp (parametrix C N (t₀ - s)) (H s) z y v_y) x) =
        fun s ↦ spatialKernelComp (parametrixRemainder C N (t₀ - s)) (H s) x y v_y - F' t₀ s :=
      funext fun s ↦ by dsimp only [F']; abel
    rw [hEq]
    exact hrem_int.sub hF'_int
  have hF'_split : (∫ s in Set.Ioo (0 : ℝ) (t₀ - ε), F' t₀ s) =
      formKernelConvTrunc ε (parametrixRemainder C N) H t₀ x y v_y -
        roughMidLaplacian hk o
          (fun z ↦ formKernelConvTrunc ε (parametrix C N) H t₀ z y v_y) x := by
    rw [formKernelConvTrunc_apply
      (integrableOn_spatialKernelComp_regular C hT hR hH ht₀T
        (a := 0) (b := t₀ - ε) le_rfl (by linarith) x y) v_y,
      hlap_comm, ← integral_sub hrem_int hlap_int]
  have hfinal := hleib.congr_of_eventuallyEq hEv_lhs
  rw [hF'_split] at hfinal
  have hval_rhs : F t₀ (t₀ - ε) = spatialKernelComp (parametrix C N ε) (H (t₀ - ε)) x y v_y := by
    dsimp only [F]; ring_nf
  rw [hval_rhs] at hfinal
  convert hfinal using 1
  abel

end TruncatedHeatEq

/-! ### 5. Exact Duhamel PDE for `formKernelConv (parametrix C N) H` -/

section ExactDuhamel

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

/-- Continuity in `t ∈ (ε, T]` of `formKernelConvTrunc ε A H t x y v_y` for regular `A, H`. -/
private theorem continuousOn_formKernelConvTrunc_regular_t
    (C : NormalFrameCover hdim o) {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) {m₁ m₂ : ℕ}
    {A H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hA : IsRegularKernelFamily hdim o T m₁ 2 A)
    (hH : IsRegularKernelFamily hdim o T m₂ 2 H)
    (x y : M) (v_y : TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    ContinuousOn (fun t ↦ formKernelConvTrunc ε A H t x y v_y) (Set.Ioc ε T) := by
  obtain ⟨Qx, Py, hx, hy⟩ := exists_frameSet_pair C x y
  obtain ⟨BA, hBA_nn, hBA⟩ := hA.exists_bound_hsNorm C
  obtain ⟨BH, hBH_nn, hBH⟩ := hH.exists_bound_hsNorm C
  obtain ⟨c_op, hc_nn, hc_le⟩ := exists_opNorm_le_mul_formKernelHSNorm C x y
  let volM := (riemannianVolume 𝓘(ℝ, E) M).real Set.univ
  let B_bd : ℝ := c_op * (volM * (BA * T ^ 2 * (BH * T ^ 2))) * ‖v_y‖
  have hEq : ∀ t ∈ Set.Ioc ε T, formKernelConvTrunc ε A H t x y v_y =
      ∫ s in Set.Ioo (0 : ℝ) (t - ε), spatialKernelComp (A (t - s)) (H s) x y v_y := fun t ht ↦
    formKernelConvTrunc_apply
      (integrableOn_spatialKernelComp_regular C hT hA hH ⟨hε.trans ht.1, ht.2⟩ le_rfl
        (by linarith) x y) v_y
  refine (continuousOn_setIntegral_Ioo_of_joint (D := Set.Ioc ε T) (b := fun t ↦ t - ε)
    (T := T) (B := B_bd)
    (mul_nonneg (mul_nonneg hc_nn (mul_nonneg ENNReal.toReal_nonneg (by positivity)))
      (norm_nonneg _))
    (continuous_id.sub continuous_const).continuousOn (fun _ ht ↦ by linarith [ht.2])
    ?_ ?_ ?_).congr hEq
  · intro t ht
    exact ((ContinuousLinearMap.apply ℝ _ v_y).continuous.comp_continuousOn
      ((continuousOn_spatialKernelComp_regular_s C hT hA hH ⟨hε.trans ht.1, ht.2⟩ x y).mono
        (Set.Ioo_subset_Ioo_right (by linarith)))).aestronglyMeasurable measurableSet_Ioo
  · intro t ht s hs
    have hts : t - s ∈ Set.Ioc (0 : ℝ) T := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
    have hsT : s ∈ Set.Ioc (0 : ℝ) T := ⟨hs.1, by linarith [hs.2, ht.2]⟩
    calc ‖spatialKernelComp (A (t - s)) (H s) x y v_y‖
        ≤ ‖spatialKernelComp (A (t - s)) (H s) x y‖ * ‖v_y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (c_op * formKernelHSNorm (spatialKernelComp (A (t - s)) (H s) x y)) * ‖v_y‖ :=
          mul_le_mul_of_nonneg_right (hc_le _) (norm_nonneg _)
      _ ≤ (c_op * (volM * (BA * T ^ 2 * (BH * T ^ 2)))) * ‖v_y‖ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc_nn) (norm_nonneg _)
          exact formKernelHSNorm_spatialKernelComp_le C hA hH hts hsT
            (by positivity) (by positivity)
            (fun a b' ↦ (hBA (t - s) hts a b').trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hts.1.le hts.2 2) hBA_nn))
            (fun a b' ↦ (hBH s hsT a b').trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsT.1.le hsT.2 2) hBH_nn)) x y
  · intro t₀ ht₀ s hs
    have hjoint := continuousOn_kernelInFrame_spatialKernelComp_regular_joint C hT hA hH Qx Py
    let gmap : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
        EuclideanSpace ℝ (Fin (4 * k)) := fun t ↦ (t - s, s, Qx.chartToV x, Py.chartToV y)
    have hg_cont : Continuous gmap :=
      (continuous_id.sub continuous_const).prodMk
        (continuous_const.prodMk (continuous_const.prodMk continuous_const))
    have hmem : gmap t₀ ∈ Set.Ioc (0 : ℝ) T ×ˢ Set.Ioc (0 : ℝ) T ×ˢ
        Qx.frameCoord ×ˢ Py.frameCoord :=
      ⟨⟨by linarith [hs.2], by linarith [hs.1, ht₀.2]⟩,
        ⟨hs.1, by linarith [hs.2, ht₀.2]⟩,
        Qx.chartToV_mem_frameCoord hx, Py.chartToV_mem_frameCoord hy⟩
    let ev := (ContinuousLinearMap.apply ℝ _ v_y).comp (frameKernelCoordInv Qx Py hx hy)
    have hcomp : ContinuousWithinAt (fun t ↦ ev (kernelInFrame Qx Py
        (spatialKernelComp (A (t - s)) (H s)) (Qx.chartToV x) (Py.chartFromV (Py.chartToV y))))
        (Set.Ioc ε T ∩ {t | s < t}) t₀ :=
      (ev.continuous.continuousAt.comp_continuousWithinAt ((hjoint (gmap t₀) hmem).comp
        hg_cont.continuousAt.continuousWithinAt fun t ht ↦
          ⟨⟨sub_pos.mpr ht.2, by linarith [hs.1, ht.1.2]⟩,
            ⟨hs.1, by linarith [hs.2, ht₀.2]⟩,
            Qx.chartToV_mem_frameCoord hx, Py.chartToV_mem_frameCoord hy⟩))
    have hcongr : ∀ t : ℝ, ev (kernelInFrame Qx Py (spatialKernelComp (A (t - s)) (H s))
          (Qx.chartToV x) (Py.chartFromV (Py.chartToV y))) =
        spatialKernelComp (A (t - s)) (H s) x y v_y := fun t ↦ by
      rw [Py.chartFromV_chartToV hy, kernelInFrame_of_mem Qx Py _
        (Qx.chartToV_mem_frameCoord hx) hy]
      have hc : ∀ {x' : M} (hx' : x' ∈ Qx.frameSet), x' = x →
          frameKernelCoordInv Qx Py hx hy (frameKernelCoord Qx Py hx' hy
            (spatialKernelComp (A (t - s)) (H s) x' y)) =
          spatialKernelComp (A (t - s)) (H s) x y := by
        rintro _ _ rfl
        exact frameKernelCoordInv_frameKernelCoord Qx Py hx hy _
      change (frameKernelCoordInv Qx Py hx hy _) v_y = _
      rw [hc _ (Qx.chartFromV_chartToV hx)]
    refine (hcomp.congr (fun t _ ↦ (hcongr t).symm) (hcongr t₀).symm).mono_of_mem_nhdsWithin ?_
    exact inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds ((isOpen_Ioi (a := s)).mem_nhds
        (Set.mem_Ioi.mpr (by linarith [hs.2, hε]))))

/-- Approximate-identity limit `spatialKernelComp (k_N ε) (H (t - ε)) x y v_y → H t x y v_y`
as `ε → 0⁺` for fixed `t ∈ (0, T]`. -/
private theorem tendsto_spatialKernelComp_parametrix_sub_eps
    (C : NormalFrameCover hdim o) (N : ℕ) {T : ℝ} (hT : 0 < T) {m : ℕ}
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) (x y : M)
    (v_y : TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    Tendsto (fun ε ↦ spatialKernelComp (parametrix C N ε) (H (t - ε)) x y v_y)
      (𝓝[>] (0 : ℝ)) (𝓝 (H t x y v_y)) := by
  obtain ⟨ix, hix⟩ := C.exists_mem_support x
  let Qx := C.patch ix
  have hx : x ∈ Qx.frameSet := Qx.baseSet_subset_frameSet (C.support_subset_baseSet ix hix)
  let back : ExteriorSpace (4 * k) →L[ℝ] (TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ) :=
    (extToForm (Qx.frameBasisAt hx) (2 * k)).toContinuousLinearMap
  have hfun : (fun ε ↦ spatialKernelComp (parametrix C N ε) (H (t - ε)) x y v_y) =
      back ∘ fun ε ↦ formToExt (Qx.frameBasisAt hx) (2 * k)
        (spatialKernelComp (parametrix C N ε) (H (t - ε)) x y v_y) :=
    funext fun ε ↦ (extToForm_formToExt (Qx.frameBasisAt hx) (2 * k) _).symm
  rw [hfun, ← extToForm_formToExt (Qx.frameBasisAt hx) (2 * k) (H t x y v_y)]
  refine (back.continuous.tendsto _).comp ?_
  rw [Metric.tendsto_nhds]
  intro η hη
  have hsm0 : IsSmoothForm 𝓘(ℝ, E) 0 (fun z ↦ H t z y v_y) :=
    (hH.isSmoothForm_x C ht y v_y).of_le (by simp)
  have happrox := tendsto_integral_parametrix_apply C N hsm0 x
  have happrox_ext : Tendsto (fun ε ↦ formToExt (Qx.frameBasisAt hx) (2 * k)
      (∫ z, parametrix C N ε x z (H t z y v_y) ∂riemannianVolume 𝓘(ℝ, E) M))
      (𝓝[>] (0 : ℝ)) (𝓝 (formToExt (Qx.frameBasisAt hx) (2 * k) (H t x y v_y))) :=
    ((formToExt (Qx.frameBasisAt hx) (2 * k)).toContinuousLinearMap.continuous.tendsto _).comp
      happrox
  have h1_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        ((∫ z, parametrix C N ε x z (H t z y v_y) ∂riemannianVolume 𝓘(ℝ, E) M) - H t x y v_y) <
        η / 2 := by
    have hball := Metric.tendsto_nhds.mp happrox_ext (η / 2) (by linarith)
    filter_upwards [hball] with ε hε
    simpa only [dist_eq_norm, ← map_sub, ← formNorm_eq_norm_formToExt Qx hx] using hε
  obtain ⟨B1, hB1_nn, hB1_le⟩ := exists_bound_integral_formKernelHSNorm_parametrix C N hT
  obtain ⟨δ, hδ_pos, hδ_uc⟩ :=
    hH.exists_uniform_cont_s C ht y v_y (ε := (η / 2) / (B1 + 1)) (by positivity)
  filter_upwards [h1_ev, Ioo_mem_nhdsGT (lt_min hδ_pos (lt_min ht.1 hT))] with ε h1 hε_mem
  have hε_pos : 0 < ε := hε_mem.1
  have hε_δ : ε < δ := lt_of_lt_of_le hε_mem.2 (min_le_left _ _)
  have hε_t : ε < t := lt_of_lt_of_le hε_mem.2 ((min_le_right _ _).trans (min_le_left _ _))
  have hε_T : ε ≤ T := (lt_of_lt_of_le hε_mem.2 ((min_le_right _ _).trans (min_le_right _ _))).le
  have hte_mem : t - ε ∈ Set.Ioc (0 : ℝ) T := ⟨sub_pos.mpr hε_t, by linarith [ht.2]⟩
  have hint_te : Integrable (fun z ↦ parametrix C N ε x z (H (t - ε) z y v_y))
      (riemannianVolume 𝓘(ℝ, E) M) :=
    (ContinuousLinearMap.apply ℝ _ v_y).integrable_comp
      (integrable_parametrix_comp_regular C N hH hε_pos hte_mem x y)
  have hint_t : Integrable (fun z ↦ parametrix C N ε x z (H t z y v_y))
      (riemannianVolume 𝓘(ℝ, E) M) :=
    (ContinuousLinearMap.apply ℝ _ v_y).integrable_comp
      (integrable_parametrix_comp_regular C N hH hε_pos ht x y)
  have hsplit : spatialKernelComp (parametrix C N ε) (H (t - ε)) x y v_y - H t x y v_y =
      (∫ z, parametrix C N ε x z (H (t - ε) z y v_y - H t z y v_y)
        ∂riemannianVolume 𝓘(ℝ, E) M) +
      ((∫ z, parametrix C N ε x z (H t z y v_y) ∂riemannianVolume 𝓘(ℝ, E) M) - H t x y v_y) := by
    rw [spatialKernelComp_apply (integrable_parametrix_comp_regular C N hH hε_pos hte_mem x y) v_y]
    have hsub : (∫ z, parametrix C N ε x z (H (t - ε) z y v_y - H t z y v_y)
          ∂riemannianVolume 𝓘(ℝ, E) M) =
        (∫ z, parametrix C N ε x z (H (t - ε) z y v_y) ∂riemannianVolume 𝓘(ℝ, E) M) -
        (∫ z, parametrix C N ε x z (H t z y v_y) ∂riemannianVolume 𝓘(ℝ, E) M) := by
      rw [← integral_sub hint_te hint_t]
      exact integral_congr_ae (ae_of_all _ fun z ↦ map_sub _ _ _)
    rw [hsub]
    abel
  have huc_z : ∀ z : M, formNorm (TangentSpace 𝓘(ℝ, E) z) (2 * k)
      (H (t - ε) z y v_y - H t z y v_y) < (η / 2) / (B1 + 1) := fun z ↦
    hδ_uc (t - ε) hte_mem (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε_pos]; exact hε_δ) z
  have h2 : formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
      (∫ z, parametrix C N ε x z (H (t - ε) z y v_y - H t z y v_y)
        ∂riemannianVolume 𝓘(ℝ, E) M) ≤ B1 * ((η / 2) / (B1 + 1)) := by
    have hint_diff : Integrable (fun z ↦ parametrix C N ε x z (H (t - ε) z y v_y - H t z y v_y))
        (riemannianVolume 𝓘(ℝ, E) M) := by
      refine (hint_te.sub hint_t).congr (ae_of_all _ fun z ↦ (map_sub _ _ _).symm)
    let fE := (formToExt (Qx.frameBasisAt hx) (2 * k)).toContinuousLinearMap
    rw [formNorm_eq_norm_formToExt Qx hx]
    change ‖fE (∫ z, parametrix C N ε x z (H (t - ε) z y v_y - H t z y v_y)
      ∂riemannianVolume 𝓘(ℝ, E) M)‖ ≤ _
    rw [← fE.integral_comp_comm hint_diff]
    have hpt_le : ∀ z : M, ‖fE (parametrix C N ε x z (H (t - ε) z y v_y - H t z y v_y))‖ ≤
        formKernelHSNorm (parametrix C N ε x z) * ((η / 2) / (B1 + 1)) := fun z ↦ by
      change ‖formToExt (Qx.frameBasisAt hx) (2 * k) _‖ ≤ _
      rw [← formNorm_eq_norm_formToExt Qx hx]
      exact (formNorm_apply_le _ _).trans
        (mul_le_mul_of_nonneg_left (huc_z z).le (formKernelHSNorm_nonneg _))
    have hhs_int := (hB1_le ε ⟨hε_pos, hε_T⟩ x).1
    calc ‖∫ z, fE (parametrix C N ε x z (H (t - ε) z y v_y - H t z y v_y))
            ∂riemannianVolume 𝓘(ℝ, E) M‖
        ≤ ∫ z, ‖fE (parametrix C N ε x z (H (t - ε) z y v_y - H t z y v_y))‖
            ∂riemannianVolume 𝓘(ℝ, E) M := norm_integral_le_integral_norm _
      _ ≤ ∫ z, formKernelHSNorm (parametrix C N ε x z) * ((η / 2) / (B1 + 1))
            ∂riemannianVolume 𝓘(ℝ, E) M :=
          integral_mono (fE.integrable_comp hint_diff).norm (hhs_int.mul_const _) hpt_le
      _ = (∫ z, formKernelHSNorm (parametrix C N ε x z) ∂riemannianVolume 𝓘(ℝ, E) M) *
            ((η / 2) / (B1 + 1)) := integral_mul_const _ _
      _ ≤ B1 * ((η / 2) / (B1 + 1)) :=
          mul_le_mul_of_nonneg_right (hB1_le ε ⟨hε_pos, hε_T⟩ x).2 (by positivity)
  have h2_lt : B1 * ((η / 2) / (B1 + 1)) < η / 2 := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  rw [dist_eq_norm, ← map_sub, ← formNorm_eq_norm_formToExt Qx hx, hsplit]
  exact (formNorm_add_le (2 * k) _ _).trans_lt (by linarith)

/-- **Exact Duhamel PDE for `formKernelConv (parametrix C N) H`**:
for `H` `(T, m)`-regular (`2 ≤ m`), `2 * k ≤ N`, `4 ≤ 2 * (N - 2 * k)`, and `t₀ ∈ (0, T)`:
`(∂_t + Δ_x) (parametrix C N ⋆ H) = H + parametrixRemainder C N ⋆ H`. -/
theorem hasDerivAt_formKernelConv_parametrix_add_roughMidLaplacian (hk : 1 ≤ k)
    (C : NormalFrameCover hdim o) {N m : ℕ} (hm : 2 ≤ m)
    (hN : 2 * k ≤ N) (hN4 : 4 ≤ 2 * (N - 2 * k))
    {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) T) (x y : M)
    (v_y : TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    HasDerivAt
      (fun t ↦ formKernelConv (parametrix C N) H t x y v_y)
      (H t₀ x y v_y + formKernelConv (parametrixRemainder C N) H t₀ x y v_y -
        roughMidLaplacian hk o
          (fun z ↦ formKernelConv (parametrix C N) H t₀ z y v_y) x) t₀ := by
  have hR : IsRegularKernelFamily hdim o T 0 2 (parametrixRemainder C N) :=
    isRegularKernelFamily_parametrixRemainder C hN hN4 hT
  have hKH : IsRegularKernelFamily hdim o T m 2 (formKernelConv (parametrix C N) H) :=
    isRegularKernelFamily_formKernelConv_parametrix C N hT hH
  have hRH : IsRegularKernelFamily hdim o T 0 2 (formKernelConv (parametrixRemainder C N) H) :=
    isRegularKernelFamily_formKernelConv_regular C hT hR hH
  obtain ⟨Qx, Py, hx, hy⟩ := exists_frameSet_pair C x y
  let u₀ := Qx.chartToV x
  have hu₀ : u₀ ∈ Qx.frameCoord := Qx.chartToV_mem_frameCoord hx
  let a : ℝ := t₀ / 2
  let t₁ : ℝ := (t₀ + T) / 2
  have ha_pos : 0 < a := by dsimp only [a]; linarith [ht₀.1]
  have ha_lt : a < t₀ := by dsimp only [a]; linarith [ht₀.1]
  have ht₁_gt : t₀ < t₁ := by dsimp only [t₁]; linarith [ht₀.2]
  have ht₁_lt : t₁ < T := by dsimp only [t₁]; linarith [ht₀.2]
  let ε : ℕ → ℝ := fun n ↦ (a / 2) / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by dsimp only [ε]; positivity
  have hε_lt_a : ∀ n : ℕ, ε n < a := fun n ↦ by
    have h1 : (a / 2) / ((n : ℝ) + 1) ≤ a / 2 :=
      div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hε_tend : Tendsto ε atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hε_pos⟩
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [ε, div_eq_mul_inv] using h0.const_mul (a / 2)
  have hε_tend0 : Tendsto ε atTop (𝓝 (0 : ℝ)) := hε_tend.mono_right nhdsWithin_le_nhds
  let g : ℝ → (TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ) :=
    fun t ↦ formKernelConv (parametrix C N) H t x y v_y
  let g_n : ℕ → ℝ → (TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ) :=
    fun n t ↦ formKernelConvTrunc (ε n) (parametrix C N) H t x y v_y
  let rhs : ℝ → (TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ) := fun t ↦
    H t x y v_y + formKernelConv (parametrixRemainder C N) H t x y v_y -
      roughMidLaplacian hk o (fun z ↦ formKernelConv (parametrix C N) H t z y v_y) x
  let rhs_n : ℕ → ℝ → (TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ) := fun n t ↦
    spatialKernelComp (parametrix C N (ε n)) (H (t - ε n)) x y v_y +
      formKernelConvTrunc (ε n) (parametrixRemainder C N) H t x y v_y -
      roughMidLaplacian hk o
        (fun z ↦ formKernelConvTrunc (ε n) (parametrix C N) H t z y v_y) x
  let ev_inv := (ContinuousLinearMap.apply ℝ _ v_y).comp (frameKernelCoordInv Qx Py hx hy)
  -- Helper: evaluate `A x y v_y` via `kernelInFrame`
  have hback_K : ∀ A : ∀ x' y' : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x' y',
      ev_inv (kernelInFrame Qx Py A u₀ (Py.chartFromV (Py.chartToV y))) = A x y v_y := fun A ↦ by
    rw [Py.chartFromV_chartToV hy, kernelInFrame_of_mem Qx Py A hu₀ hy]
    have hc : ∀ {x' : M} (hx' : x' ∈ Qx.frameSet), x' = x →
        frameKernelCoordInv Qx Py hx hy (frameKernelCoord Qx Py hx' hy (A x' y)) = A x y := by
      rintro _ _ rfl
      exact frameKernelCoordInv_frameKernelCoord Qx Py hx hy _
    change (frameKernelCoordInv Qx Py hx hy _) v_y = _
    rw [hc _ (Qx.chartFromV_chartToV hx)]
  -- Uniform bounds for domination and convergence
  obtain ⟨B_sub, hBsub_nn, hBsub_diff, hBsub_trunc⟩ :=
    exists_bound_iteratedFDeriv_formKernelConv_sub_trunc_parametrix
      C N m hT hH Qx Py isCompact_singleton (Set.singleton_subset_iff.mpr hu₀)
  obtain ⟨B_comp, hBcomp_nn, hBcomp_le⟩ :=
    exists_bound_hsNorm_spatialKernelComp_parametrix C N hT hH
  obtain ⟨BR, hBR_nn, hBR⟩ := hR.exists_bound_hsNorm C
  obtain ⟨BH, hBH_nn, hBH⟩ := hH.exists_bound_hsNorm C
  obtain ⟨c_op, hc_nn, hc_le⟩ := exists_opNorm_le_mul_formKernelHSNorm C x y
  obtain ⟨C_lap, hClap_nn, hClap⟩ :=
    exists_bound_roughMidLaplacian_of_iteratedFDeriv hk Qx Py hx hy v_y
  let volM := (riemannianVolume 𝓘(ℝ, E) M).real Set.univ
  -- Continuity of `rhs_n n` on `Icc a t₁`
  have hrhs_n_cont : ∀ n : ℕ, ContinuousOn (rhs_n n) (Set.Icc a t₁) := fun n ↦ by
    have h1 : ContinuousOn
        (fun t ↦ spatialKernelComp (parametrix C N (ε n)) (H (t - ε n)) x y v_y)
        (Set.Icc a t₁) := by
      have hjoint := continuousOn_kernelInFrame_spatialKernelComp_parametrix_joint C N hH Qx Py
      let gmap : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
          EuclideanSpace ℝ (Fin (4 * k)) := fun t ↦ (ε n, t - ε n, u₀, Py.chartToV y)
      have hg : Continuous gmap :=
        continuous_const.prodMk ((continuous_id.sub continuous_const).prodMk
          (continuous_const.prodMk continuous_const))
      have hc : ContinuousOn
          (fun t ↦ ev_inv (kernelInFrame Qx Py
            (spatialKernelComp (parametrix C N (ε n)) (H (t - ε n)))
            u₀ (Py.chartFromV (Py.chartToV y))))
          (Set.Icc a t₁) :=
        ev_inv.continuous.comp_continuousOn
          (hjoint.comp (s := Set.Icc a t₁) hg.continuousOn fun t ht ↦
            ⟨Set.mem_Ioi.mpr (hε_pos n), ⟨by linarith [ht.1, hε_lt_a n],
              by linarith [ht.2, ht₁_lt, hε_pos n]⟩, hu₀, Py.chartToV_mem_frameCoord hy⟩)
      exact hc.congr fun t _ ↦ (hback_K _).symm
    have h2 : ContinuousOn (fun t ↦ formKernelConvTrunc (ε n) (parametrixRemainder C N) H t x y v_y)
        (Set.Icc a t₁) :=
      (continuousOn_formKernelConvTrunc_regular_t C hT (hε_pos n) hR hH x y v_y).mono
        fun t ht ↦ ⟨lt_of_lt_of_le (hε_lt_a n) ht.1, ht.2.trans ht₁_lt.le⟩
    have h3 : ContinuousOn (fun t ↦ roughMidLaplacian hk o
          (fun z ↦ formKernelConvTrunc (ε n) (parametrix C N) H t z y v_y) x)
        (Set.Icc a t₁) := fun t ht ↦ by
      have htT : t ∈ Set.Ioc (0 : ℝ) T := ⟨by linarith [ht.1], ht.2.trans ht₁_lt.le⟩
      have hsub : Set.Icc a t₁ ⊆ Set.Ioc (ε n) T := fun s hs ↦
        ⟨lt_of_lt_of_le (hε_lt_a n) hs.1, hs.2.trans ht₁_lt.le⟩
      refine tendsto_roughMidLaplacian_of_tendsto_kernelInFrame hk Qx Py hx hy v_y
        (by
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact (isSmoothForm_formKernelConvTrunc_parametrix C N m hT hH (hε_pos n).le
            ⟨by linarith [hs.1], hs.2.trans ht₁_lt.le⟩ y v_y).of_le (by exact_mod_cast hm))
        ((isSmoothForm_formKernelConvTrunc_parametrix C N m hT hH (hε_pos n).le htT y v_y).of_le
          (by exact_mod_cast hm))
        (by
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact ((contDiffOn_kernelInFrame_formKernelConvTrunc_parametrix C N m hT hH Qx Py
            (hε_pos n).le ⟨by linarith [hs.1], hs.2.trans ht₁_lt.le⟩ hy).contDiffAt
            (Qx.isOpen_frameCoord.mem_nhds hu₀)).of_le (by exact_mod_cast hm))
        (((contDiffOn_kernelInFrame_formKernelConvTrunc_parametrix C N m hT hH Qx Py
          (hε_pos n).le htT hy).contDiffAt (Qx.isOpen_frameCoord.mem_nhds hu₀)).of_le
          (by exact_mod_cast hm))
        fun j hj ↦ ?_
      exact ((continuousOn_iteratedFDeriv_kernelInFrame_formKernelConvTrunc_parametrix_t
        C N m hT (hε_pos n) hH Qx Py hu₀ hy (hj.trans hm)).mono hsub) t ht
    exact (h1.add h2).sub h3
  -- Continuity of `rhs` on `Icc a t₁`
  have hrhs_cont : ContinuousOn rhs (Set.Icc a t₁) := by
    have h1 : ContinuousOn (fun t ↦ H t x y v_y) (Set.Icc a t₁) := by
      have hg : Continuous (fun t : ℝ ↦ (t, u₀, Py.chartToV y)) :=
        continuous_id.prodMk (continuous_const.prodMk continuous_const)
      have hc : ContinuousOn
          (fun t ↦ ev_inv (kernelInFrame Qx Py (H t) u₀ (Py.chartFromV (Py.chartToV y))))
          (Set.Icc a t₁) :=
        ev_inv.continuous.comp_continuousOn
          ((hH.continuousOn_joint_kernelInFrame Qx Py).comp (s := Set.Icc a t₁) hg.continuousOn
            fun t ht ↦ ⟨⟨by linarith [ht.1], ht.2.trans ht₁_lt.le⟩, hu₀,
              Py.chartToV_mem_frameCoord hy⟩)
      exact hc.congr fun t _ ↦ (hback_K _).symm
    have h2 : ContinuousOn (fun t ↦ formKernelConv (parametrixRemainder C N) H t x y v_y)
        (Set.Icc a t₁) := by
      have hg : Continuous (fun t : ℝ ↦ (t, u₀, Py.chartToV y)) :=
        continuous_id.prodMk (continuous_const.prodMk continuous_const)
      have hc : ContinuousOn
          (fun t ↦ ev_inv (kernelInFrame Qx Py (formKernelConv (parametrixRemainder C N) H t)
            u₀ (Py.chartFromV (Py.chartToV y))))
          (Set.Icc a t₁) :=
        ev_inv.continuous.comp_continuousOn
          ((hRH.continuousOn_joint_kernelInFrame Qx Py).comp (s := Set.Icc a t₁) hg.continuousOn
            fun t ht ↦ ⟨⟨by linarith [ht.1], ht.2.trans ht₁_lt.le⟩, hu₀,
              Py.chartToV_mem_frameCoord hy⟩)
      exact hc.congr fun t _ ↦ (hback_K _).symm
    have h3 : ContinuousOn (fun t ↦ roughMidLaplacian hk o
          (fun z ↦ formKernelConv (parametrix C N) H t z y v_y) x) (Set.Icc a t₁) := fun t ht ↦ by
      have htT : t ∈ Set.Ioc (0 : ℝ) T := ⟨by linarith [ht.1], ht.2.trans ht₁_lt.le⟩
      have hsub : Set.Icc a t₁ ⊆ Set.Ioc (0 : ℝ) T := fun s hs ↦
        ⟨by linarith [hs.1], hs.2.trans ht₁_lt.le⟩
      refine tendsto_roughMidLaplacian_of_tendsto_kernelInFrame hk Qx Py hx hy v_y
        (by
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact (hKH.isSmoothForm_x C ⟨by linarith [hs.1], hs.2.trans ht₁_lt.le⟩ y v_y).of_le
            (by exact_mod_cast hm))
        ((hKH.isSmoothForm_x C htT y v_y).of_le (by exact_mod_cast hm))
        (by
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact ((hKH.contDiffOn_x_kernelInFrame ⟨by linarith [hs.1], hs.2.trans ht₁_lt.le⟩
            Qx Py hy).contDiffAt
            (Qx.isOpen_frameCoord.mem_nhds hu₀)).of_le (by exact_mod_cast hm))
        (((hKH.contDiffOn_x_kernelInFrame htT Qx Py hy).contDiffAt
          (Qx.isOpen_frameCoord.mem_nhds hu₀)).of_le (by exact_mod_cast hm))
        fun j hj ↦ ?_
      exact ((continuousOn_iteratedFDeriv_kernelInFrame_formKernelConv_parametrix_t
        C N m hT hH Qx Py hu₀ hy (hj.trans hm)).mono hsub) t ht
    exact (h1.add h2).sub h3
  -- Pointwise convergence `g_n n t → g t` for `t ∈ Icc a t₁`
  have hg_tend : ∀ t ∈ Set.Icc a t₁, Tendsto (fun n ↦ g_n n t) atTop (𝓝 (g t)) := fun t ht ↦ by
    have htT : t ∈ Set.Ioc (0 : ℝ) T := ⟨by linarith [ht.1], ht.2.trans ht₁_lt.le⟩
    rw [Metric.tendsto_nhds]
    intro η hη
    have h0_tend : Tendsto (fun n ↦ ‖ev_inv‖ * (B_sub * t ^ 2 * ε n)) atTop (𝓝 (0 : ℝ)) := by
      simpa using (hε_tend0.const_mul (B_sub * t ^ 2)).const_mul ‖ev_inv‖
    have hev := (Metric.tendsto_nhds.mp h0_tend η hη)
    filter_upwards [hev] with n hn
    have hnorm0 : ‖kernelInFrame Qx Py (formKernelConv (parametrix C N) H t) u₀ y -
        kernelInFrame Qx Py (formKernelConvTrunc (ε n) (parametrix C N) H t) u₀ y‖ ≤
        B_sub * t ^ 2 * ε n := by
      have h := hBsub_diff t htT (ε n) (hε_pos n) (lt_of_lt_of_le (hε_lt_a n) ht.1)
        y hy u₀ rfl 0 (Nat.zero_le m)
      have h0 : ‖iteratedFDeriv ℝ 0 (fun u' ↦ kernelInFrame Qx Py
            (formKernelConv (parametrix C N) H t) u' y) u₀ -
          iteratedFDeriv ℝ 0 (fun u' ↦ kernelInFrame Qx Py
            (formKernelConvTrunc (ε n) (parametrix C N) H t) u' y) u₀‖ =
          ‖kernelInFrame Qx Py (formKernelConv (parametrix C N) H t) u₀ y -
            kernelInFrame Qx Py (formKernelConvTrunc (ε n) (parametrix C N) H t) u₀ y‖ := by
        let e0 := continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin (4 * k)))
          (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k))
        rw [← e0.norm_map, map_sub]
        rfl
      rwa [h0] at h
    have hdist : ‖g_n n t - g t‖ ≤ ‖ev_inv‖ * (B_sub * t ^ 2 * ε n) := by
      have hEq1 : g_n n t = ev_inv (kernelInFrame Qx Py
          (formKernelConvTrunc (ε n) (parametrix C N) H t) u₀ y) := by
        simpa only [Py.chartFromV_chartToV hy] using (hback_K _).symm
      have hEq2 : g t = ev_inv (kernelInFrame Qx Py
          (formKernelConv (parametrix C N) H t) u₀ y) := by
        simpa only [Py.chartFromV_chartToV hy] using (hback_K _).symm
      rw [norm_sub_rev, hEq2, hEq1, ← map_sub]
      calc ‖ev_inv (kernelInFrame Qx Py (formKernelConv (parametrix C N) H t) u₀ y -
              kernelInFrame Qx Py (formKernelConvTrunc (ε n) (parametrix C N) H t) u₀ y)‖
          ≤ ‖ev_inv‖ * ‖_‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖ev_inv‖ * (B_sub * t ^ 2 * ε n) :=
            mul_le_mul_of_nonneg_left hnorm0 (ContinuousLinearMap.opNorm_nonneg _)
    rw [dist_eq_norm]
    have hnn : 0 ≤ ‖ev_inv‖ * (B_sub * t ^ 2 * ε n) :=
      mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (by positivity [hε_pos n])
    have hlt : ‖ev_inv‖ * (B_sub * t ^ 2 * ε n) < η := by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hn
    exact hdist.trans_lt hlt
  -- Pointwise convergence `rhs_n n t → rhs t` for `t ∈ Icc a t₁`
  have hrhs_tend : ∀ t ∈ Set.Icc a t₁, Tendsto (fun n ↦ rhs_n n t) atTop (𝓝 (rhs t)) :=
    fun t ht ↦ by
    have htT : t ∈ Set.Ioc (0 : ℝ) T := ⟨by linarith [ht.1], ht.2.trans ht₁_lt.le⟩
    have h1 : Tendsto (fun n ↦ spatialKernelComp (parametrix C N (ε n)) (H (t - ε n)) x y v_y)
        atTop (𝓝 (H t x y v_y)) :=
      (tendsto_spatialKernelComp_parametrix_sub_eps C N hT hH htT x y v_y).comp hε_tend
    have h2 : Tendsto (fun n ↦ formKernelConvTrunc (ε n) (parametrixRemainder C N) H t x y v_y)
        atTop (𝓝 (formKernelConv (parametrixRemainder C N) H t x y v_y)) := by
      let M_rem : ℝ := c_op * (volM * (BR * T ^ 2 * (BH * T ^ 2))) * ‖v_y‖
      have hMrem_nn : 0 ≤ M_rem :=
        mul_nonneg (mul_nonneg hc_nn (mul_nonneg ENNReal.toReal_nonneg (by positivity)))
          (norm_nonneg _)
      rw [Metric.tendsto_nhds]
      intro η hη
      have h0_tend : Tendsto (fun n ↦ M_rem * ε n) atTop (𝓝 (0 : ℝ)) := by
        simpa using hε_tend0.const_mul M_rem
      filter_upwards [Metric.tendsto_nhds.mp h0_tend η hη] with n hn
      have hεt : ε n < t := lt_of_lt_of_le (hε_lt_a n) ht.1
      have hdiff_r := formKernelConv_sub_formKernelConvTrunc (hε_pos n) hεt
        (integrableOn_spatialKernelComp_regular C hT hR hH htT le_rfl le_rfl x y)
      rw [dist_eq_norm, norm_sub_rev]
      have hint_tail_ker : IntegrableOn
          (fun s ↦ spatialKernelComp (parametrixRemainder C N (t - s)) (H s) x y)
          (Set.Ioo (t - ε n) t) volume :=
        integrableOn_spatialKernelComp_regular (a := t - ε n) (b := t) C hT hR hH htT
          (by linarith [hεt]) le_rfl x y
      have hsub_apply : formKernelConv (parametrixRemainder C N) H t x y v_y -
          formKernelConvTrunc (ε n) (parametrixRemainder C N) H t x y v_y =
          ∫ s in Set.Ioo (t - ε n) t,
            spatialKernelComp (parametrixRemainder C N (t - s)) (H s) x y v_y := by
        change (formKernelConv (parametrixRemainder C N) H t x y -
          formKernelConvTrunc (ε n) (parametrixRemainder C N) H t x y) v_y = _
        rw [hdiff_r]
        exact ((ContinuousLinearMap.apply ℝ _ v_y).integral_comp_comm hint_tail_ker).symm
      rw [hsub_apply]
      have hbd_tail : ‖∫ s in Set.Ioo (t - ε n) t,
            spatialKernelComp (parametrixRemainder C N (t - s)) (H s) x y v_y‖ ≤ M_rem * ε n := by
        have hint_tail := (ContinuousLinearMap.apply ℝ _ v_y).integrable_comp hint_tail_ker
        calc ‖∫ s in Set.Ioo (t - ε n) t, _‖
            ≤ ∫ s in Set.Ioo (t - ε n) t,
                ‖spatialKernelComp (parametrixRemainder C N (t - s)) (H s) x y v_y‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _ in Set.Ioo (t - ε n) t, M_rem := by
              refine integral_mono_ae hint_tail.norm
                (integrableOn_const (by simp [Real.volume_Ioo])) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              have hts : t - s ∈ Set.Ioc (0 : ℝ) T :=
                ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2, ht₁_lt, hε_lt_a n]⟩
              have hsT : s ∈ Set.Ioc (0 : ℝ) T :=
                ⟨by linarith [hs.1, hεt], hs.2.le.trans htT.2⟩
              calc ‖spatialKernelComp (parametrixRemainder C N (t - s)) (H s) x y v_y‖
                  ≤ ‖spatialKernelComp (parametrixRemainder C N (t - s)) (H s) x y‖ * ‖v_y‖ :=
                    ContinuousLinearMap.le_opNorm _ _
                _ ≤ (c_op * formKernelHSNorm _) * ‖v_y‖ :=
                    mul_le_mul_of_nonneg_right (hc_le _) (norm_nonneg _)
                _ ≤ M_rem := by
                    refine mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left ?_ hc_nn) (norm_nonneg _)
                    exact formKernelHSNorm_spatialKernelComp_le C hR hH hts hsT
                      (by positivity) (by positivity)
                      (fun a b' ↦ (hBR (t - s) hts a b').trans
                        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hts.1.le hts.2 2) hBR_nn))
                      (fun a b' ↦ (hBH s hsT a b').trans
                        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsT.1.le hsT.2 2) hBH_nn)) x y
          _ = M_rem * ε n := by
              rw [setIntegral_const, smul_eq_mul,
                Real.volume_real_Ioo_of_le (by linarith [hε_pos n])]
              ring
      have hlt : M_rem * ε n < η := by
        have hnn : 0 ≤ M_rem * ε n := mul_nonneg hMrem_nn (hε_pos n).le
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hn
      exact hbd_tail.trans_lt hlt
    have h3 : Tendsto (fun n ↦ roughMidLaplacian hk o
          (fun z ↦ formKernelConvTrunc (ε n) (parametrix C N) H t z y v_y) x)
        atTop (𝓝 (roughMidLaplacian hk o
          (fun z ↦ formKernelConv (parametrix C N) H t z y v_y) x)) := by
      refine tendsto_roughMidLaplacian_of_tendsto_kernelInFrame hk Qx Py hx hy v_y
        (Eventually.of_forall fun n ↦
          (isSmoothForm_formKernelConvTrunc_parametrix C N m hT hH (hε_pos n).le htT y v_y).of_le
            (by exact_mod_cast hm))
        ((hKH.isSmoothForm_x C htT y v_y).of_le (by exact_mod_cast hm))
        (Eventually.of_forall fun n ↦
          ((contDiffOn_kernelInFrame_formKernelConvTrunc_parametrix C N m hT hH Qx Py
            (hε_pos n).le htT hy).contDiffAt (Qx.isOpen_frameCoord.mem_nhds hu₀)).of_le
            (by exact_mod_cast hm))
        (((hKH.contDiffOn_x_kernelInFrame htT Qx Py hy).contDiffAt
          (Qx.isOpen_frameCoord.mem_nhds hu₀)).of_le (by exact_mod_cast hm))
        fun j hj ↦ ?_
      rw [Metric.tendsto_nhds]
      intro η hη
      have h0_tend : Tendsto (fun n ↦ B_sub * t ^ 2 * ε n) atTop (𝓝 (0 : ℝ)) := by
        simpa using hε_tend0.const_mul (B_sub * t ^ 2)
      filter_upwards [Metric.tendsto_nhds.mp h0_tend η hη] with n hn
      rw [dist_eq_norm, norm_sub_rev]
      have hbd := hBsub_diff t htT (ε n) (hε_pos n) (lt_of_lt_of_le (hε_lt_a n) ht.1)
        y hy u₀ rfl j (hj.trans hm)
      have hlt : B_sub * t ^ 2 * ε n < η := by
        have hnn : 0 ≤ B_sub * t ^ 2 * ε n := by positivity [hε_pos n]
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hn
      exact hbd.trans_lt hlt
    exact (h1.add h2).sub h3
  -- Uniform domination of `‖rhs_n n t‖` on `Icc a t₁`
  let M_dom : ℝ := c_op * (B_comp * T ^ 2) * ‖v_y‖ +
    c_op * (volM * (BR * T ^ 2 * (BH * T ^ 2))) * T * ‖v_y‖ +
    C_lap * (3 * (B_sub * T ^ 3))
  have hrhs_bd : ∀ n : ℕ, ∀ t ∈ Set.Icc a t₁, ‖rhs_n n t‖ ≤ M_dom := fun n t ht ↦ by
    have htT : t ∈ Set.Ioc (0 : ℝ) T := ⟨by linarith [ht.1], ht.2.trans ht₁_lt.le⟩
    have hεT : ε n ∈ Set.Ioc (0 : ℝ) T := ⟨hε_pos n, by linarith [hε_lt_a n, ha_lt, ht₀.2]⟩
    have hteT : t - ε n ∈ Set.Ioc (0 : ℝ) T :=
      ⟨by linarith [ht.1, hε_lt_a n], by linarith [ht.2, ht₁_lt, hε_pos n]⟩
    have h1 : ‖spatialKernelComp (parametrix C N (ε n)) (H (t - ε n)) x y v_y‖ ≤
        c_op * (B_comp * T ^ 2) * ‖v_y‖ := by
      calc ‖spatialKernelComp (parametrix C N (ε n)) (H (t - ε n)) x y v_y‖
          ≤ ‖spatialKernelComp (parametrix C N (ε n)) (H (t - ε n)) x y‖ * ‖v_y‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (c_op * formKernelHSNorm _) * ‖v_y‖ :=
            mul_le_mul_of_nonneg_right (hc_le _) (norm_nonneg _)
        _ ≤ (c_op * (B_comp * T ^ 2)) * ‖v_y‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              ((hBcomp_le (ε n) hεT (t - ε n) hteT x y).trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hteT.1.le hteT.2 2) hBcomp_nn))
              hc_nn) (norm_nonneg _)
    have h2 : ‖formKernelConvTrunc (ε n) (parametrixRemainder C N) H t x y v_y‖ ≤
        c_op * (volM * (BR * T ^ 2 * (BH * T ^ 2))) * T * ‖v_y‖ := by
      have hint_r : IntegrableOn
          (fun s ↦ spatialKernelComp (parametrixRemainder C N (t - s)) (H s) x y)
          (Set.Ioo (0 : ℝ) (t - ε n)) volume :=
        integrableOn_spatialKernelComp_regular (a := 0) (b := t - ε n) C hT hR hH htT le_rfl
          (by linarith [hε_pos n]) x y
      rw [formKernelConvTrunc_apply hint_r v_y]
      let M_rem := c_op * (volM * (BR * T ^ 2 * (BH * T ^ 2))) * ‖v_y‖
      calc ‖∫ s in Set.Ioo (0 : ℝ) (t - ε n),
              spatialKernelComp (parametrixRemainder C N (t - s)) (H s) x y v_y‖
          ≤ ∫ s in Set.Ioo (0 : ℝ) (t - ε n),
              ‖spatialKernelComp (parametrixRemainder C N (t - s)) (H s) x y v_y‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Set.Ioo (0 : ℝ) (t - ε n), M_rem := by
            refine integral_mono_ae
              ((ContinuousLinearMap.apply ℝ _ v_y).integrable_comp hint_r).norm
              (integrableOn_const (by simp [Real.volume_Ioo])) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            have hts : t - s ∈ Set.Ioc (0 : ℝ) T :=
              ⟨by linarith [hs.2, hε_pos n], by linarith [hs.1, htT.2]⟩
            have hsT : s ∈ Set.Ioc (0 : ℝ) T :=
              ⟨hs.1, by linarith [hs.2, htT.2, hε_pos n]⟩
            calc ‖spatialKernelComp (parametrixRemainder C N (t - s)) (H s) x y v_y‖
                ≤ ‖spatialKernelComp (parametrixRemainder C N (t - s)) (H s) x y‖ * ‖v_y‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ (c_op * formKernelHSNorm _) * ‖v_y‖ :=
                  mul_le_mul_of_nonneg_right (hc_le _) (norm_nonneg _)
              _ ≤ M_rem := by
                  refine mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left ?_ hc_nn) (norm_nonneg _)
                  exact formKernelHSNorm_spatialKernelComp_le C hR hH hts hsT
                    (by positivity) (by positivity)
                    (fun a b' ↦ (hBR (t - s) hts a b').trans
                      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hts.1.le hts.2 2) hBR_nn))
                    (fun a b' ↦ (hBH s hsT a b').trans
                      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsT.1.le hsT.2 2) hBH_nn)) x y
        _ = (t - ε n) * M_rem := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hteT.1.le, sub_zero]
        _ ≤ T * M_rem := mul_le_mul_of_nonneg_right hteT.2
            (mul_nonneg (mul_nonneg hc_nn (mul_nonneg ENNReal.toReal_nonneg (by positivity)))
              (norm_nonneg _))
        _ = c_op * (volM * (BR * T ^ 2 * (BH * T ^ 2))) * T * ‖v_y‖ := by dsimp only [M_rem]; ring
    have h3 : ‖roughMidLaplacian hk o
          (fun z ↦ formKernelConvTrunc (ε n) (parametrix C N) H t z y v_y) x‖ ≤
        C_lap * (3 * (B_sub * T ^ 3)) := by
      have hsm : IsSmoothForm 𝓘(ℝ, E) 2
          (fun z ↦ formKernelConvTrunc (ε n) (parametrix C N) H t z y v_y) :=
        (isSmoothForm_formKernelConvTrunc_parametrix C N m hT hH
          (hε_pos n).le htT y v_y).of_le (by exact_mod_cast hm)
      have hcd : ContDiffAt ℝ 2
          (fun u ↦ kernelInFrame Qx Py (formKernelConvTrunc (ε n) (parametrix C N) H t) u y) u₀ :=
        ((contDiffOn_kernelInFrame_formKernelConvTrunc_parametrix C N m hT hH Qx Py
          (hε_pos n).le htT hy).contDiffAt (Qx.isOpen_frameCoord.mem_nhds hu₀)).of_le
          (by exact_mod_cast hm)
      have hj_le : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fun u' ↦ kernelInFrame Qx Py
          (formKernelConvTrunc (ε n) (parametrix C N) H t) u' y) u₀‖ ≤ B_sub * T ^ 3 :=
        fun j hj ↦ (hBsub_trunc t htT (ε n) (hε_pos n).le (lt_of_lt_of_le (hε_lt_a n) ht.1)
          y hy u₀ rfl j (hj.trans hm)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htT.1.le htT.2 3) hBsub_nn)
      exact (hClap _ hsm hcd).trans (mul_le_mul_of_nonneg_left
        (by linarith [hj_le 0 (by omega), hj_le 1 (by omega), hj_le 2 le_rfl]) hClap_nn)
    exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
  -- For every `b ∈ [a, t₁]`, pass FTC for `g_n n` to the limit as `n → ∞`
  have hftc : ∀ b ∈ Set.Icc a t₁, ∫ t in a..b, rhs t = g b - g a := fun b hb ↦ by
    have hftc_n : ∀ n : ℕ, ∫ t in a..b, rhs_n n t = g_n n b - g_n n a := fun n ↦ by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) ?_
      · rw [Set.uIcc_of_le hb.1] at ht
        exact hasDerivAt_formKernelConvTrunc_parametrix_add_roughMidLaplacian hk C hm hN hN4 hT hH
          (hε_pos n) ⟨lt_of_lt_of_le (hε_lt_a n) ht.1, ht.2.trans_lt (hb.2.trans_lt ht₁_lt)⟩ x y v_y
      · exact ((hrhs_n_cont n).mono (Set.Icc_subset_Icc_right hb.2)).intervalIntegrable_of_Icc hb.1
    have hlim_rhs : Tendsto (fun n ↦ g_n n b - g_n n a) atTop (𝓝 (g b - g a)) :=
      (hg_tend b hb).sub (hg_tend a ⟨le_rfl, ha_lt.le.trans ht₁_gt.le⟩)
    have hlim_lhs : Tendsto (fun n ↦ ∫ t in a..b, rhs_n n t) atTop (𝓝 (∫ t in a..b, rhs t)) := by
      simp_rw [intervalIntegral.integral_of_le hb.1]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M_dom)
        (fun n ↦ ((hrhs_n_cont n).mono (Set.Ioc_subset_Icc_self.trans
          (Set.Icc_subset_Icc_right hb.2))).aestronglyMeasurable measurableSet_Ioc)
        (integrableOn_const (by simp [Real.volume_Ioc]))
        (fun n ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact hrhs_bd n t ⟨ht.1.le, ht.2.trans hb.2⟩)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact hrhs_tend t ⟨ht.1.le, ht.2.trans hb.2⟩)
    have hlim_eq : Tendsto (fun n ↦ ∫ t in a..b, rhs_n n t) atTop (𝓝 (g b - g a)) :=
      hlim_rhs.congr fun n ↦ (hftc_n n).symm
    exact tendsto_nhds_unique hlim_lhs hlim_eq
  -- Differentiate `b ↦ g a + ∫ t in a..b, rhs t` at `t₀ ∈ (a, t₁)`
  have ht₀_mem_Ioo : t₀ ∈ Set.Ioo a t₁ := ⟨ha_lt, ht₁_gt⟩
  have hmeas_at : StronglyMeasurableAtFilter rhs (𝓝 t₀) :=
    ⟨Set.Ioo a t₁, isOpen_Ioo.mem_nhds ht₀_mem_Ioo,
      (hrhs_cont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
  have hint_at₀ : IntervalIntegrable rhs volume a t₀ :=
    (hrhs_cont.mono (Set.Icc_subset_Icc_right ht₁_gt.le)).intervalIntegrable_of_Icc ha_lt.le
  have hcont_at₀ : ContinuousAt rhs t₀ :=
    hrhs_cont.continuousAt (Icc_mem_nhds ha_lt ht₁_gt)
  have hderiv := (intervalIntegral.integral_hasDerivAt_right hint_at₀ hmeas_at hcont_at₀).const_add
    (g a)
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ha_lt ht₁_gt] with b hb
  rw [hftc b hb, add_sub_cancel]

end ExactDuhamel

end TauCeti

end
