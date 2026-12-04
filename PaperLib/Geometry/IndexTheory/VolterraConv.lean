/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.ParametrixComp

/-!
# Regularity, Derivative Bounds, and Continuity for Parametrix Volterra Convolutions

Establishes general dominated convergence continuity over variable open intervals, fiberwise
continuity of `formKernelHSNorm`, and `C^m` spatial regularity, exact `iteratedFDeriv` commutation,
uniform Hilbert–Schmidt and derivative bounds, and joint continuity for Volterra convolutions
`formKernelConv (parametrix C N) H` and their `ε`-truncations
`formKernelConvTrunc ε (parametrix C N) H`.

Main results:
- `TauCeti.continuousOn_setIntegral_Ioo_of_joint`: general dominated convergence continuity lemma
  for parameter-dependent integrals `p ↦ ∫ s in Set.Ioo 0 (b p), F p s`.
- `TauCeti.continuous_formKernelHSNorm_fiber`: continuity of `formKernelHSNorm` on a single fiber.
- `TauCeti.isRegularKernelFamily_formKernelConv_parametrix`: `formKernelConv (parametrix C N) H`
  is `(T, m)`-regular whenever `H` is `(T, m)`-regular.
- `TauCeti.exists_bound_hsNorm_formKernelConv_parametrix`: `O(t³)` Hilbert–Schmidt norm bound.
- `TauCeti.exists_bound_iteratedFDeriv_formKernelConv_sub_trunc_parametrix`: `O(t² · ε)` bound on
  all `u`-derivatives of order `0..m` for the tail `(k_N ⋆ H) - (k_N ⋆_ε H)`.
- `TauCeti.continuousOn_iteratedFDeriv_kernelInFrame_formKernelConv_parametrix_t`: continuity in
  `t ∈ (0, T]` of `iteratedFDeriv ℝ j` at fixed `(u, y)`.
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators Nat

namespace TauCeti

open PaperLib (IsRegularKernelFamily NormalFramePatch
  aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable
  continuousOn_iteratedFDeriv_snd_of_contDiffOn
  continuous_comp_regular_of_kernelInFrame_continuousOn
  formKernelConv formKernelConv_def
  formKernelConvTrunc formKernelConvTrunc_def
  formKernelHSNorm_integral_le
  integrable_parametrix_comp_regular
  kernelInFrame_integral
  norm_frameKernelCoord_le_formKernelHSNorm
  spatialKernelComp spatialKernelComp_def)

section IndicatorContinuity

/-- General dominated convergence continuity theorem for integrals over variable open intervals
`Set.Ioo (0 : ℝ) (b p)` bounded inside `Set.Ioo (0 : ℝ) T`. -/
theorem continuousOn_setIntegral_Ioo_of_joint {α G : Type*}
    [TopologicalSpace α] [FirstCountableTopology α]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {D : Set α} {b : α → ℝ} {T B : ℝ} (hB : 0 ≤ B)
    (hb_cont : ContinuousOn b D)
    (hb_le : ∀ p ∈ D, b p ≤ T)
    {F : α → ℝ → G}
    (hF_meas : ∀ p ∈ D, AEStronglyMeasurable (F p) (volume.restrict (Set.Ioo (0 : ℝ) (b p))))
    (hF_bound : ∀ p ∈ D, ∀ s ∈ Set.Ioo (0 : ℝ) (b p), ‖F p s‖ ≤ B)
    (hF_lim : ∀ p₀ ∈ D, ∀ s ∈ Set.Ioo (0 : ℝ) (b p₀),
      ContinuousWithinAt (fun p ↦ F p s) D p₀) :
    ContinuousOn (fun p ↦ ∫ s in Set.Ioo (0 : ℝ) (b p), F p s) D := by
  intro p₀ hp₀
  have hrew : ∀ p : α, ∫ s in Set.Ioo (0 : ℝ) (b p), F p s =
      ∫ s : ℝ, Set.indicator (Set.Ioo (0 : ℝ) (b p)) (F p) s := fun p ↦
    (integral_indicator measurableSet_Ioo).symm
  change Tendsto (fun p ↦ ∫ s in Set.Ioo (0 : ℝ) (b p), F p s) (𝓝[D] p₀)
    (𝓝 (∫ s in Set.Ioo (0 : ℝ) (b p₀), F p₀ s))
  simp_rw [hrew]
  let bound : ℝ → ℝ := Set.indicator (Set.Ioo (0 : ℝ) T) (fun _ ↦ B)
  have hbound_int : Integrable bound volume := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (by simp [Real.volume_Ioo])
  have hmeas : ∀ᶠ p in 𝓝[D] p₀,
      AEStronglyMeasurable (Set.indicator (Set.Ioo (0 : ℝ) (b p)) (F p)) volume := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr (hF_meas p hp)
  have hle : ∀ᶠ p in 𝓝[D] p₀, ∀ᵐ s ∂volume,
      ‖Set.indicator (Set.Ioo (0 : ℝ) (b p)) (F p) s‖ ≤ bound s := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    refine ae_of_all _ fun s ↦ ?_
    by_cases hs : s ∈ Set.Ioo (0 : ℝ) (b p)
    · have hsT : s ∈ Set.Ioo (0 : ℝ) T := ⟨hs.1, hs.2.trans_le (hb_le p hp)⟩
      simp only [Set.indicator_of_mem hs, bound, Set.indicator_of_mem hsT]
      exact hF_bound p hp s hs
    · simp only [Set.indicator_of_notMem hs, norm_zero, bound]
      exact Set.indicator_nonneg (fun _ _ ↦ hB) s
  have hfin : volume ({(0 : ℝ), b p₀} : Set ℝ) = 0 :=
    (Set.toFinite ({(0 : ℝ), b p₀} : Set ℝ)).measure_zero volume
  have hlim : ∀ᵐ s ∂volume,
      Tendsto (fun p ↦ Set.indicator (Set.Ioo (0 : ℝ) (b p)) (F p) s) (𝓝[D] p₀)
        (𝓝 (Set.indicator (Set.Ioo (0 : ℝ) (b p₀)) (F p₀) s)) := by
    have hae : ∀ᵐ s ∂volume, s ∉ ({(0 : ℝ), b p₀} : Set ℝ) :=
      compl_mem_ae_iff.mpr (by simpa using hfin)
    refine hae.mono fun s hs ↦ ?_
    have hs0 : s ≠ 0 := fun h ↦ hs (by simp [h])
    have hsb : s ≠ b p₀ := fun h ↦ hs (by simp [h])
    rcases lt_or_gt_of_ne hs0 with hs_neg | hs_pos
    · have hev : ∀ p : α, Set.indicator (Set.Ioo (0 : ℝ) (b p)) (F p) s = 0 := fun p ↦ by
        have hnot : s ∉ Set.Ioo (0 : ℝ) (b p) := fun h ↦ not_lt.mpr hs_neg.le h.1
        exact Set.indicator_of_notMem hnot (F p)
      simp_rw [hev]
      exact tendsto_const_nhds
    · rcases lt_or_gt_of_ne hsb with hs_lt | hs_gt
      · have hs_mem : s ∈ Set.Ioo (0 : ℝ) (b p₀) := ⟨hs_pos, hs_lt⟩
        rw [Set.indicator_of_mem hs_mem]
        have hlt_ev : ∀ᶠ p in 𝓝[D] p₀, s < b p :=
          (hb_cont p₀ hp₀).eventually (Ioi_mem_nhds hs_lt)
        refine (hF_lim p₀ hp₀ s hs_mem).congr' ?_
        filter_upwards [hlt_ev] with p hp
        have hmem : s ∈ Set.Ioo (0 : ℝ) (b p) := ⟨hs_pos, hp⟩
        exact (Set.indicator_of_mem hmem (F p)).symm
      · have hs_not : s ∉ Set.Ioo (0 : ℝ) (b p₀) := fun h ↦ not_lt.mpr hs_gt.le h.2
        rw [Set.indicator_of_notMem hs_not]
        have hgt_ev : ∀ᶠ p in 𝓝[D] p₀, b p < s :=
          (hb_cont p₀ hp₀).eventually (Iio_mem_nhds hs_gt)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hgt_ev] with p hp
        have hnot : s ∉ Set.Ioo (0 : ℝ) (b p) := fun h ↦ not_lt.mpr hp.le h.2
        exact (Set.indicator_of_notMem hnot (F p)).symm
  exact tendsto_integral_filter_of_dominated_convergence bound hmeas hle hbound_int hlim

/-- Fiberwise continuity of `formKernelHSNorm` on a single `Hom(⋀^p V, ⋀^p W)` fiber. -/
theorem continuous_formKernelHSNorm_fiber {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {p : ℕ} :
    Continuous (fun A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ) ↦
      formKernelHSNorm A) := by
  let e := stdOrthonormalBasis ℝ (⋀[ℝ]^p V)
  let Φ : ((V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) →ₗ[ℝ]
      PiLp 2 (fun _ : Fin (Module.finrank ℝ (⋀[ℝ]^p V)) ↦ ⋀[ℝ]^p W) :=
    { toFun := fun A ↦ WithLp.toLp 2 (fun i ↦ formKernelToExtPow A (e i))
      map_add' := fun A B ↦ by ext i; simp
      map_smul' := fun c A ↦ by ext i; simp }
  have hnorm : ∀ A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ),
      ‖Φ.toContinuousLinearMap A‖ = formKernelHSNorm A := fun A ↦ by
    have hsq : ‖Φ.toContinuousLinearMap A‖ ^ 2 = (formKernelHSNorm A) ^ 2 := by
      rw [formKernelHSNorm_sq, formKernelHSInner_eq_sum e, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Φ]
    nlinarith [norm_nonneg (Φ.toContinuousLinearMap A), formKernelHSNorm_nonneg A]
  exact Φ.toContinuousLinearMap.continuous.norm.congr hnorm

end IndicatorContinuity

section FrameFiberBounds

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

/-- Inverse continuous linear map recovering a fiber kernel from its `frameKernelCoord` matrix. -/
def frameKernelCoordInv (Qx Py : NormalFramePatch hdim o) {x y : M}
    (hx : x ∈ Qx.frameSet) (hy : y ∈ Py.frameSet) :
    (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) →L[ℝ]
      FormKernelFiber 𝓘(ℝ, E) (2 * k) x y :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦
        ((extToForm (Qx.frameBasisAt hx) (2 * k)).toContinuousLinearMap.comp A).comp
          (formToExt (Py.frameBasisAt hy) (2 * k)).toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext v; simp
      map_smul' := fun _ _ ↦ by ext v; simp }

@[simp]
theorem frameKernelCoordInv_frameKernelCoord (Qx Py : NormalFramePatch hdim o) {x y : M}
    (hx : x ∈ Qx.frameSet) (hy : y ∈ Py.frameSet)
    (K : FormKernelFiber 𝓘(ℝ, E) (2 * k) x y) :
    frameKernelCoordInv Qx Py hx hy (frameKernelCoord Qx Py hx hy K) = K := by
  ext v
  simp only [frameKernelCoordInv, frameKernelCoord_def,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.comp_apply, extToForm_formToExt]

/-- On a single fiber `(x, y)`, the operator norm of a kernel is bounded by a constant multiple of
its Hilbert–Schmidt norm. -/
theorem exists_opNorm_le_mul_formKernelHSNorm (C : NormalFrameCover hdim o) (x y : M) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ A : FormKernelFiber 𝓘(ℝ, E) (2 * k) x y,
      ‖A‖ ≤ c * formKernelHSNorm A := by
  obtain ⟨ix, hix⟩ := C.exists_mem_support x
  obtain ⟨iy, hiy⟩ := C.exists_mem_support y
  let Qx := C.patch ix
  let Py := C.patch iy
  have hx : x ∈ Qx.frameSet := Qx.baseSet_subset_frameSet (C.support_subset_baseSet ix hix)
  have hy : y ∈ Py.frameSet := Py.baseSet_subset_frameSet (C.support_subset_baseSet iy hiy)
  refine ⟨‖frameKernelCoordInv Qx Py hx hy‖, ContinuousLinearMap.opNorm_nonneg _, fun A ↦ ?_⟩
  calc ‖A‖
      = ‖frameKernelCoordInv Qx Py hx hy (frameKernelCoord Qx Py hx hy A)‖ := by
        rw [frameKernelCoordInv_frameKernelCoord]
    _ ≤ ‖frameKernelCoordInv Qx Py hx hy‖ * ‖frameKernelCoord Qx Py hx hy A‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖frameKernelCoordInv Qx Py hx hy‖ * formKernelHSNorm A :=
        mul_le_mul_of_nonneg_left (norm_frameKernelCoord_le_formKernelHSNorm Qx Py hx hy A)
          (ContinuousLinearMap.opNorm_nonneg _)

end FrameFiberBounds

section ParametrixVolterra

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

/-- Measurability of `s ↦ iteratedFDeriv ℝ j` of `spatialKernelComp (parametrix C N (t - s)) (H s)`
on any subinterval `Set.Ioo a b ⊆ Set.Ioo 0 t`. -/
private theorem aestronglyMeasurable_iteratedFDeriv_parametrix_comp
    (C : NormalFrameCover hdim o) (N : ℕ) {T : ℝ} {m : ℕ}
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    (Qx Py : NormalFramePatch hdim o)
    {t a b : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) (ha : 0 ≤ a) (hb : b ≤ t)
    {y : M} (hy : y ∈ Py.frameSet)
    {u : EuclideanSpace ℝ (Fin (4 * k))} (hu : u ∈ Qx.frameCoord) (j : ℕ) :
    AEStronglyMeasurable
      (fun s ↦ iteratedFDeriv ℝ j
        (fun u' ↦ kernelInFrame Qx Py
          (spatialKernelComp (parametrix C N (t - s)) (H s)) u' y) u)
      (volume.restrict (Set.Ioo a b)) := by
  have hsub : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) t := fun s hs ↦
    ⟨lt_of_le_of_lt ha hs.1, lt_of_lt_of_le hs.2 hb⟩
  have hcont0 : ∀ u' ∈ Qx.frameCoord,
      AEStronglyMeasurable
        (fun s ↦ kernelInFrame Qx Py
          (spatialKernelComp (parametrix C N (t - s)) (H s)) u' y)
        (volume.restrict (Set.Ioo a b)) := fun u' hu' ↦ by
    have hjoint := continuousOn_kernelInFrame_spatialKernelComp_parametrix_joint C N hH Qx Py
    let gmap : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
        EuclideanSpace ℝ (Fin (4 * k)) := fun s ↦ (t - s, s, u', Py.chartToV y)
    have hg_cont : Continuous gmap :=
      (continuous_const.sub continuous_id).prodMk
        (continuous_id.prodMk (continuous_const.prodMk continuous_const))
    have hmaps : Set.MapsTo gmap (Set.Ioo a b)
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioc (0 : ℝ) T ×ˢ Qx.frameCoord ×ˢ Py.frameCoord) := fun s hs ↦ by
      have hs0 := hsub hs
      exact ⟨Set.mem_Ioi.mpr (sub_pos.mpr hs0.2), ⟨hs0.1, hs0.2.le.trans ht.2⟩,
        hu', Py.chartToV_mem_frameCoord hy⟩
    exact ((hjoint.comp hg_cont.continuousOn hmaps).congr fun s _ ↦ by
      simp only [Function.comp_apply, gmap, Py.chartFromV_chartToV hy]).aestronglyMeasurable
        measurableSet_Ioo
  have hdiff : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)),
      ContDiffOn ℝ (j : WithTop ℕ∞)
        (fun u' ↦ kernelInFrame Qx Py
          (spatialKernelComp (parametrix C N (t - s)) (H s)) u' y) Qx.frameCoord := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs0 := hsub hs
    exact ((contDiffOn_kernelInFrame_spatialKernelComp_parametrix C N hH Qx Py
      ⟨hs0.1, hs0.2.le.trans ht.2⟩ hy).comp (contDiffOn_const.prodMk contDiffOn_id)
      fun u' hu' ↦ ⟨Set.mem_Ioi.mpr (sub_pos.mpr hs0.2), hu'⟩).of_le
      (by norm_cast; exact le_top)
  exact aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable Qx.isOpen_frameCoord
    hcont0 hdiff j le_rfl u hu

/-- Global uniform Hilbert–Schmidt `O(s²)` bound for `spatialKernelComp (parametrix C N τ) (H s)`
across `τ, s ∈ (0, T]`. -/
theorem exists_bound_hsNorm_spatialKernelComp_parametrix
    (C : NormalFrameCover hdim o) (N : ℕ) {T : ℝ} (hT : 0 < T) {m : ℕ}
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ ∈ Set.Ioc (0 : ℝ) T, ∀ s ∈ Set.Ioc (0 : ℝ) T, ∀ x y : M,
      formKernelHSNorm (spatialKernelComp (parametrix C N τ) (H s) x y) ≤ B * s ^ 2 := by
  obtain ⟨Bk, hBk_nn, hBk⟩ := exists_bound_integral_formKernelHSNorm_parametrix C N hT
  obtain ⟨BH, hBH_nn, hBH⟩ := hH.exists_bound_hsNorm C
  refine ⟨Bk * BH, mul_nonneg hBk_nn hBH_nn, fun τ hτ s hs x y ↦ ?_⟩
  have hint := integrable_parametrix_comp_regular C N hH hτ.1 hs x y
  have h1 := formKernelHSNorm_integral_le hint
  have hcont_c := continuous_comp_regular_of_kernelInFrame_continuousOn C hH (A := parametrix C N τ)
    (fun a b ↦ (contDiffOn_kernelInFrame_parametrix_joint C N (C.patch a)
      (C.patch b)).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hp ↦ ⟨hτ.1, hp.1, hp.2⟩) hs x y
  have hmeas_lhs : AEStronglyMeasurable
      (fun z ↦ formKernelHSNorm ((parametrix C N τ x z).comp (H s z y)))
      (riemannianVolume 𝓘(ℝ, E) M) :=
    (continuous_formKernelHSNorm_fiber.comp hcont_c).aestronglyMeasurable
  have hint_hs : Integrable (fun z ↦ formKernelHSNorm (parametrix C N τ x z) * (BH * s ^ 2))
      (riemannianVolume 𝓘(ℝ, E) M) := (hBk τ hτ x).1.mul_const _
  have hle_pt : ∀ z : M,
      formKernelHSNorm ((parametrix C N τ x z).comp (H s z y)) ≤
        formKernelHSNorm (parametrix C N τ x z) * (BH * s ^ 2) := fun z ↦
    (formKernelHSNorm_comp_le (parametrix C N τ x z) (H s z y)).trans
      (mul_le_mul_of_nonneg_left (hBH s hs z y) (formKernelHSNorm_nonneg _))
  have hint_lhs : Integrable
      (fun z ↦ formKernelHSNorm ((parametrix C N τ x z).comp (H s z y)))
      (riemannianVolume 𝓘(ℝ, E) M) :=
    hint_hs.mono' hmeas_lhs (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (formKernelHSNorm_nonneg _)]
      exact hle_pt z)
  calc formKernelHSNorm (spatialKernelComp (parametrix C N τ) (H s) x y)
      ≤ ∫ z, formKernelHSNorm ((parametrix C N τ x z).comp (H s z y))
          ∂riemannianVolume 𝓘(ℝ, E) M := by rw [spatialKernelComp_def]; exact h1
    _ ≤ ∫ z, formKernelHSNorm (parametrix C N τ x z) * (BH * s ^ 2)
          ∂riemannianVolume 𝓘(ℝ, E) M := integral_mono hint_lhs hint_hs hle_pt
    _ = (∫ z, formKernelHSNorm (parametrix C N τ x z) ∂riemannianVolume 𝓘(ℝ, E) M) *
          (BH * s ^ 2) := integral_mul_const _ _
    _ ≤ Bk * (BH * s ^ 2) := mul_le_mul_of_nonneg_right (hBk τ hτ x).2 (by positivity)
    _ = Bk * BH * s ^ 2 := by ring

/-- Continuity on `(0, t)` of `s ↦ spatialKernelComp (parametrix C N (t - s)) (H s) x y`. -/
theorem continuousOn_spatialKernelComp_parametrix_s
    (C : NormalFrameCover hdim o) (N : ℕ) {T : ℝ} {m : ℕ}
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) (x y : M) :
    ContinuousOn (fun s ↦ spatialKernelComp (parametrix C N (t - s)) (H s) x y)
      (Set.Ioo (0 : ℝ) t) := by
  obtain ⟨ix, hix⟩ := C.exists_mem_support x
  obtain ⟨iy, hiy⟩ := C.exists_mem_support y
  let Qx := C.patch ix
  let Py := C.patch iy
  have hx : x ∈ Qx.frameSet := Qx.baseSet_subset_frameSet (C.support_subset_baseSet ix hix)
  have hy : y ∈ Py.frameSet := Py.baseSet_subset_frameSet (C.support_subset_baseSet iy hiy)
  have hjoint := continuousOn_kernelInFrame_spatialKernelComp_parametrix_joint C N hH Qx Py
  let gmap : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) :=
    fun s ↦ (t - s, s, Qx.chartToV x, Py.chartToV y)
  have hg_cont : ContinuousOn gmap (Set.Ioo (0 : ℝ) t) :=
    ((continuous_const.sub continuous_id).prodMk
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn
  have hg_maps : Set.MapsTo gmap (Set.Ioo (0 : ℝ) t)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioc (0 : ℝ) T ×ˢ Qx.frameCoord ×ˢ Py.frameCoord) := fun s hs ↦
    ⟨Set.mem_Ioi.mpr (sub_pos.mpr hs.2), ⟨hs.1, hs.2.le.trans ht.2⟩,
      Qx.chartToV_mem_frameCoord hx, Py.chartToV_mem_frameCoord hy⟩
  have hcomp := (frameKernelCoordInv Qx Py hx hy).continuous.comp_continuousOn
    (hjoint.comp hg_cont hg_maps)
  refine hcomp.congr fun s _ ↦ ?_
  symm
  change frameKernelCoordInv Qx Py hx hy
      (kernelInFrame Qx Py (spatialKernelComp (parametrix C N (t - s)) (H s))
        (Qx.chartToV x) (Py.chartFromV (Py.chartToV y))) = _
  rw [Py.chartFromV_chartToV hy, kernelInFrame_of_mem Qx Py _ (Qx.chartToV_mem_frameCoord hx) hy]
  have hcongr : ∀ {x' : M} (hx' : x' ∈ Qx.frameSet), x' = x →
      frameKernelCoordInv Qx Py hx hy (frameKernelCoord Qx Py hx' hy
        (spatialKernelComp (parametrix C N (t - s)) (H s) x' y)) =
      spatialKernelComp (parametrix C N (t - s)) (H s) x y := by
    rintro _ _ rfl
    exact frameKernelCoordInv_frameKernelCoord Qx Py hx hy _
  exact hcongr _ (Qx.chartFromV_chartToV hx)

/-- `IntegrableOn` of `s ↦ spatialKernelComp (parametrix C N (t - s)) (H s) x y` on any
subinterval `Set.Ioo a b ⊆ Set.Ioo 0 t`. -/
theorem integrableOn_spatialKernelComp_parametrix
    (C : NormalFrameCover hdim o) (N : ℕ) {T : ℝ} (hT : 0 < T) {m : ℕ}
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    {t a b : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) (ha : 0 ≤ a) (hb : b ≤ t) (x y : M) :
    IntegrableOn (fun s ↦ spatialKernelComp (parametrix C N (t - s)) (H s) x y)
      (Set.Ioo a b) := by
  have hsub : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) t := fun s hs ↦
    ⟨lt_of_le_of_lt ha hs.1, lt_of_lt_of_le hs.2 hb⟩
  obtain ⟨B, hB_nn, hB⟩ := exists_bound_hsNorm_spatialKernelComp_parametrix C N hT hH
  obtain ⟨c, hc_nn, hc_le⟩ := exists_opNorm_le_mul_formKernelHSNorm C x y
  have hmeas : AEStronglyMeasurable
      (fun s ↦ spatialKernelComp (parametrix C N (t - s)) (H s) x y)
      (volume.restrict (Set.Ioo a b)) :=
    ((continuousOn_spatialKernelComp_parametrix_s C N hH ht x y).mono hsub).aestronglyMeasurable
      measurableSet_Ioo
  have hconst : IntegrableOn (fun _ : ℝ ↦ c * (B * T ^ 2)) (Set.Ioo a b) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  refine hconst.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs0 : s ∈ Set.Ioo (0 : ℝ) t := hsub hs
  have hts : t - s ∈ Set.Ioc (0 : ℝ) T := ⟨sub_pos.mpr hs0.2, by linarith [hs0.1, ht.2]⟩
  have hsI : s ∈ Set.Ioc (0 : ℝ) T := ⟨hs0.1, hs0.2.le.trans ht.2⟩
  calc ‖spatialKernelComp (parametrix C N (t - s)) (H s) x y‖
      ≤ c * formKernelHSNorm (spatialKernelComp (parametrix C N (t - s)) (H s) x y) := hc_le _
    _ ≤ c * (B * s ^ 2) := mul_le_mul_of_nonneg_left (hB (t - s) hts s hsI x y) hc_nn
    _ ≤ c * (B * T ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.1.le hsI.2 2) hB_nn) hc_nn

/-- Global `O(t³)` Hilbert–Schmidt norm bound for `formKernelConv (parametrix C N) H`. -/
theorem exists_bound_hsNorm_formKernelConv_parametrix
    (C : NormalFrameCover hdim o) (N : ℕ) {T : ℝ} (hT : 0 < T) {m : ℕ}
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ x y : M,
      formKernelHSNorm (formKernelConv (parametrix C N) H t x y) ≤ B * t ^ 3 := by
  obtain ⟨B, hB_nn, hB⟩ := exists_bound_hsNorm_spatialKernelComp_parametrix C N hT hH
  refine ⟨B / 3, by positivity, fun t ht x y ↦ ?_⟩
  rw [formKernelConv_def]
  have hint := integrableOn_spatialKernelComp_parametrix C N hT hH ht le_rfl le_rfl x y
  have h1 := formKernelHSNorm_integral_le hint
  have hbd_int : IntegrableOn (fun s : ℝ ↦ B * s ^ 2) (Set.Ioo (0 : ℝ) t) :=
    (continuous_const.mul (continuous_pow 2)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have hmeas_lhs : AEStronglyMeasurable
      (fun s ↦ formKernelHSNorm (spatialKernelComp (parametrix C N (t - s)) (H s) x y))
      (volume.restrict (Set.Ioo (0 : ℝ) t)) :=
    (continuous_formKernelHSNorm_fiber.comp_continuousOn
      (continuousOn_spatialKernelComp_parametrix_s C N hH ht x y)).aestronglyMeasurable
        measurableSet_Ioo
  have hle_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) t)),
      formKernelHSNorm (spatialKernelComp (parametrix C N (t - s)) (H s) x y) ≤ B * s ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hB (t - s) ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩ s ⟨hs.1, hs.2.le.trans ht.2⟩ x y
  have hint_lhs : IntegrableOn
      (fun s ↦ formKernelHSNorm (spatialKernelComp (parametrix C N (t - s)) (H s) x y))
      (Set.Ioo (0 : ℝ) t) :=
    hbd_int.mono' hmeas_lhs (hle_ae.mono fun s hs ↦ by
      rwa [Real.norm_of_nonneg (formKernelHSNorm_nonneg _)])
  have hsq_int : ∫ s in Set.Ioo (0 : ℝ) t, s ^ 2 = t ^ 3 / 3 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le, integral_pow]
    norm_num
  calc formKernelHSNorm (∫ s in Set.Ioo (0 : ℝ) t,
          spatialKernelComp (parametrix C N (t - s)) (H s) x y)
      ≤ ∫ s in Set.Ioo (0 : ℝ) t,
          formKernelHSNorm (spatialKernelComp (parametrix C N (t - s)) (H s) x y) := h1
    _ ≤ ∫ s in Set.Ioo (0 : ℝ) t, B * s ^ 2 := integral_mono_ae hint_lhs hbd_int hle_ae
    _ = B * ∫ s in Set.Ioo (0 : ℝ) t, s ^ 2 := integral_const_mul B _
    _ = B / 3 * t ^ 3 := by rw [hsq_int]; ring

/-- Unified `C^m` spatial regularity and exact `iteratedFDeriv` commutation for integrals over
`Set.Ioo a b ⊆ Set.Ioo 0 t` of `spatialKernelComp (parametrix C N (t - s)) (H s)`. -/
theorem contDiffOn_and_iteratedFDeriv_setIntegral_parametrix
    (C : NormalFrameCover hdim o) (N m : ℕ) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    (Qx Py : NormalFramePatch hdim o)
    {t a b : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) (ha : 0 ≤ a) (hb : b ≤ t)
    {y : M} (hy : y ∈ Py.frameSet) :
    ContDiffOn ℝ (m : WithTop ℕ∞)
      (fun u ↦ ∫ s in Set.Ioo a b,
        kernelInFrame Qx Py (spatialKernelComp (parametrix C N (t - s)) (H s)) u y)
      Qx.frameCoord ∧
    ∀ u ∈ Qx.frameCoord, ∀ j ≤ m,
      iteratedFDeriv ℝ j
        (fun u' ↦ ∫ s in Set.Ioo a b,
          kernelInFrame Qx Py (spatialKernelComp (parametrix C N (t - s)) (H s)) u' y) u =
        ∫ s in Set.Ioo a b,
          iteratedFDeriv ℝ j
            (fun u' ↦ kernelInFrame Qx Py
              (spatialKernelComp (parametrix C N (t - s)) (H s)) u' y) u := by
  let F : EuclideanSpace ℝ (Fin (4 * k)) → ℝ →
      (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
    fun u s ↦ kernelInFrame Qx Py (spatialKernelComp (parametrix C N (t - s)) (H s)) u y
  have hsub_oo : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) t := fun s hs ↦
    ⟨lt_of_le_of_lt ha hs.1, lt_of_lt_of_le hs.2 hb⟩
  have hloc : ∀ u₀ ∈ Qx.frameCoord, ∃ r > 0, Metric.ball u₀ r ⊆ Qx.frameCoord ∧
      ContDiffOn ℝ (m : WithTop ℕ∞) (fun u ↦ ∫ s in Set.Ioo a b, F u s) (Metric.ball u₀ r) ∧
      ∀ u ∈ Metric.ball u₀ r, ∀ j ≤ m,
        iteratedFDeriv ℝ j (fun u' ↦ ∫ s in Set.Ioo a b, F u' s) u =
          ∫ s in Set.Ioo a b, iteratedFDeriv ℝ j (F · s) u := fun u₀ hu₀ ↦ by
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp Qx.isOpen_frameCoord u₀ hu₀
    have hcb_sub : Metric.closedBall u₀ (ρ / 2) ⊆ Qx.frameCoord := fun u hu ↦
      hρ_sub (Metric.closedBall_subset_ball (by linarith) hu)
    obtain ⟨B, hB_nn, hB_le⟩ := exists_bound_iteratedFDeriv_spatialKernelComp_parametrix
      C N m hT hH Qx Py (isCompact_closedBall u₀ (ρ / 2)) hcb_sub
    have hF_diff : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)),
        ContDiffOn ℝ (m : WithTop ℕ∞) (F · s) (Metric.ball u₀ (ρ / 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs0 := hsub_oo hs
      have hcd := (contDiffOn_kernelInFrame_spatialKernelComp_parametrix C N hH Qx Py
        ⟨hs0.1, hs0.2.le.trans ht.2⟩ hy).comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun u hu ↦ ⟨Set.mem_Ioi.mpr (sub_pos.mpr hs0.2),
          hcb_sub (Metric.ball_subset_closedBall hu)⟩)
      exact hcd.of_le (by norm_cast; exact le_top)
    have hF_meas : ∀ u ∈ Metric.ball u₀ (ρ / 2), ∀ i : ℕ, (i : WithTop ℕ∞) ≤ (m : ℕ∞) →
        AEStronglyMeasurable (fun s ↦ iteratedFDeriv ℝ i (F · s) u)
          (volume.restrict (Set.Ioo a b)) := fun u hu i _ ↦
      aestronglyMeasurable_iteratedFDeriv_parametrix_comp C N hH Qx Py ht ha hb hy
        (hcb_sub (Metric.ball_subset_closedBall hu)) i
    have hF_bd : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)),
        ∀ u ∈ Metric.ball u₀ (ρ / 2), ∀ i : ℕ, (i : WithTop ℕ∞) ≤ (m : ℕ∞) →
          ‖iteratedFDeriv ℝ i (F · s) u‖ ≤ B * T ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs u hu i hi
      have hs0 := hsub_oo hs
      have hi' : i ≤ m := by exact_mod_cast hi
      have h1 := hB_le (t - s) ⟨sub_pos.mpr hs0.2, by linarith [hs0.1, ht.2]⟩
        s ⟨hs0.1, hs0.2.le.trans ht.2⟩ y hy u (Metric.ball_subset_closedBall hu) i hi'
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hB_nn)
      exact pow_le_pow_left₀ hs0.1.le (hs0.2.le.trans ht.2) 2
    obtain ⟨hcd, hder⟩ := contDiffOn_integral_and_iteratedFDeriv_eq (n := (m : ℕ∞))
      Metric.isOpen_ball hF_diff hF_meas hF_bd
      (fun _ _ ↦ integrableOn_const (by simp [Real.volume_Ioo]))
    exact ⟨ρ / 2, by linarith, Metric.ball_subset_closedBall.trans hcb_sub, hcd,
      fun u hu j hj ↦ hder u hu j (by exact_mod_cast hj)⟩
  refine ⟨fun u₀ hu₀ ↦ ?_, fun u₀ hu₀ j hj ↦ ?_⟩
  · obtain ⟨r, hr, _, hcd, _⟩ := hloc u₀ hu₀
    exact (hcd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).contDiffWithinAt
  · obtain ⟨r, hr, _, _, hder⟩ := hloc u₀ hu₀
    exact hder u₀ (Metric.mem_ball_self hr) j hj

private theorem kernelInFrame_formKernelConv_eq_integral
    (C : NormalFrameCover hdim o) (N : ℕ) {T : ℝ} (hT : 0 < T) {m : ℕ}
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    (Qx Py : NormalFramePatch hdim o)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) {u : EuclideanSpace ℝ (Fin (4 * k))}
    (hu : u ∈ Qx.frameCoord) {y : M} (hy : y ∈ Py.frameSet) :
    kernelInFrame Qx Py (formKernelConv (parametrix C N) H t) u y =
      ∫ s in Set.Ioo (0 : ℝ) t,
        kernelInFrame Qx Py (spatialKernelComp (parametrix C N (t - s)) (H s)) u y := by
  have hfun : formKernelConv (parametrix C N) H t = fun x' y' ↦
      ∫ s in Set.Ioo (0 : ℝ) t, spatialKernelComp (parametrix C N (t - s)) (H s) x' y' :=
    funext fun x' ↦ funext fun y' ↦ formKernelConv_def (parametrix C N) H t x' y'
  rw [hfun]
  exact kernelInFrame_integral Qx Py hu hy
    (integrableOn_spatialKernelComp_parametrix C N hT hH ht le_rfl le_rfl (Qx.chartFromV u) y)

private theorem kernelInFrame_formKernelConvTrunc_eq_integral
    (C : NormalFrameCover hdim o) (N : ℕ) {T : ℝ} (hT : 0 < T) {m : ℕ}
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    (Qx Py : NormalFramePatch hdim o)
    {ε t : ℝ} (hε : 0 ≤ ε) (ht : t ∈ Set.Ioc (0 : ℝ) T) {u : EuclideanSpace ℝ (Fin (4 * k))}
    (hu : u ∈ Qx.frameCoord) {y : M} (hy : y ∈ Py.frameSet) :
    kernelInFrame Qx Py (formKernelConvTrunc ε (parametrix C N) H t) u y =
      ∫ s in Set.Ioo (0 : ℝ) (t - ε),
        kernelInFrame Qx Py (spatialKernelComp (parametrix C N (t - s)) (H s)) u y := by
  have hfun : formKernelConvTrunc ε (parametrix C N) H t = fun x' y' ↦
      ∫ s in Set.Ioo (0 : ℝ) (t - ε),
        spatialKernelComp (parametrix C N (t - s)) (H s) x' y' :=
    funext fun x' ↦ funext fun y' ↦ formKernelConvTrunc_def ε (parametrix C N) H t x' y'
  rw [hfun]
  exact kernelInFrame_integral Qx Py hu hy
    (integrableOn_spatialKernelComp_parametrix C N hT hH ht le_rfl (by linarith)
      (Qx.chartFromV u) y)

theorem contDiffOn_kernelInFrame_formKernelConv_parametrix
    (C : NormalFrameCover hdim o) (N m : ℕ) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    (Qx Py : NormalFramePatch hdim o)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) {y : M} (hy : y ∈ Py.frameSet) :
    ContDiffOn ℝ (m : WithTop ℕ∞)
      (fun u ↦ kernelInFrame Qx Py (formKernelConv (parametrix C N) H t) u y) Qx.frameCoord :=
  (contDiffOn_and_iteratedFDeriv_setIntegral_parametrix C N m hT hH Qx Py
    ht le_rfl le_rfl hy).1.congr fun _ hu ↦
    kernelInFrame_formKernelConv_eq_integral C N hT hH Qx Py ht hu hy

theorem iteratedFDeriv_kernelInFrame_formKernelConv_parametrix
    (C : NormalFrameCover hdim o) (N m : ℕ) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    (Qx Py : NormalFramePatch hdim o)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) {y : M} (hy : y ∈ Py.frameSet)
    {u : EuclideanSpace ℝ (Fin (4 * k))} (hu : u ∈ Qx.frameCoord) {j : ℕ} (hj : j ≤ m) :
    iteratedFDeriv ℝ j
        (fun u' ↦ kernelInFrame Qx Py (formKernelConv (parametrix C N) H t) u' y) u =
      ∫ s in Set.Ioo (0 : ℝ) t,
        iteratedFDeriv ℝ j
          (fun u' ↦ kernelInFrame Qx Py
            (spatialKernelComp (parametrix C N (t - s)) (H s)) u' y) u := by
  have hEv : (fun u' ↦ kernelInFrame Qx Py (formKernelConv (parametrix C N) H t) u' y) =ᶠ[𝓝 u]
      (fun u' ↦ ∫ s in Set.Ioo (0 : ℝ) t,
        kernelInFrame Qx Py (spatialKernelComp (parametrix C N (t - s)) (H s)) u' y) := by
    filter_upwards [Qx.isOpen_frameCoord.mem_nhds hu] with u' hu'
    exact kernelInFrame_formKernelConv_eq_integral C N hT hH Qx Py ht hu' hy
  rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hEv j).eq_of_nhds]
  exact (contDiffOn_and_iteratedFDeriv_setIntegral_parametrix C N m hT hH Qx Py
    ht le_rfl le_rfl hy).2 u hu j hj

theorem contDiffOn_kernelInFrame_formKernelConvTrunc_parametrix
    (C : NormalFrameCover hdim o) (N m : ℕ) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    (Qx Py : NormalFramePatch hdim o)
    {ε t : ℝ} (hε : 0 ≤ ε) (ht : t ∈ Set.Ioc (0 : ℝ) T) {y : M} (hy : y ∈ Py.frameSet) :
    ContDiffOn ℝ (m : WithTop ℕ∞)
      (fun u ↦ kernelInFrame Qx Py (formKernelConvTrunc ε (parametrix C N) H t) u y)
      Qx.frameCoord :=
  (contDiffOn_and_iteratedFDeriv_setIntegral_parametrix C N m hT hH Qx Py
    ht le_rfl (by linarith) hy).1.congr fun _ hu ↦
    kernelInFrame_formKernelConvTrunc_eq_integral C N hT hH Qx Py hε ht hu hy

theorem iteratedFDeriv_kernelInFrame_formKernelConvTrunc_parametrix
    (C : NormalFrameCover hdim o) (N m : ℕ) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    (Qx Py : NormalFramePatch hdim o)
    {ε t : ℝ} (hε : 0 ≤ ε) (ht : t ∈ Set.Ioc (0 : ℝ) T) {y : M} (hy : y ∈ Py.frameSet)
    {u : EuclideanSpace ℝ (Fin (4 * k))} (hu : u ∈ Qx.frameCoord) {j : ℕ} (hj : j ≤ m) :
    iteratedFDeriv ℝ j
        (fun u' ↦ kernelInFrame Qx Py (formKernelConvTrunc ε (parametrix C N) H t) u' y) u =
      ∫ s in Set.Ioo (0 : ℝ) (t - ε),
        iteratedFDeriv ℝ j
          (fun u' ↦ kernelInFrame Qx Py
            (spatialKernelComp (parametrix C N (t - s)) (H s)) u' y) u := by
  have hEv : (fun u' ↦
        kernelInFrame Qx Py (formKernelConvTrunc ε (parametrix C N) H t) u' y) =ᶠ[𝓝 u]
      (fun u' ↦ ∫ s in Set.Ioo (0 : ℝ) (t - ε),
        kernelInFrame Qx Py (spatialKernelComp (parametrix C N (t - s)) (H s)) u' y) := by
    filter_upwards [Qx.isOpen_frameCoord.mem_nhds hu] with u' hu'
    exact kernelInFrame_formKernelConvTrunc_eq_integral C N hT hH Qx Py hε ht hu' hy
  rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hEv j).eq_of_nhds]
  exact (contDiffOn_and_iteratedFDeriv_setIntegral_parametrix C N m hT hH Qx Py
    ht le_rfl (by linarith) hy).2 u hu j hj

/-- Uniform `C^m` `O(t³)` derivative bound for `formKernelConv (parametrix C N) H` on compact
`Kx ⊆ Qx.frameCoord`. -/
theorem exists_bound_iteratedFDeriv_formKernelConv_parametrix
    (C : NormalFrameCover hdim o) (N m : ℕ) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    (Qx Py : NormalFramePatch hdim o)
    {Kx : Set (EuclideanSpace ℝ (Fin (4 * k)))} (hKx : IsCompact Kx)
    (hKx_sub : Kx ⊆ Qx.frameCoord) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ y ∈ Py.frameSet, ∀ u ∈ Kx, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j
        (fun u' ↦ kernelInFrame Qx Py (formKernelConv (parametrix C N) H t) u' y) u‖ ≤
        B * t ^ 3 := by
  obtain ⟨B, hB_nn, hB_le⟩ := exists_bound_iteratedFDeriv_spatialKernelComp_parametrix
    C N m hT hH Qx Py hKx hKx_sub
  refine ⟨B / 3, by positivity, fun t ht y hy u hu j hj ↦ ?_⟩
  rw [iteratedFDeriv_kernelInFrame_formKernelConv_parametrix C N m hT hH Qx Py ht hy
    (hKx_sub hu) hj]
  have hbd_int : IntegrableOn (fun s : ℝ ↦ B * s ^ 2) (Set.Ioo (0 : ℝ) t) :=
    (continuous_const.mul (continuous_pow 2)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have hmeas := aestronglyMeasurable_iteratedFDeriv_parametrix_comp C N hH Qx Py ht le_rfl le_rfl
    hy (hKx_sub hu) j
  have hle_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) t)),
      ‖iteratedFDeriv ℝ j
        (fun u' ↦ kernelInFrame Qx Py
          (spatialKernelComp (parametrix C N (t - s)) (H s)) u' y) u‖ ≤ B * s ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hB_le (t - s) ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩
      s ⟨hs.1, hs.2.le.trans ht.2⟩ y hy u hu j hj
  have hint_norm : IntegrableOn
      (fun s ↦ ‖iteratedFDeriv ℝ j
        (fun u' ↦ kernelInFrame Qx Py
          (spatialKernelComp (parametrix C N (t - s)) (H s)) u' y) u‖)
      (Set.Ioo (0 : ℝ) t) :=
    hbd_int.mono' hmeas.norm (hle_ae.mono fun s hs ↦ by rwa [Real.norm_of_nonneg (norm_nonneg _)])
  have hsq_int : ∫ s in Set.Ioo (0 : ℝ) t, s ^ 2 = t ^ 3 / 3 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le, integral_pow]
    norm_num
  calc ‖∫ s in Set.Ioo (0 : ℝ) t,
          iteratedFDeriv ℝ j
            (fun u' ↦ kernelInFrame Qx Py
              (spatialKernelComp (parametrix C N (t - s)) (H s)) u' y) u‖
      ≤ ∫ s in Set.Ioo (0 : ℝ) t,
          ‖iteratedFDeriv ℝ j
            (fun u' ↦ kernelInFrame Qx Py
              (spatialKernelComp (parametrix C N (t - s)) (H s)) u' y) u‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in Set.Ioo (0 : ℝ) t, B * s ^ 2 := integral_mono_ae hint_norm hbd_int hle_ae
    _ = B * ∫ s in Set.Ioo (0 : ℝ) t, s ^ 2 := integral_const_mul B _
    _ = B / 3 * t ^ 3 := by rw [hsq_int]; ring

/-- Uniform `O(t² · ε)` bound on all `u`-derivatives of order `0..m` for the tail
`(formKernelConv (parametrix C N) H - formKernelConvTrunc ε (parametrix C N) H)` and `O(t³)`
uniform bound for `formKernelConvTrunc ε`. -/
theorem exists_bound_iteratedFDeriv_formKernelConv_sub_trunc_parametrix
    (C : NormalFrameCover hdim o) (N m : ℕ) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    (Qx Py : NormalFramePatch hdim o)
    {Kx : Set (EuclideanSpace ℝ (Fin (4 * k)))} (hKx : IsCompact Kx)
    (hKx_sub : Kx ⊆ Qx.frameCoord) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ ε : ℝ, 0 < ε → ε < t →
        ∀ y ∈ Py.frameSet, ∀ u ∈ Kx, ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j
              (fun u' ↦ kernelInFrame Qx Py (formKernelConv (parametrix C N) H t) u' y) u -
            iteratedFDeriv ℝ j
              (fun u' ↦ kernelInFrame Qx Py
                (formKernelConvTrunc ε (parametrix C N) H t) u' y) u‖ ≤
            B * t ^ 2 * ε) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ ε : ℝ, 0 ≤ ε → ε < t →
        ∀ y ∈ Py.frameSet, ∀ u ∈ Kx, ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j
            (fun u' ↦ kernelInFrame Qx Py
              (formKernelConvTrunc ε (parametrix C N) H t) u' y) u‖ ≤ B * t ^ 3) := by
  obtain ⟨B, hB_nn, hB_le⟩ := exists_bound_iteratedFDeriv_spatialKernelComp_parametrix
    C N m hT hH Qx Py hKx hKx_sub
  refine ⟨B, hB_nn, fun t ht ε hε hεt y hy u hu j hj ↦ ?_,
    fun t ht ε hε hεt y hy u hu j hj ↦ ?_⟩
  · rw [iteratedFDeriv_kernelInFrame_formKernelConv_parametrix C N m hT hH Qx Py ht hy
        (hKx_sub hu) hj,
      iteratedFDeriv_kernelInFrame_formKernelConvTrunc_parametrix C N m hT hH Qx Py hε.le ht hy
        (hKx_sub hu) hj]
    let g := fun s ↦ iteratedFDeriv ℝ j
      (fun u' ↦ kernelInFrame Qx Py
        (spatialKernelComp (parametrix C N (t - s)) (H s)) u' y) u
    have hmeas := aestronglyMeasurable_iteratedFDeriv_parametrix_comp C N hH Qx Py ht le_rfl le_rfl
      hy (hKx_sub hu) j
    have hg_int : IntegrableOn g (Set.Ioo (0 : ℝ) t) := by
      refine (integrableOn_const (C := B * t ^ 2) (by simp [Real.volume_Ioo])).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact (hB_le (t - s) ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩
        s ⟨hs.1, hs.2.le.trans ht.2⟩ y hy u hu j hj).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2.le 2) hB_nn)
    have h1 : Set.Ioo (0 : ℝ) t = Set.Ioc (0 : ℝ) (t - ε) ∪ Set.Ioo (t - ε) t :=
      (Set.Ioc_union_Ioo_eq_Ioo (by linarith) (by linarith)).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) (t - ε)) (Set.Ioo (t - ε) t) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
    have hint1 : IntegrableOn g (Set.Ioc (0 : ℝ) (t - ε)) :=
      hg_int.mono_set (Set.Ioc_subset_Ioo_right (by linarith))
    have hint2 : IntegrableOn g (Set.Ioo (t - ε) t) :=
      hg_int.mono_set (Set.Ioo_subset_Ioo_left (by linarith))
    have hsplit : (∫ s in Set.Ioo (0 : ℝ) t, g s) - (∫ s in Set.Ioo (0 : ℝ) (t - ε), g s) =
        ∫ s in Set.Ioo (t - ε) t, g s := by
      have hadd : ∫ s in Set.Ioo (0 : ℝ) t, g s =
          (∫ s in Set.Ioc (0 : ℝ) (t - ε), g s) + (∫ s in Set.Ioo (t - ε) t, g s) := by
        rw [h1, setIntegral_union hdisj measurableSet_Ioo hint1 hint2]
      rw [hadd, integral_Ioc_eq_integral_Ioo, add_sub_cancel_left]
    change ‖(∫ s in Set.Ioo (0 : ℝ) t, g s) - (∫ s in Set.Ioo (0 : ℝ) (t - ε), g s)‖ ≤ _
    rw [hsplit]
    calc ‖∫ s in Set.Ioo (t - ε) t, g s‖
        ≤ ∫ s in Set.Ioo (t - ε) t, ‖g s‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Ioo (t - ε) t, (B * t ^ 2) := by
          refine integral_mono_ae hint2.norm (integrableOn_const (by simp [Real.volume_Ioo])) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hs0 : s ∈ Set.Ioo (0 : ℝ) t := ⟨by linarith [hs.1], hs.2⟩
          exact (hB_le (t - s) ⟨sub_pos.mpr hs0.2, by linarith [hs0.1, ht.2]⟩
            s ⟨hs0.1, hs0.2.le.trans ht.2⟩ y hy u hu j hj).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.1.le hs0.2.le 2) hB_nn)
      _ = B * t ^ 2 * ε := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]
          ring
  · rw [iteratedFDeriv_kernelInFrame_formKernelConvTrunc_parametrix C N m hT hH Qx Py hε ht hy
        (hKx_sub hu) hj]
    let g := fun s ↦ iteratedFDeriv ℝ j
      (fun u' ↦ kernelInFrame Qx Py
        (spatialKernelComp (parametrix C N (t - s)) (H s)) u' y) u
    have hmeas := aestronglyMeasurable_iteratedFDeriv_parametrix_comp C N hH Qx Py
      (a := (0 : ℝ)) (b := t - ε) ht le_rfl (by linarith) hy (hKx_sub hu) j
    have hg_int : IntegrableOn g (Set.Ioo (0 : ℝ) (t - ε)) := by
      refine (integrableOn_const (C := B * t ^ 2) (by simp [Real.volume_Ioo])).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs0 : s ∈ Set.Ioo (0 : ℝ) t := ⟨hs.1, by linarith [hs.2]⟩
      exact (hB_le (t - s) ⟨sub_pos.mpr hs0.2, by linarith [hs0.1, ht.2]⟩
        s ⟨hs0.1, hs0.2.le.trans ht.2⟩ y hy u hu j hj).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.1.le hs0.2.le 2) hB_nn)
    calc ‖∫ s in Set.Ioo (0 : ℝ) (t - ε), g s‖
        ≤ ∫ s in Set.Ioo (0 : ℝ) (t - ε), ‖g s‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Ioo (0 : ℝ) (t - ε), (B * t ^ 2) := by
          refine integral_mono_ae hg_int.norm (integrableOn_const (by simp [Real.volume_Ioo])) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hs0 : s ∈ Set.Ioo (0 : ℝ) t := ⟨hs.1, by linarith [hs.2]⟩
          exact (hB_le (t - s) ⟨sub_pos.mpr hs0.2, by linarith [hs0.1, ht.2]⟩
            s ⟨hs0.1, hs0.2.le.trans ht.2⟩ y hy u hu j hj).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.1.le hs0.2.le 2) hB_nn)
      _ = (t - ε) * (B * t ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith), sub_zero]
      _ ≤ t * (B * t ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = B * t ^ 3 := by ring

/-- Joint continuity in `(t, u, w)` on `(0, T] × Qx.frameCoord × Py.frameCoord` for
`formKernelConv (parametrix C N) H`. -/
theorem continuousOn_kernelInFrame_formKernelConv_parametrix_joint
    (C : NormalFrameCover hdim o) (N : ℕ) {T : ℝ} (hT : 0 < T) {m : ℕ}
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    (Qx Py : NormalFramePatch hdim o) :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
        kernelInFrame Qx Py (formKernelConv (parametrix C N) H p.1) p.2.1 (Py.chartFromV p.2.2))
      (Set.Ioc (0 : ℝ) T ×ˢ Qx.frameCoord ×ˢ Py.frameCoord) := by
  let D := Set.Ioc (0 : ℝ) T ×ˢ Qx.frameCoord ×ˢ Py.frameCoord
  obtain ⟨B, hB_nn, hB_le⟩ := exists_bound_hsNorm_spatialKernelComp_parametrix C N hT hH
  have hjoint := continuousOn_kernelInFrame_spatialKernelComp_parametrix_joint C N hH Qx Py
  let F : (ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) → ℝ →
      (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
    fun p s ↦ kernelInFrame Qx Py
      (spatialKernelComp (parametrix C N (p.1 - s)) (H s)) p.2.1 (Py.chartFromV p.2.2)
  have hEq : ∀ p ∈ D,
      kernelInFrame Qx Py (formKernelConv (parametrix C N) H p.1) p.2.1 (Py.chartFromV p.2.2) =
        ∫ s in Set.Ioo (0 : ℝ) p.1, F p s := fun p hp ↦
    kernelInFrame_formKernelConv_eq_integral C N hT hH Qx Py hp.1 hp.2.1
      (Py.chartFromV_mem_frameSet hp.2.2)
  refine (continuousOn_setIntegral_Ioo_of_joint (D := D) (b := Prod.fst) (T := T)
    (B := B * T ^ 2) (by positivity) continuous_fst.continuousOn (fun p hp ↦ hp.1.2)
    ?_ ?_ ?_).congr hEq
  · intro p hp
    let gmap : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * k)) ×
        EuclideanSpace ℝ (Fin (4 * k)) := fun s ↦ (p.1 - s, s, p.2.1, p.2.2)
    have hcont : ContinuousOn (F p) (Set.Ioo (0 : ℝ) p.1) :=
      hjoint.comp
        ((continuous_const.sub continuous_id).prodMk
          (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn
        (fun s hs ↦ ⟨Set.mem_Ioi.mpr (sub_pos.mpr hs.2), ⟨hs.1, hs.2.le.trans hp.1.2⟩,
          hp.2.1, hp.2.2⟩)
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  · intro p hp s hs
    have hts : p.1 - s ∈ Set.Ioc (0 : ℝ) T := ⟨sub_pos.mpr hs.2, by linarith [hs.1, hp.1.2]⟩
    have hsT : s ∈ Set.Ioc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans hp.1.2⟩
    dsimp only [F]
    rw [kernelInFrame_of_mem Qx Py _ hp.2.1 (Py.chartFromV_mem_frameSet hp.2.2)]
    refine (norm_frameKernelCoord_le_formKernelHSNorm Qx Py _ _ _).trans
      ((hB_le (p.1 - s) hts s hsT _ _).trans ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hsT.2 2) hB_nn
  · intro p₀ hp₀ s hs
    let gmap : (ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) →
        ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) :=
      fun p ↦ (p.1 - s, s, p.2.1, p.2.2)
    have hg_cont : Continuous gmap :=
      (continuous_fst.sub continuous_const).prodMk
        (continuous_const.prodMk ((continuous_fst.comp continuous_snd).prodMk
          (continuous_snd.comp continuous_snd)))
    have hg_mem : gmap p₀ ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioc (0 : ℝ) T ×ˢ
        Qx.frameCoord ×ˢ Py.frameCoord :=
      ⟨Set.mem_Ioi.mpr (sub_pos.mpr hs.2), ⟨hs.1, hs.2.le.trans hp₀.1.2⟩, hp₀.2.1, hp₀.2.2⟩
    let U : Set (ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k))) :=
      {p | s < p.1 ∧ p.2.1 ∈ Qx.frameCoord ∧ p.2.2 ∈ Py.frameCoord}
    have hU_open : IsOpen U :=
      (isOpen_Ioi.preimage continuous_fst).inter
        ((Qx.isOpen_frameCoord.preimage (continuous_fst.comp continuous_snd)).inter
          (Py.isOpen_frameCoord.preimage (continuous_snd.comp continuous_snd)))
    have hp₀_U : p₀ ∈ U := ⟨hs.2, hp₀.2.1, hp₀.2.2⟩
    have hcomp : ContinuousWithinAt (fun p ↦ F p s) U p₀ :=
      (hjoint (gmap p₀) hg_mem).comp hg_cont.continuousAt.continuousWithinAt
        fun p hp ↦ ⟨Set.mem_Ioi.mpr (sub_pos.mpr hp.1), ⟨hs.1, hs.2.le.trans hp₀.1.2⟩,
          hp.2.1, hp.2.2⟩
    exact (hcomp.continuousAt (hU_open.mem_nhds hp₀_U)).continuousWithinAt

/-- **Regularity preservation under parametrix Volterra convolution**: if `H` is `(T, m)`-regular,
then `formKernelConv (parametrix C N) H` is `(T, m)`-regular. -/
theorem isRegularKernelFamily_formKernelConv_parametrix
    (C : NormalFrameCover hdim o) (N : ℕ) {T : ℝ} (hT : 0 < T) {m : ℕ}
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H) :
    IsRegularKernelFamily hdim o T m 2 (formKernelConv (parametrix C N) H) :=
  IsRegularKernelFamily.of_kernelInFrame
    (fun t ht Qx Py y hy ↦
      contDiffOn_kernelInFrame_formKernelConv_parametrix C N m hT hH Qx Py ht hy)
    (fun Qx Py ↦
      continuousOn_kernelInFrame_formKernelConv_parametrix_joint C N hT hH Qx Py)
    (fun Qx Py {Kx} hKx hKx_sub ↦ by
      obtain ⟨B, hB_nn, hB_le⟩ :=
        exists_bound_iteratedFDeriv_formKernelConv_parametrix C N m hT hH Qx Py hKx hKx_sub
      refine ⟨B * T, by positivity, fun t ht y hy u hu j hj ↦ ?_⟩
      calc ‖iteratedFDeriv ℝ j
              (fun u' ↦ kernelInFrame Qx Py (formKernelConv (parametrix C N) H t) u' y) u‖
          ≤ B * t ^ 3 := hB_le t ht y hy u hu j hj
        _ = B * t * t ^ 2 := by ring
        _ ≤ B * T * t ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hB_nn) (sq_nonneg t))

/-- Continuity in `t ∈ (0, T]` of `iteratedFDeriv ℝ j` of `formKernelConv (parametrix C N) H`
at fixed `u ∈ Qx.frameCoord`, `y ∈ Py.frameSet`. -/
theorem continuousOn_iteratedFDeriv_kernelInFrame_formKernelConv_parametrix_t
    (C : NormalFrameCover hdim o) (N m : ℕ) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    (Qx Py : NormalFramePatch hdim o)
    {u : EuclideanSpace ℝ (Fin (4 * k))} (hu : u ∈ Qx.frameCoord)
    {y : M} (hy : y ∈ Py.frameSet) {j : ℕ} (hj : j ≤ m) :
    ContinuousOn
      (fun t ↦ iteratedFDeriv ℝ j
        (fun u' ↦ kernelInFrame Qx Py (formKernelConv (parametrix C N) H t) u' y) u)
      (Set.Ioc (0 : ℝ) T) := by
  obtain ⟨B, hB_nn, hB_le⟩ := exists_bound_iteratedFDeriv_spatialKernelComp_parametrix
    C N m hT hH Qx Py isCompact_singleton (Set.singleton_subset_iff.mpr hu)
  let F : ℝ → ℝ → ((EuclideanSpace ℝ (Fin (4 * k))) [×j]→L[ℝ]
      (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k))) :=
    fun t s ↦ iteratedFDeriv ℝ j
      (fun u' ↦ kernelInFrame Qx Py
        (spatialKernelComp (parametrix C N (t - s)) (H s)) u' y) u
  have hEq : ∀ t ∈ Set.Ioc (0 : ℝ) T,
      iteratedFDeriv ℝ j
        (fun u' ↦ kernelInFrame Qx Py (formKernelConv (parametrix C N) H t) u' y) u =
        ∫ s in Set.Ioo (0 : ℝ) t, F t s := fun t ht ↦
    iteratedFDeriv_kernelInFrame_formKernelConv_parametrix C N m hT hH Qx Py ht hy hu hj
  refine (continuousOn_setIntegral_Ioo_of_joint (D := Set.Ioc (0 : ℝ) T) (b := id) (T := T)
    (B := B * T ^ 2) (by positivity) continuous_id.continuousOn (fun _ ht ↦ ht.2)
    ?_ ?_ ?_).congr hEq
  · intro t ht
    exact aestronglyMeasurable_iteratedFDeriv_parametrix_comp C N hH Qx Py ht le_rfl le_rfl hy hu j
  · intro t ht s hs
    exact (hB_le (t - s) ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩
      s ⟨hs.1, hs.2.le.trans ht.2⟩ y hy u rfl j hj).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le (hs.2.le.trans ht.2) 2) hB_nn)
  · intro t₀ ht₀ s hs
    have hcd := contDiffOn_kernelInFrame_spatialKernelComp_parametrix C N hH Qx Py
      ⟨hs.1, hs.2.le.trans ht₀.2⟩ hy
    have hcont_snd := continuousOn_iteratedFDeriv_snd_of_contDiffOn
      (isOpen_Ioi.prod Qx.isOpen_frameCoord) hcd j
    let pmap : ℝ → ℝ × EuclideanSpace ℝ (Fin (4 * k)) := fun t ↦ (t - s, u)
    have hpmap : ContinuousAt pmap t₀ :=
      (continuous_id.sub continuous_const).continuousAt.prodMk continuous_const.continuousAt
    have hcomp : ContinuousAt (fun t : ℝ ↦
        iteratedFDeriv ℝ j (fun u' ↦ kernelInFrame Qx Py
          (spatialKernelComp (parametrix C N (t - s)) (H s)) u' y) u) t₀ :=
      (hcont_snd.continuousAt ((isOpen_Ioi.prod Qx.isOpen_frameCoord).mem_nhds
        ⟨Set.mem_Ioi.mpr (sub_pos.mpr hs.2), hu⟩)).comp hpmap
    exact hcomp.continuousWithinAt

/-- Continuity in `t ∈ (ε, T]` of `iteratedFDeriv ℝ j` of
`formKernelConvTrunc ε (parametrix C N) H` at fixed `u ∈ Qx.frameCoord`, `y ∈ Py.frameSet`. -/
theorem continuousOn_iteratedFDeriv_kernelInFrame_formKernelConvTrunc_parametrix_t
    (C : NormalFrameCover hdim o) (N m : ℕ) {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    (Qx Py : NormalFramePatch hdim o)
    {u : EuclideanSpace ℝ (Fin (4 * k))} (hu : u ∈ Qx.frameCoord)
    {y : M} (hy : y ∈ Py.frameSet) {j : ℕ} (hj : j ≤ m) :
    ContinuousOn
      (fun t ↦ iteratedFDeriv ℝ j
        (fun u' ↦ kernelInFrame Qx Py
          (formKernelConvTrunc ε (parametrix C N) H t) u' y) u)
      (Set.Ioc ε T) := by
  obtain ⟨B, hB_nn, hB_le⟩ := exists_bound_iteratedFDeriv_spatialKernelComp_parametrix
    C N m hT hH Qx Py isCompact_singleton (Set.singleton_subset_iff.mpr hu)
  let F : ℝ → ℝ → ((EuclideanSpace ℝ (Fin (4 * k))) [×j]→L[ℝ]
      (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k))) :=
    fun t s ↦ iteratedFDeriv ℝ j
      (fun u' ↦ kernelInFrame Qx Py
        (spatialKernelComp (parametrix C N (t - s)) (H s)) u' y) u
  have hEq : ∀ t ∈ Set.Ioc ε T,
      iteratedFDeriv ℝ j
        (fun u' ↦ kernelInFrame Qx Py (formKernelConvTrunc ε (parametrix C N) H t) u' y) u =
        ∫ s in Set.Ioo (0 : ℝ) (t - ε), F t s := fun t ht ↦
    iteratedFDeriv_kernelInFrame_formKernelConvTrunc_parametrix C N m hT hH Qx Py hε.le
      ⟨hε.trans ht.1, ht.2⟩ hy hu hj
  refine (continuousOn_setIntegral_Ioo_of_joint (D := Set.Ioc ε T) (b := fun t ↦ t - ε)
    (T := T) (B := B * T ^ 2) (by positivity) (continuous_id.sub continuous_const).continuousOn
    (fun t ht ↦ by linarith [ht.2]) ?_ ?_ ?_).congr hEq
  · intro t ht
    exact aestronglyMeasurable_iteratedFDeriv_parametrix_comp C N hH Qx Py
      (a := (0 : ℝ)) (b := t - ε) ⟨hε.trans ht.1, ht.2⟩ le_rfl (by linarith) hy hu j
  · intro t ht s hs
    exact (hB_le (t - s) ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
      s ⟨hs.1, by linarith [hs.2, ht.2]⟩ y hy u rfl j hj).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le (by linarith [hs.2, ht.2]) 2) hB_nn)
  · intro t₀ ht₀ s hs
    have hcd := contDiffOn_kernelInFrame_spatialKernelComp_parametrix C N hH Qx Py
      ⟨hs.1, by linarith [hs.2, ht₀.2]⟩ hy
    have hcont_snd := continuousOn_iteratedFDeriv_snd_of_contDiffOn
      (isOpen_Ioi.prod Qx.isOpen_frameCoord) hcd j
    let pmap : ℝ → ℝ × EuclideanSpace ℝ (Fin (4 * k)) := fun t ↦ (t - s, u)
    have hpmap : ContinuousAt pmap t₀ :=
      (continuous_id.sub continuous_const).continuousAt.prodMk continuous_const.continuousAt
    have hcomp : ContinuousAt (fun t : ℝ ↦
        iteratedFDeriv ℝ j (fun u' ↦ kernelInFrame Qx Py
          (spatialKernelComp (parametrix C N (t - s)) (H s)) u' y) u) t₀ :=
      (hcont_snd.continuousAt ((isOpen_Ioi.prod Qx.isOpen_frameCoord).mem_nhds
        ⟨Set.mem_Ioi.mpr (by linarith [hs.2]), hu⟩)).comp hpmap
    exact hcomp.continuousWithinAt

/-- Smoothness (`IsSmoothForm 𝓘(ℝ, E) m`) in `x` of
`formKernelConvTrunc ε (parametrix C N) H t · y v_y`. -/
theorem isSmoothForm_formKernelConvTrunc_parametrix
    (C : NormalFrameCover hdim o) (N m : ℕ) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, FormKernelFiber 𝓘(ℝ, E) (2 * k) x y}
    (hH : IsRegularKernelFamily hdim o T m 2 H)
    {ε t : ℝ} (hε : 0 ≤ ε) (ht : t ∈ Set.Ioc (0 : ℝ) T) (y : M)
    (v_y : TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    IsSmoothForm 𝓘(ℝ, E) (m : WithTop ℕ∞)
      (fun x ↦ formKernelConvTrunc ε (parametrix C N) H t x y v_y) := by
  obtain ⟨j, hj⟩ := C.exists_mem_support y
  let Py := C.patch j
  have hy : y ∈ Py.frameSet := Py.baseSet_subset_frameSet (C.support_subset_baseSet j hj)
  refine isSmoothForm_of_forall_frame (hdim := hdim) (o := o) (by simp) fun x₀ ↦ ?_
  obtain ⟨i, hi⟩ := C.exists_mem_support x₀
  let Qx := C.patch i
  have hx₀ : x₀ ∈ Qx.frameSet := Qx.baseSet_subset_frameSet (C.support_subset_baseSet i hi)
  refine ⟨Qx, hx₀, ?_⟩
  let w_y : ExteriorSpace (4 * k) := formToExt (Py.frameBasisAt hy) (2 * k) v_y
  have hcd_coord : ContDiffOn ℝ (m : WithTop ℕ∞)
      (fun u ↦ kernelInFrame Qx Py (formKernelConvTrunc ε (parametrix C N) H t) u y w_y)
      Qx.frameCoord :=
    (ContinuousLinearMap.apply ℝ (ExteriorSpace (4 * k)) w_y).contDiff.comp_contDiffOn
      (contDiffOn_kernelInFrame_formKernelConvTrunc_parametrix C N m hT hH Qx Py hε ht hy)
  have hcd_M : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ExteriorSpace (4 * k)) (m : WithTop ℕ∞)
      (fun x ↦ kernelInFrame Qx Py
        (formKernelConvTrunc ε (parametrix C N) H t) (Qx.chartToV x) y w_y) Qx.frameSet :=
    hcd_coord.contMDiffOn.comp (Qx.contMDiffOn_chartToV.of_le (by simp))
      fun _ hx ↦ Qx.chartToV_mem_frameCoord hx
  refine (hcd_M.contMDiffAt (Qx.isOpen_frameSet.mem_nhds hx₀)).congr_of_eventuallyEq ?_
  filter_upwards [Qx.isOpen_frameSet.mem_nhds hx₀] with x hx
  rw [formToExtFrame_eq_formToExt Qx.isLocalFrame Qx.orthonormal (2 * k) _ hx,
    frameOrthonormalBasis_eq_frameBasisAt Qx hx, kernelInFrame_of_mem Qx Py _
      (Qx.chartToV_mem_frameCoord hx) hy]
  have hcongr : ∀ {x' : M} (hx' : x' ∈ Qx.frameSet), x' = x →
      formToExt (Qx.frameBasisAt hx) (2 * k)
        (formKernelConvTrunc ε (parametrix C N) H t x y v_y) =
      frameKernelCoord Qx Py hx' hy
        (formKernelConvTrunc ε (parametrix C N) H t x' y) w_y := by
    rintro x' hx' rfl
    exact frameKernelCoord_comp_apply Qx Py hx' hy _ v_y
  exact hcongr _ (Qx.chartFromV_chartToV hx)

end ParametrixVolterra

end TauCeti

end
