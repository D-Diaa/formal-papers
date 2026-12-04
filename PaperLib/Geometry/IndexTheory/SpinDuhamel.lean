/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinSpatialDuhamel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact Duhamel Heat Equation for Spin Parametrix Volterra Convolutions

Establishes the exact time-derivative and spin Dirac Laplacian identity for the `ε`-truncated
and full Volterra convolutions of the order-`N` spin heat parametrix `spinParametrix C N` with
any `(T, m)`-regular spin kernel family `H` (`2 ≤ m`, `2 * (k + 1) ≤ N`,
`4 ≤ 2 * (N - 2 * (k + 1))`).

Main results:
- `TauCeti.hasDerivAt_spinKernelConvTrunc_spinParametrix_add_spinLaplacianFun`: exact heat
  equation for the `ε`-truncated Volterra convolution
  `spinKernelConvTrunc ε (spinParametrix C N) H`.
- `TauCeti.hasDerivAt_spinKernelConv_spinParametrix_add_spinLaplacianFun`: exact Duhamel PDE
  `(∂_t + D_x²) (spinParametrix C N ⋆ H) = H + spinParametrixRemainder C N ⋆ H` on
  `Set.Ioo 0 T`.
-/

@[expose] public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators Nat

open TauCeti
open PaperLib (aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable)

namespace IndexTheory

open PaperLib.Geometry.IndexTheory (frameToSpin_spinToFrame
  exists_bound_integral_spinKernelHSNorm_spinParametrix SpinSpace spinLaplacianFun)

/-! ### 1. Exact heat equation for `spinKernelConvTrunc ε (spinParametrix C N) H` -/

section SpinTruncatedHeatEq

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

private theorem exists_spinFrameSet_pair {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) (x y : M) :
    ∃ Qx Py : SpinFramePatch hdim o P S,
      x ∈ Qx.norm.frameSet ∧ y ∈ Py.norm.frameSet := by
  obtain ⟨ix, hix⟩ := C.normCover.exists_mem_support x
  obtain ⟨iy, hiy⟩ := C.normCover.exists_mem_support y
  exact ⟨C.patch ix, C.patch iy,
    (C.patch ix).norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet ix hix),
    (C.patch iy).norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet iy hiy)⟩

private theorem aestronglyMeasurable_iteratedFDeriv_spinParametrix_comp_s
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N m : ℕ) {T : ℝ} (_hT : 0 < T)
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    (Qx Py : SpinFramePatch hdim o P S)
    {t a b : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) (ha : 0 ≤ a) (hb : b ≤ t)
    {y : M} (hy : y ∈ Py.norm.frameSet)
    {u : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hu : u ∈ Qx.norm.frameCoord) (j : ℕ) :
    AEStronglyMeasurable
      (fun s ↦ iteratedFDeriv ℝ j
        (fun u' ↦ spinKernelInFrame Qx Py
          (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s)) u' y) u)
      (volume.restrict (Set.Ioo a b)) := by
  have hsub : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) t := fun s hs ↦
    ⟨lt_of_le_of_lt ha hs.1, lt_of_lt_of_le hs.2 hb⟩
  have hcont0 : ∀ u' ∈ Qx.norm.frameCoord,
      AEStronglyMeasurable
        (fun s ↦ spinKernelInFrame Qx Py
          (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s)) u' y)
        (volume.restrict (Set.Ioo a b)) := fun u' hu' ↦ by
    have hjoint := continuousOn_spinKernelInFrame_spinSpatialKernelComp_spinParametrix_joint
      C N hH Qx Py
    let V := EuclideanSpace ℝ (Fin (4 * (k + 1)))
    let gmap : ℝ → ℝ × ℝ × V × V := fun s ↦ (t - s, s, u', Py.norm.chartToV y)
    have hg : Continuous gmap :=
      (continuous_const.sub continuous_id).prodMk
        (continuous_id.prodMk (continuous_const.prodMk continuous_const))
    have hmaps : Set.MapsTo gmap (Set.Ioo a b)
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioc (0 : ℝ) T ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord) :=
      fun s hs ↦ ⟨Set.mem_Ioi.mpr (sub_pos.mpr (hsub hs).2),
        ⟨(hsub hs).1, (hsub hs).2.le.trans ht.2⟩, hu', Py.norm.chartToV_mem_frameCoord hy⟩
    exact ((hjoint.comp hg.continuousOn hmaps).congr fun s _ ↦ by
      simp only [Function.comp_apply, gmap, Py.norm.chartFromV_chartToV hy]).aestronglyMeasurable
        measurableSet_Ioo
  have hdiff : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)),
      ContDiffOn ℝ (j : WithTop ℕ∞)
        (fun u' ↦ spinKernelInFrame Qx Py
          (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s)) u' y) Qx.norm.frameCoord := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs0 := hsub hs
    exact ((contDiffOn_spinKernelInFrame_spinSpatialKernelComp_spinParametrix C N hH Qx Py
      ⟨hs0.1, hs0.2.le.trans ht.2⟩ hy).comp (contDiffOn_const.prodMk contDiffOn_id)
      fun _ hu' ↦ ⟨Set.mem_Ioi.mpr (sub_pos.mpr hs0.2), hu'⟩).of_le
      (by norm_cast; exact le_top)
  exact aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable Qx.norm.isOpen_frameCoord
    hcont0 hdiff j le_rfl u hu

private theorem spinToFrame_apply_coord {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Q : SpinFramePatch hdim o P S)
    {z : M} (hz : z ∈ Q.norm.frameSet) (w : SpinSpace P z)
    (b : Fin (Module.finrank ℝ (Fpos × Fneg))) :
    spinToFrame Q hz w b = ⟪Q.spinFrame b z, w⟫_ℝ := by
  change ((Q.spinBasisAt hz).repr w) b = _
  rw [OrthonormalBasis.repr_apply_apply, Q.spinBasisAt_apply hz b]

private theorem spinFrame_sum_repr {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Q : SpinFramePatch hdim o P S)
    {z : M} (hz : z ∈ Q.norm.frameSet) (w : SpinSpace P z) :
    w = ∑ b : Fin (Module.finrank ℝ (Fpos × Fneg)),
      (spinToFrame Q hz w b) • Q.spinFrame b z := by
  conv_lhs => rw [((Q.spinBasisAt hz).sum_repr' w).symm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Q.spinBasisAt_apply hz b, spinToFrame_apply_coord Q hz w b]

private theorem spinKernelInFrame_apply_sum_repr {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Qx Py : SpinFramePatch hdim o P S)
    {x y : M} (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet)
    (v_y : SpinSpace P y) (A : ∀ x' y' : M, SpinKernelFiber P x' y') :
    ∀ᶠ z in 𝓝 x, A z y v_y =
      ∑ b : Fin (Module.finrank ℝ (Fpos × Fneg)),
        (ContinuousLinearMap.apply ℝ (SpinCoordSpace Fpos Fneg) (spinToFrame Py hy v_y)
          (spinKernelInFrame Qx Py A (Qx.norm.chartToV z) y) b) • Qx.spinFrame b z := by
  filter_upwards [Qx.norm.isOpen_frameSet.mem_nhds hx] with z hz
  rw [spinFrame_sum_repr Qx hz (A z y v_y)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  have h1 := spinToFrame_kernel_apply_eq Qx Py A (Qx.norm.chartToV_mem_frameCoord hz) hy v_y
  have hcongr : ∀ {z' : M} (hz' : z' ∈ Qx.norm.frameSet), z' = z →
      spinToFrame Qx hz' (A z' y v_y) = spinToFrame Qx hz (A z y v_y) := by
    rintro _ _ rfl; rfl
  rw [hcongr _ (Qx.norm.chartFromV_chartToV hz)] at h1
  exact congrArg (fun f : SpinCoordSpace Fpos Fneg ↦ f b) h1

private theorem integrable_spinKernelInFrame_ev_iteratedFDeriv {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {N m : ℕ} (hm : 2 ≤ m) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    (Qx Py : SpinFramePatch hdim o P S) {x y : M}
    (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet) (v_y : SpinSpace P y)
    {ε t₀ : ℝ} (hε : 0 < ε) (ht₀ : t₀ ∈ Set.Ioo ε T) (j : ℕ) (hj : j ≤ 2) :
    let u₀ := Qx.norm.chartToV x
    let ev := ContinuousLinearMap.apply ℝ (SpinCoordSpace Fpos Fneg) (spinToFrame Py hy v_y)
    Integrable (fun s ↦ iteratedFDeriv ℝ j
      (fun u ↦ ev (spinKernelInFrame Qx Py
        (spinSpatialKernelComp (spinParametrix C N (t₀ - s)) (H s)) u y)) u₀)
      (volume.restrict (Set.Ioo (0 : ℝ) (t₀ - ε))) := by
  intro u₀ ev
  have hu₀ : u₀ ∈ Qx.norm.frameCoord := Qx.norm.chartToV_mem_frameCoord hx
  have ht₀T : t₀ ∈ Set.Ioc (0 : ℝ) T := ⟨hε.trans ht₀.1, ht₀.2.le⟩
  obtain ⟨B_comp, hBcomp_nn, hBcomp⟩ :=
    exists_bound_iteratedFDeriv_spinSpatialKernelComp_spinParametrix
      C N m hT hH Qx Py isCompact_singleton (Set.singleton_subset_iff.mpr hu₀)
  have hK_int : Integrable (fun s ↦ iteratedFDeriv ℝ j
      (fun u' ↦ spinKernelInFrame Qx Py
        (spinSpatialKernelComp (spinParametrix C N (t₀ - s)) (H s)) u' y) u₀)
      (volume.restrict (Set.Ioo (0 : ℝ) (t₀ - ε))) := by
    have hmeas_j := aestronglyMeasurable_iteratedFDeriv_spinParametrix_comp_s
      C N m hT hH Qx Py ht₀T (a := 0) (b := t₀ - ε) le_rfl (by linarith) hy hu₀ j
    refine (integrableOn_const (C := B_comp * T ^ 2) (by simp [Real.volume_Ioo])).mono'
      hmeas_j ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsT : s ∈ Set.Ioc (0 : ℝ) T := ⟨hs.1, by linarith [hs.2, ht₀.2]⟩
    have hts : t₀ - s ∈ Set.Ioc (0 : ℝ) T := ⟨by linarith [hs.2], by linarith [hs.1, ht₀.2]⟩
    exact (hBcomp (t₀ - s) hts s hsT y hy u₀ rfl j (hj.trans hm)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsT.1.le hsT.2 2) hBcomp_nn)
  refine ((postCompMultilinearCLM ev j).integrable_comp hK_int).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hcd_s : ContDiffAt ℝ ∞
      (fun u' ↦ spinKernelInFrame Qx Py
        (spinSpatialKernelComp (spinParametrix C N (t₀ - s)) (H s)) u' y) u₀ :=
    ((contDiffOn_spinKernelInFrame_spinSpatialKernelComp_spinParametrix C N hH Qx Py
      ⟨hs.1, by linarith [hs.2, ht₀.2]⟩ hy).comp (contDiffOn_const.prodMk contDiffOn_id)
      fun _ hu' ↦ ⟨Set.mem_Ioi.mpr (by linarith [hs.2]), hu'⟩).contDiffAt
      (Qx.norm.isOpen_frameCoord.mem_nhds hu₀)
  have hpc : postCompMultilinearCLM ev j (iteratedFDeriv ℝ j
      (fun u' ↦ spinKernelInFrame Qx Py
        (spinSpatialKernelComp (spinParametrix C N (t₀ - s)) (H s)) u' y) u₀) =
      ev.compContinuousMultilinearMap (iteratedFDeriv ℝ j
        (fun u' ↦ spinKernelInFrame Qx Py
          (spinSpatialKernelComp (spinParametrix C N (t₀ - s)) (H s)) u' y) u₀) := by
    ext m'; simp
  rw [hpc, ← ev.iteratedFDeriv_comp_left hcd_s (by simp : (j : WithTop ℕ∞) ≤ ∞)]
  rfl

private theorem spinKernelInFrame_ev_integral_eventuallyEq {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {N m : ℕ} {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    (Qx Py : SpinFramePatch hdim o P S) {x y : M}
    (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet) (v_y : SpinSpace P y)
    {ε t₀ : ℝ} (hε : 0 < ε) (ht₀ : t₀ ∈ Set.Ioo ε T) :
    let u₀ := Qx.norm.chartToV x
    let ev := ContinuousLinearMap.apply ℝ (SpinCoordSpace Fpos Fneg) (spinToFrame Py hy v_y)
    (fun u ↦ ∫ s in Set.Ioo (0 : ℝ) (t₀ - ε),
      ev (spinKernelInFrame Qx Py
        (spinSpatialKernelComp (spinParametrix C N (t₀ - s)) (H s)) u y)) =ᶠ[𝓝 u₀]
      ev ∘ (fun u ↦ spinKernelInFrame Qx Py
        (spinKernelConvTrunc ε (spinParametrix C N) H t₀) u y) := by
  intro u₀ ev
  have hu₀ : u₀ ∈ Qx.norm.frameCoord := Qx.norm.chartToV_mem_frameCoord hx
  have ht₀T : t₀ ∈ Set.Ioc (0 : ℝ) T := ⟨hε.trans ht₀.1, ht₀.2.le⟩
  filter_upwards [Qx.norm.isOpen_frameCoord.mem_nhds hu₀] with u hu
  have hfun : spinKernelConvTrunc ε (spinParametrix C N) H t₀ = fun x' y' ↦
      ∫ s in Set.Ioo (0 : ℝ) (t₀ - ε),
        spinSpatialKernelComp (spinParametrix C N (t₀ - s)) (H s) x' y' :=
    funext fun x' ↦ funext fun y' ↦ spinKernelConvTrunc_def _ _ _ _ _ _
  have hint_u := integrableOn_spinSpatialKernelComp_spinParametrix C N hT hH ht₀T
    (a := 0) (b := t₀ - ε) le_rfl (by linarith) (Qx.norm.chartFromV u) y
  dsimp only [Function.comp_apply]
  have hint_g : Integrable (fun s ↦ spinKernelInFrame Qx Py
      (spinSpatialKernelComp (spinParametrix C N (t₀ - s)) (H s)) u y)
      (volume.restrict (Set.Ioo (0 : ℝ) (t₀ - ε))) := by
    let L : SpinKernelFiber P (Qx.norm.chartFromV u) y →L[ℝ] SpinEndCoord Fpos Fneg :=
      let _ : FiniteDimensional ℂ (SpinSpace P (Qx.norm.chartFromV u)) :=
        VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (SpinSpace P) (Qx.norm.chartFromV u)
      let _ : FiniteDimensional ℂ (SpinSpace P y) :=
        VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (SpinSpace P) y
      let _ : FiniteDimensional ℝ (SpinKernelFiber P (Qx.norm.chartFromV u) y) :=
        Module.Finite.trans ℂ _
      LinearMap.toContinuousLinearMap
        { toFun := spinFrameKernelCoord Qx Py (Qx.norm.chartFromV_mem_frameSet hu) hy
          map_add' := spinFrameKernelCoord_add Qx Py _ hy
          map_smul' := spinFrameKernelCoord_smul Qx Py _ hy }
    refine (L.integrable_comp hint_u).congr (ae_of_all _ fun s ↦ ?_)
    exact (spinKernelInFrame_of_mem Qx Py _ hu hy).symm
  rw [hfun, spinKernelInFrame_integral Qx Py hu hy hint_u, ← ev.integral_comp_comm hint_g]

/-- Commuting `spinLaplacianFun` inside the time integral for `spinKernelConvTrunc`. -/
private theorem spinLaplacianFun_spinKernelConvTrunc_spinParametrix_eq
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N m : ℕ} (hm : 2 ≤ m) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    {ε t₀ : ℝ} (hε : 0 < ε) (ht₀ : t₀ ∈ Set.Ioo ε T) (x y : M)
    (v_y : SpinSpace P y)
    (hint_lap : IntegrableOn
      (fun s ↦ spinLaplacianFun P S
        (fun z ↦ spinSpatialKernelComp (spinParametrix C N (t₀ - s)) (H s) z y v_y) x)
      (Set.Ioo (0 : ℝ) (t₀ - ε))) :
    spinLaplacianFun P S
      (fun z ↦ spinKernelConvTrunc ε (spinParametrix C N) H t₀ z y v_y) x =
      ∫ s in Set.Ioo (0 : ℝ) (t₀ - ε),
        spinLaplacianFun P S
          (fun z ↦ spinSpatialKernelComp (spinParametrix C N (t₀ - s)) (H s) z y v_y) x := by
  let _ : FiniteDimensional ℝ (SpinSpace P x) := spinSpace_finiteReal P x
  let _ : CompleteSpace (SpinSpace P x) := FiniteDimensional.completeSpace ℝ (SpinSpace P x)
  obtain ⟨Qx, Py, hx, hy⟩ := exists_spinFrameSet_pair C x y
  let u₀ := Qx.norm.chartToV x
  have hu₀ : u₀ ∈ Qx.norm.frameCoord := Qx.norm.chartToV_mem_frameCoord hx
  have ht₀T : t₀ ∈ Set.Ioc (0 : ℝ) T := ⟨hε.trans ht₀.1, ht₀.2.le⟩
  obtain ⟨B_comp, hBcomp_nn, hBcomp⟩ :=
    exists_bound_iteratedFDeriv_spinSpatialKernelComp_spinParametrix
      C N m hT hH Qx Py isCompact_singleton (Set.singleton_subset_iff.mpr hu₀)
  have hfun_eq : (fun z ↦ spinKernelConvTrunc ε (spinParametrix C N) H t₀ z y v_y) =
      fun z ↦ ∫ s in Set.Ioo (0 : ℝ) (t₀ - ε),
        spinSpatialKernelComp (spinParametrix C N (t₀ - s)) (H s) z y v_y :=
    funext fun z ↦ spinKernelConvTrunc_apply
      (integrableOn_spinSpatialKernelComp_spinParametrix C N hT hH ht₀T (a := 0) (b := t₀ - ε)
        le_rfl (by linarith) z y) v_y
  rw [hfun_eq]
  let V := EuclideanSpace ℝ (Fin (4 * (k + 1)))
  let W := SpinCoordSpace Fpos Fneg
  let ev : SpinEndCoord Fpos Fneg →L[ℝ] W :=
    ContinuousLinearMap.apply ℝ W (spinToFrame Py hy v_y)
  let μ := volume.restrict (Set.Ioo (0 : ℝ) (t₀ - ε))
  let g : ℝ → V → W := fun s u ↦
    ev (spinKernelInFrame Qx Py (spinSpatialKernelComp (spinParametrix C N (t₀ - s)) (H s)) u y)
  have hEv_int :=
    spinKernelInFrame_ev_integral_eventuallyEq (N := N) C hT hH Qx Py hx hy v_y hε ht₀
  have hcd_trunc : ContDiffAt ℝ (m : WithTop ℕ∞)
      (fun u ↦ spinKernelInFrame Qx Py
        (spinKernelConvTrunc ε (spinParametrix C N) H t₀) u y) u₀ :=
    (contDiffOn_spinKernelInFrame_spinKernelConvTrunc_spinParametrix C N m hT hH Qx Py
      hε.le ht₀T hy).contDiffAt (Qx.norm.isOpen_frameCoord.mem_nhds hu₀)
  have hG_cd : ContDiffAt ℝ 2 (fun w ↦ ∫ s, g s w ∂μ) u₀ :=
    (ev.contDiff.contDiffAt.comp u₀ (hcd_trunc.of_le (by exact_mod_cast hm))).congr_of_eventuallyEq
      hEv_int
  have hg_cd : ∀ᵐ s ∂μ, ContDiffAt ℝ 2 (g s) u₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (ev.contDiff.contDiffAt.comp u₀
      (((contDiffOn_spinKernelInFrame_spinSpatialKernelComp_spinParametrix C N hH Qx Py
        ⟨hs.1, by linarith [hs.2, ht₀.2]⟩ hy).comp (contDiffOn_const.prodMk contDiffOn_id)
        fun _ hu' ↦ ⟨Set.mem_Ioi.mpr (by linarith [hs.2]), hu'⟩).contDiffAt
        (Qx.norm.isOpen_frameCoord.mem_nhds hu₀))).of_le (by simp)
  have hσ_int : ∀ᶠ z in 𝓝 (Qx.norm.chartFromV u₀),
      (∫ s, spinSpatialKernelComp (spinParametrix C N (t₀ - s)) (H s) z y v_y ∂μ) =
        ∑ b : Fin (Module.finrank ℝ (Fpos × Fneg)),
          ((∫ s, g s (Qx.norm.chartToV z) ∂μ) b) • Qx.spinFrame b z := by
    rw [Qx.norm.chartFromV_chartToV hx]
    filter_upwards [spinKernelInFrame_apply_sum_repr Qx Py hx hy v_y
      (spinKernelConvTrunc ε (spinParametrix C N) H t₀),
      Qx.norm.isOpen_frameSet.mem_nhds hx] with z hz_sum hz
    have hz_u : Qx.norm.chartToV z ∈ Qx.norm.frameCoord := Qx.norm.chartToV_mem_frameCoord hz
    have hEv_z :=
      spinKernelInFrame_ev_integral_eventuallyEq (N := N) C hT hH Qx Py hz hy v_y hε ht₀
    have hEq_z := hEv_z.self_of_nhds
    dsimp only [Function.comp_apply] at hEq_z
    rw [show (∫ s, spinSpatialKernelComp (spinParametrix C N (t₀ - s)) (H s) z y v_y ∂μ) =
        spinKernelConvTrunc ε (spinParametrix C N) H t₀ z y v_y from
      (congrFun hfun_eq z).symm, hz_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    exact congrArg (fun f : W ↦ f b • Qx.spinFrame b z) hEq_z.symm
  have hσ_a : ∀ᵐ s ∂μ, ∀ᶠ z in 𝓝 (Qx.norm.chartFromV u₀),
      spinSpatialKernelComp (spinParametrix C N (t₀ - s)) (H s) z y v_y =
        ∑ b : Fin (Module.finrank ℝ (Fpos × Fneg)),
          (g s (Qx.norm.chartToV z) b) • Qx.spinFrame b z :=
    ae_of_all _ fun s ↦ by
      rw [Qx.norm.chartFromV_chartToV hx]
      exact spinKernelInFrame_apply_sum_repr Qx Py hx hy v_y
        (spinSpatialKernelComp (spinParametrix C N (t₀ - s)) (H s))
  have hint_g : ∀ j ≤ 2, Integrable (fun s ↦ iteratedFDeriv ℝ j (g s) u₀) μ := fun j hj ↦
    integrable_spinKernelInFrame_ev_iteratedFDeriv C hm hT hH Qx Py hx hy v_y hε ht₀ j hj
  have hder_g : ∀ j ≤ 2,
      iteratedFDeriv ℝ j (fun u ↦ ∫ s, g s u ∂μ) u₀ =
        ∫ s, iteratedFDeriv ℝ j (g s) u₀ ∂μ := fun j hj ↦ by
    have hK_int : Integrable (fun s ↦ iteratedFDeriv ℝ j
        (fun u' ↦ spinKernelInFrame Qx Py
          (spinSpatialKernelComp (spinParametrix C N (t₀ - s)) (H s)) u' y) u₀) μ := by
      have hmeas_j := aestronglyMeasurable_iteratedFDeriv_spinParametrix_comp_s
        C N m hT hH Qx Py ht₀T (a := 0) (b := t₀ - ε) le_rfl (by linarith) hy hu₀ j
      refine (integrableOn_const (C := B_comp * T ^ 2) (by simp [Real.volume_Ioo])).mono'
        hmeas_j ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsT : s ∈ Set.Ioc (0 : ℝ) T := ⟨hs.1, by linarith [hs.2, ht₀.2]⟩
      have hts : t₀ - s ∈ Set.Ioc (0 : ℝ) T := ⟨by linarith [hs.2], by linarith [hs.1, ht₀.2]⟩
      exact (hBcomp (t₀ - s) hts s hsT y hy u₀ rfl j (hj.trans hm)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsT.1.le hsT.2 2) hBcomp_nn)
    have hpc : ∀ (T : V [×j]→L[ℝ] SpinEndCoord Fpos Fneg),
        postCompMultilinearCLM ev j T = ev.compContinuousMultilinearMap T :=
      fun T ↦ by ext m'; simp
    rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hEv_int j).eq_of_nhds,
      ev.iteratedFDeriv_comp_left hcd_trunc (by exact_mod_cast hj.trans hm),
      iteratedFDeriv_spinKernelInFrame_spinKernelConvTrunc_spinParametrix C N m hT hH Qx Py
        hε.le ht₀T hy hu₀ (hj.trans hm),
      ← hpc, ← (postCompMultilinearCLM ev j).integral_comp_comm hK_int]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hcd_s : ContDiffAt ℝ ∞
        (fun u' ↦ spinKernelInFrame Qx Py
          (spinSpatialKernelComp (spinParametrix C N (t₀ - s)) (H s)) u' y) u₀ :=
      ((contDiffOn_spinKernelInFrame_spinSpatialKernelComp_spinParametrix C N hH Qx Py
        ⟨hs.1, by linarith [hs.2, ht₀.2]⟩ hy).comp (contDiffOn_const.prodMk contDiffOn_id)
        fun _ hu' ↦ ⟨Set.mem_Ioi.mpr (by linarith [hs.2]), hu'⟩).contDiffAt
        (Qx.norm.isOpen_frameCoord.mem_nhds hu₀)
    rw [hpc, ← ev.iteratedFDeriv_comp_left hcd_s (by simp : (j : WithTop ℕ∞) ≤ ∞)]
    rfl
  have hint0 : Integrable (fun s ↦ g s u₀) μ := by
    let e0 : (V [×0]→L[ℝ] W) →L[ℝ] W :=
      (continuousMultilinearCurryFin0 ℝ V W).toContinuousLinearEquiv.toContinuousLinearMap
    refine (e0.integrable_comp (hint_g 0 (by omega))).congr (ae_of_all _ fun s ↦ ?_)
    simp [e0]
  have hint1 : Integrable (fun s ↦ fderiv ℝ (g s) u₀) μ :=
    ((curry1CLM V W).integrable_comp (hint_g 1 (by omega))).congr
      (ae_of_all _ fun s ↦ curry1CLM_iteratedFDeriv (g s) u₀)
  have hint2 : Integrable (fun s ↦ fderiv ℝ (fderiv ℝ (g s)) u₀) μ :=
    ((curry2CLM V W).integrable_comp (hint_g 2 le_rfl)).congr
      (ae_of_all _ fun s ↦ curry2CLM_iteratedFDeriv (g s) u₀)
  have hf1 := fderiv_integral_of_iteratedFDeriv_eq (hder_g 1 (by omega)) (hint_g 1 (by omega))
  have hf2 := fderiv_fderiv_integral_of_iteratedFDeriv_eq (hder_g 2 le_rfl) (hint_g 2 le_rfl)
  have hint_lap' : Integrable
      (fun s ↦ spinToFrame Qx (Qx.norm.chartFromV_mem_frameSet hu₀)
        (spinLaplacianFun P S
          (fun z ↦ spinSpatialKernelComp (spinParametrix C N (t₀ - s)) (H s) z y v_y)
          (Qx.norm.chartFromV u₀))) μ := by
    have hcongr : ∀ {x' : M} (hx' : x' ∈ Qx.norm.frameSet), x' = x →
        (fun s ↦ spinToFrame Qx hx' (spinLaplacianFun P S
          (fun z ↦ spinSpatialKernelComp (spinParametrix C N (t₀ - s)) (H s) z y v_y) x')) =
        fun s ↦ spinToFrame Qx hx (spinLaplacianFun P S
          (fun z ↦ spinSpatialKernelComp (spinParametrix C N (t₀ - s)) (H s) z y v_y) x) := by
      rintro _ _ rfl; rfl
    rw [hcongr _ (Qx.norm.chartFromV_chartToV hx)]
    exact (spinToFrame Qx hx).integrable_comp hint_lap
  have hres := spinLaplacianFun_integral_eq Qx hu₀ hG_cd hg_cd hσ_int hσ_a
    hint0 hint1 hint2 hf1 hf2 hint_lap'
  dsimp only [u₀, μ] at hres
  rw [Qx.norm.chartFromV_chartToV hx] at hres
  exact hres

/-- **Exact heat equation for `ε`-truncated Volterra convolution**:
for `0 < ε < t₀ < T`, `2 ≤ m`, `2 * (k + 1) ≤ N`, `4 ≤ 2 * (N - 2 * (k + 1))`, and
`(T, m)`-regular `H`:
`∂_t (k_N ⋆_ε H) + D_x² (k_N ⋆_ε H) = (k_N ε ∘_M H (t₀ - ε)) + (r_N ⋆_ε H)`. -/
theorem hasDerivAt_spinKernelConvTrunc_spinParametrix_add_spinLaplacianFun
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N m : ℕ} (hm : 2 ≤ m)
    (hN : 2 * (k + 1) ≤ N) (hN4 : 4 ≤ 2 * (N - 2 * (k + 1)))
    {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    {ε t₀ : ℝ} (hε : 0 < ε) (ht₀ : t₀ ∈ Set.Ioo ε T) (x y : M)
    (v_y : SpinSpace P y) :
    HasDerivAt
      (fun t ↦ spinKernelConvTrunc ε (spinParametrix C N) H t x y v_y)
      (spinSpatialKernelComp (spinParametrix C N ε) (H (t₀ - ε)) x y v_y +
        spinKernelConvTrunc ε (spinParametrixRemainder C N) H t₀ x y v_y -
        spinLaplacianFun P S
          (fun z ↦ spinKernelConvTrunc ε (spinParametrix C N) H t₀ z y v_y) x) t₀ := by
  let _ : FiniteDimensional ℝ (SpinSpace P x) := spinSpace_finiteReal P x
  let _ : CompleteSpace (SpinSpace P x) := FiniteDimensional.completeSpace ℝ (SpinSpace P x)
  have hR : IsRegularSpinKernelFamily hdim o S T 0 (spinParametrixRemainder C N) :=
    isRegularSpinKernelFamily_spinParametrixRemainder C hN hN4 hT
  obtain ⟨Qx, Py, hx, hy⟩ := exists_spinFrameSet_pair C x y
  let u₀ := Qx.norm.chartToV x
  have hu₀ : u₀ ∈ Qx.norm.frameCoord := Qx.norm.chartToV_mem_frameCoord hx
  let δ : ℝ := min (ε / 4) (min ((t₀ - ε) / 2) ((T - t₀) / 2))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith [ht₀.1]) (by linarith [ht₀.2]))
  have hδ_ε : δ ≤ ε / 4 := min_le_left _ _
  have hδ_b : δ ≤ (t₀ - ε) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_T : δ ≤ (T - t₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hb₀_δ : δ < t₀ - ε := by linarith [ht₀.1, hδ_b]
  let F : ℝ → ℝ → SpinSpace P x := fun t s ↦
    spinSpatialKernelComp (spinParametrix C N (t - s)) (H s) x y v_y
  let F' : ℝ → ℝ → SpinSpace P x := fun t s ↦
    spinSpatialKernelComp (spinParametrixRemainder C N (t - s)) (H s) x y v_y -
      spinLaplacianFun P S
        (fun z ↦ spinSpatialKernelComp (spinParametrix C N (t - s)) (H s) z y v_y) x
  obtain ⟨BR, hBR_nn, hBR⟩ := hR.exists_bound_hsNorm C
  obtain ⟨BH, hBH_nn, hBH⟩ := hH.exists_bound_hsNorm C
  obtain ⟨c_op, hc_nn, hc_le⟩ := exists_opNorm_le_mul_spinKernelHSNorm C x y
  obtain ⟨C_lap, hClap_nn, hClap⟩ :=
    exists_bound_spinLaplacianFun_of_iteratedFDeriv Qx Py hx hy v_y
  obtain ⟨B_comp, hBcomp_nn, hBcomp⟩ :=
    exists_bound_iteratedFDeriv_spinSpatialKernelComp_spinParametrix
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
    have hd := hasDerivAt_spinSpatialKernelComp_spinParametrix_add_spinLaplacianFun
      C N hH hts.1 hsT x y v_y
    have hshift : HasDerivAt (fun τ : ℝ ↦ τ - s) (1 : ℝ) t := (hasDerivAt_id t).sub_const s
    simpa [F, F', Function.comp_def, one_smul] using hd.scomp t hshift
  have hbound_F' : ∀ s ∈ Set.Ioo (0 : ℝ) (t₀ - ε + δ), ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
      ‖F' t s‖ ≤ M_bd := fun s hs t ht ↦ by
    obtain ⟨hts, hsT⟩ := hmem_rect s hs t ht
    have h1 : ‖spinSpatialKernelComp (spinParametrixRemainder C N (t - s)) (H s) x y v_y‖ ≤
        c_op * (volM * (BR * T ^ 2 * (BH * T ^ 2))) * ‖v_y‖ := by
      calc ‖spinSpatialKernelComp (spinParametrixRemainder C N (t - s)) (H s) x y v_y‖
          ≤ ‖spinSpatialKernelComp (spinParametrixRemainder C N (t - s)) (H s) x y‖ * ‖v_y‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (c_op * spinKernelHSNorm P
              (spinSpatialKernelComp (spinParametrixRemainder C N (t - s)) (H s) x y)) * ‖v_y‖ :=
            mul_le_mul_of_nonneg_right (hc_le _) (norm_nonneg _)
        _ ≤ (c_op * (volM * (BR * T ^ 2 * (BH * T ^ 2)))) * ‖v_y‖ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc_nn) (norm_nonneg _)
            exact spinKernelHSNorm_spatialKernelComp_le C hR hH hts hsT
              (by positivity) (by positivity)
              (fun a b' ↦ (hBR (t - s) hts a b').trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hts.1.le hts.2 2) hBR_nn))
              (fun a b' ↦ (hBH s hsT a b').trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsT.1.le hsT.2 2) hBH_nn)) x y
    have hcd_k : ContDiffAt ℝ 2 (fun u ↦ spinKernelInFrame Qx Py
        (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s)) u y) u₀ :=
      (((contDiffOn_spinKernelInFrame_spinSpatialKernelComp_spinParametrix C N hH Qx Py hsT hy).comp
        (contDiffOn_const.prodMk contDiffOn_id) fun _ hu ↦ ⟨hts.1, hu⟩).contDiffAt
        (Qx.norm.isOpen_frameCoord.mem_nhds hu₀)).of_le (by simp)
    have hj_le : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fun u ↦ spinKernelInFrame Qx Py
        (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s)) u y) u₀‖ ≤ B_comp * T ^ 2 :=
      fun j hj ↦ (hBcomp (t - s) hts s hsT y hy u₀ rfl j (hj.trans hm)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsT.1.le hsT.2 2) hBcomp_nn)
    have h2 : ‖spinLaplacianFun P S (fun z ↦ spinSpatialKernelComp (spinParametrix C N (t - s))
          (H s) z y v_y) x‖ ≤ C_lap * (3 * (B_comp * T ^ 2)) :=
      (hClap _ hcd_k).trans (mul_le_mul_of_nonneg_left
        (by linarith [hj_le 0 (by omega), hj_le 1 (by omega), hj_le 2 le_rfl]) hClap_nn)
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hF_cont_t₀ : ContinuousOn (F t₀) (Set.Ioo (0 : ℝ) (t₀ - ε + δ)) := by
    have ht₀T : t₀ ∈ Set.Ioc (0 : ℝ) T := ⟨hε.trans ht₀.1, ht₀.2.le⟩
    have hc := ((ContinuousLinearMap.apply ℂ (SpinSpace P x) v_y).restrictScalars ℝ).continuous
      |>.comp_continuousOn (continuousOn_spinSpatialKernelComp_spinParametrix_s C N hH ht₀T x y)
    exact hc.mono (Set.Ioo_subset_Ioo_right (by linarith [hδ_ε]))
  have hF_int : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
      IntegrableOn (F t) (Set.Ioo (0 : ℝ) (t₀ - ε + δ)) := fun t ht ↦ by
    have htT : t ∈ Set.Ioc (0 : ℝ) T :=
      ⟨by linarith [ht.1, ht₀.1, hδ_b, hε], by linarith [ht.2, hδ_T]⟩
    have hle : t₀ - ε + δ ≤ t := by linarith [ht.1, hδ_ε]
    exact ((ContinuousLinearMap.apply ℂ (SpinSpace P x) v_y).restrictScalars ℝ).integrable_comp
      (integrableOn_spinSpatialKernelComp_spinParametrix C N hT hH htT
        (a := 0) (b := t₀ - ε + δ) le_rfl hle x y)
  obtain ⟨hF'_int, hleib⟩ := hasDerivAt_setIntegral_Ioo_sub_right
    hδ_pos hb₀_δ hM_nn hF_cont_t₀ hF_int hdiff_F hbound_F'
  have ht₀T : t₀ ∈ Set.Ioc (0 : ℝ) T := ⟨hε.trans ht₀.1, ht₀.2.le⟩
  have hEv_lhs : (fun t ↦ spinKernelConvTrunc ε (spinParametrix C N) H t x y v_y) =ᶠ[𝓝 t₀]
      fun t ↦ ∫ s in Set.Ioo (0 : ℝ) (t - ε), F t s := by
    filter_upwards [Ioo_mem_nhds (by linarith [hδ_pos] : t₀ - δ < t₀)
      (by linarith [hδ_pos] : t₀ < t₀ + δ)] with t ht
    have htT : t ∈ Set.Ioc (0 : ℝ) T :=
      ⟨by linarith [ht.1, ht₀.1, hδ_b, hε], by linarith [ht.2, hδ_T]⟩
    exact spinKernelConvTrunc_apply
      (integrableOn_spinSpatialKernelComp_spinParametrix C N hT hH htT
        (a := 0) (b := t - ε) le_rfl (by linarith) x y) v_y
  have hrem_int : IntegrableOn
      (fun s ↦ spinSpatialKernelComp (spinParametrixRemainder C N (t₀ - s)) (H s) x y v_y)
      (Set.Ioo (0 : ℝ) (t₀ - ε)) :=
    ((ContinuousLinearMap.apply ℂ (SpinSpace P x) v_y).restrictScalars ℝ).integrable_comp
      (integrableOn_spinSpatialKernelComp_regular C hT hR hH ht₀T
        (a := 0) (b := t₀ - ε) le_rfl (by linarith) x y)
  have hlap_int : IntegrableOn
      (fun s ↦ spinLaplacianFun P S
        (fun z ↦ spinSpatialKernelComp (spinParametrix C N (t₀ - s)) (H s) z y v_y) x)
      (Set.Ioo (0 : ℝ) (t₀ - ε)) := by
    have hEq : (fun s ↦ spinLaplacianFun P S
          (fun z ↦ spinSpatialKernelComp (spinParametrix C N (t₀ - s)) (H s) z y v_y) x) =
        fun s ↦ spinSpatialKernelComp (spinParametrixRemainder C N (t₀ - s)) (H s) x y v_y -
          F' t₀ s := funext fun s ↦ by dsimp only [F']; abel
    rw [hEq]
    exact hrem_int.sub (hF'_int.mono_set (Set.Ioo_subset_Ioo_right (by linarith [hδ_pos])))
  have hlap_comm := spinLaplacianFun_spinKernelConvTrunc_spinParametrix_eq C hm hT hH hε ht₀ x y
    v_y hlap_int
  have hF'_split : (∫ s in Set.Ioo (0 : ℝ) (t₀ - ε), F' t₀ s) =
      spinKernelConvTrunc ε (spinParametrixRemainder C N) H t₀ x y v_y -
        spinLaplacianFun P S
          (fun z ↦ spinKernelConvTrunc ε (spinParametrix C N) H t₀ z y v_y) x := by
    rw [spinKernelConvTrunc_apply
      (integrableOn_spinSpatialKernelComp_regular C hT hR hH ht₀T
        (a := 0) (b := t₀ - ε) le_rfl (by linarith) x y) v_y,
      hlap_comm, ← integral_sub hrem_int hlap_int]
  have hfinal := hleib.congr_of_eventuallyEq hEv_lhs
  rw [hF'_split] at hfinal
  have hval_rhs : F t₀ (t₀ - ε) =
      spinSpatialKernelComp (spinParametrix C N ε) (H (t₀ - ε)) x y v_y := by
    dsimp only [F]; ring_nf
  rw [hval_rhs] at hfinal
  convert hfinal using 1
  abel

end SpinTruncatedHeatEq

/-! ### 2. Exact Duhamel PDE for `spinKernelConv (spinParametrix C N) H` -/

section SpinExactDuhamel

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

private theorem exists_spinFrameSet_pair' {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) (x y : M) :
    ∃ Qx Py : SpinFramePatch hdim o P S,
      x ∈ Qx.norm.frameSet ∧ y ∈ Py.norm.frameSet := by
  obtain ⟨ix, hix⟩ := C.normCover.exists_mem_support x
  obtain ⟨iy, hiy⟩ := C.normCover.exists_mem_support y
  exact ⟨C.patch ix, C.patch iy,
    (C.patch ix).norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet ix hix),
    (C.patch iy).norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet iy hiy)⟩

private lemma spinKernelHSNorm_spatialKernelComp_bound {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) {T : ℝ} {m₁ m₂ : ℕ}
    {A H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hA : IsRegularSpinKernelFamily hdim o S T m₁ A)
    (hH : IsRegularSpinKernelFamily hdim o S T m₂ H)
    {BA BH : ℝ} (hBA_nn : 0 ≤ BA) (hBH_nn : 0 ≤ BH)
    (hBA : ∀ s ∈ Set.Ioc (0 : ℝ) T, ∀ a b : M, spinKernelHSNorm P (A s a b) ≤ BA * s ^ 2)
    (hBH : ∀ s ∈ Set.Ioc (0 : ℝ) T, ∀ a b : M, spinKernelHSNorm P (H s a b) ≤ BH * s ^ 2)
    {t s : ℝ} (hts : t - s ∈ Set.Ioc (0 : ℝ) T) (hsT : s ∈ Set.Ioc (0 : ℝ) T) (x y : M) :
    spinKernelHSNorm P (spinSpatialKernelComp (A (t - s)) (H s) x y) ≤
      (riemannianVolume 𝓘(ℝ, E) M).real Set.univ * (BA * T ^ 2 * (BH * T ^ 2)) :=
  spinKernelHSNorm_spatialKernelComp_le C hA hH hts hsT (by positivity) (by positivity)
    (fun a b' ↦ (hBA (t - s) hts a b').trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hts.1.le hts.2 2) hBA_nn))
    (fun a b' ↦ (hBH s hsT a b').trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsT.1.le hsT.2 2) hBH_nn)) x y

/-- Continuity in `t ∈ (ε, T]` of `spinKernelConvTrunc ε A H t x y v_y` for regular `A, H`. -/
private theorem continuousOn_spinKernelConvTrunc_regular_t
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) {m₁ m₂ : ℕ}
    {A H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hA : IsRegularSpinKernelFamily hdim o S T m₁ A)
    (hH : IsRegularSpinKernelFamily hdim o S T m₂ H)
    (x y : M) (v_y : SpinSpace P y) :
    ContinuousOn (fun t ↦ spinKernelConvTrunc ε A H t x y v_y) (Set.Ioc ε T) := by
  obtain ⟨Qx, Py, hx, hy⟩ := exists_spinFrameSet_pair' C x y
  obtain ⟨BA, hBA_nn, hBA⟩ := hA.exists_bound_hsNorm C
  obtain ⟨BH, hBH_nn, hBH⟩ := hH.exists_bound_hsNorm C
  obtain ⟨c_op, hc_nn, hc_le⟩ := exists_opNorm_le_mul_spinKernelHSNorm C x y
  let volM := (riemannianVolume 𝓘(ℝ, E) M).real Set.univ
  let B_bd : ℝ := c_op * (volM * (BA * T ^ 2 * (BH * T ^ 2))) * ‖v_y‖
  have hEq : ∀ t ∈ Set.Ioc ε T, spinKernelConvTrunc ε A H t x y v_y =
      ∫ s in Set.Ioo (0 : ℝ) (t - ε), spinSpatialKernelComp (A (t - s)) (H s) x y v_y :=
    fun t ht ↦ spinKernelConvTrunc_apply
      (integrableOn_spinSpatialKernelComp_regular C hT hA hH ⟨hε.trans ht.1, ht.2⟩ le_rfl
        (by linarith) x y) v_y
  refine (continuousOn_setIntegral_Ioo_of_joint (D := Set.Ioc ε T) (b := fun t ↦ t - ε)
    (T := T) (B := B_bd)
    (mul_nonneg (mul_nonneg hc_nn (mul_nonneg ENNReal.toReal_nonneg (by positivity)))
      (norm_nonneg _))
    (continuous_id.sub continuous_const).continuousOn (fun _ ht ↦ by linarith [ht.2])
    ?_ ?_ ?_).congr hEq
  · intro t ht
    exact (((ContinuousLinearMap.apply ℂ (SpinSpace P x) v_y).restrictScalars ℝ).continuous
      |>.comp_continuousOn
      ((continuousOn_spinSpatialKernelComp_regular_s C hT hA hH ⟨hε.trans ht.1, ht.2⟩ x y).mono
        (Set.Ioo_subset_Ioo_right (by linarith)))).aestronglyMeasurable measurableSet_Ioo
  · intro t ht s hs
    have hts : t - s ∈ Set.Ioc (0 : ℝ) T := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
    have hsT : s ∈ Set.Ioc (0 : ℝ) T := ⟨hs.1, by linarith [hs.2, ht.2]⟩
    calc ‖spinSpatialKernelComp (A (t - s)) (H s) x y v_y‖
        ≤ ‖spinSpatialKernelComp (A (t - s)) (H s) x y‖ * ‖v_y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (c_op * spinKernelHSNorm P (spinSpatialKernelComp (A (t - s)) (H s) x y)) * ‖v_y‖ :=
          mul_le_mul_of_nonneg_right (hc_le _) (norm_nonneg _)
      _ ≤ (c_op * (volM * (BA * T ^ 2 * (BH * T ^ 2)))) * ‖v_y‖ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc_nn) (norm_nonneg _)
          exact spinKernelHSNorm_spatialKernelComp_bound C hA hH hBA_nn hBH_nn hBA hBH hts hsT x y
  · intro t₀ ht₀ s hs
    have hjoint := continuousOn_spinKernelInFrame_spatialKernelComp_regular_joint C hT hA hH Qx Py
    let V := EuclideanSpace ℝ (Fin (4 * (k + 1)))
    let gmap : ℝ → ℝ × ℝ × V × V := fun t ↦ (t - s, s, Qx.norm.chartToV x, Py.norm.chartToV y)
    have hg_cont : Continuous gmap :=
      (continuous_id.sub continuous_const).prodMk
        (continuous_const.prodMk (continuous_const.prodMk continuous_const))
    have hmem : gmap t₀ ∈ Set.Ioc (0 : ℝ) T ×ˢ Set.Ioc (0 : ℝ) T ×ˢ
        Qx.norm.frameCoord ×ˢ Py.norm.frameCoord :=
      ⟨⟨by linarith [hs.2], by linarith [hs.1, ht₀.2]⟩,
        ⟨hs.1, by linarith [hs.2, ht₀.2]⟩,
        Qx.norm.chartToV_mem_frameCoord hx, Py.norm.chartToV_mem_frameCoord hy⟩
    let ev := ((ContinuousLinearMap.apply ℂ (SpinSpace P x) v_y).restrictScalars ℝ).comp
      (spinFrameKernelCoordInv Qx Py hx hy)
    have hcomp : ContinuousWithinAt (fun t ↦ ev (spinKernelInFrame Qx Py
        (spinSpatialKernelComp (A (t - s)) (H s)) (Qx.norm.chartToV x)
        (Py.norm.chartFromV (Py.norm.chartToV y))))
        (Set.Ioc ε T ∩ {t | s < t}) t₀ :=
      (ev.continuous.continuousAt.comp_continuousWithinAt ((hjoint (gmap t₀) hmem).comp
        hg_cont.continuousAt.continuousWithinAt fun t ht ↦
          ⟨⟨sub_pos.mpr ht.2, by linarith [hs.1, ht.1.2]⟩,
            ⟨hs.1, by linarith [hs.2, ht₀.2]⟩,
            Qx.norm.chartToV_mem_frameCoord hx, Py.norm.chartToV_mem_frameCoord hy⟩))
    have hcongr : ∀ t : ℝ, ev (spinKernelInFrame Qx Py (spinSpatialKernelComp (A (t - s)) (H s))
          (Qx.norm.chartToV x) (Py.norm.chartFromV (Py.norm.chartToV y))) =
        spinSpatialKernelComp (A (t - s)) (H s) x y v_y := fun t ↦ by
      rw [Py.norm.chartFromV_chartToV hy, spinKernelInFrame_of_mem Qx Py _
        (Qx.norm.chartToV_mem_frameCoord hx) hy]
      have hc : ∀ {x' : M} (hx' : x' ∈ Qx.norm.frameSet), x' = x →
          spinFrameKernelCoordInv Qx Py hx hy (spinFrameKernelCoord Qx Py hx' hy
            (spinSpatialKernelComp (A (t - s)) (H s) x' y)) =
          spinSpatialKernelComp (A (t - s)) (H s) x y := by
        rintro _ _ rfl
        exact spinFrameKernelCoordInv_spinFrameKernelCoord Qx Py hx hy _
      change (spinFrameKernelCoordInv Qx Py hx hy _) v_y = _
      rw [hc _ (Qx.norm.chartFromV_chartToV hx)]
    refine (hcomp.congr (fun t _ ↦ (hcongr t).symm) (hcongr t₀).symm).mono_of_mem_nhdsWithin ?_
    exact inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds ((isOpen_Ioi (a := s)).mem_nhds
        (Set.mem_Ioi.mpr (by linarith [hs.2, hε]))))

/-- Approximate-identity limit `spinSpatialKernelComp (k_N ε) (H (t - ε)) x y v_y → H t x y v_y`
as `ε → 0⁺` for fixed `t ∈ (0, T]`. -/
private theorem tendsto_spinSpatialKernelComp_spinParametrix_sub_eps
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) {T : ℝ} (hT : 0 < T) {m : ℕ}
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) (x y : M)
    (v_y : SpinSpace P y) :
    Tendsto (fun ε ↦ spinSpatialKernelComp (spinParametrix C N ε) (H (t - ε)) x y v_y)
      (𝓝[>] (0 : ℝ)) (𝓝 (H t x y v_y)) := by
  obtain ⟨ix, hix⟩ := C.normCover.exists_mem_support x
  let Qx := C.patch ix
  have hx : x ∈ Qx.norm.frameSet :=
    Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet ix hix)
  let back : SpinCoordSpace Fpos Fneg →L[ℝ] SpinSpace P x := frameToSpin Qx hx
  have hfun : (fun ε ↦ spinSpatialKernelComp (spinParametrix C N ε) (H (t - ε)) x y v_y) =
      back ∘ fun ε ↦ spinToFrame Qx hx
        (spinSpatialKernelComp (spinParametrix C N ε) (H (t - ε)) x y v_y) :=
    funext fun ε ↦ (frameToSpin_spinToFrame Qx hx _).symm
  rw [hfun, ← frameToSpin_spinToFrame Qx hx (H t x y v_y)]
  refine (back.continuous.tendsto _).comp ?_
  rw [Metric.tendsto_nhds]
  intro η hη
  have hsm0 : IsSmoothSpinor P 0 (fun z ↦ H t z y v_y) :=
    (hH.isSmoothSpinor_x C ht y v_y).of_le (by simp)
  have happrox := tendsto_integral_spinParametrix_apply C N hsm0 x
  have happrox_frame : Tendsto (fun ε ↦ spinToFrame Qx hx
      (∫ z, spinParametrix C N ε x z (H t z y v_y) ∂riemannianVolume 𝓘(ℝ, E) M))
      (𝓝[>] (0 : ℝ)) (𝓝 (spinToFrame Qx hx (H t x y v_y))) :=
    ((spinToFrame Qx hx).continuous.tendsto _).comp happrox
  have h1_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      spinNorm P x
        ((∫ z, spinParametrix C N ε x z (H t z y v_y) ∂riemannianVolume 𝓘(ℝ, E) M) -
          H t x y v_y) < η / 2 := by
    have hball := Metric.tendsto_nhds.mp happrox_frame (η / 2) (by linarith)
    filter_upwards [hball] with ε hε
    rw [dist_eq_norm, ← map_sub] at hε
    change ‖(Qx.spinBasisAt hx).repr _‖ < η / 2 at hε
    rwa [LinearIsometryEquiv.norm_map, ← spinNorm_eq_norm P x] at hε
  obtain ⟨B1, hB1_nn, hB1_le⟩ := exists_bound_integral_spinKernelHSNorm_spinParametrix C N hT
  obtain ⟨δ, hδ_pos, hδ_uc⟩ :=
    hH.exists_uniform_cont_s C ht y v_y (ε := (η / 2) / (B1 + 1)) (by positivity)
  filter_upwards [h1_ev, Ioo_mem_nhdsGT (lt_min hδ_pos (lt_min ht.1 hT))] with ε h1 hε_mem
  have hε_pos : 0 < ε := hε_mem.1
  have hε_δ : ε < δ := lt_of_lt_of_le hε_mem.2 (min_le_left _ _)
  have hε_t : ε < t := lt_of_lt_of_le hε_mem.2 ((min_le_right _ _).trans (min_le_left _ _))
  have hε_T : ε ≤ T :=
    (lt_of_lt_of_le hε_mem.2 ((min_le_right _ _).trans (min_le_right _ _))).le
  have hte_mem : t - ε ∈ Set.Ioc (0 : ℝ) T := ⟨sub_pos.mpr hε_t, by linarith [ht.2]⟩
  have hint_te : Integrable (fun z ↦ spinParametrix C N ε x z (H (t - ε) z y v_y))
      (riemannianVolume 𝓘(ℝ, E) M) :=
    ((ContinuousLinearMap.apply ℂ (SpinSpace P x) v_y).restrictScalars ℝ).integrable_comp
      (integrable_spinParametrix_comp_regular C N hH hε_pos hte_mem x y)
  have hint_t : Integrable (fun z ↦ spinParametrix C N ε x z (H t z y v_y))
      (riemannianVolume 𝓘(ℝ, E) M) :=
    ((ContinuousLinearMap.apply ℂ (SpinSpace P x) v_y).restrictScalars ℝ).integrable_comp
      (integrable_spinParametrix_comp_regular C N hH hε_pos ht x y)
  have hsplit : spinSpatialKernelComp (spinParametrix C N ε) (H (t - ε)) x y v_y -
        H t x y v_y =
      (∫ z, spinParametrix C N ε x z (H (t - ε) z y v_y - H t z y v_y)
        ∂riemannianVolume 𝓘(ℝ, E) M) +
      ((∫ z, spinParametrix C N ε x z (H t z y v_y) ∂riemannianVolume 𝓘(ℝ, E) M) -
        H t x y v_y) := by
    rw [spinSpatialKernelComp_apply
      (integrable_spinParametrix_comp_regular C N hH hε_pos hte_mem x y) v_y]
    have hsub : (∫ z, spinParametrix C N ε x z (H (t - ε) z y v_y - H t z y v_y)
          ∂riemannianVolume 𝓘(ℝ, E) M) =
        (∫ z, spinParametrix C N ε x z (H (t - ε) z y v_y) ∂riemannianVolume 𝓘(ℝ, E) M) -
        (∫ z, spinParametrix C N ε x z (H t z y v_y) ∂riemannianVolume 𝓘(ℝ, E) M) := by
      rw [← integral_sub hint_te hint_t]
      exact integral_congr_ae (ae_of_all _ fun z ↦ map_sub _ _ _)
    rw [hsub]
    abel
  have huc_z : ∀ z : M, spinNorm P z (H (t - ε) z y v_y - H t z y v_y) <
      (η / 2) / (B1 + 1) := fun z ↦
    hδ_uc (t - ε) hte_mem (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε_pos]; exact hε_δ) z
  have h2 : spinNorm P x
      (∫ z, spinParametrix C N ε x z (H (t - ε) z y v_y - H t z y v_y)
        ∂riemannianVolume 𝓘(ℝ, E) M) ≤ B1 * ((η / 2) / (B1 + 1)) := by
    have hint_diff :
        Integrable (fun z ↦ spinParametrix C N ε x z (H (t - ε) z y v_y - H t z y v_y))
          (riemannianVolume 𝓘(ℝ, E) M) :=
      (hint_te.sub hint_t).congr (ae_of_all _ fun z ↦ (map_sub _ _ _).symm)
    let fE := spinToFrame Qx hx
    rw [spinNorm_eq_norm P x, ← LinearIsometryEquiv.norm_map (Qx.spinBasisAt hx).repr]
    change ‖fE (∫ z, spinParametrix C N ε x z (H (t - ε) z y v_y - H t z y v_y)
      ∂riemannianVolume 𝓘(ℝ, E) M)‖ ≤ _
    let _ : FiniteDimensional ℝ (SpinSpace P x) :=
      VectorBundle.finiteDimensional ℝ (Fpos × Fneg) (SpinSpace P) x
    let _ : CompleteSpace (SpinSpace P x) := FiniteDimensional.completeSpace ℝ (SpinSpace P x)
    rw [← fE.integral_comp_comm hint_diff]
    have hpt_le : ∀ z : M, ‖fE (spinParametrix C N ε x z (H (t - ε) z y v_y - H t z y v_y))‖ ≤
        spinKernelHSNorm P (spinParametrix C N ε x z) * ((η / 2) / (B1 + 1)) := fun z ↦ by
      change ‖(Qx.spinBasisAt hx).repr _‖ ≤ _
      rw [LinearIsometryEquiv.norm_map, ← spinNorm_eq_norm P x]
      exact (spinNorm_apply_le P _ _).trans
        (mul_le_mul_of_nonneg_left (huc_z z).le (spinKernelHSNorm_nonneg P _))
    have hhs_int := (hB1_le ε ⟨hε_pos, hε_T⟩ x).1
    calc ‖∫ z, fE (spinParametrix C N ε x z (H (t - ε) z y v_y - H t z y v_y))
            ∂riemannianVolume 𝓘(ℝ, E) M‖
        ≤ ∫ z, ‖fE (spinParametrix C N ε x z (H (t - ε) z y v_y - H t z y v_y))‖
            ∂riemannianVolume 𝓘(ℝ, E) M := norm_integral_le_integral_norm _
      _ ≤ ∫ z, spinKernelHSNorm P (spinParametrix C N ε x z) * ((η / 2) / (B1 + 1))
            ∂riemannianVolume 𝓘(ℝ, E) M :=
          integral_mono (fE.integrable_comp hint_diff).norm (hhs_int.mul_const _) hpt_le
      _ = (∫ z, spinKernelHSNorm P (spinParametrix C N ε x z) ∂riemannianVolume 𝓘(ℝ, E) M) *
            ((η / 2) / (B1 + 1)) := integral_mul_const _ _
      _ ≤ B1 * ((η / 2) / (B1 + 1)) :=
          mul_le_mul_of_nonneg_right (hB1_le ε ⟨hε_pos, hε_T⟩ x).2 (by positivity)
  have h2_lt : B1 * ((η / 2) / (B1 + 1)) < η / 2 := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  rw [dist_eq_norm, ← map_sub]
  change ‖(Qx.spinBasisAt hx).repr _‖ < η
  rw [LinearIsometryEquiv.norm_map, ← spinNorm_eq_norm P x, hsplit]
  exact (spinNorm_add_le P x _ _).trans_lt (by linarith)

private theorem tendsto_spinLaplacianFun_spinKernelConvTrunc
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N m : ℕ} (hm : 2 ≤ m) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    {Qx Py : SpinFramePatch hdim o P S} {x y : M}
    (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet) (v_y : SpinSpace P y)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T)
    {ε : ℕ → ℝ} (hε_pos : ∀ n : ℕ, 0 < ε n) (hε_lt : ∀ n : ℕ, ε n < t)
    (hε_tend : Tendsto ε atTop (𝓝 (0 : ℝ)))
    (hKH : IsRegularSpinKernelFamily hdim o S T m (spinKernelConv (spinParametrix C N) H))
    {B_sub : ℝ} (hBsub_nn : 0 ≤ B_sub)
    (hBsub_diff : ∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ ε > 0, ε < t →
      ∀ y ∈ Py.norm.frameSet, ∀ u ∈ ({Qx.norm.chartToV x} : Set _), ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (fun u' ↦ spinKernelInFrame Qx Py
          (spinKernelConv (spinParametrix C N) H t) u' y) u -
        iteratedFDeriv ℝ j (fun u' ↦ spinKernelInFrame Qx Py
          (spinKernelConvTrunc ε (spinParametrix C N) H t) u' y) u‖ ≤
          B_sub * t ^ 2 * ε) :
    Tendsto (fun n ↦ spinLaplacianFun P S
        (fun z ↦ spinKernelConvTrunc (ε n) (spinParametrix C N) H t z y v_y) x)
      atTop (𝓝 (spinLaplacianFun P S
        (fun z ↦ spinKernelConv (spinParametrix C N) H t z y v_y) x)) := by
  let u₀ := Qx.norm.chartToV x
  have hu₀ : u₀ ∈ Qx.norm.frameCoord := Qx.norm.chartToV_mem_frameCoord hx
  have hm_top : (2 : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast hm
  refine tendsto_spinLaplacianFun_of_tendsto_spinKernelInFrame Qx Py hx hy v_y
    (Eventually.of_forall fun n ↦
      ((contDiffOn_spinKernelInFrame_spinKernelConvTrunc_spinParametrix C N m hT hH Qx Py
        (hε_pos n).le ht hy).contDiffAt (Qx.norm.isOpen_frameCoord.mem_nhds hu₀)).of_le hm_top)
    (((hKH.contDiffOn_x t ht Qx Py y hy).contDiffAt
      (Qx.norm.isOpen_frameCoord.mem_nhds hu₀)).of_le hm_top)
    fun j hj ↦ ?_
  rw [Metric.tendsto_nhds]
  intro η hη
  have h0_tend : Tendsto (fun n ↦ B_sub * t ^ 2 * ε n) atTop (𝓝 (0 : ℝ)) := by
    simpa using hε_tend.const_mul (B_sub * t ^ 2)
  filter_upwards [Metric.tendsto_nhds.mp h0_tend η hη] with n hn
  rw [dist_eq_norm, norm_sub_rev]
  have hbd := hBsub_diff t ht (ε n) (hε_pos n) (hε_lt n) y hy u₀ rfl j (hj.trans hm)
  have hlt : B_sub * t ^ 2 * ε n < η := by
    have hnn : 0 ≤ B_sub * t ^ 2 * ε n := by positivity [hBsub_nn, hε_pos n]
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hn
  exact hbd.trans_lt hlt

private lemma apply_spinFrameKernelCoordInv_spinKernelInFrame
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Qx Py : SpinFramePatch hdim o P S) {x y : M}
    (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet) (v_y : SpinSpace P y)
    (A : ∀ x' y' : M, SpinKernelFiber P x' y') :
    (((ContinuousLinearMap.apply ℂ (SpinSpace P x) v_y).restrictScalars ℝ).comp
      (spinFrameKernelCoordInv Qx Py hx hy))
      (spinKernelInFrame Qx Py A (Qx.norm.chartToV x)
        (Py.norm.chartFromV (Py.norm.chartToV y))) = A x y v_y := by
  have hu₀ : Qx.norm.chartToV x ∈ Qx.norm.frameCoord := Qx.norm.chartToV_mem_frameCoord hx
  rw [Py.norm.chartFromV_chartToV hy, spinKernelInFrame_of_mem Qx Py A hu₀ hy]
  have hc : ∀ {x' : M} (hx' : x' ∈ Qx.norm.frameSet), x' = x →
      spinFrameKernelCoordInv Qx Py hx hy (spinFrameKernelCoord Qx Py hx' hy (A x' y)) =
        A x y := by
    rintro _ _ rfl; exact spinFrameKernelCoordInv_spinFrameKernelCoord Qx Py hx hy _
  change (spinFrameKernelCoordInv Qx Py hx hy _) v_y = _
  rw [hc _ (Qx.norm.chartFromV_chartToV hx)]

private theorem continuousOn_spinKernelConvTrunc_rhs
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N m : ℕ} (hm : 2 ≤ m)
    (hN : 2 * (k + 1) ≤ N) (hN4 : 4 ≤ 2 * (N - 2 * (k + 1)))
    {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    {Qx Py : SpinFramePatch hdim o P S} {x y : M}
    (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet) (v_y : SpinSpace P y)
    {a t₁ ε : ℝ} (hε : 0 < ε) (hε_a : ε < a) (ht₁ : t₁ < T) :
    ContinuousOn (fun t ↦
      spinSpatialKernelComp (spinParametrix C N ε) (H (t - ε)) x y v_y +
        spinKernelConvTrunc ε (spinParametrixRemainder C N) H t x y v_y -
        spinLaplacianFun P S
          (fun z ↦ spinKernelConvTrunc ε (spinParametrix C N) H t z y v_y) x)
      (Set.Icc a t₁) := by
  have hR := isRegularSpinKernelFamily_spinParametrixRemainder C hN hN4 hT
  let u₀ := Qx.norm.chartToV x
  have hu₀ : u₀ ∈ Qx.norm.frameCoord := Qx.norm.chartToV_mem_frameCoord hx
  let ev_inv := ((ContinuousLinearMap.apply ℂ (SpinSpace P x) v_y).restrictScalars ℝ).comp
    (spinFrameKernelCoordInv Qx Py hx hy)
  have hback : ∀ A : ∀ x' y' : M, SpinKernelFiber P x' y',
      ev_inv (spinKernelInFrame Qx Py A u₀ (Py.norm.chartFromV (Py.norm.chartToV y))) =
        A x y v_y := apply_spinFrameKernelCoordInv_spinKernelInFrame Qx Py hx hy v_y
  have h1 : ContinuousOn
      (fun t ↦ spinSpatialKernelComp (spinParametrix C N ε) (H (t - ε)) x y v_y)
      (Set.Icc a t₁) := by
    let V := EuclideanSpace ℝ (Fin (4 * (k + 1)))
    have hjoint := continuousOn_spinKernelInFrame_spinSpatialKernelComp_spinParametrix_joint
      C N hH Qx Py
    let gmap : ℝ → ℝ × ℝ × V × V := fun t ↦ (ε, t - ε, u₀, Py.norm.chartToV y)
    have hg : Continuous gmap :=
      continuous_const.prodMk ((continuous_id.sub continuous_const).prodMk
        (continuous_const.prodMk continuous_const))
    have hc : ContinuousOn
        (fun t ↦ ev_inv (spinKernelInFrame Qx Py
          (spinSpatialKernelComp (spinParametrix C N ε) (H (t - ε)))
          u₀ (Py.norm.chartFromV (Py.norm.chartToV y))))
        (Set.Icc a t₁) :=
      ev_inv.continuous.comp_continuousOn
        (hjoint.comp (s := Set.Icc a t₁) hg.continuousOn fun t ht ↦
          ⟨Set.mem_Ioi.mpr hε, ⟨by linarith [ht.1, hε_a], by linarith [ht.2, ht₁, hε]⟩,
            hu₀, Py.norm.chartToV_mem_frameCoord hy⟩)
    exact hc.congr fun t _ ↦ (hback _).symm
  have h2 : ContinuousOn
      (fun t ↦ spinKernelConvTrunc ε (spinParametrixRemainder C N) H t x y v_y)
      (Set.Icc a t₁) :=
    (continuousOn_spinKernelConvTrunc_regular_t C hT hε hR hH x y v_y).mono
      fun t ht ↦ ⟨lt_of_lt_of_le hε_a ht.1, ht.2.trans ht₁.le⟩
  have h3 : ContinuousOn (fun t ↦ spinLaplacianFun P S
        (fun z ↦ spinKernelConvTrunc ε (spinParametrix C N) H t z y v_y) x)
      (Set.Icc a t₁) := fun t ht ↦ by
    have htT : t ∈ Set.Ioc (0 : ℝ) T := ⟨by linarith [ht.1], ht.2.trans ht₁.le⟩
    have hsub : Set.Icc a t₁ ⊆ Set.Ioc ε T := fun s hs ↦
      ⟨lt_of_lt_of_le hε_a hs.1, hs.2.trans ht₁.le⟩
    refine tendsto_spinLaplacianFun_of_tendsto_spinKernelInFrame Qx Py hx hy v_y
      (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact ((contDiffOn_spinKernelInFrame_spinKernelConvTrunc_spinParametrix C N m hT hH Qx Py
          hε.le ⟨by linarith [hs.1], hs.2.trans ht₁.le⟩ hy).contDiffAt
          (Qx.norm.isOpen_frameCoord.mem_nhds hu₀)).of_le (by exact_mod_cast hm))
      (((contDiffOn_spinKernelInFrame_spinKernelConvTrunc_spinParametrix C N m hT hH Qx Py
        hε.le htT hy).contDiffAt (Qx.norm.isOpen_frameCoord.mem_nhds hu₀)).of_le
        (by exact_mod_cast hm))
      fun j hj ↦ ?_
    exact ((continuousOn_iteratedFDeriv_spinKernelInFrame_spinKernelConvTrunc_spinParametrix_t
      C N m hT hε hH Qx Py hu₀ hy (hj.trans hm)).mono hsub) t ht
  exact (h1.add h2).sub h3

private theorem continuousOn_spinKernelConv_rhs
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N m : ℕ} (hm : 2 ≤ m)
    (hN : 2 * (k + 1) ≤ N) (hN4 : 4 ≤ 2 * (N - 2 * (k + 1)))
    {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    {Qx Py : SpinFramePatch hdim o P S} {x y : M}
    (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet) (v_y : SpinSpace P y)
    {a t₁ : ℝ} (ha : 0 < a) (ht₁ : t₁ < T) :
    ContinuousOn (fun t ↦
      H t x y v_y + spinKernelConv (spinParametrixRemainder C N) H t x y v_y -
        spinLaplacianFun P S (fun z ↦ spinKernelConv (spinParametrix C N) H t z y v_y) x)
      (Set.Icc a t₁) := by
  have hR := isRegularSpinKernelFamily_spinParametrixRemainder C hN hN4 hT
  have hKH := isRegularSpinKernelFamily_spinKernelConv_spinParametrix C N hT hH
  have hRH := isRegularSpinKernelFamily_spinKernelConv_regular C hT hR hH
  let u₀ := Qx.norm.chartToV x
  have hu₀ : u₀ ∈ Qx.norm.frameCoord := Qx.norm.chartToV_mem_frameCoord hx
  let ev_inv := ((ContinuousLinearMap.apply ℂ (SpinSpace P x) v_y).restrictScalars ℝ).comp
    (spinFrameKernelCoordInv Qx Py hx hy)
  have hback : ∀ A : ∀ x' y' : M, SpinKernelFiber P x' y',
      ev_inv (spinKernelInFrame Qx Py A u₀ (Py.norm.chartFromV (Py.norm.chartToV y))) =
        A x y v_y := apply_spinFrameKernelCoordInv_spinKernelInFrame Qx Py hx hy v_y
  have h1 : ContinuousOn (fun t ↦ H t x y v_y) (Set.Icc a t₁) := by
    have hg : Continuous (fun t : ℝ ↦ (t, u₀, Py.norm.chartToV y)) :=
      continuous_id.prodMk (continuous_const.prodMk continuous_const)
    have hc : ContinuousOn
        (fun t ↦ ev_inv (spinKernelInFrame Qx Py (H t) u₀
          (Py.norm.chartFromV (Py.norm.chartToV y))))
        (Set.Icc a t₁) :=
      ev_inv.continuous.comp_continuousOn
        ((hH.continuousOn_joint Qx Py).comp hg.continuousOn fun t ht ↦
          ⟨⟨by linarith [ht.1], ht.2.trans ht₁.le⟩, hu₀, Py.norm.chartToV_mem_frameCoord hy⟩)
    exact hc.congr fun t _ ↦ (hback _).symm
  have h2 : ContinuousOn
      (fun t ↦ spinKernelConv (spinParametrixRemainder C N) H t x y v_y)
      (Set.Icc a t₁) := by
    have hg : Continuous (fun t : ℝ ↦ (t, u₀, Py.norm.chartToV y)) :=
      continuous_id.prodMk (continuous_const.prodMk continuous_const)
    have hc : ContinuousOn
        (fun t ↦ ev_inv (spinKernelInFrame Qx Py
          (spinKernelConv (spinParametrixRemainder C N) H t) u₀
          (Py.norm.chartFromV (Py.norm.chartToV y))))
        (Set.Icc a t₁) :=
      ev_inv.continuous.comp_continuousOn
        ((hRH.continuousOn_joint Qx Py).comp hg.continuousOn fun t ht ↦
          ⟨⟨by linarith [ht.1], ht.2.trans ht₁.le⟩, hu₀, Py.norm.chartToV_mem_frameCoord hy⟩)
    exact hc.congr fun t _ ↦ (hback _).symm
  have h3 : ContinuousOn (fun t ↦ spinLaplacianFun P S
        (fun z ↦ spinKernelConv (spinParametrix C N) H t z y v_y) x)
      (Set.Icc a t₁) := fun t ht ↦ by
    have htT : t ∈ Set.Ioc (0 : ℝ) T := ⟨by linarith [ht.1], ht.2.trans ht₁.le⟩
    have hsub : Set.Icc a t₁ ⊆ Set.Ioc (0 : ℝ) T := fun s hs ↦
      ⟨by linarith [hs.1], hs.2.trans ht₁.le⟩
    refine tendsto_spinLaplacianFun_of_tendsto_spinKernelInFrame Qx Py hx hy v_y
      (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact ((hKH.contDiffOn_x s ⟨by linarith [hs.1], hs.2.trans ht₁.le⟩
          Qx Py y hy).contDiffAt
          (Qx.norm.isOpen_frameCoord.mem_nhds hu₀)).of_le (by exact_mod_cast hm))
      (((hKH.contDiffOn_x t htT Qx Py y hy).contDiffAt
        (Qx.norm.isOpen_frameCoord.mem_nhds hu₀)).of_le (by exact_mod_cast hm))
      fun j hj ↦ ?_
    exact ((continuousOn_iteratedFDeriv_spinKernelInFrame_spinKernelConv_spinParametrix_t
      C N m hT hH Qx Py hu₀ hy (hj.trans hm)).mono hsub) t ht
  exact (h1.add h2).sub h3

private theorem tendsto_spinKernelConvTrunc_rhs
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N m : ℕ} (hm : 2 ≤ m)
    (hN : 2 * (k + 1) ≤ N) (hN4 : 4 ≤ 2 * (N - 2 * (k + 1)))
    {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    {Qx Py : SpinFramePatch hdim o P S} {x y : M}
    (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet) (v_y : SpinSpace P y)
    {t : ℝ} (htT : t ∈ Set.Ioc (0 : ℝ) T) {ε : ℕ → ℝ}
    (hε_pos : ∀ n : ℕ, 0 < ε n) (hε_lt : ∀ n : ℕ, ε n < t)
    (hε_tend : Tendsto ε atTop (𝓝[>] (0 : ℝ)))
    (hKH : IsRegularSpinKernelFamily hdim o S T m (spinKernelConv (spinParametrix C N) H))
    {B_sub : ℝ} (hBsub_nn : 0 ≤ B_sub)
    (hBsub_diff : ∀ s ∈ Set.Ioc (0 : ℝ) T, ∀ δ : ℝ, 0 < δ → δ < s →
      ∀ y' ∈ Py.norm.frameSet, ∀ u ∈ ({Qx.norm.chartToV x} : Set _), ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j
            (fun u' ↦ spinKernelInFrame Qx Py (spinKernelConv (spinParametrix C N) H s) u' y') u -
          iteratedFDeriv ℝ j
            (fun u' ↦ spinKernelInFrame Qx Py
              (spinKernelConvTrunc δ (spinParametrix C N) H s) u' y') u‖ ≤
          B_sub * s ^ 2 * δ) :
    Tendsto (fun n ↦
      spinSpatialKernelComp (spinParametrix C N (ε n)) (H (t - ε n)) x y v_y +
        spinKernelConvTrunc (ε n) (spinParametrixRemainder C N) H t x y v_y -
        spinLaplacianFun P S
          (fun z ↦ spinKernelConvTrunc (ε n) (spinParametrix C N) H t z y v_y) x)
      atTop
      (𝓝 (H t x y v_y + spinKernelConv (spinParametrixRemainder C N) H t x y v_y -
        spinLaplacianFun P S (fun z ↦ spinKernelConv (spinParametrix C N) H t z y v_y) x)) := by
  let _ : FiniteDimensional ℝ (SpinSpace P x) := spinSpace_finiteReal P x
  let _ : CompleteSpace (SpinSpace P x) := FiniteDimensional.completeSpace ℝ (SpinSpace P x)
  have hR := isRegularSpinKernelFamily_spinParametrixRemainder C hN hN4 hT
  obtain ⟨BR, hBR_nn, hBR⟩ := hR.exists_bound_hsNorm C
  obtain ⟨BH, hBH_nn, hBH⟩ := hH.exists_bound_hsNorm C
  obtain ⟨c_op, hc_nn, hc_le⟩ := exists_opNorm_le_mul_spinKernelHSNorm C x y
  let volM := (riemannianVolume 𝓘(ℝ, E) M).real Set.univ
  have hε_tend0 : Tendsto ε atTop (𝓝 (0 : ℝ)) := hε_tend.mono_right nhdsWithin_le_nhds
  have h1 : Tendsto (fun n ↦
        spinSpatialKernelComp (spinParametrix C N (ε n)) (H (t - ε n)) x y v_y)
      atTop (𝓝 (H t x y v_y)) :=
    (tendsto_spinSpatialKernelComp_spinParametrix_sub_eps C N hT hH htT x y v_y).comp hε_tend
  have h2 : Tendsto
      (fun n ↦ spinKernelConvTrunc (ε n) (spinParametrixRemainder C N) H t x y v_y)
      atTop (𝓝 (spinKernelConv (spinParametrixRemainder C N) H t x y v_y)) := by
    let M_rem : ℝ := c_op * (volM * (BR * T ^ 2 * (BH * T ^ 2))) * ‖v_y‖
    have hMrem_nn : 0 ≤ M_rem :=
      mul_nonneg (mul_nonneg hc_nn (mul_nonneg ENNReal.toReal_nonneg (by positivity)))
        (norm_nonneg _)
    rw [Metric.tendsto_nhds]
    intro η hη
    have h0_tend : Tendsto (fun n ↦ M_rem * ε n) atTop (𝓝 (0 : ℝ)) := by
      simpa using hε_tend0.const_mul M_rem
    filter_upwards [Metric.tendsto_nhds.mp h0_tend η hη] with n hn
    have hdiff_r := spinKernelConv_sub_spinKernelConvTrunc (hε_pos n) (hε_lt n)
      (integrableOn_spinSpatialKernelComp_regular C hT hR hH htT le_rfl le_rfl x y)
    rw [dist_eq_norm, norm_sub_rev]
    have hint_tail_ker : IntegrableOn
        (fun s ↦ spinSpatialKernelComp (spinParametrixRemainder C N (t - s)) (H s) x y)
        (Set.Ioo (t - ε n) t) volume :=
      integrableOn_spinSpatialKernelComp_regular (a := t - ε n) (b := t) C hT hR hH htT
        (by linarith [hε_lt n]) le_rfl x y
    have hsub_apply : spinKernelConv (spinParametrixRemainder C N) H t x y v_y -
        spinKernelConvTrunc (ε n) (spinParametrixRemainder C N) H t x y v_y =
        ∫ s in Set.Ioo (t - ε n) t,
          spinSpatialKernelComp (spinParametrixRemainder C N (t - s)) (H s) x y v_y := by
      change (spinKernelConv (spinParametrixRemainder C N) H t x y -
        spinKernelConvTrunc (ε n) (spinParametrixRemainder C N) H t x y) v_y = _
      rw [hdiff_r]
      exact (((ContinuousLinearMap.apply ℂ (SpinSpace P x) v_y).restrictScalars ℝ)
        |>.integral_comp_comm hint_tail_ker).symm
    rw [hsub_apply]
    have hbd_tail : ‖∫ s in Set.Ioo (t - ε n) t,
          spinSpatialKernelComp (spinParametrixRemainder C N (t - s)) (H s) x y v_y‖ ≤
        M_rem * ε n := by
      have hint_tail :=
        ((ContinuousLinearMap.apply ℂ (SpinSpace P x) v_y).restrictScalars ℝ).integrable_comp
          hint_tail_ker
      calc ‖∫ s in Set.Ioo (t - ε n) t, _‖
          ≤ ∫ s in Set.Ioo (t - ε n) t,
              ‖spinSpatialKernelComp (spinParametrixRemainder C N (t - s)) (H s) x y v_y‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Set.Ioo (t - ε n) t, M_rem := by
            refine integral_mono_ae hint_tail.norm
              (integrableOn_const (by simp [Real.volume_Ioo])) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            have hts : t - s ∈ Set.Ioc (0 : ℝ) T :=
              ⟨sub_pos.mpr hs.2, by linarith [hs.1, htT.2, hε_lt n]⟩
            have hsT : s ∈ Set.Ioc (0 : ℝ) T :=
              ⟨by linarith [hs.1, hε_lt n], hs.2.le.trans htT.2⟩
            calc ‖spinSpatialKernelComp (spinParametrixRemainder C N (t - s)) (H s) x y v_y‖
                ≤ ‖spinSpatialKernelComp (spinParametrixRemainder C N (t - s)) (H s) x y‖ *
                    ‖v_y‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ (c_op * spinKernelHSNorm P _) * ‖v_y‖ :=
                  mul_le_mul_of_nonneg_right (hc_le _) (norm_nonneg _)
              _ ≤ M_rem := by
                  refine mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left ?_ hc_nn) (norm_nonneg _)
                  exact spinKernelHSNorm_spatialKernelComp_bound C hR hH hBR_nn hBH_nn hBR hBH
                    hts hsT x y
        _ = M_rem * ε n := by
            rw [setIntegral_const, smul_eq_mul,
              Real.volume_real_Ioo_of_le (by linarith [hε_pos n])]
            ring
    have hlt : M_rem * ε n < η := by
      have hnn : 0 ≤ M_rem * ε n := mul_nonneg hMrem_nn (hε_pos n).le
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hn
    exact hbd_tail.trans_lt hlt
  have h3 : Tendsto (fun n ↦ spinLaplacianFun P S
        (fun z ↦ spinKernelConvTrunc (ε n) (spinParametrix C N) H t z y v_y) x)
      atTop (𝓝 (spinLaplacianFun P S
        (fun z ↦ spinKernelConv (spinParametrix C N) H t z y v_y) x)) :=
    tendsto_spinLaplacianFun_spinKernelConvTrunc C hm hT hH hx hy v_y htT hε_pos
      hε_lt hε_tend0 hKH hBsub_nn hBsub_diff
  exact (h1.add h2).sub h3

private theorem norm_spinKernelConvTrunc_rhs_le
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N m : ℕ} (hm : 2 ≤ m)
    (hN : 2 * (k + 1) ≤ N) (hN4 : 4 ≤ 2 * (N - 2 * (k + 1)))
    {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    {Qx Py : SpinFramePatch hdim o P S} {x y : M}
    (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet) (v_y : SpinSpace P y)
    {B_comp BR BH c_op C_lap B_sub : ℝ}
    (hBcomp_nn : 0 ≤ B_comp) (hBR_nn : 0 ≤ BR) (hBH_nn : 0 ≤ BH)
    (hc_nn : 0 ≤ c_op) (hClap_nn : 0 ≤ C_lap) (hBsub_nn : 0 ≤ B_sub)
    (hBcomp_le : ∀ s ∈ Set.Ioc (0 : ℝ) T, ∀ r ∈ Set.Ioc (0 : ℝ) T, ∀ a b : M,
      spinKernelHSNorm P (spinSpatialKernelComp (spinParametrix C N s) (H r) a b) ≤
        B_comp * r ^ 2)
    (hBR : ∀ s ∈ Set.Ioc (0 : ℝ) T, ∀ a b : M,
      spinKernelHSNorm P (spinParametrixRemainder C N s a b) ≤ BR * s ^ 2)
    (hBH : ∀ s ∈ Set.Ioc (0 : ℝ) T, ∀ a b : M,
      spinKernelHSNorm P (H s a b) ≤ BH * s ^ 2)
    (hc_le : ∀ A : SpinKernelFiber P x y, ‖A‖ ≤ c_op * spinKernelHSNorm P A)
    (hClap : ∀ (u₀ : ℝ), ∀ K : ∀ x' y' : M, SpinKernelFiber P x' y',
      ContDiffAt ℝ 2 (fun u ↦ spinKernelInFrame Qx Py K u y) (Qx.norm.chartToV x) →
      ‖spinLaplacianFun P S (fun z ↦ K z y v_y) x‖ ≤ C_lap * (‖u₀‖ * 0 +
        ‖iteratedFDeriv ℝ 0 (fun u' ↦ spinKernelInFrame Qx Py K u' y) (Qx.norm.chartToV x)‖ +
        ‖iteratedFDeriv ℝ 1 (fun u' ↦ spinKernelInFrame Qx Py K u' y) (Qx.norm.chartToV x)‖ +
        ‖iteratedFDeriv ℝ 2 (fun u' ↦ spinKernelInFrame Qx Py K u' y) (Qx.norm.chartToV x)‖))
    (hBsub_trunc : ∀ s ∈ Set.Ioc (0 : ℝ) T, ∀ δ : ℝ, 0 ≤ δ → δ < s →
      ∀ y' ∈ Py.norm.frameSet, ∀ u ∈ ({Qx.norm.chartToV x} : Set _), ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j
          (fun u' ↦ spinKernelInFrame Qx Py
            (spinKernelConvTrunc δ (spinParametrix C N) H s) u' y') u‖ ≤ B_sub * s ^ 3)
    {t δ : ℝ} (htT : t ∈ Set.Ioc (0 : ℝ) T) (hδ : 0 < δ) (hδt : δ < t) :
    ‖spinSpatialKernelComp (spinParametrix C N δ) (H (t - δ)) x y v_y +
        spinKernelConvTrunc δ (spinParametrixRemainder C N) H t x y v_y -
        spinLaplacianFun P S
          (fun z ↦ spinKernelConvTrunc δ (spinParametrix C N) H t z y v_y) x‖ ≤
      c_op * (B_comp * T ^ 2) * ‖v_y‖ +
        c_op * ((riemannianVolume 𝓘(ℝ, E) M).real Set.univ * (BR * T ^ 2 * (BH * T ^ 2))) * T *
          ‖v_y‖ + C_lap * (3 * (B_sub * T ^ 3)) := by
  have hR := isRegularSpinKernelFamily_spinParametrixRemainder C hN hN4 hT
  let u₀ := Qx.norm.chartToV x
  have hu₀ : u₀ ∈ Qx.norm.frameCoord := Qx.norm.chartToV_mem_frameCoord hx
  let volM := (riemannianVolume 𝓘(ℝ, E) M).real Set.univ
  have hδT : δ ∈ Set.Ioc (0 : ℝ) T := ⟨hδ, hδt.le.trans htT.2⟩
  have hteT : t - δ ∈ Set.Ioc (0 : ℝ) T := ⟨by linarith, by linarith [htT.2]⟩
  have h1 : ‖spinSpatialKernelComp (spinParametrix C N δ) (H (t - δ)) x y v_y‖ ≤
      c_op * (B_comp * T ^ 2) * ‖v_y‖ := by
    calc ‖spinSpatialKernelComp (spinParametrix C N δ) (H (t - δ)) x y v_y‖
        ≤ ‖spinSpatialKernelComp (spinParametrix C N δ) (H (t - δ)) x y‖ * ‖v_y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (c_op * spinKernelHSNorm P _) * ‖v_y‖ :=
          mul_le_mul_of_nonneg_right (hc_le _) (norm_nonneg _)
      _ ≤ (c_op * (B_comp * T ^ 2)) * ‖v_y‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            ((hBcomp_le δ hδT (t - δ) hteT x y).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hteT.1.le hteT.2 2) hBcomp_nn))
            hc_nn) (norm_nonneg _)
  have h2 : ‖spinKernelConvTrunc δ (spinParametrixRemainder C N) H t x y v_y‖ ≤
      c_op * (volM * (BR * T ^ 2 * (BH * T ^ 2))) * T * ‖v_y‖ := by
    have hint_r : IntegrableOn
        (fun s ↦ spinSpatialKernelComp (spinParametrixRemainder C N (t - s)) (H s) x y)
        (Set.Ioo (0 : ℝ) (t - δ)) volume :=
      integrableOn_spinSpatialKernelComp_regular (a := 0) (b := t - δ) C hT hR hH htT le_rfl
        (by linarith) x y
    rw [spinKernelConvTrunc_apply hint_r v_y]
    let M_rem := c_op * (volM * (BR * T ^ 2 * (BH * T ^ 2))) * ‖v_y‖
    calc ‖∫ s in Set.Ioo (0 : ℝ) (t - δ),
            spinSpatialKernelComp (spinParametrixRemainder C N (t - s)) (H s) x y v_y‖
        ≤ ∫ s in Set.Ioo (0 : ℝ) (t - δ),
            ‖spinSpatialKernelComp (spinParametrixRemainder C N (t - s)) (H s) x y v_y‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Ioo (0 : ℝ) (t - δ), M_rem := by
          refine integral_mono_ae
            (((ContinuousLinearMap.apply ℂ (SpinSpace P x) v_y).restrictScalars ℝ)
              |>.integrable_comp hint_r).norm
            (integrableOn_const (by simp [Real.volume_Ioo])) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hts : t - s ∈ Set.Ioc (0 : ℝ) T :=
            ⟨by linarith [hs.2, hδ], by linarith [hs.1, htT.2]⟩
          have hsT : s ∈ Set.Ioc (0 : ℝ) T := ⟨hs.1, by linarith [hs.2, htT.2, hδ]⟩
          calc ‖spinSpatialKernelComp (spinParametrixRemainder C N (t - s)) (H s) x y v_y‖
              ≤ ‖spinSpatialKernelComp (spinParametrixRemainder C N (t - s)) (H s) x y‖ *
                  ‖v_y‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (c_op * spinKernelHSNorm P _) * ‖v_y‖ :=
                mul_le_mul_of_nonneg_right (hc_le _) (norm_nonneg _)
            _ ≤ M_rem := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left ?_ hc_nn) (norm_nonneg _)
                exact spinKernelHSNorm_spatialKernelComp_bound C hR hH hBR_nn hBH_nn hBR hBH hts hsT
                  x y
      _ = (t - δ) * M_rem := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hteT.1.le, sub_zero]
      _ ≤ T * M_rem := mul_le_mul_of_nonneg_right hteT.2
          (mul_nonneg (mul_nonneg hc_nn (mul_nonneg ENNReal.toReal_nonneg (by positivity)))
            (norm_nonneg _))
      _ = c_op * (volM * (BR * T ^ 2 * (BH * T ^ 2))) * T * ‖v_y‖ := by
          dsimp only [M_rem]; ring
  have h3 : ‖spinLaplacianFun P S
        (fun z ↦ spinKernelConvTrunc δ (spinParametrix C N) H t z y v_y) x‖ ≤
      C_lap * (3 * (B_sub * T ^ 3)) := by
    have hcd : ContDiffAt ℝ 2 (fun u ↦ spinKernelInFrame Qx Py
        (spinKernelConvTrunc δ (spinParametrix C N) H t) u y) u₀ :=
      ((contDiffOn_spinKernelInFrame_spinKernelConvTrunc_spinParametrix C N m hT hH Qx Py
        hδ.le htT hy).contDiffAt (Qx.norm.isOpen_frameCoord.mem_nhds hu₀)).of_le
        (by exact_mod_cast hm)
    have hj_le : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fun u' ↦ spinKernelInFrame Qx Py
        (spinKernelConvTrunc δ (spinParametrix C N) H t) u' y) u₀‖ ≤ B_sub * T ^ 3 :=
      fun j hj ↦ (hBsub_trunc t htT δ hδ.le hδt y hy u₀ rfl j (hj.trans hm)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htT.1.le htT.2 3) hBsub_nn)
    have hclap := hClap (0 : ℝ) (spinKernelConvTrunc δ (spinParametrix C N) H t) hcd
    simp only [norm_zero, zero_mul, zero_add] at hclap
    exact hclap.trans (mul_le_mul_of_nonneg_left
      (by linarith [hj_le 0 (by omega), hj_le 1 (by omega), hj_le 2 le_rfl]) hClap_nn)
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)

/-- **Exact Duhamel PDE for `spinKernelConv (spinParametrix C N) H`**:
for `H` `(T, m)`-regular (`2 ≤ m`), `2 * (k + 1) ≤ N`, `4 ≤ 2 * (N - 2 * (k + 1))`, and
`t₀ ∈ (0, T)`:
`(∂_t + D_x²) (spinParametrix C N ⋆ H) = H + spinParametrixRemainder C N ⋆ H`. -/
theorem hasDerivAt_spinKernelConv_spinParametrix_add_spinLaplacianFun
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N m : ℕ} (hm : 2 ≤ m)
    (hN : 2 * (k + 1) ≤ N) (hN4 : 4 ≤ 2 * (N - 2 * (k + 1)))
    {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) T) (x y : M)
    (v_y : SpinSpace P y) :
    HasDerivAt
      (fun t ↦ spinKernelConv (spinParametrix C N) H t x y v_y)
      (H t₀ x y v_y + spinKernelConv (spinParametrixRemainder C N) H t₀ x y v_y -
        spinLaplacianFun P S
          (fun z ↦ spinKernelConv (spinParametrix C N) H t₀ z y v_y) x) t₀ := by
  let _ : FiniteDimensional ℝ (SpinSpace P x) := spinSpace_finiteReal P x
  let _ : CompleteSpace (SpinSpace P x) := FiniteDimensional.completeSpace ℝ (SpinSpace P x)
  have hR : IsRegularSpinKernelFamily hdim o S T 0 (spinParametrixRemainder C N) :=
    isRegularSpinKernelFamily_spinParametrixRemainder C hN hN4 hT
  have hKH : IsRegularSpinKernelFamily hdim o S T m
      (spinKernelConv (spinParametrix C N) H) :=
    isRegularSpinKernelFamily_spinKernelConv_spinParametrix C N hT hH
  obtain ⟨Qx, Py, hx, hy⟩ := exists_spinFrameSet_pair' C x y
  let u₀ := Qx.norm.chartToV x
  have hu₀ : u₀ ∈ Qx.norm.frameCoord := Qx.norm.chartToV_mem_frameCoord hx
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
  let g : ℝ → SpinSpace P x :=
    fun t ↦ spinKernelConv (spinParametrix C N) H t x y v_y
  let g_n : ℕ → ℝ → SpinSpace P x :=
    fun n t ↦ spinKernelConvTrunc (ε n) (spinParametrix C N) H t x y v_y
  let rhs : ℝ → SpinSpace P x := fun t ↦
    H t x y v_y + spinKernelConv (spinParametrixRemainder C N) H t x y v_y -
      spinLaplacianFun P S (fun z ↦ spinKernelConv (spinParametrix C N) H t z y v_y) x
  let rhs_n : ℕ → ℝ → SpinSpace P x := fun n t ↦
    spinSpatialKernelComp (spinParametrix C N (ε n)) (H (t - ε n)) x y v_y +
      spinKernelConvTrunc (ε n) (spinParametrixRemainder C N) H t x y v_y -
      spinLaplacianFun P S
        (fun z ↦ spinKernelConvTrunc (ε n) (spinParametrix C N) H t z y v_y) x
  let ev_inv := ((ContinuousLinearMap.apply ℂ (SpinSpace P x) v_y).restrictScalars ℝ).comp
    (spinFrameKernelCoordInv Qx Py hx hy)
  have hback_K : ∀ A : ∀ x' y' : M, SpinKernelFiber P x' y',
      ev_inv (spinKernelInFrame Qx Py A u₀ (Py.norm.chartFromV (Py.norm.chartToV y))) =
        A x y v_y := apply_spinFrameKernelCoordInv_spinKernelInFrame Qx Py hx hy v_y
  obtain ⟨B_sub, hBsub_nn, hBsub_diff, hBsub_trunc⟩ :=
    exists_bound_iteratedFDeriv_spinKernelConv_sub_trunc_spinParametrix
      C N m hT hH Qx Py isCompact_singleton (Set.singleton_subset_iff.mpr hu₀)
  obtain ⟨B_comp, hBcomp_nn, hBcomp_le⟩ :=
    exists_bound_hsNorm_spinSpatialKernelComp_spinParametrix C N hT hH
  obtain ⟨BR, hBR_nn, hBR⟩ := hR.exists_bound_hsNorm C
  obtain ⟨BH, hBH_nn, hBH⟩ := hH.exists_bound_hsNorm C
  obtain ⟨c_op, hc_nn, hc_le⟩ := exists_opNorm_le_mul_spinKernelHSNorm C x y
  obtain ⟨C_lap, hClap_nn, hClap⟩ :=
    exists_bound_spinLaplacianFun_of_iteratedFDeriv Qx Py hx hy v_y
  let volM := (riemannianVolume 𝓘(ℝ, E) M).real Set.univ
  let V := EuclideanSpace ℝ (Fin (4 * (k + 1)))
  have hrhs_n_cont : ∀ n : ℕ, ContinuousOn (rhs_n n) (Set.Icc a t₁) := fun n ↦
    continuousOn_spinKernelConvTrunc_rhs C hm hN hN4 hT hH hx hy v_y
      (hε_pos n) (hε_lt_a n) ht₁_lt
  have hrhs_cont : ContinuousOn rhs (Set.Icc a t₁) :=
    continuousOn_spinKernelConv_rhs C hm hN hN4 hT hH hx hy v_y ha_pos ht₁_lt
  have hg_tend : ∀ t ∈ Set.Icc a t₁, Tendsto (fun n ↦ g_n n t) atTop (𝓝 (g t)) := fun t ht ↦ by
    have htT : t ∈ Set.Ioc (0 : ℝ) T := ⟨by linarith [ht.1], ht.2.trans ht₁_lt.le⟩
    rw [Metric.tendsto_nhds]
    intro η hη
    have h0_tend : Tendsto (fun n ↦ ‖ev_inv‖ * (B_sub * t ^ 2 * ε n)) atTop (𝓝 (0 : ℝ)) := by
      simpa using (hε_tend0.const_mul (B_sub * t ^ 2)).const_mul ‖ev_inv‖
    filter_upwards [Metric.tendsto_nhds.mp h0_tend η hη] with n hn
    have hnorm0 : ‖spinKernelInFrame Qx Py (spinKernelConv (spinParametrix C N) H t) u₀ y -
        spinKernelInFrame Qx Py (spinKernelConvTrunc (ε n) (spinParametrix C N) H t) u₀ y‖ ≤
        B_sub * t ^ 2 * ε n := by
      have h := hBsub_diff t htT (ε n) (hε_pos n) (lt_of_lt_of_le (hε_lt_a n) ht.1)
        y hy u₀ rfl 0 (Nat.zero_le m)
      have h0 : ‖iteratedFDeriv ℝ 0 (fun u' ↦ spinKernelInFrame Qx Py
            (spinKernelConv (spinParametrix C N) H t) u' y) u₀ -
          iteratedFDeriv ℝ 0 (fun u' ↦ spinKernelInFrame Qx Py
            (spinKernelConvTrunc (ε n) (spinParametrix C N) H t) u' y) u₀‖ =
          ‖spinKernelInFrame Qx Py (spinKernelConv (spinParametrix C N) H t) u₀ y -
            spinKernelInFrame Qx Py
              (spinKernelConvTrunc (ε n) (spinParametrix C N) H t) u₀ y‖ := by
        let e0 := continuousMultilinearCurryFin0 ℝ V (SpinEndCoord Fpos Fneg)
        rw [← e0.norm_map, map_sub]
        rfl
      rwa [h0] at h
    have hdist : ‖g_n n t - g t‖ ≤ ‖ev_inv‖ * (B_sub * t ^ 2 * ε n) := by
      have hEq1 : g_n n t = ev_inv (spinKernelInFrame Qx Py
          (spinKernelConvTrunc (ε n) (spinParametrix C N) H t) u₀ y) := by
        simpa only [Py.norm.chartFromV_chartToV hy] using (hback_K _).symm
      have hEq2 : g t = ev_inv (spinKernelInFrame Qx Py
          (spinKernelConv (spinParametrix C N) H t) u₀ y) := by
        simpa only [Py.norm.chartFromV_chartToV hy] using (hback_K _).symm
      rw [norm_sub_rev, hEq2, hEq1, ← map_sub]
      calc ‖ev_inv (spinKernelInFrame Qx Py (spinKernelConv (spinParametrix C N) H t) u₀ y -
              spinKernelInFrame Qx Py
                (spinKernelConvTrunc (ε n) (spinParametrix C N) H t) u₀ y)‖
          ≤ ‖ev_inv‖ * ‖_‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖ev_inv‖ * (B_sub * t ^ 2 * ε n) :=
            mul_le_mul_of_nonneg_left hnorm0 (ContinuousLinearMap.opNorm_nonneg _)
    rw [dist_eq_norm]
    have hnn : 0 ≤ ‖ev_inv‖ * (B_sub * t ^ 2 * ε n) :=
      mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (by positivity [hε_pos n])
    have hlt : ‖ev_inv‖ * (B_sub * t ^ 2 * ε n) < η := by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hn
    exact hdist.trans_lt hlt
  have hrhs_tend : ∀ t ∈ Set.Icc a t₁, Tendsto (fun n ↦ rhs_n n t) atTop (𝓝 (rhs t)) :=
    fun t ht ↦ tendsto_spinKernelConvTrunc_rhs C hm hN hN4 hT hH hx hy v_y
      ⟨by linarith [ht.1], ht.2.trans ht₁_lt.le⟩ hε_pos
      (fun n ↦ lt_of_lt_of_le (hε_lt_a n) ht.1) hε_tend hKH hBsub_nn hBsub_diff
  let M_dom : ℝ := c_op * (B_comp * T ^ 2) * ‖v_y‖ +
    c_op * (volM * (BR * T ^ 2 * (BH * T ^ 2))) * T * ‖v_y‖ +
    C_lap * (3 * (B_sub * T ^ 3))
  have hrhs_bd : ∀ n : ℕ, ∀ t ∈ Set.Icc a t₁, ‖rhs_n n t‖ ≤ M_dom := fun n t ht ↦
    norm_spinKernelConvTrunc_rhs_le C hm hN hN4 hT hH hx hy v_y
      hBcomp_nn hBR_nn hBH_nn hc_nn hClap_nn hBsub_nn
      hBcomp_le hBR hBH hc_le (fun _ K hcd ↦ by simpa using hClap K hcd) hBsub_trunc
      ⟨by linarith [ht.1], ht.2.trans ht₁_lt.le⟩ (hε_pos n) (lt_of_lt_of_le (hε_lt_a n) ht.1)
  have hftc : ∀ b ∈ Set.Icc a t₁, ∫ t in a..b, rhs t = g b - g a := fun b hb ↦ by
    have hftc_n : ∀ n : ℕ, ∫ t in a..b, rhs_n n t = g_n n b - g_n n a := fun n ↦ by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) ?_
      · rw [Set.uIcc_of_le hb.1] at ht
        exact hasDerivAt_spinKernelConvTrunc_spinParametrix_add_spinLaplacianFun C hm hN hN4 hT hH
          (hε_pos n) ⟨lt_of_lt_of_le (hε_lt_a n) ht.1, ht.2.trans_lt (hb.2.trans_lt ht₁_lt)⟩ x y
          v_y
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

end SpinExactDuhamel

end IndexTheory

end
