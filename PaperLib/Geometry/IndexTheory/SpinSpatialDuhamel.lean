/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinRegularConv
public import PaperLib.Geometry.IndexTheory.SpinFrameJet
public import PaperLib.Geometry.IndexTheory.SpatialDuhamel
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Frame 2-Jets and Spatial Spin Parametrix Heat Equation

Provides frame-coordinate 2-jet convergence and norm bounds for `spinLaplacianFun` on spinor
kernels, together with the exact heat equation for spatial composition
`spinSpatialKernelComp (spinParametrix C N τ) (H s)`.

Main results:
- `TauCeti.tendsto_spinLaplacianFun_of_tendsto_spinKernelInFrame`: convergence of `spinLaplacianFun`
  from 2-jet convergence of `spinKernelInFrame`.
- `TauCeti.exists_bound_spinLaplacianFun_of_iteratedFDeriv`: 2-jet norm bound for
  `spinLaplacianFun` applied to a spinor kernel family.
- `TauCeti.hasDerivAt_spinSpatialKernelComp_spinParametrix_add_spinLaplacianFun`: exact heat
  equation `(∂_τ + D_x²) (spinParametrix C N τ ∘_M H s) =`
  `spinParametrixRemainder C N τ ∘_M H s`.
-/

@[expose] public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators Nat

open TauCeti
open PaperLib (aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable)

namespace IndexTheory

open PaperLib.Geometry.IndexTheory (spinFrameKernelCoord_comp_apply spinToFrame_eq_toLp
  frameToSpin_spinToFrame SpinSpace spinSpaceMetric spinLaplacianFun)

/-! ### 1. Frame-coordinate 2-jet helpers for `spinLaplacianFun` -/

section SpinFrameJetHelpers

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

/-- Relates `spinToFrame Qx` of `x' ↦ A x' y v_y` at `Qx.norm.chartFromV u` to
`spinKernelInFrame Qx Py A u y` applied to `spinToFrame Py hy v_y`. -/
theorem spinToFrame_kernel_apply_eq {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P}
    (Qx Py : SpinFramePatch hdim o P S)
    (A : ∀ x' y' : M, SpinKernelFiber P x' y')
    {u : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hu : u ∈ Qx.norm.frameCoord)
    {y : M} (hy : y ∈ Py.norm.frameSet) (v_y : SpinSpace P y) :
    spinToFrame Qx (Qx.norm.chartFromV_mem_frameSet hu)
        (A (Qx.norm.chartFromV u) y v_y) =
      spinKernelInFrame Qx Py A u y (spinToFrame Py hy v_y) := by
  rw [spinKernelInFrame_of_mem Qx Py A hu hy]
  exact spinFrameKernelCoord_comp_apply Qx Py (Qx.norm.chartFromV_mem_frameSet hu) hy
    (A (Qx.norm.chartFromV u) y) v_y

private lemma spinKernel_local_frame_sum {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Qx Py : SpinFramePatch hdim o P S)
    (A : ∀ x' y' : M, SpinKernelFiber P x' y')
    {x₀ y : M} (hx₀ : x₀ ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet)
    (v_y : SpinSpace P y) :
    ∀ᶠ z in 𝓝 x₀,
      A z y v_y = ∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
        ((ContinuousLinearMap.apply ℝ (SpinCoordSpace Fpos Fneg) (spinToFrame Py hy v_y)
          (spinKernelInFrame Qx Py A (Qx.norm.chartToV z) y)) a) • Qx.spinFrame a z := by
  filter_upwards [Qx.norm.isOpen_frameSet.mem_nhds hx₀] with z hz
  have h1 := spinToFrame_kernel_apply_eq Qx Py A (Qx.norm.chartToV_mem_frameCoord hz) hy v_y
  have hcongr : ∀ {z' : M} (hz' : z' ∈ Qx.norm.frameSet), z' = z →
      spinToFrame Qx hz' (A z' y v_y) = spinToFrame Qx hz (A z y v_y) := by
    rintro _ _ rfl; rfl
  rw [hcongr _ (Qx.norm.chartFromV_chartToV hz)] at h1
  have hsum := ((Qx.spinBasisAt hz).sum_repr' (A z y v_y)).symm
  conv_lhs => rw [hsum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Qx.spinBasisAt_apply hz a]
  congr 1
  have hproj := congrArg (fun f : SpinCoordSpace Fpos Fneg ↦ f a) h1
  change ((Qx.spinBasisAt hz).repr (A z y v_y)) a = _ at hproj
  rw [OrthonormalBasis.repr_apply_apply, Qx.spinBasisAt_apply hz a] at hproj
  simpa only [ContinuousLinearMap.apply_apply] using hproj

/-- Convergence of `spinLaplacianFun` for spinor kernels from convergence of `iteratedFDeriv ℝ j`
(`j = 0, 1, 2`) of `spinKernelInFrame`. -/
theorem tendsto_spinLaplacianFun_of_tendsto_spinKernelInFrame {ι : Type*} {l : Filter ι}
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Qx Py : SpinFramePatch hdim o P S)
    {x₀ y : M} (hx₀ : x₀ ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet)
    (v_y : SpinSpace P y)
    {K : ι → ∀ x' y' : M, SpinKernelFiber P x' y'}
    {K₀ : ∀ x' y' : M, SpinKernelFiber P x' y'}
    (hK_cd : ∀ᶠ i in l,
      ContDiffAt ℝ 2 (fun u ↦ spinKernelInFrame Qx Py (K i) u y) (Qx.norm.chartToV x₀))
    (hK₀_cd :
      ContDiffAt ℝ 2 (fun u ↦ spinKernelInFrame Qx Py K₀ u y) (Qx.norm.chartToV x₀))
    (hjet : ∀ j ≤ 2,
      Tendsto (fun i ↦ iteratedFDeriv ℝ j (fun u ↦ spinKernelInFrame Qx Py (K i) u y)
          (Qx.norm.chartToV x₀)) l
        (𝓝 (iteratedFDeriv ℝ j (fun u ↦ spinKernelInFrame Qx Py K₀ u y)
          (Qx.norm.chartToV x₀)))) :
    Tendsto (fun i ↦ spinLaplacianFun P S (fun z ↦ K i z y v_y) x₀) l
      (𝓝 (spinLaplacianFun P S (fun z ↦ K₀ z y v_y) x₀)) := by
  let u₀ := Qx.norm.chartToV x₀
  have hu₀ : u₀ ∈ Qx.norm.frameCoord := Qx.norm.chartToV_mem_frameCoord hx₀
  let w_y : SpinCoordSpace Fpos Fneg := spinToFrame Py hy v_y
  let ev : SpinEndCoord Fpos Fneg →L[ℝ] SpinCoordSpace Fpos Fneg :=
    ContinuousLinearMap.apply ℝ (SpinCoordSpace Fpos Fneg) w_y
  let V := EuclideanSpace ℝ (Fin (4 * (k + 1)))
  let W := SpinCoordSpace Fpos Fneg
  let g : ι → V → W := fun i u ↦ ev (spinKernelInFrame Qx Py (K i) u y)
  let g₀ : V → W := fun u ↦ ev (spinKernelInFrame Qx Py K₀ u y)
  have hg_cd : ∀ᶠ i in l, ContDiffAt ℝ 2 (g i) u₀ :=
    hK_cd.mono fun i hi ↦ ev.contDiff.contDiffAt.comp u₀ hi
  have hg₀_cd : ContDiffAt ℝ 2 g₀ u₀ := ev.contDiff.contDiffAt.comp u₀ hK₀_cd
  have hσ : ∀ᶠ i in l, ∀ᶠ z in 𝓝 (Qx.norm.chartFromV u₀),
      K i z y v_y = ∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
        (g i (Qx.norm.chartToV z) a) • Qx.spinFrame a z :=
    Eventually.of_forall fun i ↦ by
      rw [Qx.norm.chartFromV_chartToV hx₀]
      exact spinKernel_local_frame_sum Qx Py (K i) hx₀ hy v_y
  have hσ₀ : ∀ᶠ z in 𝓝 (Qx.norm.chartFromV u₀),
      K₀ z y v_y = ∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
        (g₀ (Qx.norm.chartToV z) a) • Qx.spinFrame a z := by
    rw [Qx.norm.chartFromV_chartToV hx₀]
    exact spinKernel_local_frame_sum Qx Py K₀ hx₀ hy v_y
  have h0 : Tendsto (fun i ↦ g i u₀) l (𝓝 (g₀ u₀)) := by
    let e0 := (continuousMultilinearCurryFin0 ℝ V
      (SpinEndCoord Fpos Fneg)).toContinuousLinearEquiv.toContinuousLinearMap
    have hval : ∀ A : ∀ x' y' : M, SpinKernelFiber P x' y',
        (ev.comp e0) (iteratedFDeriv ℝ 0 (fun u ↦ spinKernelInFrame Qx Py A u y) u₀) =
          ev (spinKernelInFrame Qx Py A u₀ y) := fun A ↦ by
      simp [e0, ContinuousLinearMap.comp_apply]
    have ht := ((ev.comp e0).continuous.tendsto _).comp (hjet 0 (by omega))
    dsimp only [Function.comp_def] at ht
    change Tendsto (fun i ↦ (ev.comp e0) (iteratedFDeriv ℝ 0
        (fun u ↦ spinKernelInFrame Qx Py (K i) u y) u₀)) l
      (𝓝 ((ev.comp e0) (iteratedFDeriv ℝ 0 (fun u ↦ spinKernelInFrame Qx Py K₀ u y) u₀))) at ht
    rw [hval K₀] at ht
    exact ht.congr fun i ↦ hval (K i)
  have h1 : Tendsto (fun i ↦ fderiv ℝ (g i) u₀) l (𝓝 (fderiv ℝ g₀ u₀)) := by
    let L1 := (curry1CLM V W).comp (postCompMultilinearCLM ev 1)
    have hval : ∀ (A : ∀ x' y' : M, SpinKernelFiber P x' y'),
        ContDiffAt ℝ 2 (fun u ↦ spinKernelInFrame Qx Py A u y) u₀ →
        L1 (iteratedFDeriv ℝ 1 (fun u ↦ spinKernelInFrame Qx Py A u y) u₀) =
          fderiv ℝ (fun u ↦ ev (spinKernelInFrame Qx Py A u y)) u₀ := fun A hAcd ↦ by
      dsimp only [L1, ContinuousLinearMap.comp_apply]
      rw [← curry1CLM_iteratedFDeriv]
      change (curry1CLM V W) ((postCompMultilinearCLM ev 1)
          (iteratedFDeriv ℝ 1 (fun u ↦ spinKernelInFrame Qx Py A u y) u₀)) =
        (curry1CLM V W) (iteratedFDeriv ℝ 1 (ev ∘ fun u ↦ spinKernelInFrame Qx Py A u y) u₀)
      rw [ev.iteratedFDeriv_comp_left (hAcd.of_le (by norm_num)) (le_refl 1)]
      exact congrArg (curry1CLM V W)
        (ContinuousMultilinearMap.ext fun m ↦ postCompMultilinearCLM_apply ev 1 _ m)
    have ht := (L1.continuous.tendsto _).comp (hjet 1 (by omega))
    rw [hval K₀ hK₀_cd] at ht
    exact ht.congr' (hK_cd.mono fun i hi ↦ hval (K i) hi)
  have h2 : Tendsto (fun i ↦ fderiv ℝ (fderiv ℝ (g i)) u₀) l
      (𝓝 (fderiv ℝ (fderiv ℝ g₀) u₀)) := by
    let L2 := (curry2CLM V W).comp (postCompMultilinearCLM ev 2)
    have hval : ∀ (A : ∀ x' y' : M, SpinKernelFiber P x' y'),
        ContDiffAt ℝ 2 (fun u ↦ spinKernelInFrame Qx Py A u y) u₀ →
        L2 (iteratedFDeriv ℝ 2 (fun u ↦ spinKernelInFrame Qx Py A u y) u₀) =
          fderiv ℝ (fderiv ℝ (fun u ↦ ev (spinKernelInFrame Qx Py A u y))) u₀ :=
      fun A hAcd ↦ by
      dsimp only [L2, ContinuousLinearMap.comp_apply]
      rw [← curry2CLM_iteratedFDeriv]
      change (curry2CLM V W) ((postCompMultilinearCLM ev 2)
          (iteratedFDeriv ℝ 2 (fun u ↦ spinKernelInFrame Qx Py A u y) u₀)) =
        (curry2CLM V W) (iteratedFDeriv ℝ 2 (ev ∘ fun u ↦ spinKernelInFrame Qx Py A u y) u₀)
      rw [ev.iteratedFDeriv_comp_left hAcd (le_refl 2)]
      exact congrArg (curry2CLM V W)
        (ContinuousMultilinearMap.ext fun m ↦ postCompMultilinearCLM_apply ev 2 _ m)
    have ht := (L2.continuous.tendsto _).comp (hjet 2 le_rfl)
    rw [hval K₀ hK₀_cd] at ht
    exact ht.congr' (hK_cd.mono fun i hi ↦ hval (K i) hi)
  have htend := tendsto_spinLaplacianFun_of_tendsto_jet Qx hu₀ hg_cd hg₀_cd hσ hσ₀ h0 h1 h2
  rw [Qx.norm.chartFromV_chartToV hx₀] at htend
  exact htend

/-- Constant-multiple bound on `‖spinLaplacianFun P S (fun z ↦ A z y v_y) x₀‖` in terms of
`‖iteratedFDeriv ℝ j (fun u ↦ spinKernelInFrame Qx Py A u y) (Qx.norm.chartToV x₀)‖`
for `j = 0, 1, 2`. -/
theorem exists_bound_spinLaplacianFun_of_iteratedFDeriv {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P}
    (Qx Py : SpinFramePatch hdim o P S)
    {x₀ y : M} (hx₀ : x₀ ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet)
    (v_y : SpinSpace P y) :
    ∃ C_lap : ℝ, 0 ≤ C_lap ∧
      ∀ (A : ∀ x' y' : M, SpinKernelFiber P x' y'),
        ContDiffAt ℝ 2 (fun u ↦ spinKernelInFrame Qx Py A u y) (Qx.norm.chartToV x₀) →
        ‖spinLaplacianFun P S (fun z ↦ A z y v_y) x₀‖ ≤
          C_lap * (‖iteratedFDeriv ℝ 0 (fun u ↦ spinKernelInFrame Qx Py A u y)
              (Qx.norm.chartToV x₀)‖ +
            ‖iteratedFDeriv ℝ 1 (fun u ↦ spinKernelInFrame Qx Py A u y)
              (Qx.norm.chartToV x₀)‖ +
            ‖iteratedFDeriv ℝ 2 (fun u ↦ spinKernelInFrame Qx Py A u y)
              (Qx.norm.chartToV x₀)‖) := by
  let u₀ := Qx.norm.chartToV x₀
  have hu₀ : u₀ ∈ Qx.norm.frameCoord := Qx.norm.chartToV_mem_frameCoord hx₀
  let w_y : SpinCoordSpace Fpos Fneg := spinToFrame Py hy v_y
  let ev : SpinEndCoord Fpos Fneg →L[ℝ] SpinCoordSpace Fpos Fneg :=
    ContinuousLinearMap.apply ℝ (SpinCoordSpace Fpos Fneg) w_y
  let back : SpinCoordSpace Fpos Fneg →L[ℝ] SpinSpace P x₀ :=
    frameToSpin Qx hx₀
  let V := EuclideanSpace ℝ (Fin (4 * (k + 1)))
  let W := SpinCoordSpace Fpos Fneg
  let c0 := ‖spinLapJet0 Qx u₀‖ * ‖ev‖
  let c1 := ‖spinLapJet1 Qx u₀‖ * (‖curry1CLM V W‖ * ‖ev‖)
  let c2 := ‖spinLapJet2 Qx u₀‖ * (‖curry2CLM V W‖ * ‖ev‖)
  let cmax := max c0 (max c1 c2)
  refine ⟨‖back‖ * cmax, mul_nonneg (ContinuousLinearMap.opNorm_nonneg _)
    (le_max_of_le_left (by positivity)), fun A hAcd ↦ ?_⟩
  let g : V → W := ev ∘ (fun u ↦ spinKernelInFrame Qx Py A u y)
  have hg_cd : ContDiffAt ℝ 2 g u₀ := ev.contDiff.contDiffAt.comp u₀ hAcd
  have hσ : ∀ᶠ z in 𝓝 (Qx.norm.chartFromV u₀),
      A z y v_y = ∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
        (g (Qx.norm.chartToV z) a) • Qx.spinFrame a z := by
    rw [Qx.norm.chartFromV_chartToV hx₀]
    exact spinKernel_local_frame_sum Qx Py A hx₀ hy v_y
  have hlap_frame := spinLaplacianFun_eq_clm_jet Qx hu₀ hg_cd hσ
  have hcongr : ∀ {x' : M} (hx' : x' ∈ Qx.norm.frameSet), x' = x₀ →
      spinLaplacianFun P S (fun z ↦ A z y v_y) x₀ =
        back (spinToFrame Qx hx' (spinLaplacianFun P S (fun z ↦ A z y v_y) x')) := by
    rintro _ _ rfl
    exact (frameToSpin_spinToFrame Qx hx₀ _).symm
  have hback_eq : spinLaplacianFun P S (fun z ↦ A z y v_y) x₀ =
      back (spinToFrame Qx (Qx.norm.chartFromV_mem_frameSet hu₀)
        (spinLaplacianFun P S (fun z ↦ A z y v_y) (Qx.norm.chartFromV u₀))) :=
    hcongr _ (Qx.norm.chartFromV_chartToV hx₀)
  have h0 : ‖spinLapJet0 Qx u₀ (g u₀)‖ ≤
      c0 * ‖iteratedFDeriv ℝ 0 (fun u ↦ spinKernelInFrame Qx Py A u y) u₀‖ := by
    rw [norm_iteratedFDeriv_zero]
    calc ‖spinLapJet0 Qx u₀ (ev (spinKernelInFrame Qx Py A u₀ y))‖
        ≤ ‖spinLapJet0 Qx u₀‖ * ‖ev (spinKernelInFrame Qx Py A u₀ y)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖spinLapJet0 Qx u₀‖ * (‖ev‖ * ‖spinKernelInFrame Qx Py A u₀ y‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
            (ContinuousLinearMap.opNorm_nonneg _)
      _ = c0 * ‖spinKernelInFrame Qx Py A u₀ y‖ := by ring
  have h1 : ‖spinLapJet1 Qx u₀ (fderiv ℝ g u₀)‖ ≤
      c1 * ‖iteratedFDeriv ℝ 1 (fun u ↦ spinKernelInFrame Qx Py A u y) u₀‖ := by
    rw [← curry1CLM_iteratedFDeriv g u₀, ev.iteratedFDeriv_comp_left hAcd (by norm_num)]
    calc ‖spinLapJet1 Qx u₀ (curry1CLM V W (ev.compContinuousMultilinearMap _))‖
        ≤ ‖spinLapJet1 Qx u₀‖ * ‖curry1CLM V W (ev.compContinuousMultilinearMap _)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖spinLapJet1 Qx u₀‖ *
            (‖curry1CLM V W‖ * ‖ev.compContinuousMultilinearMap _‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
            (ContinuousLinearMap.opNorm_nonneg _)
      _ ≤ ‖spinLapJet1 Qx u₀‖ *
            (‖curry1CLM V W‖ * (‖ev‖ * ‖iteratedFDeriv ℝ 1 _ u₀‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (ev.norm_compContinuousMultilinearMap_le _)
              (ContinuousLinearMap.opNorm_nonneg _))
            (ContinuousLinearMap.opNorm_nonneg _)
      _ = c1 * ‖iteratedFDeriv ℝ 1 _ u₀‖ := by ring
  have h2 : ‖spinLapJet2 Qx u₀ (fderiv ℝ (fderiv ℝ g) u₀)‖ ≤
      c2 * ‖iteratedFDeriv ℝ 2 (fun u ↦ spinKernelInFrame Qx Py A u y) u₀‖ := by
    rw [← curry2CLM_iteratedFDeriv g u₀, ev.iteratedFDeriv_comp_left hAcd (by norm_num)]
    calc ‖spinLapJet2 Qx u₀ (curry2CLM V W (ev.compContinuousMultilinearMap _))‖
        ≤ ‖spinLapJet2 Qx u₀‖ * ‖curry2CLM V W (ev.compContinuousMultilinearMap _)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖spinLapJet2 Qx u₀‖ *
            (‖curry2CLM V W‖ * ‖ev.compContinuousMultilinearMap _‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
            (ContinuousLinearMap.opNorm_nonneg _)
      _ ≤ ‖spinLapJet2 Qx u₀‖ *
            (‖curry2CLM V W‖ * (‖ev‖ * ‖iteratedFDeriv ℝ 2 _ u₀‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (ev.norm_compContinuousMultilinearMap_le _)
              (ContinuousLinearMap.opNorm_nonneg _))
            (ContinuousLinearMap.opNorm_nonneg _)
      _ = c2 * ‖iteratedFDeriv ℝ 2 _ u₀‖ := by ring
  have hc0 : c0 ≤ cmax := le_max_left _ _
  have hc1 : c1 ≤ cmax := (le_max_left _ _).trans (le_max_right _ _)
  have hc2 : c2 ≤ cmax := (le_max_right _ _).trans (le_max_right _ _)
  have hsum_le : ‖spinLapJet0 Qx u₀ (g u₀) + spinLapJet1 Qx u₀ (fderiv ℝ g u₀) +
        spinLapJet2 Qx u₀ (fderiv ℝ (fderiv ℝ g) u₀)‖ ≤
      cmax * (‖iteratedFDeriv ℝ 0 (fun u ↦ spinKernelInFrame Qx Py A u y) u₀‖ +
        ‖iteratedFDeriv ℝ 1 (fun u ↦ spinKernelInFrame Qx Py A u y) u₀‖ +
        ‖iteratedFDeriv ℝ 2 (fun u ↦ spinKernelInFrame Qx Py A u y) u₀‖) := by
    calc ‖spinLapJet0 Qx u₀ (g u₀) + spinLapJet1 Qx u₀ (fderiv ℝ g u₀) +
            spinLapJet2 Qx u₀ (fderiv ℝ (fderiv ℝ g) u₀)‖
        ≤ ‖spinLapJet0 Qx u₀ (g u₀)‖ + ‖spinLapJet1 Qx u₀ (fderiv ℝ g u₀)‖ +
            ‖spinLapJet2 Qx u₀ (fderiv ℝ (fderiv ℝ g) u₀)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ c0 * ‖iteratedFDeriv ℝ 0 _ u₀‖ + c1 * ‖iteratedFDeriv ℝ 1 _ u₀‖ +
            c2 * ‖iteratedFDeriv ℝ 2 _ u₀‖ :=
          add_le_add (add_le_add h0 h1) h2
      _ ≤ cmax * ‖iteratedFDeriv ℝ 0 _ u₀‖ + cmax * ‖iteratedFDeriv ℝ 1 _ u₀‖ +
            cmax * ‖iteratedFDeriv ℝ 2 _ u₀‖ :=
          add_le_add
            (add_le_add (mul_le_mul_of_nonneg_right hc0 (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)))
            (mul_le_mul_of_nonneg_right hc2 (norm_nonneg _))
      _ = cmax * (‖iteratedFDeriv ℝ 0 _ u₀‖ + ‖iteratedFDeriv ℝ 1 _ u₀‖ +
            ‖iteratedFDeriv ℝ 2 _ u₀‖) := by ring
  rw [hback_eq, hlap_frame]
  calc ‖back _‖ ≤ ‖back‖ * ‖_‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖back‖ * (cmax * _) :=
        mul_le_mul_of_nonneg_left hsum_le (ContinuousLinearMap.opNorm_nonneg _)
    _ = ‖back‖ * cmax * _ := by ring

end SpinFrameJetHelpers

/-! ### 2. Exact heat equation for `spinSpatialKernelComp (spinParametrix C N τ) (H s)` -/

section SpatialSpinHeatEq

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

/-- Smoothness (`IsSmoothSpinor P ∞`) in `x` of
`spinSpatialKernelComp (spinParametrix C N τ) (H s) · y v_y` for `τ > 0` and `s ∈ (0, T]`. -/
theorem isSmoothSpinor_spinSpatialKernelComp_spinParametrix {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) {T : ℝ} {m : ℕ}
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    {τ s : ℝ} (hτ : 0 < τ) (hs : s ∈ Set.Ioc (0 : ℝ) T) (y : M) (v_y : SpinSpace P y) :
    IsSmoothSpinor P ∞
      (fun x ↦ spinSpatialKernelComp (spinParametrix C N τ) (H s) x y v_y) := by
  obtain ⟨iy, hiy⟩ := C.normCover.exists_mem_support y
  let Py := C.patch iy
  have hy : y ∈ Py.norm.frameSet :=
    Py.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet iy hiy)
  refine isSmoothSpinor_of_forall_frame (hdim := hdim) (o := o) (S := S) (by simp) fun x₀ ↦ ?_
  obtain ⟨ix, hix⟩ := C.normCover.exists_mem_support x₀
  let Qx := C.patch ix
  have hx₀ : x₀ ∈ Qx.norm.frameSet :=
    Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet ix hix)
  refine ⟨Qx, hx₀, ?_⟩
  let w_y : SpinCoordSpace Fpos Fneg := spinToFrame Py hy v_y
  have hcd_u : ContDiffOn ℝ ∞
      (fun u ↦ spinKernelInFrame Qx Py (spinSpatialKernelComp (spinParametrix C N τ) (H s)) u y)
      Qx.norm.frameCoord :=
    (contDiffOn_spinKernelInFrame_spinSpatialKernelComp_spinParametrix C N hH Qx Py hs hy).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun _ hu ↦ ⟨hτ, hu⟩
  have hcd_coord : ContDiffOn ℝ ∞
      (fun u ↦ spinKernelInFrame Qx Py
        (spinSpatialKernelComp (spinParametrix C N τ) (H s)) u y w_y)
      Qx.norm.frameCoord :=
    (ContinuousLinearMap.apply ℝ (SpinCoordSpace Fpos Fneg) w_y).contDiff.comp_contDiffOn hcd_u
  have hcd_M : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, SpinCoordSpace Fpos Fneg) ∞
      (fun x ↦ spinKernelInFrame Qx Py (spinSpatialKernelComp (spinParametrix C N τ) (H s))
        (Qx.norm.chartToV x) y w_y) Qx.norm.frameSet :=
    hcd_coord.contMDiffOn.comp Qx.norm.contMDiffOn_chartToV
      fun _ hx ↦ Qx.norm.chartToV_mem_frameCoord hx
  refine (hcd_M.contMDiffAt (Qx.norm.isOpen_frameSet.mem_nhds hx₀)).congr_of_eventuallyEq ?_
  filter_upwards [Qx.norm.isOpen_frameSet.mem_nhds hx₀] with x hx
  rw [← spinToFrame_eq_toLp Qx hx,
    spinKernelInFrame_of_mem Qx Py _ (Qx.norm.chartToV_mem_frameCoord hx) hy]
  have hcongr : ∀ {x' : M} (hx' : x' ∈ Qx.norm.frameSet), x' = x →
      spinToFrame Qx hx (spinSpatialKernelComp (spinParametrix C N τ) (H s) x y v_y) =
      spinFrameKernelCoord Qx Py hx' hy
        (spinSpatialKernelComp (spinParametrix C N τ) (H s) x' y) w_y := by
    rintro x' hx' rfl
    exact spinFrameKernelCoord_comp_apply Qx Py hx' hy _ v_y
  exact hcongr _ (Qx.norm.chartFromV_chartToV hx)

private theorem hasDerivAt_spinSpatialKernelComp_spinParametrix_aux {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) {T : ℝ} {m : ℕ}
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    {τ s : ℝ} (hτ : 0 < τ) (hs : s ∈ Set.Ioc (0 : ℝ) T) (x y : M)
    (v_y : SpinSpace P y) :
    Integrable (fun z ↦ deriv (fun r ↦ spinParametrix C N r x z (H s z y v_y)) τ)
        (riemannianVolume 𝓘(ℝ, E) M) ∧
      HasDerivAt
        (fun τ' ↦ spinSpatialKernelComp (spinParametrix C N τ') (H s) x y v_y)
        (∫ z, deriv (fun r ↦ spinParametrix C N r x z (H s z y v_y)) τ
          ∂riemannianVolume 𝓘(ℝ, E) M) τ := by
  classical
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  let _ : FiniteDimensional ℝ (SpinSpace P x) :=
    VectorBundle.finiteDimensional ℝ (Fpos × Fneg) (SpinSpace P) x
  let _ : CompleteSpace (SpinSpace P x) := FiniteDimensional.completeSpace ℝ (SpinSpace P x)
  obtain ⟨ix, hix⟩ := C.normCover.exists_mem_support x
  let Qx := C.patch ix
  have hx : x ∈ Qx.norm.frameSet :=
    Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet ix hix)
  let u₀ := Qx.norm.chartToV x
  have hu₀ : u₀ ∈ Qx.norm.frameCoord := Qx.norm.chartToV_mem_frameCoord hx
  obtain ⟨BH, hBH_nn, hBH_le⟩ := hH.exists_bound_hsNorm C
  let F : ℝ → M → SpinSpace P x := fun τ' z ↦ spinParametrix C N τ' x z (H s z y v_y)
  let F' : ℝ → M → SpinSpace P x := fun τ' z ↦ deriv (fun r ↦ F r z) τ'
  have hpt_deriv : ∀ τ' > 0, ∀ z : M, HasDerivAt (fun r ↦ F r z) (F' τ' z) τ' :=
    fun τ' hτ' z ↦ by
    obtain ⟨dt, hdt, _⟩ :=
      hasDerivAt_spinParametrix_add_spinLaplacianFun C N hτ' x z (H s z y v_y)
    have hEq : F' τ' z = dt := hdt.deriv
    rwa [hEq]
  let back : SpinCoordSpace Fpos Fneg →L[ℝ] SpinSpace P x := frameToSpin Qx hx
  have hbd_r : ∀ r : Fin C.numPatches, ∃ M_r : ℝ, 0 ≤ M_r ∧
      ∀ τ' ∈ Set.Icc (τ / 2) (2 * τ), ∀ z ∈ tsupport (C.pou r),
        ‖F' τ' z‖ ≤ M_r := fun r ↦ by
    let Pr := C.patch r
    let Kv : Set (EuclideanSpace ℝ (Fin (4 * (k + 1)))) := Pr.norm.chartToV '' tsupport (C.pou r)
    have hKv_comp : IsCompact Kv :=
      (C.normCover.isCompact_tsupport r).image_of_continuousOn
        (Pr.norm.contMDiffOn_chartToV.continuousOn.mono
          ((C.normCover.tsupport_subset_baseSet r).trans Pr.norm.baseSet_subset_frameSet))
    have hKv_sub : Kv ⊆ Pr.norm.frameCoord := by
      rintro _ ⟨z, hz, rfl⟩
      exact Pr.norm.chartToV_mem_frameCoord
        (Pr.norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hz))
    have hcd_r : ContDiffOn ℝ ∞
        (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
          spinKernelInFrame Qx Pr (spinParametrix C N p.1) u₀ (Pr.norm.chartFromV p.2))
        (Set.Ioi (0 : ℝ) ×ˢ Pr.norm.frameCoord) :=
      (contDiffOn_spinKernelInFrame_spinParametrix_joint C N Qx Pr).comp
        (contDiffOn_fst.prodMk (contDiffOn_const.prodMk contDiffOn_snd))
        fun _ hp ↦ ⟨hp.1, hu₀, hp.2⟩
    obtain ⟨B_r, hBr_nn, hBr_le⟩ := exists_bound_iteratedFDeriv_on_compact (j := 1)
      (isOpen_Ioi.prod Pr.norm.isOpen_frameCoord)
      ((isCompact_Icc (a := τ / 2) (b := 2 * τ)).prod hKv_comp)
      (Set.prod_mono (fun _ h ↦ Set.mem_Ioi.mpr (by linarith [h.1])) hKv_sub) hcd_r (by simp)
    refine ⟨‖back‖ * B_r * (BH * s ^ 2 * spinNorm P y v_y),
      mul_nonneg (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hBr_nn)
        (mul_nonneg (by positivity) (spinNorm_nonneg P y _)),
      fun τ' hτ' z hz ↦ ?_⟩
    have hz_fr : z ∈ Pr.norm.frameSet :=
      Pr.norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hz)
    let w_z : SpinCoordSpace Fpos Fneg := spinToFrame Pr hz_fr (H s z y v_y)
    let ev_z : SpinEndCoord Fpos Fneg →L[ℝ] SpinSpace P x :=
      back.comp (ContinuousLinearMap.apply ℝ (SpinCoordSpace Fpos Fneg) w_z)
    let g_r : ℝ → SpinEndCoord Fpos Fneg :=
      fun r' ↦ spinKernelInFrame Qx Pr (spinParametrix C N r') u₀
        (Pr.norm.chartFromV (Pr.norm.chartToV z))
    have hF_eq : (fun r' ↦ F r' z) = ev_z ∘ g_r := funext fun r' ↦ by
      simp only [F, g_r, Function.comp_apply, ev_z, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, Pr.norm.chartFromV_chartToV hz_fr]
      rw [spinKernelInFrame_of_mem Qx Pr _ hu₀ hz_fr]
      have h1 : spinFrameKernelCoord Qx Pr (Qx.norm.chartFromV_mem_frameSet hu₀) hz_fr
          (spinParametrix C N r' (Qx.norm.chartFromV u₀) z) w_z =
          spinToFrame Qx hx (spinParametrix C N r' x z (H s z y v_y)) := by
        have hcongr : ∀ {x' : M} (hx' : x' ∈ Qx.norm.frameSet), x' = x →
            spinFrameKernelCoord Qx Pr hx' hz_fr (spinParametrix C N r' x' z) w_z =
            spinToFrame Qx hx (spinParametrix C N r' x z (H s z y v_y)) := by
          rintro _ _ rfl
          exact (spinFrameKernelCoord_comp_apply Qx Pr hx hz_fr _ _).symm
        exact hcongr _ (Qx.norm.chartFromV_chartToV hx)
      rw [h1]
      exact (frameToSpin_spinToFrame Qx hx _).symm
    have hτ'_pos : (0 : ℝ) < τ' := by linarith [hτ'.1]
    have hg_cd : ContDiffAt ℝ ∞ g_r τ' :=
      (hcd_r.comp (s := Set.Ioi (0 : ℝ)) (contDiffOn_id.prodMk contDiffOn_const)
        fun r' hr' ↦ ⟨hr', Pr.norm.chartToV_mem_frameCoord hz_fr⟩).contDiffAt
        (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hτ'_pos))
    have hhd := ev_z.hasFDerivAt.comp_hasDerivAt τ' (hg_cd.differentiableAt (by simp)).hasDerivAt
    have hderiv_eq : F' τ' z = ev_z (deriv g_r τ') := by
      dsimp only [F']
      rw [hF_eq]
      exact hhd.deriv
    have hw_norm : ‖w_z‖ ≤ BH * s ^ 2 * spinNorm P y v_y := by
      dsimp only [w_z, spinToFrame_def]
      change ‖(Pr.spinBasisAt hz_fr).repr (H s z y v_y)‖ ≤ _
      rw [LinearIsometryEquiv.norm_map, ← spinNorm_eq_norm P z]
      exact (spinNorm_apply_le P (H s z y) v_y).trans
        (mul_le_mul_of_nonneg_right (hBH_le s hs z y) (spinNorm_nonneg P y _))
    have hnorm_d : ‖deriv g_r τ'‖ ≤ B_r := by
      have h1 : ‖deriv g_r τ'‖ = ‖iteratedFDeriv ℝ 1 g_r τ'‖ := by
        rw [norm_iteratedFDeriv_one, norm_deriv_eq_norm_fderiv]
      rw [h1]
      exact (norm_iteratedFDeriv_curry_left_le (isOpen_Ioi.prod Pr.norm.isOpen_frameCoord)
        hcd_r ⟨Set.mem_Ioi.mpr hτ'_pos, Pr.norm.chartToV_mem_frameCoord hz_fr⟩ 1).trans
        (hBr_le (τ', Pr.norm.chartToV z) ⟨hτ', ⟨z, hz, rfl⟩⟩)
    rw [hderiv_eq]
    calc ‖back ((deriv g_r τ') w_z)‖
        ≤ ‖back‖ * ‖(deriv g_r τ') w_z‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖back‖ * (‖deriv g_r τ'‖ * ‖w_z‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
            (ContinuousLinearMap.opNorm_nonneg _)
      _ ≤ ‖back‖ * (B_r * (BH * s ^ 2 * spinNorm P y v_y)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hnorm_d hw_norm (norm_nonneg _) hBr_nn)
            (ContinuousLinearMap.opNorm_nonneg _)
      _ = ‖back‖ * B_r * (BH * s ^ 2 * spinNorm P y v_y) := by ring
  choose M_r hMr_nn hMr_le using hbd_r
  let M_all : ℝ := ∑ r : Fin C.numPatches, M_r r
  have hF'_bd : ∀ z : M, ∀ τ' ∈ Set.Ioo (τ / 2) (2 * τ), ‖F' τ' z‖ ≤ M_all :=
    fun z τ' hτ' ↦ by
    obtain ⟨r, hr⟩ := C.normCover.exists_mem_support z
    exact (hMr_le r τ' ⟨hτ'.1.le, hτ'.2.le⟩ z (subset_tsupport _ hr)).trans
      (Finset.single_le_sum (fun i _ ↦ hMr_nn i) (Finset.mem_univ r))
  have hF_int : ∀ τ' > 0, Integrable (F τ') (riemannianVolume 𝓘(ℝ, E) M) :=
    fun τ' hτ' ↦ by
    let ev_y : SpinKernelFiber P x y →L[ℝ] SpinSpace P x :=
      (ContinuousLinearMap.apply ℂ (SpinSpace P x) v_y).restrictScalars ℝ
    exact ev_y.integrable_comp (integrable_spinParametrix_comp_regular C N hH hτ' hs x y)
  have hF'_meas : AEStronglyMeasurable (F' τ) (riemannianVolume 𝓘(ℝ, E) M) := by
    let hn : ℕ → ℝ := fun n ↦ (τ / 2) / ((n : ℝ) + 1)
    have hn_pos : ∀ n : ℕ, 0 < hn n := fun n ↦ by dsimp only [hn]; positivity
    have hn_tend : Tendsto hn atTop (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall hn_pos⟩
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [hn, div_eq_mul_inv] using h0.const_mul (τ / 2)
    have hstep : ∀ n : ℕ,
        AEStronglyMeasurable (fun z ↦ (hn n)⁻¹ • (F (τ + hn n) z - F τ z))
        (riemannianVolume 𝓘(ℝ, E) M) := fun n ↦
      (((hF_int (τ + hn n) (by linarith [hn_pos n])).aestronglyMeasurable).sub
        (hF_int τ hτ).aestronglyMeasurable).const_smul (hn n)⁻¹
    refine aestronglyMeasurable_of_tendsto_ae atTop hstep (ae_of_all _ fun z ↦ ?_)
    simpa [Function.comp_def, slope_def_module, smul_eq_mul] using
      (hpt_deriv τ hτ z).tendsto_slope_zero_right.comp hn_tend
  have hdiff_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.Ioo (τ / 2) (2 * τ)) (Ioo_mem_nhds (by linarith) (by linarith))
    (by
      filter_upwards
        [Ioo_mem_nhds (by linarith : τ / 2 < τ) (by linarith : τ < 2 * τ)] with τ' hτ'
      exact (hF_int τ' (by linarith [hτ'.1])).aestronglyMeasurable)
    (hF_int τ hτ) hF'_meas
    (ae_of_all _ hF'_bd) (integrable_const M_all)
    (ae_of_all _ fun z τ' hτ' ↦ hpt_deriv τ' (by linarith [hτ'.1]) z)
  refine ⟨hdiff_int.1, hdiff_int.2.congr_of_eventuallyEq ?_⟩
  filter_upwards [isOpen_Ioi.mem_nhds hτ] with τ' hτ'
  exact spinSpatialKernelComp_apply (integrable_spinParametrix_comp_regular C N hH hτ' hs x y) v_y

private theorem spinLaplacianFun_spinSpatialKernelComp_spinParametrix_eq
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) {T : ℝ} {m : ℕ}
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    {τ s : ℝ} (hτ : 0 < τ) (hs : s ∈ Set.Ioc (0 : ℝ) T) (x y : M)
    (v_y : SpinSpace P y)
    (hint_lap : Integrable (fun z ↦ spinLaplacianFun P S
      (fun x' ↦ spinParametrix C N τ x' z (H s z y v_y)) x)
      (riemannianVolume 𝓘(ℝ, E) M)) :
    spinLaplacianFun P S
        (fun x' ↦ spinSpatialKernelComp (spinParametrix C N τ) (H s) x' y v_y) x =
      ∫ z, spinLaplacianFun P S (fun x' ↦ spinParametrix C N τ x' z (H s z y v_y)) x
        ∂riemannianVolume 𝓘(ℝ, E) M := by
  classical
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  let _ : FiniteDimensional ℝ (SpinSpace P x) :=
    VectorBundle.finiteDimensional ℝ (Fpos × Fneg) (SpinSpace P) x
  let _ : CompleteSpace (SpinSpace P x) := FiniteDimensional.completeSpace ℝ (SpinSpace P x)
  obtain ⟨ix, hix⟩ := C.normCover.exists_mem_support x
  let Qx := C.patch ix
  have hx : x ∈ Qx.norm.frameSet :=
    Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet ix hix)
  let u₀ := Qx.norm.chartToV x
  have hu₀ : u₀ ∈ Qx.norm.frameCoord := Qx.norm.chartToV_mem_frameCoord hx
  obtain ⟨BH, hBH_nn, hBH_le⟩ := hH.exists_bound_hsNorm C
  have hfun_eq : (fun x' ↦ spinSpatialKernelComp (spinParametrix C N τ) (H s) x' y v_y) =
      fun x' ↦
        ∫ z, spinParametrix C N τ x' z (H s z y v_y) ∂riemannianVolume 𝓘(ℝ, E) M :=
    funext fun x' ↦
      spinSpatialKernelComp_apply (integrable_spinParametrix_comp_regular C N hH hτ hs x' y) v_y
  rw [hfun_eq]
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp Qx.norm.isOpen_frameCoord u₀ hu₀
  have hcb : Metric.closedBall u₀ (ρ / 2) ⊆ Qx.norm.frameCoord := fun u hu ↦
    hρ_sub (Metric.closedBall_subset_ball (by linarith) hu)
  let V := EuclideanSpace ℝ (Fin (4 * (k + 1)))
  let W := SpinCoordSpace Fpos Fneg
  let G : V → M → W := fun u z ↦
    WithLp.toLp 2 (fun b : Fin (Module.finrank ℝ (Fpos × Fneg)) ↦
      ⟪Qx.spinFrame b (Qx.norm.chartFromV u),
        spinParametrix C N τ (Qx.norm.chartFromV u) z (H s z y v_y)⟫_ℝ)
  let g : M → V → W := fun z u ↦ G u z
  have hG_diff : ∀ z : M, ContDiffOn ℝ (2 : WithTop ℕ∞) (g z) (Metric.ball u₀ (ρ / 2)) :=
    fun z ↦ by
      have hsm := (isSmoothSpinor_spinParametrix C N hτ z (H s z y v_y)).of_le
        (by simp : (2 : WithTop ℕ∞) ≤ ∞)
      have hcoord : ContDiffOn ℝ (2 : WithTop ℕ∞)
          (fun u b ↦ ⟪Qx.spinFrame b (Qx.norm.chartFromV u),
            spinParametrix C N τ (Qx.norm.chartFromV u) z (H s z y v_y)⟫_ℝ)
          Qx.norm.frameCoord := by
        refine contDiffOn_pi.mpr fun b ↦ ?_
        have hmet_M : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2
            (fun w ↦ ⟪Qx.spinFrame b w,
              spinParametrix C N τ w z (H s z y v_y)⟫_ℝ) Qx.norm.frameSet :=
          fun w hw ↦ by
            have hc := ((((spinSpaceMetric P).contMDiff w).of_le
              (by simp : (2 : WithTop ℕ∞) ≤ ∞)).clm_bundle_apply
              (((Qx.isLocalFrame_spin.contMDiffOn b).contMDiffAt
                (Qx.norm.isOpen_frameSet.mem_nhds hw)).of_le (by simp))).clm_bundle_apply
              (hsm w)
            have hc2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2
                (fun m ↦ (((spinSpaceMetric P).inner m) (Qx.spinFrame b m))
                  (spinParametrix C N τ m z (H s z y v_y))) w := by
              simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
                Bundle.Trivial.trivialization_apply] using hc
            exact hc2.contMDiffWithinAt
        exact contMDiffOn_iff_contDiffOn.mp
          (hmet_M.comp (Qx.norm.contMDiffOn_chartFromV_frameCoord.of_le (by simp))
            fun _ hu ↦ Qx.norm.chartFromV_mem_frameSet hu)
      have hcd := (EuclideanSpace.equiv
        (Fin (Module.finrank ℝ (Fpos × Fneg))) ℝ).symm.contDiff.comp_contDiffOn hcoord
      exact hcd.mono (Metric.ball_subset_closedBall.trans hcb)
  have hG_meas0 : ∀ u ∈ Metric.ball u₀ (ρ / 2),
      AEStronglyMeasurable (G u) (riemannianVolume 𝓘(ℝ, E) M) := fun u hu ↦ by
    have hu_fr := hcb (Metric.ball_subset_closedBall hu)
    let hx_u := Qx.norm.chartFromV_mem_frameSet hu_fr
    have hEq : G u = fun z ↦ spinToFrame Qx hx_u
        (spinParametrix C N τ (Qx.norm.chartFromV u) z (H s z y v_y)) := funext fun z ↦ by
      dsimp only [G]
      exact (spinToFrame_eq_toLp Qx hx_u _).symm
    rw [hEq]
    let L_u : SpinKernelFiber P (Qx.norm.chartFromV u) y →L[ℝ] W :=
      (spinToFrame Qx hx_u).comp
        ((ContinuousLinearMap.apply ℂ
          (SpinSpace P (Qx.norm.chartFromV u)) v_y).restrictScalars ℝ)
    exact (L_u.integrable_comp (integrable_spinParametrix_comp_regular C N hH hτ hs
      (Qx.norm.chartFromV u) y)).aestronglyMeasurable
  have hG_meas : ∀ u ∈ Metric.ball u₀ (ρ / 2),
      ∀ j : ℕ, (j : WithTop ℕ∞) ≤ (2 : ℕ∞) →
      AEStronglyMeasurable (fun z ↦ iteratedFDeriv ℝ j (g z) u)
        (riemannianVolume 𝓘(ℝ, E) M) := fun u hu j hj ↦
    aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable Metric.isOpen_ball
      hG_meas0 (ae_of_all _ hG_diff) j (by exact_mod_cast hj) u hu
  have hS_nn : 0 ≤ BH * s ^ 2 * spinNorm P y v_y :=
    mul_nonneg (by positivity) (spinNorm_nonneg P y _)
  have hbd_u_r : ∀ r : Fin C.numPatches, ∃ B_r : ℝ, 0 ≤ B_r ∧
      ∀ z ∈ tsupport (C.pou r), ∀ u ∈ Metric.ball u₀ (ρ / 2), ∀ j ≤ 2,
        ‖iteratedFDeriv ℝ j (g z) u‖ ≤ B_r := fun r ↦ by
    let Pr := C.patch r
    let Kv : Set V := Pr.norm.chartToV '' tsupport (C.pou r)
    have hKv_comp : IsCompact Kv :=
      (C.normCover.isCompact_tsupport r).image_of_continuousOn
        (Pr.norm.contMDiffOn_chartToV.continuousOn.mono
          ((C.normCover.tsupport_subset_baseSet r).trans Pr.norm.baseSet_subset_frameSet))
    have hKv_sub : Kv ⊆ Pr.norm.frameCoord := by
      rintro _ ⟨z, hz, rfl⟩
      exact Pr.norm.chartToV_mem_frameCoord
        (Pr.norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hz))
    have hcd_p : ContDiffOn ℝ ∞
        (fun p : V × V ↦
          spinKernelInFrame Qx Pr (spinParametrix C N τ) p.1 (Pr.norm.chartFromV p.2))
        (Qx.norm.frameCoord ×ˢ Pr.norm.frameCoord) :=
      (contDiffOn_spinKernelInFrame_spinParametrix_joint C N Qx Pr).comp
        (contDiffOn_const.prodMk contDiffOn_id) fun _ hp ↦ ⟨hτ, hp.1, hp.2⟩
    have hbj : ∀ j : Fin 3, ∃ M_j : ℝ, 0 ≤ M_j ∧
        ∀ q ∈ Metric.closedBall u₀ (ρ / 2) ×ˢ Kv,
          ‖iteratedFDeriv ℝ j.1
            (fun p : V × V ↦ spinKernelInFrame Qx Pr (spinParametrix C N τ) p.1
              (Pr.norm.chartFromV p.2))
            q‖ ≤ M_j :=
      fun j ↦ exists_bound_iteratedFDeriv_on_compact
        (Qx.norm.isOpen_frameCoord.prod Pr.norm.isOpen_frameCoord)
        ((isCompact_closedBall _ _).prod hKv_comp) (Set.prod_mono hcb hKv_sub) hcd_p (by simp)
    choose M_j hMj_nn hMj_le using hbj
    let Bmax := ∑ j : Fin 3, M_j j
    refine ⟨Bmax * (BH * s ^ 2 * spinNorm P y v_y),
      mul_nonneg (Finset.sum_nonneg fun j _ ↦ hMj_nn j) hS_nn,
      fun z hz u hu j hj ↦ ?_⟩
    have hz_fr : z ∈ Pr.norm.frameSet :=
      Pr.norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hz)
    let w_z : W := spinToFrame Pr hz_fr (H s z y v_y)
    let ev_z := ContinuousLinearMap.apply ℝ W w_z
    have hEv_z : g z =ᶠ[𝓝 u] ev_z ∘
        (fun u' ↦ spinKernelInFrame Qx Pr (spinParametrix C N τ) u'
          (Pr.norm.chartFromV (Pr.norm.chartToV z))) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hu] with u' hu'
      have hu'_fr := hcb (Metric.ball_subset_closedBall hu')
      have hx_u' := Qx.norm.chartFromV_mem_frameSet hu'_fr
      dsimp only [g, G, Function.comp_apply, ev_z]
      rw [← spinToFrame_eq_toLp Qx hx_u', Pr.norm.chartFromV_chartToV hz_fr]
      exact spinToFrame_kernel_apply_eq Qx Pr (spinParametrix C N τ) hu'_fr hz_fr (H s z y v_y)
    have hA_cd : ContDiffAt ℝ ∞
        (fun u' ↦ spinKernelInFrame Qx Pr (spinParametrix C N τ) u'
          (Pr.norm.chartFromV (Pr.norm.chartToV z))) u :=
      (hcd_p.comp (contDiffOn_id.prodMk contDiffOn_const)
        fun _ hu' ↦ ⟨hu', Pr.norm.chartToV_mem_frameCoord hz_fr⟩).contDiffAt
        (Qx.norm.isOpen_frameCoord.mem_nhds (hcb (Metric.ball_subset_closedBall hu)))
    rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hEv_z j).eq_of_nhds]
    have h1 := ev_z.norm_iteratedFDeriv_comp_left hA_cd (by simp : (j : WithTop ℕ∞) ≤ ∞)
    have h2 : ‖ev_z‖ ≤ BH * s ^ 2 * spinNorm P y v_y := by
      refine ContinuousLinearMap.opNorm_le_bound _ hS_nn fun L ↦ ?_
      calc ‖L w_z‖ ≤ ‖L‖ * ‖w_z‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖L‖ * (BH * s ^ 2 * spinNorm P y v_y) := by
            refine mul_le_mul_of_nonneg_left ?_ (ContinuousLinearMap.opNorm_nonneg _)
            dsimp only [w_z, spinToFrame_def]
            change ‖(Pr.spinBasisAt hz_fr).repr (H s z y v_y)‖ ≤ _
            rw [LinearIsometryEquiv.norm_map, ← spinNorm_eq_norm P z]
            exact (spinNorm_apply_le P (H s z y) v_y).trans
              (mul_le_mul_of_nonneg_right (hBH_le s hs z y) (spinNorm_nonneg P y _))
        _ = (BH * s ^ 2 * spinNorm P y v_y) * ‖L‖ := by ring
    have h3 : ‖iteratedFDeriv ℝ j (fun u' ↦ spinKernelInFrame Qx Pr (spinParametrix C N τ) u'
          (Pr.norm.chartFromV (Pr.norm.chartToV z))) u‖ ≤ Bmax := by
      have hlt : j < 3 := by omega
      exact (norm_iteratedFDeriv_curry_left_le
        (Qx.norm.isOpen_frameCoord.prod Pr.norm.isOpen_frameCoord) hcd_p
        ⟨hcb (Metric.ball_subset_closedBall hu), Pr.norm.chartToV_mem_frameCoord hz_fr⟩ j).trans
        ((hMj_le ⟨j, hlt⟩ (u, Pr.norm.chartToV z)
          ⟨Metric.ball_subset_closedBall hu, ⟨z, hz, rfl⟩⟩).trans
          (Finset.single_le_sum (fun i _ ↦ hMj_nn i) (Finset.mem_univ (⟨j, hlt⟩ : Fin 3))))
    calc ‖iteratedFDeriv ℝ j _ u‖
        ≤ ‖ev_z‖ * ‖iteratedFDeriv ℝ j _ u‖ := h1
      _ ≤ (BH * s ^ 2 * spinNorm P y v_y) * Bmax :=
          mul_le_mul h2 h3 (norm_nonneg _) hS_nn
      _ = Bmax * (BH * s ^ 2 * spinNorm P y v_y) := by ring
  choose B_r hBr_nn hBr_le using hbd_u_r
  let B_all := ∑ r : Fin C.numPatches, B_r r
  have hG_bd : ∀ᵐ z ∂riemannianVolume 𝓘(ℝ, E) M,
      ∀ u ∈ Metric.ball u₀ (ρ / 2), ∀ j : ℕ, (j : WithTop ℕ∞) ≤ (2 : ℕ∞) →
        ‖iteratedFDeriv ℝ j (g z) u‖ ≤ B_all := ae_of_all _ fun z u hu j hj ↦ by
    obtain ⟨r, hr⟩ := C.normCover.exists_mem_support z
    exact (hBr_le r z (subset_tsupport _ hr) u hu j (by exact_mod_cast hj)).trans
      (Finset.single_le_sum (fun i _ ↦ hBr_nn i) (Finset.mem_univ r))
  obtain ⟨hG_cd_ball, hder⟩ := contDiffOn_integral_and_iteratedFDeriv_eq (n := (2 : ℕ∞))
    Metric.isOpen_ball (ae_of_all _ hG_diff) hG_meas hG_bd (fun _ _ ↦ integrable_const B_all)
  have hu₀_ball : u₀ ∈ Metric.ball u₀ (ρ / 2) := Metric.mem_ball_self (by linarith)
  have hG_cd : ContDiffAt ℝ 2 (fun w ↦ ∫ z, g z w ∂riemannianVolume 𝓘(ℝ, E) M) u₀ :=
    (hG_cd_ball.contDiffAt (Metric.isOpen_ball.mem_nhds hu₀_ball)).of_le (by norm_num)
  have hint_j : ∀ j ≤ 2, Integrable (fun z ↦ iteratedFDeriv ℝ j (g z) u₀)
      (riemannianVolume 𝓘(ℝ, E) M) := fun j hj ↦
    (integrable_const B_all).mono' (hG_meas u₀ hu₀_ball j (by exact_mod_cast hj))
      (ae_of_all _ fun z ↦ by
        obtain ⟨r, hr⟩ := C.normCover.exists_mem_support z
        exact (hBr_le r z (subset_tsupport _ hr) u₀ hu₀_ball j hj).trans
          (Finset.single_le_sum (fun i _ ↦ hBr_nn i) (Finset.mem_univ r)))
  have hf1 := fderiv_integral_of_iteratedFDeriv_eq
    (hder u₀ hu₀_ball 1 (by norm_num)) (hint_j 1 (by omega))
  have hf2 := fderiv_fderiv_integral_of_iteratedFDeriv_eq
    (hder u₀ hu₀_ball 2 (by norm_num)) (hint_j 2 le_rfl)
  have hint0 : Integrable (fun z ↦ g z u₀) (riemannianVolume 𝓘(ℝ, E) M) := by
    let e0 := (continuousMultilinearCurryFin0 ℝ V W).toContinuousLinearEquiv.toContinuousLinearMap
    have hEq : (fun z ↦ g z u₀) = fun z ↦ e0 (iteratedFDeriv ℝ 0 (g z) u₀) :=
      funext fun z ↦ by simp [e0]
    rw [hEq]
    exact e0.integrable_comp (hint_j 0 (by omega))
  have hint1 : Integrable (fun z ↦ fderiv ℝ (g z) u₀) (riemannianVolume 𝓘(ℝ, E) M) := by
    have hEq : (fun z ↦ fderiv ℝ (g z) u₀) =
        fun z ↦ curry1CLM V W (iteratedFDeriv ℝ 1 (g z) u₀) :=
      funext fun z ↦ (curry1CLM_iteratedFDeriv (g z) u₀).symm
    rw [hEq]
    exact (curry1CLM V W).integrable_comp (hint_j 1 (by omega))
  have hint2 : Integrable (fun z ↦ fderiv ℝ (fderiv ℝ (g z)) u₀)
      (riemannianVolume 𝓘(ℝ, E) M) := by
    have hEq : (fun z ↦ fderiv ℝ (fderiv ℝ (g z)) u₀) =
        fun z ↦ curry2CLM V W (iteratedFDeriv ℝ 2 (g z) u₀) :=
      funext fun z ↦ (curry2CLM_iteratedFDeriv (g z) u₀).symm
    rw [hEq]
    exact (curry2CLM V W).integrable_comp (hint_j 2 le_rfl)
  have hσ_int : ∀ᶠ z in 𝓝 (Qx.norm.chartFromV u₀),
      (∫ a, spinParametrix C N τ z a (H s a y v_y) ∂riemannianVolume 𝓘(ℝ, E) M) =
        ∑ b : Fin (Module.finrank ℝ (Fpos × Fneg)),
          ((∫ a, g a (Qx.norm.chartToV z) ∂riemannianVolume 𝓘(ℝ, E) M) b) •
            Qx.spinFrame b z := by
    rw [Qx.norm.chartFromV_chartToV hx]
    filter_upwards [Qx.norm.isOpen_frameSet.mem_nhds hx] with z hz
    have hint_z : Integrable (fun a ↦ spinParametrix C N τ z a (H s a y v_y))
        (riemannianVolume 𝓘(ℝ, E) M) :=
      ((ContinuousLinearMap.apply ℂ (SpinSpace P z) v_y).restrictScalars ℝ).integrable_comp
        (integrable_spinParametrix_comp_regular C N hH hτ hs z y)
    have hsum := ((Qx.spinBasisAt hz).sum_repr'
      (∫ a, spinParametrix C N τ z a (H s a y v_y) ∂riemannianVolume 𝓘(ℝ, E) M)).symm
    conv_lhs => rw [hsum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Qx.spinBasisAt_apply hz b]
    congr 1
    have hL : spinToFrame Qx hz (∫ a, spinParametrix C N τ z a (H s a y v_y)
          ∂riemannianVolume 𝓘(ℝ, E) M) =
        ∫ a, g a (Qx.norm.chartToV z) ∂riemannianVolume 𝓘(ℝ, E) M := by
      let _ : FiniteDimensional ℝ (SpinSpace P z) :=
        VectorBundle.finiteDimensional ℝ (Fpos × Fneg) (SpinSpace P) z
      let _ : CompleteSpace (SpinSpace P z) := FiniteDimensional.completeSpace ℝ (SpinSpace P z)
      rw [← (spinToFrame Qx hz).integral_comp_comm hint_z]
      refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
      dsimp only [g, G]
      rw [Qx.norm.chartFromV_chartToV hz, ← spinToFrame_eq_toLp Qx hz]
    have hproj := congrArg (fun f : W ↦ f b) hL
    change ((Qx.spinBasisAt hz).repr (∫ a, spinParametrix C N τ z a (H s a y v_y)
      ∂riemannianVolume 𝓘(ℝ, E) M)) b = _ at hproj
    rw [OrthonormalBasis.repr_apply_apply, Qx.spinBasisAt_apply hz b] at hproj
    exact hproj
  have hσ_a : ∀ᵐ a ∂(riemannianVolume 𝓘(ℝ, E) M),
      ∀ᶠ z in 𝓝 (Qx.norm.chartFromV u₀),
      spinParametrix C N τ z a (H s a y v_y) =
        ∑ b : Fin (Module.finrank ℝ (Fpos × Fneg)),
          (g a (Qx.norm.chartToV z) b) • Qx.spinFrame b z :=
    ae_of_all _ fun a ↦ by
      rw [Qx.norm.chartFromV_chartToV hx]
      filter_upwards [Qx.norm.isOpen_frameSet.mem_nhds hx] with z hz
      have hsum := ((Qx.spinBasisAt hz).sum_repr' (spinParametrix C N τ z a (H s a y v_y))).symm
      conv_lhs => rw [hsum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Qx.spinBasisAt_apply hz b]
      congr 1
      dsimp only [g, G]
      rw [Qx.norm.chartFromV_chartToV hz]
  have hg_cd_ae : ∀ᵐ a ∂(riemannianVolume 𝓘(ℝ, E) M), ContDiffAt ℝ 2 (g a) u₀ :=
    ae_of_all _ fun a ↦
      ((hG_diff a).contDiffAt (Metric.isOpen_ball.mem_nhds hu₀_ball)).of_le (by norm_num)
  have hint_lap' : Integrable
      (fun a ↦ spinToFrame Qx (Qx.norm.chartFromV_mem_frameSet hu₀)
        (spinLaplacianFun P S (fun x' ↦ spinParametrix C N τ x' a (H s a y v_y))
          (Qx.norm.chartFromV u₀))) (riemannianVolume 𝓘(ℝ, E) M) := by
    have hcongr : ∀ {x' : M} (hx' : x' ∈ Qx.norm.frameSet), x' = x →
        (fun a ↦ spinToFrame Qx hx' (spinLaplacianFun P S
          (fun z ↦ spinParametrix C N τ z a (H s a y v_y)) x')) =
        fun a ↦ spinToFrame Qx hx (spinLaplacianFun P S
          (fun z ↦ spinParametrix C N τ z a (H s a y v_y)) x) := by
      rintro _ _ rfl; rfl
    rw [hcongr _ (Qx.norm.chartFromV_chartToV hx)]
    exact (spinToFrame Qx hx).integrable_comp hint_lap
  have hres := spinLaplacianFun_integral_eq Qx hu₀ hG_cd hg_cd_ae hσ_int hσ_a
    hint0 hint1 hint2 hf1 hf2 hint_lap'
  have hu_eq : Qx.norm.chartFromV u₀ = x := Qx.norm.chartFromV_chartToV hx
  rw [hu_eq] at hres
  exact hres

/-- **Exact heat equation for spatial composition `spinParametrix C N τ ∘_M H s`**:
for `τ > 0`, `s ∈ (0, T]`, `x, y : M`, and `v_y`,
`∂_τ (k_N τ ∘_M H s) + D_x² (k_N τ ∘_M H s) = r_N τ ∘_M H s`. -/
theorem hasDerivAt_spinSpatialKernelComp_spinParametrix_add_spinLaplacianFun
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) {T : ℝ} {m : ℕ}
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    {τ s : ℝ} (hτ : 0 < τ) (hs : s ∈ Set.Ioc (0 : ℝ) T) (x y : M)
    (v_y : SpinSpace P y) :
    HasDerivAt
      (fun τ' ↦ spinSpatialKernelComp (spinParametrix C N τ') (H s) x y v_y)
      (spinSpatialKernelComp (spinParametrixRemainder C N τ) (H s) x y v_y -
        spinLaplacianFun P S
          (fun x' ↦ spinSpatialKernelComp (spinParametrix C N τ) (H s) x' y v_y) x) τ := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  obtain ⟨hF'_int, hcomp_deriv⟩ :=
    hasDerivAt_spinSpatialKernelComp_spinParametrix_aux C N hH hτ hs x y v_y
  have hpt_pde : ∀ z : M,
      deriv (fun r ↦ spinParametrix C N r x z (H s z y v_y)) τ +
        spinLaplacianFun P S (fun x' ↦ spinParametrix C N τ x' z (H s z y v_y)) x =
        spinParametrixRemainder C N τ x z (H s z y v_y) := fun z ↦ by
    obtain ⟨dt, hdt, hpde⟩ :=
      hasDerivAt_spinParametrix_add_spinLaplacianFun C N hτ x z (H s z y v_y)
    rwa [hdt.deriv]
  have hcont := continuous_spin_comp_regular_of_continuousOn C hH
    (A := spinParametrixRemainder C N τ)
    (fun a b ↦ (contDiffOn_spinKernelInFrame_spinParametrixRemainder_joint C N
      (C.patch a) (C.patch b)).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨hτ, hp.1, hp.2⟩) hs x y
  have hrem_int_ker : Integrable (fun z ↦ (spinParametrixRemainder C N τ x z).comp (H s z y))
      (riemannianVolume 𝓘(ℝ, E) M) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrem_int : Integrable (fun z ↦ spinParametrixRemainder C N τ x z (H s z y v_y))
      (riemannianVolume 𝓘(ℝ, E) M) :=
    ((ContinuousLinearMap.apply ℂ (SpinSpace P x) v_y).restrictScalars ℝ).integrable_comp
      hrem_int_ker
  have hlap_int : Integrable
      (fun z ↦ spinLaplacianFun P S (fun x' ↦ spinParametrix C N τ x' z (H s z y v_y)) x)
      (riemannianVolume 𝓘(ℝ, E) M) := by
    have hsub : (fun z ↦ spinLaplacianFun P S
          (fun x' ↦ spinParametrix C N τ x' z (H s z y v_y)) x) =
        fun z ↦ spinParametrixRemainder C N τ x z (H s z y v_y) -
          deriv (fun r ↦ spinParametrix C N r x z (H s z y v_y)) τ :=
      funext fun z ↦ eq_sub_of_add_eq' (hpt_pde z)
    rw [hsub]
    exact hrem_int.sub hF'_int
  have hlap_comm := spinLaplacianFun_spinSpatialKernelComp_spinParametrix_eq
    C N hH hτ hs x y v_y hlap_int
  have hrem_eq : spinSpatialKernelComp (spinParametrixRemainder C N τ) (H s) x y v_y =
      ∫ z, spinParametrixRemainder C N τ x z (H s z y v_y) ∂riemannianVolume 𝓘(ℝ, E) M :=
    spinSpatialKernelComp_apply hrem_int_ker v_y
  have hEq_val : (∫ z, deriv (fun r ↦ spinParametrix C N r x z (H s z y v_y)) τ
        ∂riemannianVolume 𝓘(ℝ, E) M) =
      spinSpatialKernelComp (spinParametrixRemainder C N τ) (H s) x y v_y -
        spinLaplacianFun P S
          (fun x' ↦ spinSpatialKernelComp (spinParametrix C N τ) (H s) x' y v_y) x := by
    rw [hrem_eq, hlap_comm, ← integral_sub hrem_int hlap_int]
    exact integral_congr_ae (ae_of_all _ fun z ↦ eq_sub_of_add_eq (hpt_pde z))
  rwa [hEq_val] at hcomp_deriv

end SpatialSpinHeatEq

end IndexTheory

end
