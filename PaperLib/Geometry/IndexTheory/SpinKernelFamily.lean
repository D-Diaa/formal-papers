/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinApprox
public import PaperLib.Geometry.IndexTheory.SpinBounds
public import PaperLib.Geometry.IndexTheory.SpinHeatEq
public import PaperLib.Geometry.IndexTheory.KernelFamily

/-!
# Regular Spin Kernel Families and Spatial/Volterra Composition

Defines spatial composition `spinSpatialKernelComp`, Volterra time convolution `spinKernelConv`,
its `ε`-truncated regularization `spinKernelConvTrunc`, and the regularity predicate
`IsRegularSpinKernelFamily` for time-dependent fiberwise `ℂ`-linear kernels on `SpinSpace P` over
a closed oriented smooth Riemannian `4(k + 1)`-manifold.
-/

@[expose] public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators Nat

open TauCeti

namespace IndexTheory

open PaperLib.Geometry.IndexTheory (SpinSpace spinFrameKernelCoord_comp_apply spinToFrame_eq_toLp
  frameToSpin_spinToFrame)

/-! ### 1. Frame-coordinate composition and Bochner integral helpers -/

section SpinKernelHelpers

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

theorem spinFrameKernelCoord_comp {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Qx Pz Py : SpinFramePatch hdim o P S)
    {x z y : M} (hx : x ∈ Qx.norm.frameSet) (hz : z ∈ Pz.norm.frameSet)
    (hy : y ∈ Py.norm.frameSet)
    (A : SpinKernelFiber P x z) (B : SpinKernelFiber P z y) :
    (spinFrameKernelCoord Qx Pz hx hz A).comp (spinFrameKernelCoord Pz Py hz hy B) =
      spinFrameKernelCoord Qx Py hx hy (A.comp B) := by
  ext w
  simp only [spinFrameKernelCoord_def, ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.coe_restrictScalars', Function.comp_apply,
    frameToSpin_spinToFrame]

private def spinFrameKernelCoordCLM {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Qx Py : SpinFramePatch hdim o P S)
    {x y : M} (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet) :
    SpinKernelFiber P x y →L[ℝ] SpinEndCoord Fpos Fneg :=
  LinearMap.mkContinuous
    { toFun := spinFrameKernelCoord Qx Py hx hy
      map_add' := fun A B ↦ by ext v a; simp [spinFrameKernelCoord_def]
      map_smul' := fun c A ↦ by ext v a; simp [spinFrameKernelCoord_def] }
    1 fun A ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v ↦ ?_
      change ‖(Qx.spinBasisAt hx).repr (A ((Py.spinBasisAt hy).repr.symm v))‖ ≤
        ‖A‖ * ‖v‖
      rw [LinearIsometryEquiv.norm_map]
      calc ‖A ((Py.spinBasisAt hy).repr.symm v)‖
          ≤ ‖A‖ * ‖(Py.spinBasisAt hy).repr.symm v‖ := A.le_opNorm _
        _ = ‖A‖ * ‖v‖ := by rw [LinearIsometryEquiv.norm_map]

private def spinFrameToKernelCLM {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Qx Py : SpinFramePatch hdim o P S)
    {x y : M} (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet) :
    SpinEndCoord Fpos Fneg →L[ℝ] SpinKernelFiber P x y :=
  let hval : ∀ (U : SpinEndCoord Fpos Fneg) (v : SpinSpace P y),
      spinFrameToKernel Qx Py hx hy U v =
        (2⁻¹ : ℝ) • (frameToSpin Qx hx (U (spinToFrame Py hy v)) -
          Complex.I • frameToSpin Qx hx (U (spinToFrame Py hy (Complex.I • v)))) :=
    fun U v ↦ PaperLib.LinearMap.linearPartComplex_apply _ v
  LinearMap.mkContinuous
    { toFun := spinFrameToKernel Qx Py hx hy
      map_add' := fun T₁ T₂ ↦ by
        ext v
        simp only [add_apply, hval, map_add, smul_add, add_sub_add_comm]
      map_smul' := fun c T ↦ by
        ext v
        simp only [smul_apply, hval, map_smul, smul_sub, RingHom.id_apply]
        have hI : ∀ w : SpinSpace P x, Complex.I • c • w = c • Complex.I • w := fun w ↦ by
          rw [← algebraMap_smul ℂ c w, ← algebraMap_smul ℂ c (Complex.I • w),
            smul_smul, smul_smul, mul_comm]
        rw [hI]
        simp_rw [smul_comm (2⁻¹ : ℝ) c] }
    1 fun T ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ ?_
      change ‖spinFrameToKernel Qx Py hx hy T v‖ ≤ ‖T‖ * ‖v‖
      rw [hval T v]
      have hbd : ∀ w : SpinSpace P y,
          ‖frameToSpin Qx hx (T (spinToFrame Py hy w))‖ ≤ ‖T‖ * ‖w‖ := fun w ↦ by
        change ‖(Qx.spinBasisAt hx).repr.symm (T ((Py.spinBasisAt hy).repr w))‖ ≤
          ‖T‖ * ‖w‖
        rw [LinearIsometryEquiv.norm_map]
        calc ‖T ((Py.spinBasisAt hy).repr w)‖
            ≤ ‖T‖ * ‖(Py.spinBasisAt hy).repr w‖ := T.le_opNorm _
          _ = ‖T‖ * ‖w‖ := by rw [LinearIsometryEquiv.norm_map]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (2⁻¹ : ℝ) * ‖(frameToSpin Qx hx) (T ((spinToFrame Py hy) v)) -
            Complex.I • frameToSpin Qx hx (T (spinToFrame Py hy (Complex.I • v)))‖
          ≤ (2⁻¹ : ℝ) * (‖(frameToSpin Qx hx) (T ((spinToFrame Py hy) v))‖ +
              ‖Complex.I • frameToSpin Qx hx (T (spinToFrame Py hy (Complex.I • v)))‖) := by
            gcongr; exact norm_sub_le _ _
        _ ≤ (2⁻¹ : ℝ) * (‖T‖ * ‖v‖ + ‖T‖ * ‖v‖) := by
            gcongr
            · exact hbd v
            · rw [spinSpace_norm_smul_complex P x, Complex.norm_I, one_mul]
              refine (hbd (Complex.I • v)).trans_eq ?_
              rw [spinSpace_norm_smul_complex P y, Complex.norm_I, one_mul]
        _ = ‖T‖ * ‖v‖ := by ring

/-- `spinFrameKernelCoord` commutes with Bochner integration over any measure space. -/
theorem spinFrameKernelCoord_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Qx Py : SpinFramePatch hdim o P S) {x y : M}
    (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet)
    {F : α → SpinKernelFiber P x y} (hF : Integrable F μ) :
    spinFrameKernelCoord Qx Py hx hy (∫ a, F a ∂μ) =
      ∫ a, spinFrameKernelCoord Qx Py hx hy (F a) ∂μ := by
  let _ : FiniteDimensional ℂ (SpinSpace P x) :=
    VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (SpinSpace P) x
  let _ : FiniteDimensional ℂ (SpinSpace P y) :=
    VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (SpinSpace P) y
  let _ : FiniteDimensional ℝ (SpinKernelFiber P x y) := Module.Finite.trans ℂ _
  let _ : CompleteSpace (SpinKernelFiber P x y) :=
    FiniteDimensional.completeSpace ℝ (SpinKernelFiber P x y)
  exact ((spinFrameKernelCoordCLM Qx Py hx hy).integral_comp_comm hF).symm

/-- `spinKernelInFrame` commutes with Bochner integration over any measure space. -/
theorem spinKernelInFrame_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Qx Py : SpinFramePatch hdim o P S)
    {u : EuclideanSpace ℝ (Fin (4 * (k + 1)))} {y : M}
    (hu : u ∈ Qx.norm.frameCoord) (hy : y ∈ Py.norm.frameSet)
    {F : α → ∀ x' y' : M, SpinKernelFiber P x' y'}
    (hF : Integrable (fun a ↦ F a (Qx.norm.chartFromV u) y) μ) :
    spinKernelInFrame Qx Py (fun x' y' ↦ ∫ a, F a x' y' ∂μ) u y =
      ∫ a, spinKernelInFrame Qx Py (F a) u y ∂μ := by
  rw [spinKernelInFrame_of_mem Qx Py _ hu hy, spinFrameKernelCoord_integral Qx Py _ hy hF]
  exact integral_congr_ae (ae_of_all _ fun a ↦ (spinKernelInFrame_of_mem Qx Py _ hu hy).symm)

end SpinKernelHelpers

/-! ### 2. Spatial composition and Volterra convolution -/

section SpinVolumeOps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, E) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1)))}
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

/-- Spatial composition `(A ∘_M B)(x, y) = ∫_M A(x, z) ∘ B(z, y) dV(z)` of two fiberwise
spinor kernels. -/
def spinSpatialKernelComp {P : SpinHermitianPair hD}
    (A B : ∀ x y : M, SpinKernelFiber P x y) (x y : M) : SpinKernelFiber P x y :=
  ∫ z, (A x z).comp (B z y) ∂riemannianVolume 𝓘(ℝ, E) M

theorem spinSpatialKernelComp_def {P : SpinHermitianPair hD}
    (A B : ∀ x y : M, SpinKernelFiber P x y) (x y : M) :
    spinSpatialKernelComp A B x y =
      ∫ z, (A x z).comp (B z y) ∂riemannianVolume 𝓘(ℝ, E) M := by rfl

@[simp]
theorem spinSpatialKernelComp_zero_left {P : SpinHermitianPair hD}
    (B : ∀ x y : M, SpinKernelFiber P x y) (x y : M) :
    spinSpatialKernelComp (fun _ _ ↦ (0 : SpinKernelFiber P _ _)) B x y = 0 := by
  simp [spinSpatialKernelComp_def]

@[simp]
theorem spinSpatialKernelComp_zero_right {P : SpinHermitianPair hD}
    (A : ∀ x y : M, SpinKernelFiber P x y) (x y : M) :
    spinSpatialKernelComp A (fun _ _ ↦ (0 : SpinKernelFiber P _ _)) x y = 0 := by
  simp [spinSpatialKernelComp_def]

theorem spinSpatialKernelComp_apply {P : SpinHermitianPair hD}
    {A B : ∀ x y : M, SpinKernelFiber P x y} {x y : M}
    (hint : Integrable (fun z ↦ (A x z).comp (B z y)) (riemannianVolume 𝓘(ℝ, E) M))
    (v : SpinSpace P y) :
    spinSpatialKernelComp A B x y v =
      ∫ z, A x z (B z y v) ∂riemannianVolume 𝓘(ℝ, E) M := by
  let _ : FiniteDimensional ℝ (SpinSpace P x) := spinSpace_finiteReal P x
  let _ : CompleteSpace (SpinSpace P x) := FiniteDimensional.completeSpace ℝ (SpinSpace P x)
  rw [spinSpatialKernelComp_def]
  let ev : SpinKernelFiber P x y →L[ℝ] SpinSpace P x :=
    (ContinuousLinearMap.apply ℂ (SpinSpace P x) v).restrictScalars ℝ
  exact (ev.integral_comp_comm hint).symm

theorem spinSpatialKernelComp_sum_left {ι : Type*} {P : SpinHermitianPair hD} (s : Finset ι)
    (A : ι → ∀ x y : M, SpinKernelFiber P x y)
    (B : ∀ x y : M, SpinKernelFiber P x y) {x y : M}
    (hint : ∀ i ∈ s,
      Integrable (fun z ↦ (A i x z).comp (B z y)) (riemannianVolume 𝓘(ℝ, E) M)) :
    spinSpatialKernelComp (fun x' y' ↦ ∑ i ∈ s, A i x' y') B x y =
      ∑ i ∈ s, spinSpatialKernelComp (A i) B x y := by
  simp_rw [spinSpatialKernelComp_def]
  have hfun : (fun z ↦ (∑ i ∈ s, A i x z).comp (B z y)) =
      fun z ↦ ∑ i ∈ s, (A i x z).comp (B z y) := funext fun z ↦ by
    ext v; simp
  rw [hfun, integral_finsetSum s hint]

/-- Volterra time-space convolution
`(A ⋆ B)(t, x, y) = ∫_{0}^{t} (A(t - s) ∘_M B(s))(x, y) ds`. -/
def spinKernelConv {P : SpinHermitianPair hD}
    (A B : ℝ → ∀ x y : M, SpinKernelFiber P x y) (t : ℝ) (x y : M) :
    SpinKernelFiber P x y :=
  ∫ s in Set.Ioo (0 : ℝ) t, spinSpatialKernelComp (A (t - s)) (B s) x y

theorem spinKernelConv_def {P : SpinHermitianPair hD}
    (A B : ℝ → ∀ x y : M, SpinKernelFiber P x y) (t : ℝ) (x y : M) :
    spinKernelConv A B t x y =
      ∫ s in Set.Ioo (0 : ℝ) t, spinSpatialKernelComp (A (t - s)) (B s) x y := by rfl

@[simp]
theorem spinKernelConv_zero_right {P : SpinHermitianPair hD}
    (A : ℝ → ∀ x y : M, SpinKernelFiber P x y) (t : ℝ) (x y : M) :
    spinKernelConv A (fun _ _ _ ↦ 0) t x y = 0 := by
  simp [spinKernelConv_def]

theorem spinKernelConv_apply {P : SpinHermitianPair hD}
    {A B : ℝ → ∀ x y : M, SpinKernelFiber P x y} {t : ℝ} {x y : M}
    (hint : IntegrableOn (fun s ↦ spinSpatialKernelComp (A (t - s)) (B s) x y)
      (Set.Ioo (0 : ℝ) t))
    (v : SpinSpace P y) :
    spinKernelConv A B t x y v =
      ∫ s in Set.Ioo (0 : ℝ) t, spinSpatialKernelComp (A (t - s)) (B s) x y v := by
  let _ : FiniteDimensional ℝ (SpinSpace P x) := spinSpace_finiteReal P x
  let _ : CompleteSpace (SpinSpace P x) := FiniteDimensional.completeSpace ℝ (SpinSpace P x)
  rw [spinKernelConv_def]
  let ev : SpinKernelFiber P x y →L[ℝ] SpinSpace P x :=
    (ContinuousLinearMap.apply ℂ (SpinSpace P x) v).restrictScalars ℝ
  exact (ev.integral_comp_comm hint).symm

/-- `ε`-truncated Volterra convolution
`(A ⋆_ε B)(t, x, y) = ∫_{0}^{t - ε} (A(t - s) ∘_M B(s))(x, y) ds`. -/
def spinKernelConvTrunc {P : SpinHermitianPair hD} (ε : ℝ)
    (A B : ℝ → ∀ x y : M, SpinKernelFiber P x y) (t : ℝ) (x y : M) :
    SpinKernelFiber P x y :=
  ∫ s in Set.Ioo (0 : ℝ) (t - ε), spinSpatialKernelComp (A (t - s)) (B s) x y

theorem spinKernelConvTrunc_def {P : SpinHermitianPair hD} (ε : ℝ)
    (A B : ℝ → ∀ x y : M, SpinKernelFiber P x y) (t : ℝ) (x y : M) :
    spinKernelConvTrunc ε A B t x y =
      ∫ s in Set.Ioo (0 : ℝ) (t - ε), spinSpatialKernelComp (A (t - s)) (B s) x y := by rfl

@[simp]
theorem spinKernelConvTrunc_zero_right {P : SpinHermitianPair hD} (ε : ℝ)
    (A : ℝ → ∀ x y : M, SpinKernelFiber P x y) (t : ℝ) (x y : M) :
    spinKernelConvTrunc ε A (fun _ _ _ ↦ 0) t x y = 0 := by
  simp [spinKernelConvTrunc_def]

theorem spinKernelConvTrunc_apply {P : SpinHermitianPair hD} {ε : ℝ}
    {A B : ℝ → ∀ x y : M, SpinKernelFiber P x y} {t : ℝ} {x y : M}
    (hint : IntegrableOn (fun s ↦ spinSpatialKernelComp (A (t - s)) (B s) x y)
      (Set.Ioo (0 : ℝ) (t - ε)))
    (v : SpinSpace P y) :
    spinKernelConvTrunc ε A B t x y v =
      ∫ s in Set.Ioo (0 : ℝ) (t - ε), spinSpatialKernelComp (A (t - s)) (B s) x y v := by
  let _ : FiniteDimensional ℝ (SpinSpace P x) := spinSpace_finiteReal P x
  let _ : CompleteSpace (SpinSpace P x) := FiniteDimensional.completeSpace ℝ (SpinSpace P x)
  rw [spinKernelConvTrunc_def]
  let ev : SpinKernelFiber P x y →L[ℝ] SpinSpace P x :=
    (ContinuousLinearMap.apply ℂ (SpinSpace P x) v).restrictScalars ℝ
  exact (ev.integral_comp_comm hint).symm

theorem spinKernelConv_sub_spinKernelConvTrunc {P : SpinHermitianPair hD}
    {ε t : ℝ} (hε : 0 < ε) (hεt : ε < t)
    {A B : ℝ → ∀ x y : M, SpinKernelFiber P x y} {x y : M}
    (hint : IntegrableOn (fun s ↦ spinSpatialKernelComp (A (t - s)) (B s) x y)
      (Set.Ioo (0 : ℝ) t)) :
    spinKernelConv A B t x y - spinKernelConvTrunc ε A B t x y =
      ∫ s in Set.Ioo (t - ε) t, spinSpatialKernelComp (A (t - s)) (B s) x y := by
  rw [spinKernelConv_def, spinKernelConvTrunc_def]
  have h1 : Set.Ioo (0 : ℝ) t = Set.Ioc (0 : ℝ) (t - ε) ∪ Set.Ioo (t - ε) t :=
    (Set.Ioc_union_Ioo_eq_Ioo (by linarith) (by linarith)).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) (t - ε)) (Set.Ioo (t - ε) t) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
  have hint1 : IntegrableOn (fun s ↦ spinSpatialKernelComp (A (t - s)) (B s) x y)
      (Set.Ioc (0 : ℝ) (t - ε)) :=
    hint.mono_set (Set.Ioc_subset_Ioo_right (by linarith))
  have hint2 : IntegrableOn (fun s ↦ spinSpatialKernelComp (A (t - s)) (B s) x y)
      (Set.Ioo (t - ε) t) :=
    hint.mono_set (Set.Ioo_subset_Ioo_left (by linarith))
  have hadd : ∫ s in Set.Ioo (0 : ℝ) t, spinSpatialKernelComp (A (t - s)) (B s) x y =
      (∫ s in Set.Ioc (0 : ℝ) (t - ε), spinSpatialKernelComp (A (t - s)) (B s) x y) +
      (∫ s in Set.Ioo (t - ε) t, spinSpatialKernelComp (A (t - s)) (B s) x y) := by
    rw [h1, setIntegral_union hdisj measurableSet_Ioo hint1 hint2]
  rw [hadd, integral_Ioc_eq_integral_Ioo, add_sub_cancel_left]

end SpinVolumeOps

/-! ### 3. Regular spin kernel families -/

section RegularSpinFamily

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, E) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ}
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

/-- A time-dependent spinor kernel family `H` is `(T, m)`-regular if for every pair of spin
frame patches `(Qx, Py)`:
1. `u ↦ spinKernelInFrame Qx Py (H s) u y` is `C^m` on `Qx.norm.frameCoord` for each
   `s ∈ (0, T]`, `y`;
2. `(s, u, w) ↦ spinKernelInFrame Qx Py (H s) u (Py.norm.chartFromV w)` is jointly continuous on
   `(0, T] × Qx.norm.frameCoord × Py.norm.frameCoord`;
3. on every compact `Kx ⊆ Qx.norm.frameCoord`, all `u`-derivatives of order `0..m` satisfy a
   uniform `B * s²` bound across `s ∈ (0, T]` and `y ∈ Py.norm.frameSet`. -/
structure IsRegularSpinKernelFamily (hdim : Module.finrank ℝ E = 4 * (k + 1))
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1))))
    {Dpos : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ 1}
    {Dneg : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ 1}
    {hD : IsChiralSpinDiracPair o Dpos Dneg}
    {P : SpinHermitianPair hD} (S : SpinCliffordConnection hD P)
    (T : ℝ) (m : ℕ) (H : ℝ → ∀ x y : M, SpinKernelFiber P x y) : Prop where
  contDiffOn_x : ∀ s ∈ Set.Ioc (0 : ℝ) T, ∀ (Qx Py : SpinFramePatch hdim o P S),
    ∀ y ∈ Py.norm.frameSet,
      ContDiffOn ℝ (m : WithTop ℕ∞) (fun u ↦ spinKernelInFrame Qx Py (H s) u y)
        Qx.norm.frameCoord
  continuousOn_joint : ∀ (Qx Py : SpinFramePatch hdim o P S),
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
          EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
        spinKernelInFrame Qx Py (H p.1) p.2.1 (Py.norm.chartFromV p.2.2))
      (Set.Ioc (0 : ℝ) T ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord)
  exists_bound : ∀ (Qx Py : SpinFramePatch hdim o P S),
    ∀ {Kx : Set (EuclideanSpace ℝ (Fin (4 * (k + 1))))},
      IsCompact Kx → Kx ⊆ Qx.norm.frameCoord →
      ∃ B : ℝ, 0 ≤ B ∧
        ∀ s ∈ Set.Ioc (0 : ℝ) T, ∀ y ∈ Py.norm.frameSet, ∀ u ∈ Kx, ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j (fun u' ↦ spinKernelInFrame Qx Py (H s) u' y) u‖ ≤ B * s ^ 2

variable {hdim : Module.finrank ℝ E = 4 * (k + 1)}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1)))}
  {Dpos : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ 1}
  {Dneg : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ 1}
  {hD : IsChiralSpinDiracPair o Dpos Dneg}

theorem IsRegularSpinKernelFamily.of_le {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} {T : ℝ} {m m' : ℕ} (hm : m' ≤ m)
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H) :
    IsRegularSpinKernelFamily hdim o S T m' H where
  contDiffOn_x := fun s hs Qx Py y hy ↦
    (hH.contDiffOn_x s hs Qx Py y hy).of_le (by exact_mod_cast hm)
  continuousOn_joint := hH.continuousOn_joint
  exists_bound := fun Qx Py {Kx} hKx hKx_sub ↦ by
    obtain ⟨B, hB_nn, hB_le⟩ := hH.exists_bound Qx Py hKx hKx_sub
    exact ⟨B, hB_nn, fun s hs y hy u hu j hj ↦ hB_le s hs y hy u hu j (hj.trans hm)⟩

/-- Global uniform Hilbert–Schmidt `O(s²)` bound for any `(T, m)`-regular spin kernel family. -/
theorem IsRegularSpinKernelFamily.exists_bound_hsNorm {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) {T : ℝ} {m : ℕ}
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Ioc (0 : ℝ) T, ∀ x y : M,
      spinKernelHSNorm P (H s x y) ≤ B * s ^ 2 := by
  classical
  have hpair : ∀ i j : Fin C.numPatches, ∃ B_ij : ℝ, 0 ≤ B_ij ∧
      ∀ s ∈ Set.Ioc (0 : ℝ) T, ∀ x ∈ tsupport (C.pou i),
        ∀ y ∈ (C.patch j).norm.frameSet,
          ‖spinKernelInFrame (C.patch i) (C.patch j) (H s)
            ((C.patch i).norm.chartToV x) y‖ ≤ B_ij * s ^ 2 := fun i j ↦ by
    let Ki : Set (EuclideanSpace ℝ (Fin (4 * (k + 1)))) :=
      (C.patch i).norm.chartToV '' tsupport (C.pou i)
    have hKi : IsCompact Ki :=
      (C.normCover.isCompact_tsupport i).image_of_continuousOn
        ((C.patch i).norm.contMDiffOn_chartToV.continuousOn.mono
          ((C.normCover.tsupport_subset_baseSet i).trans (C.patch i).norm.baseSet_subset_frameSet))
    have hKi_sub : Ki ⊆ (C.patch i).norm.frameCoord := by
      rintro _ ⟨x, hx, rfl⟩
      exact (C.patch i).norm.chartToV_mem_frameCoord
        ((C.patch i).norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet i hx))
    obtain ⟨B_ij, hB_ij_nn, hB_ij_le⟩ := hH.exists_bound (C.patch i) (C.patch j) hKi hKi_sub
    refine ⟨B_ij, hB_ij_nn, fun s hs x hx y hy ↦ ?_⟩
    have h0 := hB_ij_le s hs y hy ((C.patch i).norm.chartToV x) ⟨x, hx, rfl⟩ 0 (Nat.zero_le m)
    simpa only [norm_iteratedFDeriv_zero] using h0
  choose B_ij hB_ij_nn hB_ij_le using hpair
  let cdim : ℝ := Real.sqrt (Module.finrank ℝ (Fpos × Fneg))
  let Bmax : ℝ := ∑ i : Fin C.numPatches, ∑ j : Fin C.numPatches, B_ij i j
  refine ⟨cdim * Bmax, mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hB_ij_nn i j),
    fun s hs x y ↦ ?_⟩
  obtain ⟨i, hi⟩ := C.normCover.exists_mem_support x
  obtain ⟨j, hj⟩ := C.normCover.exists_mem_support y
  have hx_fr : x ∈ (C.patch i).norm.frameSet :=
    (C.patch i).norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet i hi)
  have hy_fr : y ∈ (C.patch j).norm.frameSet :=
    (C.patch j).norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet j hj)
  have h1 := spinKernelHSNorm_le_of_spinFrameKernelCoord (C.patch i) (C.patch j) hx_fr hy_fr
    (H s x y)
  have hcoord : spinFrameKernelCoord (C.patch i) (C.patch j) hx_fr hy_fr (H s x y) =
      spinKernelInFrame (C.patch i) (C.patch j) (H s) ((C.patch i).norm.chartToV x) y := by
    rw [spinKernelInFrame_of_mem (C.patch i) (C.patch j) _
      ((C.patch i).norm.chartToV_mem_frameCoord hx_fr) hy_fr]
    have hcongr : ∀ {x' : M} (hx' : x' ∈ (C.patch i).norm.frameSet), x' = x →
        spinFrameKernelCoord (C.patch i) (C.patch j) hx_fr hy_fr (H s x y) =
        spinFrameKernelCoord (C.patch i) (C.patch j) hx' hy_fr (H s x' y) := by
      rintro _ _ rfl; rfl
    exact hcongr _ ((C.patch i).norm.chartFromV_chartToV hx_fr)
  have h2 : ‖spinFrameKernelCoord (C.patch i) (C.patch j) hx_fr hy_fr (H s x y)‖ ≤
      Bmax * s ^ 2 := by
    rw [hcoord]
    refine (hB_ij_le i j s hs x (subset_tsupport _ hi) y hy_fr).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg s)
    exact (Finset.single_le_sum (f := fun j' ↦ B_ij i j') (fun j' _ ↦ hB_ij_nn i j')
      (Finset.mem_univ j)).trans (Finset.single_le_sum
        (f := fun i' ↦ ∑ j' : Fin C.numPatches, B_ij i' j')
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hB_ij_nn i' j') (Finset.mem_univ i))
  calc spinKernelHSNorm P (H s x y)
      ≤ cdim * ‖spinFrameKernelCoord (C.patch i) (C.patch j) hx_fr hy_fr (H s x y)‖ := h1
    _ ≤ cdim * (Bmax * s ^ 2) := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = cdim * Bmax * s ^ 2 := by ring

/-- Applying a `(T, m)`-regular spin kernel family at fixed `s ∈ (0, T]`, `y : M`, `v_y` produces
a `C^m` spinor section in `x`. -/
theorem IsRegularSpinKernelFamily.isSmoothSpinor_x {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) {T : ℝ} {m : ℕ}
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) T) (y : M) (v_y : SpinSpace P y) :
    IsSmoothSpinor P (m : WithTop ℕ∞) (fun x ↦ H s x y v_y) := by
  obtain ⟨j, hj⟩ := C.normCover.exists_mem_support y
  let Py := C.patch j
  have hy : y ∈ Py.norm.frameSet :=
    Py.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet j hj)
  refine isSmoothSpinor_of_forall_frame (hdim := hdim) (o := o) (S := S) (by simp) fun x₀ ↦ ?_
  obtain ⟨i, hi⟩ := C.normCover.exists_mem_support x₀
  let Qx := C.patch i
  have hx₀ : x₀ ∈ Qx.norm.frameSet :=
    Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet i hi)
  refine ⟨Qx, hx₀, ?_⟩
  let w_y : SpinCoordSpace Fpos Fneg := spinToFrame Py hy v_y
  have hcd_coord : ContDiffOn ℝ (m : WithTop ℕ∞)
      (fun u ↦ spinKernelInFrame Qx Py (H s) u y w_y) Qx.norm.frameCoord :=
    (ContinuousLinearMap.apply ℝ (SpinCoordSpace Fpos Fneg) w_y).contDiff.comp_contDiffOn
      (hH.contDiffOn_x s hs Qx Py y hy)
  have hcd_M : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, SpinCoordSpace Fpos Fneg) (m : WithTop ℕ∞)
      (fun x ↦ spinKernelInFrame Qx Py (H s) (Qx.norm.chartToV x) y w_y) Qx.norm.frameSet :=
    hcd_coord.contMDiffOn.comp (Qx.norm.contMDiffOn_chartToV.of_le (by simp))
      fun _ hx ↦ Qx.norm.chartToV_mem_frameCoord hx
  refine (hcd_M.contMDiffAt (Qx.norm.isOpen_frameSet.mem_nhds hx₀)).congr_of_eventuallyEq ?_
  filter_upwards [Qx.norm.isOpen_frameSet.mem_nhds hx₀] with x hx
  rw [← spinToFrame_eq_toLp Qx hx,
    spinKernelInFrame_of_mem Qx Py _ (Qx.norm.chartToV_mem_frameCoord hx) hy]
  have hcongr : ∀ {x' : M} (hx' : x' ∈ Qx.norm.frameSet), x' = x →
      spinToFrame Qx hx (H s x y v_y) = spinFrameKernelCoord Qx Py hx' hy (H s x' y) w_y := by
    rintro x' hx' rfl
    exact spinFrameKernelCoord_comp_apply Qx Py hx' hy (H s x' y) v_y
  exact hcongr _ (Qx.norm.chartFromV_chartToV hx)

/-- Uniform-in-`z` continuity in `s` at `t₀ ∈ (0, T]` for `H s z y v_y`. -/
theorem IsRegularSpinKernelFamily.exists_uniform_cont_s {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) {T : ℝ} {m : ℕ}
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioc (0 : ℝ) T) (y : M) (v_y : SpinSpace P y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Set.Ioc (0 : ℝ) T, |s - t₀| < δ → ∀ z : M,
      spinNorm P z (H s z y v_y - H t₀ z y v_y) < ε := by
  obtain ⟨j, hj⟩ := C.normCover.exists_mem_support y
  let Py := C.patch j
  have hy : y ∈ Py.norm.frameSet :=
    Py.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet j hj)
  let w_y : SpinCoordSpace Fpos Fneg := spinToFrame Py hy v_y
  have hpatch : ∀ i : Fin C.numPatches, ∃ δ_i > 0,
      ∀ s ∈ Set.Ioc (0 : ℝ) T, |s - t₀| < δ_i → ∀ z ∈ tsupport (C.pou i),
        spinNorm P z (H s z y v_y - H t₀ z y v_y) < ε := fun i ↦ by
    let Qx := C.patch i
    let Kx : Set (EuclideanSpace ℝ (Fin (4 * (k + 1)))) :=
      Qx.norm.chartToV '' tsupport (C.pou i)
    have hKx : IsCompact Kx :=
      (C.normCover.isCompact_tsupport i).image_of_continuousOn
        (Qx.norm.contMDiffOn_chartToV.continuousOn.mono
          ((C.normCover.tsupport_subset_baseSet i).trans Qx.norm.baseSet_subset_frameSet))
    have hKx_sub : Kx ⊆ Qx.norm.frameCoord := by
      rintro _ ⟨z, hz, rfl⟩
      exact Qx.norm.chartToV_mem_frameCoord
        (Qx.norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet i hz))
    let f : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinCoordSpace Fpos Fneg :=
      fun p ↦ spinKernelInFrame Qx Py (H p.1) p.2 y w_y
    have hf_cont : ContinuousOn f (Set.Icc (t₀ / 2) T ×ˢ Kx) := by
      have h1 := (ContinuousLinearMap.apply ℝ (SpinCoordSpace Fpos Fneg) w_y).continuous
        |>.comp_continuousOn ((hH.continuousOn_joint Qx Py).comp
          (continuousOn_fst.prodMk (continuousOn_snd.prodMk continuousOn_const))
          (fun p (hp : p ∈ Set.Icc (t₀ / 2) T ×ˢ Kx) ↦
            ⟨⟨by linarith [hp.1.1, ht₀.1], hp.1.2⟩, hKx_sub hp.2,
              Py.norm.chartToV_mem_frameCoord hy⟩))
      exact h1.congr fun p _ ↦ by
        change spinKernelInFrame Qx Py (H p.1) p.2 y w_y =
          spinKernelInFrame Qx Py (H p.1) p.2 (Py.norm.chartFromV (Py.norm.chartToV y)) w_y
        rw [Py.norm.chartFromV_chartToV hy]
    have huc := (isCompact_Icc.prod hKx).uniformContinuousOn_of_continuous hf_cont
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ₁, hδ₁_pos, hδ₁_lt⟩ := huc ε hε
    refine ⟨min δ₁ (t₀ / 2), lt_min hδ₁_pos (by linarith [ht₀.1]),
      fun s hs hst z hz ↦ ?_⟩
    have hz_fr : z ∈ Qx.norm.frameSet :=
      Qx.norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet i hz)
    have hs_cc : s ∈ Set.Icc (t₀ / 2) T := by
      have habs : |s - t₀| < t₀ / 2 := hst.trans_le (min_le_right _ _)
      exact ⟨by linarith [(abs_lt.mp habs).1], hs.2⟩
    have ht₀_cc : t₀ ∈ Set.Icc (t₀ / 2) T := ⟨by linarith [ht₀.1], ht₀.2⟩
    have hdist : dist (s, Qx.norm.chartToV z) (t₀, Qx.norm.chartToV z) < δ₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg)]
      exact (Real.dist_eq s t₀ ▸ hst.trans_le (min_le_left _ _))
    have hlt := hδ₁_lt (s, Qx.norm.chartToV z) ⟨hs_cc, ⟨z, hz, rfl⟩⟩
      (t₀, Qx.norm.chartToV z) ⟨ht₀_cc, ⟨z, hz, rfl⟩⟩ hdist
    rw [dist_eq_norm] at hlt
    have hEq_f : ∀ r : ℝ, f (r, Qx.norm.chartToV z) =
        spinToFrame Qx hz_fr (H r z y v_y) := fun r ↦ by
      dsimp only [f]
      rw [spinKernelInFrame_of_mem Qx Py _ (Qx.norm.chartToV_mem_frameCoord hz_fr) hy]
      have hcongr : ∀ {x' : M} (hx' : x' ∈ Qx.norm.frameSet), x' = z →
          spinFrameKernelCoord Qx Py hx' hy (H r x' y) w_y =
          spinToFrame Qx hz_fr (H r z y v_y) := by
        rintro x' hx' rfl
        exact (spinFrameKernelCoord_comp_apply Qx Py hx' hy (H r x' y) v_y).symm
      exact hcongr _ (Qx.norm.chartFromV_chartToV hz_fr)
    rw [hEq_f s, hEq_f t₀, ← map_sub] at hlt
    rw [spinNorm_eq_norm, ← LinearIsometryEquiv.norm_map ((Qx.spinBasisAt hz_fr).repr)]
    exact hlt
  choose δ_i hδi_pos hδi_lt using hpatch
  by_cases hpos : 0 < C.numPatches
  · have hne : (Finset.univ : Finset (Fin C.numPatches)).Nonempty :=
      ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
    let δ : ℝ := Finset.univ.inf' hne δ_i
    refine ⟨δ, (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hδi_pos i, fun s hs hst z ↦ ?_⟩
    obtain ⟨i, hi⟩ := C.normCover.exists_mem_support z
    exact hδi_lt i s hs (hst.trans_le (Finset.inf'_le δ_i (Finset.mem_univ i))) z
      (subset_tsupport _ hi)
  · refine ⟨1, one_pos, fun _ _ _ z ↦ ?_⟩
    obtain ⟨i, _⟩ := C.normCover.exists_mem_support z
    exact False.elim (hpos (Nat.pos_of_ne_zero (Fin.pos i).ne'))

/-- The order-`N` spin parametrix remainder `spinParametrixRemainder C N` is `(T, m)`-regular
whenever `2 * (k + 1) ≤ N` and `m + 4 ≤ 2 * (N - 2 * (k + 1))`. -/
theorem isRegularSpinKernelFamily_spinParametrixRemainder {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {N m : ℕ} (hN : 2 * (k + 1) ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * (k + 1)))
    {T : ℝ} (hT : 0 < T) :
    IsRegularSpinKernelFamily hdim o S T m (spinParametrixRemainder C N) where
  contDiffOn_x := fun s hs Qx Py y hy ↦ by
    have hjoint := contDiffOn_spinKernelInFrame_spinParametrixRemainder_joint C N Qx Py
    have hEq : (fun u ↦ spinKernelInFrame Qx Py (spinParametrixRemainder C N s) u y) =
        fun u ↦ spinKernelInFrame Qx Py (spinParametrixRemainder C N s) u
          (Py.norm.chartFromV (Py.norm.chartToV y)) := by
      funext u; rw [Py.norm.chartFromV_chartToV hy]
    rw [hEq]
    exact (hjoint.comp (contDiffOn_const.prodMk (contDiffOn_id.prodMk contDiffOn_const))
      fun u hu ↦ ⟨hs.1, hu, Py.norm.chartToV_mem_frameCoord hy⟩).of_le (by simp)
  continuousOn_joint := fun Qx Py ↦
    (contDiffOn_spinKernelInFrame_spinParametrixRemainder_joint C N Qx Py).continuousOn.mono
      (Set.prod_mono Set.Ioc_subset_Ioi_self Subset.rfl)
  exists_bound := fun Qx Py {Kx} hKx hKx_sub ↦
    exists_bound_iteratedFDeriv_spinKernelInFrame_spinParametrixRemainder C hN hm hT Qx Py hKx
      hKx_sub

end RegularSpinFamily

/-! ### 4. Spatial composition `spinParametrix C N τ ∘_M H s` -/

section SpatialSpinParametrixComp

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

/-- Continuity of `z ↦ (A x z).comp (H s z y)` for `A` continuous in frames and `H` regular. -/
theorem continuous_spin_comp_regular_of_continuousOn {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) {T : ℝ} {m : ℕ}
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    {A : ∀ x y : M, SpinKernelFiber P x y}
    (hA_cont : ∀ i j : Fin C.numPatches,
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
          EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
        spinKernelInFrame (C.patch i) (C.patch j) A p.1 ((C.patch j).norm.chartFromV p.2))
        ((C.patch i).norm.frameCoord ×ˢ (C.patch j).norm.frameCoord))
    {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) T) (x y : M) :
    Continuous (fun z : M ↦ (A x z).comp (H s z y)) := by
  obtain ⟨ix, hix⟩ := C.normCover.exists_mem_support x
  obtain ⟨iy, hiy⟩ := C.normCover.exists_mem_support y
  let Qx := C.patch ix
  let Py := C.patch iy
  have hx : x ∈ Qx.norm.frameSet :=
    Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet ix hix)
  have hy : y ∈ Py.norm.frameSet :=
    Py.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet iy hiy)
  let back := spinFrameToKernelCLM Qx Py hx hy
  have hEq : (fun z : M ↦ (A x z).comp (H s z y)) =
      fun z ↦ back (spinFrameKernelCoord Qx Py hx hy ((A x z).comp (H s z y))) := funext fun z ↦
    (spinFrameToKernel_spinFrameKernelCoord Qx Py hx hy _).symm
  rw [hEq]
  refine back.continuous.comp (continuous_iff_continuousAt.mpr fun z₀ ↦ ?_)
  obtain ⟨iz, hiz⟩ := C.normCover.exists_mem_support z₀
  let Pz := C.patch iz
  have hz₀ : z₀ ∈ Pz.norm.frameSet :=
    Pz.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet iz hiz)
  have h1 : ContinuousOn (fun z ↦ spinKernelInFrame Qx Pz A (Qx.norm.chartToV x) z)
      Pz.norm.frameSet := by
    have hcomp : ContinuousOn
        (fun z ↦ spinKernelInFrame Qx Pz A (Qx.norm.chartToV x)
          (Pz.norm.chartFromV (Pz.norm.chartToV z)))
        Pz.norm.frameSet :=
      (hA_cont ix iz).comp (continuousOn_const.prodMk Pz.norm.contMDiffOn_chartToV.continuousOn)
        fun z hz ↦ ⟨Qx.norm.chartToV_mem_frameCoord hx, Pz.norm.chartToV_mem_frameCoord hz⟩
    exact hcomp.congr fun z hz ↦ by simp only [Pz.norm.chartFromV_chartToV hz]
  have h2 : ContinuousOn (fun z ↦ spinKernelInFrame Pz Py (H s) (Pz.norm.chartToV z) y)
      Pz.norm.frameSet := by
    have hcomp : ContinuousOn
        (fun z ↦ spinKernelInFrame Pz Py (H s) (Pz.norm.chartToV z)
          (Py.norm.chartFromV (Py.norm.chartToV y)))
        Pz.norm.frameSet :=
      (hH.continuousOn_joint Pz Py).comp
        (continuousOn_const.prodMk
          (Pz.norm.contMDiffOn_chartToV.continuousOn.prodMk continuousOn_const))
        fun z hz ↦ ⟨hs, Pz.norm.chartToV_mem_frameCoord hz,
          Py.norm.chartToV_mem_frameCoord hy⟩
    exact hcomp.congr fun z _ ↦ by simp only [Py.norm.chartFromV_chartToV hy]
  have hprod : ContinuousOn
      (fun z ↦ (spinKernelInFrame Qx Pz A (Qx.norm.chartToV x) z).comp
        (spinKernelInFrame Pz Py (H s) (Pz.norm.chartToV z) y)) Pz.norm.frameSet :=
    ((ContinuousLinearMap.compL ℝ (SpinCoordSpace Fpos Fneg) (SpinCoordSpace Fpos Fneg)
      (SpinCoordSpace Fpos Fneg)).continuous₂).comp_continuousOn (h1.prodMk h2)
  refine (hprod.continuousAt (Pz.norm.isOpen_frameSet.mem_nhds hz₀)).congr ?_
  filter_upwards [Pz.norm.isOpen_frameSet.mem_nhds hz₀] with z hz
  rw [spinKernelInFrame_of_mem Qx Pz A (Qx.norm.chartToV_mem_frameCoord hx) hz,
    spinKernelInFrame_of_mem Pz Py (H s) (Pz.norm.chartToV_mem_frameCoord hz) hy]
  have hcongr1 : ∀ {x' : M} (hx' : x' ∈ Qx.norm.frameSet), x' = x →
      spinFrameKernelCoord Qx Pz hx' hz (A x' z) = spinFrameKernelCoord Qx Pz hx hz (A x z) := by
    rintro _ _ rfl; rfl
  have hcongr2 : ∀ {z' : M} (hz' : z' ∈ Pz.norm.frameSet), z' = z →
      spinFrameKernelCoord Pz Py hz' hy (H s z' y) =
        spinFrameKernelCoord Pz Py hz hy (H s z y) := by
    rintro _ _ rfl; rfl
  rw [hcongr1 _ (Qx.norm.chartFromV_chartToV hx), hcongr2 _ (Pz.norm.chartFromV_chartToV hz),
    spinFrameKernelCoord_comp Qx Pz Py hx hz hy]

theorem integrable_spinParametrixTerm_comp_regular {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (i : Fin C.numPatches) (N : ℕ) {T : ℝ} {m : ℕ}
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    {τ s : ℝ} (hτ : 0 < τ) (hs : s ∈ Set.Ioc (0 : ℝ) T) (x y : M) :
    Integrable (fun z ↦ (spinParametrixTerm C i N τ x z).comp (H s z y))
      (riemannianVolume 𝓘(ℝ, E) M) := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  have hcont := continuous_spin_comp_regular_of_continuousOn C hH
    (A := spinParametrixTerm C i N τ) (fun a b ↦
      (contDiffOn_spinKernelInFrame_spinParametrixTerm_joint C i N
        (C.patch a) (C.patch b)).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨hτ, hp.1, hp.2⟩) hs x y
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integrable_spinParametrix_comp_regular {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (N : ℕ) {T : ℝ} {m : ℕ}
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    {τ s : ℝ} (hτ : 0 < τ) (hs : s ∈ Set.Ioc (0 : ℝ) T) (x y : M) :
    Integrable (fun z ↦ (spinParametrix C N τ x z).comp (H s z y))
      (riemannianVolume 𝓘(ℝ, E) M) := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  have hcont := continuous_spin_comp_regular_of_continuousOn C hH
    (A := spinParametrix C N τ) (fun a b ↦
      (contDiffOn_spinKernelInFrame_spinParametrix_joint C N
        (C.patch a) (C.patch b)).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨hτ, hp.1, hp.2⟩) hs x y
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integrable_spinRegular_comp_regular {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) {T : ℝ} {m₁ m₂ : ℕ}
    {H₁ H₂ : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH₁ : IsRegularSpinKernelFamily hdim o S T m₁ H₁)
    (hH₂ : IsRegularSpinKernelFamily hdim o S T m₂ H₂)
    {τ s : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) T) (hs : s ∈ Set.Ioc (0 : ℝ) T) (x y : M) :
    Integrable (fun z ↦ (H₁ τ x z).comp (H₂ s z y))
      (riemannianVolume 𝓘(ℝ, E) M) := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  have hcont := continuous_spin_comp_regular_of_continuousOn C hH₂ (A := H₁ τ) (fun a b ↦
    (hH₁.continuousOn_joint (C.patch a) (C.patch b)).comp
      (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨hτ, hp.1, hp.2⟩) hs x y
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Weighted partition-of-unity formula for `spinFrameKernelCoord` of a spatial composition. -/
theorem spinFrameKernelCoord_weighted_spatialKernelComp_eq_sum {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (Qx Py : SpinFramePatch hdim o P S)
    {A B : ∀ x y : M, SpinKernelFiber P x y}
    {u : EuclideanSpace ℝ (Fin (4 * (k + 1)))} {y : M}
    (hu : u ∈ Qx.norm.frameCoord) (hy : y ∈ Py.norm.frameSet)
    {w : M → ℝ} (hw_cont : Continuous w) (hw_bd : ∀ z, ‖w z‖ ≤ 1)
    (hint : Integrable (fun z ↦ (A (Qx.norm.chartFromV u) z).comp (B z y))
      (riemannianVolume 𝓘(ℝ, E) M)) :
    ∫ z, w z • spinFrameKernelCoord Qx Py (Qx.norm.chartFromV_mem_frameSet hu) hy
        ((A (Qx.norm.chartFromV u) z).comp (B z y)) ∂riemannianVolume 𝓘(ℝ, E) M =
      ∑ r : Fin C.numPatches,
        ∫ z, Set.indicator (C.patch r).norm.frameSet (fun z ↦
          (w z * C.pou r z) • (spinKernelInFrame Qx (C.patch r) A u z).comp
            (spinKernelInFrame (C.patch r) Py B ((C.patch r).norm.chartToV z) y)) z
          ∂riemannianVolume 𝓘(ℝ, E) M := by
  let L := spinFrameKernelCoordCLM Qx Py (Qx.norm.chartFromV_mem_frameSet hu) hy
  have hL_int : Integrable (fun z ↦ L ((A (Qx.norm.chartFromV u) z).comp (B z y)))
      (riemannianVolume 𝓘(ℝ, E) M) := L.integrable_comp hint
  have hterm_eq : ∀ (r : Fin C.numPatches) (z : M),
      Set.indicator (C.patch r).norm.frameSet (fun z ↦
          (w z * C.pou r z) • (spinKernelInFrame Qx (C.patch r) A u z).comp
            (spinKernelInFrame (C.patch r) Py B ((C.patch r).norm.chartToV z) y)) z =
      (w z * C.pou r z) • spinFrameKernelCoord Qx Py (Qx.norm.chartFromV_mem_frameSet hu) hy
        ((A (Qx.norm.chartFromV u) z).comp (B z y)) := fun r z ↦ by
    by_cases hz : z ∈ (C.patch r).norm.frameSet
    · rw [Set.indicator_of_mem hz,
        spinKernelInFrame_of_mem Qx (C.patch r) A hu hz,
        spinKernelInFrame_of_mem (C.patch r) Py B ((C.patch r).norm.chartToV_mem_frameCoord hz) hy]
      have hcongr : ∀ {z' : M} (hz' : z' ∈ (C.patch r).norm.frameSet), z' = z →
          spinFrameKernelCoord (C.patch r) Py hz' hy (B z' y) =
          spinFrameKernelCoord (C.patch r) Py hz hy (B z y) := by
        rintro _ _ rfl; rfl
      rw [hcongr _ ((C.patch r).norm.chartFromV_chartToV hz),
        spinFrameKernelCoord_comp Qx (C.patch r) Py (Qx.norm.chartFromV_mem_frameSet hu) hz hy]
    · have hp0 : C.pou r z = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦
          hz ((C.patch r).norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hmem))
      simp only [Set.indicator_of_notMem hz, hp0, mul_zero, zero_smul]
  have hpt : ∀ z : M,
      w z • spinFrameKernelCoord Qx Py (Qx.norm.chartFromV_mem_frameSet hu) hy
          ((A (Qx.norm.chartFromV u) z).comp (B z y)) =
      ∑ r : Fin C.numPatches,
        Set.indicator (C.patch r).norm.frameSet (fun z ↦
          (w z * C.pou r z) • (spinKernelInFrame Qx (C.patch r) A u z).comp
            (spinKernelInFrame (C.patch r) Py B ((C.patch r).norm.chartToV z) y)) z := fun z ↦ by
    have hpou : ∑ r : Fin C.numPatches, C.pou r z = 1 := C.normCover.sum_pou_eq_one z
    simp_rw [hterm_eq, ← Finset.sum_smul, ← Finset.mul_sum, hpou, mul_one]
  have hint_r : ∀ r : Fin C.numPatches,
      Integrable (fun z ↦ Set.indicator (C.patch r).norm.frameSet (fun z ↦
          (w z * C.pou r z) • (spinKernelInFrame Qx (C.patch r) A u z).comp
            (spinKernelInFrame (C.patch r) Py B ((C.patch r).norm.chartToV z) y)) z)
        (riemannianVolume 𝓘(ℝ, E) M) := fun r ↦ by
    simp_rw [hterm_eq]
    have hbd : ∀ z, ‖w z * C.pou r z‖ ≤ 1 := fun z ↦ by
      rw [norm_mul, Real.norm_of_nonneg (C.pou.nonneg r z)]
      have hp1 : C.pou r z ≤ 1 :=
        (Finset.single_le_sum (f := fun i ↦ C.pou i z)
          (fun i _ ↦ C.pou.nonneg i z) (Finset.mem_univ r)).trans_eq
            (C.normCover.sum_pou_eq_one z)
      exact (mul_le_of_le_one_left (C.pou.nonneg r z) (hw_bd z)).trans hp1
    refine hL_int.norm.mono'
      ((hw_cont.mul (C.pou r).2.continuous).aestronglyMeasurable.smul hL_int.aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hbd z)
  rw [show (fun z ↦ w z • spinFrameKernelCoord Qx Py (Qx.norm.chartFromV_mem_frameSet hu) hy
        ((A (Qx.norm.chartFromV u) z).comp (B z y))) =
      fun z ↦ ∑ r : Fin C.numPatches,
        Set.indicator (C.patch r).norm.frameSet (fun z ↦
          (w z * C.pou r z) • (spinKernelInFrame Qx (C.patch r) A u z).comp
            (spinKernelInFrame (C.patch r) Py B ((C.patch r).norm.chartToV z) y)) z from funext hpt]
  exact integral_finsetSum Finset.univ fun r _ ↦ hint_r r

/-- Partition-of-unity formula for `spinKernelInFrame Qx Py (spinSpatialKernelComp A B) u y`. -/
theorem spinKernelInFrame_spinSpatialKernelComp_eq_sum {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (Qx Py : SpinFramePatch hdim o P S)
    {A B : ∀ x y : M, SpinKernelFiber P x y}
    {u : EuclideanSpace ℝ (Fin (4 * (k + 1)))} {y : M}
    (hu : u ∈ Qx.norm.frameCoord) (hy : y ∈ Py.norm.frameSet)
    (hint : Integrable (fun z ↦ (A (Qx.norm.chartFromV u) z).comp (B z y))
      (riemannianVolume 𝓘(ℝ, E) M)) :
    spinKernelInFrame Qx Py (spinSpatialKernelComp A B) u y =
      ∑ r : Fin C.numPatches,
        ∫ z, Set.indicator (C.patch r).norm.frameSet (fun z ↦
          C.pou r z • (spinKernelInFrame Qx (C.patch r) A u z).comp
            (spinKernelInFrame (C.patch r) Py B ((C.patch r).norm.chartToV z) y)) z
          ∂riemannianVolume 𝓘(ℝ, E) M := by
  rw [spinKernelInFrame_of_mem Qx Py _ hu hy, spinSpatialKernelComp_def,
    spinFrameKernelCoord_integral Qx Py (Qx.norm.chartFromV_mem_frameSet hu) hy hint]
  have h := spinFrameKernelCoord_weighted_spatialKernelComp_eq_sum C Qx Py hu hy
    (w := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ by simp) hint
  simpa only [one_smul, one_mul] using h

end SpatialSpinParametrixComp

end IndexTheory

end
