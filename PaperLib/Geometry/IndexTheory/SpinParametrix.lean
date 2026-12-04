/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinCoord
public import PaperLib.Geometry.IndexTheory.GaussianDecay

/-!
# Global Heat Parametrix for Chiral Spinors

Constructs the global Minakshisundaram–Pleijel heat parametrix `spinParametrix C N` of arbitrary
order `N` on `SpinSpace P = Spos ×ᵇ Sneg` over a closed oriented smooth Riemannian
`4(k + 1)`-manifold `(M, g, o)`, defines its exact heat remainder `spinParametrixRemainder C N`,
establishes global `C^∞` smoothness, and proves the exact diagonal Berezin supertrace expansion
`tr_ℝ(γ ∘ k_N(t, x, x)) = 2 * aHatDensity(x) + O(t)` for `2 * (k + 1) ≤ N`.
-/

@[expose] public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators Nat

open TauCeti

namespace IndexTheory

open PaperLib.Geometry.IndexTheory (SpinSpace spinGrading spinGrading_apply spinCov
  isMetricCompatible_spinCov)

section SpinParametrixSection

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

/-! ### 1. Complex-linear radial parallel transport and coordinate bridge -/

/-- Radial parallel transport on `SpinSpace P` packaged as a `ℂ`-linear continuous map. -/
def spinParallelCLM (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (y : M) (v : TangentSpace 𝓘(ℝ, E) y)
    (hcover : HasRadialFrameCover 𝓘(ℝ, E) (Fpos × Fneg) (SpinSpace P) y v) :
    SpinKernelFiber P (riemannianExp 𝓘(ℝ, E) M y v) y where
  toFun := spinParallel P S y v
  map_add' := (spinParallel P S y v).map_add
  map_smul' c w := by
    change spinParallel P S y v (c • w) = c • spinParallel P S y v w
    exact spinParallel_complex_smul P S hcover c w
  cont := (spinParallel P S y v).continuous

@[simp]
theorem spinParallelCLM_apply (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (y : M) (v : TangentSpace 𝓘(ℝ, E) y)
    (hcover : HasRadialFrameCover 𝓘(ℝ, E) (Fpos × Fneg) (SpinSpace P) y v)
    (w : SpinSpace P y) :
    spinParallelCLM P S y v hcover w = spinParallel P S y v w :=
  rfl

theorem spinParallelCLM_zero_apply (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (y : M) (hcover : HasRadialFrameCover 𝓘(ℝ, E) (Fpos × Fneg) (SpinSpace P) y 0)
    (w : SpinSpace P y) :
    HEq (spinParallelCLM P S y 0 hcover w) w := by
  rw [spinParallelCLM_apply, spinParallel_def]
  exact heq_radialParallelBundle_zero (spinCov P S) (isMetricCompatible_spinCov P S) y w

lemma frameBasis_repr_symm_mem_ball {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Q : SpinFramePatch hdim o P S) {y : M}
    (hy_fr : y ∈ Q.norm.frameSet) {ξ : EuclideanSpace ℝ (Fin (4 * (k + 1)))}
    (hξ : ξ ∈ Metric.ball 0 Q.norm.radius) :
    (Q.norm.frameBasisAt hy_fr).repr.symm ξ ∈
      Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) Q.norm.radius := by
  rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
  simpa [Metric.mem_ball, dist_zero_right] using hξ

theorem spinFrameKernelCoord_zero {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Qx Py : SpinFramePatch hdim o P S) {x y : M}
    (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet) :
    spinFrameKernelCoord Qx Py hx hy 0 = 0 := by
  ext w; simp [spinFrameKernelCoord_def]

theorem spinFrameKernelCoord_add {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Qx Py : SpinFramePatch hdim o P S) {x y : M}
    (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet)
    (A B : SpinKernelFiber P x y) :
    spinFrameKernelCoord Qx Py hx hy (A + B) =
      spinFrameKernelCoord Qx Py hx hy A + spinFrameKernelCoord Qx Py hx hy B := by
  ext w; simp [spinFrameKernelCoord_def]

theorem spinFrameKernelCoord_sub {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Qx Py : SpinFramePatch hdim o P S) {x y : M}
    (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet)
    (A B : SpinKernelFiber P x y) :
    spinFrameKernelCoord Qx Py hx hy (A - B) =
      spinFrameKernelCoord Qx Py hx hy A - spinFrameKernelCoord Qx Py hx hy B := by
  ext w; simp [spinFrameKernelCoord_def]

theorem spinFrameKernelCoord_smul {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Qx Py : SpinFramePatch hdim o P S) {x y : M}
    (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet) (c : ℝ)
    (A : SpinKernelFiber P x y) :
    spinFrameKernelCoord Qx Py hx hy (c • A) = c • spinFrameKernelCoord Qx Py hx hy A := by
  ext w; simp [spinFrameKernelCoord_def]

theorem spinFrameKernelCoord_sum {ι : Type*} (s : Finset ι) {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Qx Py : SpinFramePatch hdim o P S) {x y : M}
    (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet)
    (F : ι → SpinKernelFiber P x y) :
    spinFrameKernelCoord Qx Py hx hy (∑ i ∈ s, F i) =
      ∑ i ∈ s, spinFrameKernelCoord Qx Py hx hy (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [spinFrameKernelCoord_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, spinFrameKernelCoord_add, ih]

theorem spinToFrame_apply_spinFrame {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) {x : M} (hx : x ∈ Q.norm.frameSet)
    (a : Fin (Module.finrank ℝ (Fpos × Fneg))) :
    spinToFrame Q hx (Q.spinFrame a x) = EuclideanSpace.single a (1 : ℝ) := by
  ext b
  change (Q.spinBasisAt hx).repr (Q.spinFrame a x) b = (EuclideanSpace.single a (1 : ℝ)).ofLp b
  rw [OrthonormalBasis.repr_apply_apply, ← Q.spinBasisAt_apply hx a,
    orthonormal_iff_ite.mp (Q.spinBasisAt hx).orthonormal b a]
  simp [EuclideanSpace.single, eq_comm]

theorem frameToSpin_single {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) {x : M} (hx : x ∈ Q.norm.frameSet)
    (a : Fin (Module.finrank ℝ (Fpos × Fneg))) :
    frameToSpin Q hx (EuclideanSpace.single a (1 : ℝ)) = Q.spinFrame a x := by
  have h1 := congrArg (frameToSpin Q hx) (spinToFrame_apply_spinFrame Q hx a)
  change frameToSpin Q hx (spinToFrame Q hx (Q.spinFrame a x)) = _ at h1
  have hinv : frameToSpin Q hx (spinToFrame Q hx (Q.spinFrame a x)) = Q.spinFrame a x :=
    (Q.spinBasisAt hx).repr.symm_apply_apply _
  rw [hinv] at h1
  exact h1.symm

theorem spinToFrame_comp_frameToSpin {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q₁ Q₂ : SpinFramePatch hdim o P S) {x : M}
    (hx₁ : x ∈ Q₁.norm.frameSet) (hx₂ : x ∈ Q₂.norm.frameSet) :
    (spinToFrame Q₁ hx₁).comp (frameToSpin Q₂ hx₂) =
      spinMatToCLM (fun b a ↦ ⟪Q₁.spinFrame b x, Q₂.spinFrame a x⟫_ℝ) := by
  ext v b
  rw [ContinuousLinearMap.comp_apply]
  change (Q₁.spinBasisAt hx₁).repr (frameToSpin Q₂ hx₂ v) b =
    (spinMatToCLM (Matrix.of fun b a ↦ ⟪Q₁.spinFrame b x, Q₂.spinFrame a x⟫_ℝ) v) b
  rw [spinMatToCLM_apply_coord]
  have hrep : frameToSpin Q₂ hx₂ v = ∑ a, v a • Q₂.spinFrame a x := by
    change (Q₂.spinBasisAt hx₂).repr.symm v = _
    apply (Q₂.spinBasisAt hx₂).repr.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext r
    rw [OrthonormalBasis.repr_apply_apply, Q₂.spinBasisAt_apply hx₂ r, inner_sum]
    simp_rw [real_inner_smul_right, ← Q₂.spinBasisAt_apply hx₂,
      orthonormal_iff_ite.mp (Q₂.spinBasisAt hx₂).orthonormal, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hrep, OrthonormalBasis.repr_apply_apply, Q₁.spinBasisAt_apply hx₁ b, inner_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [real_inner_smul_right, Matrix.of_apply, mul_comm]

theorem spinFrameKernelCoord_change {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Qx Py Q : SpinFramePatch hdim o P S) {x y : M}
    (hxQx : x ∈ Qx.norm.frameSet) (hyPy : y ∈ Py.norm.frameSet)
    (hxQ : x ∈ Q.norm.frameSet) (hyQ : y ∈ Q.norm.frameSet)
    (A : SpinKernelFiber P x y) :
    spinFrameKernelCoord Qx Py hxQx hyPy A =
      (spinMatToCLM (fun b a ↦ ⟪Qx.spinFrame b x, Q.spinFrame a x⟫_ℝ)).comp
        ((spinFrameKernelCoord Q Q hxQ hyQ A).comp
          (spinMatToCLM (fun b a ↦ ⟪Q.spinFrame b y, Py.spinFrame a y⟫_ℝ))) := by
  have hid1 : ∀ u, frameToSpin Q hxQ (spinToFrame Q hxQ u) = u :=
    (Q.spinBasisAt hxQ).repr.symm_apply_apply
  have hid2 : ∀ u, frameToSpin Q hyQ (spinToFrame Q hyQ u) = u :=
    (Q.spinBasisAt hyQ).repr.symm_apply_apply
  rw [← spinToFrame_comp_frameToSpin Qx Q hxQx hxQ,
    ← spinToFrame_comp_frameToSpin Q Py hyQ hyPy]
  ext w b
  simp [spinFrameKernelCoord_def, hid1, hid2]

theorem spinMatToCLM_spinRadialMat_comp {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Q : SpinFramePatch hdim o P S)
    {y : M} (hy : y ∈ Q.norm.baseSet)
    {ξ : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hξ : ξ ∈ Metric.ball 0 Q.norm.radius)
    (A : SpinKernelFiber P y y) :
    let hy_fr := Q.norm.baseSet_subset_frameSet hy
    let v := (Q.norm.frameBasisAt hy_fr).repr.symm ξ
    let hv : v ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) Q.norm.radius :=
      frameBasis_repr_symm_mem_ball Q hy_fr hξ
    let x := riemannianExp 𝓘(ℝ, E) M y v
    let hx_fr : x ∈ Q.norm.frameSet := Q.norm.exp_mapsTo y hy v hv
    (spinMatToCLM (Q.spinRadialMat (Q.norm.chartToV y, ξ))).comp
        (spinFrameKernelCoord Q Q hy_fr hy_fr A) =
      spinFrameKernelCoord Q Q hx_fr hy_fr
        ((spinParallelCLM P S y v (Q.hasRadialFrameCover hy hv)).comp A) := by
  intro hy_fr v hv x hx_fr
  ext w : 1
  rw [ContinuousLinearMap.comp_apply, spinFrameKernelCoord_def, spinFrameKernelCoord_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  let s : SpinSpace P y := A (frameToSpin Q hy_fr w)
  change spinMatToCLM (Q.spinRadialMat (Q.norm.chartToV y, ξ)) (spinToFrame Q hy_fr s) =
    spinToFrame Q hx_fr (spinParallel P S y v s)
  have hrep := (Q.spinBasisAt hy_fr).sum_repr' s
  have hs : s = ∑ a, ⟪Q.spinFrame a y, s⟫_ℝ • Q.spinFrame a y := by
    refine hrep.symm.trans (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [Q.spinBasisAt_apply hy_fr a]
  rw [hs, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, map_smul, map_smul, map_smul]
  congr 1
  rw [spinToFrame_apply_spinFrame Q hy_fr a, spinMatToCLM_apply_single,
    Q.spinParallel_eq_sum hy hξ a, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, spinToFrame_apply_spinFrame Q hx_fr]

/-! ### 2. Global spin heat parametrix and diagonal Berezin supertrace -/

/-- Local polynomial-in-`t` spin transport sum cut off radially by `C.cutoff i`. -/
def localSpinParametrixPoly {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches) (N : ℕ)
    (t : ℝ)
    (p : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1)))) :
    SpinEndCoord Fpos Fneg :=
  C.cutoff i p.2 • ∑ m ∈ Finset.range (N + 1),
    (t ^ m) • (C.patch i).spinTransportCoeffCoord m p

/-- Full local endomorphism in the `(C.patch i).spinFrame` bases at `(x, y)`. -/
def localSpinParametrixFrameEnd {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches) (N : ℕ)
    (t : ℝ)
    (p : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1)))) :
    SpinEndCoord Fpos Fneg :=
  let Q := C.patch i
  (((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹ * scaledGaussian (4 * (k + 1)) t p.2 *
      (Real.sqrt (Q.norm.jacobianCoord p))⁻¹) •
    ((spinMatToCLM (Q.spinRadialMat p)).comp (localSpinParametrixPoly C i N t p))

/-- The `i`-th local piece of the order-`N` spin heat parametrix. -/
def spinParametrixTerm {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches) (N : ℕ)
    (t : ℝ) (x y : M) : SpinKernelFiber P x y :=
  @dite _ ((y, x) ∈ (C.patch i).norm.dom) (Classical.propDecidable _)
    (fun h ↦
      let Q := C.patch i
      let hy : y ∈ Q.norm.baseSet := ((Q.norm.mem_dom_iff (y, x)).mp h).1
      let hx : x ∈ Q.norm.frameSet := Q.norm.snd_mem_frameSet_of_mem_dom h
      (C.pou i y) • spinFrameToKernel Q Q hx (Q.norm.baseSet_subset_frameSet hy)
        (localSpinParametrixFrameEnd C i N t (Q.norm.chartToV y, Q.norm.logMap (y, x))))
    (fun _ ↦ 0)

/-- Global order-`N` Minakshisundaram–Pleijel spin heat parametrix. -/
def spinParametrix {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) (t : ℝ) (x y : M) : SpinKernelFiber P x y :=
  ∑ i : Fin C.numPatches, spinParametrixTerm C i N t x y

theorem localSpinParametrixPoly_def {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches) (N : ℕ)
    (t : ℝ)
    (p : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1)))) :
    localSpinParametrixPoly C i N t p =
      C.cutoff i p.2 • ∑ m ∈ Finset.range (N + 1),
        (t ^ m) • (C.patch i).spinTransportCoeffCoord m p :=
  rfl

theorem localSpinParametrixFrameEnd_def {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (i : Fin C.numPatches) (N : ℕ) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1)))) :
    localSpinParametrixFrameEnd C i N t p =
      (((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹ * scaledGaussian (4 * (k + 1)) t p.2 *
          (Real.sqrt ((C.patch i).norm.jacobianCoord p))⁻¹) •
        ((spinMatToCLM ((C.patch i).spinRadialMat p)).comp
          (localSpinParametrixPoly C i N t p)) :=
  rfl

theorem spinParametrixTerm_of_mem_dom {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches) (N : ℕ)
    (t : ℝ) {x y : M} (h : (y, x) ∈ (C.patch i).norm.dom) :
    spinParametrixTerm C i N t x y =
      (C.pou i y) • spinFrameToKernel (C.patch i) (C.patch i)
        ((C.patch i).norm.snd_mem_frameSet_of_mem_dom h)
        ((C.patch i).norm.baseSet_subset_frameSet (((C.patch i).norm.mem_dom_iff (y, x)).mp h).1)
        (localSpinParametrixFrameEnd C i N t
          ((C.patch i).norm.chartToV y, (C.patch i).norm.logMap (y, x))) := by
  classical
  unfold spinParametrixTerm; split_ifs; rfl

theorem spinParametrix_def {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) (t : ℝ) (x y : M) :
    spinParametrix C N t x y = ∑ i : Fin C.numPatches, spinParametrixTerm C i N t x y :=
  rfl

theorem spinParametrixTerm_eq_zero_of_not_mem_paramSupport {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches)
    (N : ℕ) (t : ℝ) {x y : M} (hnot : (x, y) ∉ C.normCover.paramSupport i) :
    spinParametrixTerm C i N t x y = 0 := by
  classical
  unfold spinParametrixTerm
  split_ifs with hdom
  · have hcz := C.normCover.cutoff_eq_zero_of_not_mem_paramSupport i hnot hdom
    rcases mul_eq_zero.mp hcz with h1 | h2
    · have h1' : C.pou i y = 0 := h1
      simp [h1']
    · have h2' : C.cutoff i ((C.patch i).norm.logMap (y, x)) = 0 := h2
      have h0 : localSpinParametrixFrameEnd C i N t
          ((C.patch i).norm.chartToV y, (C.patch i).norm.logMap (y, x)) = 0 := by
        simp [localSpinParametrixFrameEnd, localSpinParametrixPoly, h2']
      dsimp only
      rw [h0]
      ext w
      simp [spinFrameToKernel_def]
  · rfl

theorem localSpinParametrixFrameEnd_eq_coord {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches)
    (N : ℕ) {t : ℝ} (ht : 0 < t) {y : M} (hy : y ∈ (C.patch i).norm.baseSet)
    {ξ : EuclideanSpace ℝ (Fin (4 * (k + 1)))}
    (hξ : ξ ∈ Metric.ball 0 (C.patch i).norm.radius) :
    let Q := C.patch i
    let hy_fr := Q.norm.baseSet_subset_frameSet hy
    let e_y := Q.norm.frameBasisAt hy_fr
    let v := e_y.repr.symm ξ
    let hv : v ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) Q.norm.radius :=
      frameBasis_repr_symm_mem_ball Q hy_fr hξ
    let x := riemannianExp 𝓘(ℝ, E) M y v
    let hx_fr : x ∈ Q.norm.frameSet := Q.norm.exp_mapsTo y hy v hv
    let h := Q.norm.normalDomain y hy
    let hcov_ball := fun w hw ↦ Q.hasRadialFrameCover (v := w) hy hw
    let U := Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) Q.norm.radius
    localSpinParametrixFrameEnd C i N t (Q.norm.chartToV y, ξ) =
      spinFrameKernelCoord Q Q hx_fr hy_fr
        ((normalHeatGaussian (k + 1) y U t x * normalVolInvSqrt y U e_y x) •
          ((spinParallelCLM P S y v (Q.hasRadialFrameCover hy hv)).comp
            (C.cutoff i ξ • ∑ m ∈ Finset.range (N + 1),
              (t ^ m) • spinTransportCoeff P S h hcov_ball e_y m v))) := by
  intro Q hy_fr e_y v hv x hx_fr h hcov_ball U
  have hv_mem : v ∈ U := hv
  have hrlog : riemannianLog 𝓘(ℝ, E) M y U x = v := h.riemannianLog_riemannianExp hv_mem
  have hdist : normalDistSq y U x = ‖ξ‖ ^ 2 := by
    rw [normalDistSq_def, hrlog, ← LinearIsometryEquiv.norm_map e_y.repr v]
    simp [v]
  have hgauss : ((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹ * scaledGaussian (4 * (k + 1)) t ξ =
      normalHeatGaussian (k + 1) y U t x := by
    rw [normalHeatGaussian_def, scaledGaussian_eq_exp (4 * (k + 1)) ht ξ, hdist]
  have hjac : Q.norm.jacobianCoord (Q.norm.chartToV y, ξ) = normalVolDensity y U e_y x := by
    rw [Q.norm.jacobianCoord_eq hy hξ, normalVolDensity_def, hrlog]
  have hvol : (Real.sqrt (Q.norm.jacobianCoord (Q.norm.chartToV y, ξ)))⁻¹ =
      normalVolInvSqrt y U e_y x := by
    rw [hjac, normalVolInvSqrt_def]
  have hpoly : localSpinParametrixPoly C i N t (Q.norm.chartToV y, ξ) =
      spinFrameKernelCoord Q Q hy_fr hy_fr
        (C.cutoff i ξ • ∑ m ∈ Finset.range (N + 1),
          (t ^ m) • spinTransportCoeff P S h hcov_ball e_y m v) := by
    rw [localSpinParametrixPoly_def, spinFrameKernelCoord_smul, spinFrameKernelCoord_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [spinFrameKernelCoord_smul, Q.spinTransportCoeffCoord_eq m hy hξ]
  rw [localSpinParametrixFrameEnd_def, hgauss, hvol, hpoly,
    spinMatToCLM_spinRadialMat_comp Q hy hξ, spinFrameKernelCoord_smul]

theorem spinParametrixTerm_eq_radial {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches) (N : ℕ)
    {t : ℝ} (ht : 0 < t) {x y : M} (hdom : (y, x) ∈ (C.patch i).norm.dom) :
    let Q := C.patch i
    let hy : y ∈ Q.norm.baseSet := ((Q.norm.mem_dom_iff (y, x)).mp hdom).1
    let h := Q.norm.normalDomain y hy
    let hcov_ball := fun w hw ↦ Q.hasRadialFrameCover (v := w) hy hw
    let e_y := Q.norm.frameBasisAt (Q.norm.baseSet_subset_frameSet hy)
    let U := Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) Q.norm.radius
    let v := riemannianLog 𝓘(ℝ, E) M y U x
    let hv : v ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) Q.norm.radius :=
      riemannianLog_mem (by
        rcases ((Q.norm.mem_dom_iff (y, x)).mp hdom).2 with ⟨v₀, hv₀, hxv⟩
        exact ⟨v₀, hv₀, hxv⟩)
    HEq (spinParametrixTerm C i N t x y)
      ((C.pou i y * normalHeatGaussian (k + 1) y U t x * normalVolInvSqrt y U e_y x) •
        ((spinParallelCLM P S y v (Q.hasRadialFrameCover hy hv)).comp
          (C.cutoff i (Q.norm.logMap (y, x)) • ∑ m ∈ Finset.range (N + 1),
            (t ^ m) • spinTransportCoeff P S h hcov_ball e_y m v))) := by
  intro Q hy h hcov_ball e_y U v hv
  rcases ((Q.norm.mem_dom_iff (y, x)).mp hdom).2 with ⟨v₀, hv₀, hxv⟩
  change riemannianExp 𝓘(ℝ, E) M y v₀ = x at hxv
  let ξ := e_y.repr v₀
  have hξ : ξ ∈ Metric.ball 0 Q.norm.radius := by
    rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
    simpa [U, Metric.mem_ball, dist_zero_right] using hv₀
  have hlog : Q.norm.logMap (y, x) = ξ := by
    rw [← hxv, Q.norm.logMap_eq y hy v₀ hv₀, frameOrthonormalBasis_eq_frameBasisAt Q.norm]
  have hv_eq : v = v₀ := by
    dsimp only [v]; rw [← hxv]; exact h.riemannianLog_riemannianExp hv₀
  have hv_symm : e_y.repr.symm ξ = v₀ := LinearIsometryEquiv.symm_apply_apply e_y.repr v₀
  rw [spinParametrixTerm_of_mem_dom C i N t hdom, hlog,
    localSpinParametrixFrameEnd_eq_coord C i N ht hy hξ]
  have hcast : ∀ {z₀ z₁ z₂ : M} (_hz01 : z₀ = z₁) (_hz12 : z₁ = z₂)
      (hx₀ : z₀ ∈ Q.norm.frameSet) (hx₂ : z₂ ∈ Q.norm.frameSet)
      (A₁ : SpinKernelFiber P z₁ y) (A₂ : SpinKernelFiber P z₂ y),
      HEq A₁ A₂ →
      HEq
        ((C.pou i y) • spinFrameToKernel Q Q hx₀ (Q.norm.baseSet_subset_frameSet hy)
          (spinFrameKernelCoord Q Q hx₂ (Q.norm.baseSet_subset_frameSet hy) A₂))
        ((C.pou i y) • A₁) := by
    rintro _ _ _ rfl rfl _ _ _ _ hA0
    rw [eq_of_heq hA0, spinFrameToKernel_spinFrameKernelCoord]
  have hEq_pt : ∀ (w₁ w₂ : TangentSpace 𝓘(ℝ, E) y)
      (hw₁ : w₁ ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) Q.norm.radius)
      (hw₂ : w₂ ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) Q.norm.radius),
      w₁ = w₂ →
      HEq
        ((normalHeatGaussian (k + 1) y U t (riemannianExp 𝓘(ℝ, E) M y w₁) *
            normalVolInvSqrt y U e_y (riemannianExp 𝓘(ℝ, E) M y w₁)) •
          ((spinParallelCLM P S y w₁ (Q.hasRadialFrameCover hy hw₁)).comp
            (C.cutoff i ξ • ∑ m ∈ Finset.range (N + 1),
              (t ^ m) • spinTransportCoeff P S h hcov_ball e_y m w₁)))
        ((normalHeatGaussian (k + 1) y U t (riemannianExp 𝓘(ℝ, E) M y w₂) *
            normalVolInvSqrt y U e_y (riemannianExp 𝓘(ℝ, E) M y w₂)) •
          ((spinParallelCLM P S y w₂ (Q.hasRadialFrameCover hy hw₂)).comp
            (C.cutoff i ξ • ∑ m ∈ Finset.range (N + 1),
              (t ^ m) • spinTransportCoeff P S h hcov_ball e_y m w₂))) := by
    rintro _ _ hw₁ hw₂ rfl
    exact HEq.rfl
  have hξ_mem : e_y.repr.symm ξ ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) Q.norm.radius := by
    rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
    simpa [Metric.mem_ball, dist_zero_right] using hξ
  have hA := hEq_pt v (e_y.repr.symm ξ) hv hξ_mem (hv_eq.trans hv_symm.symm)
  have hx_eq : riemannianExp 𝓘(ℝ, E) M y v = x := by rw [hv_eq, hxv]
  have hfin := hcast hx_eq.symm
    (congrArg (riemannianExp 𝓘(ℝ, E) M y) (hv_eq.trans hv_symm.symm))
    (Q.norm.snd_mem_frameSet_of_mem_dom hdom) (Q.norm.exp_mapsTo y hy _ hξ_mem) _ _ hA
  refine hfin.trans ?_
  have hg_eq : normalHeatGaussian (k + 1) y U t (riemannianExp 𝓘(ℝ, E) M y v) =
      normalHeatGaussian (k + 1) y U t x := congrArg _ hx_eq
  have hv_eq' : normalVolInvSqrt y U e_y (riemannianExp 𝓘(ℝ, E) M y v) =
      normalVolInvSqrt y U e_y x := congrArg _ hx_eq
  rw [hg_eq, hv_eq', smul_smul, mul_assoc]

theorem spinParametrixTerm_diag {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches) (N : ℕ)
    {t : ℝ} (_ht : 0 < t) (x : M) :
    spinParametrixTerm C i N t x x =
      @dite _ (x ∈ (C.patch i).norm.baseSet) (Classical.propDecidable _)
        (fun hx ↦
          let Q := C.patch i
          let h := Q.norm.normalDomain x hx
          let hcov_ball := fun w hw ↦ Q.hasRadialFrameCover (v := w) hx hw
          let e_x := Q.norm.frameBasisAt (Q.norm.baseSet_subset_frameSet hx)
          (C.pou i x * ((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹) •
            ∑ m ∈ Finset.range (N + 1),
              (t ^ m) • spinTransportCoeff P S h hcov_ball e_x m 0)
        (fun _ ↦ 0) := by
  classical
  split_ifs with hx
  · let Q := C.patch i
    let h := Q.norm.normalDomain x hx
    let hcov_ball := fun w hw ↦ Q.hasRadialFrameCover (v := w) hx hw
    let e_x := Q.norm.frameBasisAt (Q.norm.baseSet_subset_frameSet hx)
    have hdom : (x, x) ∈ Q.norm.dom := by
      rw [Q.norm.mem_dom_iff]
      exact ⟨hx, 0, Metric.mem_ball_self Q.norm.radius_pos, riemannianExp_zero x⟩
    have h0 : (0 : EuclideanSpace ℝ (Fin (4 * (k + 1)))) ∈ Metric.ball 0 Q.norm.radius :=
      Metric.mem_ball_self Q.norm.radius_pos
    have hcut : C.cutoff i 0 = 1 :=
      (C.cutoff i).one_of_mem_closedBall (Metric.mem_closedBall_self (C.cutoff i).rIn_pos.le)
    have hrad : Q.spinRadialMat (Q.norm.chartToV x, 0) =
        fun b a ↦ if b = a then (1 : ℝ) else 0 := by
      funext b a
      have hm := Q.spinRadialMat_eq x hx 0 h0 b a
      dsimp only at hm
      rw [map_zero] at hm
      have hheq := heq_radialParallelBundle_zero (spinCov P S) (isMetricCompatible_spinCov P S)
        x (Q.spinFrame a x)
      have hq : riemannianExp 𝓘(ℝ, E) M x (0 : TangentSpace 𝓘(ℝ, E) x) = x :=
        riemannianExp_zero x
      have hinner : ⟪Q.spinFrame b (riemannianExp 𝓘(ℝ, E) M x 0),
          spinParallel P S x 0 (Q.spinFrame a x)⟫_ℝ =
          ⟪Q.spinFrame b x, Q.spinFrame a x⟫_ℝ := by
        have hstep : ∀ (z : M) (hz : z = x) (w : SpinSpace P z), HEq w (Q.spinFrame a x) →
            ⟪Q.spinFrame b z, w⟫_ℝ = ⟪Q.spinFrame b x, Q.spinFrame a x⟫_ℝ := by
          rintro _ rfl _ hw
          rw [eq_of_heq hw]
        exact hstep _ hq _ hheq
      rw [hm, hinner, ← Q.spinBasisAt_apply (Q.norm.baseSet_subset_frameSet hx) b,
        ← Q.spinBasisAt_apply (Q.norm.baseSet_subset_frameSet hx) a]
      exact orthonormal_iff_ite.mp (Q.spinBasisAt (Q.norm.baseSet_subset_frameSet hx)).orthonormal
        b a
    have hmat_one : spinMatToCLM (Q.spinRadialMat (Q.norm.chartToV x, 0)) =
        ContinuousLinearMap.id ℝ (SpinCoordSpace Fpos Fneg) := by
      ext v b
      rw [ContinuousLinearMap.id_apply, spinMatToCLM_apply_coord, hrad]
      simp
    have hpoly : localSpinParametrixPoly C i N t (Q.norm.chartToV x, 0) =
        spinFrameKernelCoord Q Q (Q.norm.baseSet_subset_frameSet hx)
          (Q.norm.baseSet_subset_frameSet hx)
          (∑ m ∈ Finset.range (N + 1),
            (t ^ m) • spinTransportCoeff P S h hcov_ball e_x m 0) := by
      rw [localSpinParametrixPoly_def, hcut, one_smul, spinFrameKernelCoord_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [spinFrameKernelCoord_smul]
      congr 1
      have hEq := Q.spinTransportCoeffCoord_eq m hx h0
      simpa only [map_zero] using hEq
    rw [spinParametrixTerm_of_mem_dom C i N t hdom, Q.norm.logMap_self hx,
      localSpinParametrixFrameEnd_def, scaledGaussian_zero, Q.norm.jacobianCoord_zero hx,
      Real.sqrt_one, inv_one, mul_one, mul_one, hmat_one, ContinuousLinearMap.id_comp, hpoly]
    change (C.pou i x) • spinFrameToKernel Q Q _ _
        (((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹ •
          spinFrameKernelCoord Q Q _ _ _) =
      (C.pou i x * ((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹) •
        ∑ m ∈ Finset.range (N + 1), (t ^ m) • spinTransportCoeff P S h hcov_ball e_x m 0
    rw [← spinFrameKernelCoord_smul, spinFrameToKernel_spinFrameKernelCoord, smul_smul]
  · unfold spinParametrixTerm
    exact dite_eq_right_iff.mpr fun hdom ↦
      False.elim (hx (((C.patch i).norm.mem_dom_iff (x, x)).mp hdom).1)

private theorem spinKernelTrace_comp_sum {ι : Type*} (s : Finset ι)
    (P : SpinHermitianPair hD) (x : M) (B : SpinKernelFiber P x x)
    (f : ι → SpinKernelFiber P x x) :
    spinKernelTrace P (B.comp (∑ i ∈ s, f i)) =
      ∑ i ∈ s, spinKernelTrace P (B.comp (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : B.comp (0 : SpinKernelFiber P x x) = 0 := by ext w; simp
    simp only [Finset.sum_empty, h0, spinKernelTrace_zero]
  | insert a s ha ih =>
    have hadd : B.comp (f a + ∑ i ∈ s, f i) = B.comp (f a) + B.comp (∑ i ∈ s, f i) := by
      ext w; simp
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, spinKernelTrace_add, ih]

private theorem spinGrading_eq_spinChirality (P : SpinHermitianPair hD) (x : M) :
    spinGrading P x = spinChirality hD x := by
  ext s
  rcases s with ⟨v1, v2⟩
  rfl

/-- Exact real supertrace `tr_ℝ(γ ∘ k_N(t, x, x))` at `x : M` for `2 * (k + 1) ≤ N`. -/
theorem spinKernelTrace_spinGrading_spinParametrix_diag {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {N : ℕ} (hN : 2 * (k + 1) ≤ N) {t : ℝ} (ht : 0 < t) (x : M) :
    spinKernelTrace P ((spinGrading P x).comp (spinParametrix C N t x x)) =
      2 * aHatDensity 𝓘(ℝ, E) M (k + 1) hdim o x +
        ∑ i : Fin C.numPatches,
          @dite _ (x ∈ (C.patch i).norm.baseSet) (Classical.propDecidable _)
            (fun hx ↦
              let Q := C.patch i
              let h := Q.norm.normalDomain x hx
              let hcov_ball := fun w hw ↦ Q.hasRadialFrameCover (v := w) hx hw
              let e_x := Q.norm.frameBasisAt (Q.norm.baseSet_subset_frameSet hx)
              C.pou i x * ((4 * Real.pi) ^ (2 * (k + 1)))⁻¹ *
                ∑ m ∈ (Finset.range (N + 1)).filter (2 * (k + 1) < ·),
                  t ^ (m - 2 * (k + 1)) * spinKernelTrace P ((spinGrading P x).comp
                    (spinTransportCoeff P S h hcov_ball e_x m 0)))
            (fun _ ↦ 0) := by
  classical
  have hterm : ∀ i : Fin C.numPatches,
      spinKernelTrace P ((spinGrading P x).comp (spinParametrixTerm C i N t x x)) =
        C.pou i x * (2 * aHatDensity 𝓘(ℝ, E) M (k + 1) hdim o x) +
          @dite _ (x ∈ (C.patch i).norm.baseSet) (Classical.propDecidable _)
            (fun hx ↦
              let Q := C.patch i
              let h := Q.norm.normalDomain x hx
              let hcov_ball := fun w hw ↦ Q.hasRadialFrameCover (v := w) hx hw
              let e_x := Q.norm.frameBasisAt (Q.norm.baseSet_subset_frameSet hx)
              C.pou i x * ((4 * Real.pi) ^ (2 * (k + 1)))⁻¹ *
                ∑ m ∈ (Finset.range (N + 1)).filter (2 * (k + 1) < ·),
                  t ^ (m - 2 * (k + 1)) * spinKernelTrace P ((spinGrading P x).comp
                    (spinTransportCoeff P S h hcov_ball e_x m 0)))
            (fun _ ↦ 0) := fun i ↦ by
    rw [spinParametrixTerm_diag C i N ht x]
    split_ifs with hx
    · let Q := C.patch i
      let h := Q.norm.normalDomain x hx
      let hcov_ball := fun w hw ↦ Q.hasRadialFrameCover (v := w) hx hw
      let e_x := Q.norm.frameBasisAt (Q.norm.baseSet_subset_frameSet hx)
      have hvol : riemannianVolumeForm o x e_x = 1 :=
        Q.norm.posOriented_frameBasisAt (Q.norm.baseSet_subset_frameSet hx)
      have hlin : spinKernelTrace P ((spinGrading P x).comp
          ((C.pou i x * ((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹) •
            ∑ m ∈ Finset.range (N + 1),
              (t ^ m) • spinTransportCoeff P S h hcov_ball e_x m 0)) =
          C.pou i x * ((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹ *
            ∑ m ∈ Finset.range (N + 1), t ^ m *
              spinKernelTrace P ((spinGrading P x).comp
                (spinTransportCoeff P S h hcov_ball e_x m 0)) := by
        rw [ContinuousLinearMap.comp_smul, spinKernelTrace_smul, spinKernelTrace_comp_sum]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [ContinuousLinearMap.comp_smul, spinKernelTrace_smul]
      rw [hlin, ← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1))
          (2 * (k + 1) < ·), mul_add, add_comm]
      congr 1
      · have hfilt : (Finset.range (N + 1)).filter (fun m ↦ ¬ 2 * (k + 1) < m) =
            Finset.range (2 * (k + 1) + 1) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_range, not_lt]; omega
        rw [hfilt, Finset.sum_range_succ]
        have hlt : ∑ m ∈ Finset.range (2 * (k + 1)), t ^ m *
            spinKernelTrace P ((spinGrading P x).comp
              (spinTransportCoeff P S h hcov_ball e_x m 0)) = 0 :=
          Finset.sum_eq_zero fun m hm ↦ by
            have hgr : (spinGrading P x).comp (spinTransportCoeff P S h hcov_ball e_x m 0) =
                (spinChirality hD x).comp (spinTransportCoeff P S h hcov_ball e_x m 0) := by
              ext s; rcases s with ⟨v1, v2⟩; rfl
            rw [spinKernelTrace_eq_two_re_complexTrace, hgr,
              trace_spinChirality_spinTransportCoeff_zero_of_lt P S h hcov_ball e_x hvol
                (Finset.mem_range.mp hm),
              Complex.zero_re, mul_zero, mul_zero]
        rw [hlt, zero_add]
        have htop_c := trace_spinChirality_spinTransportCoeff_zero_top P S h hcov_ball hdim e_x hvol
        have htop_c' :
            (((((4 * Real.pi) ^ (2 * (k + 1)))⁻¹ : ℝ) : ℂ) *
              LinearMap.trace ℂ (SpinSpace P x)
                ((spinChirality hD x).comp
                  (spinTransportCoeff P S h hcov_ball e_x (2 * (k + 1)) 0)).toLinearMap) =
              ((aHatDensity 𝓘(ℝ, E) M (k + 1) hdim o x : ℝ) : ℂ) := by
          simpa only [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul,
            Complex.ofReal_ofNat] using htop_c
        have htop_re : ((4 * Real.pi) ^ (2 * (k + 1)))⁻¹ *
            (LinearMap.trace ℂ (SpinSpace P x)
              ((spinChirality hD x).comp
                (spinTransportCoeff P S h hcov_ball e_x (2 * (k + 1)) 0)).toLinearMap).re =
            aHatDensity 𝓘(ℝ, E) M (k + 1) hdim o x := by
          have h1 := congrArg Complex.re htop_c'
          simpa only [Complex.re_ofReal_mul, Complex.ofReal_re] using h1
        have hgr_top : (spinGrading P x).comp
              (spinTransportCoeff P S h hcov_ball e_x (2 * (k + 1)) 0) =
            (spinChirality hD x).comp
              (spinTransportCoeff P S h hcov_ball e_x (2 * (k + 1)) 0) := by
          ext s; rcases s with ⟨v1, v2⟩; rfl
        have htop : ((4 * Real.pi) ^ (2 * (k + 1)))⁻¹ *
            spinKernelTrace P ((spinGrading P x).comp
              (spinTransportCoeff P S h hcov_ball e_x (2 * (k + 1)) 0)) =
            2 * aHatDensity 𝓘(ℝ, E) M (k + 1) hdim o x := by
          rw [spinKernelTrace_eq_two_re_complexTrace, hgr_top, mul_left_comm, htop_re]
        have hcancel : ((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹ * (t ^ (2 * (k + 1)) *
            spinKernelTrace P ((spinGrading P x).comp
              (spinTransportCoeff P S h hcov_ball e_x (2 * (k + 1)) 0))) =
            2 * aHatDensity 𝓘(ℝ, E) M (k + 1) hdim o x := by
          rw [mul_pow, mul_inv, mul_assoc, ← mul_assoc (t ^ (2 * (k + 1)))⁻¹,
            inv_mul_cancel₀ (pow_ne_zero _ ht.ne'), one_mul, htop]
        rw [mul_assoc, hcancel]
      · rw [mul_pow, mul_inv, ← mul_assoc (C.pou i x), mul_assoc (C.pou i x * _),
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hgt : 2 * (k + 1) < m := (Finset.mem_filter.mp hm).2
        have hpow : (t ^ (2 * (k + 1)))⁻¹ * t ^ m = t ^ (m - 2 * (k + 1)) := by
          rw [show t ^ m = t ^ (2 * (k + 1)) * t ^ (m - 2 * (k + 1)) by
            rw [← pow_add]; congr 1; omega]
          rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ht.ne'), one_mul]
        rw [← mul_assoc, hpow]
    · have hpou : C.pou i x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦
          hx (C.normCover.tsupport_subset_baseSet i hmem)
      have h0 : (spinGrading P x).comp (0 : SpinKernelFiber P x x) = 0 := by ext w; simp
      rw [h0, spinKernelTrace_zero, hpou, zero_mul, add_zero]
  have hsum : spinKernelTrace P ((spinGrading P x).comp (spinParametrix C N t x x)) =
      ∑ i : Fin C.numPatches,
        spinKernelTrace P ((spinGrading P x).comp (spinParametrixTerm C i N t x x)) :=
    spinKernelTrace_comp_sum Finset.univ P x (spinGrading P x)
      (fun i ↦ spinParametrixTerm C i N t x x)
  rw [hsum]
  simp only [hterm, Finset.sum_add_distrib]
  congr 1
  have hpou_sum : ∑ i : Fin C.numPatches, C.pou i x = 1 := C.normCover.sum_pou_eq_one x
  rw [← Finset.sum_mul, hpou_sum, one_mul]

/-- **Uniform `O(t)` diagonal Atiyah–Singer convergence for the order-`N` parametrix**:
for `2 * (k + 1) ≤ N`, `|tr_ℝ(γ ∘ k_N(t, x, x)) - 2 * Â(x)| ≤ B * t`
uniformly for `t ∈ (0, 1]` and `x : M`. -/
theorem exists_bound_abs_trace_spinGrading_spinParametrix_diag_sub_two_aHatDensity
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {N : ℕ} (hN : 2 * (k + 1) ≤ N) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x : M,
      |spinKernelTrace P ((spinGrading P x).comp (spinParametrix C N t x x)) -
        2 * aHatDensity 𝓘(ℝ, E) M (k + 1) hdim o x| ≤ B * t := by
  classical
  have hterm_bound : ∀ i : Fin C.numPatches, ∃ B_i : ℝ, 0 ≤ B_i ∧
      ∀ (x : M) (hx : x ∈ (C.patch i).norm.baseSet) (m : ℕ), m ≤ N →
        let Q := C.patch i
        let hcov_ball := fun w hw ↦ Q.hasRadialFrameCover (v := w) hx hw
        let e_x := Q.norm.frameBasisAt (Q.norm.baseSet_subset_frameSet hx)
        |C.pou i x * ((4 * Real.pi) ^ (2 * (k + 1)))⁻¹ *
          spinKernelTrace P ((spinGrading P x).comp
            (spinTransportCoeff P S (Q.norm.normalDomain x hx) hcov_ball e_x m 0))| ≤ B_i :=
    fun i ↦ by
    let Q := C.patch i
    let K0 : Set (EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1)))) :=
      (Q.norm.chartToV '' tsupport (C.pou i)) ×ˢ Metric.closedBall 0 (2 * Q.norm.radius / 3)
    have hK0_comp : IsCompact K0 :=
      ((C.normCover.isCompact_tsupport i).image_of_continuousOn
        (Q.norm.contMDiffOn_chartToV.continuousOn.mono
          ((C.normCover.tsupport_subset_baseSet i).trans Q.norm.baseSet_subset_frameSet))).prod
        (isCompact_closedBall _ _)
    have hK0_sub : K0 ⊆ Q.norm.paramDom := by
      rintro ⟨u, ξ⟩ ⟨⟨y, hy, rfl⟩, hξ⟩
      refine ⟨Q.norm.chartToV_mem_baseCoord (C.normCover.tsupport_subset_baseSet i hy), ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hξ
      rw [Metric.mem_ball, dist_zero_right]
      linarith [Q.norm.radius_pos]
    have hm_bound : ∀ m : Fin (N + 1), ∃ M_m : ℝ, 0 ≤ M_m ∧
        ∀ p ∈ K0, ‖Q.spinTransportCoeffCoord m.1 p‖ ≤ M_m := fun m ↦ by
      obtain ⟨M_m, hM_m, hle⟩ := exists_bound_iteratedFDeriv_on_compact Q.norm.isOpen_paramDom
        hK0_comp hK0_sub (Q.contDiffOn_spinTransportCoeffCoord m.1) (j := 0) (by simp)
      exact ⟨M_m, hM_m, fun p hp ↦ by simpa [norm_iteratedFDeriv_zero] using hle p hp⟩
    choose M_m hM_m_nonneg hM_m_le using hm_bound
    let M_max : ℝ := ∑ m : Fin (N + 1), M_m m
    have hM_max_nonneg : 0 ≤ M_max := Finset.sum_nonneg fun m _ ↦ hM_m_nonneg m
    let cdim : ℝ := Module.finrank ℝ (Fpos × Fneg)
    refine ⟨((4 * Real.pi) ^ (2 * (k + 1)))⁻¹ * (cdim * M_max),
      mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) hM_max_nonneg),
      fun x hx m hm ↦ ?_⟩
    let hcov_ball := fun w hw ↦ Q.hasRadialFrameCover (v := w) hx hw
    let e_x := Q.norm.frameBasisAt (Q.norm.baseSet_subset_frameSet hx)
    by_cases hmem : x ∈ tsupport (C.pou i)
    · have hp : (Q.norm.chartToV x, (0 : EuclideanSpace ℝ (Fin (4 * (k + 1))))) ∈ K0 :=
        ⟨⟨x, hmem, rfl⟩, Metric.mem_closedBall_self (by linarith [Q.norm.radius_pos])⟩
      have hx_fr := Q.norm.baseSet_subset_frameSet hx
      have hT : spinFrameKernelCoord Q Q hx_fr hx_fr
            (spinTransportCoeff P S (Q.norm.normalDomain x hx) hcov_ball e_x m 0) =
          Q.spinTransportCoeffCoord m (Q.norm.chartToV x, 0) := by
        have hEq := Q.spinTransportCoeffCoord_eq m hx (Metric.mem_ball_self Q.norm.radius_pos)
        simpa only [map_zero] using hEq.symm
      have htr : |spinKernelTrace P ((spinGrading P x).comp
          (spinTransportCoeff P S (Q.norm.normalDomain x hx) hcov_ball e_x m 0))| ≤
          cdim * M_max := by
        have h1 := abs_spinKernelTrace_le P ((spinGrading P x).comp
          (spinTransportCoeff P S (Q.norm.normalDomain x hx) hcov_ball e_x m 0))
        have h2 : spinKernelHSNorm P ((spinGrading P x).comp
            (spinTransportCoeff P S (Q.norm.normalDomain x hx) hcov_ball e_x m 0)) =
            spinKernelHSNorm P
              (spinTransportCoeff P S (Q.norm.normalDomain x hx) hcov_ball e_x m 0) := by
          rw [spinKernelHSNorm_def, spinKernelHSInner_def, spinKernelAdjoint_comp,
            spinKernelAdjoint_spinGrading, ContinuousLinearMap.comp_assoc]
          have hgr : (spinGrading P x).comp (spinGrading P x) =
              ContinuousLinearMap.id ℂ (SpinSpace P x) := by
            refine ContinuousLinearMap.ext fun s ↦ ?_
            change spinGrading P x (spinGrading P x s) = s
            rcases s with ⟨v1, v2⟩
            rw [spinGrading_apply, spinGrading_apply, neg_neg]
          rw [← ContinuousLinearMap.comp_assoc (spinGrading P x), hgr,
            ContinuousLinearMap.id_comp]
          rfl
        have h3 := spinKernelHSNorm_le_of_spinFrameKernelCoord Q Q hx_fr hx_fr
          (spinTransportCoeff P S (Q.norm.normalDomain x hx) hcov_ball e_x m 0)
        have h4 : ‖spinFrameKernelCoord Q Q hx_fr hx_fr
            (spinTransportCoeff P S (Q.norm.normalDomain x hx) hcov_ball e_x m 0)‖ ≤ M_max := by
          rw [hT]
          exact (hM_m_le ⟨m, Nat.lt_succ_of_le hm⟩ _ hp).trans
            (Finset.single_le_sum (f := M_m) (fun j _ ↦ hM_m_nonneg j) (Finset.mem_univ _))
        have hdim_sp : Module.finrank ℝ (SpinSpace P x) = Module.finrank ℝ (Fpos × Fneg) := by
          simpa using (Module.finrank_eq_card_basis (Q.spinBasisAt hx_fr).toBasis)
        rw [hdim_sp, h2] at h1
        calc _ ≤ Real.sqrt cdim * (Real.sqrt cdim * M_max) :=
              h1.trans (mul_le_mul_of_nonneg_left
                (h3.trans (mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)))
                (Real.sqrt_nonneg _))
          _ = cdim * M_max := by
              rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      have hpou0 : 0 ≤ C.pou i x := C.pou.nonneg i x
      have hpou1 : C.pou i x ≤ 1 := C.pou.le_one i x
      calc |C.pou i x * ((4 * Real.pi) ^ (2 * (k + 1)))⁻¹ *
            spinKernelTrace P ((spinGrading P x).comp
              (spinTransportCoeff P S (Q.norm.normalDomain x hx) hcov_ball e_x m 0))|
          = (C.pou i x * ((4 * Real.pi) ^ (2 * (k + 1)))⁻¹) *
              |spinKernelTrace P ((spinGrading P x).comp
                (spinTransportCoeff P S (Q.norm.normalDomain x hx) hcov_ball e_x m 0))| := by
            rw [abs_mul, abs_of_nonneg (mul_nonneg hpou0 (by positivity))]
        _ ≤ (1 * ((4 * Real.pi) ^ (2 * (k + 1)))⁻¹) * (cdim * M_max) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hpou1 (by positivity)) htr
              (abs_nonneg _) (by positivity)
        _ = ((4 * Real.pi) ^ (2 * (k + 1)))⁻¹ * (cdim * M_max) := by ring
    · have hpou : C.pou i x = 0 := image_eq_zero_of_notMem_tsupport hmem
      simp only [hpou, zero_mul, abs_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) hM_max_nonneg)
  choose B_i hB_i_nonneg hB_i_le using hterm_bound
  refine ⟨(N + 1 : ℝ) * ∑ i : Fin C.numPatches, B_i i,
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hB_i_nonneg i),
    fun t ⟨ht0, ht1⟩ x ↦ ?_⟩
  rw [spinKernelTrace_spinGrading_spinParametrix_diag C hN ht0 x, add_sub_cancel_left]
  calc |∑ i : Fin C.numPatches, _|
      ≤ ∑ i : Fin C.numPatches, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin C.numPatches, ((N + 1 : ℝ) * B_i i * t) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs with hx
        · rw [Finset.mul_sum]
          calc |∑ m ∈ (Finset.range (N + 1)).filter (2 * (k + 1) < ·), _|
              ≤ ∑ m ∈ (Finset.range (N + 1)).filter (2 * (k + 1) < ·), |_| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _m ∈ (Finset.range (N + 1)).filter (2 * (k + 1) < ·), (B_i i * t) := by
                refine Finset.sum_le_sum fun m hm ↦ ?_
                have hmN : m ≤ N :=
                  Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
                have hgt : 2 * (k + 1) < m := (Finset.mem_filter.mp hm).2
                have hpow : t ^ (m - 2 * (k + 1)) ≤ t := by
                  have hge1 : 1 ≤ m - 2 * (k + 1) := by omega
                  have h1 := pow_le_pow_of_le_one ht0.le ht1 hge1
                  simpa using h1
                rw [← mul_assoc, mul_right_comm _ (t ^ (m - 2 * (k + 1))), abs_mul,
                  abs_of_nonneg (pow_nonneg ht0.le _)]
                exact mul_le_mul (hB_i_le i x hx m hmN) hpow
                  (pow_nonneg ht0.le _) (hB_i_nonneg i)
            _ = (((Finset.range (N + 1)).filter (2 * (k + 1) < ·)).card : ℝ) *
                  (B_i i * t) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (N + 1 : ℝ) * (B_i i * t) := by
                refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hB_i_nonneg i) ht0.le)
                have hcard : ((Finset.range (N + 1)).filter (2 * (k + 1) < ·)).card ≤ N + 1 :=
                  (Finset.card_filter_le _ _).trans (by simp)
                exact_mod_cast hcard
            _ = (N + 1 : ℝ) * B_i i * t := by ring
        · rw [abs_zero]
          exact mul_nonneg (mul_nonneg (by positivity) (hB_i_nonneg i)) ht0.le
    _ = ((N + 1 : ℝ) * ∑ i : Fin C.numPatches, B_i i) * t := by
        rw [Finset.mul_sum, Finset.sum_mul]

/-! ### 3. Exact spin heat remainder kernel and global smoothness -/

/-- Local coordinate polynomial part of the spin heat remainder `(∂_t + D²) k_N` on patch `i`. -/
def localSpinRemainderPoly {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches) (N : ℕ) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1)))) :
    SpinEndCoord Fpos Fneg :=
  let Q := C.patch i
  let χ := C.cutoff i
  (t ^ N * χ p.2) • Q.spinConjLaplacianCoord (Q.spinTransportCoeffCoord N) p +
  (t⁻¹ * fderiv ℝ (fun ξ ↦ χ ξ) p.2 p.2) •
    ∑ m ∈ Finset.range (N + 1), (t ^ m) • Q.spinTransportCoeffCoord m p +
  ∑ m ∈ Finset.range (N + 1), (t ^ m) •
    (Q.spinConjLaplacianCoord (fun q ↦ χ q.2 • Q.spinTransportCoeffCoord m q) p -
      χ p.2 • Q.spinConjLaplacianCoord (Q.spinTransportCoeffCoord m) p)

/-- Full local endomorphism in the `(C.patch i).spinFrame` bases for the `i`-th remainder. -/
def localSpinRemainderFrameEnd {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches) (N : ℕ) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1)))) :
    SpinEndCoord Fpos Fneg :=
  let Q := C.patch i
  (((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹ * scaledGaussian (4 * (k + 1)) t p.2 *
      (Real.sqrt (Q.norm.jacobianCoord p))⁻¹) •
    ((spinMatToCLM (Q.spinRadialMat p)).comp (localSpinRemainderPoly C i N t p))

/-- The `i`-th local piece of the exact spin heat remainder `r_N = (∂_t + D²) k_N`. -/
def spinParametrixRemainderTerm {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches) (N : ℕ)
    (t : ℝ) (x y : M) : SpinKernelFiber P x y :=
  @dite _ ((y, x) ∈ (C.patch i).norm.dom) (Classical.propDecidable _)
    (fun h ↦
      let Q := C.patch i
      let hy : y ∈ Q.norm.baseSet := ((Q.norm.mem_dom_iff (y, x)).mp h).1
      let hx : x ∈ Q.norm.frameSet := Q.norm.snd_mem_frameSet_of_mem_dom h
      (C.pou i y) • spinFrameToKernel Q Q hx (Q.norm.baseSet_subset_frameSet hy)
        (localSpinRemainderFrameEnd C i N t (Q.norm.chartToV y, Q.norm.logMap (y, x))))
    (fun _ ↦ 0)

/-- The global exact spin heat remainder `r_N(t, x, y) = (∂_t + D²) k_N(t, x, y)`. -/
def spinParametrixRemainder {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) (t : ℝ) (x y : M) : SpinKernelFiber P x y :=
  ∑ i : Fin C.numPatches, spinParametrixRemainderTerm C i N t x y

theorem localSpinRemainderPoly_def {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches) (N : ℕ) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1)))) :
    localSpinRemainderPoly C i N t p =
      (t ^ N * C.cutoff i p.2) •
          (C.patch i).spinConjLaplacianCoord ((C.patch i).spinTransportCoeffCoord N) p +
        (t⁻¹ * fderiv ℝ (fun ξ ↦ C.cutoff i ξ) p.2 p.2) •
          ∑ m ∈ Finset.range (N + 1), (t ^ m) • (C.patch i).spinTransportCoeffCoord m p +
        ∑ m ∈ Finset.range (N + 1), (t ^ m) •
          ((C.patch i).spinConjLaplacianCoord
              (fun q ↦ C.cutoff i q.2 • (C.patch i).spinTransportCoeffCoord m q) p -
            C.cutoff i p.2 •
              (C.patch i).spinConjLaplacianCoord ((C.patch i).spinTransportCoeffCoord m) p) :=
  rfl

theorem localSpinRemainderFrameEnd_def {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (i : Fin C.numPatches) (N : ℕ) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1)))) :
    localSpinRemainderFrameEnd C i N t p =
      (((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹ * scaledGaussian (4 * (k + 1)) t p.2 *
          (Real.sqrt ((C.patch i).norm.jacobianCoord p))⁻¹) •
        ((spinMatToCLM ((C.patch i).spinRadialMat p)).comp
          (localSpinRemainderPoly C i N t p)) :=
  rfl

theorem spinParametrixRemainderTerm_of_mem_dom {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches)
    (N : ℕ) (t : ℝ) {x y : M} (h : (y, x) ∈ (C.patch i).norm.dom) :
    spinParametrixRemainderTerm C i N t x y =
      (C.pou i y) • spinFrameToKernel (C.patch i) (C.patch i)
        ((C.patch i).norm.snd_mem_frameSet_of_mem_dom h)
        ((C.patch i).norm.baseSet_subset_frameSet (((C.patch i).norm.mem_dom_iff (y, x)).mp h).1)
        (localSpinRemainderFrameEnd C i N t
          ((C.patch i).norm.chartToV y, (C.patch i).norm.logMap (y, x))) := by
  classical
  unfold spinParametrixRemainderTerm; split_ifs; rfl

theorem spinParametrixRemainder_def {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) (t : ℝ) (x y : M) :
    spinParametrixRemainder C N t x y =
      ∑ i : Fin C.numPatches, spinParametrixRemainderTerm C i N t x y :=
  rfl

theorem localSpinRemainderPoly_eq_coord {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches)
    (N : ℕ) (t : ℝ) {y : M} (hy : y ∈ (C.patch i).norm.baseSet)
    {ξ : EuclideanSpace ℝ (Fin (4 * (k + 1)))}
    (hξ : ξ ∈ Metric.ball 0 (C.patch i).norm.radius) :
    let Q := C.patch i
    let hy_fr := Q.norm.baseSet_subset_frameSet hy
    let e_y := Q.norm.frameBasisAt hy_fr
    let v := e_y.repr.symm ξ
    let h := Q.norm.normalDomain y hy
    let hcov_ball := fun w hw ↦ Q.hasRadialFrameCover (v := w) hy hw
    let χ := C.cutoff i
    localSpinRemainderPoly C i N t (Q.norm.chartToV y, ξ) =
      spinFrameKernelCoord Q Q hy_fr hy_fr
        ((t ^ N * χ ξ) • spinConjLaplacianEnd P S h hcov_ball e_y
            (spinTransportCoeff P S h hcov_ball e_y N) v +
          (t⁻¹ * fderiv ℝ (fun ζ ↦ χ ζ) ξ ξ) •
            ∑ m ∈ Finset.range (N + 1), (t ^ m) • spinTransportCoeff P S h hcov_ball e_y m v +
          ∑ m ∈ Finset.range (N + 1), (t ^ m) •
            (spinConjLaplacianEnd P S h hcov_ball e_y
              (fun w ↦ χ (e_y.repr w) • spinTransportCoeff P S h hcov_ball e_y m w) v -
              χ ξ • spinConjLaplacianEnd P S h hcov_ball e_y
                (spinTransportCoeff P S h hcov_ball e_y m) v)) := by
  intro Q hy_fr e_y v h hcov_ball χ
  have hχ_ball : ContDiffOn ℝ ∞ (fun w : TangentSpace 𝓘(ℝ, E) y ↦ χ (e_y.repr w))
      (Metric.ball 0 Q.norm.radius) :=
    (χ.contDiff.comp e_y.repr.contDiff).contDiffOn
  have hLap_cd : ∀ m,
      Q.spinConjLaplacianCoord (Q.spinTransportCoeffCoord m) (Q.norm.chartToV y, ξ) =
      spinFrameKernelCoord Q Q hy_fr hy_fr
        (spinConjLaplacianEnd P S h hcov_ball e_y
          (spinTransportCoeff P S h hcov_ball e_y m) v) := fun m ↦
    Q.spinConjLaplacianCoord_eq (Q.contDiffOn_spinTransportCoeffCoord m) hy
      (contDiffOn_spinTransportCoeff P S h hcov_ball e_y m)
      (fun ζ hζ ↦ Q.spinTransportCoeffCoord_eq m hy hζ) hξ
  have hLapχ : ∀ m, Q.spinConjLaplacianCoord
        (fun q ↦ χ q.2 • Q.spinTransportCoeffCoord m q) (Q.norm.chartToV y, ξ) =
      spinFrameKernelCoord Q Q hy_fr hy_fr
        (spinConjLaplacianEnd P S h hcov_ball e_y
          (fun w ↦ χ (e_y.repr w) •
            spinTransportCoeff P S h hcov_ball e_y m w) v) := fun m ↦ by
    have hcd_q : ContDiffOn ℝ ∞ (fun q ↦ χ q.2 • Q.spinTransportCoeffCoord m q)
        Q.norm.paramDom :=
      ((χ.contDiff.comp contDiff_snd).contDiffOn).smul (Q.contDiffOn_spinTransportCoeffCoord m)
    have hTy_cd : ContDiffOn ℝ ∞
        (fun w ↦ (χ (e_y.repr w) •
          spinTransportCoeff P S h hcov_ball e_y m w).restrictScalars ℝ)
        (Metric.ball 0 Q.norm.radius) :=
      hχ_ball.smul (contDiffOn_spinTransportCoeff P S h hcov_ball e_y m)
    refine Q.spinConjLaplacianCoord_eq hcd_q hy hTy_cd (fun ζ hζ ↦ ?_) hξ
    rw [e_y.repr.apply_symm_apply, spinFrameKernelCoord_smul, Q.spinTransportCoeffCoord_eq m hy hζ]
  rw [localSpinRemainderPoly_def, spinFrameKernelCoord_add, spinFrameKernelCoord_add,
    spinFrameKernelCoord_smul, hLap_cd N, spinFrameKernelCoord_smul, spinFrameKernelCoord_sum,
    spinFrameKernelCoord_sum]
  congr 1
  · congr 1
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [spinFrameKernelCoord_smul, Q.spinTransportCoeffCoord_eq m hy hξ]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [spinFrameKernelCoord_smul, spinFrameKernelCoord_sub, spinFrameKernelCoord_smul,
      hLapχ m, hLap_cd m]

theorem localSpinRemainderFrameEnd_eq_coord {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches)
    (N : ℕ) {t : ℝ} (ht : 0 < t) {y : M} (hy : y ∈ (C.patch i).norm.baseSet)
    {ξ : EuclideanSpace ℝ (Fin (4 * (k + 1)))}
    (hξ : ξ ∈ Metric.ball 0 (C.patch i).norm.radius) :
    let Q := C.patch i
    let hy_fr := Q.norm.baseSet_subset_frameSet hy
    let e_y := Q.norm.frameBasisAt hy_fr
    let v := e_y.repr.symm ξ
    let hv : v ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) Q.norm.radius :=
      frameBasis_repr_symm_mem_ball Q hy_fr hξ
    let x := riemannianExp 𝓘(ℝ, E) M y v
    let hx_fr : x ∈ Q.norm.frameSet := Q.norm.exp_mapsTo y hy v hv
    let h := Q.norm.normalDomain y hy
    let hcov_ball := fun w hw ↦ Q.hasRadialFrameCover (v := w) hy hw
    let U := Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) Q.norm.radius
    let χ := C.cutoff i
    localSpinRemainderFrameEnd C i N t (Q.norm.chartToV y, ξ) =
      spinFrameKernelCoord Q Q hx_fr hy_fr
        ((normalHeatGaussian (k + 1) y U t x * normalVolInvSqrt y U e_y x) •
          ((spinParallelCLM P S y v (Q.hasRadialFrameCover hy hv)).comp
            ((t ^ N * χ ξ) • spinConjLaplacianEnd P S h hcov_ball e_y
                (spinTransportCoeff P S h hcov_ball e_y N) v +
              (t⁻¹ * fderiv ℝ (fun ζ ↦ χ ζ) ξ ξ) •
                ∑ m ∈ Finset.range (N + 1),
                  (t ^ m) • spinTransportCoeff P S h hcov_ball e_y m v +
              ∑ m ∈ Finset.range (N + 1), (t ^ m) •
                (spinConjLaplacianEnd P S h hcov_ball e_y
                  (fun w ↦ χ (e_y.repr w) • spinTransportCoeff P S h hcov_ball e_y m w) v -
                  χ ξ • spinConjLaplacianEnd P S h hcov_ball e_y
                    (spinTransportCoeff P S h hcov_ball e_y m) v)))) := by
  intro Q hy_fr e_y v hv x hx_fr h hcov_ball U χ
  have hv_mem : v ∈ U := hv
  have hrlog : riemannianLog 𝓘(ℝ, E) M y U x = v := h.riemannianLog_riemannianExp hv_mem
  have hdist : normalDistSq y U x = ‖ξ‖ ^ 2 := by
    rw [normalDistSq_def, hrlog, ← LinearIsometryEquiv.norm_map e_y.repr v]
    simp [v]
  have hgauss : ((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹ * scaledGaussian (4 * (k + 1)) t ξ =
      normalHeatGaussian (k + 1) y U t x := by
    rw [normalHeatGaussian_def, scaledGaussian_eq_exp (4 * (k + 1)) ht ξ, hdist]
  have hjac : Q.norm.jacobianCoord (Q.norm.chartToV y, ξ) = normalVolDensity y U e_y x := by
    rw [Q.norm.jacobianCoord_eq hy hξ, normalVolDensity_def, hrlog]
  have hvol : (Real.sqrt (Q.norm.jacobianCoord (Q.norm.chartToV y, ξ)))⁻¹ =
      normalVolInvSqrt y U e_y x := by
    rw [hjac, normalVolInvSqrt_def]
  rw [localSpinRemainderFrameEnd_def, hgauss, hvol,
    localSpinRemainderPoly_eq_coord C i N t hy hξ,
    spinMatToCLM_spinRadialMat_comp Q hy hξ, spinFrameKernelCoord_smul]

theorem localSpinRemainderPoly_eq_zero_of_rOut_lt {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches)
    (N : ℕ) (t : ℝ)
    {p : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1)))}
    (hgt : 2 * (C.patch i).norm.radius / 3 < ‖p.2‖) :
    localSpinRemainderPoly C i N t p = 0 := by
  let Q := C.patch i
  let χ := C.cutoff i
  have hopen : IsOpen
      {ξ : EuclideanSpace ℝ (Fin (4 * (k + 1))) | 2 * Q.norm.radius / 3 < ‖ξ‖} :=
    isOpen_lt continuous_const continuous_norm
  have hχ_ev : (fun ξ ↦ χ ξ) =ᶠ[𝓝 p.2] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hgt] with ξ hξ
    exact χ.zero_of_le_dist (by rw [C.cutoff_rOut i, dist_zero_right]; exact hξ.le)
  have hχ0 : χ p.2 = 0 := hχ_ev.eq_of_nhds
  have hd0 : fderiv ℝ (fun ξ ↦ χ ξ) p.2 = 0 := by
    rw [hχ_ev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
  have hcomm : ∀ m,
      Q.spinConjLaplacianCoord (fun q ↦ χ q.2 • Q.spinTransportCoeffCoord m q) p = 0 :=
    fun m ↦ by
      have hEv : (fun q ↦ χ q.2 • Q.spinTransportCoeffCoord m q) =ᶠ[𝓝 p] fun _ ↦ 0 := by
        have hopen' : IsOpen {q : EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
              EuclideanSpace ℝ (Fin (4 * (k + 1))) | 2 * Q.norm.radius / 3 < ‖q.2‖} :=
          hopen.preimage continuous_snd
        filter_upwards [hopen'.mem_nhds hgt] with q hq
        rw [χ.zero_of_le_dist (by rw [C.cutoff_rOut i, dist_zero_right]; exact hq.le), zero_smul]
      have hS0_ev : (fun q ↦ (Real.sqrt (Q.norm.jacobianCoord q))⁻¹ •
            (χ q.2 • Q.spinTransportCoeffCoord m q)) =ᶠ[𝓝 p] fun _ ↦ 0 := by
        filter_upwards [hEv] with q hq
        simp only [hq, smul_zero]
      have hS0_ev2 : ∀ j,
          Q.spinSyncCovDerivCoord j (fun q ↦ (Real.sqrt (Q.norm.jacobianCoord q))⁻¹ •
            (χ q.2 • Q.spinTransportCoeffCoord m q)) =ᶠ[𝓝 p] fun _ ↦ 0 := fun j ↦ by
        filter_upwards [eventually_eventually_nhds.mpr hS0_ev] with q hq
        have hq' : (fun z ↦ (Real.sqrt (Q.norm.jacobianCoord z))⁻¹ •
              (χ z.2 • Q.spinTransportCoeffCoord m z)) =ᶠ[𝓝 q] fun _ ↦ 0 := hq
        have hfd : fderiv ℝ (fun z ↦ (Real.sqrt (Q.norm.jacobianCoord z))⁻¹ •
              (χ z.2 • Q.spinTransportCoeffCoord m z)) q = 0 := by
          rw [hq'.fderiv_eq]; exact fderiv_const_apply _
        have hq0 : (Real.sqrt (Q.norm.jacobianCoord q))⁻¹ •
            (χ q.2 • Q.spinTransportCoeffCoord m q) = 0 := hq'.eq_of_nhds
        dsimp only [SpinFramePatch.spinSyncCovDerivCoord_def]
        rw [hfd, hq0, zero_apply, ContinuousLinearMap.comp_zero, zero_add]
      have hD1 : ∀ c, Q.spinSyncCovDerivCoord c
          (fun q ↦ (Real.sqrt (Q.norm.jacobianCoord q))⁻¹ •
            (χ q.2 • Q.spinTransportCoeffCoord m q)) p = 0 := fun c ↦
        (hS0_ev2 c).eq_of_nhds
      have hD2 : ∀ i' j, Q.spinSyncCovDerivCoord i' (Q.spinSyncCovDerivCoord j
          (fun q ↦ (Real.sqrt (Q.norm.jacobianCoord q))⁻¹ •
            (χ q.2 • Q.spinTransportCoeffCoord m q))) p = 0 := fun i' j ↦ by
        have hfd : fderiv ℝ (Q.spinSyncCovDerivCoord j
            (fun q ↦ (Real.sqrt (Q.norm.jacobianCoord q))⁻¹ •
              (χ q.2 • Q.spinTransportCoeffCoord m q))) p = 0 := by
          rw [(hS0_ev2 j).fderiv_eq]; exact fderiv_const_apply _
        rw [SpinFramePatch.spinSyncCovDerivCoord_def, hfd, hD1 j, zero_apply,
          ContinuousLinearMap.comp_zero, zero_add]
      have hS0_p : (Real.sqrt (Q.norm.jacobianCoord p))⁻¹ •
          (χ p.2 • Q.spinTransportCoeffCoord m p) = 0 := hS0_ev.eq_of_nhds
      rw [SpinFramePatch.spinConjLaplacianCoord_def]
      simp only [hD1, hD2, hS0_p, smul_zero, sub_zero, Finset.sum_const_zero, neg_zero, add_zero]
  dsimp only [localSpinRemainderPoly]
  rw [hχ0, mul_zero, zero_smul, hd0, zero_apply, mul_zero, zero_smul, zero_add]
  have hsum0 : ∑ m ∈ Finset.range (N + 1), (t ^ m) •
      ((C.patch i).spinConjLaplacianCoord
          (fun q ↦ C.cutoff i q.2 • (C.patch i).spinTransportCoeffCoord m q) p -
        (0 : ℝ) • (C.patch i).spinConjLaplacianCoord ((C.patch i).spinTransportCoeffCoord m) p) =
      0 :=
    Finset.sum_eq_zero fun m _ ↦ by
      rw [hcomm m, zero_smul, sub_zero, smul_zero]
  rw [hsum0, add_zero]

theorem spinParametrixRemainderTerm_eq_zero_of_not_mem_paramSupport
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches) (N : ℕ) (t : ℝ) {x y : M}
    (hnot : (x, y) ∉ C.normCover.paramSupport i) :
    spinParametrixRemainderTerm C i N t x y = 0 := by
  classical
  unfold spinParametrixRemainderTerm
  split_ifs with hdom
  · by_cases hy : y ∈ tsupport (C.pou i)
    · have hgt : 2 * (C.patch i).norm.radius / 3 < ‖(C.patch i).norm.logMap (y, x)‖ := by
        by_contra hle; push Not at hle
        exact hnot (C.normCover.mem_paramSupport_of_ne_zero i hdom hy hle)
      have hr0 := localSpinRemainderPoly_eq_zero_of_rOut_lt C i N t
        (p := ((C.patch i).norm.chartToV y, (C.patch i).norm.logMap (y, x))) hgt
      have h0 : localSpinRemainderFrameEnd C i N t
          ((C.patch i).norm.chartToV y, (C.patch i).norm.logMap (y, x)) = 0 := by
        rw [localSpinRemainderFrameEnd_def, hr0, ContinuousLinearMap.comp_zero, smul_zero]
      dsimp only
      rw [h0]
      ext w
      simp [spinFrameToKernel_def]
    · have hp0 : C.pou i y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [hp0]
  · rfl

theorem contDiffOn_localSpinParametrixFrameEnd {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (i : Fin C.numPatches) (N : ℕ) (t : ℝ) :
    ContDiffOn ℝ ∞ (localSpinParametrixFrameEnd C i N t) (C.patch i).norm.paramDom := by
  let Q := C.patch i
  have hpoly : ContDiffOn ℝ ∞ (localSpinParametrixPoly C i N t) Q.norm.paramDom := by
    refine ((C.cutoff i).contDiff.comp contDiff_snd).contDiffOn.smul ?_
    exact ContDiffOn.sum fun m _ ↦
      (contDiffOn_const (c := t ^ m)).smul (Q.contDiffOn_spinTransportCoeffCoord m)
  have hjSqrt : ContDiffOn ℝ ∞ (fun z ↦ Real.sqrt (Q.norm.jacobianCoord z)) Q.norm.paramDom :=
    fun z hz ↦ (Real.contDiffAt_sqrt (Q.norm.jacobianCoord_pos hz).ne').comp_contDiffWithinAt z
      (Q.norm.contDiffOn_jacobianCoord z hz)
  have hsc : ContDiffOn ℝ ∞ (fun z ↦ ((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹ *
      scaledGaussian (4 * (k + 1)) t z.2 * (Real.sqrt (Q.norm.jacobianCoord z))⁻¹)
      Q.norm.paramDom :=
    (contDiffOn_const.mul ((contDiff_scaledGaussian (4 * (k + 1)) t).comp
      contDiff_snd).contDiffOn).mul
      (hjSqrt.inv fun z hz ↦ (Real.sqrt_pos.mpr (Q.norm.jacobianCoord_pos hz)).ne')
  have hmat : ContDiffOn ℝ ∞ (fun z ↦ spinMatToCLM (Q.spinRadialMat z)) Q.norm.paramDom :=
    contDiffOn_spinMatToCLM Q.contDiffOn_spinRadialMat
  exact hsc.smul (hmat.clm_comp hpoly)

theorem contDiffOn_localSpinRemainderFrameEnd {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (i : Fin C.numPatches) (N : ℕ) (t : ℝ) :
    ContDiffOn ℝ ∞ (localSpinRemainderFrameEnd C i N t) (C.patch i).norm.paramDom := by
  let Q := C.patch i
  let χ := C.cutoff i
  have hχ : ContDiff ℝ ∞ (fun ξ ↦ χ ξ) := χ.contDiff
  have ht1 : ContDiffOn ℝ ∞ (fun p ↦ (t ^ N * χ p.2) •
      Q.spinConjLaplacianCoord (Q.spinTransportCoeffCoord N) p) Q.norm.paramDom :=
    ((contDiffOn_const (c := t ^ N)).mul (hχ.comp contDiff_snd).contDiffOn).smul
      (Q.contDiffOn_spinConjLaplacianCoord (Q.contDiffOn_spinTransportCoeffCoord N))
  have hfd : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
      EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦ fderiv ℝ (fun ξ ↦ χ ξ) p.2 p.2) :=
    ((hχ.fderiv_right (by simp)).comp contDiff_snd).clm_apply contDiff_snd
  have ht2 : ContDiffOn ℝ ∞ (fun p ↦ (t⁻¹ * fderiv ℝ (fun ξ ↦ χ ξ) p.2 p.2) •
      ∑ m ∈ Finset.range (N + 1), (t ^ m) • Q.spinTransportCoeffCoord m p) Q.norm.paramDom :=
    ((contDiffOn_const (c := t⁻¹)).mul hfd.contDiffOn).smul
      (ContDiffOn.sum fun m _ ↦
        (contDiffOn_const (c := t ^ m)).smul (Q.contDiffOn_spinTransportCoeffCoord m))
  have ht3 : ContDiffOn ℝ ∞ (fun p ↦ ∑ m ∈ Finset.range (N + 1), (t ^ m) •
      (Q.spinConjLaplacianCoord (fun q ↦ χ q.2 • Q.spinTransportCoeffCoord m q) p -
        χ p.2 • Q.spinConjLaplacianCoord (Q.spinTransportCoeffCoord m) p)) Q.norm.paramDom :=
    ContDiffOn.sum fun m _ ↦ (contDiffOn_const (c := t ^ m)).smul
      ((Q.contDiffOn_spinConjLaplacianCoord
        ((hχ.comp contDiff_snd).contDiffOn.smul (Q.contDiffOn_spinTransportCoeffCoord m))).sub
        ((hχ.comp contDiff_snd).contDiffOn.smul
          (Q.contDiffOn_spinConjLaplacianCoord (Q.contDiffOn_spinTransportCoeffCoord m))))
  have hpoly : ContDiffOn ℝ ∞ (localSpinRemainderPoly C i N t) Q.norm.paramDom :=
    (ht1.add ht2).add ht3
  have hjSqrt : ContDiffOn ℝ ∞ (fun z ↦ Real.sqrt (Q.norm.jacobianCoord z)) Q.norm.paramDom :=
    fun z hz ↦ (Real.contDiffAt_sqrt (Q.norm.jacobianCoord_pos hz).ne').comp_contDiffWithinAt z
      (Q.norm.contDiffOn_jacobianCoord z hz)
  have hsc : ContDiffOn ℝ ∞ (fun z ↦ ((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹ *
      scaledGaussian (4 * (k + 1)) t z.2 * (Real.sqrt (Q.norm.jacobianCoord z))⁻¹)
      Q.norm.paramDom :=
    (contDiffOn_const.mul ((contDiff_scaledGaussian (4 * (k + 1)) t).comp
      contDiff_snd).contDiffOn).mul
      (hjSqrt.inv fun z hz ↦ (Real.sqrt_pos.mpr (Q.norm.jacobianCoord_pos hz)).ne')
  have hmat : ContDiffOn ℝ ∞ (fun z ↦ spinMatToCLM (Q.spinRadialMat z)) Q.norm.paramDom :=
    contDiffOn_spinMatToCLM Q.contDiffOn_spinRadialMat
  exact hsc.smul (hmat.clm_comp hpoly)

private theorem isSmoothSpinor_of_localFrameEnd {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches)
    {F : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1))) →
      SpinEndCoord Fpos Fneg}
    (hF : ContDiffOn ℝ ∞ F (C.patch i).norm.paramDom)
    (hF_cl : ∀ y (hy : y ∈ (C.patch i).norm.baseSet)
        ξ (hξ : ξ ∈ Metric.ball 0 (C.patch i).norm.radius),
      ∃ A : SpinKernelFiber P
        (riemannianExp 𝓘(ℝ, E) M y (((C.patch i).norm.frameBasisAt
          ((C.patch i).norm.baseSet_subset_frameSet hy)).repr.symm ξ)) y,
        F ((C.patch i).norm.chartToV y, ξ) =
          spinFrameKernelCoord (C.patch i) (C.patch i)
            ((C.patch i).norm.exp_mapsTo y hy _ (by
              rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
              simpa [Metric.mem_ball, dist_zero_right] using hξ))
            ((C.patch i).norm.baseSet_subset_frameSet hy) A)
    {K : (x y : M) → SpinKernelFiber P x y}
    (hK_eq : ∀ x y, (h : (y, x) ∈ (C.patch i).norm.dom) →
      K x y = (C.pou i y) • spinFrameToKernel (C.patch i) (C.patch i)
        ((C.patch i).norm.snd_mem_frameSet_of_mem_dom h)
        ((C.patch i).norm.baseSet_subset_frameSet (((C.patch i).norm.mem_dom_iff (y, x)).mp h).1)
        (F ((C.patch i).norm.chartToV y, (C.patch i).norm.logMap (y, x))))
    (hK_zero : ∀ x y, (x, y) ∉ C.normCover.paramSupport i → K x y = 0)
    (y : M) (v_y : SpinSpace P y) :
    IsSmoothSpinor P ∞ (fun x ↦ K x y v_y) := by
  let Q := C.patch i
  refine isSmoothSpinor_of_forall_frame (S := S) (hdim := hdim) le_rfl fun x₀ ↦ ?_
  by_cases hdom : (y, x₀) ∈ Q.norm.dom
  · refine ⟨Q, Q.norm.snd_mem_frameSet_of_mem_dom hdom, ?_⟩
    have hy : y ∈ Q.norm.baseSet := ((Q.norm.mem_dom_iff (y, x₀)).mp hdom).1
    have hUopen : IsOpen {x : M | (y, x) ∈ Q.norm.dom} :=
      Q.norm.isOpen_dom.preimage (continuous_const.prodMk continuous_id)
    have hlog_sm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * (k + 1)))) ∞
        (fun x ↦ Q.norm.logMap (y, x)) {x : M | (y, x) ∈ Q.norm.dom} :=
      Q.norm.contMDiffOn_logMap.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx ↦ hx)
    have hmap : Set.MapsTo (fun x ↦ (Q.norm.chartToV y, Q.norm.logMap (y, x)))
        {x : M | (y, x) ∈ Q.norm.dom} Q.norm.paramDom := fun x hx ↦ by
      rcases ((Q.norm.mem_dom_iff (y, x)).mp hx).2 with ⟨v, hv, hxv⟩
      change riemannianExp 𝓘(ℝ, E) M y v = x at hxv
      refine ⟨Q.norm.chartToV_mem_baseCoord hy, ?_⟩
      dsimp only
      rw [← hxv, Q.norm.logMap_eq y hy v hv, Metric.mem_ball, dist_zero_right,
        LinearIsometryEquiv.norm_map]
      simpa [Metric.mem_ball, dist_zero_right] using hv
    have hF_sm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, SpinEndCoord Fpos Fneg) ∞
        (fun x ↦ F (Q.norm.chartToV y, Q.norm.logMap (y, x)))
        {x : M | (y, x) ∈ Q.norm.dom} :=
      hF.contMDiffOn.comp (contMDiffOn_const.prodMk_space hlog_sm) hmap
    let w₀ : SpinCoordSpace Fpos Fneg :=
      spinToFrame Q (Q.norm.baseSet_subset_frameSet hy) v_y
    have hval_sm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, SpinCoordSpace Fpos Fneg) ∞
        (fun x ↦ C.pou i y • F (Q.norm.chartToV y, Q.norm.logMap (y, x)) w₀) x₀ :=
      (contMDiffAt_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ)) (c := C.pou i y)).smul
        ((hF_sm.contMDiffAt (hUopen.mem_nhds hdom)).clm_apply contMDiffAt_const)
    refine hval_sm.congr_of_eventuallyEq ?_
    filter_upwards [hUopen.mem_nhds hdom] with x hx
    rw [hK_eq x y hx]
    have hξ : Q.norm.logMap (y, x) ∈ Metric.ball 0 Q.norm.radius :=
      (hmap hx).2
    obtain ⟨A, hA⟩ := hF_cl y hy (Q.norm.logMap (y, x)) hξ
    have hpt : riemannianExp 𝓘(ℝ, E) M y
        ((Q.norm.frameBasisAt (Q.norm.baseSet_subset_frameSet hy)).repr.symm
          (Q.norm.logMap (y, x))) = x := by
      rcases ((Q.norm.mem_dom_iff (y, x)).mp hx).2 with ⟨v, hv, hxv⟩
      change riemannianExp 𝓘(ℝ, E) M y v = x at hxv
      rw [← hxv, Q.norm.logMap_eq y hy v hv, frameOrthonormalBasis_eq_frameBasisAt Q.norm,
        LinearIsometryEquiv.symm_apply_apply]
    have hcast : ∀ {z₁ z₂ : M} (_hz : z₁ = z₂)
        (hx₁ : z₁ ∈ Q.norm.frameSet) (hx₂ : z₂ ∈ Q.norm.frameSet)
        (A₂ : SpinKernelFiber P z₂ y),
        F (Q.norm.chartToV y, Q.norm.logMap (y, x)) =
          spinFrameKernelCoord Q Q hx₂ (Q.norm.baseSet_subset_frameSet hy) A₂ →
        (fun a ↦ ⟪Q.spinFrame a z₁,
          ((C.pou i y) • spinFrameToKernel Q Q hx₁ (Q.norm.baseSet_subset_frameSet hy)
            (F (Q.norm.chartToV y, Q.norm.logMap (y, x)))) v_y⟫_ℝ) =
          (fun a ↦ C.pou i y * F (Q.norm.chartToV y, Q.norm.logMap (y, x)) w₀ a) := by
      rintro _ _ rfl hx₁ hx₂ A₂ hFeq
      funext a
      rw [hFeq, spinFrameToKernel_spinFrameKernelCoord, smul_apply, real_inner_smul_right]
      congr 1
      change ⟪Q.spinFrame a _, A₂ v_y⟫_ℝ =
        spinToFrame Q hx₂ (A₂ (frameToSpin Q (Q.norm.baseSet_subset_frameSet hy) w₀)) a
      have hw₀ : frameToSpin Q (Q.norm.baseSet_subset_frameSet hy) w₀ = v_y :=
        (Q.spinBasisAt (Q.norm.baseSet_subset_frameSet hy)).repr.symm_apply_apply v_y
      rw [hw₀]
      change ⟪Q.spinFrame a _, A₂ v_y⟫_ℝ = (Q.spinBasisAt hx₂).repr (A₂ v_y) a
      rw [OrthonormalBasis.repr_apply_apply, Q.spinBasisAt_apply hx₂ a]
    ext a
    exact congrFun (hcast hpt.symm _ _ A hA) a
  · obtain ⟨j, hj⟩ := C.normCover.exists_mem_support x₀
    refine ⟨C.patch j,
      (C.patch j).norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet j hj), ?_⟩
    have hnot : (x₀, y) ∉ C.normCover.paramSupport i :=
      fun hmem ↦ hdom (C.normCover.paramSupport_subset_swap_dom i hmem)
    have hopen : IsOpen {x : M | (x, y) ∉ C.normCover.paramSupport i} :=
      (C.normCover.isClosed_paramSupport i).isOpen_compl.preimage
        (continuous_id.prodMk continuous_const)
    refine (contMDiffAt_const (c := (0 : SpinCoordSpace Fpos Fneg))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hnot] with x hx
    rw [hK_zero x y hx, zero_apply]
    ext a; simp

private theorem isSmoothSpinor_sum_apply {ι : Type*} {P : SpinHermitianPair hD}
    {y : M} (s : Finset ι) (F : ι → (x : M) → SpinKernelFiber P x y) (v_y : SpinSpace P y)
    (hF : ∀ i ∈ s, IsSmoothSpinor P ∞ (fun x ↦ F i x v_y)) :
    IsSmoothSpinor P ∞ (fun x ↦ (∑ i ∈ s, F i x) v_y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x
    have h0 : (fun z : M ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z
        ((∑ i ∈ (∅ : Finset ι), F i z) v_y)) =
        fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z 0 := by
      funext z; simp
    rw [h0]
    exact contMDiffAt_zeroSection _ _
  | insert a s ha ih =>
    intro x
    have hEq : (fun z : M ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z
        ((∑ i ∈ insert a s, F i z) v_y)) =
        fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z
          (F a z v_y + (∑ i ∈ s, F i z) v_y) := by
      funext z; simp [Finset.sum_insert ha]
    rw [hEq]
    exact (hF a (Finset.mem_insert_self a s) x).add_section
      (ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)) x)

theorem isSmoothSpinor_spinParametrixTerm {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (i : Fin C.numPatches) (N : ℕ) {t : ℝ} (ht : 0 < t) (y : M) (v_y : SpinSpace P y) :
    IsSmoothSpinor P ∞ (fun x ↦ spinParametrixTerm C i N t x y v_y) :=
  isSmoothSpinor_of_localFrameEnd C i (contDiffOn_localSpinParametrixFrameEnd C i N t)
    (fun _ hy _ hξ ↦ ⟨_, localSpinParametrixFrameEnd_eq_coord C i N ht hy hξ⟩)
    (fun _ _ h ↦ spinParametrixTerm_of_mem_dom C i N t h)
    (fun _ _ hnot ↦ spinParametrixTerm_eq_zero_of_not_mem_paramSupport C i N t hnot) y v_y

theorem isSmoothSpinor_spinParametrix {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (N : ℕ) {t : ℝ} (ht : 0 < t) (y : M) (v_y : SpinSpace P y) :
    IsSmoothSpinor P ∞ (fun x ↦ spinParametrix C N t x y v_y) :=
  isSmoothSpinor_sum_apply Finset.univ (fun i x ↦ spinParametrixTerm C i N t x y) v_y
    fun i _ ↦ isSmoothSpinor_spinParametrixTerm C i N ht y v_y

theorem isSmoothSpinor_spinParametrixRemainderTerm {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (i : Fin C.numPatches) (N : ℕ) {t : ℝ} (ht : 0 < t) (y : M) (v_y : SpinSpace P y) :
    IsSmoothSpinor P ∞ (fun x ↦ spinParametrixRemainderTerm C i N t x y v_y) :=
  isSmoothSpinor_of_localFrameEnd C i (contDiffOn_localSpinRemainderFrameEnd C i N t)
    (fun _ hy _ hξ ↦ ⟨_, localSpinRemainderFrameEnd_eq_coord C i N ht hy hξ⟩)
    (fun _ _ h ↦ spinParametrixRemainderTerm_of_mem_dom C i N t h)
    (fun _ _ hnot ↦
      spinParametrixRemainderTerm_eq_zero_of_not_mem_paramSupport C i N t hnot) y v_y

theorem isSmoothSpinor_spinParametrixRemainder {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (N : ℕ) {t : ℝ} (ht : 0 < t) (y : M) (v_y : SpinSpace P y) :
    IsSmoothSpinor P ∞ (fun x ↦ spinParametrixRemainder C N t x y v_y) :=
  isSmoothSpinor_sum_apply Finset.univ (fun i x ↦ spinParametrixRemainderTerm C i N t x y) v_y
    fun i _ ↦ isSmoothSpinor_spinParametrixRemainderTerm C i N ht y v_y

end SpinParametrixSection

end IndexTheory

end
