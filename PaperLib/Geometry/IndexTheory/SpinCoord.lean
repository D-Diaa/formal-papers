/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinFramePatch
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Jointly Smooth Spin Heat Transport Coefficients in Local Frame Coordinates

Expresses the metric matrix `metricCoord`, inverse metric `invMetricCoord`, Christoffel symbols
`christoffelCoord`, synchronous spin connection 1-form `spinSyncConnCoord`, conjugated spin
Laplacian `spinConjLaplacianCoord`, and spin heat transport coefficients `spinTransportCoeffCoord`
as explicit `C^∞` functions on `(Q.norm.paramDom)` for any `Q : SpinFramePatch hdim o P S`, and
identifies each fiberwise with `spinConjLaplacianEnd` and `spinTransportCoeff`.

Also provides the frame-to-kernel lift `spinFrameToKernel`
(using `PaperLib.LinearMap.linearPartComplex`) and its exact evaluation against
`spinParallel ∘ spinTransportCoeff`.
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative Filter Finset MeasureTheory Module Set Topology TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix BigOperators

open TauCeti
open PaperLib (NormalFramePatch)

namespace IndexTheory

open PaperLib.Geometry.IndexTheory (SpinSpace spinCov isMetricCompatible_spinCov)

/-! ### 1. Matrix calculus, Fréchet derivative, and frame-to-kernel helpers -/

section Helpers

private theorem contDiffOn_spin_matrix_det {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : ℕ} {s : Set P} {A : P → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p ↦ A p i j) s) :
    ContDiffOn ℝ ∞ (fun p ↦ (A p).det) s := by
  have hexp : (fun p ↦ (A p).det) = fun p ↦ ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, A p (σ i) i := by
    funext p; rw [Matrix.det_apply]; simp [Units.smul_def]
  rw [hexp]
  exact ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul (contDiffOn_prod fun i _ ↦ hA (σ i) i)

private theorem contDiffOn_spin_matrix_inv_entry {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {n : ℕ} {s : Set P} {A : P → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p ↦ A p i j) s)
    (hdet : ∀ p ∈ s, (A p).det ≠ 0) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun p ↦ (A p)⁻¹ i j) s := by
  have hfn : (fun p ↦ (A p)⁻¹ i j) =
      fun p ↦ (A p).det⁻¹ * ((A p).updateRow j (Pi.single i (1 : ℝ))).det := by
    funext p
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      Matrix.adjugate_apply]
  rw [hfn]
  refine ((contDiffOn_spin_matrix_det hA).inv hdet).mul (contDiffOn_spin_matrix_det fun r c ↦ ?_)
  by_cases hr : r = j
  · subst hr
    simpa only [Matrix.updateRow_self] using contDiffOn_const
  · simpa only [Matrix.updateRow_ne hr] using hA r c

private theorem spin_fderiv_curry_snd_eq {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U B : Set V} (hU : IsOpen U) (hB : IsOpen B)
    {f : V × V → F} (hf : ContDiffOn ℝ ∞ f (U ×ˢ B)) {u ξ : V} (hu : u ∈ U)
    (hξ : ξ ∈ B) (w : V) :
    fderiv ℝ (fun ξ' ↦ f (u, ξ')) ξ w = fderiv ℝ f (u, ξ) (0, w) := by
  have h1 : HasFDerivAt (fun ξ' : V ↦ (u, ξ'))
      ((0 : V →L[ℝ] V).prod (ContinuousLinearMap.id ℝ V)) ξ :=
    (hasFDerivAt_const u ξ).prodMk (hasFDerivAt_id ξ)
  have hf_at : HasFDerivAt f (fderiv ℝ f (u, ξ)) (u, ξ) :=
    ((hf.contDiffAt ((hU.prod hB).mem_nhds ⟨hu, hξ⟩)).differentiableAt (by simp)).hasFDerivAt
  change (fderiv ℝ (f ∘ fun ξ' : V ↦ (u, ξ')) ξ) w = fderiv ℝ f (u, ξ) (0, w)
  rw [(hf_at.comp ξ h1).fderiv]
  simp

private theorem spin_fderiv_comp_repr_eq {n : ℕ} {W F : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e_y : OrthonormalBasis (Fin n) ℝ W) {g : EuclideanSpace ℝ (Fin n) → F}
    {v : W} (hg : DifferentiableAt ℝ g (e_y.repr v)) (w : W) :
    fderiv ℝ (fun z ↦ g (e_y.repr z)) v w = fderiv ℝ g (e_y.repr v) (e_y.repr w) := by
  have hcomp := hg.hasFDerivAt.comp v e_y.repr.toContinuousLinearEquiv.hasFDerivAt
  change (fderiv ℝ (g ∘ e_y.repr) v) w = fderiv ℝ g (e_y.repr v) (e_y.repr w)
  rw [hcomp.fderiv]
  rfl

/-- Convert a real `d × d` matrix into a continuous `ℝ`-linear endomorphism of
`EuclideanSpace ℝ (Fin d)`. -/
def spinMatToCLM {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∑ b : Fin d, ∑ a : Fin d, M b a •
    ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) a)
      (EuclideanSpace.single b (1 : ℝ))

@[simp]
theorem spinMatToCLM_apply_single {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (c : Fin d) :
    spinMatToCLM M (EuclideanSpace.single c (1 : ℝ)) =
      ∑ b : Fin d, M b c • EuclideanSpace.single b (1 : ℝ) := by
  have hproj : ∀ (a : Fin d) (v : EuclideanSpace ℝ (Fin d)),
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) a v = v a := fun _ _ ↦ rfl
  simp only [spinMatToCLM, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.smulRight_apply, hproj]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single c (fun a _ hne ↦ by simp [EuclideanSpace.single, hne.symm])
    (fun hc ↦ (hc (Finset.mem_univ c)).elim)]
  simp [EuclideanSpace.single]

theorem spinMatToCLM_apply_coord {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (b : Fin d) :
    spinMatToCLM M v b = ∑ a : Fin d, M b a * v a := by
  have hv : v = ∑ a : Fin d, v a • EuclideanSpace.single a (1 : ℝ) := by
    ext r; simp [EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  simp only [map_smul, spinMatToCLM_apply_single]
  simp [EuclideanSpace.single, Pi.single_apply, mul_comm]

theorem contDiffOn_spinMatToCLM {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {d : ℕ} {s : Set P} {M : P → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ b a, ContDiffOn ℝ ∞ (fun p ↦ M p b a) s) :
    ContDiffOn ℝ ∞ (fun p ↦ spinMatToCLM (M p)) s := by
  unfold spinMatToCLM
  exact ContDiffOn.sum fun b _ ↦ ContDiffOn.sum fun a _ ↦ (hM b a).smul contDiffOn_const

end Helpers

/-- Real coordinate endomorphism space of a spinor fiber. -/
abbrev SpinEndCoord (Fpos Fneg : Type*)
    [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos]
    [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] : Type _ :=
  SpinCoordSpace Fpos Fneg →L[ℝ] SpinCoordSpace Fpos Fneg

/-! ### 2. Normal-coordinate spin operators and transport coefficients on `SpinFramePatch` -/

section SpinCoordOps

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

/-- Lift a real coordinate endomorphism `T` back to a `ℂ`-linear fiber kernel
`SpinKernelFiber P x y` by taking the complex-linear Wirtinger part `linearPartComplex`. -/
def spinFrameToKernel {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Qx Py : SpinFramePatch hdim o P S) {x y : M}
    (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet)
    (T : SpinEndCoord Fpos Fneg) : SpinKernelFiber P x y :=
  let F : SpinSpace P y →L[ℝ] SpinSpace P x :=
    (frameToSpin Qx hx).comp (T.comp (spinToFrame Py hy))
  { toLinearMap := PaperLib.LinearMap.linearPartComplex F.toLinearMap
    cont := by
      have hcont : Continuous fun v : SpinSpace P y ↦
          (2⁻¹ : ℝ) • (F v - Complex.I • F (Complex.I • v)) :=
        (continuous_const_smul (2⁻¹ : ℝ)).comp
          (F.continuous.sub ((continuous_const_smul Complex.I).comp
            (F.continuous.comp (continuous_const_smul Complex.I))))
      exact hcont.congr fun v ↦
        (PaperLib.LinearMap.linearPartComplex_apply F.toLinearMap v).symm }

theorem spinFrameToKernel_def {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Qx Py : SpinFramePatch hdim o P S) {x y : M}
    (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet)
    (T : SpinEndCoord Fpos Fneg) :
    spinFrameToKernel Qx Py hx hy T =
      { toLinearMap :=
          PaperLib.LinearMap.linearPartComplex
            ((frameToSpin Qx hx).comp (T.comp (spinToFrame Py hy))).toLinearMap
        cont := by
          let F : SpinSpace P y →L[ℝ] SpinSpace P x :=
            (frameToSpin Qx hx).comp (T.comp (spinToFrame Py hy))
          have hcont : Continuous fun v : SpinSpace P y ↦
              (2⁻¹ : ℝ) • (F v - Complex.I • F (Complex.I • v)) :=
            (continuous_const_smul (2⁻¹ : ℝ)).comp
              (F.continuous.sub ((continuous_const_smul Complex.I).comp
                (F.continuous.comp (continuous_const_smul Complex.I))))
          exact hcont.congr fun v ↦
            (PaperLib.LinearMap.linearPartComplex_apply F.toLinearMap v).symm } :=
  rfl

@[simp]
theorem spinFrameToKernel_spinFrameKernelCoord {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Qx Py : SpinFramePatch hdim o P S)
    {x y : M} (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet)
    (A : SpinKernelFiber P x y) :
    spinFrameToKernel Qx Py hx hy (spinFrameKernelCoord Qx Py hx hy A) = A := by
  ext v
  have hcomp :
      (frameToSpin Qx hx).comp
          ((spinFrameKernelCoord Qx Py hx hy A).comp (spinToFrame Py hy)) =
        A.restrictScalars ℝ := by
    ext w
    simp [spinFrameKernelCoord_def, frameToSpin_def, spinToFrame_def]
  change (PaperLib.LinearMap.linearPartComplex
    ((frameToSpin Qx hx).comp
      ((spinFrameKernelCoord Qx Py hx hy A).comp (spinToFrame Py hy))).toLinearMap)
    v = A v
  rw [hcomp]
  exact congrArg (fun f : SpinSpace P y →ₗ[ℂ] SpinSpace P x ↦ f v)
    (PaperLib.LinearMap.linearPartComplex_restrictScalars A.toLinearMap)

theorem spinFrameToKernel_eq_of_restrictScalars {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Qx Py : SpinFramePatch hdim o P S)
    {x y : M} (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet)
    {T : SpinEndCoord Fpos Fneg} {A : SpinKernelFiber P x y}
    (hT : T = spinFrameKernelCoord Qx Py hx hy A) :
    spinFrameToKernel Qx Py hx hy T = A := by
  rw [hT, spinFrameToKernel_spinFrameKernelCoord]

namespace SpinFramePatch

variable {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
  (Q : SpinFramePatch hdim o P S)

/-- Normal-coordinate Riemannian metric matrix `g_{ij}(u, ξ)` on `Q.norm.paramDom`. -/
def metricCoord
    (p : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1)))) :
    Matrix (Fin (4 * (k + 1))) (Fin (4 * (k + 1))) ℝ :=
  (Q.norm.expJacMat p)ᵀ * Q.norm.expJacMat p

/-- Normal-coordinate inverse metric matrix `g^{ij}(u, ξ)` on `Q.norm.paramDom`. -/
def invMetricCoord
    (p : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1)))) :
    Matrix (Fin (4 * (k + 1))) (Fin (4 * (k + 1))) ℝ :=
  (Q.metricCoord p)⁻¹

theorem contDiffOn_metricCoord (i j : Fin (4 * (k + 1))) :
    ContDiffOn ℝ ∞ (fun p ↦ Q.metricCoord p i j) Q.norm.paramDom := by
  have hfn : (fun p ↦ Q.metricCoord p i j) =
      fun p ↦ ∑ d : Fin (4 * (k + 1)),
        Q.norm.expJacMat p d i * Q.norm.expJacMat p d j := by
    funext p; simp [metricCoord, Matrix.mul_apply]
  rw [hfn]
  exact ContDiffOn.sum fun d _ ↦
    (Q.norm.contDiffOn_expJacMat d i).mul (Q.norm.contDiffOn_expJacMat d j)

theorem metricCoord_det_ne_zero
    {p : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1)))}
    (hp : p ∈ Q.norm.paramDom) : (Q.metricCoord p).det ≠ 0 := by
  rw [metricCoord, Matrix.det_mul, Matrix.det_transpose, ← sq]
  exact pow_ne_zero 2 (Q.norm.expJacMat_det_ne_zero hp)

theorem contDiffOn_invMetricCoord (i j : Fin (4 * (k + 1))) :
    ContDiffOn ℝ ∞ (fun p ↦ Q.invMetricCoord p i j) Q.norm.paramDom :=
  contDiffOn_spin_matrix_inv_entry Q.contDiffOn_metricCoord
    (fun _ hp ↦ Q.metricCoord_det_ne_zero hp) i j

theorem metricCoord_eq {y : M} (hy : y ∈ Q.norm.baseSet)
    {ξ : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hξ : ξ ∈ Metric.ball 0 Q.norm.radius) :
    let e_y := Q.norm.frameBasisAt (Q.norm.baseSet_subset_frameSet hy)
    Q.metricCoord (Q.norm.chartToV y, ξ) = normalMetricMatrix 𝓘(ℝ, E) M y e_y ξ := by
  intro e_y
  rw [metricCoord, Q.norm.expJacMat_transpose_mul_self hy hξ]
  ext i j
  rw [Matrix.gram_apply, OrthonormalBasis.coe_toBasis, normalMetricMatrix_apply]
  have hi : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * (k + 1)))) 𝓘(ℝ, E)
        (normalMap 𝓘(ℝ, E) M y e_y) ξ (EuclideanSpace.single i (1 : ℝ)) =
      mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, E) y) 𝓘(ℝ, E) (riemannianExp 𝓘(ℝ, E) M y)
        (e_y.repr.symm ξ) (e_y i) := by
    rw [← normalCoordinateField_normalMap (Q.norm.normalDomain y hy) e_y hξ i]
    have hv : e_y.repr.symm ξ ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) Q.norm.radius := by
      simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hξ
    rw [normalMap_eq_riemannianExp_repr_symm]
    exact (Q.norm.normalDomain y hy).normalCoordinateField_riemannianExp hv (e_y i)
  have hj : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * (k + 1)))) 𝓘(ℝ, E)
        (normalMap 𝓘(ℝ, E) M y e_y) ξ (EuclideanSpace.single j (1 : ℝ)) =
      mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, E) y) 𝓘(ℝ, E) (riemannianExp 𝓘(ℝ, E) M y)
        (e_y.repr.symm ξ) (e_y j) := by
    rw [← normalCoordinateField_normalMap (Q.norm.normalDomain y hy) e_y hξ j]
    have hv : e_y.repr.symm ξ ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) Q.norm.radius := by
      simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hξ
    rw [normalMap_eq_riemannianExp_repr_symm]
    exact (Q.norm.normalDomain y hy).normalCoordinateField_riemannianExp hv (e_y j)
  have hxp : normalMap 𝓘(ℝ, E) M y e_y ξ =
      riemannianExp 𝓘(ℝ, E) M y (e_y.repr.symm ξ) :=
    normalMap_eq_riemannianExp_repr_symm y e_y ξ
  have hinner : ∀ (z₁ z₂ : M) (_ : z₁ = z₂)
      (u₁ : TangentSpace 𝓘(ℝ, E) z₁) (u₂ : TangentSpace 𝓘(ℝ, E) z₂)
      (w₁ : TangentSpace 𝓘(ℝ, E) z₁) (w₂ : TangentSpace 𝓘(ℝ, E) z₂),
      (u₁ : E) = (u₂ : E) → (w₁ : E) = (w₂ : E) →
      @inner ℝ (TangentSpace 𝓘(ℝ, E) z₁) _ u₁ w₁ =
        @inner ℝ (TangentSpace 𝓘(ℝ, E) z₂) _ u₂ w₂ := by
    rintro _ _ rfl _ _ _ _ rfl rfl; rfl
  exact (hinner _ _ hxp _ _ _ _ hi hj).symm

theorem invMetricCoord_eq {y : M} (hy : y ∈ Q.norm.baseSet)
    {ξ : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hξ : ξ ∈ Metric.ball 0 Q.norm.radius) :
    let e_y := Q.norm.frameBasisAt (Q.norm.baseSet_subset_frameSet hy)
    Q.invMetricCoord (Q.norm.chartToV y, ξ) = normalInvMetricMatrix 𝓘(ℝ, E) M y e_y ξ := by
  intro e_y
  rw [invMetricCoord, normalInvMetricMatrix_def, Q.metricCoord_eq hy hξ]

/-- Normal-coordinate Christoffel symbols `Γ_{ij}^c(u, ξ)` via the coordinate Koszul formula. -/
def christoffelCoord (i j c : Fin (4 * (k + 1)))
    (p : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1)))) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin (4 * (k + 1)), Q.invMetricCoord p c l *
    (fderiv ℝ (fun p' ↦ Q.metricCoord p' j l) p (0, EuclideanSpace.single i (1 : ℝ)) +
     fderiv ℝ (fun p' ↦ Q.metricCoord p' i l) p (0, EuclideanSpace.single j (1 : ℝ)) -
     fderiv ℝ (fun p' ↦ Q.metricCoord p' i j) p (0, EuclideanSpace.single l (1 : ℝ)))

theorem contDiffOn_christoffelCoord (i j c : Fin (4 * (k + 1))) :
    ContDiffOn ℝ ∞ (Q.christoffelCoord i j c) Q.norm.paramDom := by
  refine contDiffOn_const.mul (ContDiffOn.sum fun l _ ↦ ?_)
  refine (Q.contDiffOn_invMetricCoord c l).mul ?_
  have hd : ∀ a b e : Fin (4 * (k + 1)),
      ContDiffOn ℝ ∞ (fun p ↦ fderiv ℝ (fun p' ↦ Q.metricCoord p' a b) p
        (0, EuclideanSpace.single e (1 : ℝ))) Q.norm.paramDom := fun a b e ↦
    ((Q.contDiffOn_metricCoord a b).fderiv_of_isOpen Q.norm.isOpen_paramDom (by simp)).clm_apply
      contDiffOn_const
  exact ((hd j l i).add (hd i l j)).sub (hd i j l)

theorem christoffelCoord_eq {y : M} (hy : y ∈ Q.norm.baseSet)
    {ξ : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hξ : ξ ∈ Metric.ball 0 Q.norm.radius)
    (i j c : Fin (4 * (k + 1))) :
    let e_y := Q.norm.frameBasisAt (Q.norm.baseSet_subset_frameSet hy)
    Q.christoffelCoord i j c (Q.norm.chartToV y, ξ) =
      normalChristoffel 𝓘(ℝ, E) M y (Metric.ball 0 Q.norm.radius) e_y i j c ξ := by
  intro e_y
  let u := Q.norm.chartToV y
  let h := Q.norm.normalDomain y hy
  let U := Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) Q.norm.radius
  let X : Fin (4 * (k + 1)) → Π z : M, TangentSpace 𝓘(ℝ, E) z :=
    fun a ↦ normalCoordinateField 𝓘(ℝ, E) M y U (e_y a)
  let q := normalMap 𝓘(ℝ, E) M y e_y ξ
  have hq : q ∈ riemannianExp 𝓘(ℝ, E) M y '' U := by
    have hv : e_y.repr.symm ξ ∈ U := by
      simpa only [U, Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hξ
    rw [show q = riemannianExp 𝓘(ℝ, E) M y (e_y.repr.symm ξ) from
      normalMap_eq_riemannianExp_repr_symm y e_y ξ]
    exact mem_image_of_mem _ hv
  have hderiv_g : ∀ a b e : Fin (4 * (k + 1)),
      mvfderiv 𝓘(ℝ, E) (fun z ↦ ⟪X a z, X b z⟫_ℝ) q (X e q) =
        fderiv ℝ (fun p' ↦ Q.metricCoord p' a b) (u, ξ)
          (0, EuclideanSpace.single e (1 : ℝ)) := by
    intro a b e
    let g_fn : EuclideanSpace ℝ (Fin (4 * (k + 1))) → ℝ :=
      fun ζ ↦ Q.metricCoord (u, ζ) a b
    have hg_cd : ContDiffOn ℝ ∞ g_fn (Metric.ball 0 Q.norm.radius) := by
      have hm : ContDiffOn ℝ ∞ (fun p' ↦ Q.metricCoord p' a b)
          (Q.norm.baseCoord ×ˢ Metric.ball 0 Q.norm.radius) :=
        Q.contDiffOn_metricCoord a b
      exact hm.comp (contDiffOn_const.prodMk contDiffOn_id)
        fun ζ hζ ↦ ⟨Q.norm.chartToV_mem_baseCoord hy, hζ⟩
    have hg_md : MDifferentiableAt
        𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * (k + 1)))) 𝓘(ℝ) g_fn ξ :=
      ((contMDiffOn_iff_contDiffOn.mpr hg_cd).contMDiffAt
        (Metric.isOpen_ball.mem_nhds hξ)).mdifferentiableAt (by simp)
    have hnm_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * (k + 1)))) 𝓘(ℝ, E)
        (normalMap 𝓘(ℝ, E) M y e_y) ξ :=
      ((contMDiffOn_normalMap h e_y).contMDiffAt
        (Metric.isOpen_ball.mem_nhds hξ)).mdifferentiableAt (by simp)
    have hcomp_ev : (fun ζ ↦ ⟪X a (normalMap 𝓘(ℝ, E) M y e_y ζ),
          X b (normalMap 𝓘(ℝ, E) M y e_y ζ)⟫_ℝ) =ᶠ[𝓝 ξ] g_fn := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hξ] with ζ hζ
      dsimp only [g_fn, X]
      rw [normalCoordinateField_normalMap h e_y hζ a,
        normalCoordinateField_normalMap h e_y hζ b,
        ← normalMetricMatrix_apply, Q.metricCoord_eq hy hζ]
    have hXeq : X e q = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * (k + 1)))) 𝓘(ℝ, E)
        (normalMap 𝓘(ℝ, E) M y e_y) ξ (EuclideanSpace.single e (1 : ℝ)) :=
      normalCoordinateField_normalMap h e_y hξ e
    have hfz_md :
        MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun z ↦ ⟪X a z, X b z⟫_ℝ) q := by
      let logFn := fun z ↦ e_y.repr (riemannianLog 𝓘(ℝ, E) M y U z)
      have hlog_cd : ContMDiffOn 𝓘(ℝ, E)
          𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * (k + 1)))) ∞ logFn
          (riemannianExp 𝓘(ℝ, E) M y '' U) :=
        e_y.repr.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn
          h.contMDiffOn_riemannianLog
      have hg_m : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * (k + 1)))) 𝓘(ℝ) ∞
          g_fn (Metric.ball 0 Q.norm.radius) := contMDiffOn_iff_contDiffOn.mpr hg_cd
      have hmap : MapsTo logFn (riemannianExp 𝓘(ℝ, E) M y '' U)
          (Metric.ball 0 Q.norm.radius) := by
        rintro _ ⟨v, hv, rfl⟩
        change e_y.repr (riemannianLog 𝓘(ℝ, E) M y U (riemannianExp 𝓘(ℝ, E) M y v)) ∈
          Metric.ball 0 Q.norm.radius
        rw [h.riemannianLog_riemannianExp hv]
        simpa only [U, Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hv
      have hcomp_md : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun z ↦ g_fn (logFn z))
          (riemannianExp 𝓘(ℝ, E) M y '' U) :=
        hg_m.comp hlog_cd hmap
      have hev : (fun z ↦ ⟪X a z, X b z⟫_ℝ) =ᶠ[𝓝 q] fun z ↦ g_fn (logFn z) := by
        filter_upwards [h.isOpen_image.mem_nhds hq] with z hz
        obtain ⟨v, hv, rfl⟩ := hz
        have hζ : e_y.repr v ∈ Metric.ball 0 Q.norm.radius := by
          simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hv
        dsimp only [g_fn, logFn, X]
        rw [h.riemannianLog_riemannianExp hv]
        have hnm : normalMap 𝓘(ℝ, E) M y e_y (e_y.repr v) = riemannianExp 𝓘(ℝ, E) M y v := by
          rw [normalMap_eq_riemannianExp_repr_symm, LinearIsometryEquiv.symm_apply_apply]
        rw [Q.metricCoord_eq hy hζ, normalMetricMatrix_apply]
        rw [← hnm, normalCoordinateField_normalMap h e_y hζ a,
          normalCoordinateField_normalMap h e_y hζ b]
      exact ((hcomp_md.contMDiffAt (h.isOpen_image.mem_nhds hq)).mdifferentiableAt
        (by simp)).congr_of_eventuallyEq hev
    have hchain := mvfderiv_comp_apply ξ hfz_md hnm_md (EuclideanSpace.single e (1 : ℝ))
    rw [← hXeq] at hchain
    dsimp only [Function.comp_def] at hchain
    rw [← hchain, hcomp_ev.mvfderiv_eq, mvfderiv_eq_fderiv]
    have hm_cd : ContDiffOn ℝ ∞ (fun p' ↦ Q.metricCoord p' a b)
        (Q.norm.baseCoord ×ˢ Metric.ball 0 Q.norm.radius) :=
      Q.contDiffOn_metricCoord a b
    exact spin_fderiv_curry_snd_eq Q.norm.isOpen_baseCoord Metric.isOpen_ball hm_cd
      (Q.norm.chartToV_mem_baseCoord hy) hξ (EuclideanSpace.single e (1 : ℝ))
  have hinv : Q.invMetricCoord (Q.norm.chartToV y, ξ) =
      normalInvMetricMatrix 𝓘(ℝ, E) M y e_y ξ := Q.invMetricCoord_eq hy hξ
  rw [christoffelCoord, normalChristoffel_def, hinv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hl := two_inner_leviCivitaConnection_eq_koszul
    (h.mdifferentiableAt_normalCoordinateField (e_y i) hq)
    (h.mdifferentiableAt_normalCoordinateField (e_y j) hq)
    (h.mdifferentiableAt_normalCoordinateField (e_y l) hq)
  rw [TauCeti.Manifold.koszul_apply,
    mlieBracket_normalCoordinateField_eq_zero_of_mem h (e_y i) (e_y j) hq,
    mlieBracket_normalCoordinateField_eq_zero_of_mem h (e_y i) (e_y l) hq,
    mlieBracket_normalCoordinateField_eq_zero_of_mem h (e_y j) (e_y l) hq,
    inner_zero_left, inner_zero_left, inner_zero_left, add_zero, sub_zero, sub_zero] at hl
  have hi_jl := hderiv_g j l i
  have hj_il := hderiv_g i l j
  have hl_ij := hderiv_g i j l
  dsimp only [u] at hi_jl hj_il hl_ij
  rw [← hi_jl, ← hj_il, ← hl_ij]
  have hsymm_il : (fun z ↦ ⟪X l z, X i z⟫_ℝ) = fun z ↦ ⟪X i z, X l z⟫_ℝ :=
    funext fun z ↦ real_inner_comm _ _
  have hinner_eq : ⟪leviCivitaConnection 𝓘(ℝ, E) M (X j) q (X i q), X l q⟫_ℝ =
      (1 / 2 : ℝ) * (mvfderiv 𝓘(ℝ, E) (fun z ↦ ⟪X j z, X l z⟫_ℝ) q (X i q) +
        mvfderiv 𝓘(ℝ, E) (fun z ↦ ⟪X l z, X i z⟫_ℝ) q (X j q) -
        mvfderiv 𝓘(ℝ, E) (fun z ↦ ⟪X i z, X j z⟫_ℝ) q (X l q)) := by
    linarith
  rw [hsymm_il] at hinner_eq
  dsimp only [q, X, U] at hinner_eq ⊢
  rw [mul_left_comm (1 / 2 : ℝ)]
  congr 1
  exact hinner_eq.symm

/-- Local connection coefficients of `spinCov P S` in `Q.spinFrame` along `Q.norm.frame`. -/
def spinFrameConn (d : Fin (4 * (k + 1))) (r b : Fin (Module.finrank ℝ (Fpos × Fneg)))
    (x : M) : ℝ :=
  ⟪Q.spinFrame r x, spinCov P S (Q.spinFrame b) x (Q.norm.frame d x)⟫_ℝ

theorem contMDiffOn_spinFrameConn (d : Fin (4 * (k + 1)))
    (r b : Fin (Module.finrank ℝ (Fpos × Fneg))) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (Q.spinFrameConn d r b) Q.norm.frameSet := by
  let _ : S.covPos.ContMDiffCovariantDerivative ∞ := S.contMDiffPos
  let _ : S.covNeg.ContMDiffCovariantDerivative ∞ := S.contMDiffNeg
  have hcovOn := _root_.CovariantDerivative.contMDiffCovariantDerivativeOn_of_isOpen
    (spinCov P S) (F := Fpos × Fneg) (n := (⊤ : ℕ∞)) Q.norm.isOpen_frameSet
  have hsb : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun x ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) x (Q.spinFrame b x))
      Q.norm.frameSet :=
    Q.isLocalFrame_spin.contMDiffOn b
  have hcov_b : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun x ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) x
        (spinCov P S (Q.spinFrame b) x (Q.norm.frame d x))) Q.norm.frameSet :=
    (hcovOn.contMDiff hsb).clm_bundle_apply (Q.norm.isLocalFrame.contMDiffOn d)
  exact ContMDiffOn.inner_bundle (IB := 𝓘(ℝ, E)) (F := Fpos × Fneg)
    (Q.isLocalFrame_spin.contMDiffOn r) hcov_b

/-- Matrix of the synchronous spin connection 1-form `spinSynchronousConnForm` in
`Q.spinFrame` on `Q.norm.paramDom`. -/
def spinSyncConnMat (i : Fin (4 * (k + 1)))
    (p : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1)))) :
    Matrix (Fin (Module.finrank ℝ (Fpos × Fneg)))
      (Fin (Module.finrank ℝ (Fpos × Fneg))) ℝ :=
  Matrix.of fun c a ↦
    ∑ r : Fin (Module.finrank ℝ (Fpos × Fneg)), Q.spinRadialMat p r c *
      (fderiv ℝ (fun p' ↦ Q.spinRadialMat p' r a) p (0, EuclideanSpace.single i (1 : ℝ)) +
        ∑ b : Fin (Module.finrank ℝ (Fpos × Fneg)), ∑ d : Fin (4 * (k + 1)),
          Q.spinRadialMat p b a * Q.norm.expJacMat p d i *
            Q.spinFrameConn d r b (Q.norm.expMap p))

/-- Synchronous spin connection 1-form on `SpinCoordSpace Fpos Fneg` over `Q.norm.paramDom`. -/
def spinSyncConnCoord (i : Fin (4 * (k + 1)))
    (p : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1)))) :
    SpinEndCoord Fpos Fneg :=
  spinMatToCLM (Q.spinSyncConnMat i p)

theorem contDiffOn_spinSyncConnMat (i : Fin (4 * (k + 1)))
    (c a : Fin (Module.finrank ℝ (Fpos × Fneg))) :
    ContDiffOn ℝ ∞ (fun p ↦ Q.spinSyncConnMat i p c a) Q.norm.paramDom := by
  dsimp only [spinSyncConnMat, Matrix.of_apply]
  refine ContDiffOn.sum fun r _ ↦ ?_
  refine (Q.contDiffOn_spinRadialMat r c).mul ?_
  have hd : ContDiffOn ℝ ∞ (fun p ↦ fderiv ℝ (fun p' ↦ Q.spinRadialMat p' r a) p
      (0, EuclideanSpace.single i (1 : ℝ))) Q.norm.paramDom :=
    ((Q.contDiffOn_spinRadialMat r a).fderiv_of_isOpen Q.norm.isOpen_paramDom (by simp)).clm_apply
      contDiffOn_const
  refine hd.add (ContDiffOn.sum fun b _ ↦ ContDiffOn.sum fun d _ ↦ ?_)
  have hfc : ContDiffOn ℝ ∞ (fun p ↦ Q.spinFrameConn d r b (Q.norm.expMap p))
      Q.norm.paramDom := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (Q.contMDiffOn_spinFrameConn d r b).comp Q.norm.contMDiffOn_expMap
      (fun _ hp ↦ Q.norm.expMap_mem_frameSet hp)
  exact (((Q.contDiffOn_spinRadialMat b a).mul (Q.norm.contDiffOn_expJacMat d i)).mul hfc)

theorem contDiffOn_spinSyncConnCoord (i : Fin (4 * (k + 1))) :
    ContDiffOn ℝ ∞ (Q.spinSyncConnCoord i) Q.norm.paramDom :=
  contDiffOn_spinMatToCLM fun c a ↦ Q.contDiffOn_spinSyncConnMat i c a

theorem spinSyncConnCoord_eq {y : M} (hy : y ∈ Q.norm.baseSet)
    {ξ : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hξ : ξ ∈ Metric.ball 0 Q.norm.radius)
    (i : Fin (4 * (k + 1))) :
    let h := Q.norm.normalDomain y hy
    let hcov_ball := fun _v hv ↦ Q.hasRadialFrameCover hy hv
    let e_y := Q.norm.frameBasisAt (Q.norm.baseSet_subset_frameSet hy)
    let hy_fr := Q.norm.baseSet_subset_frameSet hy
    Q.spinSyncConnCoord i (Q.norm.chartToV y, ξ) =
      spinFrameKernelCoord Q Q hy_fr hy_fr
        (spinSynchronousConnForm P S h hcov_ball e_y i ξ) := by
  intro h hcov_ball e_y hy_fr
  let _ : S.covPos.ContMDiffCovariantDerivative ∞ := S.contMDiffPos
  let _ : S.covNeg.ContMDiffCovariantDerivative ∞ := S.contMDiffNeg
  let u := Q.norm.chartToV y
  let v := e_y.repr.symm ξ
  let x := riemannianExp 𝓘(ℝ, E) M y v
  let Vy := riemannianExp 𝓘(ℝ, E) M y '' Metric.ball 0 Q.norm.radius
  have hv : v ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) Q.norm.radius := by
    simpa only [v, Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hξ
  have hxVy : x ∈ Vy := mem_image_of_mem _ hv
  have hVy_open : IsOpen Vy := h.isOpen_image
  have hVy_sub : Vy ⊆ Q.norm.frameSet := by
    rintro _ ⟨w, hw, rfl⟩; exact Q.norm.exp_mapsTo y hy w hw
  have hxW : x ∈ Q.norm.frameSet := hVy_sub hxVy
  have hxp : Q.norm.expMap (u, ξ) = x := Q.norm.expMap_eq_riemannianExp hy ξ
  have he_eq : frameOrthonormalBasis Q.norm.isLocalFrame Q.norm.orthonormal hy_fr = e_y :=
    DFunLike.ext _ _ fun j ↦ by
      rw [frameOrthonormalBasis_apply, NormalFramePatch.frameBasisAt_apply]
  have hXi_eq : normalCoordinateField 𝓘(ℝ, E) M y (Metric.ball 0 Q.norm.radius) (e_y i) x =
      ∑ d : Fin (4 * (k + 1)), Q.norm.expJacMat (u, ξ) d i • Q.norm.frame d x := by
    let Xi := normalCoordinateField 𝓘(ℝ, E) M y (Metric.ball 0 Q.norm.radius) (e_y i) x
    have hx_fr : x ∈ Q.norm.frameSet := hxW
    let ex := Q.norm.frameBasisAt hx_fr
    change Xi = _
    rw [← ex.sum_repr' Xi]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [NormalFramePatch.frameBasisAt_apply]
    congr 1
    have hmf := Q.norm.mfderiv_expMap_single hy hξ i
    have hXi_mf : Xi = mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, E) y) 𝓘(ℝ, E)
        (riemannianExp 𝓘(ℝ, E) M y) v (e_y i) := by
      simpa only [Xi, x, v, NormalFramePatch.frameBasisAt_apply] using
        h.normalCoordinateField_riemannianExp hv (e_y i)
    rw [Q.norm.expJacMat_apply]
    dsimp only [u]
    rw [← Q.norm.frameBasisAt_apply (Q.norm.baseSet_subset_frameSet hy) i] at hmf
    have hinner : ∀ (z₁ z₂ : M) (_ : z₁ = z₂)
        (w₁ : TangentSpace 𝓘(ℝ, E) z₁) (w₂ : TangentSpace 𝓘(ℝ, E) z₂),
        (w₁ : E) = (w₂ : E) →
        @inner ℝ (TangentSpace 𝓘(ℝ, E) z₁) _ (Q.norm.frame d z₁) w₁ =
          @inner ℝ (TangentSpace 𝓘(ℝ, E) z₂) _ (Q.norm.frame d z₂) w₂ := by
      rintro _ _ rfl _ _ rfl; rfl
    exact (hinner _ _ hxp _ Xi (hmf.trans hXi_mf.symm)).symm
  have hinner_coord : ∀ a c : Fin (Module.finrank ℝ (Fpos × Fneg)),
      ⟪Q.spinFrame c y,
        spinSynchronousConnForm P S h hcov_ball e_y i ξ (Q.spinFrame a y)⟫_ℝ =
        Q.spinSyncConnMat i (u, ξ) c a := by
    intro a c
    rw [spinSynchronousConnForm_apply P S h hcov_ball e_y i hξ]
    rw [synchronousConnForm_apply (spinCov P S) (isMetricCompatible_spinCov P S)
      h hcov_ball e_y i hξ (Q.spinFrame a y)]
    let φ : Fin (Module.finrank ℝ (Fpos × Fneg)) → M → ℝ :=
      fun r z ↦ Q.spinRadialMat (u, Q.norm.logMap (y, z)) r a
    have hφ_md : ∀ r, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (φ r) x := fun r ↦ by
      have hlog_cd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * (k + 1)))) ∞
          (fun z ↦ Q.norm.logMap (y, z)) Vy :=
        Q.norm.contMDiffOn_logMap.comp ((contMDiffOn_const (c := y)).prodMk contMDiffOn_id)
          (fun z hz ↦ (Q.norm.mem_dom_iff (y, z)).mpr ⟨hy, hz⟩)
      have hpair_cd := (contMDiffOn_const (c := u)).prodMk_space hlog_cd
      have hpair_maps : MapsTo (fun z ↦ (u, Q.norm.logMap (y, z))) Vy Q.norm.paramDom := by
        rintro _ ⟨w, hw, rfl⟩
        refine ⟨Q.norm.chartToV_mem_baseCoord hy, ?_⟩
        dsimp only
        rw [Q.norm.logMap_eq y hy w hw, he_eq, Metric.mem_ball, dist_zero_right,
          LinearIsometryEquiv.norm_map]
        simpa [Metric.mem_ball, dist_zero_right] using hw
      have hrm_cd := Q.contDiffOn_spinRadialMat r a
      have hφ_cd := (contMDiffOn_iff_contDiffOn.mpr hrm_cd).comp hpair_cd hpair_maps
      exact (hφ_cd.contMDiffAt (hVy_open.mem_nhds hxVy)).mdifferentiableAt (by simp)
    have hsb_md : ∀ r, MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg))
        (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z (Q.spinFrame r z)) x :=
      fun r ↦ ((Q.isLocalFrame_spin.contMDiffOn r).contMDiffAt
        (Q.norm.isOpen_frameSet.mem_nhds hxW)).mdifferentiableAt (by simp)
    let σ : Fin (Module.finrank ℝ (Fpos × Fneg)) → Π z : M, SpinSpace P z :=
      fun r ↦ φ r • Q.spinFrame r
    have hσ_md : ∀ r, MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg))
        (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z (σ r z)) x :=
      fun r ↦ (hφ_md r).smul_section (hsb_md r)
    let Rψ := radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S)
      Q.norm.radius (Q.spinFrame a y)
    have hRψ_md : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg))
        (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z (Rψ z)) x :=
      ((contMDiffOn_radialParallelBundle_section (spinCov P S)
        (isMetricCompatible_spinCov P S) h hcov_ball (Q.spinFrame a y)).contMDiffAt
          (hVy_open.mem_nhds hxVy)).mdifferentiableAt (by simp)
    have hRψ_eq : ∀ z ∈ Vy, Rψ z = (∑ r, σ r) z := by
      rintro _ ⟨w, hw, rfl⟩
      have hwξ : e_y.repr w ∈ Metric.ball 0 Q.norm.radius := by
        simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hw
      have hpar := Q.spinParallel_eq_sum hy hwξ a
      dsimp only at hpar
      simp only [e_y] at hpar
      rw [LinearIsometryEquiv.symm_apply_apply] at hpar
      have hrad_sec : Rψ (riemannianExp 𝓘(ℝ, E) M y w) =
          spinParallel P S y w (Q.spinFrame a y) :=
        radialParallelSection_riemannianExp (spinCov P S) (isMetricCompatible_spinCov P S)
          h (Q.spinFrame a y) hw
      rw [hrad_sec, hpar, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change Q.spinRadialMat (u, e_y.repr w) r a •
          Q.spinFrame r (riemannianExp 𝓘(ℝ, E) M y w) =
        Q.spinRadialMat (u, Q.norm.logMap (y, riemannianExp 𝓘(ℝ, E) M y w)) r a •
          Q.spinFrame r (riemannianExp 𝓘(ℝ, E) M y w)
      rw [Q.norm.logMap_eq y hy w hw, he_eq]
    have hsum_md : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg))
        (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z ((∑ r, σ r) z)) x := by
      simpa [Finset.sum_apply] using
        MDifferentiableAt.sum_section (F := Fpos × Fneg) (t := fun r z ↦ σ r z)
          (s := Finset.univ) (fun r _ ↦ hσ_md r)
    have hcongr := ((spinCov P S).isCovariantDerivativeOnUniv.mono (subset_univ Vy)).congr_of_eqOn
      hRψ_md hsum_md (hVy_open.mem_nhds hxVy) hRψ_eq
    have hcov_sum := covariantDerivative_sum (spinCov P S).isCovariantDerivativeOnUniv (mem_univ x)
      (s := Finset.univ) (fun r _ ↦ hσ_md r)
    have hderiv_φ : ∀ r,
        mvfderiv 𝓘(ℝ, E) (φ r) x
            (normalCoordinateField 𝓘(ℝ, E) M y (Metric.ball 0 Q.norm.radius) (e_y i) x) =
          fderiv ℝ (fun p' ↦ Q.spinRadialMat p' r a) (u, ξ)
            (0, EuclideanSpace.single i (1 : ℝ)) := by
      intro r
      let g : EuclideanSpace ℝ (Fin (4 * (k + 1))) → ℝ :=
        fun ζ ↦ Q.spinRadialMat (u, ζ) r a
      let g' : TangentSpace 𝓘(ℝ, E) y → ℝ := fun w ↦ g (e_y.repr w)
      have hφ_ev : φ r =ᶠ[𝓝 x]
          (g' ∘ riemannianLog 𝓘(ℝ, E) M y (Metric.ball 0 Q.norm.radius)) := by
        filter_upwards [hVy_open.mem_nhds hxVy] with z hz
        obtain ⟨w, hw, rfl⟩ := hz
        change Q.spinRadialMat (u, Q.norm.logMap (y, riemannianExp 𝓘(ℝ, E) M y w)) r a =
          Q.spinRadialMat (u, e_y.repr (riemannianLog 𝓘(ℝ, E) M y (Metric.ball 0 Q.norm.radius)
            (riemannianExp 𝓘(ℝ, E) M y w))) r a
        rw [Q.norm.logMap_eq y hy w hw, he_eq, h.riemannianLog_riemannianExp hw]
      have hrm_cd : ContDiffOn ℝ ∞ (fun p' ↦ Q.spinRadialMat p' r a)
          (Q.norm.baseCoord ×ˢ Metric.ball 0 Q.norm.radius) :=
        Q.contDiffOn_spinRadialMat r a
      have hg_cd : ContDiffOn ℝ ∞ g (Metric.ball 0 Q.norm.radius) :=
        hrm_cd.comp (contDiffOn_const.prodMk contDiffOn_id)
          (fun z hz ↦ ⟨Q.norm.chartToV_mem_baseCoord hy, hz⟩)
      have hg_diff : DifferentiableAt ℝ g (e_y.repr v) := by
        rw [LinearIsometryEquiv.apply_symm_apply]
        exact (hg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hξ)).differentiableAt (by simp)
      have hg'_diff : DifferentiableAt ℝ g' v :=
        hg_diff.comp v e_y.repr.toContinuousLinearEquiv.differentiableAt
      have hlog_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace 𝓘(ℝ, E) y)
          (riemannianLog 𝓘(ℝ, E) M y (Metric.ball 0 Q.norm.radius)) x :=
        (h.contMDiffOn_riemannianLog.contMDiffAt (hVy_open.mem_nhds hxVy)).mdifferentiableAt
          (by simp)
      rw [hφ_ev.mvfderiv_eq,
        mvfderiv_comp_apply_of_differentiableAt
          (by simpa [x, h.riemannianLog_riemannianExp hv] using hg'_diff) hlog_md _,
        h.riemannianLog_riemannianExp hv, h.normalCoordinateField_riemannianExp hv (e_y i)]
      have hchain_log := (hlog_md.hasMFDerivAt.comp v
        ((contMDiffAt_riemannianExp (h.subset_expDomain hv)).mdifferentiableAt
          (by simp)).hasMFDerivAt).mfderiv
      have hid : riemannianLog 𝓘(ℝ, E) M y (Metric.ball 0 Q.norm.radius) ∘
          riemannianExp 𝓘(ℝ, E) M y =ᶠ[𝓝 v] id := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hv] with z hz
        exact h.riemannianLog_riemannianExp hz
      have hcomp_id :
          mvfderiv 𝓘(ℝ, E) (riemannianLog 𝓘(ℝ, E) M y (Metric.ball 0 Q.norm.radius)) x
            (mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, E) y) 𝓘(ℝ, E)
              (riemannianExp 𝓘(ℝ, E) M y) v (e_y i)) =
          e_y i := by
        have h1 := congrArg (fun L ↦ L (e_y i)) hchain_log
        rw [hid.mfderiv_eq, mfderiv_id] at h1
        rw [mvfderiv_apply_eq_mfderiv_apply]
        exact h1.symm
      rw [hcomp_id, spin_fderiv_comp_repr_eq e_y hg_diff, LinearIsometryEquiv.apply_symm_apply]
      have he_single : e_y.repr (e_y i) = EuclideanSpace.single i (1 : ℝ) :=
        e_y.repr_self i
      rw [he_single]
      exact spin_fderiv_curry_snd_eq Q.norm.isOpen_baseCoord Metric.isOpen_ball hrm_cd
        (Q.norm.chartToV_mem_baseCoord hy) hξ (EuclideanSpace.single i (1 : ℝ))
    have hv_sum : (∑ j, ξ j • e_y j) = v := e_y.sum_repr_symm ξ
    have hnm_eq : normalMap 𝓘(ℝ, E) M y e_y ξ = x := by
      rw [normalMap_eq_riemannianExp_repr_symm]
    have hinner_symm :
        ⟪Q.spinFrame c y,
          (spinParallel P S y (∑ j, ξ j • e_y j)).symm
            (spinCov P S Rψ (normalMap 𝓘(ℝ, E) M y e_y ξ)
              (normalCoordinateField 𝓘(ℝ, E) M y (Metric.ball 0 Q.norm.radius) (e_y i)
                (normalMap 𝓘(ℝ, E) M y e_y ξ)))⟫_ℝ =
        ⟪spinParallel P S y v (Q.spinFrame c y),
          spinCov P S Rψ x
            (normalCoordinateField 𝓘(ℝ, E) M y
              (Metric.ball 0 Q.norm.radius) (e_y i) x)⟫_ℝ := by
      have h_aux : ∀ (w : TangentSpace 𝓘(ℝ, E) y), w = v →
          ⟪Q.spinFrame c y,
            (spinParallel P S y w).symm
              (spinCov P S Rψ (riemannianExp 𝓘(ℝ, E) M y w)
                (normalCoordinateField 𝓘(ℝ, E) M y (Metric.ball 0 Q.norm.radius) (e_y i)
                  (riemannianExp 𝓘(ℝ, E) M y w)))⟫_ℝ =
          ⟪spinParallel P S y v (Q.spinFrame c y),
            spinCov P S Rψ x
              (normalCoordinateField 𝓘(ℝ, E) M y
                (Metric.ball 0 Q.norm.radius) (e_y i) x)⟫_ℝ := by
        rintro w rfl
        rw [real_inner_comm]
        exact (inner_radialParallelBundle_symm_frame (spinCov P S)
          (isMetricCompatible_spinCov P S) y v _ (Q.spinFrame c y)).trans (real_inner_comm _ _)
      exact h_aux (∑ j, ξ j • e_y j) hv_sum
    have hφ_x : ∀ r, φ r x = Q.spinRadialMat (u, ξ) r a := fun r ↦ by
      change Q.spinRadialMat (u, Q.norm.logMap (y, riemannianExp 𝓘(ℝ, E) M y v)) r a = _
      rw [Q.norm.logMap_eq y hy v hv, he_eq, LinearIsometryEquiv.apply_symm_apply]
    change ⟪Q.spinFrame c y,
        (spinParallel P S y (∑ j, ξ j • e_y j)).symm
          (spinCov P S Rψ (normalMap 𝓘(ℝ, E) M y e_y ξ)
            (normalCoordinateField 𝓘(ℝ, E) M y (Metric.ball 0 Q.norm.radius) (e_y i)
              (normalMap 𝓘(ℝ, E) M y e_y ξ)))⟫_ℝ = _
    rw [hinner_symm, Q.spinParallel_eq_sum hy hξ c, hcongr, hcov_sum,
      FunLike.coe_sum, Finset.sum_apply, sum_inner]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [real_inner_smul_left]
    congr 1
    rw [inner_sum]
    have hterm : ∀ b : Fin (Module.finrank ℝ (Fpos × Fneg)),
        ⟪Q.spinFrame r x, spinCov P S (σ b) x
          (normalCoordinateField 𝓘(ℝ, E) M y (Metric.ball 0 Q.norm.radius) (e_y i) x)⟫_ℝ =
          (if b = r then fderiv ℝ (fun p' ↦ Q.spinRadialMat p' r a) (u, ξ)
              (0, EuclideanSpace.single i (1 : ℝ)) else 0) +
          ∑ d : Fin (4 * (k + 1)), Q.spinRadialMat (u, ξ) b a *
            Q.norm.expJacMat (u, ξ) d i * Q.spinFrameConn d r b (Q.norm.expMap (u, ξ)) := by
      intro b
      rw [(spinCov P S).covariantDerivative_smul_section_apply (hφ_md b) (hsb_md b) _,
        inner_add_right, real_inner_smul_right, real_inner_smul_right, hφ_x b, hderiv_φ b,
        hXi_eq, map_sum, inner_sum, Finset.mul_sum, add_comm]
      congr 1
      · by_cases hbr : b = r
        · subst hbr
          simp [(Q.orthonormal_spin x hxW).1 b]
        · simp [hbr, Ne.symm hbr, orthonormal_iff_ite.mp (Q.orthonormal_spin x hxW) r b]
      · refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [map_smul, real_inner_smul_right, ← spinFrameConn, hxp, mul_assoc]
    have hsum_eq :
        (∑ b, ⟪Q.spinFrame r x, spinCov P S (σ b) x
          (normalCoordinateField 𝓘(ℝ, E) M y (Metric.ball 0 Q.norm.radius) (e_y i) x)⟫_ℝ) =
          ∑ b : Fin (Module.finrank ℝ (Fpos × Fneg)),
            ((if b = r then fderiv ℝ (fun p' ↦ Q.spinRadialMat p' r a) (u, ξ)
                (0, EuclideanSpace.single i (1 : ℝ)) else 0) +
            ∑ d : Fin (4 * (k + 1)), Q.spinRadialMat (u, ξ) b a *
              Q.norm.expJacMat (u, ξ) d i * Q.spinFrameConn d r b (Q.norm.expMap (u, ξ))) :=
      Finset.sum_congr rfl fun b _ ↦ hterm b
    have hsum_ite : (∑ b : Fin (Module.finrank ℝ (Fpos × Fneg)),
        (if b = r then fderiv ℝ (fun p' ↦ Q.spinRadialMat p' r a) (u, ξ)
          (0, EuclideanSpace.single i (1 : ℝ)) else 0)) =
        fderiv ℝ (fun p' ↦ Q.spinRadialMat p' r a) (u, ξ)
          (0, EuclideanSpace.single i (1 : ℝ)) := by
      simp
    rw [hsum_eq, Finset.sum_add_distrib, hsum_ite]
  ext w c
  have hw : w = ∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
      w a • EuclideanSpace.single a (1 : ℝ) := by
    ext b; simp [EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hw]
  conv_rhs => rw [hw]
  simp only [map_sum, map_smul]
  refine congrArg (fun z : SpinCoordSpace Fpos Fneg ↦ z c)
    (Finset.sum_congr rfl fun a _ ↦ congrArg (w a • ·) ?_)
  ext d
  change (spinMatToCLM (Q.spinSyncConnMat i (u, ξ)) (EuclideanSpace.single a (1 : ℝ))) d =
    (Q.spinBasisAt hy_fr).repr (spinSynchronousConnForm P S h hcov_ball e_y i ξ
      ((Q.spinBasisAt hy_fr).repr.symm (EuclideanSpace.single a (1 : ℝ)))) d
  have hrep : (Q.spinBasisAt hy_fr).repr.symm (EuclideanSpace.single a (1 : ℝ)) =
      Q.spinFrame a y := by
    rw [← Q.spinBasisAt_apply hy_fr a, ← (Q.spinBasisAt hy_fr).repr_self a,
      LinearIsometryEquiv.symm_apply_apply]
  rw [hrep, (Q.spinBasisAt hy_fr).repr_apply_apply, Q.spinBasisAt_apply hy_fr d, hinner_coord a d]
  simp [spinMatToCLM_apply_single, EuclideanSpace.single, Pi.single_apply]

/-! ### 3. Conjugated spin Laplacian and jointly smooth transport coefficients -/

/-- Coordinate synchronous spin covariant derivative on `SpinEndCoord Fpos Fneg`-valued
families over `Q.norm.paramDom`. -/
def spinSyncCovDerivCoord (i : Fin (4 * (k + 1)))
    (T : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1))) →
      SpinEndCoord Fpos Fneg)
    (p : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1)))) :
    SpinEndCoord Fpos Fneg :=
  fderiv ℝ T p (0, EuclideanSpace.single i (1 : ℝ)) +
    (Q.spinSyncConnCoord i p).comp (T p)

theorem spinSyncCovDerivCoord_def (i : Fin (4 * (k + 1)))
    (T : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1))) →
      SpinEndCoord Fpos Fneg)
    (p : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1)))) :
    Q.spinSyncCovDerivCoord i T p =
      fderiv ℝ T p (0, EuclideanSpace.single i (1 : ℝ)) +
        (Q.spinSyncConnCoord i p).comp (T p) :=
  rfl

theorem contDiffOn_spinSyncCovDerivCoord (i : Fin (4 * (k + 1)))
    {T : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1))) →
      SpinEndCoord Fpos Fneg}
    (hT : ContDiffOn ℝ ∞ T Q.norm.paramDom) :
    ContDiffOn ℝ ∞ (Q.spinSyncCovDerivCoord i T) Q.norm.paramDom := by
  refine ((hT.fderiv_of_isOpen Q.norm.isOpen_paramDom (by simp)).clm_apply
    contDiffOn_const).add ?_
  let compCLM := ContinuousLinearMap.compL ℝ (SpinCoordSpace Fpos Fneg)
    (SpinCoordSpace Fpos Fneg) (SpinCoordSpace Fpos Fneg)
  exact ((contDiffOn_const (c := compCLM)).clm_apply
    (Q.contDiffOn_spinSyncConnCoord i)).clm_apply hT

private def spinKernelEndConjCLM {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Q : SpinFramePatch hdim o P S) {y : M}
    (hy : y ∈ Q.norm.frameSet) :
    (SpinSpace P y →L[ℝ] SpinSpace P y) →L[ℝ] SpinEndCoord Fpos Fneg :=
  ((ContinuousLinearMap.compL ℝ (SpinCoordSpace Fpos Fneg) (SpinSpace P y)
      (SpinCoordSpace Fpos Fneg)) (spinToFrame Q hy)).comp
    (((ContinuousLinearMap.compL ℝ (SpinCoordSpace Fpos Fneg) (SpinSpace P y)
      (SpinSpace P y)).flip) (frameToSpin Q hy))

private theorem spinKernelEndConjCLM_apply {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Q : SpinFramePatch hdim o P S) {y : M}
    (hy : y ∈ Q.norm.frameSet) (A : SpinSpace P y →L[ℂ] SpinSpace P y) :
    spinKernelEndConjCLM Q hy (A.restrictScalars ℝ) =
      spinFrameKernelCoord Q Q hy hy A := by
  ext v; rfl

theorem spinSyncCovDerivCoord_eq (i : Fin (4 * (k + 1)))
    {T : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1))) →
      SpinEndCoord Fpos Fneg}
    (hT : ContDiffOn ℝ ∞ T Q.norm.paramDom) {y : M} (hy : y ∈ Q.norm.baseSet)
    {T_y : TangentSpace 𝓘(ℝ, E) y → (SpinSpace P y →L[ℂ] SpinSpace P y)}
    (hT_y : ContDiffOn ℝ ∞ (fun v ↦ (T_y v).restrictScalars ℝ)
      (Metric.ball 0 Q.norm.radius))
    (hT_eq : ∀ ζ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (4 * (k + 1)))) Q.norm.radius,
      T (Q.norm.chartToV y, ζ) =
        spinFrameKernelCoord Q Q (Q.norm.baseSet_subset_frameSet hy)
          (Q.norm.baseSet_subset_frameSet hy)
          (T_y ((Q.norm.frameBasisAt (Q.norm.baseSet_subset_frameSet hy)).repr.symm ζ)))
    {ξ : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hξ : ξ ∈ Metric.ball 0 Q.norm.radius) :
    let h := Q.norm.normalDomain y hy
    let hcov_ball := fun _v hv ↦ Q.hasRadialFrameCover hy hv
    let hy_fr := Q.norm.baseSet_subset_frameSet hy
    let e_y := Q.norm.frameBasisAt hy_fr
    Q.spinSyncCovDerivCoord i T (Q.norm.chartToV y, ξ) =
      spinFrameKernelCoord Q Q hy_fr hy_fr
        (spinSyncCovDeriv P S h hcov_ball e_y i T_y (e_y.repr.symm ξ)) := by
  intro h hcov_ball hy_fr e_y
  let u := Q.norm.chartToV y
  let K := spinKernelEndConjCLM Q hy_fr
  have hT' : ContDiffOn ℝ ∞ T (Q.norm.baseCoord ×ˢ Metric.ball 0 Q.norm.radius) := hT
  have hfd_curry := spin_fderiv_curry_snd_eq Q.norm.isOpen_baseCoord Metric.isOpen_ball hT'
    (Q.norm.chartToV_mem_baseCoord hy) hξ (EuclideanSpace.single i (1 : ℝ))
  have hTev : (fun ζ ↦ T (u, ζ)) =ᶠ[𝓝 ξ]
      fun ζ ↦ K ((T_y (e_y.repr.symm ζ)).restrictScalars ℝ) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hξ) fun ζ hζ ↦
      (hT_eq ζ hζ).trans (spinKernelEndConjCLM_apply Q hy_fr _).symm
  have hv_mem :
      e_y.repr.symm ξ ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) Q.norm.radius := by
    simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hξ
  have hTy_diff : DifferentiableAt ℝ (fun v ↦ (T_y v).restrictScalars ℝ) (e_y.repr.symm ξ) :=
    ((hT_y.differentiableOn (by simp)) _ hv_mem).differentiableAt
      (Metric.isOpen_ball.mem_nhds hv_mem)
  have hTcomp_diff : DifferentiableAt ℝ
      (fun ζ ↦ (T_y (e_y.repr.symm ζ)).restrictScalars ℝ) ξ :=
    hTy_diff.comp ξ e_y.repr.symm.toContinuousLinearEquiv.differentiableAt
  have hK_fd := (K.hasFDerivAt.comp ξ hTcomp_diff.hasFDerivAt).fderiv
  have he_single : e_y.repr.symm (EuclideanSpace.single i (1 : ℝ)) = e_y i :=
    e_y.repr.injective (by simp)
  have hcomp_Ty := (hTy_diff.hasFDerivAt.comp ξ
    e_y.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  have hfd_eq : fderiv ℝ T (u, ξ) (0, EuclideanSpace.single i (1 : ℝ)) =
      spinFrameKernelCoord Q Q hy_fr hy_fr
        (spinCLMDeriv P y T_y (e_y.repr.symm ξ) (e_y i)) := by
    have hK_fd' : fderiv ℝ (fun ζ ↦ K ((T_y (e_y.repr.symm ζ)).restrictScalars ℝ)) ξ =
        K ∘SL fderiv ℝ (fun ζ ↦ (T_y (e_y.repr.symm ζ)).restrictScalars ℝ) ξ := hK_fd
    rw [← hfd_curry, hTev.fderiv_eq, hK_fd', ContinuousLinearMap.comp_apply]
    change K (fderiv ℝ ((fun v ↦ (T_y v).restrictScalars ℝ) ∘ e_y.repr.symm) ξ
      (EuclideanSpace.single i (1 : ℝ))) = _
    rw [hcomp_Ty, ContinuousLinearMap.comp_apply,
      show e_y.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
        (EuclideanSpace.single i (1 : ℝ)) = e_y i from he_single,
      ← spinCLMDeriv_restrictScalars P y T_y (e_y.repr.symm ξ) (e_y i)]
    exact spinKernelEndConjCLM_apply Q hy_fr (spinCLMDeriv P y T_y (e_y.repr.symm ξ) (e_y i))
  have hconn_comp :
      (Q.spinSyncConnCoord i (u, ξ)).comp (T (u, ξ)) =
        spinFrameKernelCoord Q Q hy_fr hy_fr
          (spinSynchronousConnForm P S h hcov_ball e_y i ξ * T_y (e_y.repr.symm ξ)) := by
    dsimp only [e_y, hy_fr, h, hcov_ball, u]
    rw [Q.spinSyncConnCoord_eq hy hξ i, hT_eq ξ hξ]
    ext w
    simp [spinFrameKernelCoord_def, spinToFrame_def, frameToSpin_def]
  rw [spinSyncCovDerivCoord_def, hfd_eq, hconn_comp, spinSyncCovDeriv_def,
    e_y.repr.apply_symm_apply]
  ext w
  simp [spinFrameKernelCoord_def]

/-- Coordinate conjugated spin Laplacian acting on `SpinEndCoord Fpos Fneg`-valued
families on `Q.norm.paramDom`. -/
def spinConjLaplacianCoord
    (T : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1))) →
      SpinEndCoord Fpos Fneg)
    (p : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1)))) :
    SpinEndCoord Fpos Fneg :=
  let ψ : EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
      EuclideanSpace ℝ (Fin (4 * (k + 1))) → ℝ :=
    fun z ↦ (Real.sqrt (Q.norm.jacobianCoord z))⁻¹
  let S₀ : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1))) →
      SpinEndCoord Fpos Fneg := fun z ↦ ψ z • T z
  Real.sqrt (Q.norm.jacobianCoord p) •
    (-(∑ i : Fin (4 * (k + 1)), ∑ j : Fin (4 * (k + 1)),
        Q.invMetricCoord p i j •
          (Q.spinSyncCovDerivCoord i (Q.spinSyncCovDerivCoord j S₀) p -
            ∑ c : Fin (4 * (k + 1)),
              Q.christoffelCoord i j c p • Q.spinSyncCovDerivCoord c S₀ p)) +
      ((1 / 4 : ℝ) * (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M).scalarCurvature
        (Q.norm.expMap p)) • S₀ p)

theorem spinConjLaplacianCoord_def
    (T : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1))) →
      SpinEndCoord Fpos Fneg)
    (p : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1)))) :
    Q.spinConjLaplacianCoord T p =
      Real.sqrt (Q.norm.jacobianCoord p) •
        (-(∑ i : Fin (4 * (k + 1)), ∑ j : Fin (4 * (k + 1)),
            Q.invMetricCoord p i j •
              (Q.spinSyncCovDerivCoord i
                  (Q.spinSyncCovDerivCoord j
                    (fun z ↦ (Real.sqrt (Q.norm.jacobianCoord z))⁻¹ • T z)) p -
                ∑ c : Fin (4 * (k + 1)),
                  Q.christoffelCoord i j c p •
                    Q.spinSyncCovDerivCoord c
                      (fun z ↦ (Real.sqrt (Q.norm.jacobianCoord z))⁻¹ • T z) p)) +
          ((1 / 4 : ℝ) * (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M).scalarCurvature
            (Q.norm.expMap p)) •
            ((Real.sqrt (Q.norm.jacobianCoord p))⁻¹ • T p)) :=
  rfl

theorem contDiffOn_spinConjLaplacianCoord
    {T : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1))) →
      SpinEndCoord Fpos Fneg}
    (hT : ContDiffOn ℝ ∞ T Q.norm.paramDom) :
    ContDiffOn ℝ ∞ (Q.spinConjLaplacianCoord T) Q.norm.paramDom := by
  have hjSqrt : ContDiffOn ℝ ∞ (fun z ↦ Real.sqrt (Q.norm.jacobianCoord z)) Q.norm.paramDom :=
    fun z hz ↦ (Real.contDiffAt_sqrt (Q.norm.jacobianCoord_pos hz).ne').comp_contDiffWithinAt z
      (Q.norm.contDiffOn_jacobianCoord z hz)
  have hψ : ContDiffOn ℝ ∞ (fun z ↦ (Real.sqrt (Q.norm.jacobianCoord z))⁻¹)
      Q.norm.paramDom :=
    hjSqrt.inv fun z hz ↦ (Real.sqrt_pos.mpr (Q.norm.jacobianCoord_pos hz)).ne'
  have hS₀ : ContDiffOn ℝ ∞ (fun z ↦ (Real.sqrt (Q.norm.jacobianCoord z))⁻¹ • T z)
      Q.norm.paramDom :=
    hψ.smul hT
  have hscal : ContDiffOn ℝ ∞
      (fun p ↦ (1 / 4 : ℝ) *
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M).scalarCurvature (Q.norm.expMap p))
      Q.norm.paramDom := by
    refine contDiffOn_const.mul ?_
    rw [← contMDiffOn_iff_contDiffOn]
    exact (CovariantDerivative.leviCivitaConnection
      𝓘(ℝ, E) M).contMDiff_scalarCurvature.comp_contMDiffOn
      Q.norm.contMDiffOn_expMap
  have hterm1 : ContDiffOn ℝ ∞
      (fun p ↦ -(∑ i : Fin (4 * (k + 1)), ∑ j : Fin (4 * (k + 1)),
        Q.invMetricCoord p i j •
          (Q.spinSyncCovDerivCoord i (Q.spinSyncCovDerivCoord j
            (fun z ↦ (Real.sqrt (Q.norm.jacobianCoord z))⁻¹ • T z)) p -
            ∑ c : Fin (4 * (k + 1)), Q.christoffelCoord i j c p •
              Q.spinSyncCovDerivCoord c
                (fun z ↦ (Real.sqrt (Q.norm.jacobianCoord z))⁻¹ • T z) p)))
      Q.norm.paramDom := by
    refine (ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ ?_).neg
    refine (Q.contDiffOn_invMetricCoord i j).smul ?_
    refine (Q.contDiffOn_spinSyncCovDerivCoord i
      (Q.contDiffOn_spinSyncCovDerivCoord j hS₀)).sub ?_
    exact ContDiffOn.sum fun c _ ↦
      (Q.contDiffOn_christoffelCoord i j c).smul (Q.contDiffOn_spinSyncCovDerivCoord c hS₀)
  exact hjSqrt.smul (hterm1.add (hscal.smul hS₀))

theorem spinConjLaplacianCoord_eq
    {T : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1))) →
      SpinEndCoord Fpos Fneg}
    (hT : ContDiffOn ℝ ∞ T Q.norm.paramDom) {y : M} (hy : y ∈ Q.norm.baseSet)
    {T_y : TangentSpace 𝓘(ℝ, E) y → (SpinSpace P y →L[ℂ] SpinSpace P y)}
    (hT_y : ContDiffOn ℝ ∞ (fun v ↦ (T_y v).restrictScalars ℝ)
      (Metric.ball 0 Q.norm.radius))
    (hT_eq : ∀ ζ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (4 * (k + 1)))) Q.norm.radius,
      T (Q.norm.chartToV y, ζ) =
        spinFrameKernelCoord Q Q (Q.norm.baseSet_subset_frameSet hy)
          (Q.norm.baseSet_subset_frameSet hy)
          (T_y ((Q.norm.frameBasisAt (Q.norm.baseSet_subset_frameSet hy)).repr.symm ζ)))
    {ξ : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hξ : ξ ∈ Metric.ball 0 Q.norm.radius) :
    let h := Q.norm.normalDomain y hy
    let hcov_ball := fun _v hv ↦ Q.hasRadialFrameCover hy hv
    let hy_fr := Q.norm.baseSet_subset_frameSet hy
    let e_y := Q.norm.frameBasisAt hy_fr
    Q.spinConjLaplacianCoord T (Q.norm.chartToV y, ξ) =
      spinFrameKernelCoord Q Q hy_fr hy_fr
        (spinConjLaplacianEnd P S h hcov_ball e_y T_y (e_y.repr.symm ξ)) := by
  intro h hcov_ball hy_fr e_y
  let u := Q.norm.chartToV y
  let v := e_y.repr.symm ξ
  let jSqrt : TangentSpace 𝓘(ℝ, E) y → ℝ := fun w ↦
    Real.sqrt
      (riemannianJacobian (I := 𝓘(ℝ, E)) e_y.toBasis (riemannianExp 𝓘(ℝ, E) M y) w)
  have hjSqrt : ContDiffOn ℝ ∞ jSqrt (Metric.ball 0 Q.norm.radius) := fun w hw ↦
    (Real.contDiffAt_sqrt (riemannianJacobian_riemannianExp_pos h e_y hw).ne').comp_contDiffWithinAt
      w (contDiffOn_riemannianJacobian_riemannianExp h e_y w hw)
  have hψy : ContDiffOn ℝ ∞ (fun w ↦ (jSqrt w)⁻¹)
      (Metric.ball 0 Q.norm.radius) := fun w hw ↦
    (hjSqrt w hw).inv (Real.sqrt_pos.mpr (riemannianJacobian_riemannianExp_pos h e_y hw)).ne'
  let S₀_y : TangentSpace 𝓘(ℝ, E) y → (SpinSpace P y →L[ℂ] SpinSpace P y) :=
    fun w ↦ (jSqrt w)⁻¹ • T_y w
  have hS₀_y : ContDiffOn ℝ ∞ (fun w ↦ (S₀_y w).restrictScalars ℝ)
      (Metric.ball 0 Q.norm.radius) :=
    hψy.smul hT_y
  let ψ : EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
      EuclideanSpace ℝ (Fin (4 * (k + 1))) → ℝ :=
    fun z ↦ (Real.sqrt (Q.norm.jacobianCoord z))⁻¹
  let S₀ : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1))) →
      SpinEndCoord Fpos Fneg := fun z ↦ ψ z • T z
  have hjSqrtC :
      ContDiffOn ℝ ∞ (fun z ↦ Real.sqrt (Q.norm.jacobianCoord z)) Q.norm.paramDom :=
    fun z hz ↦ (Real.contDiffAt_sqrt (Q.norm.jacobianCoord_pos hz).ne').comp_contDiffWithinAt z
      (Q.norm.contDiffOn_jacobianCoord z hz)
  have hS₀_cd : ContDiffOn ℝ ∞ S₀ Q.norm.paramDom :=
    (hjSqrtC.inv fun z hz ↦ (Real.sqrt_pos.mpr (Q.norm.jacobianCoord_pos hz)).ne').smul hT
  have hS₀_eq : ∀ ζ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (4 * (k + 1)))) Q.norm.radius,
      S₀ (u, ζ) = spinFrameKernelCoord Q Q hy_fr hy_fr (S₀_y (e_y.repr.symm ζ)) := by
    intro ζ hζ
    dsimp only [S₀, ψ, S₀_y, jSqrt, e_y]
    rw [Q.norm.jacobianCoord_eq hy hζ, hT_eq ζ hζ]
    ext w; simp [spinFrameKernelCoord_def]
  have hD : ∀ c, ContDiffOn ℝ ∞
      (fun w ↦ (spinSyncCovDeriv P S h hcov_ball e_y c S₀_y w).restrictScalars ℝ)
      (Metric.ball 0 Q.norm.radius) :=
    fun c ↦ contDiffOn_spinSyncCovDeriv P S h hcov_ball e_y c hS₀_y
  have hcov1 : ∀ c ζ (hζ : ζ ∈ Metric.ball 0 Q.norm.radius),
      Q.spinSyncCovDerivCoord c S₀ (u, ζ) =
        spinFrameKernelCoord Q Q hy_fr hy_fr
          (spinSyncCovDeriv P S h hcov_ball e_y c S₀_y (e_y.repr.symm ζ)) :=
    fun c ζ hζ ↦ Q.spinSyncCovDerivCoord_eq c hS₀_cd hy hS₀_y hS₀_eq hζ
  have hcov2 : ∀ i j,
      Q.spinSyncCovDerivCoord i (Q.spinSyncCovDerivCoord j S₀) (u, ξ) =
        spinFrameKernelCoord Q Q hy_fr hy_fr
          (spinSyncCovDeriv P S h hcov_ball e_y i
            (spinSyncCovDeriv P S h hcov_ball e_y j S₀_y) v) := fun i j ↦
    Q.spinSyncCovDerivCoord_eq i (Q.contDiffOn_spinSyncCovDerivCoord j hS₀_cd) hy
      (hD j) (hcov1 j) hξ
  rw [spinConjLaplacianCoord_def, spinConjLaplacianEnd_def]
  have hjac : Real.sqrt (Q.norm.jacobianCoord (u, ξ)) = jSqrt v := by
    rw [Q.norm.jacobianCoord_eq hy hξ]
  have hexp : Q.norm.expMap (u, ξ) = riemannianExp 𝓘(ℝ, E) M y v :=
    Q.norm.expMap_eq_riemannianExp hy ξ
  have hginv : Q.invMetricCoord (u, ξ) = normalInvMetricMatrix 𝓘(ℝ, E) M y e_y ξ :=
    Q.invMetricCoord_eq hy hξ
  have hchr : ∀ i j c, Q.christoffelCoord i j c (u, ξ) =
      normalChristoffel 𝓘(ℝ, E) M y (Metric.ball 0 Q.norm.radius) e_y i j c ξ :=
    fun i j c ↦ Q.christoffelCoord_eq hy hξ i j c
  change Real.sqrt (Q.norm.jacobianCoord (u, ξ)) •
      (-(∑ i, ∑ j, Q.invMetricCoord (u, ξ) i j •
          (Q.spinSyncCovDerivCoord i (Q.spinSyncCovDerivCoord j S₀) (u, ξ) -
            ∑ c, Q.christoffelCoord i j c (u, ξ) •
              Q.spinSyncCovDerivCoord c S₀ (u, ξ))) +
        ((1 / 4 : ℝ) * (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M).scalarCurvature
          (Q.norm.expMap (u, ξ))) • S₀ (u, ξ)) = _
  rw [hjac, hexp, hginv, hS₀_eq ξ hξ]
  simp_rw [hcov2, hchr, hcov1 _ ξ hξ, e_y.repr.apply_symm_apply]
  ext w
  simp [spinFrameKernelCoord_def, jSqrt, S₀_y, v]

/-- Jointly `C^∞` spin heat transport coefficients on `Q.norm.paramDom`. -/
def spinTransportCoeffCoord :
    ℕ → EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1))) →
      SpinEndCoord Fpos Fneg
  | 0 => fun _ ↦ ContinuousLinearMap.id ℝ (SpinCoordSpace Fpos Fneg)
  | m + 1 => fun p ↦
      -∫ s in (0 : ℝ)..1,
        (s ^ m) • Q.spinConjLaplacianCoord (spinTransportCoeffCoord m) (p.1, s • p.2)

@[simp]
theorem spinTransportCoeffCoord_zero
    (p : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1)))) :
    Q.spinTransportCoeffCoord 0 p = ContinuousLinearMap.id ℝ (SpinCoordSpace Fpos Fneg) :=
  rfl

theorem spinTransportCoeffCoord_succ (m : ℕ)
    (p : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1)))) :
    Q.spinTransportCoeffCoord (m + 1) p =
      -∫ s in (0 : ℝ)..1,
        (s ^ m) • Q.spinConjLaplacianCoord (Q.spinTransportCoeffCoord m) (p.1, s • p.2) :=
  rfl

theorem contDiffOn_spinTransportCoeffCoord (m : ℕ) :
    ContDiffOn ℝ ∞ (Q.spinTransportCoeffCoord m) Q.norm.paramDom := by
  induction m with
  | zero => exact contDiffOn_const
  | succ m ih =>
    have hL := Q.contDiffOn_spinConjLaplacianCoord ih
    let V := EuclideanSpace ℝ (Fin (4 * (k + 1)))
    let G : (V × V) → ℝ → SpinEndCoord Fpos Fneg :=
      fun p s ↦ (s ^ m) •
        Q.spinConjLaplacianCoord (Q.spinTransportCoeffCoord m) (p.1, s • p.2)
    have hmap : ContDiff ℝ ∞ (fun q : (V × V) × ℝ ↦ (q.1.1, q.2 • q.1.2)) :=
      (contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.smul (contDiff_snd.comp contDiff_fst))
    have hG : ContDiffOn ℝ ∞ G.uncurry (Q.norm.paramDom ×ˢ Set.uIcc (0 : ℝ) 1) := by
      refine (contDiffOn_snd.pow m).smul (hL.comp hmap.contDiffOn ?_)
      rintro ⟨⟨u, ξ⟩, s⟩ ⟨hp, hs⟩
      obtain ⟨hu, hξ⟩ := hp
      have hs01 : 0 ≤ s ∧ s ≤ 1 := by simpa [Set.uIcc_of_le zero_le_one] using hs
      refine ⟨hu, ?_⟩
      simp only [Metric.mem_ball, dist_zero_right] at hξ ⊢
      rw [norm_smul, Real.norm_of_nonneg hs01.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs01.2).trans_lt hξ
    have hEq : Q.spinTransportCoeffCoord (m + 1) = fun p ↦ -∫ s in (0 : ℝ)..1, G p s :=
      funext fun p ↦ Q.spinTransportCoeffCoord_succ m p
    rw [hEq]
    exact (hG.parametric_intervalIntegral Q.norm.isOpen_paramDom).neg

theorem spinTransportCoeffCoord_eq (m : ℕ) {y : M} (hy : y ∈ Q.norm.baseSet)
    {ξ : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hξ : ξ ∈ Metric.ball 0 Q.norm.radius) :
    let h := Q.norm.normalDomain y hy
    let hcov_ball := fun _v hv ↦ Q.hasRadialFrameCover hy hv
    let hy_fr := Q.norm.baseSet_subset_frameSet hy
    let e_y := Q.norm.frameBasisAt hy_fr
    Q.spinTransportCoeffCoord m (Q.norm.chartToV y, ξ) =
      spinFrameKernelCoord Q Q hy_fr hy_fr
        (spinTransportCoeff P S h hcov_ball e_y m (e_y.repr.symm ξ)) := by
  intro h hcov_ball hy_fr e_y
  induction m generalizing ξ with
  | zero =>
    rw [spinTransportCoeffCoord_zero, spinTransportCoeff_zero]
    ext v; simp [spinFrameKernelCoord_def, spinToFrame_def, frameToSpin_def]
  | succ m ih =>
    rw [spinTransportCoeffCoord_succ, spinTransportCoeff_succ]
    let _ : FiniteDimensional ℝ (SpinSpace P y) :=
      VectorBundle.finiteDimensional ℝ (Fpos × Fneg) (SpinSpace P) y
    let _ : CompleteSpace (SpinSpace P y →L[ℝ] SpinSpace P y) :=
      FiniteDimensional.completeSpace ℝ (SpinSpace P y →L[ℝ] SpinSpace P y)
    let K := spinKernelEndConjCLM Q hy_fr
    have hint : IntervalIntegrable (fun s : ℝ ↦ (s ^ m) •
        (spinConjLaplacianEnd P S h hcov_ball e_y
          (spinTransportCoeff P S h hcov_ball e_y m)
          (s • e_y.repr.symm ξ)).restrictScalars ℝ) volume 0 1 := by
      have hL := contDiffOn_spinConjLaplacianEnd P S h hcov_ball e_y
        (contDiffOn_spinTransportCoeff P S h hcov_ball e_y m)
      have hcont : ContinuousOn (fun s : ℝ ↦ (s ^ m) •
          (spinConjLaplacianEnd P S h hcov_ball e_y
            (spinTransportCoeff P S h hcov_ball e_y m)
            (s • e_y.repr.symm ξ)).restrictScalars ℝ) (Set.uIcc 0 1) := by
        refine (continuousOn_pow m).smul (hL.continuousOn.comp
          (continuous_id.smul continuous_const).continuousOn ?_)
        intro s hs
        have hs01 : 0 ≤ s ∧ s ≤ 1 := by simpa [Set.uIcc_of_le zero_le_one] using hs
        simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs01.1,
          LinearIsometryEquiv.norm_map] at hξ ⊢
        exact (mul_le_of_le_one_left (norm_nonneg _) hs01.2).trans_lt hξ
      exact hcont.intervalIntegrable
    have hK_int : K (∫ s in (0 : ℝ)..1, (s ^ m) •
        (spinConjLaplacianEnd P S h hcov_ball e_y
          (spinTransportCoeff P S h hcov_ball e_y m)
          (s • e_y.repr.symm ξ)).restrictScalars ℝ) =
        ∫ s in (0 : ℝ)..1, K ((s ^ m) •
          (spinConjLaplacianEnd P S h hcov_ball e_y
            (spinTransportCoeff P S h hcov_ball e_y m)
            (s • e_y.repr.symm ξ)).restrictScalars ℝ) :=
      (K.intervalIntegral_comp_comm hint).symm
    have hLHS_rhs : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        (s ^ m) • Q.spinConjLaplacianCoord (Q.spinTransportCoeffCoord m)
          (Q.norm.chartToV y, s • ξ) =
        K ((s ^ m) • (spinConjLaplacianEnd P S h hcov_ball e_y
          (spinTransportCoeff P S h hcov_ball e_y m)
          (s • e_y.repr.symm ξ)).restrictScalars ℝ) := by
      intro s hs
      have hs01 : 0 ≤ s ∧ s ≤ 1 := by simpa [Set.uIcc_of_le zero_le_one] using hs
      have hsξ : s • ξ ∈ Metric.ball 0 Q.norm.radius := by
        simp only [Metric.mem_ball, dist_zero_right] at hξ ⊢
        rw [norm_smul, Real.norm_of_nonneg hs01.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs01.2).trans_lt hξ
      rw [map_smul, spinKernelEndConjCLM_apply, ← map_smul e_y.repr.symm s ξ,
        Q.spinConjLaplacianCoord_eq (Q.contDiffOn_spinTransportCoeffCoord m) hy
          (contDiffOn_spinTransportCoeff P S h hcov_ball e_y m)
          (fun ζ hζ ↦ ih hζ) hsξ]
    have hInt_eq : (-(spinCLMIntegral P y (fun s ↦ (s ^ m) •
        spinConjLaplacianEnd P S h hcov_ball e_y
          (spinTransportCoeff P S h hcov_ball e_y m)
          (s • e_y.repr.symm ξ)) 0 1)).restrictScalars ℝ =
        -∫ s in (0 : ℝ)..1, (s ^ m) • (spinConjLaplacianEnd P S h hcov_ball e_y
          (spinTransportCoeff P S h hcov_ball e_y m)
          (s • e_y.repr.symm ξ)).restrictScalars ℝ := by
      ext v
      simp [spinCLMIntegral_restrictScalars]
    rw [intervalIntegral.integral_congr hLHS_rhs, ← hK_int, ← map_neg, ← hInt_eq,
      ← spinTransportCoeff_succ]
    exact (spinKernelEndConjCLM_apply Q hy_fr _).symm

theorem spinFrameToKernel_spinTransportCoeffCoord (m : ℕ) {y : M} (hy : y ∈ Q.norm.baseSet)
    {ξ : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hξ : ξ ∈ Metric.ball 0 Q.norm.radius) :
    let h := Q.norm.normalDomain y hy
    let hcov_ball := fun _v hv ↦ Q.hasRadialFrameCover hy hv
    let hy_fr := Q.norm.baseSet_subset_frameSet hy
    let e_y := Q.norm.frameBasisAt hy_fr
    spinFrameToKernel Q Q hy_fr hy_fr
        (Q.spinTransportCoeffCoord m (Q.norm.chartToV y, ξ)) =
      spinTransportCoeff P S h hcov_ball e_y m (e_y.repr.symm ξ) := by
  intro h hcov_ball hy_fr e_y
  exact spinFrameToKernel_eq_of_restrictScalars Q Q hy_fr hy_fr
    (Q.spinTransportCoeffCoord_eq m hy hξ)

end SpinFramePatch

end SpinCoordOps

end IndexTheory

end
