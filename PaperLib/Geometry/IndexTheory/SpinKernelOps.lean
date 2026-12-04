/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.FormKernelOps
public import PaperLib.Geometry.IndexTheory.SpinTransport
public import PaperLib.LinearAlgebra.DirectSum.LinearPart
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Spinor Kernel Algebra, Real-vs-Complex Trace Bridge, and `L²` Spin Dirac Identities

Provides the core analytic and geometric infrastructure for chiral spinor heat kernels on closed
oriented smooth Riemannian `4(k+1)`-manifolds:

1. **Fiberwise spin kernel algebra** on `SpinKernelFiber P x y`:
   metric adjoint `spinKernelAdjoint`, Hilbert–Schmidt inner product `spinKernelHSInner` and norm
   `spinKernelHSNorm`, real trace `spinKernelTrace`, complex supertrace bridge
   `spinKernelTrace_eq_two_re_complexTrace`, and `spinGrading` self-adjointness.
2. **Global `L²` Dirac and Laplacian identities** on smooth sections of `SpinSpace P`: symmetry and
   Dirichlet pairing for `spinDiracFun` and `spinLaplacianFun`, `spinGrading` anticommutation /
   commutation, and `L²` definiteness `eq_zero_of_integral_spinInner_self_eq_zero`.
-/

@[expose] public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace

open TauCeti

namespace IndexTheory

open PaperLib.Geometry.IndexTheory (SpinSpace spinSpaceMetric spinSpace_inner_eq
  finrank_spinSpace spinGrading spinGrading_apply spinGrading_comp_spinClifford
  spinGrading_adjoint spinCov_complex_smul spinCov_comm_spinGrading spinDiracFun
  spinDiracFun_eq_sum spinDiracFun_apply_prod contMDiff_spinDiracFun spinLaplacianFun
  spinLaplacianFun_def)

/-! ### 1. Fiberwise kernel algebra on `SpinSpace P` -/

section SpinFiberAlgebra

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {k : ℕ} {o : Manifold.Orientation I M (Fin (4 * (k + 1)))}
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos I]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg I]
  {Dpos : differentialOperators ℝ C^∞⟮I, M; ℝ⟯
    Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
  {Dneg : differentialOperators ℝ C^∞⟮I, M; ℝ⟯
    Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1}
  {hD : IsChiralSpinDiracPair o Dpos Dneg}

/-- Fiber of `ℂ`-linear maps `SpinSpace P y →L[ℂ] SpinSpace P x`. -/
abbrev SpinKernelFiber (P : SpinHermitianPair hD) (x y : M) : Type _ :=
  SpinSpace P y →L[ℂ] SpinSpace P x

/-- Pointwise Euclidean spinor norm on `SpinSpace P x`. -/
def spinNorm (P : SpinHermitianPair hD) (x : M) (s : SpinSpace P x) : ℝ :=
  Real.sqrt ⟪s, s⟫_ℝ

theorem spinNorm_eq_norm (P : SpinHermitianPair hD) (x : M) (s : SpinSpace P x) :
    spinNorm P x s = ‖s‖ := by
  rw [spinNorm, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg s)]

@[simp]
theorem spinNorm_nonneg (P : SpinHermitianPair hD) (x : M) (s : SpinSpace P x) :
    0 ≤ spinNorm P x s := Real.sqrt_nonneg _

@[simp]
theorem spinNorm_zero (P : SpinHermitianPair hD) (x : M) :
    spinNorm P x 0 = 0 := by
  simp [spinNorm_eq_norm]

theorem spinNorm_sq (P : SpinHermitianPair hD) (x : M) (s : SpinSpace P x) :
    spinNorm P x s ^ 2 = ⟪s, s⟫_ℝ := by
  rw [spinNorm_eq_norm, real_inner_self_eq_norm_sq]

@[simp]
theorem spinNorm_smul (P : SpinHermitianPair hD) (x : M) (c : ℝ) (s : SpinSpace P x) :
    spinNorm P x (c • s) = |c| * spinNorm P x s := by
  simp [spinNorm_eq_norm, norm_smul]

theorem spinNorm_add_le (P : SpinHermitianPair hD) (x : M) (s t : SpinSpace P x) :
    spinNorm P x (s + t) ≤ spinNorm P x s + spinNorm P x t := by
  simp only [spinNorm_eq_norm]; exact norm_add_le s t

theorem spinSpace_inner_smul_I (P : SpinHermitianPair hD) (x : M) (s t : SpinSpace P x) :
    ⟪Complex.I • s, Complex.I • t⟫_ℝ = ⟪s, t⟫_ℝ := by
  rw [spinSpace_inner_eq, spinSpace_inner_eq]
  change P.metricPos.inner x (Complex.I • s.1) (Complex.I • t.1) +
      P.metricNeg.inner x (Complex.I • s.2) (Complex.I • t.2) =
    P.metricPos.inner x s.1 t.1 + P.metricNeg.inner x s.2 t.2
  rw [P.inner_smul_I_pos, P.inner_smul_I_neg]

theorem spinSpace_inner_smul_I_left (P : SpinHermitianPair hD) (x : M) (s t : SpinSpace P x) :
    ⟪Complex.I • s, t⟫_ℝ = -⟪s, Complex.I • t⟫_ℝ := by
  have h := spinSpace_inner_smul_I P x (Complex.I • s) t
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, inner_neg_left] at h
  linarith

theorem spinSpace_norm_smul_complex (P : SpinHermitianPair hD) (x : M) (c : ℂ)
    (s : SpinSpace P x) :
    ‖c • s‖ = ‖c‖ * ‖s‖ := by
  have hsq : ‖c • s‖ ^ 2 = (‖c‖ * ‖s‖) ^ 2 := by
    have hc : c • s = c.re • s + c.im • (Complex.I • s) := by
      calc c • s = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • s := by rw [Complex.re_add_im]
        _ = (c.re : ℂ) • s + ((c.im : ℂ) * Complex.I) • s := add_smul _ _ _
        _ = c.re • s + c.im • (Complex.I • s) := by
          rw [mul_smul]
          change (algebraMap ℝ ℂ c.re) • s +
            (algebraMap ℝ ℂ c.im) • (Complex.I • s) = _
          rw [algebraMap_smul, algebraMap_smul]
    have horth : ⟪s, Complex.I • s⟫_ℝ = 0 := by
      have h := spinSpace_inner_smul_I_left P x s s
      rw [real_inner_comm] at h
      linarith
    rw [← real_inner_self_eq_norm_sq, hc, real_inner_add_add_self, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, horth, spinSpace_inner_smul_I,
      real_inner_self_eq_norm_sq, mul_pow, Complex.sq_norm, Complex.normSq_apply]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

instance instNormedSpaceComplexSpinSpace (P : SpinHermitianPair hD) (x : M) :
    NormedSpace ℂ (SpinSpace P x) where
  norm_smul_le c s := (spinSpace_norm_smul_complex P x c s).le

theorem spinSpace_finiteReal (P : SpinHermitianPair hD) (x : M) :
    FiniteDimensional ℝ (SpinSpace P x) := by
  let _ : FiniteDimensional ℂ (SpinSpace P x) :=
    VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (SpinSpace P) x
  exact Module.Finite.trans ℂ (SpinSpace P x)

/-- Metric adjoint of a spin kernel `A : SpinSpace P y →L[ℂ] SpinSpace P x`, which is
automatically `ℂ`-linear because `Complex.I • ·` is orthogonal on `SpinSpace P`. -/
def spinKernelAdjoint (P : SpinHermitianPair hD) {x y : M} (A : SpinKernelFiber P x y) :
    SpinKernelFiber P y x :=
  let _ : FiniteDimensional ℝ (SpinSpace P x) := spinSpace_finiteReal P x
  let _ : FiniteDimensional ℝ (SpinSpace P y) := spinSpace_finiteReal P y
  let _ : CompleteSpace (SpinSpace P x) := FiniteDimensional.completeSpace ℝ (SpinSpace P x)
  let _ : CompleteSpace (SpinSpace P y) := FiniteDimensional.completeSpace ℝ (SpinSpace P y)
  let adjR := ContinuousLinearMap.adjoint (A.restrictScalars ℝ)
  { toLinearMap :=
      { toFun := adjR
        map_add' := adjR.map_add
        map_smul' := fun c s ↦ by
          have hc : c • s = c.re • s + c.im • (Complex.I • s) := by
            calc c • s = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • s := by
                  rw [Complex.re_add_im]
              _ = (c.re : ℂ) • s + ((c.im : ℂ) * Complex.I) • s := add_smul _ _ _
              _ = c.re • s + c.im • (Complex.I • s) := by
                rw [mul_smul]
                change (algebraMap ℝ ℂ c.re) • s +
                  (algebraMap ℝ ℂ c.im) • (Complex.I • s) = _
                rw [algebraMap_smul, algebraMap_smul]
          have hc2 : c • adjR s = c.re • adjR s + c.im • (Complex.I • adjR s) := by
            calc c • adjR s = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • adjR s := by
                  rw [Complex.re_add_im]
              _ = (c.re : ℂ) • adjR s + ((c.im : ℂ) * Complex.I) • adjR s := add_smul _ _ _
              _ = c.re • adjR s + c.im • (Complex.I • adjR s) := by
                rw [mul_smul]
                change (algebraMap ℝ ℂ c.re) • adjR s +
                    (algebraMap ℝ ℂ c.im) • (Complex.I • adjR s) = _
                rw [algebraMap_smul, algebraMap_smul]
          have hI : adjR (Complex.I • s) = Complex.I • adjR s := by
            apply ext_inner_right ℝ; intro t
            rw [ContinuousLinearMap.adjoint_inner_left]
            change ⟪Complex.I • s, A t⟫_ℝ = ⟪Complex.I • adjR s, t⟫_ℝ
            rw [spinSpace_inner_smul_I_left, ← map_smul A Complex.I t]
            change -⟪s, (A.restrictScalars ℝ) (Complex.I • t)⟫_ℝ = _
            rw [← ContinuousLinearMap.adjoint_inner_left]
            exact (spinSpace_inner_smul_I_left P y (adjR s) t).symm
          rw [RingHom.id_apply, hc, hc2, map_add, map_smul, map_smul, hI] }
    cont := adjR.continuous }

theorem spinKernelAdjoint_restrictScalars (P : SpinHermitianPair hD) {x y : M}
    (A : SpinKernelFiber P x y) :
    let _ : FiniteDimensional ℝ (SpinSpace P x) := spinSpace_finiteReal P x
    let _ : FiniteDimensional ℝ (SpinSpace P y) := spinSpace_finiteReal P y
    let _ : CompleteSpace (SpinSpace P x) := FiniteDimensional.completeSpace ℝ (SpinSpace P x)
    let _ : CompleteSpace (SpinSpace P y) := FiniteDimensional.completeSpace ℝ (SpinSpace P y)
    (spinKernelAdjoint P A).restrictScalars ℝ =
      ContinuousLinearMap.adjoint (A.restrictScalars ℝ) := by
  ext s; rfl

theorem spinInner_apply_left (P : SpinHermitianPair hD) {x y : M}
    (A : SpinKernelFiber P x y) (s : SpinSpace P y) (t : SpinSpace P x) :
    ⟪A s, t⟫_ℝ = ⟪s, spinKernelAdjoint P A t⟫_ℝ := by
  let _ : FiniteDimensional ℝ (SpinSpace P x) := spinSpace_finiteReal P x
  let _ : FiniteDimensional ℝ (SpinSpace P y) := spinSpace_finiteReal P y
  let _ : CompleteSpace (SpinSpace P x) := FiniteDimensional.completeSpace ℝ (SpinSpace P x)
  let _ : CompleteSpace (SpinSpace P y) := FiniteDimensional.completeSpace ℝ (SpinSpace P y)
  change ⟪(A.restrictScalars ℝ) s, t⟫_ℝ =
    ⟪s, ContinuousLinearMap.adjoint (A.restrictScalars ℝ) t⟫_ℝ
  exact (ContinuousLinearMap.adjoint_inner_right (A.restrictScalars ℝ) s t).symm

@[simp]
theorem spinKernelAdjoint_zero (P : SpinHermitianPair hD) (x y : M) :
    spinKernelAdjoint P (0 : SpinKernelFiber P x y) = 0 := by
  ext s; simp [spinKernelAdjoint]

@[simp]
theorem spinKernelAdjoint_add (P : SpinHermitianPair hD) {x y : M}
    (A B : SpinKernelFiber P x y) :
    spinKernelAdjoint P (A + B) = spinKernelAdjoint P A + spinKernelAdjoint P B := by
  ext s
  apply ext_inner_left ℝ; intro t
  rw [← spinInner_apply_left]
  simp only [add_apply, inner_add_left, inner_add_right, ← spinInner_apply_left]

@[simp]
theorem spinKernelAdjoint_smul (P : SpinHermitianPair hD) {x y : M} (c : ℝ)
    (A : SpinKernelFiber P x y) :
    spinKernelAdjoint P (c • A) = c • spinKernelAdjoint P A := by
  ext s
  apply ext_inner_left ℝ; intro t
  rw [← spinInner_apply_left]
  simp only [smul_apply, real_inner_smul_left, real_inner_smul_right,
    ← spinInner_apply_left]

@[simp]
theorem spinKernelAdjoint_id (P : SpinHermitianPair hD) (x : M) :
    spinKernelAdjoint P (ContinuousLinearMap.id ℂ (SpinSpace P x)) =
      ContinuousLinearMap.id ℂ (SpinSpace P x) := by
  ext s
  apply ext_inner_left ℝ; intro t
  rw [← spinInner_apply_left]
  simp

@[simp]
theorem spinKernelAdjoint_adjoint (P : SpinHermitianPair hD) {x y : M}
    (A : SpinKernelFiber P x y) :
    spinKernelAdjoint P (spinKernelAdjoint P A) = A := by
  ext s
  apply ext_inner_left ℝ; intro t
  rw [← spinInner_apply_left, real_inner_comm, ← spinInner_apply_left, real_inner_comm]

@[simp]
theorem spinKernelAdjoint_comp (P : SpinHermitianPair hD) {x y z : M}
    (A : SpinKernelFiber P x y) (B : SpinKernelFiber P y z) :
    spinKernelAdjoint P (A.comp B) = (spinKernelAdjoint P B).comp (spinKernelAdjoint P A) := by
  ext s
  apply ext_inner_left ℝ; intro t
  rw [← spinInner_apply_left]
  simp only [ContinuousLinearMap.comp_apply]
  rw [spinInner_apply_left, spinInner_apply_left]

@[simp]
theorem spinKernelAdjoint_spinGrading (P : SpinHermitianPair hD) (x : M) :
    spinKernelAdjoint P (spinGrading P x) = spinGrading P x := by
  ext s
  apply ext_inner_left ℝ; intro t
  rw [← spinInner_apply_left, spinGrading_adjoint]

/-- Real Hilbert–Schmidt inner product `tr_ℝ(A* B)` on `SpinKernelFiber P x y`. -/
def spinKernelHSInner (P : SpinHermitianPair hD) {x y : M}
    (A B : SpinKernelFiber P x y) : ℝ :=
  LinearMap.trace ℝ (SpinSpace P y)
    (((spinKernelAdjoint P A).comp B).restrictScalars ℝ).toLinearMap

theorem spinKernelHSInner_def (P : SpinHermitianPair hD) {x y : M}
    (A B : SpinKernelFiber P x y) :
    spinKernelHSInner P A B = LinearMap.trace ℝ (SpinSpace P y)
      (((spinKernelAdjoint P A).comp B).restrictScalars ℝ).toLinearMap :=
  rfl

/-- Real Hilbert–Schmidt norm `√tr_ℝ(A* A)` on `SpinKernelFiber P x y`. -/
def spinKernelHSNorm (P : SpinHermitianPair hD) {x y : M}
    (A : SpinKernelFiber P x y) : ℝ :=
  Real.sqrt (spinKernelHSInner P A A)

theorem spinKernelHSNorm_def (P : SpinHermitianPair hD) {x y : M}
    (A : SpinKernelFiber P x y) :
    spinKernelHSNorm P A = Real.sqrt (spinKernelHSInner P A A) :=
  rfl

/-- Real trace `tr_ℝ(A)` of a `ℂ`-linear endomorphism `A : SpinKernelFiber P x x`. -/
def spinKernelTrace (P : SpinHermitianPair hD) {x : M}
    (A : SpinKernelFiber P x x) : ℝ :=
  LinearMap.trace ℝ (SpinSpace P x) (A.restrictScalars ℝ).toLinearMap

theorem spinKernelTrace_eq_two_re_complexTrace (P : SpinHermitianPair hD) {x : M}
    (A : SpinKernelFiber P x x) :
    spinKernelTrace P A = 2 * (LinearMap.trace ℂ (SpinSpace P x) A.toLinearMap).re := by
  exact PaperLib.LinearMap.trace_restrictScalars_complex A.toLinearMap

theorem spinKernelTrace_def (P : SpinHermitianPair hD) {x : M} (A : SpinKernelFiber P x x) :
    spinKernelTrace P A = LinearMap.trace ℝ (SpinSpace P x) (A.restrictScalars ℝ).toLinearMap :=
  rfl

@[simp]
theorem spinKernelTrace_zero (P : SpinHermitianPair hD) (x : M) :
    spinKernelTrace P (0 : SpinKernelFiber P x x) = 0 := by
  simp [spinKernelTrace]

@[simp]
theorem spinKernelTrace_add (P : SpinHermitianPair hD) {x : M}
    (A B : SpinKernelFiber P x x) :
    spinKernelTrace P (A + B) = spinKernelTrace P A + spinKernelTrace P B := by
  simp [spinKernelTrace]

@[simp]
theorem spinKernelTrace_sub (P : SpinHermitianPair hD) {x : M}
    (A B : SpinKernelFiber P x x) :
    spinKernelTrace P (A - B) = spinKernelTrace P A - spinKernelTrace P B := by
  simp [spinKernelTrace]

@[simp]
theorem spinKernelTrace_smul (P : SpinHermitianPair hD) {x : M} (c : ℝ)
    (A : SpinKernelFiber P x x) :
    spinKernelTrace P (c • A) = c * spinKernelTrace P A := by
  simp [spinKernelTrace]

theorem spinKernelTrace_comp_comm (P : SpinHermitianPair hD) {x y : M}
    (A : SpinKernelFiber P x y) (B : SpinKernelFiber P y x) :
    spinKernelTrace P (A.comp B) = spinKernelTrace P (B.comp A) := by
  let _ : FiniteDimensional ℝ (SpinSpace P x) := spinSpace_finiteReal P x
  let _ : FiniteDimensional ℝ (SpinSpace P y) := spinSpace_finiteReal P y
  simp only [spinKernelTrace]
  exact LinearMap.trace_comp_comm'
    (B.restrictScalars ℝ).toLinearMap (A.restrictScalars ℝ).toLinearMap

theorem spinKernelHSInner_eq_sum (P : SpinHermitianPair hD) {x y : M} {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (SpinSpace P y)) (A B : SpinKernelFiber P x y) :
    spinKernelHSInner P A B = ∑ i : ι, ⟪A (e i), B (e i)⟫_ℝ := by
  classical
  rw [spinKernelHSInner, LinearMap.trace_eq_matrix_trace ℝ e.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, e.coe_toBasis_repr_apply,
    e.repr_apply_apply, OrthonormalBasis.coe_toBasis]
  change ⟪e i, spinKernelAdjoint P A (B (e i))⟫_ℝ = _
  rw [← spinInner_apply_left]

theorem spinKernelHSInner_comm (P : SpinHermitianPair hD) {x y : M}
    (A B : SpinKernelFiber P x y) :
    spinKernelHSInner P A B = spinKernelHSInner P B A := by
  let _ : FiniteDimensional ℝ (SpinSpace P y) := spinSpace_finiteReal P y
  let e := stdOrthonormalBasis ℝ (SpinSpace P y)
  rw [spinKernelHSInner_eq_sum P e, spinKernelHSInner_eq_sum P e]
  exact Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _

theorem spinKernelHSInner_self_nonneg (P : SpinHermitianPair hD) {x y : M}
    (A : SpinKernelFiber P x y) :
    0 ≤ spinKernelHSInner P A A := by
  let _ : FiniteDimensional ℝ (SpinSpace P y) := spinSpace_finiteReal P y
  let e := stdOrthonormalBasis ℝ (SpinSpace P y)
  rw [spinKernelHSInner_eq_sum P e]
  exact Finset.sum_nonneg fun i _ ↦ real_inner_self_nonneg

theorem spinKernelHSInner_add_left (P : SpinHermitianPair hD) {x y : M}
    (A B C : SpinKernelFiber P x y) :
    spinKernelHSInner P (A + B) C = spinKernelHSInner P A C + spinKernelHSInner P B C := by
  let _ : FiniteDimensional ℝ (SpinSpace P y) := spinSpace_finiteReal P y
  let e := stdOrthonormalBasis ℝ (SpinSpace P y)
  simp only [spinKernelHSInner_eq_sum P e, add_apply, inner_add_left, Finset.sum_add_distrib]

theorem spinKernelHSInner_add_right (P : SpinHermitianPair hD) {x y : M}
    (A B C : SpinKernelFiber P x y) :
    spinKernelHSInner P A (B + C) = spinKernelHSInner P A B + spinKernelHSInner P A C := by
  rw [spinKernelHSInner_comm P, spinKernelHSInner_add_left,
    spinKernelHSInner_comm P B A, spinKernelHSInner_comm P C A]

theorem spinKernelHSInner_smul_left (P : SpinHermitianPair hD) {x y : M} (c : ℝ)
    (A B : SpinKernelFiber P x y) :
    spinKernelHSInner P (c • A) B = c * spinKernelHSInner P A B := by
  let _ : FiniteDimensional ℝ (SpinSpace P y) := spinSpace_finiteReal P y
  let e := stdOrthonormalBasis ℝ (SpinSpace P y)
  simp only [spinKernelHSInner_eq_sum P e, smul_apply, real_inner_smul_left, Finset.mul_sum]

theorem spinKernelHSInner_smul_right (P : SpinHermitianPair hD) {x y : M} (c : ℝ)
    (A B : SpinKernelFiber P x y) :
    spinKernelHSInner P A (c • B) = c * spinKernelHSInner P A B := by
  rw [spinKernelHSInner_comm P, spinKernelHSInner_smul_left, spinKernelHSInner_comm P]

@[simp]
theorem spinKernelHSInner_adjoint (P : SpinHermitianPair hD) {x y : M}
    (A B : SpinKernelFiber P x y) :
    spinKernelHSInner P (spinKernelAdjoint P A) (spinKernelAdjoint P B) =
      spinKernelHSInner P B A := by
  let _ : FiniteDimensional ℝ (SpinSpace P x) := spinSpace_finiteReal P x
  let _ : FiniteDimensional ℝ (SpinSpace P y) := spinSpace_finiteReal P y
  simp only [spinKernelHSInner, spinKernelAdjoint_adjoint]
  exact LinearMap.trace_comp_comm'
    ((spinKernelAdjoint P B).restrictScalars ℝ).toLinearMap (A.restrictScalars ℝ).toLinearMap

@[simp]
theorem spinKernelHSNorm_nonneg (P : SpinHermitianPair hD) {x y : M}
    (A : SpinKernelFiber P x y) : 0 ≤ spinKernelHSNorm P A :=
  Real.sqrt_nonneg _

theorem spinKernelHSNorm_sq (P : SpinHermitianPair hD) {x y : M}
    (A : SpinKernelFiber P x y) :
    spinKernelHSNorm P A ^ 2 = spinKernelHSInner P A A :=
  Real.sq_sqrt (spinKernelHSInner_self_nonneg P A)

@[simp]
theorem spinKernelHSNorm_zero (P : SpinHermitianPair hD) (x y : M) :
    spinKernelHSNorm P (0 : SpinKernelFiber P x y) = 0 := by
  simp [spinKernelHSNorm, spinKernelHSInner]

@[simp]
theorem spinKernelHSNorm_smul (P : SpinHermitianPair hD) {x y : M} (c : ℝ)
    (A : SpinKernelFiber P x y) :
    spinKernelHSNorm P (c • A) = |c| * spinKernelHSNorm P A := by
  rw [spinKernelHSNorm, spinKernelHSNorm, spinKernelHSInner_smul_left,
    spinKernelHSInner_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

@[simp]
theorem spinKernelHSNorm_neg (P : SpinHermitianPair hD) {x y : M}
    (A : SpinKernelFiber P x y) :
    spinKernelHSNorm P (-A) = spinKernelHSNorm P A := by
  rw [← neg_one_smul ℝ A, spinKernelHSNorm_smul, abs_neg, abs_one, one_mul]

@[simp]
theorem spinKernelHSNorm_adjoint (P : SpinHermitianPair hD) {x y : M}
    (A : SpinKernelFiber P x y) :
    spinKernelHSNorm P (spinKernelAdjoint P A) = spinKernelHSNorm P A := by
  rw [spinKernelHSNorm, spinKernelHSNorm, spinKernelHSInner_adjoint]

theorem abs_spinKernelHSInner_le (P : SpinHermitianPair hD) {x y : M}
    (A B : SpinKernelFiber P x y) :
    |spinKernelHSInner P A B| ≤ spinKernelHSNorm P A * spinKernelHSNorm P B := by
  let _ : FiniteDimensional ℝ (SpinSpace P y) := spinSpace_finiteReal P y
  let e := stdOrthonormalBasis ℝ (SpinSpace P y)
  have h1 : |spinKernelHSInner P A B| ≤ ∑ i, ‖A (e i)‖ * ‖B (e i)‖ := by
    rw [spinKernelHSInner_eq_sum P e]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm _ _)
  have hsq : (∑ i, ‖A (e i)‖ * ‖B (e i)‖) ^ 2 ≤
      (spinKernelHSNorm P A * spinKernelHSNorm P B) ^ 2 := by
    rw [mul_pow, spinKernelHSNorm_sq, spinKernelHSNorm_sq,
      spinKernelHSInner_eq_sum P e, spinKernelHSInner_eq_sum P e]
    simp_rw [real_inner_self_eq_norm_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  exact h1.trans (le_of_sq_le_sq hsq
    (mul_nonneg (spinKernelHSNorm_nonneg P A) (spinKernelHSNorm_nonneg P B)))

theorem spinKernelHSNorm_add_le (P : SpinHermitianPair hD) {x y : M}
    (A B : SpinKernelFiber P x y) :
    spinKernelHSNorm P (A + B) ≤ spinKernelHSNorm P A + spinKernelHSNorm P B := by
  have hsq : spinKernelHSNorm P (A + B) ^ 2 ≤
      (spinKernelHSNorm P A + spinKernelHSNorm P B) ^ 2 := by
    rw [spinKernelHSNorm_sq, spinKernelHSInner_add_left, spinKernelHSInner_add_right,
      spinKernelHSInner_add_right, spinKernelHSInner_comm P B A, add_sq,
      spinKernelHSNorm_sq, spinKernelHSNorm_sq]
    have hcs := (le_abs_self (spinKernelHSInner P A B)).trans (abs_spinKernelHSInner_le P A B)
    linarith
  exact le_of_sq_le_sq hsq
    (add_nonneg (spinKernelHSNorm_nonneg P A) (spinKernelHSNorm_nonneg P B))

theorem spinKernelHSNorm_sub_le (P : SpinHermitianPair hD) {x y : M}
    (A B : SpinKernelFiber P x y) :
    spinKernelHSNorm P (A - B) ≤ spinKernelHSNorm P A + spinKernelHSNorm P B := by
  rw [sub_eq_add_neg]
  simpa using spinKernelHSNorm_add_le P A (-B)

theorem spinNorm_apply_le (P : SpinHermitianPair hD) {x y : M}
    (A : SpinKernelFiber P x y) (s : SpinSpace P y) :
    spinNorm P x (A s) ≤ spinKernelHSNorm P A * spinNorm P y s := by
  let _ : FiniteDimensional ℝ (SpinSpace P x) := spinSpace_finiteReal P x
  let eX := stdOrthonormalBasis ℝ (SpinSpace P x)
  let Astar := spinKernelAdjoint P A
  have hsq : spinNorm P x (A s) ^ 2 ≤ (spinKernelHSNorm P A * spinNorm P y s) ^ 2 := by
    rw [mul_pow, spinKernelHSNorm_sq, spinNorm_eq_norm, spinNorm_eq_norm]
    have hnorm : ‖A s‖ ^ 2 = ∑ i, ⟪eX i, A s⟫_ℝ ^ 2 := by
      rw [← eX.repr.norm_map, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [eX.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    calc ∑ i, ⟪eX i, A s⟫_ℝ ^ 2
        = ∑ i, ⟪Astar (eX i), s⟫_ℝ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm, spinInner_apply_left,
            real_inner_comm]
      _ ≤ ∑ i, (‖Astar (eX i)‖ * ‖s‖) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ sq_le_sq.mpr ?_
          rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact abs_real_inner_le_norm _ _
      _ = (∑ i, ‖Astar (eX i)‖ ^ 2) * ‖s‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.sum_mul]
      _ = spinKernelHSInner P A A * ‖s‖ ^ 2 := by
          congr 1
          rw [← spinKernelHSInner_adjoint P A A, spinKernelHSInner_eq_sum P eX]
          exact Finset.sum_congr rfl fun i _ ↦ (real_inner_self_eq_norm_sq _).symm
  exact le_of_sq_le_sq hsq
    (mul_nonneg (spinKernelHSNorm_nonneg P A) (spinNorm_nonneg P y s))

theorem spinKernelHSNorm_comp_le (P : SpinHermitianPair hD) {x y z : M}
    (A : SpinKernelFiber P x y) (B : SpinKernelFiber P y z) :
    spinKernelHSNorm P (A.comp B) ≤ spinKernelHSNorm P A * spinKernelHSNorm P B := by
  let _ : FiniteDimensional ℝ (SpinSpace P z) := spinSpace_finiteReal P z
  let eZ := stdOrthonormalBasis ℝ (SpinSpace P z)
  have hsq : spinKernelHSNorm P (A.comp B) ^ 2 ≤
      (spinKernelHSNorm P A * spinKernelHSNorm P B) ^ 2 := by
    rw [mul_pow, spinKernelHSNorm_sq, spinKernelHSNorm_sq, spinKernelHSNorm_sq,
      spinKernelHSInner_eq_sum P eZ, spinKernelHSInner_eq_sum P eZ, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      ← spinNorm_eq_norm, ← spinNorm_eq_norm, ← spinKernelHSNorm_sq, ← mul_pow]
    have h1 : 0 ≤ spinNorm P x (A (B (eZ i))) := spinNorm_nonneg P x _
    have h2 : 0 ≤ spinKernelHSNorm P A * spinNorm P y (B (eZ i)) :=
      mul_nonneg (spinKernelHSNorm_nonneg P A) (spinNorm_nonneg P y _)
    exact sq_le_sq' (by linarith) (spinNorm_apply_le P A (B (eZ i)))
  exact le_of_sq_le_sq hsq
    (mul_nonneg (spinKernelHSNorm_nonneg P A) (spinKernelHSNorm_nonneg P B))

theorem spinKernelTrace_eq_hsInner_id (P : SpinHermitianPair hD) {x : M}
    (A : SpinKernelFiber P x x) :
    spinKernelTrace P A =
      spinKernelHSInner P (ContinuousLinearMap.id ℂ (SpinSpace P x)) A := by
  rw [spinKernelTrace, spinKernelHSInner, spinKernelAdjoint_id, ContinuousLinearMap.id_comp]

theorem spinKernelHSNorm_id (P : SpinHermitianPair hD) (x : M) :
    spinKernelHSNorm P (ContinuousLinearMap.id ℂ (SpinSpace P x)) =
      Real.sqrt (Module.finrank ℝ (SpinSpace P x)) := by
  let _ : FiniteDimensional ℝ (SpinSpace P x) := spinSpace_finiteReal P x
  rw [spinKernelHSNorm, ← spinKernelTrace_eq_hsInner_id, spinKernelTrace]
  simp

theorem abs_spinKernelTrace_le (P : SpinHermitianPair hD) {x : M}
    (A : SpinKernelFiber P x x) :
    |spinKernelTrace P A| ≤
      Real.sqrt (Module.finrank ℝ (SpinSpace P x)) * spinKernelHSNorm P A := by
  rw [spinKernelTrace_eq_hsInner_id, ← spinKernelHSNorm_id P x]
  exact abs_spinKernelHSInner_le P _ A

theorem finrank_real_spinSpace (P : SpinHermitianPair hD) (x : M) :
    Module.finrank ℝ (SpinSpace P x) = 2 * 2 ^ (2 * (k + 1)) := by
  let _ : FiniteDimensional ℂ (SpinSpace P x) :=
    VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (SpinSpace P) x
  have h := (Module.finrank_mul_finrank ℝ ℂ (SpinSpace P x)).symm
  rw [Complex.finrank_real_complex, finrank_spinSpace P x] at h
  exact h

theorem spinKernelHSNorm_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (P : SpinHermitianPair hD) {x y : M} {F : α → SpinKernelFiber P x y}
    (hF : Integrable F μ) :
    spinKernelHSNorm P (∫ a, F a ∂μ) ≤ ∫ a, spinKernelHSNorm P (F a) ∂μ := by
  let _ : FiniteDimensional ℂ (SpinSpace P x) :=
    VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (SpinSpace P) x
  let _ : FiniteDimensional ℂ (SpinSpace P y) :=
    VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (SpinSpace P) y
  let _ : FiniteDimensional ℝ (SpinSpace P x) := spinSpace_finiteReal P x
  let _ : CompleteSpace (SpinSpace P x) := FiniteDimensional.completeSpace ℝ (SpinSpace P x)
  let _ : FiniteDimensional ℝ (SpinSpace P y) := spinSpace_finiteReal P y
  let _ : FiniteDimensional ℝ (SpinKernelFiber P x y) := Module.Finite.trans ℂ _
  let e := stdOrthonormalBasis ℝ (SpinSpace P y)
  let Φ : SpinKernelFiber P x y →ₗ[ℝ]
      PiLp 2 (fun _ : Fin (Module.finrank ℝ (SpinSpace P y)) ↦ SpinSpace P x) :=
    { toFun := fun A ↦ WithLp.toLp 2 (fun i ↦ A (e i))
      map_add' := fun A B ↦ by ext i; simp
      map_smul' := fun c A ↦ by ext i; simp }
  let Φc := Φ.toContinuousLinearMap
  have hnorm : ∀ A, ‖Φc A‖ = spinKernelHSNorm P A := fun A ↦ by
    have hsq : ‖Φc A‖ ^ 2 = spinKernelHSNorm P A ^ 2 := by
      rw [spinKernelHSNorm_sq, spinKernelHSInner_eq_sum P e, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖A (e i)‖ ^ 2 = _
      rw [real_inner_self_eq_norm_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (spinKernelHSNorm_nonneg P A)).mp hsq
  calc spinKernelHSNorm P (∫ a, F a ∂μ)
      = ‖Φc (∫ a, F a ∂μ)‖ := (hnorm _).symm
    _ = ‖∫ a, Φc (F a) ∂μ‖ := by rw [Φc.integral_comp_comm hF]
    _ ≤ ∫ a, ‖Φc (F a)‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ a, spinKernelHSNorm P (F a) ∂μ :=
      integral_congr_ae (ae_of_all _ fun a ↦ hnorm (F a))

end SpinFiberAlgebra

/-! ### 2. Global `L²` identities for `spinDiracFun`, `spinLaplacianFun`, and `spinGrading` -/

section GlobalSpinL2

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {k : ℕ} {o : Manifold.Orientation I M (Fin (4 * (k + 1)))}
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos I]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg I]
  {Dpos : differentialOperators ℝ C^∞⟮I, M; ℝ⟯
    Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
  {Dneg : differentialOperators ℝ C^∞⟮I, M; ℝ⟯
    Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1}
  {hD : IsChiralSpinDiracPair o Dpos Dneg}

/-- `C^n` smoothness predicate for sections of `SpinSpace P`. -/
def IsSmoothSpinor (P : SpinHermitianPair hD) (n : WithTop ℕ∞)
    (σ : Π x : M, SpinSpace P x) : Prop :=
  ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) n
    (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y (σ y))

theorem isSmoothSpinor_iff_prod (P : SpinHermitianPair hD) {n : WithTop ℕ∞}
    {σ : Π x : M, SpinSpace P x} :
    IsSmoothSpinor P n σ ↔
      ContMDiff I (I.prod 𝓘(ℝ, Fpos)) n (fun y ↦ TotalSpace.mk' Fpos y (σ y).1) ∧
      ContMDiff I (I.prod 𝓘(ℝ, Fneg)) n (fun y ↦ TotalSpace.mk' Fneg y (σ y).2) := by
  constructor
  · intro h
    exact ⟨fun x ↦ ((Bundle.contMDiffAt_totalSpace_prod_iff (f := fun y ↦
        TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y))).1 (h x)).1,
      fun x ↦ ((Bundle.contMDiffAt_totalSpace_prod_iff (f := fun y ↦
        TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y))).1 (h x)).2⟩
  · rintro ⟨h1, h2⟩ x
    exact (Bundle.contMDiffAt_totalSpace_prod_iff (f := fun y ↦
      TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (σ y))).2 ⟨h1 x, h2 x⟩

theorem isSmoothSpinor_spinDiracFun (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P ∞ σ) :
    IsSmoothSpinor P ∞ (spinDiracFun P S σ) :=
  contMDiff_spinDiracFun P S hσ

theorem isSmoothSpinor_spinLaplacianFun (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {σ : Π x : M, SpinSpace P x}
    (hσ : IsSmoothSpinor P ∞ σ) :
    IsSmoothSpinor P ∞ (spinLaplacianFun P S σ) :=
  contMDiff_spinDiracFun P S (contMDiff_spinDiracFun P S hσ)

theorem isSmoothSpinor_spinGrading (P : SpinHermitianPair hD) {n : WithTop ℕ∞}
    {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P n σ) :
    IsSmoothSpinor P n (fun x ↦ spinGrading P x (σ x)) := by
  rw [isSmoothSpinor_iff_prod] at hσ ⊢
  have hG1 : (fun y ↦ TotalSpace.mk' Fpos y (spinGrading P y (σ y)).1) =
      fun y ↦ TotalSpace.mk' Fpos y (σ y).1 := funext fun y ↦ by
    rw [show (σ y : SpinSpace P y) = ((σ y).1, (σ y).2) from rfl, spinGrading_apply]
  have hG2 : (fun y ↦ TotalSpace.mk' Fneg y (spinGrading P y (σ y)).2) =
      fun y ↦ TotalSpace.mk' Fneg y (-(σ y).2) := funext fun y ↦ by
    rw [show (σ y : SpinSpace P y) = ((σ y).1, (σ y).2) from rfl, spinGrading_apply]
  refine ⟨?_, ?_⟩
  · rw [hG1]; exact hσ.1
  · rw [hG2]; intro x; exact (hσ.2 x).neg_section

theorem continuous_spinInner (P : SpinHermitianPair hD)
    {σ₁ σ₂ : Π x : M, SpinSpace P x}
    (h₁ : IsSmoothSpinor P 0 σ₁) (h₂ : IsSmoothSpinor P 0 σ₂) :
    Continuous (fun x ↦ ⟪σ₁ x, σ₂ x⟫_ℝ) := by
  rw [continuous_iff_continuousAt]; intro x
  have hc := (((spinSpaceMetric P).contMDiff x).of_le
    (by simp : (0 : WithTop ℕ∞) ≤ ∞)).clm_bundle_apply (h₁ x)
  have hc2 : ContMDiffAt I 𝓘(ℝ, ℝ) 0
      (fun m ↦ (((spinSpaceMetric P).inner m) (σ₁ m)) (σ₂ m)) x := by
    simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.trivialization_apply] using hc.clm_bundle_apply (h₂ x)
  exact hc2.continuousAt

theorem continuous_spinNorm (P : SpinHermitianPair hD) {σ : Π x : M, SpinSpace P x}
    (hσ : IsSmoothSpinor P 0 σ) :
    Continuous (fun x ↦ spinNorm P x (σ x)) :=
  (continuous_spinInner P hσ hσ).sqrt

/-- `spinDiracFun` anticommutes with `spinGrading` on smooth spinor sections. -/
theorem spinGrading_spinDiracFun (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P ∞ σ) (x : M) :
    spinGrading P x (spinDiracFun P S σ x) =
      -spinDiracFun P S (fun y ↦ spinGrading P y (σ y)) x := by
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [spinDiracFun_eq_sum P S σ e, spinDiracFun_eq_sum P S _ e, map_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [spinCov_comm_spinGrading P S hσ x (e a), ← ContinuousLinearMap.comp_apply,
    spinGrading_comp_spinClifford, neg_apply, ContinuousLinearMap.comp_apply]

/-- `spinLaplacianFun` commutes with `spinGrading` on smooth spinor sections. -/
theorem spinGrading_spinLaplacianFun (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {σ : Π x : M, SpinSpace P x}
    (hσ : IsSmoothSpinor P ∞ σ) (x : M) :
    spinGrading P x (spinLaplacianFun P S σ x) =
      spinLaplacianFun P S (fun y ↦ spinGrading P y (σ y)) x := by
  have hDσ : IsSmoothSpinor P ∞ (spinDiracFun P S σ) := isSmoothSpinor_spinDiracFun P S hσ
  have hGDσ : IsSmoothSpinor P ∞ (fun y ↦ spinGrading P y (spinDiracFun P S σ y)) :=
    isSmoothSpinor_spinGrading P hDσ
  rw [spinLaplacianFun_def, spinGrading_spinDiracFun P S hDσ x]
  have hfun : spinDiracFun P S (fun y ↦ spinGrading P y (σ y)) =
      fun y ↦ (-1 : ℂ) • spinGrading P y (spinDiracFun P S σ y) := by
    funext y
    rw [neg_one_smul, eq_comm, neg_eq_iff_eq_neg]
    exact spinGrading_spinDiracFun P S hσ y
  rw [spinLaplacianFun_def, hfun]
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [spinDiracFun_eq_sum P S _ e, spinDiracFun_eq_sum P S _ e, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [spinCov_complex_smul P S (-1 : ℂ) hGDσ x (e a), map_smul, neg_one_smul]

/-- `L²` self-adjointness of `spinDiracFun P S` on smooth sections of `SpinSpace P`. -/
theorem integral_spinInner_spinDiracFun_comm [I.Boundaryless] (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {σ₁ σ₂ : Π x : M, SpinSpace P x}
    (h₁ : IsSmoothSpinor P ∞ σ₁) (h₂ : IsSmoothSpinor P ∞ σ₂) :
    ∫ x, ⟪spinDiracFun P S σ₁ x, σ₂ x⟫_ℝ ∂riemannianVolume I M =
      ∫ x, ⟪σ₁ x, spinDiracFun P S σ₂ x⟫_ℝ ∂riemannianVolume I M := by
  rw [isSmoothSpinor_iff_prod] at h₁ h₂
  let ψ₁ : Cₛ^∞⟮I; Fpos, Spos⟯ := ⟨fun x ↦ (σ₁ x).1, h₁.1⟩
  let φ₁ : Cₛ^∞⟮I; Fneg, Sneg⟯ := ⟨fun x ↦ (σ₁ x).2, h₁.2⟩
  let ψ₂ : Cₛ^∞⟮I; Fpos, Spos⟯ := ⟨fun x ↦ (σ₂ x).1, h₂.1⟩
  let φ₂ : Cₛ^∞⟮I; Fneg, Sneg⟯ := ⟨fun x ↦ (σ₂ x).2, h₂.2⟩
  have h12 := integral_metricNeg_geomDiracPos_eq_metricPos_geomDiracNeg P S ψ₁ φ₂
  have h21 := integral_metricNeg_geomDiracPos_eq_metricPos_geomDiracNeg P S ψ₂ φ₁
  have hL : (fun x ↦ ⟪spinDiracFun P S σ₁ x, σ₂ x⟫_ℝ) =
      fun x ↦ P.metricPos.inner x ((geomDiracNeg P S).1 φ₁ x) (ψ₂ x) +
        P.metricNeg.inner x ((geomDiracPos P S).1 ψ₁ x) (φ₂ x) := funext fun x ↦ by
    rw [spinSpace_inner_eq, spinDiracFun_apply_prod, geomDiracNeg_apply, geomDiracPos_apply]
    rfl
  have hR : (fun x ↦ ⟪σ₁ x, spinDiracFun P S σ₂ x⟫_ℝ) =
      fun x ↦ P.metricPos.inner x (ψ₁ x) ((geomDiracNeg P S).1 φ₂ x) +
        P.metricNeg.inner x ((geomDiracPos P S).1 ψ₂ x) (φ₁ x) := funext fun x ↦ by
    rw [spinSpace_inner_eq, spinDiracFun_apply_prod, geomDiracNeg_apply, geomDiracPos_apply,
      P.metricNeg.symm]
    rfl
  have hfin : IsFiniteMeasure (riemannianVolume I M) := ⟨isCompact_univ.measure_lt_top⟩
  have hintPos1 : Integrable
      (fun x ↦ P.metricPos.inner x ((geomDiracNeg P S).1 φ₁ x) (ψ₂ x))
      (riemannianVolume I M) := by
    refine (ContMDiff.continuous (I := I) (I' := 𝓘(ℝ, ℝ)) (n := ∞)
      ?_).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    intro x
    have hev := ((P.metricPos.contMDiff x).clm_bundle_apply
      (((geomDiracNeg P S).1 φ₁).contMDiff x)).clm_bundle_apply (ψ₂.contMDiff x)
    simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.trivialization_apply] using hev
  have hintNeg1 : Integrable
      (fun x ↦ P.metricNeg.inner x ((geomDiracPos P S).1 ψ₁ x) (φ₂ x))
      (riemannianVolume I M) := by
    refine (ContMDiff.continuous (I := I) (I' := 𝓘(ℝ, ℝ)) (n := ∞)
      ?_).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    intro x
    have hev := ((P.metricNeg.contMDiff x).clm_bundle_apply
      (((geomDiracPos P S).1 ψ₁).contMDiff x)).clm_bundle_apply (φ₂.contMDiff x)
    simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.trivialization_apply] using hev
  have hintPos2 : Integrable
      (fun x ↦ P.metricPos.inner x (ψ₁ x) ((geomDiracNeg P S).1 φ₂ x))
      (riemannianVolume I M) := by
    refine (ContMDiff.continuous (I := I) (I' := 𝓘(ℝ, ℝ)) (n := ∞)
      ?_).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    intro x
    have hev := ((P.metricPos.contMDiff x).clm_bundle_apply
      (ψ₁.contMDiff x)).clm_bundle_apply (((geomDiracNeg P S).1 φ₂).contMDiff x)
    simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.trivialization_apply] using hev
  have hintNeg2 : Integrable
      (fun x ↦ P.metricNeg.inner x ((geomDiracPos P S).1 ψ₂ x) (φ₁ x))
      (riemannianVolume I M) := by
    refine (ContMDiff.continuous (I := I) (I' := 𝓘(ℝ, ℝ)) (n := ∞)
      ?_).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    intro x
    have hev := ((P.metricNeg.contMDiff x).clm_bundle_apply
      (((geomDiracPos P S).1 ψ₂).contMDiff x)).clm_bundle_apply (φ₁.contMDiff x)
    simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.trivialization_apply] using hev
  rw [hL, hR, integral_add hintPos1 hintNeg1, integral_add hintPos2 hintNeg2, h12]
  have h21' :
      ∫ x, P.metricPos.inner x ((geomDiracNeg P S).1 φ₁ x) (ψ₂ x) ∂riemannianVolume I M =
      ∫ x, P.metricNeg.inner x ((geomDiracPos P S).1 ψ₂ x) (φ₁ x)
        ∂riemannianVolume I M := by
    simpa only [P.metricPos.symm] using h21.symm
  rw [h21']
  ring

/-- `L²` Dirichlet identity for the spin Dirac Laplacian `D²`. -/
theorem integral_spinInner_spinLaplacianFun_eq_dirichlet [I.Boundaryless]
    (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    {σ₁ σ₂ : Π x : M, SpinSpace P x}
    (h₁ : IsSmoothSpinor P ∞ σ₁) (h₂ : IsSmoothSpinor P ∞ σ₂) :
    ∫ x, ⟪spinLaplacianFun P S σ₁ x, σ₂ x⟫_ℝ ∂riemannianVolume I M =
      ∫ x, ⟪spinDiracFun P S σ₁ x, spinDiracFun P S σ₂ x⟫_ℝ ∂riemannianVolume I M :=
  integral_spinInner_spinDiracFun_comm P S (isSmoothSpinor_spinDiracFun P S h₁) h₂

/-- `L²` symmetry of `spinLaplacianFun P S`. -/
theorem integral_spinInner_spinLaplacianFun_comm [I.Boundaryless] (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {σ₁ σ₂ : Π x : M, SpinSpace P x}
    (h₁ : IsSmoothSpinor P ∞ σ₁) (h₂ : IsSmoothSpinor P ∞ σ₂) :
    ∫ x, ⟪spinLaplacianFun P S σ₁ x, σ₂ x⟫_ℝ ∂riemannianVolume I M =
      ∫ x, ⟪σ₁ x, spinLaplacianFun P S σ₂ x⟫_ℝ ∂riemannianVolume I M := by
  calc ∫ x, ⟪spinLaplacianFun P S σ₁ x, σ₂ x⟫_ℝ ∂riemannianVolume I M
      = ∫ x, ⟪spinDiracFun P S σ₁ x, spinDiracFun P S σ₂ x⟫_ℝ
          ∂riemannianVolume I M :=
        integral_spinInner_spinLaplacianFun_eq_dirichlet P S h₁ h₂
    _ = ∫ x, ⟪spinDiracFun P S σ₂ x, spinDiracFun P S σ₁ x⟫_ℝ
          ∂riemannianVolume I M :=
        integral_congr_ae (ae_of_all _ fun _ ↦ real_inner_comm _ _)
    _ = ∫ x, ⟪spinLaplacianFun P S σ₂ x, σ₁ x⟫_ℝ ∂riemannianVolume I M :=
        (integral_spinInner_spinLaplacianFun_eq_dirichlet P S h₂ h₁).symm
    _ = ∫ x, ⟪σ₁ x, spinLaplacianFun P S σ₂ x⟫_ℝ ∂riemannianVolume I M :=
        integral_congr_ae (ae_of_all _ fun _ ↦ real_inner_comm _ _)

/-- `L²` nonnegativity of `spinLaplacianFun P S`. -/
theorem integral_spinInner_spinLaplacianFun_self_nonneg [I.Boundaryless]
    (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P) {σ : Π x : M, SpinSpace P x}
    (hσ : IsSmoothSpinor P ∞ σ) :
    0 ≤ ∫ x, ⟪spinLaplacianFun P S σ x, σ x⟫_ℝ ∂riemannianVolume I M := by
  rw [integral_spinInner_spinLaplacianFun_eq_dirichlet P S hσ hσ]
  exact integral_nonneg fun _ ↦ real_inner_self_nonneg

/-- `L²` definiteness on continuous spinor sections: `∫ ‖σ(x)‖² dV = 0 → σ = 0`. -/
theorem eq_zero_of_integral_spinInner_self_eq_zero (P : SpinHermitianPair hD)
    {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 0 σ)
    (h0 : ∫ x, ⟪σ x, σ x⟫_ℝ ∂riemannianVolume I M = 0) :
    σ = 0 := by
  have _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsFiniteMeasure (riemannianVolume I M) := ⟨isCompact_univ.measure_lt_top⟩
  have hcont : Continuous (fun x ↦ ⟪σ x, σ x⟫_ℝ) := continuous_spinInner P hσ hσ
  have hint : Integrable (fun x ↦ ⟪σ x, σ x⟫_ℝ) (riemannianVolume I M) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae : (fun x ↦ ⟪σ x, σ x⟫_ℝ) =ᵐ[riemannianVolume I M] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ real_inner_self_nonneg) hint).1 h0
  have hpt : ∀ x, ⟪σ x, σ x⟫_ℝ = 0 := fun x ↦
    congrFun ((hcont.ae_eq_iff_eq (riemannianVolume I M) continuous_zero).1 hae) x
  funext x
  exact inner_self_eq_zero.mp (hpt x)

end GlobalSpinL2

end IndexTheory

end
