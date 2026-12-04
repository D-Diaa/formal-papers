module

public import PaperLib.Geometry.Complex.ChernConnection
public import PaperLib.Topology.VectorBundle.IdempotentEnd
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Pseudo-Hermitian Vector Bundles, Subbundle Shape Operators, and Gauss–Codazzi–Mainardi Equations

Coordinate-free differential geometry of smooth complex vector bundles $V \to M$ over real smooth
manifolds equipped with a smooth nondegenerate (possibly indefinite) Hermitian sesquilinear form
$h$, an $h$-compatible connection $\nabla$, and a smooth idempotent subbundle projector $P$.

## Main declarations

- `PseudoHermitianBundle.Form`, `PseudoHermitianBundle.Form.ofHermitianBundle`,
  `PseudoHermitianBundle.Form.trivialOfHermitianMatrix`: smooth nondegenerate Hermitian
  sesquilinear fiber forms of arbitrary signature, with canonical constructors from positive
  Hermitian bundles and invertible Hermitian matrices on trivial bundles.
- `PseudoHermitianBundle.complProj`, `PseudoHermitianBundle.Form.IsSelfAdjointProjector`,
  `PseudoHermitianBundle.Form.IsSelfAdjointProjector.compl`,
  `PseudoHermitianBundle.Form.IsSelfAdjointProjector.eq_zero_of_forall_proj`,
  `PseudoHermitianBundle.Form.IsSelfAdjointProjector.eq_zero_of_forall_compl`: complementary
  projectors, $h$-self-adjoint projectors, orthogonality, and automatic nondegeneracy of the
  restricted form on $\mathrm{im}(P)$ and $\ker(P)$ in arbitrary signature.
- `CovariantDerivative.IsPseudoHermitianCompatible`,
  `CovariantDerivative.IsPseudoHermitianCompatible.curvatureOperator_skewHermitian`,
  `CovariantDerivative.IsPseudoHermitianCompatible.mvfderiv_apply_eq_subbundleDeriv`:
  $h$-compatible connections, skew-Hermitianness of ambient curvature, and $h$-compatibility on
  projected sections.
- `CovariantDerivative.shapeOperator`, `CovariantDerivative.adjointShapeOperator`,
  `CovariantDerivative.shapeOperator_eq_hom_of_proj`,
  `CovariantDerivative.adjointShapeOperator_eq_hom_of_ker`,
  `CovariantDerivative.IsPseudoHermitianCompatible.apply_shapeOperator_eq_adjointShapeOperator`,
  `CovariantDerivative.weingarten_proj`, `CovariantDerivative.weingarten_ker`: subbundle shape
  operators, induced $\mathrm{Hom}$-bundle bridges $(\nabla_X P)$, $h$-adjointness, and Weingarten
  decompositions.
- `CovariantDerivative.IsPseudoHermitianCompatible.gauss_proj`,
  `CovariantDerivative.IsPseudoHermitianCompatible.gauss_ker`: off-diagonal parallel and normal
  Gauss curvature equations for arbitrary compatible connections on pseudo-Hermitian bundles.
- `CovariantDerivative.shapeOperatorDeriv`, `CovariantDerivative.adjointShapeOperatorDeriv`,
  `CovariantDerivative.codazzi_proj`, `CovariantDerivative.codazzi_ker`: exterior covariant
  derivatives of the shape operators along any torsion-free base connection and parallel/normal
  Codazzi–Mainardi equations.
- `PseudoHermitianBundle.indefiniteSplitForm2`,
  `PseudoHermitianBundle.exists_indefinite_subbundle_witness`: concrete signature-$(1, 1)$
  non-vacuity witness on `Bundle.Trivial ℝ (EuclideanSpace ℂ (Fin 2))`.
-/

public section

open Bundle ContinuousLinearMap FiberBundle VectorField
open scoped ContDiff Manifold Matrix Topology

noncomputable section

namespace PseudoHermitianBundle

section Form

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

variable (I F V) in
/-- A smooth nondegenerate (possibly indefinite) Hermitian sesquilinear form on a complex vector
bundle `V → M` over a real charted space `(M, I)`, conjugate-linear in the first fiber argument and
complex-linear in the second fiber argument. -/
@[ext]
structure Form where
  /-- Pointwise continuous real-bilinear fiber pairing `V x →L[ℝ] V x →L[ℝ] ℂ`. -/
  toFun : Π x : M, V x →L[ℝ] V x →L[ℝ] ℂ
  /-- Smoothness of `toFun` as a section of the real bilinear hom-bundle into `ℂ`. -/
  contMDiff_toFun : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℂ)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℂ) x (toFun x))
  /-- Hermitian conjugate symmetry `h x u v = conj (h x v u)`. -/
  conj_symm (x : M) (u v : V x) : toFun x u v = starRingEnd ℂ (toFun x v u)
  /-- Complex linearity in the second fiber argument `h x u (c • v) = c * h x u v`. -/
  smul_right (x : M) (c : ℂ) (u v : V x) : toFun x u (c • v) = c * toFun x u v
  /-- Fiberwise nondegeneracy in the first argument: if `h x u v = 0` for all `v`, then `u = 0`. -/
  eq_zero_of_forall_right (x : M) {u : V x} : (∀ v : V x, toFun x u v = 0) → u = 0

namespace Form

/-- Coercion of a `PseudoHermitianBundle.Form` to its fiberwise real-bilinear pairing. -/
instance instCoeFun : CoeFun (Form I F V) (fun _ ↦ Π x : M, V x →L[ℝ] V x →L[ℝ] ℂ) where
  coe h := h.toFun

/-- Conjugate linearity in the first fiber argument: `h x (c • u) v = conj c * h x u v`. -/
@[simp]
theorem apply_smul_left (h : Form I F V) (x : M) (c : ℂ) (u v : V x) :
    h x (c • u) v = starRingEnd ℂ c * h x u v := by
  rw [h.conj_symm x (c • u) v, h.smul_right x c v u, map_mul, ← h.conj_symm x u v]

/-- Complex linearity in the second fiber argument: `h x u (c • v) = c * h x u v`. -/
@[simp]
theorem apply_smul_right (h : Form I F V) (x : M) (c : ℂ) (u v : V x) :
    h x u (c • v) = c * h x u v :=
  h.smul_right x c u v

/-- Sesquilinearity in the second argument: `h x u (v + c • w) = h x u v + c * h x u w`. -/
theorem apply_add_smul_right (h : Form I F V) (x : M) (c : ℂ) (u v w : V x) :
    h x u (v + c • w) = h x u v + c * h x u w := by
  rw [map_add, h.apply_smul_right]

/-- Sesquilinearity in the first argument: `h x (u + c • w) v = h x u v + conj c * h x w v`. -/
theorem apply_add_smul_left (h : Form I F V) (x : M) (c : ℂ) (u w v : V x) :
    h x (u + c • w) v = h x u v + starRingEnd ℂ c * h x w v := by
  rw [map_add, add_apply, h.apply_smul_left]

/-- Every diagonal pairing `h x u u` has zero imaginary part. -/
@[simp]
theorem im_apply_self (h : Form I F V) (x : M) (u : V x) : (h x u u).im = 0 :=
  Complex.conj_eq_iff_im.mp (h.conj_symm x u u).symm

/-- Fiberwise nondegeneracy in the second argument: if `h x u v = 0` for all `u`, then `v = 0`. -/
theorem eq_zero_of_forall_left (h : Form I F V) (x : M) {v : V x}
    (hv : ∀ u : V x, h x u v = 0) : v = 0 :=
  h.eq_zero_of_forall_right x fun u ↦ by rw [h.conj_symm x v u, hv u, map_zero]

/-- Characterization of the zero vector by vanishing right pairings `h x u · = 0`. -/
@[simp]
theorem forall_right_eq_zero_iff (h : Form I F V) (x : M) (u : V x) :
    (∀ v : V x, h x u v = 0) ↔ u = 0 :=
  ⟨h.eq_zero_of_forall_right x, fun hu v ↦ by simp [hu]⟩

/-- Characterization of the zero vector by vanishing left pairings `h x · v = 0`. -/
@[simp]
theorem forall_left_eq_zero_iff (h : Form I F V) (x : M) (v : V x) :
    (∀ u : V x, h x u v = 0) ↔ v = 0 :=
  ⟨h.eq_zero_of_forall_left x, fun hv u ↦ by simp [hv]⟩

/-- Smoothness of `y ↦ h y (σ y) (τ y)` for `C^n` (`n ≤ ∞`) sections `σ, τ`. -/
theorem contMDiff_apply (h : Form I F V) {n : ℕ∞ω} (hn : n ≤ ∞) {σ τ : Π x : M, V x}
    (hσ : CMDiff n (T% σ)) (hτ : CMDiff n (T% τ)) :
    ContMDiff I 𝓘(ℝ, ℂ) n (fun x ↦ h x (σ x) (τ x)) := fun x ↦ by
  have htot : ContMDiffAt I (I.prod 𝓘(ℝ, ℂ)) n
      (fun y ↦ TotalSpace.mk' ℂ (E := Bundle.Trivial M ℂ) y (h y (σ y) (τ y))) x :=
    ContMDiffAt.clm_bundle_apply₂ (F₁ := F) (F₂ := F)
      ((h.contMDiff_toFun.of_le hn).contMDiffAt.comp x contMDiffAt_id) (hσ x) (hτ x)
  exact (contMDiffAt_totalSpace_iff.mp htot).2

/-- Differentiability at `x` of `y ↦ h y (σ y) (τ y)` for sections differentiable at `x`. -/
theorem mdifferentiableAt_apply (h : Form I F V) {x : M} {σ τ : Π y : M, V y}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ h y (σ y) (τ y)) x := by
  have htot : MDifferentiableAt I (I.prod 𝓘(ℝ, ℂ))
      (fun y ↦ TotalSpace.mk' ℂ (E := Bundle.Trivial M ℂ) y (h y (σ y) (τ y))) x :=
    MDifferentiableAt.clm_bundle_apply₂ (F₁ := F) (F₂ := F)
      (h.contMDiff_toFun.mdifferentiableAt (by simp)) hσ hτ
  exact ((mdifferentiableWithinAt_totalSpace ..).mp htot).2

end Form

end Form

section Constructors

private def innerProductCLM (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] :
    W →L[ℝ] W →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v : W ↦ inner ℂ u v) (fun u v w ↦ inner_add_left u v w)
      (fun c u v ↦ by
        rw [← algebraMap_smul ℂ c u, Complex.coe_algebraMap, inner_smul_left,
          Complex.conj_ofReal, Complex.real_smul])
      (fun u v w ↦ inner_add_right u v w)
      (fun c u v ↦ by
        rw [← algebraMap_smul ℂ c v, Complex.coe_algebraMap, inner_smul_right,
          Complex.real_smul]))
    1 (fun u v ↦ by simpa only [LinearMap.mk₂_apply, one_mul] using norm_inner_le_norm u v)

/-- Every smooth positive-definite Hermitian vector bundle canonically induces a
`PseudoHermitianBundle.Form` whose fiberwise pairing is `inner ℂ`. -/
def Form.ofHermitianBundle
    {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
    [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    [hB : IsContMDiffHermitianBundle I ∞ F V] : Form I F V where
  toFun x := innerProductCLM (V x)
  contMDiff_toFun := by
    rcases hB.exists_contMDiff with ⟨g, hs, hg⟩
    refine hs.congr fun x ↦ congrArg (TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℂ) x) ?_
    ext u v
    exact hg x u v
  conj_symm _ u v := by
    change inner ℂ u v = starRingEnd ℂ (inner ℂ v u)
    exact (inner_conj_symm (𝕜 := ℂ) u v).symm
  smul_right _ c u v := inner_smul_right u v c
  eq_zero_of_forall_right _ {u} hu := by
    have hself : inner ℂ u u = 0 := hu u
    exact (inner_self_eq_zero (𝕜 := ℂ)).mp hself

@[simp, grind =]
theorem Form.ofHermitianBundle_apply
    {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
    [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    [IsContMDiffHermitianBundle I ∞ F V] (x : M) (u v : V x) :
    Form.ofHermitianBundle I (F := F) (V := V) x u v = inner ℂ u v := by rfl

private def matrixSesqBilin {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    EuclideanSpace ℂ ι →ₗ[ℝ] EuclideanSpace ℂ ι →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun u v : EuclideanSpace ℂ ι ↦ star u.ofLp ⬝ᵥ A.mulVec v.ofLp)
    (fun u v w ↦ by simp [add_dotProduct])
    (fun c u v ↦ by
      have hc : star ((c : ℂ) • u.ofLp) ⬝ᵥ A.mulVec v.ofLp =
          (c : ℂ) * (star u.ofLp ⬝ᵥ A.mulVec v.ofLp) := by simp [smul_dotProduct]
      exact hc)
    (fun u v w ↦ by simp [Matrix.mulVec_add, dotProduct_add])
    (fun c u v ↦ by
      have hc : star u.ofLp ⬝ᵥ A.mulVec ((c : ℂ) • v.ofLp) =
          (c : ℂ) * (star u.ofLp ⬝ᵥ A.mulVec v.ofLp) := by
        simp [Matrix.mulVec_smul, dotProduct_smul]
      exact hc)

private def matrixSesqCLM {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι →L[ℝ] ℂ :=
  let _ : FiniteDimensional ℝ (EuclideanSpace ℂ ι) := Module.Finite.trans ℂ _
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := EuclideanSpace ℂ ι) (F' := ℂ)).toLinearMap.comp
      (matrixSesqBilin A))

private theorem matrixSesqCLM_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ)
    (u v : EuclideanSpace ℂ ι) :
    matrixSesqCLM A u v = star u.ofLp ⬝ᵥ A.mulVec v.ofLp := by rfl

/-- Constant nondegenerate Hermitian matrix form `uᴴ A v` on the trivial bundle
`Bundle.Trivial M (EuclideanSpace ℂ ι)` for any invertible Hermitian matrix `A`. -/
def Form.trivialOfHermitianMatrix
    {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (hdet : IsUnit A.det) :
    Form I (EuclideanSpace ℂ ι) (Bundle.Trivial M (EuclideanSpace ℂ ι)) where
  toFun _ := matrixSesqCLM A
  contMDiff_toFun x := by
    simp only [contMDiffAt_section_iff]
    convert! contMDiffAt_const (c := matrixSesqCLM A)
    ext u v
    simp [hom_trivializationAt_apply, inCoordinates]
  conj_symm _ u v := by
    rw [matrixSesqCLM_apply, matrixSesqCLM_apply, starRingEnd_apply]
    conv_rhs => rw [← hA.eq]
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
      Finset.mul_sum, star_sum, star_mul, star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  smul_right _ c u v := by
    rw [matrixSesqCLM_apply, matrixSesqCLM_apply]
    change star u.ofLp ⬝ᵥ A.mulVec (c • v.ofLp) = c * (star u.ofLp ⬝ᵥ A.mulVec v.ofLp)
    simp [Matrix.mulVec_smul, dotProduct_smul]
  eq_zero_of_forall_right _ {u} hu := by
    let v : EuclideanSpace ℂ ι := WithLp.toLp 2 (A⁻¹.mulVec u.ofLp)
    have hv := hu v
    rw [matrixSesqCLM_apply] at hv
    change star u.ofLp ⬝ᵥ A.mulVec (A⁻¹.mulVec u.ofLp) = 0 at hv
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec] at hv
    ext i
    have hre := congrArg Complex.re hv
    have hsum : ∑ j : ι, Complex.normSq (u.ofLp j) = 0 := by
      simpa [dotProduct, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.normSq_apply] using hre
    have hi : Complex.normSq (u.ofLp i) = 0 :=
      le_antisymm
        (hsum ▸ Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (u.ofLp j))
          (Finset.mem_univ i))
        (Complex.normSq_nonneg _)
    exact Complex.normSq_eq_zero.mp hi

@[simp, grind =]
theorem Form.trivialOfHermitianMatrix_apply
    {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (hdet : IsUnit A.det)
    (x : M) (u v : EuclideanSpace ℂ ι) :
    Form.trivialOfHermitianMatrix I A hA hdet x u v = star u.ofLp ⬝ᵥ A.mulVec v.ofLp :=
  matrixSesqCLM_apply A u v

end Constructors

section ComplProj

variable {M : Type*} {V : M → Type*} [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]

/-- The complementary fiberwise operator `P' x = id - P x` of a family `P` of complex-linear
endomorphisms. -/
def complProj (P : Π x : M, V x →L[ℂ] V x) (x : M) : V x →L[ℂ] V x :=
  ContinuousLinearMap.id ℂ (V x) - P x

theorem complProj_def (P : Π x : M, V x →L[ℂ] V x) :
    complProj P = fun x ↦ ContinuousLinearMap.id ℂ (V x) - P x := by rfl

@[simp, grind =]
theorem complProj_apply (P : Π x : M, V x →L[ℂ] V x) (x : M) (u : V x) :
    complProj P x u = u - P x u := by rfl

@[simp]
theorem complProj_complProj (P : Π x : M, V x →L[ℂ] V x) : complProj (complProj P) = P := by
  funext x; ext u; simp [complProj]

end ComplProj

section Projector

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- `P : Π x : M, V x →L[ℂ] V x` is a smooth `h`-self-adjoint projector on `(V, h)` if its real
restriction is a smooth section of `Hom(V, V)`, `P x` is idempotent, and `h x u (P x v) =
h x (P x u) v` for all `x, u, v`. -/
structure Form.IsSelfAdjointProjector (h : Form I F V) (P : Π x : M, V x →L[ℂ] V x) : Prop where
  /-- Smoothness of `(P ·).restrictScalars ℝ` in the real endomorphism bundle. -/
  contMDiff_hom : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y ((P y).restrictScalars ℝ))
  /-- Pointwise idempotence `P x (P x u) = P x u`. -/
  idem (x : M) (u : V x) : P x (P x u) = P x u
  /-- Pointwise `h`-self-adjointness `h x u (P x v) = h x (P x u) v`. -/
  selfAdjoint (x : M) (u v : V x) : h x u (P x v) = h x (P x u) v

/-- Smoothness of `(complProj P ·).restrictScalars ℝ` from smoothness of `(P ·).restrictScalars ℝ`.
-/
theorem contMDiff_complProj_hom
    {P : Π x : M, V x →L[ℂ] V x}
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y
        ((P y).restrictScalars ℝ))) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y
        ((complProj P y).restrictScalars ℝ)) := by
  have hid : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F)
        (E := fun z ↦ V z →L[ℝ] V z) y (ContinuousLinearMap.id ℝ (V y))) := fun x ↦ by
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id,
      (contMDiffAt_const (c := ContinuousLinearMap.id ℝ F)).congr_of_eventuallyEq ?_⟩
    filter_upwards [(trivializationAt F V x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V x)] with y hy
    ext w
    simp [inCoordinates_eq hy hy]
  refine (hid.sub_section hP).congr fun y ↦ congrArg (TotalSpace.mk' (F →L[ℝ] F) y) ?_
  ext w
  simp [complProj]

namespace Form.IsSelfAdjointProjector

variable {h : Form I F V} {P : Π x : M, V x →L[ℂ] V x}

/-- Applying a smooth projector section to a `C^n` (`n ≤ ∞`) section gives a `C^n` section. -/
theorem contMDiff_proj_section (hP : h.IsSelfAdjointProjector P) {n : ℕ∞ω} (hn : n ≤ ∞)
    {σ : Π x : M, V x} (hσ : CMDiff n (T% σ)) :
    CMDiff n (T% (fun x ↦ P x (σ x))) :=
  ContMDiff.clm_bundle_apply (F₁ := F) (F₂ := F) (E₂ := V) (hP.contMDiff_hom.of_le hn) hσ

/-- The complementary family `complProj P = id - P` of an `h`-self-adjoint projector is also a
smooth `h`-self-adjoint projector. -/
theorem compl (hP : h.IsSelfAdjointProjector P) : h.IsSelfAdjointProjector (complProj P) where
  contMDiff_hom := contMDiff_complProj_hom hP.contMDiff_hom
  idem x u := by simp [complProj, hP.idem]
  selfAdjoint x u v := by simp only [complProj_apply, map_sub, sub_apply, hP.selfAdjoint]

/-- Sections in `im(P)` and `ker(P)` are `h`-orthogonal at every base point. -/
theorem apply_eq_zero_of_proj_of_ker (hP : h.IsSelfAdjointProjector P) {x : M} {u w : V x}
    (hu : P x u = u) (hw : P x w = 0) : h x u w = 0 := by
  rw [← hu, ← hP.selfAdjoint, hw, map_zero]

/-- **Automatic nondegeneracy on `im(P)`**: even for indefinite `h`, if `u ∈ im(P x)` pairs to `0`
with every `v ∈ im(P x)`, then `u = 0`. -/
theorem eq_zero_of_forall_proj (hP : h.IsSelfAdjointProjector P) {x : M} {u : V x}
    (hu : P x u = u) (h0 : ∀ v : V x, P x v = v → h x u v = 0) : u = 0 :=
  h.eq_zero_of_forall_right x fun w ↦ by
    rw [← hu, ← hP.selfAdjoint]
    exact h0 (P x w) (hP.idem x w)

/-- **Automatic nondegeneracy on `ker(P)`**: even for indefinite `h`, if `u ∈ ker(P x)` pairs to
`0` with every `v ∈ ker(P x)`, then `u = 0`. -/
theorem eq_zero_of_forall_compl (hP : h.IsSelfAdjointProjector P) {x : M} {u : V x}
    (hu : P x u = 0) (h0 : ∀ v : V x, P x v = 0 → h x u v = 0) : u = 0 :=
  eq_zero_of_forall_proj (compl hP) (by simp [complProj, hu]) fun v hv ↦ by
    have hv0 : P x v = 0 := by
      have hsub : v - P x v = v := hv
      exact sub_eq_self.mp hsub
    exact h0 v hv0

end Form.IsSelfAdjointProjector

end Projector

end PseudoHermitianBundle

namespace CovariantDerivative

open PseudoHermitianBundle

section ShapeDefs

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V]

/-- Subbundle **shape operator** `S(σ, X) = (id - P) (∇_X (P σ))` mapping into `ker(P)`. -/
def shapeOperator (P : Π x : M, V x →L[ℂ] V x) (cov : CovariantDerivative I F V)
    (σ : Π x : M, V x) (X : Π x : M, TangentSpace I x) (x : M) : V x :=
  complProj P x (cov (fun y ↦ P y (σ y)) x (X x))

theorem shapeOperator_def (P : Π x : M, V x →L[ℂ] V x) (cov : CovariantDerivative I F V)
    (σ : Π x : M, V x) (X : Π x : M, TangentSpace I x) :
    shapeOperator P cov σ X = fun x ↦ complProj P x (cov (fun y ↦ P y (σ y)) x (X x)) := by rfl

@[simp, grind =]
theorem shapeOperator_apply (P : Π x : M, V x →L[ℂ] V x) (cov : CovariantDerivative I F V)
    (σ : Π x : M, V x) (X : Π x : M, TangentSpace I x) (x : M) :
    shapeOperator P cov σ X x = complProj P x (cov (fun y ↦ P y (σ y)) x (X x)) := by rfl

/-- Adjoint **shape operator** `S†(τ, X) = - P (∇_X ((id - P) τ))` mapping into `im(P)` (equal to
`+ (∇_X P) τ` on sections `τ` of `ker(P)`). -/
def adjointShapeOperator (P : Π x : M, V x →L[ℂ] V x) (cov : CovariantDerivative I F V)
    (τ : Π x : M, V x) (X : Π x : M, TangentSpace I x) (x : M) : V x :=
  -P x (cov (fun y ↦ complProj P y (τ y)) x (X x))

theorem adjointShapeOperator_def (P : Π x : M, V x →L[ℂ] V x) (cov : CovariantDerivative I F V)
    (τ : Π x : M, V x) (X : Π x : M, TangentSpace I x) :
    adjointShapeOperator P cov τ X =
      fun x ↦ -P x (cov (fun y ↦ complProj P y (τ y)) x (X x)) := by rfl

@[simp, grind =]
theorem adjointShapeOperator_apply (P : Π x : M, V x →L[ℂ] V x) (cov : CovariantDerivative I F V)
    (τ : Π x : M, V x) (X : Π x : M, TangentSpace I x) (x : M) :
    adjointShapeOperator P cov τ X x = -P x (cov (fun y ↦ complProj P y (τ y)) x (X x)) := by rfl

/-- Duality between `shapeOperator` of `complProj P` and `-adjointShapeOperator` of `P`. -/
@[simp]
theorem shapeOperator_complProj (P : Π x : M, V x →L[ℂ] V x) (cov : CovariantDerivative I F V)
    (τ : Π x : M, V x) (X : Π x : M, TangentSpace I x) :
    shapeOperator (complProj P) cov τ X = -adjointShapeOperator P cov τ X := by
  funext x; simp [shapeOperator_apply, adjointShapeOperator_apply, complProj_complProj]

/-- `shapeOperator P cov σ X x` lies in `ker(P x)` whenever `P x` is idempotent. -/
theorem proj_shapeOperator_eq_zero {P : Π x : M, V x →L[ℂ] V x}
    (hidem : ∀ x u, P x (P x u) = P x u) (cov : CovariantDerivative I F V)
    (σ : Π x : M, V x) (X : Π x : M, TangentSpace I x) (x : M) :
    P x (shapeOperator P cov σ X x) = 0 := by
  simp [shapeOperator_apply, complProj_apply, hidem]

/-- `adjointShapeOperator P cov τ X x` lies in `im(P x)` whenever `P x` is idempotent. -/
theorem proj_adjointShapeOperator_eq {P : Π x : M, V x →L[ℂ] V x}
    (hidem : ∀ x u, P x (P x u) = P x u) (cov : CovariantDerivative I F V)
    (τ : Π x : M, V x) (X : Π x : M, TangentSpace I x) (x : M) :
    P x (adjointShapeOperator P cov τ X x) = adjointShapeOperator P cov τ X x := by
  simp [adjointShapeOperator_apply, hidem]

/-- **Parallel Weingarten equation**: for `σ` in `im(P)`, `∇_X σ = D_X σ + S(σ, X)`. -/
theorem weingarten_proj {P : Π x : M, V x →L[ℂ] V x} (cov : CovariantDerivative I F V)
    {σ : Π x : M, V x} (hPσ : ∀ y, P y (σ y) = σ y) (X : Π x : M, TangentSpace I x) (x : M) :
    cov σ x (X x) = subbundleDeriv P cov X σ x + shapeOperator P cov σ X x := by
  rw [subbundleDeriv_apply, shapeOperator_apply, complProj_apply,
    show (fun y ↦ P y (σ y)) = σ from funext hPσ]
  abel

/-- **Normal Weingarten equation**: for `τ` in `ker(P)`, `∇_X τ = D'_X τ - S†(τ, X)`. -/
theorem weingarten_ker {P : Π x : M, V x →L[ℂ] V x} (cov : CovariantDerivative I F V)
    {τ : Π x : M, V x} (hPτ : ∀ y, P y (τ y) = 0) (X : Π x : M, TangentSpace I x) (x : M) :
    cov τ x (X x) = subbundleDeriv (complProj P) cov X τ x - adjointShapeOperator P cov τ X x := by
  have hQτ : (fun y ↦ complProj P y (τ y)) = τ := funext fun y ↦ by simp [complProj_apply, hPτ]
  rw [subbundleDeriv_apply, adjointShapeOperator_apply, hQτ, complProj_apply]
  abel

end ShapeDefs

section Compatibility

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- A connection `cov` on `V` is compatible with a pseudo-Hermitian form `h` if `h` obeys the
Leibniz directional-derivative rule `X[h(σ, τ)] = h(∇_X σ, τ) + h(σ, ∇_X τ)` on differentiable
sections. -/
def IsPseudoHermitianCompatible (cov : CovariantDerivative I F V) (h : Form I F V) : Prop :=
  ∀ ⦃x : M⦄ ⦃σ τ : Π y : M, V y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
    ∀ v : TangentSpace I x, mvfderiv I (fun y ↦ h y (σ y) (τ y)) x v =
      h x (cov σ x v) (τ x) + h x (σ x) (cov τ x v)

omit [∀ x, IsScalarTower ℝ ℂ (V x)] in
theorem isPseudoHermitianCompatible_def (cov : CovariantDerivative I F V) (h : Form I F V) :
    cov.IsPseudoHermitianCompatible h =
      (∀ ⦃x : M⦄ ⦃σ τ : Π y : M, V y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
        ∀ v : TangentSpace I x, mvfderiv I (fun y ↦ h y (σ y) (τ y)) x v =
          h x (cov σ x v) (τ x) + h x (σ x) (cov τ x v)) := by rfl

omit [∀ x, IsScalarTower ℝ ℂ (V x)] in
@[simp, grind =]
theorem isPseudoHermitianCompatible_iff {cov : CovariantDerivative I F V} {h : Form I F V} :
    cov.IsPseudoHermitianCompatible h ↔
      ∀ ⦃x : M⦄ ⦃σ τ : Π y : M, V y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
        ∀ v : TangentSpace I x, mvfderiv I (fun y ↦ h y (σ y) (τ y)) x v =
          h x (cov σ x v) (τ x) + h x (σ x) (cov τ x v) := Iff.rfl

omit [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] in
/-- Bridge from positive-definite `IsHermitianCompatible` to `IsPseudoHermitianCompatible` on
`Form.ofHermitianBundle`. -/
theorem IsHermitianCompatible.isPseudoHermitianCompatible
    {W : M → Type*} [TopologicalSpace (TotalSpace F W)] [∀ x, NormedAddCommGroup (W x)]
    [∀ x, InnerProductSpace ℂ (W x)] [FiberBundle F W] [VectorBundle ℝ F W]
    [IsContMDiffHermitianBundle I ∞ F W] {cov : CovariantDerivative I F W}
    (hcov : cov.IsHermitianCompatible) :
    cov.IsPseudoHermitianCompatible (Form.ofHermitianBundle I (F := F) (V := W)) := by
  intro x σ τ hσ hτ v
  simpa using (CovariantDerivative.isHermitianCompatible_iff.mp hcov) hσ hτ v

omit [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- Twice-differentiated Leibniz rule for `h(σ, τ)` along a smooth `h`-compatible connection. -/
theorem IsPseudoHermitianCompatible.mvfderiv_mvfderiv_apply [IsManifold I ∞ M]
    {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞] {h : Form I F V}
    (hcov : cov.IsPseudoHermitianCompatible h) {X Y : Π x : M, TangentSpace I x}
    {σ τ : Π x : M, V x} (hY : CMDiff ∞ (T% Y)) (hσ : CMDiff ∞ (T% σ)) (hτ : CMDiff ∞ (T% τ))
    (x : M) :
    mvfderiv I (fun y ↦ mvfderiv I (fun z ↦ h z (σ z) (τ z)) y (Y y)) x (X x) =
      h x (cov (fun y ↦ cov σ y (Y y)) x (X x)) (τ x) +
      h x (cov σ x (Y x)) (cov τ x (X x)) +
      (h x (cov σ x (X x)) (cov τ x (Y x)) +
      h x (σ x) (cov (fun y ↦ cov τ y (Y y)) x (X x))) := by
  have hYσ := cov.contMDiff_apply hY hσ
  have hYτ := cov.contMDiff_apply hY hτ
  have hmetric : (fun y ↦ mvfderiv I (fun z ↦ h z (σ z) (τ z)) y (Y y)) =
      (fun y ↦ h y (cov σ y (Y y)) (τ y)) + fun y ↦ h y (σ y) (cov τ y (Y y)) :=
    funext fun y ↦ hcov (hσ.mdifferentiable (by simp) y) (hτ.mdifferentiable (by simp) y) (Y y)
  have hd1 := (h.contMDiff_apply le_rfl hYσ hτ).mdifferentiable (by simp) x
  have hd2 := (h.contMDiff_apply le_rfl hσ hYτ).mdifferentiable (by simp) x
  rw [hmetric, mvfderiv_add hd1 hd2, add_apply,
    hcov (hYσ.mdifferentiable (by simp) x) (hτ.mdifferentiable (by simp) x) (X x),
    hcov (hσ.mdifferentiable (by simp) x) (hYτ.mdifferentiable (by simp) x) (X x)]

omit [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- **Skew-Hermitianness of curvature**: for any smooth `h`-compatible connection `cov`,
`h(Ω(X, Y) σ, τ) + h(σ, Ω(X, Y) τ) = 0`. -/
theorem IsPseudoHermitianCompatible.curvatureOperator_skewHermitian
    [CompleteSpace E] [IsManifold I ∞ M] {cov : CovariantDerivative I F V}
    [ContMDiffCovariantDerivative cov ∞] {h : Form I F V}
    (hcov : cov.IsPseudoHermitianCompatible h) {X Y : Π x : M, TangentSpace I x}
    {σ τ : Π x : M, V x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hσ : CMDiff ∞ (T% σ)) (hτ : CMDiff ∞ (T% τ)) (x : M) :
    h x (cov.curvatureOperator X Y σ x) (τ x) + h x (σ x) (cov.curvatureOperator X Y τ x) = 0 := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  have hf2 : ContMDiffAt I 𝓘(ℝ, ℂ) 2 (fun y ↦ h y (σ y) (τ y)) x :=
    (h.contMDiff_apply (by simp) (hσ.of_le (by simp)) (hτ.of_le (by simp))).contMDiffAt
  have hcomm := mvfderiv_mlieBracket (𝕜 := ℝ) (I := I) (F := ℂ) (n := 2) hf2
    (by rw [minSmoothness_of_isRCLikeNormedField])
    (hX.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x)
  rw [hcov (hσ.mdifferentiable (by simp) x) (hτ.mdifferentiable (by simp) x) (mlieBracket I X Y x),
    hcov.mvfderiv_mvfderiv_apply hY hσ hτ x,
    hcov.mvfderiv_mvfderiv_apply hX hσ hτ x] at hcomm
  simp only [curvatureOperator_apply, map_sub, sub_apply]
  linear_combination -hcomm

omit [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- Skew-Hermitianness of curvature in equality form `h(σ, Ω(X, Y) τ) = - h(Ω(X, Y) σ, τ)`. -/
theorem IsPseudoHermitianCompatible.apply_curvatureOperator_eq_neg
    [CompleteSpace E] [IsManifold I ∞ M] {cov : CovariantDerivative I F V}
    [ContMDiffCovariantDerivative cov ∞] {h : Form I F V}
    (hcov : cov.IsPseudoHermitianCompatible h) {X Y : Π x : M, TangentSpace I x}
    {σ τ : Π x : M, V x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hσ : CMDiff ∞ (T% σ)) (hτ : CMDiff ∞ (T% τ)) (x : M) :
    h x (σ x) (cov.curvatureOperator X Y τ x) = -h x (cov.curvatureOperator X Y σ x) (τ x) :=
  eq_neg_of_add_eq_zero_right (hcov.curvatureOperator_skewHermitian hX hY hσ hτ x)

/-- Projected connection `D_X` preserves `h`-compatibility on sections of `im(P)`. -/
theorem IsPseudoHermitianCompatible.mvfderiv_apply_eq_subbundleDeriv
    {cov : CovariantDerivative I F V} {h : Form I F V}
    (hcov : cov.IsPseudoHermitianCompatible h) {P : Π x : M, V x →L[ℂ] V x}
    (hP : h.IsSelfAdjointProjector P) {x : M} {σ τ : Π y : M, V y}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x)
    (hPσ : ∀ y, P y (σ y) = σ y) (hPτ : ∀ y, P y (τ y) = τ y)
    (X : Π y : M, TangentSpace I y) :
    mvfderiv I (fun y ↦ h y (σ y) (τ y)) x (X x) =
      h x (subbundleDeriv P cov X σ x) (τ x) + h x (σ x) (subbundleDeriv P cov X τ x) := by
  rw [hcov hσ hτ (X x), subbundleDeriv_apply, subbundleDeriv_apply,
    show (fun y ↦ P y (σ y)) = σ from funext hPσ,
    show (fun y ↦ P y (τ y)) = τ from funext hPτ,
    ← hP.selfAdjoint x (cov σ x (X x)) (τ x), hPτ x,
    hP.selfAdjoint x (σ x) (cov τ x (X x)), hPσ x]

/-- On finite-rank bundles, `shapeOperator` on `σ ∈ im(P)` equals `(∇_X P) σ` via `cov.hom cov`. -/
theorem shapeOperator_eq_hom_of_proj [IsManifold I 1 M] [FiniteDimensional ℝ F]
    [ContMDiffVectorBundle 1 F V I] {P : Π x : M, V x →L[ℂ] V x}
    (hP : MDiff (fun y ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun z ↦ V z →L[ℝ] V z) y ((P y).restrictScalars ℝ)))
    (cov : CovariantDerivative I F V) {σ : Π x : M, V x} {x : M}
    (hσ : MDiffAt (T% σ) x) (hPσ : ∀ y, P y (σ y) = σ y) (X : Π y : M, TangentSpace I y) :
    shapeOperator P cov σ X x =
      cov.hom cov (fun y ↦ (P y).restrictScalars ℝ) x (X x) (σ x) := by
  rw [hom_apply cov cov (hP x) hσ (X x), shapeOperator_apply, complProj_apply]
  simp only [coe_restrictScalars', show (fun y ↦ P y (σ y)) = σ from funext hPσ]

/-- On finite-rank bundles, `adjointShapeOperator` on `τ ∈ ker(P)` equals `(∇_X P) τ` via
`cov.hom cov`. -/
theorem adjointShapeOperator_eq_hom_of_ker [IsManifold I 1 M] [FiniteDimensional ℝ F]
    [ContMDiffVectorBundle 1 F V I] {P : Π x : M, V x →L[ℂ] V x}
    (hP : MDiff (fun y ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun z ↦ V z →L[ℝ] V z) y ((P y).restrictScalars ℝ)))
    (cov : CovariantDerivative I F V) {τ : Π x : M, V x} {x : M}
    (hτ : MDiffAt (T% τ) x) (hPτ : ∀ y, P y (τ y) = 0) (X : Π y : M, TangentSpace I y) :
    adjointShapeOperator P cov τ X x =
      cov.hom cov (fun y ↦ (P y).restrictScalars ℝ) x (X x) (τ x) := by
  have hQτ : (fun y ↦ complProj P y (τ y)) = τ := funext fun y ↦ by simp [complProj_apply, hPτ]
  have hP0 : (fun y ↦ P y (τ y)) = 0 := funext hPτ
  rw [hom_apply cov cov (hP x) hτ (X x), adjointShapeOperator_apply, hQτ]
  change -P x (cov τ x (X x)) = cov (fun y ↦ P y (τ y)) x (X x) - P x (cov τ x (X x))
  rw [hP0, cov.zero, Pi.zero_apply, zero_apply, zero_sub]

/-- **Self-adjointness of `∇_X P`**: for an `h`-compatible connection `cov` and an `h`-self-adjoint
projector `P`, the endomorphism covariant derivative `∇_X P` is `h`-self-adjoint on every fiber. -/
theorem IsPseudoHermitianCompatible.apply_hom_selfAdjoint [IsManifold I 1 M]
    [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]
    {cov : CovariantDerivative I F V} {h : Form I F V}
    (hcov : cov.IsPseudoHermitianCompatible h) {P : Π x : M, V x →L[ℂ] V x}
    (hP : h.IsSelfAdjointProjector P) (x : M) (v : TangentSpace I x) (u w : V x) :
    h x u (cov.hom cov (fun y ↦ (P y).restrictScalars ℝ) x v w) =
      h x (cov.hom cov (fun y ↦ (P y).restrictScalars ℝ) x v u) w := by
  let σ := extend F u
  let τ := extend F w
  have hσ : MDiffAt (T% σ) x := mdifferentiableAt_extend I F u
  have hτ : MDiffAt (T% τ) x := mdifferentiableAt_extend I F w
  have hPσ : MDiffAt (T% (fun y ↦ P y (σ y))) x :=
    (hP.contMDiff_hom.mdifferentiableAt (by simp)).clm_bundle_apply hσ
  have hPτ : MDiffAt (T% (fun y ↦ P y (τ y))) x :=
    (hP.contMDiff_hom.mdifferentiableAt (by simp)).clm_bundle_apply hτ
  have heq : (fun y ↦ h y (σ y) (P y (τ y))) = fun y ↦ h y (P y (σ y)) (τ y) :=
    funext fun y ↦ hP.selfAdjoint y (σ y) (τ y)
  have hd1 := hcov hσ hPτ v
  have hd2 := hcov hPσ hτ v
  rw [heq] at hd1
  have hdiff := hd1.symm.trans hd2
  rw [← extend_apply_self (F := F) u, ← extend_apply_self (F := F) w]
  change h x (σ x) (cov.hom cov (fun y ↦ (P y).restrictScalars ℝ) x v (τ x)) =
    h x (cov.hom cov (fun y ↦ (P y).restrictScalars ℝ) x v (σ x)) (τ x)
  rw [hom_apply cov cov (hP.contMDiff_hom.mdifferentiableAt (by simp)) hτ v,
    hom_apply cov cov (hP.contMDiff_hom.mdifferentiableAt (by simp)) hσ v]
  change h x (σ x) (cov (fun y ↦ P y (τ y)) x v - P x (cov τ x v)) =
    h x (cov (fun y ↦ P y (σ y)) x v - P x (cov σ x v)) (τ x)
  rw [map_sub, map_sub, sub_apply, ← hP.selfAdjoint x (cov σ x v) (τ x),
    hP.selfAdjoint x (σ x) (cov τ x v)]
  linear_combination hdiff

/-- **`h`-adjointness of `shapeOperator` and `adjointShapeOperator`**:
`h((1 - P) τ, S(σ, X)) = h(S†(τ, X), P σ)`. -/
theorem IsPseudoHermitianCompatible.apply_shapeOperator_eq_adjointShapeOperator
    {cov : CovariantDerivative I F V} {h : Form I F V}
    (hcov : cov.IsPseudoHermitianCompatible h) {P : Π x : M, V x →L[ℂ] V x}
    (hP : h.IsSelfAdjointProjector P) {X : Π x : M, TangentSpace I x}
    {σ τ : Π x : M, V x} (hσ : CMDiff ∞ (T% σ)) (hτ : CMDiff ∞ (T% τ)) (x : M) :
    h x (complProj P x (τ x)) (shapeOperator P cov σ X x) =
      h x (adjointShapeOperator P cov τ X x) (P x (σ x)) := by
  have hPσ := (Form.IsSelfAdjointProjector.contMDiff_proj_section hP le_rfl hσ).mdifferentiable
    (by simp) x
  have hQτ := (Form.IsSelfAdjointProjector.contMDiff_proj_section hP.compl le_rfl
    hτ).mdifferentiable (by simp) x
  have h0 : (fun y ↦ h y (complProj P y (τ y)) (P y (σ y))) = fun _ ↦ 0 :=
    funext fun y ↦ by
      rw [hP.selfAdjoint, complProj_apply, map_sub, hP.idem, sub_self, map_zero, zero_apply]
  have hd := hcov hQτ hPσ (X x)
  rw [h0, mvfderiv_const, zero_apply] at hd
  rw [shapeOperator_apply, adjointShapeOperator_apply, map_neg, neg_apply,
    hP.compl.selfAdjoint, hP.compl.idem, ← hP.selfAdjoint, hP.idem]
  linear_combination -hd

/-- Adjointness specialized to `τ ∈ ker(P)` and `σ ∈ im(P)`:
`h(τ, S(σ, X)) = h(S†(τ, X), σ)`. -/
theorem IsPseudoHermitianCompatible.apply_shapeOperator_eq_of_ker_of_proj
    {cov : CovariantDerivative I F V} {h : Form I F V}
    (hcov : cov.IsPseudoHermitianCompatible h) {P : Π x : M, V x →L[ℂ] V x}
    (hP : h.IsSelfAdjointProjector P) {X : Π x : M, TangentSpace I x}
    {σ τ : Π x : M, V x} (hσ : CMDiff ∞ (T% σ)) (hτ : CMDiff ∞ (T% τ))
    (hPσ : ∀ y, P y (σ y) = σ y) (hPτ : ∀ y, P y (τ y) = 0) (x : M) :
    h x (τ x) (shapeOperator P cov σ X x) = h x (adjointShapeOperator P cov τ X x) (σ x) := by
  simpa [complProj_apply, hPτ x, hPσ x] using
    hcov.apply_shapeOperator_eq_adjointShapeOperator hP hσ hτ x

/-- Tensoriality of `shapeOperator` over complex scalar functions `f : M → ℂ` differentiable at `x`.
-/
theorem shapeOperator_complex_smul [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [VectorBundle ℂ F V]
    [∀ x, ContinuousSMul ℂ (V x)]
    {P : Π x : M, V x →L[ℂ] V x} (hidem : ∀ x u, P x (P x u) = P x u)
    {cov : CovariantDerivative I F V} (hcplx : cov.IsComplexConnection)
    {f : M → ℂ} {σ : Π x : M, V x} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (hPσ : MDiffAt (T% (fun y ↦ P y (σ y))) x)
    (X : Π y : M, TangentSpace I y) :
    shapeOperator P cov (f • σ) X x = f x • shapeOperator P cov σ X x := by
  have hf_re : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ (f y).re) x :=
    ((Complex.reCLM.contMDiff (n := ∞)).mdifferentiable (by simp)).mdifferentiableAt.comp x hf
  have hf_im : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ (f y).im) x :=
    ((Complex.imCLM.contMDiff (n := ∞)).mdifferentiable (by simp)).mdifferentiableAt.comp x hf
  let τ : Π y : M, V y := fun y ↦ P y (σ y)
  have hdecomp : (fun y ↦ P y ((f • σ) y)) =
      (fun y ↦ (f y).re) • τ + (fun y ↦ (f y).im) • (Complex.I • τ) := funext fun y ↦ by
    change P y (f y • σ y) = (f y).re • τ y + (f y).im • (Complex.I • τ y)
    rw [map_smul, ← algebraMap_smul ℂ (f y).re, ← algebraMap_smul ℂ (f y).im,
      Complex.coe_algebraMap, smul_smul, ← add_smul, Complex.re_add_im]
  have hIτ : MDiffAt (T% (Complex.I • τ)) x := hPσ.const_smul_section Complex.I
  rw [shapeOperator_apply, hdecomp,
    cov.isCovariantDerivativeOnUniv.add (hf_re.smul_section hPσ) (hf_im.smul_section hIτ),
    add_apply, cov.covariantDerivative_smul_section_apply hf_re hPσ,
    cov.covariantDerivative_smul_section_apply hf_im hIτ, hcplx.complex_I_smul hPσ]
  have hker : complProj P x (P x (σ x)) = 0 := by simp [complProj_apply, hidem]
  simp only [τ, Pi.smul_apply, smul_apply, map_add, map_smul_of_tower, map_smul, hker,
    smul_zero, add_zero]
  rw [← algebraMap_smul ℂ (f x).re, ← algebraMap_smul ℂ (f x).im, Complex.coe_algebraMap,
    smul_smul, ← add_smul, Complex.re_add_im, shapeOperator_apply]

end Compatibility

section GaussAndCodazzi

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- **Parallel Gauss equation** on a pseudo-Hermitian vector bundle `(V, h, cov, P)`:
for smooth sections `ϕ, ψ` in `im(P)` and smooth vector fields `X, Y`,
`h(ϕ, Ω^∥(X, Y) ψ) = h(ϕ, Ω(X, Y) ψ) + h(S(ϕ, X), S(ψ, Y)) - h(S(ϕ, Y), S(ψ, X))`. -/
theorem IsPseudoHermitianCompatible.gauss_proj {cov : CovariantDerivative I F V}
    [ContMDiffCovariantDerivative cov ∞] {h : Form I F V}
    (hcov : cov.IsPseudoHermitianCompatible h) {P : Π x : M, V x →L[ℂ] V x}
    (hP : h.IsSelfAdjointProjector P) {X Y : Π x : M, TangentSpace I x}
    {ϕ ψ : Π x : M, V x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hϕ : CMDiff ∞ (T% ϕ)) (hψ : CMDiff ∞ (T% ψ))
    (hPϕ : ∀ y, P y (ϕ y) = ϕ y) (hPψ : ∀ y, P y (ψ y) = ψ y) (x : M) :
    h x (ϕ x) (subbundleCurvature P cov X Y ψ x) =
      h x (ϕ x) (cov.curvatureOperator X Y ψ x) +
      h x (shapeOperator P cov ϕ X x) (shapeOperator P cov ψ Y x) -
      h x (shapeOperator P cov ϕ Y x) (shapeOperator P cov ψ X x) := by
  have hstep (U W : Π y : M, TangentSpace I y) (hW : CMDiff ∞ (T% W)) :
      h x (ϕ x) (subbundleDeriv P cov U (subbundleDeriv P cov W ψ) x) =
        h x (ϕ x) (cov (fun y ↦ cov ψ y (W y)) x (U x)) +
        h x (shapeOperator P cov ϕ U x) (shapeOperator P cov ψ W x) := by
    have hWψ := cov.contMDiff_apply hW hψ
    have hDW : CMDiff ∞ (T% (subbundleDeriv P cov W ψ)) := by
      have heq : subbundleDeriv P cov W ψ = fun y ↦ P y (cov ψ y (W y)) :=
        funext fun y ↦ by rw [subbundleDeriv_apply, show (fun z ↦ P z (ψ z)) = ψ from funext hPψ]
      rw [heq]
      exact Form.IsSelfAdjointProjector.contMDiff_proj_section hP le_rfl hWψ
    have hSW : CMDiff ∞ (T% (shapeOperator P cov ψ W)) := by
      have heq : shapeOperator P cov ψ W = fun y ↦ complProj P y (cov ψ y (W y)) :=
        funext fun y ↦ by rw [shapeOperator_apply, show (fun z ↦ P z (ψ z)) = ψ from funext hPψ]
      rw [heq]
      exact Form.IsSelfAdjointProjector.contMDiff_proj_section hP.compl le_rfl hWψ
    have hPDW : ∀ y, P y (subbundleDeriv P cov W ψ y) = subbundleDeriv P cov W ψ y :=
      fun y ↦ by rw [subbundleDeriv_apply]; exact hP.idem y _
    have hPSW : ∀ y, P y (shapeOperator P cov ψ W y) = 0 :=
      fun y ↦ proj_shapeOperator_eq_zero hP.idem cov ψ W y
    have hadj : h x (ϕ x) (cov (shapeOperator P cov ψ W) x (U x)) =
        -h x (shapeOperator P cov ϕ U x) (shapeOperator P cov ψ W x) := by
      have h1 := hcov.apply_shapeOperator_eq_of_ker_of_proj hP hϕ hSW hPϕ hPSW (X := U) x
      have hconj := congrArg (starRingEnd ℂ) h1
      rw [← h.conj_symm, ← h.conj_symm] at hconj
      have hQSW : (fun y ↦ complProj P y (shapeOperator P cov ψ W y)) = shapeOperator P cov ψ W :=
        funext fun y ↦ by rw [complProj_apply, hPSW y, sub_zero]
      have hPA : P x (cov (shapeOperator P cov ψ W) x (U x)) =
          -adjointShapeOperator P cov (shapeOperator P cov ψ W) U x := by
        rw [adjointShapeOperator_apply, hQSW, neg_neg]
      rw [← hPϕ x, ← hP.selfAdjoint, hPA, map_neg, hconj]
    have hsplit : (fun y ↦ cov ψ y (W y)) = subbundleDeriv P cov W ψ + shapeOperator P cov ψ W :=
      funext fun y ↦ weingarten_proj cov hPψ W y
    rw [hsplit, cov.isCovariantDerivativeOnUniv.add (hDW.mdifferentiable (by simp) x)
      (hSW.mdifferentiable (by simp) x), add_apply, map_add, hadj,
      subbundleDeriv_apply, show (fun y ↦ P y (subbundleDeriv P cov W ψ y)) =
        subbundleDeriv P cov W ψ from funext hPDW, hP.selfAdjoint, hPϕ x]
    ring
  rw [subbundleCurvature_apply, curvatureOperator_apply, map_sub, map_sub, map_sub, map_sub,
    hstep X Y hY, hstep Y X hX, subbundleDeriv_apply,
    show (fun y ↦ P y (ψ y)) = ψ from funext hPψ, hP.selfAdjoint, hPϕ x]
  ring

/-- **Normal Gauss (Ricci) equation** on `ker(P)`:
for smooth sections `ϕ, ψ` in `ker(P)` and smooth vector fields `X, Y`,
`h(ϕ, Ω^⊥(X, Y) ψ) = h(ϕ, Ω(X, Y) ψ) + h(S†(ϕ, X), S†(ψ, Y)) - h(S†(ϕ, Y), S†(ψ, X))`. -/
theorem IsPseudoHermitianCompatible.gauss_ker {cov : CovariantDerivative I F V}
    [ContMDiffCovariantDerivative cov ∞] {h : Form I F V}
    (hcov : cov.IsPseudoHermitianCompatible h) {P : Π x : M, V x →L[ℂ] V x}
    (hP : h.IsSelfAdjointProjector P) {X Y : Π x : M, TangentSpace I x}
    {ϕ ψ : Π x : M, V x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hϕ : CMDiff ∞ (T% ϕ)) (hψ : CMDiff ∞ (T% ψ))
    (hPϕ : ∀ y, P y (ϕ y) = 0) (hPψ : ∀ y, P y (ψ y) = 0) (x : M) :
    h x (ϕ x) (subbundleCurvature (complProj P) cov X Y ψ x) =
      h x (ϕ x) (cov.curvatureOperator X Y ψ x) +
      h x (adjointShapeOperator P cov ϕ X x) (adjointShapeOperator P cov ψ Y x) -
      h x (adjointShapeOperator P cov ϕ Y x) (adjointShapeOperator P cov ψ X x) := by
  have hQϕ : ∀ y, complProj P y (ϕ y) = ϕ y := fun y ↦ by simp [complProj_apply, hPϕ]
  have hQψ : ∀ y, complProj P y (ψ y) = ψ y := fun y ↦ by simp [complProj_apply, hPψ]
  have hg := hcov.gauss_proj hP.compl hX hY hϕ hψ hQϕ hQψ x
  simpa [shapeOperator_complProj] using hg

/-- Covariant derivative `(𝒟_X S)(ϕ, Y) = D'_X[S(ϕ, Y)] - S(D_X ϕ, Y) - S(ϕ, ∇̊_X Y)` of the shape
operator along a base tangent connection `covM`. -/
def shapeOperatorDeriv (P : Π x : M, V x →L[ℂ] V x) (cov : CovariantDerivative I F V)
    (covM : CovariantDerivative I E (TangentSpace I (M := M)))
    (X : Π x : M, TangentSpace I x) (ϕ : Π x : M, V x) (Y : Π x : M, TangentSpace I x)
    (x : M) : V x :=
  subbundleDeriv (complProj P) cov X (shapeOperator P cov ϕ Y) x -
    shapeOperator P cov (subbundleDeriv P cov X ϕ) Y x -
    shapeOperator P cov ϕ (fun y ↦ covM Y y (X y)) x

omit [∀ x, IsScalarTower ℝ ℂ (V x)] [VectorBundle ℝ F V] in
theorem shapeOperatorDeriv_def (P : Π x : M, V x →L[ℂ] V x) (cov : CovariantDerivative I F V)
    (covM : CovariantDerivative I E (TangentSpace I (M := M)))
    (X : Π x : M, TangentSpace I x) (ϕ : Π x : M, V x) (Y : Π x : M, TangentSpace I x) :
    shapeOperatorDeriv P cov covM X ϕ Y = fun x ↦
      subbundleDeriv (complProj P) cov X (shapeOperator P cov ϕ Y) x -
        shapeOperator P cov (subbundleDeriv P cov X ϕ) Y x -
        shapeOperator P cov ϕ (fun y ↦ covM Y y (X y)) x := by rfl

omit [∀ x, IsScalarTower ℝ ℂ (V x)] [VectorBundle ℝ F V] in
@[simp, grind =]
theorem shapeOperatorDeriv_apply (P : Π x : M, V x →L[ℂ] V x) (cov : CovariantDerivative I F V)
    (covM : CovariantDerivative I E (TangentSpace I (M := M)))
    (X : Π x : M, TangentSpace I x) (ϕ : Π x : M, V x) (Y : Π x : M, TangentSpace I x) (x : M) :
    shapeOperatorDeriv P cov covM X ϕ Y x =
      subbundleDeriv (complProj P) cov X (shapeOperator P cov ϕ Y) x -
        shapeOperator P cov (subbundleDeriv P cov X ϕ) Y x -
        shapeOperator P cov ϕ (fun y ↦ covM Y y (X y)) x := by rfl

/-- Covariant derivative `(𝒟_X S†)(ψ, Y) = D_X[S†(ψ, Y)] - S†(D'_X ψ, Y) - S†(ψ, ∇̊_X Y)` of the
adjoint shape operator along a base tangent connection `covM`. -/
def adjointShapeOperatorDeriv (P : Π x : M, V x →L[ℂ] V x) (cov : CovariantDerivative I F V)
    (covM : CovariantDerivative I E (TangentSpace I (M := M)))
    (X : Π x : M, TangentSpace I x) (ψ : Π x : M, V x) (Y : Π x : M, TangentSpace I x)
    (x : M) : V x :=
  subbundleDeriv P cov X (adjointShapeOperator P cov ψ Y) x -
    adjointShapeOperator P cov (subbundleDeriv (complProj P) cov X ψ) Y x -
    adjointShapeOperator P cov ψ (fun y ↦ covM Y y (X y)) x

omit [∀ x, IsScalarTower ℝ ℂ (V x)] [VectorBundle ℝ F V] in
theorem adjointShapeOperatorDeriv_def (P : Π x : M, V x →L[ℂ] V x) (cov : CovariantDerivative I F V)
    (covM : CovariantDerivative I E (TangentSpace I (M := M)))
    (X : Π x : M, TangentSpace I x) (ψ : Π x : M, V x) (Y : Π x : M, TangentSpace I x) :
    adjointShapeOperatorDeriv P cov covM X ψ Y = fun x ↦
      subbundleDeriv P cov X (adjointShapeOperator P cov ψ Y) x -
        adjointShapeOperator P cov (subbundleDeriv (complProj P) cov X ψ) Y x -
        adjointShapeOperator P cov ψ (fun y ↦ covM Y y (X y)) x := by rfl

omit [∀ x, IsScalarTower ℝ ℂ (V x)] [VectorBundle ℝ F V] in
@[simp, grind =]
theorem adjointShapeOperatorDeriv_apply (P : Π x : M, V x →L[ℂ] V x)
    (cov : CovariantDerivative I F V)
    (covM : CovariantDerivative I E (TangentSpace I (M := M)))
    (X : Π x : M, TangentSpace I x) (ψ : Π x : M, V x) (Y : Π x : M, TangentSpace I x) (x : M) :
    adjointShapeOperatorDeriv P cov covM X ψ Y x =
      subbundleDeriv P cov X (adjointShapeOperator P cov ψ Y) x -
        adjointShapeOperator P cov (subbundleDeriv (complProj P) cov X ψ) Y x -
        adjointShapeOperator P cov ψ (fun y ↦ covM Y y (X y)) x := by rfl

/-- **Parallel Codazzi–Mainardi equation**: for any smooth idempotent endomorphism `P`, smooth
connection `cov`, torsion-free base connection `covM`, and smooth `ϕ` in `im(P)`,
`(𝒟_X S)(ϕ, Y) - (𝒟_Y S)(ϕ, X) = (id - P) (Ω(X, Y) ϕ)`. -/
theorem codazzi_proj {P : Π x : M, V x →L[ℂ] V x}
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y
        ((P y).restrictScalars ℝ)))
    (hidem : ∀ x u, P x (P x u) = P x u)
    {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
    {covM : CovariantDerivative I E (TangentSpace I (M := M))} (ht : covM.IsTorsionFree)
    {X Y : Π x : M, TangentSpace I x} {ϕ : Π x : M, V x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hϕ : CMDiff ∞ (T% ϕ))
    (hPϕ : ∀ y, P y (ϕ y) = ϕ y) (x : M) :
    shapeOperatorDeriv P cov covM X ϕ Y x - shapeOperatorDeriv P cov covM Y ϕ X x =
      complProj P x (cov.curvatureOperator X Y ϕ x) := by
  have hQ := contMDiff_complProj_hom hP
  have hstep (U W : Π y : M, TangentSpace I y) (hW : CMDiff ∞ (T% W)) :
      subbundleDeriv (complProj P) cov U (shapeOperator P cov ϕ W) x =
        complProj P x (cov (fun y ↦ cov ϕ y (W y)) x (U x)) -
        shapeOperator P cov (subbundleDeriv P cov W ϕ) U x := by
    have hWϕ := cov.contMDiff_apply hW hϕ
    have hDW : CMDiff ∞ (T% (subbundleDeriv P cov W ϕ)) := by
      have heq : subbundleDeriv P cov W ϕ = fun y ↦ P y (cov ϕ y (W y)) :=
        funext fun y ↦ by rw [subbundleDeriv_apply, show (fun z ↦ P z (ϕ z)) = ϕ from funext hPϕ]
      rw [heq]
      exact ContMDiff.clm_bundle_apply (F₁ := F) (F₂ := F) (E₂ := V) hP hWϕ
    have hSW : CMDiff ∞ (T% (shapeOperator P cov ϕ W)) := by
      have heq : shapeOperator P cov ϕ W = fun y ↦ complProj P y (cov ϕ y (W y)) :=
        funext fun y ↦ by rw [shapeOperator_apply, show (fun z ↦ P z (ϕ z)) = ϕ from funext hPϕ]
      rw [heq]
      exact ContMDiff.clm_bundle_apply (F₁ := F) (F₂ := F) (E₂ := V) hQ hWϕ
    have hPDW : (fun y ↦ P y (subbundleDeriv P cov W ϕ y)) = subbundleDeriv P cov W ϕ :=
      funext fun y ↦ by rw [subbundleDeriv_apply]; exact hidem y _
    have hQSW : (fun y ↦ complProj P y (shapeOperator P cov ϕ W y)) = shapeOperator P cov ϕ W :=
      funext fun y ↦ by rw [complProj_apply, proj_shapeOperator_eq_zero hidem cov ϕ W y, sub_zero]
    have hsplit : (fun y ↦ cov ϕ y (W y)) = subbundleDeriv P cov W ϕ + shapeOperator P cov ϕ W :=
      funext fun y ↦ weingarten_proj cov hPϕ W y
    rw [hsplit, cov.isCovariantDerivativeOnUniv.add (hDW.mdifferentiable (by simp) x)
      (hSW.mdifferentiable (by simp) x), add_apply, map_add,
      subbundleDeriv_apply, hQSW, shapeOperator_apply, hPDW, add_sub_cancel_left]
  have htf := (CovariantDerivative.isTorsionFree_iff covM).mp ht
    (hX.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x)
  rw [shapeOperatorDeriv_apply, shapeOperatorDeriv_apply, hstep X Y hY, hstep Y X hX,
    shapeOperator_apply P cov ϕ (fun y ↦ covM Y y (X y)) x,
    shapeOperator_apply P cov ϕ (fun y ↦ covM X y (Y y)) x,
    show (fun y ↦ P y (ϕ y)) = ϕ from funext hPϕ,
    curvatureOperator_apply, map_sub, map_sub, ← htf, map_sub, map_sub]
  abel

/-- **Normal Codazzi–Mainardi equation**: for any smooth idempotent endomorphism `P`, smooth
connection `cov`, torsion-free base connection `covM`, and smooth `ψ` in `ker(P)`,
`(𝒟_X S†)(ψ, Y) - (𝒟_Y S†)(ψ, X) = - P (Ω(X, Y) ψ)`. -/
theorem codazzi_ker {P : Π x : M, V x →L[ℂ] V x}
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y
        ((P y).restrictScalars ℝ)))
    (hidem : ∀ x u, P x (P x u) = P x u)
    {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
    {covM : CovariantDerivative I E (TangentSpace I (M := M))} (ht : covM.IsTorsionFree)
    {X Y : Π x : M, TangentSpace I x} {ψ : Π x : M, V x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hψ : CMDiff ∞ (T% ψ))
    (hPψ : ∀ y, P y (ψ y) = 0) (x : M) :
    adjointShapeOperatorDeriv P cov covM X ψ Y x - adjointShapeOperatorDeriv P cov covM Y ψ X x =
      -P x (cov.curvatureOperator X Y ψ x) := by
  have hQ := contMDiff_complProj_hom hP
  have hQidem : ∀ y u, complProj P y (complProj P y u) = complProj P y u :=
    fun y u ↦ by simp [complProj_apply, hidem]
  have hQψ : ∀ y, complProj P y (ψ y) = ψ y := fun y ↦ by simp [complProj_apply, hPψ]
  have hc := codazzi_proj (cov := cov) hQ hQidem ht hX hY hψ hQψ x
  have hneg (U W : Π y : M, TangentSpace I y) (hW : CMDiff ∞ (T% W)) :
      shapeOperatorDeriv (complProj P) cov covM U ψ W x =
        -adjointShapeOperatorDeriv P cov covM U ψ W x := by
    have hAW : CMDiff ∞ (T% (fun y ↦ P y (adjointShapeOperator P cov ψ W y))) := by
      have h1 : CMDiff ∞ (T% (fun y ↦ -P y (cov ψ y (W y)))) :=
        (ContMDiff.clm_bundle_apply (F₁ := F) (F₂ := F) (E₂ := V) hP
          (cov.contMDiff_apply hW hψ)).neg_section
      have heq : (fun y ↦ P y (adjointShapeOperator P cov ψ W y)) =
          fun y ↦ -P y (cov ψ y (W y)) := funext fun y ↦ by
        rw [adjointShapeOperator_apply, show (fun z ↦ complProj P z (ψ z)) = ψ from funext hQψ,
          map_neg, hidem]
      exact h1.congr fun y ↦ congrArg (TotalSpace.mk' F y) (congrFun heq y)
    have hPneg : (fun y ↦ P y ((-adjointShapeOperator P cov ψ W) y)) =
        -fun y ↦ P y (adjointShapeOperator P cov ψ W y) := funext fun y ↦ map_neg (P y) _
    have hneg_sec : subbundleDeriv P cov U (-adjointShapeOperator P cov ψ W) x =
        -subbundleDeriv P cov U (adjointShapeOperator P cov ψ W) x := by
      rw [subbundleDeriv_apply, subbundleDeriv_apply, hPneg,
        cov.isCovariantDerivativeOnUniv.neg (hAW.mdifferentiable (by simp) x),
        neg_apply, map_neg]
    simp only [shapeOperatorDeriv_apply, adjointShapeOperatorDeriv_apply, complProj_complProj,
      shapeOperator_complProj, hneg_sec, Pi.neg_apply]
    abel
  rw [hneg X Y hY, hneg Y X hX, complProj_complProj] at hc
  calc adjointShapeOperatorDeriv P cov covM X ψ Y x -
        adjointShapeOperatorDeriv P cov covM Y ψ X x
      = -(-adjointShapeOperatorDeriv P cov covM X ψ Y x -
          -adjointShapeOperatorDeriv P cov covM Y ψ X x) := by abel
    _ = -P x (cov.curvatureOperator X Y ψ x) := by rw [hc]

end GaussAndCodazzi

end CovariantDerivative

namespace PseudoHermitianBundle

section Witnesses

private def splitMatrix2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, -1]

private theorem isHermitian_splitMatrix2 : splitMatrix2.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [splitMatrix2]

private theorem isUnit_det_splitMatrix2 : IsUnit splitMatrix2.det := by
  have hd : splitMatrix2.det = -1 := by
    simp [splitMatrix2, Matrix.det_diagonal, Fin.prod_univ_two]
  rw [hd]
  exact isUnit_one.neg

/-- Canonical indefinite signature-$(1, 1)$ pseudo-Hermitian form `diag(1, -1)` on the trivial
rank-`2` complex bundle over `ℝ`. -/
def indefiniteSplitForm2 :
    Form 𝓘(ℝ, ℝ) (EuclideanSpace ℂ (Fin 2)) (Bundle.Trivial ℝ (EuclideanSpace ℂ (Fin 2))) :=
  Form.trivialOfHermitianMatrix 𝓘(ℝ, ℝ) splitMatrix2 isHermitian_splitMatrix2
    isUnit_det_splitMatrix2

@[simp, grind =]
theorem indefiniteSplitForm2_apply (t : ℝ) (u v : EuclideanSpace ℂ (Fin 2)) :
    indefiniteSplitForm2 t u v =
      star (u.ofLp 0) * v.ofLp 0 - star (u.ofLp 1) * v.ofLp 1 := by
  rw [indefiniteSplitForm2, Form.trivialOfHermitianMatrix_apply, splitMatrix2, dotProduct,
    Fin.sum_univ_two]
  simp only [Pi.star_apply, Matrix.mulVec_diagonal, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- Non-vacuity and indefiniteness witness for `PseudoHermitianBundle.Form`: `indefiniteSplitForm2`
attains both strictly positive (`+1`) and strictly negative (`-1`) diagonal values while admitting a
smooth `h`-compatible connection and a smooth `h`-self-adjoint projector with non-vanishing shape
operator. -/
theorem exists_indefinite_subbundle_witness :
    let h := indefiniteSplitForm2
    let c₀ := CovariantDerivative.trivial (I := 𝓘(ℝ, ℝ)) (M := ℝ) (EuclideanSpace ℂ (Fin 2))
    (∃ uPos uNeg : EuclideanSpace ℂ (Fin 2),
      (h 0 uPos uPos).re = 1 ∧ (h 0 uNeg uNeg).re = -1) ∧
    c₀.IsPseudoHermitianCompatible h ∧
    ∃ (P : Π _ : ℝ, EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (X : Π t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t) (σ : ℝ → EuclideanSpace ℂ (Fin 2)),
      h.IsSelfAdjointProjector P ∧
      CMDiff ∞ (T% X) ∧
      ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℂ (Fin 2))) ∞
        (fun t ↦ TotalSpace.mk' (EuclideanSpace ℂ (Fin 2))
          (E := Bundle.Trivial ℝ (EuclideanSpace ℂ (Fin 2))) t (σ t)) ∧
      (∀ t, P t (σ t) = σ t) ∧
      c₀.shapeOperator P σ X 0 ≠ 0 := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  refine ⟨⟨e₀, e₁, ?_, ?_⟩, ?_, ?_⟩
  · simp [e₀]
  · simp [e₁]
  · intro t σ τ hσ hτ v
    have hσ' : DifferentiableAt ℝ σ t := by
      have hm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) σ t := by
        simpa only [mdifferentiableAt_section, Trivial.fiberBundle_trivializationAt',
          Trivial.trivialization_apply] using hσ
      exact hm.differentiableAt
    have hτ' : DifferentiableAt ℝ τ t := by
      have hm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) τ t := by
        simpa only [mdifferentiableAt_section, Trivial.fiberBundle_trivializationAt',
          Trivial.trivialization_apply] using hτ
      exact hm.differentiableAt
    let B : EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) →L[ℝ] ℂ :=
      indefiniteSplitForm2.toFun 0
    have hB : (fun s : ℝ ↦ indefiniteSplitForm2 s (σ s) (τ s)) = fun s ↦ B (σ s) (τ s) := rfl
    have hdf := DFunLike.congr_fun
      ((B.hasFDerivAt_of_bilinear hσ'.hasFDerivAt hτ'.hasFDerivAt).fderiv) (v : ℝ)
    rw [hB, CovariantDerivative.trivial_apply, CovariantDerivative.trivial_apply,
      TauCeti.mvfderiv_eq_fderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply,
      TauCeti.mvfderiv_eq_fderiv_apply]
    exact hdf.trans (add_comm _ _)
  · let _ : FiniteDimensional ℝ (EuclideanSpace ℂ (Fin 2)) := Module.Finite.trans ℂ _
    let s : ℝ → EuclideanSpace ℂ (Fin 2) :=
      fun t ↦ e₀ + ((t : ℂ) * Complex.I) • (e₀ + e₁)
    let P : Π _ : ℝ, EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := fun t ↦
      LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ (indefiniteSplitForm2 t (s t) w) • s t
          map_add' := fun u w ↦ by rw [map_add, add_smul]
          map_smul' := fun c w ↦ by
            rw [indefiniteSplitForm2.apply_smul_right, RingHom.id_apply, mul_smul] }
    have hs_smooth : ContDiff ℝ ∞ s :=
      contDiff_const.add
        ((Complex.ofRealCLM.contDiff.mul contDiff_const).smul contDiff_const)
    have hss : ∀ t : ℝ, indefiniteSplitForm2 t (s t) (s t) = 1 := fun t ↦ by
      simp [s, e₀, e₁, Complex.ext_iff]
    have hP_idem : ∀ t u, P t (P t u) = P t u := fun t u ↦ by
      change indefiniteSplitForm2 t (s t) (indefiniteSplitForm2 t (s t) u • s t) • s t =
        indefiniteSplitForm2 t (s t) u • s t
      rw [indefiniteSplitForm2.apply_smul_right, hss t, mul_one]
    have hP_sa : ∀ t u w, indefiniteSplitForm2 t u (P t w) =
        indefiniteSplitForm2 t (P t u) w := fun t u w ↦ by
      change indefiniteSplitForm2 t u (indefiniteSplitForm2 t (s t) w • s t) =
        indefiniteSplitForm2 t (indefiniteSplitForm2 t (s t) u • s t) w
      rw [indefiniteSplitForm2.apply_smul_right, indefiniteSplitForm2.apply_smul_left,
        ← indefiniteSplitForm2.conj_symm t u (s t)]
      ring
    have hP_smooth : ContMDiff 𝓘(ℝ, ℝ)
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2))) ∞
        (fun t ↦ TotalSpace.mk' (EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2))
          (E := fun r : ℝ ↦ Bundle.Trivial ℝ (EuclideanSpace ℂ (Fin 2)) r →L[ℝ]
            Bundle.Trivial ℝ (EuclideanSpace ℂ (Fin 2)) r)
          t ((P t).restrictScalars ℝ)) := by
      have hL : ContDiff ℝ ∞ (fun t ↦ (P t).restrictScalars ℝ) :=
        contDiff_clm_apply_iff.mpr fun w ↦ by
          change ContDiff ℝ ∞ fun t ↦ indefiniteSplitForm2 0 (s t) w • s t
          have hpair : ContDiff ℝ ∞ (fun t ↦ indefiniteSplitForm2 0 (s t) w) :=
            ((indefiniteSplitForm2 0).flip w).contDiff.comp hs_smooth
          exact hpair.smul hs_smooth
      exact fun t ↦ (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id,
        hL.contMDiff.contMDiffAt.congr_of_eventuallyEq <| Filter.Eventually.of_forall fun r ↦ by
          simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
            Trivial.continuousLinearMapAt_trivialization, Trivial.symmL_trivialization]
          exact ((P r).restrictScalars ℝ).id_comp.trans ((P r).restrictScalars ℝ).comp_id⟩
    let X : Π t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t := fun _ ↦ (1 : ℝ)
    have hPs : ∀ t, P t (s t) = s t := fun t ↦ by
      change indefiniteSplitForm2 t (s t) (s t) • s t = s t
      rw [hss t, one_smul]
    refine ⟨P, X, s, ⟨hP_smooth, hP_idem, hP_sa⟩,
      fun t ↦ by
        rw [contMDiffAt_section_iff]; simp only [trivializationAt_model_space_apply]
        exact contMDiffAt_const,
      fun t ↦ by
        simpa only [contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
          Trivial.trivialization_apply] using hs_smooth.contMDiff.contMDiffAt,
      hPs, ?_⟩
    have hds : HasDerivAt s (Complex.I • (e₀ + e₁)) 0 := by
      have hc : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) ((1 : ℂ) * Complex.I) 0 :=
        (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := 0)).mul_const Complex.I
      simpa [s] using (hc.smul_const (e₀ + e₁)).const_add e₀
    have hm : mvfderiv 𝓘(ℝ, ℝ) s 0 (X 0) = Complex.I • (e₀ + e₁) := by
      rw [TauCeti.mvfderiv_eq_fderiv_apply, hds.hasFDerivAt.fderiv]
      simp [X]
    have hP0v : P 0 (Complex.I • (e₀ + e₁)) = Complex.I • e₀ := by
      change indefiniteSplitForm2 0 (s 0) (Complex.I • (e₀ + e₁)) • s 0 = Complex.I • e₀
      have hs0 : s 0 = e₀ := by simp [s]
      rw [hs0, indefiniteSplitForm2.apply_smul_right]
      have hp : indefiniteSplitForm2 0 e₀ (e₀ + e₁) = 1 := by simp [e₀, e₁]
      rw [hp, mul_one]
    rw [CovariantDerivative.shapeOperator_apply, funext hPs, CovariantDerivative.trivial_apply, hm,
      complProj_apply, hP0v]
    intro heq
    have hsub : Complex.I • (e₀ + e₁) - Complex.I • e₀ = Complex.I • e₁ := by module
    rw [hsub] at heq
    have h1 : ((Complex.I • e₁).ofLp 1 : ℂ) = Complex.I := by simp [e₁]
    rw [heq] at h1
    exact Complex.I_ne_zero h1.symm

end Witnesses

end PseudoHermitianBundle
