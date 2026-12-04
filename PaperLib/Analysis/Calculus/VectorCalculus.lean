module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Three-Dimensional Vector, Form, Pullback, and Lie-Derivative Calculus

This module develops classical three-dimensional Euclidean vector and differential-form proxy
calculus on $\mathbb{R}^3 = \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,3)$ under the
metric-volume Hodge--de Rham identifications of scalar functions ($0$-forms), vector fields,
$1$-forms, and $2$-forms:

- Linear and multilinear operations on `Vec3` and `Mat3`: cross product `cross3D`, matrix-vector
  action `matAct3D`, outer product `outerProd3D`, symmetric and skew-symmetric parts, and the
  adjugate/cofactor cross-product equivariance identities
  $(M a) \times (M b) = M^{\mathrm{adj}\,\top}(a \times b) = (\det M)\,M^{-\top}(a \times b)$.
- Spatial differential operators: directional coordinate derivatives `partialDeriv3D`, Banach-valued
  iterated multi-index derivatives `multiIndexDeriv3D`, gradient `grad3D`, Jacobian matrix
  `jacobianMat3D`, directional convection `convect3D` and `scalarConvect3D`, vector divergence
  `div3D`, matrix row-divergence `matDiv3D`, curl `curl3D`, and the cross-gradient matrix
  `crossGradMat3D` ($(F \times \nabla v)^{ij} = \varepsilon^{ikl} F^k \partial_l v^j$).
- Proxy pullbacks, pushforwards, and Lie derivatives: `pullbackScalar3D` ($\Psi^* f$),
  `pullbackVec3D` ($\Psi^* F = (\mathrm{D}\Psi)^{-1}(F \circ \Psi)$), `pullbackOneForm3D`
  ($\Psi^{1*} F = (\mathrm{D}\Psi)^\top(F \circ \Psi)$), `pullbackTwoForm3D`
  ($\Psi^{2*} F = \det(\mathrm{D}\Psi)\,\Psi^* F$), `pushforwardVec3D` ($\Psi_* F$),
  `lieBracketVec3D` ($\mathcal{L}_v F = [v, F]$), `lieDerivOneForm3D` ($\mathcal{L}^1_v F$), and
  `lieDerivTwoForm3D` ($\mathcal{L}^{2\mathrm{f}}_v F$).
- Product, Schwarz, Cartan, and divergence-free intertwining identities:
  $\mathrm{div}(a \otimes b) = b \cdot \nabla a + (\mathrm{div}\,b)a$,
  $\mathrm{curl}(a \times b) = b \cdot \nabla a - a \cdot \nabla b + (\mathrm{div}\,b)a
  - (\mathrm{div}\,a)b$,
  $\mathrm{div}[(F \times \nabla v)^\top] = (\mathrm{curl}\,F) \cdot \nabla v$,
  Cartan formulas for $\mathcal{L}^1_v F$ and $\mathcal{L}^{2\mathrm{f}}_v F$, pullback wedge and
  pairing identities, and
  $\mathrm{curl}(\mathcal{L}^1_v \Theta) = \mathcal{L}_v(\mathrm{curl}\,\Theta)$
  for divergence-free vector fields $v$.

## Main declarations

- `VectorCalculus3D.Vec3`, `VectorCalculus3D.Mat3`, `VectorCalculus3D.basisVec3D`,
  `VectorCalculus3D.cross3D`, `VectorCalculus3D.matAct3D`, `VectorCalculus3D.outerProd3D`.
- `VectorCalculus3D.matAct3D_cross3D_eq_adjugate`,
  `VectorCalculus3D.matAct3D_cross3D_of_isUnit_det`.
- `VectorCalculus3D.partialDeriv3D`, `VectorCalculus3D.multiIndexDeriv3D`,
  `VectorCalculus3D.grad3D`, `VectorCalculus3D.jacobianMat3D`, `VectorCalculus3D.convect3D`,
  `VectorCalculus3D.div3D`, `VectorCalculus3D.matDiv3D`, `VectorCalculus3D.curl3D`,
  `VectorCalculus3D.crossGradMat3D`.
- `VectorCalculus3D.pullbackScalar3D`, `VectorCalculus3D.pullbackVec3D`,
  `VectorCalculus3D.pullbackOneForm3D`, `VectorCalculus3D.pullbackTwoForm3D`,
  `VectorCalculus3D.pushforwardVec3D`, `VectorCalculus3D.lieBracketVec3D`,
  `VectorCalculus3D.lieDerivOneForm3D`, `VectorCalculus3D.lieDerivTwoForm3D`.
- `VectorCalculus3D.curl3D_grad3D`, `VectorCalculus3D.div3D_curl3D`,
  `VectorCalculus3D.matDiv3D_outerProd3D`, `VectorCalculus3D.curl3D_cross3D`,
  `VectorCalculus3D.div3D_cross3D`, `VectorCalculus3D.matDiv3D_transpose_crossGradMat3D`,
  `VectorCalculus3D.lieDerivOneForm3D_eq_curl_cross_add_grad_inner`,
  `VectorCalculus3D.lieDerivTwoForm3D_eq_curl_cross_add_div_smul`,
  `VectorCalculus3D.pullbackTwoForm3D_cross3D_pullbackVec3D`,
  `VectorCalculus3D.pullbackOneForm3D_cross3D_pullbackOneForm3D`,
  `VectorCalculus3D.inner_pullbackOneForm3D_pullbackVec3D`,
  `VectorCalculus3D.curl3D_lieDerivOneForm3D_of_div3D_eq_zero`.

## Source correspondence

- `\label{def:vfc3d-algebra}`:
  `VectorCalculus3D.Vec3`, `VectorCalculus3D.Mat3`, `VectorCalculus3D.basisVec3D`,
  `VectorCalculus3D.cross3D`, `VectorCalculus3D.matAct3D`, `VectorCalculus3D.outerProd3D`,
  `VectorCalculus3D.symPart3D`, `VectorCalculus3D.skewPart3D`.
- `\label{lem:vfc3d-cofactor-cross}`:
  `VectorCalculus3D.matAct3D_cross3D_eq_adjugate`,
  `VectorCalculus3D.matAct3D_cross3D_of_isUnit_det`,
  `VectorCalculus3D.symPart3D_add_skewPart3D`,
  `VectorCalculus3D.isSymm_outerProd3D_self`.
- `\label{def:vfc3d-diff-ops}`:
  `VectorCalculus3D.partialDeriv3D`, `VectorCalculus3D.multiIndexAbs3D`,
  `VectorCalculus3D.multiIndexDeriv3D`, `VectorCalculus3D.grad3D`,
  `VectorCalculus3D.jacobianMat3D`, `VectorCalculus3D.convect3D`,
  `VectorCalculus3D.scalarConvect3D`, `VectorCalculus3D.div3D`,
  `VectorCalculus3D.matDiv3D`, `VectorCalculus3D.curl3D`, `VectorCalculus3D.crossGradMat3D`.
- `\label{prop:vfc3d-vector-identities}`:
  `VectorCalculus3D.curl3D_grad3D`, `VectorCalculus3D.div3D_curl3D`,
  `VectorCalculus3D.div3D_cross3D`, `VectorCalculus3D.matDiv3D_outerProd3D`,
  `VectorCalculus3D.curl3D_cross3D`, `VectorCalculus3D.matDiv3D_transpose_crossGradMat3D`.
- `\label{def:vfc3d-pullback-lie}`:
  `VectorCalculus3D.pullbackScalar3D`, `VectorCalculus3D.pullbackVec3D`,
  `VectorCalculus3D.pullbackOneForm3D`, `VectorCalculus3D.pullbackTwoForm3D`,
  `VectorCalculus3D.pushforwardVec3D`, `VectorCalculus3D.lieBracketVec3D`,
  `VectorCalculus3D.lieDerivOneForm3D`, `VectorCalculus3D.lieDerivTwoForm3D`.
- `\label{thm:vfc3d-cartan-pullback}`:
  `VectorCalculus3D.lieDerivOneForm3D_eq_curl_cross_add_grad_inner`,
  `VectorCalculus3D.lieDerivTwoForm3D_eq_curl_cross_add_div_smul`,
  `VectorCalculus3D.pullbackTwoForm3D_cross3D_pullbackVec3D`,
  `VectorCalculus3D.pullbackOneForm3D_cross3D_pullbackOneForm3D`,
  `VectorCalculus3D.inner_pullbackOneForm3D_pullbackVec3D`,
  `VectorCalculus3D.pullbackTwoForm3D_eq_pullbackVec3D_of_det_eq_one`,
  `VectorCalculus3D.lieDerivTwoForm3D_eq_lieBracketVec3D_of_div3D_eq_zero`,
  `VectorCalculus3D.curl3D_lieDerivOneForm3D_of_div3D_eq_zero`.
- `\label{prop:vfc3d-witnesses}`:
  `VectorCalculus3D.curl3D_helical_witness`,
  `VectorCalculus3D.not_curl3D_lieDerivOneForm3D_of_nonzero_div`.
-/

public section
noncomputable section

open scoped ContDiff InnerProductSpace Matrix

namespace VectorCalculus3D

/-! ### 1. Three-Dimensional Euclidean Vector and Matrix Algebra -/

/-- Three-dimensional real Euclidean space $\mathbb{R}^3$ equipped with the $\ell^2$ norm. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Real $3 \times 3$ matrices acting on three-dimensional Euclidean vectors. -/
abbrev Mat3 : Type := Matrix (Fin 3) (Fin 3) ℝ

/-- The $i$-th standard orthonormal basis vector $e_i \in \mathbb{R}^3$. -/
def basisVec3D (i : Fin 3) : Vec3 := EuclideanSpace.single i (1 : ℝ)

lemma basisVec3D_def (i : Fin 3) : basisVec3D i = EuclideanSpace.single i (1 : ℝ) := by rfl

@[simp, grind =] lemma basisVec3D_apply (i j : Fin 3) :
    basisVec3D i j = if j = i then 1 else 0 := by
  simp [basisVec3D]

@[simp] theorem norm_basisVec3D (i : Fin 3) : ‖basisVec3D i‖ = 1 := by
  simp [basisVec3D]

/-- Three-dimensional Euclidean cross product $a \times b \in \mathbb{R}^3$. -/
def cross3D (a b : Vec3) : Vec3 := WithLp.toLp 2 (crossProduct a.ofLp b.ofLp)

lemma cross3D_def (a b : Vec3) :
    cross3D a b = WithLp.toLp 2 (crossProduct a.ofLp b.ofLp) := by rfl

@[simp, grind =] lemma cross3D_apply_zero (a b : Vec3) :
    cross3D a b 0 = a 1 * b 2 - a 2 * b 1 := by rfl

@[simp, grind =] lemma cross3D_apply_one (a b : Vec3) :
    cross3D a b 1 = a 2 * b 0 - a 0 * b 2 := by rfl

@[simp, grind =] lemma cross3D_apply_two (a b : Vec3) :
    cross3D a b 2 = a 0 * b 1 - a 1 * b 0 := by rfl

@[simp] theorem cross3D_zero_left (b : Vec3) : cross3D 0 b = 0 := by
  ext i; fin_cases i <;> simp

@[simp] theorem cross3D_zero_right (a : Vec3) : cross3D a 0 = 0 := by
  ext i; fin_cases i <;> simp

@[simp] theorem cross3D_self (a : Vec3) : cross3D a a = 0 := by
  ext i; fin_cases i <;> simp <;> ring

/-- Skew-symmetry $a \times b = -(b \times a)$ of the three-dimensional cross product. -/
theorem cross3D_anticomm (a b : Vec3) : cross3D a b = -cross3D b a := by
  ext i; fin_cases i <;> simp <;> ring

theorem cross3D_add_left (a₁ a₂ b : Vec3) :
    cross3D (a₁ + a₂) b = cross3D a₁ b + cross3D a₂ b := by
  ext i; fin_cases i <;> simp <;> ring

theorem cross3D_add_right (a b₁ b₂ : Vec3) :
    cross3D a (b₁ + b₂) = cross3D a b₁ + cross3D a b₂ := by
  ext i; fin_cases i <;> simp <;> ring

theorem cross3D_smul_left (c : ℝ) (a b : Vec3) :
    cross3D (c • a) b = c • cross3D a b := by
  ext i; fin_cases i <;> simp <;> ring

theorem cross3D_smul_right (c : ℝ) (a b : Vec3) :
    cross3D a (c • b) = c • cross3D a b := by
  ext i; fin_cases i <;> simp <;> ring

@[simp] theorem inner_cross3D_left (a b : Vec3) : ⟪a, cross3D a b⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, cross3D_apply_zero, cross3D_apply_one,
    cross3D_apply_two]
  ring

@[simp] theorem inner_cross3D_right (a b : Vec3) : ⟪b, cross3D a b⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, cross3D_apply_zero, cross3D_apply_one,
    cross3D_apply_two]
  ring

/-- Action $v \mapsto M v$ of a $3 \times 3$ matrix $M$ on `Vec3`. -/
def matAct3D (M : Mat3) (v : Vec3) : Vec3 := WithLp.toLp 2 (M *ᵥ v.ofLp)

lemma matAct3D_def (M : Mat3) (v : Vec3) : matAct3D M v = WithLp.toLp 2 (M *ᵥ v.ofLp) := by rfl

@[simp, grind =] lemma matAct3D_apply (M : Mat3) (v : Vec3) (i : Fin 3) :
    matAct3D M v i = ∑ j : Fin 3, M i j * v j := by rfl

@[simp] theorem matAct3D_one (v : Vec3) : matAct3D 1 v = v := by
  ext i; simp [Matrix.one_apply]

@[simp] theorem matAct3D_zero_left (v : Vec3) : matAct3D 0 v = 0 := by
  ext i; simp

@[simp] theorem matAct3D_zero_right (M : Mat3) : matAct3D M 0 = 0 := by
  ext i; simp

theorem matAct3D_mul (M N : Mat3) (v : Vec3) :
    matAct3D (M * N) v = matAct3D M (matAct3D N v) := by
  ext i; simp [matAct3D_def, Matrix.mulVec_mulVec]

theorem matAct3D_add_right (M : Mat3) (u v : Vec3) :
    matAct3D M (u + v) = matAct3D M u + matAct3D M v := by
  ext i; simp [Finset.sum_add_distrib, mul_add]

theorem matAct3D_smul_right (M : Mat3) (c : ℝ) (v : Vec3) :
    matAct3D M (c • v) = c • matAct3D M v := by
  ext i; simp [Finset.mul_sum, mul_left_comm]

/-- Adjointness $\langle M^\top u, v \rangle = \langle u, M v \rangle$ for `matAct3D`. -/
theorem inner_matAct3D_transpose_left (M : Mat3) (u v : Vec3) :
    ⟪matAct3D Mᵀ u, v⟫_ℝ = ⟪u, matAct3D M v⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, matAct3D_apply,
    Matrix.transpose_apply]
  ring

/-- Dyadic outer product $(a \otimes b)_{ij} = a_i b_j$ of two vectors in $\mathbb{R}^3$. -/
def outerProd3D (a b : Vec3) : Mat3 := Matrix.of fun i j ↦ a i * b j

lemma outerProd3D_def (a b : Vec3) : outerProd3D a b = Matrix.of fun i j ↦ a i * b j := by rfl

@[simp, grind =] lemma outerProd3D_apply (a b : Vec3) (i j : Fin 3) :
    outerProd3D a b i j = a i * b j := by rfl

@[simp] theorem outerProd3D_transpose (a b : Vec3) :
    (outerProd3D a b)ᵀ = outerProd3D b a := by
  ext i j; simp [mul_comm]

/-- Any rank-one self-dyad $\zeta \otimes \zeta$ is symmetric. -/
theorem isSymm_outerProd3D_self (a : Vec3) : (outerProd3D a a).IsSymm :=
  outerProd3D_transpose a a

@[simp] theorem trace_outerProd3D (a b : Vec3) :
    (outerProd3D a b).trace = ⟪a, b⟫_ℝ := by
  rw [Matrix.trace, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

/-- Symmetric part $\frac{1}{2}(M + M^\top)$ of a $3 \times 3$ matrix. -/
def symPart3D (M : Mat3) : Mat3 := (1 / 2 : ℝ) • (M + Mᵀ)

lemma symPart3D_def (M : Mat3) : symPart3D M = (1 / 2 : ℝ) • (M + Mᵀ) := by rfl

@[simp, grind =] lemma symPart3D_apply (M : Mat3) (i j : Fin 3) :
    symPart3D M i j = (1 / 2 : ℝ) * (M i j + M j i) := by rfl

/-- Skew-symmetric part $\frac{1}{2}(M - M^\top)$ of a $3 \times 3$ matrix. -/
def skewPart3D (M : Mat3) : Mat3 := (1 / 2 : ℝ) • (M - Mᵀ)

lemma skewPart3D_def (M : Mat3) : skewPart3D M = (1 / 2 : ℝ) • (M - Mᵀ) := by rfl

@[simp, grind =] lemma skewPart3D_apply (M : Mat3) (i j : Fin 3) :
    skewPart3D M i j = (1 / 2 : ℝ) * (M i j - M j i) := by rfl

/-- Decomposition $M = \mathrm{sym}(M) + \mathrm{skew}(M)$ of any $3 \times 3$ matrix. -/
theorem symPart3D_add_skewPart3D (M : Mat3) : symPart3D M + skewPart3D M = M := by
  ext i j; simp; ring

theorem isSymm_symPart3D (M : Mat3) : (symPart3D M).IsSymm := by
  ext i j; simp [add_comm]

/-- Cofactor equivariance $(M a) \times (M b) = M^{\mathrm{adj}\,\top}(a \times b)$ for all
$M \in M_{3 \times 3}(\mathbb{R})$ and $a, b \in \mathbb{R}^3$. -/
theorem matAct3D_cross3D_eq_adjugate (M : Mat3) (a b : Vec3) :
    cross3D (matAct3D M a) (matAct3D M b) = matAct3D M.adjugateᵀ (cross3D a b) := by
  ext i
  fin_cases i <;>
    simp [Fin.sum_univ_three, Matrix.adjugate_fin_three] <;>
    ring

/-- Invertible cofactor cross-product identity
$(M a) \times (M b) = (\det M)\,M^{-\top}(a \times b)$ when $\det M \ne 0$. -/
theorem matAct3D_cross3D_of_isUnit_det {M : Mat3} (hM : IsUnit M.det) (a b : Vec3) :
    cross3D (matAct3D M a) (matAct3D M b) = M.det • matAct3D (M⁻¹)ᵀ (cross3D a b) := by
  rw [matAct3D_cross3D_eq_adjugate]
  have hadj : M.adjugate = M.det • M⁻¹ := by
    rw [M.nonsing_inv_apply hM, smul_smul]
    nth_rw 1 [← hM.unit_spec]
    rw [Units.mul_inv, one_smul]
  rw [hadj, Matrix.transpose_smul]
  ext i
  simp [Finset.mul_sum, mul_assoc]

/-! ### 2. Classical Spatial Differential Operators on $\mathbb{R}^3$ -/

/-- Directional partial derivative $\partial_j f(x) = \mathrm{D}f(x)(e_j)$ of a Banach-valued
map $f : \mathbb{R}^3 \to F$. -/
def partialDeriv3D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin 3) (f : Vec3 → F) (x : Vec3) : F :=
  fderiv ℝ f x (basisVec3D j)

lemma partialDeriv3D_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin 3) (f : Vec3 → F) :
    partialDeriv3D j f = fun x ↦ fderiv ℝ f x (basisVec3D j) := by rfl

@[simp, grind =] lemma partialDeriv3D_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin 3) (f : Vec3 → F) (x : Vec3) :
    partialDeriv3D j f x = fderiv ℝ f x (basisVec3D j) := by rfl

@[simp] theorem partialDeriv3D_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin 3) (c : F) : partialDeriv3D j (fun _ : Vec3 ↦ c) = 0 := by
  ext x; simp

/-- Total order $|\theta| = \theta_0 + \theta_1 + \theta_2$ of a spatial multi-index. -/
def multiIndexAbs3D (θ : Fin 3 → ℕ) : ℕ := θ 0 + θ 1 + θ 2

lemma multiIndexAbs3D_def (θ : Fin 3 → ℕ) : multiIndexAbs3D θ = θ 0 + θ 1 + θ 2 := by rfl

@[simp, grind =] lemma multiIndexAbs3D_apply (θ : Fin 3 → ℕ) :
    multiIndexAbs3D θ = θ 0 + θ 1 + θ 2 := by rfl

theorem multiIndexAbs3D_zero : multiIndexAbs3D 0 = 0 := by rfl

/-- Iterated multi-index spatial derivative
$\partial^\theta f = \partial_0^{\theta_0} \partial_1^{\theta_1} \partial_2^{\theta_2} f$ on
Banach-valued functions $f : \mathbb{R}^3 \to F$. -/
def multiIndexDeriv3D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (θ : Fin 3 → ℕ) (f : Vec3 → F) : Vec3 → F :=
  (partialDeriv3D 0)^[θ 0] ((partialDeriv3D 1)^[θ 1] ((partialDeriv3D 2)^[θ 2] f))

lemma multiIndexDeriv3D_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (θ : Fin 3 → ℕ) (f : Vec3 → F) :
    multiIndexDeriv3D θ f =
      (partialDeriv3D 0)^[θ 0] ((partialDeriv3D 1)^[θ 1] ((partialDeriv3D 2)^[θ 2] f)) := by rfl

@[simp] theorem multiIndexDeriv3D_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Vec3 → F) : multiIndexDeriv3D 0 f = f := by rfl

/-- Classical spatial gradient $\nabla f : \mathbb{R}^3 \to \mathbb{R}^3$ of a scalar function. -/
def grad3D (f : Vec3 → ℝ) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 fun i ↦ partialDeriv3D i f x

lemma grad3D_def (f : Vec3 → ℝ) :
    grad3D f = fun x ↦ WithLp.toLp 2 fun i ↦ partialDeriv3D i f x := by rfl

@[simp, grind =] lemma grad3D_apply (f : Vec3 → ℝ) (x : Vec3) (i : Fin 3) :
    grad3D f x i = partialDeriv3D i f x := by rfl

/-- Jacobian matrix $(\mathrm{D}a(x))_{ij} = \partial_j a_i(x)$ of a vector field $a$. -/
def jacobianMat3D (a : Vec3 → Vec3) (x : Vec3) : Mat3 :=
  Matrix.of fun i j ↦ partialDeriv3D j (fun y ↦ a y i) x

lemma jacobianMat3D_def (a : Vec3 → Vec3) :
    jacobianMat3D a = fun x ↦ Matrix.of fun i j ↦ partialDeriv3D j (fun y ↦ a y i) x := by rfl

@[simp, grind =] lemma jacobianMat3D_apply (a : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) :
    jacobianMat3D a x i j = partialDeriv3D j (fun y ↦ a y i) x := by rfl

/-- Directional convection $(b \cdot \nabla a)(x) = \mathrm{D}a(x)[b(x)]$ of a vector field $a$
along $b$. -/
def convect3D (b a : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  matAct3D (jacobianMat3D a x) (b x)

lemma convect3D_def (b a : Vec3 → Vec3) :
    convect3D b a = fun x ↦ matAct3D (jacobianMat3D a x) (b x) := by rfl

@[simp, grind =] lemma convect3D_apply (b a : Vec3 → Vec3) (x : Vec3) (i : Fin 3) :
    convect3D b a x i = ∑ j : Fin 3, partialDeriv3D j (fun y ↦ a y i) x * b x j := by rfl

/-- Directional derivative $(b \cdot \nabla f)(x) = \langle b(x), \nabla f(x) \rangle$ of a scalar
field $f$ along $b$. -/
def scalarConvect3D (b : Vec3 → Vec3) (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  ⟪b x, grad3D f x⟫_ℝ

lemma scalarConvect3D_def (b : Vec3 → Vec3) (f : Vec3 → ℝ) :
    scalarConvect3D b f = fun x ↦ ⟪b x, grad3D f x⟫_ℝ := by rfl

@[simp, grind =] lemma scalarConvect3D_apply (b : Vec3 → Vec3) (f : Vec3 → ℝ) (x : Vec3) :
    scalarConvect3D b f x = ⟪b x, grad3D f x⟫_ℝ := by rfl

/-- Classical divergence $\mathrm{div}\,a(x) = \sum_{i=0}^2 \partial_i a_i(x)$ of a vector field. -/
def div3D (a : Vec3 → Vec3) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, partialDeriv3D i (fun y ↦ a y i) x

lemma div3D_def (a : Vec3 → Vec3) :
    div3D a = fun x ↦ ∑ i : Fin 3, partialDeriv3D i (fun y ↦ a y i) x := by rfl

@[simp, grind =] lemma div3D_apply (a : Vec3 → Vec3) (x : Vec3) :
    div3D a x = ∑ i : Fin 3, partialDeriv3D i (fun y ↦ a y i) x := by rfl

/-- Row-wise divergence $(\mathrm{div}\,A(x))_i = \sum_{j=0}^2 \partial_j A_{ij}(x)$ of a matrix
field $A : \mathbb{R}^3 \to M_{3 \times 3}(\mathbb{R})$. -/
def matDiv3D (A : Vec3 → Mat3) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, partialDeriv3D j (fun y ↦ A y i j) x

lemma matDiv3D_def (A : Vec3 → Mat3) :
    matDiv3D A = fun x ↦ WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, partialDeriv3D j (fun y ↦ A y i j) x :=
  by rfl

@[simp, grind =] lemma matDiv3D_apply (A : Vec3 → Mat3) (x : Vec3) (i : Fin 3) :
    matDiv3D A x i = ∑ j : Fin 3, partialDeriv3D j (fun y ↦ A y i j) x := by rfl

/-- Classical curl $\mathrm{curl}\,F : \mathbb{R}^3 \to \mathbb{R}^3$ of a vector field. -/
def curl3D (F : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 ![
    partialDeriv3D 1 (fun y ↦ F y 2) x - partialDeriv3D 2 (fun y ↦ F y 1) x,
    partialDeriv3D 2 (fun y ↦ F y 0) x - partialDeriv3D 0 (fun y ↦ F y 2) x,
    partialDeriv3D 0 (fun y ↦ F y 1) x - partialDeriv3D 1 (fun y ↦ F y 0) x]

lemma curl3D_def (F : Vec3 → Vec3) (x : Vec3) :
    curl3D F x = WithLp.toLp 2 ![
      partialDeriv3D 1 (fun y ↦ F y 2) x - partialDeriv3D 2 (fun y ↦ F y 1) x,
      partialDeriv3D 2 (fun y ↦ F y 0) x - partialDeriv3D 0 (fun y ↦ F y 2) x,
      partialDeriv3D 0 (fun y ↦ F y 1) x - partialDeriv3D 1 (fun y ↦ F y 0) x] := by rfl

@[simp, grind =] lemma curl3D_apply_zero (F : Vec3 → Vec3) (x : Vec3) :
    curl3D F x 0 =
      partialDeriv3D 1 (fun y ↦ F y 2) x - partialDeriv3D 2 (fun y ↦ F y 1) x := by rfl

@[simp, grind =] lemma curl3D_apply_one (F : Vec3 → Vec3) (x : Vec3) :
    curl3D F x 1 =
      partialDeriv3D 2 (fun y ↦ F y 0) x - partialDeriv3D 0 (fun y ↦ F y 2) x := by rfl

@[simp, grind =] lemma curl3D_apply_two (F : Vec3 → Vec3) (x : Vec3) :
    curl3D F x 2 =
      partialDeriv3D 0 (fun y ↦ F y 1) x - partialDeriv3D 1 (fun y ↦ F y 0) x := by rfl

/-- Cross-gradient matrix $(F \times \nabla v)_{ij} = (F \times \nabla v_j)_i
= \varepsilon^{ikl} F_k \partial_l v_j$. -/
def crossGradMat3D (F v : Vec3 → Vec3) (x : Vec3) : Mat3 :=
  Matrix.of fun i j ↦ cross3D (F x) (grad3D (fun y ↦ v y j) x) i

lemma crossGradMat3D_def (F v : Vec3 → Vec3) :
    crossGradMat3D F v = fun x ↦ Matrix.of fun i j ↦ cross3D (F x) (grad3D (fun y ↦ v y j) x) i :=
  by rfl

@[simp, grind =] lemma crossGradMat3D_apply (F v : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) :
    crossGradMat3D F v x i j = cross3D (F x) (grad3D (fun y ↦ v y j) x) i := by rfl

/-! ### 3. Private Calculus Helpers and Fundamental Vector-Calculus Identities -/

private lemma differentiableAt_coord {a : Vec3 → Vec3} {x : Vec3}
    (ha : DifferentiableAt ℝ a x) (i : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ a y i) x :=
  (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).differentiableAt.comp x ha

private lemma contDiffAt_coord {n : ℕ∞ω} {a : Vec3 → Vec3} {x : Vec3}
    (ha : ContDiffAt ℝ n a x) (i : Fin 3) :
    ContDiffAt ℝ n (fun y ↦ a y i) x :=
  (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp x ha

private lemma partialDeriv3D_add_at {f g : Vec3 → ℝ} {x : Vec3} (j : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv3D j (fun y ↦ f y + g y) x = partialDeriv3D j f x + partialDeriv3D j g x := by
  change fderiv ℝ (fun y ↦ f y + g y) x (basisVec3D j) = _
  rw [fderiv_fun_add hf hg, add_apply]; rfl

private lemma partialDeriv3D_sub_at {f g : Vec3 → ℝ} {x : Vec3} (j : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv3D j (fun y ↦ f y - g y) x = partialDeriv3D j f x - partialDeriv3D j g x := by
  change fderiv ℝ (fun y ↦ f y - g y) x (basisVec3D j) = _
  rw [fderiv_fun_sub hf hg, sub_apply]; rfl

private lemma partialDeriv3D_mul_at {f g : Vec3 → ℝ} {x : Vec3} (j : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv3D j (fun y ↦ f y * g y) x =
      partialDeriv3D j f x * g x + f x * partialDeriv3D j g x := by
  change fderiv ℝ (fun y ↦ f y * g y) x (basisVec3D j) = _
  rw [fderiv_fun_mul hf hg, partialDeriv3D_apply, partialDeriv3D_apply]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma partialDeriv3D_comm_at {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec3 → F} {x : Vec3} (hf : ContDiffAt ℝ 2 f x) (i j : Fin 3) :
    partialDeriv3D i (partialDeriv3D j f) x = partialDeriv3D j (partialDeriv3D i f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  change fderiv ℝ (fun y ↦ fderiv ℝ f y (basisVec3D j)) x (basisVec3D i) =
    fderiv ℝ (fun y ↦ fderiv ℝ f y (basisVec3D i)) x (basisVec3D j)
  simp only [fderiv_clm_apply hd (differentiableAt_const _), fderiv_fun_const, Pi.zero_apply,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq _ _

private lemma differentiableAt_partialDeriv3D_of_contDiffAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Vec3 → F} {x : Vec3} (hf : ContDiffAt ℝ 2 f x) (j : Fin 3) :
    DifferentiableAt ℝ (partialDeriv3D j f) x := by
  rw [partialDeriv3D_def]
  exact (ContinuousLinearMap.apply ℝ F (basisVec3D j)).differentiableAt.comp x
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))

/-- Annihilation $\mathrm{curl}(\nabla f) = 0$ for any $C^2$ scalar function $f$. -/
theorem curl3D_grad3D {f : Vec3 → ℝ} {x : Vec3} (hf : ContDiffAt ℝ 2 f x) :
    curl3D (grad3D f) x = 0 := by
  have hc (i j : Fin 3) := partialDeriv3D_comm_at hf i j
  ext k
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.zero_apply,
      curl3D_apply_zero, curl3D_apply_one, curl3D_apply_two, grad3D_apply,
      hc 1 2, hc 2 0, hc 0 1, sub_self]

/-- Annihilation $\mathrm{div}(\mathrm{curl}\,F) = 0$ for any $C^2$ vector field $F$. -/
theorem div3D_curl3D {F : Vec3 → Vec3} {x : Vec3} (hF : ContDiffAt ℝ 2 F x) :
    div3D (curl3D F) x = 0 := by
  have hc (m : Fin 3) := contDiffAt_coord hF m
  have hd (j m : Fin 3) := differentiableAt_partialDeriv3D_of_contDiffAt (hc m) j
  have hcomm (m i j : Fin 3) := partialDeriv3D_comm_at (hc m) i j
  rw [div3D_apply, Fin.sum_univ_three]
  simp only [curl3D_apply_zero, curl3D_apply_one, curl3D_apply_two]
  rw [partialDeriv3D_sub_at 0 (hd 1 2) (hd 2 1),
    partialDeriv3D_sub_at 1 (hd 2 0) (hd 0 2),
    partialDeriv3D_sub_at 2 (hd 0 1) (hd 1 0),
    hcomm 2 0 1, hcomm 0 1 2, hcomm 1 2 0]
  ring

/-- Divergence of a cross product:
$\mathrm{div}(a \times b) = \langle b, \mathrm{curl}\,a \rangle
  - \langle a, \mathrm{curl}\,b \rangle$. -/
theorem div3D_cross3D {a b : Vec3 → Vec3} {x : Vec3}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    div3D (fun y ↦ cross3D (a y) (b y)) x = ⟪b x, curl3D a x⟫_ℝ - ⟪a x, curl3D b x⟫_ℝ := by
  have hda (i : Fin 3) := differentiableAt_coord ha i
  have hdb (i : Fin 3) := differentiableAt_coord hb i
  rw [div3D_apply, Fin.sum_univ_three, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [cross3D_apply_zero, cross3D_apply_one, cross3D_apply_two,
    curl3D_apply_zero, curl3D_apply_one, curl3D_apply_two, RCLike.inner_apply, conj_trivial]
  rw [partialDeriv3D_sub_at 0 ((hda 1).fun_mul (hdb 2)) ((hda 2).fun_mul (hdb 1)),
    partialDeriv3D_sub_at 1 ((hda 2).fun_mul (hdb 0)) ((hda 0).fun_mul (hdb 2)),
    partialDeriv3D_sub_at 2 ((hda 0).fun_mul (hdb 1)) ((hda 1).fun_mul (hdb 0)),
    partialDeriv3D_mul_at 0 (hda 1) (hdb 2), partialDeriv3D_mul_at 0 (hda 2) (hdb 1),
    partialDeriv3D_mul_at 1 (hda 2) (hdb 0), partialDeriv3D_mul_at 1 (hda 0) (hdb 2),
    partialDeriv3D_mul_at 2 (hda 0) (hdb 1), partialDeriv3D_mul_at 2 (hda 1) (hdb 0)]
  ring

/-- Divergence of a dyadic outer product:
$\mathrm{div}(a \otimes b) = b \cdot \nabla a + (\mathrm{div}\,b)\,a$. -/
theorem matDiv3D_outerProd3D {a b : Vec3 → Vec3} {x : Vec3}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    matDiv3D (fun y ↦ outerProd3D (a y) (b y)) x = convect3D b a x + div3D b x • a x := by
  have hda (i : Fin 3) := differentiableAt_coord ha i
  have hdb (i : Fin 3) := differentiableAt_coord hb i
  ext i
  rw [matDiv3D_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, convect3D_apply, div3D_apply]
  simp only [Fin.sum_univ_three, outerProd3D_apply]
  rw [partialDeriv3D_mul_at 0 (hda i) (hdb 0),
    partialDeriv3D_mul_at 1 (hda i) (hdb 1),
    partialDeriv3D_mul_at 2 (hda i) (hdb 2)]
  ring

/-- Curl of a cross product:
$\mathrm{curl}(a \times b) =
  b \cdot \nabla a - a \cdot \nabla b + (\mathrm{div}\,b)a - (\mathrm{div}\,a)b$. -/
theorem curl3D_cross3D {a b : Vec3 → Vec3} {x : Vec3}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    curl3D (fun y ↦ cross3D (a y) (b y)) x =
      convect3D b a x - convect3D a b x + div3D b x • a x - div3D a x • b x := by
  have hda (i : Fin 3) := differentiableAt_coord ha i
  have hdb (i : Fin 3) := differentiableAt_coord hb i
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, curl3D_apply_zero, cross3D_apply_one, cross3D_apply_two,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, convect3D_apply, div3D_apply,
      Fin.sum_univ_three]
    rw [partialDeriv3D_sub_at 1 ((hda 0).fun_mul (hdb 1)) ((hda 1).fun_mul (hdb 0)),
      partialDeriv3D_sub_at 2 ((hda 2).fun_mul (hdb 0)) ((hda 0).fun_mul (hdb 2)),
      partialDeriv3D_mul_at 1 (hda 0) (hdb 1), partialDeriv3D_mul_at 1 (hda 1) (hdb 0),
      partialDeriv3D_mul_at 2 (hda 2) (hdb 0), partialDeriv3D_mul_at 2 (hda 0) (hdb 2)]
    ring
  · simp only [Fin.mk_one, curl3D_apply_one, cross3D_apply_zero, cross3D_apply_two,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, convect3D_apply, div3D_apply,
      Fin.sum_univ_three]
    rw [partialDeriv3D_sub_at 2 ((hda 1).fun_mul (hdb 2)) ((hda 2).fun_mul (hdb 1)),
      partialDeriv3D_sub_at 0 ((hda 0).fun_mul (hdb 1)) ((hda 1).fun_mul (hdb 0)),
      partialDeriv3D_mul_at 2 (hda 1) (hdb 2), partialDeriv3D_mul_at 2 (hda 2) (hdb 1),
      partialDeriv3D_mul_at 0 (hda 0) (hdb 1), partialDeriv3D_mul_at 0 (hda 1) (hdb 0)]
    ring
  · simp only [Fin.reduceFinMk, curl3D_apply_two, cross3D_apply_zero, cross3D_apply_one,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, convect3D_apply, div3D_apply,
      Fin.sum_univ_three]
    rw [partialDeriv3D_sub_at 0 ((hda 2).fun_mul (hdb 0)) ((hda 0).fun_mul (hdb 2)),
      partialDeriv3D_sub_at 1 ((hda 1).fun_mul (hdb 2)) ((hda 2).fun_mul (hdb 1)),
      partialDeriv3D_mul_at 0 (hda 2) (hdb 0), partialDeriv3D_mul_at 0 (hda 0) (hdb 2),
      partialDeriv3D_mul_at 1 (hda 1) (hdb 2), partialDeriv3D_mul_at 1 (hda 2) (hdb 1)]
    ring

/-- Cross-gradient divergence identity
$\mathrm{div}[(F \times \nabla v)^\top] = (\mathrm{curl}\,F) \cdot \nabla v$ for $C^1$ field $F$
and $C^2$ field $v$. -/
theorem matDiv3D_transpose_crossGradMat3D {F v : Vec3 → Vec3} {x : Vec3}
    (hF : DifferentiableAt ℝ F x) (hv : ContDiffAt ℝ 2 v x) :
    matDiv3D (fun y ↦ (crossGradMat3D F v y)ᵀ) x = convect3D (curl3D F) v x := by
  ext i
  have hvi : ContDiffAt ℝ 2 (fun y ↦ v y i) x := contDiffAt_coord hv i
  have hdgrad : DifferentiableAt ℝ (grad3D (fun y ↦ v y i)) x := by
    rw [grad3D_def]
    refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.differentiableAt.comp x
      (differentiableAt_pi.mpr fun k ↦ ?_)
    exact differentiableAt_partialDeriv3D_of_contDiffAt hvi k
  have hdiv_eq : matDiv3D (fun y ↦ (crossGradMat3D F v y)ᵀ) x i =
      div3D (fun y ↦ cross3D (F y) (grad3D (fun z ↦ v z i) y)) x := by
    simp [matDiv3D_apply, div3D_apply, crossGradMat3D_apply]
  rw [hdiv_eq, div3D_cross3D hF hdgrad, curl3D_grad3D hvi, inner_zero_right, sub_zero,
    PiLp.inner_apply, convect3D_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

/-! ### 4. Proxy Pullbacks, Pushforwards, and Lie Derivatives -/

/-- Pullback $(\Psi^* f)(x) = f(\Psi(x))$ of a scalar function along $\Psi$. -/
def pullbackScalar3D (Ψ : Vec3 → Vec3) (f : Vec3 → ℝ) (x : Vec3) : ℝ := f (Ψ x)

lemma pullbackScalar3D_def (Ψ : Vec3 → Vec3) (f : Vec3 → ℝ) :
    pullbackScalar3D Ψ f = f ∘ Ψ := by rfl

@[simp, grind =] lemma pullbackScalar3D_apply (Ψ : Vec3 → Vec3) (f : Vec3 → ℝ) (x : Vec3) :
    pullbackScalar3D Ψ f x = f (Ψ x) := by rfl

/-- Pullback $(\Psi^* F)(x) = (\mathrm{D}\Psi(x))^{-1} F(\Psi(x))$ of a vector field
along $\Psi$. -/
def pullbackVec3D (Ψ F : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  matAct3D (jacobianMat3D Ψ x)⁻¹ (F (Ψ x))

lemma pullbackVec3D_def (Ψ F : Vec3 → Vec3) :
    pullbackVec3D Ψ F = fun x ↦ matAct3D (jacobianMat3D Ψ x)⁻¹ (F (Ψ x)) := by rfl

@[simp, grind =] lemma pullbackVec3D_apply (Ψ F : Vec3 → Vec3) (x : Vec3) :
    pullbackVec3D Ψ F x = matAct3D (jacobianMat3D Ψ x)⁻¹ (F (Ψ x)) := by rfl

/-- Pullback $(\Psi^{1*} F)(x) = (\mathrm{D}\Psi(x))^\top F(\Psi(x))$ of a $1$-form proxy
along $\Psi$. -/
def pullbackOneForm3D (Ψ F : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  matAct3D (jacobianMat3D Ψ x)ᵀ (F (Ψ x))

lemma pullbackOneForm3D_def (Ψ F : Vec3 → Vec3) :
    pullbackOneForm3D Ψ F = fun x ↦ matAct3D (jacobianMat3D Ψ x)ᵀ (F (Ψ x)) := by rfl

@[simp, grind =] lemma pullbackOneForm3D_apply (Ψ F : Vec3 → Vec3) (x : Vec3) :
    pullbackOneForm3D Ψ F x = matAct3D (jacobianMat3D Ψ x)ᵀ (F (Ψ x)) := by rfl

/-- Pullback $(\Psi^{2*} F)(x) = \det(\mathrm{D}\Psi(x))\,(\mathrm{D}\Psi(x))^{-1} F(\Psi(x))$ of a
$2$-form proxy along $\Psi$. -/
def pullbackTwoForm3D (Ψ F : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  (jacobianMat3D Ψ x).det • pullbackVec3D Ψ F x

lemma pullbackTwoForm3D_def (Ψ F : Vec3 → Vec3) :
    pullbackTwoForm3D Ψ F = fun x ↦ (jacobianMat3D Ψ x).det • pullbackVec3D Ψ F x := by rfl

@[simp, grind =] lemma pullbackTwoForm3D_apply (Ψ F : Vec3 → Vec3) (x : Vec3) :
    pullbackTwoForm3D Ψ F x = (jacobianMat3D Ψ x).det • pullbackVec3D Ψ F x := by rfl

/-- Pushforward $(\Psi_* F)(x) = \mathrm{D}\Psi(\Psi^{-1}(x))\,F(\Psi^{-1}(x))$ of a vector field
along a diffeomorphism $\Psi$ with explicit inverse $\Psi_{\mathrm{inv}}$. -/
def pushforwardVec3D (Ψ Ψ_inv F : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  matAct3D (jacobianMat3D Ψ (Ψ_inv x)) (F (Ψ_inv x))

lemma pushforwardVec3D_def (Ψ Ψ_inv F : Vec3 → Vec3) :
    pushforwardVec3D Ψ Ψ_inv F =
      fun x ↦ matAct3D (jacobianMat3D Ψ (Ψ_inv x)) (F (Ψ_inv x)) := by rfl

@[simp, grind =] lemma pushforwardVec3D_apply (Ψ Ψ_inv F : Vec3 → Vec3) (x : Vec3) :
    pushforwardVec3D Ψ Ψ_inv F x = matAct3D (jacobianMat3D Ψ (Ψ_inv x)) (F (Ψ_inv x)) := by rfl

/-- Vector-field Lie derivative (commutator)
$\mathcal{L}_v F = [v, F] = v \cdot \nabla F - F \cdot \nabla v$. -/
def lieBracketVec3D (v F : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  convect3D v F x - convect3D F v x

lemma lieBracketVec3D_def (v F : Vec3 → Vec3) :
    lieBracketVec3D v F = fun x ↦ convect3D v F x - convect3D F v x := by rfl

@[simp, grind =] lemma lieBracketVec3D_apply (v F : Vec3 → Vec3) (x : Vec3) :
    lieBracketVec3D v F x = convect3D v F x - convect3D F v x := by rfl

theorem lieBracketVec3D_anticomm (v F : Vec3 → Vec3) (x : Vec3) :
    lieBracketVec3D v F x = -lieBracketVec3D F v x := by
  simp [lieBracketVec3D_apply, neg_sub]

theorem lieBracketVec3D_self (v : Vec3 → Vec3) (x : Vec3) :
    lieBracketVec3D v v x = 0 := by
  simp [lieBracketVec3D_apply]

/-- $1$-form proxy Lie derivative $\mathcal{L}^1_v F = v \cdot \nabla F + (\mathrm{D}v)^\top F$. -/
def lieDerivOneForm3D (v F : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  convect3D v F x + matAct3D (jacobianMat3D v x)ᵀ (F x)

lemma lieDerivOneForm3D_def (v F : Vec3 → Vec3) :
    lieDerivOneForm3D v F = fun x ↦ convect3D v F x + matAct3D (jacobianMat3D v x)ᵀ (F x) := by rfl

@[simp, grind =] lemma lieDerivOneForm3D_apply (v F : Vec3 → Vec3) (x : Vec3) :
    lieDerivOneForm3D v F x = convect3D v F x + matAct3D (jacobianMat3D v x)ᵀ (F x) := by rfl

/-- $2$-form proxy Lie derivative $\mathcal{L}^{2\mathrm{f}}_v F = [v, F] + (\mathrm{div}\,v) F$. -/
def lieDerivTwoForm3D (v F : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  lieBracketVec3D v F x + div3D v x • F x

lemma lieDerivTwoForm3D_def (v F : Vec3 → Vec3) :
    lieDerivTwoForm3D v F = fun x ↦ lieBracketVec3D v F x + div3D v x • F x := by rfl

@[simp, grind =] lemma lieDerivTwoForm3D_apply (v F : Vec3 → Vec3) (x : Vec3) :
    lieDerivTwoForm3D v F x = lieBracketVec3D v F x + div3D v x • F x := by rfl

/-! ### 5. Cartan, Pullback-Product, Pairing, and Curl-Intertwining Theorems -/

/-- Cartan's magic formula on $1$-form proxies:
$\mathcal{L}^1_v F = (\mathrm{curl}\,F) \times v + \nabla \langle F, v \rangle$. -/
theorem lieDerivOneForm3D_eq_curl_cross_add_grad_inner {v F : Vec3 → Vec3} {x : Vec3}
    (hv : DifferentiableAt ℝ v x) (hF : DifferentiableAt ℝ F x) :
    lieDerivOneForm3D v F x =
      cross3D (curl3D F x) (v x) + grad3D (fun y ↦ ⟪F y, v y⟫_ℝ) x := by
  have hdv (i : Fin 3) := differentiableAt_coord hv i
  have hdF (i : Fin 3) := differentiableAt_coord hF i
  have h_inner_eq : (fun y ↦ ⟪F y, v y⟫_ℝ) =
      fun y ↦ F y 0 * v y 0 + F y 1 * v y 1 + F y 2 * v y 2 := by
    ext y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [RCLike.inner_apply, mul_comm]
  ext i
  rw [lieDerivOneForm3D_apply, PiLp.add_apply, PiLp.add_apply, convect3D_apply, matAct3D_apply,
    grad3D_apply, h_inner_eq]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_three,
      Matrix.transpose_apply, jacobianMat3D_apply,
      cross3D_apply_zero, cross3D_apply_one, cross3D_apply_two,
      curl3D_apply_zero, curl3D_apply_one, curl3D_apply_two]
  · rw [partialDeriv3D_add_at 0 (((hdF 0).fun_mul (hdv 0)).fun_add ((hdF 1).fun_mul (hdv 1)))
        ((hdF 2).fun_mul (hdv 2)),
      partialDeriv3D_add_at 0 ((hdF 0).fun_mul (hdv 0)) ((hdF 1).fun_mul (hdv 1)),
      partialDeriv3D_mul_at 0 (hdF 0) (hdv 0),
      partialDeriv3D_mul_at 0 (hdF 1) (hdv 1),
      partialDeriv3D_mul_at 0 (hdF 2) (hdv 2)]
    ring
  · rw [partialDeriv3D_add_at 1 (((hdF 0).fun_mul (hdv 0)).fun_add ((hdF 1).fun_mul (hdv 1)))
        ((hdF 2).fun_mul (hdv 2)),
      partialDeriv3D_add_at 1 ((hdF 0).fun_mul (hdv 0)) ((hdF 1).fun_mul (hdv 1)),
      partialDeriv3D_mul_at 1 (hdF 0) (hdv 0),
      partialDeriv3D_mul_at 1 (hdF 1) (hdv 1),
      partialDeriv3D_mul_at 1 (hdF 2) (hdv 2)]
    ring
  · rw [partialDeriv3D_add_at 2 (((hdF 0).fun_mul (hdv 0)).fun_add ((hdF 1).fun_mul (hdv 1)))
        ((hdF 2).fun_mul (hdv 2)),
      partialDeriv3D_add_at 2 ((hdF 0).fun_mul (hdv 0)) ((hdF 1).fun_mul (hdv 1)),
      partialDeriv3D_mul_at 2 (hdF 0) (hdv 0),
      partialDeriv3D_mul_at 2 (hdF 1) (hdv 1),
      partialDeriv3D_mul_at 2 (hdF 2) (hdv 2)]
    ring

/-- Cartan's magic formula on $2$-form proxies:
$\mathcal{L}^{2\mathrm{f}}_v F = \mathrm{curl}(F \times v) + (\mathrm{div}\,F)\,v$. -/
theorem lieDerivTwoForm3D_eq_curl_cross_add_div_smul {v F : Vec3 → Vec3} {x : Vec3}
    (hv : DifferentiableAt ℝ v x) (hF : DifferentiableAt ℝ F x) :
    lieDerivTwoForm3D v F x = curl3D (fun y ↦ cross3D (F y) (v y)) x + div3D F x • v x := by
  rw [curl3D_cross3D hF hv, lieDerivTwoForm3D_apply, lieBracketVec3D_apply]
  ext i; simp

/-- Wedge-product identity for $2$-form and vector-field pullbacks:
$\Psi^{2*} F \times \Psi^* G = \Psi^{1*}(F \times G)$ whenever $\det(\mathrm{D}\Psi(x))$
is a unit. -/
theorem pullbackTwoForm3D_cross3D_pullbackVec3D {Ψ : Vec3 → Vec3} {x : Vec3}
    (hΨ : IsUnit (jacobianMat3D Ψ x).det) (F G : Vec3 → Vec3) :
    cross3D (pullbackTwoForm3D Ψ F x) (pullbackVec3D Ψ G x) =
      pullbackOneForm3D Ψ (fun y ↦ cross3D (F y) (G y)) x := by
  have hinv_det : IsUnit (jacobianMat3D Ψ x)⁻¹.det := by
    rw [Matrix.det_nonsing_inv]
    exact hΨ.ringInverse
  rw [pullbackTwoForm3D_apply, cross3D_smul_left, pullbackVec3D_apply, pullbackVec3D_apply,
    matAct3D_cross3D_of_isUnit_det hinv_det, Matrix.nonsing_inv_nonsing_inv _ hΨ, smul_smul,
    Matrix.det_nonsing_inv, Ring.mul_inverse_cancel _ hΨ, one_smul, pullbackOneForm3D_apply]

/-- Wedge-product identity for $1$-form pullbacks:
$\Psi^{1*} F \times \Psi^{1*} G = \Psi^{2*}(F \times G)$ whenever $\det(\mathrm{D}\Psi(x))$
is a unit. -/
theorem pullbackOneForm3D_cross3D_pullbackOneForm3D {Ψ : Vec3 → Vec3} {x : Vec3}
    (hΨ : IsUnit (jacobianMat3D Ψ x).det) (F G : Vec3 → Vec3) :
    cross3D (pullbackOneForm3D Ψ F x) (pullbackOneForm3D Ψ G x) =
      pullbackTwoForm3D Ψ (fun y ↦ cross3D (F y) (G y)) x := by
  have htr_det : IsUnit (jacobianMat3D Ψ x)ᵀ.det := by
    rw [Matrix.det_transpose]; exact hΨ
  rw [pullbackOneForm3D_apply, pullbackOneForm3D_apply,
    matAct3D_cross3D_of_isUnit_det htr_det, Matrix.det_transpose,
    ← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
    pullbackTwoForm3D_apply, pullbackVec3D_apply]

/-- Naturality of the pairing between $1$-form and vector-field pullbacks:
$\langle \Psi^{1*} X, \Psi^* Y \rangle = \Psi^* \langle X, Y \rangle$ whenever
$\det(\mathrm{D}\Psi(x))$ is a unit. -/
theorem inner_pullbackOneForm3D_pullbackVec3D {Ψ : Vec3 → Vec3} {x : Vec3}
    (hΨ : IsUnit (jacobianMat3D Ψ x).det) (X Y : Vec3 → Vec3) :
    ⟪pullbackOneForm3D Ψ X x, pullbackVec3D Ψ Y x⟫_ℝ =
      pullbackScalar3D Ψ (fun y ↦ ⟪X y, Y y⟫_ℝ) x := by
  rw [pullbackOneForm3D_apply, pullbackVec3D_apply, inner_matAct3D_transpose_left,
    ← matAct3D_mul, Matrix.mul_nonsing_inv _ hΨ, matAct3D_one, pullbackScalar3D_apply]

/-- For volume-preserving maps ($\det(\mathrm{D}\Psi(x)) = 1$), $2$-form and vector-field pullbacks
coincide: $\Psi^{2*} F(x) = \Psi^* F(x)$. -/
theorem pullbackTwoForm3D_eq_pullbackVec3D_of_det_eq_one {Ψ : Vec3 → Vec3} {x : Vec3}
    (hdet : (jacobianMat3D Ψ x).det = 1) (F : Vec3 → Vec3) :
    pullbackTwoForm3D Ψ F x = pullbackVec3D Ψ F x := by
  rw [pullbackTwoForm3D_apply, hdet, one_smul]

/-- Along a divergence-free vector field ($\mathrm{div}\,v(x) = 0$), the $2$-form Lie derivative
coincides with the vector-field Lie bracket:
$\mathcal{L}^{2\mathrm{f}}_v F(x) = \mathcal{L}_v F(x)$. -/
theorem lieDerivTwoForm3D_eq_lieBracketVec3D_of_div3D_eq_zero {v : Vec3 → Vec3} {x : Vec3}
    (hdiv : div3D v x = 0) (F : Vec3 → Vec3) :
    lieDerivTwoForm3D v F x = lieBracketVec3D v F x := by
  rw [lieDerivTwoForm3D_apply, hdiv, zero_smul, add_zero]

/-- Intertwining of $\mathrm{curl}$ and Lie derivatives along a divergence-free field:
if $v \in C^2$, $\Theta \in C^3$, and $\mathrm{div}\,v(x) = 0$, then
$\mathrm{curl}(\mathcal{L}^1_v \Theta)(x) = \mathcal{L}_v(\mathrm{curl}\,\Theta)(x)$. -/
theorem curl3D_lieDerivOneForm3D_of_div3D_eq_zero {v Θ : Vec3 → Vec3} {x : Vec3}
    (hv : ContDiff ℝ 2 v) (hΘ : ContDiff ℝ 3 Θ) (hdiv : div3D v x = 0) :
    curl3D (lieDerivOneForm3D v Θ) x = lieBracketVec3D v (curl3D Θ) x := by
  have hv_diff : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hΘ_diff : Differentiable ℝ Θ := hΘ.differentiable (by norm_num)
  have hcartan : lieDerivOneForm3D v Θ =
      fun y ↦ cross3D (curl3D Θ y) (v y) + grad3D (fun z ↦ ⟪Θ z, v z⟫_ℝ) y := by
    ext y i
    rw [lieDerivOneForm3D_eq_curl_cross_add_grad_inner (hv_diff y) (hΘ_diff y)]
  have hΘ2 : ContDiff ℝ 2 Θ := hΘ.of_le (by norm_num)
  have h_inner_c2 : ContDiff ℝ 2 (fun z ↦ ⟪Θ z, v z⟫_ℝ) := by
    have h_eq : (fun z ↦ ⟪Θ z, v z⟫_ℝ) =
        fun z ↦ Θ z 0 * v z 0 + Θ z 1 * v z 1 + Θ z 2 * v z 2 := by
      ext z; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [RCLike.inner_apply, mul_comm]
    rw [h_eq]
    have hΘc (i : Fin 3) : ContDiff ℝ 2 (fun z ↦ Θ z i) :=
      (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hΘ2
    have hvc (i : Fin 3) : ContDiff ℝ 2 (fun z ↦ v z i) :=
      (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hv
    exact (((hΘc 0).mul (hvc 0)).add ((hΘc 1).mul (hvc 1))).add ((hΘc 2).mul (hvc 2))
  have h_curl_c2 : ContDiff ℝ 2 (curl3D Θ) := by
    have hpd (i j : Fin 3) : ContDiff ℝ 2 (partialDeriv3D i (fun z ↦ Θ z j)) := by
      have hj : ContDiff ℝ 3 (fun z ↦ Θ z j) :=
        (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).contDiff.comp hΘ
      rw [partialDeriv3D_def]
      exact (ContinuousLinearMap.apply ℝ ℝ (basisVec3D i)).contDiff.comp
        (hj.fderiv_right (m := 2) (by norm_num))
    refine contDiff_piLp' 2 fun k ↦ ?_
    fin_cases k
    · exact (hpd 1 2).sub (hpd 2 1)
    · exact (hpd 2 0).sub (hpd 0 2)
    · exact (hpd 0 1).sub (hpd 1 0)
  have h_curl_diff : Differentiable ℝ (curl3D Θ) := h_curl_c2.differentiable (by norm_num)
  have hd_cross : DifferentiableAt ℝ (fun y ↦ cross3D (curl3D Θ y) (v y)) x := by
    have hc1 (i : Fin 3) := differentiableAt_coord (h_curl_diff x) i
    have hc2 (i : Fin 3) := differentiableAt_coord (hv_diff x) i
    refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.differentiableAt.comp x
      (differentiableAt_pi.mpr fun k ↦ ?_)
    fin_cases k
    · exact ((hc1 1).fun_mul (hc2 2)).fun_sub ((hc1 2).fun_mul (hc2 1))
    · exact ((hc1 2).fun_mul (hc2 0)).fun_sub ((hc1 0).fun_mul (hc2 2))
    · exact ((hc1 0).fun_mul (hc2 1)).fun_sub ((hc1 1).fun_mul (hc2 0))
  have hd_grad : DifferentiableAt ℝ (grad3D (fun z ↦ ⟪Θ z, v z⟫_ℝ)) x := by
    rw [grad3D_def]
    refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.differentiableAt.comp x
      (differentiableAt_pi.mpr fun k ↦ ?_)
    exact differentiableAt_partialDeriv3D_of_contDiffAt h_inner_c2.contDiffAt k
  have hcurl_add : curl3D (fun y ↦ cross3D (curl3D Θ y) (v y) +
      grad3D (fun z ↦ ⟪Θ z, v z⟫_ℝ) y) x =
      curl3D (fun y ↦ cross3D (curl3D Θ y) (v y)) x +
        curl3D (grad3D (fun z ↦ ⟪Θ z, v z⟫_ℝ)) x := by
    have h1 (i : Fin 3) := differentiableAt_coord hd_cross i
    have h2 (i : Fin 3) := differentiableAt_coord hd_grad i
    ext k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply,
      curl3D_apply_zero, curl3D_apply_one, curl3D_apply_two]
    · rw [partialDeriv3D_add_at 1 (h1 2) (h2 2), partialDeriv3D_add_at 2 (h1 1) (h2 1)]; ring
    · rw [partialDeriv3D_add_at 2 (h1 0) (h2 0), partialDeriv3D_add_at 0 (h1 2) (h2 2)]; ring
    · rw [partialDeriv3D_add_at 0 (h1 1) (h2 1), partialDeriv3D_add_at 1 (h1 0) (h2 0)]; ring
  rw [hcartan, hcurl_add, curl3D_grad3D h_inner_c2.contDiffAt, add_zero,
    curl3D_cross3D (h_curl_diff x) (hv_diff x),
    hdiv, zero_smul, add_zero, div3D_curl3D hΘ2.contDiffAt,
    zero_smul, sub_zero, lieBracketVec3D_apply]

/-! ### 6. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

private lemma partialDeriv3D_sin_coord2 (j : Fin 3) (x : Vec3) :
    partialDeriv3D j (fun y : Vec3 ↦ Real.sin (y 2)) x =
      if j = 2 then Real.cos (x 2) else 0 := by
  have hd := (Real.hasDerivAt_sin (x 2)).hasFDerivAt.comp x
    (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).hasFDerivAt
  change fderiv ℝ (Real.sin ∘ (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ)) x (basisVec3D j) = _
  rw [hd.fderiv]
  fin_cases j <;> simp [basisVec3D]

private lemma partialDeriv3D_cos_coord2 (j : Fin 3) (x : Vec3) :
    partialDeriv3D j (fun y : Vec3 ↦ Real.cos (y 2)) x =
      if j = 2 then -Real.sin (x 2) else 0 := by
  have hd := (Real.hasDerivAt_cos (x 2)).hasFDerivAt.comp x
    (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).hasFDerivAt
  change fderiv ℝ (Real.cos ∘ (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ)) x (basisVec3D j) = _
  rw [hd.fderiv]
  fin_cases j <;> simp [basisVec3D]

/-- Beltrami eigenfield witness: $A(x) = (\sin x_2, \cos x_2, 0)$ satisfies
$\mathrm{curl}\,A = A \ne 0$ and $\mathrm{div}\,A = 0$. -/
theorem curl3D_helical_witness :
    let A : Vec3 → Vec3 := fun x ↦ WithLp.toLp 2 ![Real.sin (x 2), Real.cos (x 2), 0]
    (∀ x, curl3D A x = A x) ∧ (∀ x, div3D A x = 0) ∧ A 0 ≠ 0 := by
  intro A
  have hA0 : (fun y : Vec3 ↦ A y 0) = fun y ↦ Real.sin (y 2) := by ext y; simp [A]
  have hA1 : (fun y : Vec3 ↦ A y 1) = fun y ↦ Real.cos (y 2) := by ext y; simp [A]
  have hA2 : (fun y : Vec3 ↦ A y 2) = fun _ ↦ 0 := by ext y; simp [A]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [curl3D_apply_zero, hA2, hA1, partialDeriv3D_const, Pi.zero_apply,
        partialDeriv3D_cos_coord2]; simp [A]
    · rw [curl3D_apply_one, hA0, hA2, partialDeriv3D_const, Pi.zero_apply,
        partialDeriv3D_sin_coord2]; simp [A]
    · rw [curl3D_apply_two, hA1, hA0, partialDeriv3D_cos_coord2,
        partialDeriv3D_sin_coord2]; simp [A]
  · rw [div3D_apply, Fin.sum_univ_three, hA0, hA1, hA2,
      partialDeriv3D_sin_coord2, partialDeriv3D_cos_coord2, partialDeriv3D_const]; simp
  · intro h0
    have h1 := congrArg (fun w : Vec3 ↦ w 1) h0
    simp [A] at h1

/-- Sharpness of $\mathrm{div}\,v = 0$ in `curl3D_lieDerivOneForm3D_of_div3D_eq_zero`:
for the radial dilation $v(x) = x$ ($\mathrm{div}\,v = 3 \ne 0$) and $\Theta(x) = (0, x_0, 0)$,
$\mathrm{curl}(\mathcal{L}^1_v \Theta)(0) = (0, 0, 2) \ne (0, 0, -1) =
\mathcal{L}_v(\mathrm{curl}\,\Theta)(0)$. -/
theorem not_curl3D_lieDerivOneForm3D_of_nonzero_div :
    ∃ v Θ : Vec3 → Vec3, ContDiff ℝ ∞ v ∧ ContDiff ℝ ∞ Θ ∧
      curl3D (lieDerivOneForm3D v Θ) 0 ≠ lieBracketVec3D v (curl3D Θ) 0 := by
  let Θ₀ : Vec3 → Vec3 := fun x ↦ WithLp.toLp 2 ![0, x 0, 0]
  refine ⟨id, Θ₀, contDiff_id, ?_, ?_⟩
  · refine contDiff_piLp' 2 fun i ↦ ?_
    fin_cases i
    · exact contDiff_const
    · exact (EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ).contDiff
    · exact contDiff_const
  · intro h_eq
    have hp_coord (i j : Fin 3) (y : Vec3) :
        partialDeriv3D j (fun z : Vec3 ↦ z i) y = if i = j then 1 else 0 := by
      have hd := (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt (x := y)
      change fderiv ℝ (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) y (basisVec3D j) = _
      rw [hd.fderiv]; simp [basisVec3D]
    have hv_jac (y : Vec3) : jacobianMat3D (id : Vec3 → Vec3) y = 1 := by
      ext i j; rw [jacobianMat3D_apply]; exact (hp_coord i j y).trans (by simp [Matrix.one_apply])
    have hΘ0 : (fun z : Vec3 ↦ Θ₀ z 0) = fun _ ↦ 0 := by ext z; simp [Θ₀]
    have hΘ1 : (fun z : Vec3 ↦ Θ₀ z 1) = fun z ↦ z 0 := by ext z; simp [Θ₀]
    have hΘ2 : (fun z : Vec3 ↦ Θ₀ z 2) = fun _ ↦ 0 := by ext z; simp [Θ₀]
    have hΘ_curl : curl3D Θ₀ = fun _ ↦ WithLp.toLp 2 ![0, 0, 1] := by
      ext y k
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [curl3D_apply_zero, hΘ2, hΘ1, partialDeriv3D_const, hp_coord]; simp
      · rw [curl3D_apply_one, hΘ0, hΘ2, partialDeriv3D_const]; simp
      · rw [curl3D_apply_two, hΘ1, hΘ0, hp_coord, partialDeriv3D_const]; simp
    have h_lie1 : lieDerivOneForm3D id Θ₀ = fun y ↦ WithLp.toLp 2 ![0, 2 * y 0, 0] := by
      ext y k
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [lieDerivOneForm3D_apply, PiLp.add_apply, convect3D_apply, matAct3D_apply, hv_jac, hΘ0]
        simp [Matrix.one_apply, Θ₀]
      · rw [lieDerivOneForm3D_apply, PiLp.add_apply, convect3D_apply, matAct3D_apply, hv_jac, hΘ1]
        simp only [Fin.sum_univ_three, Matrix.transpose_one, Matrix.one_apply, id_eq, hp_coord]
        simp [Θ₀]; ring
      · rw [lieDerivOneForm3D_apply, PiLp.add_apply, convect3D_apply, matAct3D_apply, hv_jac, hΘ2]
        simp [Matrix.one_apply, Θ₀]
    have hlhs : curl3D (lieDerivOneForm3D id Θ₀) 0 2 = 2 := by
      rw [h_lie1, curl3D_apply_two]
      have hL1 : (fun y : Vec3 ↦ (WithLp.toLp 2 ![0, 2 * y 0, (0 : ℝ)] : Vec3) 1) =
          fun y ↦ 2 * y 0 := by ext y; simp
      have hL0 : (fun y : Vec3 ↦ (WithLp.toLp 2 ![0, 2 * y 0, (0 : ℝ)] : Vec3) 0) =
          fun _ ↦ 0 := by ext y; simp
      rw [hL1, hL0, partialDeriv3D_const, Pi.zero_apply, sub_zero]
      have hd : HasFDerivAt (fun z : Vec3 ↦ 2 * z 0)
          ((2 : ℝ) • (EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ)) 0 := by
        simpa using
          ((EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ).hasFDerivAt (x := (0 : Vec3))).const_mul 2
      rw [partialDeriv3D_apply, hd.fderiv]; simp [basisVec3D]
    have hrhs : lieBracketVec3D id (curl3D Θ₀) 0 2 = -1 := by
      rw [hΘ_curl, lieBracketVec3D_apply, PiLp.sub_apply, convect3D_apply, convect3D_apply]
      simp only [Fin.sum_univ_three, id_eq, PiLp.zero_apply, mul_zero, add_zero, zero_sub,
        partialDeriv3D_const, hp_coord]
      norm_num
    have h2 := congrArg (fun w : Vec3 ↦ w 2) h_eq
    linarith

end VectorCalculus3D
