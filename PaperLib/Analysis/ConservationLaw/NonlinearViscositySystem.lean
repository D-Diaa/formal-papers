module

public import PaperLib.Analysis.NonlinearKineticDecoupling.StrictlyHyperbolic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Commuting Hyperbolic–Viscous Systems and Parabolic Rescaling

Foundational linear-algebraic, smoothness, and parabolic-rescaling theory for one-dimensional
quasilinear strictly hyperbolic systems with nonlinear artificial viscosity:
$$u_t + A(u)\, u_x = \varepsilon \bigl(B(u)\, u_x\bigr)_x.$$

## Main declarations

- `ConservationLaw.matrixAct`, `ConservationLaw.leftEigMatrix`, `ConservationLaw.rightEigMatrix`:
  matrix action on `EuclideanSpace ℝ (Fin n)` and biorthogonal left/right eigenvector matrices.
- `ConservationLaw.IsStrictlyHyperbolicMatrixAt`: pointwise strict hyperbolicity, spectral
  expansion, diagonalization, simultaneous diagonalization for commuting matrices, and explicit
  inverse for commuting positive viscosity matrices.
- `ConservationLaw.IsStrictlyHyperbolicMatrixOn`, `ConservationLaw.IsPositiveViscosityMatrixOn`,
  `ConservationLaw.IsCommutingHyperbolicViscousOn`, and
  `ConservationLaw.exists_uniform_spectralGap_on_compact`: $C^\infty$-smooth matrix fields on
  open domains and automatic uniform spectral separation on compact subsets.
- `ConservationLaw.IsConservativeFluxJacobianOn`, `ConservationLaw.IsNonlinearViscousSolOn`,
  `ConservationLaw.parabolicRescale`, `ConservationLaw.spatialDilate`, and scaling laws for
  `eVariationOn`, `MeasureTheory.distributionalTV`, `eLpNorm`, $-\infty$-asymptotics, PDE
  equivalence, and parabolic time-continuity.
- Positive and negative non-degenerate witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

Standalone graduate-level exposition of strictly hyperbolic quasilinear systems with commuting
nonlinear viscosity, simultaneous spectral decomposition, uniform spectral separation on compact
sets, and parabolic rescaling invariance; proved under standard Lean axioms.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

public section

namespace ConservationLaw

/-! ### Section 1: Matrix Action & Commuting Strictly Hyperbolic–Viscous Systems -/

section MatrixAction

/-- Linear action of an $n \times n$ real matrix on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def matrixAct {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanLin M v

/-- Function-level definitional unfolding of `matrixAct`. -/
theorem matrixAct_def {n : ℕ} :
    matrixAct (n := n) = fun M v ↦ Matrix.toEuclideanLin M v := by rfl

/-- Coordinate formula for `matrixAct`. -/
@[simp] theorem matrixAct_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    matrixAct M v i = ∑ j : Fin n, M i j * v j := by
  change (WithLp.toLp 2 (M.mulVec v.ofLp)).ofLp i = ∑ j : Fin n, M i j * v.ofLp j
  simp [Matrix.mulVec, dotProduct]

/-- The identity matrix acts as the identity on `EuclideanSpace ℝ (Fin n)`. -/
@[simp] theorem matrixAct_one {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    matrixAct (1 : Matrix (Fin n) (Fin n) ℝ) v = v := by
  ext i; simp [Matrix.one_apply]

/-- Matrix multiplication corresponds to composition of `matrixAct`. -/
@[simp] theorem matrixAct_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    matrixAct (M * N) v = matrixAct M (matrixAct N v) := by
  ext i
  simp only [matrixAct_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Additivity of `matrixAct` in the vector argument. -/
@[simp] theorem matrixAct_add {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v w : EuclideanSpace ℝ (Fin n)) :
    matrixAct M (v + w) = matrixAct M v + matrixAct M w := by simp [matrixAct]

/-- Homogeneity of `matrixAct` in the vector argument. -/
@[simp] theorem matrixAct_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    matrixAct M (c • v) = c • matrixAct M v := by simp [matrixAct]

/-- `matrixAct` sends the zero vector to zero. -/
@[simp] theorem matrixAct_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixAct M 0 = 0 := by simp [matrixAct]

/-- Matrix whose $i$-th row is the $i$-th left eigenvector `l i`. -/
def leftEigMatrix {n : ℕ} (l : Fin n → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ l i j

/-- Function-level definitional unfolding of `leftEigMatrix`. -/
theorem leftEigMatrix_def {n : ℕ} :
    leftEigMatrix (n := n) = fun l ↦ Matrix.of fun i j ↦ l i j := by rfl

/-- Entry formula for `leftEigMatrix`. -/
@[simp] theorem leftEigMatrix_apply {n : ℕ} (l : Fin n → EuclideanSpace ℝ (Fin n))
    (i j : Fin n) : leftEigMatrix l i j = l i j := by rfl

/-- Matrix whose $j$-th column is the $j$-th right eigenvector `r j`. -/
def rightEigMatrix {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ r j i

/-- Function-level definitional unfolding of `rightEigMatrix`. -/
theorem rightEigMatrix_def {n : ℕ} :
    rightEigMatrix (n := n) = fun r ↦ Matrix.of fun i j ↦ r j i := by rfl

/-- Entry formula for `rightEigMatrix`. -/
@[simp] theorem rightEigMatrix_apply {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin n))
    (i j : Fin n) : rightEigMatrix r i j = r j i := by rfl

private lemma inner_eq_sum_mul {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u v = ∑ k : Fin n, u k * v k := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

/-- Pointwise strict hyperbolicity of an $n \times n$ matrix `M` with strictly increasing
eigenvalues `lam`, unit right eigenvectors `r`, and biorthogonal left eigenvectors `l`. -/
def IsStrictlyHyperbolicMatrixAt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (l r : Fin n → EuclideanSpace ℝ (Fin n)) : Prop :=
  StrictMono lam ∧
    (∀ i, matrixAct M (r i) = lam i • r i) ∧
    (∀ i w, inner ℝ (l i) (matrixAct M w) = lam i * inner ℝ (l i) w) ∧
    (∀ i, ‖r i‖ = 1) ∧
    (∀ i j, inner ℝ (l i) (r j) = if i = j then 1 else 0)

/-- Function-level definitional unfolding of `IsStrictlyHyperbolicMatrixAt`. -/
theorem isStrictlyHyperbolicMatrixAt_def {n : ℕ} :
    IsStrictlyHyperbolicMatrixAt (n := n) = fun M lam l r ↦
      StrictMono lam ∧
        (∀ i, matrixAct M (r i) = lam i • r i) ∧
        (∀ i w, inner ℝ (l i) (matrixAct M w) = lam i * inner ℝ (l i) w) ∧
        (∀ i, ‖r i‖ = 1) ∧
        (∀ i j, inner ℝ (l i) (r j) = if i = j then 1 else 0) := by rfl

/-- Definitional characterization of `IsStrictlyHyperbolicMatrixAt`. -/
@[simp, grind =] theorem isStrictlyHyperbolicMatrixAt_iff {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    {l r : Fin n → EuclideanSpace ℝ (Fin n)} :
    IsStrictlyHyperbolicMatrixAt M lam l r ↔
      StrictMono lam ∧
        (∀ i, matrixAct M (r i) = lam i • r i) ∧
        (∀ i w, inner ℝ (l i) (matrixAct M w) = lam i * inner ℝ (l i) w) ∧
        (∀ i, ‖r i‖ = 1) ∧
        (∀ i j, inner ℝ (l i) (r j) = if i = j then 1 else 0) := by rfl

section StrictlyHyperbolicMatrixAtAPI

variable {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
  {l r : Fin n → EuclideanSpace ℝ (Fin n)}

/-- The eigenvalues of a strictly hyperbolic matrix are strictly increasing. -/
theorem IsStrictlyHyperbolicMatrixAt.strictMono
    (h : IsStrictlyHyperbolicMatrixAt M lam l r) : StrictMono lam := h.1

/-- Right eigenvector equation $M r_i = \lambda_i r_i$. -/
theorem IsStrictlyHyperbolicMatrixAt.rightEigvec_eq
    (h : IsStrictlyHyperbolicMatrixAt M lam l r) (i : Fin n) :
    matrixAct M (r i) = lam i • r i := h.2.1 i

/-- Left eigenvector equation $\langle l_i, M w \rangle = \lambda_i \langle l_i, w \rangle$. -/
theorem IsStrictlyHyperbolicMatrixAt.leftEigvec_inner
    (h : IsStrictlyHyperbolicMatrixAt M lam l r) (i : Fin n) (w : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (l i) (matrixAct M w) = lam i * inner ℝ (l i) w := h.2.2.1 i w

/-- Right eigenvectors have unit Euclidean norm. -/
theorem IsStrictlyHyperbolicMatrixAt.norm_rightEigvec
    (h : IsStrictlyHyperbolicMatrixAt M lam l r) (i : Fin n) : ‖r i‖ = 1 := h.2.2.2.1 i

/-- Biorthogonality $\langle l_i, r_j \rangle = \delta_{ij}$. -/
theorem IsStrictlyHyperbolicMatrixAt.inner_left_right
    (h : IsStrictlyHyperbolicMatrixAt M lam l r) (i j : Fin n) :
    inner ℝ (l i) (r j) = if i = j then 1 else 0 := h.2.2.2.2 i j

/-- Every right eigenvector is nonzero. -/
theorem IsStrictlyHyperbolicMatrixAt.rightEigvec_ne_zero
    (h : IsStrictlyHyperbolicMatrixAt M lam l r) (i : Fin n) : r i ≠ 0 := by
  intro h0; have h1 := h.norm_rightEigvec i; rw [h0, norm_zero] at h1; norm_num at h1

/-- Every left eigenvector is nonzero. -/
theorem IsStrictlyHyperbolicMatrixAt.leftEigvec_ne_zero
    (h : IsStrictlyHyperbolicMatrixAt M lam l r) (i : Fin n) : l i ≠ 0 := by
  intro h0; have h1 := h.inner_left_right i i; rw [h0, inner_zero_left] at h1; simp at h1

/-- Biorthogonality in matrix form: $L R = I$. -/
theorem IsStrictlyHyperbolicMatrixAt.leftEigMatrix_mul_rightEigMatrix
    (h : IsStrictlyHyperbolicMatrixAt M lam l r) :
    leftEigMatrix l * rightEigMatrix r = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [leftEigMatrix_apply, rightEigMatrix_apply]
  rw [← inner_eq_sum_mul, h.inner_left_right i j]

/-- Dual matrix identity: $R L = I$. -/
theorem IsStrictlyHyperbolicMatrixAt.rightEigMatrix_mul_leftEigMatrix
    (h : IsStrictlyHyperbolicMatrixAt M lam l r) :
    rightEigMatrix r * leftEigMatrix l = 1 :=
  mul_eq_one_comm.mp h.leftEigMatrix_mul_rightEigMatrix

/-- Spectral expansion of any vector in the biorthogonal basis $\{r_i\}$. -/
theorem IsStrictlyHyperbolicMatrixAt.spectral_expansion
    (h : IsStrictlyHyperbolicMatrixAt M lam l r) (w : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, inner ℝ (l i) w • r i = w := by
  ext j
  have hRL := congr_fun (congr_fun h.rightEigMatrix_mul_leftEigMatrix j)
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, inner_eq_sum_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    ∑ k : Fin n, ∑ i : Fin n, l i k * w k * r i j
        = ∑ k : Fin n, (∑ i : Fin n, rightEigMatrix r j i * leftEigMatrix l i k) * w k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by
            simp only [rightEigMatrix_apply, leftEigMatrix_apply]; ring
    _ = ∑ k : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) j k * w k :=
          Finset.sum_congr rfl fun k _ ↦ by rw [← Matrix.mul_apply, hRL k]
    _ = w j := by simp [Matrix.one_apply]

private lemma eig_sandwich_entry {m : ℕ} (l r : Fin m → EuclideanSpace ℝ (Fin m))
    (N : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    (leftEigMatrix l * N * rightEigMatrix r) i j = inner ℝ (l i) (matrixAct N (r j)) := by
  rw [Matrix.mul_apply, inner_eq_sum_mul]
  simp only [Matrix.mul_apply, leftEigMatrix_apply, rightEigMatrix_apply, matrixAct_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring

/-- Similarity diagonalization $L M R = \mathrm{diag}(\lambda)$. -/
theorem IsStrictlyHyperbolicMatrixAt.diag_eq
    (h : IsStrictlyHyperbolicMatrixAt M lam l r) :
    leftEigMatrix l * M * rightEigMatrix r = Matrix.diagonal lam := by
  ext i j
  rw [eig_sandwich_entry, Matrix.diagonal_apply, h.rightEigvec_eq j, inner_smul_right,
    h.inner_left_right i j]
  split_ifs with hij <;> [subst hij; skip] <;> ring

/-- Every matrix commuting with a strictly hyperbolic matrix `M` preserves the right eigenspaces
of `M`. -/
theorem IsStrictlyHyperbolicMatrixAt.commute_rightEigvec
    (h : IsStrictlyHyperbolicMatrixAt M lam l r) {B : Matrix (Fin n) (Fin n) ℝ}
    (hcomm : M * B = B * M) (i : Fin n) :
    matrixAct B (r i) = (inner ℝ (l i) (matrixAct B (r i))) • r i := by
  have hoff : ∀ j : Fin n, j ≠ i → inner ℝ (l j) (matrixAct B (r i)) = 0 := by
    intro j hji
    have hmul : lam j * inner ℝ (l j) (matrixAct B (r i)) =
        lam i * inner ℝ (l j) (matrixAct B (r i)) := by
      calc
        lam j * inner ℝ (l j) (matrixAct B (r i))
            = inner ℝ (l j) (matrixAct M (matrixAct B (r i))) := (h.leftEigvec_inner j _).symm
        _ = inner ℝ (l j) (matrixAct (B * M) (r i)) := by rw [← matrixAct_mul, hcomm]
        _ = lam i * inner ℝ (l j) (matrixAct B (r i)) := by
              rw [matrixAct_mul, h.rightEigvec_eq i, matrixAct_smul, inner_smul_right]
    have hne : lam j - lam i ≠ 0 := sub_ne_zero.mpr (h.strictMono.injective.ne hji)
    exact (mul_eq_zero.mp (by linarith : (lam j - lam i) * _ = 0)).resolve_left hne
  conv_lhs => rw [← h.spectral_expansion (matrixAct B (r i))]
  rw [Finset.sum_eq_single i]
  · intro j _ hji; rw [hoff j hji, zero_smul]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Every matrix commuting with a strictly hyperbolic matrix `M` shares its left eigenvectors. -/
theorem IsStrictlyHyperbolicMatrixAt.commute_leftEigvec
    (h : IsStrictlyHyperbolicMatrixAt M lam l r) {B : Matrix (Fin n) (Fin n) ℝ}
    (hcomm : M * B = B * M) (i : Fin n) (w : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (l i) (matrixAct B w) =
      (inner ℝ (l i) (matrixAct B (r i))) * inner ℝ (l i) w := by
  conv_lhs => rw [← h.spectral_expansion w]
  have hact : matrixAct B (∑ j : Fin n, inner ℝ (l j) w • r j) =
      ∑ j : Fin n, inner ℝ (l j) w • matrixAct B (r j) := by
    simp [matrixAct, map_sum, map_smul]
  rw [hact, inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_right, mul_comm]
  · intro j _ hji
    rw [h.commute_rightEigvec hcomm j, inner_smul_right, inner_smul_right,
      h.inner_left_right i j, ite_eq_right_iff.mpr (fun hij ↦ (hji hij.symm).elim)]
    ring
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Simultaneous diagonalization $L B R = \mathrm{diag}(\langle l_i, B r_i \rangle)$ for any
matrix `B` commuting with `M`. -/
theorem IsStrictlyHyperbolicMatrixAt.commute_simultaneous_diag
    (h : IsStrictlyHyperbolicMatrixAt M lam l r) {B : Matrix (Fin n) (Fin n) ℝ}
    (hcomm : M * B = B * M) :
    leftEigMatrix l * B * rightEigMatrix r =
      Matrix.diagonal (fun i ↦ inner ℝ (l i) (matrixAct B (r i))) := by
  ext i j
  rw [eig_sandwich_entry, Matrix.diagonal_apply, h.commute_rightEigvec hcomm j,
    inner_smul_right, h.inner_left_right i j]
  split_ifs with hij <;> [subst hij; skip] <;> ring

/-- Explicit two-sided inverse and determinant invertibility for a positive-eigenvalue viscosity
matrix commuting with a strictly hyperbolic matrix `M`. -/
theorem IsStrictlyHyperbolicMatrixAt.commute_viscosity_inv
    (h : IsStrictlyHyperbolicMatrixAt M lam l r) {B : Matrix (Fin n) (Fin n) ℝ}
    {mu : Fin n → ℝ} (hcomm : M * B = B * M)
    (hBeig : ∀ i, matrixAct B (r i) = mu i • r i) (hmu : ∀ i, 0 < mu i) :
    B * (rightEigMatrix r * Matrix.diagonal (fun i ↦ (mu i)⁻¹) * leftEigMatrix l) = 1 ∧
      (rightEigMatrix r * Matrix.diagonal (fun i ↦ (mu i)⁻¹) * leftEigMatrix l) * B = 1 ∧
      IsUnit B.det := by
  have hdiagB : leftEigMatrix l * B * rightEigMatrix r = Matrix.diagonal mu := by
    rw [h.commute_simultaneous_diag hcomm]
    congr 1; ext i
    rw [hBeig i, inner_smul_right, h.inner_left_right i i]; simp
  have hB : B = rightEigMatrix r * Matrix.diagonal mu * leftEigMatrix l := by
    calc
      B = (rightEigMatrix r * leftEigMatrix l) * B * (rightEigMatrix r * leftEigMatrix l) := by
            rw [h.rightEigMatrix_mul_leftEigMatrix]; simp
      _ = rightEigMatrix r * (leftEigMatrix l * B * rightEigMatrix r) * leftEigMatrix l := by
            simp [Matrix.mul_assoc]
      _ = rightEigMatrix r * Matrix.diagonal mu * leftEigMatrix l := by rw [hdiagB]
  have hmul_inv : Matrix.diagonal mu * Matrix.diagonal (fun i ↦ (mu i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    exact mul_inv_cancel₀ (hmu i).ne'
  have hright :
      B * (rightEigMatrix r * Matrix.diagonal (fun i ↦ (mu i)⁻¹) * leftEigMatrix l) = 1 := by
    rw [hB]
    calc
      _ = rightEigMatrix r * Matrix.diagonal mu * (leftEigMatrix l * rightEigMatrix r) *
            Matrix.diagonal (fun i ↦ (mu i)⁻¹) * leftEigMatrix l := by simp [Matrix.mul_assoc]
      _ = rightEigMatrix r * (Matrix.diagonal mu * Matrix.diagonal (fun i ↦ (mu i)⁻¹)) *
            leftEigMatrix l := by
          rw [h.leftEigMatrix_mul_rightEigMatrix]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hmul_inv]; simpa using h.rightEigMatrix_mul_leftEigMatrix
  have hleft :
      (rightEigMatrix r * Matrix.diagonal (fun i ↦ (mu i)⁻¹) * leftEigMatrix l) * B = 1 :=
    mul_eq_one_comm.mp hright
  have hdet : IsUnit B.det := by
    have h1 := congr_arg Matrix.det hright
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact isUnit_iff_exists_inv.mpr ⟨_, h1⟩
  exact ⟨hright, hleft, hdet⟩

end StrictlyHyperbolicMatrixAtAPI

end MatrixAction

/-! ### Section 2: Smooth Matrix Fields & Automatic Uniform Spectral Gap on Compact Sets -/

section SmoothMatrixFields

/-- Smooth ($C^\infty$) strictly hyperbolic matrix field `A` on an open state domain `U`. -/
def IsStrictlyHyperbolicMatrixOn {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (l r : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsOpen U ∧
    (∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun u ↦ A u i j) U) ∧
    (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (lam i) U) ∧
    (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (l i) U) ∧
    (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (r i) U) ∧
    ∀ u ∈ U, IsStrictlyHyperbolicMatrixAt (A u) (fun i ↦ lam i u) (fun i ↦ l i u) (fun i ↦ r i u)

/-- Function-level definitional unfolding of `IsStrictlyHyperbolicMatrixOn`. -/
theorem isStrictlyHyperbolicMatrixOn_def {n : ℕ} :
    IsStrictlyHyperbolicMatrixOn (n := n) = fun U A lam l r ↦
      IsOpen U ∧
        (∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun u ↦ A u i j) U) ∧
        (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (lam i) U) ∧
        (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (l i) U) ∧
        (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (r i) U) ∧
        ∀ u ∈ U,
          IsStrictlyHyperbolicMatrixAt (A u) (fun i ↦ lam i u) (fun i ↦ l i u) (fun i ↦ r i u) :=
  by rfl

/-- Definitional characterization of `IsStrictlyHyperbolicMatrixOn`. -/
@[simp, grind =] theorem isStrictlyHyperbolicMatrixOn_iff {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {l r : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsStrictlyHyperbolicMatrixOn U A lam l r ↔
      IsOpen U ∧
        (∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun u ↦ A u i j) U) ∧
        (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (lam i) U) ∧
        (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (l i) U) ∧
        (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (r i) U) ∧
        ∀ u ∈ U,
          IsStrictlyHyperbolicMatrixAt (A u) (fun i ↦ lam i u) (fun i ↦ l i u) (fun i ↦ r i u) :=
  by rfl

section StrictlyHyperbolicMatrixOnAPI
variable {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
  {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
  {lam : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
  {l r : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
/-- Openness of `U`. -/
theorem IsStrictlyHyperbolicMatrixOn.isOpen
    (h : IsStrictlyHyperbolicMatrixOn U A lam l r) : IsOpen U := h.1

/-- Smoothness of each matrix entry `A · i j` on `U`. -/
theorem IsStrictlyHyperbolicMatrixOn.contDiffOn_matrix
    (h : IsStrictlyHyperbolicMatrixOn U A lam l r) (i j : Fin n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u ↦ A u i j) U := h.2.1 i j

/-- Smoothness of each eigenvalue field `lam i` on `U`. -/
theorem IsStrictlyHyperbolicMatrixOn.contDiffOn_eigval
    (h : IsStrictlyHyperbolicMatrixOn U A lam l r) (i : Fin n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (lam i) U := h.2.2.1 i

/-- Smoothness of each left eigenvector field `l i` on `U`. -/
theorem IsStrictlyHyperbolicMatrixOn.contDiffOn_leftEigvec
    (h : IsStrictlyHyperbolicMatrixOn U A lam l r) (i : Fin n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (l i) U := h.2.2.2.1 i

/-- Smoothness of each right eigenvector field `r i` on `U`. -/
theorem IsStrictlyHyperbolicMatrixOn.contDiffOn_rightEigvec
    (h : IsStrictlyHyperbolicMatrixOn U A lam l r) (i : Fin n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (r i) U := h.2.2.2.2.1 i

/-- Pointwise strict hyperbolicity at every state `u ∈ U`. -/
theorem IsStrictlyHyperbolicMatrixOn.at_mem
    (h : IsStrictlyHyperbolicMatrixOn U A lam l r) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U) :
    IsStrictlyHyperbolicMatrixAt (A u) (fun i ↦ lam i u) (fun i ↦ l i u) (fun i ↦ r i u) :=
  h.2.2.2.2.2 u hu
end StrictlyHyperbolicMatrixOnAPI

/-- Smooth ($C^\infty$) uniformly positive viscosity matrix field `B` on an open domain `U`. -/
def IsPositiveViscosityMatrixOn {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (B : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (mu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (r : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (c₁ : ℝ) : Prop :=
  IsOpen U ∧
    0 < c₁ ∧
    (∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun u ↦ B u i j) U) ∧
    (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (mu i) U) ∧
    (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (r i) U) ∧
    (∀ u ∈ U, ∀ i, c₁ ≤ mu i u) ∧
    (∀ u ∈ U, ∀ i, ‖r i u‖ = 1) ∧
    ∀ u ∈ U, ∀ i, matrixAct (B u) (r i u) = mu i u • r i u

/-- Function-level definitional unfolding of `IsPositiveViscosityMatrixOn`. -/
theorem isPositiveViscosityMatrixOn_def {n : ℕ} :
    IsPositiveViscosityMatrixOn (n := n) = fun U B mu r c₁ ↦
      IsOpen U ∧
        0 < c₁ ∧
        (∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun u ↦ B u i j) U) ∧
        (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (mu i) U) ∧
        (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (r i) U) ∧
        (∀ u ∈ U, ∀ i, c₁ ≤ mu i u) ∧
        (∀ u ∈ U, ∀ i, ‖r i u‖ = 1) ∧
        ∀ u ∈ U, ∀ i, matrixAct (B u) (r i u) = mu i u • r i u := by rfl

/-- Definitional characterization of `IsPositiveViscosityMatrixOn`. -/
@[simp, grind =] theorem isPositiveViscosityMatrixOn_iff {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {B : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {mu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {r : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {c₁ : ℝ} :
    IsPositiveViscosityMatrixOn U B mu r c₁ ↔
      IsOpen U ∧
        0 < c₁ ∧
        (∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun u ↦ B u i j) U) ∧
        (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (mu i) U) ∧
        (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (r i) U) ∧
        (∀ u ∈ U, ∀ i, c₁ ≤ mu i u) ∧
        (∀ u ∈ U, ∀ i, ‖r i u‖ = 1) ∧
        ∀ u ∈ U, ∀ i, matrixAct (B u) (r i u) = mu i u • r i u := by rfl

section PositiveViscosityMatrixOnAPI
variable {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
  {B : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
  {mu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
  {r : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {c₁ : ℝ}
/-- Openness of `U`. -/
theorem IsPositiveViscosityMatrixOn.isOpen
    (h : IsPositiveViscosityMatrixOn U B mu r c₁) : IsOpen U := h.1

/-- Positivity of the lower bound `c₁`. -/
theorem IsPositiveViscosityMatrixOn.lowerBound_pos
    (h : IsPositiveViscosityMatrixOn U B mu r c₁) : 0 < c₁ := h.2.1

/-- Smoothness of each matrix entry `B · i j` on `U`. -/
theorem IsPositiveViscosityMatrixOn.contDiffOn_matrix
    (h : IsPositiveViscosityMatrixOn U B mu r c₁) (i j : Fin n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u ↦ B u i j) U := h.2.2.1 i j

/-- Smoothness of each viscosity eigenvalue field `mu i` on `U`. -/
theorem IsPositiveViscosityMatrixOn.contDiffOn_eigval
    (h : IsPositiveViscosityMatrixOn U B mu r c₁) (i : Fin n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (mu i) U := h.2.2.2.1 i

/-- Smoothness of each eigenvector field `r i` on `U`. -/
theorem IsPositiveViscosityMatrixOn.contDiffOn_rightEigvec
    (h : IsPositiveViscosityMatrixOn U B mu r c₁) (i : Fin n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (r i) U := h.2.2.2.2.1 i

/-- Uniform lower bound $c_1 \le \mu_i(u)$ on `U`. -/
theorem IsPositiveViscosityMatrixOn.le_eigval
    (h : IsPositiveViscosityMatrixOn U B mu r c₁) {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ U) (i : Fin n) : c₁ ≤ mu i u := h.2.2.2.2.2.1 u hu i

/-- Unit norm of each eigenvector field on `U`. -/
theorem IsPositiveViscosityMatrixOn.norm_rightEigvec
    (h : IsPositiveViscosityMatrixOn U B mu r c₁) {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ U) (i : Fin n) : ‖r i u‖ = 1 := h.2.2.2.2.2.2.1 u hu i

/-- Eigenvalue identity $B(u) r_i(u) = \mu_i(u) r_i(u)$ on `U`. -/
theorem IsPositiveViscosityMatrixOn.rightEigvec_eq
    (h : IsPositiveViscosityMatrixOn U B mu r c₁) {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ U) (i : Fin n) : matrixAct (B u) (r i u) = mu i u • r i u :=
  h.2.2.2.2.2.2.2 u hu i
end PositiveViscosityMatrixOnAPI

/-- Smooth commuting strictly hyperbolic–viscous matrix pair `(A, B)` on an open domain `U`. -/
def IsCommutingHyperbolicViscousOn {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (A B : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (lam mu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (l r : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (c₁ : ℝ) : Prop :=
  IsStrictlyHyperbolicMatrixOn U A lam l r ∧
    IsPositiveViscosityMatrixOn U B mu r c₁ ∧
    ∀ u ∈ U, A u * B u = B u * A u

/-- Function-level definitional unfolding of `IsCommutingHyperbolicViscousOn`. -/
theorem isCommutingHyperbolicViscousOn_def {n : ℕ} :
    IsCommutingHyperbolicViscousOn (n := n) = fun U A B lam mu l r c₁ ↦
      IsStrictlyHyperbolicMatrixOn U A lam l r ∧
        IsPositiveViscosityMatrixOn U B mu r c₁ ∧
        ∀ u ∈ U, A u * B u = B u * A u := by rfl

/-- Definitional characterization of `IsCommutingHyperbolicViscousOn`. -/
@[simp, grind =] theorem isCommutingHyperbolicViscousOn_iff {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {A B : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam mu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {l r : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {c₁ : ℝ} :
    IsCommutingHyperbolicViscousOn U A B lam mu l r c₁ ↔
      IsStrictlyHyperbolicMatrixOn U A lam l r ∧
        IsPositiveViscosityMatrixOn U B mu r c₁ ∧
        ∀ u ∈ U, A u * B u = B u * A u := by rfl

section CommutingHyperbolicViscousOnAPI
variable {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
  {A B : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
  {lam mu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
  {l r : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {c₁ : ℝ}
/-- Hyperbolic component of a commuting hyperbolic–viscous system. -/
theorem IsCommutingHyperbolicViscousOn.strictlyHyperbolic
    (h : IsCommutingHyperbolicViscousOn U A B lam mu l r c₁) :
    IsStrictlyHyperbolicMatrixOn U A lam l r := h.1

/-- Positive viscosity component of a commuting hyperbolic–viscous system. -/
theorem IsCommutingHyperbolicViscousOn.positiveViscosity
    (h : IsCommutingHyperbolicViscousOn U A B lam mu l r c₁) :
    IsPositiveViscosityMatrixOn U B mu r c₁ := h.2.1

/-- Pointwise commutativity $A(u) B(u) = B(u) A(u)$ on `U`. -/
theorem IsCommutingHyperbolicViscousOn.commute
    (h : IsCommutingHyperbolicViscousOn U A B lam mu l r c₁)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U) : A u * B u = B u * A u := h.2.2 u hu
end CommutingHyperbolicViscousOnAPI

/-- Continuous strictly ordered eigenvalue fields have a uniform positive spectral gap on every
compact subset `K ⊆ U`. -/
theorem exists_uniform_spectralGap_on_compact {n : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin n))}
    {lam : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hK : IsCompact K) (hKU : K ⊆ U) (hcont : ∀ i, ContinuousOn (lam i) U)
    (hmono : ∀ u ∈ U, StrictMono fun i ↦ lam i u) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ u ∈ K, ∀ i j : Fin n, i ≠ j → c₀ ≤ |lam i u - lam j u| := by
  by_cases hKne : K.Nonempty
  · classical
    let P : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
    have hpair : ∀ p ∈ P, ∃ c : ℝ, 0 < c ∧ ∀ u ∈ K, c ≤ |lam p.1 u - lam p.2 u| := by
      intro p hp
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      have hcg : ContinuousOn (fun u ↦ |lam p.1 u - lam p.2 u|) K :=
        (((hcont p.1).sub (hcont p.2)).abs).mono hKU
      obtain ⟨u₀, hu₀K, hu₀min⟩ := hK.exists_isMinOn hKne hcg
      exact ⟨|lam p.1 u₀ - lam p.2 u₀|,
        abs_pos.mpr (sub_ne_zero.mpr ((hmono u₀ (hKU hu₀K)).injective.ne hne)),
        fun u huK ↦ hu₀min huK⟩
    choose f hfpos hfle using fun p (hp : p ∈ P) ↦ hpair p hp
    by_cases hP : P.Nonempty
    · let S : Finset ℝ := P.attach.image fun p ↦ f p.1 p.2
      have hSne : S.Nonempty := by
        obtain ⟨p, hp⟩ := hP
        exact ⟨f p hp, Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩⟩
      refine ⟨S.min' hSne, ?_, ?_⟩
      · obtain ⟨p, _, hpmin⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
        rw [← hpmin]; exact hfpos p.1 p.2
      · intro u huK i j hij
        have hp : (i, j) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
        have hmem : f (i, j) hp ∈ S :=
          Finset.mem_image.mpr ⟨⟨(i, j), hp⟩, Finset.mem_attach _ _, rfl⟩
        exact le_trans (Finset.min'_le S _ hmem) (hfle (i, j) hp u huK)
    · exact ⟨1, one_pos, fun u _ i j hij ↦
        (hP ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩).elim⟩
  · exact ⟨1, one_pos, fun u huK ↦ (hKne ⟨u, huK⟩).elim⟩

end SmoothMatrixFields

/-! ### Section 3: Quasilinear Nonlinear Viscosity PDE & Parabolic Rescaling Equivalence -/

section ParabolicRescaling

/-- A matrix field `A` is the Jacobian of a smooth conservative flux `f` on `U`. -/
def IsConservativeFluxJacobianOn {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) f U ∧ ∀ u ∈ U, ∀ w, matrixAct (A u) w = fderiv ℝ f u w

/-- Function-level definitional unfolding of `IsConservativeFluxJacobianOn`. -/
theorem isConservativeFluxJacobianOn_def {n : ℕ} :
    IsConservativeFluxJacobianOn (n := n) = fun U f A ↦
      ContDiffOn ℝ (⊤ : ℕ∞) f U ∧ ∀ u ∈ U, ∀ w, matrixAct (A u) w = fderiv ℝ f u w := by rfl

/-- Definitional characterization of `IsConservativeFluxJacobianOn`. -/
@[simp, grind =] theorem isConservativeFluxJacobianOn_iff {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} :
    IsConservativeFluxJacobianOn U f A ↔
      ContDiffOn ℝ (⊤ : ℕ∞) f U ∧ ∀ u ∈ U, ∀ w, matrixAct (A u) w = fderiv ℝ f u w := by rfl

/-- Classical $C^2$ solution of $u_t + A(u)\, u_x = \varepsilon (B(u)\, u_x)_x$ with initial
datum `uBar` attained in $L^1_{\mathrm{loc}}$. -/
def IsNonlinearViscousSolOn {n : ℕ}
    (A B : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (uBar : ℝ → EuclideanSpace ℝ (Fin n))
    (u : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 < ε ∧
    ContDiffOn ℝ 2 (Function.uncurry u) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ∧
    (∀ x : ℝ, u 0 x = uBar x) ∧
    (∀ K : Set ℝ, IsCompact K →
      Tendsto (fun t ↦ eLpNorm (fun x ↦ u t x - uBar x) 1 (volume.restrict K))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    ∀ t : ℝ, 0 < t → ∀ x : ℝ,
      deriv (fun s ↦ u s x) t + matrixAct (A (u t x)) (deriv (u t) x) =
        ε • deriv (fun y ↦ matrixAct (B (u t y)) (deriv (u t) y)) x

/-- Function-level definitional unfolding of `IsNonlinearViscousSolOn`. -/
theorem isNonlinearViscousSolOn_def {n : ℕ} :
    IsNonlinearViscousSolOn (n := n) = fun A B ε uBar u ↦
      0 < ε ∧
        ContDiffOn ℝ 2 (Function.uncurry u) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ∧
        (∀ x : ℝ, u 0 x = uBar x) ∧
        (∀ K : Set ℝ, IsCompact K →
          Tendsto (fun t ↦ eLpNorm (fun x ↦ u t x - uBar x) 1 (volume.restrict K))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
        ∀ t : ℝ, 0 < t → ∀ x : ℝ,
          deriv (fun s ↦ u s x) t + matrixAct (A (u t x)) (deriv (u t) x) =
            ε • deriv (fun y ↦ matrixAct (B (u t y)) (deriv (u t) y)) x := by rfl

/-- Definitional characterization of `IsNonlinearViscousSolOn`. -/
@[simp, grind =] theorem isNonlinearViscousSolOn_iff {n : ℕ}
    {A B : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {ε : ℝ} {uBar : ℝ → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → ℝ → EuclideanSpace ℝ (Fin n)} :
    IsNonlinearViscousSolOn A B ε uBar u ↔
      0 < ε ∧
        ContDiffOn ℝ 2 (Function.uncurry u) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ∧
        (∀ x : ℝ, u 0 x = uBar x) ∧
        (∀ K : Set ℝ, IsCompact K →
          Tendsto (fun t ↦ eLpNorm (fun x ↦ u t x - uBar x) 1 (volume.restrict K))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
        ∀ t : ℝ, 0 < t → ∀ x : ℝ,
          deriv (fun s ↦ u s x) t + matrixAct (A (u t x)) (deriv (u t) x) =
            ε • deriv (fun y ↦ matrixAct (B (u t y)) (deriv (u t) y)) x := by rfl

section NonlinearViscousSolOnAPI
variable {n : ℕ} {A B : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
  {ε : ℝ} {uBar : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
/-- Positivity of viscosity `ε`. -/
theorem IsNonlinearViscousSolOn.eps_pos (h : IsNonlinearViscousSolOn A B ε uBar u) :
    0 < ε := h.1

/-- $C^2$ regularity on $(0, \infty) \times \mathbb{R}$. -/
theorem IsNonlinearViscousSolOn.contDiffOn (h : IsNonlinearViscousSolOn A B ε uBar u) :
    ContDiffOn ℝ 2 (Function.uncurry u) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := h.2.1

/-- Initial condition at $t = 0$. -/
theorem IsNonlinearViscousSolOn.init_eq (h : IsNonlinearViscousSolOn A B ε uBar u) (x : ℝ) :
    u 0 x = uBar x := h.2.2.1 x

/-- Local $L^1$ convergence to the initial datum as $t \to 0^+$. -/
theorem IsNonlinearViscousSolOn.tendsto_eLpNorm_restrict
    (h : IsNonlinearViscousSolOn A B ε uBar u) {K : Set ℝ} (hK : IsCompact K) :
    Tendsto (fun t ↦ eLpNorm (fun x ↦ u t x - uBar x) 1 (volume.restrict K))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := h.2.2.2.1 K hK

/-- Pointwise PDE identity on $(0, \infty) \times \mathbb{R}$. -/
theorem IsNonlinearViscousSolOn.pde_eq (h : IsNonlinearViscousSolOn A B ε uBar u)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun s ↦ u s x) t + matrixAct (A (u t x)) (deriv (u t) x) =
      ε • deriv (fun y ↦ matrixAct (B (u t y)) (deriv (u t) y)) x := h.2.2.2.2 t ht x
end NonlinearViscousSolOnAPI

/-- Parabolic rescaling $(t, x) \mapsto u(t / \varepsilon, x / \varepsilon)$. -/
noncomputable def parabolicRescale {E : Type*} (ε : ℝ) (u : ℝ → ℝ → E) (t x : ℝ) : E :=
  u (t / ε) (x / ε)

/-- Function-level definitional unfolding of `parabolicRescale`. -/
theorem parabolicRescale_def {E : Type*} :
    parabolicRescale (E := E) = fun ε u t x ↦ u (t / ε) (x / ε) := by rfl

/-- Pointwise evaluation formula for `parabolicRescale`. -/
@[simp] theorem parabolicRescale_apply {E : Type*} (ε : ℝ) (u : ℝ → ℝ → E) (t x : ℝ) :
    parabolicRescale ε u t x = u (t / ε) (x / ε) := by rfl

/-- Spatial dilation $x \mapsto v(\varepsilon x)$. -/
def spatialDilate {E : Type*} (ε : ℝ) (v : ℝ → E) (x : ℝ) : E := v (ε * x)

/-- Function-level definitional unfolding of `spatialDilate`. -/
theorem spatialDilate_def {E : Type*} :
    spatialDilate (E := E) = fun ε v x ↦ v (ε * x) := by rfl

/-- Pointwise evaluation formula for `spatialDilate`. -/
@[simp] theorem spatialDilate_apply {E : Type*} (ε : ℝ) (v : ℝ → E) (x : ℝ) :
    spatialDilate ε v x = v (ε * x) := by rfl

/-- Scaling invariance of `eVariationOn` under positive spatial dilation. -/
theorem eVariationOn_spatialDilate {E : Type*} [PseudoEMetricSpace E] {ε : ℝ}
    (hε : 0 < ε) (v : ℝ → E) :
    eVariationOn (spatialDilate ε v) Set.univ = eVariationOn v Set.univ := by
  have hmono : MonotoneOn (fun x : ℝ ↦ ε * x) Set.univ :=
    fun _ _ _ _ h ↦ mul_le_mul_of_nonneg_left h hε.le
  have himg : (fun x : ℝ ↦ ε * x) '' Set.univ = Set.univ := by
    ext y; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨y / ε, mul_div_cancel₀ y hε.ne'⟩
  change eVariationOn (v ∘ fun x : ℝ ↦ ε * x) Set.univ = eVariationOn v Set.univ
  rw [eVariationOn.comp_eq_of_monotoneOn v _ hmono, himg]

/-- Scaling invariance of `eVariationOn` under division by a positive constant. -/
theorem eVariationOn_spatialDiv {E : Type*} [PseudoEMetricSpace E] {ε : ℝ}
    (hε : 0 < ε) (v : ℝ → E) :
    eVariationOn (fun x ↦ v (x / ε)) Set.univ = eVariationOn v Set.univ := by
  have heq : (fun x : ℝ ↦ v (x / ε)) = spatialDilate ε⁻¹ v :=
    funext fun x ↦ by simp [spatialDilate_apply, div_eq_inv_mul]
  rw [heq]; exact eVariationOn_spatialDilate (inv_pos.mpr hε) v

private lemma deriv_comp_mul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    deriv (fun z : ℝ ↦ g (c * z)) x = c • deriv g (c * x) := by
  by_cases hg : DifferentiableAt ℝ g (c * x)
  · have hlin : HasDerivAt (fun z : ℝ ↦ c * z) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    exact (hg.hasDerivAt.scomp x hlin).deriv
  · have hng : ¬ DifferentiableAt ℝ (fun z : ℝ ↦ g (c * z)) x := by
      intro hd
      have hlin : DifferentiableAt ℝ (fun w : ℝ ↦ c⁻¹ * w) (c * x) :=
        differentiableAt_id.const_mul c⁻¹
      have hdx : DifferentiableAt ℝ (fun z : ℝ ↦ g (c * z)) (c⁻¹ * (c * x)) := by
        rwa [inv_mul_cancel_left₀ hc]
      have hback : DifferentiableAt ℝ (fun w : ℝ ↦ g (c * (c⁻¹ * w))) (c * x) :=
        hdx.comp (c * x) hlin
      have heq : (fun w : ℝ ↦ g (c * (c⁻¹ * w))) = g :=
        funext fun w ↦ by simp [mul_inv_cancel_left₀ hc]
      rw [heq] at hback; exact hg hback
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hng, smul_zero]

private lemma deriv_comp_div_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    deriv (fun z : ℝ ↦ g (z / c)) x = c⁻¹ • deriv g (x / c) := by
  have heq : (fun z : ℝ ↦ g (z / c)) = fun z : ℝ ↦ g (c⁻¹ * z) :=
    funext fun z ↦ by rw [div_eq_inv_mul]
  rw [heq, deriv_comp_mul_const g (inv_ne_zero hc) x, div_eq_inv_mul]

private lemma deriv_const_smul_uncond {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    deriv (fun z : ℝ ↦ c • g z) x = c • deriv g x := by
  by_cases hg : DifferentiableAt ℝ g x
  · exact deriv_const_smul c hg
  · have hng : ¬ DifferentiableAt ℝ (fun z : ℝ ↦ c • g z) x := by
      intro hd
      have hback : DifferentiableAt ℝ (fun z : ℝ ↦ c⁻¹ • (c • g z)) x := hd.const_smul c⁻¹
      have heq : (fun z : ℝ ↦ c⁻¹ • (c • g z)) = g :=
        funext fun z ↦ by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [heq] at hback; exact hg hback
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hng, smul_zero]

/-- Scaling invariance of `MeasureTheory.distributionalTV` under positive spatial dilation. -/
theorem distributionalTV_spatialDilate {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (v : ℝ → EuclideanSpace ℝ (Fin n)) :
    distributionalTV (spatialDilate ε v) = distributionalTV v := by
  have hle : ∀ {a : ℝ} (_ha : 0 < a) (u : ℝ → EuclideanSpace ℝ (Fin n)),
      distributionalTV (spatialDilate a u) ≤ distributionalTV u := by
    intro a ha u
    rw [distributionalTV_apply, distributionalTV_apply]
    refine sSup_le ?_; rintro _ ⟨φ, hφ, rfl⟩
    let ψ : ℝ → EuclideanSpace ℝ (Fin n) := fun y ↦ φ (a⁻¹ * y)
    have hψ : IsAdmissibleTVTest ψ :=
      isAdmissibleTVTest_iff.mpr ⟨hφ.contDiff.comp (contDiff_const.mul contDiff_id),
        hφ.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft₀ a⁻¹ (inv_ne_zero ha.ne')),
        fun y ↦ hφ.norm_le_one (a⁻¹ * y)⟩
    refine le_sSup ⟨ψ, hψ, ?_⟩
    dsimp only [ψ]; congr 1
    simp_rw [fun y ↦ deriv_comp_mul_const φ (inv_ne_zero ha.ne') y, inner_smul_right,
      integral_const_mul]
    have hchg := Measure.integral_comp_mul_left (g := fun y ↦ inner ℝ (u y) (deriv φ (a⁻¹ * y))) a
    simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr ha), inv_mul_cancel_left₀ ha.ne'] at hchg
    simpa [spatialDilate_apply] using hchg.symm
  refine le_antisymm (hle hε v) ?_
  have hinv : spatialDilate ε⁻¹ (spatialDilate ε v) = v :=
    funext fun x ↦ by simp [spatialDilate_apply, mul_inv_cancel_left₀ hε.ne']
  simpa [hinv] using hle (inv_pos.mpr hε) (spatialDilate ε v)

/-- Scaling invariance of `MeasureTheory.distributionalTV` under positive spatial division. -/
theorem distributionalTV_spatialDiv {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (v : ℝ → EuclideanSpace ℝ (Fin n)) :
    distributionalTV (fun x ↦ v (x / ε)) = distributionalTV v := by
  have heq : (fun x : ℝ ↦ v (x / ε)) = spatialDilate ε⁻¹ v :=
    funext fun x ↦ by simp [spatialDilate_apply, div_eq_inv_mul]
  rw [heq]; exact distributionalTV_spatialDilate (inv_pos.mpr hε) v

/-- $L^1(\mathbb{R})$ scaling law under division by a positive constant `ε`. -/
theorem eLpNorm_spatialDiv_eq {E : Type*} [NormedAddCommGroup E] {ε : ℝ}
    (hε : 0 < ε) (w : ℝ → E) :
    eLpNorm (fun x ↦ w (x / ε)) 1 volume = ENNReal.ofReal ε * eLpNorm w 1 volume := by
  have h := Measure.eLpNorm_comp_inv_smul (μ := (volume : Measure ℝ)) w hε.ne' (1 : ℝ≥0∞)
  simp only [smul_eq_mul, ← div_eq_inv_mul, Module.finrank_self, Nat.cast_one, ENNReal.toReal_one,
    div_one, Real.rpow_one, abs_of_pos hε] at h
  exact h

/-- Asymptotic limits at $-\infty$ are invariant under positive spatial dilation. -/
theorem tendsto_atBot_spatialDilate_iff {X : Type*} [TopologicalSpace X] {ε : ℝ}
    (hε : 0 < ε) {v : ℝ → X} {uStar : X} :
    Tendsto (spatialDilate ε v) atBot (nhds uStar) ↔ Tendsto v atBot (nhds uStar) := by
  constructor
  · intro h
    have hcomp := h.comp (Tendsto.const_mul_atBot (inv_pos.mpr hε) tendsto_id)
    exact hcomp.congr fun x ↦ by
      simp [spatialDilate_apply, mul_inv_cancel_left₀ hε.ne']
  · intro h; exact h.comp (Tendsto.const_mul_atBot hε tendsto_id)

private lemma eLpNorm_spatialDiv_restrict {E : Type*} [NormedAddCommGroup E] {ε : ℝ}
    (hε : 0 < ε) (w : ℝ → E) (K : Set ℝ) :
    eLpNorm (fun x ↦ w (x / ε)) 1 (volume.restrict K) =
      ENNReal.ofReal ε * eLpNorm w 1 (volume.restrict ((fun x : ℝ ↦ x / ε) '' K)) := by
  let eε : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun x ↦ x / ε
      invFun := fun y ↦ ε * y
      left_inv := fun x ↦ mul_div_cancel₀ x hε.ne'
      right_inv := fun y ↦ mul_div_cancel_left₀ y hε.ne'
      map_add' := fun x y ↦ add_div x y ε
      map_smul' := fun r x ↦ by simp [mul_div_assoc]
      continuous_toFun := continuous_id.div_const ε
      continuous_invFun := continuous_const.mul continuous_id }
  have hpre : eε ⁻¹' ((fun x : ℝ ↦ x / ε) '' K) = K := by
    ext x; simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨y, hyK, hyx⟩
      have hxy : y / ε = x / ε := hyx
      have : y = x := by
        simpa [div_mul_cancel₀ _ hε.ne'] using congr_arg (· * ε) hxy
      rwa [← this]
    · intro hxK; exact ⟨x, hxK, rfl⟩
  have hdet : LinearMap.det (eε : ℝ →ₗ[ℝ] ℝ) = ε⁻¹ := by
    rw [LinearMap.det_ring]; exact one_div ε
  have h := Measure.eLpNorm_comp_continuousLinearEquiv_restrict_preimage
    (μ := (volume : Measure ℝ)) w eε 1 (s := (fun x : ℝ ↦ x / ε) '' K)
  rw [hpre, hdet, inv_inv, abs_of_pos hε] at h
  simpa [eε, Function.comp_def] using h

private lemma tendsto_div_nhdsWithin_Ioi {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t : ℝ ↦ t / ε) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hc : Continuous (fun t : ℝ ↦ t / ε) := continuous_id.div_const ε
    simpa [zero_div] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht; exact div_pos ht hε

private lemma tendsto_mul_nhdsWithin_Ioi {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t : ℝ ↦ ε * t) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hc : Continuous (fun t : ℝ ↦ ε * t) := continuous_const.mul continuous_id
    simpa [mul_zero] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht; exact mul_pos hε ht

/-- Parabolic rescaling equivalence reducing viscosity `ε > 0` to unit viscosity `ε = 1`. -/
theorem isNonlinearViscousSolOn_parabolicRescale_iff {n : ℕ}
    {A B : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {ε : ℝ} (hε : 0 < ε)
    {uBar : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → ℝ → EuclideanSpace ℝ (Fin n)} :
    IsNonlinearViscousSolOn A B ε uBar (parabolicRescale ε u) ↔
      IsNonlinearViscousSolOn A B 1 (spatialDilate ε uBar) u := by
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 / ε, p.2 / ε)
  let ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (ε * p.1, ε * p.2)
  have hcd_iff :
      ContDiffOn ℝ 2 (Function.uncurry (parabolicRescale ε u)) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ↔
        ContDiffOn ℝ 2 (Function.uncurry u) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
    constructor
    · intro h
      have hcomp : Function.uncurry u = Function.uncurry (parabolicRescale ε u) ∘ ψ :=
        funext fun ⟨t, x⟩ ↦ by simp [ψ, parabolicRescale_apply, mul_div_cancel_left₀ _ hε.ne']
      rw [hcomp]
      exact h.comp ((contDiff_const.mul contDiff_fst).prodMk
        (contDiff_const.mul contDiff_snd)).contDiffOn fun p hp ↦ ⟨mul_pos hε hp.1, trivial⟩
    · intro h
      exact h.comp ((contDiff_fst.div_const ε).prodMk (contDiff_snd.div_const ε)).contDiffOn
        fun p hp ↦ ⟨div_pos hp.1 hε, trivial⟩
  have hinit_iff :
      (∀ x : ℝ, parabolicRescale ε u 0 x = uBar x) ↔
        (∀ y : ℝ, u 0 y = spatialDilate ε uBar y) := by
    constructor
    · intro h y; simpa [parabolicRescale_apply, spatialDilate_apply, zero_div,
        mul_div_cancel_left₀ _ hε.ne'] using h (ε * y)
    · intro h x; simpa [parabolicRescale_apply, spatialDilate_apply, zero_div,
        mul_div_cancel₀ _ hε.ne'] using h (x / ε)
  have hloc_iff :
      (∀ K : Set ℝ, IsCompact K →
        Tendsto (fun t ↦ eLpNorm (fun x ↦ parabolicRescale ε u t x - uBar x) 1
          (volume.restrict K)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ↔
      (∀ K : Set ℝ, IsCompact K →
        Tendsto (fun t ↦ eLpNorm (fun x ↦ u t x - spatialDilate ε uBar x) 1
          (volume.restrict K)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by
    have hnorm_eq : ∀ (t : ℝ) (K : Set ℝ),
        eLpNorm (fun x ↦ parabolicRescale ε u t x - uBar x) 1 (volume.restrict K) =
          ENNReal.ofReal ε *
            eLpNorm (fun y ↦ u (t / ε) y - spatialDilate ε uBar y) 1
              (volume.restrict ((fun x : ℝ ↦ x / ε) '' K)) := by
      intro t K
      have hfun : (fun x : ℝ ↦ parabolicRescale ε u t x - uBar x) =
          fun x : ℝ ↦ (fun y : ℝ ↦ u (t / ε) y - spatialDilate ε uBar y) (x / ε) :=
        funext fun x ↦ by
          simp [parabolicRescale_apply, spatialDilate_apply, mul_div_cancel₀ _ hε.ne']
      rw [hfun]
      exact eLpNorm_spatialDiv_restrict hε
        (fun y ↦ u (t / ε) y - spatialDilate ε uBar y) K
    constructor
    · intro h K hK
      let K' : Set ℝ := (fun y : ℝ ↦ ε * y) '' K
      have himg : (fun x : ℝ ↦ x / ε) '' K' = K := by
        ext y; simp only [K', Set.mem_image]
        constructor
        · rintro ⟨_, ⟨z, hzK, rfl⟩, hzy⟩
          rw [mul_div_cancel_left₀ _ hε.ne'] at hzy; rwa [← hzy]
        · intro hyK; exact ⟨ε * y, ⟨y, hyK, rfl⟩, mul_div_cancel_left₀ _ hε.ne'⟩
      have ht0 := (h K' (hK.image (continuous_const.mul continuous_id))).comp
        (tendsto_mul_nhdsWithin_Ioi hε)
      have hinv_ne : (ENNReal.ofReal ε)⁻¹ ≠ ⊤ :=
        ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hε).ne'
      have hinv_tend := ENNReal.Tendsto.const_mul ht0 (a := (ENNReal.ofReal ε)⁻¹) (Or.inr hinv_ne)
      rw [mul_zero] at hinv_tend
      refine hinv_tend.congr fun s ↦ ?_
      simp only [Function.comp_def]
      rw [hnorm_eq (ε * s) K', himg, mul_div_cancel_left₀ _ hε.ne', ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.ofReal_ne_top, one_mul]
    · intro h K hK
      have ht0 := (h _ (hK.image (continuous_id.div_const ε))).comp (tendsto_div_nhdsWithin_Ioi hε)
      have hmul := ENNReal.Tendsto.const_mul ht0 (a := ENNReal.ofReal ε)
        (Or.inr ENNReal.ofReal_ne_top)
      rw [mul_zero] at hmul
      exact hmul.congr fun t ↦ (hnorm_eq t K).symm
  have hpde_pt : ∀ (t x : ℝ),
      (deriv (fun s ↦ parabolicRescale ε u s x) t +
        matrixAct (A (parabolicRescale ε u t x)) (deriv (parabolicRescale ε u t) x) =
        ε • deriv (fun y ↦ matrixAct (B (parabolicRescale ε u t y))
          (deriv (parabolicRescale ε u t) y)) x) ↔
      (deriv (fun s ↦ u s (x / ε)) (t / ε) +
        matrixAct (A (u (t / ε) (x / ε))) (deriv (u (t / ε)) (x / ε)) =
        (1 : ℝ) • deriv (fun y ↦ matrixAct (B (u (t / ε) y)) (deriv (u (t / ε)) y)) (x / ε)) := by
    intro t x
    have hdt : deriv (fun s ↦ parabolicRescale ε u s x) t =
        ε⁻¹ • deriv (fun s ↦ u s (x / ε)) (t / ε) :=
      deriv_comp_div_const (fun s ↦ u s (x / ε)) hε.ne' t
    have hdx : ∀ z : ℝ, deriv (parabolicRescale ε u t) z =
        ε⁻¹ • deriv (u (t / ε)) (z / ε) := fun z ↦ deriv_comp_div_const (u (t / ε)) hε.ne' z
    let g : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun w ↦ matrixAct (B (u (t / ε) w)) (deriv (u (t / ε)) w)
    have hBfun : (fun y ↦ matrixAct (B (parabolicRescale ε u t y))
          (deriv (parabolicRescale ε u t) y)) = fun y ↦ ε⁻¹ • g (y / ε) :=
      funext fun y ↦ by simp only [g, parabolicRescale_apply, hdx y, matrixAct_smul]
    have hdB : deriv (fun y ↦ matrixAct (B (parabolicRescale ε u t y))
          (deriv (parabolicRescale ε u t) y)) x = ε⁻¹ • (ε⁻¹ • deriv g (x / ε)) := by
      rw [hBfun, deriv_const_smul_uncond _ (inv_ne_zero hε.ne') x,
        deriv_comp_div_const g hε.ne' x]
    rw [hdt, parabolicRescale_apply, hdx x, matrixAct_smul, hdB, smul_smul,
      mul_inv_cancel₀ hε.ne', one_smul, ← smul_add, one_smul]
    exact smul_right_inj (inv_ne_zero hε.ne')
  have hpde_iff :
      (∀ t : ℝ, 0 < t → ∀ x : ℝ,
        deriv (fun s ↦ parabolicRescale ε u s x) t +
          matrixAct (A (parabolicRescale ε u t x)) (deriv (parabolicRescale ε u t) x) =
          ε • deriv (fun y ↦ matrixAct (B (parabolicRescale ε u t y))
            (deriv (parabolicRescale ε u t) y)) x) ↔
      (∀ τ : ℝ, 0 < τ → ∀ y : ℝ,
        deriv (fun s ↦ u s y) τ + matrixAct (A (u τ y)) (deriv (u τ) y) =
          (1 : ℝ) • deriv (fun z ↦ matrixAct (B (u τ z)) (deriv (u τ) z)) y) := by
    constructor
    · intro h τ hτ y
      simpa [mul_div_cancel_left₀ _ hε.ne'] using
        (hpde_pt (ε * τ) (ε * y)).mp (h (ε * τ) (mul_pos hε hτ) (ε * y))
    · intro h t ht x; exact (hpde_pt t x).mpr (h (t / ε) (div_pos ht hε) (x / ε))
  simp only [isNonlinearViscousSolOn_iff, hε, one_pos, true_and, hcd_iff, hinit_iff,
    hloc_iff, hpde_iff]

/-- Time-continuity scaling under parabolic rescaling `parabolicRescale ε u`. -/
theorem eLpNorm_parabolicRescale_timeContinuity {E : Type*} [NormedAddCommGroup E]
    {ε s t L₂ : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) (ht : 0 ≤ t) (_hL₂ : 0 ≤ L₂)
    {u : ℝ → ℝ → E}
    (h : eLpNorm (fun x ↦ u (t / ε) x - u (s / ε) x) 1 volume ≤
      ENNReal.ofReal (L₂ * (|t / ε - s / ε| + |Real.sqrt (t / ε) - Real.sqrt (s / ε)|))) :
    eLpNorm (fun x ↦ parabolicRescale ε u t x - parabolicRescale ε u s x) 1 volume ≤
      ENNReal.ofReal (L₂ * (|t - s| + Real.sqrt ε * |Real.sqrt t - Real.sqrt s|)) := by
  simp only [parabolicRescale_apply]
  rw [eLpNorm_spatialDiv_eq hε (fun x ↦ u (t / ε) x - u (s / ε) x)]
  refine (mul_le_mul_right h (ENNReal.ofReal ε)).trans_eq ?_
  rw [← ENNReal.ofReal_mul hε.le]
  congr 1
  have habs1 : ε * |t / ε - s / ε| = |t - s| := by
    rw [← abs_of_pos hε, ← abs_mul, abs_of_pos hε, mul_sub, mul_div_cancel₀ _ hε.ne',
      mul_div_cancel₀ _ hε.ne']
  have hsq : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have habs2 : ε * |Real.sqrt (t / ε) - Real.sqrt (s / ε)| =
      Real.sqrt ε * |Real.sqrt t - Real.sqrt s| := by
    rw [Real.sqrt_div ht, Real.sqrt_div hs, ← sub_div, abs_div, abs_of_pos hsq]
    have hεsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
    calc
      ε * (|Real.sqrt t - Real.sqrt s| / Real.sqrt ε)
          = (Real.sqrt ε * Real.sqrt ε) * (|Real.sqrt t - Real.sqrt s| / Real.sqrt ε) := by
            rw [hεsq]
      _ = Real.sqrt ε * |Real.sqrt t - Real.sqrt s| := by field_simp [hsq.ne']
  calc
    ε * (L₂ * (|t / ε - s / ε| + |Real.sqrt (t / ε) - Real.sqrt (s / ε)|))
        = L₂ * (ε * |t / ε - s / ε| + ε * |Real.sqrt (t / ε) - Real.sqrt (s / ε)|) := by ring
    _ = L₂ * (|t - s| + Real.sqrt ε * |Real.sqrt t - Real.sqrt s|) := by rw [habs1, habs2]

end ParabolicRescaling

/-! ### Section 4: Positive & Negative Non-Degenerate Witnesses -/

section Witnesses

private lemma matrixAct_diagonal_single {n : ℕ} (d : Fin n → ℝ) (i : Fin n) :
    matrixAct (Matrix.diagonal d) (EuclideanSpace.single i (1 : ℝ)) =
      d i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp only [matrixAct_apply, PiLp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
    Matrix.diagonal_apply]
  split_ifs with hji <;> [subst hji; skip] <;> ring

private lemma inner_single_matrixAct_diagonal {n : ℕ} (d : Fin n → ℝ) (i : Fin n)
    (w : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) (matrixAct (Matrix.diagonal d) w) =
      d i * inner ℝ (EuclideanSpace.single i (1 : ℝ)) w := by
  rw [inner_eq_sum_mul, inner_eq_sum_mul]
  simp [PiLp.single_apply, Matrix.diagonal_apply]

/-- Non-degenerate positive witness of `IsCommutingHyperbolicViscousOn` on
`EuclideanSpace ℝ (Fin 2)` with $A = \mathrm{diag}(-1, 2)$, $B = \mathrm{diag}(1, 3)$,
and $c_1 = 1$. -/
theorem exists_isCommutingHyperbolicViscousOn_fin2 :
    ∃ (A B : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (lam mu : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (l r : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsCommutingHyperbolicViscousOn Set.univ A B lam mu l r 1 := by
  let dA : Fin 2 → ℝ := ![-1, 2]
  let dB : Fin 2 → ℝ := ![1, 3]
  refine ⟨fun _ ↦ Matrix.diagonal dA, fun _ ↦ Matrix.diagonal dB,
    fun i _ ↦ dA i, fun i _ ↦ dB i,
    fun i _ ↦ EuclideanSpace.single i (1 : ℝ), fun i _ ↦ EuclideanSpace.single i (1 : ℝ), ?_⟩
  rw [isCommutingHyperbolicViscousOn_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [isStrictlyHyperbolicMatrixOn_iff]
    refine ⟨isOpen_univ, fun _ _ ↦ contDiffOn_const, fun _ ↦ contDiffOn_const,
      fun _ ↦ contDiffOn_const, fun _ ↦ contDiffOn_const, fun _ _ ↦ ?_⟩
    rw [isStrictlyHyperbolicMatrixAt_iff]
    refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [dA]; norm_num,
      fun i ↦ matrixAct_diagonal_single dA i,
      fun i w ↦ inner_single_matrixAct_diagonal dA i w,
      fun i ↦ by simp [PiLp.norm_single],
      fun i j ↦ by rw [inner_eq_sum_mul]; simp [PiLp.single_apply, eq_comm]⟩
  · rw [isPositiveViscosityMatrixOn_iff]
    refine ⟨isOpen_univ, one_pos, fun _ _ ↦ contDiffOn_const, fun _ ↦ contDiffOn_const,
      fun _ ↦ contDiffOn_const, fun _ _ i ↦ by fin_cases i <;> norm_num [dB],
      fun _ _ i ↦ by simp [PiLp.norm_single], fun _ _ i ↦ matrixAct_diagonal_single dB i⟩
  · intro _ _
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact mul_comm (dA i) (dB i)

/-- Non-constant $C^2$ witness of `IsNonlinearViscousSolOn` on `EuclideanSpace ℝ (Fin 2)` for
$A = \mathrm{diag}(-1, 2)$, $B = \mathrm{diag}(1, 3)$, and $\varepsilon = 1$, given by
$u(t, x) = (e^{-t}\sin(x + t),\; e^{-3t}\cos(x - 2t))$. -/
theorem exists_isNonlinearViscousSolOn_fin2 :
    ∃ (A B : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (uBar : ℝ → EuclideanSpace ℝ (Fin 2))
      (u : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)),
      IsNonlinearViscousSolOn A B 1 uBar u ∧ u 0 0 ≠ u 1 0 := by
  let dA : Fin 2 → ℝ := ![-1, 2]
  let dB : Fin 2 → ℝ := ![1, 3]
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let u0 : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-t) * Real.sin (x + t)
  let u1 : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-3 * t) * Real.cos (x - 2 * t)
  let u : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun t x ↦ u0 t x • e0 + u1 t x • e1
  refine ⟨fun _ ↦ Matrix.diagonal dA, fun _ ↦ Matrix.diagonal dB, u 0, u, ?_, ?_⟩
  · rw [isNonlinearViscousSolOn_iff]
    refine ⟨one_pos, ?_, fun _ ↦ rfl, ?_, ?_⟩
    · have hu0 : ContDiff ℝ 2 (Function.uncurry u0) :=
        (Real.contDiff_exp.comp contDiff_fst.neg).mul
          (Real.contDiff_sin.comp (contDiff_snd.add contDiff_fst))
      have hu1 : ContDiff ℝ 2 (Function.uncurry u1) :=
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).mul
          (Real.contDiff_cos.comp (contDiff_snd.sub (contDiff_const.mul contDiff_fst)))
      exact ((hu0.smul contDiff_const).add (hu1.smul contDiff_const)).contDiffOn
    · intro K hK
      have hbound : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, ‖u t x - u 0 x‖ ≤ 7 * t := by
        intro t ht x
        have hexp : ∀ c : ℝ, 0 ≤ c → |Real.exp (-c * t) - 1| ≤ c * t := fun c hc ↦ by
          have h1 : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          have h2 : 1 - c * t ≤ Real.exp (-c * t) := by linarith [Real.add_one_le_exp (-c * t)]
          rw [abs_of_nonpos (by linarith)]; linarith
        have hdu0 : |u0 t x - u0 0 x| ≤ 2 * t := by
          have hsplit : u0 t x - u0 0 x =
              (Real.exp (-1 * t) - 1) * Real.sin (x + t) + (Real.sin (x + t) - Real.sin x) := by
            simp [u0]; ring
          rw [hsplit]
          have hsin : |Real.sin (x + t) - Real.sin x| ≤ t := by
            simpa [abs_of_nonneg ht] using Real.abs_sin_sub_sin_le (x + t) x
          have htri : |(Real.exp (-1 * t) - 1) * Real.sin (x + t) +
                (Real.sin (x + t) - Real.sin x)| ≤
              |Real.exp (-1 * t) - 1| * |Real.sin (x + t)| +
                |Real.sin (x + t) - Real.sin x| := by
            calc
              _ ≤ |(Real.exp (-1 * t) - 1) * Real.sin (x + t)| +
                    |Real.sin (x + t) - Real.sin x| := abs_add_le _ _
              _ = _ := by rw [abs_mul]
          calc
            _ ≤ |Real.exp (-1 * t) - 1| * |Real.sin (x + t)| +
                  |Real.sin (x + t) - Real.sin x| := htri
            _ ≤ (1 * t) * 1 + t := by gcongr; exacts [hexp 1 zero_le_one, Real.abs_sin_le_one _]
            _ = 2 * t := by ring
        have hdu1 : |u1 t x - u1 0 x| ≤ 5 * t := by
          have hsplit : u1 t x - u1 0 x =
              (Real.exp (-3 * t) - 1) * Real.cos (x - 2 * t) +
                (Real.cos (x - 2 * t) - Real.cos x) := by simp [u1]; ring
          rw [hsplit]
          have hcos : |Real.cos (x - 2 * t) - Real.cos x| ≤ 2 * t := by
            have h0 := Real.abs_cos_sub_cos_le (x - 2 * t) x
            have hsub : |x - 2 * t - x| = 2 * t := by
              rw [show x - 2 * t - x = -(2 * t) by ring, abs_neg, abs_of_nonneg (by linarith)]
            rwa [hsub] at h0
          have htri : |(Real.exp (-3 * t) - 1) * Real.cos (x - 2 * t) +
                (Real.cos (x - 2 * t) - Real.cos x)| ≤
              |Real.exp (-3 * t) - 1| * |Real.cos (x - 2 * t)| +
                |Real.cos (x - 2 * t) - Real.cos x| := by
            calc
              _ ≤ |(Real.exp (-3 * t) - 1) * Real.cos (x - 2 * t)| +
                    |Real.cos (x - 2 * t) - Real.cos x| := abs_add_le _ _
              _ = _ := by rw [abs_mul]
          calc
            _ ≤ |Real.exp (-3 * t) - 1| * |Real.cos (x - 2 * t)| +
                  |Real.cos (x - 2 * t) - Real.cos x| := htri
            _ ≤ (3 * t) * 1 + 2 * t := by
                  gcongr; exacts [hexp 3 (by norm_num), Real.abs_cos_le_one _]
            _ = 5 * t := by ring
        have hsub : u t x - u 0 x = (u0 t x - u0 0 x) • e0 + (u1 t x - u1 0 x) • e1 := by
          simp only [u]; module
        rw [hsub]
        calc
          _ ≤ ‖(u0 t x - u0 0 x) • e0‖ + ‖(u1 t x - u1 0 x) • e1‖ := norm_add_le _ _
          _ = |u0 t x - u0 0 x| + |u1 t x - u1 0 x| := by
                simp [e0, e1, norm_smul, PiLp.norm_single]
          _ ≤ 7 * t := by linarith
      have htop : Tendsto (fun t : ℝ ↦ volume K * ENNReal.ofReal (7 * t))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hc : Continuous (fun t : ℝ ↦ ENNReal.ofReal (7 * t)) :=
          ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)
        have h7 : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (7 * t))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        simpa [mul_zero] using ENNReal.Tendsto.const_mul h7 (a := volume K)
          (Or.inr hK.measure_lt_top.ne)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
        (Eventually.of_forall fun _ ↦ bot_le) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hc : ∀ s : ℝ, Continuous (fun x : ℝ ↦ u s x) := fun s ↦
        ((continuous_const.mul (Real.continuous_sin.comp (continuous_id.add continuous_const))).smul
          continuous_const).add ((continuous_const.mul (Real.continuous_cos.comp
            (continuous_id.sub continuous_const))).smul continuous_const)
      have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ u t x - u 0 x) (volume.restrict K) :=
        ((hc t).sub (hc 0)).aestronglyMeasurable
      have hle := eLpNorm_le_of_ae_bound (μ := volume.restrict K) (p := 1) (C := 7 * t)
        hmeas (Eventually.of_forall fun x ↦ hbound t ht.le x)
      simpa [Measure.restrict_apply_univ, mul_comm] using hle
    · intro t _ x
      have hdt0 : HasDerivAt (fun s ↦ u0 s x)
          (-Real.exp (-t) * Real.sin (x + t) + Real.exp (-t) * Real.cos (x + t)) t := by
        have h1 : HasDerivAt (fun s ↦ Real.exp (-s)) (Real.exp (-t) * -1) t :=
          (hasDerivAt_id t).neg.exp
        have h2 : HasDerivAt (fun s ↦ Real.sin (x + s)) (Real.cos (x + t) * 1) t :=
          ((hasDerivAt_id t).const_add x).sin
        convert h1.mul h2 using 1; ring
      have hdt1 : HasDerivAt (fun s ↦ u1 s x)
          (-3 * Real.exp (-3 * t) * Real.cos (x - 2 * t) +
            2 * Real.exp (-3 * t) * Real.sin (x - 2 * t)) t := by
        have h1 : HasDerivAt (fun s ↦ Real.exp (-3 * s)) (Real.exp (-3 * t) * (-3 * 1)) t :=
          ((hasDerivAt_id t).const_mul (-3)).exp
        have h2 : HasDerivAt (fun s ↦ Real.cos (x - 2 * s))
            (-Real.sin (x - 2 * t) * (0 - 2 * 1)) t :=
          ((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul 2)).cos
        convert h1.mul h2 using 1; ring
      have hdt : deriv (fun s ↦ u s x) t =
          (-Real.exp (-t) * Real.sin (x + t) + Real.exp (-t) * Real.cos (x + t)) • e0 +
          (-3 * Real.exp (-3 * t) * Real.cos (x - 2 * t) +
            2 * Real.exp (-3 * t) * Real.sin (x - 2 * t)) • e1 :=
        ((hdt0.smul_const e0).add (hdt1.smul_const e1)).deriv
      have hdx : ∀ y : ℝ, deriv (u t) y =
          (Real.exp (-t) * Real.cos (y + t)) • e0 +
          (-Real.exp (-3 * t) * Real.sin (y - 2 * t)) • e1 := fun y ↦ by
        have h0 : HasDerivAt (fun z ↦ u0 t z) (Real.exp (-t) * Real.cos (y + t)) y := by
          have h := (((hasDerivAt_id y).add_const t).sin).const_mul (Real.exp (-t))
          simpa [u0, mul_one] using h
        have h1 : HasDerivAt (fun z ↦ u1 t z) (-Real.exp (-3 * t) * Real.sin (y - 2 * t)) y := by
          have h := (((hasDerivAt_id y).sub_const (2 * t)).cos).const_mul (Real.exp (-3 * t))
          simpa [u1, mul_one, mul_neg, neg_mul] using h
        exact ((h0.smul_const e0).add (h1.smul_const e1)).deriv
      have hA : matrixAct (Matrix.diagonal dA) (deriv (u t) x) =
          (-Real.exp (-t) * Real.cos (x + t)) • e0 +
          (-2 * Real.exp (-3 * t) * Real.sin (x - 2 * t)) • e1 := by
        rw [hdx x, matrixAct_add, matrixAct_smul, matrixAct_smul,
          matrixAct_diagonal_single dA 0, matrixAct_diagonal_single dA 1, smul_smul, smul_smul]
        congr 1 <;> [congr 1; congr 1] <;> simp [dA]; ring
      have hBfun : (fun y ↦ matrixAct (Matrix.diagonal dB) (deriv (u t) y)) =
          fun y ↦ (Real.exp (-t) * Real.cos (y + t)) • e0 +
            (-3 * Real.exp (-3 * t) * Real.sin (y - 2 * t)) • e1 := funext fun y ↦ by
        rw [hdx y, matrixAct_add, matrixAct_smul, matrixAct_smul,
          matrixAct_diagonal_single dB 0, matrixAct_diagonal_single dB 1, smul_smul, smul_smul]
        congr 1 <;> [congr 1; congr 1] <;> simp [dB]; ring
      have hdB : deriv (fun y ↦ matrixAct (Matrix.diagonal dB) (deriv (u t) y)) x =
          (-Real.exp (-t) * Real.sin (x + t)) • e0 +
          (-3 * Real.exp (-3 * t) * Real.cos (x - 2 * t)) • e1 := by
        rw [hBfun]
        have h0 : HasDerivAt (fun y ↦ Real.exp (-t) * Real.cos (y + t))
            (-Real.exp (-t) * Real.sin (x + t)) x := by
          have h := (((hasDerivAt_id x).add_const t).cos).const_mul (Real.exp (-t))
          simpa [mul_one, mul_neg, neg_mul] using h
        have h1 : HasDerivAt (fun y ↦ -3 * Real.exp (-3 * t) * Real.sin (y - 2 * t))
            (-3 * Real.exp (-3 * t) * Real.cos (x - 2 * t)) x := by
          have h := (((hasDerivAt_id x).sub_const (2 * t)).sin).const_mul
            (-3 * Real.exp (-3 * t))
          simpa [mul_one] using h
        exact ((h0.smul_const e0).add (h1.smul_const e1)).deriv
      rw [hdt, hA, hdB, one_smul]; module
  · intro heq
    have h0 := congr_fun (congr_arg WithLp.ofLp heq) 0
    simp only [u, u0, u1, e0, e1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply] at h0
    norm_num at h0
    have hsin : Real.sin 1 ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])).ne'
    exact hsin h0

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: $A = \mathrm{diag}(-1, 2)$ and
$B = \begin{pmatrix} 1 & 1 \\ 0 & 3 \end{pmatrix}$ fail to commute, so
`IsCommutingHyperbolicViscousOn` fails for every choice of spectral data and lower bound. -/
theorem exists_not_isCommutingHyperbolicViscousOn_fin2 :
    ∃ A B : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ u, A u * B u ≠ B u * A u) ∧
      ∀ (lam mu : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
        (l r : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (c₁ : ℝ),
        ¬ IsCommutingHyperbolicViscousOn Set.univ A B lam mu l r c₁ := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 2]
  let N : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 3]
  have hnc : M * N ≠ N * M := by
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [M, N, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  exact ⟨fun _ ↦ M, fun _ ↦ N, fun _ ↦ hnc,
    fun _ _ _ _ _ h ↦ hnc (h.commute (u := 0) trivial)⟩

end Witnesses

end ConservationLaw

end
