module

public import PaperLib.LinearAlgebra.Matrix.PencilPoleResidue.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import PaperLib.Analysis.Matrix.NumericalRange
import PaperLib.NumericalAnalysis.LinearAlgebra.Sylvester
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Generalized Balanced Truncation Projections, Lyapunov Balancing, and Resolvent Stability

Reusable foundations for square-root generalized balanced truncation (BT) of
finite-dimensional linear time-invariant (LTI) descriptor systems
$$M \dot{x}(t) = -K x(t) + M \Phi u(t), \qquad y(t) = C x(t)$$
with symmetric mass matrix $M = M^{\mathsf{T}}$ (Saak 2009; Badia et al. 2006; Antoulas 2005):

1. **Generalized controllability and observability Lyapunov predicates**:
   `NumericalAnalysis.IsGenControllabilityGramian`
   ($-K P M^{\mathsf{T}} - M P K^{\mathsf{T}} + M \Phi \Phi^{\mathsf{T}} M^{\mathsf{T}} = 0$) and
   `NumericalAnalysis.IsGenObservabilityGramian`
   ($-K^{\mathsf{T}} Q M - M^{\mathsf{T}} Q K + C^{\mathsf{T}} C = 0$).
2. **Canonical square-root BT projection matrices and reduced LTI operators**:
   Given low-rank or Cholesky Gramian factorizations $P = R R^{\mathsf{T}}$, $Q = L L^{\mathsf{T}}$
   and an orthogonal singular value splitting
   $L^{\mathsf{T}} M R = U_1 \Sigma V_1^{\mathsf{T}} + U_2 \Sigma_2 V_2^{\mathsf{T}}$ with
   $\Sigma = \mathrm{diag}(\sigma_1, \dots, \sigma_r)$ ($\sigma_i > 0$), defines
   `NumericalAnalysis.btProjLeft` ($T_1 = \Sigma^{-1/2} U_1^{\mathsf{T}} L^{\mathsf{T}}$),
   `NumericalAnalysis.btProjRight` ($T_2 = R V_1 \Sigma^{-1/2}$), and the reduced matrices
   `NumericalAnalysis.btReducedMass`, `NumericalAnalysis.btReducedStiffness`,
   `NumericalAnalysis.btReducedInput`, and `NumericalAnalysis.btReducedOutput`, together with
   `NumericalAnalysis.GenBalancedTruncation`.
3. **Exact algebraic balancing, Lyapunov preservation, and Crank–Nicolson nonsingularity**:
   Proves $T_1 M T_2 = I_r$ (`NumericalAnalysis.btReducedMass_eq_one`), the intertwining identities
   $(R R^{\mathsf{T}}) M^{\mathsf{T}} T_1^{\mathsf{T}} = T_2 \Sigma$
   (`NumericalAnalysis.btLeftGram_mul_transpose_projLeft`) and
   $(L L^{\mathsf{T}}) M T_2 = T_1^{\mathsf{T}} \Sigma$
   (`NumericalAnalysis.btRightGram_mul_projRight`), exact balanced reduced Lyapunov equations
   with $\Sigma = \mathrm{diag}(\sigma)$ (`NumericalAnalysis.isGenControllabilityGramian_btReduced`,
   `NumericalAnalysis.isGenObservabilityGramian_btReduced`), nonnegativity of real parts of all
   reduced stiffness eigenvalues (`NumericalAnalysis.re_eigenvalue_nonneg_of_btReduced`,
   `NumericalAnalysis.re_hasEigenvalue_nonneg_of_btReduced`), unconditional Crank–Nicolson /
   resolvent invertibility `IsUnit (1 + c • K_red)` for all $c \ge 0$
   (`NumericalAnalysis.isUnit_one_add_smul_btReducedStiffness`), and full-order balanced realization
   isomorphism when $r = N$ (`NumericalAnalysis.btBalanced_transferFunction_eq`,
   `NumericalAnalysis.btBalancedStateEquiv`).

See `PaperLib.NumericalAnalysis.ModelReduction.BalancedTruncation.RankExistence` for
unconditional rank-`r` SVD existence and concrete `Fin 2` examples and sharpness counterexamples.

## Main declarations

- `NumericalAnalysis.IsGenControllabilityGramian`,
  `NumericalAnalysis.IsGenObservabilityGramian`.
- `NumericalAnalysis.btProjLeft`, `NumericalAnalysis.btProjRight`,
  `NumericalAnalysis.btReducedMass`, `NumericalAnalysis.btReducedStiffness`,
  `NumericalAnalysis.btReducedInput`, `NumericalAnalysis.btReducedOutput`,
  `NumericalAnalysis.GenBalancedTruncation`.
- `NumericalAnalysis.btReducedMass_eq_one`,
  `NumericalAnalysis.btLeftGram_mul_transpose_projLeft`,
  `NumericalAnalysis.btRightGram_mul_projRight`,
  `NumericalAnalysis.isGenControllabilityGramian_btReduced`,
  `NumericalAnalysis.isGenObservabilityGramian_btReduced`,
  `NumericalAnalysis.re_eigenvalue_nonneg_of_btReduced`,
  `NumericalAnalysis.re_hasEigenvalue_nonneg_of_btReduced`,
  `NumericalAnalysis.isUnit_one_add_smul_btReducedStiffness`,
  `NumericalAnalysis.isUnit_btReducedMass_add_smul_btReducedStiffness`,
  `NumericalAnalysis.GenBalancedTruncation.reducedMass_eq_one`,
  `NumericalAnalysis.GenBalancedTruncation.isGenControllabilityGramian`,
  `NumericalAnalysis.GenBalancedTruncation.isGenObservabilityGramian`,
  `NumericalAnalysis.GenBalancedTruncation.isUnit_reducedMass_add_smul_reducedStiffness`,
  `NumericalAnalysis.btProjRight_mul_btProjLeft_mul_mass`,
  `NumericalAnalysis.mass_mul_btProjRight_mul_btProjLeft`,
  `NumericalAnalysis.btBalanced_state_similarity`,
  `NumericalAnalysis.btBalanced_transferFunction_eq`,
  `NumericalAnalysis.btBalancedStateEquiv`,
  `NumericalAnalysis.btBalancedStateEquiv_intertwine`.
-/

@[expose] public section

namespace NumericalAnalysis

open Matrix

/-! ### 1. Generalized Controllability and Observability Lyapunov Predicates -/

section GeneralizedLyapunov

/-- Generalized controllability Lyapunov equation for the LTI descriptor system
`M * x' = -K * x + M * Φ * u`: `-K * P * Mᵀ - M * P * Kᵀ + M * Φ * Φᵀ * Mᵀ = 0`. -/
def IsGenControllabilityGramian {N l : ℕ}
    (M K : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin N) (Fin l) ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  -K * P * Mᵀ - M * P * Kᵀ + M * Φ * Φᵀ * Mᵀ = 0

/-- Unfolded definition of `NumericalAnalysis.IsGenControllabilityGramian`. -/
theorem isGenControllabilityGramian_def {N l : ℕ}
    (M K : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin N) (Fin l) ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) :
    IsGenControllabilityGramian M K Φ P =
      (-K * P * Mᵀ - M * P * Kᵀ + M * Φ * Φᵀ * Mᵀ = 0) :=
  rfl

/-- Characterization of `NumericalAnalysis.IsGenControllabilityGramian`. -/
@[simp, grind =]
theorem isGenControllabilityGramian_iff {N l : ℕ}
    (M K : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin N) (Fin l) ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) :
    IsGenControllabilityGramian M K Φ P ↔
      -K * P * Mᵀ - M * P * Kᵀ + M * Φ * Φᵀ * Mᵀ = 0 :=
  Iff.rfl

/-- Specialization of `NumericalAnalysis.IsGenControllabilityGramian` to unit mass `M = 1`. -/
theorem isGenControllabilityGramian_one_mass {N l : ℕ}
    (K : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin N) (Fin l) ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) :
    IsGenControllabilityGramian (1 : Matrix (Fin N) (Fin N) ℝ) K Φ P ↔
      -K * P - P * Kᵀ + Φ * Φᵀ = 0 := by
  simp [IsGenControllabilityGramian]

/-- Generalized observability Lyapunov equation for the LTI descriptor system
`M * x' = -K * x + M * Φ * u`, `y = C * x`: `-Kᵀ * Q * M - Mᵀ * Q * K + Cᵀ * C = 0`. -/
def IsGenObservabilityGramian {N p : ℕ}
    (M K : Matrix (Fin N) (Fin N) ℝ) (C : Matrix (Fin p) (Fin N) ℝ)
    (Q : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  -Kᵀ * Q * M - Mᵀ * Q * K + Cᵀ * C = 0

/-- Unfolded definition of `NumericalAnalysis.IsGenObservabilityGramian`. -/
theorem isGenObservabilityGramian_def {N p : ℕ}
    (M K : Matrix (Fin N) (Fin N) ℝ) (C : Matrix (Fin p) (Fin N) ℝ)
    (Q : Matrix (Fin N) (Fin N) ℝ) :
    IsGenObservabilityGramian M K C Q =
      (-Kᵀ * Q * M - Mᵀ * Q * K + Cᵀ * C = 0) :=
  rfl

/-- Characterization of `NumericalAnalysis.IsGenObservabilityGramian`. -/
@[simp, grind =]
theorem isGenObservabilityGramian_iff {N p : ℕ}
    (M K : Matrix (Fin N) (Fin N) ℝ) (C : Matrix (Fin p) (Fin N) ℝ)
    (Q : Matrix (Fin N) (Fin N) ℝ) :
    IsGenObservabilityGramian M K C Q ↔
      -Kᵀ * Q * M - Mᵀ * Q * K + Cᵀ * C = 0 :=
  Iff.rfl

/-- Specialization of `NumericalAnalysis.IsGenObservabilityGramian` to unit mass `M = 1`. -/
theorem isGenObservabilityGramian_one_mass {N p : ℕ}
    (K : Matrix (Fin N) (Fin N) ℝ) (C : Matrix (Fin p) (Fin N) ℝ)
    (Q : Matrix (Fin N) (Fin N) ℝ) :
    IsGenObservabilityGramian (1 : Matrix (Fin N) (Fin N) ℝ) K C Q ↔
      -Kᵀ * Q - Q * K + Cᵀ * C = 0 := by
  simp [IsGenObservabilityGramian]

end GeneralizedLyapunov

/-! ### 2. Generalized BT Projections, Reduced System Matrices, and Bundled Structure -/

section ProjectionsAndSystem

/-- Left generalized balanced truncation projection matrix
`T₁ = diagonal (fun i ↦ 1 / Real.sqrt (σ i)) * U₁ᵀ * Lᵀ` of size `r × N`. -/
noncomputable def btProjLeft {N kL r : ℕ}
    (L : Matrix (Fin N) (Fin kL) ℝ) (U₁ : Matrix (Fin kL) (Fin r) ℝ)
    (σ : Fin r → ℝ) : Matrix (Fin r) (Fin N) ℝ :=
  diagonal (fun i ↦ 1 / Real.sqrt (σ i)) * U₁ᵀ * Lᵀ

/-- Unfolded definition of `NumericalAnalysis.btProjLeft`. -/
theorem btProjLeft_def {N kL r : ℕ}
    (L : Matrix (Fin N) (Fin kL) ℝ) (U₁ : Matrix (Fin kL) (Fin r) ℝ)
    (σ : Fin r → ℝ) :
    btProjLeft L U₁ σ = diagonal (fun i ↦ 1 / Real.sqrt (σ i)) * U₁ᵀ * Lᵀ :=
  rfl

/-- Entrywise evaluation of `NumericalAnalysis.btProjLeft`. -/
@[simp, grind =]
theorem btProjLeft_apply {N kL r : ℕ}
    (L : Matrix (Fin N) (Fin kL) ℝ) (U₁ : Matrix (Fin kL) (Fin r) ℝ)
    (σ : Fin r → ℝ) (i : Fin r) (j : Fin N) :
    btProjLeft L U₁ σ i j =
      (diagonal (fun k ↦ 1 / Real.sqrt (σ k)) * U₁ᵀ * Lᵀ) i j :=
  rfl

/-- Transpose of `NumericalAnalysis.btProjLeft`:
`(btProjLeft L U₁ σ)ᵀ = L * U₁ * diagonal (fun i ↦ 1 / Real.sqrt (σ i))`. -/
theorem transpose_btProjLeft {N kL r : ℕ}
    (L : Matrix (Fin N) (Fin kL) ℝ) (U₁ : Matrix (Fin kL) (Fin r) ℝ)
    (σ : Fin r → ℝ) :
    (btProjLeft L U₁ σ)ᵀ = L * U₁ * diagonal (fun i ↦ 1 / Real.sqrt (σ i)) := by
  simp only [btProjLeft_def, transpose_mul, transpose_transpose, diagonal_transpose,
    Matrix.mul_assoc]

/-- Right generalized balanced truncation projection matrix
`T₂ = R * V₁ * diagonal (fun i ↦ 1 / Real.sqrt (σ i))` of size `N × r`. -/
noncomputable def btProjRight {N kR r : ℕ}
    (R : Matrix (Fin N) (Fin kR) ℝ) (V₁ : Matrix (Fin kR) (Fin r) ℝ)
    (σ : Fin r → ℝ) : Matrix (Fin N) (Fin r) ℝ :=
  R * V₁ * diagonal (fun i ↦ 1 / Real.sqrt (σ i))

/-- Unfolded definition of `NumericalAnalysis.btProjRight`. -/
theorem btProjRight_def {N kR r : ℕ}
    (R : Matrix (Fin N) (Fin kR) ℝ) (V₁ : Matrix (Fin kR) (Fin r) ℝ)
    (σ : Fin r → ℝ) :
    btProjRight R V₁ σ = R * V₁ * diagonal (fun i ↦ 1 / Real.sqrt (σ i)) :=
  rfl

/-- Entrywise evaluation of `NumericalAnalysis.btProjRight`. -/
@[simp, grind =]
theorem btProjRight_apply {N kR r : ℕ}
    (R : Matrix (Fin N) (Fin kR) ℝ) (V₁ : Matrix (Fin kR) (Fin r) ℝ)
    (σ : Fin r → ℝ) (i : Fin N) (j : Fin r) :
    btProjRight R V₁ σ i j =
      (R * V₁ * diagonal (fun k ↦ 1 / Real.sqrt (σ k))) i j :=
  rfl

/-- Transpose of `NumericalAnalysis.btProjRight`:
`(btProjRight R V₁ σ)ᵀ = diagonal (fun i ↦ 1 / Real.sqrt (σ i)) * V₁ᵀ * Rᵀ`. -/
theorem transpose_btProjRight {N kR r : ℕ}
    (R : Matrix (Fin N) (Fin kR) ℝ) (V₁ : Matrix (Fin kR) (Fin r) ℝ)
    (σ : Fin r → ℝ) :
    (btProjRight R V₁ σ)ᵀ = diagonal (fun i ↦ 1 / Real.sqrt (σ i)) * V₁ᵀ * Rᵀ := by
  simp only [btProjRight_def, transpose_mul, diagonal_transpose, Matrix.mul_assoc]

/-- Petrov–Galerkin reduced mass matrix `T₁ * M * T₂`. -/
def btReducedMass {N r : ℕ}
    (T₁ : Matrix (Fin r) (Fin N) ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (T₂ : Matrix (Fin N) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  T₁ * M * T₂

/-- Unfolded definition of `NumericalAnalysis.btReducedMass`. -/
theorem btReducedMass_def {N r : ℕ}
    (T₁ : Matrix (Fin r) (Fin N) ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (T₂ : Matrix (Fin N) (Fin r) ℝ) :
    btReducedMass T₁ M T₂ = T₁ * M * T₂ :=
  rfl

/-- Entrywise evaluation of `NumericalAnalysis.btReducedMass`. -/
@[simp, grind =]
theorem btReducedMass_apply {N r : ℕ}
    (T₁ : Matrix (Fin r) (Fin N) ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (T₂ : Matrix (Fin N) (Fin r) ℝ) (i j : Fin r) :
    btReducedMass T₁ M T₂ i j = (T₁ * M * T₂) i j :=
  rfl

/-- Petrov–Galerkin reduced stiffness matrix `T₁ * K * T₂`. -/
def btReducedStiffness {N r : ℕ}
    (T₁ : Matrix (Fin r) (Fin N) ℝ) (K : Matrix (Fin N) (Fin N) ℝ)
    (T₂ : Matrix (Fin N) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  T₁ * K * T₂

/-- Unfolded definition of `NumericalAnalysis.btReducedStiffness`. -/
theorem btReducedStiffness_def {N r : ℕ}
    (T₁ : Matrix (Fin r) (Fin N) ℝ) (K : Matrix (Fin N) (Fin N) ℝ)
    (T₂ : Matrix (Fin N) (Fin r) ℝ) :
    btReducedStiffness T₁ K T₂ = T₁ * K * T₂ :=
  rfl

/-- Entrywise evaluation of `NumericalAnalysis.btReducedStiffness`. -/
@[simp, grind =]
theorem btReducedStiffness_apply {N r : ℕ}
    (T₁ : Matrix (Fin r) (Fin N) ℝ) (K : Matrix (Fin N) (Fin N) ℝ)
    (T₂ : Matrix (Fin N) (Fin r) ℝ) (i j : Fin r) :
    btReducedStiffness T₁ K T₂ i j = (T₁ * K * T₂) i j :=
  rfl

/-- Petrov–Galerkin reduced input matrix `T₁ * M * Φ`. -/
def btReducedInput {N l r : ℕ}
    (T₁ : Matrix (Fin r) (Fin N) ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Φ : Matrix (Fin N) (Fin l) ℝ) : Matrix (Fin r) (Fin l) ℝ :=
  T₁ * M * Φ

/-- Unfolded definition of `NumericalAnalysis.btReducedInput`. -/
theorem btReducedInput_def {N l r : ℕ}
    (T₁ : Matrix (Fin r) (Fin N) ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Φ : Matrix (Fin N) (Fin l) ℝ) :
    btReducedInput T₁ M Φ = T₁ * M * Φ :=
  rfl

/-- Entrywise evaluation of `NumericalAnalysis.btReducedInput`. -/
@[simp, grind =]
theorem btReducedInput_apply {N l r : ℕ}
    (T₁ : Matrix (Fin r) (Fin N) ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Φ : Matrix (Fin N) (Fin l) ℝ) (i : Fin r) (j : Fin l) :
    btReducedInput T₁ M Φ i j = (T₁ * M * Φ) i j :=
  rfl

/-- Petrov–Galerkin reduced output matrix `C * T₂`. -/
def btReducedOutput {N p r : ℕ}
    (C : Matrix (Fin p) (Fin N) ℝ) (T₂ : Matrix (Fin N) (Fin r) ℝ) :
    Matrix (Fin p) (Fin r) ℝ :=
  C * T₂

/-- Unfolded definition of `NumericalAnalysis.btReducedOutput`. -/
theorem btReducedOutput_def {N p r : ℕ}
    (C : Matrix (Fin p) (Fin N) ℝ) (T₂ : Matrix (Fin N) (Fin r) ℝ) :
    btReducedOutput C T₂ = C * T₂ :=
  rfl

/-- Entrywise evaluation of `NumericalAnalysis.btReducedOutput`. -/
@[simp, grind =]
theorem btReducedOutput_apply {N p r : ℕ}
    (C : Matrix (Fin p) (Fin N) ℝ) (T₂ : Matrix (Fin N) (Fin r) ℝ)
    (i : Fin p) (j : Fin r) :
    btReducedOutput C T₂ i j = (C * T₂) i j :=
  rfl

/-- Generalized square-root balanced truncation realization of order `r` for an
`(N, l, p)` LTI descriptor system `(M, K, Φ, C)`. -/
structure GenBalancedTruncation (N l p r : ℕ) where
  /-- Column dimension of the observability Gramian factor `L`. -/
  kL : ℕ
  /-- Column dimension of the controllability Gramian factor `R`. -/
  kR : ℕ
  /-- Column dimension of the truncated singular value remainder `(U₂, V₂, σ₂)`. -/
  kRem : ℕ
  /-- Symmetric full-order descriptor mass matrix. -/
  M : Matrix (Fin N) (Fin N) ℝ
  /-- Full-order stiffness/damping matrix (`A = -K`). -/
  K : Matrix (Fin N) (Fin N) ℝ
  /-- Full-order control input factor (`B = M * Φ`). -/
  Φ : Matrix (Fin N) (Fin l) ℝ
  /-- Full-order observation output matrix. -/
  C : Matrix (Fin p) (Fin N) ℝ
  /-- Low-rank or Cholesky factor of the generalized controllability Gramian `P = R * Rᵀ`. -/
  R : Matrix (Fin N) (Fin kR) ℝ
  /-- Low-rank or Cholesky factor of the generalized observability Gramian `Q = L * Lᵀ`. -/
  L : Matrix (Fin N) (Fin kL) ℝ
  /-- Leading `r` left singular vectors of `Lᵀ * M * R`. -/
  U₁ : Matrix (Fin kL) (Fin r) ℝ
  /-- Leading `r` right singular vectors of `Lᵀ * M * R`. -/
  V₁ : Matrix (Fin kR) (Fin r) ℝ
  /-- Retained `r` positive Hankel singular values. -/
  σ : Fin r → ℝ
  /-- Neglected `kRem` left singular vectors of `Lᵀ * M * R`. -/
  U₂ : Matrix (Fin kL) (Fin kRem) ℝ
  /-- Neglected `kRem` right singular vectors of `Lᵀ * M * R`. -/
  V₂ : Matrix (Fin kR) (Fin kRem) ℝ
  /-- Neglected `kRem` Hankel singular values. -/
  σ₂ : Fin kRem → ℝ
  /-- Symmetry of the full-order mass matrix `M`. -/
  symm_M : Mᵀ = M
  /-- Generalized controllability Lyapunov equation for `P = R * Rᵀ`. -/
  controllability_gramian : IsGenControllabilityGramian M K Φ (R * Rᵀ)
  /-- Generalized observability Lyapunov equation for `Q = L * Lᵀ`. -/
  observability_gramian : IsGenObservabilityGramian M K C (L * Lᵀ)
  /-- Split singular value decomposition of `Lᵀ * M * R` into retained and truncated blocks. -/
  svd_eq : Lᵀ * M * R = U₁ * diagonal σ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ
  /-- Orthonormality of the retained left singular vectors `U₁`. -/
  transpose_mul_U₁ : U₁ᵀ * U₁ = 1
  /-- Orthonormality of the retained right singular vectors `V₁`. -/
  transpose_mul_V₁ : V₁ᵀ * V₁ = 1
  /-- Mutual orthogonality between `U₁` and the neglected left singular vectors `U₂`. -/
  transpose_mul_U₁_U₂ : U₁ᵀ * U₂ = 0
  /-- Mutual orthogonality between `V₁` and the neglected right singular vectors `V₂`. -/
  transpose_mul_V₁_V₂ : V₁ᵀ * V₂ = 0
  /-- Strict positivity of all retained Hankel singular values `σ i`. -/
  σ_pos : ∀ i : Fin r, 0 < σ i

namespace GenBalancedTruncation

/-- Left projection matrix `T₁` of a `GenBalancedTruncation`. -/
noncomputable def projLeft {N l p r : ℕ} (bt : GenBalancedTruncation N l p r) :
    Matrix (Fin r) (Fin N) ℝ :=
  btProjLeft bt.L bt.U₁ bt.σ

/-- Right projection matrix `T₂` of a `GenBalancedTruncation`. -/
noncomputable def projRight {N l p r : ℕ} (bt : GenBalancedTruncation N l p r) :
    Matrix (Fin N) (Fin r) ℝ :=
  btProjRight bt.R bt.V₁ bt.σ

/-- Reduced mass matrix `T₁ * M * T₂` of a `GenBalancedTruncation`. -/
noncomputable def reducedMass {N l p r : ℕ} (bt : GenBalancedTruncation N l p r) :
    Matrix (Fin r) (Fin r) ℝ :=
  btReducedMass bt.projLeft bt.M bt.projRight

/-- Reduced stiffness matrix `T₁ * K * T₂` of a `GenBalancedTruncation`. -/
noncomputable def reducedStiffness {N l p r : ℕ} (bt : GenBalancedTruncation N l p r) :
    Matrix (Fin r) (Fin r) ℝ :=
  btReducedStiffness bt.projLeft bt.K bt.projRight

/-- Reduced input matrix `T₁ * M * Φ` of a `GenBalancedTruncation`. -/
noncomputable def reducedInput {N l p r : ℕ} (bt : GenBalancedTruncation N l p r) :
    Matrix (Fin r) (Fin l) ℝ :=
  btReducedInput bt.projLeft bt.M bt.Φ

/-- Reduced output matrix `C * T₂` of a `GenBalancedTruncation`. -/
noncomputable def reducedOutput {N l p r : ℕ} (bt : GenBalancedTruncation N l p r) :
    Matrix (Fin p) (Fin r) ℝ :=
  btReducedOutput bt.C bt.projRight

end GenBalancedTruncation

end ProjectionsAndSystem

/-! ### 3. Core Algebraic, Balancing, Stability, and Crank–Nicolson Theorems -/

section CoreTheorems

private lemma diag_inv_sqrt_mul_diag {r : ℕ} (σ : Fin r → ℝ) (hσ : ∀ i, 0 < σ i) :
    diagonal (fun i ↦ 1 / Real.sqrt (σ i)) * diagonal σ =
      diagonal (fun i ↦ Real.sqrt (σ i)) := by
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  have hsq : Real.sqrt (σ i) * Real.sqrt (σ i) = σ i := Real.mul_self_sqrt (hσ i).le
  have hne : Real.sqrt (σ i) ≠ 0 := Real.sqrt_ne_zero'.mpr (hσ i)
  calc (1 / Real.sqrt (σ i)) * σ i
      = (1 / Real.sqrt (σ i)) * (Real.sqrt (σ i) * Real.sqrt (σ i)) := by rw [hsq]
    _ = Real.sqrt (σ i) := by field_simp

private lemma diag_mul_diag_inv_sqrt {r : ℕ} (σ : Fin r → ℝ) (hσ : ∀ i, 0 < σ i) :
    diagonal σ * diagonal (fun i ↦ 1 / Real.sqrt (σ i)) =
      diagonal (fun i ↦ Real.sqrt (σ i)) := by
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  have hsq : Real.sqrt (σ i) * Real.sqrt (σ i) = σ i := Real.mul_self_sqrt (hσ i).le
  have hne : Real.sqrt (σ i) ≠ 0 := Real.sqrt_ne_zero'.mpr (hσ i)
  calc σ i * (1 / Real.sqrt (σ i))
      = (Real.sqrt (σ i) * Real.sqrt (σ i)) * (1 / Real.sqrt (σ i)) := by rw [hsq]
    _ = Real.sqrt (σ i) := by field_simp

private lemma diag_inv_sqrt_mul_diag_mul_diag_inv_sqrt {r : ℕ}
    (σ : Fin r → ℝ) (hσ : ∀ i, 0 < σ i) :
    diagonal (fun i ↦ 1 / Real.sqrt (σ i)) * diagonal σ *
      diagonal (fun i ↦ 1 / Real.sqrt (σ i)) = 1 := by
  rw [diag_inv_sqrt_mul_diag σ hσ, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  exact mul_one_div_cancel (Real.sqrt_ne_zero'.mpr (hσ i))

private lemma diag_sqrt_mul_diag_inv_sqrt {r : ℕ} (σ : Fin r → ℝ) (hσ : ∀ i, 0 < σ i) :
    diagonal (fun i ↦ Real.sqrt (σ i)) * diagonal (fun i ↦ 1 / Real.sqrt (σ i)) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  exact mul_one_div_cancel (Real.sqrt_ne_zero'.mpr (hσ i))

private lemma diag_inv_sqrt_mul_diag_sqrt {r : ℕ} (σ : Fin r → ℝ) (hσ : ∀ i, 0 < σ i) :
    diagonal (fun i ↦ 1 / Real.sqrt (σ i)) * diagonal (fun i ↦ Real.sqrt (σ i)) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  exact one_div_mul_cancel (Real.sqrt_ne_zero'.mpr (hσ i))

/-- **Reduced mass normalization**: `btProjLeft L U₁ σ * M * btProjRight R V₁ σ = 1` whenever
`Lᵀ * M * R = U₁ * diagonal σ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ` with `U₁ᵀ * U₁ = 1`,
`V₁ᵀ * V₁ = 1`, `U₁ᵀ * U₂ = 0`, and `∀ i, 0 < σ i`. -/
theorem btReducedMass_eq_one {N kL kR kRem r : ℕ}
    (M : Matrix (Fin N) (Fin N) ℝ) (R : Matrix (Fin N) (Fin kR) ℝ)
    (L : Matrix (Fin N) (Fin kL) ℝ) (U₁ : Matrix (Fin kL) (Fin r) ℝ)
    (V₁ : Matrix (Fin kR) (Fin r) ℝ) (σ : Fin r → ℝ)
    (U₂ : Matrix (Fin kL) (Fin kRem) ℝ) (V₂ : Matrix (Fin kR) (Fin kRem) ℝ)
    (σ₂ : Fin kRem → ℝ)
    (hSVD : Lᵀ * M * R = U₁ * diagonal σ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hV₁ : V₁ᵀ * V₁ = 1)
    (hU₁₂ : U₁ᵀ * U₂ = 0)
    (hσ : ∀ i : Fin r, 0 < σ i) :
    btProjLeft L U₁ σ * M * btProjRight R V₁ σ = 1 := by
  let Dinv : Matrix (Fin r) (Fin r) ℝ := diagonal (fun i ↦ 1 / Real.sqrt (σ i))
  have hmid : U₁ᵀ * (Lᵀ * M * R) * V₁ = diagonal σ := by
    rw [hSVD, Matrix.mul_add, Matrix.add_mul]
    have hterm1 : U₁ᵀ * (U₁ * diagonal σ * V₁ᵀ) * V₁ = diagonal σ := by
      calc U₁ᵀ * (U₁ * diagonal σ * V₁ᵀ) * V₁
          = (U₁ᵀ * U₁) * diagonal σ * (V₁ᵀ * V₁) := by simp only [Matrix.mul_assoc]
        _ = diagonal σ := by rw [hU₁, hV₁, Matrix.one_mul, Matrix.mul_one]
    have hterm2 : U₁ᵀ * (U₂ * diagonal σ₂ * V₂ᵀ) * V₁ = 0 := by
      calc U₁ᵀ * (U₂ * diagonal σ₂ * V₂ᵀ) * V₁
          = (U₁ᵀ * U₂) * diagonal σ₂ * V₂ᵀ * V₁ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hU₁₂, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
    rw [hterm1, hterm2, add_zero]
  calc btProjLeft L U₁ σ * M * btProjRight R V₁ σ
      = Dinv * (U₁ᵀ * (Lᵀ * M * R) * V₁) * Dinv := by
        simp only [btProjLeft_def, btProjRight_def, Dinv, Matrix.mul_assoc]
    _ = Dinv * diagonal σ * Dinv := by rw [hmid]
    _ = 1 := diag_inv_sqrt_mul_diag_mul_diag_inv_sqrt σ hσ

/-- **Left Gramian intertwining identity**:
`(R * Rᵀ) * Mᵀ * (btProjLeft L U₁ σ)ᵀ = btProjRight R V₁ σ * diagonal σ`. -/
theorem btLeftGram_mul_transpose_projLeft {N kL kR kRem r : ℕ}
    (M : Matrix (Fin N) (Fin N) ℝ) (R : Matrix (Fin N) (Fin kR) ℝ)
    (L : Matrix (Fin N) (Fin kL) ℝ) (U₁ : Matrix (Fin kL) (Fin r) ℝ)
    (V₁ : Matrix (Fin kR) (Fin r) ℝ) (σ : Fin r → ℝ)
    (U₂ : Matrix (Fin kL) (Fin kRem) ℝ) (V₂ : Matrix (Fin kR) (Fin kRem) ℝ)
    (σ₂ : Fin kRem → ℝ)
    (hSVD : Lᵀ * M * R = U₁ * diagonal σ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hU₁₂ : U₁ᵀ * U₂ = 0)
    (hσ : ∀ i : Fin r, 0 < σ i) :
    (R * Rᵀ) * Mᵀ * (btProjLeft L U₁ σ)ᵀ = btProjRight R V₁ σ * diagonal σ := by
  let Dinv : Matrix (Fin r) (Fin r) ℝ := diagonal (fun i ↦ 1 / Real.sqrt (σ i))
  have hU₂₁ : U₂ᵀ * U₁ = 0 := by
    calc U₂ᵀ * U₁ = (U₁ᵀ * U₂)ᵀ := by rw [transpose_mul, transpose_transpose]
      _ = 0 := by rw [hU₁₂, transpose_zero]
  have hRML : Rᵀ * Mᵀ * L = V₁ * diagonal σ * U₁ᵀ + V₂ * diagonal σ₂ * U₂ᵀ := by
    calc Rᵀ * Mᵀ * L = (Lᵀ * M * R)ᵀ := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = (U₁ * diagonal σ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ)ᵀ := by rw [hSVD]
      _ = V₁ * diagonal σ * U₁ᵀ + V₂ * diagonal σ₂ * U₂ᵀ := by
          simp only [transpose_add, transpose_mul, transpose_transpose, diagonal_transpose,
            Matrix.mul_assoc]
  have hmid : (Rᵀ * Mᵀ * L) * U₁ = V₁ * diagonal σ := by
    rw [hRML, Matrix.add_mul]
    have h1 : (V₁ * diagonal σ * U₁ᵀ) * U₁ = V₁ * diagonal σ := by
      rw [Matrix.mul_assoc, hU₁, Matrix.mul_one]
    have h2 : (V₂ * diagonal σ₂ * U₂ᵀ) * U₁ = 0 := by
      rw [Matrix.mul_assoc, hU₂₁, Matrix.mul_zero]
    rw [h1, h2, add_zero]
  have hcomm : diagonal σ * Dinv = Dinv * diagonal σ := by
    rw [diag_mul_diag_inv_sqrt σ hσ, diag_inv_sqrt_mul_diag σ hσ]
  calc (R * Rᵀ) * Mᵀ * (btProjLeft L U₁ σ)ᵀ
      = R * ((Rᵀ * Mᵀ * L) * U₁) * Dinv := by
        rw [transpose_btProjLeft]
        simp only [Dinv, Matrix.mul_assoc]
    _ = R * (V₁ * diagonal σ) * Dinv := by rw [hmid]
    _ = R * V₁ * (diagonal σ * Dinv) := by simp only [Matrix.mul_assoc]
    _ = R * V₁ * (Dinv * diagonal σ) := by rw [hcomm]
    _ = btProjRight R V₁ σ * diagonal σ := by
        simp only [btProjRight_def, Dinv, Matrix.mul_assoc]

/-- Transposed left Gramian intertwining identity:
`btProjLeft L U₁ σ * M * (R * Rᵀ) = diagonal σ * (btProjRight R V₁ σ)ᵀ`. -/
theorem projLeft_mul_mass_mul_btLeftGram {N kL kR kRem r : ℕ}
    (M : Matrix (Fin N) (Fin N) ℝ) (R : Matrix (Fin N) (Fin kR) ℝ)
    (L : Matrix (Fin N) (Fin kL) ℝ) (U₁ : Matrix (Fin kL) (Fin r) ℝ)
    (V₁ : Matrix (Fin kR) (Fin r) ℝ) (σ : Fin r → ℝ)
    (U₂ : Matrix (Fin kL) (Fin kRem) ℝ) (V₂ : Matrix (Fin kR) (Fin kRem) ℝ)
    (σ₂ : Fin kRem → ℝ)
    (hSVD : Lᵀ * M * R = U₁ * diagonal σ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hU₁₂ : U₁ᵀ * U₂ = 0)
    (hσ : ∀ i : Fin r, 0 < σ i) :
    btProjLeft L U₁ σ * M * (R * Rᵀ) = diagonal σ * (btProjRight R V₁ σ)ᵀ := by
  have h := congrArg transpose
    (btLeftGram_mul_transpose_projLeft M R L U₁ V₁ σ U₂ V₂ σ₂ hSVD hU₁ hU₁₂ hσ)
  simpa only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc] using h

/-- **Right Gramian intertwining identity**:
`(L * Lᵀ) * M * btProjRight R V₁ σ = (btProjLeft L U₁ σ)ᵀ * diagonal σ`. -/
theorem btRightGram_mul_projRight {N kL kR kRem r : ℕ}
    (M : Matrix (Fin N) (Fin N) ℝ) (R : Matrix (Fin N) (Fin kR) ℝ)
    (L : Matrix (Fin N) (Fin kL) ℝ) (U₁ : Matrix (Fin kL) (Fin r) ℝ)
    (V₁ : Matrix (Fin kR) (Fin r) ℝ) (σ : Fin r → ℝ)
    (U₂ : Matrix (Fin kL) (Fin kRem) ℝ) (V₂ : Matrix (Fin kR) (Fin kRem) ℝ)
    (σ₂ : Fin kRem → ℝ)
    (hSVD : Lᵀ * M * R = U₁ * diagonal σ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ)
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₁₂ : V₁ᵀ * V₂ = 0)
    (hσ : ∀ i : Fin r, 0 < σ i) :
    (L * Lᵀ) * M * btProjRight R V₁ σ = (btProjLeft L U₁ σ)ᵀ * diagonal σ := by
  let Dinv : Matrix (Fin r) (Fin r) ℝ := diagonal (fun i ↦ 1 / Real.sqrt (σ i))
  have hV₂₁ : V₂ᵀ * V₁ = 0 := by
    calc V₂ᵀ * V₁ = (V₁ᵀ * V₂)ᵀ := by rw [transpose_mul, transpose_transpose]
      _ = 0 := by rw [hV₁₂, transpose_zero]
  have hmid : (Lᵀ * M * R) * V₁ = U₁ * diagonal σ := by
    rw [hSVD, Matrix.add_mul]
    have h1 : (U₁ * diagonal σ * V₁ᵀ) * V₁ = U₁ * diagonal σ := by
      rw [Matrix.mul_assoc, hV₁, Matrix.mul_one]
    have h2 : (U₂ * diagonal σ₂ * V₂ᵀ) * V₁ = 0 := by
      rw [Matrix.mul_assoc, hV₂₁, Matrix.mul_zero]
    rw [h1, h2, add_zero]
  have hcomm : diagonal σ * Dinv = Dinv * diagonal σ := by
    rw [diag_mul_diag_inv_sqrt σ hσ, diag_inv_sqrt_mul_diag σ hσ]
  calc (L * Lᵀ) * M * btProjRight R V₁ σ
      = L * ((Lᵀ * M * R) * V₁) * Dinv := by
        simp only [btProjRight_def, Dinv, Matrix.mul_assoc]
    _ = L * (U₁ * diagonal σ) * Dinv := by rw [hmid]
    _ = L * U₁ * (diagonal σ * Dinv) := by simp only [Matrix.mul_assoc]
    _ = L * U₁ * (Dinv * diagonal σ) := by rw [hcomm]
    _ = (btProjLeft L U₁ σ)ᵀ * diagonal σ := by
        rw [transpose_btProjLeft]
        simp only [Dinv, Matrix.mul_assoc]

/-- Transposed right Gramian intertwining identity:
`(btProjRight R V₁ σ)ᵀ * Mᵀ * (L * Lᵀ) = diagonal σ * btProjLeft L U₁ σ`. -/
theorem transpose_projRight_mul_mass_mul_btRightGram {N kL kR kRem r : ℕ}
    (M : Matrix (Fin N) (Fin N) ℝ) (R : Matrix (Fin N) (Fin kR) ℝ)
    (L : Matrix (Fin N) (Fin kL) ℝ) (U₁ : Matrix (Fin kL) (Fin r) ℝ)
    (V₁ : Matrix (Fin kR) (Fin r) ℝ) (σ : Fin r → ℝ)
    (U₂ : Matrix (Fin kL) (Fin kRem) ℝ) (V₂ : Matrix (Fin kR) (Fin kRem) ℝ)
    (σ₂ : Fin kRem → ℝ)
    (hSVD : Lᵀ * M * R = U₁ * diagonal σ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ)
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₁₂ : V₁ᵀ * V₂ = 0)
    (hσ : ∀ i : Fin r, 0 < σ i) :
    (btProjRight R V₁ σ)ᵀ * Mᵀ * (L * Lᵀ) = diagonal σ * btProjLeft L U₁ σ := by
  have h := congrArg transpose
    (btRightGram_mul_projRight M R L U₁ V₁ σ U₂ V₂ σ₂ hSVD hV₁ hV₁₂ hσ)
  simpa only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc] using h

/-- **Exact reduced controllability Lyapunov balancing identity**:
for `T₁ = btProjLeft L U₁ σ`, `T₂ = btProjRight R V₁ σ`, `K_red = btReducedStiffness T₁ K T₂`,
and `Φ_red = btReducedInput T₁ M Φ`, the reduced controllability Gramian is `diagonal σ`:
`-K_red * diagonal σ - diagonal σ * K_redᵀ + Φ_red * Φ_redᵀ = 0`. -/
theorem isGenControllabilityGramian_btReduced {N l kL kR kRem r : ℕ}
    (M K : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin N) (Fin l) ℝ)
    (R : Matrix (Fin N) (Fin kR) ℝ) (L : Matrix (Fin N) (Fin kL) ℝ)
    (U₁ : Matrix (Fin kL) (Fin r) ℝ) (V₁ : Matrix (Fin kR) (Fin r) ℝ)
    (σ : Fin r → ℝ) (U₂ : Matrix (Fin kL) (Fin kRem) ℝ)
    (V₂ : Matrix (Fin kR) (Fin kRem) ℝ) (σ₂ : Fin kRem → ℝ)
    (hP : IsGenControllabilityGramian M K Φ (R * Rᵀ))
    (hSVD : Lᵀ * M * R = U₁ * diagonal σ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hU₁₂ : U₁ᵀ * U₂ = 0)
    (hσ : ∀ i : Fin r, 0 < σ i) :
    let T₁ := btProjLeft L U₁ σ;
    let T₂ := btProjRight R V₁ σ;
    let K_red := btReducedStiffness T₁ K T₂;
    let Φ_red := btReducedInput T₁ M Φ;
    -K_red * diagonal σ - diagonal σ * K_redᵀ + Φ_red * Φ_redᵀ = 0 := by
  dsimp only
  set T₁ := btProjLeft L U₁ σ
  set T₂ := btProjRight R V₁ σ
  have h1 : (R * Rᵀ) * Mᵀ * T₁ᵀ = T₂ * diagonal σ :=
    btLeftGram_mul_transpose_projLeft M R L U₁ V₁ σ U₂ V₂ σ₂ hSVD hU₁ hU₁₂ hσ
  have h2 : T₁ * M * (R * Rᵀ) = diagonal σ * T₂ᵀ :=
    projLeft_mul_mass_mul_btLeftGram M R L U₁ V₁ σ U₂ V₂ σ₂ hSVD hU₁ hU₁₂ hσ
  have hP' : -K * (R * Rᵀ) * Mᵀ - M * (R * Rᵀ) * Kᵀ + M * Φ * Φᵀ * Mᵀ = 0 := hP
  have hproj :
      T₁ * (-K * (R * Rᵀ) * Mᵀ - M * (R * Rᵀ) * Kᵀ + M * Φ * Φᵀ * Mᵀ) * T₁ᵀ = 0 := by
    rw [hP', Matrix.mul_zero, Matrix.zero_mul]
  have ht1 : T₁ * (K * (R * Rᵀ) * Mᵀ) * T₁ᵀ = btReducedStiffness T₁ K T₂ * diagonal σ := by
    calc T₁ * (K * (R * Rᵀ) * Mᵀ) * T₁ᵀ
        = T₁ * K * ((R * Rᵀ) * Mᵀ * T₁ᵀ) := by simp only [Matrix.mul_assoc]
      _ = T₁ * K * (T₂ * diagonal σ) := by rw [h1]
      _ = btReducedStiffness T₁ K T₂ * diagonal σ := by
          simp only [btReducedStiffness_def, Matrix.mul_assoc]
  have ht2 : T₁ * (M * (R * Rᵀ) * Kᵀ) * T₁ᵀ = diagonal σ * (btReducedStiffness T₁ K T₂)ᵀ := by
    calc T₁ * (M * (R * Rᵀ) * Kᵀ) * T₁ᵀ
        = (T₁ * M * (R * Rᵀ)) * (Kᵀ * T₁ᵀ) := by simp only [Matrix.mul_assoc]
      _ = (diagonal σ * T₂ᵀ) * (Kᵀ * T₁ᵀ) := by rw [h2]
      _ = diagonal σ * (T₁ * K * T₂)ᵀ := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = diagonal σ * (btReducedStiffness T₁ K T₂)ᵀ := rfl
  have ht3 : T₁ * (M * Φ * Φᵀ * Mᵀ) * T₁ᵀ =
      btReducedInput T₁ M Φ * (btReducedInput T₁ M Φ)ᵀ := by
    simp only [btReducedInput_def, transpose_mul, Matrix.mul_assoc]
  calc -btReducedStiffness T₁ K T₂ * diagonal σ -
        diagonal σ * (btReducedStiffness T₁ K T₂)ᵀ +
        btReducedInput T₁ M Φ * (btReducedInput T₁ M Φ)ᵀ
      = -(btReducedStiffness T₁ K T₂ * diagonal σ) -
        diagonal σ * (btReducedStiffness T₁ K T₂)ᵀ +
        btReducedInput T₁ M Φ * (btReducedInput T₁ M Φ)ᵀ := by rw [Matrix.neg_mul]
    _ = T₁ * (-K * (R * Rᵀ) * Mᵀ - M * (R * Rᵀ) * Kᵀ + M * Φ * Φᵀ * Mᵀ) * T₁ᵀ := by
        rw [← ht1, ← ht2, ← ht3]
        simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.add_mul, Matrix.mul_add]
    _ = 0 := hproj

/-- **Exact reduced observability Lyapunov balancing identity**:
for `T₁ = btProjLeft L U₁ σ`, `T₂ = btProjRight R V₁ σ`, `K_red = btReducedStiffness T₁ K T₂`,
and `C_red = btReducedOutput C T₂`, the reduced observability Gramian is `diagonal σ`:
`-K_redᵀ * diagonal σ - diagonal σ * K_red + C_redᵀ * C_red = 0`. -/
theorem isGenObservabilityGramian_btReduced {N p kL kR kRem r : ℕ}
    (M K : Matrix (Fin N) (Fin N) ℝ) (C : Matrix (Fin p) (Fin N) ℝ)
    (R : Matrix (Fin N) (Fin kR) ℝ) (L : Matrix (Fin N) (Fin kL) ℝ)
    (U₁ : Matrix (Fin kL) (Fin r) ℝ) (V₁ : Matrix (Fin kR) (Fin r) ℝ)
    (σ : Fin r → ℝ) (U₂ : Matrix (Fin kL) (Fin kRem) ℝ)
    (V₂ : Matrix (Fin kR) (Fin kRem) ℝ) (σ₂ : Fin kRem → ℝ)
    (hQ : IsGenObservabilityGramian M K C (L * Lᵀ))
    (hSVD : Lᵀ * M * R = U₁ * diagonal σ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ)
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₁₂ : V₁ᵀ * V₂ = 0)
    (hσ : ∀ i : Fin r, 0 < σ i) :
    let T₁ := btProjLeft L U₁ σ;
    let T₂ := btProjRight R V₁ σ;
    let K_red := btReducedStiffness T₁ K T₂;
    let C_red := btReducedOutput C T₂;
    -K_redᵀ * diagonal σ - diagonal σ * K_red + C_redᵀ * C_red = 0 := by
  dsimp only
  set T₁ := btProjLeft L U₁ σ
  set T₂ := btProjRight R V₁ σ
  have h1 : (L * Lᵀ) * M * T₂ = T₁ᵀ * diagonal σ :=
    btRightGram_mul_projRight M R L U₁ V₁ σ U₂ V₂ σ₂ hSVD hV₁ hV₁₂ hσ
  have h2 : T₂ᵀ * Mᵀ * (L * Lᵀ) = diagonal σ * T₁ :=
    transpose_projRight_mul_mass_mul_btRightGram M R L U₁ V₁ σ U₂ V₂ σ₂ hSVD hV₁ hV₁₂ hσ
  have hQ' : -Kᵀ * (L * Lᵀ) * M - Mᵀ * (L * Lᵀ) * K + Cᵀ * C = 0 := hQ
  have hproj : T₂ᵀ * (-Kᵀ * (L * Lᵀ) * M - Mᵀ * (L * Lᵀ) * K + Cᵀ * C) * T₂ = 0 := by
    rw [hQ', Matrix.mul_zero, Matrix.zero_mul]
  have ht1 : T₂ᵀ * (Kᵀ * (L * Lᵀ) * M) * T₂ = (btReducedStiffness T₁ K T₂)ᵀ * diagonal σ := by
    calc T₂ᵀ * (Kᵀ * (L * Lᵀ) * M) * T₂
        = (T₂ᵀ * Kᵀ) * ((L * Lᵀ) * M * T₂) := by simp only [Matrix.mul_assoc]
      _ = (T₂ᵀ * Kᵀ) * (T₁ᵀ * diagonal σ) := by rw [h1]
      _ = (T₁ * K * T₂)ᵀ * diagonal σ := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = (btReducedStiffness T₁ K T₂)ᵀ * diagonal σ := rfl
  have ht2 : T₂ᵀ * (Mᵀ * (L * Lᵀ) * K) * T₂ = diagonal σ * btReducedStiffness T₁ K T₂ := by
    calc T₂ᵀ * (Mᵀ * (L * Lᵀ) * K) * T₂
        = (T₂ᵀ * Mᵀ * (L * Lᵀ)) * (K * T₂) := by simp only [Matrix.mul_assoc]
      _ = (diagonal σ * T₁) * (K * T₂) := by rw [h2]
      _ = diagonal σ * btReducedStiffness T₁ K T₂ := by
          simp only [btReducedStiffness_def, Matrix.mul_assoc]
  have ht3 : T₂ᵀ * (Cᵀ * C) * T₂ = (btReducedOutput C T₂)ᵀ * btReducedOutput C T₂ := by
    simp only [btReducedOutput_def, transpose_mul, Matrix.mul_assoc]
  calc -(btReducedStiffness T₁ K T₂)ᵀ * diagonal σ -
        diagonal σ * btReducedStiffness T₁ K T₂ +
        (btReducedOutput C T₂)ᵀ * btReducedOutput C T₂
      = -((btReducedStiffness T₁ K T₂)ᵀ * diagonal σ) -
        diagonal σ * btReducedStiffness T₁ K T₂ +
        (btReducedOutput C T₂)ᵀ * btReducedOutput C T₂ := by rw [Matrix.neg_mul]
    _ = T₂ᵀ * (-Kᵀ * (L * Lᵀ) * M - Mᵀ * (L * Lᵀ) * K + Cᵀ * C) * T₂ := by
        rw [← ht1, ← ht2, ← ht3]
        simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.add_mul, Matrix.mul_add]
    _ = 0 := hproj

private lemma isAccretive_diagSqrt_conj_of_lyapunov {p r : ℕ}
    (K_red : Matrix (Fin r) (Fin r) ℝ) (C_red : Matrix (Fin p) (Fin r) ℝ)
    (σ : Fin r → ℝ) (hσ : ∀ i : Fin r, 0 < σ i)
    (hobs : -K_redᵀ * diagonal σ - diagonal σ * K_red + C_redᵀ * C_red = 0) :
    let D := diagonal (fun i ↦ Real.sqrt (σ i));
    let Dinv := diagonal (fun i ↦ 1 / Real.sqrt (σ i));
    (D * K_red * Dinv).IsAccretive ∧
      ((D * K_red * Dinv).map Complex.ofReal).IsAccretive := by
  dsimp only
  set D : Matrix (Fin r) (Fin r) ℝ := diagonal (fun i ↦ Real.sqrt (σ i))
  set Dinv : Matrix (Fin r) (Fin r) ℝ := diagonal (fun i ↦ 1 / Real.sqrt (σ i))
  set K_tilde : Matrix (Fin r) (Fin r) ℝ := D * K_red * Dinv
  have hDinv_diag : Dinv * diagonal σ = D := diag_inv_sqrt_mul_diag σ hσ
  have hdiag_Dinv : diagonal σ * Dinv = D := diag_mul_diag_inv_sqrt σ hσ
  have hlyap : diagonal σ * K_red + K_redᵀ * diagonal σ = C_redᵀ * C_red := by
    have h1 : -K_redᵀ * diagonal σ - diagonal σ * K_red = -(C_redᵀ * C_red) :=
      eq_neg_of_add_eq_zero_left hobs
    calc diagonal σ * K_red + K_redᵀ * diagonal σ
        = -(-K_redᵀ * diagonal σ - diagonal σ * K_red) := by
          rw [sub_eq_add_neg, neg_add, Matrix.neg_mul, neg_neg, neg_neg, add_comm]
      _ = -(-(C_redᵀ * C_red)) := by rw [h1]
      _ = C_redᵀ * C_red := neg_neg _
  have hsymm : K_tilde + K_tildeᵀ = (C_red * Dinv)ᵀ * (C_red * Dinv) := by
    calc K_tilde + K_tildeᵀ
        = D * K_red * Dinv + Dinv * K_redᵀ * D := by
          dsimp only [K_tilde, D, Dinv]
          rw [transpose_mul, transpose_mul, diagonal_transpose, diagonal_transpose,
            Matrix.mul_assoc, Matrix.mul_assoc]
      _ = (Dinv * diagonal σ) * K_red * Dinv + Dinv * K_redᵀ * (diagonal σ * Dinv) := by
          rw [hDinv_diag, hdiag_Dinv]
      _ = Dinv * (diagonal σ * K_red + K_redᵀ * diagonal σ) * Dinv := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = Dinv * (C_redᵀ * C_red) * Dinv := by rw [hlyap]
      _ = (C_red * Dinv)ᵀ * (C_red * Dinv) := by
          dsimp only [Dinv]
          rw [transpose_mul, diagonal_transpose]
          simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [isAccretive_real_iff_dotProduct]
    intro v
    have hquad : v ⬝ᵥ (K_tilde *ᵥ v) =
        (1 / 2 : ℝ) * ((C_red * Dinv) *ᵥ v ⬝ᵥ (C_red * Dinv) *ᵥ v) := by
      have hsymm_v : v ⬝ᵥ ((K_tilde + K_tildeᵀ) *ᵥ v) = 2 * (v ⬝ᵥ (K_tilde *ᵥ v)) := by
        rw [add_mulVec, dotProduct_add, dotProduct_mulVec, dotProduct_mulVec, vecMul_transpose,
          dotProduct_comm (K_tilde *ᵥ v) v, dotProduct_mulVec]
        ring
      have hgram_v : v ⬝ᵥ (((C_red * Dinv)ᵀ * (C_red * Dinv)) *ᵥ v) =
          (C_red * Dinv) *ᵥ v ⬝ᵥ (C_red * Dinv) *ᵥ v := by
        rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      rw [← hsymm, hsymm_v] at hgram_v
      linarith
    rw [hquad]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
  · rw [isAccretive_iff_dotProduct]
    intro v
    let M_C : Matrix (Fin p) (Fin r) ℂ := (C_red * Dinv).map Complex.ofReal
    let K_C : Matrix (Fin r) (Fin r) ℂ := K_tilde.map Complex.ofReal
    have hMC_eq : M_Cᴴ * M_C = (K_tilde + K_tildeᵀ).map Complex.ofReal := by
      rw [hsymm]
      ext i j
      simp only [M_C, Matrix.mul_apply, conjTranspose_apply, map_apply, transpose_apply,
        Complex.star_def, Complex.ofReal_sum, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      simp only [map_sum, map_mul, Complex.conj_ofReal]
    have hadd : K_C + K_Cᴴ = (K_tilde + K_tildeᵀ).map Complex.ofReal := by
      ext i j
      simp [K_C, Complex.conj_ofReal]
    have hquad : star v ⬝ᵥ (K_C *ᵥ v) + star (star v ⬝ᵥ (K_C *ᵥ v)) =
        star (M_C *ᵥ v) ⬝ᵥ (M_C *ᵥ v) := by
      calc star v ⬝ᵥ (K_C *ᵥ v) + star (star v ⬝ᵥ (K_C *ᵥ v))
          = star v ⬝ᵥ (K_C *ᵥ v) + star (K_C *ᵥ v) ⬝ᵥ v := by
            rw [star_dotProduct, dotProduct_comm]
            simp
        _ = (star v ᵥ* K_C) ⬝ᵥ v + (star v ᵥ* K_Cᴴ) ⬝ᵥ v := by
            rw [dotProduct_mulVec, star_mulVec]
        _ = star v ⬝ᵥ ((K_C + K_Cᴴ) *ᵥ v) := by
            rw [add_mulVec, dotProduct_add, dotProduct_mulVec, dotProduct_mulVec]
        _ = star v ⬝ᵥ ((M_Cᴴ * M_C) *ᵥ v) := by rw [hadd, ← hMC_eq]
        _ = (star v ᵥ* M_Cᴴ) ⬝ᵥ (M_C *ᵥ v) := by rw [← mulVec_mulVec, dotProduct_mulVec]
        _ = star (M_C *ᵥ v) ⬝ᵥ (M_C *ᵥ v) := by rw [star_mulVec]
    have hre : 2 * RCLike.re (star v ⬝ᵥ (K_C *ᵥ v)) =
        ∑ i : Fin p, Complex.normSq ((M_C *ᵥ v) i) := by
      have h1 := congrArg Complex.re hquad
      have hre_add : (star v ⬝ᵥ (K_C *ᵥ v) + star (star v ⬝ᵥ (K_C *ᵥ v))).re =
          2 * (star v ⬝ᵥ (K_C *ᵥ v)).re := by
        simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
        ring
      have hre_norm : (star (M_C *ᵥ v) ⬝ᵥ (M_C *ᵥ v)).re =
          ∑ i : Fin p, Complex.normSq ((M_C *ᵥ v) i) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def]
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
      rw [hre_add, hre_norm] at h1
      exact h1
    have hnonneg : 0 ≤ 2 * RCLike.re (star v ⬝ᵥ (K_C *ᵥ v)) := by
      rw [hre]
      exact Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _
    linarith

/-- **Eigenvalue real-part nonnegativity (`mulVec` form)**: for any complex eigenvalue `μ` of
`K_red.map Complex.ofReal` (`(K_red.map Complex.ofReal) *ᵥ v = μ • v` with `v ≠ 0`),
we have `0 ≤ μ.re`. -/
theorem re_eigenvalue_nonneg_of_btReduced {N p kL kR kRem r : ℕ}
    (M K : Matrix (Fin N) (Fin N) ℝ) (C : Matrix (Fin p) (Fin N) ℝ)
    (R : Matrix (Fin N) (Fin kR) ℝ) (L : Matrix (Fin N) (Fin kL) ℝ)
    (U₁ : Matrix (Fin kL) (Fin r) ℝ) (V₁ : Matrix (Fin kR) (Fin r) ℝ)
    (σ : Fin r → ℝ) (U₂ : Matrix (Fin kL) (Fin kRem) ℝ)
    (V₂ : Matrix (Fin kR) (Fin kRem) ℝ) (σ₂ : Fin kRem → ℝ)
    (hQ : IsGenObservabilityGramian M K C (L * Lᵀ))
    (hSVD : Lᵀ * M * R = U₁ * diagonal σ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ)
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₁₂ : V₁ᵀ * V₂ = 0)
    (hσ : ∀ i : Fin r, 0 < σ i)
    {μ : ℂ} {v : Fin r → ℂ} (hv : v ≠ 0)
    (hKv : (btReducedStiffness (btProjLeft L U₁ σ) K (btProjRight R V₁ σ)).map
      Complex.ofReal *ᵥ v = μ • v) :
    0 ≤ μ.re := by
  set T₁ := btProjLeft L U₁ σ
  set T₂ := btProjRight R V₁ σ
  set K_red := btReducedStiffness T₁ K T₂
  set C_red := btReducedOutput C T₂
  have hobs : -K_redᵀ * diagonal σ - diagonal σ * K_red + C_redᵀ * C_red = 0 :=
    isGenObservabilityGramian_btReduced M K C R L U₁ V₁ σ U₂ V₂ σ₂ hQ hSVD hV₁ hV₁₂ hσ
  have hacc := (isAccretive_diagSqrt_conj_of_lyapunov K_red C_red σ hσ hobs).2
  let D : Matrix (Fin r) (Fin r) ℝ := diagonal (fun i ↦ Real.sqrt (σ i))
  let Dinv : Matrix (Fin r) (Fin r) ℝ := diagonal (fun i ↦ 1 / Real.sqrt (σ i))
  let DC : Matrix (Fin r) (Fin r) ℂ := D.map Complex.ofReal
  let DinvC : Matrix (Fin r) (Fin r) ℂ := Dinv.map Complex.ofReal
  have hDinvD : DinvC * DC = 1 := by
    ext i j
    have h := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ ↦ (M i j : ℂ))
      (diag_inv_sqrt_mul_diag_sqrt σ hσ)
    dsimp only [DC, DinvC, D, Dinv]
    simpa only [Matrix.mul_apply, map_apply, Matrix.one_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, apply_ite, Complex.ofReal_one, Complex.ofReal_zero] using h
  let w : Fin r → ℂ := DC *ᵥ v
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have hv0 : v = 0 := by
      calc v = (1 : Matrix (Fin r) (Fin r) ℂ) *ᵥ v := (one_mulVec v).symm
        _ = (DinvC * DC) *ᵥ v := by rw [hDinvD]
        _ = DinvC *ᵥ w := (mulVec_mulVec v DinvC DC).symm
        _ = 0 := by rw [hw0, mulVec_zero]
    exact hv hv0
  have htilde_eq : (D * K_red * Dinv).map Complex.ofReal =
      DC * K_red.map Complex.ofReal * DinvC := by
    ext i j
    simp [DC, DinvC, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  have hKw : (D * K_red * Dinv).map Complex.ofReal *ᵥ w = μ • w := by
    calc (D * K_red * Dinv).map Complex.ofReal *ᵥ w
        = (DC * K_red.map Complex.ofReal * DinvC) *ᵥ (DC *ᵥ v) := by rw [htilde_eq]
      _ = DC *ᵥ (K_red.map Complex.ofReal *ᵥ ((DinvC * DC) *ᵥ v)) := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = DC *ᵥ (K_red.map Complex.ofReal *ᵥ v) := by rw [hDinvD, one_mulVec]
      _ = DC *ᵥ (μ • v) := by rw [hKv]
      _ = μ • w := mulVec_smul DC μ v
  exact isAccretive_iff_forall_mem_numericalRange.mp hacc μ
    (mem_numericalRange_of_mulVec_eq_smul hKw hw_ne)

/-- **Eigenvalue real-part nonnegativity (`HasEigenvalue` form)**: every complex eigenvalue `μ` of
`Matrix.toLin' (K_red.map Complex.ofReal)` satisfies `0 ≤ μ.re`. -/
theorem re_hasEigenvalue_nonneg_of_btReduced {N p kL kR kRem r : ℕ}
    (M K : Matrix (Fin N) (Fin N) ℝ) (C : Matrix (Fin p) (Fin N) ℝ)
    (R : Matrix (Fin N) (Fin kR) ℝ) (L : Matrix (Fin N) (Fin kL) ℝ)
    (U₁ : Matrix (Fin kL) (Fin r) ℝ) (V₁ : Matrix (Fin kR) (Fin r) ℝ)
    (σ : Fin r → ℝ) (U₂ : Matrix (Fin kL) (Fin kRem) ℝ)
    (V₂ : Matrix (Fin kR) (Fin kRem) ℝ) (σ₂ : Fin kRem → ℝ)
    (hQ : IsGenObservabilityGramian M K C (L * Lᵀ))
    (hSVD : Lᵀ * M * R = U₁ * diagonal σ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ)
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₁₂ : V₁ᵀ * V₂ = 0)
    (hσ : ∀ i : Fin r, 0 < σ i)
    {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' ((btReducedStiffness (btProjLeft L U₁ σ) K
        (btProjRight R V₁ σ)).map Complex.ofReal)) μ) :
    0 ≤ μ.re := by
  obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
  exact re_eigenvalue_nonneg_of_btReduced M K C R L U₁ V₁ σ U₂ V₂ σ₂ hQ hSVD hV₁ hV₁₂ hσ
    hv_ne (Module.End.mem_eigenspace_iff.mp hv_eig)

private lemma matrix_isUnit_of_mul_eq_one {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (A B : Matrix n n R) (h : A * B = 1) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr
    (isUnit_iff_exists_inv.mpr ⟨B.det, by rw [← det_mul, h, det_one]⟩)

/-- **Unconditional Crank–Nicolson / resolvent nonsingularity**: for any `c ≥ 0` (such as
`c = δ_t / 2` in the Crank–Nicolson time-stepping scheme),
`(1 + c • K_red : Matrix (Fin r) (Fin r) ℝ)` is a unit (`IsUnit`). -/
theorem isUnit_one_add_smul_btReducedStiffness {N p kL kR kRem r : ℕ}
    (M K : Matrix (Fin N) (Fin N) ℝ) (C : Matrix (Fin p) (Fin N) ℝ)
    (R : Matrix (Fin N) (Fin kR) ℝ) (L : Matrix (Fin N) (Fin kL) ℝ)
    (U₁ : Matrix (Fin kL) (Fin r) ℝ) (V₁ : Matrix (Fin kR) (Fin r) ℝ)
    (σ : Fin r → ℝ) (U₂ : Matrix (Fin kL) (Fin kRem) ℝ)
    (V₂ : Matrix (Fin kR) (Fin kRem) ℝ) (σ₂ : Fin kRem → ℝ)
    (hQ : IsGenObservabilityGramian M K C (L * Lᵀ))
    (hSVD : Lᵀ * M * R = U₁ * diagonal σ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ)
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₁₂ : V₁ᵀ * V₂ = 0)
    (hσ : ∀ i : Fin r, 0 < σ i)
    {c : ℝ} (hc : 0 ≤ c) :
    IsUnit (1 + c • btReducedStiffness (btProjLeft L U₁ σ) K (btProjRight R V₁ σ)) := by
  set T₁ := btProjLeft L U₁ σ
  set T₂ := btProjRight R V₁ σ
  set K_red := btReducedStiffness T₁ K T₂
  set C_red := btReducedOutput C T₂
  have hobs : -K_redᵀ * diagonal σ - diagonal σ * K_red + C_redᵀ * C_red = 0 :=
    isGenObservabilityGramian_btReduced M K C R L U₁ V₁ σ U₂ V₂ σ₂ hQ hSVD hV₁ hV₁₂ hσ
  have hacc := (isAccretive_diagSqrt_conj_of_lyapunov K_red C_red σ hσ hobs).1
  let D : Matrix (Fin r) (Fin r) ℝ := diagonal (fun i ↦ Real.sqrt (σ i))
  let Dinv : Matrix (Fin r) (Fin r) ℝ := diagonal (fun i ↦ 1 / Real.sqrt (σ i))
  have hDDinv : D * Dinv = 1 := diag_sqrt_mul_diag_inv_sqrt σ hσ
  have hDinvD : Dinv * D = 1 := diag_inv_sqrt_mul_diag_sqrt σ hσ
  have hU_tilde : IsUnit (1 + c • (D * K_red * Dinv)) :=
    (isStrictlyAccretive_one_add_smul hc hacc).isUnit
  have hU_D : IsUnit D := matrix_isUnit_of_mul_eq_one D Dinv hDDinv
  have hU_Dinv : IsUnit Dinv := matrix_isUnit_of_mul_eq_one Dinv D hDinvD
  have hconj : 1 + c • K_red = Dinv * (1 + c • (D * K_red * Dinv)) * D := by
    calc 1 + c • K_red
        = Dinv * D + c • ((Dinv * D) * K_red * (Dinv * D)) := by
          rw [hDinvD, Matrix.one_mul, Matrix.mul_one]
      _ = Dinv * (1 + c • (D * K_red * Dinv)) * D := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, Matrix.mul_assoc]
  rw [hconj]
  exact (hU_Dinv.mul hU_tilde).mul hU_D

/-- **Full Crank–Nicolson system matrix invertibility**: for any `c ≥ 0`,
`M_red + c • K_red` is a unit (`IsUnit`). -/
theorem isUnit_btReducedMass_add_smul_btReducedStiffness {N p kL kR kRem r : ℕ}
    (M K : Matrix (Fin N) (Fin N) ℝ) (C : Matrix (Fin p) (Fin N) ℝ)
    (R : Matrix (Fin N) (Fin kR) ℝ) (L : Matrix (Fin N) (Fin kL) ℝ)
    (U₁ : Matrix (Fin kL) (Fin r) ℝ) (V₁ : Matrix (Fin kR) (Fin r) ℝ)
    (σ : Fin r → ℝ) (U₂ : Matrix (Fin kL) (Fin kRem) ℝ)
    (V₂ : Matrix (Fin kR) (Fin kRem) ℝ) (σ₂ : Fin kRem → ℝ)
    (hQ : IsGenObservabilityGramian M K C (L * Lᵀ))
    (hSVD : Lᵀ * M * R = U₁ * diagonal σ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hV₁ : V₁ᵀ * V₁ = 1)
    (hU₁₂ : U₁ᵀ * U₂ = 0) (hV₁₂ : V₁ᵀ * V₂ = 0)
    (hσ : ∀ i : Fin r, 0 < σ i)
    {c : ℝ} (hc : 0 ≤ c) :
    IsUnit (btReducedMass (btProjLeft L U₁ σ) M (btProjRight R V₁ σ) +
      c • btReducedStiffness (btProjLeft L U₁ σ) K (btProjRight R V₁ σ)) := by
  rw [btReducedMass_def, btReducedMass_eq_one M R L U₁ V₁ σ U₂ V₂ σ₂ hSVD hU₁ hV₁ hU₁₂ hσ]
  exact isUnit_one_add_smul_btReducedStiffness M K C R L U₁ V₁ σ U₂ V₂ σ₂ hQ hSVD hV₁ hV₁₂ hσ hc

namespace GenBalancedTruncation

/-- Reduced mass normalization `bt.reducedMass = 1` for a bundled `GenBalancedTruncation`. -/
theorem reducedMass_eq_one {N l p r : ℕ} (bt : GenBalancedTruncation N l p r) :
    bt.reducedMass = 1 :=
  btReducedMass_eq_one bt.M bt.R bt.L bt.U₁ bt.V₁ bt.σ bt.U₂ bt.V₂ bt.σ₂
    bt.svd_eq bt.transpose_mul_U₁ bt.transpose_mul_V₁ bt.transpose_mul_U₁_U₂ bt.σ_pos

/-- Reduced controllability Lyapunov identity for a bundled `GenBalancedTruncation`. -/
theorem isGenControllabilityGramian {N l p r : ℕ} (bt : GenBalancedTruncation N l p r) :
    -bt.reducedStiffness * diagonal bt.σ - diagonal bt.σ * bt.reducedStiffnessᵀ +
      bt.reducedInput * bt.reducedInputᵀ = 0 :=
  isGenControllabilityGramian_btReduced bt.M bt.K bt.Φ bt.R bt.L bt.U₁ bt.V₁ bt.σ
    bt.U₂ bt.V₂ bt.σ₂ bt.controllability_gramian bt.svd_eq bt.transpose_mul_U₁
    bt.transpose_mul_U₁_U₂ bt.σ_pos

/-- Reduced observability Lyapunov identity for a bundled `GenBalancedTruncation`. -/
theorem isGenObservabilityGramian {N l p r : ℕ} (bt : GenBalancedTruncation N l p r) :
    -bt.reducedStiffnessᵀ * diagonal bt.σ - diagonal bt.σ * bt.reducedStiffness +
      bt.reducedOutputᵀ * bt.reducedOutput = 0 :=
  isGenObservabilityGramian_btReduced bt.M bt.K bt.C bt.R bt.L bt.U₁ bt.V₁ bt.σ
    bt.U₂ bt.V₂ bt.σ₂ bt.observability_gramian bt.svd_eq bt.transpose_mul_V₁
    bt.transpose_mul_V₁_V₂ bt.σ_pos

/-- Unconditional Crank–Nicolson invertibility `IsUnit (bt.reducedMass + c • bt.reducedStiffness)`
for all `c ≥ 0` on a bundled `GenBalancedTruncation`. -/
theorem isUnit_reducedMass_add_smul_reducedStiffness {N l p r : ℕ}
    (bt : GenBalancedTruncation N l p r) {c : ℝ} (hc : 0 ≤ c) :
    IsUnit (bt.reducedMass + c • bt.reducedStiffness) :=
  isUnit_btReducedMass_add_smul_btReducedStiffness bt.M bt.K bt.C bt.R bt.L bt.U₁ bt.V₁ bt.σ
    bt.U₂ bt.V₂ bt.σ₂ bt.observability_gramian bt.svd_eq bt.transpose_mul_U₁
    bt.transpose_mul_V₁ bt.transpose_mul_U₁_U₂ bt.transpose_mul_V₁_V₂ bt.σ_pos hc

end GenBalancedTruncation

end CoreTheorems

/-! ### 4. Full-Order Balanced Realization Equivalence (`r = N`) -/

section FullOrderEquivalence

private lemma matrix_mul_comm_of_eq_one {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {A B : Matrix n n R} (h : A * B = 1) : B * A = 1 := by
  have hdet : IsUnit A.det :=
    isUnit_iff_exists_inv.mpr ⟨B.det, by rw [← det_mul, h, det_one]⟩
  calc B * A = (A⁻¹ * A) * (B * A) := by rw [nonsing_inv_mul A hdet, Matrix.one_mul]
    _ = A⁻¹ * (A * B) * A := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h, Matrix.mul_one, nonsing_inv_mul A hdet]

/-- When `r = N` and `∀ i : Fin N, 0 < σ i`, the right and left projections satisfy
`T₂ * T₁ * M = 1`. -/
theorem btProjRight_mul_btProjLeft_mul_mass {N kL kR kRem : ℕ}
    (M : Matrix (Fin N) (Fin N) ℝ) (R : Matrix (Fin N) (Fin kR) ℝ)
    (L : Matrix (Fin N) (Fin kL) ℝ) (U₁ : Matrix (Fin kL) (Fin N) ℝ)
    (V₁ : Matrix (Fin kR) (Fin N) ℝ) (σ : Fin N → ℝ)
    (U₂ : Matrix (Fin kL) (Fin kRem) ℝ) (V₂ : Matrix (Fin kR) (Fin kRem) ℝ)
    (σ₂ : Fin kRem → ℝ)
    (hSVD : Lᵀ * M * R = U₁ * diagonal σ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hV₁ : V₁ᵀ * V₁ = 1)
    (hU₁₂ : U₁ᵀ * U₂ = 0)
    (hσ : ∀ i : Fin N, 0 < σ i) :
    btProjRight R V₁ σ * btProjLeft L U₁ σ * M = 1 := by
  have h1 : (btProjLeft L U₁ σ * M) * btProjRight R V₁ σ = 1 :=
    btReducedMass_eq_one M R L U₁ V₁ σ U₂ V₂ σ₂ hSVD hU₁ hV₁ hU₁₂ hσ
  simpa only [Matrix.mul_assoc] using matrix_mul_comm_of_eq_one h1

/-- When `r = N` and `∀ i : Fin N, 0 < σ i`, we have `M * T₂ * T₁ = 1`. -/
theorem mass_mul_btProjRight_mul_btProjLeft {N kL kR kRem : ℕ}
    (M : Matrix (Fin N) (Fin N) ℝ) (R : Matrix (Fin N) (Fin kR) ℝ)
    (L : Matrix (Fin N) (Fin kL) ℝ) (U₁ : Matrix (Fin kL) (Fin N) ℝ)
    (V₁ : Matrix (Fin kR) (Fin N) ℝ) (σ : Fin N → ℝ)
    (U₂ : Matrix (Fin kL) (Fin kRem) ℝ) (V₂ : Matrix (Fin kR) (Fin kRem) ℝ)
    (σ₂ : Fin kRem → ℝ)
    (hSVD : Lᵀ * M * R = U₁ * diagonal σ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hV₁ : V₁ᵀ * V₁ = 1)
    (hU₁₂ : U₁ᵀ * U₂ = 0)
    (hσ : ∀ i : Fin N, 0 < σ i) :
    M * btProjRight R V₁ σ * btProjLeft L U₁ σ = 1 := by
  have h1 : btProjLeft L U₁ σ * (M * btProjRight R V₁ σ) = 1 := by
    rw [← Matrix.mul_assoc]
    exact btReducedMass_eq_one M R L U₁ V₁ σ U₂ V₂ σ₂ hSVD hU₁ hV₁ hU₁₂ hσ
  simpa only [Matrix.mul_assoc] using matrix_mul_comm_of_eq_one h1

private lemma fullOrder_biorthogonal_identities {N kL kR kRem : ℕ}
    (M : Matrix (Fin N) (Fin N) ℝ) (R : Matrix (Fin N) (Fin kR) ℝ)
    (L : Matrix (Fin N) (Fin kL) ℝ) (U₁ : Matrix (Fin kL) (Fin N) ℝ)
    (V₁ : Matrix (Fin kR) (Fin N) ℝ) (σ : Fin N → ℝ)
    (U₂ : Matrix (Fin kL) (Fin kRem) ℝ) (V₂ : Matrix (Fin kR) (Fin kRem) ℝ)
    (σ₂ : Fin kRem → ℝ)
    (hSVD : Lᵀ * M * R = U₁ * diagonal σ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hV₁ : V₁ᵀ * V₁ = 1)
    (hU₁₂ : U₁ᵀ * U₂ = 0)
    (hσ : ∀ i : Fin N, 0 < σ i) :
    btProjLeft L U₁ σ * M * btProjRight R V₁ σ = 1 ∧
      btProjRight R V₁ σ * btProjLeft L U₁ σ * M = 1 ∧
      M * btProjRight R V₁ σ * btProjLeft L U₁ σ = 1 :=
  ⟨btReducedMass_eq_one M R L U₁ V₁ σ U₂ V₂ σ₂ hSVD hU₁ hV₁ hU₁₂ hσ,
   btProjRight_mul_btProjLeft_mul_mass M R L U₁ V₁ σ U₂ V₂ σ₂ hSVD hU₁ hV₁ hU₁₂ hσ,
   mass_mul_btProjRight_mul_btProjLeft M R L U₁ V₁ σ U₂ V₂ σ₂ hSVD hU₁ hV₁ hU₁₂ hσ⟩

/-- Full-order state-space similarity between `(M, K, Φ, C)` and `(-K_bal, Φ_bal, C_bal)` when
`r = N`: `T₁` and `T₂` are units with `T₂⁻¹ = T₁ * M`, `-M⁻¹ * K = T₂ * (-K_bal) * T₂⁻¹`,
`T₂ * Φ_bal = Φ`, and `C_bal * T₂⁻¹ = C`. -/
theorem btBalanced_state_similarity {N l p kL kR kRem : ℕ}
    (M K : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin N) (Fin l) ℝ)
    (C : Matrix (Fin p) (Fin N) ℝ) (R : Matrix (Fin N) (Fin kR) ℝ)
    (L : Matrix (Fin N) (Fin kL) ℝ) (U₁ : Matrix (Fin kL) (Fin N) ℝ)
    (V₁ : Matrix (Fin kR) (Fin N) ℝ) (σ : Fin N → ℝ)
    (U₂ : Matrix (Fin kL) (Fin kRem) ℝ) (V₂ : Matrix (Fin kR) (Fin kRem) ℝ)
    (σ₂ : Fin kRem → ℝ)
    (hSVD : Lᵀ * M * R = U₁ * diagonal σ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hV₁ : V₁ᵀ * V₁ = 1)
    (hU₁₂ : U₁ᵀ * U₂ = 0)
    (hσ : ∀ i : Fin N, 0 < σ i) :
    let T₁ := btProjLeft L U₁ σ;
    let T₂ := btProjRight R V₁ σ;
    let K_bal := btReducedStiffness T₁ K T₂;
    let Φ_bal := btReducedInput T₁ M Φ;
    let C_bal := btReducedOutput C T₂;
    IsUnit T₁ ∧ IsUnit T₂ ∧ IsUnit M ∧
      T₂⁻¹ = T₁ * M ∧
      -M⁻¹ * K = T₂ * (-K_bal) * T₂⁻¹ ∧
      T₂ * Φ_bal = Φ ∧
      C_bal * T₂⁻¹ = C := by
  dsimp only
  obtain ⟨h123, h213, h321⟩ :=
    fullOrder_biorthogonal_identities M R L U₁ V₁ σ U₂ V₂ σ₂ hSVD hU₁ hV₁ hU₁₂ hσ
  let T₁ := btProjLeft L U₁ σ
  let T₂ := btProjRight R V₁ σ
  have hU_T₁ : IsUnit T₁ :=
    matrix_isUnit_of_mul_eq_one T₁ (M * T₂) (by simpa only [Matrix.mul_assoc] using h123)
  have hU_T₂ : IsUnit T₂ :=
    matrix_isUnit_of_mul_eq_one T₂ (T₁ * M) (by simpa only [Matrix.mul_assoc] using h213)
  have hU_M : IsUnit M :=
    matrix_isUnit_of_mul_eq_one M (T₂ * T₁) (by simpa only [Matrix.mul_assoc] using h321)
  have hT₂_inv : T₂⁻¹ = T₁ * M :=
    Matrix.inv_eq_right_inv (by simpa only [Matrix.mul_assoc] using h213)
  have hM_inv : M⁻¹ = T₂ * T₁ :=
    Matrix.inv_eq_right_inv (by simpa only [Matrix.mul_assoc] using h321)
  refine ⟨hU_T₁, hU_T₂, hU_M, hT₂_inv, ?_, ?_, ?_⟩
  · calc -M⁻¹ * K
        = -(T₂ * T₁) * K * (T₂ * T₁ * M) := by rw [hM_inv, h213, Matrix.mul_one]
      _ = T₂ * (-btReducedStiffness T₁ K T₂) * (T₁ * M) := by
          simp only [btReducedStiffness_def, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = T₂ * (-btReducedStiffness T₁ K T₂) * T₂⁻¹ := by rw [hT₂_inv]
  · calc T₂ * btReducedInput T₁ M Φ
        = (T₂ * T₁ * M) * Φ := by simp only [btReducedInput_def, Matrix.mul_assoc]
      _ = Φ := by rw [h213, Matrix.one_mul]
  · calc btReducedOutput C T₂ * T₂⁻¹
        = C * (T₂ * T₁ * M) := by
          rw [hT₂_inv]
          simp only [btReducedOutput_def, Matrix.mul_assoc]
      _ = C := by rw [h213, Matrix.mul_one]

/-- **Full-order transfer function equivalence**: when `r = N` and `∀ i : Fin N, 0 < σ i`, the
descriptor transfer function of `(M, K, Φ, C)` equals the standard LTI transfer function of
`(-K_bal, Φ_bal, C_bal)` at every scalar `s : ℝ`. -/
theorem btBalanced_transferFunction_eq {N l p kL kR kRem : ℕ}
    (M K : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin N) (Fin l) ℝ)
    (C : Matrix (Fin p) (Fin N) ℝ) (R : Matrix (Fin N) (Fin kR) ℝ)
    (L : Matrix (Fin N) (Fin kL) ℝ) (U₁ : Matrix (Fin kL) (Fin N) ℝ)
    (V₁ : Matrix (Fin kR) (Fin N) ℝ) (σ : Fin N → ℝ)
    (U₂ : Matrix (Fin kL) (Fin kRem) ℝ) (V₂ : Matrix (Fin kR) (Fin kRem) ℝ)
    (σ₂ : Fin kRem → ℝ)
    (hSVD : Lᵀ * M * R = U₁ * diagonal σ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hV₁ : V₁ᵀ * V₁ = 1)
    (hU₁₂ : U₁ᵀ * U₂ = 0)
    (hσ : ∀ i : Fin N, 0 < σ i) (s : ℝ) :
    let T₁ := btProjLeft L U₁ σ;
    let T₂ := btProjRight R V₁ σ;
    let K_bal := btReducedStiffness T₁ K T₂;
    let Φ_bal := btReducedInput T₁ M Φ;
    let C_bal := btReducedOutput C T₂;
    pencilTransfer M (-K) (M * Φ) C s = pencilTransfer 1 (-K_bal) Φ_bal C_bal s := by
  dsimp only
  obtain ⟨h123, h213, h321⟩ :=
    fullOrder_biorthogonal_identities M R L U₁ V₁ σ U₂ V₂ σ₂ hSVD hU₁ hV₁ hU₁₂ hσ
  let T₁ := btProjLeft L U₁ σ
  let T₂ := btProjRight R V₁ σ
  have hU_T₁ : IsUnit T₁.det :=
    (isUnit_iff_isUnit_det T₁).mp
      (matrix_isUnit_of_mul_eq_one T₁ (M * T₂) (by simpa only [Matrix.mul_assoc] using h123))
  have hU_T₂ : IsUnit T₂.det :=
    (isUnit_iff_isUnit_det T₂).mp
      (matrix_isUnit_of_mul_eq_one T₂ (T₁ * M) (by simpa only [Matrix.mul_assoc] using h213))
  let X : Matrix (Fin N) (Fin N) ℝ := s • M - (-K)
  have hX_eq : s • (1 : Matrix (Fin N) (Fin N) ℝ) - (-btReducedStiffness T₁ K T₂) =
      T₁ * X * T₂ := by
    calc s • (1 : Matrix (Fin N) (Fin N) ℝ) - (-btReducedStiffness T₁ K T₂)
        = s • (T₁ * M * T₂) + T₁ * K * T₂ := by
          rw [h123, sub_neg_eq_add, btReducedStiffness_def]
      _ = T₁ * (s • M + K) * T₂ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.mul_assoc]
      _ = T₁ * X * T₂ := by simp only [X, sub_neg_eq_add]
  have hinv : (T₁ * X * T₂)⁻¹ = (T₁ * M) * X⁻¹ * (M * T₂) := by
    by_cases hX : IsUnit X.det
    · refine Matrix.inv_eq_right_inv ?_
      calc (T₁ * X * T₂) * ((T₁ * M) * X⁻¹ * (M * T₂))
          = T₁ * X * ((T₂ * T₁ * M) * X⁻¹) * (M * T₂) := by simp only [Matrix.mul_assoc]
        _ = (T₁ * (X * X⁻¹)) * (M * T₂) := by
            rw [h213, Matrix.one_mul]
            simp only [Matrix.mul_assoc]
        _ = (T₁ * M) * T₂ := by rw [Matrix.mul_nonsing_inv X hX, Matrix.mul_one, Matrix.mul_assoc]
        _ = 1 := h123
    · have hnot : ¬ IsUnit (T₁ * X * T₂).det := by
        rw [det_mul, det_mul]
        intro hprod
        have h1 : IsUnit (T₁.det * X.det) := isUnit_of_mul_isUnit_left hprod
        exact hX (isUnit_of_mul_isUnit_right h1)
      rw [nonsing_inv_apply_not_isUnit _ hnot, nonsing_inv_apply_not_isUnit _ hX,
        Matrix.mul_zero, Matrix.zero_mul]
  rw [pencilTransfer_def, pencilTransfer_def, hX_eq, hinv]
  calc C * X⁻¹ * (M * Φ)
      = C * (T₂ * T₁ * M) * X⁻¹ * (M * T₂ * T₁) * (M * Φ) := by
        rw [h213, h321, Matrix.mul_one, Matrix.mul_one]
    _ = btReducedOutput C T₂ * ((T₁ * M) * X⁻¹ * (M * T₂)) * btReducedInput T₁ M Φ := by
        simp only [btReducedOutput_def, btReducedInput_def, Matrix.mul_assoc]

/-- Bundled state-space linear equivalence `T₂ : (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ)` between the full
descriptor LTI state space `(M, K, Φ, C)` and its full-order balanced realization
`(-K_bal, Φ_bal, C_bal)` when `r = N` and `∀ i : Fin N, 0 < σ i`. -/
noncomputable def btBalancedStateEquiv {N kL kR kRem : ℕ}
    (M : Matrix (Fin N) (Fin N) ℝ) (R : Matrix (Fin N) (Fin kR) ℝ)
    (L : Matrix (Fin N) (Fin kL) ℝ) (U₁ : Matrix (Fin kL) (Fin N) ℝ)
    (V₁ : Matrix (Fin kR) (Fin N) ℝ) (σ : Fin N → ℝ)
    (U₂ : Matrix (Fin kL) (Fin kRem) ℝ) (V₂ : Matrix (Fin kR) (Fin kRem) ℝ)
    (σ₂ : Fin kRem → ℝ)
    (hSVD : Lᵀ * M * R = U₁ * diagonal σ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hV₁ : V₁ᵀ * V₁ = 1)
    (hU₁₂ : U₁ᵀ * U₂ = 0)
    (hσ : ∀ i : Fin N, 0 < σ i) :
    (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) where
  toFun := (btProjRight R V₁ σ).mulVec
  invFun := (btProjLeft L U₁ σ * M).mulVec
  map_add' := mulVec_add _
  map_smul' := mulVec_smul _
  left_inv x := by
    rw [mulVec_mulVec]
    have h1 : (btProjLeft L U₁ σ * M) * btProjRight R V₁ σ = 1 :=
      btReducedMass_eq_one M R L U₁ V₁ σ U₂ V₂ σ₂ hSVD hU₁ hV₁ hU₁₂ hσ
    rw [h1, one_mulVec]
  right_inv x := by
    rw [mulVec_mulVec]
    have h2 : btProjRight R V₁ σ * (btProjLeft L U₁ σ * M) = 1 := by
      rw [← Matrix.mul_assoc]
      exact btProjRight_mul_btProjLeft_mul_mass M R L U₁ V₁ σ U₂ V₂ σ₂ hSVD hU₁ hV₁ hU₁₂ hσ
    rw [h2, one_mulVec]

/-- The state-space equivalence `NumericalAnalysis.btBalancedStateEquiv` intertwines the balanced
state matrix `-K_bal` with `-M⁻¹ * K` and the balanced output matrix `C_bal` with `C`. -/
theorem btBalancedStateEquiv_intertwine {N l p kL kR kRem : ℕ}
    (M K : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin N) (Fin l) ℝ)
    (C : Matrix (Fin p) (Fin N) ℝ) (R : Matrix (Fin N) (Fin kR) ℝ)
    (L : Matrix (Fin N) (Fin kL) ℝ) (U₁ : Matrix (Fin kL) (Fin N) ℝ)
    (V₁ : Matrix (Fin kR) (Fin N) ℝ) (σ : Fin N → ℝ)
    (U₂ : Matrix (Fin kL) (Fin kRem) ℝ) (V₂ : Matrix (Fin kR) (Fin kRem) ℝ)
    (σ₂ : Fin kRem → ℝ)
    (hSVD : Lᵀ * M * R = U₁ * diagonal σ * V₁ᵀ + U₂ * diagonal σ₂ * V₂ᵀ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hV₁ : V₁ᵀ * V₁ = 1)
    (hU₁₂ : U₁ᵀ * U₂ = 0)
    (hσ : ∀ i : Fin N, 0 < σ i) (x : Fin N → ℝ) (u : Fin l → ℝ) :
    let e := btBalancedStateEquiv M R L U₁ V₁ σ U₂ V₂ σ₂ hSVD hU₁ hV₁ hU₁₂ hσ;
    let T₁ := btProjLeft L U₁ σ;
    let T₂ := btProjRight R V₁ σ;
    let K_bal := btReducedStiffness T₁ K T₂;
    let Φ_bal := btReducedInput T₁ M Φ;
    let C_bal := btReducedOutput C T₂;
    e ((-K_bal) *ᵥ x + Φ_bal *ᵥ u) = (-M⁻¹ * K) *ᵥ (e x) + Φ *ᵥ u ∧
      C_bal *ᵥ x = C *ᵥ (e x) := by
  dsimp only
  obtain ⟨h123, _, _⟩ :=
    fullOrder_biorthogonal_identities M R L U₁ V₁ σ U₂ V₂ σ₂ hSVD hU₁ hV₁ hU₁₂ hσ
  obtain ⟨_, _, _, hT₂_inv, hsim, hinp, _⟩ :=
    btBalanced_state_similarity M K Φ C R L U₁ V₁ σ U₂ V₂ σ₂ hSVD hU₁ hV₁ hU₁₂ hσ
  set T₁ := btProjLeft L U₁ σ
  set T₂ := btProjRight R V₁ σ
  refine ⟨?_, ?_⟩
  · change T₂ *ᵥ ((-btReducedStiffness T₁ K T₂) *ᵥ x + btReducedInput T₁ M Φ *ᵥ u) =
      (-M⁻¹ * K) *ᵥ (T₂ *ᵥ x) + Φ *ᵥ u
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, hinp, mulVec_mulVec]
    have hmat : T₂ * (-btReducedStiffness T₁ K T₂) = (-M⁻¹ * K) * T₂ := by
      calc T₂ * (-btReducedStiffness T₁ K T₂)
          = T₂ * (-btReducedStiffness T₁ K T₂) * (T₁ * M * T₂) := by rw [h123, Matrix.mul_one]
        _ = (T₂ * (-btReducedStiffness T₁ K T₂) * T₂⁻¹) * T₂ := by
            rw [hT₂_inv]
            simp only [Matrix.mul_assoc]
        _ = (-M⁻¹ * K) * T₂ := by rw [← hsim]
    rw [hmat]
  · change btReducedOutput C T₂ *ᵥ x = C *ᵥ (T₂ *ᵥ x)
    rw [mulVec_mulVec, btReducedOutput_def]

end FullOrderEquivalence

end NumericalAnalysis
